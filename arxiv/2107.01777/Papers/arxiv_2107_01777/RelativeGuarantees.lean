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
public import Papers.arxiv_2107_01777.GeneralizedBayes
public import Papers.arxiv_2107_01777.EstimationError

import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Relative Performance Guarantees for Regression-Thresholding Classifiers

Formalization of Section 4.3 (`subsec:relative_performance_guarantees`) and Appendix B
(`app:relative_performance_guarantees`) of Singh and Khim, *Optimal Binary Classification Beyond
Accuracy* (`arXiv:2107.01777`): the approximation error bound for thresholding two regressors,
the distribution-free uniform estimation error bound for regression-thresholding classifiers
(RTCs), the Tsybakov margin condition, existence of empirical and population optimal RTC
thresholds, and the CMM excess-risk error decomposition both relative to the optimal RTC and
relative to all stochastic classifiers via `generalized_bayes_optimality`.

## Main declarations

- `approximation_error_of_le`, `approximation_error`: `ℓ_∞` confusion-matrix approximation error
  bound (`lemma:approximation_error`).
- `estimation_error_rtc_event`, `estimation_error_rtc`: uniform RTC estimation error bound over
  all `(p, t) ∈ [0, 1]²` with no regularity assumptions on `PXY` or `η̂` (`lemma:estimation_error`).
- `HasTsybakovMargin`, `hasTsybakovMargin_def`, `approximation_error_of_margin`: Tsybakov margin
  condition around a threshold `t` and resulting approximation-error bound.
- `exists_rtc_empirical_argmax`, `isCompact_rtc_confusionMatrix_range`,
  `exists_rtc_population_argmax`, `exists_bayes_optimal_rtc_of_continuous`: existence of empirical
  and population maximizers over `[0, 1]²` and generalized Bayes optimality of continuous CMM
  maximizers.
- `cmm_error_decomposition_pointwise`, `cmm_error_decomposition_local`,
  `cmm_bayes_error_decomposition_local`, `cmm_error_decomposition`,
  `cmm_bayes_error_decomposition`: local and global Lipschitz excess-risk decompositions
  (`corr:CMM_error_decomposition`), including full Bayes-optimal excess bounds over all
  `s : StochasticClassifier X`.

## Source correspondence

- `approximation_error`: `main.tex` Lemma 5 (`lemma:approximation_error`) and `appendix.tex`
  (`lemma:approximation_error_app`).
- `estimation_error_rtc`: `main.tex` Lemma 6 (`lemma:estimation_error`).
- `HasTsybakovMargin`: `main.tex` Definition 7 (Tsybakov Margin Condition).
- `cmm_error_decomposition`, `cmm_bayes_error_decomposition`: `main.tex` Corollary 8 and
  `appendix.tex` (`corr:CMM_error_decomposition`, `corr:CMM_error_decomposition_app`).

## Formalization Notes

None (see `EstimationError.lean` for the symmetrization lemma counterexample and repair).
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### Approximation Error Bound -/

section ApproximationError

variable {X : Type*} [MeasurableSpace X]

/-- `ℓ_∞` distance between population confusion matrices of two stochastic classifiers is bounded
by the `L¹(PX)` distance between their assignment probability functions. -/
theorem dist_confusionMatrixOf_le_integral_abs (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (s₁ s₂ : StochasticClassifier X) :
    dist (confusionMatrixOf PX η hη hηI s₁) (confusionMatrixOf PX η hη hηI s₂) ≤
      ∫ x, |s₁ x - s₂ x| ∂PX := by
  have hi_abs : Integrable (fun x => |s₁ x - s₂ x|) PX :=
    ((s₁.integrable PX).sub (s₂.integrable PX)).abs
  have hbound : ∀ (w : X → ℝ), Measurable w → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, w x * s₁ x ∂PX - ∫ x, w x * s₂ x ∂PX| ≤ ∫ x, |s₁ x - s₂ x| ∂PX := fun w hw hwI => by
    have i1 : Integrable (fun x => w x * s₁ x) PX :=
      Integrable.of_mem_Icc 0 1 (hw.mul s₁.measurable).aemeasurable (ae_of_all _ fun x =>
        ⟨mul_nonneg (hwI x).1 (s₁.nonneg x),
          (mul_le_of_le_one_left (s₁.nonneg x) (hwI x).2).trans (s₁.le_one x)⟩)
    have i2 : Integrable (fun x => w x * s₂ x) PX :=
      Integrable.of_mem_Icc 0 1 (hw.mul s₂.measurable).aemeasurable (ae_of_all _ fun x =>
        ⟨mul_nonneg (hwI x).1 (s₂.nonneg x),
          (mul_le_of_le_one_left (s₂.nonneg x) (hwI x).2).trans (s₂.le_one x)⟩)
    rw [← integral_sub i1 i2]
    refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs hi_abs fun x => ?_)
    rw [show w x * s₁ x - w x * s₂ x = w x * (s₁ x - s₂ x) by ring, abs_mul,
      abs_of_nonneg (hwI x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hwI x).2
  have hbound1 : ∀ (w : X → ℝ), Measurable w → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
      |∫ x, w x * (1 - s₁ x) ∂PX - ∫ x, w x * (1 - s₂ x) ∂PX| ≤
        ∫ x, |s₁ x - s₂ x| ∂PX := fun w hw hwI => by
    have h1s : ∀ s : StochasticClassifier X, Integrable (fun x => w x * (1 - s x)) PX := fun s =>
      Integrable.of_mem_Icc 0 1 (hw.mul (measurable_const.sub s.measurable)).aemeasurable
        (ae_of_all _ fun x => ⟨mul_nonneg (hwI x).1 (sub_nonneg.mpr (s.le_one x)),
          (mul_le_of_le_one_left (sub_nonneg.mpr (s.le_one x)) (hwI x).2).trans
            (sub_le_self 1 (s.nonneg x))⟩)
    rw [← integral_sub (h1s s₁) (h1s s₂)]
    refine abs_integral_le_integral_abs.trans
      (integral_mono ((h1s s₁).sub (h1s s₂)).abs hi_abs fun x => ?_)
    rw [show w x * (1 - s₁ x) - w x * (1 - s₂ x) = -(w x * (s₁ x - s₂ x)) by ring, abs_neg,
      abs_mul, abs_of_nonneg (hwI x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hwI x).2
  rw [ConfusionMatrix.dist_le_iff (integral_nonneg fun _ => abs_nonneg _)]
  simp only [confusionMatrixOf_tn, confusionMatrixOf_fp, confusionMatrixOf_fn, confusionMatrixOf_tp]
  have h1η : Measurable (fun x => 1 - η x) := measurable_const.sub hη
  have h1ηI : ∀ x, 1 - η x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.mpr (hηI x).2, sub_le_self 1 (hηI x).1⟩
  exact ⟨hbound1 _ h1η h1ηI, hbound _ h1η h1ηI, hbound1 η hη hηI, hbound η hη hηI⟩

/-- General approximation error bound for thresholding two regressors `η` and `η'` at `(p, t)`
under any true regression function `ηTrue` and any uniform bound `∀ x, |η x - η' x| ≤ D`. -/
theorem approximation_error_of_le (PX : Measure X) [IsProbabilityMeasure PX]
    (ηTrue : X → ℝ) (hηt : Measurable ηTrue) (hηtI : ∀ x, ηTrue x ∈ Set.Icc (0 : ℝ) 1)
    {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {η η' : X → ℝ} (hη : Measurable η) (hη' : Measurable η')
    {D : ℝ} (hD : ∀ x, |η x - η' x| ≤ D) :
    dist (confusionMatrixOf PX ηTrue hηt hηtI (rtc p t hp ht η hη))
      (confusionMatrixOf PX ηTrue hηt hηtI (rtc p t hp ht η' hη')) ≤
      PX.real { x | |η x - t| ≤ D } := by
  refine (dist_confusionMatrixOf_le_integral_abs PX ηTrue hηt hηtI _ _).trans ?_
  have hS_meas : MeasurableSet { x : X | |η x - t| ≤ D } :=
    (continuous_abs.measurable.comp (hη.sub measurable_const)) measurableSet_Iic
  have hpt : ∀ x : X, |rtc p t hp ht η hη x - rtc p t hp ht η' hη' x| ≤
      ({ x : X | |η x - t| ≤ D }).indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases hx : |η x - t| ≤ D
    · rw [Set.indicator_of_mem hx]
      have h1 := (rtc p t hp ht η hη).mem_Icc_apply x
      have h2 := (rtc p t hp ht η' hη').mem_Icc_apply x
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · rw [Set.indicator_of_notMem hx]
      have hlt : |η x - η' x| < |η x - t| := (hD x).trans_lt (lt_of_not_ge hx)
      have habs := abs_lt.mp hlt
      simp only [rtc_apply]
      rcases lt_trichotomy (η x) t with h1 | h2 | h3
      · rw [abs_of_neg (sub_neg.mpr h1)] at habs
        rw [rtcScore_of_lt h1, rtcScore_of_lt (by linarith : η' x < t), sub_self, abs_zero]
      · rw [h2, sub_self, abs_zero] at hlt
        exact absurd hlt (not_lt.mpr (abs_nonneg _))
      · rw [abs_of_pos (sub_pos.mpr h3)] at habs
        rw [rtcScore_of_gt h3, rtcScore_of_gt (by linarith : t < η' x), sub_self, abs_zero]
  calc
    ∫ x, |rtc p t hp ht η hη x - rtc p t hp ht η' hη' x| ∂PX
        ≤ ∫ x, ({ x : X | |η x - t| ≤ D }).indicator (fun _ => (1 : ℝ)) x ∂PX :=
          integral_mono (((rtc p t hp ht η hη).integrable PX).sub
            ((rtc p t hp ht η' hη').integrable PX)).abs
            ((integrable_const (1 : ℝ)).indicator hS_meas) hpt
    _ = PX.real { x | |η x - t| ≤ D } := integral_indicator_one hS_meas

/-- Approximation error bound (`lemma:approximation_error` in `main.tex` and `appendix.tex`):
for `p, t ∈ [0, 1]` and measurable `[0, 1]`-valued regressors `η, η'`,
`dist C_{p,t,η} C_{p,t,η'} ≤ PX.real {x | |η x - t| ≤ ‖η - η'‖_∞}`. -/
theorem approximation_error (PX : Measure X) [IsProbabilityMeasure PX]
    {p t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {η η' : X → ℝ} (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hη' : Measurable η') (hη'I : ∀ x, η' x ∈ Set.Icc (0 : ℝ) 1) :
    dist (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη))
      (confusionMatrixOf PX η hη hηI (rtc p t hp ht η' hη')) ≤
      PX.real { x | |η x - t| ≤ sSup (Set.range fun y => |η y - η' y|) } := by
  refine approximation_error_of_le PX η hη hηI hp ht hη hη' fun x => ?_
  have hbdd : BddAbove (Set.range fun y => |η y - η' y|) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact abs_le.mpr ⟨by linarith [(hηI y).1, (hη'I y).2],
      by linarith [(hηI y).2, (hη'I y).1]⟩⟩
  exact le_csSup hbdd ⟨x, rfl⟩

end ApproximationError

/-! ### Distribution-Free Uniform Estimation Error for RTCs -/

section RTCEstimationError

private lemma exists_small_Icc_of_measure_singleton_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (ht0 : ν {t} = 0) {r δ' : ℝ} (hr : 0 < r) (hδ' : 0 < δ') :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) r, ν.real (Set.Icc (t - ρ) (t + ρ)) < δ' := by
  let S : ℕ → Set ℝ := fun k => Set.Icc (t - r / ((k : ℝ) + 2)) (t + r / ((k : ℝ) + 2))
  have hanti : Antitone S := fun a b hab x hx => by
    have hle : r / ((b : ℝ) + 2) ≤ r / ((a : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinter : (⋂ k : ℕ, S k) = {t} := by
    ext x; simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff, S]
    refine ⟨fun hx => ?_, fun h k => ?_⟩
    · by_contra hne
      have hpos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (r / |x - t|)
      have hlt : r / ((k : ℝ) + 2) < |x - t| := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r < (k : ℝ) * |x - t| := (div_lt_iff₀ hpos).mp hk
        nlinarith
      have habs : |x - t| ≤ r / ((k : ℝ) + 2) :=
        abs_le.mpr ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
      linarith
    · subst h
      have hpos : 0 < r / ((k : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun k => ν (S k)) atTop (𝓝 (ν {t})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Icc.nullMeasurableSet) hanti
      ⟨0, measure_ne_top ν _⟩
  rw [ht0] at htend
  have htend_real : Tendsto (fun k => ν.real (S k)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun k => ν (S k)) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  obtain ⟨k, hk⟩ := (htend_real.eventually (gt_mem_nhds hδ')).exists
  refine ⟨r / ((k : ℝ) + 2), ⟨by positivity, ?_⟩, hk⟩
  rw [div_lt_iff₀ (by positivity)]; nlinarith

private lemma measurePreserving_eval_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin n → α => (ω i, ω j)) (Measure.pi fun _ : Fin n => μ)
      (μ.prod μ) := by
  let p : Fin n → Prop := fun k => k = i
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) p
  have hfst : MeasurePreserving (fun f : { k : Fin n // p k } → α => f ⟨i, rfl⟩)
      (@Measure.pi (Subtype p) (fun _ => α) (Subtype.fintype p) (fun _ => ‹_›) fun _ => μ) μ :=
    @measurePreserving_eval (Subtype p) (fun _ => α) (Subtype.fintype p) _ (fun _ => μ) _ ⟨i, rfl⟩
  have hsnd : MeasurePreserving (fun f : { k : Fin n // ¬p k } → α => f ⟨j, hij.symm⟩)
      (Measure.pi fun _ : { k : Fin n // ¬p k } => μ) μ :=
    measurePreserving_eval (fun _ : { k : Fin n // ¬p k } => μ) ⟨j, hij.symm⟩
  exact (hfst.prod hsnd).comp hsplit

private lemma exists_lt_of_finset_lt {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ} (hb : 0 < b)
    (h : ∀ i ∈ s, f i < b) : ∃ m : ℝ, 0 ≤ m ∧ m < b ∧ ∀ i ∈ s, f i ≤ m := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
    exact ⟨max 0 (f i₀), le_max_left _ _, max_lt hb (h i₀ hi₀),
      fun i hi => (hmax i hi).trans (le_max_right _ _)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨0, le_rfl, hb, fun i hi => absurd (hs ▸ hi) (Finset.notMem_empty _)⟩

private lemma exists_pos_lt_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, r < f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image f hs
    exact ⟨f i₀ / 2, half_pos (h i₀ hi₀), fun i hi => by linarith [h i₀ hi₀, hmin i hi]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨1, zero_lt_one, fun i hi => absurd (hs ▸ hi) (Finset.notMem_empty _)⟩

/-- Measurable high-probability event for `lemma:estimation_error`: for any measurable regressor
`η̂` (with no continuity or atomlessness assumptions), there is a measurable event `E` of
probability at least `1 - δ` under `sampleMeasure PXY n` on which
`dist (empiricalConfusionMatrix n hn (rtc p t hp ht η̂ hη̂) ω)
(confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η̂ hη̂)) ≤
√(8 / n * log (32 * (2n + 1) / δ))` simultaneously for all `(p, t) ∈ [0, 1]²`. -/
theorem estimation_error_rtc_event {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B := √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))
    ∃ E : Set (Fin n → (X × Bool) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (sampleMeasure PXY n).real E ∧
      ∀ ω ∈ E, ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        dist (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω)
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht ηHat hηHat)) ≤ B := by
  intro B
  let PX := PXY.map Prod.fst
  let ν : Measure ℝ := PX.map ηHat
  let A : Set ℝ := { t : ℝ | 0 < ν {t} }
  have hA_count : A.Countable := by
    simpa [A, pos_iff_ne_zero] using Measure.countable_meas_level_set_pos (μ := ν) measurable_id
  let Q₀ : Set ℝ := (fun q : ℚ => (q : ℝ)) '' { q : ℚ | (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 }
  have hQ₀_count : Q₀.Countable := (Set.to_countable _).image _
  have hQ₀_sub : Q₀ ⊆ Set.Icc (0 : ℝ) 1 := by rintro _ ⟨q, hq, rfl⟩; exact hq
  let D : Set ℝ := Q₀ ∪ (A ∩ Set.Icc (0 : ℝ) 1)
  have hD_count : D.Countable := hQ₀_count.union (hA_count.mono Set.inter_subset_left)
  have hD_sub : D ⊆ Set.Icc (0 : ℝ) 1 := Set.union_subset hQ₀_sub Set.inter_subset_right
  let ℱ₀ : Set (StochasticClassifier X) :=
    { s | ∃ (q : ℝ) (hq : q ∈ Q₀) (t' : ℝ) (ht' : t' ∈ D),
        s = rtc q t' (hQ₀_sub hq) (hD_sub ht') ηHat hηHat }
  have hℱ₀_count : ℱ₀.Countable := by
    let φ : Q₀ × D → StochasticClassifier X :=
      fun u => rtc u.1.1 u.2.1 (hQ₀_sub u.1.2) (hD_sub u.2.2) ηHat hηHat
    have : Countable Q₀ := hQ₀_count.to_subtype
    have : Countable D := hD_count.to_subtype
    exact (Set.countable_range φ).mono (by
      rintro s ⟨q, hq, t', ht', rfl⟩; exact ⟨(⟨q, hq⟩, ⟨t', ht'⟩), rfl⟩)
  have h0_Q₀ : (0 : ℝ) ∈ Q₀ := ⟨0, by norm_num, by norm_num⟩
  have h1_Q₀ : (1 : ℝ) ∈ Q₀ := ⟨1, by norm_num, by norm_num⟩
  have hℱ₀_ne : ℱ₀.Nonempty :=
    ⟨rtc 0 0 (hQ₀_sub h0_Q₀) (hD_sub (Or.inl h0_Q₀)) ηHat hηHat, 0, h0_Q₀, 0, Or.inl h0_Q₀, rfl⟩
  let g₀ := stochasticGrowthFunction
    ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ₀) (2 * n)
  let B₀ := √(8 / (n : ℝ) * Real.log (32 * (g₀ : ℝ) / δ))
  have hB₀_le : B₀ ≤ B := by
    have hsub_rtc : ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ₀) ⊆ rtcFamily ηHat := by
      rintro _ ⟨s, ⟨q, hq, t', ht', rfl⟩, rfl⟩
      rw [mem_rtcFamily_iff]
      refine ⟨q, hQ₀_sub hq, t', hD_sub ht', funext fun x => ?_⟩
      simp [rtc_apply]
    have hg_le : g₀ ≤ 2 * n + 1 :=
      (stochasticGrowthFunction_mono hsub_rtc (2 * n)).trans
        (stochasticGrowthFunction_rtc_le ηHat _)
    obtain ⟨⟨x₀, _⟩⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure PXY
    obtain ⟨s₀, hs₀⟩ := hℱ₀_ne
    have hsub_ne : (stochasticSubgraphClass
        ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ₀)).Nonempty := by
      refine ⟨{ q : X × Set.Icc (0 : ℝ) 1 | (q.2 : ℝ) < s₀ q.1 }, ?_⟩
      rw [mem_stochasticSubgraphClass_iff]
      exact ⟨(s₀ : X → ℝ), ⟨s₀, hs₀, rfl⟩, rfl⟩
    have hg_pos : 0 < g₀ := by
      dsimp only [g₀]
      rw [stochasticGrowthFunction_def]
      exact (ProbabilityTheory.card_tupleTrace_pos hsub_ne
        (fun _ : Fin (2 * n) => (x₀, (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1)))).trans_le
        (ProbabilityTheory.card_tupleTrace_le_growthFunction _ _)
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ0.le)) (by positivity))
    have hcast : (g₀ : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hg_le
    linarith
  have hest := estimation_error_general PXY η hη hηI hreg hℱ₀_count hℱ₀_ne n hn hδ0 hδ1
  let E₀ : Set (Fin n → (X × Bool) × ℝ) :=
    { ω | ∀ s ∈ ℱ₀, dist (empiricalConfusionMatrix n hn s ω)
        (confusionMatrixOf PX η hη hηI s) ≤ B₀ }
  have hE₀_meas : MeasurableSet E₀ := by
    rw [show E₀ = ⋂ s ∈ ℱ₀,
      ({ ω | |(empiricalConfusionMatrix n hn s ω).tn -
          (confusionMatrixOf PX η hη hηI s).tn| ≤ B₀ } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).fp -
          (confusionMatrixOf PX η hη hηI s).fp| ≤ B₀ } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).fn -
          (confusionMatrixOf PX η hη hηI s).fn| ≤ B₀ } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).tp -
          (confusionMatrixOf PX η hη hηI s).tp| ≤ B₀ }) by
      ext ω; simp only [E₀, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      refine forall₂_congr fun s _ => ?_
      rw [ConfusionMatrix.dist_le_iff (Real.sqrt_nonneg _)]; tauto]
    exact MeasurableSet.biInter hℱ₀_count fun s _ =>
      ((((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_tn n hn s).sub measurable_const))
          measurableSet_Iic).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_fp n hn s).sub measurable_const))
          measurableSet_Iic)).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_fn n hn s).sub measurable_const))
          measurableSet_Iic)).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_tp n hn s).sub measurable_const))
          measurableSet_Iic)
  let G : Set (Fin n → (X × Bool) × ℝ) :=
    { ω | (∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1) ∧
          (∀ i j : Fin n, i ≠ j → ηHat (ω i).1.1 = ηHat (ω j).1.1 → ηHat (ω i).1.1 ∈ A) }
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet { ω : Fin n → (X × Bool) × ℝ |
        ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1 } := by
      rw [show { ω : Fin n → (X × Bool) × ℝ | ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1 } =
          ⋂ i : Fin n, (fun ω : Fin n → (X × Bool) × ℝ => (ω i).2) ⁻¹' Set.Ioo 0 1 by
        ext ω; simp]
      exact MeasurableSet.iInter fun i =>
        (measurable_snd.comp (measurable_pi_apply i)) measurableSet_Ioo
    have h2 : MeasurableSet { ω : Fin n → (X × Bool) × ℝ |
        ∀ i j : Fin n, i ≠ j → ηHat (ω i).1.1 = ηHat (ω j).1.1 → ηHat (ω i).1.1 ∈ A } := by
      rw [show { ω : Fin n → (X × Bool) × ℝ |
          ∀ i j : Fin n, i ≠ j → ηHat (ω i).1.1 = ηHat (ω j).1.1 → ηHat (ω i).1.1 ∈ A } =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
            ((fun ω : Fin n → (X × Bool) × ℝ => (ηHat (ω i).1.1, ηHat (ω j).1.1)) ⁻¹'
              { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A })ᶜ by
        ext ω; simp [not_and]]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => ?_
      have hdiag : MeasurableSet { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A } :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet.inter
          (measurable_fst hA_count.measurableSet.compl)
      have hpair : Measurable (fun ω : Fin n → (X × Bool) × ℝ =>
          (ηHat (ω i).1.1, ηHat (ω j).1.1)) :=
        (hηHat.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))).prodMk
          (hηHat.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j))))
      exact (hpair hdiag).compl
    exact h1.inter h2
  have hG_null : (sampleMeasure PXY n) Gᶜ = 0 := by
    have hZ_ae : ∀ᵐ ω ∂(sampleMeasure PXY n), ∀ i : Fin n, (ω i).2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_all_iff]; intro i
      have hmp_e : MeasurePreserving (Function.eval i) (sampleMeasure PXY n)
          (PXY.prod uniformIcc) := by
        rw [sampleMeasure_def]
        exact measurePreserving_eval (fun _ : Fin n => PXY.prod uniformIcc) i
      exact hmp_e.quasiMeasurePreserving.ae
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd uniformIcc_ae_mem_Ioo)
    have htie_ae : ∀ᵐ ω ∂(sampleMeasure PXY n),
        ∀ i j : Fin n, i ≠ j → ηHat (ω i).1.1 = ηHat (ω j).1.1 → ηHat (ω i).1.1 ∈ A := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h => absurd hij h
      · have hpair_mp : MeasurePreserving
            (fun ω : Fin n → (X × Bool) × ℝ => (ηHat (ω i).1.1, ηHat (ω j).1.1))
            (sampleMeasure PXY n) (ν.prod ν) := by
          have h1 : MeasurePreserving (fun ω : Fin n → (X × Bool) × ℝ => (ω i, ω j))
              (sampleMeasure PXY n) ((PXY.prod uniformIcc).prod (PXY.prod uniformIcc)) := by
            rw [sampleMeasure_def]
            exact measurePreserving_eval_pair (PXY.prod uniformIcc) hij
          have h2 : MeasurePreserving (fun q : (X × Bool) × ℝ => ηHat q.1.1)
              (PXY.prod uniformIcc) ν :=
            (hηHat.measurePreserving PX).comp
              ((measurable_fst.measurePreserving PXY).comp
                (measurePreserving_fst (μ := PXY) (ν := uniformIcc)))
          exact (h2.prod h2).comp h1
        have hdiag_meas : MeasurableSet { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A } :=
          (isClosed_eq continuous_fst continuous_snd).measurableSet.inter
            (measurable_fst hA_count.measurableSet.compl)
        have hnull_diag : (ν.prod ν) { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A } = 0 := by
          rw [Measure.prod_apply hdiag_meas]
          have hzero : ∀ u : ℝ, ν (Prod.mk u ⁻¹' { w : ℝ × ℝ | w.1 = w.2 ∧ w.1 ∉ A }) = 0 := by
            intro u
            by_cases hu : u ∈ A
            · simp [show Prod.mk u ⁻¹' { w : ℝ × ℝ | w.1 = w.2 ∧ w.1 ∉ A } = ∅ by
                ext v; simp [hu]]
            · exact measure_mono_null (fun _ hv => hv.1.symm)
                (by by_contra hne0; exact hu (pos_iff_ne_zero.mpr hne0))
          calc ∫⁻ x, ν (Prod.mk x ⁻¹' { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A }) ∂ν
              = ∫⁻ _x, (0 : ℝ≥0∞) ∂ν := lintegral_congr hzero
            _ = 0 := lintegral_zero
        have hpre0 : (sampleMeasure PXY n)
            ((fun ω : Fin n → (X × Bool) × ℝ => (ηHat (ω i).1.1, ηHat (ω j).1.1)) ⁻¹'
              { u : ℝ × ℝ | u.1 = u.2 ∧ u.1 ∉ A }) = 0 := by
          rw [hpair_mp.measure_preimage hdiag_meas.nullMeasurableSet, hnull_diag]
        rw [ae_iff]
        exact measure_mono_null (fun ω hω => by
          simp only [Set.mem_ofPred_eq, not_imp] at hω; exact ⟨hω.2.1, hω.2.2⟩) hpre0
    change (sampleMeasure PXY n) { ω | ¬ ω ∈ G } = 0
    rw [← ae_iff]
    exact hZ_ae.and htie_ae
  refine ⟨E₀ ∩ G, hE₀_meas.inter hG_meas, ?_, ?_⟩
  · have hmeas_eq : (sampleMeasure PXY n) (E₀ ∩ G) = (sampleMeasure PXY n) E₀ := by
      have h0 : (sampleMeasure PXY n) (E₀ \ G) = 0 :=
        measure_mono_null (fun ω h => h.2) hG_null
      have hdisj : Disjoint (E₀ ∩ G) (E₀ \ G) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      calc (sampleMeasure PXY n) (E₀ ∩ G)
          = (sampleMeasure PXY n) (E₀ ∩ G) + (sampleMeasure PXY n) (E₀ \ G) := by rw [h0, add_zero]
        _ = (sampleMeasure PXY n) ((E₀ ∩ G) ∪ (E₀ \ G)) :=
            (measure_union hdisj (hE₀_meas.diff hG_meas)).symm
        _ = (sampleMeasure PXY n) E₀ := by rw [Set.inter_union_sdiff]
    rw [measureReal_def, hmeas_eq]; exact hest
  · intro ω ⟨hωE₀, hωZ, hωtie⟩ p hp t ht
    refine le_of_forall_pos_le_add fun δ' hδ' => ?_
    have happrox : ∃ s' ∈ ℱ₀,
        empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω =
          empiricalConfusionMatrix n hn s' ω ∧
        dist (confusionMatrixOf PX η hη hηI (rtc p t hp ht ηHat hηHat))
          (confusionMatrixOf PX η hη hηI s') < δ' := by
      by_cases htA : t ∈ A
      · have htD : t ∈ D := Or.inr ⟨htA, ht⟩
        rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
        · exact ⟨rtc 0 t (hQ₀_sub h0_Q₀) (hD_sub htD) ηHat hηHat, ⟨0, h0_Q₀, t, htD, rfl⟩,
            rfl, by simp [hδ']⟩
        · obtain ⟨m, hm_nn, hm_lt, hm_ge⟩ := exists_lt_of_finset_lt
            (Finset.univ.filter fun i : Fin n => (ω i).2 < p) (fun i => (ω i).2) hp_pos
            (fun i hi => (Finset.mem_filter.mp hi).2)
          obtain ⟨q, hq_lt1, hq_lt2⟩ := exists_rat_btwn (max_lt hm_lt (sub_lt_self p hδ'))
          have hq_mem : (q : ℝ) ∈ Q₀ :=
            ⟨q, ⟨(hm_nn.trans (le_max_left _ _)).trans hq_lt1.le, hq_lt2.le.trans hp.2⟩, rfl⟩
          refine ⟨rtc q t (hQ₀_sub hq_mem) (hD_sub htD) ηHat hηHat, ⟨q, hq_mem, t, htD, rfl⟩,
            empiricalConfusionMatrix_congr_pred n hn fun i => ?_, ?_⟩
          · rcases lt_trichotomy (ηHat (ω i).1.1) t with hlt | heq | hgt
            · simp [rtc_apply, rtcScore_of_lt hlt]
            · simp only [rtc_apply, rtcScore_of_eq heq]
              exact ⟨fun hi_lt =>
                  (hm_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩)).trans_lt
                    ((le_max_left _ _).trans_lt hq_lt1),
                fun hi_lt => hi_lt.trans hq_lt2⟩
            · simp [rtc_apply, rtcScore_of_gt hgt]
          · refine (dist_confusionMatrixOf_le_integral_abs PX η hη hηI _ _).trans_lt ?_
            have hpt : ∀ x, |rtc p t hp ht ηHat hηHat x -
                rtc q t (hQ₀_sub hq_mem) (hD_sub htD) ηHat hηHat x| ≤ p - (q : ℝ) := fun x => by
              simp only [rtc_apply]
              rcases lt_trichotomy (ηHat x) t with hlt | heq | hgt
              · simp [rtcScore_of_lt hlt]; linarith
              · rw [rtcScore_of_eq heq, rtcScore_of_eq heq, abs_of_pos (sub_pos.mpr hq_lt2)]
              · simp [rtcScore_of_gt hgt]; linarith
            calc
              ∫ x, |rtc p t hp ht ηHat hηHat x -
                  rtc q t (hQ₀_sub hq_mem) (hD_sub htD) ηHat hηHat x| ∂PX
                  ≤ ∫ _ : X, (p - (q : ℝ)) ∂PX :=
                    integral_mono (((rtc p t hp ht ηHat hηHat).integrable PX).sub
                      ((rtc q t (hQ₀_sub hq_mem) (hD_sub htD) ηHat hηHat).integrable PX)).abs
                      (integrable_const _) hpt
              _ = p - (q : ℝ) := by simp
              _ < δ' := by linarith [le_max_right m (p - δ')]
      · have hνt0 : ν {t} = 0 := by by_contra hne0; exact htA (pos_iff_ne_zero.mpr hne0)
        have hPXt0 : PX { x | ηHat x = t } = 0 := by
          have hpre : ηHat ⁻¹' {t} = { x | ηHat x = t } := rfl
          rw [← hpre, ← Measure.map_apply hηHat (measurableSet_singleton t)]
          exact hνt0
        have hdist_t' : ∀ (q t' : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1)
            (ρ : ℝ), |t' - t| ≤ ρ →
            dist (confusionMatrixOf PX η hη hηI (rtc p t hp ht ηHat hηHat))
              (confusionMatrixOf PX η hη hηI (rtc q t' hq ht' ηHat hηHat)) ≤
              ν.real (Set.Icc (t - ρ) (t + ρ)) := fun q t' hq ht' ρ hρ => by
          refine (dist_confusionMatrixOf_le_integral_abs PX η hη hηI _ _).trans ?_
          have hind : ∀ x, |rtc p t hp ht ηHat hηHat x - rtc q t' hq ht' ηHat hηHat x| ≤
              (ηHat ⁻¹' Set.Icc (t - ρ) (t + ρ)).indicator (1 : X → ℝ) x := fun x => by
            by_cases hx : x ∈ ηHat ⁻¹' Set.Icc (t - ρ) (t + ρ)
            · rw [Set.indicator_of_mem hx, Pi.one_apply]
              have h1 := rtcScore_mem_Icc hp t ηHat x; have h2 := rtcScore_mem_Icc hq t' ηHat x
              simp only [rtc_apply]
              exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
            · rw [Set.indicator_of_notMem hx]
              simp only [Set.mem_preimage, Set.mem_Icc, not_and_or, not_le] at hx
              have habs := abs_le.mp hρ
              rcases hx with hlt | hgt
              · simp [rtc_apply, rtcScore_of_lt (by linarith : ηHat x < t),
                  rtcScore_of_lt (by linarith : ηHat x < t')]
              · simp [rtc_apply, rtcScore_of_gt (by linarith : t < ηHat x),
                  rtcScore_of_gt (by linarith : t' < ηHat x)]
          calc
            ∫ x, |rtc p t hp ht ηHat hηHat x - rtc q t' hq ht' ηHat hηHat x| ∂PX
                ≤ ∫ x, (ηHat ⁻¹' Set.Icc (t - ρ) (t + ρ)).indicator (1 : X → ℝ) x ∂PX :=
                  integral_mono (((rtc p t hp ht ηHat hηHat).integrable PX).sub
                    ((rtc q t' hq ht' ηHat hηHat).integrable PX)).abs
                    ((integrable_const (1 : ℝ)).indicator (hηHat measurableSet_Icc)) hind
            _ = ν.real (Set.Icc (t - ρ) (t + ρ)) := by
                  rw [integral_indicator_one (hηHat measurableSet_Icc), measureReal_def,
                    measureReal_def, Measure.map_apply hηHat measurableSet_Icc]
        obtain ⟨r, hr_pos, hr_gap⟩ := exists_pos_lt_finset
          (Finset.univ.filter fun i : Fin n => ηHat (ω i).1.1 ≠ t)
          (fun i => |ηHat (ω i).1.1 - t|)
          (fun i hi => abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2))
        have hgap : ∀ i : Fin n, ηHat (ω i).1.1 ≠ t → r < |ηHat (ω i).1.1 - t| := fun i hi =>
          hr_gap i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        have hae_eq_p : ∀ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
            ((rtc p t hp ht ηHat hηHat : StochasticClassifier X) : X → ℝ) =ᵐ[PX]
              rtc q t hq ht ηHat hηHat := fun q hq => by
          rw [Filter.EventuallyEq, ae_iff]
          refine measure_mono_null (fun x hx => ?_) hPXt0
          by_contra hne_x
          rcases lt_or_gt_of_ne hne_x with hlt | hgt
          · exact hx (by simp [rtc_apply, rtcScore_of_lt hlt])
          · exact hx (by simp [rtc_apply, rtcScore_of_gt hgt])
        by_cases hhit : ∃ i₀ : Fin n, ηHat (ω i₀).1.1 = t
        · obtain ⟨i₀, hi₀⟩ := hhit
          have huniq : ∀ i : Fin n, ηHat (ω i).1.1 = t → i = i₀ := fun i hi => by
            by_contra hne_i; exact htA (hi ▸ hωtie i i₀ hne_i (hi.trans hi₀.symm))
          by_cases hpred : (ω i₀).2 < p
          · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · refine ⟨rtc 1 0 (hQ₀_sub h1_Q₀) (hD_sub (Or.inl h0_Q₀)) ηHat hηHat,
                ⟨1, h1_Q₀, 0, Or.inl h0_Q₀, rfl⟩,
                empiricalConfusionMatrix_congr_pred n hn fun i => ?_, ?_⟩
              · by_cases hi_eq : i = i₀
                · subst hi_eq; simp [rtc_apply, rtcScore_of_eq hi₀, hpred, (hωZ i).2]
                · rcases lt_or_gt_of_ne (fun h => hi_eq (huniq i h)) with hlt | hgt
                  · simp [rtc_apply, rtcScore_of_lt hlt]
                  · simp [rtc_apply, rtcScore_of_gt hgt]
              · rw [confusionMatrixOf_congr_ae PX η hη hηI (hae_eq_p 1 (hQ₀_sub h1_Q₀)), dist_self]
                exact hδ'
            · obtain ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hν_lt⟩ :=
                exists_small_Icc_of_measure_singleton_zero ν hνt0 (lt_min hr_pos ht_pos) hδ'
              obtain ⟨t', ht'_lo, ht'_hi⟩ := exists_rat_btwn (sub_lt_self t hρ_pos)
              have ht'_Q₀ : (t' : ℝ) ∈ Q₀ :=
                ⟨t', ⟨by linarith [min_le_right r t], ht'_hi.le.trans ht.2⟩, rfl⟩
              refine ⟨rtc 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ηHat hηHat,
                ⟨0, h0_Q₀, t', Or.inl ht'_Q₀, rfl⟩,
                empiricalConfusionMatrix_congr_pred n hn fun i => ?_,
                (hdist_t' 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ρ
                  (abs_le.mpr ⟨by linarith, by linarith⟩)).trans_lt hν_lt⟩
              by_cases hi_eq : i = i₀
              · subst hi_eq
                simp [rtc_apply, rtcScore_of_eq hi₀, rtcScore_of_gt (hi₀.symm ▸ ht'_hi),
                  hpred, (hωZ i).2]
              · have hne_t : ηHat (ω i).1.1 ≠ t := fun h => hi_eq (huniq i h)
                have hfar := hgap i hne_t
                rcases lt_or_gt_of_ne hne_t with hlt | hgt
                · rw [abs_of_neg (sub_neg.mpr hlt)] at hfar
                  simp [rtc_apply, rtcScore_of_lt hlt,
                    rtcScore_of_lt (by linarith [min_le_left r t] : ηHat (ω i).1.1 < t')]
                · simp [rtc_apply, rtcScore_of_gt hgt, rtcScore_of_gt (ht'_hi.trans hgt)]
          · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
            · refine ⟨rtc 0 1 (hQ₀_sub h0_Q₀) (hD_sub (Or.inl h1_Q₀)) ηHat hηHat,
                ⟨0, h0_Q₀, 1, Or.inl h1_Q₀, rfl⟩,
                empiricalConfusionMatrix_congr_pred n hn fun i => ?_, ?_⟩
              · by_cases hi_eq : i = i₀
                · subst hi_eq; simp [rtc_apply, rtcScore_of_eq hi₀, hpred, not_lt.mpr (hωZ i).1.le]
                · rcases lt_or_gt_of_ne (fun h => hi_eq (huniq i h)) with hlt | hgt
                  · simp [rtc_apply, rtcScore_of_lt hlt]
                  · simp [rtc_apply, rtcScore_of_gt hgt]
              · rw [confusionMatrixOf_congr_ae PX η hη hηI (hae_eq_p 0 (hQ₀_sub h0_Q₀)), dist_self]
                exact hδ'
            · obtain ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hν_lt⟩ :=
                exists_small_Icc_of_measure_singleton_zero ν hνt0
                  (lt_min hr_pos (sub_pos.mpr ht_lt1)) hδ'
              obtain ⟨t', ht'_lo, ht'_hi⟩ := exists_rat_btwn (lt_add_of_pos_right t hρ_pos)
              have ht'_Q₀ : (t' : ℝ) ∈ Q₀ :=
                ⟨t', ⟨ht.1.trans ht'_lo.le, by linarith [min_le_right r (1 - t)]⟩, rfl⟩
              refine ⟨rtc 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ηHat hηHat,
                ⟨0, h0_Q₀, t', Or.inl ht'_Q₀, rfl⟩,
                empiricalConfusionMatrix_congr_pred n hn fun i => ?_,
                (hdist_t' 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ρ
                  (abs_le.mpr ⟨by linarith, by linarith⟩)).trans_lt hν_lt⟩
              by_cases hi_eq : i = i₀
              · subst hi_eq
                simp [rtc_apply, rtcScore_of_eq hi₀, rtcScore_of_lt (hi₀.symm ▸ ht'_lo),
                  hpred, not_lt.mpr (hωZ i).1.le]
              · have hne_t : ηHat (ω i).1.1 ≠ t := fun h => hi_eq (huniq i h)
                have hfar := hgap i hne_t
                rcases lt_or_gt_of_ne hne_t with hlt | hgt
                · simp [rtc_apply, rtcScore_of_lt hlt, rtcScore_of_lt (hlt.trans ht'_lo)]
                · rw [abs_of_pos (sub_pos.mpr hgt)] at hfar
                  simp [rtc_apply, rtcScore_of_gt hgt,
                    rtcScore_of_gt (by linarith [min_le_left r (1 - t)] :
                      (t' : ℝ) < ηHat (ω i).1.1)]
        · push Not at hhit
          obtain ⟨ρ, ⟨hρ_pos, hρ_lt⟩, hν_lt⟩ :=
            exists_small_Icc_of_measure_singleton_zero ν hνt0 hr_pos hδ'
          obtain ⟨t', ht'_Q₀, ht'_close⟩ : ∃ t' ∈ Q₀, |t' - t| ≤ ρ := by
            rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
            · exact ⟨1, h1_Q₀, by simp [hρ_pos.le]⟩
            · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hρ_pos) ht_lt1)
              exact ⟨q, ⟨q, ⟨ht.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩, rfl⟩,
                abs_le.mpr ⟨by linarith, by linarith [min_le_left (t + ρ) 1]⟩⟩
          refine ⟨rtc 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ηHat hηHat,
            ⟨0, h0_Q₀, t', Or.inl ht'_Q₀, rfl⟩,
            empiricalConfusionMatrix_congr_pred n hn fun i => ?_,
            (hdist_t' 0 t' (hQ₀_sub h0_Q₀) (hD_sub (Or.inl ht'_Q₀)) ρ ht'_close).trans_lt hν_lt⟩
          have hfar := hgap i (hhit i)
          have ht'_b := abs_le.mp ht'_close
          rcases lt_or_gt_of_ne (hhit i) with hlt | hgt
          · rw [abs_of_neg (sub_neg.mpr hlt)] at hfar
            simp [rtc_apply, rtcScore_of_lt hlt, rtcScore_of_lt (by linarith : ηHat (ω i).1.1 < t')]
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hfar
            simp [rtc_apply, rtcScore_of_gt hgt, rtcScore_of_gt (by linarith : t' < ηHat (ω i).1.1)]
    obtain ⟨s', hs', hemp_eq, hpop_lt⟩ := happrox
    calc
      dist (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω)
          (confusionMatrixOf PX η hη hηI (rtc p t hp ht ηHat hηHat))
          ≤ dist (empiricalConfusionMatrix n hn s' ω) (confusionMatrixOf PX η hη hηI s') +
            dist (confusionMatrixOf PX η hη hηI s')
              (confusionMatrixOf PX η hη hηI (rtc p t hp ht ηHat hηHat)) := by
            rw [hemp_eq]; exact dist_triangle _ _ _
      _ ≤ B₀ + δ' := add_le_add (hωE₀ s' hs') (by rw [dist_comm]; exact hpop_lt.le)
      _ ≤ B + δ' := by linarith

/-- Uniform estimation error bound for regression-thresholding classifiers (`lemma:estimation_error`
in `main.tex`): with probability at least `1 - δ`,
`∀ p ∈ [0, 1], ∀ t ∈ [0, 1], ‖Ĉ_{p,t,η̂} - C_{p,t,η̂}‖_∞ ≤ √(8 / n * log (32 * (2n + 1) / δ))`. -/
theorem estimation_error_rtc {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
          dist (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω)
            (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht ηHat hηHat)) ≤
            √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ)) } := by
  obtain ⟨E, _, hE_prob, hE_sub⟩ :=
    estimation_error_rtc_event PXY η hη hηI hreg ηHat hηHat n hn hδ0 hδ1
  exact hE_prob.trans (measureReal_mono hE_sub)

end RTCEstimationError

/-! ### Tsybakov Margin Condition, Argmax Existence, and CMM Error Decomposition -/

section MarginAndErrorDecomposition

variable {X : Type*} [MeasurableSpace X]

/-- Tsybakov `(C, β)`-margin condition around a threshold `t` (`main.tex` Section 4.3):
`0 ≤ C`, `0 ≤ β`, and `PX.real {x | |η x - t| ≤ ε} ≤ C * ε ^ β` for every `ε > 0`. -/
def HasTsybakovMargin (PX : Measure X) (η : X → ℝ) (C β t : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ β ∧ ∀ ε > 0, PX.real { x | |η x - t| ≤ ε } ≤ C * ε ^ β

theorem hasTsybakovMargin_def (PX : Measure X) (η : X → ℝ) (C β t : ℝ) :
    HasTsybakovMargin PX η C β t ↔
      0 ≤ C ∧ 0 ≤ β ∧ ∀ ε > 0, PX.real { x | |η x - t| ≤ ε } ≤ C * ε ^ β := by rfl

/-- Under a `(C, β)`-margin condition around `t`, thresholding `η'` instead of `η` incurs
confusion-matrix error at most `C * D ^ β` for any `D ≥ 0` bounding `|η x - η' x|`. -/
theorem approximation_error_of_margin (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (η' : X → ℝ) (hη' : Measurable η')
    {p t C β D : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hmargin : HasTsybakovMargin PX η C β t) (hD0 : 0 ≤ D) (hD : ∀ x, |η x - η' x| ≤ D) :
    dist (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη))
      (confusionMatrixOf PX η hη hηI (rtc p t hp ht η' hη')) ≤ C * D ^ β := by
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · have heq : η = η' := funext fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (hD x))
    subst heq
    rw [dist_self]
    exact mul_nonneg hmargin.1 (Real.rpow_nonneg le_rfl β)
  · exact (approximation_error_of_le PX η hη hηI hp ht hη hη' hD).trans (hmargin.2.2 D hD_pos)

/-- Existence of an empirical RTC argmax `(p̂, t̂) ∈ [0, 1]²` for any sample `ω` and any objective
`M : ConfusionMatrix → ℝ`. -/
theorem exists_rtc_empirical_argmax (n : ℕ) (hn : 0 < n) (ηHat : X → ℝ) (hηHat : Measurable ηHat)
    (ω : Fin n → (X × Bool) × ℝ) (M : ConfusionMatrix → ℝ) :
    ∃ (pHat : ℝ) (hpHat : pHat ∈ Set.Icc (0 : ℝ) 1)
      (tHat : ℝ) (htHat : tHat ∈ Set.Icc (0 : ℝ) 1),
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
          M (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω) := by
  let pat : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Finset (Fin n) := fun u =>
    let _ := Classical.propDecidable
    Finset.univ.filter fun i : Fin n => (ω i).2 < rtc u.1.1 u.2.1 u.1.2 u.2.2 ηHat hηHat (ω i).1.1
  let obj : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun u =>
    M (empiricalConfusionMatrix n hn (rtc u.1.1 u.2.1 u.1.2 u.2.2 ηHat hηHat) ω)
  have hobj_eq : ∀ u v, pat u = pat v → obj u = obj v := fun u v huv => by
    dsimp only [obj]
    congr 1
    refine empiricalConfusionMatrix_congr_pred n hn fun i => ?_
    have hi := Finset.ext_iff.mp huv i
    let _ := Classical.propDecidable
    simpa [pat] using hi
  let S_pat : Finset (Finset (Fin n)) :=
    let _ := Classical.propDecidable
    Finset.univ.filter fun T : Finset (Fin n) => ∃ u, pat u = T
  have hS_ne : S_pat.Nonempty := by
    let u₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
      (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩)
    refine ⟨pat u₀, ?_⟩
    let _ := Classical.propDecidable
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, rfl⟩
  let valOf : Finset (Fin n) → ℝ := fun T =>
    let _ := Classical.propDecidable
    if h : ∃ u, pat u = T then obj h.choose else 0
  obtain ⟨Tmax, hTmax_mem, hTmax_ge⟩ := S_pat.exists_max_image valOf hS_ne
  have hTmax_ex : ∃ u, pat u = Tmax := by
    let _ := Classical.propDecidable; exact (Finset.mem_filter.mp hTmax_mem).2
  obtain ⟨uMax, huMax⟩ := hTmax_ex
  refine ⟨uMax.1.1, uMax.1.2, uMax.2.1, uMax.2.2, fun p hp t ht => ?_⟩
  let u : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := (⟨p, hp⟩, ⟨t, ht⟩)
  have hu_mem : pat u ∈ S_pat := by
    let _ := Classical.propDecidable; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩
  have hle := hTmax_ge (pat u) hu_mem
  have hv1 : valOf (pat u) = obj u := by
    let _ := Classical.propDecidable
    have hex : ∃ v, pat v = pat u := ⟨u, rfl⟩
    simp only [valOf, hex, ↓reduceDIte]
    exact hobj_eq _ _ hex.choose_spec
  have hv2 : valOf Tmax = obj uMax := by
    let _ := Classical.propDecidable
    have hex : ∃ v, pat v = Tmax := ⟨uMax, huMax⟩
    simp only [valOf, hex, ↓reduceDIte]
    exact hobj_eq _ _ (hex.choose_spec.trans huMax.symm)
  rw [hv1, hv2] at hle
  exact hle

/-- The set of population confusion matrices achieved by RTCs on `η` over `(p, t) ∈ [0, 1]²` is
compact in `ConfusionMatrix`. -/
theorem isCompact_rtc_confusionMatrix_range (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsCompact { C : ConfusionMatrix | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      C = confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη) } := by
  let S : Set ConfusionMatrix := { C | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), C = confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη) }
  suffices hclosed : IsClosed S from hclosed.isCompact
  rw [← isSeqClosed_iff_isClosed]
  intro Cseq Clim hmem htend
  choose p hp t ht hCeq using hmem
  have hK : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨p₀, t₀⟩, ⟨hp₀, ht₀⟩, φ, hφ_mono, hφ_tend⟩ :=
    hK.tendsto_subseq (x := fun k => (p k, t k)) (fun k => ⟨hp k, ht k⟩)
  have hp_tend : Tendsto (fun k => p (φ k)) atTop (𝓝 p₀) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have ht_tend : Tendsto (fun k => t (φ k)) atTop (𝓝 t₀) :=
    (continuous_snd.tendsto _).comp hφ_tend
  have hpart : ({ k : ℕ | t (φ k) = t₀ } ∪ ({ k : ℕ | t (φ k) < t₀ } ∪ { k : ℕ | t₀ < t (φ k) })) =
      Set.univ := by
    ext k; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy (t (φ k)) t₀ with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  have hinf : ({ k : ℕ | t (φ k) = t₀ }).Infinite ∨ ({ k : ℕ | t (φ k) < t₀ }).Infinite ∨
      ({ k : ℕ | t₀ < t (φ k) }).Infinite := by
    have huniv : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
    rw [← hpart] at huniv
    rcases Set.infinite_union.mp huniv with h1 | h23
    · exact Or.inl h1
    · exact Or.inr (Set.infinite_union.mp h23)
  have hlim_from_pw : ∀ (pStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (ψ : ℕ → ℕ),
      StrictMono ψ →
      (∀ x : X, Tendsto (fun k => rtc (p (φ (ψ k))) (t (φ (ψ k)))
          (hp (φ (ψ k))) (ht (φ (ψ k))) η hη x) atTop (𝓝 (rtc pStar t₀ hpStar ht₀ η hη x))) →
      Clim ∈ S := fun pStar hpStar ψ hψ_mono hpw => by
    have hcm_tend : Tendsto (fun k => Cseq (φ (ψ k))) atTop
        (𝓝 (confusionMatrixOf PX η hη hηI (rtc pStar t₀ hpStar ht₀ η hη))) := by
      have hvec : Tendsto (fun k => (Cseq (φ (ψ k))).toVec) atTop
          (𝓝 (confusionMatrixOf PX η hη hηI (rtc pStar t₀ hpStar ht₀ η hη)).toVec) := by
        rw [tendsto_pi_nhds]
        intro j
        have hdom_mul : ∀ (w : X → ℝ), Measurable w → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
            Tendsto (fun k => ∫ x, w x * rtc (p (φ (ψ k))) (t (φ (ψ k)))
                (hp (φ (ψ k))) (ht (φ (ψ k))) η hη x ∂PX) atTop
              (𝓝 (∫ x, w x * rtc pStar t₀ hpStar ht₀ η hη x ∂PX)) := fun w hw hwI =>
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => (hw.mul (rtc _ _ _ _ η hη).measurable).aestronglyMeasurable)
            (integrable_const 1)
            (fun k => ae_of_all _ fun x => by
              have hs := (rtc (p (φ (ψ k))) (t (φ (ψ k)))
                (hp (φ (ψ k))) (ht (φ (ψ k))) η hη).mem_Icc_apply x
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwI x).1 hs.1)]
              exact (mul_le_of_le_one_left hs.1 (hwI x).2).trans hs.2)
            (ae_of_all _ fun x => tendsto_const_nhds.mul (hpw x))
        have hdom_one_sub : ∀ (w : X → ℝ), Measurable w → (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) →
            Tendsto (fun k => ∫ x, w x * (1 - rtc (p (φ (ψ k))) (t (φ (ψ k)))
                (hp (φ (ψ k))) (ht (φ (ψ k))) η hη x) ∂PX) atTop
              (𝓝 (∫ x, w x * (1 - rtc pStar t₀ hpStar ht₀ η hη x) ∂PX)) := fun w hw hwI =>
          tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k =>
              (hw.mul (measurable_const.sub (rtc _ _ _ _ η hη).measurable)).aestronglyMeasurable)
            (integrable_const 1)
            (fun k => ae_of_all _ fun x => by
              have hs := (rtc (p (φ (ψ k))) (t (φ (ψ k)))
                (hp (φ (ψ k))) (ht (φ (ψ k))) η hη).mem_Icc_apply x
              have h1m : 0 ≤ 1 - rtc (p (φ (ψ k))) (t (φ (ψ k)))
                  (hp (φ (ψ k))) (ht (φ (ψ k))) η hη x := sub_nonneg.mpr hs.2
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwI x).1 h1m)]
              exact (mul_le_of_le_one_left h1m (hwI x).2).trans (sub_le_self 1 hs.1))
            (ae_of_all _ fun x => tendsto_const_nhds.mul (tendsto_const_nhds.sub (hpw x)))
        have h1η : Measurable (fun x => 1 - η x) := measurable_const.sub hη
        have h1ηI : ∀ x, 1 - η x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
          ⟨sub_nonneg.mpr (hηI x).2, sub_le_self 1 (hηI x).1⟩
        fin_cases j
        · simpa [hCeq] using hdom_one_sub _ h1η h1ηI
        · simpa [hCeq] using hdom_mul _ h1η h1ηI
        · simpa [hCeq] using hdom_one_sub η hη hηI
        · simpa [hCeq] using hdom_mul η hη hηI
      exact (ConfusionMatrix.isometry_toVec.isUniformInducing.isInducing.tendsto_nhds_iff).mpr hvec
    have heq := tendsto_nhds_unique (htend.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hcm_tend
    exact ⟨pStar, hpStar, t₀, ht₀, heq⟩
  rcases hinf with h1 | h2 | h3
  · let ψ := Nat.nth (fun k : ℕ => t (φ k) = t₀)
    have hψ_mono : StrictMono ψ := Nat.nth_strictMono h1
    have hψ_mem : ∀ k, t (φ (ψ k)) = t₀ := Nat.nth_mem_of_infinite h1
    refine hlim_from_pw p₀ hp₀ ψ hψ_mono fun x => ?_
    rcases lt_trichotomy (η x) t₀ with hlt | heq | hgt
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        simp [rtc_apply, hψ_mem k, rtcScore_of_lt hlt])
    · rw [rtc_apply, rtcScore_of_eq heq]
      refine (hp_tend.comp hψ_mono.tendsto_atTop).congr' (Eventually.of_forall fun k => ?_)
      simp [rtc_apply, hψ_mem k, rtcScore_of_eq heq]
    · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        simp [rtc_apply, hψ_mem k, rtcScore_of_gt hgt])
  · let ψ := Nat.nth (fun k : ℕ => t (φ k) < t₀)
    have hψ_mono : StrictMono ψ := Nat.nth_strictMono h2
    have hψ_mem : ∀ k, t (φ (ψ k)) < t₀ := Nat.nth_mem_of_infinite h2
    refine hlim_from_pw 1 (Set.right_mem_Icc.mpr zero_le_one) ψ hψ_mono fun x => ?_
    rcases lt_trichotomy (η x) t₀ with hlt | heq | hgt
    · have hev : ∀ᶠ k in atTop, η x < t (φ (ψ k)) :=
        (ht_tend.comp hψ_mono.tendsto_atTop).eventually_const_lt hlt
      rw [rtc_apply, rtcScore_of_lt hlt]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => by
        simp [rtc_apply, rtcScore_of_lt hk])
    · rw [rtc_apply, rtcScore_of_eq heq]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        have hk : t (φ (ψ k)) < η x := heq.symm ▸ hψ_mem k
        simp [rtc_apply, rtcScore_of_gt hk])
    · rw [rtc_apply, rtcScore_of_gt hgt]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        have hk : t (φ (ψ k)) < η x := lt_trans (hψ_mem k) hgt
        simp [rtc_apply, rtcScore_of_gt hk])
  · let ψ := Nat.nth (fun k : ℕ => t₀ < t (φ k))
    have hψ_mono : StrictMono ψ := Nat.nth_strictMono h3
    have hψ_mem : ∀ k, t₀ < t (φ (ψ k)) := Nat.nth_mem_of_infinite h3
    refine hlim_from_pw 0 (Set.left_mem_Icc.mpr zero_le_one) ψ hψ_mono fun x => ?_
    rcases lt_trichotomy (η x) t₀ with hlt | heq | hgt
    · rw [rtc_apply, rtcScore_of_lt hlt]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        have hk : η x < t (φ (ψ k)) := lt_trans hlt (hψ_mem k)
        simp [rtc_apply, rtcScore_of_lt hk])
    · rw [rtc_apply, rtcScore_of_eq heq]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        have hk : η x < t (φ (ψ k)) := heq.symm ▸ hψ_mem k
        simp [rtc_apply, rtcScore_of_lt hk])
    · have hev : ∀ᶠ k in atTop, t (φ (ψ k)) < η x :=
        (ht_tend.comp hψ_mono.tendsto_atTop).eventually_lt_const hgt
      rw [rtc_apply, rtcScore_of_gt hgt]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => by
        simp [rtc_apply, rtcScore_of_gt hk])

/-- Existence of a population RTC argmax `(p*, t*) ∈ [0, 1]²` for any continuous
`M : ConfusionMatrix → ℝ`. -/
theorem exists_rtc_population_argmax (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM_cont : Continuous M) :
    ∃ (pStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1)
      (tStar : ℝ) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1),
      ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) ≤
          M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη)) := by
  let S : Set ConfusionMatrix := { C | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), C = confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη) }
  have hne : S.Nonempty :=
    ⟨confusionMatrixOf PX η hη hηI (rtc 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ η hη),
      0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨Cmax, ⟨pStar, hpStar, tStar, htStar, rfl⟩, hmax⟩ :=
    (isCompact_rtc_confusionMatrix_range PX η hη hηI).exists_isMaxOn hne hM_cont.continuousOn
  exact ⟨pStar, hpStar, tStar, htStar, fun p hp t ht => hmax ⟨p, hp, t, ht, rfl⟩⟩

/-- For any continuous CMM `M`, there exists an RTC `(p*, t*) ∈ [0, 1]²` maximizing
`M (confusionMatrixOf PX η hη hηI s)` over all stochastic classifiers `s`. -/
theorem exists_bayes_optimal_rtc_of_continuous (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {M : ConfusionMatrix → ℝ} (hM : IsCMM M) (hM_cont : Continuous M) :
    ∃ (pStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1)
      (tStar : ℝ) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1),
      ∀ s : StochasticClassifier X,
        M (confusionMatrixOf PX η hη hηI s) ≤
          M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη)) := by
  obtain ⟨pStar, hpStar, tStar, htStar, hopt⟩ :=
    exists_rtc_population_argmax PX η hη hηI hM_cont
  refine ⟨pStar, hpStar, tStar, htStar, fun s => ?_⟩
  obtain ⟨p, hp, t, ht, hle⟩ := generalized_bayes_optimality PX η hη hηI hM s
  exact hle.trans (hopt p hp t ht)

/-- Pointwise local-Lipschitz excess-risk decomposition (`appendix.tex` Eqs.
`term:approximation_error`, `term:estimation_error_term1`, `term:estimation_error_term2`). -/
theorem cmm_error_decomposition_pointwise (PX : Measure X) [IsProbabilityMeasure PX]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat)
    (n : ℕ) (hn : 0 < n) (ω : Fin n → (X × Bool) × ℝ)
    (M : ConfusionMatrix → ℝ) (L_M : ℝ) (hL : 0 ≤ L_M)
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : ℝ) (hpHat : pHat ∈ Set.Icc (0 : ℝ) 1) (htHat : tHat ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : M (empiricalConfusionMatrix n hn (rtc pStar tStar hpStar htStar ηHat hηHat) ω) ≤
      M (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω))
    (hlip1 : |M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
        M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat))| ≤
      L_M * dist (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη))
        (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat)))
    (hlip2 : |M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat)) -
        M (empiricalConfusionMatrix n hn (rtc pStar tStar hpStar htStar ηHat hηHat) ω)| ≤
      L_M * dist (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat))
        (empiricalConfusionMatrix n hn (rtc pStar tStar hpStar htStar ηHat hηHat) ω))
    (hlip3 : |M (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω) -
        M (confusionMatrixOf PX η hη hηI (rtc pHat tHat hpHat htHat ηHat hηHat))| ≤
      L_M * dist (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω)
        (confusionMatrixOf PX η hη hηI (rtc pHat tHat hpHat htHat ηHat hηHat)))
    {C β D ε : ℝ} (hmargin : HasTsybakovMargin PX η C β tStar)
    (hD0 : 0 ≤ D) (hD : ∀ x, |η x - ηHat x| ≤ D)
    (hest1 : dist (empiricalConfusionMatrix n hn (rtc pStar tStar hpStar htStar ηHat hηHat) ω)
      (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat)) ≤ ε)
    (hest2 : dist (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω)
      (confusionMatrixOf PX η hη hηI (rtc pHat tHat hpHat htHat ηHat hηHat)) ≤ ε) :
    M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
        M (confusionMatrixOf PX η hη hηI (rtc pHat tHat hpHat htHat ηHat hηHat)) ≤
      L_M * (C * D ^ β + 2 * ε) := by
  have h1 : M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
      M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat)) ≤
      L_M * (C * D ^ β) :=
    (le_abs_self _).trans (hlip1.trans (mul_le_mul_of_nonneg_left
      (approximation_error_of_margin PX η hη hηI ηHat hηHat hpStar htStar hmargin hD0 hD) hL))
  have h2 : M (confusionMatrixOf PX η hη hηI (rtc pStar tStar hpStar htStar ηHat hηHat)) -
      M (empiricalConfusionMatrix n hn (rtc pStar tStar hpStar htStar ηHat hηHat) ω) ≤ L_M * ε :=
    (le_abs_self _).trans (hlip2.trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) hL))
  have h3 : M (empiricalConfusionMatrix n hn (rtc pHat tHat hpHat htHat ηHat hηHat) ω) -
      M (confusionMatrixOf PX η hη hηI (rtc pHat tHat hpHat htHat ηHat hηHat)) ≤ L_M * ε :=
    (le_abs_self _).trans (hlip3.trans (mul_le_mul_of_nonneg_left hest2 hL))
  linarith

/-- Local-Lipschitz high-probability excess-risk decomposition: if `M` is `L_M`-Lipschitz on
confusion matrices satisfying a predicate `Q`, every population confusion matrix satisfies `Q`,
and `E_Q` is a measurable event on which every empirical confusion matrix satisfies `Q`, then on
probability at least `1 - δ - (sampleMeasure PXY n).real E_Qᶜ` the RTC excess risk bound holds. -/
theorem cmm_error_decomposition_local (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ConfusionMatrix → ℝ) (L_M : ℝ) (hL : 0 ≤ L_M) (Q : ConfusionMatrix → Prop)
    (hlip_Q : ∀ C₁ C₂, Q C₁ → Q C₂ → |M C₁ - M C₂| ≤ L_M * dist C₁ C₂)
    (hQ_pop : ∀ s : StochasticClassifier X, Q (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s))
    (E_Q : Set (Fin n → (X × Bool) × ℝ)) (hEQ_meas : MeasurableSet E_Q)
    (hQ_emp : ∀ ω ∈ E_Q, ∀ s : StochasticClassifier X, Q (empiricalConfusionMatrix n hn s ω))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        M (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ - (sampleMeasure PXY n).real E_Qᶜ ≤ (sampleMeasure PXY n).real
      { ω | M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
          M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
            (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          L_M * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  obtain ⟨E_est, hEest_meas, hEest_prob, hEest_sub⟩ :=
    estimation_error_rtc_event PXY η hη hηI hreg ηHat hηHat n hn hδ0 hδ1
  have hX_ne : Nonempty X := by
    obtain ⟨⟨x, _⟩⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure PXY; exact ⟨x⟩
  let D := sSup (Set.range fun x => |η x - ηHat x|)
  have hbdd : BddAbove (Set.range fun x => |η x - ηHat x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_le.mpr ⟨by linarith [(hηI x).1, (hηHatI x).2],
      by linarith [(hηI x).2, (hηHatI x).1]⟩⟩
  have hD : ∀ x, |η x - ηHat x| ≤ D := fun x => le_csSup hbdd ⟨x, rfl⟩
  have hD0 : 0 ≤ D := by
    obtain ⟨x₀⟩ := hX_ne; exact (abs_nonneg _).trans (hD x₀)
  have hsub : E_est ∩ E_Q ⊆
      { ω | M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
          M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
            (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          L_M * (C * D ^ β + 2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
    intro ω ⟨hω_est, hω_Q⟩
    exact cmm_error_decomposition_pointwise (PXY.map Prod.fst) η hη hηI ηHat hηHat n hn ω M L_M hL
      pStar tStar hpStar htStar (pHat ω) (tHat ω) (hpHat ω) (htHat ω)
      (hemp_opt ω pStar hpStar tStar htStar)
      (hlip_Q _ _ (hQ_pop _) (hQ_pop _))
      (hlip_Q _ _ (hQ_pop _) (hQ_emp ω hω_Q _))
      (hlip_Q _ _ (hQ_emp ω hω_Q _) (hQ_pop _))
      hmargin hD0 hD (hEest_sub ω hω_est pStar hpStar tStar htStar)
      (hEest_sub ω hω_est (pHat ω) (hpHat ω) (tHat ω) (htHat ω))
  have hinter_prob :
      1 - δ - (sampleMeasure PXY n).real E_Qᶜ ≤ (sampleMeasure PXY n).real (E_est ∩ E_Q) := by
    have hcompl_eq : (E_est ∩ E_Q)ᶜ = E_estᶜ ∪ E_Qᶜ := Set.compl_inter E_est E_Q
    have hle : (sampleMeasure PXY n).real (E_est ∩ E_Q)ᶜ ≤
        (sampleMeasure PXY n).real E_estᶜ + (sampleMeasure PXY n).real E_Qᶜ := by
      rw [hcompl_eq]; exact measureReal_union_le E_estᶜ E_Qᶜ
    rw [measureReal_compl (hEest_meas.inter hEQ_meas), measureReal_compl hEest_meas,
      probReal_univ] at hle
    linarith
  exact hinter_prob.trans (measureReal_mono hsub)

/-- Local-Lipschitz full Bayes-optimal excess-risk decomposition: under the hypotheses of
`cmm_error_decomposition_local` plus `IsCMM M` and population RTC optimality of `(p*, t*)`, the
same excess-risk bound holds simultaneously against EVERY stochastic classifier `s`. -/
theorem cmm_bayes_error_decomposition_local (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ConfusionMatrix → ℝ) (hM : IsCMM M) (L_M : ℝ) (hL : 0 ≤ L_M)
    (Q : ConfusionMatrix → Prop)
    (hlip_Q : ∀ C₁ C₂, Q C₁ → Q C₂ → |M C₁ - M C₂| ≤ L_M * dist C₁ C₂)
    (hQ_pop : ∀ s : StochasticClassifier X, Q (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s))
    (E_Q : Set (Fin n → (X × Bool) × ℝ)) (hEQ_meas : MeasurableSet E_Q)
    (hQ_emp : ∀ ω ∈ E_Q, ∀ s : StochasticClassifier X, Q (empiricalConfusionMatrix n hn s ω))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (hpop_opt : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η hη)) ≤
        M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)))
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        M (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ - (sampleMeasure PXY n).real E_Qᶜ ≤ (sampleMeasure PXY n).real
      { ω | ∀ s : StochasticClassifier X,
          M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) -
            M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
            L_M * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
              2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  have hrtc := cmm_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    M L_M hL Q hlip_Q hQ_pop E_Q hEQ_meas hQ_emp pStar tStar hpStar htStar pHat tHat hpHat htHat
    hemp_opt hmargin
  refine hrtc.trans (measureReal_mono fun ω hω s => ?_)
  obtain ⟨p, hp, t, ht, hle⟩ := generalized_bayes_optimality (PXY.map Prod.fst) η hη hηI hM s
  have hs_le : M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) ≤
      M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) :=
    hle.trans (hpop_opt p hp t ht)
  linarith [Set.mem_ofPred_eq.mp hω]

/-- CMM error decomposition (`corr:CMM_error_decomposition` in `main.tex` and `appendix.tex`) for
globally `L_M`-Lipschitz `M`: excess risk of empirically thresholded `rtc p̂ t̂ η̂` relative to
`rtc p* t* η`. -/
theorem cmm_error_decomposition (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ConfusionMatrix → ℝ) (L_M : ℝ) (hL : 0 ≤ L_M)
    (hlip : ∀ C₁ C₂ : ConfusionMatrix, |M C₁ - M C₂| ≤ L_M * dist C₁ C₂)
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        M (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
          M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
            (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          L_M * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  have h := cmm_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    M L_M hL (fun _ => True) (fun C₁ C₂ _ _ => hlip C₁ C₂) (fun _ => trivial)
    Set.univ MeasurableSet.univ (fun _ _ _ => trivial)
    pStar tStar hpStar htStar pHat tHat hpHat htHat hemp_opt hmargin
  simpa using h

/-- Full Bayes-optimal CMM excess-risk bound (`corr:CMM_error_decomposition` combined with
`thm:generalized_bayes`): for any globally `L_M`-Lipschitz CMM `M`, with probability at least
`1 - δ` under `sampleMeasure PXY n`, simultaneously for every stochastic classifier
`s : StochasticClassifier X`,
`M (C_s) - M (C_{p̂,t̂,η̂}) ≤ L_M * (C * ‖η - η̂‖_∞ ^ β + 2 * √(8 / n * log (32 * (2n + 1) / δ)))`.
-/
theorem cmm_bayes_error_decomposition (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ConfusionMatrix → ℝ) (hM : IsCMM M) (L_M : ℝ) (hL : 0 ≤ L_M)
    (hlip : ∀ C₁ C₂ : ConfusionMatrix, |M C₁ - M C₂| ≤ L_M * dist C₁ C₂)
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (hpop_opt : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η hη)) ≤
        M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)))
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        M (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | ∀ s : StochasticClassifier X,
          M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) -
            M (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
            L_M * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
              2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  have h := cmm_bayes_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    M hM L_M hL (fun _ => True) (fun C₁ C₂ _ _ => hlip C₁ C₂) (fun _ => trivial)
    Set.univ MeasurableSet.univ (fun _ _ _ => trivial)
    pStar tStar hpStar htStar hpop_opt pHat tHat hpHat htHat hemp_opt hmargin
  simpa using h

end MarginAndErrorDecomposition

end Papers.arxiv_2107_01777
