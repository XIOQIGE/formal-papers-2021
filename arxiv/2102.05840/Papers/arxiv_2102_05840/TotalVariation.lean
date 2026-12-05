module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05840.Defs
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Total Variation Distance and Sequential Convergence on Metric Spaces

This module formalizes in Lean under standard Lean axioms the total variation distance identities,
set-supremum and continuous-function approximations, and equivalent sequential convergence
characterizations on metric spaces from Section 2 (`(eq24)` and Theorem 2.12) and Section 5 of
Liangang Ma, *Sequential convergence on the space of Borel measures* (`arXiv:2102.05840`).

## Main declarations

- **Total variation distance bridges**: `tvIntegralSup_one_eq_tvDist`,
  `tvIntegralSup_one_eq_tvDist_of_univ_eq`, `tvIntegralSup_one_le_tvDist`,
  `tvDist_le_two_mul_tvIntegralSup_one`, `tendstoTV_iff_tendsto_tvDist`,
  `tendstoTV_iff_tendsto_etvDist`, `TendstoTV.tendstoSetwise`, `TendstoTV.tendstoWeak`,
  `TendstoTV.tendstoVagueZeroAtInfty`, `TendstoTV.tendstoVague`.
- **Supremum approximations**: `sSup_measurableSet_eq_sSup_isClosed_isBounded`,
  `sSup_measurableSet_eq_sSup_isOpen_isBounded`, `sSup_isCompact_eq_sSup_measurableSet`,
  `tvIntegralSup_eq_mul_tvIntegralSup_one`, `tvIntegralSup_eq_sSup_continuous_isBounded_tsupport`.
- **Sequential TV characterizations**: `tendstoTV_tfae`, `tendstoTV_tfae_of_sigmaCompactSpace`,
  `tendstoTV_iff_tendsto_sSup_holderWith`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.05840v2`, submitted 2021-02-10, updated 2021-04-28).

- Equation `(eq24)` (`main.tex:299-303`): `tvIntegralSup_one_eq_tvDist`,
  `tvIntegralSup_one_eq_tvDist_of_univ_eq`, `tendstoTV_iff_tendsto_tvDist`,
  `tendstoTV_iff_tendsto_etvDist`.
- Mode hierarchy (`main.tex:322-326`): `TendstoTV.tendstoSetwise`, `TendstoTV.tendstoWeak`,
  `TendstoTV.tendstoVagueZeroAtInfty`, `TendstoTV.tendstoVague`.
- Lemma 5.1 (`\label{lem1}`, `main.tex:852-908`):
  `sSup_measurableSet_eq_sSup_isClosed_isBounded`, `sSup_measurableSet_eq_sSup_isOpen_isBounded`.
- Remark 5.2 (`\label{rem3}`, `main.tex:912-918`): `sSup_isCompact_eq_sSup_measurableSet`.
- Lemma 5.3 (`\label{lem2}`, `main.tex:921-950`): `tvIntegralSup_eq_mul_tvIntegralSup_one`.
- Lemma 5.4 (`\label{lem6}`, `main.tex:953-1001`):
  `tvIntegralSup_eq_sSup_continuous_isBounded_tsupport`.
- Theorem 2.12 (`\label{thm3}`, `main.tex:307-318`, `1009-1071`): `tendstoTV_tfae`.
- Corollary 5.6 (`main.tex:1089-1096`): `tendstoTV_tfae_of_sigmaCompactSpace`.
- Corollary 5.7 (`main.tex:1099-1104`): `tendstoTV_iff_tendsto_sSup_holderWith`.

## Formalization notes

See `Papers/arxiv-2102.05840/README.md` (`## Formalization Notes`) for the uniform boundedness
condition (`MemMeasurableIcc γ`) needed in Theorem 2.12 `(VII)` (`\label{thm3}`, `main.tex:316`)
and Corollary 5.7 (`main.tex:1102`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2102_05840

/-! ### 1. Total variation distance bridges and Equation (eq24) -/

section DistanceBridges
variable {X : Type*} [MeasurableSpace X]

private lemma memMeasurableIcc_zero {γ : ℝ} (hγ : 0 ≤ γ) : MemMeasurableIcc γ (0 : X → ℝ) :=
  (memMeasurableIcc_def γ 0).mpr ⟨measurable_zero, fun _ ↦ ⟨neg_nonpos.mpr hγ, hγ⟩⟩

private lemma abs_integral_sub_le_of_memMeasurableIcc {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {f : X → ℝ} (hf : MemMeasurableIcc γ f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ γ * (μ.real univ + ν.real univ) := by
  have hbound : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], |∫ x, f x ∂ρ| ≤ γ * ρ.real univ := by
    intro ρ _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm f).trans ((integral_mono
      (hf.memBoundedMeasurable.integrable ρ).norm (integrable_const γ) fun x ↦ ?_).trans_eq ?_)
    · simpa [Real.norm_eq_abs] using (memMeasurableIcc_iff_abs_le.mp hf).2 x
    · rw [integral_const, smul_eq_mul, mul_comm]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ γ * μ.real univ + γ * ν.real univ := add_le_add (hbound μ) (hbound ν)
    _ = γ * (μ.real univ + ν.real univ) := by ring

private lemma bddAbove_tvIntegral_image (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : ℝ) :
    BddAbove ((fun f : X → ℝ ↦ |∫ x, f x ∂μ - ∫ x, f x ∂ν|) '' {f | MemMeasurableIcc γ f}) := by
  refine ⟨γ * (μ.real univ + ν.real univ), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact abs_integral_sub_le_of_memMeasurableIcc hf

/-- For `0 ≤ γ`, `tvIntegralSup γ μ ν` is nonnegative. -/
theorem tvIntegralSup_nonneg (μ ν : Measure X) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ tvIntegralSup γ μ ν := by
  by_cases hbdd : BddAbove
      ((fun f : X → ℝ ↦ |∫ x, f x ∂μ - ∫ x, f x ∂ν|) '' {f | MemMeasurableIcc γ f})
  · rw [tvIntegralSup_def]
    exact le_csSup hbdd ⟨0, memMeasurableIcc_zero hγ, by simp⟩
  · rw [tvIntegralSup_def, Real.sSup_of_not_bddAbove hbdd]

/-- For finite measures and `0 ≤ γ`, `etvIntegralSup γ μ ν` equals `ENNReal.ofReal` of
`tvIntegralSup γ μ ν`. -/
theorem etvIntegralSup_eq_ofReal_tvIntegralSup (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ) :
    etvIntegralSup γ μ ν = ENNReal.ofReal (tvIntegralSup γ μ ν) := by
  classical
  have hbdd := bddAbove_tvIntegral_image μ ν γ
  have hint : ∀ f, MemMeasurableIcc γ f → Integrable f μ ∧ Integrable f ν := fun f hf ↦
    ⟨hf.memBoundedMeasurable.integrable μ, hf.memBoundedMeasurable.integrable ν⟩
  have hle_top : etvIntegralSup γ μ ν ≤ ENNReal.ofReal (γ * (μ.real univ + ν.real univ)) := by
    rw [etvIntegralSup_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hint f hf) hnot]
    exact ENNReal.ofReal_le_ofReal (abs_integral_sub_le_of_memMeasurableIcc hf)
  have hne_top : etvIntegralSup γ μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top
  refine le_antisymm ?_ ?_
  · rw [etvIntegralSup_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hint f hf) hnot, tvIntegralSup_def]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨f, hf, rfl⟩)
  · rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tvIntegralSup_def]
    refine csSup_le ⟨0, ⟨0, memMeasurableIcc_zero hγ, by simp⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hmem : ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ etvIntegralSup γ μ ν := by
      rw [etvIntegralSup_def]
      refine le_sSup ⟨f, hf, ?_⟩
      dsimp only
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hint f hf) hnot]
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hmem

/-- For finite measures and `0 ≤ γ`, `tvIntegralSup γ μ ν` is `(etvIntegralSup γ μ ν).toReal`. -/
theorem tvIntegralSup_eq_toReal_etvIntegralSup (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ) :
    tvIntegralSup γ μ ν = (etvIntegralSup γ μ ν).toReal := by
  rw [etvIntegralSup_eq_ofReal_tvIntegralSup μ ν hγ,
    ENNReal.toReal_ofReal (tvIntegralSup_nonneg μ ν hγ)]

private def signedIndicator (s : Set X) : X → ℝ :=
  s.indicator (fun _ ↦ (1 : ℝ)) + sᶜ.indicator (fun _ ↦ (-1 : ℝ))

private lemma integral_signedIndicator {ρ : Measure X} [IsFiniteMeasure ρ] {s : Set X}
    (hs : MeasurableSet s) : ∫ x, signedIndicator s x ∂ρ = ρ.real s - ρ.real sᶜ := by
  dsimp only [signedIndicator, Pi.add_apply]
  rw [integral_add ((integrable_const _).indicator hs) ((integrable_const _).indicator hs.compl),
    integral_indicator_const _ hs, integral_indicator_const _ hs.compl, smul_eq_mul, smul_eq_mul]
  ring

private lemma memMeasurableIcc_signedIndicator {s : Set X} (hs : MeasurableSet s) :
    MemMeasurableIcc 1 (signedIndicator s) := by
  rw [memMeasurableIcc_def]
  refine ⟨(measurable_const.indicator hs).add (measurable_const.indicator hs.compl), fun x ↦ ?_⟩
  dsimp only [signedIndicator, Pi.add_apply]
  by_cases hx : x ∈ s <;> simp [hx]

private lemma abs_setIntegral_sub_le_of_le {ρ₁ ρ₂ : Measure X} [IsFiniteMeasure ρ₁]
    [IsFiniteMeasure ρ₂] {s : Set X} (hle : ρ₁.restrict s ≤ ρ₂.restrict s)
    {f : X → ℝ} (hf : MemMeasurableIcc 1 f) :
    |∫ x in s, f x ∂ρ₁ - ∫ x in s, f x ∂ρ₂| ≤ ρ₂.real s - ρ₁.real s := by
  have hint1 : Integrable f (ρ₁.restrict s) := (hf.memBoundedMeasurable.integrable ρ₁).integrableOn
  have hint2 : Integrable f (ρ₂.restrict s - ρ₁.restrict s) := hf.memBoundedMeasurable.integrable _
  have hdiff : ∫ x in s, f x ∂ρ₂ - ∫ x in s, f x ∂ρ₁ =
      ∫ x, f x ∂(ρ₂.restrict s - ρ₁.restrict s) := by
    conv_lhs => rw [show ρ₂.restrict s = ρ₁.restrict s + (ρ₂.restrict s - ρ₁.restrict s) by
      rw [add_comm, Measure.sub_add_cancel_of_le hle]]
    rw [integral_add_measure hint1 hint2, add_sub_cancel_left]
  rw [abs_sub_comm, hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ((integral_mono hint2.norm (integrable_const 1)
    fun x ↦ ?_).trans_eq ?_)
  · simpa [Real.norm_eq_abs] using (memMeasurableIcc_iff_abs_le.mp hf).2 x
  · rw [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.sub_apply MeasurableSet.univ hle,
      ENNReal.toReal_sub_of_le (hle univ) (measure_ne_top _ _),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    rfl

/-- For any two finite measures `μ, ν`, `tvIntegralSup 1 μ ν` equals Mathlib's
`MeasureTheory.tvDist μ ν`. -/
theorem tvIntegralSup_one_eq_tvDist (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvIntegralSup 1 μ ν = MeasureTheory.tvDist μ ν := by
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  refine le_antisymm ?_ ?_
  · rw [tvIntegralSup_def]
    refine csSup_le ⟨0, ⟨0, memMeasurableIcc_zero zero_le_one, by simp⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    change |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ MeasureTheory.tvDist μ ν
    rw [← integral_add_compl hs.measurableSet (hf.memBoundedMeasurable.integrable μ),
      ← integral_add_compl hs.measurableSet (hf.memBoundedMeasurable.integrable ν),
      add_sub_add_comm, hs.tvDist_eq]
    refine (abs_add_le _ _).trans (add_le_add (abs_setIntegral_sub_le_of_le hs.le_on hf) ?_)
    rw [abs_sub_comm]
    exact abs_setIntegral_sub_le_of_le hs.ge_on_compl hf
  · have hval : |∫ x, signedIndicator sᶜ x ∂μ - ∫ x, signedIndicator sᶜ x ∂ν| =
        MeasureTheory.tvDist μ ν := by
      rw [integral_signedIndicator hs.measurableSet.compl,
        integral_signedIndicator hs.measurableSet.compl, compl_compl,
        show μ.real sᶜ - μ.real s - (ν.real sᶜ - ν.real s) = MeasureTheory.tvDist μ ν by
          rw [hs.tvDist_eq]; ring,
        abs_of_nonneg MeasureTheory.tvDist_nonneg]
    rw [tvIntegralSup_def, ← hval]
    exact le_csSup (bddAbove_tvIntegral_image μ ν 1)
      ⟨signedIndicator sᶜ, memMeasurableIcc_signedIndicator hs.measurableSet.compl, rfl⟩

/-- Upper bound `tvIntegralSup 1 μ ν ≤ MeasureTheory.tvDist μ ν` for general finite measures. -/
theorem tvIntegralSup_one_le_tvDist (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvIntegralSup 1 μ ν ≤ MeasureTheory.tvDist μ ν :=
  (tvIntegralSup_one_eq_tvDist μ ν).le

/-- Upper bound `MeasureTheory.tvDist μ ν ≤ 2 * tvIntegralSup 1 μ ν` for general finite measures. -/
theorem tvDist_le_two_mul_tvIntegralSup_one (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν ≤ 2 * tvIntegralSup 1 μ ν := by
  rw [tvIntegralSup_one_eq_tvDist]
  linarith [MeasureTheory.tvDist_nonneg (μ := μ) (ν := ν)]

private lemma bddAbove_measurableSet_abs_sub (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} :=
  ⟨MeasureTheory.tvDist μ ν, fun _ ⟨_, hA, hr⟩ ↦
    hr ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hA⟩

/-- For finite measures `μ, ν`, `sSup_{A measurable} |μ.real A - ν.real A| ≤ tvDist μ ν`. -/
theorem sSup_measurableSet_le_tvDist (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} ≤
      MeasureTheory.tvDist μ ν :=
  csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ fun _ ⟨_, hA, hr⟩ ↦
    hr ▸ MeasureTheory.abs_measureReal_sub_le_tvDist hA

/-- For finite measures `μ, ν`, `tvDist μ ν ≤ 2 * sSup_{A measurable} |μ.real A - ν.real A|`. -/
theorem tvDist_le_two_mul_sSup_measurableSet (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν ≤
      2 * sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} := by
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hbdd := bddAbove_measurableSet_abs_sub μ ν
  have h1 : ν.real s - μ.real s ≤
      sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} :=
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (le_csSup hbdd ⟨s, hs.measurableSet, rfl⟩))
  have h2 : μ.real sᶜ - ν.real sᶜ ≤
      sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} :=
    (le_abs_self _).trans (le_csSup hbdd ⟨sᶜ, hs.measurableSet.compl, rfl⟩)
  rw [hs.tvDist_eq]
  linarith

/-- For finite measures `μ, ν` of equal total mass (in particular probability
measures), `tvIntegralSup 1 μ ν` equals both `2 * sSup_{A measurable} |μ.real A - ν.real A|`
and `MeasureTheory.tvDist μ ν`. -/
theorem tvIntegralSup_one_eq_tvDist_of_univ_eq (μ ν : Measure X) [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    tvIntegralSup 1 μ ν =
      2 * sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} ∧
      tvIntegralSup 1 μ ν = MeasureTheory.tvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have htv := tvIntegralSup_one_eq_tvDist μ ν
  refine ⟨htv.trans (le_antisymm (tvDist_le_two_mul_sSup_measurableSet μ ν) ?_), htv⟩
  have hhalf : sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} ≤
      tvIntegralSup 1 μ ν / 2 := by
    refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    have huniv : μ.real univ = ν.real univ := by simp [Measure.real, h]
    have hμA : μ.real A + μ.real Aᶜ = μ.real univ := by
      simpa [Measure.real] using measureReal_add_measureReal_compl hA (μ := μ)
    have hνA : ν.real A + ν.real Aᶜ = ν.real univ := by
      simpa [Measure.real] using measureReal_add_measureReal_compl hA (μ := ν)
    have heq : 2 * |μ.real A - ν.real A| =
        |∫ x, signedIndicator A x ∂μ - ∫ x, signedIndicator A x ∂ν| := by
      rw [integral_signedIndicator hA, integral_signedIndicator hA,
        show (μ.real A - μ.real Aᶜ) - (ν.real A - ν.real Aᶜ) = 2 * (μ.real A - ν.real A) by
          linarith, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle := le_csSup (bddAbove_tvIntegral_image μ ν 1)
      ⟨signedIndicator A, memMeasurableIcc_signedIndicator hA, rfl⟩
    rw [tvIntegralSup_def]
    linarith
  linarith

/-- `TendstoTV ν μ` is equivalent to `MeasureTheory.tvDist (ν n) μ → 0`. -/
theorem tendstoTV_iff_tendsto_tvDist {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoTV ν μ ↔ Tendsto (fun n ↦ MeasureTheory.tvDist (ν n) μ) atTop (𝓝 0) := by
  rw [tendstoTV_def, show (fun n ↦ etvIntegralSup 1 (ν n) μ) =
      fun n ↦ ENNReal.ofReal (MeasureTheory.tvDist (ν n) μ) from funext fun n ↦ by
    rw [etvIntegralSup_eq_ofReal_tvIntegralSup (ν n) μ zero_le_one, tvIntegralSup_one_eq_tvDist]]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h⟩
  simpa only [Function.comp_def, ENNReal.toReal_ofReal MeasureTheory.tvDist_nonneg,
    ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- `TendstoTV ν μ` is equivalent to `MeasureTheory.etvDist (ν n) μ → 0`. -/
theorem tendstoTV_iff_tendsto_etvDist {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoTV ν μ ↔ Tendsto (fun n ↦ MeasureTheory.etvDist (ν n) μ) atTop (𝓝 0) := by
  rw [tendstoTV_def, show (fun n ↦ etvIntegralSup 1 (ν n) μ) =
      fun n ↦ MeasureTheory.etvDist (ν n) μ from funext fun n ↦ by
    rw [etvIntegralSup_eq_ofReal_tvIntegralSup (ν n) μ zero_le_one,
      tvIntegralSup_one_eq_tvDist, MeasureTheory.ofReal_tvDist]]

/-- Total variation convergence of finite measures implies setwise convergence. -/
theorem TendstoTV.tendstoSetwise {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] (h : TendstoTV ν μ) :
    TendstoSetwise ν μ := by
  rw [tendstoSetwise_iff_forall_measurableSet]
  intro A hA
  have htv := tendstoTV_iff_tendsto_tvDist.mp h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv
      (fun _ ↦ abs_nonneg _) (fun n ↦ MeasureTheory.abs_measureReal_sub_le_tvDist hA)

/-- Total variation convergence of finite Borel measures implies weak convergence. -/
theorem TendstoTV.tendstoWeak [TopologicalSpace X] [OpensMeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (h : TendstoTV ν μ) : TendstoWeak ν μ :=
  h.tendstoSetwise.tendstoWeak

/-- Total variation convergence of finite Borel measures implies convergence against continuous
functions vanishing at infinity. -/
theorem TendstoTV.tendstoVagueZeroAtInfty [TopologicalSpace X] [OpensMeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (h : TendstoTV ν μ) : TendstoVagueZeroAtInfty ν μ :=
  h.tendstoWeak.tendstoVagueZeroAtInfty

/-- Total variation convergence of finite Borel measures implies vague convergence. -/
theorem TendstoTV.tendstoVague [TopologicalSpace X] [OpensMeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (h : TendstoTV ν μ) : TendstoVague ν μ :=
  h.tendstoWeak.tendstoVague

end DistanceBridges

/-! ### 2. Set-supremum and continuous-function approximations -/

section Approximations
variable {X : Type*}

private lemma measureReal_sdiff_eq_sub [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {A B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A) :
    ρ.real (A \ B) = ρ.real A - ρ.real B := by
  have h := measureReal_add_measureReal_compl (μ := ρ.restrict A) hB
  simp only [Measure.real, Measure.restrict_apply hB, Measure.restrict_apply hB.compl,
    Measure.restrict_apply_univ, inter_eq_left.mpr hBA, inter_comm Bᶜ A, ← sdiff_eq] at h
  rw [Measure.real, Measure.real, Measure.real]
  linarith

private lemma abs_sub_abs_measureReal_le_of_subset [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A)
    {ε : ℝ} (hμ : μ.real (A \ B) ≤ ε) (hν : ν.real (A \ B) ≤ ε) :
    |μ.real A - ν.real A| - ε ≤ |μ.real B - ν.real B| := by
  have h1 : |(μ.real A - ν.real A) - (μ.real B - ν.real B)| =
      |μ.real (A \ B) - ν.real (A \ B)| := by
    rw [measureReal_sdiff_eq_sub hB hBA, measureReal_sdiff_eq_sub hB hBA]; ring_nf
  have h2 : |μ.real (A \ B) - ν.real (A \ B)| ≤ ε :=
    abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := A \ B)],
      by linarith [measureReal_nonneg (μ := μ) (s := A \ B)]⟩
  have h3 := abs_sub_abs_le_abs_sub (μ.real A - ν.real A) (μ.real B - ν.real B)
  linarith

private lemma bddAbove_set_abs_sub₁ [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {P : Set X → Prop} (hP : ∀ A, P A → MeasurableSet A) :
    BddAbove {r : ℝ | ∃ A : Set X, P A ∧ r = |μ.real A - ν.real A|} :=
  ⟨MeasureTheory.tvDist μ ν, fun _ ⟨A, hA, hr⟩ ↦
    hr ▸ MeasureTheory.abs_measureReal_sub_le_tvDist (hP A hA)⟩

private lemma bddAbove_set_abs_sub₂ [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {P₁ P₂ : Set X → Prop}
    (hP : ∀ A, P₁ A → P₂ A → MeasurableSet A) :
    BddAbove {r : ℝ | ∃ A : Set X, P₁ A ∧ P₂ A ∧ r = |μ.real A - ν.real A|} :=
  ⟨MeasureTheory.tvDist μ ν, fun _ ⟨A, h₁, h₂, hr⟩ ↦
    hr ▸ MeasureTheory.abs_measureReal_sub_le_tvDist (hP A h₁ h₂)⟩

private lemma exists_closedBall_compl_lt [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, μ.real (univ \ Metric.closedBall x₀ n) < ε ∧
      ν.real (univ \ Metric.closedBall x₀ n) < ε := by
  have hunion : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    exact ⟨⌊dist x x₀⌋₊ + 1, by push_cast; exact (Nat.lt_floor_add_one (dist x x₀)).le⟩
  have hmono : Monotone (fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ)) :=
    fun m n hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have htend : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
      Tendsto (fun n : ℕ ↦ ρ.real (univ \ Metric.closedBall x₀ n)) atTop (𝓝 0) := fun ρ _ ↦ by
    have ht1 : Tendsto (fun n : ℕ ↦ ρ (Metric.closedBall x₀ n)) atTop (𝓝 (ρ univ)) := by
      simpa only [Function.comp_def, hunion] using tendsto_measure_iUnion_atTop hmono
    have ht2 := (ENNReal.tendsto_toReal (measure_ne_top ρ univ)).comp ht1
    rw [show (fun n : ℕ ↦ ρ.real (univ \ Metric.closedBall x₀ n)) =
      fun n : ℕ ↦ ρ.real univ - ρ.real (Metric.closedBall x₀ (n : ℝ)) from funext fun n ↦
        measureReal_sdiff_eq_sub Metric.isClosed_closedBall.measurableSet (subset_univ _),
      ← sub_self (ρ.real univ)]
    exact tendsto_const_nhds.sub ht2
  exact (((tendsto_order.1 (htend μ)).2 ε hε).and ((tendsto_order.1 (htend ν)).2 ε hε)).exists

private lemma exists_ball_compl_lt [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, μ.real (univ \ Metric.ball x₀ n) < ε ∧
      ν.real (univ \ Metric.ball x₀ n) < ε := by
  obtain ⟨n, hμ, hν⟩ := exists_closedBall_compl_lt μ ν x₀ hε
  refine ⟨n + 1, (measureReal_mono ?_).trans_lt hμ, (measureReal_mono ?_).trans_lt hν⟩
  all_goals
    refine sdiff_subset_sdiff_right (Metric.closedBall_subset_ball ?_)
    exact_mod_cast Nat.lt_succ_self n

/-- On a metric space, the supremum of `|μ.real A - ν.real A|`
over measurable sets equals the supremum over closed bounded sets. -/
theorem sSup_measurableSet_eq_sSup_isClosed_isBounded [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} =
      sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ Bornology.IsBounded A ∧
        r = |μ.real A - ν.real A|} := by
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_measurableSet_abs_sub μ ν)
    ⟨0, ⟨∅, isClosed_empty, Bornology.isBounded_empty, by simp⟩⟩
    (fun _ ⟨A, hA, _, hr⟩ ↦ ⟨A, hA.measurableSet, hr⟩))
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices ∃ F : Set X, IsClosed F ∧ Bornology.IsBounded F ∧
      |μ.real A - ν.real A| - ε ≤ |μ.real F - ν.real F| by
    obtain ⟨F, hFc, hFb, hF⟩ := this
    have hle := le_csSup (bddAbove_set_abs_sub₂ μ ν (P₁ := IsClosed) (P₂ := Bornology.IsBounded)
      fun _ h _ ↦ h.measurableSet) ⟨F, hFc, hFb, rfl⟩
    linarith
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨x₀⟩⟩
  · rw [eq_empty_of_isEmpty A]
    exact ⟨∅, isClosed_empty, Bornology.isBounded_empty, by simp [hε.le]⟩
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨F₁, hF₁A, hF₁c, hμF₁⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ A) hδ
  obtain ⟨F₂, hF₂A, hF₂c, hνF₂⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top ν A) hδ
  obtain ⟨n, hμB, hνB⟩ := exists_closedBall_compl_lt μ ν x₀ (half_pos hε)
  let F := (F₁ ∪ F₂) ∩ Metric.closedBall x₀ n
  have hFc : IsClosed F := (hF₁c.union hF₂c).inter Metric.isClosed_closedBall
  have hsub1 : A \ F ⊆ (A \ F₁) ∪ (univ \ Metric.closedBall x₀ n) := fun x ⟨hxA, hxF⟩ ↦ by
    by_cases hxB : x ∈ Metric.closedBall x₀ n
    · exact Or.inl ⟨hxA, fun hx₁ ↦ hxF ⟨Or.inl hx₁, hxB⟩⟩
    · exact Or.inr ⟨mem_univ x, hxB⟩
  have hsub2 : A \ F ⊆ (A \ F₂) ∪ (univ \ Metric.closedBall x₀ n) := fun x ⟨hxA, hxF⟩ ↦ by
    by_cases hxB : x ∈ Metric.closedBall x₀ n
    · exact Or.inl ⟨hxA, fun hx₂ ↦ hxF ⟨Or.inr hx₂, hxB⟩⟩
    · exact Or.inr ⟨mem_univ x, hxB⟩
  have hμF₁' : μ.real (A \ F₁) ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hμF₁.le
  have hνF₂' : ν.real (A \ F₂) ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hνF₂.le
  refine ⟨F, hFc, Metric.isBounded_closedBall.subset inter_subset_right,
    abs_sub_abs_measureReal_le_of_subset hFc.measurableSet
      (inter_subset_left.trans (union_subset hF₁A hF₂A)) ?_ ?_⟩
  · exact (measureReal_mono hsub1).trans ((measureReal_union_le _ _).trans (by linarith))
  · exact (measureReal_mono hsub2).trans ((measureReal_union_le _ _).trans (by linarith))

/-- On a metric space, the supremum of `|μ.real A - ν.real A|`
over measurable sets equals the supremum over open bounded sets. -/
theorem sSup_measurableSet_eq_sSup_isOpen_isBounded [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} =
      sSup {r : ℝ | ∃ B : Set X, IsOpen B ∧ Bornology.IsBounded B ∧
        r = |μ.real B - ν.real B|} := by
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_measurableSet_abs_sub μ ν)
    ⟨0, ⟨∅, isOpen_empty, Bornology.isBounded_empty, by simp⟩⟩
    (fun _ ⟨B, hB, _, hr⟩ ↦ ⟨B, hB.measurableSet, hr⟩))
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices ∃ U : Set X, IsOpen U ∧ Bornology.IsBounded U ∧
      |μ.real A - ν.real A| - ε ≤ |μ.real U - ν.real U| by
    obtain ⟨U, hUo, hUb, hU⟩ := this
    have hle := le_csSup (bddAbove_set_abs_sub₂ μ ν (P₁ := IsOpen) (P₂ := Bornology.IsBounded)
      fun _ h _ ↦ h.measurableSet) ⟨U, hUo, hUb, rfl⟩
    linarith
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨x₀⟩⟩
  · rw [eq_empty_of_isEmpty A]
    exact ⟨∅, isOpen_empty, Bornology.isBounded_empty, by simp [hε.le]⟩
  have hδ : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨U₁, hAU₁, hU₁o, hμU₁⟩ := A.exists_isOpen_lt_add (measure_ne_top μ A) hδ
  obtain ⟨U₂, hAU₂, hU₂o, hνU₂⟩ := A.exists_isOpen_lt_add (measure_ne_top ν A) hδ
  obtain ⟨n, hμB, hνB⟩ := exists_ball_compl_lt μ ν x₀ (half_pos hε)
  let U := (U₁ ∩ U₂) ∩ Metric.ball x₀ n
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter Metric.isOpen_ball
  have hAU_sub : A \ U ⊆ univ \ Metric.ball x₀ n := fun x ⟨hxA, hxU⟩ ↦
    ⟨mem_univ x, fun hxB ↦ hxU ⟨⟨hAU₁ hxA, hAU₂ hxA⟩, hxB⟩⟩
  have hUA_sub1 : U \ A ⊆ U₁ \ A := fun x ⟨hxU, hxA⟩ ↦ ⟨hxU.1.1, hxA⟩
  have hUA_sub2 : U \ A ⊆ U₂ \ A := fun x ⟨hxU, hxA⟩ ↦ ⟨hxU.1.2, hxA⟩
  have hμU₁' : μ.real (U₁ \ A) ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
    (measure_sdiff_lt_of_lt_add hA.nullMeasurableSet hAU₁ (measure_ne_top μ A) hμU₁).le
  have hνU₂' : ν.real (U₂ \ A) ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
    (measure_sdiff_lt_of_lt_add hA.nullMeasurableSet hAU₂ (measure_ne_top ν A) hνU₂).le
  have hdiff : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
      ρ.real A - ρ.real U = ρ.real (A \ U) - ρ.real (U \ A) := fun ρ _ ↦ by
    have h1 := measureReal_sdiff_eq_sub (ρ := ρ) (hA.inter hUo.measurableSet) inter_subset_left
    have h2 := measureReal_sdiff_eq_sub (ρ := ρ) (hA.inter hUo.measurableSet) inter_subset_right
    rw [show A \ (A ∩ U) = A \ U by ext; simp] at h1
    rw [show U \ (A ∩ U) = U \ A by ext; simp] at h2
    linarith
  have herr : |(μ.real A - ν.real A) - (μ.real U - ν.real U)| ≤ ε := by
    have hμd := hdiff μ; have hνd := hdiff ν
    rw [show (μ.real A - ν.real A) - (μ.real U - ν.real U) =
      (μ.real (A \ U) - ν.real (A \ U)) - (μ.real (U \ A) - ν.real (U \ A)) by linarith]
    have h1 : |μ.real (A \ U) - ν.real (A \ U)| ≤ ε / 2 := abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_nonneg (μ := ν) (s := A \ U),
          (measureReal_mono (μ := μ) hAU_sub).trans hμB.le],
        by linarith [measureReal_nonneg (μ := μ) (s := A \ U),
          (measureReal_mono (μ := ν) hAU_sub).trans hνB.le]⟩
    have h2 : |μ.real (U \ A) - ν.real (U \ A)| ≤ ε / 2 := abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_nonneg (μ := ν) (s := U \ A),
          (measureReal_mono (μ := μ) hUA_sub1).trans hμU₁'],
        by linarith [measureReal_nonneg (μ := μ) (s := U \ A),
          (measureReal_mono (μ := ν) hUA_sub2).trans hνU₂']⟩
    exact (abs_sub _ _).trans (by linarith)
  have habs := abs_sub_abs_le_abs_sub (μ.real A - ν.real A) (μ.real U - ν.real U)
  exact ⟨U, hUo, Metric.isBounded_ball.subset inter_subset_right, by linarith⟩

/-- On a `σ`-compact metric space, the supremum of `|μ.real A - ν.real A|` over
compact sets equals the supremum over measurable sets. -/
theorem sSup_isCompact_eq_sSup_measurableSet [MetricSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ A : Set X, IsCompact A ∧ r = |μ.real A - ν.real A|} =
      sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} := by
  refine le_antisymm (csSup_le_csSup (bddAbove_measurableSet_abs_sub μ ν)
    ⟨0, ⟨∅, isCompact_empty, by simp⟩⟩ (fun _ ⟨A, hA, hr⟩ ↦ ⟨A, hA.measurableSet, hr⟩)) ?_
  rw [sSup_measurableSet_eq_sSup_isClosed_isBounded]
  refine csSup_le ⟨0, ⟨∅, isClosed_empty, Bornology.isBounded_empty, by simp⟩⟩ ?_
  rintro _ ⟨F, hFc, _, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range (n + 1), compactCovering X i
  have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun i _ ↦ isCompact_compactCovering X i
  have hC_mono : Monotone C := fun m n hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hC_union : (⋃ n : ℕ, C n) = univ := by
    rw [← iUnion_compactCovering X]
    exact subset_antisymm (iUnion_subset fun n ↦ iUnion₂_subset fun i _ ↦ subset_iUnion _ i)
      (iUnion_subset fun i ↦ subset_iUnion_of_subset i
        (subset_iUnion₂_of_subset i (Finset.mem_range.mpr (Nat.lt_succ_self i)) subset_rfl))
  have htend : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
      Tendsto (fun n : ℕ ↦ ρ.real (univ \ C n)) atTop (𝓝 0) := fun ρ _ ↦ by
    have ht1 : Tendsto (fun n : ℕ ↦ ρ (C n)) atTop (𝓝 (ρ univ)) := by
      simpa only [Function.comp_def, hC_union] using tendsto_measure_iUnion_atTop hC_mono
    rw [show (fun n : ℕ ↦ ρ.real (univ \ C n)) = fun n : ℕ ↦ ρ.real univ - ρ.real (C n) from
        funext fun n ↦ measureReal_sdiff_eq_sub (hC_comp n).measurableSet (subset_univ _),
      ← sub_self (ρ.real univ)]
    exact tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (measure_ne_top ρ univ)).comp ht1)
  obtain ⟨n, hμn, hνn⟩ :=
    (((tendsto_order.1 (htend μ)).2 ε hε).and ((tendsto_order.1 (htend ν)).2 ε hε)).exists
  have hsub : F \ (F ∩ C n) ⊆ univ \ C n := fun x ⟨hxF, hxK⟩ ↦
    ⟨mem_univ x, fun hxn ↦ hxK ⟨hxF, hxn⟩⟩
  have hK_le := abs_sub_abs_measureReal_le_of_subset ((hC_comp n).inter_left hFc).measurableSet
    inter_subset_left ((measureReal_mono hsub).trans hμn.le) ((measureReal_mono hsub).trans hνn.le)
  have hsup := le_csSup (bddAbove_set_abs_sub₁ μ ν (P := IsCompact) fun _ hA ↦ hA.measurableSet)
    ⟨F ∩ C n, (hC_comp n).inter_left hFc, rfl⟩
  linarith

/-- For `0 ≤ γ` and finite measures `μ, ν`,
`tvIntegralSup γ μ ν = γ * tvIntegralSup 1 μ ν`. -/
theorem tvIntegralSup_eq_mul_tvIntegralSup_one [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ) :
    tvIntegralSup γ μ ν = γ * tvIntegralSup 1 μ ν := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [zero_mul, tvIntegralSup_def]
    refine le_antisymm (csSup_le ⟨0, ⟨0, memMeasurableIcc_zero le_rfl, by simp⟩⟩ ?_)
      (le_csSup (bddAbove_tvIntegral_image μ ν 0) ⟨0, memMeasurableIcc_zero le_rfl, by simp⟩)
    rintro _ ⟨f, hf, rfl⟩
    have hf0 : f = 0 := funext fun x ↦ by
      have hx := (memMeasurableIcc_def 0 f).mp hf |>.2 x
      simp only [neg_zero, mem_Icc, Pi.zero_apply] at hx ⊢
      linarith [hx.1, hx.2]
    simp [hf0]
  · have hscale : ∀ {a b : ℝ} {f : X → ℝ}, 0 < a → a * b ≤ 1 → MemMeasurableIcc b f →
        MemMeasurableIcc 1 (fun x ↦ a * f x) := by
      intro a b f ha hab hf
      rw [memMeasurableIcc_iff_abs_le] at hf ⊢
      refine ⟨hf.1.const_mul a, fun x ↦ ?_⟩
      rw [abs_mul, abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left (hf.2 x) ha.le).trans hab
    rw [tvIntegralSup_def, tvIntegralSup_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ⟨0, memMeasurableIcc_zero hγ, by simp⟩⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      have heq : |∫ x, f x ∂μ - ∫ x, f x ∂ν| =
          γ * |∫ x, (γ⁻¹ * f x) ∂μ - ∫ x, (γ⁻¹ * f x) ∂ν| := by
        rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hγ_pos), ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_tvIntegral_image μ ν 1)
        ⟨fun x ↦ γ⁻¹ * f x, hscale (inv_pos.mpr hγ_pos) (inv_mul_cancel₀ hγ_pos.ne').le hf, rfl⟩)
        hγ_pos.le
    · rw [← le_div_iff₀' hγ_pos]
      refine csSup_le ⟨0, ⟨0, memMeasurableIcc_zero zero_le_one, by simp⟩⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      have hf' : MemMeasurableIcc 1 f := hf
      have hfγ : MemMeasurableIcc γ (fun x ↦ γ * f x) := by
        rw [memMeasurableIcc_iff_abs_le] at hf' ⊢
        refine ⟨hf'.1.const_mul γ, fun x ↦ ?_⟩
        rw [abs_mul, abs_of_pos hγ_pos]
        simpa using mul_le_mul_of_nonneg_left (hf'.2 x) hγ_pos.le
      rw [le_div_iff₀' hγ_pos,
        show γ * |∫ x, f x ∂μ - ∫ x, f x ∂ν| = |∫ x, (γ * f x) ∂μ - ∫ x, (γ * f x) ∂ν| by
          rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hγ_pos]]
      exact le_csSup (bddAbove_tvIntegral_image μ ν γ) ⟨fun x ↦ γ * f x, hfγ, rfl⟩

/-- On a metric space, `tvIntegralSup γ μ ν` equals the supremum over continuous
functions in `MemMeasurableIcc γ` with bounded topological support. -/
theorem tvIntegralSup_eq_sSup_continuous_isBounded_tsupport [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γ : ℝ} (hγ : 0 ≤ γ) :
    tvIntegralSup γ μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, Continuous f ∧ Bornology.IsBounded (tsupport f) ∧
        MemMeasurableIcc γ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | ∃ f : X → ℝ, Continuous f ∧ Bornology.IsBounded (tsupport f) ∧
      MemMeasurableIcc γ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
    ⟨0, continuous_zero, by simp, memMeasurableIcc_zero hγ, by simp⟩
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_tvIntegral_image μ ν γ) ⟨0, h0_mem⟩
    (fun _ ⟨f, _, _, hf, hr⟩ ↦ ⟨f, hf, hr.symm⟩))
  rw [tvIntegralSup_def]
  refine csSup_le ⟨0, ⟨0, memMeasurableIcc_zero hγ, by simp⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices ∃ h : X → ℝ, Continuous h ∧ Bornology.IsBounded (tsupport h) ∧
      MemMeasurableIcc γ h ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| - ε ≤ |∫ x, h x ∂μ - ∫ x, h x ∂ν| by
    obtain ⟨h, hhc, hhb, hhm, hh⟩ := this
    have hbdd_c : BddAbove {r : ℝ | ∃ g : X → ℝ, Continuous g ∧
        Bornology.IsBounded (tsupport g) ∧ MemMeasurableIcc γ g ∧
          r = |∫ x, g x ∂μ - ∫ x, g x ∂ν|} :=
      ⟨γ * (μ.real univ + ν.real univ), fun _ ⟨_, _, _, hg, hr⟩ ↦
        hr ▸ abs_integral_sub_le_of_memMeasurableIcc hg⟩
    have hle := le_csSup hbdd_c ⟨h, hhc, hhb, hhm, rfl⟩
    linarith
  let ρ := μ + ν
  have hint_f : ∀ τ : Measure X, [IsFiniteMeasure τ] → Integrable f τ := fun τ _ ↦
    hf.memBoundedMeasurable.integrable τ
  obtain ⟨g₀, hg₀_norm, _⟩ :=
    (memLp_one_iff_integrable.mpr (hint_f ρ)).exists_boundedContinuous_eLpNorm_sub_le
      ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  let g : X → ℝ := fun x ↦ max (-γ) (min γ (g₀ x))
  have hg_cont : Continuous g := continuous_const.max (continuous_const.min g₀.continuous)
  have hg_mem : MemMeasurableIcc γ g :=
    (memMeasurableIcc_def γ g).mpr ⟨hg_cont.measurable, fun x ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hint_g : ∀ τ : Measure X, [IsFiniteMeasure τ] → Integrable g τ := fun τ _ ↦
    hg_mem.memBoundedMeasurable.integrable τ
  have hfg_pt : ∀ x, |f x - g x| ≤ |f x - g₀ x| := fun x ↦ by
    have hx := (memMeasurableIcc_def γ f).mp hf |>.2 x
    simp only [g, mem_Icc] at hx ⊢
    rcases le_total (g₀ x) (-γ) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rcases le_total (g₀ x) γ with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
  have hfg_int : |∫ x, f x ∂μ - ∫ x, f x ∂ν| - ε / 2 ≤ |∫ x, g x ∂μ - ∫ x, g x ∂ν| := by
    have hint_g₀ : Integrable (g₀ : X → ℝ) ρ :=
      (memBoundedCont_coe g₀).memBoundedMeasurable.integrable ρ
    have hint_abs : Integrable (fun x ↦ |f x - g₀ x|) ρ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hint_f ρ).sub hint_g₀).norm
    have h_eq : ENNReal.ofReal (∫ x, |f x - g₀ x| ∂ρ) = eLpNorm (f - (g₀ : X → ℝ)) 1 ρ := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hint_f ρ).sub hint_g₀).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hint_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs (f x - g₀ x)).symm
    have hdiff_ρ : ∫ x, |f x - g x| ∂ρ ≤ ε / 2 :=
      (integral_mono ((hint_f ρ).sub (hint_g ρ)).norm ((hint_f ρ).sub hint_g₀).norm hfg_pt).trans
        ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp (h_eq.trans_le hg₀_norm))
    have hsum : ∫ x, |f x - g x| ∂μ + ∫ x, |f x - g x| ∂ν = ∫ x, |f x - g x| ∂ρ :=
      (integral_add_measure ((hint_f μ).sub (hint_g μ)).norm
        ((hint_f ν).sub (hint_g ν)).norm).symm
    have herr : ∀ τ : Measure X, [IsFiniteMeasure τ] →
        |∫ x, f x ∂τ - ∫ x, g x ∂τ| ≤ ∫ x, |f x - g x| ∂τ := fun τ _ ↦ by
      rw [← integral_sub (hint_f τ) (hint_g τ), ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have htri : |(∫ x, f x ∂μ - ∫ x, f x ∂ν) - (∫ x, g x ∂μ - ∫ x, g x ∂ν)| ≤ ε / 2 := by
      rw [show (∫ x, f x ∂μ - ∫ x, f x ∂ν) - (∫ x, g x ∂μ - ∫ x, g x ∂ν) =
        (∫ x, f x ∂μ - ∫ x, g x ∂μ) - (∫ x, f x ∂ν - ∫ x, g x ∂ν) by ring]
      exact (abs_sub _ _).trans (by linarith [herr μ, herr ν])
    have habs := abs_sub_abs_le_abs_sub (∫ x, f x ∂μ - ∫ x, f x ∂ν) (∫ x, g x ∂μ - ∫ x, g x ∂ν)
    linarith
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨x₀⟩⟩
  · exact ⟨g, hg_cont, by simp [eq_empty_of_isEmpty (tsupport g)], hg_mem, by linarith⟩
  have hδ2 : 0 < ε / (4 * (γ + 1)) := div_pos hε (by linarith)
  obtain ⟨n, hμB, hνB⟩ := exists_closedBall_compl_lt μ ν x₀ hδ2
  let B := Metric.closedBall x₀ (n : ℝ)
  let φ : X → ℝ := fun x ↦ max 0 (1 - Metric.infDist x B)
  let h : X → ℝ := fun x ↦ φ x * g x
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt B))
  have hφ_mem : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [Metric.infDist_nonneg (x := x) (s := B)])⟩
  have hh_mem : MemMeasurableIcc γ h := (memMeasurableIcc_iff_abs_le.mpr
    ⟨(hφ_cont.mul hg_cont).measurable, fun x ↦ by
      rw [abs_mul, abs_of_nonneg (hφ_mem x).1]
      exact (mul_le_mul (hφ_mem x).2 ((memMeasurableIcc_iff_abs_le.mp hg_mem).2 x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul γ)⟩)
  have hts_bdd : Bornology.IsBounded (tsupport h) := by
    have hsupp : Function.support h ⊆ Metric.closedBall x₀ ((n : ℝ) + 1) := by
      intro x hx
      have hφx : φ x ≠ 0 := fun h0 ↦ hx (by simp [h, h0])
      have hlt : Metric.infDist x B < 1 := by
        by_contra hge; push Not at hge; exact hφx (max_eq_left (by linarith))
      obtain ⟨y, hyB, hxy⟩ :=
        (Metric.infDist_lt_iff ⟨x₀, Metric.mem_closedBall_self (Nat.cast_nonneg n)⟩).mp hlt
      rw [Metric.mem_closedBall] at hyB ⊢
      exact (dist_triangle x y x₀).trans (by linarith)
    exact Metric.isBounded_closedBall.subset (closure_minimal hsupp Metric.isClosed_closedBall)
  have hgh_int : |∫ x, g x ∂μ - ∫ x, g x ∂ν| - ε / 2 ≤ |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
    have hpt : ∀ x, |g x - h x| ≤ (univ \ B).indicator (fun _ ↦ γ) x := fun x ↦ by
      by_cases hxB : x ∈ B
      · simp [h, Metric.infDist_zero_of_mem hxB, hxB, φ]
      · rw [indicator_of_mem (⟨mem_univ x, hxB⟩ : x ∈ univ \ B),
          show g x - h x = (1 - φ x) * g x by dsimp [h]; ring,
          abs_mul, abs_of_nonneg (by linarith [(hφ_mem x).2])]
        exact (mul_le_mul (by linarith [(hφ_mem x).1])
          ((memMeasurableIcc_iff_abs_le.mp hg_mem).2 x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul γ)
    have hbound : ∀ τ : Measure X, [IsFiniteMeasure τ] →
        |∫ x, g x ∂τ - ∫ x, h x ∂τ| ≤ γ * τ.real (univ \ B) := fun τ _ ↦ by
      have hB_meas : MeasurableSet (univ \ B) :=
        MeasurableSet.univ.diff Metric.isClosed_closedBall.measurableSet
      rw [← integral_sub (hint_g τ) (hh_mem.memBoundedMeasurable.integrable τ), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono ((hint_g τ).sub (hh_mem.memBoundedMeasurable.integrable τ)).norm
          ((integrable_const γ).indicator hB_meas) hpt).trans_eq ?_)
      rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
    have hmul : γ * (μ.real (univ \ B) + ν.real (univ \ B)) ≤
        (γ + 1) * (2 * (ε / (4 * (γ + 1)))) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hsimpl : (γ + 1) * (2 * (ε / (4 * (γ + 1)))) = ε / 2 := by
      field_simp [show γ + 1 ≠ 0 by linarith]; norm_num
    have htri : |(∫ x, g x ∂μ - ∫ x, g x ∂ν) - (∫ x, h x ∂μ - ∫ x, h x ∂ν)| ≤ ε / 2 := by
      rw [show (∫ x, g x ∂μ - ∫ x, g x ∂ν) - (∫ x, h x ∂μ - ∫ x, h x ∂ν) =
        (∫ x, g x ∂μ - ∫ x, h x ∂μ) - (∫ x, g x ∂ν - ∫ x, h x ∂ν) by ring]
      exact (abs_sub _ _).trans (by linarith [hbound μ, hbound ν])
    have habs := abs_sub_abs_le_abs_sub (∫ x, g x ∂μ - ∫ x, g x ∂ν) (∫ x, h x ∂μ - ∫ x, h x ∂ν)
    linarith
  exact ⟨h, hφ_cont.mul hg_cont, hts_bdd, hh_mem, by linarith⟩

end Approximations

/-! ### 3. Sequential TV convergence characterizations (Theorem 2.12, Corollaries 5.6 and 5.7) -/

section SequentialCharacterizations
variable {X : Type*}

private lemma tendsto_zero_of_sandwich {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (huv : ∀ n, u n ≤ v n)
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv hu0 huv

private lemma bddAbove_abs_integral_sub₂ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → MemMeasurableIcc γ f) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  ⟨γ * (μ.real univ + ν.real univ), fun _ ⟨f, h₁, h₂, hr⟩ ↦
    hr ▸ abs_integral_sub_le_of_memMeasurableIcc (hP f h₁ h₂)⟩

private lemma bddAbove_abs_integral_sub₃ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ P₃ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → P₃ f → MemMeasurableIcc γ f) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ P₃ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  ⟨γ * (μ.real univ + ν.real univ), fun _ ⟨f, h₁, h₂, h₃, hr⟩ ↦
    hr ▸ abs_integral_sub_le_of_memMeasurableIcc (hP f h₁ h₂ h₃)⟩

private lemma sSup_abs_integral_sub_nonneg₂ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0) :
    0 ≤ sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  le_csSup (bddAbove_abs_integral_sub₂ hP) ⟨0, h1, h2, by simp⟩

private lemma sSup_abs_integral_sub_nonneg₃ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ P₃ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → P₃ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0) (h3 : P₃ 0) :
    0 ≤ sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ P₃ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  le_csSup (bddAbove_abs_integral_sub₃ hP) ⟨0, h1, h2, h3, by simp⟩

private lemma sSup_abs_integral_sub_le_tvIntegralSup₂ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0) :
    sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} ≤
      tvIntegralSup γ μ ν := by
  rw [tvIntegralSup_def]
  refine csSup_le ⟨0, ⟨0, h1, h2, by simp⟩⟩ ?_
  rintro _ ⟨f, hf1, hf2, rfl⟩
  exact le_csSup (bddAbove_tvIntegral_image μ ν γ) ⟨f, hP f hf1 hf2, rfl⟩

private lemma sSup_abs_integral_sub_le_tvIntegralSup₃ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ P₃ : (X → ℝ) → Prop}
    (hP : ∀ f, P₁ f → P₂ f → P₃ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0) (h3 : P₃ 0) :
    sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ P₃ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} ≤
      tvIntegralSup γ μ ν := by
  rw [tvIntegralSup_def]
  refine csSup_le ⟨0, ⟨0, h1, h2, h3, by simp⟩⟩ ?_
  rintro _ ⟨f, hf1, hf2, hf3, rfl⟩
  exact le_csSup (bddAbove_tvIntegral_image μ ν γ) ⟨f, hP f hf1 hf2 hf3, rfl⟩

private lemma sSup_abs_integral_sub_le₂₂ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ Q₁ Q₂ : (X → ℝ) → Prop}
    (hQ : ∀ f, Q₁ f → Q₂ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0)
    (hPQ : ∀ f, P₁ f → P₂ f → Q₁ f ∧ Q₂ f) :
    sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} ≤
      sSup {r : ℝ | ∃ f : X → ℝ, Q₁ f ∧ Q₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  csSup_le ⟨0, ⟨0, h1, h2, by simp⟩⟩ fun _ ⟨f, hf1, hf2, hr⟩ ↦
    let ⟨hq1, hq2⟩ := hPQ f hf1 hf2; le_csSup (bddAbove_abs_integral_sub₂ hQ) ⟨f, hq1, hq2, hr⟩

private lemma sSup_abs_integral_sub_le₃₂ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ P₃ Q₁ Q₂ : (X → ℝ) → Prop}
    (hQ : ∀ f, Q₁ f → Q₂ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0) (h3 : P₃ 0)
    (hPQ : ∀ f, P₁ f → P₂ f → P₃ f → Q₁ f ∧ Q₂ f) :
    sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ P₃ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} ≤
      sSup {r : ℝ | ∃ f : X → ℝ, Q₁ f ∧ Q₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  csSup_le ⟨0, ⟨0, h1, h2, h3, by simp⟩⟩ fun _ ⟨f, hf1, hf2, hf3, hr⟩ ↦
    let ⟨hq1, hq2⟩ := hPQ f hf1 hf2 hf3
    le_csSup (bddAbove_abs_integral_sub₂ hQ) ⟨f, hq1, hq2, hr⟩

private lemma sSup_abs_integral_sub_le₂₃ [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} {P₁ P₂ Q₁ Q₂ Q₃ : (X → ℝ) → Prop}
    (hQ : ∀ f, Q₁ f → Q₂ f → Q₃ f → MemMeasurableIcc γ f) (h1 : P₁ 0) (h2 : P₂ 0)
    (hPQ : ∀ f, P₁ f → P₂ f → Q₁ f ∧ Q₂ f ∧ Q₃ f) :
    sSup {r : ℝ | ∃ f : X → ℝ, P₁ f ∧ P₂ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} ≤
      sSup {r : ℝ | ∃ f : X → ℝ, Q₁ f ∧ Q₂ f ∧ Q₃ f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
  csSup_le ⟨0, ⟨0, h1, h2, by simp⟩⟩ fun _ ⟨f, hf1, hf2, hr⟩ ↦
    let ⟨hq1, hq2, hq3⟩ := hPQ f hf1 hf2
    le_csSup (bddAbove_abs_integral_sub₃ hQ) ⟨f, hq1, hq2, hq3, hr⟩

/-- Key Lipschitz approximation bound on metric spaces: `tvDist μ ν` is at most twice the
supremum of `|∫ f ∂μ - ∫ f ∂ν|` over Lipschitz functions `f` with `MemMeasurableIcc 1 f`. -/
theorem tvDist_le_two_mul_sSup_lipschitzWith [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.tvDist μ ν ≤
      2 * sSup {r : ℝ | ∃ f : X → ℝ, (∃ C : ℝ≥0, LipschitzWith C f) ∧
        MemMeasurableIcc 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
  have hbdd_lip : BddAbove {r : ℝ | ∃ f : X → ℝ, (∃ C : ℝ≥0, LipschitzWith C f) ∧
      MemMeasurableIcc 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} :=
    bddAbove_abs_integral_sub₂ fun _ _ hf ↦ hf
  have hclosed_le :
      sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ Bornology.IsBounded A ∧ r = |μ.real A - ν.real A|} ≤
        sSup {r : ℝ | ∃ f : X → ℝ, (∃ C : ℝ≥0, LipschitzWith C f) ∧
          MemMeasurableIcc 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
    refine csSup_le ⟨0, ⟨∅, isClosed_empty, Bornology.isBounded_empty, by simp⟩⟩ ?_
    rintro _ ⟨A, hAc, _, rfl⟩
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simpa using le_csSup hbdd_lip
        ⟨0, ⟨0, LipschitzWith.const 0⟩, memMeasurableIcc_zero zero_le_one, by simp⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let f : ℕ → X → ℝ := fun k x ↦ max 0 (1 - ((k : ℝ) + 1) * Metric.infDist x A)
    have hf_lip : ∀ k : ℕ, ∃ C : ℝ≥0, LipschitzWith C (f k) := fun k ↦
      ⟨⟨(k : ℝ) + 1, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hmax : |max (1 - ((k : ℝ) + 1) * Metric.infDist x A) 0 -
            max (1 - ((k : ℝ) + 1) * Metric.infDist y A) 0| ≤
            |(1 - ((k : ℝ) + 1) * Metric.infDist x A) -
              (1 - ((k : ℝ) + 1) * Metric.infDist y A)| := abs_max_sub_max_le_abs _ _ _
        have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul x y
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at h2
        rw [Real.dist_eq]
        have h1 : |f k x - f k y| ≤ ((k : ℝ) + 1) * |Metric.infDist x A - Metric.infDist y A| := by
          rw [show (1 - ((k : ℝ) + 1) * Metric.infDist x A) -
              (1 - ((k : ℝ) + 1) * Metric.infDist y A) =
            -((k : ℝ) + 1) * (Metric.infDist x A - Metric.infDist y A) by ring,
            abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] at hmax
          simpa only [f, max_comm (0 : ℝ)] using hmax
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))⟩
    have hf_mem : ∀ k : ℕ, MemMeasurableIcc 1 (f k) := fun k ↦ by
      obtain ⟨C, hC⟩ := hf_lip k
      refine (memMeasurableIcc_def 1 (f k)).mpr ⟨hC.continuous.measurable, fun x ↦ ?_⟩
      refine ⟨by linarith [le_max_left (0 : ℝ) (1 - ((k : ℝ) + 1) * Metric.infDist x A)],
        max_le zero_le_one ?_⟩
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        (Metric.infDist_nonneg (x := x) (s := A))]
    have htend_pt : ∀ x,
        Tendsto (fun k : ℕ ↦ f k x) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
      by_cases hxA : x ∈ A
      · simp [f, Metric.infDist_zero_of_mem hxA, hxA]
      · rw [indicator_of_notMem hxA]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌊(Metric.infDist x A)⁻¹⌋₊] with k hk
        have hlt : ((⌊(Metric.infDist x A)⁻¹⌋₊ + 1 : ℕ) : ℝ) < (k + 1 : ℕ) :=
          Nat.cast_lt.mpr (Nat.add_lt_add_right hk 1)
        push_cast at hlt
        have hmul : 1 ≤ ((k : ℝ) + 1) * Metric.infDist x A :=
          (inv_le_iff_one_le_mul₀ ((hAc.notMem_iff_infDist_pos hAne).mp hxA)).mp
            ((Nat.lt_floor_add_one _).trans hlt).le
        exact (max_eq_left (by linarith)).symm
    have htend_int : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
        Tendsto (fun k : ℕ ↦ ∫ x, f k x ∂ρ) atTop (𝓝 (ρ.real A)) := fun ρ _ ↦ by
      rw [← show ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂ρ = ρ.real A by
        rw [integral_indicator_const _ hAc.measurableSet, smul_eq_mul, mul_one]]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hf_mem k).memBoundedMeasurable.1.aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall htend_pt)
      rw [Real.norm_eq_abs]
      exact (memMeasurableIcc_iff_abs_le.mp (hf_mem k)).2 x
    obtain ⟨k, hk⟩ := ((tendsto_order.1 ((htend_int μ).sub (htend_int ν)).abs).1
      (|μ.real A - ν.real A| - ε) (by linarith)).exists
    have hle_sup := le_csSup hbdd_lip ⟨f k, hf_lip k, hf_mem k, rfl⟩
    linarith
  calc MeasureTheory.tvDist μ ν
      ≤ 2 * sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧ r = |μ.real A - ν.real A|} :=
        tvDist_le_two_mul_sSup_measurableSet μ ν
    _ = 2 * sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ Bornology.IsBounded A ∧
          r = |μ.real A - ν.real A|} := by rw [sSup_measurableSet_eq_sSup_isClosed_isBounded]
    _ ≤ 2 * sSup {r : ℝ | ∃ f : X → ℝ, (∃ C : ℝ≥0, LipschitzWith C f) ∧
          MemMeasurableIcc 1 f ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by linarith

/-- For a sequence of finite Borel measures `ν` and a finite Borel measure `μ` on a
metric space `X`, the seven total-variation convergence conditions `(I)`–`(VII)` are equivalent. -/
theorem tendstoTV_tfae [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    List.TFAE [
      TendstoTV ν μ,
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ Bornology.IsBounded A ∧
        r = |(ν n).real A - μ.real A|}) atTop (𝓝 0),
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ B : Set X, IsOpen B ∧ Bornology.IsBounded B ∧
        r = |(ν n).real B - μ.real B|}) atTop (𝓝 0),
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ tvIntegralSup γ (ν n) μ) atTop (𝓝 0),
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ,
        Bornology.IsBounded (tsupport f) ∧ MemMeasurableIcc γ f ∧
          r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|}) atTop (𝓝 0),
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ, Continuous f ∧
        Bornology.IsBounded (tsupport f) ∧ MemMeasurableIcc γ f ∧
          r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|}) atTop (𝓝 0),
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ, UniformContinuous f ∧
        MemMeasurableIcc γ f ∧ r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|}) atTop (𝓝 0)
    ] := by
  have h12 : TendstoTV ν μ ↔
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ Bornology.IsBounded A ∧
        r = |(ν n).real A - μ.real A|}) atTop (𝓝 0) := by
    rw [tendstoTV_iff_tendsto_tvDist]
    simp_rw [← sSup_measurableSet_eq_sSup_isClosed_isBounded]
    refine ⟨fun h ↦ tendsto_zero_of_sandwich
        (fun n ↦ le_csSup (bddAbove_measurableSet_abs_sub (ν n) μ)
          ⟨∅, MeasurableSet.empty, by simp⟩)
        (fun n ↦ sSup_measurableSet_le_tvDist (ν n) μ) h,
      fun h ↦ tendsto_zero_of_sandwich (fun _ ↦ MeasureTheory.tvDist_nonneg)
        (fun n ↦ tvDist_le_two_mul_sSup_measurableSet (ν n) μ)
        (by simpa only [mul_zero] using h.const_mul 2)⟩
  have h13 : TendstoTV ν μ ↔
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ B : Set X, IsOpen B ∧ Bornology.IsBounded B ∧
        r = |(ν n).real B - μ.real B|}) atTop (𝓝 0) := by
    rw [h12]
    simp_rw [← sSup_measurableSet_eq_sSup_isClosed_isBounded,
      ← sSup_measurableSet_eq_sSup_isOpen_isBounded]
  have h14 : TendstoTV ν μ ↔
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ tvIntegralSup γ (ν n) μ) atTop (𝓝 0) := by
    rw [tendstoTV_iff_tendsto_tvDist]
    simp_rw [← tvIntegralSup_one_eq_tvDist]
    refine ⟨fun h γ hγ ↦ ?_, fun h ↦ by simpa using h 1 zero_le_one⟩
    rw [show (fun n ↦ tvIntegralSup γ (ν n) μ) = fun n ↦ γ * tvIntegralSup 1 (ν n) μ from
      funext fun n ↦ tvIntegralSup_eq_mul_tvIntegralSup_one (ν n) μ hγ]
    simpa only [mul_zero] using h.const_mul γ
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_have 4 → 5 := fun h γ hγ ↦ tendsto_zero_of_sandwich
    (fun _ ↦ sSup_abs_integral_sub_nonneg₂ (fun _ _ hf ↦ hf) (by simp) (memMeasurableIcc_zero hγ))
    (fun _ ↦ sSup_abs_integral_sub_le_tvIntegralSup₂ (fun _ _ hf ↦ hf) (by simp)
      (memMeasurableIcc_zero hγ)) (h γ hγ)
  tfae_have 5 → 6 := fun h γ hγ ↦ tendsto_zero_of_sandwich
    (fun _ ↦ sSup_abs_integral_sub_nonneg₃ (fun _ _ _ hf ↦ hf) continuous_zero (by simp)
      (memMeasurableIcc_zero hγ))
    (fun _ ↦ sSup_abs_integral_sub_le₃₂ (fun _ _ hf ↦ hf) continuous_zero (by simp)
      (memMeasurableIcc_zero hγ) fun _ _ htb hm ↦ ⟨htb, hm⟩) (h γ hγ)
  tfae_have 6 → 4 := fun h γ hγ ↦ by
    simpa only [tvIntegralSup_eq_sSup_continuous_isBounded_tsupport (ν _) μ hγ] using h γ hγ
  tfae_have 4 → 7 := fun h γ hγ ↦ tendsto_zero_of_sandwich
    (fun _ ↦ sSup_abs_integral_sub_nonneg₂ (fun _ _ hf ↦ hf) uniformContinuous_const
      (memMeasurableIcc_zero hγ))
    (fun _ ↦ sSup_abs_integral_sub_le_tvIntegralSup₂ (fun _ _ hf ↦ hf) uniformContinuous_const
      (memMeasurableIcc_zero hγ)) (h γ hγ)
  tfae_have 7 → 1 := fun h ↦ by
    rw [tendstoTV_iff_tendsto_tvDist]
    refine tendsto_zero_of_sandwich (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (h 1 zero_le_one).const_mul 2)
    refine (tvDist_le_two_mul_sSup_lipschitzWith (ν n) μ).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact sSup_abs_integral_sub_le₂₂ (fun _ _ hf ↦ hf) ⟨0, LipschitzWith.const 0⟩
      (memMeasurableIcc_zero zero_le_one) fun _ ⟨_, hflip⟩ hf ↦ ⟨hflip.uniformContinuous, hf⟩
  tfae_finish

/-- On a `σ`-compact metric space, total variation convergence is equivalent to
uniform convergence on compact sets and to uniform convergence on compactly supported bounded
measurable functions. -/
theorem tendstoTV_tfae_of_sigmaCompactSpace [MetricSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    List.TFAE [
      TendstoTV ν μ,
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ A : Set X, IsCompact A ∧
        r = |(ν n).real A - μ.real A|}) atTop (𝓝 0),
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ, HasCompactSupport f ∧
        MemMeasurableIcc γ f ∧ r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|}) atTop (𝓝 0)
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [tendstoTV_iff_tendsto_tvDist]
    simp_rw [sSup_isCompact_eq_sSup_measurableSet]
    refine ⟨fun h ↦ tendsto_zero_of_sandwich
        (fun n ↦ le_csSup (bddAbove_measurableSet_abs_sub (ν n) μ)
          ⟨∅, MeasurableSet.empty, by simp⟩)
        (fun n ↦ sSup_measurableSet_le_tvDist (ν n) μ) h,
      fun h ↦ tendsto_zero_of_sandwich (fun _ ↦ MeasureTheory.tvDist_nonneg)
        (fun n ↦ tvDist_le_two_mul_sSup_measurableSet (ν n) μ)
        (by simpa only [mul_zero] using h.const_mul 2)⟩
  tfae_have 1 → 3 := by
    intro h γ hγ
    have h4 : ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ tvIntegralSup γ (ν n) μ) atTop (𝓝 0) :=
      ((tendstoTV_tfae (ν := ν) (μ := μ)).out 1 4).mp h
    exact tendsto_zero_of_sandwich
      (fun _ ↦ sSup_abs_integral_sub_nonneg₂ (fun _ _ hf ↦ hf) HasCompactSupport.zero
        (memMeasurableIcc_zero hγ))
      (fun _ ↦ sSup_abs_integral_sub_le_tvIntegralSup₂ (fun _ _ hf ↦ hf) HasCompactSupport.zero
        (memMeasurableIcc_zero hγ)) (h4 γ hγ)
  tfae_have 3 → 2 := fun h ↦ by
    refine tendsto_zero_of_sandwich
      (fun n ↦ le_csSup
        (bddAbove_set_abs_sub₁ (ν n) μ (P := IsCompact) fun _ hA ↦ hA.measurableSet)
        ⟨∅, isCompact_empty, by simp⟩)
      (fun n ↦ ?_) (h 1 zero_le_one)
    refine csSup_le ⟨0, ⟨∅, isCompact_empty, by simp⟩⟩ ?_
    rintro _ ⟨K, hKc, rfl⟩
    let f : X → ℝ := K.indicator (fun _ ↦ 1)
    have hfsupp : HasCompactSupport f := by
      rw [HasCompactSupport, tsupport]
      refine hKc.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_) hKc.isClosed)
      by_contra hxK
      exact hx (indicator_of_notMem hxK _)
    have hfmem : MemMeasurableIcc 1 f :=
      (memMeasurableIcc_def 1 f).mpr ⟨measurable_const.indicator hKc.measurableSet, fun x ↦ by
        by_cases hx : x ∈ K <;> simp [f, hx]⟩
    have hint : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| = |(ν n).real K - μ.real K| := by
      simp [f, integral_indicator_const _ hKc.measurableSet]
    rw [← hint]
    exact le_csSup (bddAbove_abs_integral_sub₂ fun _ _ hf ↦ hf) ⟨f, hfsupp, hfmem, rfl⟩
  tfae_finish

/-- On a metric space, total variation convergence is equivalent to uniform
convergence on Hölder-continuous bounded functions in `MemMeasurableIcc 1`. -/
theorem tendstoTV_iff_tendsto_sSup_holderWith [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoTV ν μ ↔
      Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ, (∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f) ∧
        MemBoundedCont f ∧ MemMeasurableIcc 1 f ∧ r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|})
        atTop (𝓝 0) := by
  have h0h : ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α (0 : X → ℝ) :=
    ⟨0, 1, zero_lt_one, holderWith_one.mpr (LipschitzWith.const 0)⟩
  have h0b : MemBoundedCont (0 : X → ℝ) :=
    memBoundedCont_iff_exists_abs_le.mpr ⟨continuous_zero, 0, by simp⟩
  rw [tendstoTV_iff_tendsto_tvDist]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact tendsto_zero_of_sandwich
      (fun _ ↦ sSup_abs_integral_sub_nonneg₃ (fun _ _ _ hf ↦ hf) h0h h0b
        (memMeasurableIcc_zero zero_le_one))
      (fun _ ↦ sSup_abs_integral_sub_le_tvIntegralSup₃ (fun _ _ _ hf ↦ hf) h0h h0b
        (memMeasurableIcc_zero zero_le_one))
      (by simpa only [tvIntegralSup_one_eq_tvDist] using h)
  · refine tendsto_zero_of_sandwich (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using h.const_mul 2)
    refine (tvDist_le_two_mul_sSup_lipschitzWith (ν n) μ).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact sSup_abs_integral_sub_le₂₃ (fun _ _ _ hf ↦ hf) ⟨0, LipschitzWith.const 0⟩
      (memMeasurableIcc_zero zero_le_one) fun _ ⟨C, hflip⟩ hf ↦
        ⟨⟨C, 1, zero_lt_one, holderWith_one.mpr hflip⟩,
        memBoundedCont_iff_exists_abs_le.mpr
          ⟨hflip.continuous, 1, (memMeasurableIcc_iff_abs_le.mp hf).2⟩, hf⟩

/-- Remark 5.2 (`\label{rem3}`, `main.tex:912-918`): on a `σ`-compact metric space, the supremum of
`|μ.real A - ν.real A|` over compact sets equals the supremum over all closed sets. -/
theorem sSup_isCompact_eq_sSup_isClosed [MetricSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    sSup {r : ℝ | ∃ A : Set X, IsCompact A ∧ r = |μ.real A - ν.real A|} =
      sSup {r : ℝ | ∃ A : Set X, IsClosed A ∧ r = |μ.real A - ν.real A|} := by
  refine le_antisymm
    (csSup_le_csSup (bddAbove_set_abs_sub₁ μ ν (P := IsClosed) fun _ hA ↦ hA.measurableSet)
      ⟨0, ⟨∅, isCompact_empty, by simp⟩⟩ (fun _ ⟨A, hA, hr⟩ ↦ ⟨A, hA.isClosed, hr⟩)) ?_
  rw [sSup_isCompact_eq_sSup_measurableSet]
  exact csSup_le_csSup (bddAbove_measurableSet_abs_sub μ ν)
    ⟨0, ⟨∅, isClosed_empty, by simp⟩⟩ (fun _ ⟨A, hA, hr⟩ ↦ ⟨A, hA.measurableSet, hr⟩)

/-- Corollary 5.7 (`main.tex:1099-1104`): on a metric space, total variation convergence is
equivalent to uniform convergence over Hölder-continuous functions in `MemMeasurableIcc γ` for all
`γ ≥ 0`. -/
theorem tendstoTV_iff_forall_tendsto_sSup_holderWith [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoTV ν μ ↔
      ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ sSup {r : ℝ | ∃ f : X → ℝ,
        (∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α f) ∧ MemMeasurableIcc γ f ∧
          r = |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ|}) atTop (𝓝 0) := by
  have h0h : ∃ C α : ℝ≥0, 0 < α ∧ HolderWith C α (0 : X → ℝ) :=
    ⟨0, 1, zero_lt_one, holderWith_one.mpr (LipschitzWith.const 0)⟩
  refine ⟨fun h γ hγ ↦ ?_, fun h ↦ ?_⟩
  · have h4 : ∀ γ : ℝ, 0 ≤ γ → Tendsto (fun n ↦ tvIntegralSup γ (ν n) μ) atTop (𝓝 0) :=
      ((tendstoTV_tfae (ν := ν) (μ := μ)).out 1 4).mp h
    exact tendsto_zero_of_sandwich
      (fun _ ↦ sSup_abs_integral_sub_nonneg₂ (fun _ _ hf ↦ hf) h0h (memMeasurableIcc_zero hγ))
      (fun _ ↦ sSup_abs_integral_sub_le_tvIntegralSup₂ (fun _ _ hf ↦ hf) h0h
        (memMeasurableIcc_zero hγ))
      (h4 γ hγ)
  · rw [tendstoTV_iff_tendsto_tvDist]
    refine tendsto_zero_of_sandwich (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using (h 1 zero_le_one).const_mul 2)
    refine (tvDist_le_two_mul_sSup_lipschitzWith (ν n) μ).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact sSup_abs_integral_sub_le₂₂ (fun _ _ hf ↦ hf) ⟨0, LipschitzWith.const 0⟩
      (memMeasurableIcc_zero zero_le_one) fun _ ⟨C, hflip⟩ hf ↦
        ⟨⟨C, 1, zero_lt_one, holderWith_one.mpr hflip⟩, hf⟩

end SequentialCharacterizations

end Papers.arxiv_2102_05840
