module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.ConditionalQuantile

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Scalar-on-Function Conditional Quantile Regression (`s:uniform:mono`)

Formalizes scalar-on-function conditional quantile estimation `q_p(T(Y) | X)` from Section 2.1 of
Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`, L352–385) in both forms:

1. **Compact interval `[a, b] ⊆ ℝ`** (`ScalarQuantileCompact`): `condQuantile`, `hatCondQuantileB`,
   `hatCondQuantileGaussHilbert`, `hatCondQuantileGaussC`, monotonicity in `p`,
   `frontier_preimage_Iic_subset`, and consistency Parts (i) and (ii)
   (`tendstoInMeasure_eval_hatCondQuantile*`, `tendstoInMeasure_hatCondQuantile*`).
2. **Full real line `ℝ`** (`ScalarQuantileReal`, via `[⊥, ⊤] ⊆ EReal` with no `[a, b]` or crossing
   binders): `preimageIicEReal`, `condQuantileReal`, `hatCondQuantileRealB`,
   `hatCondQuantileRealGaussHilbert`, `hatCondQuantileRealGaussC`, monotonicity on `(0, 1)`, and
   unconditional consistency Parts (i) and (ii) (`tendstoInMeasure_eval_hatCondQuantileReal*`,
   `tendstoInMeasure_hatCondQuantileReal*`) for any `p ∈ (0, 1)`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

section ScalarQuantileCompact

/-- **Scalar-on-function conditional quantile `q_p(T(Y) | X)` on `[a, b] ⊆ ℝ`**
(Section 2.1, L352–356). -/
noncomputable def condQuantile
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (T : H₂ → ℝ) (a b p : ℝ) (ω : Ω) : ℝ :=
  xiP (fun ξ ω' ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω')) a b p ω

theorem condQuantile_def
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (T : H₂ → ℝ) (a b p : ℝ) (ω : Ω) :
    condQuantile M T a b p ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)} := by
  rw [condQuantile, xiP_def]

section BootQ
variable {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (T : H₂ → ℝ) (a b p : ℝ) (n : ℕ) (ω : Ω)

/-- Residual bootstrap conditional quantile estimator for `q_p(T(Y) | X)` on `[a, b] ⊆ ℝ`. -/
noncomputable def hatCondQuantileB : ℝ :=
  hatXiPB ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p n ω

theorem hatCondQuantileB_def :
    hatCondQuantileB ρHat X Y Xstar T a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by
  rw [hatCondQuantileB, hatXiPB_def]

omit p in
theorem monotoneOn_hatCondQuantileB (hab : a ≤ b) :
    MonotoneOn (fun q ↦ hatCondQuantileB ρHat X Y Xstar T a b q n ω)
      (Set.Iic (hatPB ρHat X Y n ω (T ⁻¹' Set.Iic b) (Xstar ω))) :=
  monotoneOn_hatXiPB ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) hab n ω
end BootQ

section GaussHilbertQ
variable {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (T : H₂ → ℝ) (a b p : ℝ) (n : ℕ) (ω : Ω)

/-- Conditional Gaussian (Hilbert `H₂`) quantile estimator for `q_p(T(Y) | X)` on `[a, b]`. -/
noncomputable def hatCondQuantileGaussHilbert : ℝ :=
  hatXiPGaussHilbert ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p n ω

theorem hatCondQuantileGaussHilbert_def :
    hatCondQuantileGaussHilbert ρHat X Y Xstar T a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussHilbert ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by
  rw [hatCondQuantileGaussHilbert, hatXiPGaussHilbert_def]

omit p in
theorem monotoneOn_hatCondQuantileGaussHilbert (hab : a ≤ b) :
    MonotoneOn (fun q ↦ hatCondQuantileGaussHilbert ρHat X Y Xstar T a b q n ω)
      (Set.Iic (hatPGaussHilbert ρHat X Y n ω (T ⁻¹' Set.Iic b) (Xstar ω))) :=
  monotoneOn_hatXiPGaussHilbert ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) hab n ω
end GaussHilbertQ

section GaussCQ
variable {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
  (Y : ℤ → Ω → C(unitInterval, ℝ)) (Xstar : Ω → H₁) (T : C(unitInterval, ℝ) → ℝ)
  (a b p : ℝ) (n : ℕ) (ω : Ω)

/-- Conditional Gaussian (`C[0, 1]`) quantile estimator for `q_p(T(Y) | X)` on `[a, b]`. -/
noncomputable def hatCondQuantileGaussC : ℝ :=
  hatXiPGaussC ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p n ω

theorem hatCondQuantileGaussC_def :
    hatCondQuantileGaussC ρHat X Y Xstar T a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussC ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by
  rw [hatCondQuantileGaussC, hatXiPGaussC_def]

omit p in
theorem monotoneOn_hatCondQuantileGaussC (hab : a ≤ b) :
    MonotoneOn (fun q ↦ hatCondQuantileGaussC ρHat X Y Xstar T a b q n ω)
      (Set.Iic (hatPGaussC ρHat X Y n ω (T ⁻¹' Set.Iic b) (Xstar ω))) :=
  monotoneOn_hatXiPGaussC ρHat X Y Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) hab n ω
end GaussCQ

private lemma iInter_Ioc_preimage_Iic {H₂ : Type*} (T : H₂ → ℝ) {b ξ : ℝ} (hξb : ξ < b) :
    (⋂ r ∈ Set.Ioc ξ b, T ⁻¹' Set.Iic r) = T ⁻¹' Set.Iic ξ := by
  ext y; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, fun h r hr ↦ h.trans hr.1.le⟩
  have hle := h (min b ((ξ + T y) / 2)) ⟨lt_min hξb (by linarith), min_le_left _ _⟩
  linarith [min_le_right b ((ξ + T y) / 2)]

/-- For continuous `T : H₂ → ℝ`, `frontier (T ⁻¹' Set.Iic ξ) ⊆ T ⁻¹' {ξ}`. -/
theorem frontier_preimage_Iic_subset
    {H₂ : Type*} [TopologicalSpace H₂] {T : H₂ → ℝ} (hT : Continuous T) (ξ : ℝ) :
    frontier (T ⁻¹' Set.Iic ξ) ⊆ T ⁻¹' {ξ} :=
  (hT.frontier_preimage_subset (Set.Iic ξ)).trans (Set.preimage_mono (frontier_Iic_subset ξ))

section CompactTheorems
variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Consistent scalar-on-function conditional quantile estimation (`boot`, Part (i), `[a, b]`).**
-/
theorem tendstoInMeasure_eval_hatCondQuantileB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
    {T : H₂ → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileB E.ρHat M.X M.Y M.Xstar T a b p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) := by
  simpa only [hatCondQuantileB] using
    tendstoInMeasure_eval_hatXiPB M E hcons hab (fun _ _ ↦ hT measurableSet_Iic)
      (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
      (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hcross

/-- **Consistent scalar-on-function conditional quantile estimation (`boot`, Part (ii), `[a, b]`).**
-/
theorem tendstoInMeasure_hatCondQuantileB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
    {T : H₂ → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P, StrictMonoOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P (hatCondQuantileB E.ρHat M.X M.Y M.Xstar T a b p) atTop
      (condQuantile M T a b p) := by
  change TendstoInMeasure P
      (hatXiPB E.ρHat M.X M.Y M.Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p) atTop
      (xiP (fun ξ ω' ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω')) a b p)
  exact tendstoInMeasure_hatXiPB M E hcons hab (fun _ _ ↦ hT measurableSet_Iic)
    (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
    (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hW_strict hcross

/-- **Consistent scalar-on-function conditional quantile (`Gauss`, Hilbert `H₂`, Part (i)).** -/
theorem tendstoInMeasure_eval_hatCondQuantileGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {T : H₂ → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileGaussHilbert E.ρHat M.X M.Y M.Xstar T a b p n ω))
        (M.Xstar ω))
      atTop (fun _ ↦ p) := by
  simpa only [hatCondQuantileGaussHilbert] using
    tendstoInMeasure_eval_hatXiPGaussHilbert M E hmean hout hcons hab
      (fun _ _ ↦ hT measurableSet_Iic)
      (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
      (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hcross

/-- **Consistent scalar-on-function conditional quantile (`Gauss`, Hilbert `H₂`, Part (ii)).** -/
theorem tendstoInMeasure_hatCondQuantileGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {T : H₂ → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P, StrictMonoOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P (hatCondQuantileGaussHilbert E.ρHat M.X M.Y M.Xstar T a b p) atTop
      (condQuantile M T a b p) := by
  change TendstoInMeasure P
      (hatXiPGaussHilbert E.ρHat M.X M.Y M.Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p) atTop
      (xiP (fun ξ ω' ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω')) a b p)
  exact tendstoInMeasure_hatXiPGaussHilbert M E hmean hout hcons hab
    (fun _ _ ↦ hT measurableSet_Iic)
    (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
    (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hW_strict hcross

/-- **Consistent scalar-on-function conditional quantile (`Gauss`, `C[0, 1]`, Part (i)).** -/
theorem tendstoInMeasure_eval_hatCondQuantileGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {T : C(unitInterval, ℝ) → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileGaussC E.ρHat M.X M.Y M.Xstar T a b p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) := by
  simpa only [hatCondQuantileGaussC] using
    tendstoInMeasure_eval_hatXiPGaussC M E hmean hout hcons hab (fun _ _ ↦ hT measurableSet_Iic)
      (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
      (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hcross

/-- **Consistent scalar-on-function conditional quantile (`Gauss`, `C[0, 1]`, Part (ii)).** -/
theorem tendstoInMeasure_hatCondQuantileGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {T : C(unitInterval, ℝ) → ℝ} (hT : Measurable T) {a b p : ℝ} (hab : a < b)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P, StrictMonoOn
      (fun ξ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic b) (M.Xstar ω)) :
    TendstoInMeasure P (hatCondQuantileGaussC E.ρHat M.X M.Y M.Xstar T a b p) atTop
      (condQuantile M T a b p) := by
  change TendstoInMeasure P
      (hatXiPGaussC E.ρHat M.X M.Y M.Xstar (fun ξ ↦ T ⁻¹' Set.Iic ξ) a b p) atTop
      (xiP (fun ξ ω' ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω')) a b p)
  exact tendstoInMeasure_hatXiPGaussC M E hmean hout hcons hab (fun _ _ ↦ hT measurableSet_Iic)
    (fun _ _ _ _ hle ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr hle))
    (fun _ hξ ↦ iInter_Ioc_preimage_Iic T hξ.2) hfront hW_cont hW_strict hcross
end CompactTheorems

end ScalarQuantileCompact

section ScalarQuantileReal

/-- Extended-real extension of `{y | T y ≤ ξ}` to `[⊥, ⊤] ⊆ EReal` (`⊥ ↦ ∅`, `⊤ ↦ Set.univ`). -/
def preimageIicEReal {H₂ : Type*} (T : H₂ → ℝ) : EReal → Set H₂
  | ⊥ => ∅
  | (x : ℝ) => T ⁻¹' Set.Iic x
  | ⊤ => Set.univ

@[simp]
theorem preimageIicEReal_bot {H₂ : Type*} (T : H₂ → ℝ) : preimageIicEReal T ⊥ = ∅ := by rfl

@[simp]
theorem preimageIicEReal_coe {H₂ : Type*} (T : H₂ → ℝ) (x : ℝ) :
    preimageIicEReal T (x : EReal) = T ⁻¹' Set.Iic x := by rfl

@[simp]
theorem preimageIicEReal_top {H₂ : Type*} (T : H₂ → ℝ) : preimageIicEReal T ⊤ = Set.univ := by rfl

theorem monotone_preimageIicEReal {H₂ : Type*} (T : H₂ → ℝ) : Monotone (preimageIicEReal T) := by
  intro a b hab
  induction a with
  | bot => simp
  | top => obtain rfl : b = ⊤ := top_unique hab; rfl
  | coe x => induction b with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe x))
    | top => simp
    | coe y => exact Set.preimage_mono (Set.Iic_subset_Iic.mpr (EReal.coe_le_coe_iff.mp hab))

theorem measurableSet_preimageIicEReal {H₂ : Type*} [MeasurableSpace H₂] {T : H₂ → ℝ}
    (hT : Measurable T) (ξ : EReal) : MeasurableSet (preimageIicEReal T ξ) := by
  induction ξ with
  | bot => exact MeasurableSet.empty
  | coe x => exact hT measurableSet_Iic
  | top => exact MeasurableSet.univ

theorem iInter_Ioc_preimageIicEReal {H₂ : Type*} (T : H₂ → ℝ) {ξ : EReal}
    (hξ : ξ ∈ Set.Ico (⊥ : EReal) ⊤) :
    (⋂ r ∈ Set.Ioc ξ ⊤, preimageIicEReal T r) = preimageIicEReal T ξ := by
  ext y
  simp only [Set.mem_iInter]
  refine ⟨fun hy ↦ ?_, fun hy r hr ↦ monotone_preimageIicEReal T hr.1.le hy⟩
  induction ξ with
  | bot =>
    have hmem : ((T y - 1 : ℝ) : EReal) ∈ Set.Ioc (⊥ : EReal) ⊤ :=
      ⟨EReal.bot_lt_coe _, le_top⟩
    have h1 := hy _ hmem
    simp only [preimageIicEReal_coe, Set.mem_preimage, Set.mem_Iic] at h1
    linarith
  | top => exact absurd hξ.2 (lt_irrefl _)
  | coe x =>
    simp only [preimageIicEReal_coe, Set.mem_preimage, Set.mem_Iic]
    by_contra hlt
    push Not at hlt
    have hmem : (((x + T y) / 2 : ℝ) : EReal) ∈ Set.Ioc (x : EReal) ⊤ :=
      ⟨EReal.coe_lt_coe_iff.mpr (by linarith), le_top⟩
    have h1 := hy _ hmem
    simp only [preimageIicEReal_coe, Set.mem_preimage, Set.mem_Iic] at h1
    linarith

/-- **Full-real-line scalar-on-function conditional quantile `q_p(T(Y) | X)`**
(Section 2.1, L352–356): `inf {ξ ∈ ℝ | p ≤ P(T(Y) ≤ ξ | X)}`. -/
noncomputable def condQuantileReal
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (T : H₂ → ℝ) (p : ℝ) (ω : Ω) : ℝ :=
  sInf {ξ : ℝ | p ≤ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)}

theorem condQuantileReal_def
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (T : H₂ → ℝ) (p : ℝ) (ω : Ω) :
    condQuantileReal M T p ω =
      sInf {ξ : ℝ | p ≤ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)} := by rfl

private lemma tendsto_measure_preimage_Iic_bot {H₂ : Type*} [MeasurableSpace H₂]
    (μ : Measure H₂) [IsFiniteMeasure μ] {T : H₂ → ℝ} (hT : Measurable T) :
    Tendsto (fun m : ℕ ↦ μ.real (T ⁻¹' Set.Iic (-(m : ℝ)))) atTop (𝓝 0) := by
  have hinter : (⋂ m : ℕ, T ⁻¹' Set.Iic (-(m : ℝ))) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    obtain ⟨m, hm⟩ := exists_nat_gt (-T y)
    exact ⟨m, by linarith⟩
  have hanti : Antitone (fun m : ℕ ↦ T ⁻¹' Set.Iic (-(m : ℝ))) := fun i j hij ↦
    Set.preimage_mono (Set.Iic_subset_Iic.mpr (neg_le_neg (Nat.cast_le.mpr hij)))
  have h0 : Tendsto (fun m : ℕ ↦ μ (T ⁻¹' Set.Iic (-(m : ℝ)))) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (hT measurableSet_Iic).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at ht
  simp_rw [Measure.real_def]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0

private lemma tendsto_measure_preimage_Iic_top {H₂ : Type*} [MeasurableSpace H₂]
    (μ : Measure H₂) [IsFiniteMeasure μ] {T : H₂ → ℝ} :
    Tendsto (fun m : ℕ ↦ μ.real (T ⁻¹' Set.Iic (m : ℝ))) atTop (𝓝 (μ.real Set.univ)) := by
  have hunion : (⋃ m : ℕ, T ⁻¹' Set.Iic (m : ℝ)) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge (T y)
  have hmono : Monotone (fun m : ℕ ↦ T ⁻¹' Set.Iic (m : ℝ)) := fun i j hij ↦
    Set.preimage_mono (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
  have h1 : Tendsto (fun m : ℕ ↦ μ (T ⁻¹' Set.Iic (m : ℝ))) atTop (𝓝 (μ Set.univ)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [hunion] at ht
  simp_rw [Measure.real_def]
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ Set.univ)).tendsto.comp h1

private lemma measureReal_preimage_Iic_crossing {H₂ : Type*} [MeasurableSpace H₂]
    (μ : Measure H₂) [IsProbabilityMeasure μ] {T : H₂ → ℝ} (hT : Measurable T)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u₀ v₀ : ℝ, u₀ < v₀ ∧ μ.real (T ⁻¹' Set.Iic u₀) < p ∧ p < μ.real (T ⁻¹' Set.Iic v₀) := by
  obtain ⟨m₁, hm₁⟩ := ((tendsto_measure_preimage_Iic_bot μ hT).eventually
    (Iio_mem_nhds hp.1)).exists
  have htop : Tendsto (fun m : ℕ ↦ μ.real (T ⁻¹' Set.Iic (m : ℝ))) atTop (𝓝 1) := by
    simpa [probReal_univ] using tendsto_measure_preimage_Iic_top μ (T := T)
  obtain ⟨m₂, hm₂⟩ := (htop.eventually (Ioi_mem_nhds hp.2)).exists
  refine ⟨-(m₁ : ℝ), max (-(m₁ : ℝ) + 1) (m₂ : ℝ),
    lt_max_of_lt_left (by linarith), hm₁, hm₂.trans_le (measureReal_mono ?_)⟩
  exact Set.preimage_mono (Set.Iic_subset_Iic.mpr (le_max_right _ _))

private lemma measureReal_preimage_Iic_bddBelow_nonempty {H₂ : Type*} [MeasurableSpace H₂]
    (μ : Measure H₂) [IsProbabilityMeasure μ] {T : H₂ → ℝ} (hT : Measurable T)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) :
    BddBelow {ξ : ℝ | p₁ ≤ μ.real (T ⁻¹' Set.Iic ξ)} ∧
      {ξ : ℝ | p₂ ≤ μ.real (T ⁻¹' Set.Iic ξ)}.Nonempty := by
  obtain ⟨m₁, hm₁⟩ := ((tendsto_measure_preimage_Iic_bot μ hT).eventually (Iio_mem_nhds hp₁)).exists
  have htop : Tendsto (fun m : ℕ ↦ μ.real (T ⁻¹' Set.Iic (m : ℝ))) atTop (𝓝 1) := by
    simpa [probReal_univ] using tendsto_measure_preimage_Iic_top μ (T := T)
  obtain ⟨m₂, hm₂⟩ := (htop.eventually (Ioi_mem_nhds hp₂)).exists
  refine ⟨⟨-(m₁ : ℝ), fun ξ hξ ↦ not_lt.mp fun hlt ↦ ?_⟩, ⟨(m₂ : ℝ), hm₂.le⟩⟩
  have hle : μ.real (T ⁻¹' Set.Iic ξ) ≤ μ.real (T ⁻¹' Set.Iic (-(m₁ : ℝ))) :=
    measureReal_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr hlt.le))
  change p₁ ≤ μ.real (T ⁻¹' Set.Iic ξ) at hξ
  linarith

section RealBootQ
variable {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (T : H₂ → ℝ)

/-- Full-real-line residual bootstrap conditional quantile estimator for `q_p(T(Y) | X)`. -/
noncomputable def hatCondQuantileRealB (p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {ξ : ℝ | p ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)}

theorem hatCondQuantileRealB_def (p : ℝ) (n : ℕ) (ω : Ω) :
    hatCondQuantileRealB ρHat X Y Xstar T p n ω =
      sInf {ξ : ℝ | p ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by rfl

theorem monotoneOn_hatCondQuantileRealB {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    MonotoneOn (fun p ↦ hatCondQuantileRealB ρHat X Y Xstar T p n ω) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  rw [hatCondQuantileRealB_def, hatCondQuantileRealB_def]
  let z : ℕ → H₂ := fun k ↦ ρHat n ω (Xstar ω) + hatEps ρHat X Y n k ω
  let S : Finset ℝ := (Finset.range n).image (fun k ↦ T (z k))
  have hSne : S.Nonempty := ⟨T (z 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)⟩
  have hbdd : BddBelow {ξ : ℝ | p₁ ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by
    refine ⟨S.min' hSne, fun ξ hξ ↦ not_lt.mp fun hlt ↦ ?_⟩
    change p₁ ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω) at hξ
    have h0 : hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω) = 0 := by
      rw [hatPB_def]
      have hsum : ∑ k ∈ Finset.range n,
          (T ⁻¹' Set.Iic ξ).indicator (fun _ ↦ (1 : ℝ)) (z k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
        have hmin := Finset.min'_le S (T (z k)) (Finset.mem_image_of_mem _ hk)
        change T (z k) ≤ ξ at hm; linarith
      rw [hsum, mul_zero]
    linarith [hp₁.1]
  have hne : {ξ : ℝ | p₂ ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)}.Nonempty := by
    refine ⟨S.max' hSne, ?_⟩
    change p₂ ≤ hatPB ρHat X Y n ω (T ⁻¹' Set.Iic (S.max' hSne)) (Xstar ω)
    rw [hatPB_def]
    have hsum : ∑ k ∈ Finset.range n,
        (T ⁻¹' Set.Iic (S.max' hSne)).indicator (fun _ ↦ (1 : ℝ)) (z k) = n := by
      have h1 : ∀ k ∈ Finset.range n,
          (T ⁻¹' Set.Iic (S.max' hSne)).indicator (fun _ ↦ (1 : ℝ)) (z k) = 1 := fun k hk ↦
        Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_Iic.mpr
          (Finset.le_max' S (T (z k)) (Finset.mem_image_of_mem _ hk)))) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, inv_mul_cancel₀ hn0]
    exact hp₂.2.le
  exact csInf_le_csInf hbdd hne fun ξ hξ ↦ hp.trans hξ
end RealBootQ

section RealGaussHilbertQ
variable {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (T : H₂ → ℝ)

/-- Full-real-line conditional Gaussian (Hilbert `H₂`) quantile estimator for `q_p(T(Y) | X)`. -/
noncomputable def hatCondQuantileRealGaussHilbert (p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {ξ : ℝ | p ≤ hatPGaussHilbert ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)}

theorem hatCondQuantileRealGaussHilbert_def (p : ℝ) (n : ℕ) (ω : Ω) :
    hatCondQuantileRealGaussHilbert ρHat X Y Xstar T p n ω =
      sInf {ξ : ℝ | p ≤ hatPGaussHilbert ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by rfl

theorem monotoneOn_hatCondQuantileRealGaussHilbert (hT : Measurable T) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatCondQuantileRealGaussHilbert ρHat X Y Xstar T p n ω)
      (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  simp_rw [hatCondQuantileRealGaussHilbert_def, hatPGaussHilbert_def]
  obtain ⟨hbdd, hne⟩ := measureReal_preimage_Iic_bddBelow_nonempty
    (gaussPredLawHilbert ρHat X Y n ω (Xstar ω)) hT hp₁.1 hp₂.2
  exact csInf_le_csInf hbdd hne fun ξ hξ ↦ hp.trans hξ
end RealGaussHilbertQ

section RealGaussCQ
variable {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
  (Y : ℤ → Ω → C(unitInterval, ℝ)) (Xstar : Ω → H₁) (T : C(unitInterval, ℝ) → ℝ)

/-- Full-real-line conditional Gaussian (`C[0, 1]`) quantile estimator for `q_p(T(Y) | X)`. -/
noncomputable def hatCondQuantileRealGaussC (p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {ξ : ℝ | p ≤ hatPGaussC ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)}

theorem hatCondQuantileRealGaussC_def (p : ℝ) (n : ℕ) (ω : Ω) :
    hatCondQuantileRealGaussC ρHat X Y Xstar T p n ω =
      sInf {ξ : ℝ | p ≤ hatPGaussC ρHat X Y n ω (T ⁻¹' Set.Iic ξ) (Xstar ω)} := by rfl

theorem monotoneOn_hatCondQuantileRealGaussC (hT : Measurable T) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatCondQuantileRealGaussC ρHat X Y Xstar T p n ω) (Set.Ioo 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  dsimp only
  simp_rw [hatCondQuantileRealGaussC_def, hatPGaussC_def]
  obtain ⟨hbdd, hne⟩ := measureReal_preimage_Iic_bddBelow_nonempty
    (gaussPredLawC ρHat X Y n ω (Xstar ω)) hT hp₁.1 hp₂.2
  exact csInf_le_csInf hbdd hne fun ξ hξ ↦ hp.trans hξ
end RealGaussCQ

private lemma sInf_Icc_bot_top_EReal_eq_coe
    {f : EReal → ℝ} (hf_mono : Monotone f) {u₀ v₀ p : ℝ}
    (hfu : f (u₀ : EReal) < p) (hfv : p < f (v₀ : EReal)) :
    sInf {ξ ∈ Set.Icc (⊥ : EReal) ⊤ | p ≤ f ξ} =
      ((sInf {x : ℝ | p ≤ f (x : EReal)} : ℝ) : EReal) := by
  let S : Set EReal := {ξ ∈ Set.Icc (⊥ : EReal) ⊤ | p ≤ f ξ}
  let S' : Set ℝ := {x : ℝ | p ≤ f (x : EReal)}
  have hS'_ne : S'.Nonempty := ⟨v₀, hfv.le⟩
  have hS'_bdd : BddBelow S' := ⟨u₀, fun x hx ↦ not_lt.mp fun hlt ↦ by
    have := hf_mono (EReal.coe_le_coe_iff.mpr hlt.le)
    linarith [show p ≤ f (x : EReal) from hx]⟩
  have hu_le : ∀ ξ ∈ S, (u₀ : EReal) ≤ ξ := fun ξ hξ ↦ not_lt.mp fun hlt ↦ by
    have := hf_mono hlt.le
    linarith [hξ.2]
  have hle_coe : ((sInf S' : ℝ) : EReal) ≤ sInf S := le_sInf fun ξ hξ ↦ by
    induction ξ with
    | bot => exact absurd (hu_le ⊥ hξ) (not_le_of_gt (EReal.bot_lt_coe u₀))
    | top => exact le_top
    | coe x => exact EReal.coe_le_coe_iff.mpr (csInf_le hS'_bdd hξ.2)
  have hS_le : sInf S ≤ (v₀ : EReal) := sInf_le ⟨⟨bot_le, le_top⟩, hfv.le⟩
  have hnb : sInf S ≠ ⊥ :=
    ne_of_gt (bot_le.trans_lt ((EReal.bot_lt_coe (sInf S')).trans_le hle_coe))
  have hnt : sInf S ≠ ⊤ := ne_of_lt (hS_le.trans_lt (EReal.coe_lt_top v₀))
  have hcoe_le : sInf S ≤ ((sInf S' : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff]
    refine le_csInf hS'_ne fun x hx ↦ EReal.coe_le_coe_iff.mp ?_
    rw [EReal.coe_toReal hnt hnb]
    exact sInf_le ⟨⟨bot_le, le_top⟩, hx⟩
  exact le_antisymm hcoe_le hle_coe

private lemma hatPB_preimageIicEReal_crossing
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
    (T : H₂ → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∃ u₀ v₀ : ℝ,
      hatPB ρHat X Y n ω (preimageIicEReal T (u₀ : EReal)) (Xstar ω) < p ∧
      p < hatPB ρHat X Y n ω (preimageIicEReal T (v₀ : EReal)) (Xstar ω) := by
  let z : ℕ → H₂ := fun k ↦ ρHat n ω (Xstar ω) + hatEps ρHat X Y n k ω
  let S : Finset ℝ := (Finset.range n).image (fun k ↦ T (z k))
  have hSne : S.Nonempty := ⟨T (z 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)⟩
  refine ⟨S.min' hSne - 1, S.max' hSne + 1, ?_, ?_⟩
  · rw [preimageIicEReal_coe, hatPB_def]
    have hsum : ∑ k ∈ Finset.range n,
        (T ⁻¹' Set.Iic (S.min' hSne - 1)).indicator (fun _ ↦ (1 : ℝ)) (z k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _
      have hmin := Finset.min'_le S (T (z k)) (Finset.mem_image_of_mem _ hk)
      change T (z k) ≤ S.min' hSne - 1 at hm; linarith
    rw [hsum, mul_zero]; exact hp.1
  · rw [preimageIicEReal_coe, hatPB_def]
    have hsum : ∑ k ∈ Finset.range n,
        (T ⁻¹' Set.Iic (S.max' hSne + 1)).indicator (fun _ ↦ (1 : ℝ)) (z k) = n := by
      have h1 : ∀ k ∈ Finset.range n,
          (T ⁻¹' Set.Iic (S.max' hSne + 1)).indicator (fun _ ↦ (1 : ℝ)) (z k) = 1 := fun k hk ↦
        Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_Iic.mpr
          ((Finset.le_max' S (T (z k)) (Finset.mem_image_of_mem _ hk)).trans
            (by linarith)))) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, inv_mul_cancel₀ hn0]; exact hp.2

private lemma continuousOn_measureReal_preimageIicEReal
    {H₂ : Type*} [MeasurableSpace H₂] (μ : Measure H₂) [IsProbabilityMeasure μ]
    {T : H₂ → ℝ} (hT : Measurable T)
    (hcont : Continuous (fun ξ : ℝ ↦ μ.real (T ⁻¹' Set.Iic ξ))) :
    ContinuousOn (fun ξ : EReal ↦ μ.real (preimageIicEReal T ξ)) (Set.Icc ⊥ ⊤) := by
  refine continuousOn_Icc_EReal_of_real_continuousOn bot_lt_top hcont.continuousOn ?_ ?_
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m, hm⟩ := ((tendsto_measure_preimage_Iic_bot μ hT).eventually (Iio_mem_nhds hε)).exists
    refine Filter.mem_of_superset (Filter.preimage_mem_comap
      (nhdsWithin_le_nhds (Iio_mem_nhds (EReal.bot_lt_coe (-(m : ℝ)))))) fun x hx ↦ ?_
    have hle : μ.real (T ⁻¹' Set.Iic x) ≤ μ.real (T ⁻¹' Set.Iic (-(m : ℝ))) :=
      measureReal_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr
        (EReal.coe_lt_coe_iff.mp hx).le))
    change dist (μ.real (preimageIicEReal T (x : EReal))) (μ.real (preimageIicEReal T ⊥)) < ε
    rw [preimageIicEReal_bot, measureReal_empty, preimageIicEReal_coe, Real.dist_eq, sub_zero,
      abs_of_nonneg measureReal_nonneg]
    exact hle.trans_lt hm
  · rw [Metric.tendsto_nhds]; intro ε hε
    have htop : Tendsto (fun m : ℕ ↦ μ.real (T ⁻¹' Set.Iic (m : ℝ))) atTop (𝓝 1) := by
      simpa [probReal_univ] using tendsto_measure_preimage_Iic_top μ (T := T)
    obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).exists
    refine Filter.mem_of_superset (Filter.preimage_mem_comap
      (nhdsWithin_le_nhds (Ioi_mem_nhds (EReal.coe_lt_top (m : ℝ))))) fun x hx ↦ ?_
    have hle : μ.real (T ⁻¹' Set.Iic (m : ℝ)) ≤ μ.real (T ⁻¹' Set.Iic x) :=
      measureReal_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr
        (EReal.coe_lt_coe_iff.mp hx).le))
    have hle1 : μ.real (T ⁻¹' Set.Iic x) ≤ 1 :=
      (measureReal_mono (μ := μ) (Set.subset_univ (T ⁻¹' Set.Iic x))).trans_eq probReal_univ
    change dist (μ.real (preimageIicEReal T (x : EReal))) (μ.real (preimageIicEReal T ⊤)) < ε
    rw [preimageIicEReal_top, probReal_univ, preimageIicEReal_coe, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith

private lemma strictMonoOn_measureReal_preimageIicEReal
    {H₂ : Type*} [MeasurableSpace H₂] (μ : Measure H₂) [IsProbabilityMeasure μ]
    {T : H₂ → ℝ} (hstrict : StrictMono (fun ξ : ℝ ↦ μ.real (T ⁻¹' Set.Iic ξ))) :
    StrictMonoOn (fun ξ : EReal ↦ μ.real (preimageIicEReal T ξ)) (Set.Icc ⊥ ⊤) := by
  intro a _ b _ hab
  dsimp only
  induction a with
  | bot => induction b with
    | bot => exact absurd hab (lt_irrefl _)
    | top => simp [preimageIicEReal_bot, preimageIicEReal_top]
    | coe y =>
      rw [preimageIicEReal_bot, measureReal_empty, preimageIicEReal_coe]
      exact lt_of_le_of_lt measureReal_nonneg (hstrict (by linarith : y - 1 < y))
  | top => exact absurd hab (not_lt_of_ge le_top)
  | coe x => induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | top =>
      rw [preimageIicEReal_coe, preimageIicEReal_top, probReal_univ]
      have hle1 : μ.real (T ⁻¹' Set.Iic (x + 1)) ≤ 1 :=
        (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq probReal_univ
      exact lt_of_lt_of_le (hstrict (by linarith : x < x + 1)) hle1
    | coe y => exact hstrict (EReal.coe_lt_coe_iff.mp hab)

private lemma tendstoInMeasure_congr_eventually
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [EDist E]
    {f f' : ℕ → Ω → E} {g g' : Ω → E}
    (hf : ∀ᶠ n in atTop, ∀ ω, f n ω = f' n ω) (hg : ∀ ω, g ω = g' ω)
    (ht : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P f' atTop g' := by
  intro ε hε
  refine (ht ε hε).congr' (hf.mono fun n hn ↦ congrArg P ?_)
  ext ω; simp [hn ω, hg ω]

section RealTheorems
variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma condProb_preimageIicEReal_eq_coe
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {T : H₂ → ℝ} (hT : Measurable T)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
    xiPEReal (fun ξ ω' ↦ condProb M.Ystar M.Xstar P (preimageIicEReal T ξ) (M.Xstar ω'))
      ⊥ ⊤ p ω = (condQuantileReal M T p ω : EReal) := by
  obtain ⟨u₀, v₀, _, hfu, hfv⟩ := measureReal_preimage_Iic_crossing
    (ProbabilityTheory.condDistrib M.Ystar M.Xstar P (M.Xstar ω)) hT hp
  rw [xiPEReal_def, condQuantileReal_def]
  simpa only [preimageIicEReal_coe] using sInf_Icc_bot_top_EReal_eq_coe
    (f := fun ξ ↦ condProb M.Ystar M.Xstar P (preimageIicEReal T ξ) (M.Xstar ω))
    (fun a b hab ↦ show condProb M.Ystar M.Xstar P (preimageIicEReal T a) (M.Xstar ω) ≤
        condProb M.Ystar M.Xstar P (preimageIicEReal T b) (M.Xstar ω) by
      rw [condProb_def, condProb_def]; exact measureReal_mono (monotone_preimageIicEReal T hab))
    (by simpa only [condProb_def, preimageIicEReal_coe] using hfu)
    (by simpa only [condProb_def, preimageIicEReal_coe] using hfv)

private lemma condProb_preimageIicEReal_continuous
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {T : H₂ → ℝ} (hT : Measurable T)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    ∀ᵐ ω ∂P, ContinuousOn
      (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (preimageIicEReal T ξ) (M.Xstar ω))
      (Set.Icc ⊥ ⊤) :=
  hW_cont.mono fun ω hc ↦ by
    simpa only [condProb_def] using continuousOn_measureReal_preimageIicEReal
      (ProbabilityTheory.condDistrib M.Ystar M.Xstar P (M.Xstar ω)) hT
      (by simpa only [condProb_def] using hc)

private lemma condProb_preimageIicEReal_cross
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (T : H₂ → ℝ) :
    ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (preimageIicEReal T ⊥) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (preimageIicEReal T ⊤) (M.Xstar ω) :=
  Eventually.of_forall fun ω ↦ by
    simp only [condProb_def, preimageIicEReal_bot, measureReal_empty, preimageIicEReal_top,
      probReal_univ]
    exact ⟨hp.1, hp.2⟩

omit [IsProbabilityMeasure P] in
private lemma frontier_preimageIicEReal_null
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (T : H₂ → ℝ)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0) :
    ∀ ξ ∈ Set.Icc (⊥ : EReal) ⊤,
      P {ω | M.Ystar ω ∈ frontier (preimageIicEReal T ξ)} = 0 := fun ξ _ ↦ by
  induction ξ with
  | bot => simp [preimageIicEReal_bot]
  | top => simp [preimageIicEReal_top]
  | coe x => simpa only [preimageIicEReal_coe] using hfront x

private lemma hatXiPEReal_preimageIicEReal_eq_coe
    {H₂ Ω : Type*} {T : H₂ → ℝ} {p : ℝ} {hatP : ℕ → Ω → Set H₂ → ℝ}
    (hmono : ∀ n ω {A B : Set H₂}, A ⊆ B → hatP n ω A ≤ hatP n ω B) {n : ℕ} {ω : Ω}
    (hcr : ∃ u₀ v₀ : ℝ, hatP n ω (T ⁻¹' Set.Iic u₀) < p ∧ p < hatP n ω (T ⁻¹' Set.Iic v₀)) :
    hatXiPEReal (fun n ω ξ ↦ hatP n ω (preimageIicEReal T ξ)) ⊥ ⊤ p n ω =
      ((sInf {ξ : ℝ | p ≤ hatP n ω (T ⁻¹' Set.Iic ξ)} : ℝ) : EReal) := by
  obtain ⟨u₀, v₀, hfu, hfv⟩ := hcr
  rw [hatXiPEReal_def]
  simpa only [preimageIicEReal_coe] using sInf_Icc_bot_top_EReal_eq_coe
    (f := fun ξ ↦ hatP n ω (preimageIicEReal T ξ))
    (fun a b hab ↦ hmono n ω (monotone_preimageIicEReal T hab))
    (by simpa only [preimageIicEReal_coe] using hfu)
    (by simpa only [preimageIicEReal_coe] using hfv)

private lemma tendstoInMeasure_eval_hatCondQuantileReal_of_hatP
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {T : H₂ → ℝ} (hT : Measurable T)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    {hatP : ℕ → Ω → Set H₂ → ℝ} {hatQ : ℕ → Ω → ℝ}
    (hmono : ∀ n ω {A B : Set H₂}, A ⊆ B → hatP n ω A ≤ hatP n ω B)
    (hrc : ∀ n ω, ∀ ξ ∈ Set.Ico (⊥ : EReal) ⊤,
      ContinuousWithinAt (fun x ↦ hatP n ω (preimageIicEReal T x)) (Set.Ici ξ) ξ)
    (htend : ∀ ξ ∈ Set.Icc (⊥ : EReal) ⊤,
      TendstoInMeasure P (fun n ω ↦ hatP n ω (preimageIicEReal T ξ)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P (preimageIicEReal T ξ) (M.Xstar ω)))
    (hcross : ∀ᶠ n in atTop, ∀ ω,
      ∃ u₀ v₀ : ℝ, hatP n ω (T ⁻¹' Set.Iic u₀) < p ∧ p < hatP n ω (T ⁻¹' Set.Iic v₀))
    (hQ : ∀ n ω, hatQ n ω = sInf {ξ : ℝ | p ≤ hatP n ω (T ⁻¹' Set.Iic ξ)}) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic (hatQ n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) := by
  have ht := tendstoInMeasure_eval_hatXiPEReal M bot_lt_top (A := preimageIicEReal T)
    (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
    (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
    (fun n ω _ h₁ _ h₂ hle ↦ hmono n ω (monotone_preimageIicEReal T hle)) hrc
    (condProb_preimageIicEReal_continuous M hT hW_cont)
    (condProb_preimageIicEReal_cross M hp T) htend
  refine tendstoInMeasure_congr_eventually (hcross.mono fun n hn ω ↦ ?_) (fun _ ↦ rfl) ht
  rw [hatXiPEReal_preimageIicEReal_eq_coe hmono (hn ω), ← hQ n ω, preimageIicEReal_coe]

private lemma tendstoInMeasure_hatCondQuantileReal_of_hatP
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {T : H₂ → ℝ} (hT : Measurable T)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMono (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    {hatP : ℕ → Ω → Set H₂ → ℝ} {hatQ : ℕ → Ω → ℝ}
    (hmono : ∀ n ω {A B : Set H₂}, A ⊆ B → hatP n ω A ≤ hatP n ω B)
    (hrc : ∀ n ω, ∀ ξ ∈ Set.Ico (⊥ : EReal) ⊤,
      ContinuousWithinAt (fun x ↦ hatP n ω (preimageIicEReal T x)) (Set.Ici ξ) ξ)
    (htend : ∀ ξ ∈ Set.Icc (⊥ : EReal) ⊤,
      TendstoInMeasure P (fun n ω ↦ hatP n ω (preimageIicEReal T ξ)) atTop
        (fun ω ↦ condProb M.Ystar M.Xstar P (preimageIicEReal T ξ) (M.Xstar ω)))
    (hcross : ∀ᶠ n in atTop, ∀ ω,
      ∃ u₀ v₀ : ℝ, hatP n ω (T ⁻¹' Set.Iic u₀) < p ∧ p < hatP n ω (T ⁻¹' Set.Iic v₀))
    (hQ : ∀ n ω, hatQ n ω = sInf {ξ : ℝ | p ≤ hatP n ω (T ⁻¹' Set.Iic ξ)}) :
    TendstoInMeasure P hatQ atTop (condQuantileReal M T p) := by
  have ht := tendstoInMeasure_toReal_of_ereal <|
    tendstoInMeasure_hatXiPEReal M bot_lt_top (A := preimageIicEReal T)
      (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun n ω _ h₁ _ h₂ hle ↦ hmono n ω (monotone_preimageIicEReal T hle)) hrc
      (condProb_preimageIicEReal_continuous M hT hW_cont)
      (hW_strict.mono fun ω hs ↦ by
        simpa only [condProb_def] using strictMonoOn_measureReal_preimageIicEReal
          (ProbabilityTheory.condDistrib M.Ystar M.Xstar P (M.Xstar ω))
          (by simpa only [condProb_def] using hs))
      (condProb_preimageIicEReal_cross M hp T) htend
  refine tendstoInMeasure_congr_eventually (g' := condQuantileReal M T p)
    (hcross.mono fun n hn ω ↦ ?_)
    (fun ω ↦ (congrArg EReal.toReal
      (condProb_preimageIicEReal_eq_coe M hT hp ω)).trans (EReal.toReal_coe _)) ht
  rw [hatXiPEReal_preimageIicEReal_eq_coe hmono (hn ω), ← hQ n ω, EReal.toReal_coe]

/-- **Consistent full-real-line scalar-on-function conditional quantile (`boot`, Part (i)).** -/
theorem tendstoInMeasure_eval_hatCondQuantileRealB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
    {T : H₂ → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileRealB E.ρHat M.X M.Y M.Xstar T p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatCondQuantileReal_of_hatP M hT hp hW_cont
    (fun n ω _ _ hsub ↦ hatPB_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (measurableSet_preimageIicEReal hT ξ)
      (frontier_preimageIicEReal_null M T hfront ξ hξ))
    ((eventually_ge_atTop 1).mono fun _ hn ω ↦ by
      simpa only [preimageIicEReal_coe] using
        hatPB_preimageIicEReal_crossing E.ρHat M.X M.Y M.Xstar T hp hn ω)
    (hatCondQuantileRealB_def E.ρHat M.X M.Y M.Xstar T p)

/-- **Consistent full-real-line scalar-on-function conditional quantile (`boot`, Part (ii)).** -/
theorem tendstoInMeasure_hatCondQuantileRealB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
    {T : H₂ → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMono (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P (hatCondQuantileRealB E.ρHat M.X M.Y M.Xstar T p) atTop
      (condQuantileReal M T p) :=
  tendstoInMeasure_hatCondQuantileReal_of_hatP M hT hp hW_cont hW_strict
    (fun n ω _ _ hsub ↦ hatPB_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (measurableSet_preimageIicEReal hT ξ)
      (frontier_preimageIicEReal_null M T hfront ξ hξ))
    ((eventually_ge_atTop 1).mono fun _ hn ω ↦ by
      simpa only [preimageIicEReal_coe] using
        hatPB_preimageIicEReal_crossing E.ρHat M.X M.Y M.Xstar T hp hn ω)
    (hatCondQuantileRealB_def E.ρHat M.X M.Y M.Xstar T p)

/-- **Consistent full-real-line scalar-on-function quantile (`Gauss`, Hilbert `H₂`, Part (i)).** -/
theorem tendstoInMeasure_eval_hatCondQuantileRealGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {T : H₂ → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileRealGaussHilbert E.ρHat M.X M.Y M.Xstar T p n ω))
        (M.Xstar ω))
      atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatCondQuantileReal_of_hatP M hT hp hW_cont
    (fun n ω _ _ hsub ↦ hatPGaussHilbert_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (measurableSet_preimageIicEReal hT ξ) (frontier_preimageIicEReal_null M T hfront ξ hξ))
    (Eventually.of_forall fun n ω ↦
      let ⟨u₀, v₀, _, h⟩ :=
        measureReal_preimage_Iic_crossing (gaussPredLawHilbert E.ρHat M.X M.Y n ω (M.Xstar ω))
          hT hp
      ⟨u₀, v₀, by simpa only [hatPGaussHilbert_def] using h⟩)
    (hatCondQuantileRealGaussHilbert_def E.ρHat M.X M.Y M.Xstar T p)

/-- **Consistent full-real-line scalar-on-function quantile (`Gauss`, Hilbert `H₂`, Part (ii)).** -/
theorem tendstoInMeasure_hatCondQuantileRealGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {T : H₂ → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMono (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P (hatCondQuantileRealGaussHilbert E.ρHat M.X M.Y M.Xstar T p) atTop
      (condQuantileReal M T p) :=
  tendstoInMeasure_hatCondQuantileReal_of_hatP M hT hp hW_cont hW_strict
    (fun n ω _ _ hsub ↦ hatPGaussHilbert_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (measurableSet_preimageIicEReal hT ξ) (frontier_preimageIicEReal_null M T hfront ξ hξ))
    (Eventually.of_forall fun n ω ↦
      let ⟨u₀, v₀, _, h⟩ :=
        measureReal_preimage_Iic_crossing (gaussPredLawHilbert E.ρHat M.X M.Y n ω (M.Xstar ω))
          hT hp
      ⟨u₀, v₀, by simpa only [hatPGaussHilbert_def] using h⟩)
    (hatCondQuantileRealGaussHilbert_def E.ρHat M.X M.Y M.Xstar T p)

/-- **Consistent full-real-line scalar-on-function quantile (`Gauss`, `C[0, 1]`, Part (i)).** -/
theorem tendstoInMeasure_eval_hatCondQuantileRealGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {T : C(unitInterval, ℝ) → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P
        (T ⁻¹' Set.Iic (hatCondQuantileRealGaussC E.ρHat M.X M.Y M.Xstar T p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatCondQuantileReal_of_hatP M hT hp hW_cont
    (fun n ω _ _ hsub ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons
      (measurableSet_preimageIicEReal hT ξ) (frontier_preimageIicEReal_null M T hfront ξ hξ))
    (Eventually.of_forall fun n ω ↦
      let ⟨u₀, v₀, _, h⟩ :=
        measureReal_preimage_Iic_crossing (gaussPredLawC E.ρHat M.X M.Y n ω (M.Xstar ω)) hT hp
      ⟨u₀, v₀, by simpa only [hatPGaussC_def] using h⟩)
    (hatCondQuantileRealGaussC_def E.ρHat M.X M.Y M.Xstar T p)

/-- **Consistent full-real-line scalar-on-function quantile (`Gauss`, `C[0, 1]`, Part (ii)).** -/
theorem tendstoInMeasure_hatCondQuantileRealGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {T : C(unitInterval, ℝ) → ℝ} (hT : Measurable T) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfront : ∀ ξ : ℝ, P {ω | M.Ystar ω ∈ frontier (T ⁻¹' Set.Iic ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      Continuous (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω)))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMono (fun ξ : ℝ ↦ condProb M.Ystar M.Xstar P (T ⁻¹' Set.Iic ξ) (M.Xstar ω))) :
    TendstoInMeasure P (hatCondQuantileRealGaussC E.ρHat M.X M.Y M.Xstar T p) atTop
      (condQuantileReal M T p) :=
  tendstoInMeasure_hatCondQuantileReal_of_hatP M hT hp hW_cont hW_strict
    (fun n ω _ _ hsub ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω hsub (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      (fun ξ _ ↦ measurableSet_preimageIicEReal hT ξ)
      (fun _ _ _ _ hle ↦ monotone_preimageIicEReal T hle)
      (fun _ hξ' ↦ iInter_Ioc_preimageIicEReal T hξ') n ω (M.Xstar ω) hξ)
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons
      (measurableSet_preimageIicEReal hT ξ) (frontier_preimageIicEReal_null M T hfront ξ hξ))
    (Eventually.of_forall fun n ω ↦
      let ⟨u₀, v₀, _, h⟩ :=
        measureReal_preimage_Iic_crossing (gaussPredLawC E.ρHat M.X M.Y n ω (M.Xstar ω)) hT hp
      ⟨u₀, v₀, by simpa only [hatPGaussC_def] using h⟩)
    (hatCondQuantileRealGaussC_def E.ρHat M.X M.Y M.Xstar T p)

end RealTheorems

end ScalarQuantileReal

end

end Papers.arxiv_2105_01412
