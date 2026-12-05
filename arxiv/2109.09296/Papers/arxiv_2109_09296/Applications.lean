module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Welch bounds
   with Applications", arXiv:2109.09296, https://arxiv.org/abs/2109.09296, DOI:
   https://doi.org/10.4134/CKMS.c220200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09296.ContinuousWelch
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Applications of Continuous Welch Bounds and Discrepancy Counterexamples (`arXiv:2109.09296v1`, §3)

Formalization of Section 3 of K. Mahesh Krishna (*Continuous Welch bounds with Applications*,
`arXiv:2109.09296v1`):

* **Continuous root-mean-square (CRMS) cross correlation** (Definition 3.1, Proposition 3.2):
  definition of `I_CRMS` and upper/lower Welch bounds (`1` and the first-order continuous Welch
  bound).
* **Continuous frame potential** (Definition 3.3, Theorem 3.4, Proposition 3.5): definition of `FP`,
  trace-square identity `FP = tr(S_τ ^ 2)`, and two-sided bounds
  `max (μ(Ω) ^ 2 / d, (μ × μ)(Δ)) ≤ FP ≤ μ(Ω) ^ 2`.
* **Continuous frame correlation, Grassmannian frames, equiangular frames, and Continuous Zauner's
  conjecture** (Definitions 3.7, 3.8, 3.10, Conjecture 3.11, Theorem 3.12): definitions of `M(τ)`,
  `IsContinuousGrassmannianFrame`, `IsEquiangularContinuousFrame`, `ContinuousZaunerConjecture`,
  lower bound `γ ≤ M(τ)`, and equality when `τ` is `γ`-equiangular.
* **Statement-discrepancy counterexamples**: explicit witnesses verifying the boundary conditions
  documented in `README.md#formalization-notes`.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* Definition 3.1: `continuousRmsCorrelation`.
* Proposition 3.2: `continuousRmsCorrelation_le_one`, `continuousRmsCorrelation_ge_welch`.
* Definition 3.3: `continuousFramePotential`.
* Theorem 3.4: `continuousFramePotential_eq_trace_sq`, `continuousFramePotential_eq_re_trace_sq`.
* Proposition 3.5: `continuousFramePotential_ge_welch`,
  `continuousFramePotential_le_measure_sq`, `measure_diag_le_continuousFramePotential`.
* Definition 3.7: `continuousFrameCorrelation`.
* Definition 3.8: `IsContinuousGrassmannianFrame`.
* Definition 3.10: `IsEquiangularContinuousFrame`.
* Conjecture 3.11: `ContinuousZaunerConjecture`.
* Theorem 3.12: `continuousFrameCorrelation_ge_welch`,
  `continuousFrameCorrelation_eq_of_isEquiangular`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace TensorPower

namespace Papers.arxiv_2109_09296

section CRMSDefs

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

/-- **Continuous root-mean-square (CRMS) absolute cross relation** (`\label{CRMSDEFINITION}`,
`CONTINUOUS.tex:574`):
`I_CRMS(τ) = (((μ × μ)(Δᶜ))⁻¹ * ∫ p in Δᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ × μ)) ^ (1 / 2)`. -/
def continuousRmsCorrelation (μ : Measure Ω) (τ : Ω → H) : ℝ :=
  Real.sqrt (((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
    ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ))

/-- Definitional equation for `continuousRmsCorrelation`. -/
theorem continuousRmsCorrelation_def (μ : Measure Ω) (τ : Ω → H) :
    continuousRmsCorrelation 𝕜 μ τ =
      Real.sqrt (((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ)) := rfl

end CRMSDefs

section CRMSAndPotential

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

omit [CompleteSpace H] in
/-- **Upper bound on continuous RMS cross relation** (`CONTINUOUS.tex:581`): for any normalized
continuous Bessel family `τ` with measurable diagonal `Δ`, `continuousRmsCorrelation 𝕜 μ τ ≤ 1`. -/
theorem continuousRmsCorrelation_le_one (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hΔ : MeasurableSet (Set.diagonal Ω)) :
    continuousRmsCorrelation 𝕜 μ τ ≤ 1 := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  rw [continuousRmsCorrelation_def]
  refine Real.sqrt_le_one.mpr ?_
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  simp only [mul_one] at hint
  have hle :
      ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ≤
        (μ.prod μ).real (Set.diagonal Ω)ᶜ := by
    have h1 :
        ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ≤
          ∫ _p in (Set.diagonal Ω)ᶜ, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_mono_on hint.integrableOn
        (integrableOn_const (hs := measure_ne_top _ _)) hΔ.compl fun p _ ↦ ?_
      have hcs : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ 1 := by
        calc ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ ‖τ p.1‖ * ‖τ p.2‖ := norm_inner_le_norm _ _
          _ = 1 * 1 := by rw [hnorm p.1, hnorm p.2]
          _ = 1 := mul_one 1
      exact pow_le_one₀ (norm_nonneg _) hcs
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h1
  by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
  · simp [hc0]
  · have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
    rw [inv_mul_le_iff₀ hc_pos, mul_one]
    exact hle

/-- **Lower bound on continuous RMS cross relation** (`CONTINUOUS.tex:581`): for any normalized
continuous Bessel family `τ` in dimension `d > 0` with measurable diagonal `Δ`,
`Real.sqrt (((μ × μ)(Δᶜ))⁻¹ * (μ(Ω) ^ 2 / d - (μ × μ)(Δ))) ≤ continuousRmsCorrelation 𝕜 μ τ`. -/
theorem continuousRmsCorrelation_ge_welch (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) (hΔ : MeasurableSet (Set.diagonal Ω)) :
    Real.sqrt (((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω))) ≤
      continuousRmsCorrelation 𝕜 μ τ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  rw [continuousRmsCorrelation_def]
  refine Real.sqrt_le_sqrt ?_
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  simp only [mul_one] at hint
  obtain ⟨hge, _⟩ := firstOrder_continuous_welch_gram μ hτ hnorm hd
  have hsplit := MeasureTheory.integral_add_compl hΔ hint
  have hdiag :
      ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
        (μ.prod μ).real (Set.diagonal Ω) := by
    have hcongr :
        ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
          ∫ _p in Set.diagonal Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun p hp ↦ ?_
      rw [Set.mem_diagonal_iff] at hp
      simp [hp, inner_self_eq_norm_sq_to_K, hnorm p.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
  · rw [hc0, inv_zero, zero_mul, zero_mul]
  · have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc_pos.le)
    linarith

end CRMSAndPotential

section PotentialDef

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω]

/-- **Continuous frame potential** (`\label{CONTINUOUSPOTENTIALDEFINITION}`, `CONTINUOUS.tex:588`):
`FP(τ) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
def continuousFramePotential (μ : Measure Ω) (τ : Ω → H) : ℝ :=
  ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ

/-- Definitional equation for `continuousFramePotential`. -/
theorem continuousFramePotential_def (μ : Measure Ω) (τ : Ω → H) :
    continuousFramePotential 𝕜 μ τ = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ := rfl

end PotentialDef

section CRMSAndPotential

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- **Trace identity for continuous frame potential** (`CONTINUOUS.tex:595`):
`FP(τ) = tr(S_τ ^ 2)`. -/
theorem continuousFramePotential_eq_trace_sq (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    ((continuousFramePotential 𝕜 μ τ : ℝ) : 𝕜) =
      LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap :=
  (trace_continuousFrameOp_sq μ hτ).symm

/-- **Real trace identity for continuous frame potential** (`CONTINUOUS.tex:595`):
`FP(τ) = Re tr(S_τ ^ 2)`. -/
theorem continuousFramePotential_eq_re_trace_sq (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    continuousFramePotential 𝕜 μ τ =
      RCLike.re (LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap) :=
  (re_trace_continuousFrameOp_sq μ hτ).symm

/-- **Lower bound on continuous frame potential** (`\label{FPESTIMATE}`, `CONTINUOUS.tex:605`):
for a normalized continuous Bessel family `τ` in dimension `d > 0`, `μ(Ω) ^ 2 / d ≤ FP(τ)`. -/
theorem continuousFramePotential_ge_welch (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) :
    μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) ≤ continuousFramePotential 𝕜 μ τ := by
  obtain ⟨hge, hprod⟩ := firstOrder_continuous_welch_gram μ hτ hnorm hd
  rw [continuousFramePotential_def, ← hprod]
  exact hge

omit [CompleteSpace H] in
/-- **Upper bound on continuous frame potential** (`\label{FPESTIMATE}`, `CONTINUOUS.tex:605`):
for a normalized continuous Bessel family `τ`, `FP(τ) ≤ μ(Ω) ^ 2`. -/
theorem continuousFramePotential_le_measure_sq (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) :
    continuousFramePotential 𝕜 μ τ ≤ μ.real Set.univ ^ 2 := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  simp only [mul_one] at hint
  rw [continuousFramePotential_def, ← MeasureTheory.integral_prod _ hint]
  have hle :
      ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ≤ ∫ _p : Ω × Ω, (1 : ℝ) ∂(μ.prod μ) := by
    refine integral_mono hint (integrable_const (1 : ℝ)) fun p ↦ ?_
    have hcs : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ 1 := by
      calc ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ ‖τ p.1‖ * ‖τ p.2‖ := norm_inner_le_norm _ _
        _ = 1 * 1 := by rw [hnorm p.1, hnorm p.2]
        _ = 1 := mul_one 1
    exact pow_le_one₀ (norm_nonneg _) hcs
  rw [integral_const, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul, smul_eq_mul, mul_one] at hle
  simpa only [Measure.real, sq] using hle

omit [CompleteSpace H] in
/-- **Diagonal lower bound on continuous frame potential** (`\label{FPESTIMATE}`,
`CONTINUOUS.tex:609`): when `Δ` is measurable, `(μ × μ)(Δ) ≤ FP(τ)`. -/
theorem measure_diag_le_continuousFramePotential (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hΔ : MeasurableSet (Set.diagonal Ω)) :
    (μ.prod μ).real (Set.diagonal Ω) ≤ continuousFramePotential 𝕜 μ τ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  simp only [mul_one] at hint
  rw [continuousFramePotential_def, ← MeasureTheory.integral_prod _ hint]
  have hsplit := MeasureTheory.integral_add_compl hΔ hint
  have hdiag :
      ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
        (μ.prod μ).real (Set.diagonal Ω) := by
    have hcongr :
        ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
          ∫ _p in Set.diagonal Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun p hp ↦ ?_
      rw [Set.mem_diagonal_iff] at hp
      simp [hp, inner_self_eq_norm_sq_to_K, hnorm p.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hoff_nn : 0 ≤ ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) :=
    setIntegral_nonneg hΔ.compl fun _ _ ↦ sq_nonneg _
  linarith

end CRMSAndPotential

section GrassmannianAndEquiangular

section GrassmannianDefs

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The set of off-diagonal inner-product moduli `{ ‖⟪τ α, τ β⟫_𝕜‖ | α ≠ β }`. -/
def offDiagInnerNormSet (τ : Ω → H) : Set ℝ :=
  { r : ℝ | ∃ (α β : Ω) (_ : α ≠ β), r = ‖⟪τ α, τ β⟫_𝕜‖ }

/-- **Continuous frame correlation** (`CONTINUOUS.tex:622`):
`M(τ) = sup_{α ≠ β} ‖⟪τ α, τ β⟫_𝕜‖`. -/
def continuousFrameCorrelation (τ : Ω → H) : ℝ :=
  sSup (offDiagInnerNormSet 𝕜 τ)

/-- Definitional equation for `continuousFrameCorrelation`. -/
theorem continuousFrameCorrelation_def (τ : Ω → H) :
    continuousFrameCorrelation 𝕜 τ = sSup (offDiagInnerNormSet 𝕜 τ) := rfl

section MeasurableDefs

variable [MeasurableSpace Ω]

/-- **Continuous Grassmannian frame** (`CONTINUOUS.tex:628-631`): a normalized continuous frame `τ`
for `H` on `(Ω, μ)` minimizing `continuousFrameCorrelation 𝕜` among all normalized continuous
frames for `H` on `(Ω, μ)`. -/
def IsContinuousGrassmannianFrame (μ : Measure Ω) (τ : Ω → H) : Prop :=
  IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ∧ IsNormalizedFamily τ ∧
    continuousFrameCorrelation 𝕜 τ =
      sInf { c : ℝ | ∃ ω : Ω → H, IsWeaklyMeasurableContinuousFrame 𝕜 μ ω ∧
        IsNormalizedFamily ω ∧ c = continuousFrameCorrelation 𝕜 ω }

/-- Definitional equation for `IsContinuousGrassmannianFrame`. -/
theorem isContinuousGrassmannianFrame_def (μ : Measure Ω) (τ : Ω → H) :
    IsContinuousGrassmannianFrame 𝕜 μ τ =
      (IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ∧ IsNormalizedFamily τ ∧
        continuousFrameCorrelation 𝕜 τ =
          sInf { c : ℝ | ∃ ω : Ω → H, IsWeaklyMeasurableContinuousFrame 𝕜 μ ω ∧
            IsNormalizedFamily ω ∧ c = continuousFrameCorrelation 𝕜 ω }) := rfl

/-- **`γ`-equiangular continuous frame** (`CONTINUOUS.tex:639-642`): a continuous frame `τ` for `H`
on `(Ω, μ)` with `0 ≤ γ` and `‖⟪τ α, τ β⟫_𝕜‖ = γ` for all `α ≠ β`. -/
def IsEquiangularContinuousFrame (μ : Measure Ω) (γ : ℝ) (τ : Ω → H) : Prop :=
  IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ∧ 0 ≤ γ ∧ ∀ α β : Ω, α ≠ β → ‖⟪τ α, τ β⟫_𝕜‖ = γ

/-- Definitional equation for `IsEquiangularContinuousFrame`. -/
theorem isEquiangularContinuousFrame_def (μ : Measure Ω) (γ : ℝ) (τ : Ω → H) :
    IsEquiangularContinuousFrame 𝕜 μ γ τ =
      (IsWeaklyMeasurableContinuousFrame 𝕜 μ τ ∧ 0 ≤ γ ∧
        ∀ α β : Ω, α ≠ β → ‖⟪τ α, τ β⟫_𝕜‖ = γ) := rfl

end MeasurableDefs

end GrassmannianDefs

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma offDiagInnerNormSet_bddAbove_of_isNormalizedFamily {τ : Ω → H}
    (hnorm : IsNormalizedFamily τ) : BddAbove (offDiagInnerNormSet 𝕜 τ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨α, β, _, rfl⟩
  calc ‖⟪τ α, τ β⟫_𝕜‖ ≤ ‖τ α‖ * ‖τ β‖ := norm_inner_le_norm _ _
    _ = 1 * 1 := by rw [hnorm α, hnorm β]
    _ = 1 := mul_one 1

lemma continuousFrameCorrelation_nonneg (τ : Ω → H) : 0 ≤ continuousFrameCorrelation 𝕜 τ := by
  rw [continuousFrameCorrelation_def]
  by_cases hne : (offDiagInnerNormSet 𝕜 τ).Nonempty
  · by_cases hbdd : BddAbove (offDiagInnerNormSet 𝕜 τ)
    · obtain ⟨_, α, β, _, rfl⟩ := hne
      exact le_csSup_of_le hbdd ⟨α, β, ‹_›, rfl⟩ (norm_nonneg _)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

lemma sSup_offDiagInnerPowSet_one_le_sq {τ : Ω → H} (hnorm : IsNormalizedFamily τ) :
    sSup (offDiagInnerPowSet 𝕜 1 τ) ≤ continuousFrameCorrelation 𝕜 τ ^ 2 := by
  by_cases hne : (offDiagInnerPowSet 𝕜 1 τ).Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨α, β, hαβ, rfl⟩
    simp only [mul_one]
    have hle : ‖⟪τ α, τ β⟫_𝕜‖ ≤ continuousFrameCorrelation 𝕜 τ :=
      le_csSup (offDiagInnerNormSet_bddAbove_of_isNormalizedFamily hnorm) ⟨α, β, hαβ, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]
    exact sq_nonneg _

/-- **Continuous Zauner's conjecture** (`CONTINUOUS.tex:645-647`): for a measure space `(Ω, μ)` and
dimension `d ≥ 1` with `μ(Ω) = d ^ 2`, there exists a normalized `γ`-equiangular tight continuous
frame for `ℂ^d`. -/
def ContinuousZaunerConjecture (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ d : ℕ, 1 ≤ d → μ Set.univ = ENNReal.ofReal ((d : ℝ) ^ 2) →
    ∃ (γ : ℝ) (τ : Ω → EuclideanSpace ℂ (Fin d)),
      IsNormalizedFamily τ ∧ IsWeaklyMeasurableTightContinuousFrame ℂ μ τ ∧
        IsEquiangularContinuousFrame ℂ μ γ τ

/-- **Equiangularity lower bound** (`\label{CNG2}`, `CONTINUOUS.tex:651-653`): for a normalized
continuous frame `τ` on `(Ω, μ)` in dimension `d > 0` with measurable diagonal `Δ`,
`Real.sqrt (((μ × μ)(Δᶜ))⁻¹ * (μ(Ω) ^ 2 / d - (μ × μ)(Δ))) ≤ continuousFrameCorrelation 𝕜 τ`. -/
theorem continuousFrameCorrelation_ge_welch [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → H} (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hnorm
      : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) (hΔ : MeasurableSet (Set.diagonal Ω)) :
    Real.sqrt (((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω))) ≤
      continuousFrameCorrelation 𝕜 τ := by
  have h1 := firstOrder_continuous_welch_bound μ hf.isContinuousBesselFamily hnorm hd hΔ
  have h2 := sSup_offDiagInnerPowSet_one_le_sq (𝕜 := 𝕜) hnorm
  calc Real.sqrt (((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
          (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω)))
      ≤ Real.sqrt (continuousFrameCorrelation 𝕜 τ ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
    _ = continuousFrameCorrelation 𝕜 τ :=
          Real.sqrt_sq (continuousFrameCorrelation_nonneg τ)

/-- **Equality in the equiangularity bound** (`\label{CNG2}`, `CONTINUOUS.tex:654`): if `τ` is
`γ`-equiangular with `γ = Real.sqrt (((μ × μ)(Δᶜ))⁻¹ * (μ(Ω) ^ 2 / d - (μ × μ)(Δ)))` and
`0 < (μ × μ)(Δᶜ)`, then `continuousFrameCorrelation 𝕜 τ = γ`. -/
theorem continuousFrameCorrelation_eq_of_isEquiangular [MeasurableSpace Ω]
    (μ : Measure Ω) {γ : ℝ} {τ : Ω → H}
    (heq : IsEquiangularContinuousFrame 𝕜 μ γ τ)
    (hoff_pos : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) :
    continuousFrameCorrelation 𝕜 τ = γ := by
  obtain ⟨_, hγ_nn, hconst⟩ := heq
  have hne_off : ((Set.diagonal Ω)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hoff_pos
  obtain ⟨⟨α₀, β₀⟩, hαβ₀⟩ := hne_off
  rw [continuousFrameCorrelation_def]
  apply le_antisymm
  · refine csSup_le ⟨γ, α₀, β₀, hαβ₀, (hconst α₀ β₀ hαβ₀).symm⟩ ?_
    rintro r ⟨α, β, hαβ, rfl⟩
    exact (hconst α β hαβ).le
  · refine le_csSup ⟨γ, ?_⟩ ⟨α₀, β₀, hαβ₀, (hconst α₀ β₀ hαβ₀).symm⟩
    rintro r ⟨α, β, hαβ, rfl⟩
    exact (hconst α β hαβ).le

end GrassmannianAndEquiangular

section ErrataWitnesses

lemma integrable_count_fin2 (f : Fin 2 → ℝ) :
    Integrable f (Measure.count : Measure (Fin 2)) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp

/-- **Discrepancy witness 1 (`\label{CONTINUOUSWELCHMAIN}` equality case, `CONTINUOUS.tex:293`)**:
the standard orthonormal basis of `ℝ²` on `(Fin 2, Measure.count)` is a normalized Parseval (hence
tight) continuous frame for `ℝ²`, yet for `m = 2` its degree-2 Gram sum equals `2`, strictly
exceeding `μ(Ω) ^ 2 / choose (2 + 2 - 1) 2 = 4 / 3`. -/
theorem erratum_higherOrder_tight_not_sufficient :
    let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    IsNormalizedFamily τ ∧ IsWeaklyMeasurableTightContinuousFrame ℝ (Measure.count
      : Measure (Fin 2)) τ ∧
      ∫ j : Fin 2, ∫ k : Fin 2, ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 2) ∂Measure.count ∂Measure.count ≠
        ((Measure.count : Measure (Fin 2)).real Set.univ) ^ 2 /
          (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 - 1).choose 2 : ℕ) : ℝ) := by
  intro τ
  have hnorm : IsNormalizedFamily τ := fun j ↦
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one j
  have htight : IsWeaklyMeasurableTightContinuousFrame ℝ (Measure.count : Measure (Fin 2)) τ := by
    refine ⟨1, zero_lt_one, le_rfl, fun _ ↦ measurable_of_countable _,
      fun _ ↦ integrable_count_fin2 _, fun h ↦ ?_⟩
    rw [integral_fintype (hf := integrable_count_fin2 _)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, one_mul]
    have hparseval := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_norm_inner_right h
    exact ⟨hparseval.ge, hparseval.le⟩
  refine ⟨hnorm, htight, ?_⟩
  have hsum :
      ∫ j : Fin 2, ∫ k : Fin 2, ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 2) ∂Measure.count ∂Measure.count =
        ∑ j : Fin 2, ∑ k : Fin 2, ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 2) := by
    rw [integral_fintype (hf := integrable_count_fin2 _)]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_fintype (hf := integrable_count_fin2 _)]
    simp [Measure.real]
  rw [hsum]
  simp only [Measure.real, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Nat.cast_ofNat, finrank_euclideanSpace_fin, Fin.sum_univ_two]
  have h00 : ‖⟪τ 0, τ 0⟫_ℝ‖ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm 0]
    norm_num
  have h11 : ‖⟪τ 1, τ 1⟫_ℝ‖ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm 1]
    norm_num
  have h01 : ⟪τ 0, τ 1⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)
  have h10 : ⟪τ 1, τ 0⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)
  rw [h00, h11, h01, h10]
  norm_num

/-- **Discrepancy witness 2 (fractional trace power exponent, `CONTINUOUS.tex:463`)**:
for `circleContinuousFrame` on `([0, 2π], volume)` in `ℝ²` (`d = 2`) at `r = 1`,
`(μ(Ω))⁻¹ * Re tr(S_τ ^ 1) = 1 < Real.pi = (μ(Ω) / d) ^ (d - 1)`. -/
theorem erratum_spectral_rpow_exponent_counterexample :
    let μ : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      @volume (Set.Icc (0 : ℝ) (2 * Real.pi)) Measure.Subtype.measureSpace
    (μ.real Set.univ)⁻¹ * RCLike.re (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (continuousFrameOp ℝ μ circleContinuousFrame
          isWeaklyMeasurableContinuousFrame_circleContinuousFrame.isContinuousBesselFamily
        ).toLinearMap) <
      (μ.real Set.univ / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) := by
  intro μ
  have htr := trace_continuousFrameOp_circleContinuousFrame
  have hμ : μ.real Set.univ = 2 * Real.pi := volume_real_Icc_two_pi
  rw [htr, RCLike.re_to_real, hμ, finrank_euclideanSpace_fin]
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ (by positivity)
  have h2 : (2 * Real.pi / (2 : ℕ)) ^ (2 - 1) = Real.pi := by norm_num
  linarith

/-- **Discrepancy witness 3 (`\label{PWELCH}` non-uniform diagonal mass, `CONTINUOUS.tex:485`)**:
on `Fin 2` with `μ = 10 • Measure.dirac 0 + Measure.dirac 1` and the orthonormal basis of `ℝ²`,
`μ(Ω) ^ 2 / 2 - (μ × μ)(Δ) = 121 / 2 - 101 = -81 / 2 < 0`. -/
theorem erratum_pWelch_negative_base_counterexample :
    let μ : Measure (Fin 2) := (10 : ℝ≥0∞) • Measure.dirac 0 + Measure.dirac 1
    μ.real Set.univ ^ 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) -
      (μ.prod μ).real (Set.diagonal (Fin 2)) < 0 := by
  intro μ
  have huniv : μ.real Set.univ = 11 := by
    simp only [μ, Measure.real, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem]
    norm_num
  have hdiag : (μ.prod μ).real (Set.diagonal (Fin 2)) = 101 := by
    have hset : Set.diagonal (Fin 2) = ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rw [hset, Measure.real]
    have hdisj : Disjoint ({(0, 0)} : Set (Fin 2 × Fin 2)) {(1, 1)} := by simp
    rw [← Set.singleton_union, measure_union hdisj MeasurableSet.of_discrete,
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod]
    have h0 : μ {0} = 10 := by
      simp [μ, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have h1 : μ {1} = 1 := by
      simp [μ, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [h0, h1]
    norm_num
  rw [huniv, hdiag, finrank_euclideanSpace_fin]
  norm_num

/-- **Discrepancy witness 4 (`\label{DATTATHEOREM}` omitted unit-norm hypothesis,
`CONTINUOUS.tex:145-150`)**: on `Fin 2` with the probability measure `μ = (1/2) • Measure.count`,
the scaled basis `τ j = (1/2) • e_j` of `ℝ²` is a tight continuous frame (`a = b = 1/8`),
yet `∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℝ‖ ^ 2 ∂μ ∂μ = 1/8 < 1/2 = 1 / choose (2 + 1 - 1) 1`. -/
theorem erratum_datta_normalization_required :
    let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ ((1 / 2 : ℝ)) • EuclideanSpace.basisFun (Fin 2) ℝ j
    μ.real Set.univ = 1 ∧ IsWeaklyMeasurableContinuousFrame ℝ μ τ ∧
      ∫ j : Fin 2, ∫ k : Fin 2, ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 1) ∂μ ∂μ <
        1 / (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 - 1).choose 1 : ℕ) : ℝ) := by
  intro μ τ
  have hμ_univ : μ.real Set.univ = 1 := by
    simp only [μ, Measure.real, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hint_μ : ∀ f : Fin 2 → ℝ, Integrable f μ := fun f ↦
    (integrable_count_fin2 f).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hframe : IsWeaklyMeasurableContinuousFrame ℝ μ τ := by
    refine ⟨1 / 8, 1 / 8, by norm_num, le_rfl, fun _ ↦ measurable_of_countable _,
      fun _ ↦ hint_μ _, fun h ↦ ?_⟩
    rw [integral_fintype (hf := hint_μ _)]
    have hterm :
        ∀ j : Fin 2, (μ.real {j}) • ‖⟪τ j, h⟫_ℝ‖ ^ 2 =
          (1 / 8 : ℝ) * ‖⟪EuclideanSpace.basisFun (Fin 2) ℝ j, h⟫_ℝ‖ ^ 2 := by
      intro j
      have hm : μ.real {j} = 1 / 2 := by
        simp [μ, Measure.real, smul_apply]
      rw [hm, smul_eq_mul]
      dsimp only [τ]
      rw [real_inner_smul_left, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    rw [← Finset.mul_sum]
    have hparseval := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_norm_inner_right h
    rw [hparseval]
    exact ⟨le_rfl, le_rfl⟩
  refine ⟨hμ_univ, hframe, ?_⟩
  have hsum :
      ∫ j : Fin 2, ∫ k : Fin 2, ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 1) ∂μ ∂μ =
        ∑ j : Fin 2, (μ.real {j}) •
          (∑ k : Fin 2, (μ.real {k}) • ‖⟪τ j, τ k⟫_ℝ‖ ^ (2 * 1)) := by
    rw [integral_fintype (hf := hint_μ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_fintype (hf := hint_μ _)]
  have hm_pt : ∀ j : Fin 2, μ.real {j} = 1 / 2 := fun j ↦ by
    simp [μ, Measure.real, smul_apply]
  have h00 : ‖⟪τ 0, τ 0⟫_ℝ‖ = 1 / 4 := by
    dsimp only [τ]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0]
    norm_num
  have h11 : ‖⟪τ 1, τ 1⟫_ℝ‖ = 1 / 4 := by
    dsimp only [τ]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1]
    norm_num
  have h01 : ‖⟪τ 0, τ 1⟫_ℝ‖ = 0 := by
    dsimp only [τ]
    rw [real_inner_smul_left, real_inner_smul_right,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)]
    simp
  have h10 : ‖⟪τ 1, τ 0⟫_ℝ‖ = 0 := by
    dsimp only [τ]
    rw [real_inner_smul_left, real_inner_smul_right,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero (by decide)]
    simp
  rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hm_pt, smul_eq_mul, h00, h11, h01, h10, finrank_euclideanSpace_fin]
  norm_num

/-- **Discrepancy witness 5 (`\label{CONTINUOUSWELCHMAINSECOND}` `2m`-moment integrability,
`CONTINUOUS.tex:336-344`)**: on `Ω = Set.Ioo (0 : ℝ) 1` with Lebesgue measure (`μ(Ω) = 1`),
the family `τ α = α ^ (-1/3) • e₀` in `ℝ¹` is a continuous Bessel family (`∫ ‖τ α‖ ^ 2 < ∞`),
yet `α ↦ ‖τ α‖ ^ (2 * 2) = α ^ (-4/3)` is not `μ`-integrable. -/
theorem erratum_generalized_higherOrder_integrability_required :
    let μ : Measure (Set.Ioo (0 : ℝ) 1) :=
      @volume (Set.Ioo (0 : ℝ) 1) Measure.Subtype.measureSpace
    let τ : Set.Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) :=
      fun α ↦ (α.1 ^ (-(1 : ℝ) / 3)) • EuclideanSpace.basisFun (Fin 1) ℝ 0
    IsContinuousBesselFamily ℝ μ τ ∧ ¬ Integrable (fun α ↦ ‖τ α‖ ^ (2 * 2)) μ := by
  intro μ τ
  have hnorm_sq : ∀ α : Set.Ioo (0 : ℝ) 1, ‖τ α‖ ^ 2 = α.1 ^ (-(2 : ℝ) / 3) := by
    intro α
    dsimp only [τ]
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg α.2.1.le _), ← Real.rpow_mul_natCast α.2.1.le]
    norm_num
  have hint2 : Integrable (fun α : Set.Ioo (0 : ℝ) 1 ↦ ‖τ α‖ ^ 2) μ := by
    have hcongr : (fun α : Set.Ioo (0 : ℝ) 1 ↦ ‖τ α‖ ^ 2) =
        (fun x : ℝ ↦ x ^ (-(2 : ℝ) / 3)) ∘ Subtype.val := funext hnorm_sq
    rw [hcongr]
    change Integrable ((fun x : ℝ ↦ x ^ (-(2 : ℝ) / 3)) ∘ Subtype.val) (volume.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hmeas_τ : StronglyMeasurable τ :=
    (measurable_subtype_coe.pow_const (-(1 : ℝ) / 3)).stronglyMeasurable.smul
      stronglyMeasurable_const
  have hbessel : IsContinuousBesselFamily ℝ μ τ := by
    have hint_h : ∀ h : EuclideanSpace ℝ (Fin 1),
        Integrable (fun α : Set.Ioo (0 : ℝ) 1 ↦ ‖⟪τ α, h⟫_ℝ‖ ^ 2) μ := by
      intro h
      refine (hint2.const_mul (‖h‖ ^ 2)).mono'
        ((hmeas_τ.inner stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun α ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖⟪τ α, h⟫_ℝ‖ ^ 2 ≤ (‖τ α‖ * ‖h‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (τ α) h) 2
        _ = ‖h‖ ^ 2 * ‖τ α‖ ^ 2 := by ring
    refine ⟨(∫ α, ‖τ α‖ ^ 2 ∂μ) + 1,
      add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one,
      fun h ↦ (hmeas_τ.inner stronglyMeasurable_const).measurable, hint_h, fun h ↦ ?_⟩
    calc ∫ α, ‖⟪τ α, h⟫_ℝ‖ ^ 2 ∂μ ≤ ∫ α, ‖h‖ ^ 2 * ‖τ α‖ ^ 2 ∂μ := by
          refine integral_mono (hint_h h) (hint2.const_mul _) fun α ↦ ?_
          calc ‖⟪τ α, h⟫_ℝ‖ ^ 2 ≤ (‖τ α‖ * ‖h‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (τ α) h) 2
            _ = ‖h‖ ^ 2 * ‖τ α‖ ^ 2 := by ring
      _ = (∫ α, ‖τ α‖ ^ 2 ∂μ) * ‖h‖ ^ 2 := by
          rw [integral_const_mul, mul_comm]
      _ ≤ ((∫ α, ‖τ α‖ ^ 2 ∂μ) + 1) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine ⟨hbessel, ?_⟩
  have hnorm4 : ∀ α : Set.Ioo (0 : ℝ) 1, ‖τ α‖ ^ (2 * 2) = α.1 ^ (-(4 : ℝ) / 3) := by
    intro α
    dsimp only [τ]
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg α.2.1.le _), ← Real.rpow_mul_natCast α.2.1.le]
    norm_num
  have hcongr4 : (fun α : Set.Ioo (0 : ℝ) 1 ↦ ‖τ α‖ ^ (2 * 2)) =
      (fun x : ℝ ↦ x ^ (-(4 : ℝ) / 3)) ∘ Subtype.val := funext hnorm4
  rw [hcongr4]
  change ¬ Integrable ((fun x : ℝ ↦ x ^ (-(4 : ℝ) / 3)) ∘ Subtype.val) (volume.comap Subtype.val)
  rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2109_09296
