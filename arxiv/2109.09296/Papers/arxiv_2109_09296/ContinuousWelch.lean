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

public import PaperLib.Analysis.ContinuousFrame.Normalized
public import PaperLib.Analysis.ContinuousFrame.Dual
public import PaperLib.Analysis.ContinuousFrame.FrameOperator
public import PaperLib.Analysis.ContinuousFrame.SymmetricTensor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous Welch Bounds (`arXiv:2109.09296v1`, Section 2)

Formalization of the main continuous Welch bounds of K. Mahesh Krishna
(*Continuous Welch bounds with Applications*, `arXiv:2109.09296v1`, Section 2):

* **Trace formulas**: first and second trace identities for the
  continuous frame operator `S_τ = θ_τ^* ∘L θ_τ`.
* **Finiteness of measure**: `μ(Ω) ≤ b * dim H < ∞` for a normalized
  continuous Bessel family with bound `b`.
* **First-order continuous Welch bounds**: integrated Gram lower
  bound, tightness equality characterization, and off-diagonal supremum bound, together with the
  explicit circle frame verification on `([0, 2π], volume)` in `ℝ²`.
* **Higher-order continuous Welch bounds**: symmetric tensor
  power dimension `choose (d + m - 1) m`, higher-order integrated Gram lower bound, tensor-frame
  tightness characterization, and higher-order off-diagonal supremum bound.
* **Generalized non-normalized continuous Welch bounds**:
  higher-order continuous Welch bounds for general (not necessarily normalized) continuous Bessel
  families with `μ`-integrable `‖τ α‖ ^ (2 * m)`.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* `\label{TRACEFORMULA}`: `trace_frameOp_eq_integral_norm_sq`,
  `trace_frameOp_sq_eq_integral_inner_sq`.
* `\label{LEMMAFINITE}`: `measure_univ_le_bessel_mul_finrank`,
  `measure_univ_lt_top_of_isNormalizedFamily`.
* `\label{FIRSTORDERCONTINUOUS}`: `firstOrder_continuous_welch_gram`,
  `firstOrder_continuous_welch_gram_eq_iff`, `firstOrder_continuous_welch_bound`.
* Example (`CONTINUOUS.tex:253-280`): `circleFrame_isNormalizedContinuousFrame`,
  `circleFrame_double_integral_eq`, `circleFrame_sup_offDiag_gt`.
* `\label{SYMMETRICTENSORDIMENSION}`: `finrank_symmetricHilbertTensor_eq_choose`.
* `\label{CONTINUOUSWELCHMAIN}`: `higherOrder_continuous_welch_gram`,
  `higherOrder_continuous_welch_gram_eq_iff`, `higherOrder_continuous_welch_bound`.
* `\label{CONTINUOUSWELCHMAINSECOND}`: `generalized_higherOrder_continuous_welch_gram`,
  `generalized_higherOrder_continuous_welch_gram_eq_iff`,
  `generalized_higherOrder_continuous_welch_bound`.

## Formalization Notes

* In `\label{CONTINUOUSWELCHMAIN}` (`CONTINUOUS.tex:293`) and
  `\label{CONTINUOUSWELCHMAINSECOND}` (`CONTINUOUS.tex:343`), equality in the integrated bound
  for degree `m` holds if and only if `α ↦ pureSymHilbertTensor 𝕜 m (τ α)` is a tight continuous
  frame on `SymmetricHilbertTensor 𝕜 H m` (which for `m = 1` reduces to tightness of `τ` on `H`,
  and for `m ≥ 2` is strictly stronger, as demonstrated by an orthonormal basis of `ℝ²` at `m = 2`).
* In `\label{CONTINUOUSWELCHMAINSECOND}` (`CONTINUOUS.tex:338-349`), `μ`-integrability of
  `α ↦ ‖τ α‖ ^ (2 * m)` (and `IntegrableOn` of `‖τ p.1‖ ^ (4 * m)` on `Set.diagonal Ω`) is
  included so the higher-order norm integrals are finite for `m ≥ 2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set InnerProductSpace TensorPower
open scoped ENNReal InnerProductSpace TensorPower

namespace Papers.arxiv_2109_09296

section TraceAndFiniteness

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- **First trace identity**: for a continuous Bessel family `τ` on a
finite-dimensional Hilbert space `H`, `tr(S_τ) = ∫ α, ‖τ α‖ ^ 2 ∂μ`. -/
theorem trace_frameOp_eq_integral_norm_sq [CompleteSpace H] (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ).toLinearMap =
      ((∫ α, ‖τ α‖ ^ 2 ∂μ : ℝ) : 𝕜) :=
  trace_continuousFrameOp μ hτ

/-- **Second trace identity**: for a continuous Bessel family `τ` on a
finite-dimensional Hilbert space `H`, `tr(S_τ ^ 2) = ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem trace_frameOp_sq_eq_integral_inner_sq [CompleteSpace H] (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) :
    LinearMap.trace 𝕜 H (continuousFrameOp 𝕜 μ τ hτ ^ 2).toLinearMap =
      ((∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ : ℝ) : 𝕜) :=
  trace_continuousFrameOp_sq μ hτ

/-- **Finiteness of measure**: if `τ` is a normalized continuous Bessel
family with bound `b` on `(Ω, μ)`, then `μ(Ω) ≤ b * dim_𝕜 H`. -/
theorem measure_univ_le_bessel_mul_finrank {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) :
    μ.real Set.univ ≤ b * (Module.finrank 𝕜 H : ℝ) :=
  hb.measureReal_univ_le hnorm

/-- **Finiteness of measure**: any measure space supporting a normalized
continuous Bessel family for a finite-dimensional Hilbert space has finite total measure. -/
theorem measure_univ_lt_top_of_isNormalizedFamily {μ : Measure Ω} {b : ℝ} {τ : Ω → H}
    (hb : IsContinuousBesselWith 𝕜 μ b τ) (hnorm : IsNormalizedFamily τ) :
    μ Set.univ < ⊤ :=
  hb.measure_univ_lt_top hnorm

end TraceAndFiniteness

section OffDiagSupHelpers

section OffDiagDef

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The set of off-diagonal `2m`-th power inner-product moduli
`{ ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) | α ≠ β }`. -/
def offDiagInnerPowSet (m : ℕ) (τ : Ω → H) : Set ℝ :=
  { r : ℝ | ∃ (α β : Ω) (_ : α ≠ β), r = ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) }

/-- Definitional equation for `offDiagInnerPowSet`. -/
theorem offDiagInnerPowSet_def (m : ℕ) (τ : Ω → H) :
    offDiagInnerPowSet 𝕜 m τ =
      { r : ℝ | ∃ (α β : Ω) (_ : α ≠ β), r = ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) } := rfl

end OffDiagDef

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma offDiagInnerPowSet_bddAbove_of_isNormalizedFamily (m : ℕ) {τ : Ω → H}
    (hnorm : IsNormalizedFamily τ) : BddAbove (offDiagInnerPowSet 𝕜 m τ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨α, β, _, rfl⟩
  have h1 : ‖⟪τ α, τ β⟫_𝕜‖ ≤ 1 := by
    calc ‖⟪τ α, τ β⟫_𝕜‖ ≤ ‖τ α‖ * ‖τ β‖ := norm_inner_le_norm _ _
      _ = 1 * 1 := by rw [hnorm α, hnorm β]
      _ = 1 := _root_.mul_one 1
  exact pow_le_one₀ (norm_nonneg _) h1

lemma offDiagInnerPowSet_nonempty_of_offDiag_measure_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : ℕ) (τ : Ω → H) (hpos : 0 < (μ.prod μ) (Set.diagonal Ω)ᶜ) :
    (offDiagInnerPowSet 𝕜 m τ).Nonempty := by
  have hne : ((Set.diagonal Ω)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  obtain ⟨⟨α, β⟩, hαβ⟩ := hne
  exact ⟨‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m), α, β, hαβ, rfl⟩

lemma sSup_offDiagInnerPowSet_nonneg (m : ℕ) (τ : Ω → H) :
    0 ≤ sSup (offDiagInnerPowSet 𝕜 m τ) := by
  by_cases hne : (offDiagInnerPowSet 𝕜 m τ).Nonempty
  · by_cases hbdd : BddAbove (offDiagInnerPowSet 𝕜 m τ)
    · obtain ⟨_, α, β, _, rfl⟩ := hne
      exact le_csSup_of_le hbdd ⟨α, β, ‹_›, rfl⟩ (pow_nonneg (norm_nonneg _) _)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

lemma norm_inner_pow_le_sSup_offDiag (m : ℕ) {τ : Ω → H} (hnorm : IsNormalizedFamily τ)
    {α β : Ω} (hαβ : α ≠ β) :
    ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ≤ sSup (offDiagInnerPowSet 𝕜 m τ) :=
  le_csSup (offDiagInnerPowSet_bddAbove_of_isNormalizedFamily m hnorm) ⟨α, β, hαβ, rfl⟩

private lemma prod_integral_norm_inner_pow_eq_iterated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ) {τ : Ω → H}
    (hint : Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ)) :
    ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ :=
  MeasureTheory.integral_prod _ hint

lemma integrable_prod_norm_inner_pow_of_isNormalizedFamily {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [FiniteDimensional 𝕜 H] (m : ℕ) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ) :
    Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ) := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hmeas_τ : StronglyMeasurable τ :=
    stronglyMeasurable_of_measurable_inner 𝕜 hτ.measurable_inner
  have hmeas_prod :
      AEStronglyMeasurable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ) :=
    ((hmeas_τ.comp_measurable measurable_fst).inner
      (hmeas_τ.comp_measurable measurable_snd)).norm.pow (2 * m) |>.aestronglyMeasurable
  refine Integrable.of_bound hmeas_prod 1 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have h1 : ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ 1 := by
    calc ‖⟪τ p.1, τ p.2⟫_𝕜‖ ≤ ‖τ p.1‖ * ‖τ p.2‖ := norm_inner_le_norm _ _
      _ = 1 * 1 := by rw [hnorm p.1, hnorm p.2]
      _ = 1 := _root_.mul_one 1
  exact pow_le_one₀ (norm_nonneg _) h1

lemma offDiag_sup_bound_of_norm_pow_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ℕ) {τ : Ω → H} (hnorm : IsNormalizedFamily τ)
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (hint : Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ))
    {L : ℝ} (hL : L ≤ ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ * (L - (μ.prod μ).real (Set.diagonal Ω)) ≤
      sSup (offDiagInnerPowSet 𝕜 m τ) := by
  have hsplit := MeasureTheory.integral_add_compl hΔ hint
  have hdiag :
      ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
        (μ.prod μ).real (Set.diagonal Ω) := by
    have hcongr :
        ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
          ∫ _p in Set.diagonal Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun p hp ↦ ?_
      rw [Set.mem_diagonal_iff] at hp
      simp [hp, inner_self_eq_norm_sq_to_K, hnorm p.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, _root_.mul_one]
  set M := sSup (offDiagInnerPowSet 𝕜 m τ)
  have hoff :
      ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ≤
        (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
    have hle :
        ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ≤
          ∫ _p in (Set.diagonal Ω)ᶜ, M ∂(μ.prod μ) := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
        hΔ.compl fun p hp ↦ ?_
      exact norm_inner_pow_le_sSup_offDiag m hnorm hp
    rw [setIntegral_const, smul_eq_mul] at hle
    exact hle
  have hcomb : L ≤ (μ.prod μ).real (Set.diagonal Ω) + (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
    linarith
  by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
  · rw [hc0, inv_zero, zero_mul]
    exact sSup_offDiagInnerPowSet_nonneg m τ
  · have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
    rw [inv_mul_le_iff₀ hc_pos]
    linarith

end OffDiagSupHelpers

section HigherOrderContinuousWelch

section SymDim

variable (𝕜 : Type) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Dimension of symmetric tensor powers**: for a
Hilbert space `H` of dimension `d`, `dim_𝕜 (Sym^m H) = choose (d + m - 1) m`. -/
theorem finrank_symmetricHilbertTensor_eq_choose (m : ℕ) :
    Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) =
      (Module.finrank 𝕜 H + m - 1).choose m :=
  finrank_symmetricHilbertTensor 𝕜 m

end SymDim

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- **Higher-order continuous Welch Gram bound** (`\label{CONTINUOUSWELCHMAIN}`, Eq. (5)):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` in dimension `d` with
`0 < choose (d + m - 1) m`, the product and iterated `2m`-th power Gram integrals satisfy
`μ(Ω) ^ 2 / choose (d + m - 1) m ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ`. -/
theorem higherOrder_continuous_welch_gram (μ : Measure Ω) (m : ℕ) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m) :
    μ.real Set.univ ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ≤
      ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ∧
    ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) m hτ hnorm
  have hprod := prod_integral_norm_inner_pow_eq_iterated (𝕜 := 𝕜) m hint
  have hge := integral_integral_norm_inner_pow_ge_of_isNormalizedFamily μ m hτ hnorm hpos
  exact ⟨hprod.symm ▸ hge, hprod⟩

/-- **Equality case in the higher-order continuous Welch Gram bound**: when `0 < μ(Ω)`, equality
holds in the degree-`m` integrated Gram
bound if and only if `α ↦ pureSymHilbertTensor 𝕜 m (τ α)` is a tight continuous frame on
`SymmetricHilbertTensor 𝕜 H m`. -/
theorem higherOrder_continuous_welch_gram_eq_iff (μ : Measure Ω) (m : ℕ) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m) (hμ : 0 < μ.real Set.univ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ =
        μ.real Set.univ ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ↔
      IsWeaklyMeasurableTightContinuousFrame 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hτm :=
    isContinuousBesselFamily_pureSymHilbertTensor_of_isNormalizedFamily (m := m) μ hτ hnorm
  have hint : ∫ _α, ‖τ _α‖ ^ (2 * m) ∂μ = μ.real Set.univ := by
    simp [hnorm.norm_pow_eq_one (2 * m)]
  have hint_pos : 0 < ∫ α, ‖τ α‖ ^ (2 * m) ∂μ := hint ▸ hμ
  have heq := integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrame μ hτm hpos hint_pos
  rwa [hint] at heq

/-- **Higher-order continuous Welch bound** (`\label{CONTINUOUSWELCHMAIN}`, Eq. (6)):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` with measurable diagonal `Δ`,
`sup_{α ≠ β} ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ≥`
`((μ × μ)(Δᶜ))⁻¹ * (μ(Ω) ^ 2 / choose (d + m - 1) m - (μ × μ)(Δ))`. -/
theorem higherOrder_continuous_welch_bound (μ : Measure Ω) (m : ℕ) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m)
    (hΔ : MeasurableSet (Set.diagonal Ω)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        (μ.real Set.univ ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) ≤
      sSup (offDiagInnerPowSet 𝕜 m τ) := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint := integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) m hτ hnorm
  obtain ⟨hge, _⟩ := higherOrder_continuous_welch_gram μ m hτ hnorm hpos
  exact offDiag_sup_bound_of_norm_pow_ge m hnorm hΔ hint hge

end HigherOrderContinuousWelch

section FirstOrderContinuousWelch

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- **First-order continuous Welch Gram bound** (`\label{FIRSTORDERCONTINUOUS}`, Eq. (1)):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` in dimension `d > 0`,
`μ(Ω) ^ 2 / d ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem firstOrder_continuous_welch_gram (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) :
    μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) ≤
      ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ∧
    ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint1 : Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2) (μ.prod μ) := by
    simpa only [_root_.mul_one] using
      integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  have hprod := MeasureTheory.integral_prod _ hint1
  have hge := integral_integral_norm_inner_sq_ge μ hτ hd
  have hμ : ∫ _α, ‖τ _α‖ ^ 2 ∂μ = μ.real Set.univ := by
    simp [hnorm.norm_pow_eq_one 2]
  rw [hμ] at hge
  exact ⟨hprod.symm ▸ hge, hprod⟩

/-- **Equality case in the first-order continuous Welch Gram bound**: when `0 < μ(Ω)` and `0 <
dim_𝕜 H`, equality holds in Eq. (1)
if and only if `τ` is a tight continuous frame for `H`. -/
theorem firstOrder_continuous_welch_gram_eq_iff (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) (hμ : 0 < μ.real Set.univ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ∂μ ∂μ = μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) ↔
      IsWeaklyMeasurableTightContinuousFrame 𝕜 μ τ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hint : ∫ _α, ‖τ _α‖ ^ 2 ∂μ = μ.real Set.univ := by
    simp [hnorm.norm_pow_eq_one 2]
  have hint_pos : 0 < ∫ α, ‖τ α‖ ^ 2 ∂μ := hint ▸ hμ
  have heq := integral_integral_norm_inner_sq_eq_iff_isTightContinuousFrame μ hτ hd hint_pos
  rwa [hint] at heq

omit [CompleteSpace H] in
/-- **First-order continuous Welch bound**:
for a normalized continuous Bessel family `τ` on `(Ω, μ)` in dimension `d > 0` with measurable
diagonal `Δ`, `sup_{α ≠ β} ‖⟪τ α, τ β⟫_𝕜‖ ^ 2 ≥ ((μ × μ)(Δᶜ))⁻¹ * (μ(Ω) ^ 2 / d - (μ × μ)(Δ))`. -/
theorem firstOrder_continuous_welch_bound (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) (hΔ : MeasurableSet (Set.diagonal Ω)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω)) ≤
      sSup (offDiagInnerPowSet 𝕜 1 τ) := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hpos : 0 < (Module.finrank 𝕜 H + 1 - 1).choose 1 := by
    simp [hd]
  have h := higherOrder_continuous_welch_bound μ 1 hτ hnorm hpos hΔ
  simpa using h

end FirstOrderContinuousWelch

section CircleExample

attribute [local instance] Measure.Subtype.measureSpace

lemma volume_real_Icc_two_pi :
    (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
  rw [Measure.real, Measure.Subtype.volume_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ, Subtype.range_coe_subtype]
  change (volume (Set.Icc (0 : ℝ) (2 * Real.pi))).toReal = 2 * Real.pi
  rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]

/-- **Example 2.5 (part 1)** (`CONTINUOUS.tex:253-264`): the circle family
`τ_α = (cos α, sin α)` on `([0, 2π], volume)` is a normalized `π`-tight continuous frame for `ℝ²`.
-/
theorem circleFrame_isNormalizedContinuousFrame :
    IsNormalizedFamily circleContinuousFrame ∧
      IsTightContinuousFrameWith ℝ (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
        Real.pi circleContinuousFrame :=
  ⟨isNormalizedFamily_circleContinuousFrame, isTightContinuousFrameWith_circleContinuousFrame⟩

/-- **Example 2.5 (part 2)** (`CONTINUOUS.tex:265-271`): for `τ_α = (cos α, sin α)` on
`([0, 2π], volume)`, `∫ α, ∫ β, ‖⟪τ α, τ β⟫_ℝ‖ ^ 2 ∂μ ∂μ = 2 * π ^ 2 = μ(Ω) ^ 2 / 2`. -/
theorem circleFrame_double_integral_eq :
    ∫ α : Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ β : Set.Icc (0 : ℝ) (2 * Real.pi),
          ‖⟪circleContinuousFrame α, circleContinuousFrame β⟫_ℝ‖ ^ 2 =
      2 * Real.pi ^ 2 := by
  have htight := isTightContinuousFrameWith_circleContinuousFrame
  have hμ : 0 < (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi))).real Set.univ := by
    rw [volume_real_Icc_two_pi]
    positivity
  have heq := (firstOrder_continuous_welch_gram_eq_iff
    (volume : Measure (Set.Icc (0 : ℝ) (2 * Real.pi)))
    htight.toIsContinuousBesselWith.isContinuousBesselFamily
    isNormalizedFamily_circleContinuousFrame
    (by simp) hμ).mpr htight.isWeaklyMeasurableTightContinuousFrame
  rw [heq, volume_real_Icc_two_pi]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  ring

/-- **Example 2.5 (part 3)** (`CONTINUOUS.tex:274-279`): for `τ_α = (cos α, sin α)` on
`([0, 2π], volume)`, `sup_{α ≠ β} ‖⟪τ α, τ β⟫_ℝ‖ ^ 2 = 1 > 1 / 2`. -/
theorem circleFrame_sup_offDiag_gt :
    sSup (offDiagInnerPowSet ℝ 1 circleContinuousFrame) = 1 ∧
      (1 / 2 : ℝ) < sSup (offDiagInnerPowSet ℝ 1 circleContinuousFrame) := by
  let α0 : Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
  let β0 : Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩
  have hne : α0 ≠ β0 := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp only [α0, β0] at hval
    linarith [Real.pi_pos]
  have hval1 : ‖⟪circleContinuousFrame α0, circleContinuousFrame β0⟫_ℝ‖ ^ (2 * 1) = 1 := by
    simp [PiLp.inner_apply, circleContinuousFrame_apply, α0, β0, Fin.sum_univ_two]
  have hne_set : (offDiagInnerPowSet ℝ 1 circleContinuousFrame).Nonempty :=
    ⟨_, α0, β0, hne, hval1.symm⟩
  have hle : sSup (offDiagInnerPowSet ℝ 1 circleContinuousFrame) ≤ 1 := by
    refine csSup_le hne_set ?_
    rintro r ⟨α, β, _, rfl⟩
    have h1 : ‖⟪circleContinuousFrame α, circleContinuousFrame β⟫_ℝ‖ ≤ 1 := by
      calc ‖⟪circleContinuousFrame α, circleContinuousFrame β⟫_ℝ‖
          ≤ ‖circleContinuousFrame α‖ * ‖circleContinuousFrame β‖ := norm_inner_le_norm _ _
        _ = 1 * 1 := by
            rw [isNormalizedFamily_circleContinuousFrame α,
              isNormalizedFamily_circleContinuousFrame β]
        _ = 1 := _root_.mul_one 1
    exact pow_le_one₀ (norm_nonneg _) h1
  have hge : (1 : ℝ) ≤ sSup (offDiagInnerPowSet ℝ 1 circleContinuousFrame) :=
    hval1 ▸ le_csSup (offDiagInnerPowSet_bddAbove_of_isNormalizedFamily 1
      isNormalizedFamily_circleContinuousFrame) ⟨α0, β0, hne, rfl⟩
  have heq : sSup (offDiagInnerPowSet ℝ 1 circleContinuousFrame) = 1 := le_antisymm hle hge
  exact ⟨heq, by linarith⟩

end CircleExample

section GeneralizedHigherOrderContinuousWelch

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

private lemma integrable_prod_norm_inner_pow {μ : Measure Ω} {m : ℕ}
    (hm : 1 ≤ m) {τ : Ω → H} (hmeas : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ) :
    Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ) := by
  have hmeas_τ : StronglyMeasurable τ := stronglyMeasurable_of_measurable_inner 𝕜 hmeas
  have hmeas_prod :
      AEStronglyMeasurable (fun p : Ω × Ω ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m)) (μ.prod μ) :=
    ((hmeas_τ.comp_measurable measurable_fst).inner
      (hmeas_τ.comp_measurable measurable_snd)).norm.pow (2 * m) |>.aestronglyMeasurable
  have hint_dom :
      Integrable (fun p : Ω × Ω ↦ ‖τ p.1‖ ^ (2 * m) * ‖τ p.2‖ ^ (2 * m)) (μ.prod μ) :=
    hint.mul_prod hint
  refine hint_dom.mono' hmeas_prod (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have _ := hm
  calc ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ≤ (‖τ p.1‖ * ‖τ p.2‖) ^ (2 * m) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := 𝕜) (τ p.1) (τ p.2)) (2 * m)
    _ = ‖τ p.1‖ ^ (2 * m) * ‖τ p.2‖ ^ (2 * m) := mul_pow _ _ _

/-- **Generalized higher-order continuous Welch Gram bound**
(`\label{CONTINUOUSWELCHMAINSECOND}`, Eq. (7)): for a (not necessarily normalized) continuous
Bessel family `τ` with `μ`-integrable `‖τ α‖ ^ (2 * m)` in dimension `d` with
`0 < choose (d + m - 1) m` and `1 ≤ m`,
`(∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / choose (d + m - 1) m ≤ ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ`.
-/
theorem generalized_higherOrder_continuous_welch_gram (μ : Measure Ω) [SFinite μ] {m : ℕ}
    (hm : 1 ≤ m) {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m) :
    (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ≤
      ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ∧
    ∫ p : Ω × Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ := by
  have hint_prod := integrable_prod_norm_inner_pow hm hτ.measurable_inner hint
  have hτm := isContinuousBesselFamily_pureSymHilbertTensor (m := m) μ hτ.measurable_inner hint
  have hprod := MeasureTheory.integral_prod _ hint_prod
  have hge := integral_integral_norm_inner_pow_ge μ hτm hpos
  exact ⟨hprod.symm ▸ hge, hprod⟩

/-- **Equality case in the generalized higher-order continuous Welch Gram bound**: when `0 < ∫
α, ‖τ α‖ ^ (2 * m) ∂μ`, equality holds in
Eq. (7) if and only if `α ↦ pureSymHilbertTensor 𝕜 m (τ α)` is a tight continuous frame on
`SymmetricHilbertTensor 𝕜 H m`. -/
theorem generalized_higherOrder_continuous_welch_gram_eq_iff (μ : Measure Ω) (m : ℕ) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m)
    (hint_pos : 0 < ∫ α, ‖τ α‖ ^ (2 * m) ∂μ) :
    ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ∂μ ∂μ =
        (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ↔
      IsWeaklyMeasurableTightContinuousFrame 𝕜 μ (fun α ↦ pureSymHilbertTensor 𝕜 m (τ α)) := by
  have hτm := isContinuousBesselFamily_pureSymHilbertTensor (m := m) μ hτ.measurable_inner hint
  exact integral_integral_norm_inner_pow_eq_iff_isTightContinuousFrame μ hτm hpos hint_pos

/-- **Generalized higher-order continuous Welch bound** (`\label{CONTINUOUSWELCHMAINSECOND}`,
Eq. (8)): for a continuous Bessel family `τ` on `(Ω, μ)` with measurable diagonal `Δ` and `1 ≤ m`,
`sup_{α ≠ β} ‖⟪τ α, τ β⟫_𝕜‖ ^ (2 * m) ≥ ((μ × μ)(Δᶜ))⁻¹ *`
`((∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / choose (d + m - 1) m - ∫ p in Δ, ‖τ p.1‖ ^ (4 * m) ∂(μ × μ))`. -/
theorem generalized_higherOrder_continuous_welch_bound (μ : Measure Ω) [SFinite μ] {m : ℕ}
    (hm : 1 ≤ m) {τ : Ω → H} (hτ : IsContinuousBesselFamily 𝕜 μ τ)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ)
    (hpos : 0 < (Module.finrank 𝕜 H + m - 1).choose m)
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (hbdd : BddAbove (offDiagInnerPowSet 𝕜 m τ)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        ((∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) -
          ∫ p in Set.diagonal Ω, ‖τ p.1‖ ^ (4 * m) ∂(μ.prod μ)) ≤
      sSup (offDiagInnerPowSet 𝕜 m τ) := by
  by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
  · rw [hc0, inv_zero, zero_mul]
    exact sSup_offDiagInnerPowSet_nonneg m τ
  · have hc_ne_top : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤ :=
      (ENNReal.toReal_ne_zero.mp hc0).2
    have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
    have hint_prod := integrable_prod_norm_inner_pow hm hτ.measurable_inner hint
    obtain ⟨hge, _⟩ :=
      generalized_higherOrder_continuous_welch_gram μ hm hτ hint hpos
    have hsplit := MeasureTheory.integral_add_compl hΔ hint_prod
    have hdiag :
        ∫ p in Set.diagonal Ω, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) =
          ∫ p in Set.diagonal Ω, ‖τ p.1‖ ^ (4 * m) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun p hp ↦ ?_
      rw [Set.mem_diagonal_iff] at hp
      simp [hp, inner_self_eq_norm_sq_to_K, ← pow_mul, mul_comm 2 (2 * m)]
      ring_nf
    set M := sSup (offDiagInnerPowSet 𝕜 m τ)
    have hoff :
        ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ≤
          (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
      have hle :
          ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ (2 * m) ∂(μ.prod μ) ≤
            ∫ _p in (Set.diagonal Ω)ᶜ, M ∂(μ.prod μ) := by
        refine setIntegral_mono_on hint_prod.integrableOn
          (integrableOn_const (hs := hc_ne_top)) hΔ.compl fun p hp ↦ ?_
        exact le_csSup hbdd ⟨p.1, p.2, hp, rfl⟩
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle
    have hcomb :
        (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) ^ 2 / (((Module.finrank 𝕜 H + m - 1).choose m : ℕ) : ℝ) ≤
          ∫ p in Set.diagonal Ω, ‖τ p.1‖ ^ (4 * m) ∂(μ.prod μ) +
            (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
      linarith
    rw [inv_mul_le_iff₀ hc_pos]
    linarith

end GeneralizedHigherOrderContinuousWelch

end Papers.arxiv_2109_09296
