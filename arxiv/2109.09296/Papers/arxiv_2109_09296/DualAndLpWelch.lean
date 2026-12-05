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

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Papers.arxiv_2109_09296.ContinuousWelch

/-!
# Dual, Fractional Spectral, and $L^p$ Continuous Welch Bounds (`arXiv:2109.09296v1`, §2.2–2.3)

Formalization of the dual continuous frame Welch bounds, fractional spectral power bounds, and
$L^p$ ($2 < p < \infty$) continuous Welch bounds from Section 2 of K. Mahesh Krishna
(*Continuous Welch bounds with Applications*, `arXiv:2109.09296v1`):

* **Canonical dual & minimal $L^2$-energy**: duality of
  `canonicalDualContinuousFrame` and minimality of its `L²`-coefficient energy among all dual
  continuous frames.
* **Operator trace formula & dual cross-Gram lower bound**: trace representation via the
  canonical Parseval frame and the lower
  bound `dim_𝕜 H ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ`.
* **Dual continuous Welch bounds** (`\label{DUALWELCHCONTINUOUS}` and Corollary at
  `CONTINUOUS.tex:430-435`): off-diagonal supremum lower bounds for dual continuous frame pairs.
* **Fractional spectral trace power bounds** (`CONTINUOUS.tex:460-469`): Jensen lower and upper
  bounds on `(μ(Ω))⁻¹ * Re tr(S_τ ^ r)` for `r ∈ [1, ∞)` and `r ∈ (0, 1)`.
* **$L^p$ continuous Welch bound** (`\label{PWELCH}`, `CONTINUOUS.tex:481-487`): lower bound on
  `∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ p ∂μ ∂μ` for `2 < p < ∞` via Hölder's inequality.

## Source correspondence

From `CONTINUOUS.tex` (`arXiv:2109.09296v1`):

* `\label{BEST}` (`CONTINUOUS.tex:358-360`): `canonicalDual_isDualContinuousFrame`,
  `canonicalDual_minimizes_l2_energy`.
* `\label{TRACETHEOREM}` (`CONTINUOUS.tex:363-368`): `trace_eq_integral_canonicalParseval`.
* `\label{DIMBOUNDED}` (`CONTINUOUS.tex:378-383`): `finrank_le_dual_cross_gram`.
* `\label{DUALWELCHCONTINUOUS}` (`CONTINUOUS.tex:400-409`):
  `dual_continuous_welch_bound_of_const_diag`.
* Corollary (`CONTINUOUS.tex:430-435`): `dual_continuous_welch_bound`.
* Theorem (`CONTINUOUS.tex:460-469`): `spectral_trace_rpow_ge_of_one_le`,
  `spectral_trace_rpow_le_of_lt_one`.
* `\label{PWELCH}` (`CONTINUOUS.tex:481-487`): `pWelch_continuous_bound`.

## Formalization Notes

* In `\label{DUALWELCHCONTINUOUS}` (`CONTINUOUS.tex:400-409`) and its corollary
  (`CONTINUOUS.tex:430-435`), `[IsFiniteMeasure μ]` is stated explicitly so `μ(Ω) < ∞` and
  product-measure Fubini reduction hold for general (non-normalized) continuous frames.
* In the fractional spectral trace bound (`CONTINUOUS.tex:463, 467`), the exponent on the
  right-hand side is `r - 1` (matching the paper's proof at `CONTINUOUS.tex:477`) rather than the
  printed `d - 1`.
* In `\label{PWELCH}` (`CONTINUOUS.tex:481-487`), nonnegativity
  `0 ≤ μ(Ω) ^ 2 / d - (μ × μ)(Δ)` is included so the fractional power `(·) ^ (p / 2)` is
  well-defined on non-uniform atomic measure spaces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2109_09296

section CanonicalDualAndTrace

variable {𝕜 : Type*} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **Canonical dual continuous frame** (`CONTINUOUS.tex:358`): for any continuous frame `τ`,
`canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily` is a dual continuous frame for
`τ`. -/
theorem canonicalDual_isDualContinuousFrame {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) :
    IsDualContinuousFrame 𝕜 μ τ
      (canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily) :=
  isDualContinuousFrame_canonicalDualContinuousFrame hf

/-- **Minimal $L^2$-coefficient energy of the canonical dual** (`\label{BEST}`,
`CONTINUOUS.tex:359-360`): for every dual continuous frame `ω` of `τ` and every `h : H`,
`∫ α, ‖⟪S_τ⁻¹ (τ α), h⟫_𝕜‖ ^ 2 ∂μ ≤ ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem canonicalDual_minimizes_l2_energy {μ : Measure Ω} {τ ω : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (hd : IsDualContinuousFrame 𝕜 μ τ ω) (h : H) :
    ∫ α, ‖⟪canonicalDualContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α, h⟫_𝕜‖ ^ 2 ∂μ ≤
      ∫ α, ‖⟪ω α, h⟫_𝕜‖ ^ 2 ∂μ :=
  integral_norm_inner_sq_canonicalDual_le hf hd h

/-- **Trace representation via the canonical Parseval frame** (`\label{TRACETHEOREM}`,
`CONTINUOUS.tex:363-368`): for any continuous frame `τ` in finite dimension and any bounded
linear operator `T : H →L[𝕜] H`,
`tr(T) = ∫ α, ⟪S_τ⁻¹/² (τ α), T (S_τ⁻¹/² (τ α))⟫_𝕜 ∂μ`. -/
theorem trace_eq_integral_canonicalParseval [FiniteDimensional 𝕜 H] {μ : Measure Ω} {τ : Ω → H}
    (hf : IsWeaklyMeasurableContinuousFrame 𝕜 μ τ) (T : H →L[𝕜] H) :
    LinearMap.trace 𝕜 H T.toLinearMap =
      ∫ α, ⟪canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α,
        T (canonicalParsevalContinuousFrame 𝕜 μ τ hf.isContinuousBesselFamily α)⟫_𝕜 ∂μ :=
  InnerProductSpace.trace_eq_integral_canonicalParseval hf T

end CanonicalDualAndTrace

section DualCrossGramAndBounds

variable {𝕜 : Type*} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **Dual cross-Gram lower bound** (`\label{DIMBOUNDED}`, `CONTINUOUS.tex:378-383`):
if `ω` is a dual continuous frame for `τ` in finite dimension, then
`dim_𝕜 H ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ`. -/
theorem finrank_le_dual_cross_gram {μ : Measure Ω} {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    (Module.finrank 𝕜 H : ℝ) ≤ ∫ α, ∫ β, ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 ∂μ ∂μ :=
  finrank_le_integral_integral_norm_inner_dual_sq hd

end DualCrossGramAndBounds

section OffDiagDualDef

variable (𝕜 : Type*) [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The set of off-diagonal squared inner-product moduli `{ ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 | α ≠ β }` for
a dual continuous frame pair `(τ, ω)`. -/
def offDiagDualInnerSqSet (τ ω : Ω → H) : Set ℝ :=
  { r : ℝ | ∃ (α β : Ω) (_ : α ≠ β), r = ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 }

/-- Definitional equation for `offDiagDualInnerSqSet`. -/
theorem offDiagDualInnerSqSet_def (τ ω : Ω → H) :
    offDiagDualInnerSqSet 𝕜 τ ω =
      { r : ℝ | ∃ (α β : Ω) (_ : α ≠ β), r = ‖⟪τ α, ω β⟫_𝕜‖ ^ 2 } := rfl

end OffDiagDualDef

section DualCrossGramAndBounds

variable {𝕜 : Type*} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

omit [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
lemma sSup_offDiagDualInnerSqSet_nonneg (τ ω : Ω → H) :
    0 ≤ sSup (offDiagDualInnerSqSet 𝕜 τ ω) := by
  by_cases hne : (offDiagDualInnerSqSet 𝕜 τ ω).Nonempty
  · by_cases hbdd : BddAbove (offDiagDualInnerSqSet 𝕜 τ ω)
    · obtain ⟨_, α, β, _, rfl⟩ := hne
      exact le_csSup_of_le hbdd ⟨α, β, ‹_›, rfl⟩ (sq_nonneg _)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
lemma integrable_prod_norm_inner_dual_sq {μ : Measure Ω}
    {τ ω : Ω → H} (hd : IsDualContinuousFrame 𝕜 μ τ ω) :
    Integrable (fun p : Ω × Ω ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) (μ.prod μ) := by
  have hτ := hd.isContinuousBesselFamily_left
  have hω := hd.isContinuousBesselFamily_right
  have hmeas_τ : StronglyMeasurable τ :=
    stronglyMeasurable_of_measurable_inner 𝕜 hτ.measurable_inner
  have hmeas_ω : StronglyMeasurable ω :=
    stronglyMeasurable_of_measurable_inner 𝕜 hω.measurable_inner
  have hmeas_prod :
      AEStronglyMeasurable (fun p : Ω × Ω ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2) (μ.prod μ) :=
    ((hmeas_τ.comp_measurable measurable_fst).inner
      (hmeas_ω.comp_measurable measurable_snd)).norm.pow 2 |>.aestronglyMeasurable
  obtain ⟨bτ, hbτ⟩ := hτ
  obtain ⟨bω, hbω⟩ := hω
  have hint_dom :
      Integrable (fun p : Ω × Ω ↦ ‖τ p.1‖ ^ 2 * ‖ω p.2‖ ^ 2) (μ.prod μ) :=
    (hbτ.integrable_norm_sq).mul_prod (hbω.integrable_norm_sq)
  refine hint_dom.mono' hmeas_prod (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (τ p.1) (ω p.2)
  calc ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ≤ (‖τ p.1‖ * ‖ω p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖τ p.1‖ ^ 2 * ‖ω p.2‖ ^ 2 := by ring

/-- **Dual continuous Welch bound without diagonal constancy** (Corollary at
`CONTINUOUS.tex:430-435`): for a dual continuous frame pair `(τ, ω)` on a `σ`-finite (`SFinite`)
measure space `(Ω, μ)` with measurable diagonal `Δ`,
`((μ × μ)(Δᶜ))⁻¹ * (dim_𝕜 H - ∫ p in Δ, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ × μ))` is at most
`sup_{α ≠ β} ‖⟪τ α, ω β⟫_𝕜‖ ^ 2`.
-/
theorem dual_continuous_welch_bound {μ : Measure Ω} [SFinite μ] {τ ω : Ω → H}
    (hd : IsDualContinuousFrame 𝕜 μ τ ω) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hbdd : BddAbove (offDiagDualInnerSqSet 𝕜 τ ω)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
        ((Module.finrank 𝕜 H : ℝ) -
          ∫ p in Set.diagonal Ω, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ)) ≤
      sSup (offDiagDualInnerSqSet 𝕜 τ ω) := by
  by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
  · rw [hc0, inv_zero, zero_mul]
    exact sSup_offDiagDualInnerSqSet_nonneg τ ω
  · have hc_ne_top : (μ.prod μ) (Set.diagonal Ω)ᶜ ≠ ⊤ :=
      (ENNReal.toReal_ne_zero.mp hc0).2
    have hc_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0)
    have hint := integrable_prod_norm_inner_dual_sq (𝕜 := 𝕜) hd
    have hprod := MeasureTheory.integral_prod _ hint
    have hdim := finrank_le_dual_cross_gram hd
    have hsplit := MeasureTheory.integral_add_compl hΔ hint
    set M := sSup (offDiagDualInnerSqSet 𝕜 τ ω)
    have hoff :
        ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ≤
          (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
      have hle :
          ∫ p in (Set.diagonal Ω)ᶜ, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) ≤
            ∫ _p in (Set.diagonal Ω)ᶜ, M ∂(μ.prod μ) := by
        refine setIntegral_mono_on hint.integrableOn
          (integrableOn_const (hs := hc_ne_top)) hΔ.compl fun p hp ↦ ?_
        exact le_csSup hbdd ⟨p.1, p.2, hp, rfl⟩
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle
    have hcomb :
        (Module.finrank 𝕜 H : ℝ) ≤
          ∫ p in Set.diagonal Ω, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) +
            (μ.prod μ).real (Set.diagonal Ω)ᶜ * M := by
      linarith
    rw [inv_mul_le_iff₀ hc_pos]
    linarith

/-- **Dual continuous Welch bound under constant diagonal inner product**
(`\label{DUALWELCHCONTINUOUS}`, `CONTINUOUS.tex:400-409`): if `ω` is a dual continuous frame for
`τ` with `⟪τ α, ω α⟫_𝕜 = ⟪τ β, ω β⟫_𝕜` for all `α, β : Ω` and measurable diagonal `Δ`, then
`d * (μ(Ω) ^ 2 - d * (μ × μ)(Δ)) / (μ(Ω) ^ 2 * (μ × μ)(Δᶜ)) ≤ sup_{α ≠ β} ‖⟪τ α, ω β⟫_𝕜‖ ^ 2`.
-/
theorem dual_continuous_welch_bound_of_const_diag {μ : Measure Ω} [SFinite μ]
    {τ ω : Ω → H} (hd : IsDualContinuousFrame 𝕜 μ τ ω)
    (hconst : ∀ α β : Ω, ⟪τ α, ω α⟫_𝕜 = ⟪τ β, ω β⟫_𝕜)
    (hΔ : MeasurableSet (Set.diagonal Ω))
    (hbdd : BddAbove (offDiagDualInnerSqSet 𝕜 τ ω)) :
    (Module.finrank 𝕜 H : ℝ) *
        (μ.real Set.univ ^ 2 - (Module.finrank 𝕜 H : ℝ) * (μ.prod μ).real (Set.diagonal Ω)) /
        (μ.real Set.univ ^ 2 * (μ.prod μ).real (Set.diagonal Ω)ᶜ) ≤
      sSup (offDiagDualInnerSqSet 𝕜 τ ω) := by
  by_cases hd0 : Module.finrank 𝕜 H = 0
  · simp [hd0, sSup_offDiagDualInnerSqSet_nonneg]
  · have hd_pos : 0 < Module.finrank 𝕜 H := Nat.pos_of_ne_zero hd0
    have h1 := integral_inner_dual_eq_finrank hd
    have hne_Ω : Nonempty Ω := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr hemp
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by simp [huniv])
      rw [hμ0] at h1
      simp only [integral_zero_measure] at h1
      exact Nat.cast_ne_zero.mpr hd_pos.ne' h1.symm
    obtain ⟨α₀⟩ := hne_Ω
    set γ : 𝕜 := ⟪τ α₀, ω α₀⟫_𝕜
    have htr_diag : ((Module.finrank 𝕜 H : ℝ) : 𝕜) = ((μ.real Set.univ : ℝ) : 𝕜) * γ := by
      have h2 : ∫ α, ⟪τ α, ω α⟫_𝕜 ∂μ = ∫ _α, γ ∂μ :=
        integral_congr_ae (ae_of_all _ fun α ↦ hconst α α₀)
      rw [h2, integral_const, RCLike.real_smul_eq_coe_mul] at h1
      exact_mod_cast h1.symm
    have hμ_ne : μ.real Set.univ ≠ 0 := by
      intro h0
      rw [h0] at htr_diag
      simp only [RCLike.ofReal_zero, zero_mul] at htr_diag
      have hd_ne : ((Module.finrank 𝕜 H : ℝ) : 𝕜) ≠ 0 := by
        exact_mod_cast hd_pos.ne'
      exact hd_ne htr_diag
    have hμ_pos : 0 < μ.real Set.univ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ_ne)
    have hnorm_γ : ‖γ‖ ^ 2 = (Module.finrank 𝕜 H : ℝ) ^ 2 / μ.real Set.univ ^ 2 := by
      have hnsq := congrArg (fun z : 𝕜 ↦ ‖z‖ ^ 2) htr_diag
      simp only [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs] at hnsq
      rw [eq_div_iff (pow_ne_zero 2 hμ_pos.ne')]
      linarith
    have hdiag_int :
        ∫ p in Set.diagonal Ω, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
          (Module.finrank 𝕜 H : ℝ) ^ 2 * (μ.prod μ).real (Set.diagonal Ω) /
            μ.real Set.univ ^ 2 := by
      have hcongr :
          ∫ p in Set.diagonal Ω, ‖⟪τ p.1, ω p.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
            ∫ _p in Set.diagonal Ω, ‖γ‖ ^ 2 ∂(μ.prod μ) := by
        refine setIntegral_congr_fun hΔ fun p hp ↦ ?_
        rw [Set.mem_diagonal_iff] at hp
        rw [hp]
        dsimp only [γ]
        rw [hconst p.2 α₀]
      rw [hcongr, setIntegral_const, smul_eq_mul, hnorm_γ]
      ring
    have hcor := dual_continuous_welch_bound hd hΔ hbdd
    rw [hdiag_int] at hcor
    have hrew :
        (Module.finrank 𝕜 H : ℝ) *
            (μ.real Set.univ ^ 2 - (Module.finrank 𝕜 H : ℝ) * (μ.prod μ).real (Set.diagonal Ω)) /
            (μ.real Set.univ ^ 2 * (μ.prod μ).real (Set.diagonal Ω)ᶜ) =
          ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ *
            ((Module.finrank 𝕜 H : ℝ) -
              (Module.finrank 𝕜 H : ℝ) ^ 2 * (μ.prod μ).real (Set.diagonal Ω) /
                μ.real Set.univ ^ 2) := by
      by_cases hc0 : (μ.prod μ).real (Set.diagonal Ω)ᶜ = 0
      · simp [hc0]
      · field_simp [hμ_pos.ne', hc0]
    rwa [hrew]

end DualCrossGramAndBounds

section SpectralTracePowers

variable {𝕜 : Type*} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- **Fractional spectral trace power lower bound for `r ≥ 1`** (`CONTINUOUS.tex:463`):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` with `0 < μ(Ω)` and `0 < dim_𝕜 H`,
`(μ(Ω) / d) ^ (r - 1) ≤ (μ(Ω))⁻¹ * Re tr(cfc (fun t ↦ t ^ r) (θ_τ^* ∘L θ_τ))` for all `r ≥ 1`. -/
theorem spectral_trace_rpow_ge_of_one_le (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hnorm : IsNormalizedFamily τ) (hμ : 0 < μ Set.univ) {r : ℝ} (hr : 1 ≤ r) :
    (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ (r - 1) ≤
      (μ.real Set.univ)⁻¹ * RCLike.re (LinearMap.trace 𝕜 H
        (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) :=
  re_trace_cfc_rpow_ge_of_one_le μ hτ hd hnorm hμ hr

/-- **Fractional spectral trace power upper bound for `0 < r < 1`** (`CONTINUOUS.tex:467`):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` with `0 < μ(Ω)` and `0 < dim_𝕜 H`,
`(μ(Ω))⁻¹ * Re tr(cfc (fun t ↦ t ^ r) (θ_τ^* ∘L θ_τ)) ≤ (μ(Ω) / d) ^ (r - 1)` for `0 < r < 1`.
-/
theorem spectral_trace_rpow_le_of_lt_one (μ : Measure Ω) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hd : 0 < Module.finrank 𝕜 H)
    (hnorm : IsNormalizedFamily τ) (hμ : 0 < μ Set.univ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (μ.real Set.univ)⁻¹ * RCLike.re (LinearMap.trace 𝕜 H
        (cfc (fun t : ℝ ↦ t ^ r) (continuousFrameOp 𝕜 μ τ hτ)).toLinearMap) ≤
      (μ.real Set.univ / (Module.finrank 𝕜 H : ℝ)) ^ (r - 1) :=
  re_trace_cfc_rpow_le_of_lt_one μ hτ hd hnorm hμ hr0 hr1

end SpectralTracePowers

section PWelchBound

variable {𝕜 : Type} [RCLike 𝕜] {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [FiniteDimensional 𝕜 H] [MeasurableSpace Ω]

/-- **$L^p$ continuous Welch bound for `2 < p < ∞`** (`\label{PWELCH}`, `CONTINUOUS.tex:481-487`):
for a normalized continuous Bessel family `τ` on `(Ω, μ)` in dimension `d > 0` with measurable
diagonal `Δ`, positive off-diagonal measure `(μ × μ)(Δᶜ) > 0`, and
`0 ≤ μ(Ω) ^ 2 / d - (μ × μ)(Δ)`,
`((μ × μ)(Δᶜ))⁻¹ ^ (p / 2 - 1) * (μ(Ω) ^ 2 / d - (μ × μ)(Δ)) ^ (p / 2) + (μ × μ)(Δ)` is at most
`∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ p ∂μ ∂μ`.
-/
theorem pWelch_continuous_bound (μ : Measure Ω) {p : ℝ} (hp : 2 < p) {τ : Ω → H}
    (hτ : IsContinuousBesselFamily 𝕜 μ τ) (hnorm : IsNormalizedFamily τ)
    (hd : 0 < Module.finrank 𝕜 H) (hΔ : MeasurableSet (Set.diagonal Ω))
    (hoff_pos : 0 < (μ.prod μ).real (Set.diagonal Ω)ᶜ)
    (hnonneg : 0 ≤ μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) -
      (μ.prod μ).real (Set.diagonal Ω)) :
    ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ ^ (p / 2 - 1) *
        (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) -
          (μ.prod μ).real (Set.diagonal Ω)) ^ (p / 2) +
        (μ.prod μ).real (Set.diagonal Ω) ≤
      ∫ α, ∫ β, ‖⟪τ α, τ β⟫_𝕜‖ ^ p ∂μ ∂μ := by
  have : IsFiniteMeasure μ := hτ.isFiniteMeasure hnorm
  have hmeas_τ : StronglyMeasurable τ :=
    stronglyMeasurable_of_measurable_inner 𝕜 hτ.measurable_inner
  have hp_pos : 0 < p := by linarith
  have hbound1 : ∀ x : Ω × Ω, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ≤ 1 := fun x ↦ by
    calc ‖⟪τ x.1, τ x.2⟫_𝕜‖ ≤ ‖τ x.1‖ * ‖τ x.2‖ := norm_inner_le_norm _ _
      _ = 1 * 1 := by rw [hnorm x.1, hnorm x.2]
      _ = 1 := mul_one 1
  have hint_p : Integrable (fun x : Ω × Ω ↦ ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p) (μ.prod μ) := by
    have hmeas_p :
        AEStronglyMeasurable (fun x : Ω × Ω ↦ ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p) (μ.prod μ) :=
      (((hmeas_τ.comp_measurable measurable_fst).inner
        (hmeas_τ.comp_measurable measurable_snd)).norm.aemeasurable.pow_const
          p).aestronglyMeasurable
    refine Integrable.of_bound hmeas_p 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one (norm_nonneg _) (hbound1 x) hp_pos.le
  have hint_2 : Integrable (fun x : Ω × Ω ↦ ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ 2) (μ.prod μ) := by
    simpa only [mul_one] using
      integrable_prod_norm_inner_pow_of_isNormalizedFamily (𝕜 := 𝕜) 1 hτ hnorm
  obtain ⟨hge1, _⟩ := firstOrder_continuous_welch_gram μ hτ hnorm hd
  have hsplit2 := MeasureTheory.integral_add_compl hΔ hint_2
  have hdiag2 :
      ∫ x in Set.diagonal Ω, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
        (μ.prod μ).real (Set.diagonal Ω) := by
    have hcongr :
        ∫ x in Set.diagonal Ω, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) =
          ∫ _x in Set.diagonal Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun x hx ↦ ?_
      rw [Set.mem_diagonal_iff] at hx
      simp [hx, inner_self_eq_norm_sq_to_K, hnorm x.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hoff2_ge :
      μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω) ≤
        ∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) := by
    linarith
  set ν : Measure (Ω × Ω) := (μ.prod μ).restrict (Set.diagonal Ω)ᶜ
  have hP_pos : 0 < p / 2 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  set P : ℝ := p / 2
  set Q : ℝ := p / (p - 2)
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [P]; linarith, ?_⟩
    dsimp only [P, Q]
    field_simp [hp_pos.ne', hp2_pos.ne']
    ring
  have hf_mem : MemLp (fun x : Ω × Ω ↦ ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ (2 : ℝ)) (ENNReal.ofReal P) ν := by
    refine MemLp.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact (((hmeas_τ.comp_measurable measurable_fst).inner
        (hmeas_τ.comp_measurable measurable_snd)).norm.aemeasurable.pow_const
          (2 : ℝ)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_one (norm_nonneg _) (hbound1 x) (by norm_num)
  have hg_mem : MemLp (fun _ : Ω × Ω ↦ (1 : ℝ)) (ENNReal.ofReal Q) ν :=
    memLp_const (1 : ℝ)
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hPQ
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) (2 : ℝ))
    (ae_of_all _ fun _ ↦ zero_le_one) hf_mem hg_mem
  have hholder_lhs :
      ∫ x, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ (2 : ℝ) * (1 : ℝ) ∂ν =
        ∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ 2 ∂(μ.prod μ) := by
    simp only [mul_one, Real.rpow_two, ν]
  have hholder_rhs1 :
      (∫ x, (‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ (2 : ℝ)) ^ P ∂ν) ^ (1 / P) =
        (∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ)) ^ (2 / p) := by
    have hfun :
        (fun x : Ω × Ω ↦ (‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ (2 : ℝ)) ^ P) =
          fun x ↦ ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p := by
      ext x
      rw [← Real.rpow_mul (norm_nonneg _)]
      congr 1
      dsimp only [P]
      ring
    rw [hfun, one_div, inv_div]
  have hholder_rhs2 :
      (∫ _x, (1 : ℝ) ^ Q ∂ν) ^ (1 / Q) =
        ((μ.prod μ).real (Set.diagonal Ω)ᶜ) ^ ((p - 2) / p) := by
    simp only [Real.one_rpow, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one, ν]
    congr 1
    dsimp only [Q]
    rw [one_div, inv_div]
  rw [hholder_lhs, hholder_rhs1, hholder_rhs2] at hholder
  have hmid :
      μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) - (μ.prod μ).real (Set.diagonal Ω) ≤
        (∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ)) ^ (2 / p) *
          ((μ.prod μ).real (Set.diagonal Ω)ᶜ) ^ ((p - 2) / p) :=
    hoff2_ge.trans hholder
  have hpow_le := Real.rpow_le_rpow hnonneg hmid hP_pos.le
  have hint_p_off_nn :
      0 ≤ ∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ) :=
    setIntegral_nonneg hΔ.compl fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hint_p_off_nn _)
    (Real.rpow_nonneg hoff_pos.le _),
    ← Real.rpow_mul hint_p_off_nn, ← Real.rpow_mul hoff_pos.le] at hpow_le
  have hexp1 : 2 / p * (p / 2) = 1 := by field_simp [hp_pos.ne']
  have hexp2 : (p - 2) / p * (p / 2) = p / 2 - 1 := by field_simp [hp_pos.ne']
  rw [hexp1, hexp2, Real.rpow_one] at hpow_le
  have hc_pow_pos : 0 < ((μ.prod μ).real (Set.diagonal Ω)ᶜ) ^ (p / 2 - 1) :=
    Real.rpow_pos_of_pos hoff_pos _
  have hoff_p_ge :
      ((μ.prod μ).real (Set.diagonal Ω)ᶜ)⁻¹ ^ (p / 2 - 1) *
          (μ.real Set.univ ^ 2 / (Module.finrank 𝕜 H : ℝ) -
            (μ.prod μ).real (Set.diagonal Ω)) ^ (p / 2) ≤
        ∫ x in (Set.diagonal Ω)ᶜ, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ) := by
    rw [Real.inv_rpow hoff_pos.le, inv_mul_le_iff₀ hc_pow_pos, mul_comm]
    exact hpow_le
  have hsplit_p := MeasureTheory.integral_add_compl hΔ hint_p
  have hdiag_p :
      ∫ x in Set.diagonal Ω, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ) =
        (μ.prod μ).real (Set.diagonal Ω) := by
    have hcongr :
        ∫ x in Set.diagonal Ω, ‖⟪τ x.1, τ x.2⟫_𝕜‖ ^ p ∂(μ.prod μ) =
          ∫ _x in Set.diagonal Ω, (1 : ℝ) ∂(μ.prod μ) := by
      refine setIntegral_congr_fun hΔ fun x hx ↦ ?_
      rw [Set.mem_diagonal_iff] at hx
      simp [hx, inner_self_eq_norm_sq_to_K, hnorm x.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
  rw [← MeasureTheory.integral_prod _ hint_p, ← hsplit_p, hdiag_p]
  linarith

end PWelchBound

end Papers.arxiv_2109_09296
