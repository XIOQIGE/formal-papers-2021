module

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2112_14189.Semimartingale

import PaperLib.Analysis.FunctionalEquation.AlmostAdditive
import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Functional Equations for the Stochastic Exponential: Section 2

This module formalizes Section 2 of `arXiv:2112.14189v1` (*Functional Equations for the Stochastic
Exponential* by B. Chikvinidze, M. Mania, and R. Tevzadze):

1. **Functional equations**: `SatisfiesLobSemimartingale` (on class `𝒮` of continuous
   semimartingales vanishing at `0`) and `SatisfiesLobElementary` (on the class `ℳ^W(I)` of
   elementary deterministic-indicator Brownian integrals), together with internal Brownian
   increment, self-equation, and origin consequences (private helpers `lob_brownian_increments`,
   `lob_brownian_self`, and `lob_zero_zero_eq_one`).
2. **Continuous classification**: full equivalence (`theorem_1_continuous_tfae`) of:
   - `(a)` `f` is continuous and strictly positive on `[0, ∞) × ℝ` and solves the semimartingale
     functional equation on `𝒮`;
   - `(b)` `f` is continuous and strictly positive on `[0, ∞) × ℝ` and solves the functional
     equation on `ℳ^W(I)`;
   - `(c)` `f u v = Real.exp (c * v - (c / 2) * u)` for all `u ≥ 0`, `v ∈ ℝ` and some `c : ℝ`.
3. **Measurable classification, counterexample, and sharp repair**:
   - `theorem_1_measurable_b'_to_c'`: every Borel-measurable strictly positive solution on `ℳ^W(I)`
     satisfies `f 0 0 = 1`, `f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u)` for every
     `u > 0`, and 2D Lebesgue a.e. equality on `[0, ∞) × ℝ`.
   - `exists_counterexample_theorem_1_c'_not_b'`: explicit counterexample on
     `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` showing that mere 2D Lebesgue a.e. agreement
     with `exp (c * v - (c / 2) * u)` does not imply the `ℳ^W(I)` equation, because `⟨M⟩_t` is
     deterministic and concentrated on null vertical slices.
   - `theorem_1_measurable_c_repaired_to_b'` and `theorem_1_measurable_iff_repaired`: exact
     necessary and sufficient slicewise-a.e. condition (`f 0 0 = 1` plus `f u =ᵐ[volume] ...` for
     every `u > 0`).
4. **Single-Brownian counterexample and analytic classification**:
   - `singleBrownianCounterexample`: `f(u, v) = exp(|(2v - u)u|^{1/3})` solves the single-Brownian
     self-equation `f(t, W_t)^2 = f(4t, 2 W_t + t)` everywhere without having exponential form.
   - `proposition_1`: every real-analytic strictly positive solution of the single-Brownian
     self-equation on `[0, ∞) × ℝ` is of the form `Real.exp (c * v - (c / 2) * u)`.

## Main declarations

* `Papers.arxiv_2112_14189.SatisfiesLobSemimartingale`, `satisfiesLobSemimartingale_def`,
  `satisfiesLobSemimartingale_iff`
* `Papers.arxiv_2112_14189.SatisfiesLobElementary`, `satisfiesLobElementary_def`,
  `satisfiesLobElementary_iff`
* `Papers.arxiv_2112_14189.theorem_1_a_to_b`, `theorem_1_c_to_a`, `theorem_1_b_to_c`,
  `theorem_1_continuous_tfae`
* `Papers.arxiv_2112_14189.theorem_1_measurable_b'_to_c'`,
  `theorem_1_measurable_c_repaired_to_b'`, `theorem_1_measurable_iff_repaired`,
  `exists_counterexample_theorem_1_c'_not_b'`
* `Papers.arxiv_2112_14189.singleBrownianCounterexample`,
  `singleBrownianCounterexample_eq_self`, `singleBrownianCounterexample_not_exp`,
  `singleBrownianCounterexample_not_satisfiesLobElementary`
* `Papers.arxiv_2112_14189.proposition_1`

## Source correspondence

* `main.tex` (Section 2, lines 278–488):
  - Functional equation (line 290): `SatisfiesLobSemimartingale`, `SatisfiesLobElementary`.
  - Theorem 1 (lines 296–402): `theorem_1_continuous_tfae`, `theorem_1_measurable_b'_to_c'`,
    `theorem_1_measurable_c_repaired_to_b'`, `theorem_1_measurable_iff_repaired`.
  - Single-Brownian counterexample (line 410): `singleBrownianCounterexample`.
  - Proposition 1 (lines 431–488): `proposition_1`.

## Formalization notes

* In `arXiv:2112.14189v1` (`main.tex`, lines 307–315 and 395–400), the equivalence `(b') ↔ (c')`
  asserts that mere 2D Lebesgue almost-everywhere agreement of `f(u, v)` with
  `exp(c * v - (c / 2) * u)` on `ℝ₊ × ℝ` implies `(b')`. Because `⟨M⟩_t` for `M ∈ ℳ^W(I)` is
  deterministic, `(⟨M⟩_t, M_t)` is singular with respect to 2D Lebesgue measure: modifying `f` on
  any single vertical line `{u₀} × ℝ` (e.g. `f u v = if u = 1 then 2 else 1`) preserves 2D a.e.
  agreement while falsifying `(b')`. See `exists_counterexample_theorem_1_c'_not_b'` and the sharp
  repair `theorem_1_measurable_iff_repaired`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-! ### 1. Functional equations on `𝒮` and `ℳ^W(I)` -/

section FunctionalEquations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Functional equation on class `𝒮` of continuous semimartingales vanishing at `0`:
for any `X, Y ∈ 𝒮` with martingale parts `M_X, M_Y`, local covariation `C`,
and sum quadratic variation `Q_XY`,
`f (Q_X t) (X t) * f (Q_Y t) (Y t) = f (Q_XY t) (X t + Y t + C t)`
holds `P`-almost surely at every `t : ℝ≥0`. -/
def SatisfiesLobSemimartingale (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (X M_X A_X Q_X Y M_Y A_Y Q_Y C Q_XY : ℝ≥0 → Ω → ℝ),
    IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
    IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
    IsLocalCovariation ℱ P M_X M_Y C →
    IsLocalPredictableQuadVar ℱ P (M_X + M_Y) Q_XY →
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      f (Q_X t ω) (X t ω) * f (Q_Y t ω) (Y t ω) =
        f (Q_XY t ω) (X t ω + Y t ω + C t ω)

/-- Definitional unfolding lemma for `SatisfiesLobSemimartingale`. -/
theorem satisfiesLobSemimartingale_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (f : ℝ → ℝ → ℝ) :
    SatisfiesLobSemimartingale ℱ P f =
      (∀ (X M_X A_X Q_X Y M_Y A_Y Q_Y C Q_XY : ℝ≥0 → Ω → ℝ),
        IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
        IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
        IsLocalCovariation ℱ P M_X M_Y C →
        IsLocalPredictableQuadVar ℱ P (M_X + M_Y) Q_XY →
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          f (Q_X t ω) (X t ω) * f (Q_Y t ω) (Y t ω) =
            f (Q_XY t ω) (X t ω + Y t ω + C t ω)) := rfl

/-- Definitional `↔` characterization of `SatisfiesLobSemimartingale`. -/
@[simp, grind =]
theorem satisfiesLobSemimartingale_iff (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (f : ℝ → ℝ → ℝ) :
    SatisfiesLobSemimartingale ℱ P f ↔
      ∀ (X M_X A_X Q_X Y M_Y A_Y Q_Y C Q_XY : ℝ≥0 → Ω → ℝ),
        IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
        IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
        IsLocalCovariation ℱ P M_X M_Y C →
        IsLocalPredictableQuadVar ℱ P (M_X + M_Y) Q_XY →
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
          f (Q_X t ω) (X t ω) * f (Q_Y t ω) (Y t ω) =
            f (Q_XY t ω) (X t ω + Y t ω + C t ω) := Iff.rfl

/-- Functional equation on the elementary Brownian integral class `ℳ^W(I)`: for any `s₁ ≤ t₁`,
`s₂ ≤ t₂`, and `t : ℝ≥0`, writing `h₁ = detIccIntegrand s₁ t₁` and `h₂ = detIccIntegrand s₂ t₂`,
`f (itoQuadVar h₁ t) (hW.itoIntegral h₁ t) * f (itoQuadVar h₂ t) (hW.itoIntegral h₂ t) =
f (itoQuadVar (h₁ + h₂) t) (hW.itoIntegral (h₁ + h₂) t + itoCovariation h₁ h₂ t)` `P`-a.s. -/
def SatisfiesLobElementary {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (s₁ t₁ s₂ t₂ : ℝ≥0), s₁ ≤ t₁ → s₂ ≤ t₂ → ∀ t : ℝ≥0,
    let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
    let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
    ∀ᵐ ω ∂P,
      f (itoQuadVar h₁ t ω) (hW.itoIntegral h₁ t ω) *
        f (itoQuadVar h₂ t ω) (hW.itoIntegral h₂ t ω) =
      f (itoQuadVar (h₁ + h₂) t ω)
        (hW.itoIntegral (h₁ + h₂) t ω + itoCovariation h₁ h₂ t ω)

/-- Definitional unfolding lemma for `SatisfiesLobElementary`. -/
theorem satisfiesLobElementary_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ → ℝ) :
    SatisfiesLobElementary hW f =
      (∀ (s₁ t₁ s₂ t₂ : ℝ≥0), s₁ ≤ t₁ → s₂ ≤ t₂ → ∀ t : ℝ≥0,
        let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
        let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
        ∀ᵐ ω ∂P,
          f (itoQuadVar h₁ t ω) (hW.itoIntegral h₁ t ω) *
            f (itoQuadVar h₂ t ω) (hW.itoIntegral h₂ t ω) =
          f (itoQuadVar (h₁ + h₂) t ω)
            (hW.itoIntegral (h₁ + h₂) t ω + itoCovariation h₁ h₂ t ω)) := rfl

/-- Definitional `↔` characterization of `SatisfiesLobElementary`. -/
@[simp, grind =]
theorem satisfiesLobElementary_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ → ℝ) :
    SatisfiesLobElementary hW f ↔
      ∀ (s₁ t₁ s₂ t₂ : ℝ≥0), s₁ ≤ t₁ → s₂ ≤ t₂ → ∀ t : ℝ≥0,
        let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
        let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
        ∀ᵐ ω ∂P,
          f (itoQuadVar h₁ t ω) (hW.itoIntegral h₁ t ω) *
            f (itoQuadVar h₂ t ω) (hW.itoIntegral h₂ t ω) =
          f (itoQuadVar (h₁ + h₂) t ω)
            (hW.itoIntegral (h₁ + h₂) t ω + itoCovariation h₁ h₂ t ω) := Iff.rfl

end FunctionalEquations

/-! ### 2. Private Gaussian, bracket, and Brownian helpers -/

section PrivateHelpers

private lemma integrableOn_detIcc_mul {Ω : Type*} (s₁ t₁ s₂ t₂ u : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun r ↦ detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₂ t₂ r ω)
      (Ioc 0 u) nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 u)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine Integrable.of_bound ?_ 1 (.of_forall fun r ↦ ?_)
  · exact ((measurable_const.indicator measurableSet_Icc).mul
      (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
  · change ‖Set.indicator (Icc s₁ t₁) 1 r * Set.indicator (Icc s₂ t₂) 1 r‖ ≤ 1
    by_cases h1 : r ∈ Icc s₁ t₁ <;> by_cases h2 : r ∈ Icc s₂ t₂ <;> simp [h1, h2]

private lemma itoQuadVar_add_detIcc {Ω : Type*} (s₁ t₁ s₂ t₂ u : ℝ≥0) (ω : Ω) :
    itoQuadVar (detIccIntegrand s₁ t₁ + detIccIntegrand s₂ t₂) u ω =
      itoQuadVar (detIccIntegrand s₁ t₁) u ω +
        2 * itoCovariation (detIccIntegrand s₁ t₁) (detIccIntegrand s₂ t₂) u ω +
        itoQuadVar (detIccIntegrand s₂ t₂) u ω := by
  have i11 := integrableOn_detIcc_mul s₁ t₁ s₁ t₁ u ω
  have i12 : IntegrableOn
      (fun r ↦ 2 * (detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₂ t₂ r ω))
      (Ioc 0 u) nnvolume :=
    (integrableOn_detIcc_mul s₁ t₁ s₂ t₂ u ω).const_mul 2
  have i112 : IntegrableOn
      (fun r ↦ detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₁ t₁ r ω +
        2 * (detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₂ t₂ r ω))
      (Ioc 0 u) nnvolume := i11.add i12
  have i22 := integrableOn_detIcc_mul s₂ t₂ s₂ t₂ u ω
  simp only [itoQuadVar_apply, itoCovariation_apply, Pi.add_apply, sq]
  rw [show (fun r ↦ (detIccIntegrand s₁ t₁ r ω + detIccIntegrand s₂ t₂ r ω) *
      (detIccIntegrand s₁ t₁ r ω + detIccIntegrand s₂ t₂ r ω)) =
      (fun r ↦ (detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₁ t₁ r ω +
        2 * (detIccIntegrand s₁ t₁ r ω * detIccIntegrand s₂ t₂ r ω)) +
        detIccIntegrand s₂ t₂ r ω * detIccIntegrand s₂ t₂ r ω) by ext r; ring,
    integral_add i112 i22, integral_add i11 i12, integral_const_mul]

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact one_ne_zero (by
    rw [← measure_univ (μ := P), eq_empty_of_isEmpty (univ : Set Ω), measure_empty])

private lemma ae_pullback_eq_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hZ : HasLaw Z (gaussianReal μ v) P) {g₁ g₂ : ℝ → ℝ} (hg : g₁ =ᵐ[volume] g₂) :
    ∀ᵐ ω ∂P, g₁ (Z ω) = g₂ (Z ω) := by
  let S : Set ℝ := {x : ℝ | g₁ x ≠ g₂ x}
  let T : Set ℝ := toMeasurable volume S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable volume S
  have hST : S ⊆ T := subset_toMeasurable volume S
  have hT_vol : volume T = 0 := (measure_toMeasurable S).trans (ae_iff.mp hg)
  have hT_gauss : gaussianReal μ v T = 0 := gaussianReal_absolutelyContinuous μ hv hT_vol
  have hPT : P (Z ⁻¹' T) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hT_meas, hZ.map_eq, hT_gauss]
  exact ae_iff.mpr (measure_mono_null (fun ω (hω : g₁ (Z ω) ≠ g₂ (Z ω)) ↦ hST hω) hPT)

private lemma ae_eq_of_hasLaw_gaussianReal_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ} {s r : ℝ≥0} (hs : s ≠ 0) (hr : r ≠ 0)
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((gaussianReal 0 s).prod (gaussianReal 0 r)) P)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hP : ∀ᵐ ω ∂P, (X ω, Y ω) ∉ A) :
    volume.prod volume A = 0 := by
  have hPA : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' A) = 0 := by
    convert ae_iff.mp hP using 2
    ext ω
    simp
  have hgauss : ((gaussianReal 0 s).prod (gaussianReal 0 r)) A = 0 := by
    rw [← hXY.map_eq, Measure.map_apply_of_aemeasurable hXY.aemeasurable hA]
    exact hPA
  exact (gaussianReal_absolutelyContinuous' 0 hs).prod
    (gaussianReal_absolutelyContinuous' 0 hr) hgauss

private lemma lob_brownian_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (hf : SatisfiesLobElementary hW f) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, f s (W s ω) * f (t - s) (W t ω - W s ω) = f t (W t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let h₁ := detIccIntegrand (Ω := Ω) 0 s
  let h₂ := detIccIntegrand (Ω := Ω) s t
  let h₀ := detIccIntegrand (Ω := Ω) 0 t
  have h₁_bi := brownianIntegrable_detIcc hW 0 s
  have h₂_bi := brownianIntegrable_detIcc hW s t
  have h₀_bi := brownianIntegrable_detIcc hW 0 t
  have hcongr_sum : hW.itoIntegral (h₁ + h₂) ≡ᵐ[P] hW.itoIntegral h₀ := by
    refine hW.itoIntegral_congr_indist hc (h₁_bi.add h₂_bi)
      h₀_bi.isStronglyPredictable fun T ↦ ?_
    have hnull : ((timeMeasure T).prod P) ({s} ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, ← nnvolume_def,
        le_antisymm ((Measure.restrict_apply_le (Ioc 0 T) {s}).trans_eq (measure_singleton s))
          bot_le, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨r, ω⟩ hr
    have hne : r ≠ s := fun h0 ↦ hr ⟨h0, trivial⟩
    change Set.indicator (Icc 0 s) (1 : ℝ≥0 → ℝ) r + Set.indicator (Icc s t) (1 : ℝ≥0 → ℝ) r =
      Set.indicator (Icc 0 t) (1 : ℝ≥0 → ℝ) r
    by_cases h1 : r ∈ Icc 0 s <;> by_cases h2 : r ∈ Icc s t
    · exact False.elim (hne (le_antisymm h1.2 h2.1))
    · have ht : r ∈ Icc 0 t := ⟨h1.1, h1.2.trans hst⟩
      simp [h1, h2, ht]
    · have ht : r ∈ Icc 0 t := ⟨zero_le.trans h2.1, h2.2⟩
      simp [h1, h2, ht]
    · have ht : r ∉ Icc 0 t := fun h ↦ by
        rcases le_or_gt r s with hrs | hsr
        · exact h1 ⟨h.1, hrs⟩
        · exact h2 ⟨hsr.le, h.2⟩
      simp [h1, h2, ht]
  have hI₁ : hW.itoIntegral h₁ t =ᵐ[P] W s := by
    filter_upwards [(itoIntegral_detIcc_indist hW hc zero_le).ae_eq_eval t,
      hW.eval_zero_ae_eq_zero] with ω hω h0
    have hω' : hW.itoIntegral h₁ t ω = W (min t s) ω - W (min t 0) ω := hω
    simpa [min_eq_right hst, _root_.min_zero, h0] using hω'
  have hI₀ : hW.itoIntegral h₀ t =ᵐ[P] W t := by
    filter_upwards [(itoIntegral_detIcc_indist hW hc zero_le).ae_eq_eval t,
      hW.eval_zero_ae_eq_zero] with ω hω h0
    have hω' : hW.itoIntegral h₀ t ω = W (min t t) ω - W (min t 0) ω := hω
    simpa [min_self, _root_.min_zero, h0] using hω'
  filter_upwards [hf 0 s s t zero_le hst t, hI₁, itoIntegral_detIcc_ae_eq hW hc hst,
    hcongr_sum.ae_eq_eval t, hI₀] with ω hlob hi1 hi2 hsum hi0
  have hq1 : itoQuadVar h₁ t ω = (s : ℝ) := itoQuadVar_detIcc_zero_left hst ω
  have hq2 : itoQuadVar h₂ t ω = (t : ℝ) - s := itoQuadVar_detIcc hst ω
  have hcov : itoCovariation h₁ h₂ t ω = 0 := itoCovariation_detIcc_zero s t t ω
  have hq12 : itoQuadVar (h₁ + h₂) t ω = (t : ℝ) := by
    rw [itoQuadVar_add_detIcc, hq1, hq2, hcov]
    ring
  rw [hq1, hq2, hq12, hcov, add_zero, hi1, hi2, hsum, hi0] at hlob
  exact hlob

private lemma lob_brownian_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (hf : SatisfiesLobElementary hW f) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, f t (W t ω) ^ 2 = f (4 * t) (2 * W t ω + t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let h := detIccIntegrand (Ω := Ω) 0 t
  have h_bi := brownianIntegrable_detIcc hW 0 t
  have hI1 : hW.itoIntegral h t =ᵐ[P] W t := by
    filter_upwards [(itoIntegral_detIcc_indist hW hc zero_le).ae_eq_eval t,
      hW.eval_zero_ae_eq_zero] with ω hω h0
    have hω' : hW.itoIntegral h t ω = W (min t t) ω - W (min t 0) ω := hω
    simpa [min_self, _root_.min_zero, h0] using hω'
  have hI2 : hW.itoIntegral (h + h) t =ᵐ[P] fun ω ↦ 2 * W t ω := by
    filter_upwards [(hW.itoIntegral_add_indist hc h_bi h_bi).ae_eq_eval t, hI1] with ω hadd hi
    have hadd' : hW.itoIntegral (h + h) t ω = hW.itoIntegral h t ω + hW.itoIntegral h t ω := hadd
    rw [hadd', hi]
    ring
  filter_upwards [hf 0 t 0 t zero_le zero_le t, hI1, hI2] with ω hlob hi1 hi2
  have hq : itoQuadVar h t ω = (t : ℝ) := itoQuadVar_detIcc_zero_left le_rfl ω
  have hcov : itoCovariation h h t ω = (t : ℝ) := by
    rw [itoCovariation_self]; exact hq
  have hq12 : itoQuadVar (h + h) t ω = 4 * (t : ℝ) := by
    rw [itoQuadVar_add_detIcc, hq, hcov]
    ring
  rw [hq, hq12, hcov, hi1, hi2, ← sq] at hlob
  exact hlob

private lemma lob_zero_zero_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (hf : SatisfiesLobElementary hW f) (hf0 : 0 < f 0 0) :
    f 0 0 = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ := ((lob_brownian_self hW hc hf 0).and hW.eval_zero_ae_eq_zero).exists
  have heq : f 0 0 ^ 2 = f 0 0 := by simpa [hω.2] using hω.1
  nlinarith

private lemma hasLaw_itoIntegral_detIcc_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {s₁ t₁ s₂ t₂ : ℝ≥0} (hs₁t₁ : s₁ ≤ t₁) (hs₂t₂ : s₂ ≤ t₂) (t : ℝ≥0) :
    HasLaw (hW.itoIntegral (detIccIntegrand s₁ t₁ + detIccIntegrand s₂ t₂) t)
      (gaussianReal 0 (∫ r in Ioc 0 t,
        (Set.indicator (Icc s₁ t₁) (1 : ℝ≥0 → ℝ) r +
          Set.indicator (Icc s₂ t₂) (1 : ℝ≥0 → ℝ) r) ^ 2 ∂nnvolume).toNNReal) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
  let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
  let k : ℝ≥0 → ℝ := fun r ↦ Set.indicator (Icc s₁ t₁) 1 r + Set.indicator (Icc s₂ t₂) 1 r
  have h₁_bi := brownianIntegrable_detIcc hW s₁ t₁
  have h₂_bi := brownianIntegrable_detIcc hW s₂ t₂
  let Z := hW.itoIntegral (h₁ + h₂) t
  let Y : Ω → ℝ := fun ω ↦
    (W (min t t₁) ω - W (min t s₁) ω) + (W (min t t₂) ω - W (min t s₂) ω)
  have hZY : Z =ᵐ[P] Y := by
    filter_upwards [(hW.itoIntegral_add_indist hc h₁_bi h₂_bi).ae_eq_eval t,
      (itoIntegral_detIcc_indist hW hc hs₁t₁).ae_eq_eval t,
      (itoIntegral_detIcc_indist hW hc hs₂t₂).ae_eq_eval t] with ω hadd h1 h2
    have hadd' : Z ω = hW.itoIntegral h₁ t ω + hW.itoIntegral h₂ t ω := hadd
    have h1' : hW.itoIntegral h₁ t ω = W (min t t₁) ω - W (min t s₁) ω := h1
    have h2' : hW.itoIntegral h₂ t ω = W (min t t₂) ω - W (min t s₂) ω := h2
    rw [hadd', h1', h2']
  let I : Finset ℝ≥0 := {min t t₁, min t s₁, min t t₂, min t s₂}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj ⟨min t t₁, by simp [I]⟩ -
      ContinuousLinearMap.proj ⟨min t s₁, by simp [I]⟩) +
    (ContinuousLinearMap.proj ⟨min t t₂, by simp [I]⟩ -
      ContinuousLinearMap.proj ⟨min t s₂, by simp [I]⟩)
  have hYL : Y = L ∘ (fun ω ↦ I.restrict (W · ω)) := by
    ext ω; simp [L, Finset.restrict_def, Y]
  have hY_gauss : HasGaussianLaw Y P := by
    rw [hYL]
    exact (hW.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw I).map L
  have hZ_gauss : HasGaussianLaw Z P := hY_gauss.congr hZY.symm
  have hmean : P[Z] = 0 := hW.integral_itoIntegral_eq_zero hc (h₁_bi.add h₂_bi) t
  have hvar : Var[Z; P] = ∫ r in Ioc 0 t, k r ^ 2 ∂nnvolume := by
    rw [variance_eq_integral hZ_gauss.aemeasurable, hmean]
    simp_rw [sub_zero]
    change ∫ ω, hW.itoIntegral (fun u ω ↦ h₁ u ω + h₂ u ω) t ω ^ 2 ∂P = _
    rw [hW.integral_sq_itoIntegral hc (h₁_bi.add h₂_bi) t]
    have hconst : (fun p : ℝ≥0 × Ω ↦ ((fun u ω ↦ h₁ u ω + h₂ u ω) p.1 p.2) ^ 2) =
        fun p ↦ (k p.1 ^ 2) * (1 : ℝ) := by
      ext ⟨r, ω⟩
      simp [k, h₁, h₂, detIccIntegrand_apply]
    rw [hconst, integral_prod_mul (f := fun r ↦ k r ^ 2) (g := fun _ : Ω ↦ (1 : ℝ))]
    simp [timeMeasure_def, nnvolume_def]
  refine ⟨hZ_gauss.aemeasurable, ?_⟩
  rw [hZ_gauss.map_eq_gaussianReal, hmean, hvar]

end PrivateHelpers

/-! ### 3. Continuous classification on `𝒮` and `ℳ^W(I)` -/

section Theorem1Continuous

/-- `(a) → (b)`: any solution of the functional equation on class `𝒮` solves it on `ℳ^W(I)`. -/
theorem theorem_1_a_to_b {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf : SatisfiesLobSemimartingale ℱ P f) :
    SatisfiesLobElementary hW f := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro s₁ t₁ s₂ t₂ _ _ t
  let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
  let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
  have h₁_bi := brownianIntegrable_detIcc hW s₁ t₁
  have h₂_bi := brownianIntegrable_detIcc hW s₂ t₂
  have hX := isContinuousSemimartingaleDecomp_itoIntegral hW hc h₁_bi
  have hY := isContinuousSemimartingaleDecomp_itoIntegral hW hc h₂_bi
  have hC := isLocalCovariation_itoIntegral hW hc h₁_bi h₂_bi
  have hQ₁₂_base := IsLocalPredictableQuadVar.of_isPredictableQuadVar
    (hW.isPredictableQuadVar_itoIntegral hc (h₁_bi.add h₂_bi))
  have hadd := hW.itoIntegral_add_indist hc h₁_bi h₂_bi
  have hQ₁₂ : IsLocalPredictableQuadVar ℱ P
      (hW.itoIntegral h₁ + hW.itoIntegral h₂) (itoQuadVar (h₁ + h₂)) := by
    refine hQ₁₂_base.congr_indist
      (isStronglyPredictable_itoQuadVar (h₁_bi.add h₂_bi).isStronglyPredictable).stronglyAdapted
      ((ae_continuous_itoQuadVar (h₁_bi.add h₂_bi).locallyBrownianIntegrable).and
        (ae_monotone_itoQuadVar (h₁_bi.add h₂_bi).locallyBrownianIntegrable)) ?_ hadd .rfl
    exact IsStronglyPredictable.isStronglyProgressive
      ((((hW.isStronglyPredictable_itoIntegral hc h₁_bi).add
        (hW.isStronglyPredictable_itoIntegral hc h₂_bi)).pow 2).sub
        (isStronglyPredictable_itoQuadVar (h₁_bi.add h₂_bi).isStronglyPredictable))
  filter_upwards [hf (hW.itoIntegral h₁) (hW.itoIntegral h₁) 0 (itoQuadVar h₁)
      (hW.itoIntegral h₂) (hW.itoIntegral h₂) 0 (itoQuadVar h₂)
      (itoCovariation h₁ h₂) (itoQuadVar (h₁ + h₂)) hX hY hC hQ₁₂ t,
    hadd.ae_eq_eval t] with ω hsem hsum
  have hsum' : hW.itoIntegral (h₁ + h₂) t ω = hW.itoIntegral h₁ t ω + hW.itoIntegral h₂ t ω :=
    hsum
  rw [← hsum'] at hsem
  exact hsem

/-- `(c) → (a)`: every exponential function `f u v = exp (c * v - (c / 2) * u)` solves the
semimartingale functional equation on `𝒮`. -/
theorem theorem_1_c_to_a {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u)) :
    SatisfiesLobSemimartingale ℱ P f := by
  intro X M_X A_X Q_X Y M_Y A_Y Q_Y C Q_XY hX hY hC hQ_XY t
  have hadd := IsLocalPredictableQuadVar.add_eq_indist
    hX.ae_continuous_martingale hY.ae_continuous_martingale
    hX.isLocalPredictableQuadVar hY.isLocalPredictableQuadVar hC hQ_XY
  filter_upwards [hX.isLocalPredictableQuadVar.nonneg_ae,
    hY.isLocalPredictableQuadVar.nonneg_ae, hQ_XY.nonneg_ae,
    hadd.ae_eq_eval t] with ω hqx hqy hqxy hsum
  have hsum' : Q_XY t ω = Q_X t ω + 2 * C t ω + Q_Y t ω := hsum
  rw [hf _ (hqx t) _, hf _ (hqy t) _, hf _ (hqxy t) _, ← Real.exp_add, hsum']
  congr 1
  ring

/-- `(b) → (c)`: every continuous strictly positive solution of the `ℳ^W(I)` functional equation
has the form `f u v = Real.exp (c * v - (c / 2) * u)` for all `u ≥ 0`, `v ∈ ℝ`. -/
theorem theorem_1_b_to_c {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f) :
    ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcont_t : ∀ s : ℝ, 0 ≤ s → Continuous (fun x : ℝ ↦ f s x) := fun s hs ↦
    continuousOn_univ.mp (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hs, mem_univ _⟩)
  have hprod : ∀ (s r : ℝ≥0), 0 < s → 0 < r → ∀ x y : ℝ,
      f s x * f r y = f (s + r : ℝ) (x + y) := by
    intro s r hs hr x y
    let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | f s p.1 * f r p.2 ≠ f (s + r : ℝ) (p.1 + p.2)}
    have hU_open : IsOpen U := isClosed_diagonal.isOpen_compl.preimage
      (((hcont_t s s.coe_nonneg).comp continuous_fst).mul
        ((hcont_t r r.coe_nonneg).comp continuous_snd) |>.prodMk
        ((hcont_t ((s : ℝ) + r) (add_nonneg s.coe_nonneg r.coe_nonneg)).comp
          (continuous_fst.add continuous_snd)))
    by_contra hne
    have hU_ne : U.Nonempty := ⟨(x, y), hne⟩
    have hU_vol : 0 < volume.prod volume U := hU_open.measure_pos (volume.prod volume) hU_ne
    have hinc := lob_brownian_increments hW hc hf_lob (le_self_add : s ≤ s + r)
    have hind : IndepFun (W s) (W (s + r) - W s) P :=
      (IndepFun_iff_Indep _ _ _).2
        (indep_of_indep_of_le_left (hW.indep_sub le_self_add).symm (hW.adapted s).comap_le)
    have hlaw_pair := hind.hasLaw_prod (hW.hasLaw_eval s) (hW.hasLaw_sub_of_le le_self_add)
    have hnot : ∀ᵐ ω ∂P, (W s ω, W (s + r) ω - W s ω) ∉ U := by
      filter_upwards [hinc] with ω hω
      simp only [U, mem_ofPred_eq, not_not, add_tsub_cancel_left, NNReal.coe_add] at hω ⊢
      simpa only [add_sub_cancel] using hω
    have hzero := ae_eq_of_hasLaw_gaussianReal_prod hs.ne' hr.ne'
      (by simpa [add_tsub_cancel_left] using hlaw_pair) hU_open.measurableSet hnot
    exact hU_vol.ne' hzero
  have hcont_zero : ContinuousOn (fun u : ℝ ↦ f u 0) (Ioi 0) :=
    hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun u hu ↦ ⟨(le_of_lt hu), mem_univ _⟩
  have hmul_zero : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), f u 0 * f v 0 = f (u + v) 0 := by
    intro u hu v hv
    have h00 : f u 0 * f v 0 = f (u + v) (0 + 0) :=
      hprod ⟨u, le_of_lt hu⟩ ⟨v, le_of_lt hv⟩ (NNReal.coe_lt_coe.mp hu)
        (NNReal.coe_lt_coe.mp hv) 0 0
    simpa only [add_zero] using h00
  obtain ⟨b, hb⟩ := Real.exists_eq_exp_mul_of_continuousOn_Ioi_add_mul_eq_self hcont_zero
    (fun u hu ↦ hf_pos u (le_of_lt hu) 0) fun u hu v hv ↦ (hmul_zero u hu v hv).symm
  obtain ⟨c, a₁, b₁, _, hf1, _⟩ := Real.exists_eq_exp_mul_of_continuous_mul_eq
    (hcont_t 1 zero_le_one) (hcont_t 1 zero_le_one) (hcont_t 2 (by norm_num))
    (fun x ↦ hf_pos 1 zero_le_one x) (fun y ↦ hf_pos 1 zero_le_one y)
    (fun z ↦ hf_pos 2 (by norm_num) z)
    (fun x y ↦ by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hprod 1 1 zero_lt_one zero_lt_one x y)
  have hpos_form : ∀ s : ℝ, 0 < s → ∀ x : ℝ, f s x = Real.exp (c * x + b * s) := by
    intro s hs x
    let s₀ : ℝ≥0 := ⟨s, hs.le⟩
    obtain ⟨c_s, a_s, b_s, hfs, hf1s, _⟩ := Real.exists_eq_exp_mul_of_continuous_mul_eq
      (hcont_t s hs.le) (hcont_t 1 zero_le_one) (hcont_t (s + 1) (by linarith))
      (fun u ↦ hf_pos s hs.le u) (fun v ↦ hf_pos 1 zero_le_one v)
      (fun w ↦ hf_pos (s + 1) (by linarith) w)
      (fun u v ↦ hprod s₀ 1 (NNReal.coe_lt_coe.mp hs) zero_lt_one u v)
    have hcs : c_s = c := by
      have h0 := Real.exp_injective ((hf1s 0).symm.trans (hf1 0))
      have h1 := Real.exp_injective ((hf1s 1).symm.trans (hf1 1))
      linarith
    have has : a_s = b * s := by
      have h0 := Real.exp_injective ((hfs 0).symm.trans (hb s hs))
      linarith
    rw [hfs x, hcs, has]
  have hzero_form : ∀ v : ℝ, f 0 v = Real.exp (c * v + b * 0) := by
    intro v
    have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), v)) atTop (𝓝 (0, v)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
    have hmem : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1), v) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
      .of_forall fun n ↦ mem_prod.mpr ⟨show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity, mem_univ _⟩
    have hlim_f : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1)) v) atTop (𝓝 (f 0 v)) :=
      (hf_cont (0, v) ⟨le_rfl, mem_univ _⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend hmem)
    have hlim_e : Tendsto (fun n : ℕ ↦ Real.exp (c * v + b * (1 / ((n : ℝ) + 1)))) atTop
        (𝓝 (Real.exp (c * v + b * 0))) := by
      refine (Real.continuous_exp.continuousAt.tendsto.comp ?_)
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    exact tendsto_nhds_unique hlim_f (hlim_e.congr fun n ↦ (hpos_form _ (by positivity) v).symm)
  have hfull : ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v + b * u) := fun u hu v ↦ by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · exact hzero_form v
    · exact hpos_form u hpos v
  obtain ⟨ω, hω⟩ := (lob_brownian_self hW hc hf_lob 1).exists
  have h1 : f 1 (W 1 ω) = Real.exp (c * W 1 ω + b * 1) := hfull 1 zero_le_one (W 1 ω)
  have h4 : f 4 (2 * W 1 ω + 1) = Real.exp (c * (2 * W 1 ω + 1) + b * 4) :=
    hfull 4 (by norm_num) (2 * W 1 ω + 1)
  simp only [NNReal.coe_one] at hω
  rw [show (4 * (1 : ℝ)) = 4 by norm_num, h1, h4, ← Real.exp_nat_mul] at hω
  have hlin := Real.exp_injective hω
  norm_num at hlin
  have hb_eq : b = -(c / 2) := by linarith
  refine ⟨c, fun u hu v ↦ ?_⟩
  rw [hfull u hu v, hb_eq]
  congr 1
  ring

/-- **Continuous characterization**: for continuous strictly positive functions on `[0, ∞) × ℝ`,
solving the semimartingale functional equation on `𝒮`, solving the elementary Brownian integral
functional equation on `ℳ^W(I)`, and having the exponential form `exp(cv - (c/2)u)` are all
equivalent. -/
theorem theorem_1_continuous_tfae {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (f : ℝ → ℝ → ℝ) :
    List.TFAE
      [ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
          (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ SatisfiesLobSemimartingale ℱ P f,
        ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
          (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ SatisfiesLobElementary hW f,
        ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u)] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  tfae_have 1 → 2 := fun ⟨hcont, hpos, hlob⟩ ↦ ⟨hcont, hpos, theorem_1_a_to_b hW hc hlob⟩
  tfae_have 2 → 3 := fun ⟨hcont, hpos, hlob⟩ ↦ theorem_1_b_to_c hW hc hcont hpos hlob
  tfae_have 3 → 1 := by
    rintro ⟨c, hform⟩
    have hcont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) := by
      have hg : Continuous (fun p : ℝ × ℝ ↦ Real.exp (c * p.2 - (c / 2) * p.1)) := by fun_prop
      exact hg.continuousOn.congr fun p hp ↦ hform p.1 hp.1 p.2
    exact ⟨hcont, fun u hu v ↦ by rw [hform u hu v]; exact Real.exp_pos _,
      theorem_1_c_to_a hform⟩
  tfae_finish

end Theorem1Continuous

/-! ### 4. Measurable classification, counterexample, and sharp repair -/

section Theorem1Measurable

/-- `(b') → (c')`: any Borel-measurable strictly positive solution of the `ℳ^W(I)` functional
equation satisfies `f 0 0 = 1`, `f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u)` for every
`u > 0`, and 2D Lebesgue a.e. agreement on `[0, ∞) × ℝ`. -/
theorem theorem_1_measurable_b'_to_c' {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) (hf_lob : SatisfiesLobElementary hW f) :
    ∃ c : ℝ,
      f 0 0 = 1 ∧
      (∀ u : ℝ, 0 < u → f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u)) ∧
      (Function.uncurry f =ᵐ[(volume.restrict (Set.Ici 0)).prod volume]
        fun p : ℝ × ℝ ↦ Real.exp (c * p.2 - (c / 2) * p.1)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f₀ : ℝ → ℝ → ℝ := fun u v ↦ if 0 ≤ u then f u v else 1
  have hf₀_meas : Measurable (Function.uncurry f₀) := hf_meas
  have hf₀_pos : ∀ u v : ℝ, 0 < f₀ u v := fun u v ↦ by
    by_cases hu : 0 ≤ u
    · simpa [f₀, hu] using hf_pos u hu v
    · simp [f₀, hu]
  have hf₀_slice : ∀ u : ℝ, Measurable (f₀ u) := fun u ↦
    hf₀_meas.comp (measurable_const.prodMk measurable_id)
  have hae_prod : ∀ (s r : ℝ≥0), 0 < s → 0 < r →
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f s p.1 * f r p.2 = f (s + r : ℝ) (p.1 + p.2) := by
    intro s r hs hr
    let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | f₀ s p.1 * f₀ r p.2 ≠ f₀ (s + r : ℝ) (p.1 + p.2)}
    have hA_meas : MeasurableSet A := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ f₀ s p.1 * f₀ r p.2) :=
        ((hf₀_slice s).comp measurable_fst).mul ((hf₀_slice r).comp measurable_snd)
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ f₀ ((s : ℝ) + r) (p.1 + p.2)) :=
        (hf₀_slice ((s : ℝ) + r)).comp (measurable_fst.add measurable_snd)
      exact (hm1.prodMk hm2) isClosed_diagonal.isOpen_compl.measurableSet
    have hind : IndepFun (W s) (W (s + r) - W s) P :=
      (IndepFun_iff_Indep _ _ _).2
        (indep_of_indep_of_le_left (hW.indep_sub le_self_add).symm (hW.adapted s).comap_le)
    have hlaw_pair := hind.hasLaw_prod (hW.hasLaw_eval s) (hW.hasLaw_sub_of_le le_self_add)
    have hinc := lob_brownian_increments hW hc hf_lob (le_self_add : s ≤ s + r)
    have hnot : ∀ᵐ ω ∂P, (W s ω, W (s + r) ω - W s ω) ∉ A := by
      filter_upwards [hinc] with ω hω
      have hsr : 0 ≤ (s : ℝ) + r := add_nonneg s.coe_nonneg r.coe_nonneg
      simp only [A, mem_ofPred_eq, not_not, f₀, s.coe_nonneg, r.coe_nonneg, hsr, ↓reduceIte,
        add_tsub_cancel_left, NNReal.coe_add] at hω ⊢
      simpa only [add_sub_cancel] using hω
    have hzero := ae_eq_of_hasLaw_gaussianReal_prod hs.ne' hr.ne'
      (by simpa [add_tsub_cancel_left] using hlaw_pair) hA_meas hnot
    have hcomp := (ae_iff.mpr hzero)
    refine hcomp.mono fun p hp ↦ ?_
    have hsr : 0 ≤ (s : ℝ) + r := add_nonneg s.coe_nonneg r.coe_nonneg
    simpa [A, f₀, s.coe_nonneg, r.coe_nonneg, hsr] using hp
  obtain ⟨c, a₁, b₁, _, hf1, _⟩ := Real.exists_eq_exp_mul_ae_of_ae_mul_eq
    (hf₀_slice 1).aemeasurable (hf₀_slice 1).aemeasurable (hf₀_slice 2).aemeasurable
    (.of_forall fun x ↦ hf₀_pos 1 x) (.of_forall fun y ↦ hf₀_pos 1 y)
    (.of_forall fun z ↦ hf₀_pos 2 z)
    ((hae_prod 1 1 zero_lt_one zero_lt_one).mono fun p hp ↦ by
      simpa [f₀, show (1 : ℝ) + 1 = 2 by norm_num] using hp)
  have hf_slice_exp : ∀ s : ℝ, 0 < s → ∃ a : ℝ, f s =ᵐ[volume] fun x ↦ Real.exp (c * x + a) := by
    intro s hs
    let s₀ : ℝ≥0 := ⟨s, hs.le⟩
    obtain ⟨c_s, a_s, b_s, hfs, hf1s, _⟩ := Real.exists_eq_exp_mul_ae_of_ae_mul_eq
      (hf₀_slice s).aemeasurable (hf₀_slice 1).aemeasurable (hf₀_slice (s + 1)).aemeasurable
      (.of_forall fun x ↦ hf₀_pos s x) (.of_forall fun y ↦ hf₀_pos 1 y)
      (.of_forall fun z ↦ hf₀_pos (s + 1) z)
      ((hae_prod s₀ 1 (NNReal.coe_lt_coe.mp hs) zero_lt_one).mono fun p
          (hp : f s p.1 * f 1 p.2 = f (s + 1) (p.1 + p.2)) ↦ by
        simpa [f₀, hs.le, add_nonneg hs.le zero_le_one] using hp)
    have heq_aff : (fun y : ℝ ↦ c_s * y + b_s) =ᵐ[volume] fun y : ℝ ↦ c * y + b₁ := by
      filter_upwards [hf1s, hf1] with y hy1 hy2
      exact Real.exp_injective (by simpa [f₀] using hy1.symm.trans hy2)
    have hcs : c_s = c := (Real.eq_of_add_mul_ae_eq_add_mul heq_aff).1
    refine ⟨a_s, hfs.mono fun x hx ↦ ?_⟩
    simpa [f₀, hs.le, hcs] using hx
  let ψ : ℝ → ℝ → ℝ := fun s x ↦ Real.arctan (Real.log (f₀ s x) - c * x)
  have hψ_sm : StronglyMeasurable (Function.uncurry ψ) := by
    refine Measurable.stronglyMeasurable ?_
    exact Real.continuous_arctan.measurable.comp
      ((Real.measurable_log.comp hf₀_meas).sub (measurable_const.mul measurable_snd))
  let I : ℝ → ℝ := fun s ↦ ∫ x in Icc (0 : ℝ) 1, ψ s x
  have hI_meas : Measurable I :=
    (hψ_sm.integral_prod_right (ν := volume.restrict (Icc (0 : ℝ) 1))).measurable
  let β : ℝ → ℝ := fun s ↦ Real.tan (I s)
  have hβ_meas : Measurable β := by
    have htan : Measurable Real.tan := by
      rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from
        funext fun x ↦ Real.tan_eq_sin_div_cos x]
      exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
    exact htan.comp hI_meas
  have hf_beta : ∀ s : ℝ, 0 < s → f s =ᵐ[volume] fun x ↦ Real.exp (c * x + β s) := by
    intro s hs
    obtain ⟨a, ha⟩ := hf_slice_exp s hs
    have hψ_ae : (fun x ↦ ψ s x) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ Real.arctan a := by
      refine ae_restrict_of_ae (ha.mono fun x hx ↦ ?_)
      simp only [ψ, f₀, hs.le, ↓reduceIte, hx, Real.log_exp]
      ring_nf
    have hI_eq : I s = Real.arctan a := by
      rw [show I s = ∫ x in Icc (0 : ℝ) 1, ψ s x from rfl, integral_congr_ae hψ_ae,
        setIntegral_const, Real.volume_real_Icc]
      norm_num
    have hβ_eq : β s = a := by simp only [β, hI_eq, Real.tan_arctan]
    rwa [hβ_eq]
  have hβ_add : ∀ s r : ℝ, 0 < s → 0 < r → β (s + r) = β s + β r := by
    intro s r hs hr
    let s₀ : ℝ≥0 := ⟨s, hs.le⟩
    let r₀ : ℝ≥0 := ⟨r, hr.le⟩
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f s p.1 = Real.exp (c * p.1 + β s) :=
      Measure.quasiMeasurePreserving_fst.ae (hf_beta s hs)
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), f r p.2 = Real.exp (c * p.2 + β r) :=
      Measure.quasiMeasurePreserving_snd.ae (hf_beta r hr)
    have h12 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        f (s + r) (p.1 + p.2) = Real.exp (c * (p.1 + p.2) + β (s + r)) :=
      (quasiMeasurePreserving_add (volume : Measure ℝ) (volume : Measure ℝ)).ae
        (hf_beta (s + r) (add_pos hs hr))
    obtain ⟨p, hp, hp1, hp2, hp12⟩ :=
      ((hae_prod s₀ r₀ (NNReal.coe_lt_coe.mp hs) (NNReal.coe_lt_coe.mp hr)).and
        (h1.and (h2.and h12))).exists
    have heq : Real.exp (c * p.1 + β s) * Real.exp (c * p.2 + β r) =
        Real.exp (c * (p.1 + p.2) + β (s + r)) := by
      calc Real.exp (c * p.1 + β s) * Real.exp (c * p.2 + β r)
          = f s p.1 * f r p.2 := by rw [hp1, hp2]
        _ = f (s + r) (p.1 + p.2) := hp
        _ = Real.exp (c * (p.1 + p.2) + β (s + r)) := hp12
    rw [← Real.exp_add] at heq
    linarith [Real.exp_injective heq]
  let β_ext : ℝ → ℝ := fun t ↦ if 0 < t then β t else if t = 0 then 0 else -β (-t)
  have hβ_ext_pos : ∀ {t : ℝ}, 0 < t → β_ext t = β t := fun ht ↦ by
    dsimp only [β_ext]; simp [ht]
  have hβ_ext_zero : β_ext 0 = 0 := by dsimp only [β_ext]; simp
  have hβ_ext_neg : ∀ {t : ℝ}, t < 0 → β_ext t = -β (-t) := fun ht ↦ by
    dsimp only [β_ext]; simp [ht.not_gt, ht.ne]
  have hβ_ext_add : ∀ x y : ℝ, β_ext (x + y) = β_ext x + β_ext y := by
    have hpos_neg : ∀ {u v : ℝ}, 0 < u → v < 0 → β_ext (u + v) = β_ext u + β_ext v := by
      intro u v hu hv
      rw [hβ_ext_pos hu, hβ_ext_neg hv]
      rcases lt_trichotomy (u + v) 0 with huv | huv | huv
      · rw [hβ_ext_neg huv]
        have h := hβ_add u (-(u + v)) hu (neg_pos.mpr huv)
        rw [show u + -(u + v) = -v by ring] at h
        linarith
      · rw [huv, hβ_ext_zero, show -v = u by linarith]; ring
      · rw [hβ_ext_pos huv]
        have h := hβ_add (u + v) (-v) huv (neg_pos.mpr hv)
        rw [show u + v + -v = u by ring] at h
        linarith
    intro x y
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [hβ_ext_neg (add_neg hx hy), hβ_ext_neg hx, hβ_ext_neg hy]
        have h := hβ_add (-x) (-y) (neg_pos.mpr hx) (neg_pos.mpr hy)
        rw [show -x + -y = -(x + y) by ring] at h
        linarith
      · simp [hβ_ext_zero]
      · rw [add_comm x y, add_comm (β_ext x) (β_ext y)]
        exact hpos_neg hy hx
    · simp [hβ_ext_zero]
    · rcases lt_trichotomy y 0 with hy | rfl | hy
      · exact hpos_neg hx hy
      · simp [hβ_ext_zero]
      · rw [hβ_ext_pos (add_pos hx hy), hβ_ext_pos hx, hβ_ext_pos hy]
        exact hβ_add x y hx hy
  let βHom : ℝ →+ ℝ :=
    { toFun := β_ext
      map_zero' := hβ_ext_zero
      map_add' := hβ_ext_add }
  have hβHom_meas : Measurable (⇑βHom) := by
    change Measurable β_ext
    refine Measurable.ite measurableSet_Ioi hβ_meas ?_
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (hβ_meas.comp measurable_neg).neg
  let b : ℝ := βHom 1
  have hβ_lin : ∀ s : ℝ, 0 < s → β s = b * s := fun s hs ↦ by
    have h := Real.eq_mul_one_of_aemeasurable hβHom_meas.aemeasurable s
    simpa [βHom, hβ_ext_pos hs, b] using h
  have hf_exp_b : ∀ s : ℝ, 0 < s → f s =ᵐ[volume] fun x ↦ Real.exp (c * x + b * s) :=
    fun s hs ↦ (hf_beta s hs).mono fun x hx ↦ by rw [hx, hβ_lin s hs]
  have hself1 := lob_brownian_self hW hc hf_lob 1
  have hlaw1 : HasLaw (W 1) (gaussianReal 0 1) P := hW.hasLaw_eval 1
  have hlaw4 : HasLaw (fun ω ↦ 2 * W 1 ω + 1) (gaussianReal 1 4) P := by
    have h1 := gaussianReal_const_mul hlaw1 2
    have h2 := gaussianReal_add_const h1 1
    convert h2 using 2
    · norm_num
    · ext; norm_num
  have hp1 : ∀ᵐ ω ∂P, f 1 (W 1 ω) = Real.exp (c * W 1 ω + b * 1) :=
    ae_pullback_eq_of_hasLaw_gaussianReal one_ne_zero hlaw1 (hf_exp_b 1 zero_lt_one)
  have hp4 : ∀ᵐ ω ∂P, f 4 (2 * W 1 ω + 1) = Real.exp (c * (2 * W 1 ω + 1) + b * 4) :=
    ae_pullback_eq_of_hasLaw_gaussianReal (by norm_num) hlaw4 (hf_exp_b 4 (by norm_num))
  obtain ⟨ω, hω, hω1, hω4⟩ := (hself1.and (hp1.and hp4)).exists
  simp only [NNReal.coe_one] at hω
  rw [show (4 * (1 : ℝ)) = 4 by norm_num, hω1, hω4, ← Real.exp_nat_mul] at hω
  have hlin := Real.exp_injective hω
  norm_num at hlin
  have hb_eq : b = -(c / 2) := by linarith
  have hslice : ∀ u : ℝ, 0 < u → f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u) :=
    fun u hu ↦ (hf_exp_b u hu).mono fun v hv ↦ by rw [hv, hb_eq]; ring_nf
  have h00 : f 0 0 = 1 := lob_zero_zero_eq_one hW hc hf_lob (hf_pos 0 le_rfl 0)
  refine ⟨c, h00, hslice, ?_⟩
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | f₀ p.1 p.2 ≠ Real.exp (c * p.2 - (c / 2) * p.1)}
  have hE_meas : MeasurableSet E :=
    (hf₀_meas.prodMk (Real.measurable_exp.comp ((measurable_const.mul measurable_snd).sub
      (measurable_const.mul measurable_fst)))) isClosed_diagonal.isOpen_compl.measurableSet
  have hE_null : ((volume.restrict (Set.Ici 0)).prod volume) E = 0 := by
    rw [Measure.prod_apply hE_meas]
    have hpos_ae : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 < u := by
      have h0 : (volume.restrict (Set.Ici (0 : ℝ))) {0} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ici, compl_mem_ae_iff.mpr h0] with u hu hne
      exact lt_of_le_of_ne hu (Ne.symm (by simpa using hne))
    have hzero :
        (fun u : ℝ ↦ volume (Prod.mk u ⁻¹' E)) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] 0 := by
      filter_upwards [hpos_ae] with u hu
      exact ae_iff.mpr ((hslice u hu).mono fun v hv ↦ by simp [f₀, hu.le, hv])
    rw [lintegral_congr_ae hzero]
    simp
  have hae2d : Function.uncurry f₀ =ᵐ[(volume.restrict (Set.Ici 0)).prod volume]
      fun p : ℝ × ℝ ↦ Real.exp (c * p.2 - (c / 2) * p.1) := ae_iff.mpr hE_null
  have hae_res : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ici 0)).prod volume), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)
  filter_upwards [hae2d, hae_res] with ⟨u, v⟩ heq hu
  simpa [f₀, hu] using heq

/-- **Repaired `(c') → (b')`**: if `f 0 0 = 1` and for every `u > 0`, `f u` agrees Lebesgue
almost everywhere on `ℝ` with `v ↦ Real.exp (c * v - (c / 2) * u)`, then `f` solves the
functional equation on `ℳ^W(I)`. -/
theorem theorem_1_measurable_c_repaired_to_b' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ → ℝ} (c : ℝ) (hf0 : f 0 0 = 1)
    (hf_ae : ∀ u : ℝ, 0 < u → f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u)) :
    SatisfiesLobElementary hW f := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  intro s₁ t₁ s₂ t₂ hs₁t₁ hs₂t₂ t
  let h₁ := detIccIntegrand (Ω := Ω) s₁ t₁
  let h₂ := detIccIntegrand (Ω := Ω) s₂ t₂
  have h₁_bi := brownianIntegrable_detIcc hW s₁ t₁
  have h₂_bi := brownianIntegrable_detIcc hW s₂ t₂
  have heval_single : ∀ {s t₀ : ℝ≥0}, s ≤ t₀ →
      let h := detIccIntegrand (Ω := Ω) s t₀
      ∀ᵐ ω ∂P, f (itoQuadVar h t ω) (hW.itoIntegral h t ω) =
        Real.exp (c * hW.itoIntegral h t ω - (c / 2) * itoQuadVar h t ω) := by
    intro s t₀ hst₀ h
    have hq_const : ∀ ω, itoQuadVar h t ω = ((min t₀ t - min s t : ℝ≥0) : ℝ) := fun ω ↦ by
      rw [itoQuadVar_detIcc_of_le hst₀ t ω, NNReal.coe_sub (min_le_min_right t hst₀),
        NNReal.coe_min, NNReal.coe_min]
    have hI_law : HasLaw (hW.itoIntegral h t) (gaussianReal 0 (min t₀ t - min s t)) P := by
      have hae : hW.itoIntegral h t =ᵐ[P] fun ω ↦ W (min t₀ t) ω - W (min s t) ω := by
        simpa only [min_comm] using (itoIntegral_detIcc_indist hW hc hst₀).ae_eq_eval t
      exact (hW.hasLaw_sub_of_le (min_le_min_right t hst₀)).congr hae
    by_cases hv : min t₀ t - min s t = 0
    · have hI0 : hW.itoIntegral h t =ᵐ[P] 0 := by
        rw [hv, gaussianReal_zero_var] at hI_law
        exact hI_law.ae_eq_of_dirac
      filter_upwards [hI0] with ω hω
      have hq0 : itoQuadVar h t ω = 0 := by rw [hq_const ω, hv, NNReal.coe_zero]
      have hIω : hW.itoIntegral h t ω = 0 := hω
      rw [hq0, hIω, hf0]
      simp
    · have hv_pos : (0 : ℝ) < ((min t₀ t - min s t : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      have hae := ae_pullback_eq_of_hasLaw_gaussianReal hv hI_law
        (hf_ae ((min t₀ t - min s t : ℝ≥0) : ℝ) hv_pos)
      filter_upwards [hae] with ω hω
      rw [hq_const ω]
      exact hω
  have hf1 := heval_single hs₁t₁
  have hf2 := heval_single hs₂t₂
  let q12 : ℝ := ∫ r in Ioc 0 t,
    (Set.indicator (Icc s₁ t₁) (1 : ℝ≥0 → ℝ) r +
      Set.indicator (Icc s₂ t₂) (1 : ℝ≥0 → ℝ) r) ^ 2 ∂nnvolume
  have hq12_const : ∀ ω, itoQuadVar (h₁ + h₂) t ω = q12 := fun ω ↦ by
    simp [itoQuadVar_apply, q12, h₁, h₂, detIccIntegrand_apply]
  have hcov_const : ∀ ω, itoCovariation h₁ h₂ t ω =
      itoCovariation h₁ h₂ t (Classical.arbitrary Ω) := fun ω ↦ by
    simp [itoCovariation_apply, h₁, h₂, detIccIntegrand_apply]
  have hq12_nn : 0 ≤ q12 := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_law := hasLaw_itoIntegral_detIcc_add hW hc hs₁t₁ hs₂t₂ t
  have hf12 : ∀ᵐ ω ∂P,
      f (itoQuadVar (h₁ + h₂) t ω) (hW.itoIntegral (h₁ + h₂) t ω + itoCovariation h₁ h₂ t ω) =
        Real.exp (c * (hW.itoIntegral (h₁ + h₂) t ω + itoCovariation h₁ h₂ t ω) -
          (c / 2) * itoQuadVar (h₁ + h₂) t ω) := by
    by_cases hq0 : q12 = 0
    · have hqnn : q12.toNNReal = 0 := by rw [hq0, Real.toNNReal_zero]
      have hI0 : hW.itoIntegral (h₁ + h₂) t =ᵐ[P] 0 := by
        have hlaw0 : HasLaw (hW.itoIntegral (h₁ + h₂) t) (gaussianReal 0 0) P := by
          simpa [q12, hqnn] using hZ_law
        rw [gaussianReal_zero_var] at hlaw0
        exact hlaw0.ae_eq_of_dirac
      have hcov0 : itoCovariation h₁ h₂ t (Classical.arbitrary Ω) = 0 := by
        have hle_nn : 0 ≤ itoCovariation h₁ h₂ t (Classical.arbitrary Ω) := by
          rw [itoCovariation_apply]
          refine integral_nonneg fun r ↦ mul_nonneg ?_ ?_ <;>
            · simp only [h₁, h₂, detIccIntegrand_apply, Set.indicator_apply]
              split_ifs <;> norm_num
        have hle_sq : 2 * itoCovariation h₁ h₂ t (Classical.arbitrary Ω) ≤ q12 := by
          rw [← hq12_const (Classical.arbitrary Ω), itoQuadVar_add_detIcc]
          linarith [itoQuadVar_nonneg h₁ t (Classical.arbitrary Ω),
            itoQuadVar_nonneg h₂ t (Classical.arbitrary Ω)]
        linarith
      filter_upwards [hI0] with ω hω
      have hIω : hW.itoIntegral (h₁ + h₂) t ω = 0 := hω
      rw [hq12_const ω, hq0, hcov_const ω, hcov0, hIω, add_zero]
      simp [hf0]
    · have hq_pos : 0 < q12 := lt_of_le_of_ne hq12_nn (Ne.symm hq0)
      have hv_ne : q12.toNNReal ≠ 0 := by
        rw [← NNReal.coe_ne_zero, Real.coe_toNNReal q12 hq12_nn]
        exact hq_pos.ne'
      let μ₀ : ℝ := itoCovariation h₁ h₂ t (Classical.arbitrary Ω)
      have hadd_law : HasLaw (fun ω ↦ hW.itoIntegral (h₁ + h₂) t ω + μ₀)
          (gaussianReal μ₀ q12.toNNReal) P := by
        simpa [q12, zero_add] using gaussianReal_add_const hZ_law μ₀
      have hae := ae_pullback_eq_of_hasLaw_gaussianReal hv_ne hadd_law (hf_ae q12 hq_pos)
      filter_upwards [hae] with ω hω
      rw [hq12_const ω, hcov_const ω]
      exact hω
  filter_upwards [hf1, hf2, hf12, (hW.itoIntegral_add_indist hc h₁_bi h₂_bi).ae_eq_eval t]
    with ω h1ω h2ω h12ω hsum
  have hsum' : hW.itoIntegral (h₁ + h₂) t ω = hW.itoIntegral h₁ t ω + hW.itoIntegral h₂ t ω :=
    hsum
  rw [h1ω, h2ω, h12ω, ← Real.exp_add, itoQuadVar_add_detIcc, hsum']
  congr 1
  ring

/-- **Repaired measurable characterization**: a Borel-measurable strictly positive function on
`[0, ∞) × ℝ` solves the `ℳ^W(I)` functional equation if and only if `f 0 0 = 1` and for every
`u > 0`, `f u` agrees Lebesgue almost everywhere on `ℝ` with `v ↦ exp (c * v - (c / 2) * u)`. -/
theorem theorem_1_measurable_iff_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (f : ℝ → ℝ → ℝ) :
    (Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1) ∧
        (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧ SatisfiesLobElementary hW f) ↔
      (Measurable (fun p : ℝ × ℝ ↦ if 0 ≤ p.1 then f p.1 p.2 else 1) ∧
        (∀ u ≥ 0, ∀ v : ℝ, 0 < f u v) ∧
        ∃ c : ℝ, f 0 0 = 1 ∧
          ∀ u : ℝ, 0 < u → f u =ᵐ[volume] fun v ↦ Real.exp (c * v - (c / 2) * u)) := by
  constructor
  · rintro ⟨hm, hpos, hlob⟩
    obtain ⟨c, h0, hslice, _⟩ := theorem_1_measurable_b'_to_c' hW hc hm hpos hlob
    exact ⟨hm, hpos, c, h0, hslice⟩
  · rintro ⟨hm, hpos, c, h0, hslice⟩
    exact ⟨hm, hpos, theorem_1_measurable_c_repaired_to_b' hW hc c h0 hslice⟩

/-- **Counterexample to unguarded `(c') → (b')`**: on the canonical Wiener probability space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, the function `f u v = if u = 1 then 2 else 1` is
Borel measurable, strictly positive everywhere, and equal to `exp (0 * v - (0 / 2) * u)` 2D
Lebesgue almost everywhere on `[0, ∞) × ℝ`, yet fails `SatisfiesLobElementary`. -/
theorem exists_counterexample_theorem_1_c'_not_b' :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    ∃ (hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi)
      (f : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry f) ∧
      (∀ u v : ℝ, 0 < f u v) ∧
      (Function.uncurry f =ᵐ[(volume.restrict (Set.Ici 0)).prod volume]
        fun p : ℝ × ℝ ↦ Real.exp (0 * p.2 - (0 / 2) * p.1)) ∧
      ¬ SatisfiesLobElementary hW f := by
  intro hm ℱ
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  let f : ℝ → ℝ → ℝ := fun u _ ↦ if u = 1 then 2 else 1
  have hf_meas : Measurable (Function.uncurry f) :=
    Measurable.ite ((measurableSet_singleton 1).preimage measurable_fst)
      measurable_const measurable_const
  have hf_pos : ∀ u v : ℝ, 0 < f u v := fun u v ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  have hf_ae : Function.uncurry f =ᵐ[(volume.restrict (Set.Ici 0)).prod volume]
      fun p : ℝ × ℝ ↦ Real.exp (0 * p.2 - (0 / 2) * p.1) := by
    have hnull : ((volume.restrict (Set.Ici (0 : ℝ))).prod volume) ({(1 : ℝ)} ×ˢ (univ : Set ℝ)) =
        0 := by
      rw [Measure.prod_prod,
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 1)) bot_le,
        zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, v⟩ hp
    have hu : u ≠ 1 := fun h1 ↦ hp ⟨h1, trivial⟩
    simp [f, hu]
  refine ⟨hW, f, hf_meas, hf_pos, hf_ae, fun hlob ↦ ?_⟩
  have htest := hlob 0 1 0 1 zero_le_one zero_le_one 1
  obtain ⟨ω, hω⟩ := htest.exists
  let h₁ := detIccIntegrand (Ω := ℕ → C(unitInterval, ℝ)) 0 1
  have hq1 : itoQuadVar h₁ 1 ω = 1 := by
    simpa only [NNReal.coe_one] using itoQuadVar_detIcc_zero_left (le_refl (1 : ℝ≥0)) ω
  have hcov : itoCovariation h₁ h₁ 1 ω = 1 := by
    rw [itoCovariation_self]; exact hq1
  have hq12 : itoQuadVar (h₁ + h₁) 1 ω = 4 := by
    rw [itoQuadVar_add_detIcc, hq1, hcov]
    norm_num
  rw [hq1, hq12] at hω
  simp [f] at hω
  norm_num at hω

end Theorem1Measurable

/-! ### 5. Single-Brownian continuous counterexample and analytic classification -/

section Proposition1AndCounterexample

/-- Explicit continuous strictly positive non-exponential solution to the single-Brownian equation:
`f(u, v) = exp(|(2v - u)u|^(1/3))`. -/
def singleBrownianCounterexample (u v : ℝ) : ℝ :=
  Real.exp (|(2 * v - u) * u| ^ ((1 : ℝ) / 3))

/-- Definitional unfolding lemma for `singleBrownianCounterexample`. -/
theorem singleBrownianCounterexample_def :
    singleBrownianCounterexample = fun u v ↦ Real.exp (|(2 * v - u) * u| ^ ((1 : ℝ) / 3)) := rfl

/-- Pointwise evaluation formula for `singleBrownianCounterexample`. -/
@[simp, grind =]
theorem singleBrownianCounterexample_apply (u v : ℝ) :
    singleBrownianCounterexample u v = Real.exp (|(2 * v - u) * u| ^ ((1 : ℝ) / 3)) := rfl

/-- `singleBrownianCounterexample` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_singleBrownianCounterexample :
    Continuous (Function.uncurry singleBrownianCounterexample) := by
  have hpoly : Continuous (fun p : ℝ × ℝ ↦ |(2 * p.2 - p.1) * p.1|) := by fun_prop
  exact Real.continuous_exp.comp
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).comp hpoly)

/-- `singleBrownianCounterexample` is strictly positive everywhere. -/
theorem singleBrownianCounterexample_pos (u v : ℝ) : 0 < singleBrownianCounterexample u v :=
  Real.exp_pos _

/-- `singleBrownianCounterexample` satisfies `f(u, v)^2 = f(4u, 2v + u)` everywhere on `ℝ × ℝ`. -/
theorem singleBrownianCounterexample_eq_self (u v : ℝ) :
    singleBrownianCounterexample u v ^ 2 = singleBrownianCounterexample (4 * u) (2 * v + u) := by
  rw [singleBrownianCounterexample_apply, singleBrownianCounterexample_apply, ← Real.exp_nat_mul]
  congr 1
  have h8 : |(2 * (2 * v + u) - 4 * u) * (4 * u)| = 8 * |(2 * v - u) * u| := by
    rw [show (2 * (2 * v + u) - 4 * u) * (4 * u) = 8 * ((2 * v - u) * u) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  have h8pow : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8, Real.mul_rpow (by norm_num) (abs_nonneg _), h8pow]
  norm_num

/-- `singleBrownianCounterexample` satisfies the single-Brownian self-equation for any process
`W`. -/
theorem singleBrownianCounterexample_ae_eq_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      singleBrownianCounterexample t (W t ω) ^ 2 =
        singleBrownianCounterexample (4 * t) (2 * W t ω + t) :=
  .of_forall fun ω ↦ singleBrownianCounterexample_eq_self t (W t ω)

/-- `singleBrownianCounterexample` is not of the exponential form `exp (c * v - (c / 2) * u)`. -/
theorem singleBrownianCounterexample_not_exp :
    ¬ ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ,
      singleBrownianCounterexample u v = Real.exp (c * v - (c / 2) * u) := by
  rintro ⟨c, hc⟩
  have h10 : singleBrownianCounterexample 1 0 = Real.exp (-(c / 2)) := by
    simpa using hc 1 zero_le_one 0
  have h11 : singleBrownianCounterexample 1 1 = Real.exp (c - c / 2) := by
    simpa using hc 1 zero_le_one 1
  simp only [singleBrownianCounterexample_apply] at h10 h11
  norm_num at h10 h11
  linarith

/-- Consequently, `singleBrownianCounterexample` does not solve the `ℳ^W(I)` functional equation
on any continuous filtered pre-Brownian motion. -/
theorem singleBrownianCounterexample_not_satisfiesLobElementary {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ¬ SatisfiesLobElementary hW singleBrownianCounterexample := fun hlob ↦
  singleBrownianCounterexample_not_exp
    (theorem_1_b_to_c hW hc continuous_singleBrownianCounterexample.continuousOn
      (fun u _ v ↦ singleBrownianCounterexample_pos u v) hlob)

/-- **Analytic classification for the single-Brownian functional equation**: every function
`f : ℝ → ℝ → ℝ` that is real-analytic on `[0, ∞) × ℝ`, strictly positive on `[0, ∞) × ℝ`, and
satisfies `f t (W t ω) ^ 2 = f (4 * t) (2 * W t ω + t)` `P`-almost surely for every `t : ℝ≥0`
is of the form `Real.exp (c * v - (c / 2) * u)` for all `u ≥ 0`, `v ∈ ℝ` and some `c : ℝ`. -/
theorem proposition_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ))
    (hf_pos : ∀ u ≥ 0, ∀ v : ℝ, 0 < f u v)
    (heq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, f t (W t ω) ^ 2 = f (4 * t) (2 * W t ω + t)) :
    ∃ c : ℝ, ∀ u ≥ 0, ∀ v : ℝ, f u v = Real.exp (c * v - (c / 2) * u) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    hf_an.continuousOn
  have heq_pos : ∀ u : ℝ, 0 < u → ∀ v : ℝ, f u v ^ 2 = f (4 * u) (2 * v + u) := by
    intro u hu v
    let u₀ : ℝ≥0 := ⟨u, hu.le⟩
    have hcont_u : Continuous (fun x : ℝ ↦ f u x) :=
      continuousOn_univ.mp (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x _ ↦ ⟨hu.le, mem_univ _⟩)
    have hcont_4u : Continuous (fun x : ℝ ↦ f (4 * u) (2 * x + u)) :=
      continuousOn_univ.mp (hf_cont.comp
        (continuous_const.prodMk
          ((continuous_const.mul continuous_id).add continuous_const)).continuousOn
        fun x _ ↦ ⟨show (0 : ℝ) ≤ 4 * u by linarith, mem_univ _⟩)
    let U : Set ℝ := {x : ℝ | f u x ^ 2 ≠ f (4 * u) (2 * x + u)}
    have hU_open : IsOpen U := isClosed_diagonal.isOpen_compl.preimage
      ((hcont_u.pow 2).prodMk hcont_4u)
    by_contra hne
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨v, hne⟩
    have hgauss_pos : 0 < gaussianReal 0 u₀ U :=
      pos_iff_ne_zero.mpr fun h0 ↦
        hU_pos.ne' (gaussianReal_absolutelyContinuous' 0 (Subtype.coe_ne_coe.mp hu.ne') h0)
    have hlaw : HasLaw (W u₀) (gaussianReal 0 u₀) P := hW.hasLaw_eval u₀
    have hPU_zero : P (W u₀ ⁻¹' U) = 0 := ae_iff.mp (by
      filter_upwards [heq u₀] with ω (hω : f u (W u₀ ω) ^ 2 = f (4 * u) (2 * W u₀ ω + u))
      simpa only [U, Set.mem_preimage, mem_ofPred_eq, not_not] using hω)
    have hPU_eq : gaussianReal 0 u₀ U = P (W u₀ ⁻¹' U) := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hU_open.measurableSet]
    exact hgauss_pos.ne' (hPU_eq.trans hPU_zero)
  have heq_all : ∀ u ≥ 0, ∀ v : ℝ, f u v ^ 2 = f (4 * u) (2 * v + u) := by
    intro u hu v
    rcases eq_or_lt_of_le hu with rfl | hpos
    · have htend1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), v)) atTop (𝓝 (0, v)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
      have hmem1 : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1), v) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
        .of_forall fun n ↦
          mem_prod.mpr ⟨show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity, mem_univ _⟩
      have hlim1 : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1)) v ^ 2) atTop (𝓝 (f 0 v ^ 2)) :=
        ((hf_cont (0, v) ⟨le_rfl, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend1 hmem1)).pow 2
      have htend2 : Tendsto (fun n : ℕ ↦ (4 * (1 / ((n : ℝ) + 1)), 2 * v + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (0, 2 * v)) := by
        simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds
          ((tendsto_const_nhds (x := 2 * v)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      have hmem2 : ∀ᶠ n : ℕ in atTop,
          (4 * (1 / ((n : ℝ) + 1)), 2 * v + 1 / ((n : ℝ) + 1)) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
        .of_forall fun n ↦
          mem_prod.mpr ⟨show (0 : ℝ) ≤ 4 * (1 / ((n : ℝ) + 1)) by positivity, mem_univ _⟩
      have hlim2 : Tendsto (fun n : ℕ ↦ f (4 * (1 / ((n : ℝ) + 1))) (2 * v + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (f 0 (2 * v))) :=
        (hf_cont (0, 2 * v) ⟨le_rfl, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend2 hmem2)
      have hlim2' := hlim2.congr fun n ↦ (heq_pos _ (by positivity) v).symm
      simpa using tendsto_nhds_unique hlim1 hlim2'
    · exact heq_pos u hpos v
  have hf00 : f 0 0 = 1 := by
    have h := heq_all 0 le_rfl 0
    norm_num at h
    nlinarith [hf_pos 0 le_rfl 0]
  let h : ℝ × ℝ → ℝ := fun p ↦ Real.log (Function.uncurry f p)
  have hf00_an : AnalyticAt ℝ (Function.uncurry f) (0, 0) :=
    hf_an (0, 0) ⟨le_rfl, mem_univ _⟩
  have hlog_an : AnalyticAt ℝ Real.log (Function.uncurry f (0, 0)) :=
    analyticAt_log (hf_pos 0 le_rfl 0)
  have hh_an : AnalyticAt ℝ h (0, 0) := hlog_an.comp hf00_an
  have hh00 : h (0, 0) = 0 := by simp [h, hf00]
  have hh_eq : ∀ u ≥ 0, ∀ v : ℝ, h (u, v) = (1 / 2 : ℝ) * h (4 * u, 2 * v + u) := by
    intro u hu v
    have he := congrArg Real.log (heq_all u hu v)
    rw [Real.log_pow] at he
    change 2 * h (u, v) = h (4 * u, 2 * v + u) at he
    linarith
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ h (0, 0)
  have hh_fderiv : HasFDerivAt h L (0, 0) := hh_an.differentiableAt.hasFDerivAt
  let b : ℝ := L (1, 0)
  let c : ℝ := L (0, 1)
  have hL_eval : ∀ u v : ℝ, L (u, v) = b * u + c * v := fun u v ↦ by
    have hsplit : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hd1 : HasDerivWithinAt (fun s : ℝ ↦ h (s, 0)) b (Set.Ici 0) 0 := by
    have hγ : HasFDerivAt (fun s : ℝ ↦ (s, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa [b, Function.comp_def] using (HasFDerivAt.comp (f := fun s : ℝ ↦ (s, (0 : ℝ))) (0 : ℝ)
      hh_fderiv hγ).hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
  have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * h (4 * s, s))
      ((1 / 2 : ℝ) * L (4, 1)) (Set.Ici 0) 0 := by
    have hγ : HasFDerivAt (fun s : ℝ ↦ (4 * s, s))
        (((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (0 : ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
    have hh00_4 : HasFDerivAt h L (4 * (0 : ℝ), (0 : ℝ)) := by simpa using hh_fderiv
    simpa using ((HasFDerivAt.comp (f := fun s : ℝ ↦ (4 * s, s)) (0 : ℝ)
      hh00_4 hγ).const_mul (1 / 2 : ℝ)).hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
  have hd2' : HasDerivWithinAt (fun s : ℝ ↦ h (s, 0)) ((1 / 2 : ℝ) * L (4, 1)) (Set.Ici 0) 0 :=
    hd2.congr (fun s hs ↦ by simpa only [mul_zero, zero_add] using hh_eq s hs 0)
      (by simpa using hh_eq 0 le_rfl 0)
  have hbc : b = (1 / 2 : ℝ) * L (4, 1) :=
    (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd1 hd2'
  rw [hL_eval 4 1] at hbc
  have hb_eq : b = -(c / 2) := by linarith
  let r : ℝ × ℝ → ℝ := fun p ↦ h p - (c * p.2 - (c / 2) * p.1)
  have hr00 : r (0, 0) = 0 := by simp [r, hh00]
  have hr_an : AnalyticAt ℝ r (0, 0) :=
    hh_an.sub
      (((c • ContinuousLinearMap.snd ℝ ℝ ℝ - (c / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt
          (0, 0)).congr
        (.of_forall fun p ↦ by simp))
  have hr_fderiv_zero : HasFDerivAt r (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    let M : (ℝ × ℝ) →L[ℝ] ℝ :=
      c • ContinuousLinearMap.snd ℝ ℝ ℝ - (c / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
    have hLM : L - M = 0 := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [hL_eval, hb_eq, M]
      ring
    have hsub : HasFDerivAt r (L - M) (0, 0) :=
      (hh_fderiv.sub M.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun p ↦ by simp [r, M])
    rwa [hLM] at hsub
  obtain ⟨ps, hps⟩ := hr_an
  have hr_bigO : r =O[𝓝 ((0 : ℝ), (0 : ℝ))] fun y : ℝ × ℝ ↦ ‖y‖ ^ 2 := by
    have ho := hps.isBigO_sub_partialSum_pow 2
    have hps_zero : ∀ y : ℝ × ℝ, ps.partialSum 2 y = 0 := fun y ↦ by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : ps 0 (fun _ ↦ y) = 0 := (hps.coeff_zero (fun _ ↦ y)).trans hr00
      have h1 : ps 1 (fun _ ↦ y) = 0 := by
        have hf1 : continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ (ps 1) = fderiv ℝ r (0, 0) :=
          hps.fderiv_eq.symm
        rw [hr_fderiv_zero.fderiv] at hf1
        have hcon := DFunLike.congr_fun hf1 y
        simp only [zero_apply, continuousMultilinearCurryFin1_apply] at hcon
        rwa [show Fin.snoc (0 : Fin 0 → ℝ × ℝ) y = fun _ ↦ y by
          funext i; fin_cases i; simp] at hcon
      rw [h0, h1, zero_add]
    have hr0 : r =O[𝓝 (0 : ℝ × ℝ)] fun y : ℝ × ℝ ↦ ‖y‖ ^ 2 := by
      simpa [hps_zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using ho
    exact hr0
  obtain ⟨M, hM_pos, δ, hδ_pos, hbound⟩ : ∃ M > 0, ∃ δ > 0,
      ∀ y : ℝ × ℝ, ‖y‖ < δ → |r y| ≤ M * ‖y‖ ^ 2 := by
    obtain ⟨M₀, hM₀⟩ := Asymptotics.isBigO_iff.mp hr_bigO
    rw [Metric.eventually_nhds_iff] at hM₀
    obtain ⟨δ, hδ, hδ_prop⟩ := hM₀
    refine ⟨max M₀ 1, by positivity, δ, hδ, fun y hy ↦ ?_⟩
    have hy' : dist y (0, 0) < δ := by
      simpa only [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right] using hy
    have hle := hδ_prop hy'
    simp only [Real.norm_eq_abs, norm_pow, abs_norm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left M₀ 1) (sq_nonneg _))
  have hr_step : ∀ u ≥ 0, ∀ v : ℝ, r (u, v) = (1 / 2 : ℝ) * r (4 * u, 2 * v + u) := by
    intro u hu v
    simp only [r]
    rw [hh_eq u hu v]
    ring
  refine ⟨c, fun u hu v ↦ ?_⟩
  let tSeq : ℕ → ℝ := fun n ↦ u / (4 : ℝ) ^ n
  let xSeq : ℕ → ℝ := fun n ↦ (v - u / 2) / (2 : ℝ) ^ n + u / (2 * (4 : ℝ) ^ n)
  have ht_nn : ∀ n : ℕ, 0 ≤ tSeq n := fun n ↦ by positivity
  have hr_iter : ∀ n : ℕ, r (u, v) = (2 : ℝ) ^ n * r (tSeq n, xSeq n) := by
    intro n
    induction n with
    | zero => simp [tSeq, xSeq]
    | succ n ih =>
      rw [ih, pow_succ, mul_assoc]
      congr 1
      have hrec_t : 4 * tSeq (n + 1) = tSeq n := by
        dsimp [tSeq]; rw [pow_succ]; ring
      have hrec_x : 2 * xSeq (n + 1) + tSeq (n + 1) = xSeq n := by
        dsimp [tSeq, xSeq]; rw [pow_succ, pow_succ]; ring
      have hs := hr_step (tSeq (n + 1)) (ht_nn (n + 1)) (xSeq (n + 1))
      rw [hrec_t, hrec_x] at hs
      linarith
  let C : ℝ := u + |v - u / 2| + u / 2
  have hC_nn : 0 ≤ C := by positivity
  have hnorm_le : ∀ n : ℕ, ‖(tSeq n, xSeq n)‖ ≤ C * ((1 / 2 : ℝ) ^ n) := fun n ↦ by
    have h4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have ht_bd : ‖tSeq n‖ ≤ u * ((1 / 2 : ℝ) ^ n) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (ht_nn n), one_div_pow]
      dsimp [tSeq]
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h4) hu
    have hx_bd : ‖xSeq n‖ ≤ (|v - u / 2| + u / 2) * ((1 / 2 : ℝ) ^ n) := by
      rw [Real.norm_eq_abs]
      calc |xSeq n|
          ≤ |(v - u / 2) / (2 : ℝ) ^ n| + |u / (2 * (4 : ℝ) ^ n)| := abs_add_le _ _
        _ = |v - u / 2| / (2 : ℝ) ^ n + (u / 2) / (4 : ℝ) ^ n := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
              abs_of_nonneg (by positivity : 0 ≤ u / (2 * (4 : ℝ) ^ n)),
              div_mul_eq_div_div]
        _ ≤ |v - u / 2| / (2 : ℝ) ^ n + (u / 2) / (2 : ℝ) ^ n := by
            gcongr
        _ = (|v - u / 2| + u / 2) * ((1 / 2 : ℝ) ^ n) := by
            rw [one_div_pow]; ring
    have hC1 : u ≤ C := by dsimp only [C]; linarith [abs_nonneg (v - u / 2)]
    have hC2 : |v - u / 2| + u / 2 ≤ C := by dsimp only [C]; linarith
    rw [Prod.norm_def]
    exact max_le (ht_bd.trans (mul_le_mul_of_nonneg_right hC1 (by positivity)))
      (hx_bd.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)))
  have htend_half : Tendsto (fun n : ℕ ↦ C * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have htend_err : Tendsto (fun n : ℕ ↦ M * C ^ 2 * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hev_norm : ∀ᶠ n : ℕ in atTop, ‖(tSeq n, xSeq n)‖ < δ :=
    (htend_half.eventually (gt_mem_nhds hδ_pos)).mono fun n hn ↦ (hnorm_le n).trans_lt hn
  have hr_zero : r (u, v) = 0 := by
    have hle_zero : |r (u, v)| ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_err ?_
      filter_upwards [hev_norm] with n hn
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      calc |r (u, v)|
          = (2 : ℝ) ^ n * |r (tSeq n, xSeq n)| := by
            rw [hr_iter n, abs_mul, abs_of_pos (by positivity)]
        _ ≤ (2 : ℝ) ^ n * (M * ‖(tSeq n, xSeq n)‖ ^ 2) := by
            exact mul_le_mul_of_nonneg_left (hbound _ hn) (by positivity)
        _ ≤ (2 : ℝ) ^ n * (M * (C * ((1 / 2 : ℝ) ^ n)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le n) 2)
              hM_pos.le
        _ = M * C ^ 2 * ((1 / 2 : ℝ) ^ n) := by
            rw [mul_pow, one_div_pow, div_pow, one_pow, sq ((2 : ℝ) ^ n)]
            field_simp
    have habs : |r (u, v)| = 0 := le_antisymm hle_zero (abs_nonneg _)
    exact abs_eq_zero.mp habs
  have hlog : Real.log (f u v) = c * v - (c / 2) * u := by
    change h (u, v) - (c * v - (c / 2) * u) = 0 at hr_zero
    change Real.log (f u v) - (c * v - (c / 2) * u) = 0 at hr_zero
    linarith
  rw [← hlog, Real.exp_log (hf_pos u hu v)]

end Proposition1AndCounterexample

end Papers.arxiv_2112_14189

end
