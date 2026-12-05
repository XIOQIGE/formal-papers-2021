module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyao Sun, Wei Xu, Le Liang, Ning Wang,
   Geoffery Ye Li, Xiaohu You, "A Lightweight Deep Network for Efficient CSI Feedback in Massive
   MIMO Systems", arXiv:2105.10283 (v1), https://arxiv.org/abs/2105.10283. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10283.SystemModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Integration

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real-Imaginary Correlation Similarity in Angular-Delay Massive MIMO Channels (Theorem 1)

This module formalizes Theorem 1 (Section III.A) and its full integral-transformation proof from
Appendix A of Sun et al., *A Lightweight Deep Network for Efficient CSI Feedback in Massive MIMO
Systems* (`arXiv:2105.10283v1`), together with the uniform phase distribution specialization.

## Main declarations

- `Papers.arxiv_2105_10283.polar_real_corr_eq_mul_expectation`: factorization
  `𝔼[(a_1 cos θ_1)(a_2 cos θ_2)] = 𝔼[a_1 a_2] · 𝔼[cos θ_1 cos θ_2]` under magnitude-phase
  independence (`Appendix A, Eq. (10)`).
- `Papers.arxiv_2105_10283.polar_imag_corr_eq_mul_expectation`: factorization
  `𝔼[(a_1 sin θ_1)(a_2 sin θ_2)] = 𝔼[a_1 a_2] · 𝔼[sin θ_1 sin θ_2]` under magnitude-phase
  independence (`Appendix A, Eq. (11)`).
- `Papers.arxiv_2105_10283.HasQuarterPeriodMarginal`: quarter-period marginal phase density
  symmetry `f(θ) = f(θ + π / 2)` (`Appendix A, Eq. (13)`).
- `Papers.arxiv_2105_10283.HasShiftInvariantConditional`: diagonal shift invariance
  `f_{Θ_2|Θ_1}(θ_2 | θ_1) = f_{Θ_2|Θ_1}(θ_2 + α | θ_1 + α)` (`Appendix A, Eq. (15)`).
- `Papers.arxiv_2105_10283.iterated_cos_mul_eq_sin_mul`: iterated-integral equality
  `𝔼[cos θ_1 cos θ_2] = 𝔼[sin θ_1 sin θ_2]` (`Appendix A, Eqs. (12)–(16)`).
- `Papers.arxiv_2105_10283.HasJointPhaseDensity`,
  `Papers.arxiv_2105_10283.HasJointPhaseDensity.integral_eq_iterated`: joint probability
  density `f(θ_1, θ_2) = f_1(θ_1) f_{Θ_2|Θ_1}(θ_2 | θ_1)` on `(0, 2π]^2` and Fubini derivation
  of the iterated expectation representation (`Appendix A, Eq. (12)`).
- `Papers.arxiv_2105_10283.SymmetricPhaseCsiModel`,
  `Papers.arxiv_2105_10283.theorem_1_correlation_similarity`: equality of real-part and
  imaginary-part angular and delay correlations `R_a^R(t) = R_a^I(t)` and
  `R_d^R(t) = R_d^I(t)` for `1 ≤ t < min(N_cc, N_t)` (`Section III.A, Theorem 1`).
- `Papers.arxiv_2105_10283.theorem_1_uniform_phase`: specialization to uniform phase
  distributions (`Appendix A`, after `Eq. (15)`).

## Source correspondence

- `ENet_2021.05.21.tex` (`arXiv:2105.10283v1`), Section III.A
  (`Theorem 1`) and Appendix A (`Eqs. (10)–(16)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10283

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory intervalIntegral

/-- Factorization of the real-part pairwise correlation `𝔼[(a_1 cos θ_1)(a_2 cos θ_2)]` into
`𝔼[a_1 a_2] * 𝔼[cos θ_1 cos θ_2]` when `(a_1, a_2)` is independent of `(θ_1, θ_2)`
(`Appendix A, Eq. (10)`). -/
theorem polar_real_corr_eq_mul_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a₁ a₂ θ₁ θ₂ : Ω → ℝ}
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    (hindep : IndepFun (fun ω => (a₁ ω, a₂ ω)) (fun ω => (θ₁ ω, θ₂ ω)) μ) :
    (∫ ω, (a₁ ω * Real.cos (θ₁ ω)) * (a₂ ω * Real.cos (θ₂ ω)) ∂μ) =
      (∫ ω, a₁ ω * a₂ ω ∂μ) * (∫ ω, Real.cos (θ₁ ω) * Real.cos (θ₂ ω) ∂μ) := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  let g : ℝ × ℝ → ℝ := fun p => Real.cos p.1 * Real.cos p.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  have hg : Measurable g :=
    (Real.measurable_cos.comp measurable_fst).mul (Real.measurable_cos.comp measurable_snd)
  have h_pt : (fun ω => (a₁ ω * Real.cos (θ₁ ω)) * (a₂ ω * Real.cos (θ₂ ω))) =
      fun ω => f (a₁ ω, a₂ ω) * g (θ₁ ω, θ₂ ω) := by
    ext ω
    dsimp [f, g]
    ring
  rw [h_pt]
  exact hindep.integral_fun_comp_mul_comp
    (ha₁.prodMk ha₂).aemeasurable (hθ₁.prodMk hθ₂).aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Factorization of the imaginary-part pairwise correlation `𝔼[(a_1 sin θ_1)(a_2 sin θ_2)]` into
`𝔼[a_1 a_2] * 𝔼[sin θ_1 sin θ_2]` when `(a_1, a_2)` is independent of `(θ_1, θ_2)`
(`Appendix A, Eq. (11)`). -/
theorem polar_imag_corr_eq_mul_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a₁ a₂ θ₁ θ₂ : Ω → ℝ}
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    (hindep : IndepFun (fun ω => (a₁ ω, a₂ ω)) (fun ω => (θ₁ ω, θ₂ ω)) μ) :
    (∫ ω, (a₁ ω * Real.sin (θ₁ ω)) * (a₂ ω * Real.sin (θ₂ ω)) ∂μ) =
      (∫ ω, a₁ ω * a₂ ω ∂μ) * (∫ ω, Real.sin (θ₁ ω) * Real.sin (θ₂ ω) ∂μ) := by
  let f : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  let g : ℝ × ℝ → ℝ := fun p => Real.sin p.1 * Real.sin p.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  have hg : Measurable g :=
    (Real.measurable_sin.comp measurable_fst).mul (Real.measurable_sin.comp measurable_snd)
  have h_pt : (fun ω => (a₁ ω * Real.sin (θ₁ ω)) * (a₂ ω * Real.sin (θ₂ ω))) =
      fun ω => f (a₁ ω, a₂ ω) * g (θ₁ ω, θ₂ ω) := by
    ext ω
    dsimp [f, g]
    ring
  rw [h_pt]
  exact hindep.integral_fun_comp_mul_comp
    (ha₁.prodMk ha₂).aemeasurable (hθ₁.prodMk hθ₂).aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Marginal phase density invariance under a `π / 2` shift: `f(θ) = f(θ + π / 2)`
(`Appendix A, Eq. (13)`). -/
def HasQuarterPeriodMarginal (f : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, f θ = f (θ + Real.pi / 2)

/-- Unfolding characterization of `HasQuarterPeriodMarginal`. -/
lemma hasQuarterPeriodMarginal_iff (f : ℝ → ℝ) :
    HasQuarterPeriodMarginal f ↔ ∀ θ : ℝ, f θ = f (θ + Real.pi / 2) := by
  unfold HasQuarterPeriodMarginal
  rfl

/-- Every function satisfying `HasQuarterPeriodMarginal` has period `2 * π`. -/
theorem HasQuarterPeriodMarginal.periodic_two_pi {f : ℝ → ℝ} (hf : HasQuarterPeriodMarginal f) :
    Function.Periodic f (2 * Real.pi) := by
  intro θ
  have h1 := hf θ
  have h2 := hf (θ + Real.pi / 2)
  have h3 := hf (θ + Real.pi)
  have h4 := hf (θ + 3 * Real.pi / 2)
  have heq : θ + 2 * Real.pi = θ + 3 * Real.pi / 2 + Real.pi / 2 := by ring
  calc
    f (θ + 2 * Real.pi) = f (θ + 3 * Real.pi / 2 + Real.pi / 2) := by rw [heq]
    _ = f (θ + 3 * Real.pi / 2) := h4.symm
    _ = f (θ + Real.pi + Real.pi / 2) := by ring_nf
    _ = f (θ + Real.pi) := h3.symm
    _ = f (θ + Real.pi / 2 + Real.pi / 2) := by ring_nf
    _ = f (θ + Real.pi / 2) := h2.symm
    _ = f θ := h1.symm

/-- Diagonal translation invariance of the conditional phase density:
`f_{Θ_2|Θ_1}(θ_2 | θ_1) = f_{Θ_2|Θ_1}(θ_2 + α | θ_1 + α)` for all `α ∈ ℝ`
(`Appendix A, Eq. (15)`). -/
def HasShiftInvariantConditional (f_cond : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ₁ θ₂ α : ℝ, f_cond θ₂ θ₁ = f_cond (θ₂ + α) (θ₁ + α)

/-- Unfolding characterization of `HasShiftInvariantConditional`. -/
lemma hasShiftInvariantConditional_iff (f_cond : ℝ → ℝ → ℝ) :
    HasShiftInvariantConditional f_cond ↔
      ∀ θ₁ θ₂ α : ℝ, f_cond θ₂ θ₁ = f_cond (θ₂ + α) (θ₁ + α) := by
  unfold HasShiftInvariantConditional
  rfl

/-- Core iterated-integral identity from `Appendix A, Eqs. (12)–(16)` over `[0, 2π]`:
for `2π`-periodic densities `f₁` and `f_cond` satisfying `HasQuarterPeriodMarginal f₁` (`Eq. (13)`)
and `HasShiftInvariantConditional f_cond` (`Eq. (15)`), the cosine and sine iterated expectations
coincide. -/
theorem iterated_cos_mul_eq_sin_mul {f₁ : ℝ → ℝ} {f_cond : ℝ → ℝ → ℝ}
    (hf₁_q : HasQuarterPeriodMarginal f₁)
    (hf_cond_per : ∀ θ₁ : ℝ, Function.Periodic (fun θ₂ => f_cond θ₂ θ₁) (2 * Real.pi))
    (hf_cond_shift : HasShiftInvariantConditional f_cond) :
    (∫ θ₁ in (0 : ℝ)..2 * Real.pi,
      Real.cos θ₁ * f₁ θ₁ * ∫ θ₂ in (0 : ℝ)..2 * Real.pi, Real.cos θ₂ * f_cond θ₂ θ₁) =
    (∫ θ₁ in (0 : ℝ)..2 * Real.pi,
      Real.sin θ₁ * f₁ θ₁ * ∫ θ₂ in (0 : ℝ)..2 * Real.pi, Real.sin θ₂ * f_cond θ₂ θ₁) := by
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := hf₁_q.periodic_two_pi
  have h_inner : ∀ θ₁ : ℝ,
      (∫ θ₂ in (0 : ℝ)..2 * Real.pi, Real.cos θ₂ * f_cond θ₂ θ₁) =
        ∫ θ₂' in (0 : ℝ)..2 * Real.pi, Real.sin θ₂' * f_cond (θ₂' - Real.pi / 2) θ₁ := by
    intro θ₁
    let g₂ : ℝ → ℝ := fun θ₂ => Real.cos θ₂ * f_cond θ₂ θ₁
    have hg₂_per : Function.Periodic g₂ (2 * Real.pi) := by
      intro θ₂
      dsimp [g₂]
      have hper : f_cond (θ₂ + 2 * Real.pi) θ₁ = f_cond θ₂ θ₁ := hf_cond_per θ₁ θ₂
      rw [Real.cos_periodic θ₂, hper]
    calc
      (∫ θ₂ in (0 : ℝ)..2 * Real.pi, g₂ θ₂)
          = ∫ θ₂ in (0 : ℝ)..0 + 2 * Real.pi, g₂ θ₂ := by ring_nf
      _ = ∫ θ₂ in -(Real.pi / 2)..-(Real.pi / 2) + 2 * Real.pi, g₂ θ₂ :=
          hg₂_per.intervalIntegral_add_eq 0 (-(Real.pi / 2))
      _ = ∫ θ₂ in (0 - Real.pi / 2)..(2 * Real.pi - Real.pi / 2), g₂ θ₂ := by ring_nf
      _ = ∫ θ₂' in (0 : ℝ)..2 * Real.pi, g₂ (θ₂' - Real.pi / 2) :=
          (intervalIntegral.integral_comp_sub_right g₂ (Real.pi / 2)).symm
      _ = ∫ θ₂' in (0 : ℝ)..2 * Real.pi, Real.sin θ₂' * f_cond (θ₂' - Real.pi / 2) θ₁ := by
          refine intervalIntegral.integral_congr fun θ₂' _ => ?_
          dsimp [g₂]
          rw [Real.cos_sub_pi_div_two]
  let g₁ : ℝ → ℝ := fun θ₁ =>
    Real.cos θ₁ * f₁ θ₁ * ∫ θ₂ in (0 : ℝ)..2 * Real.pi, Real.cos θ₂ * f_cond θ₂ θ₁
  have hg₁_per : Function.Periodic g₁ (2 * Real.pi) := by
    intro θ₁
    dsimp [g₁]
    have hcond_shift_2pi : ∀ θ₂ : ℝ, f_cond θ₂ (θ₁ + 2 * Real.pi) = f_cond θ₂ θ₁ := by
      intro θ₂
      calc
        f_cond θ₂ (θ₁ + 2 * Real.pi) = f_cond (θ₂ + 2 * Real.pi) (θ₁ + 2 * Real.pi) :=
          (hf_cond_per (θ₁ + 2 * Real.pi) θ₂).symm
        _ = f_cond θ₂ θ₁ := (hf_cond_shift θ₁ θ₂ (2 * Real.pi)).symm
    rw [Real.cos_periodic θ₁, hf₁_per θ₁]
    simp_rw [hcond_shift_2pi]
  calc
    (∫ θ₁ in (0 : ℝ)..2 * Real.pi, g₁ θ₁)
        = ∫ θ₁ in (0 : ℝ)..0 + 2 * Real.pi, g₁ θ₁ := by ring_nf
    _ = ∫ θ₁ in -(Real.pi / 2)..-(Real.pi / 2) + 2 * Real.pi, g₁ θ₁ :=
        hg₁_per.intervalIntegral_add_eq 0 (-(Real.pi / 2))
    _ = ∫ θ₁ in (0 - Real.pi / 2)..(2 * Real.pi - Real.pi / 2), g₁ θ₁ := by ring_nf
    _ = ∫ θ₁' in (0 : ℝ)..2 * Real.pi, g₁ (θ₁' - Real.pi / 2) :=
        (intervalIntegral.integral_comp_sub_right g₁ (Real.pi / 2)).symm
    _ = ∫ θ₁' in (0 : ℝ)..2 * Real.pi,
          Real.sin θ₁' * f₁ θ₁' *
            ∫ θ₂' in (0 : ℝ)..2 * Real.pi, Real.sin θ₂' * f_cond θ₂' θ₁' := by
        refine intervalIntegral.integral_congr fun θ₁' _ => ?_
        dsimp [g₁]
        rw [Real.cos_sub_pi_div_two, h_inner (θ₁' - Real.pi / 2)]
        have hf₁_shift : f₁ (θ₁' - Real.pi / 2) = f₁ θ₁' := by
          have h := hf₁_q (θ₁' - Real.pi / 2)
          simpa [sub_add_cancel] using h
        rw [hf₁_shift]
        congr 1
        refine intervalIntegral.integral_congr fun θ₂' _ => ?_
        have hcond_diag : f_cond (θ₂' - Real.pi / 2) (θ₁' - Real.pi / 2) = f_cond θ₂' θ₁' := by
          have h := hf_cond_shift (θ₁' - Real.pi / 2) (θ₂' - Real.pi / 2) (Real.pi / 2)
          simpa [sub_add_cancel] using h
        rw [hcond_diag]

/-- Restricted Lebesgue measure on the phase angle interval `(0, 2π]`. -/
noncomputable def phaseIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Definitional formula for `phaseIntervalMeasure`. -/
lemma phaseIntervalMeasure_def :
    phaseIntervalMeasure = volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
  unfold phaseIntervalMeasure
  rfl

/-- Joint probability density `f(θ_1, θ_2) = f_1(θ_1) f_{Θ_2|Θ_1}(θ_2 | θ_1)` of a pair of phase
angles `(θ_1, θ_2)` on `(0, 2π]^2` (`Appendix A, Eq. (12)`). -/
structure HasJointPhaseDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ₁ θ₂ : Ω → ℝ) (f₁ : ℝ → ℝ) (f_cond : ℝ → ℝ → ℝ) : Prop where
  /-- Nonnegativity of the marginal phase density `f_1`. -/
  nonneg_f₁ : ∀ u₁ : ℝ, 0 ≤ f₁ u₁
  /-- Nonnegativity of the conditional phase density `f_{Θ_2|Θ_1}`. -/
  nonneg_f_cond : ∀ u₁ u₂ : ℝ, 0 ≤ f_cond u₂ u₁
  /-- Measurability of the marginal phase density `f_1`. -/
  measurable_f₁ : Measurable f₁
  /-- Joint measurability of the conditional phase density `(u_1, u_2) ↦ f_{Θ_2|Θ_1}(u_2 | u_1)`. -/
  measurable_f_cond : Measurable fun p : ℝ × ℝ => f_cond p.2 p.1
  /-- Integrability of the joint density on `(0, 2π]^2`. -/
  integrable_density :
    Integrable (fun p : ℝ × ℝ => f₁ p.1 * f_cond p.2 p.1)
      (phaseIntervalMeasure.prod phaseIntervalMeasure)
  /-- The pushforward law of `(θ_1, θ_2)` under `μ` has density `f_1(u_1) f_{Θ_2|Θ_1}(u_2 | u_1)`
  with respect to `phaseIntervalMeasure × phaseIntervalMeasure`. -/
  map_eq :
    μ.map (fun ω => (θ₁ ω, θ₂ ω)) =
      (phaseIntervalMeasure.prod phaseIntervalMeasure).withDensity
        fun p => ENNReal.ofReal (f₁ p.1 * f_cond p.2 p.1)

/-- Derivation of the iterated expectation formula (`Appendix A, Eq. (12)`) for any bounded
continuous observable `g(θ_1, θ_2)` under `HasJointPhaseDensity`. -/
theorem HasJointPhaseDensity.integral_eq_iterated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ₁ θ₂ : Ω → ℝ} {f₁ : ℝ → ℝ} {f_cond : ℝ → ℝ → ℝ}
    (hd : HasJointPhaseDensity μ θ₁ θ₂ f₁ f_cond)
    (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    {C : ℝ} (hg_bdd : ∀ x y : ℝ, |g x y| ≤ C) :
    (∫ ω, g (θ₁ ω) (θ₂ ω) ∂μ) =
      ∫ u₁ in (0 : ℝ)..2 * Real.pi,
        f₁ u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, g u₁ u₂ * f_cond u₂ u₁ := by
  have : IsFiniteMeasure phaseIntervalMeasure := by
    refine ⟨?_⟩
    unfold phaseIntervalMeasure
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  let ρ : ℝ × ℝ → NNReal := fun p => Real.toNNReal (f₁ p.1 * f_cond p.2 p.1)
  have hρ_meas : Measurable ρ :=
    ((hd.measurable_f₁.comp measurable_fst).mul hd.measurable_f_cond).real_toNNReal
  have hρ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ f₁ p.1 * f_cond p.2 p.1 := fun p =>
    mul_nonneg (hd.nonneg_f₁ p.1) (hd.nonneg_f_cond p.1 p.2)
  have hρ_enn :
      (fun p : ℝ × ℝ => (ρ p : ℝ≥0∞)) =
        fun p : ℝ × ℝ => ENNReal.ofReal (f₁ p.1 * f_cond p.2 p.1) := by
    ext p
    simp [ρ, ENNReal.ofReal]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ => g p.1 p.2 * (f₁ p.1 * f_cond p.2 p.1))
        (phaseIntervalMeasure.prod phaseIntervalMeasure) := by
    refine hd.integrable_density.bdd_mul (c := C) hg_cont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hg_bdd p.1 p.2)
  have h_map :
      (∫ ω, g (θ₁ ω) (θ₂ ω) ∂μ) =
        ∫ p : ℝ × ℝ, g p.1 p.2 ∂(μ.map fun ω => (θ₁ ω, θ₂ ω)) :=
    (integral_map (hθ₁.prodMk hθ₂).aemeasurable hg_cont.aestronglyMeasurable).symm
  rw [h_map, hd.map_eq, ← hρ_enn, integral_withDensity_eq_integral_smul hρ_meas]
  have h_comm :
      (∫ p : ℝ × ℝ, ρ p • g p.1 p.2 ∂(phaseIntervalMeasure.prod phaseIntervalMeasure)) =
        ∫ p : ℝ × ℝ, g p.1 p.2 * (f₁ p.1 * f_cond p.2 p.1)
          ∂(phaseIntervalMeasure.prod phaseIntervalMeasure) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρ_nonneg p), mul_comm]
  rw [h_comm, integral_prod _ hint_prod]
  unfold phaseIntervalMeasure
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2pi]
  refine intervalIntegral.integral_congr fun u₁ _ => ?_
  rw [← intervalIntegral.integral_of_le h2pi]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u₂ _ => ?_
  ring

/-- Equality `𝔼[cos θ_1 cos θ_2] = 𝔼[sin θ_1 sin θ_2]` derived from a joint phase density on
`(0, 2π]^2` satisfying `Eqs. (13)` and `(15)`. -/
theorem HasJointPhaseDensity.cos_corr_eq_sin_corr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ₁ θ₂ : Ω → ℝ} {f₁ : ℝ → ℝ} {f_cond : ℝ → ℝ → ℝ}
    (hd : HasJointPhaseDensity μ θ₁ θ₂ f₁ f_cond)
    (hθ₁ : Measurable θ₁) (hθ₂ : Measurable θ₂)
    (hf₁_q : HasQuarterPeriodMarginal f₁)
    (hf_cond_per : ∀ u₁ : ℝ, Function.Periodic (fun u₂ => f_cond u₂ u₁) (2 * Real.pi))
    (hf_cond_shift : HasShiftInvariantConditional f_cond) :
    (∫ ω, Real.cos (θ₁ ω) * Real.cos (θ₂ ω) ∂μ) =
      ∫ ω, Real.sin (θ₁ ω) * Real.sin (θ₂ ω) ∂μ := by
  have hcos_cont : Continuous fun p : ℝ × ℝ => Real.cos p.1 * Real.cos p.2 :=
    (Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  have hsin_cont : Continuous fun p : ℝ × ℝ => Real.sin p.1 * Real.sin p.2 :=
    (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  have hcos_bdd : ∀ x y : ℝ, |Real.cos x * Real.cos y| ≤ 1 := fun x y => by
    calc
      |Real.cos x * Real.cos y| = |Real.cos x| * |Real.cos y| := abs_mul _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one x
        · exact Real.abs_cos_le_one y
      _ = 1 := one_mul 1
  have hsin_bdd : ∀ x y : ℝ, |Real.sin x * Real.sin y| ≤ 1 := fun x y => by
    calc
      |Real.sin x * Real.sin y| = |Real.sin x| * |Real.sin y| := abs_mul _ _
      _ ≤ 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one x
        · exact Real.abs_sin_le_one y
      _ = 1 := one_mul 1
  rw [hd.integral_eq_iterated hθ₁ hθ₂ hcos_cont hcos_bdd,
    hd.integral_eq_iterated hθ₁ hθ₂ hsin_cont hsin_bdd]
  have h_rearrange_cos :
      (∫ u₁ in (0 : ℝ)..2 * Real.pi,
        f₁ u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.cos u₁ * Real.cos u₂ * f_cond u₂ u₁) =
      ∫ u₁ in (0 : ℝ)..2 * Real.pi,
        Real.cos u₁ * f₁ u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.cos u₂ * f_cond u₂ u₁ := by
    refine intervalIntegral.integral_congr fun u₁ _ => ?_
    have hpull :
        (∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.cos u₁ * Real.cos u₂ * f_cond u₂ u₁) =
          Real.cos u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.cos u₂ * f_cond u₂ u₁ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u₂ _ => ?_
      ring
    rw [hpull]
    ring
  have h_rearrange_sin :
      (∫ u₁ in (0 : ℝ)..2 * Real.pi,
        f₁ u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.sin u₁ * Real.sin u₂ * f_cond u₂ u₁) =
      ∫ u₁ in (0 : ℝ)..2 * Real.pi,
        Real.sin u₁ * f₁ u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.sin u₂ * f_cond u₂ u₁ := by
    refine intervalIntegral.integral_congr fun u₁ _ => ?_
    have hpull :
        (∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.sin u₁ * Real.sin u₂ * f_cond u₂ u₁) =
          Real.sin u₁ * ∫ u₂ in (0 : ℝ)..2 * Real.pi, Real.sin u₂ * f_cond u₂ u₁ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u₂ _ => ?_
      ring
    rw [hpull]
    ring
  rw [h_rearrange_cos, h_rearrange_sin]
  exact iterated_cos_mul_eq_sin_mul hf₁_q hf_cond_per hf_cond_shift

/-- Pairwise statistical regularity of a polar angular-delay CSI channel (`Theorem 1` and
`Appendix A`): magnitudes and phases are measurable, pairwise magnitude products at distinct
entries `(i_1, j_1) ≠ (i_2, j_2)` are integrable, magnitudes and phases are independent on
distinct entry pairs, and distinct phase pairs admit `2π`-periodic joint densities satisfying
`Eqs. (13)` and `(15)`. -/
structure SymmetricPhaseCsiModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N_cc N_t : ℕ} (ch : PolarCsiChannel Ω N_cc N_t) : Prop where
  /-- Measurability of entry magnitudes. -/
  measurable_mag : ∀ i j, Measurable fun ω => ch.mag ω i j
  /-- Measurability of entry phases. -/
  measurable_phase : ∀ i j, Measurable fun ω => ch.phase ω i j
  /-- Integrability of pairwise magnitude products on distinct entries. -/
  integrable_mag_prod : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
    Integrable (fun ω => ch.mag ω i₁ j₁ * ch.mag ω i₂ j₂) μ
  /-- Independence of pairwise magnitudes `(a_1, a_2)` and phases `(θ_1, θ_2)` on distinct
  entries. -/
  indep_mag_phase : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
    IndepFun (fun ω => (ch.mag ω i₁ j₁, ch.mag ω i₂ j₂))
      (fun ω => (ch.phase ω i₁ j₁, ch.phase ω i₂ j₂)) μ
  /-- Existence of `2π`-periodic joint phase densities satisfying `Eqs. (13)` and `(15)` on
  distinct entry pairs. -/
  has_symmetric_phase_density : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
    ∃ (f₁ : ℝ → ℝ) (f_cond : ℝ → ℝ → ℝ),
      HasJointPhaseDensity μ (fun ω => ch.phase ω i₁ j₁) (fun ω => ch.phase ω i₂ j₂)
        f₁ f_cond ∧
      HasQuarterPeriodMarginal f₁ ∧
      (∀ u₁ : ℝ, Function.Periodic (fun u₂ => f_cond u₂ u₁) (2 * Real.pi)) ∧
      HasShiftInvariantConditional f_cond

private lemma SymmetricPhaseCsiModel.integrable_real_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N_cc N_t : ℕ} {ch : PolarCsiChannel Ω N_cc N_t}
    (hmod : SymmetricPhaseCsiModel μ ch) {i₁ : Fin N_cc} {j₁ : Fin N_t}
    {i₂ : Fin N_cc} {j₂ : Fin N_t} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Integrable (fun ω =>
      csiRealPart (ch.matrix ω) i₁ j₁ * csiRealPart (ch.matrix ω) i₂ j₂) μ := by
  have h_pt : (fun ω => csiRealPart (ch.matrix ω) i₁ j₁ * csiRealPart (ch.matrix ω) i₂ j₂) =
      fun ω => (Real.cos (ch.phase ω i₁ j₁) * Real.cos (ch.phase ω i₂ j₂)) *
        (ch.mag ω i₁ j₁ * ch.mag ω i₂ j₂) := by
    ext ω
    rw [PolarCsiChannel.realPart_apply, PolarCsiChannel.realPart_apply]
    ring
  rw [h_pt]
  refine (hmod.integrable_mag_prod i₁ j₁ i₂ j₂ hne).bdd_mul (c := 1) ?_ ?_
  · exact ((Real.measurable_cos.comp (hmod.measurable_phase i₁ j₁)).mul
      (Real.measurable_cos.comp (hmod.measurable_phase i₂ j₂))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.cos (ch.phase ω i₁ j₁)| * |Real.cos (ch.phase ω i₂ j₂)| ≤ 1 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ = 1 := one_mul 1

private lemma SymmetricPhaseCsiModel.integrable_imag_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N_cc N_t : ℕ} {ch : PolarCsiChannel Ω N_cc N_t}
    (hmod : SymmetricPhaseCsiModel μ ch) {i₁ : Fin N_cc} {j₁ : Fin N_t}
    {i₂ : Fin N_cc} {j₂ : Fin N_t} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Integrable (fun ω =>
      csiImagPart (ch.matrix ω) i₁ j₁ * csiImagPart (ch.matrix ω) i₂ j₂) μ := by
  have h_pt : (fun ω => csiImagPart (ch.matrix ω) i₁ j₁ * csiImagPart (ch.matrix ω) i₂ j₂) =
      fun ω => (Real.sin (ch.phase ω i₁ j₁) * Real.sin (ch.phase ω i₂ j₂)) *
        (ch.mag ω i₁ j₁ * ch.mag ω i₂ j₂) := by
    ext ω
    rw [PolarCsiChannel.imagPart_apply, PolarCsiChannel.imagPart_apply]
    ring
  rw [h_pt]
  refine (hmod.integrable_mag_prod i₁ j₁ i₂ j₂ hne).bdd_mul (c := 1) ?_ ?_
  · exact ((Real.measurable_sin.comp (hmod.measurable_phase i₁ j₁)).mul
      (Real.measurable_sin.comp (hmod.measurable_phase i₂ j₂))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |Real.sin (ch.phase ω i₁ j₁)| * |Real.sin (ch.phase ω i₂ j₂)| ≤ 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_sin_le_one _
      _ = 1 := one_mul 1

private lemma entry_real_corr_eq_imag_corr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_cc N_t : ℕ} {ch : PolarCsiChannel Ω N_cc N_t}
    (hmod : SymmetricPhaseCsiModel μ ch) (i₁ : Fin N_cc) (j₁ : Fin N_t)
    (i₂ : Fin N_cc) (j₂ : Fin N_t) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (∫ ω, csiRealPart (ch.matrix ω) i₁ j₁ * csiRealPart (ch.matrix ω) i₂ j₂ ∂μ) =
      ∫ ω, csiImagPart (ch.matrix ω) i₁ j₁ * csiImagPart (ch.matrix ω) i₂ j₂ ∂μ := by
  simp_rw [PolarCsiChannel.realPart_apply, PolarCsiChannel.imagPart_apply]
  rw [polar_real_corr_eq_mul_expectation (hmod.measurable_mag i₁ j₁) (hmod.measurable_mag i₂ j₂)
        (hmod.measurable_phase i₁ j₁) (hmod.measurable_phase i₂ j₂)
        (hmod.indep_mag_phase i₁ j₁ i₂ j₂ hne),
      polar_imag_corr_eq_mul_expectation (hmod.measurable_mag i₁ j₁) (hmod.measurable_mag i₂ j₂)
        (hmod.measurable_phase i₁ j₁) (hmod.measurable_phase i₂ j₂)
        (hmod.indep_mag_phase i₁ j₁ i₂ j₂ hne)]
  obtain ⟨f₁, f_cond, hdens, hf₁_q, hf_per, hf_shift⟩ :=
    hmod.has_symmetric_phase_density i₁ j₁ i₂ j₂ hne
  rw [hdens.cos_corr_eq_sin_corr (hmod.measurable_phase i₁ j₁) (hmod.measurable_phase i₂ j₂)
    hf₁_q hf_per hf_shift]

private lemma integral_finset_univ_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  suffices h : Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ from h.2
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      obtain ⟨h_sum_int, h_sum_eq⟩ := ih hs_int
      exact ⟨ha_int.add h_sum_int, by rw [MeasureTheory.integral_add ha_int h_sum_int, h_sum_eq]⟩

/-- **Theorem 1 (`Section III.A`, proved in `Appendix A`)**:
For a complex angular-delay CSI channel whose magnitudes and phases are independent and whose
phase probability densities satisfy the quarter-period marginal symmetry `Eq. (13)` and diagonal
shift invariance `Eq. (15)`, the correlation of the real part equals the correlation of the
imaginary part in both the angular domain (`R_a^R(t) = R_a^I(t)`) and the delay domain
(`R_d^R(t) = R_d^I(t)`) for all `1 ≤ t < min(N_cc, N_t)`. -/
theorem theorem_1_correlation_similarity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_cc N_t : ℕ} {ch : PolarCsiChannel Ω N_cc N_t}
    (hmod : SymmetricPhaseCsiModel μ ch) (t : ℕ) (ht_pos : 1 ≤ t)
    (ht_lt : t < min N_cc N_t) :
    angularCorrReal μ ch.matrix t (by omega) = angularCorrImag μ ch.matrix t (by omega) ∧
    delayCorrReal μ ch.matrix t (by omega) = delayCorrImag μ ch.matrix t (by omega) := by
  have hne_ang : ∀ i : Fin N_cc,
      (i, (⟨0, by omega⟩ : Fin N_t)) ≠ (i, (⟨t, by omega⟩ : Fin N_t)) := by
    intro i h
    have hval := congrArg (fun p : Fin N_cc × Fin N_t => p.2.val) h
    simp only at hval
    omega
  have hne_del : ∀ i : Fin N_t,
      ((⟨0, by omega⟩ : Fin N_cc), i) ≠ ((⟨t, by omega⟩ : Fin N_cc), i) := by
    intro i h
    have hval := congrArg (fun p : Fin N_cc × Fin N_t => p.1.val) h
    simp only at hval
    omega
  constructor
  · rw [angularCorrReal_def, angularCorrImag_def]
    congr 1
    rw [integral_finset_univ_sum μ Finset.univ _ (fun i _ =>
          hmod.integrable_real_prod (hne_ang i)),
        integral_finset_univ_sum μ Finset.univ _ (fun i _ =>
          hmod.integrable_imag_prod (hne_ang i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact entry_real_corr_eq_imag_corr hmod i ⟨0, by omega⟩ i ⟨t, by omega⟩ (hne_ang i)
  · rw [delayCorrReal_def, delayCorrImag_def]
    congr 1
    rw [integral_finset_univ_sum μ Finset.univ _ (fun i _ =>
          hmod.integrable_real_prod (hne_del i)),
        integral_finset_univ_sum μ Finset.univ _ (fun i _ =>
          hmod.integrable_imag_prod (hne_del i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact entry_real_corr_eq_imag_corr hmod ⟨0, by omega⟩ i ⟨t, by omega⟩ i (hne_del i)

/-- Uniform phase marginal density `f_1(θ) = 1 / (2π)` on `(0, 2π]` (`Appendix A`, after
`Eq. (15)`). -/
noncomputable def uniformPhaseDensity : ℝ → ℝ :=
  fun _ => 1 / (2 * Real.pi)

/-- Definitional formula for `uniformPhaseDensity`. -/
lemma uniformPhaseDensity_def (θ : ℝ) :
    uniformPhaseDensity θ = 1 / (2 * Real.pi) := by
  unfold uniformPhaseDensity
  rfl

/-- Uniform conditional phase density `f_{Θ_2|Θ_1}(θ_2 | θ_1) = 1 / (2π)` (`Appendix A`, after
`Eq. (15)`). -/
noncomputable def uniformConditionalDensity : ℝ → ℝ → ℝ :=
  fun _ _ => 1 / (2 * Real.pi)

/-- Definitional formula for `uniformConditionalDensity`. -/
lemma uniformConditionalDensity_def (θ₂ θ₁ : ℝ) :
    uniformConditionalDensity θ₂ θ₁ = 1 / (2 * Real.pi) := by
  unfold uniformConditionalDensity
  rfl

/-- `2π`-periodicity of `uniformConditionalDensity` in `θ_2`. -/
theorem uniformConditionalDensity_periodic (θ₁ : ℝ) :
    Function.Periodic (fun θ₂ => uniformConditionalDensity θ₂ θ₁) (2 * Real.pi) :=
  fun _ => rfl

/-- The uniform phase density integrates to `1` over `[0, 2π]`. -/
theorem uniformPhaseDensity_integral_eq_one :
    (∫ θ in (0 : ℝ)..2 * Real.pi, uniformPhaseDensity θ) = 1 := by
  simp only [uniformPhaseDensity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- The uniform phase density satisfies `Eq. (13)` (`HasQuarterPeriodMarginal`). -/
theorem uniformPhaseDensity_hasQuarterPeriod :
    HasQuarterPeriodMarginal uniformPhaseDensity :=
  fun _ => rfl

/-- The uniform conditional phase density satisfies `Eq. (15)` (`HasShiftInvariantConditional`). -/
theorem uniformConditionalDensity_hasShiftInvariant :
    HasShiftInvariantConditional uniformConditionalDensity :=
  fun _ _ _ => rfl

/-- Specialization of `Theorem 1` (`Appendix A`, after `Eq. (15)`): when phase pairs at distinct
entries follow the uniform joint density on `(0, 2π]^2` (`f_1(θ) = 1 / (2π)`,
`f_{Θ_2|Θ_1}(θ_2 | θ_1) = 1 / (2π)`), both `Eqs. (13)` and `(15)` hold automatically, yielding
`R_a^R(t) = R_a^I(t)` and `R_d^R(t) = R_d^I(t)`. -/
theorem theorem_1_uniform_phase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N_cc N_t : ℕ} {ch : PolarCsiChannel Ω N_cc N_t}
    (h_mag : ∀ i j, Measurable fun ω => ch.mag ω i j)
    (h_phase : ∀ i j, Measurable fun ω => ch.phase ω i j)
    (h_int : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
      Integrable (fun ω => ch.mag ω i₁ j₁ * ch.mag ω i₂ j₂) μ)
    (h_indep : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
      IndepFun (fun ω => (ch.mag ω i₁ j₁, ch.mag ω i₂ j₂))
        (fun ω => (ch.phase ω i₁ j₁, ch.phase ω i₂ j₂)) μ)
    (h_unif : ∀ i₁ j₁ i₂ j₂, (i₁, j₁) ≠ (i₂, j₂) →
      HasJointPhaseDensity μ (fun ω => ch.phase ω i₁ j₁) (fun ω => ch.phase ω i₂ j₂)
        uniformPhaseDensity uniformConditionalDensity)
    (t : ℕ) (ht_pos : 1 ≤ t) (ht_lt : t < min N_cc N_t) :
    angularCorrReal μ ch.matrix t (by omega) = angularCorrImag μ ch.matrix t (by omega) ∧
    delayCorrReal μ ch.matrix t (by omega) = delayCorrImag μ ch.matrix t (by omega) := by
  refine theorem_1_correlation_similarity ?_ t ht_pos ht_lt
  exact
    { measurable_mag := h_mag
      measurable_phase := h_phase
      integrable_mag_prod := h_int
      indep_mag_phase := h_indep
      has_symmetric_phase_density := fun i₁ j₁ i₂ j₂ hne =>
        ⟨uniformPhaseDensity, uniformConditionalDensity, h_unif i₁ j₁ i₂ j₂ hne,
          uniformPhaseDensity_hasQuarterPeriod, fun _ _ => rfl,
          uniformConditionalDensity_hasShiftInvariant⟩ }

end Papers.arxiv_2105_10283
