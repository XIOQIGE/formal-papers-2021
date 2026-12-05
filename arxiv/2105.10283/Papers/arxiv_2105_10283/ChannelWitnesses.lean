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

public import Papers.arxiv_2105_10283.CorrelationSymmetry
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Concrete Probabilistic Channel Models for Theorem 1

This module constructs two concrete, non-degenerate probability models on canonical Mathlib
measure spaces verifying that the statistical hypotheses of Theorem 1 (`Section III.A`,
`Appendix A`) are jointly satisfiable:

1. **Multi-dimensional polar CSI channel (`uniformPolarChannel`, `uniformPolarMeasure`)**: an
   `N_cc × N_t` random angular-delay CSI matrix `H_s(ω)_{i,j} = a_{i,j}(ω) exp(i θ_{i,j}(ω))`
   with i.i.d. uniform magnitudes on `(0, 1]` and i.i.d. uniform phases on `(0, 2π]` at arbitrary
   dimensions `(N_cc, N_t)`, proving `IsProbabilityMeasure`, `SymmetricPhaseCsiModel`, and the
   exact real-imaginary correlation equalities `R_a^R(t) = R_a^I(t)` and `R_d^R(t) = R_d^I(t)`.
2. **Non-independent correlated phase model (`correlatedPhaseMeasure`)**: a joint probability
   distribution on `(0, 2π]^2` with marginal density `f_1(u_1) = 1 / (2π)` and correlated
   conditional density `f_{Θ_2|Θ_1}(u_2 | u_1) = (1 / (2π)) (1 + (1 / 2) cos(u_2 - u_1))`,
   proving `HasJointPhaseDensity`, `HasQuarterPeriodMarginal` (`Eq. (13)`),
   `HasShiftInvariantConditional` (`Eq. (15)`), and nonzero equal correlations
   `𝔼[cos θ_1 cos θ_2] = 𝔼[sin θ_1 sin θ_2] = 1 / 8 ≠ 0`.

## Main declarations

- `Papers.arxiv_2105_10283.unitPhaseMeasure`: uniform probability measure on `(0, 2π]`.
- `Papers.arxiv_2105_10283.UniformPolarOmega`, `uniformPolarMeasure`, `uniformPolarChannel`:
  concrete random `N_cc × N_t` polar CSI model with independent magnitudes and uniform phases.
- `Papers.arxiv_2105_10283.uniformPolarChannel_symmetricPhaseCsiModel`,
  `uniformPolarChannel_theorem_1`: joint satisfaction of `SymmetricPhaseCsiModel` and
  `theorem_1_correlation_similarity` at arbitrary `(N_cc, N_t)`.
- `Papers.arxiv_2105_10283.correlatedConditionalDensity`, `correlatedPhaseMeasure`,
  `correlatedPhaseMeasure_cos_eq_sin_eq_eighth`: non-independent correlated phase pair with
  nonzero correlation `1 / 8` satisfying `Eqs. (13)` and `(15)`.

## Source correspondence

- `ENet_2021.05.21.tex` (`arXiv:2105.10283v1`), Section III.A
  (`Theorem 1`) and Appendix A (`Eqs. (12)–(16)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10283

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory intervalIntegral

/-- Uniform probability measure on `(0, 2π]`. -/
noncomputable def unitPhaseMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • phaseIntervalMeasure

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma phaseIntervalMeasure_univ :
    phaseIntervalMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [phaseIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

/-- `unitPhaseMeasure` has total mass `1`. -/
theorem unitPhaseMeasure_univ : unitPhaseMeasure Set.univ = 1 := by
  unfold unitPhaseMeasure
  rw [smul_apply, smul_eq_mul, phaseIntervalMeasure_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top]

/-- `unitPhaseMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitPhaseMeasure : IsProbabilityMeasure unitPhaseMeasure :=
  ⟨unitPhaseMeasure_univ⟩

private lemma unitPhaseMeasure_prod_eq_withDensity :
    unitPhaseMeasure.prod unitPhaseMeasure =
      (phaseIntervalMeasure.prod phaseIntervalMeasure).withDensity
        fun p : ℝ × ℝ =>
          ENNReal.ofReal (uniformPhaseDensity p.1 * uniformConditionalDensity p.2 p.1) := by
  have h_dens :
      (fun p : ℝ × ℝ =>
        ENNReal.ofReal (uniformPhaseDensity p.1 * uniformConditionalDensity p.2 p.1)) =
      fun _ : ℝ × ℝ =>
        (ENNReal.ofReal (2 * Real.pi))⁻¹ * (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    ext p
    rw [uniformPhaseDensity_def, uniformConditionalDensity_def, ENNReal.ofReal_mul (by positivity),
      one_div, ENNReal.ofReal_inv_of_pos two_pi_pos]
  have : IsFiniteMeasure phaseIntervalMeasure := by
    refine ⟨?_⟩
    rw [phaseIntervalMeasure_univ]
    exact ENNReal.ofReal_lt_top
  rw [h_dens, withDensity_const]
  unfold unitPhaseMeasure
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

/-- Sample space of magnitude and phase grids `(a, θ)` on `Fin N_cc × Fin N_t`. -/
abbrev UniformPolarOmega (N_cc N_t : ℕ) : Type :=
  (Fin N_cc × Fin N_t → ℝ) × (Fin N_cc × Fin N_t → ℝ)

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

private lemma isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Product probability measure on `Fin N_cc × Fin N_t → ℝ` with i.i.d. uniform `(0, 1]`
entries. -/
noncomputable def uniformMagMeasure (N_cc N_t : ℕ) : Measure (Fin N_cc × Fin N_t → ℝ) :=
  Measure.pi fun _ => unitIntervalMeasure

/-- Product probability measure on `Fin N_cc × Fin N_t → ℝ` with i.i.d. uniform `(0, 2π]`
phase entries. -/
noncomputable def uniformPhaseGridMeasure (N_cc N_t : ℕ) : Measure (Fin N_cc × Fin N_t → ℝ) :=
  Measure.pi fun _ => unitPhaseMeasure

/-- Joint probability measure on `UniformPolarOmega N_cc N_t` with independent magnitudes and
phases. -/
noncomputable def uniformPolarMeasure (N_cc N_t : ℕ) : Measure (UniformPolarOmega N_cc N_t) :=
  (uniformMagMeasure N_cc N_t).prod (uniformPhaseGridMeasure N_cc N_t)

/-- `uniformPolarMeasure N_cc N_t` is a probability measure for all dimensions `(N_cc, N_t)`. -/
theorem isProbabilityMeasure_uniformPolarMeasure (N_cc N_t : ℕ) :
    IsProbabilityMeasure (uniformPolarMeasure N_cc N_t) := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure unitPhaseMeasure := isProbabilityMeasure_unitPhaseMeasure
  unfold uniformPolarMeasure uniformMagMeasure uniformPhaseGridMeasure
  infer_instance

/-- Canonical polar CSI channel `H_s(ω)_{i,j} = ω.1 (i, j) * exp(i * ω.2 (i, j))` on
`UniformPolarOmega N_cc N_t`. -/
def uniformPolarChannel (N_cc N_t : ℕ) :
    PolarCsiChannel (UniformPolarOmega N_cc N_t) N_cc N_t where
  mag := fun ω i j => ω.1 (i, j)
  phase := fun ω i j => ω.2 (i, j)

/-- `uniformPolarChannel N_cc N_t` under `uniformPolarMeasure N_cc N_t` satisfies all regularity,
independence, and phase-symmetry conditions of `SymmetricPhaseCsiModel` for every `(N_cc, N_t)`. -/
theorem uniformPolarChannel_symmetricPhaseCsiModel (N_cc N_t : ℕ) :
    SymmetricPhaseCsiModel (uniformPolarMeasure N_cc N_t) (uniformPolarChannel N_cc N_t) where
  measurable_mag i j := (measurable_pi_apply (i, j)).comp measurable_fst
  measurable_phase i j := (measurable_pi_apply (i, j)).comp measurable_snd
  integrable_mag_prod i₁ j₁ i₂ j₂ _ := by
    have : IsProbabilityMeasure (uniformPolarMeasure N_cc N_t) :=
      isProbabilityMeasure_uniformPolarMeasure N_cc N_t
    have h_meas :
        Measurable fun ω : UniformPolarOmega N_cc N_t => ω.1 (i₁, j₁) * ω.1 (i₂, j₂) :=
      ((measurable_pi_apply (i₁, j₁)).comp measurable_fst).mul
        ((measurable_pi_apply (i₂, j₂)).comp measurable_fst)
    have h_ae_unit : ∀ idx : Fin N_cc × Fin N_t,
        ∀ᵐ ω ∂uniformPolarMeasure N_cc N_t, ω.1 idx ∈ Set.Ioc (0 : ℝ) 1 := by
      intro idx
      have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
      have : IsProbabilityMeasure (uniformPhaseGridMeasure N_cc N_t) := by
        have : IsProbabilityMeasure unitPhaseMeasure := isProbabilityMeasure_unitPhaseMeasure
        unfold uniformPhaseGridMeasure
        infer_instance
      have h_mp :
          MeasurePreserving (fun ω : UniformPolarOmega N_cc N_t => ω.1 idx)
            (uniformPolarMeasure N_cc N_t) unitIntervalMeasure :=
        (measurePreserving_eval (fun _ : Fin N_cc × Fin N_t => unitIntervalMeasure) idx).comp
          measurePreserving_fst
      change (uniformPolarMeasure N_cc N_t)
        ((fun ω : UniformPolarOmega N_cc N_t => ω.1 idx) ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) = 0
      rw [h_mp.measure_preimage measurableSet_Ioc.compl.nullMeasurableSet]
      unfold unitIntervalMeasure
      rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 ?_
    filter_upwards [h_ae_unit (i₁, j₁), h_ae_unit (i₂, j₂)] with ω h1 h2
    dsimp only [uniformPolarChannel]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1.1, abs_of_pos h2.1]
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  indep_mag_phase i₁ j₁ i₂ j₂ _ := by
    have : IsProbabilityMeasure (uniformMagMeasure N_cc N_t) := by
      have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
      unfold uniformMagMeasure
      infer_instance
    have : IsProbabilityMeasure (uniformPhaseGridMeasure N_cc N_t) := by
      have : IsProbabilityMeasure unitPhaseMeasure := isProbabilityMeasure_unitPhaseMeasure
      unfold uniformPhaseGridMeasure
      infer_instance
    have h_base :
        IndepFun (fun ω : UniformPolarOmega N_cc N_t => ω.1)
          (fun ω : UniformPolarOmega N_cc N_t => ω.2)
          (uniformPolarMeasure N_cc N_t) :=
      indepFun_prod measurable_id measurable_id
    have hφ : Measurable fun a : Fin N_cc × Fin N_t → ℝ => (a (i₁, j₁), a (i₂, j₂)) :=
      (measurable_pi_apply (i₁, j₁)).prodMk (measurable_pi_apply (i₂, j₂))
    have hψ : Measurable fun θ : Fin N_cc × Fin N_t → ℝ => (θ (i₁, j₁), θ (i₂, j₂)) :=
      (measurable_pi_apply (i₁, j₁)).prodMk (measurable_pi_apply (i₂, j₂))
    exact h_base.comp hφ hψ
  has_symmetric_phase_density i₁ j₁ i₂ j₂ hne := by
    refine ⟨uniformPhaseDensity, uniformConditionalDensity, ?_,
      uniformPhaseDensity_hasQuarterPeriod, uniformConditionalDensity_periodic,
      uniformConditionalDensity_hasShiftInvariant⟩
    have : IsProbabilityMeasure (uniformMagMeasure N_cc N_t) := by
      have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
      unfold uniformMagMeasure
      infer_instance
    have : IsProbabilityMeasure unitPhaseMeasure := isProbabilityMeasure_unitPhaseMeasure
    have : IsProbabilityMeasure (uniformPhaseGridMeasure N_cc N_t) := by
      unfold uniformPhaseGridMeasure
      infer_instance
    have h_snd :
        (uniformPolarMeasure N_cc N_t).map Prod.snd = uniformPhaseGridMeasure N_cc N_t := by
      unfold uniformPolarMeasure
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have h_iindep :
        iIndepFun (fun (idx : Fin N_cc × Fin N_t) (θ : Fin N_cc × Fin N_t → ℝ) => θ idx)
          (uniformPhaseGridMeasure N_cc N_t) :=
      iIndepFun_pi fun _ => measurable_id.aemeasurable
    have h_pair_indep :
        IndepFun (fun θ : Fin N_cc × Fin N_t → ℝ => θ (i₁, j₁))
          (fun θ : Fin N_cc × Fin N_t → ℝ => θ (i₂, j₂))
          (uniformPhaseGridMeasure N_cc N_t) :=
      h_iindep.indepFun hne
    have h_pair_map :
        (uniformPhaseGridMeasure N_cc N_t).map (fun θ => (θ (i₁, j₁), θ (i₂, j₂))) =
          unitPhaseMeasure.prod unitPhaseMeasure := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
            (measurable_pi_apply (i₁, j₁)).aemeasurable
            (measurable_pi_apply (i₂, j₂)).aemeasurable).mp h_pair_indep]
      unfold uniformPhaseGridMeasure
      rw [(measurePreserving_eval (fun _ : Fin N_cc × Fin N_t => unitPhaseMeasure) (i₁, j₁)).map_eq,
        (measurePreserving_eval (fun _ : Fin N_cc × Fin N_t => unitPhaseMeasure) (i₂, j₂)).map_eq]
    have h_full_map :
        (uniformPolarMeasure N_cc N_t).map
            (fun ω : UniformPolarOmega N_cc N_t => (ω.2 (i₁, j₁), ω.2 (i₂, j₂))) =
          unitPhaseMeasure.prod unitPhaseMeasure := by
      have h_comp :
          (fun ω : UniformPolarOmega N_cc N_t => (ω.2 (i₁, j₁), ω.2 (i₂, j₂))) =
            (fun θ : Fin N_cc × Fin N_t → ℝ => (θ (i₁, j₁), θ (i₂, j₂))) ∘ Prod.snd := rfl
      rw [h_comp, ← Measure.map_map
            ((measurable_pi_apply (i₁, j₁)).prodMk (measurable_pi_apply (i₂, j₂)))
            measurable_snd,
        h_snd, h_pair_map]
    have : IsFiniteMeasure phaseIntervalMeasure := by
      refine ⟨?_⟩
      rw [phaseIntervalMeasure_univ]
      exact ENNReal.ofReal_lt_top
    have h_meas_unif :
        Measurable fun p : ℝ × ℝ =>
          uniformPhaseDensity p.1 * uniformConditionalDensity p.2 p.1 := by
      have h_eq :
          (fun p : ℝ × ℝ => uniformPhaseDensity p.1 * uniformConditionalDensity p.2 p.1) =
            fun _ => (1 / (2 * Real.pi)) * (1 / (2 * Real.pi)) := by
        ext p
        rw [uniformPhaseDensity_def, uniformConditionalDensity_def]
      rw [h_eq]
      exact measurable_const
    refine
      { nonneg_f₁ := fun _ => by rw [uniformPhaseDensity_def]; positivity
        nonneg_f_cond := fun _ _ => by rw [uniformConditionalDensity_def]; positivity
        measurable_f₁ := by
          have h_eq : uniformPhaseDensity = fun _ => 1 / (2 * Real.pi) :=
            funext uniformPhaseDensity_def
          rw [h_eq]
          exact measurable_const
        measurable_f_cond := by
          have h_eq :
              (fun p : ℝ × ℝ => uniformConditionalDensity p.2 p.1) =
                fun _ => 1 / (2 * Real.pi) := by
            ext p
            exact uniformConditionalDensity_def p.2 p.1
          rw [h_eq]
          exact measurable_const
        integrable_density := by
          refine Integrable.of_bound h_meas_unif.aestronglyMeasurable
            ((1 / (2 * Real.pi)) * (1 / (2 * Real.pi)))
            (Filter.Eventually.of_forall fun p => ?_)
          rw [uniformPhaseDensity_def, uniformConditionalDensity_def, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        map_eq := h_full_map.trans unitPhaseMeasure_prod_eq_withDensity }

/-- Concrete instantiation of `Theorem 1` on `uniformPolarChannel N_cc N_t` for all dimensions
`1 ≤ t < min(N_cc, N_t)`. -/
theorem uniformPolarChannel_theorem_1 (N_cc N_t t : ℕ) (ht_pos : 1 ≤ t)
    (ht_lt : t < min N_cc N_t) :
    angularCorrReal (uniformPolarMeasure N_cc N_t) (uniformPolarChannel N_cc N_t).matrix
        t (by omega) =
      angularCorrImag (uniformPolarMeasure N_cc N_t) (uniformPolarChannel N_cc N_t).matrix
        t (by omega) ∧
    delayCorrReal (uniformPolarMeasure N_cc N_t) (uniformPolarChannel N_cc N_t).matrix
        t (by omega) =
      delayCorrImag (uniformPolarMeasure N_cc N_t) (uniformPolarChannel N_cc N_t).matrix
        t (by omega) :=
  theorem_1_correlation_similarity (uniformPolarChannel_symmetricPhaseCsiModel N_cc N_t) t
    ht_pos ht_lt

/-- Correlated conditional phase density
`f_{Θ_2|Θ_1}(θ_2 | θ_1) = (1 / (2π)) (1 + (1/2) cos(θ_2 - θ_1))`, which is non-constant (phases are
dependent) yet satisfies diagonal shift invariance (`Eq. (15)`). -/
noncomputable def correlatedConditionalDensity (θ₂ θ₁ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (1 / 2 : ℝ) * Real.cos (θ₂ - θ₁))

/-- Nonnegativity of `correlatedConditionalDensity`. -/
theorem correlatedConditionalDensity_nonneg (θ₂ θ₁ : ℝ) :
    0 ≤ correlatedConditionalDensity θ₂ θ₁ := by
  unfold correlatedConditionalDensity
  have hcos : -1 ≤ Real.cos (θ₂ - θ₁) := Real.neg_one_le_cos _
  have hpos : 0 ≤ 1 + (1 / 2 : ℝ) * Real.cos (θ₂ - θ₁) := by linarith
  exact mul_nonneg (by positivity) hpos

/-- `2π`-periodicity of `correlatedConditionalDensity` in `θ_2`. -/
theorem correlatedConditionalDensity_periodic (θ₁ : ℝ) :
    Function.Periodic (fun θ₂ => correlatedConditionalDensity θ₂ θ₁) (2 * Real.pi) := by
  intro θ₂
  dsimp only
  unfold correlatedConditionalDensity
  have hsub : θ₂ + 2 * Real.pi - θ₁ = (θ₂ - θ₁) + 2 * Real.pi := by ring
  rw [hsub, Real.cos_periodic]

/-- `correlatedConditionalDensity` satisfies `Eq. (15)` (`HasShiftInvariantConditional`). -/
theorem correlatedConditionalDensity_hasShiftInvariant :
    HasShiftInvariantConditional correlatedConditionalDensity := by
  rw [hasShiftInvariantConditional_iff]
  intro θ₁ θ₂ α
  unfold correlatedConditionalDensity
  have hsub : (θ₂ + α) - (θ₁ + α) = θ₂ - θ₁ := by ring
  rw [hsub]

/-- Joint correlated phase measure on `ℝ × ℝ` supported on `(0, 2π]^2` with density
`f_1(θ_1) f_{Θ_2|Θ_1}(θ_2 | θ_1) = (1 / (2π)^2) (1 + (1/2) cos(θ_2 - θ_1))`. -/
noncomputable def correlatedPhaseMeasure : Measure (ℝ × ℝ) :=
  (phaseIntervalMeasure.prod phaseIntervalMeasure).withDensity
    fun p : ℝ × ℝ =>
      ENNReal.ofReal (uniformPhaseDensity p.1 * correlatedConditionalDensity p.2 p.1)

private lemma correlatedJointDensity_continuous :
    Continuous fun p : ℝ × ℝ =>
      uniformPhaseDensity p.1 * correlatedConditionalDensity p.2 p.1 := by
  have h_eq :
      (fun p : ℝ × ℝ => uniformPhaseDensity p.1 * correlatedConditionalDensity p.2 p.1) =
        fun p : ℝ × ℝ =>
          (1 / (2 * Real.pi)) * correlatedConditionalDensity p.2 p.1 := by
    ext p
    rw [uniformPhaseDensity_def]
  rw [h_eq]
  unfold correlatedConditionalDensity
  fun_prop

private lemma correlatedJointDensity_nonneg (p : ℝ × ℝ) :
    0 ≤ uniformPhaseDensity p.1 * correlatedConditionalDensity p.2 p.1 :=
  mul_nonneg (by rw [uniformPhaseDensity_def]; positivity)
    (correlatedConditionalDensity_nonneg p.2 p.1)

/-- `correlatedPhaseMeasure` satisfies `HasJointPhaseDensity` on `(0, 2π]^2`. -/
theorem correlatedPhaseMeasure_hasJointPhaseDensity :
    HasJointPhaseDensity correlatedPhaseMeasure Prod.fst Prod.snd
      uniformPhaseDensity correlatedConditionalDensity where
  nonneg_f₁ _ := by rw [uniformPhaseDensity_def]; positivity
  nonneg_f_cond u₁ u₂ := correlatedConditionalDensity_nonneg u₂ u₁
  measurable_f₁ := by
    have h_eq : uniformPhaseDensity = fun _ => 1 / (2 * Real.pi) :=
      funext uniformPhaseDensity_def
    rw [h_eq]
    exact measurable_const
  measurable_f_cond := by
    unfold correlatedConditionalDensity
    fun_prop
  integrable_density := by
    have : IsFiniteMeasure phaseIntervalMeasure := by
      refine ⟨?_⟩
      rw [phaseIntervalMeasure_univ]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound correlatedJointDensity_continuous.aestronglyMeasurable
      ((1 / (2 * Real.pi)) * ((1 / (2 * Real.pi)) * (3 / 2))) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (correlatedJointDensity_nonneg p),
      uniformPhaseDensity_def]
    unfold correlatedConditionalDensity
    have hcos : Real.cos (p.2 - p.1) ≤ 1 := Real.cos_le_one _
    have h1 : 0 ≤ 1 / (2 * Real.pi) := by positivity
    gcongr
    linarith
  map_eq := by
    have h_id : (fun p : ℝ × ℝ => (p.1, p.2)) = id := rfl
    rw [h_id, Measure.map_id]
    rfl

private lemma integral_cos_zero_two_pi :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x) = 0 := by
  simp [integral_cos]

private lemma integral_sin_zero_two_pi :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin x) = 0 := by
  simp [integral_sin]

private lemma integral_cos_sq_zero_two_pi :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp

private lemma integral_cos_mul_sin_zero_two_pi :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x * Real.sin x) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => (1 / 2 : ℝ) * (Real.sin t * Real.sin t))
        (Real.cos x * Real.sin x) x := by
    intro x _
    have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun t => Real.sin t * Real.sin t)
        (Real.cos x * Real.sin x + Real.sin x * Real.cos x) x := h1.mul h1
    convert h2.const_mul (1 / 2 : ℝ) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp

private lemma integral_correlatedConditionalDensity (u₁ : ℝ) :
    (∫ u₂ in (0 : ℝ)..2 * Real.pi, correlatedConditionalDensity u₂ u₁) = 1 := by
  unfold correlatedConditionalDensity
  rw [intervalIntegral.integral_const_mul]
  have h_eq :
      (fun u₂ : ℝ => 1 + (1 / 2 : ℝ) * Real.cos (u₂ - u₁)) =
        fun u₂ : ℝ =>
          1 + ((1 / 2 : ℝ) * Real.cos u₁) * Real.cos u₂ +
            ((1 / 2 : ℝ) * Real.sin u₁) * Real.sin u₂ := by
    ext u₂
    rw [Real.cos_sub]
    ring
  rw [h_eq,
    intervalIntegral.integral_add
      ((intervalIntegrable_const).add (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _))
      (Real.continuous_sin.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_zero_two_pi, integral_sin_zero_two_pi,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'
  field_simp [hpi]
  ring

/-- `correlatedPhaseMeasure` has total probability mass `1`. -/
theorem correlatedPhaseMeasure_univ : correlatedPhaseMeasure Set.univ = 1 := by
  have : IsFiniteMeasure phaseIntervalMeasure := by
    refine ⟨?_⟩
    rw [phaseIntervalMeasure_univ]
    exact ENNReal.ofReal_lt_top
  have hd := correlatedPhaseMeasure_hasJointPhaseDensity
  unfold correlatedPhaseMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hd.integrable_density
      (Filter.Eventually.of_forall correlatedJointDensity_nonneg)]
  have h_int :
      (∫ p : ℝ × ℝ, uniformPhaseDensity p.1 * correlatedConditionalDensity p.2 p.1
        ∂(phaseIntervalMeasure.prod phaseIntervalMeasure)) = 1 := by
    rw [integral_prod _ hd.integrable_density, phaseIntervalMeasure_def,
      ← intervalIntegral.integral_of_le two_pi_pos.le]
    have h_inner :
        (fun u₁ : ℝ =>
          ∫ u₂ : ℝ in Set.Ioc 0 (2 * Real.pi),
            uniformPhaseDensity u₁ * correlatedConditionalDensity u₂ u₁) =
        fun u₁ : ℝ => uniformPhaseDensity u₁ := by
      ext u₁
      rw [← intervalIntegral.integral_of_le two_pi_pos.le,
        intervalIntegral.integral_const_mul, integral_correlatedConditionalDensity u₁, mul_one]
    rw [h_inner]
    exact uniformPhaseDensity_integral_eq_one
  rw [h_int, ENNReal.ofReal_one]

/-- `correlatedPhaseMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_correlatedPhaseMeasure :
    IsProbabilityMeasure correlatedPhaseMeasure :=
  ⟨correlatedPhaseMeasure_univ⟩

/-- Under the correlated phase distribution `correlatedPhaseMeasure`, `Theorem 1` yields equal
cosine and sine correlations, both equal to `1 / 8 ≠ 0` (confirming non-independence). -/
theorem correlatedPhaseMeasure_cos_eq_sin_eq_eighth :
    (∫ p : ℝ × ℝ, Real.cos p.1 * Real.cos p.2 ∂correlatedPhaseMeasure) =
      (∫ p : ℝ × ℝ, Real.sin p.1 * Real.sin p.2 ∂correlatedPhaseMeasure) ∧
    (∫ p : ℝ × ℝ, Real.cos p.1 * Real.cos p.2 ∂correlatedPhaseMeasure) = 1 / 8 := by
  have hd := correlatedPhaseMeasure_hasJointPhaseDensity
  have h_eq :
      (∫ p : ℝ × ℝ, Real.cos p.1 * Real.cos p.2 ∂correlatedPhaseMeasure) =
        ∫ p : ℝ × ℝ, Real.sin p.1 * Real.sin p.2 ∂correlatedPhaseMeasure :=
    hd.cos_corr_eq_sin_corr measurable_fst measurable_snd
      uniformPhaseDensity_hasQuarterPeriod correlatedConditionalDensity_periodic
      correlatedConditionalDensity_hasShiftInvariant
  refine ⟨h_eq, ?_⟩
  have hcos_cont : Continuous fun p : ℝ × ℝ => Real.cos p.1 * Real.cos p.2 :=
    (Real.continuous_cos.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
  have hcos_bdd : ∀ x y : ℝ, |Real.cos x * Real.cos y| ≤ 1 := fun x y => by
    rw [abs_mul]
    calc
      |Real.cos x| * |Real.cos y| ≤ 1 * 1 := by
        gcongr
        · exact Real.abs_cos_le_one x
        · exact Real.abs_cos_le_one y
      _ = 1 := one_mul 1
  rw [hd.integral_eq_iterated measurable_fst measurable_snd hcos_cont hcos_bdd]
  have h_inner :
      (fun u₁ : ℝ =>
        ∫ u₂ in (0 : ℝ)..2 * Real.pi,
          Real.cos u₁ * Real.cos u₂ * correlatedConditionalDensity u₂ u₁) =
      fun u₁ : ℝ => (1 / 4 : ℝ) * Real.cos u₁ ^ 2 := by
    ext u₁
    have h_pt :
        (fun u₂ : ℝ => Real.cos u₁ * Real.cos u₂ * correlatedConditionalDensity u₂ u₁) =
          fun u₂ : ℝ =>
            ((1 / (2 * Real.pi)) * Real.cos u₁) * Real.cos u₂ +
              ((1 / (4 * Real.pi)) * Real.cos u₁ ^ 2) * (Real.cos u₂ ^ 2) +
              ((1 / (4 * Real.pi)) * Real.cos u₁ * Real.sin u₁) * (Real.cos u₂ * Real.sin u₂) := by
      ext u₂
      unfold correlatedConditionalDensity
      rw [Real.cos_sub]
      ring
    rw [h_pt]
    have hi1 : IntervalIntegrable
        (fun u₂ : ℝ => ((1 / (2 * Real.pi)) * Real.cos u₁) * Real.cos u₂)
        volume 0 (2 * Real.pi) :=
      Real.continuous_cos.intervalIntegrable _ _ |>.const_mul _
    have hi2 : IntervalIntegrable
        (fun u₂ : ℝ => ((1 / (4 * Real.pi)) * Real.cos u₁ ^ 2) * (Real.cos u₂ ^ 2))
        volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.pow 2).intervalIntegrable _ _ |>.const_mul _
    have hi3 : IntervalIntegrable
        (fun u₂ : ℝ =>
          ((1 / (4 * Real.pi)) * Real.cos u₁ * Real.sin u₁) * (Real.cos u₂ * Real.sin u₂))
        volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _ |>.const_mul _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_zero_two_pi, integral_cos_sq_zero_two_pi, integral_cos_mul_sin_zero_two_pi]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  have h_integrand :
      (fun u₁ : ℝ =>
        uniformPhaseDensity u₁ *
          ∫ u₂ in (0 : ℝ)..2 * Real.pi,
            Real.cos u₁ * Real.cos u₂ * correlatedConditionalDensity u₂ u₁) =
      fun u₁ : ℝ => (1 / (8 * Real.pi)) * Real.cos u₁ ^ 2 := by
    ext u₁
    rw [congrFun h_inner u₁, uniformPhaseDensity_def]
    ring
  rw [h_integrand, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end Papers.arxiv_2105_10283
