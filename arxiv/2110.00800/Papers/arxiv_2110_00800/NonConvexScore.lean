module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00800.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Score-Function Performative Gradient and Biased Drift Bounds

Formalization of the score-function gradient decomposition of performative risk and the resulting
biased-SA correlation and norm bounds (§3 lines 455–464 and Appendix B `\label{app:noncvx}`,
lines 719–753) of Qiang Li and Hoi-To Wai, *"State Dependent Performative Prediction with
Stochastic Approximation"* (`arXiv:2110.00800v1`):

1. **Mean-field drift and score-function performative gradient**:
   - `meanFieldGrad`: biased SA mean-field operator $h(\theta) = \nabla f(\theta; \theta)$.
   - `scoreGrad` and `hasFDerivAt_log_density`: log-density score gradient
     $\nabla_\theta \log p_{\mathcal{D}(\theta)}(z) = p_{\mathcal{D}(\theta)}(z)^{-1}
     \nabla_\theta p_{\mathcal{D}(\theta)}(z)$.
   - `performativeRisk_grad_eq_add_score` and `gradV_eq_meanFieldGrad_add_score`: policy-gradient
     decomposition of $\nabla V(\theta)$ under dominated parametric differentiation.
2. **Score bias constant $c_0$, biased drift lower bound, and gradient upper bound**:
   - `scoreBiasTerm`, `IsScoreBiasBounded`, `scoreBiasSup`, `isScoreBiasBounded_scoreBiasSup`,
     and `isScoreBiasBounded_of_bounded_loss_score`.
   - `norm_integral_loss_smul_score_le`, `IsBiasedDrift`, `HasGradBiasUpperBound`,
     `isBiasedDrift_of_score_decomp`, and
     `hasGradBiasUpperBound_of_score_decomp`.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.meanFieldGrad`,
  `Papers.arxiv_2110_00800.meanFieldGrad_eq_integral`.
- `Papers.arxiv_2110_00800.scoreGrad`, `Papers.arxiv_2110_00800.hasFDerivAt_log_density`.
- `Papers.arxiv_2110_00800.performativeRisk_grad_eq_add_score`,
  `Papers.arxiv_2110_00800.gradV_eq_meanFieldGrad_add_score`.
- `Papers.arxiv_2110_00800.scoreBiasTerm`, `Papers.arxiv_2110_00800.scoreBiasTerm_nonneg`,
  `Papers.arxiv_2110_00800.IsScoreBiasBounded`, `Papers.arxiv_2110_00800.scoreBiasSup`,
  `Papers.arxiv_2110_00800.isScoreBiasBounded_scoreBiasSup`,
  `Papers.arxiv_2110_00800.isScoreBiasBounded_of_bounded_loss_score`,
  `Papers.arxiv_2110_00800.norm_integral_loss_smul_score_le`.
- `Papers.arxiv_2110_00800.IsBiasedDrift`,
  `Papers.arxiv_2110_00800.IsBiasedDrift.le_inner_comm`,
  `Papers.arxiv_2110_00800.IsBiasedDrift.norm_drift_sq_le`,
  `Papers.arxiv_2110_00800.HasGradBiasUpperBound`,
  `Papers.arxiv_2110_00800.HasGradBiasUpperBound.norm_grad_sq_le`,
  `Papers.arxiv_2110_00800.isBiasedDrift_of_score_decomp`,
  `Papers.arxiv_2110_00800.hasGradBiasUpperBound_of_score_decomp`.

## Source correspondence

- `main.tex`:
  - Lines 455–464: `meanFieldGrad`, `IsBiasedDrift`.
  - Lines 719–753: `scoreGrad`, `hasFDerivAt_log_density`,
    `performativeRisk_grad_eq_add_score`, `gradV_eq_meanFieldGrad_add_score`, `scoreBiasTerm`,
    `IsScoreBiasBounded`, `scoreBiasSup`, `isScoreBiasBounded_of_bounded_loss_score`,
    `norm_integral_loss_smul_score_le`, `isBiasedDrift_of_score_decomp`,
    `hasGradBiasUpperBound_of_score_decomp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Mean-field drift and score-function performative gradient -/

section ScoreGradient

/-- **Biased SA mean-field drift** `h(θ) = 𝔼_{z ∼ D(θ)}[∇ℓ(θ; z)] = ∇f(θ; θ)` (`main.tex:457`). -/
def meanFieldGrad {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]
    (D : E → Measure Z) (gradL : E → Z → E) (θ : E) : E :=
  Performative.decoupledGrad D gradL θ θ

theorem meanFieldGrad_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (gradL : E → Z → E) :
    meanFieldGrad D gradL = fun θ ↦ Performative.decoupledGrad D gradL θ θ := by rfl

@[simp, grind =]
theorem meanFieldGrad_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (gradL : E → Z → E) (θ : E) :
    meanFieldGrad D gradL θ = Performative.decoupledGrad D gradL θ θ := by rfl

/-- Integral representation `meanFieldGrad D gradL θ = ∫ z, gradL θ z ∂(D θ)`. -/
theorem meanFieldGrad_eq_integral {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] (D : E → Measure Z) (gradL : E → Z → E) (θ : E) :
    meanFieldGrad D gradL θ = ∫ z, gradL θ z ∂(D θ) := by
  rw [meanFieldGrad_apply, Performative.decoupledGrad_apply]

/-- **Score-function log-density gradient** `(p θ z)⁻¹ • gradP θ z = ∇_θ log p_{D(θ)}(z)`
(`main.tex:724`). -/
def scoreGrad {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → Z → ℝ) (gradP : E → Z → E) (θ : E) (z : Z) : E :=
  (p θ z)⁻¹ • gradP θ z

theorem scoreGrad_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → Z → ℝ) (gradP : E → Z → E) :
    scoreGrad p gradP = fun θ z ↦ (p θ z)⁻¹ • gradP θ z := by rfl

@[simp, grind =]
theorem scoreGrad_apply {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → Z → ℝ) (gradP : E → Z → E) (θ : E) (z : Z) :
    scoreGrad p gradP θ z = (p θ z)⁻¹ • gradP θ z := by rfl

/-- Chain-rule identity `∇_θ log p_{D(θ)}(z) = scoreGrad p gradP θ z` when `p θ z ≠ 0`
(`main.tex:724`). -/
theorem hasFDerivAt_log_density {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → Z → ℝ} {gradP : E → Z → E} {θ : E} {z : Z} (hp_ne : p θ z ≠ 0)
    (hp_deriv : HasFDerivAt (fun θ' ↦ p θ' z) (innerSL ℝ (gradP θ z)) θ) :
    HasFDerivAt (fun θ' ↦ Real.log (p θ' z)) (innerSL ℝ (scoreGrad p gradP θ z)) θ := by
  refine (hp_deriv.log hp_ne).congr_fderiv ?_
  ext v
  simp [scoreGrad_apply]

private theorem integrable_density_smul {Z W : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : Measure Z} {q : Z → ℝ}
    (hq_nn : ∀ z, 0 ≤ q z) (hq_meas : Measurable q) {u : Z → W}
    (hu : Integrable u (ν.withDensity (fun z ↦ ENNReal.ofReal (q z)))) :
    Integrable (fun z ↦ q z • u z) ν := by
  rw [integrable_withDensity_iff_integrable_smul' hq_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu
  refine hu.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hq_nn z)]

/-- **Performative risk score-function gradient decomposition** (`\label{eq:vgrd}`,
`main.tex:721-724`): for density-parameterized distributions `D x = ν.withDensity (ofReal ∘ p x)`
around `θ` with `0 < p θ z`, dominated parametric differentiation yields
`∇V(θ) = meanFieldGrad D gradL θ + ∫ z, ℓ θ z • scoreGrad p gradP θ z ∂(D θ)`. -/
theorem performativeRisk_grad_eq_add_score {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    {ν : Measure Z} {D : E → Measure Z} {p ℓ : E → Z → ℝ} {gradP gradL : E → Z → E}
    {s : Set E} {θ : E} {bound : Z → ℝ}
    (hs : s ∈ 𝓝 θ)
    (hD : ∀ x ∈ s, D x = ν.withDensity (fun z ↦ ENNReal.ofReal (p x z)))
    (hp_pos : ∀ z : Z, 0 < p θ z)
    (hp_nn : ∀ x ∈ s, ∀ z : Z, 0 ≤ p x z)
    (hp_meas : ∀ x ∈ s, Measurable (p x))
    (hℓ_meas : ∀ x ∈ s, AEStronglyMeasurable (ℓ x) ν)
    (hℓ_int : Integrable (ℓ θ) (D θ))
    (hgradL_int : Integrable (gradL θ) (D θ))
    (hscore_int : Integrable (fun z ↦ ℓ θ z • scoreGrad p gradP θ z) (D θ))
    (h_bound : ∀ z : Z, ∀ x ∈ s, ‖p x z • gradL x z + ℓ x z • gradP x z‖ ≤ bound z)
    (hbound_int : Integrable bound ν)
    (hℓ_deriv : ∀ z : Z, ∀ x ∈ s, HasFDerivAt (fun x' ↦ ℓ x' z) (innerSL ℝ (gradL x z)) x)
    (hp_deriv : ∀ z : Z, ∀ x ∈ s, HasFDerivAt (fun x' ↦ p x' z) (innerSL ℝ (gradP x z)) x) :
    HasFDerivAt (Performative.performativeRisk D ℓ)
      (innerSL ℝ (meanFieldGrad D gradL θ +
        ∫ z, ℓ θ z • scoreGrad p gradP θ z ∂(D θ))) θ := by
  have hθs : θ ∈ s := mem_of_mem_nhds hs
  let F : E → Z → ℝ := fun x z ↦ ℓ x z * p x z
  let g : E → Z → E := fun x z ↦ p x z • gradL x z + ℓ x z • gradP x z
  let F' : E → Z → E →L[ℝ] ℝ := fun x z ↦ innerSL ℝ (g x z)
  have hF_int : Integrable (F θ) ν := by
    refine (integrable_density_smul (fun z ↦ (hp_pos z).le) (hp_meas θ hθs)
      (hD θ hθs ▸ hℓ_int)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [F, smul_eq_mul, mul_comm]
  have hg1_int : Integrable (fun z ↦ p θ z • gradL θ z) ν :=
    integrable_density_smul (fun z ↦ (hp_pos z).le) (hp_meas θ hθs) (hD θ hθs ▸ hgradL_int)
  have hg2_int : Integrable (fun z ↦ p θ z • (ℓ θ z • scoreGrad p gradP θ z)) ν :=
    integrable_density_smul (fun z ↦ (hp_pos z).le) (hp_meas θ hθs) (hD θ hθs ▸ hscore_int)
  have hg_eq : g θ = fun z ↦ p θ z • gradL θ z + p θ z • (ℓ θ z • scoreGrad p gradP θ z) := by
    ext z
    have hne : p θ z ≠ 0 := (hp_pos z).ne'
    have hmul : p θ z * (ℓ θ z * (p θ z)⁻¹) = ℓ θ z := by field_simp [hne]
    simp [g, scoreGrad_apply, smul_smul, hmul]
  have hg_int : Integrable (g θ) ν := hg_eq ▸ (hg1_int.add hg2_int)
  have hF'_meas : AEStronglyMeasurable (F' θ) ν :=
    (innerSL ℝ).continuous.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  have hF_meas : ∀ᶠ x in 𝓝 θ, AEStronglyMeasurable (F x) ν := by
    filter_upwards [hs] with x hx
    exact (hℓ_meas x hx).mul (hp_meas x hx).aestronglyMeasurable
  have hF'_bound : ∀ᵐ z ∂ν, ∀ x ∈ s, ‖F' x z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun z x hx ↦ by
      have hle : ‖F' x z‖ ≤ ‖g x z‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ abs_real_inner_le_norm _ _
      exact hle.trans (h_bound z x hx)
  have hF_diff : ∀ᵐ z ∂ν, ∀ x ∈ s, HasFDerivAt (F · z) (F' x z) x :=
    Filter.Eventually.of_forall fun z x hx ↦ by
      have hm := (hℓ_deriv z x hx).mul (hp_deriv z x hx)
      refine hm.congr_fderiv ?_
      ext v
      simp only [F', g, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      ring
  have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    hF'_bound hbound_int hF_diff
  have hev : (fun x ↦ ∫ z, F x z ∂ν) =ᶠ[𝓝 θ] Performative.performativeRisk D ℓ := by
    filter_upwards [hs] with x hx
    rw [Performative.performativeRisk_apply, hD x hx,
      integral_withDensity_eq_integral_toReal_smul (hp_meas x hx).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nn x hx z)]
    simp [F, smul_eq_mul, mul_comm]
  have hderiv_eq : ∫ z, F' θ z ∂ν = innerSL ℝ (meanFieldGrad D gradL θ +
      ∫ z, ℓ θ z • scoreGrad p gradP θ z ∂(D θ)) := by
    have hcomm : ∫ z, F' θ z ∂ν = innerSL ℝ (∫ z, g θ z ∂ν) := by
      simpa [F'] using (innerSL ℝ).integral_comp_comm hg_int
    rw [hcomm]
    congr 1
    rw [hg_eq, integral_add hg1_int hg2_int, meanFieldGrad_eq_integral, hD θ hθs,
      integral_withDensity_eq_integral_toReal_smul (hp_meas θ hθs).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (hp_meas θ hθs).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_) <;>
      (dsimp only; rw [ENNReal.toReal_ofReal (hp_pos z).le])
  rw [← hderiv_eq]
  exact hparam.congr_of_eventuallyEq hev.symm

/-- Uniqueness of the Riesz gradient extracts the vector identity
`gradV θ = meanFieldGrad D gradL θ + ∫ z, ℓ θ z • score θ z ∂(D θ)`. -/
theorem gradV_eq_meanFieldGrad_add_score {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z]
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {gradL score : E → Z → E} {gradV : E → E} {θ : E}
    (hV : HasFDerivAt (Performative.performativeRisk D ℓ) (innerSL ℝ (gradV θ)) θ)
    (hdecomp : HasFDerivAt (Performative.performativeRisk D ℓ)
      (innerSL ℝ (meanFieldGrad D gradL θ + ∫ z, ℓ θ z • score θ z ∂(D θ))) θ) :
    gradV θ = meanFieldGrad D gradL θ + ∫ z, ℓ θ z • score θ z ∂(D θ) :=
  ext_inner_right ℝ fun v ↦ by
    simpa only [innerSL_apply_apply] using DFunLike.congr_fun (hV.unique hdecomp) v

end ScoreGradient

/-! ### 2. Score bias `c₀`, biased drift lower bound, and gradient upper bound -/

section ScoreBias

/-- Pointwise **score-bias functional** `(1 / 2) * ∫ z, |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 ∂(D θ)`
in `\label{app:c_0}` (`main.tex:738-740`). -/
def scoreBiasTerm {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) (θ : E) : ℝ :=
  (1 / 2) * ∫ z, |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 ∂(D θ)

theorem scoreBiasTerm_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) :
    scoreBiasTerm D ℓ score =
      fun θ ↦ (1 / 2) * ∫ z, |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 ∂(D θ) := by rfl

@[simp, grind =]
theorem scoreBiasTerm_apply {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) (θ : E) :
    scoreBiasTerm D ℓ score θ =
      (1 / 2) * ∫ z, |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 ∂(D θ) := by rfl

/-- `scoreBiasTerm` is always nonnegative. -/
theorem scoreBiasTerm_nonneg {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) (θ : E) :
    0 ≤ scoreBiasTerm D ℓ score θ := by
  rw [scoreBiasTerm_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)

/-- Uniform upper bound `c₀` on the score bias across all `θ : E`. -/
def IsScoreBiasBounded {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) (c₀ : ℝ) : Prop :=
  0 ≤ c₀ ∧ ∀ θ : E, scoreBiasTerm D ℓ score θ ≤ c₀

theorem isScoreBiasBounded_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) (c₀ : ℝ) :
    IsScoreBiasBounded D ℓ score c₀ ↔
      0 ≤ c₀ ∧ ∀ θ : E, scoreBiasTerm D ℓ score θ ≤ c₀ := by rfl

@[simp, grind =]
theorem isScoreBiasBounded_iff {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    {D : E → Measure Z} {ℓ : E → Z → ℝ} {score : E → Z → E} {c₀ : ℝ} :
    IsScoreBiasBounded D ℓ score c₀ ↔
      0 ≤ c₀ ∧ ∀ θ : E, scoreBiasTerm D ℓ score θ ≤ c₀ := by rfl

/-- Exact supremum definition `c₀ := ⨆ θ, scoreBiasTerm D ℓ score θ` (`\label{app:c_0}`,
`main.tex:738-740`). -/
def scoreBiasSup {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) : ℝ :=
  ⨆ θ : E, scoreBiasTerm D ℓ score θ

theorem scoreBiasSup_def {E Z : Type*} [NormedAddCommGroup E] [MeasurableSpace Z]
    (D : E → Measure Z) (ℓ : E → Z → ℝ) (score : E → Z → E) :
    scoreBiasSup D ℓ score = ⨆ θ : E, scoreBiasTerm D ℓ score θ := by rfl

/-- When `scoreBiasTerm D ℓ score` is bounded above on a nonempty space `E`, `scoreBiasSup`
is itself a valid `IsScoreBiasBounded` constant and the least such upper bound. -/
theorem isScoreBiasBounded_scoreBiasSup {E Z : Type*} [NormedAddCommGroup E] [Nonempty E]
    [MeasurableSpace Z] {D : E → Measure Z} {ℓ : E → Z → ℝ} {score : E → Z → E} {B : ℝ}
    (hB : IsScoreBiasBounded D ℓ score B) :
    IsScoreBiasBounded D ℓ score (scoreBiasSup D ℓ score) ∧ scoreBiasSup D ℓ score ≤ B := by
  classical
  have hbdd : BddAbove (Set.range (scoreBiasTerm D ℓ score)) :=
    ⟨B, by rintro _ ⟨θ, rfl⟩; exact hB.2 θ⟩
  obtain ⟨θ₀⟩ := ‹Nonempty E›
  rw [scoreBiasSup_def]
  exact ⟨⟨(scoreBiasTerm_nonneg D ℓ score θ₀).trans (le_ciSup hbdd θ₀), le_ciSup hbdd⟩,
    ciSup_le hB.2⟩

/-- **Bounded loss and bounded score imply bounded score bias** (`main.tex:741`): if
`|ℓ θ z| ≤ M_ℓ` and `‖score θ z‖ ≤ M_s` on probability measures `D θ`, then
`IsScoreBiasBounded D ℓ score ((1 / 2) * M_ℓ ^ 2 * M_s ^ 2)`. -/
theorem isScoreBiasBounded_of_bounded_loss_score {E Z : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Z] {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)]
    {ℓ : E → Z → ℝ} {score : E → Z → E} {M_ℓ M_s : ℝ}
    (hℓ : ∀ θ z, |ℓ θ z| ≤ M_ℓ) (hs : ∀ θ z, ‖score θ z‖ ≤ M_s) :
    IsScoreBiasBounded D ℓ score ((1 / 2) * M_ℓ ^ 2 * M_s ^ 2) := by
  refine ⟨by positivity, fun θ ↦ ?_⟩
  rw [scoreBiasTerm_apply]
  by_cases hint : Integrable (fun z ↦ |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2) (D θ)
  · have hle : ∫ z, |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 ∂(D θ) ≤
        ∫ _z, (M_ℓ ^ 2 * M_s ^ 2) ∂(D θ) := by
      refine integral_mono hint (integrable_const _) fun z ↦ ?_
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hℓ θ z) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hs θ z) 2) (by positivity) (by positivity)
    rw [integral_const, probReal_univ, one_smul] at hle
    linarith
  · rw [integral_undef hint, mul_zero]
    positivity

/-- Jensen / Cauchy–Schwarz bound on the expected loss-weighted score vector
(`main.tex:734, 750`): `‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ^ 2 ≤ 2 * scoreBiasTerm D ℓ score θ`
and `‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ≤ Real.sqrt (2 * scoreBiasTerm D ℓ score θ)`. -/
theorem norm_integral_loss_smul_score_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {D : E → Measure Z} {ℓ : E → Z → ℝ} {score : E → Z → E} {θ : E}
    [IsProbabilityMeasure (D θ)]
    (hmeas : AEStronglyMeasurable (fun z ↦ |ℓ θ z| * ‖score θ z‖) (D θ))
    (hint_sq : Integrable (fun z ↦ |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2) (D θ)) :
    ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ^ 2 ≤ 2 * scoreBiasTerm D ℓ score θ ∧
      ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ≤ Real.sqrt (2 * scoreBiasTerm D ℓ score θ) := by
  let f : Z → ℝ := fun z ↦ |ℓ θ z| * ‖score θ z‖
  have hf_sq : (fun z ↦ f z ^ 2) = fun z ↦ |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2 := by
    ext z; dsimp [f]; ring
  have hf_sq_int : Integrable (fun z ↦ f z ^ 2) (D θ) := hf_sq ▸ hint_sq
  have hf_int : Integrable f (D θ) := by
    refine ((integrable_const (1 : ℝ)).add hf_sq_int).mono' hmeas
      (Filter.Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ f z := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn, Pi.add_apply]
    nlinarith [sq_nonneg (f z - 1)]
  let m : ℝ := ∫ z, f z ∂(D θ)
  have hm_nn : 0 ≤ m := integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hvar : 0 ≤ ∫ z, (f z - m) ^ 2 ∂(D θ) := integral_nonneg fun z ↦ sq_nonneg _
  have hexp : (fun z ↦ (f z - m) ^ 2) = fun z ↦ (f z ^ 2 - 2 * m * f z) + m ^ 2 := by
    ext z; ring
  have hsub_int : Integrable (fun z ↦ f z ^ 2 - 2 * m * f z) (D θ) :=
    hf_sq_int.sub (hf_int.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hf_sq_int (hf_int.const_mul (2 * m)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hvar
  have hm_sq : m ^ 2 ≤ 2 * scoreBiasTerm D ℓ score θ := by
    rw [scoreBiasTerm_apply, ← hf_sq]
    linarith
  have hnorm_le : ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ≤ m := by
    calc
      ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ≤ ∫ z, ‖ℓ θ z • score θ z‖ ∂(D θ) :=
        norm_integral_le_integral_norm _
      _ = m := by simp [m, f, norm_smul]
  have hsq : ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ^ 2 ≤ 2 * scoreBiasTerm D ℓ score θ :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hm_sq
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Biased drift correlation condition** (`\label{eq:biased}`,
`main.tex:458-460, 743-745`): `0 ≤ c₀` and `‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h θ⟫_ℝ` for all `θ`. -/
def IsBiasedDrift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradV h : E → E) (c₀ : ℝ) : Prop :=
  0 ≤ c₀ ∧ ∀ θ : E, ‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h θ⟫_ℝ

theorem isBiasedDrift_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradV h : E → E) (c₀ : ℝ) :
    IsBiasedDrift gradV h c₀ ↔
      0 ≤ c₀ ∧ ∀ θ : E, ‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h θ⟫_ℝ := by rfl

@[simp, grind =]
theorem isBiasedDrift_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gradV h : E → E} {c₀ : ℝ} :
    IsBiasedDrift gradV h c₀ ↔
      0 ≤ c₀ ∧ ∀ θ : E, ‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h θ⟫_ℝ := by rfl

/-- Symmetric inner-product form `‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪h θ, gradV θ⟫_ℝ` matching
`\label{eq:biased}` (`main.tex:459`). -/
theorem IsBiasedDrift.le_inner_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gradV h : E → E} {c₀ : ℝ} (hb : IsBiasedDrift gradV h c₀) (θ : E) :
    ‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪h θ, gradV θ⟫_ℝ := by
  rw [real_inner_comm]
  exact hb.2 θ

/-- Quadratic drift upper bound `‖h θ‖ ^ 2 ≤ 4 * ‖gradV θ‖ ^ 2 + 4 * c₀` implied by
`IsBiasedDrift`. -/
theorem IsBiasedDrift.norm_drift_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {gradV h : E → E} {c₀ : ℝ} (hb : IsBiasedDrift gradV h c₀) (θ : E) :
    ‖h θ‖ ^ 2 ≤ 4 * ‖gradV θ‖ ^ 2 + 4 * c₀ := by
  have h1 : ‖h θ‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h θ⟫_ℝ := hb.2 θ
  have h2 : ⟪gradV θ, h θ⟫_ℝ ≤ ‖gradV θ‖ * ‖h θ‖ := real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖gradV θ‖ - ‖h θ‖ / 2)]

/-- **Gradient-norm bias upper bound** (`\label{eq:a2}`, `main.tex:747-752`):
`‖gradV θ‖ ≤ ‖h θ‖ + Real.sqrt (2 * c₀)` for all `θ : E`. -/
def HasGradBiasUpperBound {E : Type*} [NormedAddCommGroup E]
    (gradV h : E → E) (c₀ : ℝ) : Prop :=
  ∀ θ : E, ‖gradV θ‖ ≤ ‖h θ‖ + Real.sqrt (2 * c₀)

theorem hasGradBiasUpperBound_def {E : Type*} [NormedAddCommGroup E]
    (gradV h : E → E) (c₀ : ℝ) :
    HasGradBiasUpperBound gradV h c₀ ↔ ∀ θ : E, ‖gradV θ‖ ≤ ‖h θ‖ + Real.sqrt (2 * c₀) := by rfl

@[simp, grind =]
theorem hasGradBiasUpperBound_iff {E : Type*} [NormedAddCommGroup E]
    {gradV h : E → E} {c₀ : ℝ} :
    HasGradBiasUpperBound gradV h c₀ ↔ ∀ θ : E, ‖gradV θ‖ ≤ ‖h θ‖ + Real.sqrt (2 * c₀) := by rfl

/-- Squared-norm corollary `‖gradV θ‖ ^ 2 ≤ 2 * ‖h θ‖ ^ 2 + 4 * c₀` from `HasGradBiasUpperBound`
(`main.tex:756`). -/
theorem HasGradBiasUpperBound.norm_grad_sq_le {E : Type*} [NormedAddCommGroup E]
    {gradV h : E → E} {c₀ : ℝ} (hg : HasGradBiasUpperBound gradV h c₀) (hc₀ : 0 ≤ c₀) (θ : E) :
    ‖gradV θ‖ ^ 2 ≤ 2 * ‖h θ‖ ^ 2 + 4 * c₀ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hg θ) 2
  have hsq : Real.sqrt (2 * c₀) ^ 2 = 2 * c₀ := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (‖h θ‖ - Real.sqrt (2 * c₀)), hsq]

/-- **Derivation of the biased drift lower bound** (`\label{eq:biased}`,
`main.tex:726-745`) from the score-function gradient decomposition and
`IsScoreBiasBounded`. -/
theorem isBiasedDrift_of_score_decomp {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Z]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)]
    {ℓ : E → Z → ℝ} {gradL score : E → Z → E} {gradV : E → E} {c₀ : ℝ}
    (hdecomp : ∀ θ : E, gradV θ = meanFieldGrad D gradL θ + ∫ z, ℓ θ z • score θ z ∂(D θ))
    (hbias : IsScoreBiasBounded D ℓ score c₀)
    (hmeas : ∀ θ : E, AEStronglyMeasurable (fun z ↦ |ℓ θ z| * ‖score θ z‖) (D θ))
    (hint_sq : ∀ θ : E, Integrable (fun z ↦ |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2) (D θ)) :
    IsBiasedDrift gradV (meanFieldGrad D gradL) c₀ := by
  refine ⟨hbias.1, fun θ ↦ ?_⟩
  let h := meanFieldGrad D gradL θ
  let b := ∫ z, ℓ θ z • score θ z ∂(D θ)
  have hb_sq : ‖b‖ ^ 2 ≤ 2 * c₀ :=
    (norm_integral_loss_smul_score_le (hmeas θ) (hint_sq θ)).1.trans
      (mul_le_mul_of_nonneg_left (hbias.2 θ) (by positivity))
  have hinner : ⟪gradV θ, h⟫_ℝ = ‖h‖ ^ 2 + ⟪b, h⟫_ℝ := by
    rw [hdecomp θ, inner_add_left, real_inner_self_eq_norm_sq]
  have habs : -((1 / 2) * ‖h‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2) ≤ ⟪b, h⟫_ℝ := by
    have hcs : -‖b‖ * ‖h‖ ≤ ⟪b, h⟫_ℝ := by
      have := neg_abs_le ⟪b, h⟫_ℝ
      linarith [abs_real_inner_le_norm b h]
    nlinarith [sq_nonneg (‖h‖ - ‖b‖)]
  change ‖h‖ ^ 2 / 2 - c₀ ≤ ⟪gradV θ, h⟫_ℝ
  linarith

/-- **Derivation of the gradient norm upper bound** (`\label{eq:a2}`, `main.tex:747-752`)
from the score-function gradient decomposition and `IsScoreBiasBounded`. -/
theorem hasGradBiasUpperBound_of_score_decomp {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Z] {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)]
    {ℓ : E → Z → ℝ} {gradL score : E → Z → E} {gradV : E → E} {c₀ : ℝ}
    (hdecomp : ∀ θ : E, gradV θ = meanFieldGrad D gradL θ + ∫ z, ℓ θ z • score θ z ∂(D θ))
    (hbias : IsScoreBiasBounded D ℓ score c₀)
    (hmeas : ∀ θ : E, AEStronglyMeasurable (fun z ↦ |ℓ θ z| * ‖score θ z‖) (D θ))
    (hint_sq : ∀ θ : E, Integrable (fun z ↦ |ℓ θ z| ^ 2 * ‖score θ z‖ ^ 2) (D θ)) :
    HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀ := fun θ ↦ by
  rw [hdecomp θ]
  have hb_le : ‖∫ z, ℓ θ z • score θ z ∂(D θ)‖ ≤ Real.sqrt (2 * c₀) :=
    (norm_integral_loss_smul_score_le (hmeas θ) (hint_sq θ)).2.trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hbias.2 θ) (by positivity)))
  exact (norm_add_le _ _).trans (add_le_add_right hb_le _)

end ScoreBias

end Papers.arxiv_2110_00800
end
