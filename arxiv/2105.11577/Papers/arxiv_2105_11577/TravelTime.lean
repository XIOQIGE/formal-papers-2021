module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Easton, Rodney Anderson, Martin Lo,
   "An elementary solution to Lambert's problem", arXiv:2105.11577 (v1),
   https://arxiv.org/abs/2105.11577. Original paper copyright (c) 2021 California Institute of
   Technology (Government sponsorship acknowledged), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_11577.Geometry

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.ProjIcc

/-!
# Sections 3–4: Travel Times, Kepler ODE Equivalence, and Lambert Solvability

Formalization of Sections 3 and 4 (plus the outward-spiral travel-time scaling remark from the
Appendix) of Easton, Anderson, and Lo (`arXiv:2105.11577v1`, "An Elementary Solution To
Lambert's Problem") under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Conic and transfer angular momentum `σ = √(μ P)` (with `P = R p`) and travel-time integral
  `T = σ⁻¹ P^2 ∫ (1 + e cos θ)^(-2) dθ`, together with rotation invariance in `ω`.
- Equivalence with the unperturbed planar Kepler ODE via `PaperLib.Dynamics.Kepler`: both the
  forward deduction of the travel-time integral from `Dynamics.IsPerturbedKeplerSol` and the
  converse construction of an actual unperturbed Kepler trajectory realizing any admissible conic
  transfer arc `(R, α) ↦ (γ R, α + Δν)`.
- Continuity of `transferTime` on `[admissibleLowerAngle, admissibleUpperAngle)`, divergence to
  `+∞` as `ν₁ → admissibleUpperAngle⁻`, and the Intermediate-Value Theorem existence theorem for
  Lambert's elliptic transfer problem above the parabolic threshold `parabolicTransferTime`.
- Concrete Mars 2020 admissible elliptic witness and outward-spiral travel-time scaling.

## Main declarations

- `Papers.arxiv_2105_11577.conicAngularMomentum`,
  `Papers.arxiv_2105_11577.transferAngularMomentum`,
  `Papers.arxiv_2105_11577.conicTravelTime`, `Papers.arxiv_2105_11577.transferTime`,
  `Papers.arxiv_2105_11577.transferTime_eq_sqrt_mul_integral`,
  `Papers.arxiv_2105_11577.conicTravelTime_shift_omega`:
  travel-time definitions, `√(P^3 / μ)` prefactor, and periapse rotation invariance.
- `Papers.arxiv_2105_11577.kepler_travelTime_laws`,
  `Papers.arxiv_2105_11577.kepler_travelTime_eq_integral`,
  `Papers.arxiv_2105_11577.kepler_travelTime_eq_transferTime`:
  Kepler ODE conservation laws, polar angular rate, travel-time integral, and boundary bridge.
- `Papers.arxiv_2105_11577.conic_kepler_trajectory_exists`,
  `Papers.arxiv_2105_11577.transfer_kepler_trajectory_exists`,
  `Papers.arxiv_2105_11577.elliptic_kepler_trajectory_exists`:
  converse unperturbed Kepler trajectory realization by inverting time-of-anomaly.
- `Papers.arxiv_2105_11577.parabolicTransferTime`,
  `Papers.arxiv_2105_11577.continuousOn_transferTime`,
  `Papers.arxiv_2105_11577.tendsto_transferTime_atTop`,
  `Papers.arxiv_2105_11577.lambert_elliptic_solution_exists`,
  `Papers.arxiv_2105_11577.lambert_elliptic_trajectory_exists`:
  parabolic threshold, left-limit blowup, and elliptic Lambert solvability.
- `Papers.arxiv_2105_11577.mars2020_witness`,
  `Papers.arxiv_2105_11577.spiral_conicTravelTime_scaling`:
  Mars 2020 admissible elliptic witness and outward-spiral time scaling.

## Source correspondence

From `main.tex` (`arXiv:2105.11577v1`):
- Section 3 (`main.tex:571-612`, Algorithm Steps 1–4, Eq. (17), Figure 6 `main.tex:603-611`):
  `conicAngularMomentum`, `transferAngularMomentum`, `conicTravelTime`, `transferTime`,
  `conicTravelTime_shift_omega`, and Kepler ODE integration `kepler_travelTime_laws` /
  `kepler_travelTime_eq_transferTime`.
- Sections 3–4 (`main.tex:590-593, 616-731`, Figures 7–9 `main.tex:636-731`):
  `parabolicTransferTime`, `continuousOn_transferTime`, `tendsto_transferTime_atTop`,
  `lambert_elliptic_solution_exists`, `lambert_elliptic_trajectory_exists`, and Mars 2020
  trajectory data `mars2020_witness`.
- Appendix (`main.tex:1050-1052`): outward-spiral travel-time scaling
  `spiral_conicTravelTime_scaling`.

## Formalization Notes

See `README.md#formalization-notes`:
- `main.tex:583` (Section 3, Algorithm Step 2) sets $P = R p$ and then prints
  $\sigma = \sqrt{\mu p}$ instead of $\sigma = \sqrt{\mu P} = \sqrt{\mu R p}$, omitting the
  factor $R$ and conflicting with Step 4 (`main.tex:587`) whenever $R \neq 1$.
  `transferAngularMomentum` and all Section 3 results use the repaired $\sigma = \sqrt{\mu R p}$.
-/

public section

namespace Papers.arxiv_2105_11577

open scoped InnerProductSpace Interval Topology

/-! ### Travel-time definitions, prefactor scaling, and rotation invariance -/

section TravelTimeDefs

/-- Specific conic angular momentum `σ = √(μ P)` for gravitational parameter `μ` and semi-latus
rectum `P`. -/
@[nolint defsWithUnderscore] noncomputable def conicAngularMomentum (μ P : ℝ) : ℝ :=
  Real.sqrt (μ * P)

/-- Definitional formula for `conicAngularMomentum`. -/
lemma conicAngularMomentum_def (μ P : ℝ) :
    conicAngularMomentum μ P = Real.sqrt (μ * P) := by rfl

/-- Specific conic angular momentum is nonnegative. -/
lemma conicAngularMomentum_nonneg (μ P : ℝ) : 0 ≤ conicAngularMomentum μ P :=
  Real.sqrt_nonneg _

/-- Specific conic angular momentum is strictly positive when `0 < μ` and `0 < P`. -/
lemma conicAngularMomentum_pos {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P) :
    0 < conicAngularMomentum μ P := by
  rw [conicAngularMomentum_def]
  exact Real.sqrt_pos.mpr (mul_pos hμ hP)

/-- Squared specific conic angular momentum equals `μ * P` when `0 ≤ μ` and `0 ≤ P`. -/
lemma conicAngularMomentum_sq {μ P : ℝ} (hμ : 0 ≤ μ) (hP : 0 ≤ P) :
    conicAngularMomentum μ P ^ 2 = μ * P := by
  rw [conicAngularMomentum_def, Real.sq_sqrt (mul_nonneg hμ hP)]

/-- Transfer angular momentum `σ = √(μ R p)` for radius scale `R` and transfer scale parameter
`p = transferParam γ Δν ν₁`. -/
@[nolint defsWithUnderscore] noncomputable def transferAngularMomentum (μ R γ Δν ν₁ : ℝ) : ℝ :=
  conicAngularMomentum μ (R * transferParam γ Δν ν₁)

/-- Definitional formula for `transferAngularMomentum`. -/
lemma transferAngularMomentum_def (μ R γ Δν ν₁ : ℝ) :
    transferAngularMomentum μ R γ Δν ν₁ =
      conicAngularMomentum μ (R * transferParam γ Δν ν₁) := by rfl

/-- Standard conic travel time `T = σ⁻¹ P^2 ∫ θ in θ₁..θ₂, (1 + e cos θ)^(-2)` between true
anomalies `θ₁` and `θ₂`. -/
@[nolint defsWithUnderscore] noncomputable def conicTravelTime (μ P e θ₁ θ₂ : ℝ) : ℝ :=
  (conicAngularMomentum μ P)⁻¹ * P ^ 2 * ∫ θ in θ₁..θ₂, (1 + e * Real.cos θ) ^ (-2 : ℝ)

/-- Definitional formula for `conicTravelTime`. -/
lemma conicTravelTime_def (μ P e θ₁ θ₂ : ℝ) :
    conicTravelTime μ P e θ₁ θ₂ =
      (conicAngularMomentum μ P)⁻¹ * P ^ 2 *
        ∫ θ in θ₁..θ₂, (1 + e * Real.cos θ) ^ (-2 : ℝ) := by rfl

/-- Prefactor identity `(conicAngularMomentum μ P)⁻¹ * P ^ 2 = √(P ^ 3 / μ)` when `0 < μ` and
`0 < P`. -/
lemma conicAngularMomentum_inv_mul_sq {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P) :
    (conicAngularMomentum μ P)⁻¹ * P ^ 2 = Real.sqrt (P ^ 3 / μ) := by
  have hσ_pos : 0 < conicAngularMomentum μ P := conicAngularMomentum_pos hμ hP
  rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow, inv_pow,
    conicAngularMomentum_sq hμ.le hP.le, Real.sq_sqrt (by positivity)]
  field_simp [hμ.ne', hP.ne']

/-- Square-root prefactor form `conicTravelTime μ P e θ₁ θ₂ = √(P^3 / μ) ∫ (1 + e cos θ)^(-2)`.
-/
theorem conicTravelTime_eq_sqrt_mul_integral {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P)
    (e θ₁ θ₂ : ℝ) :
    conicTravelTime μ P e θ₁ θ₂ =
      Real.sqrt (P ^ 3 / μ) * ∫ θ in θ₁..θ₂, (1 + e * Real.cos θ) ^ (-2 : ℝ) := by
  rw [conicTravelTime_def, conicAngularMomentum_inv_mul_sq hμ hP]

/-- Transfer travel time for gravitational parameter `μ`, initial radius `R`, radius ratio `γ`,
transfer angle `Δν`, and inside angle `ν₁`. -/
@[nolint defsWithUnderscore] noncomputable def transferTime (μ R γ Δν ν₁ : ℝ) : ℝ :=
  conicTravelTime μ (R * transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) ν₁ (ν₁ + Δν)

/-- Definitional formula for `transferTime`. -/
lemma transferTime_def (μ R γ Δν ν₁ : ℝ) :
    transferTime μ R γ Δν ν₁ =
      conicTravelTime μ (R * transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) ν₁ (ν₁ + Δν) := by
  rfl

/-- Square-root prefactor formula for `transferTime` when `0 < μ`, `0 < R`, and
`0 < transferParam γ Δν ν₁`. -/
theorem transferTime_eq_sqrt_mul_integral {μ R γ Δν ν₁ : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hp : 0 < transferParam γ Δν ν₁) :
    transferTime μ R γ Δν ν₁ =
      Real.sqrt ((R * transferParam γ Δν ν₁) ^ 3 / μ) *
        ∫ θ in ν₁..(ν₁ + Δν), (1 + transferEcc γ Δν ν₁ * Real.cos θ) ^ (-2 : ℝ) := by
  rw [transferTime_def, conicTravelTime_eq_sqrt_mul_integral hμ (mul_pos hR hp)]

/-- Rotation invariance of conic travel time: shifting the argument of periapse `ω` reduces the
integral on `[α, α + Δν]` to the standard conic travel time from `α - ω` to `α - ω + Δν`. -/
theorem conicTravelTime_shift_omega (μ P e α ω Δν : ℝ) :
    (conicAngularMomentum μ P)⁻¹ * P ^ 2 *
        ∫ θ in α..(α + Δν), (1 + e * Real.cos (θ - ω)) ^ (-2 : ℝ) =
      conicTravelTime μ P e (α - ω) (α - ω + Δν) := by
  rw [conicTravelTime_def,
    intervalIntegral.integral_comp_sub_right (f := fun θ ↦ (1 + e * Real.cos θ) ^ (-2 : ℝ)) ω,
    show α + Δν - ω = α - ω + Δν by ring]

/-- Translation of `conicTravelTime` to a `0..Δν` integral for fixed-endpoint analysis. -/
private lemma conicTravelTime_eq_mul_integral_zero (μ P e ν₁ Δν : ℝ) :
    conicTravelTime μ P e ν₁ (ν₁ + Δν) =
      (conicAngularMomentum μ P)⁻¹ * P ^ 2 *
        ∫ u in (0 : ℝ)..Δν, (1 + e * Real.cos (ν₁ + u)) ^ (-2 : ℝ) := by
  rw [conicTravelTime_def]
  congr 1
  have h := intervalIntegral.integral_comp_add_right
    (f := fun θ ↦ (1 + e * Real.cos θ) ^ (-2 : ℝ)) ν₁ (a := (0 : ℝ)) (b := Δν)
  simpa only [zero_add, add_comm ν₁] using h.symm

end TravelTimeDefs

/-! ### Kepler ODE conservation laws and travel-time equivalence -/

section KeplerToTravelTime

private lemma eccentricityCos_eq_mul_cos_of_vec {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    {e ω θ : ℝ} (he : e = Dynamics.eccentricity μ r v)
    (hω : Dynamics.eccentricityVec μ r v = e • !₂[Real.cos ω, Real.sin ω])
    (hθ : ‖r‖⁻¹ • r = !₂[Real.cos θ, Real.sin θ]) :
    Dynamics.eccentricityCos μ r v = e * Real.cos (θ - ω) := by
  by_cases he0 : e = 0
  · rw [he0, zero_mul, Dynamics.eccentricityCos_def, hω, he0, zero_smul, inner_zero_left,
      zero_div]
  · have he_vec_ne : Dynamics.eccentricityVec μ r v ≠ 0 :=
      (Dynamics.eccentricity_eq_zero_iff μ r v).not.mp (by rwa [← he])
    have hω_unit : ‖Dynamics.eccentricityVec μ r v‖⁻¹ • Dynamics.eccentricityVec μ r v =
        !₂[Real.cos ω, Real.sin ω] := by
      rw [← Dynamics.eccentricity_def, ← he, hω, smul_smul, inv_mul_cancel₀ he0, one_smul]
    simpa [← he] using Dynamics.eccentricityCos_eq_mul_cos_of_trueAnomaly he_vec_ne hω_unit hθ

/-- Specific angular momentum `σ > 0` matches `conicAngularMomentum μ (orbitalParameter μ r v)`
when `0 < μ`. -/
theorem specificAngMom_eq_conicAngularMomentum {μ : ℝ} (hμ : 0 < μ)
    {r v : EuclideanSpace ℝ (Fin 2)} (hσ : 0 < Dynamics.specificAngMom r v) :
    Dynamics.specificAngMom r v =
      conicAngularMomentum μ (Dynamics.orbitalParameter μ r v) := by
  rw [conicAngularMomentum_def, Dynamics.orbitalParameter_def,
    mul_div_cancel₀ _ hμ.ne', Real.sqrt_sq hσ.le]

/-- Along an unperturbed Kepler trajectory on `[t₁, t₂]` with `0 < μ`, `0 < σ`, and polar-angle
lift `θ`, the radial distance equals `conicRadius P e ω (θ t)` with positive conic denominator
throughout `[t₁, t₂]`. -/
theorem kepler_norm_eq_conicRadius {μ : ℝ} (hμ : 0 < μ)
    {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc t₁ t₂))
    (hσ : 0 < Dynamics.specificAngMom (q t₁) (v t₁))
    {θ : ℝ → ℝ} {e ω : ℝ}
    (hdir : ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖⁻¹ • q t = !₂[Real.cos (θ t), Real.sin (θ t)])
    (he : e = Dynamics.eccentricity μ (q t₁) (v t₁))
    (hω : Dynamics.eccentricityVec μ (q t₁) (v t₁) = e • !₂[Real.cos ω, Real.sin ω]) :
    let P := Dynamics.orbitalParameter μ (q t₁) (v t₁)
    ∀ t ∈ Set.Icc t₁ t₂,
      0 < 1 + e * Real.cos (θ t - ω) ∧ ‖q t‖ = conicRadius P e ω (θ t) := by
  intro P t ht
  have ht₁ : t₁ ∈ Set.Icc t₁ t₂ := Set.left_mem_Icc.mpr ht₁₂
  obtain ⟨hσ_t, hevec_t, he_t, hP_t, -⟩ :=
    Dynamics.unperturbed_conservation hμ.ne' Set.ordConnected_Icc hsol ht ht₁
  have hec : Dynamics.eccentricityCos μ (q t) (v t) = e * Real.cos (θ t - ω) :=
    eccentricityCos_eq_mul_cos_of_vec (he.trans he_t.symm) (hevec_t.trans hω) (hdir t ht)
  have hden_pos : 0 < 1 + e * Real.cos (θ t - ω) := by
    rw [← hec]
    exact Dynamics.one_add_eccentricityCos_pos hμ (hsol.ne_zero ht) (by rw [hσ_t]; exact hσ.ne')
  have hmul := Dynamics.norm_mul_one_add_eccentricityCos (v := v t) hμ.ne' (hsol.ne_zero ht)
  rw [hec, hP_t] at hmul
  exact ⟨hden_pos, by
    dsimp only [P]
    rw [conicRadius_def, ← hmul, mul_div_cancel_right₀ _ hden_pos.ne']⟩

/-- Along an unperturbed Kepler trajectory on `[t₁, t₂]` with `t₁ < t₂`, `0 < σ`, and continuous
polar-angle derivative `θ'`, Kepler's equal-area law `‖q t‖^2 * θ' t = σ` holds on all of
`[t₁, t₂]`. -/
theorem kepler_angularRate_on_Icc {μ : ℝ} {q v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc t₁ t₂))
    {θ θ' : ℝ → ℝ}
    (hθ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt θ (θ' t) t)
    (hθ'_cont : ContinuousOn θ' (Set.Icc t₁ t₂))
    (hdir : ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖⁻¹ • q t = !₂[Real.cos (θ t), Real.sin (θ t)]) :
    ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖ ^ 2 * θ' t = Dynamics.specificAngMom (q t) (v t) := by
  have h_open : Set.EqOn (fun t ↦ ‖q t‖ ^ 2 * θ' t)
      (fun t ↦ Dynamics.specificAngMom (q t) (v t)) (Set.Ioo t₁ t₂) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc t₁ t₂ := Set.Ioo_subset_Icc_self ht
    have hdir_nhds : ∀ᶠ s in 𝓝 t, ‖q s‖⁻¹ • q s = !₂[Real.cos (θ s), Real.sin (θ s)] :=
      Filter.Eventually.mono (Icc_mem_nhds ht.1 ht.2) hdir
    obtain ⟨hθ', -⟩ :=
      Dynamics.hasDerivAt_polar_angle (hsol.hasDerivAt_pos ht_icc) (hsol.ne_zero ht_icc)
        (hθ t ht_icc) hdir_nhds
    have hqn : ‖q t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hsol.ne_zero ht_icc))
    dsimp only
    rw [hθ', ← Dynamics.specificAngMom_def, mul_div_cancel₀ _ hqn]
  have hq_cont : ContinuousOn q (Set.Icc t₁ t₂) := fun t ht ↦
    (hsol.hasDerivAt_pos ht).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc t₁ t₂) := fun t ht ↦
    (hsol.hasDerivAt_vel ht).continuousAt.continuousWithinAt
  have hLHS_cont : ContinuousOn (fun t ↦ ‖q t‖ ^ 2 * θ' t) (Set.Icc t₁ t₂) :=
    ((hq_cont.norm.pow 2).mul hθ'_cont)
  have hRHS_cont :
      ContinuousOn (fun t ↦ Dynamics.specificAngMom (q t) (v t)) (Set.Icc t₁ t₂) := by
    have hfun : (fun t ↦ Dynamics.specificAngMom (q t) (v t)) =
        fun t ↦ q t 0 * v t 1 - q t 1 * v t 0 :=
      funext fun t ↦ Dynamics.specificAngMom_apply (q t) (v t)
    rw [hfun]
    have hcoord : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)}
        (hf : ContinuousOn f (Set.Icc t₁ t₂)) (i : Fin 2),
        ContinuousOn (fun t ↦ f t i) (Set.Icc t₁ t₂) := fun hf i ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous.comp_continuousOn hf
    exact ((hcoord hq_cont 0).mul (hcoord hv_cont 1)).sub
      ((hcoord hq_cont 1).mul (hcoord hv_cont 0))
  intro t ht
  have hne : (𝓝[Set.Ioo t₁ t₂] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht₁₂.ne]; exact ht)
  have hL := (hLHS_cont t ht).tendsto.mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
  have hR := (hRHS_cont t ht).tendsto.mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
  have hev : (fun s ↦ ‖q s‖ ^ 2 * θ' s) =ᶠ[𝓝[Set.Ioo t₁ t₂] t]
      fun s ↦ Dynamics.specificAngMom (q s) (v s) :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ hs ↦ h_open hs)
  exact tendsto_nhds_unique (hL.congr' hev) hR

/-- Travel-time integral formula derived from the unperturbed Kepler ODE on `[t₁, t₂]`. -/
theorem kepler_travelTime_eq_integral {μ : ℝ} (hμ : 0 < μ)
    {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc t₁ t₂))
    (hσ : 0 < Dynamics.specificAngMom (q t₁) (v t₁))
    {θ θ' : ℝ → ℝ} {e ω : ℝ}
    (hθ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt θ (θ' t) t)
    (hθ'_cont : ContinuousOn θ' (Set.Icc t₁ t₂))
    (hdir : ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖⁻¹ • q t = !₂[Real.cos (θ t), Real.sin (θ t)])
    (he : e = Dynamics.eccentricity μ (q t₁) (v t₁))
    (hω : Dynamics.eccentricityVec μ (q t₁) (v t₁) = e • !₂[Real.cos ω, Real.sin ω]) :
    let σ := Dynamics.specificAngMom (q t₁) (v t₁)
    let P := Dynamics.orbitalParameter μ (q t₁) (v t₁)
    t₂ - t₁ = σ⁻¹ * P ^ 2 * ∫ u in (θ t₁)..(θ t₂), (1 + e * Real.cos (u - ω)) ^ (-2 : ℝ) := by
  intro σ P
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp
  have hrad := kepler_norm_eq_conicRadius hμ ht₁₂ hsol hσ hdir he hω
  have hrate := kepler_angularRate_on_Icc hlt hsol hθ hθ'_cont hdir
  have hsub_one : ∀ t ∈ Set.Icc t₁ t₂,
      σ⁻¹ * P ^ 2 * ((1 + e * Real.cos (θ t - ω)) ^ (-2 : ℝ) * θ' t) = 1 := by
    intro t ht
    have ht₁ : t₁ ∈ Set.Icc t₁ t₂ := Set.left_mem_Icc.mpr ht₁₂
    obtain ⟨hσ_t, -⟩ :=
      Dynamics.unperturbed_conservation hμ.ne' Set.ordConnected_Icc hsol ht ht₁
    obtain ⟨hden_pos, hnorm_q⟩ := hrad t ht
    have hr_rate := hrate t ht
    rw [hσ_t] at hr_rate
    rw [hnorm_q, conicRadius_def] at hr_rate
    have hpow : (1 + e * Real.cos (θ t - ω)) ^ (-2 : ℝ) =
        ((1 + e * Real.cos (θ t - ω)) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden_pos.le,
        Real.rpow_natCast]
    rw [hpow]
    calc σ⁻¹ * P ^ 2 * (((1 + e * Real.cos (θ t - ω)) ^ 2)⁻¹ * θ' t)
        = σ⁻¹ * ((P / (1 + e * Real.cos (θ t - ω))) ^ 2 * θ' t) := by
          field_simp [hden_pos.ne']
      _ = σ⁻¹ * σ := by rw [hr_rate]
      _ = 1 := inv_mul_cancel₀ hσ.ne'
  have hg_cont : ContinuousOn (fun u ↦ (1 + e * Real.cos (u - ω)) ^ (-2 : ℝ))
      (θ '' [[t₁, t₂]]) := by
    intro u hu
    rcases hu with ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le ht₁₂] at ht
    have hden_ne : 1 + e * Real.cos (θ t - ω) ≠ 0 := (hrad t ht).1.ne'
    exact ((continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)))).continuousAt.rpow_const
        (Or.inl hden_ne)).continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := t₁) (b := t₂)
    (fun t ht ↦ hθ t (by rwa [Set.uIcc_of_le ht₁₂] at ht))
    (by rwa [Set.uIcc_of_le ht₁₂]) hg_cont
  have hP_pos : 0 < P := by
    dsimp only [P]
    rw [Dynamics.orbitalParameter_def]
    exact div_pos (sq_pos_of_ne_zero hσ.ne') hμ
  have hinv : σ⁻¹ * P ^ 2 * (σ * (P ^ 2)⁻¹) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hσ.ne',
      mul_inv_cancel₀ (pow_ne_zero 2 hP_pos.ne'), mul_one]
  have hconst : ∫ t in t₁..t₂,
      ((1 + e * Real.cos (θ t - ω)) ^ (-2 : ℝ) * θ' t) =
      ∫ _ in t₁..t₂, σ * (P ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₁₂] at ht
    calc (1 + e * Real.cos (θ t - ω)) ^ (-2 : ℝ) * θ' t
        = (σ * (P ^ 2)⁻¹) *
            (σ⁻¹ * P ^ 2 * ((1 + e * Real.cos (θ t - ω)) ^ (-2 : ℝ) * θ' t)) := by
          rw [← mul_assoc, mul_comm (σ * (P ^ 2)⁻¹), hinv, one_mul]
      _ = σ * (P ^ 2)⁻¹ := by rw [hsub_one t ht, mul_one]
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp, hconst, intervalIntegral.integral_const, smul_eq_mul,
    mul_left_comm (σ⁻¹ * P ^ 2), hinv, mul_one]

/-- Combined Kepler ODE travel-time laws on `[t₁, t₂]` with `t₁ < t₂`: identifies
`σ = conicAngularMomentum μ P`, the conic radius formula, Kepler's equal-area rate
`‖q t‖^2 * θ' t = σ`, and the travel-time integral. -/
theorem kepler_travelTime_laws {μ : ℝ} (hμ : 0 < μ)
    {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc t₁ t₂))
    (hσ : 0 < Dynamics.specificAngMom (q t₁) (v t₁))
    {θ θ' : ℝ → ℝ} {e ω : ℝ}
    (hθ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt θ (θ' t) t)
    (hθ'_cont : ContinuousOn θ' (Set.Icc t₁ t₂))
    (hdir : ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖⁻¹ • q t = !₂[Real.cos (θ t), Real.sin (θ t)])
    (he : e = Dynamics.eccentricity μ (q t₁) (v t₁))
    (hω : Dynamics.eccentricityVec μ (q t₁) (v t₁) = e • !₂[Real.cos ω, Real.sin ω]) :
    let σ := Dynamics.specificAngMom (q t₁) (v t₁)
    let P := Dynamics.orbitalParameter μ (q t₁) (v t₁)
    σ = conicAngularMomentum μ P ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖q t‖ = conicRadius P e ω (θ t)) ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖q t‖ ^ 2 * θ' t = σ) ∧
      t₂ - t₁ = σ⁻¹ * P ^ 2 * ∫ u in (θ t₁)..(θ t₂), (1 + e * Real.cos (u - ω)) ^ (-2 : ℝ) := by
  intro σ P
  refine ⟨specificAngMom_eq_conicAngularMomentum hμ hσ,
    fun t ht ↦ (kepler_norm_eq_conicRadius hμ ht₁₂.le hsol hσ hdir he hω t ht).2,
    fun t ht ↦ ?_,
    kepler_travelTime_eq_integral hμ ht₁₂.le hsol hσ hθ hθ'_cont hdir he hω⟩
  have h1 := kepler_angularRate_on_Icc ht₁₂ hsol hθ hθ'_cont hdir t ht
  obtain ⟨hσ_t, -⟩ := Dynamics.unperturbed_conservation hμ.ne'
    Set.ordConnected_Icc hsol ht (Set.left_mem_Icc.mpr ht₁₂.le)
  rwa [hσ_t] at h1

/-- Endpoint boundary bridge from an unperturbed Kepler trajectory connecting `(R, α)` and
`(γ * R, α + Δν)` to `transferParam`, `transferEcc`, and `transferTime`. -/
theorem kepler_travelTime_eq_transferTime {μ R γ Δν ν₁ α ω e : ℝ}
    (hμ : 0 < μ) (hR : 0 < R)
    {q v : ℝ → EuclideanSpace ℝ (Fin 2)} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hsol : Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc t₁ t₂))
    (hσ : 0 < Dynamics.specificAngMom (q t₁) (v t₁))
    {θ θ' : ℝ → ℝ}
    (hθ : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt θ (θ' t) t)
    (hθ'_cont : ContinuousOn θ' (Set.Icc t₁ t₂))
    (hdir : ∀ t ∈ Set.Icc t₁ t₂, ‖q t‖⁻¹ • q t = !₂[Real.cos (θ t), Real.sin (θ t)])
    (he : e = Dynamics.eccentricity μ (q t₁) (v t₁))
    (hω : Dynamics.eccentricityVec μ (q t₁) (v t₁) = e • !₂[Real.cos ω, Real.sin ω])
    (hq₁ : ‖q t₁‖ = R) (hq₂ : ‖q t₂‖ = γ * R)
    (hθ₁ : θ t₁ = α) (hθ₂ : θ t₂ = α + Δν) (hν₁ : ν₁ = α - ω)
    (hden : 0 < admissibleDenom γ Δν ν₁) :
    let P := Dynamics.orbitalParameter μ (q t₁) (v t₁)
    P = R * transferParam γ Δν ν₁ ∧
      e = transferEcc γ Δν ν₁ ∧
      t₂ - t₁ = transferTime μ R γ Δν ν₁ := by
  intro P
  have hrad := kepler_norm_eq_conicRadius hμ ht₁₂ hsol hσ hdir he hω
  obtain ⟨hd₁, hr₁⟩ := hrad t₁ (Set.left_mem_Icc.mpr ht₁₂)
  obtain ⟨hd₂, hr₂⟩ := hrad t₂ (Set.right_mem_Icc.mpr ht₁₂)
  rw [hθ₁, ← hν₁] at hd₁
  rw [hq₁, hθ₁, conicRadius_def, ← hν₁] at hr₁
  rw [hθ₂, show α + Δν - ω = ν₁ + Δν by linarith] at hd₂
  rw [hq₂, hθ₂, conicRadius_def, show α + Δν - ω = ν₁ + Δν by linarith] at hr₂
  have hP₁ : P = R * (1 + e * Real.cos ν₁) := by
    rw [hr₁, div_mul_cancel₀ _ hd₁.ne']
  have hP₂ : P = γ * R * (1 + e * Real.cos (ν₁ + Δν)) := by
    rw [hr₂, div_mul_cancel₀ _ hd₂.ne']
  have he_eq : e = transferEcc γ Δν ν₁ := by
    have hmul : R * (1 + e * Real.cos ν₁) = γ * R * (1 + e * Real.cos (ν₁ + Δν)) :=
      hP₁.symm.trans hP₂
    have h1 : 1 + e * Real.cos ν₁ = γ * (1 + e * Real.cos (ν₁ + Δν)) := by
      nlinarith
    have hden_eq : e * admissibleDenom γ Δν ν₁ = γ - 1 := by
      rw [admissibleDenom_def]
      linarith
    rw [transferEcc_def, ← hden_eq, mul_div_cancel_right₀ _ hden.ne']
  have hP_eq : P = R * transferParam γ Δν ν₁ := by
    rw [hP₁, he_eq, transferParam_def]
    ring
  have hσ_eq : Dynamics.specificAngMom (q t₁) (v t₁) = conicAngularMomentum μ P :=
    specificAngMom_eq_conicAngularMomentum hμ hσ
  have htime := kepler_travelTime_eq_integral hμ ht₁₂ hsol hσ hθ hθ'_cont hdir he hω
  dsimp only at htime
  rw [hθ₁, hθ₂, hσ_eq, conicTravelTime_shift_omega, ← hν₁, hP_eq, he_eq,
    ← transferTime_def] at htime
  exact ⟨hP_eq, he_eq, htime⟩

end KeplerToTravelTime

/-! ### Converse Kepler trajectory realization by inverting time-of-anomaly -/

section ConverseKepler

private lemma exists_interval_pos_conicDenom {e ν₁ ν₂ : ℝ} (hν : ν₁ < ν₂)
    (hpos : ∀ θ ∈ Set.Icc ν₁ ν₂, 0 < 1 + e * Real.cos θ) :
    ∃ a₀ b₀ : ℝ, a₀ < ν₁ ∧ ν₂ < b₀ ∧ ∀ ν ∈ Set.Icc a₀ b₀, 0 < 1 + e * Real.cos ν := by
  have hopen : IsOpen {ν : ℝ | 0 < 1 + e * Real.cos ν} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul Real.continuous_cos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.isOpen_iff.mp hopen ν₁ (hpos ν₁ (Set.left_mem_Icc.mpr hν.le))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.isOpen_iff.mp hopen ν₂ (hpos ν₂ (Set.right_mem_Icc.mpr hν.le))
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨ν₁ - δ, ν₂ + δ, by linarith, by linarith, fun ν hν_mem ↦ ?_⟩
  rcases le_or_gt ν ν₁ with h1 | h1
  · refine hδ₁ (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1)]
    have hδ_lt : δ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
    linarith [hν_mem.1]
  · rcases le_or_gt ν ν₂ with h2 | h2
    · exact hpos ν ⟨h1.le, h2⟩
    · refine hδ₂ (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
      have hδ_lt : δ < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
      linarith [hν_mem.2]

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma norm_unitCosSin (α : ℝ) :
    ‖(!₂[Real.cos α, Real.sin α] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private lemma rot90_unitCosSin (α : ℝ) :
    Dynamics.rot90 !₂[Real.cos α, Real.sin α] = !₂[-Real.sin α, Real.cos α] := by
  ext i; fin_cases i <;> simp [Dynamics.rot90_apply_zero, Dynamics.rot90_apply_one]

private lemma hasDerivAt_unitCosSin {fφ : ℝ → ℝ} {fφ' t : ℝ} (hfφ : HasDerivAt fφ fφ' t) :
    HasDerivAt (fun s ↦ (!₂[Real.cos (fφ s), Real.sin (fφ s)] : EuclideanSpace ℝ (Fin 2)))
      (fφ' • !₂[-Real.sin (fφ t), Real.cos (fφ t)]) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have heq : (fun s ↦ (!₂[Real.cos (fφ s), Real.sin (fφ s)] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ Real.cos (fφ s) • e₀ + Real.sin (fφ s) • e₁ := by
    funext s; ext i; fin_cases i <;> simp [e₀, e₁]
  rw [heq]
  have hc := (Real.hasDerivAt_cos (fφ t)).comp t hfφ
  have hs := (Real.hasDerivAt_sin (fφ t)).comp t hfφ
  refine ((hc.smul_const e₀).add (hs.smul_const e₁)).congr_deriv ?_
  ext i; fin_cases i <;> simp [e₀, e₁] <;> ring

private lemma hasDerivAt_negSinCos {fφ : ℝ → ℝ} {fφ' t : ℝ} (hfφ : HasDerivAt fφ fφ' t) :
    HasDerivAt (fun s ↦ (!₂[-Real.sin (fφ s), Real.cos (fφ s)] : EuclideanSpace ℝ (Fin 2)))
      ((-fφ') • !₂[Real.cos (fφ t), Real.sin (fφ t)]) t := by
  have hrot := Dynamics.hasDerivAt_rot90 (hasDerivAt_unitCosSin hfφ)
  have hfun : (fun s ↦ Dynamics.rot90 !₂[Real.cos (fφ s), Real.sin (fφ s)]) =
      fun s ↦ !₂[-Real.sin (fφ s), Real.cos (fφ s)] := funext fun s ↦ rot90_unitCosSin (fφ s)
  rw [hfun] at hrot
  refine hrot.congr_deriv ?_
  rw [map_smul, ← rot90_unitCosSin, Dynamics.rot90_rot90, smul_neg, neg_smul]

private lemma conicPoint_eq_inv_smul (P e ω α : ℝ) :
    conicPoint P e ω α =
      ((1 + e * Real.cos (α - ω)) / P)⁻¹ • !₂[Real.cos α, Real.sin α] := by
  have hrad : conicRadius P e ω α = ((1 + e * Real.cos (α - ω)) / P)⁻¹ := by
    rw [conicRadius_def, inv_div]
  ext i
  rw [PiLp.smul_apply, smul_eq_mul]
  match i with
  | 0 => simp [conicPoint_def, hrad]
  | 1 => simp [conicPoint_def, hrad]

private noncomputable def conicTrajVel (μ P e ω ν : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-conicAngularMomentum μ P * (-(e * Real.sin ν) / P)) •
      !₂[Real.cos (ω + ν), Real.sin (ω + ν)] +
    (conicAngularMomentum μ P * ((1 + e * Real.cos ν) / P)) •
      !₂[-Real.sin (ω + ν), Real.cos (ω + ν)]

private lemma exists_anomaly_reparam {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P)
    (e ν₁ ν₂ : ℝ) (hν : ν₁ < ν₂)
    (hpos : ∀ θ ∈ Set.Icc ν₁ ν₂, 0 < 1 + e * Real.cos θ) :
    let T := conicTravelTime μ P e ν₁ ν₂
    0 < T ∧ ∃ φ : ℝ → ℝ,
      φ 0 = ν₁ ∧ φ T = ν₂ ∧
      (∀ t ∈ Set.Icc 0 T, φ t ∈ Set.Icc ν₁ ν₂) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivAt φ (conicAngularMomentum μ P * ((1 + e * Real.cos (φ t)) / P) ^ 2) t := by
  intro T
  obtain ⟨a₀, b₀, ha₀, hb₀, hpos_ab⟩ := exists_interval_pos_conicDenom hν hpos
  have hab : a₀ ≤ b₀ := by linarith
  let C : ℝ := (conicAngularMomentum μ P)⁻¹ * P ^ 2
  have hσ_pos : 0 < conicAngularMomentum μ P := conicAngularMomentum_pos hμ hP
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr hσ_pos) (sq_pos_of_ne_zero hP.ne')
  let f : ℝ → ℝ := fun ν ↦ (1 + e * Real.cos ν) ^ (-2 : ℝ)
  let f_ext : ℝ → ℝ := fun ν ↦ f (Set.projIcc a₀ b₀ hab ν : ℝ)
  have hf_ext_cont : Continuous f_ext := by
    have hden_cont : Continuous (fun ν ↦ 1 + e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ)) :=
      continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_projIcc)))
    refine hden_cont.rpow_const fun ν ↦ Or.inl ?_
    exact (hpos_ab _ (Set.projIcc a₀ b₀ hab ν).2).ne'
  let m₀ : ℝ := ((1 + |e|) ^ 2)⁻¹
  have hm₀_pos : 0 < m₀ := inv_pos.mpr (sq_pos_of_pos (by positivity))
  have hf_ext_lower : ∀ ν : ℝ, m₀ ≤ f_ext ν := by
    intro ν
    have hd_pos : 0 < 1 + e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ) :=
      hpos_ab _ (Set.projIcc a₀ b₀ hab ν).2
    have hd_le : 1 + e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ) ≤ 1 + |e| := by
      have h1 : e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ) ≤
          |e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ)| := le_abs_self _
      have h2 : |e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ)| ≤ |e| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_cos_le_one _)
      linarith
    have hsq_le : (1 + e * Real.cos (Set.projIcc a₀ b₀ hab ν : ℝ)) ^ 2 ≤ (1 + |e|) ^ 2 :=
      pow_le_pow_left₀ hd_pos.le hd_le 2
    dsimp only [f_ext, f]
    rw [rpow_neg_two_eq_inv_sq hd_pos]
    exact inv_anti₀ (sq_pos_of_pos hd_pos) hsq_le
  let τ_ext : ℝ → ℝ := fun ν ↦ C * ∫ u in ν₁..ν, f_ext u
  have hτ_deriv : ∀ ν : ℝ, HasDerivAt τ_ext (C * f_ext ν) ν := fun ν ↦
    (hf_ext_cont.integral_hasStrictDerivAt ν₁ ν).hasDerivAt.const_mul C
  have hτ_mono : StrictMono τ_ext := by
    refine strictMono_of_deriv_pos fun ν ↦ ?_
    rw [(hτ_deriv ν).deriv]
    exact mul_pos hC_pos (lt_of_lt_of_le hm₀_pos (hf_ext_lower ν))
  have hτ_cont : Continuous τ_ext :=
    continuous_iff_continuousAt.mpr fun ν ↦ (hτ_deriv ν).continuousAt
  have hτ_top : Filter.Tendsto τ_ext Filter.atTop Filter.atTop := by
    have h_ev : ∀ᶠ ν in Filter.atTop, C * m₀ * (ν - ν₁) ≤ τ_ext ν :=
      (Filter.eventually_ge_atTop ν₁).mono fun ν hν_ge ↦ by
        dsimp only [τ_ext]
        have hint : C * m₀ * (ν - ν₁) = C * ∫ _ in ν₁..ν, m₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hint]
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        exact intervalIntegral.integral_mono_on hν_ge intervalIntegrable_const
          (hf_ext_cont.intervalIntegrable _ _) fun u _ ↦ hf_ext_lower u
    exact Filter.tendsto_atTop_mono' Filter.atTop h_ev
      ((Filter.tendsto_atTop_add_const_right _ (-ν₁) Filter.tendsto_id).const_mul_atTop
        (mul_pos hC_pos hm₀_pos))
  have hτ_bot : Filter.Tendsto τ_ext Filter.atBot Filter.atBot := by
    have h_ev : ∀ᶠ ν in Filter.atBot, τ_ext ν ≤ C * m₀ * (ν - ν₁) :=
      (Filter.eventually_le_atBot ν₁).mono fun ν hν_le ↦ by
        dsimp only [τ_ext]
        have hflip : ∫ u in ν₁..ν, f_ext u = -∫ u in ν..ν₁, f_ext u :=
          intervalIntegral.integral_symm ν ν₁
        have hge : m₀ * (ν₁ - ν) ≤ ∫ u in ν..ν₁, f_ext u := by
          have hint : m₀ * (ν₁ - ν) = ∫ _ in ν..ν₁, m₀ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hint]
          exact intervalIntegral.integral_mono_on hν_le intervalIntegrable_const
            (hf_ext_cont.intervalIntegrable _ _) fun u _ ↦ hf_ext_lower u
        rw [hflip]
        nlinarith [hC_pos]
    exact Filter.tendsto_atBot_mono' Filter.atBot h_ev
      ((Filter.tendsto_atBot_add_const_right _ (-ν₁) Filter.tendsto_id).const_mul_atBot
        (mul_pos hC_pos hm₀_pos))
  have hτ_surj : Function.Surjective τ_ext := hτ_cont.surjective hτ_top hτ_bot
  let eIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ_ext hτ_mono hτ_surj
  let φ : ℝ → ℝ := eIso.toHomeomorph.symm
  have hφ_cont : Continuous φ := eIso.toHomeomorph.symm.continuous
  have hφ_right : ∀ t : ℝ, τ_ext (φ t) = t := fun t ↦
    StrictMono.orderIsoOfSurjective_self_symm_apply τ_ext hτ_mono hτ_surj t
  have hφ_left : ∀ ν : ℝ, φ (τ_ext ν) = ν := fun ν ↦
    StrictMono.orderIsoOfSurjective_symm_apply_self τ_ext hτ_mono hτ_surj ν
  have hτ_eq_on : ∀ ν ∈ Set.Icc a₀ b₀, τ_ext ν = conicTravelTime μ P e ν₁ ν := by
    intro ν hν_mem
    dsimp only [τ_ext, C]
    rw [conicTravelTime_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Icc a₀ b₀ :=
      Set.uIcc_subset_Icc ⟨ha₀.le, (hν.trans hb₀).le⟩ hν_mem hu
    dsimp only [f_ext, f]
    rw [Set.projIcc_of_mem hab hu_mem]
  have hτ₁ : τ_ext ν₁ = 0 := by simp [τ_ext]
  have hτ₂ : τ_ext ν₂ = T := hτ_eq_on ν₂ ⟨by linarith, by linarith⟩
  have hT_pos : 0 < T := by rw [← hτ₁, ← hτ₂]; exact hτ_mono hν
  have hφ_0 : φ 0 = ν₁ := by rw [← hτ₁, hφ_left]
  have hφ_T : φ T = ν₂ := by rw [← hτ₂, hφ_left]
  have hφ_mem : ∀ t ∈ Set.Icc 0 T, φ t ∈ Set.Icc ν₁ ν₂ := fun t ht ↦
    ⟨hφ_0 ▸ eIso.symm.monotone ht.1, hφ_T ▸ eIso.symm.monotone ht.2⟩
  refine ⟨hT_pos, φ, hφ_0, hφ_T, hφ_mem, fun t ht ↦ ?_⟩
  have hf_pos : 0 < f_ext (φ t) := lt_of_lt_of_le hm₀_pos (hf_ext_lower (φ t))
  have hderiv_raw : HasDerivAt φ (C * f_ext (φ t))⁻¹ t :=
    HasDerivAt.of_local_left_inverse hφ_cont.continuousAt (hτ_deriv (φ t))
      (mul_pos hC_pos hf_pos).ne' (Filter.Eventually.of_forall hφ_right)
  refine hderiv_raw.congr_deriv ?_
  have hmem_ab : φ t ∈ Set.Icc a₀ b₀ :=
    ⟨by linarith [(hφ_mem t ht).1], by linarith [(hφ_mem t ht).2]⟩
  have hd_pos : 0 < 1 + e * Real.cos (φ t) := hpos _ (hφ_mem t ht)
  have hf_eq : f_ext (φ t) = ((1 + e * Real.cos (φ t)) ^ 2)⁻¹ := by
    dsimp only [f_ext, f]
    rw [Set.projIcc_of_mem hab hmem_ab, rpow_neg_two_eq_inv_sq hd_pos]
  rw [hf_eq]
  dsimp only [C]
  field_simp [hσ_pos.ne', hP.ne', hd_pos.ne']

private lemma conic_trajectory_sol {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P)
    (e ω ν₁ ν₂ T : ℝ) (hpos : ∀ θ ∈ Set.Icc ν₁ ν₂, 0 < 1 + e * Real.cos θ)
    {φ : ℝ → ℝ} (hφ_mem : ∀ t ∈ Set.Icc 0 T, φ t ∈ Set.Icc ν₁ ν₂)
    (hφ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt φ (conicAngularMomentum μ P * ((1 + e * Real.cos (φ t)) / P) ^ 2) t) :
    Dynamics.IsPerturbedKeplerSol μ (fun t ↦ conicPoint P e ω (ω + φ t))
      (fun t ↦ conicTrajVel μ P e ω (φ t)) (fun _ ↦ 0) (Set.Icc 0 T) := by
  let u : ℝ → ℝ := fun ν ↦ (1 + e * Real.cos ν) / P
  let u' : ℝ → ℝ := fun ν ↦ -(e * Real.sin ν) / P
  let u'' : ℝ → ℝ := fun ν ↦ -(e * Real.cos ν) / P
  let σ : ℝ := conicAngularMomentum μ P
  let θ : ℝ → ℝ := fun t ↦ ω + φ t
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ conicPoint P e ω (θ t)
  let er : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[Real.cos α, Real.sin α]
  let eth : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[-Real.sin α, Real.cos α]
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ conicTrajVel μ P e ω (φ t)
  have hq_eq_smul : ∀ s : ℝ, q s = (u (φ s))⁻¹ • er (θ s) := fun s ↦ by
    dsimp only [q, θ, u, er]
    rw [conicPoint_eq_inv_smul, show ω + φ s - ω = φ s by ring]
  have hu_deriv : ∀ ν : ℝ, HasDerivAt u (u' ν) ν := fun ν ↦ by
    have h1 := ((Real.hasDerivAt_cos ν).const_mul e).const_add 1
    refine (h1.div_const P).congr_deriv ?_
    dsimp only [u']; ring
  have hu'_deriv : ∀ ν : ℝ, HasDerivAt u' (u'' ν) ν := fun ν ↦
    ((Real.hasDerivAt_sin ν).const_mul e).neg.div_const P
  intro t ht
  have hd_pos : 0 < 1 + e * Real.cos (φ t) := hpos _ (hφ_mem t ht)
  have hu_pos : 0 < u (φ t) := div_pos hd_pos hP
  have hnorm_q : ‖q t‖ = (u (φ t))⁻¹ := by
    rw [hq_eq_smul t, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      norm_unitCosSin (θ t), mul_one]
  have hq_ne : q t ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_q]; exact (inv_pos.mpr hu_pos).ne')
  have hφt : HasDerivAt φ (σ * u (φ t) ^ 2) t := hφ_deriv t ht
  have hθt : HasDerivAt θ (σ * u (φ t) ^ 2) t :=
    ((hasDerivAt_const t ω).add hφt).congr_deriv (by rw [zero_add])
  have hq_der : HasDerivAt q (v t) t := by
    have hfun : q = fun s ↦ (u (φ s))⁻¹ • er (θ s) := funext hq_eq_smul
    rw [hfun]
    have hinv : HasDerivAt (fun s ↦ (u (φ s))⁻¹) (-σ * u' (φ t)) t :=
      (((hu_deriv (φ t)).comp t hφt).inv hu_pos.ne').congr_deriv
        (by dsimp only [Function.comp_def]; field_simp [hu_pos.ne'])
    have hsimp : (u (φ t))⁻¹ * (σ * u (φ t) ^ 2) = σ * u (φ t) := by
      field_simp [hu_pos.ne']
    refine (hinv.smul (hasDerivAt_unitCosSin hθt)).congr_deriv ?_
    dsimp only [v, conicTrajVel, er, eth]; rw [smul_smul, add_comm, hsimp]
  have hv_der : HasDerivAt v (-(μ / ‖q t‖ ^ 3) • q t + 0) t := by
    have h1 : HasDerivAt (fun s ↦ -σ * u' (φ s)) (-σ * (u'' (φ t) * (σ * u (φ t) ^ 2))) t :=
      ((hu'_deriv (φ t)).comp t hφt).const_mul (-σ)
    have h2 : HasDerivAt (fun s ↦ σ * u (φ s)) (σ * (u' (φ t) * (σ * u (φ t) ^ 2))) t :=
      ((hu_deriv (φ t)).comp t hφt).const_mul σ
    have hder_er : HasDerivAt (fun s ↦ er (θ s)) ((σ * u (φ t) ^ 2) • eth (θ t)) t :=
      hasDerivAt_unitCosSin hθt
    have hder_eth : HasDerivAt (fun s ↦ eth (θ s)) ((-(σ * u (φ t) ^ 2)) • er (θ t)) t :=
      hasDerivAt_negSinCos hθt
    have hv_raw := (h1.smul hder_er).add (h2.smul hder_eth)
    have hfun_v : v = ((fun s ↦ -σ * u' (φ s)) • fun s ↦ er (θ s)) +
        ((fun s ↦ σ * u (φ s)) • fun s ↦ eth (θ s)) :=
      funext fun s ↦ by dsimp only [v, conicTrajVel, er, eth, θ, σ, u, u']; rfl
    rw [hfun_v]
    refine hv_raw.congr_deriv ?_
    have hbinet : u'' (φ t) + u (φ t) = 1 / P := by dsimp only [u'', u]; ring
    have hσ_sq : σ ^ 2 = μ * P := conicAngularMomentum_sq hμ.le hP.le
    rw [hnorm_q, hq_eq_smul t, add_zero, smul_smul, smul_smul, smul_smul]
    have her_coeff : (-σ * (u'' (φ t) * (σ * u (φ t) ^ 2)) +
        σ * u (φ t) * -(σ * u (φ t) ^ 2)) = -(μ / (u (φ t))⁻¹ ^ 3) * (u (φ t))⁻¹ := by
      calc (-σ * (u'' (φ t) * (σ * u (φ t) ^ 2)) + σ * u (φ t) * -(σ * u (φ t) ^ 2))
          = -σ ^ 2 * u (φ t) ^ 2 * (u'' (φ t) + u (φ t)) := by ring
        _ = -(μ * P) * u (φ t) ^ 2 * (1 / P) := by rw [hσ_sq, hbinet]
        _ = -(μ / (u (φ t))⁻¹ ^ 3) * (u (φ t))⁻¹ := by field_simp [hP.ne', hu_pos.ne']
    have heth_coeff : (-σ * u' (φ t) * (σ * u (φ t) ^ 2) +
        σ * (u' (φ t) * (σ * u (φ t) ^ 2))) = 0 := by ring
    have hsum :
        ((-σ * u' (φ t) * (σ * u (φ t) ^ 2)) • eth (θ t) +
          (-σ * (u'' (φ t) * (σ * u (φ t) ^ 2))) • er (θ t)) +
        ((σ * u (φ t) * -(σ * u (φ t) ^ 2)) • er (θ t) +
          (σ * (u' (φ t) * (σ * u (φ t) ^ 2))) • eth (θ t)) =
        (-σ * (u'' (φ t) * (σ * u (φ t) ^ 2)) +
            σ * u (φ t) * -(σ * u (φ t) ^ 2)) • er (θ t) +
          (-σ * u' (φ t) * (σ * u (φ t) ^ 2) +
            σ * (u' (φ t) * (σ * u (φ t) ^ 2))) • eth (θ t) := by module
    rw [hsum, her_coeff, heth_coeff, zero_smul, add_zero]
  exact ⟨hq_ne, hq_der, hv_der⟩

private lemma conic_trajectory_invariants {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P)
    (e ω ν₁ ν₂ T : ℝ) (hpos : ∀ θ ∈ Set.Icc ν₁ ν₂, 0 < 1 + e * Real.cos θ)
    {φ : ℝ → ℝ} (hφ_mem : ∀ t ∈ Set.Icc 0 T, φ t ∈ Set.Icc ν₁ ν₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let q := conicPoint P e ω (ω + φ t)
    let v := conicTrajVel μ P e ω (φ t)
    Dynamics.specificAngMom q v = conicAngularMomentum μ P ∧
      Dynamics.orbitalParameter μ q v = P ∧
      Dynamics.eccentricityVec μ q v = e • !₂[Real.cos ω, Real.sin ω] := by
  let u : ℝ → ℝ := fun ν ↦ (1 + e * Real.cos ν) / P
  let u' : ℝ → ℝ := fun ν ↦ -(e * Real.sin ν) / P
  let σ : ℝ := conicAngularMomentum μ P
  let θ := ω + φ t
  let q := conicPoint P e ω θ
  let er := !₂[Real.cos θ, Real.sin θ]
  let eth := !₂[-Real.sin θ, Real.cos θ]
  let v := conicTrajVel μ P e ω (φ t)
  have hd_pos : 0 < 1 + e * Real.cos (φ t) := hpos _ (hφ_mem t ht)
  have hu_pos : 0 < u (φ t) := div_pos hd_pos hP
  have hq_eq : q = (u (φ t))⁻¹ • er := by
    dsimp only [q, θ, u, er]
    rw [conicPoint_eq_inv_smul, show ω + φ t - ω = φ t by ring]
  have hcross_er_eth : Dynamics.planarCross er eth = 1 := by
    have hrot : eth = Dynamics.rot90 er := (rot90_unitCosSin θ).symm
    rw [hrot, Dynamics.planarCross_rot90_right, real_inner_self_eq_norm_sq,
      norm_unitCosSin θ, one_pow]
  have hhang : Dynamics.specificAngMom q v = σ := by
    rw [Dynamics.specificAngMom_def, hq_eq]
    dsimp only [v, conicTrajVel]
    rw [Dynamics.planarCross_add_right, Dynamics.planarCross_smul_left,
      Dynamics.planarCross_smul_right, Dynamics.planarCross_self, mul_zero, mul_zero, zero_add,
      Dynamics.planarCross_smul_left, Dynamics.planarCross_smul_right, hcross_er_eth]
    dsimp only [σ, u]; field_simp [hu_pos.ne', hP.ne']
  have hP_eq : Dynamics.orbitalParameter μ q v = P := by
    rw [Dynamics.orbitalParameter_def, hhang, conicAngularMomentum_sq hμ.le hP.le,
      mul_div_cancel_left₀ _ hμ.ne']
  have hnorm_q : ‖q‖ = (u (φ t))⁻¹ := by
    rw [hq_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      norm_unitCosSin θ, mul_one]
  have hevec : Dynamics.eccentricityVec μ q v = e • !₂[Real.cos ω, Real.sin ω] := by
    rw [Dynamics.eccentricityVec_def, hhang, hnorm_q, hq_eq, smul_smul,
      inv_inv, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hrot_er : Dynamics.rot90 er = eth := rot90_unitCosSin θ
    have hrot_eth : Dynamics.rot90 eth = -er := by rw [← hrot_er, Dynamics.rot90_rot90]
    have hσ_sq : σ ^ 2 = μ * P := conicAngularMomentum_sq hμ.le hP.le
    have hPu : P * u (φ t) - 1 = e * Real.cos (φ t) := by
      dsimp only [u]; field_simp [hP.ne']; ring
    have hPu' : P * u' (φ t) = -(e * Real.sin (φ t)) := by
      dsimp only [u']; field_simp [hP.ne']
    have hsub : ω = θ - φ t := by dsimp only [θ]; ring
    have hrot_v : -Dynamics.rot90 v = (σ * u (φ t)) • er + (σ * u' (φ t)) • eth := by
      dsimp only [v, conicTrajVel]
      rw [map_add, map_smul, map_smul,
        show !₂[Real.cos (ω + φ t), Real.sin (ω + φ t)] = er by rfl,
        show !₂[-Real.sin (ω + φ t), Real.cos (ω + φ t)] = eth by rfl, hrot_er, hrot_eth]
      dsimp only [σ, u, u', er, eth]; module
    rw [hrot_v]
    ext i
    match i with
    | 0 =>
      have h0 : (σ ^ 2 / μ * u (φ t) - 1) * Real.cos θ -
          (σ ^ 2 / μ * u' (φ t)) * Real.sin θ = e * Real.cos ω := by
        rw [hσ_sq, mul_div_cancel_left₀ _ hμ.ne', hPu, hPu', hsub, Real.cos_sub]; ring
      dsimp only [er, eth]
      simp only [smul_add, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero]
      rw [← h0]; ring
    | 1 =>
      have h1 : (σ ^ 2 / μ * u (φ t) - 1) * Real.sin θ +
          (σ ^ 2 / μ * u' (φ t)) * Real.cos θ = e * Real.sin ω := by
        rw [hσ_sq, mul_div_cancel_left₀ _ hμ.ne', hPu, hPu', hsub, Real.sin_sub]; ring
      dsimp only [er, eth]
      simp only [smul_add, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← h1]; ring
  exact ⟨hhang, hP_eq, hevec⟩

/-- **Converse Kepler trajectory realization (general conic)**: for any `0 < μ`, `0 < P`, `e`,
`ω`, `ν₁ < ν₂` with `0 < 1 + e cos θ` on `[ν₁, ν₂]`, there exists an actual unperturbed Kepler
trajectory `(q, v)` on `[0, T]` (`T = conicTravelTime μ P e ν₁ ν₂ > 0`) realizing the conic arc
from `conicPoint P e ω (ω + ν₁)` to `conicPoint P e ω (ω + ν₂)` with exact angular momentum,
semi-latus rectum, and eccentricity vector. -/
theorem conic_kepler_trajectory_exists {μ P : ℝ} (hμ : 0 < μ) (hP : 0 < P)
    (e ω ν₁ ν₂ : ℝ) (hν : ν₁ < ν₂)
    (hpos : ∀ θ ∈ Set.Icc ν₁ ν₂, 0 < 1 + e * Real.cos θ) :
    let T := conicTravelTime μ P e ν₁ ν₂
    0 < T ∧ ∃ q v : ℝ → EuclideanSpace ℝ (Fin 2),
      Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc 0 T) ∧
        q 0 = conicPoint P e ω (ω + ν₁) ∧ q T = conicPoint P e ω (ω + ν₂) ∧
        ∀ t ∈ Set.Icc 0 T,
          Dynamics.specificAngMom (q t) (v t) = conicAngularMomentum μ P ∧
          Dynamics.orbitalParameter μ (q t) (v t) = P ∧
          Dynamics.eccentricityVec μ (q t) (v t) = e • !₂[Real.cos ω, Real.sin ω] := by
  intro T
  obtain ⟨hT_pos, φ, hφ_0, hφ_T, hφ_mem, hφ_deriv⟩ :=
    exists_anomaly_reparam hμ hP e ν₁ ν₂ hν hpos
  refine ⟨hT_pos, fun t ↦ conicPoint P e ω (ω + φ t), fun t ↦ conicTrajVel μ P e ω (φ t),
    conic_trajectory_sol hμ hP e ω ν₁ ν₂ T hpos hφ_mem hφ_deriv,
    by dsimp only; rw [hφ_0], by dsimp only; rw [hφ_T], fun t ht ↦
      conic_trajectory_invariants hμ hP e ω ν₁ ν₂ T hpos hφ_mem ht⟩

/-- **Converse Kepler trajectory realization (transfer parameters)**: given `0 < μ`, `0 < R`,
`1 < γ`, `0 < Δν`, and `(α, ν₁)` with `admissibleDenom γ Δν ν₁ ≠ 0`, `0 < transferParam γ Δν ν₁`,
and `0 < 1 + e cos θ` on `[ν₁, ν₁ + Δν]`, constructs an unperturbed Kepler trajectory `(q, v)` on
`[0, transferTime μ R γ Δν ν₁]` connecting `polarPoint R α` to `polarPoint (γ * R) (α + Δν)` with
exact angular momentum, semi-latus rectum, and eccentricity vector. -/
theorem transfer_kepler_trajectory_exists {μ R γ Δν α ν₁ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ) (hΔν : 0 < Δν)
    (hden : admissibleDenom γ Δν ν₁ ≠ 0) (hp : 0 < transferParam γ Δν ν₁)
    (hpos : ∀ θ ∈ Set.Icc ν₁ (ν₁ + Δν), 0 < 1 + transferEcc γ Δν ν₁ * Real.cos θ) :
    let T := transferTime μ R γ Δν ν₁
    let P := R * transferParam γ Δν ν₁
    let e := transferEcc γ Δν ν₁
    let ω := α - ν₁
    0 < T ∧ ∃ q v : ℝ → EuclideanSpace ℝ (Fin 2),
      Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc 0 T) ∧
        q 0 = polarPoint R α ∧ q T = polarPoint (γ * R) (α + Δν) ∧
        ∀ t ∈ Set.Icc 0 T,
          Dynamics.specificAngMom (q t) (v t) = conicAngularMomentum μ P ∧
          Dynamics.orbitalParameter μ (q t) (v t) = P ∧
          Dynamics.eccentricityVec μ (q t) (v t) = e • !₂[Real.cos ω, Real.sin ω] := by
  have hP_pos : 0 < R * transferParam γ Δν ν₁ := mul_pos hR hp
  obtain ⟨hT_pos, q, v, hsol, hq0, hqT, hinv⟩ := conic_kepler_trajectory_exists hμ hP_pos
    (transferEcc γ Δν ν₁) (α - ν₁) ν₁ (ν₁ + Δν) (by linarith) hpos
  have hr₁ : conicRadius (transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) 0 ν₁ = 1 := by
    rw [conicRadius_zero_omega, add_comm (1 : ℝ), ← transferParam_def, div_self hp.ne']
  have hd₂ : 1 + transferEcc γ Δν ν₁ * Real.cos (ν₁ + Δν) =
      transferParam γ Δν ν₁ / γ := by
    rw [transferParam_eq_div γ Δν ν₁ hden, transferEcc_def, admissibleDenom_def]
    have hden' : Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) ≠ 0 := by
      rw [← admissibleDenom_def]; exact hden
    field_simp [hden', (by linarith : γ ≠ 0)]; ring
  have hr₂ : conicRadius (transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) 0 (ν₁ + Δν) = γ := by
    rw [conicRadius_zero_omega, hd₂]; field_simp [hp.ne', (by linarith : γ ≠ 0)]
  obtain ⟨hc₁, hc₂⟩ := conicPoint_eq_both_of_std hr₁ hr₂ R α
  rw [mul_comm R γ] at hc₂
  refine ⟨hT_pos, q, v, hsol, ?_, ?_, ?_⟩
  · rw [hq0, show α - ν₁ + ν₁ = α by ring, hc₁]
  · rw [transferTime_def, hqT, show α - ν₁ + (ν₁ + Δν) = α + Δν by ring, hc₂]
  · intro t ht
    exact hinv t ht

/-- Elliptic specialization of `transfer_kepler_trajectory_exists`: any elliptic-admissible
inside angle `IsAdmissibleEllipticAngle γ Δν ν₁` yields an unperturbed Kepler ellipse on
`[0, transferTime μ R γ Δν ν₁]` connecting `polarPoint R α` and `polarPoint (γ * R) (α + Δν)` with
`0 < e < 1`, `0 < P`, and exact conserved orbital elements. -/
theorem elliptic_kepler_trajectory_exists {μ R γ Δν α ν₁ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ) (hΔν : 0 < Δν)
    (hadm : IsAdmissibleEllipticAngle γ Δν ν₁) :
    let T := transferTime μ R γ Δν ν₁
    let P := R * transferParam γ Δν ν₁
    let e := transferEcc γ Δν ν₁
    let ω := α - ν₁
    0 < T ∧ 0 < e ∧ e < 1 ∧ 0 < P ∧
      ∃ q v : ℝ → EuclideanSpace ℝ (Fin 2),
        Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc 0 T) ∧
          q 0 = polarPoint R α ∧ q T = polarPoint (γ * R) (α + Δν) ∧
          ∀ t ∈ Set.Icc 0 T,
            Dynamics.specificAngMom (q t) (v t) = conicAngularMomentum μ P ∧
            Dynamics.orbitalParameter μ (q t) (v t) = P ∧
            Dynamics.eccentricityVec μ (q t) (v t) = e • !₂[Real.cos ω, Real.sin ω] ∧
            Dynamics.eccentricity μ (q t) (v t) = e := by
  have hden_pos : 0 < admissibleDenom γ Δν ν₁ :=
    (isAdmissibleConicAngle_iff.mp (hadm.toConic hγ)).1
  have he_pos : 0 < transferEcc γ Δν ν₁ := transferEcc_pos_of_denom_pos hγ hden_pos
  have he_lt : transferEcc γ Δν ν₁ < 1 := transferEcc_lt_one_of_admissible hγ hadm
  have hp_pos : 0 < transferParam γ Δν ν₁ := transferParam_pos_of_admissible hγ hadm
  obtain ⟨hT_pos, q, v, hsol, hq0, hqT, hinv⟩ :=
    transfer_kepler_trajectory_exists hμ hR hγ hΔν hden_pos.ne' hp_pos (α := α)
      fun θ _ ↦ one_add_transferEcc_mul_cos_pos_of_admissible hγ hadm θ
  refine ⟨hT_pos, he_pos, he_lt, mul_pos hR hp_pos, q, v, hsol, hq0, hqT, fun t ht ↦ ?_⟩
  obtain ⟨hσ, hP, hevec⟩ := hinv t ht
  refine ⟨hσ, hP, hevec, ?_⟩
  rw [Dynamics.eccentricity_def, hevec, norm_smul, Real.norm_of_nonneg he_pos.le,
    norm_unitCosSin, mul_one]

end ConverseKepler

/-! ### Lambert problem existence theorem (parabolic threshold to infinity) -/

section LambertExistence

/-- Parabolic threshold travel time `transferTime μ R γ Δν (admissibleLowerAngle γ Δν)` at the
lower endpoint `e = 1` of the admissible inside-angle interval. -/
@[nolint defsWithUnderscore] noncomputable def parabolicTransferTime (μ R γ Δν : ℝ) : ℝ :=
  transferTime μ R γ Δν (admissibleLowerAngle γ Δν)

/-- Definitional formula for `parabolicTransferTime`. -/
lemma parabolicTransferTime_def (μ R γ Δν : ℝ) :
    parabolicTransferTime μ R γ Δν =
      transferTime μ R γ Δν (admissibleLowerAngle γ Δν) := by rfl

private lemma one_add_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos θ := by
  have hcos : Real.cos Real.pi < Real.cos θ := by
    rcases le_total 0 θ with h0 | h0
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl hθ.2
    · rw [← Real.cos_neg θ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0) le_rfl (by linarith [hθ.1])
  rw [Real.cos_pi] at hcos
  linarith

/-- Strict positivity `0 < parabolicTransferTime μ R γ Δν` for `0 < μ`, `0 < R`, `1 < γ`, and
`Δν ∈ (0, 2π)`. -/
theorem parabolicTransferTime_pos {μ R γ Δν : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : 0 < parabolicTransferTime μ R γ Δν := by
  let a := admissibleLowerAngle γ Δν
  have hp_pos : 0 < transferParam γ Δν a := transferParam_pos_admissibleLowerAngle hγ hΔν
  have he_eq : transferEcc γ Δν a = 1 := transferEcc_admissibleLowerAngle hγ hΔν
  have ha_gt : -Real.pi < a := neg_pi_lt_admissibleLowerAngle hγ hΔν
  have ha_add : a + Δν < Real.pi := admissibleLowerAngle_add_lt_pi hγ hΔν
  have hden_pos : ∀ θ ∈ Set.Icc a (a + Δν),
      0 < 1 + transferEcc γ Δν a * Real.cos θ := by
    intro θ hθ
    rw [he_eq, one_mul]
    exact one_add_cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le ha_gt hθ.1, lt_of_le_of_lt hθ.2 ha_add⟩
  have hcont : ContinuousOn (fun θ ↦ (1 + transferEcc γ Δν a * Real.cos θ) ^ (-2 : ℝ))
      [[a, a + Δν]] := by
    rw [Set.uIcc_of_le (by linarith [hΔν.1])]
    intro θ hθ
    have hcos_cont : Continuous (fun θ : ℝ ↦ 1 + transferEcc γ Δν a * Real.cos θ) :=
      continuous_const.add (continuous_const.mul Real.continuous_cos)
    exact (hcos_cont.continuousAt.rpow_const (Or.inl (hden_pos θ hθ).ne')).continuousWithinAt
  have hint_pos : 0 < ∫ θ in a..(a + Δν),
      (1 + transferEcc γ Δν a * Real.cos θ) ^ (-2 : ℝ) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
      (fun θ hθ ↦ ?_) (by linarith [hΔν.1])
    exact Real.rpow_pos_of_pos (hden_pos θ (Set.Ioo_subset_Icc_self hθ)) _
  rw [parabolicTransferTime_def, transferTime_eq_sqrt_mul_integral hμ hR hp_pos]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (pow_pos (mul_pos hR hp_pos) 3) hμ)) hint_pos

private lemma continuousOn_admissibleDenom (γ Δν : ℝ) :
    Continuous (admissibleDenom γ Δν) := by
  have hfun : admissibleDenom γ Δν = fun ν₁ ↦ Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) :=
    funext fun ν₁ ↦ admissibleDenom_def γ Δν ν₁
  rw [hfun]
  exact Real.continuous_cos.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_id.add continuous_const)))

private lemma admissibleDenom_pos_on_Icc {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    ∀ ν₁ ∈ Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν),
      0 < admissibleDenom γ Δν ν₁ := by
  intro ν₁ hν₁
  have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).le.trans hν₁.1,
      hν₁.2.trans (admissibleUpperAngle_lt_pi hγ hΔν).le⟩
  have hge := (cosineOval_mem_cosineTriangle_iff hγ Δν ν₁).mp
    ((cosineOval_mem_cosineTriangle_iff_mem_Icc hγ hΔν hmem_pi).mpr hν₁)
  linarith

private lemma transferEcc_continuousOn_Icc {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    ContinuousOn (transferEcc γ Δν)
      (Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν)) := by
  have hfun : transferEcc γ Δν = fun ν₁ ↦ (γ - 1) / admissibleDenom γ Δν ν₁ :=
    funext fun ν₁ ↦ transferEcc_def γ Δν ν₁
  rw [hfun]
  exact continuousOn_const.div (continuousOn_admissibleDenom γ Δν).continuousOn
    fun ν₁ hν₁ ↦ (admissibleDenom_pos_on_Icc hγ hΔν ν₁ hν₁).ne'

private lemma transferParam_continuousOn_Icc {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    ContinuousOn (transferParam γ Δν)
      (Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν)) := by
  have hfun : transferParam γ Δν = fun ν₁ ↦ transferEcc γ Δν ν₁ * Real.cos ν₁ + 1 :=
    funext fun ν₁ ↦ transferParam_def γ Δν ν₁
  rw [hfun]
  exact ((transferEcc_continuousOn_Icc hγ hΔν).mul Real.continuous_cos.continuousOn).add
    continuousOn_const

private lemma transferParam_pos_on_Icc {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    ∀ ν₁ ∈ Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν),
      0 < transferParam γ Δν ν₁ := by
  intro ν₁ hν₁
  rcases eq_or_lt_of_le hν₁.1 with rfl | hlt_lo
  · exact transferParam_pos_admissibleLowerAngle hγ hΔν
  rcases eq_or_lt_of_le hν₁.2 with rfl | hlt_hi
  · exact transferParam_pos_admissibleUpperAngle hγ hΔν
  have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).le.trans hlt_lo.le,
      hlt_hi.le.trans (admissibleUpperAngle_lt_pi hγ hΔν).le⟩
  exact transferParam_pos_of_admissible hγ
    ((isAdmissibleEllipticAngle_iff_mem_Ioo hγ hΔν hmem_pi).mpr ⟨hlt_lo, hlt_hi⟩)

/-- Continuity of `transferTime μ R γ Δν` on the half-open admissible interval
`[admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν)`. -/
theorem continuousOn_transferTime {μ R γ Δν : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    ContinuousOn (transferTime μ R γ Δν)
      (Set.Ico (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν)) := by
  let a := admissibleLowerAngle γ Δν
  let b := admissibleUpperAngle γ Δν
  have ha_gt : -Real.pi < a := neg_pi_lt_admissibleLowerAngle hγ hΔν
  have ha_add : a + Δν < Real.pi := admissibleLowerAngle_add_lt_pi hγ hΔν
  have hecc_cont := transferEcc_continuousOn_Icc hγ hΔν
  have hpar_cont := transferParam_continuousOn_Icc hγ hΔν
  have hpref_cont : ContinuousOn
      (fun ν₁ ↦ (conicAngularMomentum μ (R * transferParam γ Δν ν₁))⁻¹ *
        (R * transferParam γ Δν ν₁) ^ 2) (Set.Icc a b) := by
    have hP_cont : ContinuousOn (fun ν₁ ↦ R * transferParam γ Δν ν₁) (Set.Icc a b) :=
      continuousOn_const.mul hpar_cont
    have hσ_cont : ContinuousOn (fun ν₁ ↦ conicAngularMomentum μ (R * transferParam γ Δν ν₁))
        (Set.Icc a b) := by
      have hfun : (fun ν₁ ↦ conicAngularMomentum μ (R * transferParam γ Δν ν₁)) =
          fun ν₁ ↦ Real.sqrt (μ * (R * transferParam γ Δν ν₁)) :=
        funext fun ν₁ ↦ conicAngularMomentum_def μ (R * transferParam γ Δν ν₁)
      rw [hfun]
      exact (continuousOn_const.mul hP_cont).sqrt
    refine (hσ_cont.inv₀ fun ν₁ hν₁ ↦ ?_).mul (hP_cont.pow 2)
    exact (conicAngularMomentum_pos hμ (mul_pos hR (transferParam_pos_on_Icc hγ hΔν ν₁ hν₁))).ne'
  let F : ℝ → ℝ → ℝ := fun ν₁ u ↦ (1 + transferEcc γ Δν ν₁ * Real.cos (ν₁ + u)) ^ (-2 : ℝ)
  have hI_cont : ContinuousOn (fun ν₁ ↦ ∫ u in (0 : ℝ)..Δν, F ν₁ u) (Set.Ico a b) := by
    intro ν₀ hν₀
    let c : ℝ := (ν₀ + b) / 2
    have hc_gt : ν₀ < c := by dsimp only [c]; linarith [hν₀.2]
    have hc_lt : c < b := by dsimp only [c]; linarith [hν₀.2]
    have hIcc_sub : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hc_lt.le
    have hK_pos : ∀ p ∈ Set.Icc a c ×ˢ Set.Icc (0 : ℝ) Δν,
        0 < 1 + transferEcc γ Δν p.1 * Real.cos (p.1 + p.2) := by
      rintro ⟨ν₁, u⟩ ⟨hν₁, hu⟩
      rcases eq_or_lt_of_le hν₁.1 with rfl | hlt_a
      · rw [transferEcc_admissibleLowerAngle hγ hΔν, one_mul]
        exact one_add_cos_pos_of_mem_Ioo
          ⟨lt_of_lt_of_le ha_gt (by linarith [hu.1]), lt_of_le_of_lt (by linarith [hu.2]) ha_add⟩
      · have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨ha_gt.le.trans hlt_a.le,
            (hν₁.2.trans hc_lt.le).trans (admissibleUpperAngle_lt_pi hγ hΔν).le⟩
        have hadm : IsAdmissibleEllipticAngle γ Δν ν₁ :=
          (isAdmissibleEllipticAngle_iff_mem_Ioo hγ hΔν hmem_pi).mpr
            ⟨hlt_a, hν₁.2.trans_lt hc_lt⟩
        exact one_add_transferEcc_mul_cos_pos_of_admissible hγ hadm (ν₁ + u)
    have hF_cont_K : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
        (Set.Icc a c ×ˢ Set.Icc (0 : ℝ) Δν) := by
      have he_prod : ContinuousOn (fun p : ℝ × ℝ ↦ transferEcc γ Δν p.1)
          (Set.Icc a c ×ˢ Set.Icc (0 : ℝ) Δν) :=
        (hecc_cont.mono hIcc_sub).comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hcos_prod : ContinuousOn (fun p : ℝ × ℝ ↦ Real.cos (p.1 + p.2))
          (Set.Icc a c ×ˢ Set.Icc (0 : ℝ) Δν) :=
        (Real.continuous_cos.comp (continuous_fst.add continuous_snd)).continuousOn
      have hden_prod : ContinuousOn
          (fun p : ℝ × ℝ ↦ 1 + transferEcc γ Δν p.1 * Real.cos (p.1 + p.2))
          (Set.Icc a c ×ˢ Set.Icc (0 : ℝ) Δν) :=
        continuousOn_const.add (he_prod.mul hcos_prod)
      exact hden_prod.rpow_const fun p hp ↦ Or.inl (hK_pos p hp).ne'
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont_K
    have hIcc_mem : Set.Icc a c ∈ 𝓝[Set.Ico a b] ν₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio c, Iio_mem_nhds hc_gt, fun ν ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
    have h_within_Icc : ContinuousWithinAt (fun ν₁ ↦ ∫ u in (0 : ℝ)..Δν, F ν₁ u)
        (Set.Icc a c) ν₀ := by
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.mono self_mem_nhdsWithin fun ν₁ hν₁ ↦ ?_
        have hF_u : ContinuousOn (F ν₁) (Set.Icc (0 : ℝ) Δν) := fun u hu ↦
          (hF_cont_K.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun w hw ↦ ⟨hν₁, hw⟩) u hu)
        have hF_u' : ContinuousOn (F ν₁) (Set.uIoc 0 Δν) :=
          hF_u.mono (by rw [Set.uIoc_of_le hΔν.1.le]; exact Set.Ioc_subset_Icc_self)
        exact hF_u'.aestronglyMeasurable measurableSet_uIoc
      · refine Filter.Eventually.mono self_mem_nhdsWithin fun ν₁ hν₁ ↦
          Filter.Eventually.of_forall fun u hu ↦ ?_
        rw [Set.uIoc_of_le hΔν.1.le] at hu
        exact hM (ν₁, u) ⟨hν₁, Set.Ioc_subset_Icc_self hu⟩
      · refine Filter.Eventually.of_forall fun u hu ↦ ?_
        rw [Set.uIoc_of_le hΔν.1.le] at hu
        have hu_icc : u ∈ Set.Icc (0 : ℝ) Δν := Set.Ioc_subset_Icc_self hu
        exact (hF_cont_K.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
          (fun w hw ↦ ⟨hw, hu_icc⟩)) ν₀ ⟨hν₀.1, hc_gt.le⟩
    exact h_within_Icc.mono_of_mem_nhdsWithin hIcc_mem
  have hfun : transferTime μ R γ Δν =
      fun ν₁ ↦ ((conicAngularMomentum μ (R * transferParam γ Δν ν₁))⁻¹ *
        (R * transferParam γ Δν ν₁) ^ 2) * ∫ u in (0 : ℝ)..Δν, F ν₁ u :=
    funext fun ν₁ ↦ by rw [transferTime_def, conicTravelTime_eq_mul_integral_zero]
  rw [hfun]
  exact (hpref_cont.mono Set.Ico_subset_Icc_self).mul hI_cont

private lemma integral_cos_inv_sq_lower {e ν₁ Δν : ℝ} (he_lt : e < 1)
    (hpos : ∀ θ : ℝ, 0 < 1 + e * Real.cos θ) (hε_le1 : 1 - e ≤ 1)
    (hlo : ν₁ ≤ Real.pi - (1 - e)) (hhi : Real.pi + (1 - e) ≤ ν₁ + Δν) :
    (2 * (1 - e))⁻¹ ≤ ∫ θ in ν₁..(ν₁ + Δν), (1 + e * Real.cos θ) ^ (-2 : ℝ) := by
  let ε := 1 - e
  have hε_pos : 0 < ε := sub_pos.mpr he_lt
  have hsub_le_add : Real.pi - ε ≤ Real.pi + ε := by linarith
  let g : ℝ → ℝ := fun θ ↦ (1 + e * Real.cos θ) ^ (-2 : ℝ)
  have hg_pos : ∀ θ : ℝ, 0 < g θ := fun θ ↦ Real.rpow_pos_of_pos (hpos θ) _
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos θ).ne'
  have hg_int_sub : (2 * ε)⁻¹ ≤ ∫ θ in (Real.pi - ε)..(Real.pi + ε), g θ := by
    have hconst : (2 * ε)⁻¹ = ∫ _ in (Real.pi - ε)..(Real.pi + ε), (2 * ε) ^ (-2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, rpow_neg_two_eq_inv_sq (by positivity)]
      have hdiff : Real.pi + ε - (Real.pi - ε) = 2 * ε := by ring
      rw [hdiff]
      field_simp [hε_pos.ne']
    rw [hconst]
    refine intervalIntegral.integral_mono_on hsub_le_add intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _) fun θ hθ ↦ ?_
    let t := θ - Real.pi
    have ht_abs : |t| ≤ ε := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos_eq : Real.cos θ = -Real.cos t := by
      have hadd : θ = t + Real.pi := by dsimp only [t]; ring
      rw [hadd, Real.cos_add_pi]
    have hone_sub : 1 - Real.cos t ≤ t ^ 2 / 2 := by
      have hsin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
      have hhalf : 1 - Real.cos t = 2 * (Real.sin (t / 2)) ^ 2 := by
        rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; ring
      linarith
    have ht_sq : t ^ 2 / 2 ≤ ε := by
      have h1 : t ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have h2 : ε ^ 2 ≤ ε := by nlinarith
      linarith
    have hden_le : 1 + e * Real.cos θ ≤ 2 * ε := by
      rw [hcos_eq]
      have h1e : 1 - e * Real.cos t = ε + e * (1 - Real.cos t) := by dsimp only [ε]; ring
      have hm : e * (1 - Real.cos t) ≤ 1 * (t ^ 2 / 2) :=
        mul_le_mul he_lt.le hone_sub (by linarith [Real.cos_le_one t]) zero_le_one
      linarith
    have hden_pos : 0 < 1 + e * Real.cos θ := hpos θ
    dsimp only [g]
    rw [rpow_neg_two_eq_inv_sq (by positivity), rpow_neg_two_eq_inv_sq hden_pos]
    exact inv_anti₀ (sq_pos_of_pos hden_pos) (pow_le_pow_left₀ hden_pos.le hden_le 2)
  have hint_ge : ∫ θ in (Real.pi - ε)..(Real.pi + ε), g θ ≤ ∫ θ in ν₁..(ν₁ + Δν), g θ := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) ν₁ (Real.pi - ε))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi - ε) (Real.pi + ε))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) ν₁ (Real.pi + ε))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi + ε) (ν₁ + Δν))
    have hn1 : 0 ≤ ∫ θ in ν₁..(Real.pi - ε), g θ :=
      intervalIntegral.integral_nonneg hlo fun θ _ ↦ (hg_pos θ).le
    have hn2 : 0 ≤ ∫ θ in (Real.pi + ε)..(ν₁ + Δν), g θ :=
      intervalIntegral.integral_nonneg hhi fun θ _ ↦ (hg_pos θ).le
    linarith
  exact hg_int_sub.trans hint_ge

/-- Divergence `transferTime μ R γ Δν ν₁ → +∞` as `ν₁ → (admissibleUpperAngle γ Δν)⁻`. -/
theorem tendsto_transferTime_atTop {μ R γ Δν : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    Filter.Tendsto (transferTime μ R γ Δν) (𝓝[<] (admissibleUpperAngle γ Δν)) Filter.atTop := by
  let a := admissibleLowerAngle γ Δν
  let b := admissibleUpperAngle γ Δν
  have hab : a < b := admissibleLowerAngle_lt_admissibleUpperAngle hγ hΔν
  have hb_lt_pi : b < Real.pi := admissibleUpperAngle_lt_pi hγ hΔν
  have hpi_lt_b_add : Real.pi < b + Δν := pi_lt_admissibleUpperAngle_add hγ hΔν
  let η : ℝ := min (Real.pi - b) (b + Δν - Real.pi) / 2
  have hη_pos : 0 < η := half_pos (lt_min (by linarith) (by linarith))
  have hden_b : 0 < admissibleDenom γ Δν b :=
    admissibleDenom_pos_on_Icc hγ hΔν b (Set.right_mem_Icc.mpr hab.le)
  have he_cont_b : ContinuousAt (transferEcc γ Δν) b := by
    have hfun : transferEcc γ Δν = fun ν₁ ↦ (γ - 1) / admissibleDenom γ Δν ν₁ :=
      funext fun ν₁ ↦ transferEcc_def γ Δν ν₁
    rw [hfun]
    exact continuousAt_const.div (continuousOn_admissibleDenom γ Δν).continuousAt hden_b.ne'
  have hp_cont_b : ContinuousAt (transferParam γ Δν) b := by
    have hfun : transferParam γ Δν = fun ν₁ ↦ transferEcc γ Δν ν₁ * Real.cos ν₁ + 1 :=
      funext fun ν₁ ↦ transferParam_def γ Δν ν₁
    rw [hfun]
    exact (he_cont_b.mul Real.continuous_cos.continuousAt).add continuousAt_const
  have he_b : transferEcc γ Δν b = 1 := transferEcc_admissibleUpperAngle hγ hΔν
  have hp_b_pos : 0 < transferParam γ Δν b := transferParam_pos_admissibleUpperAngle hγ hΔν
  let pref : ℝ → ℝ := fun ν₁ ↦ Real.sqrt ((R * transferParam γ Δν ν₁) ^ 3 / μ)
  have hpref_cont_b : ContinuousAt pref b :=
    (((continuousAt_const.mul hp_cont_b).pow 3).div_const μ).sqrt
  have hpref_b_pos : 0 < pref b :=
    Real.sqrt_pos.mpr (div_pos (pow_pos (mul_pos hR hp_b_pos) 3) hμ)
  let c₀ : ℝ := pref b / 2
  have hc₀_pos : 0 < c₀ := half_pos hpref_b_pos
  have hc₀_lt : c₀ < pref b := half_lt_self hpref_b_pos
  have hev_pref : ∀ᶠ ν₁ in 𝓝[<] b, c₀ ≤ pref ν₁ :=
    (hpref_cont_b.tendsto.mono_left nhdsWithin_le_nhds).eventually (le_mem_nhds hc₀_lt)
  have hev_interval : ∀ᶠ ν₁ in 𝓝[<] b,
      ν₁ ∈ Set.Ioo (max a (Real.pi - Δν + η)) b := by
    have hη_lt : η < b + Δν - Real.pi :=
      (half_lt_self (lt_min (by linarith) (by linarith))).trans_le (min_le_right _ _)
    have hlo : max a (Real.pi - Δν + η) < b := max_lt hab (by linarith)
    exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlo)) self_mem_nhdsWithin
  have heps_tend : Filter.Tendsto (fun ν₁ ↦ 1 - transferEcc γ Δν ν₁) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← sub_self (1 : ℝ), ← he_b]
      exact (continuousAt_const.sub he_cont_b).tendsto.mono_left nhdsWithin_le_nhds
    · refine hev_interval.mono fun ν₁ hν₁ ↦ ?_
      have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).le.trans ((le_max_left _ _).trans hν₁.1.le),
          hν₁.2.le.trans hb_lt_pi.le⟩
      have hadm : IsAdmissibleEllipticAngle γ Δν ν₁ :=
        (isAdmissibleEllipticAngle_iff_mem_Ioo hγ hΔν hmem_pi).mpr
          ⟨lt_of_le_of_lt (le_max_left _ _) hν₁.1, hν₁.2⟩
      exact sub_pos.mpr (transferEcc_lt_one_of_admissible hγ hadm)
  have hev_eps : ∀ᶠ ν₁ in 𝓝[<] b, 1 - transferEcc γ Δν ν₁ ≤ min 1 η :=
    (heps_tend.mono_right nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (lt_min one_pos hη_pos))
  have hlower : ∀ᶠ ν₁ in 𝓝[<] b,
      c₀ * (2 * (1 - transferEcc γ Δν ν₁))⁻¹ ≤ transferTime μ R γ Δν ν₁ := by
    filter_upwards [hev_pref, hev_interval, hev_eps] with ν₁ hpref hν₁ heps_le
    have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).le.trans ((le_max_left _ _).trans hν₁.1.le),
        hν₁.2.le.trans hb_lt_pi.le⟩
    have hadm : IsAdmissibleEllipticAngle γ Δν ν₁ :=
      (isAdmissibleEllipticAngle_iff_mem_Ioo hγ hΔν hmem_pi).mpr
        ⟨lt_of_le_of_lt (le_max_left _ _) hν₁.1, hν₁.2⟩
    have hp_pos : 0 < transferParam γ Δν ν₁ := transferParam_pos_of_admissible hγ hadm
    have he_lt : transferEcc γ Δν ν₁ < 1 := transferEcc_lt_one_of_admissible hγ hadm
    have hε_le1 : 1 - transferEcc γ Δν ν₁ ≤ 1 := heps_le.trans (min_le_left _ _)
    have hε_le_η : 1 - transferEcc γ Δν ν₁ ≤ η := heps_le.trans (min_le_right _ _)
    have hη_le : η ≤ Real.pi - b :=
      (half_le_self (lt_min (by linarith) (by linarith)).le).trans (min_le_left _ _)
    have hν₁_le_sub : ν₁ ≤ Real.pi - (1 - transferEcc γ Δν ν₁) := by linarith [hν₁.2]
    have hadd_ge : Real.pi + (1 - transferEcc γ Δν ν₁) ≤ ν₁ + Δν := by
      have := lt_of_le_of_lt (le_max_right a (Real.pi - Δν + η)) hν₁.1
      linarith
    have hint_low := integral_cos_inv_sq_lower he_lt
      (one_add_transferEcc_mul_cos_pos_of_admissible hγ hadm) hε_le1 hν₁_le_sub hadd_ge
    rw [transferTime_eq_sqrt_mul_integral hμ hR hp_pos]
    exact mul_le_mul hpref hint_low (inv_nonneg.mpr (by positivity)) (Real.sqrt_nonneg _)
  have htend_rhs : Filter.Tendsto (fun ν₁ ↦ c₀ * (2 * (1 - transferEcc γ Δν ν₁))⁻¹)
      (𝓝[<] b) Filter.atTop := by
    have h2 : Filter.Tendsto (fun ν₁ ↦ 2 * (1 - transferEcc γ Δν ν₁)) (𝓝[<] b) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (heps_tend.mono_right nhdsWithin_le_nhds).const_mul 2,
          (heps_tend.eventually_mem self_mem_nhdsWithin).mono fun _ h ↦ mul_pos two_pos h⟩
    exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hc₀_pos
  exact Filter.tendsto_atTop_mono' (𝓝[<] b) hlower htend_rhs

/-- **Lambert elliptic existence theorem**: for `0 < μ`, `0 < R`, `1 < γ`, `Δν ∈ (0, 2π)`, and
any target transfer time `τ > parabolicTransferTime μ R γ Δν`, there exists an elliptic-admissible
inside angle `ν₁ ∈ (admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν)` realizing
`transferTime μ R γ Δν ν₁ = τ`. -/
theorem lambert_elliptic_solution_exists {μ R γ Δν τ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hγ : 1 < γ) (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi))
    (hτ : parabolicTransferTime μ R γ Δν < τ) :
    ∃ ν₁ ∈ Set.Ioo (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν),
      IsAdmissibleEllipticAngle γ Δν ν₁ ∧ transferTime μ R γ Δν ν₁ = τ := by
  let a := admissibleLowerAngle γ Δν
  let b := admissibleUpperAngle γ Δν
  have hab : a < b := admissibleLowerAngle_lt_admissibleUpperAngle hγ hΔν
  have hcont := continuousOn_transferTime hμ hR hγ hΔν
  have htend := tendsto_transferTime_atTop hμ hR hγ hΔν
  have hmem_hi : ∀ᶠ ν₁ in 𝓝[<] b, τ ≤ transferTime μ R γ Δν ν₁ ∧ ν₁ ∈ Set.Ioo a b :=
    (htend.eventually (Filter.eventually_ge_atTop τ)).and
      (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab)) self_mem_nhdsWithin)
  obtain ⟨c, hc_ge, hc_ioo⟩ := hmem_hi.exists
  have hcont_ac : ContinuousOn (transferTime μ R γ Δν) (Set.Icc a c) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_ioo.2⟩
  have hτ_mem : τ ∈ Set.Icc (transferTime μ R γ Δν a) (transferTime μ R γ Δν c) :=
    ⟨by rw [← parabolicTransferTime_def]; exact hτ.le, hc_ge⟩
  obtain ⟨ν₁, hν₁_icc, hν₁_eq⟩ := intermediate_value_Icc hc_ioo.1.le hcont_ac hτ_mem
  have hν₁_gt : a < ν₁ := lt_of_le_of_ne hν₁_icc.1 fun heq ↦ by
    rw [← heq, ← parabolicTransferTime_def] at hν₁_eq
    linarith
  have hν₁_ioo : ν₁ ∈ Set.Ioo a b := ⟨hν₁_gt, hν₁_icc.2.trans_lt hc_ioo.2⟩
  have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).le.trans hν₁_ioo.1.le,
      hν₁_ioo.2.le.trans (admissibleUpperAngle_lt_pi hγ hΔν).le⟩
  exact ⟨ν₁, hν₁_ioo, (isAdmissibleEllipticAngle_iff_mem_Ioo hγ hΔν hmem_pi).mpr hν₁_ioo, hν₁_eq⟩

/-- **Full physical elliptic Lambert trajectory theorem**: given `0 < μ`, `0 < R₁ < R₂`,
`Δν ∈ (0, 2π)`, launch polar angle `α`, and target flight time `τ` strictly exceeding the
parabolic transfer time, there exists an unperturbed elliptic Kepler trajectory `(q, v)` on
`[0, τ]` connecting `polarPoint R₁ α` to `polarPoint R₂ (α + Δν)` with `0 < e < 1`, `0 < P`, and
exact conserved orbital elements. -/
theorem lambert_elliptic_trajectory_exists {μ R₁ R₂ Δν α τ : ℝ}
    (hμ : 0 < μ) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi))
    (hτ : parabolicTransferTime μ R₁ (R₂ / R₁) Δν < τ) :
    ∃ ν₁ ∈ Set.Ioo (admissibleLowerAngle (R₂ / R₁) Δν) (admissibleUpperAngle (R₂ / R₁) Δν),
      IsAdmissibleEllipticAngle (R₂ / R₁) Δν ν₁ ∧
      transferTime μ R₁ (R₂ / R₁) Δν ν₁ = τ ∧
      let P := R₁ * transferParam (R₂ / R₁) Δν ν₁
      let e := transferEcc (R₂ / R₁) Δν ν₁
      let ω := α - ν₁
      0 < e ∧ e < 1 ∧ 0 < P ∧
      ∃ q v : ℝ → EuclideanSpace ℝ (Fin 2),
        Dynamics.IsPerturbedKeplerSol μ q v (fun _ ↦ 0) (Set.Icc 0 τ) ∧
        q 0 = polarPoint R₁ α ∧ q τ = polarPoint R₂ (α + Δν) ∧
        ∀ t ∈ Set.Icc 0 τ,
          Dynamics.specificAngMom (q t) (v t) = conicAngularMomentum μ P ∧
          Dynamics.orbitalParameter μ (q t) (v t) = P ∧
          Dynamics.eccentricityVec μ (q t) (v t) = e • !₂[Real.cos ω, Real.sin ω] ∧
          Dynamics.eccentricity μ (q t) (v t) = e := by
  have hγ : 1 < R₂ / R₁ := (one_lt_div hR₁).mpr hR
  obtain ⟨ν₁, hν₁_ioo, hadm, htime⟩ := lambert_elliptic_solution_exists hμ hR₁ hγ hΔν hτ
  obtain ⟨_, he_pos, he_lt, hP_pos, q, v, hsol, hq0, hqT, hinv⟩ :=
    elliptic_kepler_trajectory_exists hμ hR₁ hγ hΔν.1 (α := α) hadm
  rw [htime] at hsol hqT hinv
  rw [div_mul_cancel₀ R₂ hR₁.ne'] at hqT
  exact ⟨ν₁, hν₁_ioo, hadm, htime, he_pos, he_lt, hP_pos, q, v, hsol, hq0, hqT, hinv⟩

end LambertExistence

/-! ### Mars 2020 witness and outward-spiral travel-time scaling -/

section WitnessesAndScaling

private noncomputable def cosTaylor6 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800

private lemma abs_cos_sub_cosTaylor6_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - cosTaylor6 x| ≤ |x| ^ 12 * (13 / (479001600 * 12)) := by
  let z : ℂ := (x : ℂ)
  let ePos := Complex.exp (z * Complex.I) -
    ∑ m ∈ Finset.range 12, (z * Complex.I) ^ m / m.factorial
  let eNeg := Complex.exp (-z * Complex.I) -
    ∑ m ∈ Finset.range 12, (-z * Complex.I) ^ m / m.factorial
  have hsum_eq : (∑ m ∈ Finset.range 12, (-z * Complex.I) ^ m / m.factorial +
      ∑ m ∈ Finset.range 12, (z * Complex.I) ^ m / m.factorial) / 2 = (cosTaylor6 x : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, cosTaylor6, z]
    push_cast; ring_nf
    simp only [Complex.I_sq, show Complex.I ^ 4 = 1 by simp, show Complex.I ^ 6 = -1 by simp,
      show Complex.I ^ 8 = 1 by simp, show Complex.I ^ 10 = -1 by simp]; ring
  have hcos_sub : (Real.cos x - cosTaylor6 x : ℝ) = ((eNeg + ePos) / 2).re := by
    have hdiff : ((Real.cos x - cosTaylor6 x : ℝ) : ℂ) = (eNeg + ePos) / 2 := by
      rw [Complex.ofReal_sub, Complex.ofReal_cos x, Complex.cos, ← hsum_eq]
      dsimp only [eNeg, ePos]; ring
    exact_mod_cast congrArg Complex.re hdiff
  have hz_norm : ‖z * Complex.I‖ = |x| := by simp [z, Complex.norm_real]
  have hnz_norm : ‖-z * Complex.I‖ = |x| := by simp [z, Complex.norm_real]
  have hb1 : ‖ePos‖ ≤ |x| ^ 12 * (13 / (479001600 * 12)) := by
    have h := Complex.exp_bound (x := z * Complex.I) (by rwa [hz_norm]) (by decide : 0 < 12)
    rw [hz_norm] at h; convert h using 2; norm_num [Nat.factorial]
  have hb2 : ‖eNeg‖ ≤ |x| ^ 12 * (13 / (479001600 * 12)) := by
    have h := Complex.exp_bound (x := -z * Complex.I) (by rwa [hnz_norm]) (by decide : 0 < 12)
    rw [hnz_norm] at h; convert h using 2; norm_num [Nat.factorial]
  calc |Real.cos x - cosTaylor6 x|
      = |((eNeg + ePos) / 2).re| := by rw [hcos_sub]
    _ ≤ ‖(eNeg + ePos) / 2‖ := Complex.abs_re_le_norm _
    _ = ‖eNeg + ePos‖ / 2 := by simp
    _ ≤ (‖eNeg‖ + ‖ePos‖) / 2 := by grw [norm_add_le]
    _ ≤ |x| ^ 12 * (13 / (479001600 * 12)) := by linarith

/-- **Mars 2020 transfer parameter witness**: for `γ = 1.524`, `Δν = 143.2 * π / 180`, and
`ν₁ = 0.302347076950009`, the inside angle is strictly elliptic-admissible
(`IsAdmissibleEllipticAngle`), maps into `ellipticParamInterior γ`, and recovers
`(e, p) ≈ (0.21911558915832, 1.20917656075465)` within `10⁻¹²`. -/
theorem mars2020_witness :
    let γ : ℝ := 1.524
    let Δν : ℝ := 143.2 * Real.pi / 180
    let ν₁ : ℝ := 0.302347076950009
    1 < γ ∧ Δν ∈ Set.Ioo 0 (2 * Real.pi) ∧
      IsAdmissibleEllipticAngle γ Δν ν₁ ∧
      transferCurve γ Δν ν₁ ∈ ellipticParamInterior γ ∧
      |transferEcc γ Δν ν₁ - 0.21911558915832| < (1e-12 : ℝ) ∧
      |transferParam γ Δν ν₁ - 1.20917656075465| < (1e-12 : ℝ) := by
  intro γ Δν ν₁
  have hγ : 1 < γ := by dsimp only [γ]; norm_num
  have hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num),
      by dsimp only [Δν]; nlinarith [Real.pi_pos]⟩
  have hcos1_err := abs_cos_sub_cosTaylor6_le (x := ν₁) (by dsimp only [ν₁]; norm_num)
  have hcos1_bnd : |Real.cos ν₁ - (0.9546402497337233 : ℝ)| < (1e-14 : ℝ) := by
    have hpoly : |cosTaylor6 ν₁ - (0.9546402497337233 : ℝ)| < (2e-15 : ℝ) := by
      dsimp only [cosTaylor6, ν₁]; norm_num
    have herr : |ν₁| ^ 12 * (13 / (479001600 * 12)) < (2e-15 : ℝ) := by
      dsimp only [ν₁]; norm_num
    linarith [abs_sub_le (Real.cos ν₁) (cosTaylor6 ν₁) (0.9546402497337233 : ℝ)]
  let y : ℝ := Real.pi - (ν₁ + Δν)
  let y₀ : ℝ := 0.33993408778390427
  have hy_close : |y - y₀| < (1e-15 : ℝ) := by
    have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
    have hy_eq : y = 36.8 / 180 * Real.pi - ν₁ := by dsimp only [y, Δν]; ring
    rw [hy_eq, abs_lt]; dsimp only [ν₁, y₀]; constructor <;> linarith
  have hcosy0_err := abs_cos_sub_cosTaylor6_le (x := y₀) (by dsimp only [y₀]; norm_num)
  have hcosy0_bnd : |Real.cos y₀ - (0.9427766443537514 : ℝ)| < (1.5e-14 : ℝ) := by
    have hpoly : |cosTaylor6 y₀ - (0.9427766443537514 : ℝ)| < (6e-15 : ℝ) := by
      dsimp only [cosTaylor6, y₀]; norm_num
    have herr : |y₀| ^ 12 * (13 / (479001600 * 12)) < (6e-15 : ℝ) := by
      dsimp only [y₀]; norm_num
    linarith [abs_sub_le (Real.cos y₀) (cosTaylor6 y₀) (0.9427766443537514 : ℝ)]
  have hcos2_bnd : |Real.cos (ν₁ + Δν) - (-0.9427766443537514 : ℝ)| < (2e-14 : ℝ) := by
    have hcos_y : Real.cos (ν₁ + Δν) = -Real.cos y := by
      rw [show ν₁ + Δν = Real.pi - y by dsimp only [y]; ring, Real.cos_pi_sub]
    rw [hcos_y, show -Real.cos y - (-0.9427766443537514 : ℝ) =
      -(Real.cos y - (0.9427766443537514 : ℝ)) by ring, abs_neg]
    calc |Real.cos y - (0.9427766443537514 : ℝ)|
        ≤ |Real.cos y - Real.cos y₀| + |Real.cos y₀ - (0.9427766443537514 : ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ |y - y₀| + |Real.cos y₀ - (0.9427766443537514 : ℝ)| :=
          add_le_add (Real.abs_cos_sub_cos_le y y₀) le_rfl
      _ < (2e-14 : ℝ) := by linarith
  obtain ⟨hc1_lo, hc1_hi⟩ := abs_lt.mp hcos1_bnd
  obtain ⟨hc2_lo, hc2_hi⟩ := abs_lt.mp hcos2_bnd
  have hden_pos : 0 < admissibleDenom γ Δν ν₁ := by
    rw [admissibleDenom_def]; dsimp only [γ]; linarith
  have hadm : IsAdmissibleEllipticAngle γ Δν ν₁ := by
    rw [isAdmissibleEllipticAngle_iff, admissibleDenom_def]; dsimp only [γ]; linarith
  have he_bnd : |transferEcc γ Δν ν₁ - 0.21911558915832| < (1e-12 : ℝ) := by
    rw [transferEcc_def, admissibleDenom_def, abs_lt]
    have hlo_den : (2.3914318557287 : ℝ) < Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) := by
      dsimp only [γ]; linarith
    have hhi_den : Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) < (2.3914318557290 : ℝ) := by
      dsimp only [γ]; linarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by rw [← admissibleDenom_def]; exact hden_pos)]
      dsimp only [γ]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by rw [← admissibleDenom_def]; exact hden_pos)]
      dsimp only [γ]; nlinarith
  have hp_bnd : |transferParam γ Δν ν₁ - 1.20917656075465| < (1e-12 : ℝ) := by
    rw [transferParam_def]; obtain ⟨he_lo, he_hi⟩ := abs_lt.mp he_bnd
    rw [abs_lt]; constructor <;> nlinarith
  exact ⟨hγ, hΔν, hadm, transferCurve_mem_ellipticParamInterior_of_admissible hγ hadm,
    he_bnd, hp_bnd⟩

/-- **Outward-spiral travel-time scaling**: scaling `P = R p₀` by `γ^k` scales the conic travel
time across fixed anomaly arc `[ν₁, ν₁ + Δν]` by `(√γ)^(3k)`. -/
theorem spiral_conicTravelTime_scaling {μ R γ p₀ : ℝ}
    (hμ : 0 ≤ μ) (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hp₀ : 0 ≤ p₀) (e₀ ν₁ Δν : ℝ) (k : ℕ) :
    conicTravelTime μ (γ ^ k * R * p₀) e₀ ν₁ (ν₁ + Δν) =
      Real.sqrt γ ^ (3 * k) * conicTravelTime μ (R * p₀) e₀ ν₁ (ν₁ + Δν) := by
  rw [conicTravelTime_def, conicTravelTime_def]
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [conicAngularMomentum_def]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_pos
  · simp
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · cases k <;> simp [Real.sqrt_zero, pow_succ]
  have hP0_pos : 0 < R * p₀ := mul_pos hR_pos hp₀_pos
  have hPk_pos : 0 < γ ^ k * R * p₀ := mul_pos (mul_pos (pow_pos hγ_pos k) hR_pos) hp₀_pos
  rw [conicAngularMomentum_inv_mul_sq hμ_pos hPk_pos,
    conicAngularMomentum_inv_mul_sq hμ_pos hP0_pos, ← mul_assoc (Real.sqrt γ ^ (3 * k))]
  congr 1
  have hpow : (Real.sqrt γ ^ (3 * k)) ^ 2 = γ ^ (3 * k) := by
    rw [← pow_mul, mul_comm (3 * k) 2, pow_mul, Real.sq_sqrt hγ_pos.le]
  have hrad : (γ ^ k * R * p₀) ^ 3 / μ = (Real.sqrt γ ^ (3 * k)) ^ 2 * ((R * p₀) ^ 3 / μ) := by
    rw [hpow]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg γ) _)]

end WitnessesAndScaling

end Papers.arxiv_2105_11577
