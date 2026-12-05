module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.MomentumConservation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Global Conservation of Mass and Momentum (`ρ₀ ∈ L¹([0, ∞))`)

This module proves the global mass and momentum conservation theorem of Section 4
(`arXiv:2104.10537v1`) when $\rho_0 \in L^1([0, \infty))$ and $u_0 \in L^\infty([0, \infty))$:
`densityMeasure t` is globally finite with total mass
$\int_{[0, \infty)} \rho_0 + \int_0^t \rho_b(\eta) u_b(\eta)\,d\eta$, the global signed momentum
measure `momentumSignedMeasure` satisfies $dq = u \, dm$ on $(0, \infty)$, total momentum is
conserved as $\int \rho_0 u_0 + \int_0^t \rho_b(\eta) u_b(\eta)^2\,d\eta$ whenever
$G(0, t) \le F(0, t)$, satisfies the sharp lower bound
$\ge \int \rho_0 u_0 - \int_0^t \rho_b(\eta) u_b(\eta)^2\,d\eta$ whenever $F(0, t) < G(0, t)$,
and both regimes are realized by explicit active $L^1$ witnesses
(`exists_integrable_conservation_witnesses`).

## Main declarations

- `densityMeasure_Ici_zero_eq`, `isFiniteMeasure_densityMeasure`,
  `densityMeasure_Ici_zero_toReal_eq`, `integral_one_densityMeasure_eq`: global conservation of
  total mass on $[0, \infty)$ for all $t \ge 0$.
- `integrableOn_ρ₀_mul_u₀`, `isFiniteMeasure_momentumPos`, `isFiniteMeasure_momentumNeg`,
  `momentumSignedMeasure`, `momentumSignedMeasure_def`, `momentumSignedMeasure_Ioc`,
  `integrable_velocity_densityMeasure`, `rnDeriv_momentumSignedMeasure_ae_eq_velocity`:
  global signed Stieltjes momentum measure and Radon--Nikodym law $dq = u \, dm$ on $(0, \infty)$.
- `integral_velocity_interiorMassMeasure_eq`, `integral_velocity_densityMeasure_of_bdry_le`,
  `integral_velocity_densityMeasure_ge_of_init_lt`, `exists_integrable_conservation_witnesses`:
  interior total momentum, global momentum conservation for $G(0, t) \le F(0, t)$, sharp lower
  bound for $F(0, t) < G(0, t)$, and joint $L^1$ regime witnesses.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Section 4 Conservation Theorem (lines 1334--1423): `densityMeasure_Ici_zero_eq`,
    `densityMeasure_Ici_zero_toReal_eq`, `integral_one_densityMeasure_eq`, `momentumSignedMeasure`,
    `rnDeriv_momentumSignedMeasure_ae_eq_velocity`, `integral_velocity_densityMeasure_of_bdry_le`,
    `integral_velocity_densityMeasure_ge_of_init_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Global Signed-Measure Extensionality Helper -/

section GlobalHelpers

private lemma global_signedMeasure_ext_of_Ioc (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ a b : ℝ, a < b →
      (μ₁.toSignedMeasure - μ₂.toSignedMeasure) (Set.Ioc a b) =
        (ν₁.toSignedMeasure - ν₂.toSignedMeasure) (Set.Ioc a b)) :
    μ₁.toSignedMeasure - μ₂.toSignedMeasure = ν₁.toSignedMeasure - ν₂.toSignedMeasure := by
  have hmeas_eq : μ₁ + ν₂ = ν₁ + μ₂ := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hev := h a b hab
    simp only [Measure.toSignedMeasure_sub_apply measurableSet_Ioc, Measure.real_def] at hev
    have hreal : (μ₁ (Set.Ioc a b)).toReal + (ν₂ (Set.Ioc a b)).toReal =
        (ν₁ (Set.Ioc a b)).toReal + (μ₂ (Set.Ioc a b)).toReal := by linarith
    rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
      ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hreal
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [Measure.toSignedMeasure_sub_apply hs, Measure.toSignedMeasure_sub_apply hs,
    Measure.real_def, Measure.real_def, Measure.real_def, Measure.real_def]
  have heq : μ₁ s + ν₂ s = ν₁ s + μ₂ s := by
    simpa only [FunLike.coe_add, Pi.add_apply] using DFunLike.congr_fun hmeas_eq s
  have heq_real : (μ₁ s + ν₂ s).toReal = (ν₁ s + μ₂ s).toReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at heq_real
  linarith

end GlobalHelpers

/-! ### 2. Global Conservation of Mass and Momentum (`ρ₀ ∈ L¹([0, ∞))`) -/

section GlobalConservation

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
  (hρ₀_int : IntegrableOn ρ₀ (Set.Ici 0) volume)

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd hρ₀_int

/-- Total mass of `densityMeasure t` on `[0, ∞)` in `ℝ≥0∞` for all `t ≥ 0` (including any
boundary Dirac mass at `x = 0`):
`ρ([0, ∞), t) = ENNReal.ofReal ((∫ x in Ici 0, ρ₀ x) + ∫ η in 0..t, ρ_b η * u_b η)`. -/
theorem densityMeasure_Ici_zero_eq {t : ℝ} (ht : 0 ≤ t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Ici 0) =
      ENNReal.ofReal ((∫ x in Set.Ici 0, ρ₀ x) + ∫ η in (0 : ℝ)..t, ρ_b η * u_b η) := by
  let f := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hmono := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm_top := tendsto_massPotential_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hρ₀_int)
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi] at hm_top
  have hf_top : Tendsto f atTop (𝓝 (∫ x in Set.Ici 0, ρ₀ x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hm_top (hm_top.comp (tendsto_atTop_add_const_right
      atTop 1 tendsto_id))
      (fun x ↦ hmono.le_rightLim le_rfl) (fun x ↦ hmono.rightLim_le (lt_add_one x))
  rw [densityMeasure_def, f.measure_Ici hf_top 0,
    leftLim_massStieltjes_of_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht, sub_neg_eq_add]

/-- When `ρ₀ ∈ L¹([0, ∞))`, `densityMeasure t` is a globally finite Borel measure for every
`t ≥ 0`. -/
theorem isFiniteMeasure_densityMeasure {t : ℝ} (ht : 0 ≤ t) :
    IsFiniteMeasure (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  refine ⟨?_⟩
  have hunion : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 := (Set.Iio_union_Ici).symm
  rw [hunion, measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2)
    measurableSet_Ici,
    densityMeasure_Iio_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht, zero_add,
    densityMeasure_Ici_zero_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht]
  exact ENNReal.ofReal_lt_top

/-- Real-valued total mass conservation on `[0, ∞)` for all `t ≥ 0`:
`(ρ([0, ∞), t)).toReal = (∫ x in Ici 0, ρ₀ x) + ∫ η in 0..t, ρ_b η * u_b η`. -/
theorem densityMeasure_Ici_zero_toReal_eq {t : ℝ} (ht : 0 ≤ t) :
    (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Ici 0)).toReal =
      (∫ x in Set.Ici 0, ρ₀ x) + ∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by
  have h1 : 0 ≤ ∫ x in Set.Ici 0, ρ₀ x :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ici fun x hx ↦ (hρ₀_pos x hx).le
  have h2 := integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl
    ht
  rw [densityMeasure_Ici_zero_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht,
    ENNReal.toReal_ofReal (add_nonneg h1 h2)]

/-- Integral form of global mass conservation for all `t ≥ 0`:
`∫ x in Ici 0, 1 ∂(densityMeasure t) = (∫ x in Ici 0, ρ₀ x) + ∫ η in 0..t, ρ_b η * u_b η`. -/
theorem integral_one_densityMeasure_eq {t : ℝ} (ht : 0 ≤ t) :
    (∫ _ in Set.Ici (0 : ℝ), (1 : ℝ)
      ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      (∫ x in Set.Ici 0, ρ₀ x) + ∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by
  rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
  exact densityMeasure_Ici_zero_toReal_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht

omit hρ₀_pos hρ₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
/-- When `ρ₀ ∈ L¹([0, ∞))` and `u₀` is bounded on `[0, ∞)`, the initial momentum density
`ρ₀ * u₀` is integrable on `[0, ∞)`. -/
theorem integrableOn_ρ₀_mul_u₀ :
    IntegrableOn (fun x ↦ ρ₀ x * u₀ x) (Set.Ici 0) volume := by
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M₀, _, hM₀⟩
  refine (hρ₀_int.norm.mul_const M₀).mono'
    ((hρ₀_meas.mul hu₀_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg _)

/-- Finiteness of `momentumPosMeasure t` when `ρ₀ ∈ L¹([0, ∞))` and `t ≥ 0`. -/
theorem isFiniteMeasure_momentumPos {t : ℝ} (ht : 0 ≤ t) :
    IsFiniteMeasure (momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  have := isFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  have hfin_m : IsFiniteMeasure (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
    rw [interiorMassMeasure_def]; infer_instance
  have hsum := momentumPosMeasure_add_momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  exact isFiniteMeasure_of_le _ ((Measure.le_add_right le_rfl).trans hsum.le)

/-- Finiteness of `momentumNegMeasure t` when `ρ₀ ∈ L¹([0, ∞))` and `t ≥ 0`. -/
theorem isFiniteMeasure_momentumNeg {t : ℝ} (ht : 0 ≤ t) :
    IsFiniteMeasure (momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  have := isFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  have hfin_m : IsFiniteMeasure (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
    rw [interiorMassMeasure_def]; infer_instance
  have hsum := momentumPosMeasure_add_momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  exact isFiniteMeasure_of_le _ ((Measure.le_add_left le_rfl).trans hsum.le)

/-- Global signed Stieltjes momentum measure $dq(\cdot, t)$ on $(0, \infty)$ when
`ρ₀ ∈ L¹([0, ∞))` and `t ≥ 0`. -/
noncomputable def momentumSignedMeasure {t : ℝ} (ht : 0 ≤ t) : SignedMeasure ℝ :=
  @Measure.toSignedMeasure _ _
    (momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
    (isFiniteMeasure_momentumPos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht) -
  @Measure.toSignedMeasure _ _
    (momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
    (isFiniteMeasure_momentumNeg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht)

/-- Unfolding equation for `momentumSignedMeasure`. -/
theorem momentumSignedMeasure_def {t : ℝ} (ht : 0 ≤ t) :
    momentumSignedMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht =
    @Measure.toSignedMeasure _ _
      (momentumPosMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
      (isFiniteMeasure_momentumPos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht) -
    @Measure.toSignedMeasure _ _
      (momentumNegMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t)
      (isFiniteMeasure_momentumNeg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht) := by rfl

/-- Evaluation of `momentumSignedMeasure` on `Set.Ioc a b` (`0 ≤ a ≤ b`, `t ≥ 0`). -/
theorem momentumSignedMeasure_Ioc {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    momentumSignedMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht (Set.Ioc a b) =
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) b -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) a := by
  have := isFiniteMeasure_momentumPos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  have := isFiniteMeasure_momentumNeg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  rw [momentumSignedMeasure_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
    Measure.real_def, Measure.real_def,
    momentumPosMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha,
    momentumNegMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha]
  let f_p := momentumPosStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let f_n := momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (f_p.mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (f_n.mono hab)), sub_sub_sub_comm,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b,
    momentumPosStieltjes_sub_momentumNegStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht a]

/-- For every `t > 0` (`ρ₀ ∈ L¹([0, ∞))`), `velocity · t` is integrable with respect to
`densityMeasure t`. -/
theorem integrable_velocity_densityMeasure {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t)
      (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have := isFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le
  obtain ⟨hV1, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_pos : 0 < velocitySupBound u₀ u_b := zero_lt_one.trans_le hV1
  have hm_u := measurable_ite_velocity_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  have hae_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    simp only [not_le]
    exact densityMeasure_Iio_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
  refine (Integrable.of_bound hm_u.aestronglyMeasurable (velocitySupBound u₀ u_b) ?_).congr ?_
  · filter_upwards [hae_nn] with x hx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.norm_eq_abs]
    have hb := abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hV_pos.le hV_pos hu₀_le hub_le hx ht
    rwa [max_self] at hb
  · filter_upwards [hae_nn] with x hx
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Global Radon--Nikodym identity $dq = u \, dm$ on $(0, \infty)$ when `ρ₀ ∈ L¹([0, ∞))`:
`SignedMeasure.rnDeriv (momentumSignedMeasure ht.le) (interiorMassMeasure t) =ᵐ velocity · t`. -/
theorem rnDeriv_momentumSignedMeasure_ae_eq_velocity {t : ℝ} (ht : 0 < t) :
    SignedMeasure.rnDeriv
      (momentumSignedMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le)
      (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =ᵐ[
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t]
      fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t := by
  have := isFiniteMeasure_momentumPos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le
  have := isFiniteMeasure_momentumNeg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hint : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) μ_m := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]
    exact (integrable_velocity_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht).integrableOn
  have := isFiniteMeasure_withDensity_ofReal hint.2
  have := isFiniteMeasure_withDensity_ofReal hint.neg.2
  refine (SignedMeasure.eq_rnDeriv 0 _ hint VectorMeasure.MutuallySingular.zero_left ?_).symm
  rw [zero_add, momentumSignedMeasure_def,
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint]
  refine global_signedMeasure_ext_of_Ioc _ _ _ _ fun a b _ ↦ ?_
  rw [← withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hint,
    withDensityᵥ_apply hint measurableSet_Ioc,
    ← momentumSignedMeasure_def hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le]
  have h_inter : Set.Ioc a b ∩ Set.Ioi 0 = Set.Ioc (max a 0) b := by
    ext z; simp [Set.mem_Ioc, max_lt_iff, and_comm]
  rcases le_or_gt b (max a 0) with h_emp | h_nonemp
  · have hemp_set : Set.Ioc a b ∩ Set.Ioi 0 = ∅ := by
      rw [h_inter, Set.Ioc_eq_empty (not_lt.mpr h_emp)]
    rw [momentumSignedMeasure_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
      Measure.real_def, Measure.real_def, momentumPosMeasure_def, momentumNegMeasure_def,
      Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      hemp_set, measure_empty, measure_empty, ENNReal.toReal_zero, sub_self]
    dsimp only [μ_m]
    rw [interiorMassMeasure_def, Measure.restrict_restrict measurableSet_Ioc, hemp_set,
      Measure.restrict_empty, integral_zero_measure]
  · have h_sub_a : 0 ≤ max a 0 := le_max_right a 0
    have hsub_pos : Set.Ioc (max a 0) b ⊆ Set.Ioi 0 := fun z hz ↦ h_sub_a.trans_lt hz.1
    have hlhs : momentumSignedMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le (Set.Ioc a b) =
      momentumSignedMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le (Set.Ioc (max a 0) b) := by
      rw [momentumSignedMeasure_def, Measure.toSignedMeasure_sub_apply measurableSet_Ioc,
        Measure.toSignedMeasure_sub_apply measurableSet_Ioc, Measure.real_def, Measure.real_def,
        Measure.real_def, Measure.real_def, momentumPosMeasure_def, momentumNegMeasure_def,
        Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
        h_inter, Set.inter_eq_self_of_subset_left hsub_pos]
    rw [hlhs, momentumSignedMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le h_sub_a h_nonemp.le,
      rightLim_momentumPotential_sub_eq_setIntegral_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht h_sub_a h_nonemp.le]
    dsimp only [μ_m]
    rw [interiorMassMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, h_inter,
      Set.inter_eq_self_of_subset_left hsub_pos]

/-- Total interior momentum on `(0, ∞)` for `t > 0`:
`∫ x, velocity x t ∂(interiorMassMeasure t) = (∫ x in Ici 0, ρ₀ x * u₀ x) - q⁺(0, t)`. -/
theorem integral_velocity_interiorMassMeasure_eq {t : ℝ} (ht : 0 < t) :
    (∫ x, velocity ρ₀ u₀ ρ_b u_b x t
      ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      (∫ x in Set.Ici 0, ρ₀ x * u₀ x) -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0 := by
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hint : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) μ_m := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]
    exact (integrable_velocity_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht).integrableOn
  have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ)) = Set.Ioi 0 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩⟩
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) (n : ℝ),
      velocity ρ₀ u₀ ρ_b u_b x t ∂μ_m) atTop (𝓝 (∫ x, velocity ρ₀ u₀ ρ_b u_b x t ∂μ_m)) := by
    have hmon := MeasureTheory.tendsto_setIntegral_of_monotone (μ := μ_m)
      (f := fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (s := fun n : ℕ ↦ Set.Ioc (0 : ℝ) (n : ℝ))
      (fun _ ↦ measurableSet_Ioc) (fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
      hint.integrableOn
    rw [hunion] at hmon
    have hres_self : μ_m.restrict (Set.Ioi 0) = μ_m := by
      dsimp only [μ_m]; rw [interiorMassMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_self]
    rwa [hres_self] at hmon
  have hρu₀_Ioi : IntegrableOn (fun x ↦ ρ₀ x * u₀ x) (Set.Ioi 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp
      (integrableOn_ρ₀_mul_u₀ hρ₀_meas hu₀_meas hu₀_bdd hρ₀_int)
  have hq_top := tendsto_momentumPotential_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hρu₀_Ioi
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi] at hq_top
  have hm_top := tendsto_massPotential_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hρ₀_int)
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  set V := velocitySupBound u₀ u_b
  have hq_right_top : Tendsto (fun x : ℝ ↦
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x) atTop
      (𝓝 (∫ x in Set.Ici 0, ρ₀ x * u₀ x)) := by
    have hdiff_zero : Tendsto (fun x : ℝ ↦
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x -
          momentumPotential ρ₀ u₀ ρ_b u_b x t) atTop (𝓝 0) := by
      have hm_diff : Tendsto (fun x : ℝ ↦
          V * (massPotential ρ₀ u₀ ρ_b u_b (x + 1) t - massPotential ρ₀ u₀ ρ_b u_b x t))
          atTop (𝓝 0) := by
        have := ((hm_top.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hm_top
          ).const_mul V
        simpa using this
      refine squeeze_zero_norm (fun x ↦ ?_) hm_diff
      rw [Real.norm_eq_abs]
      have hlim_q := tendsto_momentumPotential_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le x
      refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        (hlim_q.sub tendsto_const_nhds)) ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one x)] with z hz
      have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le hz.1.le
        (t := t)
      rw [max_self] at hb
      have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hz.2.le
      have hV0 : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
      exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hV0)
    simpa using hdiff_zero.add hq_top
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (n : ℝ) -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0) atTop
      (𝓝 ((∫ x in Set.Ici 0, ρ₀ x * u₀ x) -
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0)) :=
    (hq_right_top.comp tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
  have heq_seq : ∀ n : ℕ,
      (∫ x in Set.Ioc (0 : ℝ) (n : ℝ), velocity ρ₀ u₀ ρ_b u_b x t ∂μ_m) =
        Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (n : ℝ) -
          Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0 := fun n ↦
    (rightLim_momentumPotential_sub_eq_setIntegral_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht le_rfl (Nat.cast_nonneg n)).symm
  exact tendsto_nhds_unique hlim_lhs (by simpa only [heq_seq] using hlim_rhs)

/-- Global momentum conservation without boundary influx (`t > 0`, `G(0, t) ≤ F(0, t)`):
`∫ x in Ici 0, velocity x t ∂(densityMeasure t) = (∫ x in Ici 0, ρ₀ x * u₀ x) +
∫ η in 0..t, ρ_b η * u_b η ^ 2`. -/
theorem integral_velocity_densityMeasure_of_bdry_le {t : ℝ} (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b 0 t ≤ initPotential ρ₀ u₀ 0 t) :
    (∫ x in Set.Ici (0 : ℝ), velocity ρ₀ u₀ ρ_b u_b x t
      ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      (∫ x in Set.Ici 0, ρ₀ x * u₀ x) + ∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2 := by
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have := isFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le
  have hint := integrable_velocity_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  have hsplit := densityMeasure_restrict_Ici_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  change μ.restrict (Set.Ici 0) = μ {0} • Measure.dirac 0 + μ_m at hsplit
  have hint_dirac : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (μ {0} • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top μ {0})
  have hint_m : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) μ_m := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]; exact hint.integrableOn
  rw [hsplit, MeasureTheory.integral_add_measure hint_dirac hint_m,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
    integral_velocity_interiorMassMeasure_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht]
  rcases hle.lt_or_eq with hlt | heq
  · have hμ0 : μ {0} = 0 :=
      densityMeasure_singleton_zero_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hlt
    have hq0 : Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0 =
        -∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2 := by
      rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht.le
        hlt), momentumPotential_zero_eq ht.le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd]
    rw [hμ0, ENNReal.toReal_zero, zero_mul, zero_add, hq0, sub_neg_eq_add]
  · have hμ0 : μ {0} = ENNReal.ofReal ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η) +
        ∫ η in (0 : ℝ)..t, ρ_b η * u_b η) :=
      densityMeasure_singleton_zero_of_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le heq.symm.le
    have hden := velocity_zero_eq_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
    have hden' : 0 < (∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η) +
        ∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by linarith
    have hu0 := velocity_zero_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht heq.symm
    have hq0 : Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) 0 =
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η * u₀ η :=
      rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl heq.symm.le)
    have hcomm : (∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) =
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η * u₀ η :=
      intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
    rw [hμ0, ENNReal.toReal_ofReal hden'.le, hu0, hcomm, hq0,
      add_comm (∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η), mul_div_cancel₀ _ hden.ne']
    ring

/-- Global momentum lower bound under boundary influx (`t > 0`, `F(0, t) < G(0, t)`):
`(∫ x in Ici 0, ρ₀ x * u₀ x) - (∫ η in 0..t, ρ_b η * u_b η ^ 2) ≤
∫ x in Ici 0, velocity x t ∂(densityMeasure t)`. -/
theorem integral_velocity_densityMeasure_ge_of_init_lt {t : ℝ} (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) :
    (∫ x in Set.Ici 0, ρ₀ x * u₀ x) - (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) ≤
      ∫ x in Set.Ici (0 : ℝ), velocity ρ₀ u₀ ρ_b u_b x t
        ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have := isFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht.le
  have hint := integrable_velocity_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht
  have hsplit := densityMeasure_restrict_Ici_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  change μ.restrict (Set.Ici 0) = μ {0} • Measure.dirac 0 + μ_m at hsplit
  have hint_dirac : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (μ {0} • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top μ {0})
  have hint_m : Integrable (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) μ_m := by
    dsimp only [μ_m]; rw [interiorMassMeasure_def]; exact hint.integrableOn
  rw [hsplit, MeasureTheory.integral_add_measure hint_dirac hint_m,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    velocity_zero_of_init_lt hlt, smul_zero, zero_add,
    integral_velocity_interiorMassMeasure_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hρ₀_int ht,
    rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hlt.le)]
  set y_star := yMax ρ₀ u₀ 0 t
  have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hF_neg : initPotentialFun ρ₀ u₀ y_star 0 t < 0 := by
    rw [initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t]
    exact hlt.trans_le (bdryPotential_nonpos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      le_rfl t)
  rw [initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 0 t, zero_mul, sub_zero]
    at hF_neg
  have hη_nn : 0 ≤ ∫ η in (0 : ℝ)..y_star, η * ρ₀ η :=
    intervalIntegral.integral_nonneg hy0 fun η hη ↦ mul_nonneg hη.1 (hρ₀_pos η hη.1).le
  have hcomm : (∫ η in (0 : ℝ)..y_star, ρ₀ η * u₀ η) = ∫ η in (0 : ℝ)..y_star, u₀ η * ρ₀ η :=
    intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
  have hq0_neg : ∫ η in (0 : ℝ)..y_star, ρ₀ η * u₀ η < 0 := by
    rw [hcomm]
    by_contra hge
    push Not at hge
    linarith [mul_nonneg ht.le hge]
  have hb_pos := integral_rhob_mul_ub_sq_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    le_rfl ht
  linarith

end GlobalConservation

/-! ### 3. Active Joint Non-Vacuity Witnesses for Section 4 Conservation Regimes -/

section ConservationWitnesses

/-- Joint satisfiability witness for all Section 4 hypotheses (`IntegrableOn ρ₀ (Set.Ici 0) volume`
together with all standing data assumptions) in both the momentum-conserving regime
`G(0, t) ≤ F(0, t)` and the boundary-influx inequality regime `F(0, t) < G(0, t)`. -/
theorem exists_integrable_conservation_witnesses :
    (∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ),
      0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      IntegrableOn ρ₀ (Set.Ici 0) volume ∧
      bdryPotential ρ_b u_b 0 t ≤ initPotential ρ₀ u₀ 0 t) ∧
    (∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ),
      0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      IntegrableOn ρ₀ (Set.Ici 0) volume ∧
      initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) := by
  let ρ₀ : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let ρ_b : ℝ → ℝ := fun _ ↦ 1
  let u_b : ℝ → ℝ := fun _ ↦ 1
  have hρ₀_meas : Measurable ρ₀ := by fun_prop
  have hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x := fun x _ ↦ Real.exp_pos (-x)
  have hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) :=
    fun _ _ ↦ (isCompact_Icc.image (by fun_prop)).isBounded
  have hρ₀_int : IntegrableOn ρ₀ (Set.Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
  have h1_bdd_Icc : ∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R) :=
    fun _ _ ↦ (isCompact_Icc.image continuous_const).isBounded
  have h1_bdd_Ici : Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩
  have hG_eq : bdryPotential ρ_b u_b 0 1 = -1 / 2 := by
    rw [bdryPotential_zero_space measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) h1_bdd_Icc h1_bdd_Ici zero_le_one, bdryPotentialFun_apply]
    have hcongr : (∫ η in (0 : ℝ)..1, (0 - u_b η * (1 - η)) * ρ_b η * u_b η) =
        ∫ η in (0 : ℝ)..1, (η - 1) :=
      intervalIntegral.integral_congr fun η _ ↦ by dsimp only [ρ_b, u_b]; ring
    have hd : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s - 1) * (s - 1) / 2) (η - 1) η := fun η _ ↦ by
      have hs := (hasDerivAt_id η).sub_const 1
      exact ((hs.mul hs).div_const 2).congr_deriv (by simp only [id_eq]; ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun η : ℝ ↦ η - 1).intervalIntegrable 0 1)]
    norm_num
  refine ⟨?_, ?_⟩
  · refine ⟨ρ₀, fun _ ↦ 1, ρ_b, u_b, 1, zero_lt_one, hρ₀_meas, measurable_const, hρ₀_pos,
      hρ₀_bdd, h1_bdd_Ici, measurable_const, measurable_const, fun _ _ ↦ zero_lt_one,
      fun _ _ ↦ zero_lt_one, h1_bdd_Icc, h1_bdd_Ici, hρ₀_int, ?_⟩
    have hy_mem := yMin_mem_initArgmin hρ₀_meas measurable_const hρ₀_pos hρ₀_bdd h1_bdd_Ici 0 1
    have hF_nn : 0 ≤ initPotential ρ₀ (fun _ ↦ 1) 0 1 := by
      rw [← hy_mem.2, initPotentialFun_apply]
      exact intervalIntegral.integral_nonneg hy_mem.1 fun η hη ↦
        mul_nonneg (by linarith [hη.1]) (Real.exp_pos (-η)).le
    linarith
  · let u₀_neg : ℝ → ℝ := fun _ ↦ -4
    have hu₀_bdd : Bornology.IsBounded (u₀_neg '' Set.Ici 0) :=
      Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
        ⟨4, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩
    refine ⟨ρ₀, u₀_neg, ρ_b, u_b, 1, zero_lt_one, hρ₀_meas, measurable_const, hρ₀_pos,
      hρ₀_bdd, hu₀_bdd, measurable_const, measurable_const, fun _ _ ↦ zero_lt_one,
      fun _ _ ↦ zero_lt_one, h1_bdd_Icc, h1_bdd_Ici, hρ₀_int, ?_⟩
    have hle := initPotential_le hρ₀_meas measurable_const hρ₀_pos hρ₀_bdd hu₀_bdd
      (by norm_num : (0 : ℝ) ≤ 1) 0 1
    have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have h := Real.add_one_le_exp (-1 / 2)
        linarith
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_le_mul hhalf hhalf (by norm_num)
            (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have hF_upper : initPotentialFun ρ₀ u₀_neg 1 0 1 ≤ -3 * Real.exp (-1) := by
      rw [initPotentialFun_apply]
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (intervalIntegrable_initPotentialIntegrand hρ₀_meas measurable_const hρ₀_bdd hu₀_bdd
          0 1 le_rfl zero_le_one)
        intervalIntegrable_const (g := fun _ ↦ -3 * Real.exp (-1)) fun η hη ↦ by
          dsimp only [ρ₀, u₀_neg]
          have hexp_η : Real.exp (-1) ≤ Real.exp (-η) :=
            Real.exp_le_exp.mpr (by linarith [hη.2])
          have hlin : (1 * (-4 : ℝ) + η - 0) * Real.exp (-η) ≤ (-3) * Real.exp (-η) :=
            mul_le_mul_of_nonneg_right (by linarith [hη.2]) (Real.exp_pos _).le
          nlinarith
      simpa using hmono
    linarith

end ConservationWitnesses

end Papers.arxiv_2104_10537
