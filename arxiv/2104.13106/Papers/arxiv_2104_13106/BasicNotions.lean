module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.MeasureTheory.OptimalTransport.BouchitteEstimate
public import PaperLib.MeasureTheory.OptimalTransport.SupremalTransport
public import Papers.arxiv_2104_13106.TrimPlan
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import TauCeti.MeasureTheory.OptimalTransport.Existence.Finite

/-!
# Basic Notions on Optimal Transport

This module formalizes the foundational optimal transport notions, the $L^\infty$–$L^p$
Bouchitté–Jimenez–Mahadevan estimate, and the discrete failure counterexample from Section 2 of
Auricchio and Veneroni (`arXiv:2104.13106v1`).

All declarations live in `namespace Papers.arxiv_2104_13106`.

## Main declarations

- **Real-valued transport functional & Kantorovich cost**:
  - `Papers.arxiv_2104_13106.realTransportFunctional`,
    `Papers.arxiv_2104_13106.realTransportFunctional_def`,
    `Papers.arxiv_2104_13106.realTransportFunctional_apply`,
    `Papers.arxiv_2104_13106.realTransportFunctional_zero`,
    `Papers.arxiv_2104_13106.realTransportFunctional_const`,
    `Papers.arxiv_2104_13106.realTransportFunctional_dirac`,
    `Papers.arxiv_2104_13106.realTransportFunctional_nonneg`,
    `Papers.arxiv_2104_13106.realTransportFunctional_mono`,
    `Papers.arxiv_2104_13106.realTransportFunctional_add_measure`,
    `Papers.arxiv_2104_13106.realTransportFunctional_smul_measure`,
    `Papers.arxiv_2104_13106.realTransportFunctional_ofReal_eq_lintegral`,
    `Papers.arxiv_2104_13106.realTransportFunctional_eq_toReal_lintegral`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.realTransportFunctional_eq_toReal_lintegral`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.realTransportFunctional_eq_sum`.
  - `Papers.arxiv_2104_13106.realTransportCost`,
    `Papers.arxiv_2104_13106.realTransportCost_def`,
    `Papers.arxiv_2104_13106.realTransportCost_le_realTransportFunctional`,
    `Papers.arxiv_2104_13106.realTransportCost_le_integral`,
    `Papers.arxiv_2104_13106.realTransportCost_le_of_nonneg`,
    `Papers.arxiv_2104_13106.le_realTransportCost`,
    `Papers.arxiv_2104_13106.realTransportCost_nonneg`,
    `Papers.arxiv_2104_13106.realTransportCost_eq_zero_of_not_exists_isCoupling`,
    `Papers.arxiv_2104_13106.realTransportCost_comp_swap`,
    `Papers.arxiv_2104_13106.realTransportCost_comm`,
    `Papers.arxiv_2104_13106.realTransportCost_dirac_dirac`,
    `Papers.arxiv_2104_13106.IsRealOptimalCoupling.realTransportCost_eq`,
    `Papers.arxiv_2104_13106.transportCost_ofReal_eq_ofReal_realTransportCost`,
    `Papers.arxiv_2104_13106.realTransportCost_eq_toReal_transportCost_ofReal`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.transportCost_ofReal_eq`,
    `Papers.arxiv_2104_13106.IsFinitelySupported.realTransportCost_eq_toReal_transportCost`,
    `Papers.arxiv_2104_13106.exists_isOptimalCoupling_ofReal_of_lowerSemicontinuous`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_of_lowerSemicontinuous`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_of_lowerSemicontinuous_bddAbove`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_of_continuous_of_compact`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_realTransportCost_eq`.
- **$p$-Wasserstein distance bridges**:
  - `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_rpow_eq_transportCost`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_eq_transportCost_rpow`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_rpow_eq_iInf_lintegral_dist_rpow`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_eq_iInf_lintegral_dist_rpow`,
    `Papers.arxiv_2104_13106.integrable_dist_rpow_of_hasFiniteMoment`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_toReal_rpow_eq_realTransportCost`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_dist_rpow`,
    `Papers.arxiv_2104_13106.wassersteinEDist_one_eq_realTransportCost`.
- **Supremal ($W^{(\infty)}_c$) transport cost API**:
  - Uses `MeasureTheory.supTransportCost` from
    `PaperLib.MeasureTheory.OptimalTransport.SupremalTransport`, with
    `Papers.arxiv_2104_13106.eLpNormEssSup_ennreal_eq_essSup`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_iInf_eLpNormEssSup`,
    `Papers.arxiv_2104_13106.supTransportCost_le_eLpNormEssSup`,
    `Papers.arxiv_2104_13106.supTransportCost_le_eLpNorm_top`,
    `Papers.arxiv_2104_13106.supTransportCost_le_of_ae_le`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_top_of_not_exists_isCoupling`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_top_of_measure_univ_ne`,
    `Papers.arxiv_2104_13106.supTransportCost_congr`,
    `Papers.arxiv_2104_13106.supTransportCost_dirac_left`,
    `Papers.arxiv_2104_13106.supTransportCost_dirac_right`,
    `Papers.arxiv_2104_13106.supTransportCost_dirac_dirac`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_wassersteinEDist_top`.
- **Bouchitté–Jimenez–Mahadevan estimate and discrete counterexample**:
  - `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_absolutelyContinuous`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_isLipschitzDomain`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_isBoundedLipschitzDomain`,
    `Papers.arxiv_2104_13106.bouchitte_supTransportCost_estimate`,
    `Papers.arxiv_2104_13106.exists_bouchitte_estimate_witness`.
  - `Papers.arxiv_2104_13106.muEx1`, `Papers.arxiv_2104_13106.nuEx1`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_muEx1`,
    `Papers.arxiv_2104_13106.isProbabilityMeasure_nuEx1`,
    `Papers.arxiv_2104_13106.isFinitelySupported_muEx1`,
    `Papers.arxiv_2104_13106.isFinitelySupported_nuEx1`,
    `Papers.arxiv_2104_13106.wassersteinEDist_top_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.supTransportCost_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.supTransportCost_real_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.wassersteinEDist_two_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.realTransportCost_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.exists_bouchitte_counterexample_ex1`,
    `Papers.arxiv_2104_13106.exists_bouchitte_counterexample_ex1_of_ne_top`.

## Source correspondence

- `basicnotions.tex` (`arXiv:2104.13106v1`, Section 2,
  lines 1–116):
  - Definition 1 (`lines 10–16`): `TauCeti.IsCoupling`.
  - Definition 2 (``, `lines 20–35`):
    `Papers.arxiv_2104_13106.realTransportFunctional`,
    `Papers.arxiv_2104_13106.realTransportCost`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_of_lowerSemicontinuous`.
  - Definition 3 (``, `lines 41–55`):
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_eq_transportCost_rpow`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost`.
  - Remark 1 (`lines 56–62`):
    `Papers.arxiv_2104_13106.integrable_dist_rpow_of_hasFiniteMoment`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost`,
    `Papers.arxiv_2104_13106.wassersteinEDist_ofReal_toReal_rpow_eq_realTransportCost`,
    `Papers.arxiv_2104_13106.exists_isRealOptimalCoupling_dist_rpow`.
  - Definition 4 (``, `lines 64–71`):
    `MeasureTheory.supTransportCost`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_iInf_eLpNormEssSup`,
    `Papers.arxiv_2104_13106.supTransportCost_eq_wassersteinEDist_top`.
  - Theorem 1 (``, `lines 85–93`):
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_absolutelyContinuous`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_isLipschitzDomain`,
    `Papers.arxiv_2104_13106.bouchitte_wasserstein_estimate_of_isBoundedLipschitzDomain`.
  - Example 1 (`lines 97–115`):
    `Papers.arxiv_2104_13106.muEx1`, `Papers.arxiv_2104_13106.nuEx1`,
    `Papers.arxiv_2104_13106.wassersteinEDist_top_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.supTransportCost_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.wassersteinEDist_two_sq_muEx1_nuEx1`,
    `Papers.arxiv_2104_13106.exists_bouchitte_counterexample_ex1`.

## Formalization Notes

- In Example 1 (`basicnotions.tex`, `arXiv:2104.13106v1`,
  line 112), the equality `C(p, n, Ω, μ) W_2^2(μ, ν) = ε C(p, n, Ω, μ)` drops the factor `1/2`
  from line 104 (`W_2^2(μ, ν_ε) = ε / 2`); the preceding strict inequality
  `(W^{(∞)}(μ, ν_ε))^3 = 1 > C(p, n, Ω, μ) W_2^2(μ, ν_ε)` holds as stated with
  `W_2^2(μ, ν_ε) = ε / 2`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

/-! ### 1. Real-valued transport functional and Kantorovich cost -/

section RealTransportFunctional

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The real-valued **transportation functional** `c ↦ π ↦ ∫ z, c z ∂π` on product measures. -/
@[expose] def realTransportFunctional (c : X × Y → ℝ) (π : Measure (X × Y)) : ℝ :=
  ∫ z, c z ∂π

/-- Definitional equation for `realTransportFunctional`. -/
theorem realTransportFunctional_def :
    (realTransportFunctional : (X × Y → ℝ) → Measure (X × Y) → ℝ) =
      fun c π ↦ ∫ z, c z ∂π :=
  rfl

/-- Application equation for `realTransportFunctional`. -/
@[simp, grind =]
theorem realTransportFunctional_apply (c : X × Y → ℝ) (π : Measure (X × Y)) :
    realTransportFunctional c π = ∫ z, c z ∂π :=
  rfl

/-- The real transport functional vanishes on the zero plan. -/
theorem realTransportFunctional_zero (c : X × Y → ℝ) :
    realTransportFunctional c (0 : Measure (X × Y)) = 0 := by
  simp

/-- The real transport functional of a constant cost on a plan is its real total mass times the
constant. -/
theorem realTransportFunctional_const (c : ℝ) (π : Measure (X × Y)) :
    realTransportFunctional (fun _ ↦ c) π = π.real Set.univ * c := by
  rw [realTransportFunctional_apply, integral_const, smul_eq_mul]

/-- The real transport functional of a Dirac coupling `(x, y)` is `c (x, y)` when singletons are
measurable. -/
theorem realTransportFunctional_dirac [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ) (x : X) (y : Y) :
    realTransportFunctional c (Measure.dirac (x, y)) = c (x, y) := by
  rw [realTransportFunctional_apply, integral_dirac]

/-- Nonnegative costs yield nonnegative real transport functional values on every plan. -/
theorem realTransportFunctional_nonneg {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    (π : Measure (X × Y)) : 0 ≤ realTransportFunctional c π := by
  rw [realTransportFunctional_apply]
  exact integral_nonneg hc

/-- Monotonicity of the real transport functional in integrable cost functions. -/
theorem realTransportFunctional_mono {c c' : X × Y → ℝ} {π : Measure (X × Y)}
    (hc : Integrable c π) (hc' : Integrable c' π) (h : ∀ z, c z ≤ c' z) :
    realTransportFunctional c π ≤ realTransportFunctional c' π := by
  rw [realTransportFunctional_apply, realTransportFunctional_apply]
  exact integral_mono hc hc' h

/-- Additivity of the real transport functional in the plan when the cost is integrable on both
summands. -/
theorem realTransportFunctional_add_measure {c : X × Y → ℝ} {π₁ π₂ : Measure (X × Y)}
    (h₁ : Integrable c π₁) (h₂ : Integrable c π₂) :
    realTransportFunctional c (π₁ + π₂) =
      realTransportFunctional c π₁ + realTransportFunctional c π₂ := by
  rw [realTransportFunctional_apply, realTransportFunctional_apply, realTransportFunctional_apply,
    integral_add_measure h₁ h₂]

/-- Scaling a plan by an extended nonnegative scalar scales `realTransportFunctional` by its
`.toReal` value. -/
theorem realTransportFunctional_smul_measure (c : X × Y → ℝ) (a : ℝ≥0∞) (π : Measure (X × Y)) :
    realTransportFunctional c (a • π) = a.toReal * realTransportFunctional c π := by
  rw [realTransportFunctional_apply, realTransportFunctional_apply, integral_smul_measure,
    smul_eq_mul]

/-- For a `π`-a.e. nonnegative integrable cost, `ENNReal.ofReal` of the real transport functional
equals the Lebesgue integral of `ENNReal.ofReal ∘ c`. -/
theorem realTransportFunctional_ofReal_eq_lintegral {c : X × Y → ℝ} {π : Measure (X × Y)}
    (hc_int : Integrable c π) (hc_nonneg : ∀ᵐ z ∂π, 0 ≤ c z) :
    ENNReal.ofReal (realTransportFunctional c π) = ∫⁻ z, ENNReal.ofReal (c z) ∂π := by
  rw [realTransportFunctional_apply]
  exact ofReal_integral_eq_lintegral_ofReal hc_int hc_nonneg

/-- For a `π`-a.e. nonnegative integrable cost, the real transport functional equals the `.toReal`
of the Lebesgue integral of `ENNReal.ofReal ∘ c`. -/
theorem realTransportFunctional_eq_toReal_lintegral {c : X × Y → ℝ} {π : Measure (X × Y)}
    (hc_int : Integrable c π) (hc_nonneg : ∀ᵐ z ∂π, 0 ≤ c z) :
    realTransportFunctional c π = (∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal := by
  have hnn : 0 ≤ realTransportFunctional c π := by
    rw [realTransportFunctional_apply]
    exact integral_nonneg_of_ae hc_nonneg
  rw [← realTransportFunctional_ofReal_eq_lintegral hc_int hc_nonneg, ENNReal.toReal_ofReal hnn]

/-- On a finitely supported plan and nonnegative cost, `realTransportFunctional` agrees with the
`.toReal` of the Lebesgue integral of `ENNReal.ofReal ∘ c`. -/
theorem IsFinitelySupported.realTransportFunctional_eq_toReal_lintegral
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {c : X × Y → ℝ} {π : Measure (X × Y)} (hπ : IsFinitelySupported π) (hc : ∀ z, 0 ≤ c z) :
    realTransportFunctional c π = (∫⁻ z, ENNReal.ofReal (c z) ∂π).toReal :=
  Papers.arxiv_2104_13106.realTransportFunctional_eq_toReal_lintegral
    (hπ.integrable c) (ae_of_all _ hc)

/-- On a finitely supported plan, `realTransportFunctional` reduces to a finite sum over its atom
support. -/
theorem IsFinitelySupported.realTransportFunctional_eq_sum
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {π : Measure (X × Y)} (hπ : IsFinitelySupported π) (c : X × Y → ℝ) :
    realTransportFunctional c π = ∑ z ∈ hπ.atomSupportFinset, (π {z}).toReal * c z := by
  rw [realTransportFunctional_apply, hπ.integral_eq_sum c]
  simp only [smul_eq_mul]

end RealTransportFunctional

section RealTransportCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The real-valued **optimal transport cost** between `μ` and `ν` for cost `c : X × Y → ℝ`,
defined as the infimum of `realTransportFunctional c π` over all couplings `π` of `μ` and `ν`. -/
@[expose] def realTransportCost (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) : ℝ :=
  sInf (realTransportFunctional c '' {π : Measure (X × Y) | TauCeti.IsCoupling π μ ν})

/-- Definitional equation for `realTransportCost`. -/
theorem realTransportCost_def (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) :
    realTransportCost c μ ν =
      sInf (realTransportFunctional c '' {π : Measure (X × Y) | TauCeti.IsCoupling π μ ν}) :=
  rfl

/-- Every coupling bounds `realTransportCost` from above when the coupling cost set is bounded
below. -/
theorem realTransportCost_le_realTransportFunctional {c : X × Y → ℝ}
    {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hbdd : BddBelow
      (realTransportFunctional c '' {σ : Measure (X × Y) | TauCeti.IsCoupling σ μ ν}))
    (hπ : TauCeti.IsCoupling π μ ν) :
    realTransportCost c μ ν ≤ realTransportFunctional c π :=
  csInf_le hbdd ⟨π, hπ, rfl⟩

/-- Integral form of `realTransportCost_le_realTransportFunctional`. -/
theorem realTransportCost_le_integral {c : X × Y → ℝ}
    {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    (hbdd : BddBelow
      (realTransportFunctional c '' {σ : Measure (X × Y) | TauCeti.IsCoupling σ μ ν}))
    (hπ : TauCeti.IsCoupling π μ ν) :
    realTransportCost c μ ν ≤ ∫ z, c z ∂π :=
  realTransportCost_le_realTransportFunctional hbdd hπ

/-- For a nonnegative cost `c`, every coupling bounds `realTransportCost c μ ν` from above. -/
theorem realTransportCost_le_of_nonneg {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ ν) :
    realTransportCost c μ ν ≤ realTransportFunctional c π := by
  refine realTransportCost_le_realTransportFunctional ⟨0, ?_⟩ hπ
  rintro _ ⟨σ, _, rfl⟩
  exact realTransportFunctional_nonneg hc σ

/-- A lower bound on `realTransportFunctional c π` across all couplings bounds `realTransportCost`
from below, provided at least one coupling exists. -/
theorem le_realTransportCost {c : X × Y → ℝ} {μ : Measure X} {ν : Measure Y} {a : ℝ}
    (hcoup : ∃ π : Measure (X × Y), TauCeti.IsCoupling π μ ν)
    (h : ∀ π : Measure (X × Y), TauCeti.IsCoupling π μ ν → a ≤ realTransportFunctional c π) :
    a ≤ realTransportCost c μ ν := by
  obtain ⟨π₀, hπ₀⟩ := hcoup
  refine le_csInf ⟨realTransportFunctional c π₀, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact h π hπ

/-- Nonnegative costs have nonnegative `realTransportCost`. -/
theorem realTransportCost_nonneg {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    (μ : Measure X) (ν : Measure Y) :
    0 ≤ realTransportCost c μ ν := by
  rw [realTransportCost_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨π, _, rfl⟩
  exact realTransportFunctional_nonneg hc π

/-- When no coupling exists between `μ` and `ν`, the real infimum defaults to `0`. -/
theorem realTransportCost_eq_zero_of_not_exists_isCoupling {μ : Measure X} {ν : Measure Y}
    (h : ¬ ∃ π : Measure (X × Y), TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ) :
    realTransportCost c μ ν = 0 := by
  have hempty :
      (realTransportFunctional c '' {π : Measure (X × Y) | TauCeti.IsCoupling π μ ν}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro π hπ _
    exact h ⟨π, hπ⟩
  rw [realTransportCost_def, hempty, Real.sInf_empty]

/-- Swapping the two marginals pulls back the cost along `Prod.swap` in `realTransportCost`. -/
theorem realTransportCost_comp_swap (c : X × Y → ℝ) (μ : Measure X) (ν : Measure Y) :
    realTransportCost (fun z : Y × X ↦ c z.swap) ν μ = realTransportCost c μ ν := by
  have himg :
      (realTransportFunctional (fun z : Y × X ↦ c z.swap) ''
          {σ : Measure (Y × X) | TauCeti.IsCoupling σ ν μ}) =
        (realTransportFunctional c '' {π : Measure (X × Y) | TauCeti.IsCoupling π μ ν}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, realTransportFunctional_apply]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ.map Prod.swap, ?_, ?_⟩
      · simpa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq] using hσ.swap
      · exact integral_map_equiv (MeasurableEquiv.prodComm : Y × X ≃ᵐ X × Y) c
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨π.map Prod.swap, hπ.swap, ?_⟩
      exact integral_map_equiv (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)
        (fun z : Y × X ↦ c z.swap)
  rw [realTransportCost_def, realTransportCost_def, himg]

/-- Symmetry of `realTransportCost` for a symmetric cost on `X × X`. -/
theorem realTransportCost_comm {c : X × X → ℝ} (hsymm : ∀ x y, c (x, y) = c (y, x))
    (μ ν : Measure X) :
    realTransportCost c μ ν = realTransportCost c ν μ := by
  have h : (fun z : X × X ↦ c z.swap) = c := funext fun z ↦ hsymm z.2 z.1
  rw [← realTransportCost_comp_swap c μ ν, h]

/-- The real transport cost between two Dirac measures is the pointwise cost. -/
@[simp]
theorem realTransportCost_dirac_dirac [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ) (x : X) (y : Y) :
    realTransportCost c (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  have himg :
      (realTransportFunctional c ''
          {π : Measure (X × Y) | TauCeti.IsCoupling π (Measure.dirac x) (Measure.dirac y)}) =
        {c (x, y)} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      rw [hπ.eq_dirac, realTransportFunctional_dirac]
    · rintro rfl
      exact ⟨Measure.dirac (x, y), TauCeti.isCoupling_dirac_dirac x y,
        realTransportFunctional_dirac c x y⟩
  rw [realTransportCost_def, himg, csInf_singleton]

/-- A real-optimal coupling attains `realTransportCost`. -/
theorem IsRealOptimalCoupling.realTransportCost_eq {c : X × Y → ℝ} {π : Measure (X × Y)}
    {μ : Measure X} {ν : Measure Y} (hπ : IsRealOptimalCoupling c π μ ν) :
    realTransportCost c μ ν = realTransportFunctional c π := by
  refine le_antisymm ?_ (le_realTransportCost ⟨π, hπ.isCoupling⟩ fun σ hσ ↦ hπ.integral_le hσ)
  refine realTransportCost_le_realTransportFunctional ?_ hπ.isCoupling
  refine ⟨realTransportFunctional c π, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact hπ.integral_le hσ

/-- Bridge from `realTransportCost` to `TauCeti.transportCost` for nonnegative costs that are
integrable on every coupling. -/
theorem transportCost_ofReal_eq_ofReal_realTransportCost {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    {μ : Measure X} {ν : Measure Y}
    (hcoup : ∃ π : Measure (X × Y), TauCeti.IsCoupling π μ ν)
    (hint : ∀ π : Measure (X × Y), TauCeti.IsCoupling π μ ν → Integrable c π) :
    TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν =
      ENNReal.ofReal (realTransportCost c μ ν) := by
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · obtain ⟨π₀, hπ₀⟩ := hcoup
    have hfin : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (TauCeti.transportCost_le_lintegral hπ₀ _)
      rw [← realTransportFunctional_ofReal_eq_lintegral (hint π₀ hπ₀) (ae_of_all _ hc)]
      exact ENNReal.ofReal_ne_top
    have hle_real :
        (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal ≤
          realTransportCost c μ ν := by
      refine le_realTransportCost ⟨π₀, hπ₀⟩ fun π hπ ↦ ?_
      rw [realTransportFunctional_eq_toReal_lintegral (hint π hπ) (ae_of_all _ hc)]
      refine ENNReal.toReal_mono ?_ (TauCeti.transportCost_le_lintegral hπ _)
      rw [← realTransportFunctional_ofReal_eq_lintegral (hint π hπ) (ae_of_all _ hc)]
      exact ENNReal.ofReal_ne_top
    calc
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν
          = ENNReal.ofReal (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal :=
            (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (realTransportCost c μ ν) := ENNReal.ofReal_le_ofReal hle_real
  · rw [← realTransportFunctional_ofReal_eq_lintegral (hint π hπ) (ae_of_all _ hc)]
    exact ENNReal.ofReal_le_ofReal (realTransportCost_le_of_nonneg hc hπ)

/-- Real-valued equality between `realTransportCost` and
`(TauCeti.transportCost (ENNReal.ofReal ∘ c) μ ν).toReal` when `c` is nonnegative and integrable
on every coupling. -/
theorem realTransportCost_eq_toReal_transportCost_ofReal {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z)
    {μ : Measure X} {ν : Measure Y}
    (hint : ∀ π : Measure (X × Y), TauCeti.IsCoupling π μ ν → Integrable c π) :
    realTransportCost c μ ν =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal := by
  by_cases hcoup : ∃ π : Measure (X × Y), TauCeti.IsCoupling π μ ν
  · rw [transportCost_ofReal_eq_ofReal_realTransportCost hc hcoup hint,
      ENNReal.toReal_ofReal (realTransportCost_nonneg hc μ ν)]
  · rw [realTransportCost_eq_zero_of_not_exists_isCoupling hcoup c,
      TauCeti.transportCost_eq_top_of_not_exists_isCoupling hcoup _, ENNReal.toReal_top]

/-- For finitely supported equal-mass marginals and a nonnegative cost, `TauCeti.transportCost` of
`ENNReal.ofReal ∘ c` equals `ENNReal.ofReal (realTransportCost c μ ν)`. -/
theorem IsFinitelySupported.transportCost_ofReal_eq
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hmass : μ Set.univ = ν Set.univ) :
    TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν =
      ENNReal.ofReal (realTransportCost c μ ν) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact transportCost_ofReal_eq_ofReal_realTransportCost hc
    (TauCeti.exists_isCoupling_iff.mpr hmass)
    fun _ hπ ↦ (hμ.isFinitelySupported_coupling hν hπ).integrable c

/-- For finitely supported marginals and a nonnegative cost, `realTransportCost` equals the
`.toReal` of `TauCeti.transportCost (ENNReal.ofReal ∘ c) μ ν`. -/
theorem IsFinitelySupported.realTransportCost_eq_toReal_transportCost
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) :
    realTransportCost c μ ν =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν).toReal :=
  realTransportCost_eq_toReal_transportCost_ofReal hc
    fun _ hπ ↦ (hμ.isFinitelySupported_coupling hν hπ).integrable c

section Existence

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]

/-- On Polish Borel spaces, any lower-semicontinuous cost `c : X × Y → ℝ` induces an optimal
coupling for the nonnegative extended cost `ENNReal.ofReal ∘ c` between equal-mass finite
measures. -/
theorem exists_isOptimalCoupling_ofReal_of_lowerSemicontinuous {c : X × Y → ℝ}
    (hc : LowerSemicontinuous c) {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν :=
  (TauCeti.exists_isOptimalCoupling_iff
    (ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)).2 hmass

/-- On Polish Borel spaces, a nonnegative lower-semicontinuous cost `c : X × Y → ℝ` that is
integrable on every coupling admits a real-optimal coupling between equal-mass finite measures. -/
theorem exists_isRealOptimalCoupling_of_lowerSemicontinuous {c : X × Y → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_lsc : LowerSemicontinuous c)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ)
    (hint : ∀ π : Measure (X × Y), TauCeti.IsCoupling π μ ν → Integrable c π) :
    ∃ π : Measure (X × Y), IsRealOptimalCoupling c π μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling_ofReal_of_lowerSemicontinuous hc_lsc hmass
  refine ⟨π, (isRealOptimalCoupling_iff c π μ ν).2 ⟨hπ.toIsCoupling, fun σ hσ ↦ ?_⟩⟩
  have hle := hπ.lintegral_le hσ
  rw [← realTransportFunctional_ofReal_eq_lintegral (hint π hπ.toIsCoupling)
      (ae_of_all _ hc_nonneg),
    ← realTransportFunctional_ofReal_eq_lintegral (hint σ hσ) (ae_of_all _ hc_nonneg),
    ENNReal.ofReal_le_ofReal_iff (realTransportFunctional_nonneg hc_nonneg σ)] at hle
  exact hle

/-- On Polish Borel spaces, a nonnegative bounded-above lower-semicontinuous cost admits a
real-optimal coupling between equal-mass finite measures. -/
theorem exists_isRealOptimalCoupling_of_lowerSemicontinuous_bddAbove {c : X × Y → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_lsc : LowerSemicontinuous c)
    {M : ℝ} (hM : ∀ z, c z ≤ M) {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), IsRealOptimalCoupling c π μ ν := by
  refine exists_isRealOptimalCoupling_of_lowerSemicontinuous hc_nonneg hc_lsc hmass
    fun π hπ ↦ ?_
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  refine Integrable.of_bound hc_lsc.measurable.aestronglyMeasurable (max M 0)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hc_nonneg z)]
  exact (hM z).trans (le_max_left M 0)

/-- On compact Polish Borel spaces, any nonnegative continuous cost admits a real-optimal coupling
between equal-mass finite measures. -/
theorem exists_isRealOptimalCoupling_of_continuous_of_compact
    [CompactSpace X] [CompactSpace Y] {c : X × Y → ℝ}
    (hc_nonneg : ∀ z, 0 ≤ c z) (hc_cont : Continuous c)
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), IsRealOptimalCoupling c π μ ν := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hc_cont).bddAbove
  exact exists_isRealOptimalCoupling_of_lowerSemicontinuous_bddAbove hc_nonneg
    hc_cont.lowerSemicontinuous (fun z ↦ hM ⟨z, Set.mem_univ z, rfl⟩) hmass

end Existence

/-- Every finitely supported pair of equal-mass measures admits a real-optimal coupling attaining
`realTransportCost`. -/
theorem exists_isRealOptimalCoupling_realTransportCost_eq
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ) {μ : Measure X} {ν : Measure Y}
    (hμ : IsFinitelySupported μ) (hν : IsFinitelySupported ν) (hmass : μ Set.univ = ν Set.univ) :
    ∃ π : Measure (X × Y), IsRealOptimalCoupling c π μ ν ∧
      realTransportCost c μ ν = realTransportFunctional c π := by
  obtain ⟨π, hπ⟩ := exists_isRealOptimalCoupling c hμ hν hmass
  exact ⟨π, hπ, hπ.realTransportCost_eq⟩

end RealTransportCost

/-! ### 2. `p`-Wasserstein distance bridges -/

section WassersteinBridge

/-- For `0 < p`, `TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p` equals the primal transport
cost `TauCeti.transportCost (fun z ↦ edist z.1 z.2 ^ p) μ ν`. -/
theorem wassersteinEDist_ofReal_rpow_eq_transportCost
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ ν : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν := by
  have h := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := X) measurable_edist
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top μ ν
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- Root form of `wassersteinEDist_ofReal_rpow_eq_transportCost`, expressing `W_p(μ, ν)` as the
`(1 / p)`-power of `TauCeti.transportCost (edist ^ p) μ ν`. -/
theorem wassersteinEDist_ofReal_eq_transportCost_rpow
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ ν : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ ν ^ (1 / p) := by
  have h := TauCeti.wassersteinEDist_eq_transportCost_rpow (X := X) measurable_edist
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top μ ν
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- On a second-countable pseudometric space with open sets measurable, `W_p(μ, ν) ^ p` is the
infimum of `∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂π` over all couplings `π` of `μ` and `ν`. -/
theorem wassersteinEDist_ofReal_rpow_eq_iInf_lintegral_dist_rpow
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ ν : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
      ⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z : X × X, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂π := by
  rw [wassersteinEDist_ofReal_rpow_eq_transportCost hp μ ν, TauCeti.transportCost_def]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]

/-- Root form of `wassersteinEDist_ofReal_rpow_eq_iInf_lintegral_dist_rpow`. -/
theorem wassersteinEDist_ofReal_eq_iInf_lintegral_dist_rpow
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (μ ν : Measure X) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν =
      (⨅ (π : Measure (X × X)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z : X × X, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂π) ^ (1 / p) := by
  rw [← wassersteinEDist_ofReal_rpow_eq_iInf_lintegral_dist_rpow hp μ ν, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- On a second-countable pseudometric space with open sets measurable, if two finite measures
have finite `p`-moments (`0 < p`), then `(x, y) ↦ dist x y ^ p` is integrable against every
coupling of `μ` and `ν`. -/
theorem integrable_dist_rpow_of_hasFiniteMoment
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν) :
    Integrable (fun z : X × X ↦ dist z.1 z.2 ^ p) π := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  obtain ⟨x₀, _⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  let K : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹
  have hK_top : K ≠ ⊤ := (ENNReal.LpAddConst_lt_top _).ne
  have hmeas_ed : Measurable (fun z : X × X ↦ edist z.1 z.2) := measurable_edist
  have hmeas_dist : Measurable (fun z : X × X ↦ dist z.1 z.2 ^ p) := by
    have hdR : Measurable (fun z : X × X ↦ dist z.1 z.2) := by
      simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hmeas_ed.ennreal_toReal
    fun_prop
  refine ⟨hmeas_dist.aestronglyMeasurable, ?_⟩
  have heq :
      (∫⁻ z : X × X, ‖dist z.1 z.2 ^ p‖ₑ ∂π) =
        ∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg dist_nonneg p), edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  rw [HasFiniteIntegral, heq]
  have hbound : ∀ z : X × X, edist z.1 z.2 ^ p ≤ K * edist x₀ z.1 ^ p + K * edist x₀ z.2 ^ p :=
    fun z ↦ TauCeti.edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow hp.le x₀ z.1 z.2
  have hm1 : Measurable (fun x : X ↦ K * edist x₀ x ^ p) :=
    (measurable_const.mul (measurable_edist_right.pow_const p))
  have hfst : ∫⁻ z : X × X, K * edist x₀ z.1 ^ p ∂π = ∫⁻ x : X, K * edist x₀ x ^ p ∂μ :=
    hπ.lintegral_comp_fst hm1.aemeasurable
  have hsnd : ∫⁻ z : X × X, K * edist x₀ z.2 ^ p ∂π = ∫⁻ y : X, K * edist x₀ y ^ p ∂ν :=
    hπ.lintegral_comp_snd hm1.aemeasurable
  have hl1 : ∫⁻ x : X, K * edist x₀ x ^ p ∂μ ≠ ⊤ := by
    simpa only [hp_real] using hμ.lintegral_const_mul_edist_rpow_ne_top hp0 hp_top x₀ hK_top
  have hl2 : ∫⁻ y : X, K * edist x₀ y ^ p ∂ν ≠ ⊤ := by
    simpa only [hp_real] using hν.lintegral_const_mul_edist_rpow_ne_top hp0 hp_top x₀ hK_top
  calc
    ∫⁻ z : X × X, edist z.1 z.2 ^ p ∂π
        ≤ ∫⁻ z : X × X, (K * edist x₀ z.1 ^ p + K * edist x₀ z.2 ^ p) ∂π :=
          lintegral_mono hbound
    _ = (∫⁻ z : X × X, K * edist x₀ z.1 ^ p ∂π) + ∫⁻ z : X × X, K * edist x₀ z.2 ^ p ∂π :=
          lintegral_add_left (hm1.comp measurable_fst) _
    _ = (∫⁻ x : X, K * edist x₀ x ^ p ∂μ) + ∫⁻ y : X, K * edist x₀ y ^ p ∂ν := by
          rw [hfst, hsnd]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hl1.lt_top, hl2.lt_top⟩

/-- For probability measures with finite `p`-moments (`0 < p`), `W_p(μ, ν) ^ p` equals
`ENNReal.ofReal` of `realTransportCost (fun z ↦ dist z.1 z.2 ^ p) μ ν`. -/
theorem wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
      ENNReal.ofReal (realTransportCost (fun z : X × X ↦ dist z.1 z.2 ^ p) μ ν) := by
  rw [wassersteinEDist_ofReal_rpow_eq_transportCost hp μ ν]
  have heq :
      (fun z : X × X ↦ edist z.1 z.2 ^ p) =
        fun z : X × X ↦ ENNReal.ofReal (dist z.1 z.2 ^ p) := by
    funext z
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  rw [heq]
  exact transportCost_ofReal_eq_ofReal_realTransportCost
    (fun z ↦ Real.rpow_nonneg dist_nonneg p) ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
    fun _ hπ ↦ integrable_dist_rpow_of_hasFiniteMoment hp hμ hν hπ

/-- Real-valued power identity `(W_p(μ, ν).toReal) ^ p = realTransportCost (dist ^ p) μ ν` for
probability measures with finite `p`-moments (`0 < p`). -/
theorem wassersteinEDist_ofReal_toReal_rpow_eq_realTransportCost
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p =
      realTransportCost (fun z : X × X ↦ dist z.1 z.2 ^ p) μ ν := by
  have h := congrArg ENNReal.toReal
    (wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost hp μ ν hμ hν)
  rw [← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal
      (realTransportCost_nonneg (fun z ↦ Real.rpow_nonneg dist_nonneg p) μ ν)] at h
  exact h

/-- On a Polish metric space, probability measures with finite `p`-moments (`0 < p`) admit a
real-optimal coupling for `dist ^ p` whose transport functional equals `W_p(μ, ν).toReal ^ p`. -/
theorem exists_isRealOptimalCoupling_dist_rpow
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} (hp : 0 < p) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    ∃ π : Measure (X × X), IsRealOptimalCoupling (fun z : X × X ↦ dist z.1 z.2 ^ p) π μ ν ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p =
        ENNReal.ofReal (realTransportFunctional (fun z : X × X ↦ dist z.1 z.2 ^ p) π) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨π, hπc, hπval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0 hp_top μ ν
    ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hopt := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist hp0 hp_top).2 ⟨hπc, hπval⟩
  have hreal_opt : IsRealOptimalCoupling (fun z : X × X ↦ dist z.1 z.2 ^ p) π μ ν := by
    refine (isRealOptimalCoupling_iff _ π μ ν).2 ⟨hπc, fun σ hσ ↦ ?_⟩
    have h1 := integrable_dist_rpow_of_hasFiniteMoment hp hμ hν hπc
    have h2 := integrable_dist_rpow_of_hasFiniteMoment hp hμ hν hσ
    have hle : ∫⁻ z : X × X, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂π ≤
        ∫⁻ z : X × X, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂σ := by
      have hopt_le := hopt.lintegral_le hσ
      simp only [ENNReal.toReal_ofReal hp.le, edist_dist,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le] at hopt_le
      exact hopt_le
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ ↦ by positivity),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)] at hle
    exact hle
  refine ⟨π, hreal_opt, ?_⟩
  rw [← hreal_opt.realTransportCost_eq]
  exact wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost hp μ ν hμ hν

/-- At `p = 1` (Kantorovich–Rubinstein distance), for probability measures with finite first moments
on a second-countable pseudometric space with open sets measurable, `W₁(μ, ν)` equals
`ENNReal.ofReal (realTransportCost (fun z ↦ dist z.1 z.2) μ ν)`. -/
theorem wassersteinEDist_one_eq_realTransportCost
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ENNReal.ofReal (realTransportCost (fun z : X × X ↦ dist z.1 z.2) μ ν) := by
  simpa only [ENNReal.ofReal_one, ENNReal.rpow_one, Real.rpow_one] using
    wassersteinEDist_ofReal_rpow_eq_ofReal_realTransportCost one_pos μ ν
      (by simpa using hμ) (by simpa using hν)

end WassersteinBridge

/-! ### 3. Supremal (`W^{(∞)}_c`) optimal transport API -/

/-- For an `ℝ≥0∞`-valued function, `eLpNormEssSup` coincides with `essSup`. -/
theorem eLpNormEssSup_ennreal_eq_essSup {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (ρ : Measure α) :
    eLpNormEssSup f ρ = essSup f ρ := by
  simp only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self]

section SupTransportCostAPI

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c c' : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} {r : ℝ≥0∞}

/-- Characterization of `MeasureTheory.supTransportCost` as the infimum of `eLpNormEssSup c π`
over all couplings `π` of `μ` and `ν`. -/
theorem supTransportCost_eq_iInf_eLpNormEssSup (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    supTransportCost c μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), eLpNormEssSup c π := by
  rw [supTransportCost_def]
  exact iInf_congr fun π ↦ iInf_congr fun _ ↦ (eLpNormEssSup_ennreal_eq_essSup c π).symm

/-- Every coupling bounds `MeasureTheory.supTransportCost` from above by `eLpNormEssSup c π`. -/
theorem supTransportCost_le_eLpNormEssSup (hπ : TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ≥0∞) :
    supTransportCost c μ ν ≤ eLpNormEssSup c π := by
  rw [eLpNormEssSup_ennreal_eq_essSup]
  exact supTransportCost_le_essSup hπ c

/-- Every coupling bounds `MeasureTheory.supTransportCost` from above by `eLpNorm c ∞ π`. -/
theorem supTransportCost_le_eLpNorm_top (hπ : TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ≥0∞) :
    supTransportCost c μ ν ≤ eLpNorm c ∞ π :=
  (supTransportCost_le_eLpNormEssSup hπ c).trans eLpNormEssSup_le_eLpNorm_top

/-- If some coupling satisfies `c z ≤ r` almost everywhere, then `supTransportCost c μ ν ≤ r`. -/
theorem supTransportCost_le_of_ae_le (hπ : TauCeti.IsCoupling π μ ν) (hr : ∀ᵐ z ∂π, c z ≤ r) :
    supTransportCost c μ ν ≤ r :=
  (supTransportCost_le_essSup hπ c).trans (essSup_le_of_ae_le r hr)

/-- Measures admitting no coupling have `supTransportCost` equal to `∞`. -/
theorem supTransportCost_eq_top_of_not_exists_isCoupling
    (h : ¬ ∃ π : Measure (X × Y), TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ≥0∞) :
    supTransportCost c μ ν = ⊤ :=
  eq_top_iff.2 <| le_supTransportCost fun π hπ ↦ absurd ⟨π, hπ⟩ h

/-- Measures of different total mass have `supTransportCost` equal to `∞`. -/
theorem supTransportCost_eq_top_of_measure_univ_ne (h : μ Set.univ ≠ ν Set.univ)
    (c : X × Y → ℝ≥0∞) :
    supTransportCost c μ ν = ⊤ :=
  supTransportCost_eq_top_of_not_exists_isCoupling (fun ⟨_, hπ⟩ ↦ h hπ.measure_univ_eq) c

/-- Two costs agreeing almost everywhere with respect to every coupling have equal
`supTransportCost`. -/
theorem supTransportCost_congr (h : ∀ π, TauCeti.IsCoupling π μ ν → c =ᵐ[π] c') :
    supTransportCost c μ ν = supTransportCost c' μ ν :=
  le_antisymm
    (le_supTransportCost fun π hπ ↦
      (supTransportCost_le_essSup hπ c).trans_eq (essSup_congr_ae (h π hπ)))
    (le_supTransportCost fun π hπ ↦
      (supTransportCost_le_essSup hπ c').trans_eq (essSup_congr_ae (h π hπ).symm))

/-- A Dirac source has a unique coupling with any probability target `ν`, so
`supTransportCost c (Measure.dirac x) ν` equals `essSup (fun y ↦ c (x, y)) ν`. -/
theorem supTransportCost_dirac_left [MeasurableSingletonClass X]
    [IsProbabilityMeasure ν] (c : X × Y → ℝ≥0∞) (x : X) :
    supTransportCost c (Measure.dirac x) ν = essSup (fun y ↦ c (x, y)) ν := by
  have hess : essSup c (ν.map (Prod.mk x)) = essSup (fun y ↦ c (x, y)) ν :=
    (measurableEmbedding_prodMk_left x).essSup_map_measure
  refine le_antisymm ?_ (le_supTransportCost fun π hπ ↦ ?_)
  · exact hess ▸ supTransportCost_le_essSup (TauCeti.isCoupling_map_prodMk x ν) c
  · rw [hπ.eq_map_prodMk, hess]

/-- A Dirac target has a unique coupling with any probability source `μ`, so
`supTransportCost c μ (Measure.dirac y)` equals `essSup (fun x ↦ c (x, y)) μ`. -/
theorem supTransportCost_dirac_right [MeasurableSingletonClass Y]
    [IsProbabilityMeasure μ] (c : X × Y → ℝ≥0∞) (y : Y) :
    supTransportCost c μ (Measure.dirac y) = essSup (fun x ↦ c (x, y)) μ := by
  rw [← supTransportCost_comp_swap c μ (Measure.dirac y)]
  exact supTransportCost_dirac_left (c ∘ Prod.swap) y

/-- The supremal transport cost between two Dirac measures is the pointwise cost. -/
theorem supTransportCost_dirac_dirac [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ≥0∞) (x : X) (y : Y) :
    supTransportCost c (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  rw [supTransportCost_dirac_left c x, essSup_dirac]

end SupTransportCostAPI

/-- When the extended distance is jointly measurable, `MeasureTheory.supTransportCost` for `edist`
coincides with `TauCeti.wassersteinEDist ∞`. -/
theorem supTransportCost_eq_wassersteinEDist_top {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) :
    supTransportCost (fun z : X × X ↦ edist z.1 z.2) μ ν = TauCeti.wassersteinEDist ∞ μ ν := by
  rw [TauCeti.wassersteinEDist_top hd μ ν, supTransportCost_eq_iInf_eLpNormEssSup]

/-! ### 4. Bouchitté–Jimenez–Mahadevan estimate and discrete counterexample -/

section BouchitteTheorem

/-- **Bouchitté–Jimenez–Mahadevan $L^\infty$–$L^p$ Wasserstein estimate** on bounded connected
open Lipschitz domains `Ω ⊆ EuclideanSpace ℝ (Fin n)`: for every `p > 1`, there exists
`C ∈ (0, ∞)` depending only on `n`, `Ω`, and `p` such that for all probability measures
`μ = volume.withDensity f` supported in `Ω` and `ν` supported in `closure Ω`,
`W_∞(μ, ν) ^ (p + n) ≤ C * essSup_Ω (f⁻¹) * W_p(μ, ν) ^ p`. -/
theorem bouchitte_wasserstein_estimate
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p :=
  MeasureTheory.wassersteinEDist_top_rpow_le_euclidean hΩ_open hΩ_bdd hΩ_conn hΩ_lip hp

/-- Radon–Nikodym formulation of `bouchitte_wasserstein_estimate` for absolutely continuous
probability measures `μ ≪ volume` concentrated on `Ω`. -/
theorem bouchitte_wasserstein_estimate_of_absolutelyContinuous
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ ≪ volume → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (μ.rnDeriv volume x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  simpa only [finrank_euclideanSpace_fin] using
    MeasureTheory.wassersteinEDist_top_rpow_le_of_absolutelyContinuous_hasLipschitzBoundary
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hΩ_open hΩ_bdd hΩ_conn hΩ_lip hp

/-- Specialization of `bouchitte_wasserstein_estimate` to bounded connected domains satisfying
`Set.IsLipschitzDomain Ω E` in `EuclideanSpace ℝ (Fin n)`. -/
theorem bouchitte_wasserstein_estimate_of_isLipschitzDomain
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.IsLipschitzDomain E)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  simpa only [finrank_euclideanSpace_fin] using
    MeasureTheory.wassersteinEDist_top_rpow_le_of_isLipschitzDomain
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hΩ hΩ_bdd hΩ_conn hp

/-- Specialization of `bouchitte_wasserstein_estimate` to connected
`MeasureTheory.IsBoundedLipschitzDomain` subsets of `EuclideanSpace ℝ (Fin n)`. -/
theorem bouchitte_wasserstein_estimate_of_isBoundedLipschitzDomain
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p :=
  MeasureTheory.wassersteinEDist_top_rpow_le_of_isBoundedLipschitzDomain hΩ hΩ_conn hp

/-- Supremal-transport formulation of `bouchitte_wasserstein_estimate` in terms of
`MeasureTheory.supTransportCost`. -/
theorem bouchitte_supTransportCost_estimate
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          supTransportCost (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            edist z.1 z.2) μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  simpa only [supTransportCost_eq_wassersteinEDist_top measurable_edist] using
    bouchitte_wasserstein_estimate hΩ_open hΩ_bdd hΩ_conn hΩ_lip hp

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying all hypotheses of
`bouchitte_wasserstein_estimate` with `Ω = Metric.ball 0 1`, uniform probability density on `Ω`,
target `Measure.dirac 0`, and `p = 2`. -/
theorem exists_bouchitte_estimate_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := Ω.indicator (fun _ ↦ (volume Ω)⁻¹)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity f
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      EuclideanGeometry.HasLipschitzBoundary Ω ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ = volume.withDensity f ∧ μ Ωᶜ = 0 ∧ ν (closure Ω)ᶜ = 0 ∧
      essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) < ⊤ ∧
      0 < TauCeti.wassersteinEDist ∞ μ ν ∧
      ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
        TauCeti.wassersteinEDist ∞ μ ν ^ ((2 : ℝ) + ((2 : ℕ) : ℝ)) ≤
          C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
            TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν ^ (2 : ℝ) :=
  MeasureTheory.exists_bouchitteEstimate_witness_euclideanSpace_fin_two

end BouchitteTheorem

section Example1

/-- The symmetric two-point measure `μ = (1/2) δ_0 + (1/2) δ_1` on `ℝ`. -/
@[expose] def muEx1 : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- The perturbed two-point measure `ν_ε = ((1-ε)/2) δ_0 + ((1+ε)/2) δ_1` on `ℝ`. -/
@[expose] def nuEx1 (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac 0 +
    ENNReal.ofReal ((1 + ε) / 2) • Measure.dirac 1

/-- Definitional equation for `muEx1`. -/
theorem muEx1_def :
    muEx1 = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 :=
  rfl

/-- Definitional equation for `nuEx1`. -/
theorem nuEx1_def (ε : ℝ) :
    nuEx1 ε =
      ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac 0 +
        ENNReal.ofReal ((1 + ε) / 2) • Measure.dirac 1 :=
  rfl

/-- `muEx1` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_muEx1 : IsProbabilityMeasure muEx1 := by
  refine ⟨?_⟩
  rw [muEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- For `ε ∈ [-1, 1]`, `nuEx1 ε` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (nuEx1 ε) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ (1 - ε) / 2 := by linarith [hε.2]
  have h2 : 0 ≤ (1 + ε) / 2 := by linarith [hε.1]
  rw [nuEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h1 h2]
  have hsum : (1 - ε) / 2 + (1 + ε) / 2 = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- `muEx1` is finitely supported. -/
theorem isFinitelySupported_muEx1 : IsFinitelySupported muEx1 := by
  rw [muEx1_def]
  exact ((isFinitelySupported_dirac 0).smul (by simp)).add
    ((isFinitelySupported_dirac 1).smul (by simp))

/-- `nuEx1 ε` is finitely supported. -/
theorem isFinitelySupported_nuEx1 (ε : ℝ) : IsFinitelySupported (nuEx1 ε) := by
  rw [nuEx1_def]
  exact ((isFinitelySupported_dirac 0).smul ENNReal.ofReal_ne_top).add
    ((isFinitelySupported_dirac 1).smul ENNReal.ofReal_ne_top)

private lemma ofReal_half_eq_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

private def piEx1 (ε : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    ENNReal.ofReal (ε / 2) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (1 : ℝ))

private lemma isCoupling_piEx1 {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsCoupling (piEx1 ε) muEx1 (nuEx1 ε) := by
  have h0 : 0 ≤ ε := hε.1
  have h1 : ε ≤ 1 := hε.2
  have hsub : 0 ≤ (1 - ε) / 2 := by linarith
  have he2 : 0 ≤ ε / 2 := by linarith
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      ENNReal.ofReal (ε / 2) • Measure.dirac ((0 : ℝ), (1 : ℝ))) :=
    ⟨by simp [ENNReal.add_lt_top]⟩
  have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (1 : ℝ))) :=
    ⟨by simp⟩
  have hfin00 : IsFiniteMeasure (ENNReal.ofReal ((1 - ε) / 2) • Measure.dirac ((0 : ℝ), (0 : ℝ))) :=
    ⟨by simp⟩
  have hfin01 : IsFiniteMeasure (ENNReal.ofReal (ε / 2) • Measure.dirac ((0 : ℝ), (1 : ℝ))) :=
    ⟨by simp⟩
  constructor
  · rw [piEx1, Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, ← add_smul, ← ENNReal.ofReal_add hsub he2]
    have hsum : (1 - ε) / 2 + ε / 2 = 1 / 2 := by ring
    rw [hsum, ofReal_half_eq_half]
    rfl
  · rw [piEx1, Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, add_assoc, ← add_smul, ← ofReal_half_eq_half,
      ← ENNReal.ofReal_add he2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : ε / 2 + 1 / 2 = (1 + ε) / 2 := by ring
    rw [hsum]
    rfl

private lemma singleton_zero_one_ge_of_isCoupling {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π muEx1 (nuEx1 ε)) :
    ENNReal.ofReal (ε / 2) ≤ π {((0 : ℝ), (1 : ℝ))} := by
  have hpair_eq : ({(0 : ℝ)} ×ˢ ({(0 : ℝ), 1} : Set ℝ)) =
      ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ∪ {((0 : ℝ), (1 : ℝ))} := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_union,
      Prod.mk.injEq]
    tauto
  have hdisj : Disjoint ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) {((0 : ℝ), (1 : ℝ))} := by
    simp
  have hnu_compl : nuEx1 ε ({(0 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
    rw [nuEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
    simp
  have hdiff_null : π (({(0 : ℝ)} ×ˢ Set.univ) \ ({(0 : ℝ)} ×ˢ ({(0 : ℝ), 1} : Set ℝ))) = 0 :=
    measure_mono_null (t := Set.univ ×ˢ ({(0 : ℝ), 1} : Set ℝ)ᶜ)
      (fun z hz ↦ ⟨Set.mem_univ z.1, fun hmem ↦ hz.2 ⟨hz.1.1, hmem⟩⟩)
      (by rw [hπ.measure_univ_prod (by measurability), hnu_compl])
  have hprod_eq : π ({(0 : ℝ)} ×ˢ ({(0 : ℝ), 1} : Set ℝ)) = π ({(0 : ℝ)} ×ˢ Set.univ) :=
    measure_eq_measure_of_null_sdiff (Set.prod_mono Subset.rfl (Set.subset_univ _)) hdiff_null
  have hmu0 : muEx1 {(0 : ℝ)} = 1 / 2 := by
    rw [muEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  have hsum_pi : π {((0 : ℝ), (0 : ℝ))} + π {((0 : ℝ), (1 : ℝ))} = 1 / 2 := by
    rw [← measure_union hdisj (measurableSet_singleton _), ← hpair_eq, hprod_eq,
      hπ.measure_prod_univ (measurableSet_singleton 0), hmu0]
  have h00_le : π {((0 : ℝ), (0 : ℝ))} ≤ ENNReal.ofReal ((1 - ε) / 2) := by
    have hnu0 : nuEx1 ε {(0 : ℝ)} = ENNReal.ofReal ((1 - ε) / 2) := by
      rw [nuEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    calc
      π {((0 : ℝ), (0 : ℝ))} ≤ π (Set.univ ×ˢ {(0 : ℝ)}) :=
        measure_mono (Set.singleton_subset_iff.2 ⟨Set.mem_univ 0, rfl⟩)
      _ = nuEx1 ε {(0 : ℝ)} := hπ.measure_univ_prod (measurableSet_singleton 0)
      _ = ENNReal.ofReal ((1 - ε) / 2) := hnu0
  have hhalf_eq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal ((1 - ε) / 2) = 1 / 2 := by
    rw [← ENNReal.ofReal_add (by linarith [hε.1]) (by linarith [hε.2])]
    have hsum : ε / 2 + (1 - ε) / 2 = 1 / 2 := by ring
    rw [hsum, ofReal_half_eq_half]
  have hle_sum :
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal ((1 - ε) / 2) ≤
        π {((0 : ℝ), (1 : ℝ))} + ENNReal.ofReal ((1 - ε) / 2) := by
    rw [hhalf_eq, ← hsum_pi, add_comm (π {((0 : ℝ), (0 : ℝ))})]
    gcongr
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle_sum

private lemma ae_mem_pair_of_isCoupling {ε : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π muEx1 (nuEx1 ε)) :
    ∀ᵐ z ∂π, z ∈ ({(0 : ℝ), 1} : Set ℝ) ×ˢ ({(0 : ℝ), 1} : Set ℝ) := by
  have hmu_compl : muEx1 ({(0 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
    rw [muEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
    simp
  have hnu_compl : nuEx1 ε ({(0 : ℝ), 1} : Set ℝ)ᶜ = 0 := by
    rw [nuEx1_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
    simp
  refine mem_ae_iff.2 (nonpos_iff_eq_zero.1 ?_)
  have hsub : (({(0 : ℝ), 1} : Set ℝ) ×ˢ ({(0 : ℝ), 1} : Set ℝ))ᶜ ⊆
      (({(0 : ℝ), 1} : Set ℝ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(0 : ℝ), 1} : Set ℝ)ᶜ) := by
    rintro ⟨x, y⟩ h
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at h ⊢
    exact h.imp (fun hx ↦ ⟨hx, Set.mem_univ _⟩) (fun hy ↦ ⟨Set.mem_univ _, hy⟩)
  calc
    π (({(0 : ℝ), 1} : Set ℝ) ×ˢ ({(0 : ℝ), 1} : Set ℝ))ᶜ
        ≤ π ((({(0 : ℝ), 1} : Set ℝ)ᶜ ×ˢ Set.univ) ∪
            (Set.univ ×ˢ ({(0 : ℝ), 1} : Set ℝ)ᶜ)) := measure_mono hsub
    _ ≤ π (({(0 : ℝ), 1} : Set ℝ)ᶜ ×ˢ Set.univ) +
          π (Set.univ ×ˢ ({(0 : ℝ), 1} : Set ℝ)ᶜ) := measure_union_le _ _
    _ = muEx1 ({(0 : ℝ), 1} : Set ℝ)ᶜ + nuEx1 ε ({(0 : ℝ), 1} : Set ℝ)ᶜ := by
          rw [hπ.measure_prod_univ (by measurability), hπ.measure_univ_prod (by measurability)]
    _ = 0 := by rw [hmu_compl, hnu_compl, add_zero]

private lemma edist_le_one_on_zero_one_sq {z : ℝ × ℝ}
    (hz : z ∈ ({(0 : ℝ), 1} : Set ℝ) ×ˢ ({(0 : ℝ), 1} : Set ℝ)) :
    edist z.1 z.2 ≤ 1 := by
  rcases z with ⟨x, y⟩
  rcases hz with ⟨hx, hy⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [edist_dist, Real.dist_eq]

private lemma cost_le_essSup_of_singleton_pos {c : ℝ × ℝ → ℝ≥0∞} {π : Measure (ℝ × ℝ)}
    {z₀ : ℝ × ℝ} (hz₀ : π {z₀} ≠ 0) :
    c z₀ ≤ essSup c π := by
  by_contra! hlt
  have hae : ∀ᵐ z ∂π, c z ≤ essSup c π := ENNReal.ae_le_essSup c
  have hnull : π {z | ¬ c z ≤ essSup c π} = 0 := ae_iff.mp hae
  have hmem : z₀ ∈ {z | ¬ c z ≤ essSup c π} := not_le.mpr hlt
  exact hz₀ (measure_mono_null (Set.singleton_subset_iff.2 hmem) hnull)

/-- For every `ε ∈ (0, 1)`, `W^{(∞)}(muEx1, nuEx1 ε) = 1`. -/
theorem wassersteinEDist_top_muEx1_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.wassersteinEDist ∞ muEx1 (nuEx1 ε) = 1 := by
  have hIcc : ε ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hε
  rw [← supTransportCost_eq_wassersteinEDist_top measurable_edist]
  refine le_antisymm ?_ (le_supTransportCost fun π hπ ↦ ?_)
  · refine supTransportCost_le_of_ae_le (isCoupling_piEx1 hIcc) ?_
    filter_upwards [ae_mem_pair_of_isCoupling (isCoupling_piEx1 hIcc)] with z hz
    exact edist_le_one_on_zero_one_sq hz
  · have hpos : 0 < π {((0 : ℝ), (1 : ℝ))} :=
      (ENNReal.ofReal_pos.mpr (half_pos hε.1)).trans_le
        (singleton_zero_one_ge_of_isCoupling hIcc hπ)
    have h1 : edist (0 : ℝ) 1 = 1 := by simp [edist_dist, Real.dist_eq]
    simpa only [h1] using cost_le_essSup_of_singleton_pos (c := fun z : ℝ × ℝ ↦ edist z.1 z.2)
      hpos.ne'

/-- For every `ε ∈ (0, 1)` and quadratic cost `c₂(x, y) = |x - y|²`,
`W^{(∞)}_{c₂}(muEx1, nuEx1 ε) = 1`. -/
theorem supTransportCost_sq_muEx1_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    supTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) muEx1 (nuEx1 ε) = 1 := by
  have hIcc : ε ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hε
  refine le_antisymm ?_ (le_supTransportCost fun π hπ ↦ ?_)
  · refine supTransportCost_le_of_ae_le (isCoupling_piEx1 hIcc) ?_
    filter_upwards [ae_mem_pair_of_isCoupling (isCoupling_piEx1 hIcc)] with z hz
    have hle := edist_le_one_on_zero_one_sq hz
    simpa using ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
  · have hpos : 0 < π {((0 : ℝ), (1 : ℝ))} :=
      (ENNReal.ofReal_pos.mpr (half_pos hε.1)).trans_le
        (singleton_zero_one_ge_of_isCoupling hIcc hπ)
    have h1 : edist (0 : ℝ) 1 ^ (2 : ℝ) = 1 := by simp [edist_dist, Real.dist_eq]
    simpa only [h1] using cost_le_essSup_of_singleton_pos
      (c := fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) hpos.ne'

/-- For every `ε ∈ (0, 1)`, `W₂²(muEx1, nuEx1 ε) = ε / 2`. -/
theorem wassersteinEDist_two_sq_muEx1_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 2 muEx1 (nuEx1 ε) ^ (2 : ℝ) = ENNReal.ofReal (ε / 2) := by
  have hIcc : ε ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hε
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2eq, wassersteinEDist_ofReal_rpow_eq_transportCost (by norm_num : (0 : ℝ) < 2)]
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ ?_)
  · refine (TauCeti.transportCost_le_lintegral (isCoupling_piEx1 hIcc) _).trans_eq ?_
    rw [piEx1, lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      lintegral_dirac]
    have h00 : edist (0 : ℝ) 0 ^ (2 : ℝ) = 0 := by simp
    have h01 : edist (0 : ℝ) 1 ^ (2 : ℝ) = 1 := by simp [edist_dist, Real.dist_eq]
    have h11 : edist (1 : ℝ) 1 ^ (2 : ℝ) = 0 := by simp
    rw [h00, h01, h11]
    simp
  · have hge := singleton_zero_one_ge_of_isCoupling hIcc hπ
    calc
      ENNReal.ofReal (ε / 2) ≤ π {((0 : ℝ), (1 : ℝ))} := hge
      _ = ∫⁻ z in ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), (1 : ℝ≥0∞) ∂π := by simp
      _ = ∫⁻ z in ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)), edist z.1 z.2 ^ (2 : ℝ) ∂π := by
            refine setLIntegral_congr_fun (measurableSet_singleton _) fun z hz ↦ ?_
            rw [Set.mem_singleton_iff.mp hz]
            simp [edist_dist, Real.dist_eq]
      _ ≤ ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π := setLIntegral_le_lintegral _ _

/-- **Failure of the Bouchitté–Jimenez–Mahadevan estimate for discrete measures**:
for every positive finite constant `C`, there exists `ε ∈ (0, 1)` such that
`C * W₂²(muEx1, nuEx1 ε) < W^{(∞)}(muEx1, nuEx1 ε) ^ 3`. -/
theorem exists_bouchitte_counterexample_ex1 {C : ℝ≥0∞} (hC_pos : 0 < C) (hC_top : C ≠ ⊤) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      C * (TauCeti.wassersteinEDist 2 muEx1 (nuEx1 ε) ^ (2 : ℝ)) <
        TauCeti.wassersteinEDist ∞ muEx1 (nuEx1 ε) ^ (3 : ℝ) := by
  have hC_real_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_top
  let ε : ℝ := min (1 / 2) (1 / C.toReal)
  have hε_pos : 0 < ε := lt_min (by norm_num) (one_div_pos.mpr hC_real_pos)
  have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_lt⟩
  refine ⟨ε, hε_mem, ?_⟩
  rw [wassersteinEDist_two_sq_muEx1_nuEx1 hε_mem, wassersteinEDist_top_muEx1_nuEx1 hε_mem,
    ENNReal.one_rpow, ← ENNReal.ofReal_toReal hC_top,
    ← ENNReal.ofReal_mul hC_real_pos.le, ENNReal.ofReal_lt_one]
  have hε_le : ε ≤ 1 / C.toReal := min_le_right _ _
  calc
    C.toReal * (ε / 2) ≤ C.toReal * ((1 / C.toReal) / 2) := by gcongr
    _ = 1 / 2 := by field_simp [hC_real_pos.ne']
    _ < 1 := by norm_num

/-- Sharpened version of `exists_bouchitte_counterexample_ex1` requiring only `C ≠ ⊤`. -/
theorem exists_bouchitte_counterexample_ex1_of_ne_top {C : ℝ≥0∞} (hC_top : C ≠ ⊤) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      C * (TauCeti.wassersteinEDist 2 muEx1 (nuEx1 ε) ^ (2 : ℝ)) <
        TauCeti.wassersteinEDist ∞ muEx1 (nuEx1 ε) ^ (3 : ℝ) := by
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [zero_mul, wassersteinEDist_top_muEx1_nuEx1 ⟨by norm_num, by norm_num⟩, ENNReal.one_rpow]
    exact zero_lt_one
  · exact exists_bouchitte_counterexample_ex1 (pos_iff_ne_zero.mpr hC0) hC_top

/-- Real-coordinate form of `supTransportCost_sq_muEx1_nuEx1` for `c₂(x, y) = |x - y|²`. -/
theorem supTransportCost_real_sq_muEx1_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    supTransportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)) muEx1 (nuEx1 ε) = 1 := by
  have heq :
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)) =
        fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ) := by
    funext z
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [heq, supTransportCost_sq_muEx1_nuEx1 hε]

/-- Real-valued formulation of `wassersteinEDist_two_sq_muEx1_nuEx1`. -/
theorem realTransportCost_sq_muEx1_nuEx1 {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    realTransportCost (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) muEx1 (nuEx1 ε) = ε / 2 := by
  have heq :
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)) =
        fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ) := by
    funext z
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [isFinitelySupported_muEx1.realTransportCost_eq_toReal_transportCost
      (fun _ ↦ sq_nonneg _) (isFinitelySupported_nuEx1 ε), heq,
    ← wassersteinEDist_ofReal_rpow_eq_transportCost (by norm_num : (0 : ℝ) < 2), ← h2eq,
    wassersteinEDist_two_sq_muEx1_nuEx1 hε, ENNReal.toReal_ofReal (half_pos hε.1).le]

end Example1

end Papers.arxiv_2104_13106
