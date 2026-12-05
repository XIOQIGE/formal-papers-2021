module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import Papers.arxiv_2105_03071.NTSProcess
public import Papers.arxiv_2105_03071.OrnsteinUhlenbeck

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Symmetric NTS Laws, OU-SNTS Processes, Subordination Identity, and Subordinator MGFs

Formalization of the symmetric Normal Tempered Stable (SNTS) process framework, the OU-SNTS
process, the variance-mixture subordination
identity, and exponential moment generating functions of tempered stable
subordinators and OU convolutions from Section 3 of Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>).

## Main declarations

* `Papers.arxiv_2105_03071.sntsCharExp`,
  `Papers.arxiv_2105_03071.sntsCharExp_unitMean_eq_ntsCharExp`,
  `Papers.arxiv_2105_03071.sntsLaw`, `Papers.arxiv_2105_03071.sntsProcess`,
  `Papers.arxiv_2105_03071.temperedStableLevyMeasure_complex_laplace`,
  `Papers.arxiv_2105_03071.temperedStableLevyMeasure_laplace`,
  `Papers.arxiv_2105_03071.isSubordinatorLevyMeasure_temperedStableLevyMeasure`,
  `Papers.arxiv_2105_03071.charFun_sntsProcess`.
* `Papers.arxiv_2105_03071.integrable_exp_mul_prmSubordinator_temperedStable`,
  `Papers.arxiv_2105_03071.mgf_prmSubordinator_temperedStable`,
  `Papers.arxiv_2105_03071.integrable_exp_mul_prmSubordinator_nts`,
  `Papers.arxiv_2105_03071.mgf_prmSubordinator_nts`.
* `Papers.arxiv_2105_03071.ouSNTSIntegral`, `Papers.arxiv_2105_03071.ouSNTSProcess`,
  `Papers.arxiv_2105_03071.laplace_ouIntegralProcess_subordinator`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_laplace_subordinator_ou`,
  `Papers.arxiv_2105_03071.integrable_exp_mul_ouIntegralProcess_ntsSubordinator`,
  `Papers.arxiv_2105_03071.mgf_ouIntegralProcess_ntsSubordinator`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3 `\label{sec:ou:ncts}`,
  lines 496–556):
  * Four-parameter SNTS parametrization (lines 497–500): `sntsCharExp`,
    `sntsCharExp_unitMean_eq_ntsCharExp`, `sntsLaw`, `sntsProcess`, `charFun_sntsProcess`.
  * `\label{eq:sol:OUNCTS_N}`, `\label{eq:sol:OUNCTS_Z}`: `ouSNTSProcess`, `ouSNTSIntegral`.
  * `\label{eq:zeta}` (lines 550–555): `laplace_ouIntegralProcess_subordinator`,
    `charFun_ouSNTSIntegral_eq_laplace_subordinator_ou`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Symmetric NTS Processes and Tempered Stable Subordinator MGFs -/

section SymmetricNTS

/-- Characteristic exponent of a general four-parameter symmetric Normal Tempered Stable law
$\mathcal{SNTS}(\sigma, \alpha, \beta, c)$:
$\psi(u) = -\frac{c \Gamma(1 - \alpha)}{\alpha}\left[(\beta + \sigma^2 u^2 / 2)^\alpha -
\beta^\alpha\right]$. -/
def sntsCharExp (σ α β c u : ℝ) : ℂ :=
  -((c * Real.Gamma (1 - α) / α : ℝ) : ℂ) *
    (((β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ))

/-- Defining equation for `sntsCharExp`. -/
theorem sntsCharExp_def (σ α β c u : ℝ) :
    sntsCharExp σ α β c u =
      -((c * Real.Gamma (1 - α) / α : ℝ) : ℂ) *
        (((β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ)) := by rfl

/-- Vanishing of `sntsCharExp` at $u = 0$. -/
@[simp, grind =] theorem sntsCharExp_zero (σ α β c : ℝ) : sntsCharExp σ α β c 0 = 0 := by
  simp [sntsCharExp_def]

/-- Under the unit-mean normalization $\beta = (1 - \alpha) / \nu$ and
$c = \beta^{1 - \alpha} / \Gamma(1 - \alpha)$, `sntsCharExp` agrees with `ntsCharExp 0 σ α ν`. -/
theorem sntsCharExp_unitMean_eq_ntsCharExp (σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (u : ℝ) :
    sntsCharExp σ α ((1 - α) / ν)
        ((1 / Real.Gamma (1 - α)) * ((1 - α) / ν) ^ (1 - α)) u =
      ntsCharExp 0 σ α ν u := by
  let β : ℝ := (1 - α) / ν
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  rw [sntsCharExp_def, ntsCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  have hcoef : ((1 / Real.Gamma (1 - α)) * β ^ (1 - α)) * Real.Gamma (1 - α) / α =
      β ^ (1 - α) / α := by field_simp [hΓ.ne', hα0.ne']
  have hbase_r : β + σ ^ 2 * u ^ 2 / 2 = β * (1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) := by
    dsimp only [β]; field_simp [h1α.ne', hν.ne']
  have h1_pos : 0 ≤ 1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α) := by positivity
  have hlhs_pow : ((β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) ^ (α : ℂ) =
      (((β + σ ^ 2 * u ^ 2 / 2) ^ α : ℝ) : ℂ) := by
    have hc : (β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 = ((β + σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_cpow (by positivity)]
  have hrhs_pow : (1 + (ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2) / ((1 - α : ℝ) : ℂ)) ^ (α : ℂ) =
      (((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) ^ α : ℝ) : ℂ) := by
    have hc : 1 + (ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2) / ((1 - α : ℝ) : ℂ) =
        ((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_cpow h1_pos]
  have hβ_pow : (β : ℂ) ^ (α : ℂ) = ((β ^ α : ℝ) : ℂ) := (Complex.ofReal_cpow hβ.le α).symm
  rw [hcoef, hlhs_pow, hrhs_pow, hβ_pow, hbase_r, Real.mul_rpow hβ.le h1_pos]
  have hβ_split : β ^ (1 - α) * β ^ α = β := by
    rw [← Real.rpow_add hβ]; simp
  push_cast
  have hβ_split_c : ((β ^ (1 - α) : ℝ) : ℂ) * ((β ^ α : ℝ) : ℂ) = (β : ℂ) := by
    exact_mod_cast hβ_split
  calc -(((β ^ (1 - α) : ℝ) : ℂ) / (α : ℂ)) *
          (((β ^ α : ℝ) : ℂ) * (((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) ^ α : ℝ) : ℂ) -
            ((β ^ α : ℝ) : ℂ))
    _ = -((((β ^ (1 - α) : ℝ) : ℂ) * ((β ^ α : ℝ) : ℂ)) / (α : ℂ)) *
          ((((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) ^ α : ℝ) : ℂ) - 1) := by ring
    _ = -((β : ℂ) / (α : ℂ)) *
          ((((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) ^ α : ℝ) : ℂ) - 1) := by rw [hβ_split_c]
    _ = ((1 - (α : ℂ)) / ((α : ℂ) * (ν : ℂ))) *
          (1 - (((1 + ν * (u ^ 2 * σ ^ 2 / 2) / (1 - α)) ^ α : ℝ) : ℂ)) := by
        dsimp only [β]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hα0.ne', Complex.ofReal_ne_zero.mpr hν.ne']; ring

/-- Canonical probability measure for a four-parameter symmetric NTS process with CTS subordinator
Lévy measure `temperedStableLevyMeasure α c β`. -/
def sntsLaw (α β c : ℝ) : Measure ((ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :=
  stdWienerInfinitePi.prod
    (((volume.restrict (Set.Ioi (0 : ℝ))).prod (temperedStableLevyMeasure α c β)).poissonLaw)

/-- Defining equation for `sntsLaw`. -/
theorem sntsLaw_def (α β c : ℝ) :
    sntsLaw α β c = stdWienerInfinitePi.prod
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (temperedStableLevyMeasure α c β)).poissonLaw) :=
  by rfl

/-- `sntsLaw α β c` is a probability measure for all parameters. -/
instance instIsProbabilityMeasureSntsLaw (α β c : ℝ) : IsProbabilityMeasure (sntsLaw α β c) := by
  rw [sntsLaw_def]; infer_instance

/-- Canonical four-parameter symmetric NTS process $\mathcal{SNTS}(\sigma, \alpha, \beta, c t)$. -/
def sntsProcess (σ α β c : ℝ) : ℝ → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
  subordinatedBrownianMotion 0 σ gluedWienerProcess
    (prmSubordinator (temperedStableLevyMeasure α c β)) (fun ω t _ ↦ prmSubordinator_nonneg ω t)

/-- Defining equation for `sntsProcess`. -/
theorem sntsProcess_def (σ α β c : ℝ) :
    sntsProcess σ α β c =
      subordinatedBrownianMotion 0 σ gluedWienerProcess
        (prmSubordinator (temperedStableLevyMeasure α c β))
        (fun ω t _ ↦ prmSubordinator_nonneg ω t) := by rfl

private lemma temperedStableLevyMeasure_eq_smul_nts {α β c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) :
    temperedStableLevyMeasure α c β =
      ENNReal.ofReal (c * Real.Gamma (1 - α) / β ^ (1 - α)) •
        ntsSubordinatorMeasure α ((1 - α) / β) := by
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let ν : ℝ := (1 - α) / β
  have hν : 0 < ν := div_pos h1α hβ
  have hβ_eq : (1 - α) / ν = β := by dsimp [ν]; field_simp [h1α.ne', hβ.ne']
  let k : ℝ := c * Real.Gamma (1 - α) / β ^ (1 - α)
  have hk : 0 < k := by positivity
  ext s hs
  rw [smul_apply, smul_eq_mul,
    ntsSubordinatorMeasure_eq_temperedStableLevyMeasure hα0 hα1 hν, hβ_eq,
    temperedStableLevyMeasure_def, temperedStableLevyMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_temperedStableLevyDensity α _ β).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul hk.le]
  congr 1
  by_cases hx : 0 < x
  · rw [temperedStableLevyDensity_of_pos hα0 (by linarith) hc hβ hx,
      temperedStableLevyDensity_of_pos hα0 (by linarith) (by positivity) hβ hx]
    dsimp only [k]; field_simp [hΓ.ne', (Real.rpow_pos_of_pos hβ (1 - α)).ne']
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [temperedStableLevyDensity_of_nonpos hx', temperedStableLevyDensity_of_nonpos hx', mul_zero]

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) (w : ℂ) :
    ((r : ℂ) * x) ^ w = (r : ℂ) ^ w * x ^ w := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog_r : Complex.log (r : ℂ) = (Real.log r : ℂ) := by
    simpa using Complex.log_ofReal_mul hr (x := (1 : ℂ)) one_ne_zero
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne hx),
    Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_def_of_ne_zero hx,
    Complex.log_ofReal_mul hr hx, ← hlog_r, add_mul, Complex.exp_add]

/-- Complex Laplace exponent of `temperedStableLevyMeasure α c β` for `0 ≤ w.re`. -/
theorem temperedStableLevyMeasure_complex_laplace {α β c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) {w : ℂ} (hw : 0 ≤ w.re) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Complex.exp (-w * (x : ℂ))) ∂(temperedStableLevyMeasure α c β) =
      ((c * Real.Gamma (1 - α) / α : ℝ) : ℂ) * (((β : ℂ) + w) ^ (α : ℂ) - (β : ℂ) ^ (α : ℂ)) := by
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let ν : ℝ := (1 - α) / β
  have hν : 0 < ν := div_pos h1α hβ
  let k : ℝ := c * Real.Gamma (1 - α) / β ^ (1 - α)
  have hk : 0 < k := by positivity
  rw [temperedStableLevyMeasure_eq_smul_nts hα0 hα1 hβ hc, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hk.le, Complex.real_smul,
    ntsSubordinator_complex_laplace hα0 hα1 hν hw]
  have h1α_c : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α.ne'
  have hbase : 1 + (ν : ℂ) * w / ((1 - α : ℝ) : ℂ) = ((β⁻¹ : ℝ) : ℂ) * ((β : ℂ) + w) := by
    dsimp only [ν]
    rw [Complex.ofReal_div, Complex.ofReal_inv]
    field_simp [h1α_c, Complex.ofReal_ne_zero.mpr hβ.ne']
  have hnum_ne : (β : ℂ) + w ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  rw [hbase, ofReal_mul_cpow (inv_pos.mpr hβ) hnum_ne,
    ← Complex.ofReal_cpow (inv_nonneg.mpr hβ.le), Real.inv_rpow hβ.le]
  have hβ_pow : β ^ (1 - α) * β ^ α = β := by rw [← Real.rpow_add hβ]; simp
  have hdiv_β : β / β ^ (1 - α) = β ^ α :=
    (div_eq_iff (Real.rpow_pos_of_pos hβ (1 - α)).ne').mpr (by linarith [hβ_pow])
  have hscalar : k * ((1 - α) / (α * ν)) = (c * Real.Gamma (1 - α) / α) * β ^ α := by
    dsimp only [k, ν]
    calc c * Real.Gamma (1 - α) / β ^ (1 - α) * ((1 - α) / (α * ((1 - α) / β)))
      _ = (c * Real.Gamma (1 - α) / α) * (β / β ^ (1 - α)) := by
          field_simp [h1α.ne', hα0.ne', hβ.ne', (Real.rpow_pos_of_pos hβ (1 - α)).ne']
      _ = (c * Real.Gamma (1 - α) / α) * β ^ α := by rw [hdiv_β]
  have hβ_c : (β : ℂ) ^ (α : ℂ) = ((β ^ α : ℝ) : ℂ) := (Complex.ofReal_cpow hβ.le α).symm
  have hinv_c : ((β ^ α : ℝ) : ℂ)⁻¹ * ((β ^ α : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hβ α).ne')
  rw [hβ_c, ← mul_assoc, ← Complex.ofReal_mul, hscalar]
  push_cast
  linear_combination
    ((c : ℂ) * (Real.Gamma (1 - α) : ℂ) / (α : ℂ) * ((β : ℂ) + w) ^ (α : ℂ)) * hinv_c

/-- Real Laplace exponent of `temperedStableLevyMeasure α c β` for `0 ≤ lam`. -/
theorem temperedStableLevyMeasure_laplace {α β c lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (hlam : 0 ≤ lam) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂(temperedStableLevyMeasure α c β) =
      (c * Real.Gamma (1 - α) / α) * ((β + lam) ^ α - β ^ α) := by
  have hc_lap := temperedStableLevyMeasure_complex_laplace hα0 hα1 hβ hc
    (w := (lam : ℂ)) (by simpa using hlam)
  rw [show ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-(lam : ℂ) * (x : ℂ)))
        ∂(temperedStableLevyMeasure α c β) =
      ((∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x))
        ∂(temperedStableLevyMeasure α c β) : ℝ) : ℂ) from
    (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      simp [Complex.ofReal_exp]).trans (integral_ofReal (𝕜 := ℂ)),
    ← Complex.ofReal_add, ← Complex.ofReal_cpow (by positivity : 0 ≤ β + lam),
    ← Complex.ofReal_cpow hβ.le, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at hc_lap
  exact Complex.ofReal_injective hc_lap

/-- `temperedStableLevyMeasure α c β` is a subordinator Lévy measure for `0 < α < 1`,
`0 < c`, `0 < β`. -/
theorem isSubordinatorLevyMeasure_temperedStableLevyMeasure {α c β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hβ : 0 < β) :
    IsSubordinatorLevyMeasure (temperedStableLevyMeasure α c β) := by
  have h1α : 0 < 1 - α := by linarith
  let ν : ℝ := (1 - α) / β
  have hν : 0 < ν := div_pos h1α hβ
  have hQ0 := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  refine ⟨isSpectrallyPositiveLevyMeasure_temperedStableLevyMeasure hα0 (by linarith) hc hβ, ?_⟩
  rw [temperedStableLevyMeasure_eq_smul_nts hα0 hα1 hβ hc, Measure.restrict_smul,
    lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ0.2

/-- Characteristic function of the four-parameter symmetric NTS process `sntsProcess σ α β c`:
$\mathbb{E}[\exp(i u Y(t))] = \exp(t \cdot \mathrm{sntsCharExp}\,\sigma\,\alpha\,\beta\,c\,u)$. -/
theorem charFun_sntsProcess (σ : ℝ) {α β c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (sntsProcess σ α β c t ω : ℂ)) ∂(sntsLaw α β c) =
      Complex.exp ((t : ℂ) * sntsCharExp σ α β c u) := by
  have hQ : IsSubordinatorLevyMeasure (temperedStableLevyMeasure α c β) :=
    isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ
  rw [sntsLaw_def, sntsProcess_def,
    charFun_subordinatedBrownianMotion 0 σ isBrownianReal_gluedWienerProcess
      measurable_gluedWienerProcess (hasZeroDriftSubordinatorLaw_prmSubordinator hQ) ht u]
  congr 1
  let w : ℂ := ((σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)
  have hw_re : 0 ≤ w.re := by dsimp [w]; positivity
  have hint_eq :
      (∫ x in Set.Ioi (0 : ℝ),
        (1 - Complex.exp
          (Complex.I * (((0 : ℝ) : ℂ) * (u : ℂ) + Complex.I * (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) *
            (x : ℂ))) ∂(temperedStableLevyMeasure α c β)) =
      ∫ x in Set.Ioi (0 : ℝ), (1 - Complex.exp (-w * (x : ℂ)))
        ∂(temperedStableLevyMeasure α c β) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [w]; congr 2; push_cast
    linear_combination ((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 * (x : ℂ)) * Complex.I_sq
  rw [hint_eq, temperedStableLevyMeasure_complex_laplace hα0 hα1 hβ hc hw_re, sntsCharExp_def]
  dsimp only [w]; push_cast; ring

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : Measurable f) : IsProbabilityMeasure (Measure.map f P) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

private lemma integrable_prmSubordinator_congr {Q₁ Q₂ : Measure ℝ} [SigmaFinite Q₁]
    [SigmaFinite Q₂] (h : Q₁ = Q₂) (f : ℝ → ℝ) (t : ℝ) :
    Integrable (fun ω ↦ f (prmSubordinator Q₁ t ω))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₁).poissonLaw) ↔
    Integrable (fun ω ↦ f (prmSubordinator Q₂ t ω))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₂).poissonLaw) := by
  subst h; rfl

private lemma integral_prmSubordinator_congr {Q₁ Q₂ : Measure ℝ} [SigmaFinite Q₁]
    [SigmaFinite Q₂] (h : Q₁ = Q₂) (f : ℝ → ℝ) (t : ℝ) :
    (∫ ω, f (prmSubordinator Q₁ t ω)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₁).poissonLaw)) =
    ∫ ω, f (prmSubordinator Q₂ t ω)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod Q₂).poissonLaw) := by
  subst h; rfl

/-- Esscher-tilt pushforward identity for `prmSubordinator (temperedStableLevyMeasure α c β) t`
on `ℝ≥0` when `0 ≤ θ < β`. -/
private lemma map_toNNReal_prmSubordinator_temperedStable_eq_tilted {α β c t θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (ht : 0 ≤ t)
    (hθ0 : 0 ≤ θ) (hθβ : θ < β) :
    let P₀ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (temperedStableLevyMeasure α c β)).poissonLaw
    let P₁ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (temperedStableLevyMeasure α c (β - θ))).poissonLaw
    let M : ℝ := t * (c * Real.Gamma (1 - α) / α) * (β ^ α - (β - θ) ^ α)
    Measure.map (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) P₀ =
      (Measure.map (fun ω ↦
        (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) P₁).withDensity
        (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ)))) := by
  intro P₀ P₁ M
  have hβ' : 0 < β - θ := sub_pos.mpr hθβ
  have hQ₀ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ
  have hQ₁ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ'
  have hsub₀ := hasZeroDriftSubordinatorLaw_prmSubordinator hQ₀
  have hsub₁ := hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁
  have hm₀ : Measurable (fun ω ↦
      (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) :=
    ((hasZeroDriftSubordinatorLaw_iff.mp hsub₀).1.1.measurable_eval ht).real_toNNReal
  have hm₁ : Measurable (fun ω ↦
      (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) :=
    ((hasZeroDriftSubordinatorLaw_iff.mp hsub₁).1.1.measurable_eval ht).real_toNNReal
  let μ₀ : Measure ℝ≥0 :=
    Measure.map (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) P₀
  let μ₁ : Measure ℝ≥0 :=
    Measure.map (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) P₁
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_of_measurable hm₀
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_of_measurable hm₁
  let ν₁ : Measure ℝ≥0 :=
    μ₁.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ))))
  have : IsFiniteMeasure ν₁ := by
    refine isFiniteMeasure_withDensity (calc
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (M - θ * (x : ℝ))) ∂μ₁
        ≤ ∫⁻ _ : ℝ≥0, ENNReal.ofReal (Real.exp M) ∂μ₁ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (sub_le_self M (mul_nonneg hθ0 x.2)))
      _ = ENNReal.ofReal (Real.exp M) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top).ne
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
  have hlhs : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂μ₀ =
      Real.exp (-(t * ((c * Real.Gamma (1 - α) / α) * ((β + lam) ^ α - β ^ α)))) := by
    rw [integral_map hm₀.aemeasurable
      ((by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-lam * (x : ℝ))).aestronglyMeasurable)]
    simp_rw [Real.coe_toNNReal _ (prmSubordinator_nonneg _ t)]
    rw [(hasZeroDriftSubordinatorLaw_iff.mp hsub₀).2.2 ht hlam,
      temperedStableLevyMeasure_laplace hα0 hα1 hβ hc hlam, neg_mul]
  have hrhs : ∫ x : ℝ≥0, Real.exp (-lam * (x : ℝ)) ∂ν₁ =
      Real.exp (-(t * ((c * Real.Gamma (1 - α) / α) * ((β + lam) ^ α - β ^ α)))) := by
    dsimp only [ν₁]
    have hg_meas : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ)))) :=
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (M - θ * (x : ℝ))).measurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add]
    have hcomb : (fun x : ℝ≥0 ↦ Real.exp (M - θ * (x : ℝ) + -lam * (x : ℝ))) =
        fun x : ℝ≥0 ↦ Real.exp M * Real.exp (-(lam + θ) * (x : ℝ)) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [hcomb, integral_const_mul,
      integral_map hm₁.aemeasurable
        ((by fun_prop : Continuous fun x : ℝ≥0 ↦
          Real.exp (-(lam + θ) * (x : ℝ))).aestronglyMeasurable)]
    simp_rw [Real.coe_toNNReal _ (prmSubordinator_nonneg _ t)]
    rw [(hasZeroDriftSubordinatorLaw_iff.mp hsub₁).2.2 ht (add_nonneg hlam hθ0),
      temperedStableLevyMeasure_laplace hα0 hα1 hβ' hc (add_nonneg hlam hθ0), ← Real.exp_add]
    congr 1; dsimp only [M]
    have hβ_add : β - θ + (lam + θ) = β + lam := by ring
    rw [hβ_add]; ring
  exact hlhs.trans hrhs.symm

/-- **Exponential integrability of a classical tempered stable subordinator** for
$\theta < \beta$. -/
theorem integrable_exp_mul_prmSubordinator_temperedStable {α β c t θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (ht : 0 ≤ t) (hθ : θ < β) :
    Integrable (fun ω ↦ Real.exp (θ * prmSubordinator (temperedStableLevyMeasure α c β) t ω))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (temperedStableLevyMeasure α c β)).poissonLaw) := by
  have hQ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm : Measurable (prmSubordinator (temperedStableLevyMeasure α c β) t) :=
    (hasZeroDriftSubordinatorLaw_iff.mp hsub).1.1.measurable_eval ht
  by_cases hθ0 : θ ≤ 0
  · refine Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (θ * x)).measurable.comp hm
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hθ0 (prmSubordinator_nonneg ω t)
  · push Not at hθ0
    let hm_nn :
        Measurable (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) :=
      hm.real_toNNReal
    have hmap := map_toNNReal_prmSubordinator_temperedStable_eq_tilted
      hα0 hα1 hβ hc ht hθ0.le hθ
    let P₁ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (temperedStableLevyMeasure α c (β - θ))).poissonLaw
    let M : ℝ := t * (c * Real.Gamma (1 - α) / α) * (β ^ α - (β - θ) ^ α)
    let μ₁ : Measure ℝ≥0 :=
      Measure.map (fun ω ↦
        (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) P₁
    have hQ₁ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc (sub_pos.mpr hθ)
    have hm₁ : Measurable (fun ω ↦
        (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) :=
      ((hasZeroDriftSubordinatorLaw_iff.mp
        (hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁)).1.1.measurable_eval ht).real_toNNReal
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_of_measurable hm₁
    have hg_meas : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ)))) :=
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (M - θ * (x : ℝ))).measurable.ennreal_ofReal
    have hint_tilted : Integrable (fun x : ℝ≥0 ↦ Real.exp (θ * (x : ℝ)))
        (μ₁.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ))))) := by
      rw [integrable_withDensity_iff hg_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integrable_const (Real.exp M)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm, ← Real.exp_add]
      congr 1; ring
    rw [← hmap] at hint_tilted
    have hcomp := hint_tilted.comp_measurable hm_nn
    exact hcomp.congr (ae_of_all _ fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ (prmSubordinator_nonneg ω t)])

/-- **Moment generating function of a classical tempered stable subordinator** for $\theta < \beta$:
$\mathbb{E}[\exp(\theta L(t))] = \exp\left(\frac{t c \Gamma(1 - \alpha)}{\alpha}
(\beta^\alpha - (\beta - \theta)^\alpha)\right)$. -/
theorem mgf_prmSubordinator_temperedStable {α β c t θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (ht : 0 ≤ t) (hθ : θ < β) :
    ∫ ω, Real.exp (θ * prmSubordinator (temperedStableLevyMeasure α c β) t ω)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod (temperedStableLevyMeasure α c β)).poissonLaw) =
      Real.exp (t * (c * Real.Gamma (1 - α) / α) * (β ^ α - (β - θ) ^ α)) := by
  have hQ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm : Measurable (prmSubordinator (temperedStableLevyMeasure α c β) t) :=
    (hasZeroDriftSubordinatorLaw_iff.mp hsub).1.1.measurable_eval ht
  by_cases hθ0 : θ ≤ 0
  · have hlam : 0 ≤ -θ := neg_nonneg.mpr hθ0
    have h1 := (hasZeroDriftSubordinatorLaw_iff.mp hsub).2.2 ht hlam
    rw [temperedStableLevyMeasure_laplace hα0 hα1 hβ hc hlam] at h1
    simp only [neg_neg] at h1
    rw [h1]
    congr 1
    rw [sub_eq_add_neg β θ]; ring
  · push Not at hθ0
    have hm_nn :
        Measurable (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) :=
      hm.real_toNNReal
    have hmap := map_toNNReal_prmSubordinator_temperedStable_eq_tilted
      hα0 hα1 hβ hc ht hθ0.le hθ
    let P₁ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (temperedStableLevyMeasure α c (β - θ))).poissonLaw
    let M : ℝ := t * (c * Real.Gamma (1 - α) / α) * (β ^ α - (β - θ) ^ α)
    let μ₁ : Measure ℝ≥0 :=
      Measure.map (fun ω ↦
        (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) P₁
    have hQ₁ := isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc (sub_pos.mpr hθ)
    have hm₁ : Measurable (fun ω ↦
        (prmSubordinator (temperedStableLevyMeasure α c (β - θ)) t ω).toNNReal) :=
      ((hasZeroDriftSubordinatorLaw_iff.mp
        (hasZeroDriftSubordinatorLaw_prmSubordinator hQ₁)).1.1.measurable_eval ht).real_toNNReal
    have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map_of_measurable hm₁
    let P₀ := ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (temperedStableLevyMeasure α c β)).poissonLaw
    have hlhs : (∫ ω, Real.exp (θ * prmSubordinator (temperedStableLevyMeasure α c β) t ω) ∂P₀) =
        ∫ x : ℝ≥0, Real.exp (θ * (x : ℝ)) ∂(Measure.map
          (fun ω ↦ (prmSubordinator (temperedStableLevyMeasure α c β) t ω).toNNReal) P₀) := by
      rw [integral_map hm_nn.aemeasurable
        ((by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (θ * (x : ℝ))).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [Real.coe_toNNReal _ (prmSubordinator_nonneg ω t)]
    have hg_meas : Measurable (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (M - θ * (x : ℝ)))) :=
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (M - θ * (x : ℝ))).measurable.ennreal_ofReal
    rw [hlhs, hmap, integral_withDensity_eq_integral_toReal_smul hg_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ≥0 ↦
        (ENNReal.ofReal (Real.exp (M - θ * (x : ℝ)))).toReal • Real.exp (θ * (x : ℝ))) =
        fun _ : ℝ≥0 ↦ Real.exp M := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_const, probReal_univ, one_smul]

/-- **Exponential integrability of the unit-mean CTS subordinator** for
$\theta < (1 - \alpha)/\nu$. -/
theorem integrable_exp_mul_prmSubordinator_nts {α ν t θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (hθ : θ < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (θ * prmSubordinator (ntsSubordinatorMeasure α ν) t ω))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw) := by
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < (1 - α) / ν := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  rw [integrable_prmSubordinator_congr
    (ntsSubordinatorMeasure_eq_temperedStableLevyMeasure hα0 hα1 hν)
    (fun x ↦ Real.exp (θ * x)) t]
  exact integrable_exp_mul_prmSubordinator_temperedStable hα0 hα1 hβ (by positivity) ht hθ

/-- **Moment generating function of the unit-mean CTS subordinator** for
$\theta < (1 - \alpha)/\nu$:
$\mathbb{E}[\exp(\theta L(t))] = \exp\left(t \frac{1 - \alpha}{\alpha \nu}
\left[1 - \left(1 - \frac{\nu \theta}{1 - \alpha}\right)^\alpha\right]\right)$. -/
theorem mgf_prmSubordinator_nts {α ν t θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (hθ : θ < (1 - α) / ν) :
    ∫ ω, Real.exp (θ * prmSubordinator (ntsSubordinatorMeasure α ν) t ω)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw) =
      Real.exp (t * ((1 - α) / (α * ν)) * (1 - (1 - ν * θ / (1 - α)) ^ α)) := by
  let β : ℝ := (1 - α) / ν
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  rw [integral_prmSubordinator_congr
    (ntsSubordinatorMeasure_eq_temperedStableLevyMeasure hα0 hα1 hν)
    (fun x ↦ Real.exp (θ * x)) t,
    mgf_prmSubordinator_temperedStable hα0 hα1 hβ (by positivity) ht hθ]
  congr 1
  have hsub_eq : β - θ = β * (1 - ν * θ / (1 - α)) := by
    dsimp only [β]; field_simp [h1α.ne', hν.ne']
  have h1_pos : 0 < 1 - ν * θ / (1 - α) := by
    rw [sub_pos, div_lt_one h1α]
    exact (lt_div_iff₀' hν).mp hθ
  rw [hsub_eq, Real.mul_rpow hβ.le h1_pos.le]
  have hβ_pow : β ^ (1 - α) * β ^ α = β := by rw [← Real.rpow_add hβ]; simp
  calc t * (1 / Real.Gamma (1 - α) * β ^ (1 - α) * Real.Gamma (1 - α) / α) *
          (β ^ α - β ^ α * (1 - ν * θ / (1 - α)) ^ α)
    _ = t * ((β ^ (1 - α) * β ^ α) / α) * (1 - (1 - ν * θ / (1 - α)) ^ α) := by
        field_simp [hΓ.ne', hα0.ne']
    _ = t * ((1 - α) / (α * ν)) * (1 - (1 - ν * θ / (1 - α)) ^ α) := by
        rw [hβ_pow]; dsimp only [β]; ring

/-- Stochastic convolution $Z_Y(t) = \int_0^t e^{-b(t-s)}\,dY(s)$ of a symmetric NTS process
$Y = \mathrm{ntsProcess}\,0\,\sigma\,\alpha\,\nu$. -/
def ouSNTSIntegral (b σ α ν : ℝ) : ℝ → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
  ouIntegralProcess b (ntsProcess 0 σ α ν)

/-- Defining equation for `ouSNTSIntegral`. -/
theorem ouSNTSIntegral_def (b σ α ν : ℝ) :
    ouSNTSIntegral b σ α ν = ouIntegralProcess b (ntsProcess 0 σ α ν) := by rfl

/-- Symmetric Normal Tempered Stable Ornstein–Uhlenbeck (OU-SNTS) process
$N(t) = N_0 e^{-bt} + Z_Y(t)$. -/
def ouSNTSProcess (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) :
    ℝ → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
  ouProcess b N₀ (ntsProcess 0 σ α ν)

/-- Defining equation for `ouSNTSProcess`. -/
theorem ouSNTSProcess_def (b σ α ν : ℝ)
    (N₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ) :
    ouSNTSProcess b σ α ν N₀ = ouProcess b N₀ (ntsProcess 0 σ α ν) := by rfl

end SymmetricNTS

/-! ### 2. Subordination Identity and Laplace/MGF Transforms of `ouIntegralProcess` -/

section SubordinatorOU

private lemma ouDiscCoeff_le_one {b : ℝ} (hb : 0 ≤ b) {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) (j : Fin (n + 1)) :
    ouDiscCoeff b T n j ≤ 1 := by
  rw [ouDiscCoeff_def]
  refine sub_le_self 1 (mul_nonneg hb (Finset.sum_nonneg fun k _ ↦ ?_))
  exact mul_nonneg (by positivity) (Real.exp_nonneg _)

private lemma exists_nat_ouDiscCoeff_nonneg {b : ℝ} (hb : 0 < b) {T : ℝ} (hT : 0 < T) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ j : Fin (n + 1), 0 ≤ ouDiscCoeff b T n j := by
  have hdiv : Tendsto (fun n : ℕ ↦ b * T / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (b * T / ((n : ℝ) + 1)) * (1 - Real.exp (-b * T)))
      atTop (𝓝 (Real.exp 0 * (1 - Real.exp (-b * T)))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hdiv).mul tendsto_const_nhds
  have hlt1 : Real.exp 0 * (1 - Real.exp (-b * T)) < 1 := by
    rw [Real.exp_zero]; linarith [Real.exp_pos (-b * T)]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 1 hlt1)
  refine ⟨N₀, fun n hn j ↦ ?_⟩
  rw [ouDiscCoeff_def, sub_nonneg]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfilt : (∑ k ∈ Finset.univ.filter (j ≤ ·),
      (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1)))) ≤
      ∑ k : Fin (n + 1),
        (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hterm (k : Fin (n + 1)) :
      (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1))) ≤
        Real.exp (b * T / ((n : ℝ) + 1)) *
          ∫ s in ((k : ℝ) * T / ((n : ℝ) + 1))..(((k : ℝ) + 1) * T / ((n : ℝ) + 1)),
            Real.exp (-b * (T - s)) := by
    let a_k : ℝ := (k : ℝ) * T / ((n : ℝ) + 1)
    let b_k : ℝ := ((k : ℝ) + 1) * T / ((n : ℝ) + 1)
    have hab : a_k ≤ b_k := by dsimp [a_k, b_k]; gcongr; linarith
    have hlen : b_k - a_k = T / ((n : ℝ) + 1) := by dsimp [a_k, b_k]; ring
    rw [← intervalIntegral.integral_const_mul]
    calc (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - b_k))
      _ = ∫ _ in a_k..b_k, Real.exp (-b * (T - b_k)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      _ ≤ ∫ s in a_k..b_k, Real.exp (b * T / ((n : ℝ) + 1)) * Real.exp (-b * (T - s)) :=
          intervalIntegral.integral_mono_on hab
            (continuous_const.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun s : ℝ ↦
              Real.exp (b * T / ((n : ℝ) + 1)) * Real.exp (-b * (T - s))).intervalIntegrable _ _)
            fun s hs ↦ by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h1 : (-b * (T - b_k)) - (b * (b_k - a_k) + (-b * (T - s))) =
                  b * (a_k - s) := by ring
              have h2 : b * (a_k - s) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hs.1)
              have h3 : b * (b_k - a_k) = b * T / ((n : ℝ) + 1) := by rw [hlen]; ring
              linarith
  have hsum_le : (∑ k : Fin (n + 1),
      (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1)))) ≤
      Real.exp (b * T / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..T, Real.exp (-b * (T - s)) := by
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ ∫ s in ((k : ℝ) * T / ((n : ℝ) + 1))..(((k : ℝ) + 1) * T / ((n : ℝ) + 1)),
        Real.exp (-b * (T - s))) (n + 1)]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        ∫ s in ((k : ℝ) * T / ((n : ℝ) + 1))..(((k : ℝ) + 1) * T / ((n : ℝ) + 1)),
          Real.exp (-b * (T - s))) =
        ∫ s in ((0 : ℕ) : ℝ) * T / ((n : ℝ) + 1)..(((n + 1 : ℕ) : ℝ) * T / ((n : ℝ) + 1)),
          Real.exp (-b * (T - s)) := by
      simpa using intervalIntegral.sum_integral_adjacent_intervals
        (f := fun s : ℝ ↦ Real.exp (-b * (T - s))) (a := fun k : ℕ ↦ (k : ℝ) * T / ((n : ℝ) + 1))
        (n := n + 1) fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
    have h0 : ((0 : ℕ) : ℝ) * T / ((n : ℝ) + 1) = 0 := by simp
    have hT' : ((n + 1 : ℕ) : ℝ) * T / ((n : ℝ) + 1) = T := by push_cast; field_simp [hn1.ne']
    rw [hsplit, h0, hT']
  have hint_val : b * (∫ s in (0 : ℝ)..T, Real.exp (-b * (T - s))) = 1 - Real.exp (-b * T) := by
    rw [← intervalIntegral.integral_const_mul, integral_mul_exp_neg_mul_sub b 0 T, sub_zero]
  have hle_b := mul_le_mul_of_nonneg_left (hfilt.trans hsum_le) hb.le
  calc b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
          (T / ((n : ℝ) + 1)) * Real.exp (-b * (T - ((k : ℝ) + 1) * T / ((n : ℝ) + 1)))
    _ ≤ b * (Real.exp (b * T / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..T, Real.exp (-b * (T - s))) :=
        hle_b
    _ = Real.exp (b * T / ((n : ℝ) + 1)) * (b * ∫ s in (0 : ℝ)..T, Real.exp (-b * (T - s))) := by
        ring
    _ = Real.exp (b * T / ((n : ℝ) + 1)) * (1 - Real.exp (-b * T)) := by rw [hint_val]
    _ ≤ 1 := (hN₀ n hn).le

private lemma continuous_subordinator_laplaceExponent {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) :
    Continuous (fun u : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|u| * x)) ∂Q) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  refine continuousAt_of_dominated
    (bound := fun x : ℝ ↦ (|u₀| + 2) * min 1 x)
    (Eventually.of_forall fun u ↦ (by fun_prop : Measurable fun x : ℝ ↦
      1 - Real.exp (-|u| * x)).aestronglyMeasurable)
    ?_
    (hQ.integrableOn_min_one.const_mul (|u₀| + 2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
      (by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.exp (-|u| * x)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds u₀ zero_lt_one] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hu_le : |u| ≤ |u₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    linarith [abs_sub_abs_le_abs_sub u u₀]
  have hnn : 0 ≤ 1 - Real.exp (-|u| * x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (abs_nonneg u)) hx.le))
  rw [Real.norm_of_nonneg hnn]
  rcases le_total 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]
    have hexp0 : 0 ≤ Real.exp (-|u| * x) := Real.exp_nonneg _
    linarith [abs_nonneg u₀]
  · rw [min_eq_right hx1]
    have h1 : 1 - Real.exp (-|u| * x) ≤ |u| * x := by
      have h := Real.add_one_le_exp (-(|u| * x))
      have hneg : -|u| * x = -(|u| * x) := by ring
      rw [hneg]; linarith
    calc 1 - Real.exp (-|u| * x) ≤ |u| * x := h1
      _ ≤ (|u₀| + 2) * x := mul_le_mul_of_nonneg_right (by linarith) hx.le

private lemma tendsto_ou_real_riemannSum (b u : ℝ) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin (n + 1),
        (T / ((n : ℝ) + 1)) * f (u * ouDiscCoeff b T n j))
      atTop (𝓝 (∫ r in (0 : ℝ)..T, f (u * Real.exp (-b * r)))) := by
  have hc_riem := tendsto_ou_charExp_riemannSum b u hT (Complex.continuous_ofReal.comp hf)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc_riem
  have hfn : (Complex.re ∘ fun n : ℕ ↦ ∑ j : Fin (n + 1),
      ((T / ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.ofReal ∘ f) (u * ouDiscCoeff b T n j)) =
      fun n : ℕ ↦ ∑ j : Fin (n + 1), (T / ((n : ℝ) + 1)) * f (u * ouDiscCoeff b T n j) := by
    ext n
    simp only [Function.comp_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hlim_re : Complex.re (∫ r in (0 : ℝ)..T, (Complex.ofReal ∘ f) (u * Real.exp (-b * r))) =
      ∫ r in (0 : ℝ)..T, f (u * Real.exp (-b * r)) := by
    change Complex.re (∫ r in (0 : ℝ)..T, ((f (u * Real.exp (-b * r)) : ℝ) : ℂ)) = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rwa [hfn, hlim_re] at hre

/-- **Laplace transform of an Ornstein–Uhlenbeck stochastic convolution driven by a zero-drift
subordinator**: for $b > 0$, $t \ge 0$, and $\lambda \ge 0$,
$\mathbb{E}[\exp(-\lambda Z_L(t))] = \exp\left(-\int_0^t \Phi_L(\lambda e^{-br})\,dr\right)$. -/
theorem laplace_ouIntegralProcess_subordinator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {Q : Measure ℝ} {b : ℝ} (hb : 0 < b)
    (hL : HasZeroDriftSubordinatorLaw P L Q) {t : ℝ} (ht : 0 ≤ t) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * ouIntegralProcess b L t ω) ∂P =
      Real.exp (-∫ r in (0 : ℝ)..t,
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(lam * Real.exp (-b * r)) * x)) ∂Q) := by
  have hsub : IsSubordinator P L := (hasZeroDriftSubordinatorLaw_iff.mp hL).1
  have hQ : IsSubordinatorLevyMeasure Q := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.1
  have hlap := (hasZeroDriftSubordinatorLaw_iff.mp hL).2.2
  have hP := hsub.1.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp_rw [ouIntegralProcess_zero b (hsub.1.2.2 _)]; simp
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ouDiscCoeff_nonneg hb ht_pos
    let g (n : ℕ) := linGrid 0 t le_rfl ht_pos.le n
    let Δ (n : ℕ) (j : Fin (n + 1)) (ω : Ω) : ℝ :=
      L (g n ((j : ℕ) + 1) : ℝ) ω - L (g n (j : ℕ) : ℝ) ω
    let Z (n : ℕ) (ω : Ω) : ℝ :=
      ouRightApprox b t n (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω)
    have hZ_sum (n : ℕ) (ω : Ω) :
        Z n ω = ∑ j : Fin (n + 1), ouDiscCoeff b t n j * Δ n j ω :=
      ouRightApprox_eq_sum_ouDiscCoeff b ht_pos n (hsub.1.2.2 ω)
    have hZ_nonneg (n : ℕ) (hn : N₀ ≤ n) (ω : Ω) : 0 ≤ Z n ω := by
      rw [hZ_sum n ω]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN₀ n hn j) (sub_nonneg.mpr ?_)
      exact hsub.monotoneOn ω (g n (j : ℕ)).2 (g n ((j : ℕ) + 1)).2
        (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
    let Φ (u : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|u| * x)) ∂Q
    have hΦ_cont : Continuous Φ := continuous_subordinator_laplaceExponent hQ
    have hZ_lap (n : ℕ) (hn : N₀ ≤ n) : (∫ ω, Real.exp (-lam * Z n ω) ∂P) =
        Real.exp (-∑ j : Fin (n + 1), (t / ((n : ℝ) + 1)) * Φ (lam * ouDiscCoeff b t n j)) := by
      have hind := hsub.1.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g n k)
        (fun _ _ hij ↦ monotone_linGrid 0 t le_rfl ht_pos.le n hij)
      have hΔ_meas (j : Fin (n + 1)) : Measurable (Δ n j) :=
        (hsub.1.measurable_eval (g n _).2).sub (hsub.1.measurable_eval (g n _).2)
      have hexp_eq (ω : Ω) : Real.exp (-lam * Z n ω) =
          ∏ j : Fin (n + 1), Real.exp (-(lam * ouDiscCoeff b t n j) * Δ n j ω) := by
        rw [hZ_sum n ω, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ ↦ congr_arg Real.exp (by ring)
      have hprod := hind.integral_fun_prod_comp
        (f := fun j (x : ℝ) ↦ Real.exp (-(lam * ouDiscCoeff b t n j) * x))
        (fun j ↦ (hΔ_meas j).aemeasurable)
        (fun j ↦ (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp (-(lam * ouDiscCoeff b t n j) * x)).aestronglyMeasurable)
      have hprod' :
          (∫ ω, ∏ j : Fin (n + 1), Real.exp (-(lam * ouDiscCoeff b t n j) * Δ n j ω) ∂P) =
          ∏ j : Fin (n + 1), ∫ ω, Real.exp (-(lam * ouDiscCoeff b t n j) * Δ n j ω) ∂P := by
        simpa [Function.comp_apply, Δ] using hprod
      simp_rw [hexp_eq]; rw [hprod', ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hid := hsub.1.identDistrib_sub (g n (j : ℕ)).2
        (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
      have hstep : (g n ((j : ℕ) + 1) : ℝ) - (g n (j : ℕ) : ℝ) = t / ((n : ℝ) + 1) := by
        dsimp only [g]; rw [coe_linGrid, coe_linGrid]; push_cast; ring
      have hg_aem (μ : Measure ℝ) :
          AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(lam * ouDiscCoeff b t n j) * x)) μ :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp (-(lam * ouDiscCoeff b t n j) * x)).aestronglyMeasurable
      have hid_map : P.map (Δ n j) = P.map (L (t / ((n : ℝ) + 1))) := by
        rw [← hstep]; exact hid.map_eq
      have hnonneg_lc : 0 ≤ lam * ouDiscCoeff b t n j := mul_nonneg hlam (hN₀ n hn j)
      rw [← integral_map (hΔ_meas j).aemeasurable (hg_aem _), hid_map,
        integral_map (hsub.1.measurable_eval (by positivity)).aemeasurable (hg_aem _),
        hlap (by positivity) hnonneg_lc]
      dsimp only [Φ]; rw [abs_of_nonneg hnonneg_lc]; congr 1; ring
    have hZ_meas (n : ℕ) : Measurable (Z n) :=
      (measurable_ouRightApprox b t n).comp
        (Measurable.of_eval fun _ ↦ hsub.1.measurable_eval (by positivity))
    have hshift : Tendsto (fun m : ℕ ↦ m + N₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun m hm ↦ le_trans hm (Nat.le_add_right m N₀)⟩
    have hlhs : Tendsto (fun m : ℕ ↦ ∫ ω, Real.exp (-lam * Z (m + N₀) ω) ∂P) atTop
        (𝓝 (∫ ω, Real.exp (-lam * ouIntegralProcess b L t ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-lam * x)).measurable.comp
          (hZ_meas (m + N₀)) |>.aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
            (hZ_nonneg (m + N₀) (Nat.le_add_left N₀ m) ω))
        (ae_of_all _ fun ω ↦ (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul
            ((tendsto_ouRightApprox_ouIntegralProcess b (hsub.1.isCadlag ω) ht_pos).comp hshift))))
    rw [funext fun m ↦ hZ_lap (m + N₀) (Nat.le_add_left N₀ m)] at hlhs
    have hriem := tendsto_ou_real_riemannSum b lam ht_pos hΦ_cont
    have hrhs : Tendsto (fun m : ℕ ↦ Real.exp (-∑ j : Fin (m + N₀ + 1),
        (t / (((m + N₀ : ℕ) : ℝ) + 1)) * Φ (lam * ouDiscCoeff b t (m + N₀) j))) atTop
        (𝓝 (Real.exp (-∫ r in (0 : ℝ)..t, Φ (lam * Real.exp (-b * r))))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hriem.neg).comp hshift
    have heq := tendsto_nhds_unique hlhs hrhs
    rw [heq]; congr 2
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [Φ]; rw [abs_of_nonneg (mul_nonneg hlam (Real.exp_nonneg _))]

/-- **Subordination identity**: for a symmetric OU-NTS integral $Z_Y(t)$ with
mean-reversion rate $b > 0$, volatility $\sigma$, and CTS subordinator $L$ with parameters
$(\alpha, \nu)$, the characteristic function of $Z_Y(t)$ equals the Laplace transform of
$\tilde{Z}_L(t) = \int_0^t e^{-2b(t-s)}\,dL(s)$ evaluated at $\lambda = \sigma^2 u^2 / 2$. -/
theorem charFun_ouSNTSIntegral_eq_laplace_subordinator_ou {b : ℝ} (hb : 0 < b) (σ : ℝ)
    {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (ouSNTSIntegral b σ α ν t ω : ℂ)) ∂(ntsLaw α ν) =
      ((∫ ω₂, Real.exp (-(σ ^ 2 * u ^ 2 / 2) *
          ouIntegralProcess (2 * b) (prmSubordinator (ntsSubordinatorMeasure α ν)) t ω₂)
        ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (ntsSubordinatorMeasure α ν)).poissonLaw) : ℝ) : ℂ) := by
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hY_levy := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have hψ_cont : Continuous (ntsCharExp 0 σ α ν) := continuous_ntsCharExp 0 σ hα1 hν
  rw [ouSNTSIntegral_def,
    charFun_ouIntegralProcess b hY_levy hψ_cont
      (fun s hs v ↦ charFun_ntsProcess 0 σ hα0 hα1 hν hs v) ht u,
    laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub ht
      (by positivity : 0 ≤ σ ^ 2 * u ^ 2 / 2),
    Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity), ntsCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
  have h1α : 0 < 1 - α := by linarith
  have hexp : (Real.exp (-b * r)) ^ 2 = Real.exp (-(2 * b) * r) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hbase_eq : 1 + (ν : ℂ) * (((u * Real.exp (-b * r) : ℝ) : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2) /
      ((1 - α : ℝ) : ℂ) =
      ((1 + ν * (σ ^ 2 * u ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α) : ℝ) : ℂ) := by
    rw [← hexp]
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hbase_eq, ← Complex.ofReal_cpow (by positivity)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- **Exponential integrability of an OU convolution driven by the unit-mean CTS subordinator**
for $\mu < (1 - \alpha) / \nu$. -/
theorem integrable_exp_mul_ouIntegralProcess_ntsSubordinator {α ν b t mu : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 ≤ t)
    (hmu : mu < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (mu *
        ouIntegralProcess b (prmSubordinator (ntsSubordinatorMeasure α ν)) t ω))
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw) := by
  let L := prmSubordinator (ntsSubordinatorMeasure α ν)
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub :=
    (hasZeroDriftSubordinatorLaw_iff.mp (hasZeroDriftSubordinatorLaw_prmSubordinator hQ)).1
  have hmZ : Measurable (ouIntegralProcess b L t) := measurable_ouIntegralProcess b hsub.1 ht
  have hZ_nonneg : ∀ ω, 0 ≤ ouIntegralProcess b L t ω := by
    intro ω
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [ouIntegralProcess_zero b (hsub.1.2.2 ω)]
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ouDiscCoeff_nonneg hb ht_pos
      refine ge_of_tendsto (tendsto_ouRightApprox_ouIntegralProcess b (hsub.1.isCadlag ω) ht_pos)
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
      rw [ouRightApprox_eq_sum_ouDiscCoeff b ht_pos n (hsub.1.2.2 ω)]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN₀ n hn j) (sub_nonneg.mpr ?_)
      exact hsub.monotoneOn ω (linGrid 0 t le_rfl ht_pos.le n (j : ℕ)).2
        (linGrid 0 t le_rfl ht_pos.le n ((j : ℕ) + 1)).2
        (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
  by_cases hmu0 : mu ≤ 0
  · refine Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (mu * x)).measurable.comp hmZ
        |>.aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hmu0 (hZ_nonneg ω)
  · push Not at hmu0
    have hdom := integrable_exp_mul_prmSubordinator_nts hα0 hα1 hν ht hmu
    refine hdom.mono'
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (mu * x)).measurable.comp hmZ
        |>.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hmu0.le)
    rw [ouIntegralProcess_def]
    have hint_nn : 0 ≤ b * ∫ s in (0 : ℝ)..t, Real.exp (-b * (t - s)) * L s ω :=
      mul_nonneg hb.le (intervalIntegral.integral_nonneg ht fun s _ ↦
        mul_nonneg (Real.exp_nonneg _) (prmSubordinator_nonneg ω s))
    linarith

/-- **Moment generating function of an OU convolution driven by the unit-mean CTS subordinator**
for $\mu < (1 - \alpha) / \nu$. -/
theorem mgf_ouIntegralProcess_ntsSubordinator {α ν b t mu : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (ht : 0 ≤ t)
    (hmu : mu < (1 - α) / ν) :
    ∫ ω, Real.exp (mu *
        ouIntegralProcess b (prmSubordinator (ntsSubordinatorMeasure α ν)) t ω)
      ∂(((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw) =
      Real.exp (∫ r in (0 : ℝ)..t,
        ((1 - α) / (α * ν)) * (1 - (1 - ν * (mu * Real.exp (-b * r)) / (1 - α)) ^ α)) := by
  let P_L := ((volume.restrict (Set.Ioi (0 : ℝ))).prod (ntsSubordinatorMeasure α ν)).poissonLaw
  let L := prmSubordinator (ntsSubordinatorMeasure α ν)
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub_law := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hsub := (hasZeroDriftSubordinatorLaw_iff.mp hsub_law).1
  have h1α : 0 < 1 - α := by linarith
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp_rw [ouIntegralProcess_zero b (hsub.1.2.2 _)]; simp
  · by_cases hmu0 : mu ≤ 0
    · have hlam : 0 ≤ -mu := neg_nonneg.mpr hmu0
      have hlap := laplace_ouIntegralProcess_subordinator hb hsub_law ht_pos.le hlam
      simp_rw [neg_neg] at hlap
      rw [hlap]
      congr 1
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [ntsSubordinator_laplace_exponent hα0 hα1 hν (mul_nonneg hlam (Real.exp_nonneg _))]
      ring_nf
    · push Not at hmu0
      let g (n : ℕ) := linGrid 0 t le_rfl ht_pos.le n
      let Δ (n : ℕ) (j : Fin (n + 1)) (ω : Measure (ℝ × ℝ)) : ℝ :=
        L (g n ((j : ℕ) + 1) : ℝ) ω - L (g n (j : ℕ) : ℝ) ω
      let Z (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ :=
        ouRightApprox b t n (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω)
      have hZ_sum (n : ℕ) (ω : Measure (ℝ × ℝ)) :
          Z n ω = ∑ j : Fin (n + 1), ouDiscCoeff b t n j * Δ n j ω :=
        ouRightApprox_eq_sum_ouDiscCoeff b ht_pos n (hsub.1.2.2 ω)
      have hZ_le_L (n : ℕ) (ω : Measure (ℝ × ℝ)) : Z n ω ≤ L t ω := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlast_t : L (((n : ℝ) + 1) * t / ((n : ℝ) + 1)) ω = L t ω := by
          congr 1; field_simp [hn1.ne']
        have h0 : L (g n 0 : ℝ) ω = 0 := by
          have hg0 : (g n 0 : ℝ) = 0 := by dsimp only [g]; rw [coe_linGrid]; ring
          dsimp only [L]; rw [hg0, hsub.1.2.2 ω]
        have hlast : L t ω = ∑ j : Fin (n + 1), Δ n j ω := by
          rw [← hlast_t]
          have h1 := sum_filter_le_sub (g n) L ω n (Fin.last n)
          rw [show Finset.univ.filter (· ≤ Fin.last n) = (Finset.univ : Finset (Fin (n + 1))) by
            ext j; simp [Fin.le_last], h0, sub_zero] at h1
          rw [h1]; congr 1; dsimp only [g]; rw [coe_linGrid, Fin.val_last, zero_add]; push_cast; rfl
        rw [hZ_sum n ω, hlast]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hΔ_nn : 0 ≤ Δ n j ω := sub_nonneg.mpr (hsub.monotoneOn ω (g n (j : ℕ)).2
          (g n ((j : ℕ) + 1)).2
          (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j))))
        exact mul_le_of_le_one_left hΔ_nn (ouDiscCoeff_le_one hb.le ht_pos.le n j)
      let Ψ (u : ℝ) : ℝ :=
        ((1 - α) / (α * ν)) * (1 - (1 - ν * min u mu / (1 - α)) ^ α)
      have hΨ_cont : Continuous Ψ := by
        dsimp only [Ψ]
        refine continuous_const.mul (continuous_const.sub ?_)
        refine Continuous.rpow_const (continuous_const.sub
          ((continuous_const.mul (continuous_id.min continuous_const)).div_const (1 - α)))
          fun u ↦ Or.inl ?_
        have hlt : ν * min u mu / (1 - α) < 1 := by
          rw [div_lt_one h1α]
          exact (mul_le_mul_of_nonneg_left (min_le_right u mu) hν.le).trans_lt
            ((lt_div_iff₀' hν).mp hmu)
        linarith
      have hZ_mgf (n : ℕ) : (∫ ω, Real.exp (mu * Z n ω) ∂P_L) =
          Real.exp (∑ j : Fin (n + 1), (t / ((n : ℝ) + 1)) * Ψ (mu * ouDiscCoeff b t n j)) := by
        have hind := hsub.1.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g n k)
          (fun _ _ hij ↦ monotone_linGrid 0 t le_rfl ht_pos.le n hij)
        have hΔ_meas (j : Fin (n + 1)) : Measurable (Δ n j) :=
          (hsub.1.measurable_eval (g n _).2).sub (hsub.1.measurable_eval (g n _).2)
        have hexp_eq (ω : Measure (ℝ × ℝ)) : Real.exp (mu * Z n ω) =
            ∏ j : Fin (n + 1), Real.exp ((mu * ouDiscCoeff b t n j) * Δ n j ω) := by
          rw [hZ_sum n ω, Finset.mul_sum, Real.exp_sum]
          exact Finset.prod_congr rfl fun j _ ↦ congr_arg Real.exp (by ring)
        have hprod := hind.integral_fun_prod_comp
          (f := fun j (x : ℝ) ↦ Real.exp ((mu * ouDiscCoeff b t n j) * x))
          (fun j ↦ (hΔ_meas j).aemeasurable)
          (fun j ↦ (by fun_prop : Continuous fun x : ℝ ↦
            Real.exp ((mu * ouDiscCoeff b t n j) * x)).aestronglyMeasurable)
        have hprod' : (∫ ω, ∏ j : Fin (n + 1),
            Real.exp ((mu * ouDiscCoeff b t n j) * Δ n j ω) ∂P_L) =
            ∏ j : Fin (n + 1), ∫ ω, Real.exp ((mu * ouDiscCoeff b t n j) * Δ n j ω) ∂P_L := by
          simpa [Function.comp_apply, Δ] using hprod
        simp_rw [hexp_eq]; rw [hprod', Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hid := hsub.1.identDistrib_sub (g n (j : ℕ)).2
          (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
        have hstep : (g n ((j : ℕ) + 1) : ℝ) - (g n (j : ℕ) : ℝ) = t / ((n : ℝ) + 1) := by
          dsimp only [g]; rw [coe_linGrid, coe_linGrid]; push_cast; ring
        have hg_aem (μ' : Measure ℝ) :
            AEStronglyMeasurable (fun x : ℝ ↦ Real.exp ((mu * ouDiscCoeff b t n j) * x)) μ' :=
          (by fun_prop : Continuous fun x : ℝ ↦
            Real.exp ((mu * ouDiscCoeff b t n j) * x)).aestronglyMeasurable
        have hid_map : P_L.map (Δ n j) = P_L.map (L (t / ((n : ℝ) + 1))) := by
          rw [← hstep]; exact hid.map_eq
        have hle_mu : mu * ouDiscCoeff b t n j ≤ mu :=
          mul_le_of_le_one_right hmu0.le (ouDiscCoeff_le_one hb.le ht_pos.le n j)
        rw [← integral_map (hΔ_meas j).aemeasurable (hg_aem _), hid_map,
          integral_map (hsub.1.measurable_eval (by positivity)).aemeasurable (hg_aem _),
          mgf_prmSubordinator_nts hα0 hα1 hν (by positivity) (hle_mu.trans_lt hmu)]
        dsimp only [Ψ]; rw [min_eq_left hle_mu, mul_assoc]
      have hZ_meas (n : ℕ) : Measurable (Z n) :=
        (measurable_ouRightApprox b t n).comp
          (Measurable.of_eval fun _ ↦ hsub.1.measurable_eval (by positivity))
      have hlhs : Tendsto (fun n ↦ ∫ ω, Real.exp (mu * Z n ω) ∂P_L) atTop
          (𝓝 (∫ ω, Real.exp (mu * ouIntegralProcess b L t ω) ∂P_L)) :=
        tendsto_integral_of_dominated_convergence
          (fun ω ↦ Real.exp (mu * L t ω))
          (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (mu * x)).measurable.comp
            (hZ_meas n) |>.aestronglyMeasurable)
          (integrable_exp_mul_prmSubordinator_nts hα0 hα1 hν ht_pos.le hmu)
          (fun n ↦ ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_le_L n ω) hmu0.le))
          (ae_of_all _ fun ω ↦ (Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul
              (tendsto_ouRightApprox_ouIntegralProcess b (hsub.1.isCadlag ω) ht_pos))))
      rw [funext hZ_mgf] at hlhs
      have hriem := tendsto_ou_real_riemannSum b mu ht_pos hΨ_cont
      have hrhs : Tendsto (fun n : ℕ ↦ Real.exp (∑ j : Fin (n + 1),
          (t / ((n : ℝ) + 1)) * Ψ (mu * ouDiscCoeff b t n j))) atTop
          (𝓝 (Real.exp (∫ r in (0 : ℝ)..t, Ψ (mu * Real.exp (-b * r))))) :=
        Real.continuous_exp.continuousAt.tendsto.comp hriem
      have heq := tendsto_nhds_unique hlhs hrhs
      rw [heq]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht_pos.le] at hr
      have hexp_le : Real.exp (-b * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      dsimp only [Ψ]
      rw [min_eq_left (mul_le_of_le_one_right hmu0.le hexp_le)]

end SubordinatorOU

end Papers.arxiv_2105_03071
