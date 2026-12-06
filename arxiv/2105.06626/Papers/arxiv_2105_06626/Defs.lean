module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Stationary Poisson--Nernst--Planck Boundary-Value Definitions

This module defines the canonical real-analytic equations, norms, and observables studied for the
one-dimensional stationary Poisson--Nernst--Planck (PNP) systems on `[0, 1]`, directly on
Mathlib's `ContDiffOn ℝ 2`, `derivWithin`, `iteratedDerivWithin`, `intervalIntegral`, and Bochner
set integrals:

* `Papers.arxiv_2105_06626.singleIonIntegral`,
  `Papers.arxiv_2105_06626.singleIonChargeRatio`,
  `Papers.arxiv_2105_06626.singleIonDensity`, `Papers.arxiv_2105_06626.IsSingleIonSol`: the
  single-ion nonlocal Liouville--Bratu--Gelfand (LBG) boundary-value problem `(1.05)–(1.06)`.
* `Papers.arxiv_2105_06626.IsLBGEigenSol`, `Papers.arxiv_2105_06626.IsLBGEigenSolOnIco`,
  `Papers.arxiv_2105_06626.IsLimitingOuterSol`, `Papers.arxiv_2105_06626.limitOuterSol`: the
  associated nonlinear eigenvalue problem `(1.10)` and its limiting outer problem `(1.12)–(1.13)`.
* `Papers.arxiv_2105_06626.nearFieldPt`, `Papers.arxiv_2105_06626.domainC1Norm`: the
  boundary-layer evaluation points `(1.14)` and the `C¹(D)` supremum norm `(1.15)`.
* `Papers.arxiv_2105_06626.doubleLayerCapacitance`: the double-layer differential/integral
  capacitance functional `(5.01)`.
* `Papers.arxiv_2105_06626.biNonlocalPosIntegral`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol`, `Papers.arxiv_2105_06626.solDiff`: the
  bi-nonlocal charge-conserving Poisson--Boltzmann problem `(1.20)–(1.21)` and comparison
  difference `(4.01)`.

## Main declarations

* `Papers.arxiv_2105_06626.IsSingleIonSol`, `Papers.arxiv_2105_06626.isSingleIonSol_iff`
* `Papers.arxiv_2105_06626.singleIonIntegral_pos_of_continuousOn`
* `Papers.arxiv_2105_06626.IsSingleIonSol.ode_Icc`,
  `Papers.arxiv_2105_06626.IsSingleIonSol.ode_deriv`
* `Papers.arxiv_2105_06626.limitOuterSol_isLimitingOuterSol`
* `Papers.arxiv_2105_06626.domainC1Norm_nonneg`, `Papers.arxiv_2105_06626.domainC1Norm_le_iff`
* `Papers.arxiv_2105_06626.IsChargeConservingSol`,
  `Papers.arxiv_2105_06626.IsChargeConservingSol.ode_Icc`

## Source correspondence

* Equations `(1.05)`, `(1.06)`, `(1.10)`, `(1.12)`, `(1.13)`, `(1.14)`, `(1.15)`, `(1.20)`,
  `(1.21)`, `(4.01)`, and `(5.01)` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped intervalIntegral

namespace Papers.arxiv_2105_06626

/-! ### Single-ion nonlocal LBG system `(1.05)–(1.06)` -/

/-- The normalizing exponential integral `I_λ = ∫_0^1 exp (-u s) ds` appearing in `(1.05)`. -/
noncomputable def singleIonIntegral (u : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-u s)

/-- The nonlocal charge coefficient `J_λ = λ / ∫_0^1 exp (-u s) ds` of `(3.02)`. -/
noncomputable def singleIonChargeRatio (lam : ℝ) (u : ℝ → ℝ) : ℝ :=
  lam / singleIonIntegral u

/-- The net charge density `ρ_λ(r) = λ exp (-u r) / ∫_0^1 exp (-u s) ds` of `(1.05)`. -/
noncomputable def singleIonDensity (lam : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  singleIonChargeRatio lam u * Real.exp (-u r)

/-- Predicate asserting that `u ∈ C²([0, 1])` solves the single-ion nonlocal LBG boundary-value
problem `(1.05)–(1.06)`: `-u''(r) = ρ_λ(r)` on `(0, 1)` with `u(0) = u'(0) = 0`. -/
def IsSingleIonSol (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 1) ∧
    u 0 = 0 ∧
    derivWithin u (Icc 0 1) 0 = 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 u (Icc 0 1) r = singleIonDensity lam u r

theorem singleIonIntegral_def (u : ℝ → ℝ) :
    singleIonIntegral u = ∫ s in (0 : ℝ)..1, Real.exp (-u s) :=
  rfl

theorem singleIonChargeRatio_def (lam : ℝ) (u : ℝ → ℝ) :
    singleIonChargeRatio lam u = lam / singleIonIntegral u :=
  rfl

theorem singleIonDensity_def (lam : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    singleIonDensity lam u r = singleIonChargeRatio lam u * Real.exp (-u r) :=
  rfl

theorem singleIonDensity_eq_div (lam : ℝ) (u : ℝ → ℝ) (r : ℝ) :
    singleIonDensity lam u r = lam * Real.exp (-u r) / singleIonIntegral u := by
  rw [singleIonDensity_def, singleIonChargeRatio_def, div_mul_eq_mul_div]

theorem isSingleIonSol_iff {lam : ℝ} {u : ℝ → ℝ} :
    IsSingleIonSol lam u ↔
      ContDiffOn ℝ 2 u (Icc 0 1) ∧
        u 0 = 0 ∧
        derivWithin u (Icc 0 1) 0 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 u (Icc 0 1) r = singleIonDensity lam u r :=
  Iff.rfl

/-- If `u₁` and `u₂` agree on `[0, 1]`, their exponential integrals agree. -/
theorem singleIonIntegral_congr {u₁ u₂ : ℝ → ℝ} (h : EqOn u₁ u₂ (Icc 0 1)) :
    singleIonIntegral u₁ = singleIonIntegral u₂ := by
  simp only [singleIonIntegral]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [h hs]

/-- If `u₁` and `u₂` agree on `[0, 1]`, their nonlocal ratios agree. -/
theorem singleIonChargeRatio_congr {lam : ℝ} {u₁ u₂ : ℝ → ℝ} (h : EqOn u₁ u₂ (Icc 0 1)) :
    singleIonChargeRatio lam u₁ = singleIonChargeRatio lam u₂ := by
  simp only [singleIonChargeRatio, singleIonIntegral_congr h]

/-- If `u₁` and `u₂` agree on `[0, 1]`, their net charge densities agree on `[0, 1]`. -/
theorem singleIonDensity_congr {lam : ℝ} {u₁ u₂ : ℝ → ℝ} (h : EqOn u₁ u₂ (Icc 0 1))
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    singleIonDensity lam u₁ r = singleIonDensity lam u₂ r := by
  simp only [singleIonDensity, singleIonChargeRatio_congr h, h hr]

/-- The normalizing integral `∫_0^1 exp (-u s) ds` is strictly positive for continuous `u`. -/
theorem singleIonIntegral_pos_of_continuousOn {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    0 < singleIonIntegral u := by
  rw [singleIonIntegral]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
  · exact (Real.continuous_exp.comp_continuousOn hu.neg)
  · intro s _
    exact (Real.exp_pos _).le
  · exact Real.exp_pos _

/-- If `u` satisfies `IsSingleIonSol lam u`, it is `C²` on `[0, 1]`. -/
theorem IsSingleIonSol.contDiffOn {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    ContDiffOn ℝ 2 u (Icc 0 1) :=
  h.1

/-- If `u` satisfies `IsSingleIonSol lam u`, then `u 0 = 0`. -/
theorem IsSingleIonSol.val_zero {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    u 0 = 0 :=
  h.2.1

/-- If `u` satisfies `IsSingleIonSol lam u`, then `derivWithin u (Icc 0 1) 0 = 0`. -/
theorem IsSingleIonSol.derivWithin_zero {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    derivWithin u (Icc 0 1) 0 = 0 :=
  h.2.2.1

/-- If `u` satisfies `IsSingleIonSol lam u`, it solves `-u''(r) = ρ_λ(r)` on `(0, 1)`. -/
theorem IsSingleIonSol.ode {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    -iteratedDerivWithin 2 u (Icc 0 1) r = singleIonDensity lam u r :=
  h.2.2.2 r hr

theorem IsSingleIonSol.continuousOn {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    ContinuousOn u (Icc 0 1) :=
  h.contDiffOn.continuousOn

theorem IsSingleIonSol.singleIonIntegral_pos {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) : 0 < singleIonIntegral u :=
  singleIonIntegral_pos_of_continuousOn h.continuousOn

/-- On the open interior `(0, 1)`, `iteratedDerivWithin 2 f (Icc 0 1)` equals `deriv (deriv f)`. -/
theorem iteratedDerivWithin_two_Icc_eq_deriv_deriv {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin 2 f (Icc 0 1) r = deriv (deriv f) r := by
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  rw [iteratedDerivWithin_succ (n := 1), derivWithin_of_mem_nhds hmem]
  have hev : iteratedDerivWithin 1 f (Icc 0 1) =ᶠ[𝓝 r] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [iteratedDerivWithin_one]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  exact hev.deriv_eq

/-- On the open interior `(0, 1)`, `derivWithin f (Icc 0 1)` equals `deriv f`. -/
theorem derivWithin_Icc_eq_deriv {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    derivWithin f (Icc 0 1) r = deriv f r :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)

/-- For `r ∈ [0, 1)`, `derivWithin f (Icc 0 1) r` agrees with `derivWithin f (Ico 0 1) r`. -/
theorem derivWithin_Icc_eq_Ico {f : ℝ → ℝ} {r : ℝ} (hr : r < 1) :
    derivWithin f (Icc 0 1) r = derivWithin f (Ico 0 1) r := by
  have h_eq : Icc (0 : ℝ) 1 ∩ Iio 1 = Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩
  rw [← h_eq, derivWithin_inter (Iio_mem_nhds hr)]

/-- An `IsSingleIonSol` satisfies `-deriv (deriv u) r = singleIonDensity lam u r` on `(0, 1)`. -/
theorem IsSingleIonSol.ode_deriv {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    -deriv (deriv u) r = singleIonDensity lam u r := by
  rw [← iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
  exact h.ode hr

/-- By continuity of `u''` and `ρ_λ` on `[0, 1]`, the ODE extends to all of `[0, 1]`. -/
theorem IsSingleIonSol.ode_Icc {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    -iteratedDerivWithin 2 u (Icc 0 1) r = singleIonDensity lam u r := by
  have hc1 : ContinuousOn (fun x ↦ -iteratedDerivWithin 2 u (Icc 0 1) x) (Icc 0 1) :=
    (h.contDiffOn.continuousOn_iteratedDerivWithin (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)).neg
  have hc2 : ContinuousOn (singleIonDensity lam u) (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)
  have hclo : r ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo zero_ne_one]
  have hne : (𝓝[Ioo (0 : ℝ) 1] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
  exact tendsto_nhds_unique_of_eventuallyEq ((hc1 r hr).mono Ioo_subset_Icc_self)
    ((hc2 r hr).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall fun _ hx ↦ h.ode hx)

/-- `derivWithin u (Icc 0 1)` has `Icc 0 1`-derivative `-ρ_λ` at every `r ∈ [0, 1]`. -/
theorem IsSingleIonSol.hasDerivWithinAt_derivWithin {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (derivWithin u (Icc 0 1)) (-singleIonDensity lam u r) (Icc 0 1) r := by
  have hd_cont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) := by
    have h1 : ContDiffOn ℝ 1 u (Icc 0 1) := h.contDiffOn.of_le one_le_two
    exact h1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h2_cont : ContinuousOn (fun x ↦ -singleIonDensity lam u x) (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).neg
  refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hd_cont h2_cont (fun x hx ↦ ?_) hr
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd_it : HasDerivWithinAt (iteratedDerivWithin 1 u (Icc 0 1))
      (iteratedDerivWithin 2 u (Icc 0 1) x) (Icc 0 1) x := by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact ((h.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd_it
  have h_ode := h.ode hx
  have h_neg : iteratedDerivWithin 2 u (Icc 0 1) x = -singleIonDensity lam u x := by linarith
  rw [h_neg] at hd_it
  exact hd_it.hasDerivAt hmem

/-- `u` has `Icc 0 1`-derivative `derivWithin u (Icc 0 1) r` at every `r ∈ [0, 1]`. -/
theorem IsSingleIonSol.hasDerivWithinAt {lam : ℝ} {u : ℝ → ℝ}
    (h : IsSingleIonSol lam u) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt u (derivWithin u (Icc 0 1) r) (Icc 0 1) r :=
  ((h.contDiffOn.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt

/-- Solutions to `IsSingleIonSol` are preserved by equality on `[0, 1]`. -/
theorem IsSingleIonSol.congr {lam : ℝ} {u₁ u₂ : ℝ → ℝ} (h₁ : IsSingleIonSol lam u₁)
    (heq : EqOn u₁ u₂ (Icc 0 1)) : IsSingleIonSol lam u₂ := by
  refine ⟨h₁.contDiffOn.congr heq.symm, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [← heq (left_mem_Icc.mpr zero_le_one), h₁.val_zero]
  · rw [derivWithin_congr heq.symm (heq (left_mem_Icc.mpr zero_le_one)).symm]
    exact h₁.derivWithin_zero
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have h_it : iteratedDerivWithin 2 u₂ (Icc 0 1) r = iteratedDerivWithin 2 u₁ (Icc 0 1) r := by
      rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr,
        iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
      have hev : u₂ =ᶠ[𝓝 r] u₁ := eventually_of_mem hmem heq.symm
      exact hev.deriv.deriv_eq
    rw [h_it, ← singleIonDensity_congr heq (Ioo_subset_Icc_self hr)]
    exact h₁.ode hr

/-! ### Nonlinear eigenvalue problem `(1.10)` and limiting outer problem `(1.12)–(1.13)` -/

/-- The nonlinear LBG eigenvalue problem `(1.10)` on `[0, 1]`: `-U''(r) = κ exp (-U r)` on
`(0, 1)` with `U(0) = U'(0) = 0`. -/
def IsLBGEigenSol (kappa : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (Icc 0 1) ∧
    U 0 = 0 ∧
    derivWithin U (Icc 0 1) 0 = 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 U (Icc 0 1) r = kappa * Real.exp (-U r)

/-- The nonlinear LBG eigenvalue problem `(1.10)` / `(1.12)` on the half-open domain `[0, 1)`,
allowing boundary blow-up at `r = 1`. -/
def IsLBGEigenSolOnIco (kappa : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 U (Ico 0 1) ∧
    U 0 = 0 ∧
    derivWithin U (Ico 0 1) 0 = 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 U (Ico 0 1) r = kappa * Real.exp (-U r)

/-- The limiting outer boundary-value problem `(1.12)`: `IsLBGEigenSolOnIco (π ^ 2 / 2)`. -/
def IsLimitingOuterSol (U : ℝ → ℝ) : Prop :=
  IsLBGEigenSolOnIco (Real.pi ^ 2 / 2) U

/-- The explicit zeroth-order outer solution `U(r) = 2 log cos (π r / 2)` of `(1.13)`. -/
noncomputable def limitOuterSol (r : ℝ) : ℝ :=
  2 * Real.log (Real.cos (Real.pi / 2 * r))

theorem limitOuterSol_def (r : ℝ) :
    limitOuterSol r = 2 * Real.log (Real.cos (Real.pi / 2 * r)) :=
  rfl

@[simp]
theorem limitOuterSol_zero : limitOuterSol 0 = 0 := by
  simp [limitOuterSol]

theorem isLBGEigenSol_iff {kappa : ℝ} {U : ℝ → ℝ} :
    IsLBGEigenSol kappa U ↔
      ContDiffOn ℝ 2 U (Icc 0 1) ∧
        U 0 = 0 ∧
        derivWithin U (Icc 0 1) 0 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 U (Icc 0 1) r = kappa * Real.exp (-U r) :=
  Iff.rfl

theorem isLBGEigenSolOnIco_iff {kappa : ℝ} {U : ℝ → ℝ} :
    IsLBGEigenSolOnIco kappa U ↔
      ContDiffOn ℝ 2 U (Ico 0 1) ∧
        U 0 = 0 ∧
        derivWithin U (Ico 0 1) 0 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, -iteratedDerivWithin 2 U (Ico 0 1) r = kappa * Real.exp (-U r) :=
  Iff.rfl

theorem isLimitingOuterSol_iff {U : ℝ → ℝ} :
    IsLimitingOuterSol U ↔ IsLBGEigenSolOnIco (Real.pi ^ 2 / 2) U :=
  Iff.rfl

/-- An `IsSingleIonSol` solves `IsLBGEigenSol (singleIonChargeRatio lam u) u`. -/
theorem IsSingleIonSol.isLBGEigenSol {lam : ℝ} {u : ℝ → ℝ} (h : IsSingleIonSol lam u) :
    IsLBGEigenSol (singleIonChargeRatio lam u) u :=
  ⟨h.contDiffOn, h.val_zero, h.derivWithin_zero, h.2.2.2⟩

/-- `limitOuterSol` satisfies the limiting equation `(1.12)` on `[0, 1)`. -/
theorem limitOuterSol_isLimitingOuterSol : IsLimitingOuterSol limitOuterSol := by
  have hcos_pos : ∀ r ∈ Ico (0 : ℝ) 1, 0 < Real.cos (Real.pi / 2 * r) := fun r hr ↦ by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hr.1]
    · nlinarith [Real.pi_pos, hr.2]
  have h_c2 : ContDiffOn ℝ 2 limitOuterSol (Ico 0 1) := by
    change ContDiffOn ℝ 2 (fun r ↦ 2 * Real.log (Real.cos (Real.pi / 2 * r))) (Ico 0 1)
    refine contDiffOn_const.mul (ContDiffOn.log ?_ (fun r hr ↦ (hcos_pos r hr).ne'))
    exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hderiv : ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivAt limitOuterSol (-Real.pi * Real.tan (Real.pi / 2 * r)) r := by
    intro r hr
    have hc : Real.cos (Real.pi / 2 * r) ≠ 0 := (hcos_pos r hr).ne'
    have hinner : HasDerivAt (fun x ↦ Real.pi / 2 * x) (Real.pi / 2) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
    have hlog := (hinner.cos).log hc
    change HasDerivAt (fun y ↦ 2 * Real.log (Real.cos (Real.pi / 2 * y))) _ r
    convert hlog.const_mul (2 : ℝ) using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  refine ⟨h_c2, limitOuterSol_zero, ?_, fun r hr ↦ ?_⟩
  · exact ((hderiv 0 (left_mem_Ico.mpr zero_lt_one)).hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Ico (0 : ℝ) 1) 0 (left_mem_Ico.mpr zero_lt_one)) |>.trans (by simp)
  · have hmem : Ico (0 : ℝ) 1 ∈ 𝓝 r :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self
    rw [iteratedDerivWithin_succ (n := 1), derivWithin_of_mem_nhds hmem]
    have h_it1 : iteratedDerivWithin 1 limitOuterSol (Ico 0 1) =ᶠ[𝓝 r]
        fun x ↦ -Real.pi * Real.tan (Real.pi / 2 * x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      rw [iteratedDerivWithin_one]
      exact (hderiv x (Ioo_subset_Ico_self hx)).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Ico (0 : ℝ) 1) x (Ioo_subset_Ico_self hx))
    have hc : Real.cos (Real.pi / 2 * r) ≠ 0 := (hcos_pos r (Ioo_subset_Ico_self hr)).ne'
    have hinner : HasDerivAt (fun x ↦ Real.pi / 2 * x) (Real.pi / 2) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
    have htan : HasDerivAt (fun x ↦ -Real.pi * Real.tan (Real.pi / 2 * x))
        (-Real.pi * (1 / Real.cos (Real.pi / 2 * r) ^ 2 * (Real.pi / 2))) r :=
      ((Real.hasDerivAt_tan hc).comp r hinner).const_mul (-Real.pi)
    rw [h_it1.deriv_eq, htan.deriv]
    have hexp : Real.exp (-limitOuterSol r) = (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 := by
      rw [limitOuterSol_def, show -(2 * Real.log (Real.cos (Real.pi / 2 * r))) =
        Real.log ((Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) by
        rw [Real.log_pow, Real.log_inv]; ring]
      exact Real.exp_log (pow_pos (inv_pos.mpr (hcos_pos r (Ioo_subset_Ico_self hr))) 2)
    rw [hexp]
    ring

/-! ### Near-field point `(1.14)`, `C¹` norm `(1.15)`, and capacitance `(5.01)` -/

/-- The near-field evaluation point `r_{p, α}^λ = 1 - p / λ ^ α` of `(1.14)`. -/
noncomputable def nearFieldPt (p alpha lam : ℝ) : ℝ :=
  1 - p / lam ^ alpha

theorem nearFieldPt_def (p alpha lam : ℝ) :
    nearFieldPt p alpha lam = 1 - p / lam ^ alpha :=
  rfl

/-- For `p > 0` and `α > 0`, `r_{p, α}^λ` eventually lies in `(0, 1)` as `λ → ∞`. -/
theorem nearFieldPt_mem_Ioo {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha) :
    ∀ᶠ lam in atTop, nearFieldPt p alpha lam ∈ Ioo (0 : ℝ) 1 := by
  have ht : Tendsto (fun lam : ℝ ↦ p / lam ^ alpha) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha)
  filter_upwards [ht.eventually_mem (Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) one_pos),
    eventually_gt_atTop (0 : ℝ)] with lam hlt hlam
  have hpos : 0 < p / lam ^ alpha := div_pos hp (Real.rpow_pos_of_pos hlam alpha)
  exact ⟨by dsimp [nearFieldPt]; linarith [hlt.2], by dsimp [nearFieldPt]; linarith⟩

/-- The `C¹(D)` supremum norm `‖f‖_{C¹(D)} = sup_{r ∈ D} (|f r| + |f' r|)` of `(1.15)`, where
derivatives are taken within `[0, 1]` so endpoint derivatives on `[0, 1]` are one-sided. -/
noncomputable def domainC1Norm (D : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' D)

theorem domainC1Norm_def (D : Set ℝ) (f : ℝ → ℝ) :
    domainC1Norm D f = sSup ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' D) :=
  rfl

@[simp]
theorem domainC1Norm_empty (f : ℝ → ℝ) : domainC1Norm ∅ f = 0 := by
  simp [domainC1Norm]

@[simp]
theorem domainC1Norm_zero (D : Set ℝ) : domainC1Norm D 0 = 0 := by
  by_cases hD : D.Nonempty
  · rw [domainC1Norm_def]
    have himg : (fun r ↦ |(0 : ℝ → ℝ) r| + |derivWithin (0 : ℝ → ℝ) (Icc 0 1) r|) '' D = {0} := by
      ext y
      simp only [Pi.zero_apply, abs_zero, derivWithin_zero, zero_add, mem_image,
        mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨r, hr⟩ := hD; exact ⟨r, hr, rfl⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hD, domainC1Norm_empty]

theorem domainC1Norm_nonneg (D : Set ℝ) (f : ℝ → ℝ) : 0 ≤ domainC1Norm D f := by
  rw [domainC1Norm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem le_domainC1Norm {D : Set ℝ} {f : ℝ → ℝ}
    (hbdd : BddAbove ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' D))
    {r : ℝ} (hr : r ∈ D) :
    |f r| + |derivWithin f (Icc 0 1) r| ≤ domainC1Norm D f :=
  le_csSup hbdd ⟨r, hr, rfl⟩

theorem domainC1Norm_le_iff {D : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : BddAbove ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' D)) :
    domainC1Norm D f ≤ C ↔ ∀ r ∈ D, |f r| + |derivWithin f (Icc 0 1) r| ≤ C := by
  by_cases hD : D.Nonempty
  · rw [domainC1Norm_def, csSup_le_iff hbdd (hD.image _)]
    constructor
    · intro h r hr; exact h _ ⟨r, hr, rfl⟩
    · rintro h _ ⟨r, hr, rfl⟩; exact h r hr
  · rw [Set.not_nonempty_iff_eq_empty.mp hD, domainC1Norm_empty]
    simp [hC]

/-- Boundedness of pointwise `C¹` values on any compact subset of `[0, 1]` for `f ∈ C¹([0, 1])`. -/
theorem bddAbove_c1Values_of_contDiffOn_Icc {D : Set ℝ} (hD : IsCompact D) (hsub : D ⊆ Icc 0 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    BddAbove ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' D) := by
  have hc : ContinuousOn (fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) D :=
    ((hf.continuousOn.mono hsub).abs).add
      (((hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hsub).abs)
  exact (hD.image_of_continuousOn hc).bddAbove

/-- Boundedness of pointwise `C¹` values on any compact subset of `[0, 1)` for `f ∈ C¹([0, 1))`. -/
theorem bddAbove_c1Values_of_contDiffOn_Ico {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ico 0 1)) :
    BddAbove ((fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|) '' K) := by
  have h_eq : EqOn (fun r ↦ |f r| + |derivWithin f (Icc 0 1) r|)
      (fun r ↦ |f r| + |derivWithin f (Ico 0 1) r|) K := fun r hr ↦ by
    dsimp only
    rw [derivWithin_Icc_eq_Ico (hsub hr).2]
  have hc : ContinuousOn (fun r ↦ |f r| + |derivWithin f (Ico 0 1) r|) K :=
    ((hf.continuousOn.mono hsub).abs).add
      (((hf.continuousOn_derivWithin (uniqueDiffOn_Ico (0 : ℝ) 1) le_rfl).mono hsub).abs)
  exact (hK.image_of_continuousOn (hc.congr h_eq)).bddAbove

/-- The double-layer differential capacitance `C^+(u_λ; K)` defined in `(5.01)`. -/
noncomputable def doubleLayerCapacitance (lam : ℝ) (u : ℝ → ℝ) (K : Set ℝ) : ℝ :=
  |∫ r in K, singleIonDensity lam u r / lam| /
    sSup {d : ℝ | ∃ x ∈ closure K, ∃ y ∈ closure K, d = |u x - u y|}

theorem doubleLayerCapacitance_def (lam : ℝ) (u : ℝ → ℝ) (K : Set ℝ) :
    doubleLayerCapacitance lam u K =
      |∫ r in K, singleIonDensity lam u r / lam| /
        sSup {d : ℝ | ∃ x ∈ closure K, ∃ y ∈ closure K, d = |u x - u y|} :=
  rfl

/-! ### Bi-nonlocal charge-conserving Poisson--Boltzmann system `(1.20)–(1.21)` -/

/-- The positive exponential integral `∫_0^1 exp (v s) ds` appearing in `(1.20)`. -/
noncomputable def biNonlocalPosIntegral (v : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (v s)

theorem biNonlocalPosIntegral_def (v : ℝ → ℝ) :
    biNonlocalPosIntegral v = ∫ s in (0 : ℝ)..1, Real.exp (v s) :=
  rfl

/-- `biNonlocalPosIntegral` is strictly positive for continuous `v` on `[0, 1]`. -/
theorem biNonlocalPosIntegral_pos_of_continuousOn {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) : 0 < biNonlocalPosIntegral v := by
  rw [biNonlocalPosIntegral]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
  · exact Real.continuous_exp.comp_continuousOn hv
  · intro s _
    exact (Real.exp_pos _).le
  · exact Real.exp_pos _

/-- If `v₁` and `v₂` agree on `[0, 1]`, their positive exponential integrals agree. -/
theorem biNonlocalPosIntegral_congr {v₁ v₂ : ℝ → ℝ} (h : EqOn v₁ v₂ (Icc 0 1)) :
    biNonlocalPosIntegral v₁ = biNonlocalPosIntegral v₂ := by
  simp only [biNonlocalPosIntegral]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [h hs]

/-- Predicate asserting that `v ∈ C²([0, 1])` solves the bi-nonlocal charge-conserving
Poisson--Boltzmann boundary-value problem `(1.20)–(1.21)`:
`v''(r) = μ exp (v r) / ∫_0^1 exp v - λ exp (-v r) / ∫_0^1 exp (-v)` on `(0, 1)` with
`v(0) = v'(0) = 0`. -/
def IsChargeConservingSol (mu lam : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Icc 0 1) ∧
    v 0 = 0 ∧
    derivWithin v (Icc 0 1) 0 = 0 ∧
    ∀ r ∈ Ioo (0 : ℝ) 1,
      iteratedDerivWithin 2 v (Icc 0 1) r =
        mu * Real.exp (v r) / biNonlocalPosIntegral v -
          lam * Real.exp (-v r) / singleIonIntegral v

theorem isChargeConservingSol_iff {mu lam : ℝ} {v : ℝ → ℝ} :
    IsChargeConservingSol mu lam v ↔
      ContDiffOn ℝ 2 v (Icc 0 1) ∧
        v 0 = 0 ∧
        derivWithin v (Icc 0 1) 0 = 0 ∧
        ∀ r ∈ Ioo (0 : ℝ) 1,
          iteratedDerivWithin 2 v (Icc 0 1) r =
            mu * Real.exp (v r) / biNonlocalPosIntegral v -
              lam * Real.exp (-v r) / singleIonIntegral v :=
  Iff.rfl

theorem IsChargeConservingSol.contDiffOn {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : ContDiffOn ℝ 2 v (Icc 0 1) :=
  h.1

theorem IsChargeConservingSol.val_zero {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : v 0 = 0 :=
  h.2.1

theorem IsChargeConservingSol.derivWithin_zero {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : derivWithin v (Icc 0 1) 0 = 0 :=
  h.2.2.1

theorem IsChargeConservingSol.ode {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin 2 v (Icc 0 1) r =
      mu * Real.exp (v r) / biNonlocalPosIntegral v -
        lam * Real.exp (-v r) / singleIonIntegral v :=
  h.2.2.2 r hr

theorem IsChargeConservingSol.continuousOn {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : ContinuousOn v (Icc 0 1) :=
  h.contDiffOn.continuousOn

theorem IsChargeConservingSol.posIntegral_pos {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : 0 < biNonlocalPosIntegral v :=
  biNonlocalPosIntegral_pos_of_continuousOn h.continuousOn

theorem IsChargeConservingSol.negIntegral_pos {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) : 0 < singleIonIntegral v :=
  singleIonIntegral_pos_of_continuousOn h.continuousOn

/-- By continuity on `[0, 1]`, equation `(1.20)` extends to every `r ∈ [0, 1]`. -/
theorem IsChargeConservingSol.ode_Icc {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 v (Icc 0 1) r =
      mu * Real.exp (v r) / biNonlocalPosIntegral v -
        lam * Real.exp (-v r) / singleIonIntegral v := by
  have hc1 : ContinuousOn (iteratedDerivWithin 2 v (Icc 0 1)) (Icc 0 1) :=
    h.contDiffOn.continuousOn_iteratedDerivWithin (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)
  have hc2 : ContinuousOn
      (fun x ↦ mu * Real.exp (v x) / biNonlocalPosIntegral v -
        lam * Real.exp (-v x) / singleIonIntegral v) (Icc 0 1) :=
    ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn h.continuousOn)).div_const _).sub
        ((continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).div_const _)
  have hclo : r ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  have hne : (𝓝[Ioo (0 : ℝ) 1] r).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclo
  exact tendsto_nhds_unique_of_eventuallyEq ((hc1 r hr).mono Ioo_subset_Icc_self)
    ((hc2 r hr).mono Ioo_subset_Icc_self) (eventually_nhdsWithin_of_forall fun _ hx ↦ h.ode hx)

/-- `derivWithin v (Icc 0 1)` has `Icc 0 1`-derivative equal to the RHS of `(1.20)` on `[0, 1]`. -/
theorem IsChargeConservingSol.hasDerivWithinAt_derivWithin {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (derivWithin v (Icc 0 1))
      (mu * Real.exp (v r) / biNonlocalPosIntegral v -
        lam * Real.exp (-v r) / singleIonIntegral v)
      (Icc 0 1) r := by
  have hd_cont : ContinuousOn (derivWithin v (Icc 0 1)) (Icc 0 1) :=
    (h.contDiffOn.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h2_cont : ContinuousOn
      (fun x ↦ mu * Real.exp (v x) / biNonlocalPosIntegral v -
        lam * Real.exp (-v x) / singleIonIntegral v) (Icc 0 1) :=
    ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn h.continuousOn)).div_const _).sub
        ((continuousOn_const.mul
          (Real.continuous_exp.comp_continuousOn h.continuousOn.neg)).div_const _)
  refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hd_cont h2_cont (fun x hx ↦ ?_) hr
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hd_it : HasDerivWithinAt (iteratedDerivWithin 1 v (Icc 0 1))
      (iteratedDerivWithin 2 v (Icc 0 1) x) (Icc 0 1) x := by
    rw [iteratedDerivWithin_succ (n := 1)]
    exact ((h.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (n := 2) (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd_it
  rw [h.ode hx] at hd_it
  exact hd_it.hasDerivAt hmem

/-- `v` has `Icc 0 1`-derivative `derivWithin v (Icc 0 1) r` at every `r ∈ [0, 1]`. -/
theorem IsChargeConservingSol.hasDerivWithinAt {mu lam : ℝ} {v : ℝ → ℝ}
    (h : IsChargeConservingSol mu lam v) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt v (derivWithin v (Icc 0 1) r) (Icc 0 1) r :=
  ((h.contDiffOn.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt

/-- Solutions to `IsChargeConservingSol` are preserved by equality on `[0, 1]`. -/
theorem IsChargeConservingSol.congr {mu lam : ℝ} {v₁ v₂ : ℝ → ℝ}
    (h₁ : IsChargeConservingSol mu lam v₁) (heq : EqOn v₁ v₂ (Icc 0 1)) :
    IsChargeConservingSol mu lam v₂ := by
  refine ⟨h₁.contDiffOn.congr heq.symm, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [← heq (left_mem_Icc.mpr zero_le_one), h₁.val_zero]
  · rw [derivWithin_congr heq.symm (heq (left_mem_Icc.mpr zero_lt_one.le)).symm]
    exact h₁.derivWithin_zero
  · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have h_it : iteratedDerivWithin 2 v₂ (Icc 0 1) r = iteratedDerivWithin 2 v₁ (Icc 0 1) r := by
      rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hr,
        iteratedDerivWithin_two_Icc_eq_deriv_deriv hr]
      have hev : v₂ =ᶠ[𝓝 r] v₁ := eventually_of_mem hmem heq.symm
      exact hev.deriv.deriv_eq
    rw [h_it, ← biNonlocalPosIntegral_congr heq, ← singleIonIntegral_congr heq,
      ← heq (Ioo_subset_Icc_self hr)]
    exact h₁.ode hr

/-- The comparison difference `w_{μ,λ} = v_{μ,λ} - u_λ` defined in `(4.01)`. -/
def solDiff (v u : ℝ → ℝ) (r : ℝ) : ℝ := v r - u r

@[simp]
theorem solDiff_apply (v u : ℝ → ℝ) (r : ℝ) : solDiff v u r = v r - u r :=
  rfl

theorem solDiff_def (v u : ℝ → ℝ) : solDiff v u = fun r ↦ v r - u r :=
  rfl

end Papers.arxiv_2105_06626
