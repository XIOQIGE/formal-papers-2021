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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2104_10537.SolutionDefs
public import TauCeti.MeasureTheory.Measure.Stieltjes

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Density Measure, Momentum Potential, and Boundary Velocity Sign Characterization

This module constructs the right-continuous Stieltjes density measure $\rho(\cdot, t) =
\partial_x m(\cdot, t)$ with its interior restriction on $(0, \infty)$, the cumulative momentum
potential $q(x, t)$, and the sharp boundary-trace sign characterization for $u(0^+, t)$ in the
one-dimensional pressureless gas dynamics initial-boundary value problem (`arXiv:2104.10537v1`) on
$x \ge 0$, $t > 0$ under standard Lean axioms.

## Main declarations

- `massStieltjes`, `densityMeasure`, `interiorMassMeasure`: bundled Stieltjes function and Radon
  density measures on $\mathbb{R}$ and $(0, \infty)$, with `ae_eq_massStieltjes`,
  `densityMeasure_Iio_zero`, boundary atom formulas at $\{0\}$, interior shock/contact atom
  formulas, distributional derivative identity
  `integral_interiorMassMeasure_eq_neg_integral_deriv_mul`, and measurable-family theorems
  `measurable_densityMeasure` and `measurable_interiorMassMeasure`.
- `momentumPotential`: generalized momentum potential $q(x, t)$, with branch rewrites, joint Borel
  measurability `measurable_momentumPotential_prod_Ici`, mass-variation bound
  `abs_momentumPotential_sub_le_mul_massPotential_sub`, one-sided spatial limits, `atTop` limit,
  and Rankine--Hugoniot jump identity `rightLim_momentumPotential_sub_leftLim`.
- `tendsto_velocity_nhdsGT_zero_of_initPotential_le`,
  `exists_neg_tendsto_velocity_nhdsGT_zero_of_lt`,
  `eventually_velocity_pos_nhdsGT_zero_of_bdryPotential_lt`,
  `initPotential_le_bdryPotential_of_tendsto_velocity_neg`,
  `exists_neg_tendsto_velocity_nhdsGT_zero_iff`: boundary velocity right-limit sign
  characterization at $x = 0^+$, together with active non-vacuity witnesses.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Definition ``, equation `\eqref{e3.1}` (lines 911--916): `momentumPotential`,
    `abs_momentumPotential_sub_le_mul_massPotential_sub`, `rightLim_momentumPotential_sub_leftLim`.
  - Definition `` (lines 1214--1224): `massStieltjes`, `densityMeasure`,
    `interiorMassMeasure`, `densityMeasure_singleton_zero_of_bdry_lt`,
    `densityMeasure_singleton_zero_of_init_le`,
    `integral_interiorMassMeasure_eq_neg_integral_deriv_mul`.
  - Lemma `` (lines 1225--1248):
    `tendsto_velocity_nhdsGT_zero_of_initPotential_le`,
    `exists_neg_tendsto_velocity_nhdsGT_zero_of_lt`,
    `eventually_velocity_pos_nhdsGT_zero_of_bdryPotential_lt`,
    `initPotential_le_bdryPotential_of_tendsto_velocity_neg`,
    `exists_neg_tendsto_velocity_nhdsGT_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Stieltjes Function, Radon Density Measure `densityMeasure`, and Interior Measure -/

section DensityMeasure

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Right-continuous Stieltjes function `m⁺(·, t)` associated to the monotone function
`x ↦ massPotential ρ₀ u₀ ρ_b u_b x t` for `t ∈ ℝ`. -/
noncomputable def massStieltjes (t : ℝ) : StieltjesFunction ℝ :=
  (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).stieltjesFunction

/-- Unfolding equation for `massStieltjes`. -/
theorem massStieltjes_def (t : ℝ) :
    massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).stieltjesFunction := rfl

@[simp, grind =]
theorem massStieltjes_apply (t x : ℝ) :
    massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x := rfl

/-- Radon density measure `ρ(·, t)` on `ℝ` defined as the Stieltjes measure of `massStieltjes`. -/
noncomputable def densityMeasure (t : ℝ) : Measure ℝ :=
  (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure

/-- Unfolding equation for `densityMeasure`. -/
theorem densityMeasure_def (t : ℝ) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).measure := rfl

/-- Interior mass measure on `(0, ∞)` (`densityMeasure` restricted to `Set.Ioi 0`), representing
the distributional spatial derivative `∂_x m` in the open half-line `x > 0`. -/
noncomputable def interiorMassMeasure (t : ℝ) : Measure ℝ :=
  (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioi 0)

/-- Unfolding equation for `interiorMassMeasure`. -/
theorem interiorMassMeasure_def (t : ℝ) :
    interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioi 0) := rfl

/-- `densityMeasure` is a locally finite Borel measure for every `t : ℝ`. -/
theorem isLocallyFiniteMeasure_densityMeasure (t : ℝ) :
    IsLocallyFiniteMeasure (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := by
  rw [densityMeasure_def]; infer_instance

/-- Evaluation of `massStieltjes` for `x < 0`. -/
theorem massStieltjes_of_neg {x t : ℝ} (hx : x < 0) (ht : 0 ≤ t) :
    massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      -∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by
  rw [massStieltjes_apply]
  refine rightLim_eq_of_tendsto ?_
  rw [← massPotential_zero_eq (ρ₀ := ρ₀) (u₀ := u₀) ht hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
    hub_bdd]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with z hz
  rw [massPotential_of_nonpos hz.2.le, massPotential_zero]

/-- Evaluation of `massStieltjes` when `x ≥ 0` and `F(x, t) ≤ G(x, t)`. -/
theorem massStieltjes_of_init_le {x t : ℝ} (hx : 0 ≤ x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η :=
  rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx hle)

/-- Evaluation of `massStieltjes` when `x ≥ 0` and `G(x, t) < F(x, t)`. -/
theorem massStieltjes_of_bdry_lt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x =
      -∫ η in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b η * u_b η := by
  rw [← massPotential_of_bdry_lt hx hlt]
  exact rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt)

/-- At fixed `t : ℝ`, `massStieltjes` agrees with `massPotential` outside a countable set, hence
almost everywhere with respect to Lebesgue measure. -/
theorem ae_eq_massStieltjes (t : ℝ) :
    (fun x ↦ massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x) =ᵐ[volume]
      fun x ↦ massPotential ρ₀ u₀ ρ_b u_b x t := by
  have hmono := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  refine MeasureTheory.ae_iff.mpr (Set.Countable.measure_zero (hmono.countable_not_continuousAt.mono
    fun x hnot ↦ ?_) volume)
  intro hcont
  apply hnot
  dsimp only
  rw [massStieltjes_apply]
  exact hmono.continuousWithinAt_Ioi_iff_rightLim_eq.mp hcont.continuousWithinAt

/-- Left limit of `massStieltjes` agrees everywhere with the left limit of `massPotential`. -/
theorem leftLim_massStieltjes_eq (t x : ℝ) :
    Function.leftLim (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x :=
  leftLim_rightLim ((monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).tendsto_leftLim x)

/-- Left limit of `massStieltjes` at `x ≤ 0` equals `-∫ η in 0..t, ρ_b η * u_b η`. -/
theorem leftLim_massStieltjes_of_nonpos {x t : ℝ} (hx : x ≤ 0) (ht : 0 ≤ t) :
    Function.leftLim (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) x =
      -∫ η in (0 : ℝ)..t, ρ_b η * u_b η := by
  rw [leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x]
  refine (leftLim_eq_of_tendsto
    (tendsto_massPotential_nhdsLT_of_nonpos (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b)
      hx)).trans ?_
  rw [massPotential_of_nonpos hx,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]

/-- `densityMeasure` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem densityMeasure_Iio_zero {t : ℝ} (ht : 0 ≤ t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Iio 0) = 0 := by
  let f := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hbot : Tendsto f atBot (𝓝 (-∫ η in (0 : ℝ)..t, ρ_b η * u_b η)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with x hx
    exact (massStieltjes_of_neg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).symm
  rw [densityMeasure_def, f.measure_Iio hbot 0,
    leftLim_massStieltjes_of_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht, sub_self, ENNReal.ofReal_zero]

/-- On any subset of `(-∞, 0)`, `densityMeasure` vanishes. -/
theorem densityMeasure_eq_zero_of_subset_Iio {t : ℝ} (ht : 0 ≤ t) {s : Set ℝ}
    (hs : s ⊆ Set.Iio 0) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t s = 0 :=
  measure_mono_null hs (densityMeasure_Iio_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht)

/-- No boundary Dirac mass at `x = 0` when `G(0, t) < F(0, t)`. -/
theorem densityMeasure_singleton_zero_of_bdry_lt {t : ℝ} (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {0} = 0 := by
  rw [densityMeasure_def, StieltjesFunction.measure_singleton,
    massStieltjes_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht hlt,
    leftLim_massStieltjes_of_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht,
    sub_self, ENNReal.ofReal_zero]

/-- Boundary Dirac mass formula at `x = 0` when `F(0, t) ≤ G(0, t)`:
`ρ({0}, t) = ENNReal.ofReal (m(0⁺, t) - m(0, t)) =
ENNReal.ofReal ((∫_0^{yMax 0 t} ρ₀) + ∫_0^t ρ_b u_b)`. -/
theorem densityMeasure_singleton_zero_of_init_le {t : ℝ} (ht : 0 ≤ t)
    (hle : initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {0} =
      ENNReal.ofReal ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, ρ₀ η) +
        ∫ η in (0 : ℝ)..t, ρ_b η * u_b η) := by
  rw [densityMeasure_def, StieltjesFunction.measure_singleton,
    massStieltjes_of_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hle,
    leftLim_massStieltjes_of_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht, sub_neg_eq_add]

/-- Decomposition of `densityMeasure.restrict (Ici 0)` into its `{0}` Dirac atom and
`interiorMassMeasure`. -/
theorem densityMeasure_restrict_Ici_zero (t : ℝ) :
    (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ici 0) =
      (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {0}) • Measure.dirac 0 +
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hunion : Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi 0 := by
    ext z; simp [le_iff_eq_or_lt]
  rw [interiorMassMeasure_def, hunion,
    μ.restrict_union (by simp) measurableSet_Ioi, Measure.restrict_singleton]

/-- `densityMeasure` equals its restriction to `[0, ∞)`, hence splits globally as the `{0}` Dirac
atom plus `interiorMassMeasure`. -/
theorem densityMeasure_eq_add_interiorMassMeasure {t : ℝ} (ht : 0 ≤ t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t =
      (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {0}) • Measure.dirac 0 +
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hcompl : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := Set.compl_Ici
  have hzero : μ (Set.Ici (0 : ℝ))ᶜ = 0 := by
    rw [hcompl]
    exact densityMeasure_Iio_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
  have hres : μ.restrict (Set.Ici 0) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hzero)
  have hrest := densityMeasure_restrict_Ici_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  change μ.restrict (Set.Ici 0) = μ {0} • Measure.dirac 0 +
    interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t at hrest
  exact hres.symm.trans hrest

/-- Measure of `(a, b]` under `densityMeasure`. -/
theorem densityMeasure_Ioc (t a b : ℝ) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t (Set.Ioc a b) =
      ENNReal.ofReal (massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t b -
        massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t a) := by
  rw [densityMeasure_def, StieltjesFunction.measure_Ioc]

/-- Singleton jump formula for `densityMeasure` at any `x ∈ ℝ`. -/
theorem densityMeasure_singleton (t x : ℝ) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {x} =
      ENNReal.ofReal
        (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x) := by
  rw [densityMeasure_def, StieltjesFunction.measure_singleton,
    leftLim_massStieltjes_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x, massStieltjes_apply]

/-- Interior shock atom formula in the initial regime: when `x > 0`, `t ≥ 0`, and
`F(x, t) < G(x, t)`, `ρ({x}, t) = ENNReal.ofReal (∫_{yMin}^{yMax} ρ₀)`. -/
theorem densityMeasure_singleton_of_init_lt {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {x} =
      ENNReal.ofReal (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η) := by
  rw [densityMeasure_singleton hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x,
    rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hlt.le),
    leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt),
    massPotential_of_pos_of_le hx hlt.le,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd
        (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t))
      (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd
        (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t))]

/-- Interior shock atom formula in the boundary regime: when `x > 0`, `t ≥ 0`, and
`G(x, t) < F(x, t)`, `ρ({x}, t) = ENNReal.ofReal (∫_{tauMin}^{tauMax} ρ_b u_b)`. -/
theorem densityMeasure_singleton_of_bdry_lt {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {x} =
      ENNReal.ofReal (∫ η in tauMin ρ_b u_b x t..tauMax ρ_b u_b x t, ρ_b η * u_b η) := by
  rw [densityMeasure_singleton hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x,
    rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht hlt),
    leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt.le),
    massPotential_of_bdry_lt hx.le hlt, neg_sub_neg,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd
        (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t))
      (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd
        (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t))]

/-- Interior contact/vacuum atom formula in the equal-potential regime: when `x > 0`, `t ≥ 0`,
and `F(x, t) = G(x, t)`,
`ρ({x}, t) = ENNReal.ofReal ((∫_0^{yMax x t} ρ₀) + ∫_0^{tauMax x t} ρ_b u_b)`. -/
theorem densityMeasure_singleton_of_eq {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) :
    densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t {x} =
      ENNReal.ofReal ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η) +
        ∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η) := by
  rw [densityMeasure_singleton hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t x,
    rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le heq.le),
    leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq.symm.le),
    sub_neg_eq_add]

/-- Distributional derivative identity `∂_x m = interiorMassMeasure` on `(0, ∞)`: for every
`C¹` test function `φ` with compact support contained in `(0, ∞)`,
`∫ x, φ x ∂(interiorMassMeasure t) = -∫ x, deriv φ x * massPotential x t`. -/
theorem integral_interiorMassMeasure_eq_neg_integral_deriv_mul (t : ℝ)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    (∫ x, φ x ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      -∫ x, deriv φ x * massPotential ρ₀ u₀ ρ_b u_b x t := by
  let f := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  let μ := f.measure
  have hderiv_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv_one
  have hsupp_deriv : tsupport (deriv φ) ⊆ tsupport φ := tsupport_deriv_subset
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hφ_supp.isCompact.isBounded
  set B := max 1 (R + 1)
  have hB_pos : (0 : ℝ) < B := by positivity
  have htsupp_Ioo : tsupport φ ⊆ Set.Ioo 0 B := fun x hx ↦ by
    have hball := hR_sub hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact ⟨hφ_pos hx, lt_of_le_of_lt ((le_abs_self x).trans hball)
      ((lt_add_one R).trans_le (le_max_right 1 (R + 1)))⟩
  have hφ_zero_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨(htsupp_Ioo hmem).1, (htsupp_Ioo hmem).2.le⟩
  have hdφ_zero_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, deriv φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx ⟨(htsupp_Ioo (hsupp_deriv hmem)).1, (htsupp_Ioo (hsupp_deriv hmem)).2.le⟩
  have hφ_B : φ B = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ (htsupp_Ioo hmem).2.ne rfl
  have hμ_fin : IsFiniteMeasure (μ.restrict (Set.Ioc 0 B)) := ⟨by simp [μ]⟩
  have hvol_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) B)) := ⟨by simp⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ C ≥ 0, ∀ y, |deriv φ y| ≤ C := by
    have hcomp_d : HasCompactSupport (deriv φ) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp
        ((subset_tsupport _).trans hsupp_deriv)
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
      (hcomp_d.isCompact.image hderiv_cont).isBounded
    refine ⟨max 0 M, le_max_left 0 M, fun y ↦ ?_⟩
    by_cases hy_mem : y ∈ tsupport (deriv φ)
    · have hm := hM (Set.mem_image_of_mem _ hy_mem)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact hm.trans (le_max_right 0 M)
    · rw [image_eq_zero_of_notMem_tsupport hy_mem, abs_zero]
      exact le_max_left 0 M
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 ∧ p.2 ≤ B then deriv φ p.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
      (hderiv_cont.measurable.comp measurable_snd) measurable_const
  have hK_int : Integrable K ((μ.restrict (Set.Ioc 0 B)).prod (volume.restrict (Set.Ioc 0 B))) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable Cφ
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [K]; split_ifs <;> simp [Real.norm_eq_abs, hCφ0, hCφ p.2]
  have hftc : ∀ x ∈ Set.Ioc (0 : ℝ) B, φ x = -∫ y in Set.Ioc (0 : ℝ) B, K (x, y) := by
    intro x hx
    have hdiff_on : ∀ y ∈ Set.uIcc x B, DifferentiableAt ℝ φ y :=
      fun y _ ↦ (hφ_diff.differentiable (by norm_num)).differentiableAt
    have hsub := intervalIntegral.integral_deriv_eq_sub hdiff_on
      (hderiv_cont.intervalIntegrable x B)
    rw [hφ_B, zero_sub, intervalIntegral.integral_of_le hx.2] at hsub
    have hIcc_eq : (∫ y in Set.Ioc x B, deriv φ y) = ∫ y in Set.Icc x B, deriv φ y :=
      MeasureTheory.integral_Icc_eq_integral_Ioc.symm
    have hind : (∫ y in Set.Icc x B, deriv φ y) =
        ∫ y in Set.Ioc (0 : ℝ) B, (Set.Icc x B).indicator (deriv φ) y := by
      have heq_set : Set.Ioc (0 : ℝ) B ∩ Set.Icc x B = Set.Icc x B :=
        Set.inter_eq_right.mpr fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2⟩
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, heq_set]
    have hK_ind : ∀ y ∈ Set.Ioc (0 : ℝ) B, K (x, y) = (Set.Icc x B).indicator (deriv φ) y :=
      fun y _ ↦ by simp [K, Set.indicator_apply, Set.mem_Icc]
    rw [hIcc_eq, hind, ← MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hK_ind] at hsub
    linarith
  have hlhs : (∫ x, φ x ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      ∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ := by
    rw [interiorMassMeasure_def, densityMeasure_def,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ Set.Ioc (0 : ℝ) B
    · simp [Set.indicator_of_mem hxB, Set.indicator_of_mem (Set.mem_Ioi.mpr hxB.1)]
    · simp only [Set.indicator_of_notMem hxB]
      by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem hx0, hφ_zero_out x hxB]
      · simp [Set.indicator_of_notMem hx0]
  have hfub : (∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ) =
      -∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * (f y - f 0) := by
    have hstep1 : (∫ x in Set.Ioc (0 : ℝ) B, φ x ∂μ) =
        -∫ x in Set.Ioc (0 : ℝ) B, (∫ y in Set.Ioc (0 : ℝ) B, K (x, y)) ∂μ := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ hftc x hx
    rw [hstep1, ← MeasureTheory.integral_prod K hK_int, MeasureTheory.integral_prod_symm K hK_int]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hKy : ∀ x ∈ Set.Ioc (0 : ℝ) B,
        K (x, y) = (Set.Ioc 0 y).indicator (fun _ ↦ deriv φ y) x := fun x hx ↦ by
      simp only [K, Set.indicator_apply, Set.mem_Ioc]
      by_cases hxy : x ≤ y
      · simp [hxy, hy.2, hx.1]
      · simp [hxy]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hKy,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) B ∩ Set.Ioc 0 y = Set.Ioc 0 y from
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc le_rfl hy.2),
      MeasureTheory.setIntegral_const, Measure.real_def, StieltjesFunction.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (f.mono hy.1.le)), smul_eq_mul, mul_comm]
  have hdφ_zero : ∫ y in Set.Ioc (0 : ℝ) B, deriv φ y = 0 := by
    have hφ_0 : φ 0 = 0 := hφ_zero_out 0 (by simp)
    have hdiff_on : ∀ y ∈ Set.uIcc (0 : ℝ) B, DifferentiableAt ℝ φ y :=
      fun y _ ↦ (hφ_diff.differentiable (by norm_num)).differentiableAt
    have hsub := intervalIntegral.integral_deriv_eq_sub hdiff_on
      (hderiv_cont.intervalIntegrable 0 B)
    rw [hφ_B, hφ_0, sub_self, intervalIntegral.integral_of_le hB_pos.le] at hsub
    exact hsub
  have hint_dφ : IntegrableOn (deriv φ) (Set.Ioc 0 B) volume :=
    hderiv_cont.integrableOn_Ioc
  have hint_df : IntegrableOn (fun y ↦ deriv φ y * f y) (Set.Ioc 0 B) volume := by
    have hbdd_f : ∃ Cf ≥ 0, ∀ y ∈ Set.Icc (0 : ℝ) B, |f y| ≤ Cf := by
      refine ⟨max |f 0| |f B|, by positivity, fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith [f.mono hy.1, neg_abs_le (f 0), le_max_left |f 0| |f B|]
      · linarith [f.mono hy.2, le_abs_self (f B), le_max_right |f 0| |f B|]
    rcases hbdd_f with ⟨Cf, hCf0, hCf⟩
    refine Integrable.of_bound
      ((hderiv_cont.measurable.mul f.mono.measurable).aestronglyMeasurable) (Cφ * Cf) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCφ y) (hCf y ⟨hy.1.le, hy.2⟩) (abs_nonneg _) hCφ0
  have hsub_int : (∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * (f y - f 0)) =
      ∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * f y := by
    have heq : (fun y ↦ deriv φ y * (f y - f 0)) =
        fun y ↦ deriv φ y * f y - deriv φ y * f 0 := by ext y; ring
    rw [heq, MeasureTheory.integral_sub hint_df (hint_dφ.mul_const (f 0)),
      MeasureTheory.integral_mul_const, hdφ_zero, zero_mul, sub_zero]
  have hae_m : (fun y ↦ deriv φ y * f y) =ᵐ[volume]
      fun y ↦ deriv φ y * massPotential ρ₀ u₀ ρ_b u_b y t := by
    filter_upwards [ae_eq_massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t] with y hy
    exact congrArg (deriv φ y * ·) hy
  have hfull : (∫ y in Set.Ioc (0 : ℝ) B, deriv φ y * f y) =
      ∫ y, deriv φ y * massPotential ρ₀ u₀ ρ_b u_b y t := by
    rw [MeasureTheory.integral_congr_ae (ae_restrict_of_ae hae_m),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioc (0 : ℝ) B
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, hdφ_zero_out y hy]
  rw [hlhs, hfub, hsub_int, hfull]

/-- Time-indexed measurability of `t ↦ densityMeasure (t := t)` on `[0, ∞)` (equipped with the
Giry `MeasurableSpace (Measure ℝ)`), derived via
`StieltjesFunction.measurable_measure_of_measurable_eval` from rational-right-limit measurability
of `massStieltjes`. -/
theorem measurable_densityMeasure :
    Measurable (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1) := by
  refine StieltjesFunction.measurable_measure_of_measurable_eval (fun x ↦ ?_)
  have heq : (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1 x) =
      fun t : ↥(Set.Ici (0 : ℝ)) ↦ ⨅ r : {q : ℚ // x < (q : ℝ)},
        massPotential ρ₀ u₀ ρ_b u_b (r : ℝ) t.1 := by
    ext t
    let f := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1
    have hmono := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1
    rw [← StieltjesFunction.iInf_rat_gt_eq f x]
    have hbdd_f : BddBelow (Set.range fun r : {q : ℚ // x < (q : ℝ)} ↦ f (r : ℝ)) :=
      ⟨f x, by rintro _ ⟨r, rfl⟩; exact f.mono r.2.le⟩
    have hbdd_m : BddBelow (Set.range fun r : {q : ℚ // x < (q : ℝ)} ↦
        massPotential ρ₀ u₀ ρ_b u_b (r : ℝ) t.1) :=
      ⟨massPotential ρ₀ u₀ ρ_b u_b x t.1, by rintro _ ⟨r, rfl⟩; exact hmono r.2.le⟩
    have hne : Nonempty {q : ℚ // x < (q : ℝ)} :=
      let ⟨q, hq⟩ := exists_rat_gt x; ⟨⟨q, hq⟩⟩
    refine le_antisymm (le_ciInf fun r ↦ ?_) (le_ciInf fun r ↦ ?_)
    · obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn r.2
      exact (ciInf_le hbdd_f ⟨q, hxq⟩).trans (hmono.rightLim_le hqr)
    · exact (ciInf_le hbdd_m r).trans (hmono.le_rightLim le_rfl)
  rw [heq]
  refine Measurable.iInf fun r ↦ ?_
  have hmap : Measurable (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      (⟨((r : ℝ), t.1), trivial, t.2⟩ : ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk fun t ↦ ⟨trivial, t.2⟩).measurable
  exact (measurable_massPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hmap

/-- Time-indexed measurability of `t ↦ interiorMassMeasure t` on `[0, ∞)` (equipped with
the Giry `MeasurableSpace (Measure ℝ)`). -/
theorem measurable_interiorMassMeasure :
    Measurable (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun t : ↥(Set.Ici (0 : ℝ)) ↦
      interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1 s) =
      fun t : ↥(Set.Ici (0 : ℝ)) ↦
        densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t.1 (s ∩ Set.Ioi 0) := by
    ext t
    exact Measure.restrict_apply hs
  rw [heq]
  exact (Measure.measurable_coe (hs.inter measurableSet_Ioi)).comp
    (measurable_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)

end DensityMeasure

/-! ### 2. Generalized Momentum Potential `momentumPotential` -/

/-- Generalized momentum potential `q(x, t)` for `x ∈ ℝ` and `t ∈ ℝ`, clamped on `(-∞, 0]` to
`-∫ η in 0..(tauMin ρ_b u_b 0 t), ρ_b η * u_b η ^ 2` for global spatial BV/measurability. -/
noncomputable def momentumPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
    ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η
  else
    -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t, ρ_b η * u_b η ^ 2

/-- Unfolding equation for `momentumPotential`. -/
theorem momentumPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    momentumPotential ρ₀ u₀ ρ_b u_b x t =
      if 0 < x ∧ initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
        ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η
      else
        -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x) t, ρ_b η * u_b η ^ 2 := rfl

section MomentumPotentialBranches

theorem momentumPotential_of_pos_of_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 < x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    momentumPotential ρ₀ u₀ ρ_b u_b x t = ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η := by
  rw [momentumPotential_def, ite_eq_left ⟨hx, hle⟩]

theorem momentumPotential_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    momentumPotential ρ₀ u₀ ρ_b u_b x t =
      -∫ η in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b η * u_b η ^ 2 := by
  rw [momentumPotential_def, ite_eq_right (fun h ↦ (not_le_of_gt hlt) h.2), max_eq_right hx]

@[simp, grind =]
theorem momentumPotential_of_nonpos {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    momentumPotential ρ₀ u₀ ρ_b u_b x t =
      -∫ η in (0 : ℝ)..tauMin ρ_b u_b 0 t, ρ_b η * u_b η ^ 2 := by
  rw [momentumPotential_def, ite_eq_right (fun h ↦ (not_lt_of_ge hx) h.1), max_eq_left hx]

@[grind =]
theorem momentumPotential_zero (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ) :
    momentumPotential ρ₀ u₀ ρ_b u_b 0 t =
      -∫ η in (0 : ℝ)..tauMin ρ_b u_b 0 t, ρ_b η * u_b η ^ 2 :=
  momentumPotential_of_nonpos le_rfl t

end MomentumPotentialBranches

section MomentumPotentialProperties

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
/-- Exact boundary evaluation `q(0, t) = -∫ η in 0..t, ρ_b η * u_b η ^ 2` for `t ≥ 0`. -/
theorem momentumPotential_zero_eq {t : ℝ} (ht : 0 ≤ t)
    (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
    (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
    (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
    (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0)) :
    momentumPotential ρ₀ u₀ ρ_b u_b 0 t = -∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2 := by
  rw [momentumPotential_zero,
    tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Joint Borel measurability of `momentumPotential` on `ℝ × [0, ∞)`. -/
theorem measurable_momentumPotential_prod_Ici :
    Measurable (fun p : ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦
      momentumPotential ρ₀ u₀ ρ_b u_b p.1.1 p.1.2) := by
  let S := ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ))
  have hm_x : Measurable (fun p : S ↦ p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hm_ym : Measurable (fun p : S ↦ yMin ρ₀ u₀ p.1.1 p.1.2) :=
    (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable.comp
      measurable_subtype_coe
  have hm_τm : Measurable (fun p : S ↦ tauMin ρ_b u_b (max 0 p.1.1) p.1.2) := by
    convert (measurable_tauMin_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.univ ×ˢ Set.Ici 0)) using 1
    ext p; simp [Function.comp_apply, max_eq_right p.2.2]
  have hm_F : Measurable (fun p : S ↦ initPotential ρ₀ u₀ p.1.1 p.1.2) :=
    (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).measurable.comp
      measurable_subtype_coe
  have hm_G : Measurable (fun p : S ↦ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2) := by
    convert (measurable_bdryPotential_clamped hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd).comp (measurable_subtype_coe (p := fun q : ℝ × ℝ ↦ q ∈ Set.univ ×ˢ Set.Ici 0))
      using 1
    ext p; simp [Function.comp_apply, max_eq_right p.2.2]
  have hz0 : ∀ _ : S, (0 : ℝ) ≤ 0 := fun _ ↦ le_rfl
  have hym0 : ∀ p : S, 0 ≤ yMin ρ₀ u₀ p.1.1 p.1.2 := fun p ↦
    yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1.1 p.1.2
  have hτm0 : ∀ p : S, 0 ≤ tauMin ρ_b u_b (max 0 p.1.1) p.1.2 := fun p ↦
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (le_max_left 0 p.1.1) p.1.2
  have hs : MeasurableSet {p : S | 0 < p.1.1 ∧
      initPotential ρ₀ u₀ p.1.1 p.1.2 ≤ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2} :=
    (measurableSet_lt measurable_const hm_x).inter (measurableSet_le hm_F hm_G)
  have hi_ρu₀ : ∀ y ≥ 0, IntervalIntegrable (fun η ↦ ρ₀ η * u₀ η) volume 0 y := fun _ hy ↦
    (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy).congr
      fun η _ ↦ mul_comm _ _
  classical
  have hm : Measurable (fun p : S ↦
      if 0 < p.1.1 ∧ initPotential ρ₀ u₀ p.1.1 p.1.2 ≤ bdryPotential ρ_b u_b (max 0 p.1.1) p.1.2
      then ∫ η in (0 : ℝ)..yMin ρ₀ u₀ p.1.1 p.1.2, ρ₀ η * u₀ η
      else -∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 p.1.1) p.1.2, ρ_b η * u_b η ^ 2) :=
    Measurable.ite hs
      (measurable_intervalIntegral_comp hi_ρu₀ measurable_const hm_ym hz0 hym0)
      (measurable_intervalIntegral_comp
        (fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ)
        measurable_const hm_τm hz0 hτm0).neg
  convert hm using 1
  ext p
  by_cases hx : 0 < p.1.1
  · simp [momentumPotential_def, hx, max_eq_right hx.le]
  · simp [momentumPotential_def, hx]

/-- Lipschitz-in-mass variation bound: if `|u₀| ≤ M₀` and `u_b ≤ M_b` on `[0, ∞)` and `x₁ ≤ x₂`,
then `|q(x₂, t) - q(x₁, t)| ≤ max M₀ M_b * (m(x₂, t) - m(x₁, t))`. -/
theorem abs_momentumPotential_sub_le_mul_massPotential_sub {M₀ M_b t x₁ x₂ : ℝ}
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hub_le : ∀ η ≥ 0, u_b η ≤ M_b)
    (hx : x₁ ≤ x₂) :
    |momentumPotential ρ₀ u₀ ρ_b u_b x₂ t - momentumPotential ρ₀ u₀ ρ_b u_b x₁ t| ≤
      max M₀ M_b * (massPotential ρ₀ u₀ ρ_b u_b x₂ t - massPotential ρ₀ u₀ ρ_b u_b x₁ t) := by
  set M := max M₀ M_b
  have hM0_le : M₀ ≤ M := le_max_left M₀ M_b
  have hMb_le : M_b ≤ M := le_max_right M₀ M_b
  have hinit_branch : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |∫ η in a..b, ρ₀ η * u₀ η| ≤ M * ∫ η in a..b, ρ₀ η := fun a b ha hab ↦ by
    have heq : (∫ η in a..b, ρ₀ η * u₀ η) = ∫ η in a..b, u₀ η * ρ₀ η :=
      intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
    rw [heq]
    refine (abs_integral_u₀_mul_ρ₀_le hρ₀_meas hρ₀_pos hρ₀_bdd ha hab hu₀_bound).trans ?_
    exact mul_le_mul_of_nonneg_right hM0_le
      (intervalIntegral.integral_nonneg hab fun η hη ↦ (hρ₀_pos η (ha.trans hη.1)).le)
  have hbdry_branch : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |∫ η in a..b, ρ_b η * u_b η ^ 2| ≤ M * ∫ η in a..b, ρ_b η * u_b η := fun a b ha hab ↦
    (abs_integral_rhob_mul_ub_sq_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hab
      hub_le).trans (mul_le_mul_of_nonneg_right hMb_le
        (integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hab))
  rcases le_or_gt x₂ 0 with hx₂0 | hx₂_pos
  · rw [momentumPotential_of_nonpos (hx.trans hx₂0), momentumPotential_of_nonpos hx₂0,
      massPotential_of_nonpos (hx.trans hx₂0), massPotential_of_nonpos hx₂0, sub_self, sub_self,
      abs_zero, mul_zero]
  · by_cases h1 : 0 < x₁ ∧ initPotential ρ₀ u₀ x₁ t ≤ bdryPotential ρ_b u_b x₁ t
    · have h2 : initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t :=
        ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx).trans h1.2
          ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd t h1.1.le hx₂_pos.le hx)
      rw [momentumPotential_of_pos_of_le h1.1 h1.2, momentumPotential_of_pos_of_le hx₂_pos h2,
        massPotential_of_pos_of_le h1.1 h1.2, massPotential_of_pos_of_le hx₂_pos h2]
      have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₁ t
      have hy12 := monotone_yMin_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx
      have hy2 : 0 ≤ yMin ρ₀ u₀ x₂ t := hy1.trans hy12
      rw [intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy2 |>.congr
              fun η _ ↦ mul_comm _ _)
            (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy1 |>.congr
              fun η _ ↦ mul_comm _ _),
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy2)
            (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy1)]
      exact hinit_branch _ _ hy1 hy12
    · by_cases h2 : 0 < x₂ ∧ initPotential ρ₀ u₀ x₂ t ≤ bdryPotential ρ_b u_b x₂ t
      · rw [momentumPotential_of_pos_of_le h2.1 h2.2, massPotential_of_pos_of_le h2.1 h2.2,
          momentumPotential_def, ite_eq_right h1, massPotential_def, ite_eq_right h1]
        have hy2 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t
        have hτ1 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (le_max_left 0 x₁) t
        have hb_init := hinit_branch 0 (yMin ρ₀ u₀ x₂ t) le_rfl hy2
        have hb_bdry := hbdry_branch 0 (tauMin ρ_b u_b (max 0 x₁) t) le_rfl hτ1
        rw [sub_neg_eq_add, sub_neg_eq_add]
        calc
          |(∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η * u₀ η) +
              ∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b η * u_b η ^ 2|
            ≤ |∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η * u₀ η| +
                |∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b η * u_b η ^ 2| :=
              abs_add_le _ _
          _ ≤ M * (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η) +
                M * (∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b η * u_b η) :=
              add_le_add hb_init hb_bdry
          _ = M * ((∫ η in (0 : ℝ)..yMin ρ₀ u₀ x₂ t, ρ₀ η) +
                ∫ η in (0 : ℝ)..tauMin ρ_b u_b (max 0 x₁) t, ρ_b η * u_b η) := by ring
      · rw [momentumPotential_def ρ₀ u₀ ρ_b u_b x₁ t, ite_eq_right h1,
          momentumPotential_def ρ₀ u₀ ρ_b u_b x₂ t, ite_eq_right h2,
          massPotential_def ρ₀ u₀ ρ_b u_b x₁ t, ite_eq_right h1,
          massPotential_def ρ₀ u₀ ρ_b u_b x₂ t, ite_eq_right h2]
        have hτ2 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (le_max_left 0 x₂) t
        have hτ_le := antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
          (le_max_left 0 x₁) (le_max_left 0 x₂) (max_le_max_left 0 hx)
        have hτ1 : 0 ≤ tauMin ρ_b u_b (max 0 x₁) t := hτ2.trans hτ_le
        rw [neg_sub_neg, neg_sub_neg,
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ1)
            (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ2),
          intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ1)
            (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ2)]
        exact hbdry_branch _ _ hτ2 hτ_le

/-- Spatial right limit of `momentumPotential` when `x ≥ 0` and `F(x, t) ≤ G(x, t)`. -/
theorem tendsto_momentumPotential_nhdsGT_of_le {x t : ℝ} (hx : 0 ≤ x)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η)) := by
  have hc := continuousOn_primitive_Ici fun _ hy ↦
    (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy).congr
      fun η _ ↦ mul_comm _ _
  have hy_lim := tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t, ρ₀ η * u₀ η) (𝓝[>] x)
      (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η)) :=
    (hc (yMax ρ₀ u₀ x t) (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz_pos : 0 < z := hx.trans_lt hz
  have hz_le : initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t :=
    ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.le).trans hle
      ).trans (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx hz_pos.le hz.le)
  exact (momentumPotential_of_pos_of_le hz_pos hz_le).symm

/-- Spatial right limit of `momentumPotential` when `x ≥ 0`, `t ≥ 0`, and `G(x, t) < F(x, t)`. -/
theorem tendsto_momentumPotential_nhdsGT_of_bdry_lt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (momentumPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [momentumPotential_of_bdry_lt hx hlt]
  have hc := continuousOn_primitive_Ici
    fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have hτ_lim := tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hcomp : Tendsto (fun z ↦ -∫ η in (0 : ℝ)..tauMin ρ_b u_b z t, ρ_b η * u_b η ^ 2)
      (𝓝[>] x) (𝓝 (-∫ η in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b η * u_b η ^ 2)) := by
    have hmem : ∀ᶠ z in 𝓝[>] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx.trans hz.le) t
    exact ((hc (tauMin ρ_b u_b x t) (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd hx t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hmem)).neg
  have hcont_FG : ContinuousWithinAt
      (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) (Set.Ici 0) x :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, ht⟩) x hx)
  have hev_pos : ∀ᶠ z in 𝓝[≥] x, 0 < initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t :=
    (hcont_FG.mono (Set.Ici_subset_Ici.mpr hx)).eventually (lt_mem_nhds (sub_pos.mpr hlt))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x Set.Ioi_subset_Ici_self hev_pos] with z hz
    hdiff
  exact (momentumPotential_of_bdry_lt (hx.trans hz.le) (sub_pos.mp hdiff)).symm

/-- Spatial left limit of `momentumPotential` when `x > 0` and `F(x, t) < G(x, t)`. -/
theorem tendsto_momentumPotential_nhdsLT_of_init_lt {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (momentumPotential ρ₀ u₀ ρ_b u_b x t)) := by
  rw [momentumPotential_of_pos_of_le hx hlt.le]
  have hc := continuousOn_primitive_Ici fun _ hy ↦
    (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy).congr
      fun η _ ↦ mul_comm _ _
  have hy_lim := tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hcomp : Tendsto (fun z ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ z t, ρ₀ η * u₀ η) (𝓝[<] x)
      (𝓝 (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η)) :=
    (hc (yMin ρ₀ u₀ x t) (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Eventually.of_forall fun z ↦ yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd z t))
  have hcont_GF : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ ⟨hz, ht⟩) x hx.le).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  have hev : ∀ᶠ z in 𝓝[<] x, 0 < z ∧ initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t := by
    have hcontAt : ContinuousAt (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
      hcont_GF.continuousAt (Ici_mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsLT hx, nhdsWithin_le_nhds (hcontAt.eventually
      (lt_mem_nhds (sub_pos.mpr hlt)))] with z hz hdiff
    exact ⟨hz.1, sub_pos.mp hdiff⟩
  refine hcomp.congr' ?_
  filter_upwards [hev] with z hz using (momentumPotential_of_pos_of_le hz.1 hz.2.le).symm

/-- Spatial left limit of `momentumPotential` when `x > 0`, `t ≥ 0`, and `G(x, t) ≤ F(x, t)`. -/
theorem tendsto_momentumPotential_nhdsLT_of_bdry_le {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2)) := by
  have hbranch_gt : (∀ᶠ z in 𝓝[<] x, 0 < z ∧ bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t) →
      Tendsto (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
        (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2)) := fun hev ↦ by
    have hc := continuousOn_primitive_Ici
      fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ
    have hτ_lim := tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    have hτ_nn : ∀ᶠ z in 𝓝[<] x, tauMin ρ_b u_b z t ∈ Set.Ici 0 := by
      filter_upwards [Ioo_mem_nhdsLT hx] with z hz
      exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz.1.le t
    have hcomp : Tendsto (fun z ↦ -∫ η in (0 : ℝ)..tauMin ρ_b u_b z t, ρ_b η * u_b η ^ 2)
        (𝓝[<] x) (𝓝 (-∫ η in (0 : ℝ)..tauMax ρ_b u_b x t, ρ_b η * u_b η ^ 2)) :=
      ((hc (tauMax ρ_b u_b x t) (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx.le t)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim hτ_nn)).neg
    refine hcomp.congr' ?_
    filter_upwards [hev] with z hz using (momentumPotential_of_bdry_lt hz.1.le hz.2).symm
  rcases hle.eq_or_lt with heq | hlt
  · rcases nhdsLT_dichotomy_of_initPotential_eq_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t heq.symm with
      ⟨hτ0, hev0⟩ | hev_gt
    · rw [hτ0, intervalIntegral.integral_same, neg_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev0] with z hz
      rw [momentumPotential_of_pos_of_le hz.1 hz.2.1, hz.2.2, intervalIntegral.integral_same]
    · exact hbranch_gt hev_gt
  · refine hbranch_gt ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz
    refine ⟨hz.1, ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd t hz.1.le hx.le hz.2.le).trans_lt hlt).trans_le
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.2.le)⟩

/-- When `ρ₀ * u₀` is integrable on `(0, ∞)`, `momentumPotential x t → ∫ η in Ioi 0, ρ₀ η * u₀ η`
as `x → +∞` for every `t ≥ 0`. -/
theorem tendsto_momentumPotential_atTop {t : ℝ} (ht : 0 ≤ t)
    (hρu₀_int : IntegrableOn (fun η ↦ ρ₀ η * u₀ η) (Set.Ioi 0) volume) :
    Tendsto (fun x ↦ momentumPotential ρ₀ u₀ ρ_b u_b x t) atTop
      (𝓝 (∫ η in Set.Ioi (0 : ℝ), ρ₀ η * u₀ η)) := by
  rcases exists_pos_ub_le hub_bdd with ⟨M_b, hM_b, hub_le⟩
  have hlim_prim : Tendsto (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η * u₀ η) atTop
      (𝓝 (∫ η in Set.Ioi (0 : ℝ), ρ₀ η * u₀ η)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hρu₀_int tendsto_id
  have hcomp := hlim_prim.comp (tendsto_yMin_atTop hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 (t * M_b))] with x hx
  have hx_pos : 0 < x := (le_max_left 0 (t * M_b)).trans_lt hx
  have hG0 := (bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hM_b hub_le ht ((le_max_right 0 (t * M_b)).trans hx.le)).1
  have hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t :=
    hG0 ▸ initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  exact (momentumPotential_of_pos_of_le hx_pos hle).symm

/-- Rankine--Hugoniot jump identity at any interior point `x > 0` (`t ≥ 0`):
`q(x⁺, t) - q(x⁻, t) = u(x, t) * (m(x⁺, t) - m(x⁻, t))`. -/
theorem rightLim_momentumPotential_sub_leftLim {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Function.rightLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x -
        Function.leftLim (fun z ↦ momentumPotential ρ₀ u₀ ρ_b u_b z t) x =
      velocity ρ₀ u₀ ρ_b u_b x t *
        (Function.rightLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x -
          Function.leftLim (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t) x) := by
  rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hlt | heq | hgt
  · rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hlt.le),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt),
      rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hlt.le),
      leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt),
      momentumPotential_of_pos_of_le hx hlt.le, massPotential_of_pos_of_le hx hlt.le]
    have hy1 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hy2 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    rw [intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy2 |>.congr
            fun η _ ↦ mul_comm _ _)
          (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy1 |>.congr
            fun η _ ↦ mul_comm _ _),
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy2)
          (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy1)]
    by_cases hshock : yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t
    · rw [velocity_of_init_lt_of_yMin_lt hx.ne' hlt hshock]
      have hden := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hshock
      have heq_int : (∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η) =
          ∫ η in yMin ρ₀ u₀ x t..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η :=
        intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
      rw [heq_int, div_mul_cancel₀ _ hden.ne']
    · have hy_eq : yMin ρ₀ u₀ x t = yMax ρ₀ u₀ x t :=
        le_antisymm (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) (not_lt.mp hshock)
      simp [hy_eq]
  · rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le heq.le),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq.symm.le),
      rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le heq.le),
      leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq.symm.le),
      sub_neg_eq_add, sub_neg_eq_add]
    by_cases hne : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0
    · rw [velocity_of_eq_of_ne hx.ne' heq hne]
      have hden := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hne
      have heq_int : (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η * u₀ η) =
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η :=
        intervalIntegral.integral_congr fun η _ ↦ mul_comm _ _
      rw [heq_int, add_comm (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, u₀ η * ρ₀ η),
        add_comm (∫ η in (0 : ℝ)..yMax ρ₀ u₀ x t, ρ₀ η), div_mul_cancel₀ _ hden.ne']
    · push Not at hne
      simp [hne.1, hne.2]
  · rw [rightLim_eq_of_tendsto (tendsto_momentumPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht hgt),
      leftLim_eq_of_tendsto (tendsto_momentumPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hgt.le),
      rightLim_eq_of_tendsto (tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht hgt),
      leftLim_eq_of_tendsto (tendsto_massPotential_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hgt.le),
      momentumPotential_of_bdry_lt hx.le hgt, massPotential_of_bdry_lt hx.le hgt,
      neg_sub_neg, neg_sub_neg]
    have hτ1 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hτ2 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    rw [intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ2)
          (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ1),
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ2)
          (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ1)]
    by_cases hshock : tauMin ρ_b u_b x t < tauMax ρ_b u_b x t
    · rw [velocity_of_bdry_lt_of_tauMin_lt hx.ne' hgt hshock]
      have hden := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le
        hshock
      rw [div_mul_cancel₀ _ hden.ne']
    · have hτ_eq : tauMin ρ_b u_b x t = tauMax ρ_b u_b x t :=
        le_antisymm (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t)
          (not_lt.mp hshock)
      simp [hτ_eq]

end MomentumPotentialProperties

/-! ### 3. Boundary Velocity Sign Characterization at `x = 0⁺` -/

section BoundaryVelocitySign

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- When `t > 0` and `initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t`, `velocity x t` has the
right spatial limit `-yMax ρ₀ u₀ 0 t / t ≤ 0` as `x → 0⁺`. -/
theorem tendsto_velocity_nhdsGT_zero_of_initPotential_le {t : ℝ} (ht : 0 < t)
    (hle : initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t) :
    Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0)
      (𝓝 (-yMax ρ₀ u₀ 0 t / t)) := by
  have hy_min : Tendsto (fun x ↦ yMin ρ₀ u₀ x t) (𝓝[>] 0) (𝓝 (yMax ρ₀ u₀ 0 t)) :=
    tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hy_max : Tendsto (fun x ↦ yMax ρ₀ u₀ x t) (𝓝[>] 0) (𝓝 (yMax ρ₀ u₀ 0 t)) :=
    tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun x ↦ (x - yMax ρ₀ u₀ x t) / t) (𝓝[>] 0)
      (𝓝 (-yMax ρ₀ u₀ 0 t / t)) := by
    simpa using (hid.sub hy_max).div_const t
  have hhigh : Tendsto (fun x ↦ (x - yMin ρ₀ u₀ x t) / t) (𝓝[>] 0)
      (𝓝 (-yMax ρ₀ u₀ 0 t / t)) := by
    simpa using (hid.sub hy_min).div_const t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hlt_FG : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
      have hF_le : initPotential ρ₀ u₀ x t ≤ initPotential ρ₀ u₀ 0 t :=
        antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx.le
      have hG_lt : bdryPotential ρ_b u_b 0 t < bdryPotential ρ_b u_b x t :=
        bdryPotential_zero_lt_of_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      linarith
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx.ne' ht
      hlt_FG).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hlt_FG : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
      have hF_le : initPotential ρ₀ u₀ x t ≤ initPotential ρ₀ u₀ 0 t :=
        antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx.le
      have hG_lt : bdryPotential ρ_b u_b 0 t < bdryPotential ρ_b u_b x t :=
        bdryPotential_zero_lt_of_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      linarith
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx.ne' ht
      hlt_FG).2

/-- When `t > 0` and `initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t`, `0 < yMax ρ₀ u₀ 0 t`
and therefore `velocity · t` converges from the right at `0` to the strictly negative limit
`-yMax ρ₀ u₀ 0 t / t < 0`. -/
theorem exists_neg_tendsto_velocity_nhdsGT_zero_of_lt {t : ℝ} (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) :
    ∃ v < 0, Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 v) := by
  have hy_pos : 0 < yMax ρ₀ u₀ 0 t := by
    have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
    refine lt_of_le_of_ne hy0 ?_
    intro h0
    have hF0 : initPotential ρ₀ u₀ 0 t = 0 := by
      rw [← initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t, ← h0,
        initPotentialFun_zero]
    linarith [bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht]
  exact ⟨-yMax ρ₀ u₀ 0 t / t, div_neg_of_neg_of_pos (neg_lt_zero.mpr hy_pos) ht,
    tendsto_velocity_nhdsGT_zero_of_initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hlt.le⟩

/-- When `t > 0` and `bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t`, `velocity x t > 0`
eventually as `x → 0⁺`. -/
theorem eventually_velocity_pos_nhdsGT_zero_of_bdryPotential_lt {t : ℝ} (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t) :
    ∀ᶠ x in 𝓝[>] 0, 0 < velocity ρ₀ u₀ ρ_b u_b x t := by
  have hcont_GF : ContinuousWithinAt
      (fun x ↦ initPotential ρ₀ u₀ x t - bdryPotential ρ_b u_b x t) (Set.Ici 0) 0 :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, ht.le⟩) 0 le_rfl)
  have hev : ∀ᶠ x in 𝓝[≥] 0, 0 < initPotential ρ₀ u₀ x t - bdryPotential ρ_b u_b x t :=
    hcont_GF.eventually (lt_mem_nhds (sub_pos.mpr hlt))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono 0 Set.Ioi_subset_Ici_self hev] with x hx
    hdiff
  exact velocity_pos_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    (sub_pos.mp hdiff)

/-- Converse boundary-trace sign implication: if `t > 0` and `velocity · t` converges from the
right at `0` to a negative limit `v < 0`, then `initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t`
(and indeed `v = -yMax ρ₀ u₀ 0 t / t`). -/
theorem initPotential_le_bdryPotential_of_tendsto_velocity_neg {t v : ℝ} (ht : 0 < t)
    (hv : v < 0) (htend : Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 v)) :
    initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t := by
  by_contra! hgt
  have hev_pos := eventually_velocity_pos_nhdsGT_zero_of_bdryPotential_lt hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hgt
  have hev_neg : ∀ᶠ x in 𝓝[>] 0, velocity ρ₀ u₀ ρ_b u_b x t < 0 := htend.eventually (gt_mem_nhds hv)
  rcases (hev_pos.and hev_neg).exists with ⟨x, hx_pos, hx_neg⟩
  linarith

/-- Sharp characterization of when `u(0⁺, t) < 0` for `t > 0`:
`∃ v < 0, Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 v)` holds iff
`initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t ∧ 0 < yMax ρ₀ u₀ 0 t`. -/
theorem exists_neg_tendsto_velocity_nhdsGT_zero_iff {t : ℝ} (ht : 0 < t) :
    (∃ v < 0, Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 v)) ↔
      initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t ∧ 0 < yMax ρ₀ u₀ 0 t := by
  constructor
  · rintro ⟨v, hv, htend⟩
    have hle := initPotential_le_bdryPotential_of_tendsto_velocity_neg hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hv htend
    have hlim := tendsto_velocity_nhdsGT_zero_of_initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hle
    have heq : v = -yMax ρ₀ u₀ 0 t / t := tendsto_nhds_unique htend hlim
    rw [heq] at hv
    refine ⟨hle, ?_⟩
    by_contra! hy_le
    have hnn : 0 ≤ -yMax ρ₀ u₀ 0 t / t := by
      have hy0 : yMax ρ₀ u₀ 0 t = 0 :=
        le_antisymm hy_le (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t)
      simp [hy0]
    linarith
  · rintro ⟨hle, hy_pos⟩
    exact ⟨-yMax ρ₀ u₀ 0 t / t, div_neg_of_neg_of_pos (neg_lt_zero.mpr hy_pos) ht,
      tendsto_velocity_nhdsGT_zero_of_initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hle⟩

end BoundaryVelocitySign

/-! ### 4. Active Non-Vacuity Witnesses -/

section Witnesses

private lemma isBounded_const_one_Icc :
    ∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R) :=
  fun _ _ ↦ Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
    ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩

private lemma isBounded_const_one_Ici :
    Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Ici 0) :=
  Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
    ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩

/-- Active witness for the interior initial-shock regime (`F(x, t) < G(x, t)` and
`yMin < yMax`): using `ρ₀ ≡ 1`, `u₀(η) = 2` for `η < 2` and `-2` for `η ≥ 2`, `ρ_b ≡ 1`, `u_b ≡ 1`
at `(x, t) = (2, 1/2)`, we obtain `F(2, 1/2) = -1/2 < 0 = G(2, 1/2)`, `yMin = 1 < 3 = yMax`,
`velocity = 0`, and `densityMeasure {2} = 2`. -/
theorem exists_admissible_initShock_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ),
      0 < x ∧ 0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∧
      yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then 2 else -2
  let ρ_b : ℝ → ℝ := fun _ ↦ 1
  let u_b : ℝ → ℝ := fun _ ↦ 1
  have hce := erratum_l1_apex_counterexample
  have hG0 : bdryPotential ρ_b u_b 2 (1 / 2) = 0 :=
    (bdryPotential_eq_zero_of_large_x measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) isBounded_const_one_Icc isBounded_const_one_Ici zero_lt_one
      (fun _ _ ↦ le_rfl) (by norm_num) (by norm_num : (2 : ℝ) ≥ 1 / 2 * 1)).1
  have hF_le : initPotential ρ₀ u₀ 2 (1 / 2) ≤ -1 / 2 := by
    have hm := hce.2.2.2.2.2.1
    rw [mem_initArgmin_iff] at hm
    linarith [hm.2, hce.2.2.2.2.2.2.2.2.2.1]
  have hy_lt : yMin ρ₀ u₀ 2 (1 / 2) < yMax ρ₀ u₀ 2 (1 / 2) := by
    have h1 := yMin_le_of_mem_initArgmin measurable_const hce.2.1 hce.2.2.1 hce.2.2.2.1
      hce.2.2.2.2.1 hce.2.2.2.2.2.1
    have h3_mem : (3 : ℝ) ∈ initArgmin ρ₀ u₀ 2 (1 / 2) := by
      rw [mem_initArgmin_iff]
      refine ⟨by norm_num, ?_⟩
      have hm := hce.2.2.2.2.2.1
      rw [mem_initArgmin_iff] at hm
      linarith [hm.2, hce.2.2.2.2.2.2.2.2.2.1, hce.2.2.2.2.2.2.2.2.2.2.1]
    have h3 := le_yMax_of_mem_initArgmin measurable_const hce.2.1 hce.2.2.1 hce.2.2.2.1
      hce.2.2.2.2.1 h3_mem
    linarith
  refine ⟨ρ₀, u₀, ρ_b, u_b, 2, 1 / 2, by norm_num, by norm_num, hce.1, hce.2.1, hce.2.2.1,
    hce.2.2.2.1, hce.2.2.2.2.1, measurable_const, measurable_const, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ zero_lt_one, isBounded_const_one_Icc, isBounded_const_one_Ici, ?_, hy_lt⟩
  linarith

/-- Active witness for the boundary-shock and positive-boundary-velocity regime: using
`ρ₀ ≡ 1`, `u₀ ≡ 3`, `ρ_b ≡ 1`, and `u_b = shockUb`, at `(x, t) = (3/2, 2)` we have
`G(3/2, 2) = -1/8 < 0 = F(3/2, 2)` and `tauMin(3/2, 2) = 1/2 < 5/4 = tauMax(3/2, 2)`. -/
theorem exists_admissible_bdryShock_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ),
      0 < x ∧ 0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∧
      tauMin ρ_b u_b x t < tauMax ρ_b u_b x t := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun _ ↦ 3
  let ρ_b : ℝ → ℝ := fun _ ↦ 1
  have hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨3, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩
  have hF0 : initPotential ρ₀ u₀ (3 / 2) 2 = 0 := by
    refine le_antisymm (initPotential_nonpos measurable_const measurable_const
      (fun _ _ ↦ zero_lt_one) isBounded_const_one_Icc hu₀_bdd (3 / 2) 2) (le_csInf ?_ ?_)
    · exact ⟨initPotentialFun ρ₀ u₀ 0 (3 / 2) 2, 0, le_rfl, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [initPotentialFun_apply]
      exact intervalIntegral.integral_nonneg hy fun η hη ↦ by
        have : (0 : ℝ) ≤ η := hη.1
        dsimp only [ρ₀, u₀]
        linarith
  have hub_meas : Measurable shockUb := Measurable.ite measurableSet_Iic measurable_const
    measurable_const
  have hub_pos : ∀ s ≥ 0, 0 < shockUb s := fun s _ ↦ by
    rw [shockUb_def]; split_ifs <;> norm_num
  have hub_bdd : Bornology.IsBounded (shockUb '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2, by
        rintro _ ⟨s, _, rfl⟩
        rw [shockUb_def, Metric.mem_closedBall, Real.dist_eq, sub_zero]
        split_ifs <;> norm_num⟩
  have hG_neg : bdryPotential ρ_b shockUb (3 / 2) 2 < 0 := by
    have hle := bdryPotential_le measurable_const hub_meas (fun _ _ ↦ zero_lt_one) hub_pos
      isBounded_const_one_Icc hub_bdd (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) 2
    have hev : bdryPotentialFun ρ_b shockUb (1 / 2) (3 / 2) 2 = -1 / 8 := by
      rw [bdryPotentialFun_apply]
      have hcongr : (∫ η in (0 : ℝ)..(1 / 2 : ℝ),
          (3 / 2 - shockUb η * (2 - η)) * ρ_b η * shockUb η) =
          ∫ η in (0 : ℝ)..(1 / 2 : ℝ), (η - 1 / 2) := by
        refine intervalIntegral.integral_congr fun η hη ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hη
        rw [shockUb_of_le_one (hη.2.trans (by norm_num))]; dsimp only [ρ_b]; ring
      have hd : ∀ η ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) * (s - 1 / 2) / 2) (η - 1 / 2) η := fun η _ ↦ by
        have hs := (hasDerivAt_id η).sub_const (1 / 2)
        exact ((hs.mul hs).div_const 2).congr_deriv (by simp only [id_eq]; ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun η : ℝ ↦ η - 1 / 2).intervalIntegrable 0 (1 / 2))]
      norm_num
    linarith
  refine ⟨ρ₀, u₀, ρ_b, shockUb, 3 / 2, 2, by norm_num, by norm_num, measurable_const,
    measurable_const, fun _ _ ↦ zero_lt_one, isBounded_const_one_Icc, hu₀_bdd, measurable_const,
    hub_meas, fun _ _ ↦ zero_lt_one, hub_pos, isBounded_const_one_Icc, hub_bdd, ?_,
    tauMin_lt_tauMax_shock_witness.2.2⟩
  linarith

/-- Active witness for the boundary Dirac-mass regime (`F(0, t) < G(0, t)`): for `ρ₀ ≡ 1`,
`u₀ ≡ -2`, `ρ_b ≡ 1`, `u_b ≡ 1` at `t = 1`, we have `F(0, 1) ≤ -3/2 < -1/2 = G(0, 1)`, so
`u(0⁺, 1) < 0` and `densityMeasure {0} > 0`. -/
theorem exists_admissible_bdryDirac_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t : ℝ),
      0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun _ ↦ -2
  let ρ_b : ℝ → ℝ := fun _ ↦ 1
  let u_b : ℝ → ℝ := fun _ ↦ 1
  have hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq]⟩
  have hF_le : initPotential ρ₀ u₀ 0 1 ≤ -3 / 2 := by
    have hle := initPotential_le measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
      isBounded_const_one_Icc hu₀_bdd (by norm_num : (0 : ℝ) ≤ 1) 0 1
    have hev : initPotentialFun ρ₀ u₀ 1 0 1 = -3 / 2 := by
      rw [initPotentialFun_apply]
      have hcongr : (∫ η in (0 : ℝ)..1, (1 * u₀ η + η - 0) * ρ₀ η) =
          ∫ η in (0 : ℝ)..1, (η - 2) :=
        intervalIntegral.integral_congr fun η _ ↦ by dsimp only [ρ₀, u₀]; ring
      have hd : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (s - 2) * (s - 2) / 2) (η - 2) η := fun η _ ↦ by
        have hs := (hasDerivAt_id η).sub_const 2
        exact ((hs.mul hs).div_const 2).congr_deriv (by simp only [id_eq]; ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun η : ℝ ↦ η - 2).intervalIntegrable 0 1)]
      norm_num
    linarith
  have hG_eq : bdryPotential ρ_b u_b 0 1 = -1 / 2 := by
    rw [bdryPotential_zero_space measurable_const measurable_const (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) isBounded_const_one_Icc isBounded_const_one_Ici zero_le_one,
      bdryPotentialFun_apply]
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
  refine ⟨ρ₀, u₀, ρ_b, u_b, 1, zero_lt_one, measurable_const, measurable_const,
    fun _ _ ↦ zero_lt_one, isBounded_const_one_Icc, hu₀_bdd, measurable_const, measurable_const,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, isBounded_const_one_Icc,
    isBounded_const_one_Ici, ?_⟩
  linarith

end Witnesses

end Papers.arxiv_2104_10537

