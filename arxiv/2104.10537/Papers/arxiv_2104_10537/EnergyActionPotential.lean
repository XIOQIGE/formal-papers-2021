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
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2104_10537.EnergyActionWeakTime
public import Papers.arxiv_2104_10537.MassConservation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Action Potential `H` and Weak Derivatives `H_x = -q`, `H_t = 2E`

This module defines the kinetic-energy action potential $H(x, t)$ (`` of
`arXiv:2104.10537v1`) with its initial branch $H_1(x, t)$ and boundary branch $H_2(x, t)$, and
proves all claims of Lemma `` under standard Lean axioms.

Specifically, we formalize:
- `bdryActionPotentialFun`, `bdryActionPotential_eq_sInf`, `isLeast_bdryActionPotentialFun`:
  the variational minimization formula `\eqref{e3.26}` for $H_2(x, t) = \min_{\tau \ge 0}
  H_2(\tau, x, t)$.
- `neg_sub_mul_momentumPotential_le_actionPotential_sub`: the two-sided variational Lipschitz
  inequalities `\eqref{e3.29.2}` in the boundary-dominated regime $F(x, t) > G(x, t)$.
- `actionPotential_eq_zero_of_mem_equalPotentialSet`,
  `tendsto_bdryActionPotential_nhdsLT_equalLeft`,
  `tendsto_initActionPotential_nhdsGT_equalRight`: vanishing of $H$ on the equal-potential set
  $I(t) = [l(t), r(t)]$ together with $H_2(l(t)^-, t) = 0$ and $H_1(r(t)^+, t) = 0$.
- `actionPotential_eq_actionFubini`, `measurable_actionPotential_prod_Ioi`: global coincidence with
  the Fubini action functional on $(0, b_1] \times (0, b_2]$ and joint Borel measurability.
- `neg_integral_momentumPotential_eq_actionPotential_sub`,
  `integral_deriv_mul_actionPotential_eq_integral_mul_momentumPotential`,
  `integral_fderiv_space_actionPotential_eq_momentumPotential`,
  `integral_fderiv_time_actionPotential_eq_two_energy`: `\eqref{e3.24}` and the distributional
  derivatives $H_x = -q$ and $H_t = 2E$ on $(0, \infty)^2$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma ``, `\eqref{e3.24}`, `\eqref{e3.26}`, `\eqref{e3.29.2}`, $H_x = -q$,
    and $H_t = 2E$ (lines 1129--1193).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Initial and Boundary Branches `H₁`, `H₂`, and Action Potential `H` -/

/-- Initial branch $H_1(x, t) = \int_0^{y_*(x, t)} \rho_0(\eta) u_0(\eta) (X(\eta, t) - x)\,d\eta$
of the action potential (``). -/
noncomputable def initActionPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
    ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x)

/-- Boundary branch
$H_2(x, t) = -\int_0^{\tau_*(x, t)} \rho_b(\xi) u_b(\xi)^2 (Y(\xi, t) - x)\,d\xi$
of the action potential (``). -/
noncomputable def bdryActionPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  -∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
    ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x)

/-- Parameterized boundary action functional
$H_2(\tau, x, t) = -\int_0^{\tau} \rho_b(\xi) u_b(\xi)^2 (Y(\xi, t) - x)\,d\xi$
appearing in `\eqref{e3.26}`. -/
noncomputable def bdryActionPotentialFun (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (τ x t : ℝ) : ℝ :=
  -∫ ξ in (0 : ℝ)..τ, ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x)

/-- Generalized action potential $H(x, t)$ (``): $H_1(x, t)$ when
$F(x, t) \le G(x, t)$ and $H_2(x, t)$ when $F(x, t) > G(x, t)$. -/
noncomputable def actionPotential (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
    initActionPotential ρ₀ u₀ ρ_b u_b x t
  else
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t

section ActionPotentialDefs

theorem initActionPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    initActionPotential ρ₀ u₀ ρ_b u_b x t =
      ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
        ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) := by rfl

theorem bdryActionPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t =
      -∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by rfl

theorem bdryActionPotentialFun_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (τ x t : ℝ) :
    bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x t =
      -∫ ξ in (0 : ℝ)..τ, ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by rfl

theorem bdryActionPotential_eq_fun (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t =
      bdryActionPotentialFun ρ₀ u₀ ρ_b u_b (tauMin ρ_b u_b x t) x t := by rfl

theorem actionPotential_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    actionPotential ρ₀ u₀ ρ_b u_b x t =
      if initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
        initActionPotential ρ₀ u₀ ρ_b u_b x t
      else
        bdryActionPotential ρ₀ u₀ ρ_b u_b x t := by rfl

theorem actionPotential_of_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    actionPotential ρ₀ u₀ ρ_b u_b x t = initActionPotential ρ₀ u₀ ρ_b u_b x t := by
  rw [actionPotential_def, ite_eq_left hle]

theorem actionPotential_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    actionPotential ρ₀ u₀ ρ_b u_b x t = bdryActionPotential ρ₀ u₀ ρ_b u_b x t := by
  rw [actionPotential_def, ite_eq_right (not_le_of_gt hlt)]

end ActionPotentialDefs

/-! ### 2. Variational Characterization `\eqref{e3.26}` and Spatial Bounds `\eqref{e3.29.2}` -/

section ActionVariational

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

private lemma intervalIntegrable_initActionIntegrand {a b x t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun η ↦ ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x))
      volume a b := by
  have hm_X := measurable_initCharCurve_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm : Measurable (fun η ↦ ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x)) :=
    (hρ₀_meas.mul hu₀_meas).mul (hm_X.sub measurable_const)
  have hV_nn : 0 ≤ velocitySupBound u₀ u_b :=
    zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  let M : ℝ := max a b + |t| * velocitySupBound u₀ u_b + |x|
  refine ((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd ha hb).norm.const_mul
    M).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with η hη
  have hη_mem := Set.uIoc_subset_uIcc hη
  have hη0 : 0 ≤ η := (le_min ha hb).trans hη_mem.1
  have hη_max : η ≤ max a b := hη_mem.2
  have hX_bd : |initCharCurve ρ₀ u₀ ρ_b u_b η t - x| ≤ M := by
    have hX := (lipschitzWith_initCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd η).dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, initCharCurve_zero, max_eq_right hη0,
      Real.coe_toNNReal _ hV_nn] at hX
    have h1 : |initCharCurve ρ₀ u₀ ρ_b u_b η t| ≤ η + |t| * velocitySupBound u₀ u_b := by
      linarith [abs_sub_abs_le_abs_sub (initCharCurve ρ₀ u₀ ρ_b u_b η t) η, abs_of_nonneg hη0]
    exact (abs_sub _ _).trans (by dsimp only [M]; linarith)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (ρ₀ η) (u₀ η)]
  exact (mul_le_mul_of_nonneg_left hX_bd (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma intervalIntegrable_bdryActionIntegrand {a b x t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x))
      volume a b := by
  have hm_Y := measurable_ite_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm : Measurable (fun ξ ↦
      if 0 ≤ ξ then
        ρ_b ξ * u_b ξ ^ 2 * ((if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0) - x)
      else 0) :=
    Measurable.ite measurableSet_Ici
      ((hρb_meas.mul (hub_meas.pow_const 2)).mul (hm_Y.sub measurable_const)) measurable_const
  let M : ℝ := bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t + |x|
  refine ((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd
    ha hb).norm.const_mul M).mono_fun' ?_ ?_
  · refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    have hξ0 : 0 ≤ ξ := (le_min ha hb).trans (Set.uIoc_subset_uIcc hξ).1
    simp [hξ0]
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    have hξ0 : 0 ≤ ξ := (le_min ha hb).trans (Set.uIoc_subset_uIcc hξ).1
    have hY_nn : 0 ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := bdryCharCurve_nonneg ξ t
    have hY_le : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t :=
      antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd ht hξ0
    have hY_bd : |bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x| ≤ M :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hY_nn]; dsimp only [M]; linarith)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hY_bd (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Variational comparison `H_2(x, t) ≤ H_2(τ, x, t)` (`\eqref{e3.26}`) for all `x > 0`, `t > 0`,
`G(x, t) ≤ F(x, t)`, and `τ ≥ 0`. -/
theorem bdryActionPotential_le_bdryActionPotentialFun {x t τ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) (hτ : 0 ≤ τ) :
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t ≤ bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x t := by
  have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hτ ht.le (x := x))
    (intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ hτ0 ht.le (x := x))
  have hdiff : (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x)) -
      ∫ ξ in (0 : ℝ)..τ, ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) =
      ∫ ξ in τ..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by
    linarith [hadj]
  rw [bdryActionPotential_eq_fun, bdryActionPotentialFun_def, bdryActionPotentialFun_def,
    ← sub_nonneg, sub_neg_eq_add, neg_add_eq_sub, hdiff]
  rcases le_total τ (tauMin ρ_b u_b x t) with hle_τ | hge_τ
  · rw [intervalIntegral.integral_of_le hle_τ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ ?_
    have hξ0 : 0 ≤ ξ := hτ.trans hξ.1.le
    have hY := le_bdryCharCurve_of_bdry_le_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hle hξ.2
    have hw : 0 ≤ ρ_b ξ * u_b ξ ^ 2 :=
      mul_nonneg (hρb_pos ξ hξ0).le (sq_nonneg _)
    nlinarith [hw, hY]
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hge_τ, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ ?_
    have hξ0 : 0 ≤ ξ := hτ0.trans hξ.1.le
    have hY := bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (Or.inr hξ.1.le)
    have hw : 0 ≤ ρ_b ξ * u_b ξ ^ 2 :=
      mul_nonneg (hρb_pos ξ hξ0).le (sq_nonneg _)
    nlinarith [hw, hY]

/-- `bdryActionPotential x t` attains the minimum of `τ ↦ bdryActionPotentialFun τ x t` on
`[0, ∞)` (`\eqref{e3.26}`) whenever `x > 0`, `t > 0`, and `G(x, t) ≤ F(x, t)`. -/
theorem isLeast_bdryActionPotentialFun {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    IsLeast ((fun τ ↦ bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x t) '' Set.Ici 0)
      (bdryActionPotential ρ₀ u₀ ρ_b u_b x t) := by
  refine ⟨⟨tauMin ρ_b u_b x t,
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t, rfl⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact bdryActionPotential_le_bdryActionPotentialFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hle hτ

/-- Minimization identity `H_2(x, t) = min_{τ ≥ 0} H_2(τ, x, t)` (`\eqref{e3.26}`). -/
theorem bdryActionPotential_eq_sInf {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t =
      sInf ((fun τ ↦ bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x t) '' Set.Ici 0) :=
  (isLeast_bdryActionPotentialFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx ht hle).csInf_eq.symm

/-- Linearity in `x` of `bdryActionPotentialFun τ x t` for `τ ≥ 0`, `t ≥ 0`. -/
theorem bdryActionPotentialFun_sub_space {τ x₁ x₂ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x₁ t - bdryActionPotentialFun ρ₀ u₀ ρ_b u_b τ x₂ t =
      (x₁ - x₂) * ∫ ξ in (0 : ℝ)..τ, ρ_b ξ * u_b ξ ^ 2 := by
  rw [bdryActionPotentialFun_def, bdryActionPotentialFun_def, sub_neg_eq_add, add_comm,
    ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hτ ht)
      (intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hτ ht)]
  have heq : (fun ξ ↦
      ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₂) -
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₁)) =
      fun ξ ↦ (x₁ - x₂) * (ρ_b ξ * u_b ξ ^ 2) := by
    ext ξ; ring
  rw [heq, intervalIntegral.integral_const_mul]

/-- Two-sided variational inequalities `\eqref{e3.29.2}` in the boundary-dominated region
$F > G$: $-(x_1 - x_2) q(x_1, t) \le H(x_1, t) - H(x_2, t) \le -(x_1 - x_2) q(x_2, t)$. -/
theorem neg_sub_mul_momentumPotential_le_actionPotential_sub {x₁ x₂ t : ℝ} (hx₁ : 0 < x₁)
    (hx₂ : 0 < x₂) (ht : 0 < t)
    (hlt₁ : bdryPotential ρ_b u_b x₁ t < initPotential ρ₀ u₀ x₁ t)
    (hlt₂ : bdryPotential ρ_b u_b x₂ t < initPotential ρ₀ u₀ x₂ t) :
    -(x₁ - x₂) * momentumPotential ρ₀ u₀ ρ_b u_b x₁ t ≤
        actionPotential ρ₀ u₀ ρ_b u_b x₁ t - actionPotential ρ₀ u₀ ρ_b u_b x₂ t ∧
      actionPotential ρ₀ u₀ ρ_b u_b x₁ t - actionPotential ρ₀ u₀ ρ_b u_b x₂ t ≤
        -(x₁ - x₂) * momentumPotential ρ₀ u₀ ρ_b u_b x₂ t := by
  rw [actionPotential_of_bdry_lt hlt₁, actionPotential_of_bdry_lt hlt₂,
    momentumPotential_of_bdry_lt hx₁.le hlt₁, momentumPotential_of_bdry_lt hx₂.le hlt₂]
  have hτ₁ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁.le t
  have hτ₂ := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂.le t
  have hmin₁ := bdryActionPotential_le_bdryActionPotentialFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ ht hlt₁.le hτ₂
  have hmin₂ := bdryActionPotential_le_bdryActionPotentialFun hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht hlt₂.le hτ₁
  have hlin₁ := bdryActionPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₁ ht.le (x₁ := x₁) (x₂ := x₂)
  have hlin₂ := bdryActionPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ₂ ht.le (x₁ := x₁) (x₂ := x₂)
  simp only [bdryActionPotential_eq_fun] at hmin₁ hmin₂ ⊢
  simp only [mul_neg, neg_mul, neg_neg]
  constructor <;> linarith

end ActionVariational

/-! ### 3. Vanishing on `equalPotentialSet t` and One-Sided Boundary Limits -/

section ActionEqualPotentialLimits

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

/-- When `x > 0`, `t > 0`, and `F(x, t) = G(x, t)`, the initial action branch `H_1(x, t)`
vanishes. -/
theorem initActionPotential_eq_zero_of_eq {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) :
    initActionPotential ρ₀ u₀ ρ_b u_b x t = 0 := by
  have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_le := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  rw [initActionPotential_def, intervalIntegral.integral_of_le hy0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
  have hX := initCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq ⟨hη.1, hη.2.trans_le hy_le⟩
  simp [hX]

/-- When `x > 0`, `t > 0`, and `F(x, t) = G(x, t)`, the boundary action branch `H_2(x, t)`
vanishes. -/
theorem bdryActionPotential_eq_zero_of_eq {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t) :
    bdryActionPotential ρ₀ u₀ ρ_b u_b x t = 0 := by
  have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hτ_le := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  rw [bdryActionPotential_def, intervalIntegral.integral_of_le hτ0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h0 : (∫ ξ in Set.Ioo (0 : ℝ) (tauMin ρ_b u_b x t),
      ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x)) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
    have hY := bdryCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq ⟨hξ.1, hξ.2.trans_le hτ_le⟩
    simp [hY]
  rw [h0, neg_zero]

/-- For `t > 0` and any positive point `x ∈ I(t) = equalPotentialSet t`, `H(x, t) = 0`
(`rem:limitstaustar` / `lem:qEsol`). -/
theorem actionPotential_eq_zero_of_mem_equalPotentialSet {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hxI : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t) :
    actionPotential ρ₀ u₀ ρ_b u_b x t = 0 := by
  have heq := (mem_equalPotentialSet_iff.mp hxI).2
  rw [actionPotential_of_le heq.le]
  exact initActionPotential_eq_zero_of_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq

/-- Left limit `H_2(l(t)^-, t) = 0` at the left endpoint `l(t) = equalLeft t` when `t > 0`,
`l(t) > 0`, and `l(t) ∈ equalPotentialSet t` (`lem:qEsol`, case (c)). -/
theorem tendsto_bdryActionPotential_nhdsLT_equalLeft {t : ℝ} (ht : 0 < t)
    (hl_pos : 0 < equalLeft ρ₀ u₀ ρ_b u_b t)
    (hlI : equalLeft ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t) :
    Tendsto (fun x ↦ bdryActionPotential ρ₀ u₀ ρ_b u_b x t)
      (𝓝[<] equalLeft ρ₀ u₀ ρ_b u_b t) (𝓝 0) := by
  set l := equalLeft ρ₀ u₀ ρ_b u_b t
  have hsplit : ∀ x : ℝ, 0 ≤ x →
      bdryActionPotential ρ₀ u₀ ρ_b u_b x t =
        (-∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
            ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l)) -
          (l - x) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2 := fun x hx ↦ by
    have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t
    have hi1 := intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hτ0 ht.le (x := l)
    have hi2 := (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd
      le_rfl hτ0).const_mul (l - x)
    have heq : (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x)) =
        fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l) +
          (l - x) * (ρ_b ξ * u_b ξ ^ 2) := by
      ext ξ; ring
    rw [bdryActionPotential_def, heq, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
    ring
  have hτ_lim : Tendsto (fun x ↦ tauMin ρ_b u_b x t) (𝓝[<] l) (𝓝 (tauMax ρ_b u_b l t)) :=
    tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl_pos ht.le
  have hτ_lim' : Tendsto (fun x ↦ tauMin ρ_b u_b x t) (𝓝[<] l)
      (𝓝[Set.Ici 0] (tauMax ρ_b u_b l t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim
      (by filter_upwards [Ioo_mem_nhdsLT hl_pos] with x hx
          exact tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le t)
  have hc₁ : ContinuousOn
      (fun τ ↦ -∫ ξ in (0 : ℝ)..τ,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l))
      (Set.Ici 0) :=
    (continuousOn_primitive_Ici fun _ hτ ↦
      intervalIntegrable_bdryActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hτ ht.le).neg
  have hc₂ : ContinuousOn (fun τ ↦ ∫ ξ in (0 : ℝ)..τ, ρ_b ξ * u_b ξ ^ 2) (Set.Ici 0) :=
    continuousOn_primitive_Ici fun _ hτ ↦
      intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hτ
  have hlim1 : Tendsto
      (fun x ↦ -∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l))
      (𝓝[<] l) (𝓝 0) := by
    have hτM := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl_pos.le t
    have hzero : (-∫ ξ in (0 : ℝ)..tauMax ρ_b u_b l t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l)) = 0 := by
      rw [intervalIntegral.integral_of_le hτM, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have h0 : (∫ ξ in Set.Ioo (0 : ℝ) (tauMax ρ_b u_b l t),
          ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l)) = 0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
        have hY := bdryCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl_pos ht (mem_equalPotentialSet_iff.mp hlI).2 hξ
        simp [hY]
      rw [h0, neg_zero]
    have hlim : Tendsto (fun x ↦ -∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
        ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l))
        (𝓝[<] l)
        (𝓝 (-∫ ξ in (0 : ℝ)..tauMax ρ_b u_b l t,
          ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l))) :=
      (hc₁ _ hτM).tendsto.comp hτ_lim'
    rwa [hzero] at hlim
  have hlim2 : Tendsto
      (fun x ↦ (l - x) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2)
      (𝓝[<] l) (𝓝 0) := by
    have hsub0 : Tendsto (fun x ↦ l - x) (𝓝[<] l) (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ l - x) (𝓝 l) (𝓝 (l - l)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
    have hτM := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hl_pos.le t
    have hcomp : Tendsto (fun x ↦ ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2)
        (𝓝[<] l) (𝓝 (∫ ξ in (0 : ℝ)..tauMax ρ_b u_b l t, ρ_b ξ * u_b ξ ^ 2)) :=
      (hc₂ _ hτM).tendsto.comp hτ_lim'
    have hmul := hsub0.mul hcomp
    rwa [zero_mul] at hmul
  have hlim : Tendsto
      (fun x ↦ (-∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - l)) -
        (l - x) * ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t, ρ_b ξ * u_b ξ ^ 2)
      (𝓝[<] l) (𝓝 0) := by
    simpa only [sub_zero] using hlim1.sub hlim2
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl_pos] with x hx
  exact (hsplit x hx.1.le).symm

/-- Right limit `H_1(r(t)^+, t) = 0` at the right endpoint `r(t) = equalRight t` when `t > 0`,
`r(t) > 0`, and `r(t) ∈ equalPotentialSet t` (`lem:qEsol`, case (c)). -/
theorem tendsto_initActionPotential_nhdsGT_equalRight {t : ℝ} (ht : 0 < t)
    (hr_pos : 0 < equalRight ρ₀ u₀ ρ_b u_b t)
    (hrI : equalRight ρ₀ u₀ ρ_b u_b t ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t) :
    Tendsto (fun x ↦ initActionPotential ρ₀ u₀ ρ_b u_b x t)
      (𝓝[>] equalRight ρ₀ u₀ ρ_b u_b t) (𝓝 0) := by
  set r := equalRight ρ₀ u₀ ρ_b u_b t
  have hsplit : ∀ x : ℝ,
      initActionPotential ρ₀ u₀ ρ_b u_b x t =
        (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
            ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r)) +
          (r - x) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η := fun x ↦ by
    have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hi1 := intervalIntegrable_initActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hy0 (x := r) (t := t)
    have hi2 := ((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
      le_rfl hy0).congr (fun η _ ↦ mul_comm _ _)).const_mul (r - x)
    have heq : (fun η ↦ ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x)) =
        fun η ↦ ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r) +
          (r - x) * (ρ₀ η * u₀ η) := by
      ext η; ring
    rw [initActionPotential_def, heq, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
  have hy_lim : Tendsto (fun x ↦ yMin ρ₀ u₀ x t) (𝓝[>] r) (𝓝 (yMax ρ₀ u₀ r t)) :=
    tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd r t
  have hy_lim' : Tendsto (fun x ↦ yMin ρ₀ u₀ x t) (𝓝[>] r) (𝓝[Set.Ici 0] (yMax ρ₀ u₀ r t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
      (Filter.Eventually.of_forall fun x ↦
        yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
  have hc₁ : ContinuousOn
      (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r))
      (Set.Ici 0) :=
    continuousOn_primitive_Ici fun _ hy ↦
      intervalIntegrable_initActionIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hy
  have hc₂ : ContinuousOn (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η * u₀ η) (Set.Ici 0) :=
    continuousOn_primitive_Ici fun _ hy ↦
      (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hy).congr
        fun _ _ ↦ mul_comm _ _
  have hlim1 : Tendsto
      (fun x ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
        ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r))
      (𝓝[>] r) (𝓝 0) := by
    have hyM := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd r t
    have hzero : (∫ η in (0 : ℝ)..yMax ρ₀ u₀ r t,
        ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r)) = 0 := by
      rw [intervalIntegral.integral_of_le hyM, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
      have hX := initCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hr_pos ht (mem_equalPotentialSet_iff.mp hrI).2 hη
      simp [hX]
    have hlim : Tendsto (fun x ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
        ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r))
        (𝓝[>] r)
        (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ r t,
          ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r))) :=
      (hc₁ _ hyM).tendsto.comp hy_lim'
    rwa [hzero] at hlim
  have hlim2 : Tendsto
      (fun x ↦ (r - x) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η)
      (𝓝[>] r) (𝓝 0) := by
    have hsub0 : Tendsto (fun x ↦ r - x) (𝓝[>] r) (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ r - x) (𝓝 r) (𝓝 (r - r)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
    have hyM := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd r t
    have hcomp : Tendsto (fun x ↦ ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η)
        (𝓝[>] r) (𝓝 (∫ η in (0 : ℝ)..yMax ρ₀ u₀ r t, ρ₀ η * u₀ η)) :=
      (hc₂ _ hyM).tendsto.comp hy_lim'
    have hmul := hsub0.mul hcomp
    rwa [zero_mul] at hmul
  have hlim : Tendsto
      (fun x ↦ (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
          ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - r)) +
        (r - x) * ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η)
      (𝓝[>] r) (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  exact hlim.congr fun x ↦ (hsplit x).symm

end ActionEqualPotentialLimits

/-! ### 4. Unified Fubini Coincidence, Measurability, and Weak Derivatives of `H` -/

section ActionWeakDerivatives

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

/-- Coincidence `actionPotential x t = actionFubini R₀ T₀ x t` everywhere on `(0, b₁] × (0, b₂]`
whenever `b₁ + velocitySupBound u₀ u_b * b₂ ≤ R₀` and `b₂ ≤ T₀`. -/
theorem actionPotential_eq_actionFubini {b₁ b₂ R₀ T₀ x t : ℝ} (hx : 0 < x) (hxb : x ≤ b₁)
    (ht : 0 < t) (htb : t ≤ b₂)
    (hR₀ : b₁ + velocitySupBound u₀ u_b * b₂ ≤ R₀) (hT₀ : b₂ ≤ T₀) :
    actionPotential ρ₀ u₀ ρ_b u_b x t = actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ x t := by
  rw [actionFubini_eq_branch hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos
    hub_pos hρb_bdd hub_bdd hx hxb ht htb hR₀ hT₀, actionPotential_def]
  rfl

/-- Joint Borel measurability of `actionPotential` truncated outside `(0, ∞)^2`. -/
theorem measurable_actionPotential_prod_Ioi :
    Measurable fun p : ℝ × ℝ ↦
      if 0 < p.1 ∧ 0 < p.2 then actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2 else 0 := by
  let V := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  let FN : ℕ → ℝ × ℝ → ℝ := fun N p ↦
    (Set.Ioc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Ioc (0 : ℝ) ((N : ℝ) + 1)).indicator
      (fun q ↦ actionFubini ρ₀ u₀ ρ_b u_b (((N : ℝ) + 1) + V * ((N : ℝ) + 1)) ((N : ℝ) + 1)
        q.1 q.2)
      p
  have hFN_meas : ∀ N : ℕ, Measurable (FN N) := fun N ↦ by
    have hR₀ : 0 ≤ ((N : ℝ) + 1) + V * ((N : ℝ) + 1) := by positivity
    have hT₀ : 0 ≤ (N : ℝ) + 1 := by positivity
    exact (measurable_actionFubini hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hR₀ hT₀).indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  refine measurable_of_tendsto_metrizable hFN_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · simp only [hp, and_self, ↓reduceIte]
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈max p.1 p.2⌉₊) fun N hN ↦ ?_
    have hp1 : p.1 ≤ (N : ℝ) + 1 :=
      (le_max_left p.1 p.2).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hN))
    have hp2 : p.2 ≤ (N : ℝ) + 1 :=
      (le_max_right p.1 p.2).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hN))
    have hmem : p ∈ Set.Ioc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Ioc (0 : ℝ) ((N : ℝ) + 1) :=
      ⟨⟨hp.1, hp1⟩, ⟨hp.2, hp2⟩⟩
    dsimp only [FN]
    rw [Set.indicator_of_mem hmem]
    exact (actionPotential_eq_actionFubini hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp.1 hp1 hp.2 hp2 le_rfl le_rfl).symm
  · simp only [hp, ↓reduceIte]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
    have hnot : p ∉ Set.Ioc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Ioc (0 : ℝ) ((N : ℝ) + 1) := fun h ↦
      hp ⟨h.1.1, h.2.1⟩
    dsimp only [FN]
    rw [Set.indicator_of_notMem hnot]

/-- Uniform box bound for `|actionPotential x t|` on `(0, b₁] × (0, b₂]`. -/
theorem abs_actionPotential_le_of_mem_box {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ C ≥ 0, ∀ x ∈ Set.Ioc 0 b₁, ∀ t ∈ Set.Ioc 0 b₂,
      |actionPotential ρ₀ u₀ ρ_b u_b x t| ≤ C := by
  let V := velocitySupBound u₀ u_b
  have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  let R₀ := b₁ + V * b₂
  let T₀ := b₂
  have hR₀ : 0 ≤ R₀ := by positivity
  have hT₀ : 0 ≤ T₀ := hb₂.le
  let I₁ := ∫ η in (0 : ℝ)..R₀, |ρ₀ η * u₀ η|
  let I₂ := ∫ ξ in (0 : ℝ)..T₀, |ρ_b ξ * u_b ξ ^ 2|
  have hI₁ : 0 ≤ I₁ := intervalIntegral.integral_nonneg hR₀ fun _ _ ↦ abs_nonneg _
  have hI₂ : 0 ≤ I₂ := intervalIntegral.integral_nonneg hT₀ fun _ _ ↦ abs_nonneg _
  let C := b₁ * I₁ + max b₁ (V * b₂) * I₂
  refine ⟨C, by positivity, fun x hx t ht ↦ ?_⟩
  have hY0 : bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t ≤ V * b₂ := by
    have hY := lipschitzWith_bdryCharCurve_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl
    have hd : |bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t - 0| ≤ V * |t - 0| := by
      simpa [V, Real.dist_eq, max_eq_left hV_nn, bdryCharCurve_self] using hY.dist_le_mul t 0
    rw [sub_zero, sub_zero, abs_of_nonneg (bdryCharCurve_nonneg 0 t),
      abs_of_nonneg ht.1.le] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left ht.2 hV_nn)
  rw [actionPotential_eq_actionFubini hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hx.1 hx.2 ht.1 ht.2 le_rfl le_rfl, actionFubini_def]
  have h1 : |∫ η in (0 : ℝ)..R₀, ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| ≤
      b₁ * I₁ := by
    rw [intervalIntegral.integral_of_le hR₀, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hw1 : IntegrableOn (fun η ↦ |ρ₀ η * u₀ η|) (Set.Ioc 0 R₀) volume := by
      have h := (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hR₀).1.norm
      exact h.congr (Filter.Eventually.of_forall fun η ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, mul_comm])
    have hmono : (∫ η in Set.Ioc (0 : ℝ) R₀,
        ‖ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0‖) ≤
        ∫ η in Set.Ioc (0 : ℝ) R₀, b₁ * |ρ₀ η * u₀ η| := by
      refine MeasureTheory.integral_mono_ae ?_ (hw1.const_mul b₁) ?_
      · exact ((intervalIntegrable_initActionTrunc_norm hR₀ hx.2 ht.1) :
          IntegrableOn _ (Set.Ioc 0 R₀) volume) |>.norm
      · filter_upwards with η
        have hX0 := initCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) η t
        have hmin : |min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| ≤ b₁ :=
          abs_le.mpr ⟨le_min (by linarith [hx.2]) (by linarith [hb₁]),
            (min_le_right _ _).trans hb₁.le⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left hmin (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hI : (∫ η in Set.Ioc (0 : ℝ) R₀, b₁ * |ρ₀ η * u₀ η|) = b₁ * I₁ := by
      dsimp only [I₁]
      rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hR₀]
    exact hmono.trans_eq hI
  have h2 : |∫ ξ in (0 : ℝ)..T₀, ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| ≤
      max b₁ (V * b₂) * I₂ := by
    rw [intervalIntegral.integral_of_le hT₀, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hw2 : IntegrableOn (fun ξ ↦ |ρ_b ξ * u_b ξ ^ 2|) (Set.Ioc 0 T₀) volume :=
      (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hT₀).1.norm
    have hmono : (∫ ξ in Set.Ioc (0 : ℝ) T₀,
        ‖ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0‖) ≤
        ∫ ξ in Set.Ioc (0 : ℝ) T₀, max b₁ (V * b₂) * |ρ_b ξ * u_b ξ ^ 2| := by
      refine MeasureTheory.integral_mono_ae ?_ (hw2.const_mul (max b₁ (V * b₂))) ?_
      · have h_int : IntervalIntegrable
            (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0)
            volume 0 T₀ := by
          have hm_Y := measurable_ite_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
          have hm : Measurable (fun ξ ↦
              if 0 ≤ ξ then
                ρ_b ξ * u_b ξ ^ 2 *
                  max ((if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0) - x) 0
              else 0) :=
            Measurable.ite measurableSet_Ici
              ((hρb_meas.mul (hub_meas.pow_const 2)).mul
                ((hm_Y.sub measurable_const).max measurable_const))
              measurable_const
          refine ((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd
            le_rfl hT₀).norm.const_mul (max b₁ (V * b₂))).mono_fun' ?_ ?_
          · refine hm.aestronglyMeasurable.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
            have hξ0 : 0 ≤ ξ := (le_min le_rfl hT₀).trans (Set.uIoc_subset_uIcc hξ).1
            simp [hξ0]
          · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
            have hξ0 : 0 ≤ ξ := (le_min le_rfl hT₀).trans (Set.uIoc_subset_uIcc hξ).1
            have hY_nn := bdryCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t
            have hY_le := (antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.1.le hξ0).trans hY0
            have hmax : |max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| ≤ max b₁ (V * b₂) :=
              abs_le.mpr ⟨(neg_nonpos.mpr (le_max_of_le_left hb₁.le)).trans (le_max_right _ _),
                max_le (by linarith [hY_le, hY_nn, hx.1, le_max_right b₁ (V * b₂)])
                  (le_max_of_le_left hb₁.le)⟩
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hmax (abs_nonneg _)).trans_eq (mul_comm _ _)
        exact (h_int.1).norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
        have hY_nn := bdryCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t
        have hY_le := (antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.1.le hξ.1.le).trans hY0
        have hmax : |max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| ≤ max b₁ (V * b₂) :=
          abs_le.mpr ⟨(neg_nonpos.mpr (le_max_of_le_left hb₁.le)).trans (le_max_right _ _),
            max_le (by linarith [hY_le, hY_nn, hx.1, le_max_right b₁ (V * b₂)])
              (le_max_of_le_left hb₁.le)⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left hmax (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hI : (∫ ξ in Set.Ioc (0 : ℝ) T₀, max b₁ (V * b₂) * |ρ_b ξ * u_b ξ ^ 2|) =
        max b₁ (V * b₂) * I₂ := by
      dsimp only [I₂]
      rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hT₀]
    exact hmono.trans_eq hI
  exact (abs_sub _ _).trans (add_le_add h1 h2)
where
  intervalIntegrable_initActionTrunc_norm {R₀ x t : ℝ} (hR₀ : 0 ≤ R₀) (_hx : x ≤ b₁) (_ht : 0 < t) :
      IntegrableOn (fun η ↦ ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0)
        (Set.Ioc 0 R₀) volume := by
    have hm_X := measurable_initCharCurve_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    have hm : Measurable (fun η ↦ ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) :=
      (hρ₀_meas.mul hu₀_meas).mul ((hm_X.sub measurable_const).min measurable_const)
    exact (((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
      le_rfl hR₀).1.norm.const_mul |x|).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        have hX0 := initCharCurve_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) η t
        have hmin : |min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| ≤ |x| :=
          abs_le.mpr ⟨le_min (by linarith [neg_le_neg (le_abs_self x)])
              (neg_nonpos.mpr (abs_nonneg x)),
            (min_le_right _ _).trans (abs_nonneg x)⟩
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (ρ₀ η) (u₀ η)]
        exact (mul_le_mul_of_nonneg_left hmin (abs_nonneg _)).trans_eq (mul_comm _ _)))

/-- Spatial integral identity `\eqref{e3.24}` for `actionPotential`: for all `0 < x₁ ≤ x₂` and
`t > 0`, `-(∫ x in x₁..x₂, q(x, t)) = H(x₂, t) - H(x₁, t)`. -/
theorem neg_integral_momentumPotential_eq_actionPotential_sub {x₁ x₂ t : ℝ} (hx₁ : 0 < x₁)
    (hx₁₂ : x₁ ≤ x₂) (ht : 0 < t) :
    -(∫ x in x₁..x₂, momentumPotential ρ₀ u₀ ρ_b u_b x t) =
      actionPotential ρ₀ u₀ ρ_b u_b x₂ t - actionPotential ρ₀ u₀ ρ_b u_b x₁ t := by
  let R₀ := x₂ + velocitySupBound u₀ u_b * t
  have h1 := actionPotential_eq_actionFubini hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₁₂ ht le_rfl (R₀ := R₀) (T₀ := t)
    le_rfl le_rfl
  have h2 := actionPotential_eq_actionFubini hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx₁.trans_le hx₁₂) le_rfl ht le_rfl
    (R₀ := R₀) (T₀ := t) le_rfl le_rfl
  rw [h1, h2]
  exact neg_integral_momentumPotential_eq_actionFubini_sub hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₁₂ ht le_rfl le_rfl

/-- Fixed-time weak spatial derivative $H_x = -q$ on $(0, \infty)$ (``): for any
`t > 0` and `C¹` test function `φ : ℝ → ℝ` with compact support in `(0, ∞)`,
`∫ x, deriv φ x * H(x, t) = ∫ x, φ x * q(x, t)`. -/
theorem integral_deriv_mul_actionPotential_eq_integral_mul_momentumPotential {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    (∫ x, deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b x t) =
      ∫ x, φ x * momentumPotential ρ₀ u₀ ρ_b u_b x t := by
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
  · have hzero : φ = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by rw [hemp]; simp)
    simp [hzero]
  · obtain ⟨p_min, hp_min, hmin⟩ := (hφ_supp : IsCompact (tsupport φ)).exists_isMinOn hne
      continuousOn_id
    obtain ⟨p_max, hp_max, hmax⟩ := (hφ_supp : IsCompact (tsupport φ)).exists_isMaxOn hne
      continuousOn_id
    let a₁ := p_min / 2
    let b₁ := p_max + 1
    have ha₁ : 0 < a₁ := half_pos (hφ_pos hp_min)
    have hab₁ : a₁ < b₁ := by
      have : p_min ≤ p_max := hmin hp_max
      change p_min / 2 < p_max + 1
      linarith [show 0 < p_min from hφ_pos hp_min]
    have hsupp_box : tsupport φ ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
      ⟨by change p_min / 2 < x
          linarith [show p_min ≤ x from hmin hx, show 0 < p_min from hφ_pos hp_min],
        by change x < p_max + 1; linarith [show x ≤ p_max from hmax hx]⟩
    have hφ_out : ∀ x ∉ Set.Ioc a₁ b₁, φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(hsupp_box hm).1, (hsupp_box hm).2.le⟩
    have hdφ_out : ∀ x ∉ Set.Ioc a₁ b₁, deriv φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hx ⟨(hsupp_box (tsupport_deriv_subset hm)).1, (hsupp_box (tsupport_deriv_subset hm)).2.le⟩
    have hφa₁ : φ a₁ = 0 := hφ_out a₁ (by simp)
    have hφb₁ : φ b₁ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (hsupp_box hm).2.ne rfl
    let μ := volume.restrict (Set.Ioc a₁ b₁)
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hq_meas : Measurable (fun x ↦ momentumPotential ρ₀ u₀ ρ_b u_b x t) := by
      have hm := measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      have hc : Measurable (fun x : ℝ ↦
          (⟨(x, t), ⟨trivial, ht.le⟩⟩ : ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
        ((continuous_id.prodMk continuous_const).subtype_mk fun _ ↦ ⟨trivial, ht.le⟩).measurable
      exact hm.comp hc
    obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
    let V := velocitySupBound u₀ u_b
    have hV_nn : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
    let Cq := |momentumPotential ρ₀ u₀ ρ_b u_b 0 t| +
      V * (massPotential ρ₀ u₀ ρ_b u_b b₁ t - massPotential ρ₀ u₀ ρ_b u_b 0 t)
    have hq_bd : ∀ s ∈ Set.Ioc a₁ b₁, |momentumPotential ρ₀ u₀ ρ_b u_b s t| ≤ Cq := fun s hs ↦ by
      have hs0 : 0 ≤ s := (ha₁.trans hs.1).le
      have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
        hs0 (t := t)
      rw [max_self] at hb
      have hm0 := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hs0
      have hmb := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hs.2
      linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b s t)
        (momentumPotential ρ₀ u₀ ρ_b u_b 0 t), mul_le_mul_of_nonneg_left hmb hV_nn]
    have hq_int : Integrable (fun s ↦ momentumPotential ρ₀ u₀ ρ_b u_b s t) μ :=
      (integrable_const Cq : Integrable _ μ).mono' hq_meas.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_eq_abs]; exact hq_bd s hs)
    have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    obtain ⟨Cd, hCd⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx ↦ by
        by_contra hnot
        exact hx (hdφ_out x fun hm ↦ hnot ⟨hm.1.le, hm.2⟩))).exists_bound_of_continuous hdφ_cont
    have hF_meas : Measurable (Function.uncurry fun x s ↦
        if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((hdφ_cont.measurable.comp measurable_fst).mul (hq_meas.comp measurable_snd).neg)
        measurable_const
    have hF_int : Integrable (Function.uncurry fun x s ↦
        if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) (μ.prod μ) := by
      refine (integrable_const (|Cd| * Cq) : Integrable _ (μ.prod μ)).mono'
        hF_meas.aestronglyMeasurable ?_
      have hae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Set.Ioc a₁ b₁ ∧ q.2 ∈ Set.Ioc a₁ b₁ := by
        dsimp only [μ]; rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hae] with ⟨x, s⟩ ⟨_, hs⟩
      dsimp only [Function.uncurry]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((hCd x).trans (le_abs_self Cd)))
          (hq_bd s hs) (abs_nonneg _) (abs_nonneg _)
      · rw [norm_zero]
        have h0 : 0 ≤ Cq := (abs_nonneg _).trans (hq_bd s hs)
        exact mul_nonneg (abs_nonneg _) h0
    have hlhs_restrict : (∫ x, deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b x t) =
        ∫ x in Set.Ioc a₁ b₁, deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b x t := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc a₁ b₁
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hdφ_out x hx]
    have hrhs_restrict : (∫ x, φ x * momentumPotential ρ₀ u₀ ρ_b u_b x t) =
        ∫ x in Set.Ioc a₁ b₁, φ x * momentumPotential ρ₀ u₀ ρ_b u_b x t := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc a₁ b₁
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hφ_out x hx]
    have hexpand : ∀ x ∈ Set.Ioc a₁ b₁,
        deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b x t =
          deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b a₁ t +
            ∫ s in Set.Ioc a₁ b₁,
              if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0 :=
      fun x hx ↦ by
        have hsub := neg_integral_momentumPotential_eq_actionPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha₁ hx.1.le ht
        have hH : actionPotential ρ₀ u₀ ρ_b u_b x t =
            actionPotential ρ₀ u₀ ρ_b u_b a₁ t -
              ∫ s in a₁..x, momentumPotential ρ₀ u₀ ρ_b u_b s t := by linarith
        have hq_ind : (∫ s in Set.Ioc a₁ b₁,
            if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) =
            deriv φ x * (-∫ s in a₁..x, momentumPotential ρ₀ u₀ ρ_b u_b s t) := by
          have heq : (fun s ↦
              if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) =
              (Set.Iio x).indicator
                (fun s ↦ deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t)) := by
            ext s; simp [Set.indicator]
          rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
            show Set.Ioc a₁ b₁ ∩ Set.Iio x = Set.Ioo a₁ x from by
              ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio]
              exact ⟨fun ⟨⟨hs1, _⟩, hsx⟩ ↦ ⟨hs1, hsx⟩,
                fun ⟨hs1, hsx⟩ ↦ ⟨⟨hs1, hsx.le.trans hx.2⟩, hsx⟩⟩,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_neg, intervalIntegral.integral_of_le hx.1.le]
        rw [hq_ind, hH]; ring
    have hdφ_int : Integrable (fun x ↦ deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b a₁ t) μ :=
      (hdφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const _
    have hF_left : Integrable (fun x ↦ ∫ s, (fun x s ↦
        if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) x s ∂μ) μ :=
      hF_int.integral_prod_left
    have hterm1 : (∫ x in Set.Ioc a₁ b₁, deriv φ x * actionPotential ρ₀ u₀ ρ_b u_b a₁ t) = 0 := by
      rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hab₁.le,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦
          (hφ.differentiable one_ne_zero).differentiableAt)
          (hdφ_cont.intervalIntegrable a₁ b₁), hφb₁, hφa₁, sub_self, zero_mul]
    have hterm2 : (∫ x in Set.Ioc a₁ b₁, ∫ s in Set.Ioc a₁ b₁,
        if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) =
        ∫ s in Set.Ioc a₁ b₁, φ s * momentumPotential ρ₀ u₀ ρ_b u_b s t := by
      change (∫ x, ∫ s, (fun x s ↦
        if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) x s ∂μ ∂μ) = _
      rw [MeasureTheory.integral_integral_swap hF_int]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have heq : (fun x ↦ if s < x then deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t) else 0) =
          (Set.Ioi s).indicator
            (fun x ↦ deriv φ x * (-momentumPotential ρ₀ u₀ ρ_b u_b s t)) := by
        ext x; simp [Set.indicator]
      rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        show Set.Ioc a₁ b₁ ∩ Set.Ioi s = Set.Ioc s b₁ from by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
          exact ⟨fun ⟨⟨_, hx2⟩, hsx⟩ ↦ ⟨hsx, hx2⟩,
            fun ⟨hsx, hx2⟩ ↦ ⟨⟨hs.1.trans hsx, hx2⟩, hsx⟩⟩,
        MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦
          (hφ.differentiable one_ne_zero).differentiableAt)
          (hdφ_cont.intervalIntegrable s b₁), hφb₁, zero_sub]
      ring
    rw [hlhs_restrict, hrhs_restrict, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hexpand,
      MeasureTheory.integral_add hdφ_int hF_left, hterm1, zero_add, hterm2]

/-- Two-dimensional weak spatial derivative $H_x = -q$ on $(0, \infty)^2$ (``):
for every `C¹` test function `φ : ℝ × ℝ → ℝ` with compact support in `(0, ∞)²`,
`∫ p, ∂_x φ(p) * H(p.1, p.2) = ∫ p, φ(p) * q(p.1, p.2)`. -/
theorem integral_fderiv_space_actionPotential_eq_momentumPotential {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ p, fderiv ℝ φ p (1, 0) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
      ∫ p, φ p * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_subset_Ioi_prod hφ_supp hφ_pos
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hφ_out : ∀ p ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, φ p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hp ⟨⟨(hsupp hm).1.1.le, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1.le, (hsupp hm).2.2.le⟩⟩
  have hfd_out : ∀ p ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun hm ↦
      hp ⟨⟨(hsupp hm).1.1.le, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1.le, (hsupp hm).2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  let L : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  let R : ℝ × ℝ → ℝ := fun p ↦ φ p * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  have hL_int : Integrable L volume := by
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot; exact hp (by simp [hfd_out p hnot])
    have hm_H := measurable_actionPotential_prod_Ioi hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    obtain ⟨CH, hCH0, hCH⟩ := abs_actionPotential_le_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hb₁ hb₂
    refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const CH).mono'
      ((hcont_fd.measurable.mul hm_H).aestronglyMeasurable.congr
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
          · simp [L, ha₁.trans_le hp.1.1, ha₂.trans_le hp.2.1]
          · simp [L, hfd_out p hp]))
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hb := hCH p.1 ⟨ha₁.trans_le hp.1.1, hp.1.2⟩ p.2 ⟨ha₂.trans_le hp.2.1, hp.2.2⟩
      dsimp only [L]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fderiv ℝ φ p (1, 0))]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    · simp [L, hfd_out p hp]
  have hR_int : Integrable R volume := by
    obtain ⟨_, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
    let V := velocitySupBound u₀ u_b
    have hV0 : 0 ≤ V := zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
    let Cq := max (|momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ a₂ - massPotential ρ₀ u₀ ρ_b u_b 0 a₂))
      (|momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ b₂ - massPotential ρ₀ u₀ ρ_b u_b 0 b₂))
    have hclamp : Measurable (fun p : ℝ × ℝ ↦
        (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
          ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
        fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
    have hm_q := (measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp
    refine ((hφ.continuous.norm.integrable_of_hasCompactSupport hφ_supp.norm).mul_const Cq).mono'
      ((hφ.continuous.measurable.mul hm_q).aestronglyMeasurable.congr
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
          · simp [R, max_eq_right (ha₂.le.trans hp.2.1)]
          · simp [R, hφ_out p hp]))
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hx_pos : 0 < p.1 := ha₁.trans_le hp.1.1
      have hanti := antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos
      have hq_a₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := a₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd a₂ hp.1.2
        refine le_trans ?_ (le_max_left _ _)
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂), mul_le_mul_of_nonneg_left hm_le hV0]
      have hq_b₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := b₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd b₂ hp.1.2
        refine le_trans ?_ (le_max_right _ _)
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂), mul_le_mul_of_nonneg_left hm_le hV0]
      have hq_t : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cq := abs_le.mpr
        ⟨by linarith [hanti hp.2.2, (abs_le.mp hq_b₂).1],
          by linarith [hanti hp.2.1, (abs_le.mp hq_a₂).2]⟩
      dsimp only [R]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (φ p)]
      exact mul_le_mul_of_nonneg_left hq_t (norm_nonneg _)
    · simp [R, hφ_out p hp]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm L hL_int,
    MeasureTheory.integral_prod_symm R hR_int]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc a₂ b₂
  · have ht_pos : 0 < t := ha₂.trans_le ht.1
    let φ_t : ℝ → ℝ := fun x ↦ φ (x, t)
    have hφt_diff : ContDiff ℝ 1 φ_t := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hsub_supp : tsupport φ_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      have hm := hsupp (tsupport_comp_subset_preimage φ
        (continuous_id.prodMk continuous_const) hx)
      exact ⟨hm.1.1.le, hm.1.2.le⟩
    have hφt_supp : HasCompactSupport φ_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans hsub_supp)
    have hφt_pos : tsupport φ_t ⊆ Set.Ioi 0 := fun x hx ↦ ha₁.trans_le (hsub_supp hx).1
    have hid := integral_deriv_mul_actionPotential_eq_integral_mul_momentumPotential hρ₀_meas
      hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos
      hφt_diff hφt_supp hφt_pos
    have hL_eq : (∫ x, L (x, t)) = ∫ x, deriv φ_t x * actionPotential ρ₀ u₀ ρ_b u_b x t := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hd : HasDerivAt φ_t (fderiv ℝ φ (x, t) (1, 0)) x :=
        (((hφ.differentiable one_ne_zero).differentiableAt
          (x := (x, t))).hasFDerivAt.comp_hasDerivAt x
          (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).congr_deriv (by simp)
      dsimp only [L]; rw [hd.deriv]
    dsimp only
    rw [hL_eq, hid]
  · have hL0 : ∀ x, L (x, t) = 0 := fun x ↦ by
      have hn : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun h ↦ ht h.2
      simp [L, hfd_out (x, t) hn]
    have hR0 : ∀ x, R (x, t) = 0 := fun x ↦ by
      have hn : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun h ↦ ht h.2
      simp [R, hφ_out (x, t) hn]
    simp [hL0, hR0]

/-- Two-dimensional weak temporal derivative $H_t = 2E$ on $(0, \infty)^2$ (``):
for every `C¹` test function `φ : ℝ × ℝ → ℝ` with compact support in `(0, ∞)²`,
`∫ p, ∂_t φ(p) * H(p.1, p.2) = -∫ p, φ(p) * (2 * E(p.1, p.2))`. -/
theorem integral_fderiv_time_actionPotential_eq_two_energy {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ p, fderiv ℝ φ p (0, 1) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
      -∫ p, φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_subset_Ioi_prod hφ_supp hφ_pos
  let V := velocitySupBound u₀ u_b
  let R₀ := b₁ + V * b₂
  let T₀ := b₂
  have hφ_out : ∀ p ∉ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂, φ p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hp ⟨⟨(hsupp hm).1.1, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1, (hsupp hm).2.2.le⟩⟩
  have hfd_out : ∀ p ∉ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂, fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun hm ↦
      hp ⟨⟨(hsupp hm).1.1, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1, (hsupp hm).2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  have hlhs : (∫ p, fderiv ℝ φ p (0, 1) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
      ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        fderiv ℝ φ p (0, 1) * actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2 := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂
    · dsimp only
      rw [Set.indicator_of_mem hp, actionPotential_eq_actionFubini hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (ha₁.trans hp.1.1)
        hp.1.2 (ha₂.trans hp.2.1) hp.2.2 le_rfl le_rfl]
    · simp [Set.indicator_of_notMem hp, hfd_out p hp]
  have hrhs : (∫ p, φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2)) =
      ∫ p in Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂,
        φ p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂
    · rw [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp, hφ_out p hp]
  rw [hlhs, hrhs]
  exact integral_fderiv_time_actionFubini_eq_two_energy hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφ ha₁ hab₁ ha₂ hab₂ hsupp le_rfl le_rfl

end ActionWeakDerivatives

end Papers.arxiv_2104_10537

