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

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2104_10537.InitialTrace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight

/-!
# Spatial-Boundary Velocity, Density, and Mass-Flux Traces

This module verifies the spatial-boundary ($x \searrow 0$) trace properties of the generalized
velocity $u(x, t)$, mass potential $m(x, t)$, and Radon density measure
$\rho(\cdot, t) = \partial_x m(\cdot, t)$ for the one-dimensional pressureless gas dynamics
initial-boundary value problem (`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `eventually_bdryPotential_lt_initPotential_nhdsGT_zero`,
  `tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry`,
  `ae_tendsto_velocity_nhdsGT_zero`: boundary velocity trace $u(x, t) \to u_b(t)$ as
  $x \searrow 0$ at Lebesgue differentiation points of $\rho_b u_b$ and $\rho_b u_b^2$ (hence at
  almost every $t > 0$) in the active boundary regime $G(0, t) < F(0, t)$.
- `exists_unique_bdryMinimizer_nhdsGT_zero`, `tendsto_deriv_tauMin_nhdsGT_zero`,
  `exists_Ioo_hasDerivAt_massPotential_and_withDensity_densityMeasure`,
  `tendsto_deriv_massPotential_nhdsGT_zero`,
  `tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry`,
  `tendsto_deriv_massPotential_mul_velocity_nhdsGT_zero`,
  `exists_admissible_smooth_bdryTrace_witness`: under $C^1$ boundary velocity $u_b$ and locally
  Lipschitz boundary density $\rho_b$ when $G(0, t_0) < F(0, t_0)$, local uniqueness and
  differentiability of $\tau_*(x, t_0)$, Radon--Nikodym representation of `densityMeasure` on
  $(0, \varepsilon)$ with density $\rho(x, t_0) = \partial_x m(x, t_0)$, boundary traces
  $\rho(x, t_0) \to \rho_b(t_0)$ and $\rho(x, t_0) u(x, t_0) \to \rho_b(t_0) u_b(t_0)$ as
  $x \searrow 0$, and an active joint non-vacuity witness.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Theorem `` (boundary velocity trace, lines 1252, 1269--1313):
    `eventually_bdryPotential_lt_initPotential_nhdsGT_zero`,
    `tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry`,
    `ae_tendsto_velocity_nhdsGT_zero`.
  - Theorem `` (boundary density and flux trace, lines 1253, 1315--1331):
    `exists_unique_bdryMinimizer_nhdsGT_zero`, `tendsto_deriv_tauMin_nhdsGT_zero`,
    `exists_Ioo_hasDerivAt_massPotential_and_withDensity_densityMeasure`,
    `tendsto_deriv_massPotential_nhdsGT_zero`,
    `tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry`,
    `tendsto_deriv_massPotential_mul_velocity_nhdsGT_zero`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Boundary Velocity Trace as `x → 0⁺` -/

section BoundaryVelocityTrace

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

/-- When `t₀ ≥ 0` and `G(0, t₀) < F(0, t₀)`, the boundary potential stays strictly below the
initial potential (`G(x, t₀) < F(x, t₀)`) eventually as `x → 0⁺`. -/
theorem eventually_bdryPotential_lt_initPotential_nhdsGT_zero {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀) :
    ∀ᶠ x in 𝓝[>] 0, bdryPotential ρ_b u_b x t₀ < initPotential ρ₀ u₀ x t₀ := by
  have hcont_GF : ContinuousWithinAt
      (fun x ↦ initPotential ρ₀ u₀ x t₀ - bdryPotential ρ_b u_b x t₀) (Set.Ici 0) 0 :=
    ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_id.prodMk continuous_const)).continuousWithinAt.sub
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hz ↦ ⟨hz, ht₀⟩) 0 le_rfl)
  filter_upwards [nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
    (hcont_GF.eventually (lt_mem_nhds (sub_pos.mpr hlt)))] with x hx
  exact sub_pos.mp hx

/-- Deterministic boundary-velocity trace at any `t₀ > 0` in the active boundary region
`G(0, t₀) < F(0, t₀)` where the primitives of `ρ_b * u_b` and `ρ_b * u_b ^ 2` have derivatives
`ρ_b t₀ * u_b t₀` and `ρ_b t₀ * u_b t₀ ^ 2`:
`velocity ρ₀ u₀ ρ_b u_b x t₀ → u_b t₀` as `x → 0⁺`. -/
theorem tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hd₁ : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) (ρ_b t₀ * u_b t₀) t₀)
    (hd₂ : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2)
      (ρ_b t₀ * u_b t₀ ^ 2) t₀) :
    Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 (u_b t₀)) := by
  have hvar : ∀ τ : ℝ → ℝ, (∀ x ≥ 0, τ x ∈ bdryArgmin ρ_b u_b x t₀) →
      ∀ᶠ x in 𝓝[>] 0, 0 ≤ τ x ∧ ∀ w ≥ 0,
        x * (∫ η in t₀..τ x, ρ_b η * u_b η) + (∫ η in t₀..τ x, (η - t₀) * (ρ_b η * u_b η ^ 2)) ≤
          x * (∫ η in t₀..w, ρ_b η * u_b η) + (∫ η in t₀..w, (η - t₀) * (ρ_b η * u_b η ^ 2)) :=
    fun τ hτ ↦ by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hτx := hτ x hx.le
      refine ⟨hτx.1, fun w hw ↦ ?_⟩
      have hmin : bdryPotentialFun ρ_b u_b (τ x) x t₀ ≤ bdryPotentialFun ρ_b u_b w x t₀ :=
        hτx.2.trans_le (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le
          hw t₀)
      have hsplit : ∀ s ≥ 0, bdryPotentialFun ρ_b u_b s x t₀ - bdryPotentialFun ρ_b u_b t₀ x t₀ =
          x * (∫ η in t₀..s, ρ_b η * u_b η) +
            ∫ η in t₀..s, (η - t₀) * (ρ_b η * u_b η ^ 2) := fun s hs ↦ by
        rw [bdryPotentialFun_sub_eq_intervalIntegral hρb_meas hub_meas hρb_bdd hub_bdd ht₀.le hs
          x t₀]
        have h1 : IntervalIntegrable (fun η ↦ x * (ρ_b η * u_b η)) volume t₀ s :=
          (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht₀.le hs).const_mul x
        have h2 : IntervalIntegrable (fun η ↦ (η - t₀) * (ρ_b η * u_b η ^ 2)) volume t₀ s :=
          (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ht₀.le
            hs).continuousOn_mul ((by fun_prop : Continuous fun η : ℝ ↦ η - t₀).continuousOn)
        have heq : (fun η ↦ (x - u_b η * (t₀ - η)) * ρ_b η * u_b η) =
            fun η ↦ x * (ρ_b η * u_b η) + (η - t₀) * (ρ_b η * u_b η ^ 2) := by ext η; ring
        rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
      linarith [hsplit (τ x) hτx.1, hsplit w hw]
  have hρt₀ : 0 < ρ_b t₀ := hρb_pos t₀ ht₀.le
  have hut₀ : 0 < u_b t₀ := hub_pos t₀ ht₀.le
  have hτ_min_lim : Tendsto (fun x ↦ tauMin ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 t₀) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
      tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
  have hτ_max_lim : Tendsto (fun x ↦ tauMax ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 t₀) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
      tendsto_tauMax_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
  have hratio : -(ρ_b t₀ * u_b t₀) / (ρ_b t₀ * u_b t₀ ^ 2) = -(u_b t₀)⁻¹ := by
    field_simp [hρt₀.ne', hut₀.ne']
  have hmin_slope := tendsto_sub_div_of_quadratic_variational (g₁ := fun η ↦ ρ_b η * u_b η)
    (g₂ := fun η ↦ ρ_b η * u_b η ^ 2)
    (fun _ hu _ hv ↦ intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hu hv)
    (fun _ hu _ hv ↦ intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hu hv)
    ht₀ (mul_pos hρt₀ (pow_pos hut₀ 2)) hd₁ hd₂ hτ_min_lim
    (hvar (fun x ↦ tauMin ρ_b u_b x t₀) fun x hx ↦
      tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₀)
  have hmax_slope := tendsto_sub_div_of_quadratic_variational (g₁ := fun η ↦ ρ_b η * u_b η)
    (g₂ := fun η ↦ ρ_b η * u_b η ^ 2)
    (fun _ hu _ hv ↦ intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hu hv)
    (fun _ hu _ hv ↦ intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hu hv)
    ht₀ (mul_pos hρt₀ (pow_pos hut₀ 2)) hd₁ hd₂ hτ_max_lim
    (hvar (fun x ↦ tauMax ρ_b u_b x t₀) fun x hx ↦
      tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t₀)
  rw [hratio] at hmin_slope hmax_slope
  have hlow : Tendsto (fun x ↦ x / (t₀ - tauMin ρ_b u_b x t₀)) (𝓝[>] 0) (𝓝 (u_b t₀)) := by
    have h1 : Tendsto (fun x ↦ (t₀ - tauMin ρ_b u_b x t₀) / x) (𝓝[>] 0) (𝓝 ((u_b t₀)⁻¹)) := by
      simpa [← neg_div, neg_sub] using hmin_slope.neg
    simpa [inv_div] using h1.inv₀ (inv_ne_zero hut₀.ne')
  have hhigh : Tendsto (fun x ↦ x / (t₀ - tauMax ρ_b u_b x t₀)) (𝓝[>] 0) (𝓝 (u_b t₀)) := by
    have h1 : Tendsto (fun x ↦ (t₀ - tauMax ρ_b u_b x t₀) / x) (𝓝[>] 0) (𝓝 ((u_b t₀)⁻¹)) := by
      simpa [← neg_div, neg_sub] using hmax_slope.neg
    simpa [inv_div] using h1.inv₀ (inv_ne_zero hut₀.ne')
  have hev_lt := eventually_bdryPotential_lt_initPotential_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev_lt] with x hx hlt_x
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht₀
      hlt_x).1
  · filter_upwards [self_mem_nhdsWithin, hev_lt] with x hx hlt_x
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht₀
      hlt_x).2

/-- Almost-everywhere boundary-velocity trace on `(0, ∞)`: for Lebesgue-almost-every `t > 0`,
if `G(0, t) < F(0, t)`, then `velocity ρ₀ u₀ ρ_b u_b x t → u_b t` as `x → 0⁺`. -/
theorem ae_tendsto_velocity_nhdsGT_zero :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t →
        Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 (u_b t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_hasDerivAt_primitive_Ioi (fun _ hR ↦
      intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hR),
    ae_hasDerivAt_primitive_Ioi (fun _ hR ↦
      intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hR)] with t ht h1 h2
    hlt
  exact tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hlt h1 h2

end BoundaryVelocityTrace

/-! ### 2. Smooth/Lipschitz Boundary Density and Flux Trace as `x → 0⁺` -/

section SmoothBoundaryDensityTrace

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

/-- When `t₀ > 0`, `G(0, t₀) < F(0, t₀)`, `u_b` is `C¹` on `[0, ∞)`, and `ρ_b` is locally
Lipschitz on `[0, ∞)`, there exists `ε > 0` such that on `(0, ε)` the boundary regime is active,
the minimizer `tauMin x t₀ = tauMax x t₀ > 0` is unique and satisfies
`u_b (tauMin x t₀) * (t₀ - tauMin x t₀) = x`, and `z ↦ tauMin z t₀` is differentiable on `(0, ε)`.
-/
theorem exists_unique_bdryMinimizer_nhdsGT_zero {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    ∃ ε > 0, ∀ x ∈ Set.Ioo 0 ε,
      bdryPotential ρ_b u_b x t₀ < initPotential ρ₀ u₀ x t₀ ∧
      tauMin ρ_b u_b x t₀ = tauMax ρ_b u_b x t₀ ∧
      0 < tauMin ρ_b u_b x t₀ ∧
      u_b (tauMin ρ_b u_b x t₀) * (t₀ - tauMin ρ_b u_b x t₀) = x ∧
      deriv u_b (tauMin ρ_b u_b x t₀) * (t₀ - tauMin ρ_b u_b x t₀) -
        u_b (tauMin ρ_b u_b x t₀) < -u_b t₀ / 2 ∧
      HasDerivAt (fun z ↦ tauMin ρ_b u_b z t₀)
        ((deriv u_b (tauMin ρ_b u_b x t₀) * (t₀ - tauMin ρ_b u_b x t₀) -
          u_b (tauMin ρ_b u_b x t₀))⁻¹) x := by
  have hρb_cont : ContinuousOn ρ_b (Set.Ici 0) := hρb_lip.continuousOn
  have hub_cont : ContinuousOn u_b (Set.Ici 0) := hub_c1.continuousOn
  have hdu_cont : ContinuousOn (deriv u_b) (Set.Ioi 0) :=
    (hub_c1.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  let ψ : ℝ → ℝ := fun τ ↦ u_b τ * (t₀ - τ)
  let ψ' : ℝ → ℝ := fun τ ↦ deriv u_b τ * (t₀ - τ) - u_b τ
  have hψ_deriv : ∀ τ > 0, HasDerivAt ψ (ψ' τ) τ := fun τ hτ ↦
    (((hub_c1.contDiffAt (Ici_mem_nhds hτ)).differentiableAt one_ne_zero).hasDerivAt.mul
      ((hasDerivAt_const τ t₀).sub (hasDerivAt_id τ))).congr_deriv (by simp [ψ']; ring)
  have hψ'_cont : ContinuousAt ψ' t₀ :=
    ((hdu_cont.mul (continuousOn_const.sub continuousOn_id)).sub
      (hub_cont.mono Set.Ioi_subset_Ici_self)).continuousAt (Ioi_mem_nhds ht₀)
  have hut₀ : 0 < u_b t₀ := hub_pos t₀ ht₀.le
  rcases Metric.eventually_nhds_iff.mp
      (hψ'_cont.eventually (gt_mem_nhds (by dsimp only [ψ']; linarith : ψ' t₀ < -u_b t₀ / 2)))
    with ⟨δ₀, hδ₀_pos, hδ₀⟩
  set δ := min (δ₀ / 2) (t₀ / 2)
  have ht₀_sub_pos : 0 < t₀ - δ := by linarith [min_le_right (δ₀ / 2) (t₀ / 2)]
  have hψ'_neg : ∀ τ ∈ Set.Icc (t₀ - δ) t₀, ψ' τ < -u_b t₀ / 2 := fun τ hτ ↦
    hδ₀ (y := τ) (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
      linarith [hτ.1, min_le_left (δ₀ / 2) (t₀ / 2), hδ₀_pos])
  have hψ_anti : StrictAntiOn ψ (Set.Icc (t₀ - δ) t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun τ hτ ↦ ?_
    · exact (hub_cont.mono fun s (hs : s ∈ Set.Icc (t₀ - δ) t₀) ↦ ht₀_sub_pos.le.trans hs.1).mul
        (continuousOn_const.sub continuousOn_id)
    · have hτ_mem : τ ∈ Set.Icc (t₀ - δ) t₀ := interior_subset hτ
      rw [(hψ_deriv τ (ht₀_sub_pos.trans_le hτ_mem.1)).deriv]
      linarith [hψ'_neg τ hτ_mem, hut₀]
  have hτ_min_lim : Tendsto (fun x ↦ tauMin ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 t₀) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
      tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
  have hev_all : {x : ℝ | bdryPotential ρ_b u_b x t₀ < initPotential ρ₀ u₀ x t₀ ∧
      t₀ - δ < tauMin ρ_b u_b x t₀} ∈ 𝓝[>] (0 : ℝ) :=
    (eventually_bdryPotential_lt_initPotential_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le hlt).and
      (hτ_min_lim.eventually (lt_mem_nhds (by linarith [lt_min (half_pos hδ₀_pos) (half_pos ht₀)])))
  rcases Metric.mem_nhdsWithin_iff.mp hev_all with ⟨ε, hε_pos, hε⟩
  have hmem_ε : ∀ x ∈ Set.Ioo 0 ε,
      bdryPotential ρ_b u_b x t₀ < initPotential ρ₀ u₀ x t₀ ∧
      t₀ - δ < tauMin ρ_b u_b x t₀ := fun x hx ↦
    hε ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2, hx.1⟩
  have hcrit : ∀ x ∈ Set.Ioo 0 ε, ∀ τ ∈ bdryArgmin ρ_b u_b x t₀,
      τ ∈ Set.Ioo (t₀ - δ) t₀ ∧ ψ τ = x := fun x hx τ hτ ↦ by
    have hτ_lo : t₀ - δ < τ := (hmem_ε x hx).2.trans_le (tauMin_le_of_mem_bdryArgmin hτ)
    have hτ_hi : τ < t₀ :=
      (le_tauMax_of_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le
        hτ).trans_lt (tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1 ht₀)
    have hτ_pos : 0 < τ := ht₀_sub_pos.trans hτ_lo
    have hloc_min : IsLocalMin (fun s ↦ bdryPotentialFun ρ_b u_b s x t₀) τ := by
      filter_upwards [Ici_mem_nhds hτ_pos] with s hs
      exact hτ.2.trans_le (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx.1.le hs t₀)
    let k : ℝ → ℝ := fun η ↦ (x - ψ η) * ρ_b η * u_b η
    have hk_cont : ContinuousAt k τ :=
      (((continuousOn_const.sub (hub_cont.mul (continuousOn_const.sub continuousOn_id))).mul
        hρb_cont).mul hub_cont).continuousAt (Ici_mem_nhds hτ_pos)
    have hk0 : k τ = 0 := hloc_min.hasDerivAt_eq_zero
      (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_zero_bdryPotentialIntegrand hρb_meas hub_meas hρb_bdd hub_bdd x t₀
          hτ_pos.le)
        (by fun_prop : Measurable k).stronglyMeasurable.stronglyMeasurableAtFilter hk_cont)
    have hpos_prod : 0 < ρ_b τ * u_b τ := mul_pos (hρb_pos τ hτ_pos.le) (hub_pos τ hτ_pos.le)
    have hsub0 : x - ψ τ = 0 :=
      (mul_eq_zero.mp (by dsimp only [k] at hk0; linarith : (x - ψ τ) * (ρ_b τ * u_b τ) = 0)
        ).resolve_right hpos_prod.ne'
    exact ⟨⟨hτ_lo, hτ_hi⟩, by linarith⟩
  have heq_on : ∀ x ∈ Set.Ioo 0 ε,
      tauMin ρ_b u_b x t₀ = tauMax ρ_b u_b x t₀ ∧
      tauMin ρ_b u_b x t₀ ∈ Set.Ioo (t₀ - δ) t₀ ∧
      ψ (tauMin ρ_b u_b x t₀) = x := fun x hx ↦ by
    have h1 := hcrit x hx (tauMin ρ_b u_b x t₀)
      (tauMin_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le t₀)
    have h2 := hcrit x hx (tauMax ρ_b u_b x t₀)
      (tauMax_mem_bdryArgmin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le t₀)
    exact ⟨hψ_anti.injOn ⟨h1.1.1.le, h1.1.2.le⟩ ⟨h2.1.1.le, h2.1.2.le⟩ (h1.2.trans h2.2.symm),
      h1.1, h1.2⟩
  refine ⟨ε, hε_pos, fun x hx ↦ ?_⟩
  obtain ⟨hτ_eq, hτ_mem, hψ_eq⟩ := heq_on x hx
  have hτ_pos : 0 < tauMin ρ_b u_b x t₀ := ht₀_sub_pos.trans hτ_mem.1
  have hτ_cont : ContinuousAt (fun z ↦ tauMin ρ_b u_b z t₀) x := by
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, continuousWithinAt_tauMin_Ici hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx.1.le ht₀.le⟩
    rw [ContinuousWithinAt, show Set.Iic x = insert x (Set.Iio x) by ext; simp [le_iff_lt_or_eq],
      nhdsWithin_insert, tendsto_sup, hτ_eq]
    exact ⟨by rw [← hτ_eq]; exact tendsto_pure_nhds _ _,
      tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1 ht₀.le⟩
  have hψ'_lt : ψ' (tauMin ρ_b u_b x t₀) < -u_b t₀ / 2 := hψ'_neg _ ⟨hτ_mem.1.le, hτ_mem.2.le⟩
  have hinv_eq : ∀ᶠ z in 𝓝 x, ψ (tauMin ρ_b u_b z t₀) = z := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using (heq_on z hz).2.2
  exact ⟨(hmem_ε x hx).1, hτ_eq, hτ_pos, hψ_eq, hψ'_lt,
    HasDerivAt.of_local_left_inverse hτ_cont (hψ_deriv _ hτ_pos) (by linarith [hut₀]) hinv_eq⟩

/-- Under `C¹` boundary velocity `u_b` and locally Lipschitz boundary density `ρ_b` when
`t₀ > 0` and `G(0, t₀) < F(0, t₀)`, `deriv (tauMin · t₀) x → -1 / u_b t₀` as `x → 0⁺`. -/
theorem tendsto_deriv_tauMin_nhdsGT_zero {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    Tendsto (fun x ↦ deriv (fun z ↦ tauMin ρ_b u_b z t₀) x) (𝓝[>] 0) (𝓝 (-1 / u_b t₀)) := by
  rcases exists_unique_bdryMinimizer_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip with ⟨ε, hε, hloc⟩
  have hdu_cont : ContinuousAt (deriv u_b) t₀ :=
    ((hub_c1.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi
      le_rfl).continuousAt (Ioi_mem_nhds ht₀)
  have hu_cont : ContinuousAt u_b t₀ := hub_c1.continuousOn.continuousAt (Ici_mem_nhds ht₀)
  have hτ_lim : Tendsto (fun x ↦ tauMin ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 t₀) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
      tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
  have hψ'_lim : Tendsto (fun x ↦ deriv u_b (tauMin ρ_b u_b x t₀) * (t₀ - tauMin ρ_b u_b x t₀) -
      u_b (tauMin ρ_b u_b x t₀)) (𝓝[>] 0) (𝓝 (-u_b t₀)) := by
    simpa using ((hdu_cont.tendsto.comp hτ_lim).mul
      ((tendsto_const_nhds (x := t₀)).sub hτ_lim)).sub (hu_cont.tendsto.comp hτ_lim)
  have hinv_lim : Tendsto (fun x ↦ (deriv u_b (tauMin ρ_b u_b x t₀) * (t₀ - tauMin ρ_b u_b x t₀) -
      u_b (tauMin ρ_b u_b x t₀))⁻¹) (𝓝[>] 0) (𝓝 (-1 / u_b t₀)) := by
    simpa [neg_div, one_div] using hψ'_lim.inv₀ (neg_ne_zero.mpr (hub_pos t₀ ht₀.le).ne')
  refine hinv_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx using (hloc x hx).2.2.2.2.2.deriv.symm

/-- Under `C¹` boundary velocity `u_b` and locally Lipschitz boundary density `ρ_b` when
`t₀ > 0` and `G(0, t₀) < F(0, t₀)`, there exists `ε > 0` such that on `(0, ε)`,
`z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀` is differentiable with strictly positive derivative and
`densityMeasure t₀` restricted to `(0, ε)` has Radon--Nikodym density `deriv (massPotential · t₀)`.
-/
theorem exists_Ioo_hasDerivAt_massPotential_and_withDensity_densityMeasure {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    ∃ ε > 0,
      (∀ x ∈ Set.Ioo 0 ε,
        HasDerivAt (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀)
          (-ρ_b (tauMin ρ_b u_b x t₀) * u_b (tauMin ρ_b u_b x t₀) *
            deriv (fun z ↦ tauMin ρ_b u_b z t₀) x) x ∧
        0 < deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x) ∧
      (densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀).restrict (Set.Ioo 0 ε) =
        (volume.restrict (Set.Ioo 0 ε)).withDensity
          (fun x ↦ ENNReal.ofReal (deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x)) := by
  rcases exists_unique_bdryMinimizer_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip with ⟨ε₀, hε₀, hloc⟩
  let m : ℝ → ℝ := fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀
  have hm_deriv_ε₀ : ∀ x ∈ Set.Ioo 0 ε₀,
      HasDerivAt m (-ρ_b (tauMin ρ_b u_b x t₀) * u_b (tauMin ρ_b u_b x t₀) *
        deriv (fun z ↦ tauMin ρ_b u_b z t₀) x) x ∧
      0 < deriv m x := fun x hx ↦ by
    obtain ⟨_, _, hτ_pos, _, hψ'_lt, hτ_deriv⟩ := hloc x hx
    set τ := tauMin ρ_b u_b x t₀
    have hc : ContinuousAt (fun η ↦ ρ_b η * u_b η) τ :=
      (hρb_lip.continuousOn.mul hub_c1.continuousOn).continuousAt (Ici_mem_nhds hτ_pos)
    have hprim_d : HasDerivAt (fun s ↦ -∫ η in (0 : ℝ)..s, ρ_b η * u_b η)
        (-(ρ_b τ * u_b τ)) τ :=
      (intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ_pos.le)
        (by fun_prop :
          Measurable fun η ↦ ρ_b η * u_b η).stronglyMeasurable.stronglyMeasurableAtFilter
        hc).neg
    have hcomp : HasDerivAt
        ((fun s ↦ -∫ η in (0 : ℝ)..s, ρ_b η * u_b η) ∘ fun z ↦ tauMin ρ_b u_b z t₀)
        (-ρ_b τ * u_b τ * deriv (fun z ↦ tauMin ρ_b u_b z t₀) x) x :=
      (HasDerivAt.comp (h₂ := fun s ↦ -∫ η in (0 : ℝ)..s, ρ_b η * u_b η) x hprim_d
        hτ_deriv).congr_deriv (by rw [← hτ_deriv.deriv]; ring)
    have heq_m : m =ᶠ[𝓝 x]
        ((fun s ↦ -∫ η in (0 : ℝ)..s, ρ_b η * u_b η) ∘ fun z ↦ tauMin ρ_b u_b z t₀) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
      exact massPotential_of_bdry_lt hz.1.le (hloc z hz).1
    have hmd := hcomp.congr_of_eventuallyEq heq_m
    have hτ'_neg : deriv (fun z ↦ tauMin ρ_b u_b z t₀) x < 0 := by
      rw [hτ_deriv.deriv]
      exact inv_lt_zero.mpr (hψ'_lt.trans (by linarith [hub_pos t₀ ht₀.le]))
    have hpos : 0 < deriv m x := by
      rw [hmd.deriv]
      have h1 : 0 < ρ_b τ * u_b τ := mul_pos (hρb_pos τ hτ_pos.le) (hub_pos τ hτ_pos.le)
      nlinarith
    exact ⟨hmd, hpos⟩
  set ε := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  refine ⟨ε, hε_pos, fun x hx ↦ hm_deriv_ε₀ x ⟨hx.1, hx.2.trans hε_lt⟩, ?_⟩
  let μ := densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀
  let f_st := massStieltjes hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀
  let μ₁ := μ.restrict (Set.Ioo 0 ε)
  let μ₂ := (volume.restrict (Set.Ioo 0 ε)).withDensity (fun x ↦ ENNReal.ofReal (deriv m x))
  have hloc_fin : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    refine ⟨lt_of_le_of_lt ?_ ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).measure_lt_top (μ := μ))⟩
    rw [Measure.restrict_apply_univ]; exact measure_mono Set.Ioo_subset_Icc_self
  obtain ⟨K, hK, hρ_bound⟩ := exists_pos_rhob_le hρb_bdd ht₀.le
  obtain ⟨M_b, hMb, hu_bound⟩ := exists_pos_ub_le hub_bdd
  set Cρ := K * M_b * (2 / u_b t₀)
  have hderiv_bound : ∀ x ∈ Set.Ioo 0 ε₀, deriv m x ≤ Cρ := fun x hx ↦ by
    obtain ⟨_, _, hτ_pos, _, hψ'_lt, hτ_deriv⟩ := hloc x hx
    rw [(hm_deriv_ε₀ x hx).1.deriv, hτ_deriv.deriv]
    set τ := tauMin ρ_b u_b x t₀
    have hτ_le : τ ≤ t₀ :=
      (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le t₀).trans
        (tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1 ht₀).le
    set D := -(deriv u_b τ * (t₀ - τ) - u_b τ)
    have hD_gt : u_b t₀ / 2 < D := by dsimp only [D]; linarith
    have hD_pos : 0 < D := (half_pos (hub_pos t₀ ht₀.le)).trans hD_gt
    have hinv_le : D⁻¹ ≤ 2 / u_b t₀ := by
      rw [show 2 / u_b t₀ = (u_b t₀ / 2)⁻¹ by field_simp]
      exact (inv_le_inv₀ hD_pos (half_pos (hub_pos t₀ ht₀.le))).mpr hD_gt.le
    rw [show deriv u_b τ * (t₀ - τ) - u_b τ = -D by ring,
      show -ρ_b τ * u_b τ * (-D)⁻¹ = (ρ_b τ * u_b τ) * D⁻¹ by ring]
    exact mul_le_mul (mul_le_mul (hρ_bound τ ⟨hτ_pos.le, hτ_le⟩) (hu_bound τ hτ_pos.le)
      (hub_pos τ hτ_pos.le).le hK.le) hinv_le (inv_nonneg.mpr hD_pos.le) (mul_nonneg hK.le hMb.le)
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      (∫⁻ x in Set.Ioo 0 ε, ENNReal.ofReal (deriv m x)) ≤
          ∫⁻ _ in Set.Ioo 0 ε, ENNReal.ofReal Cρ :=
        setLIntegral_mono measurable_const fun x hx ↦
          ENNReal.ofReal_le_ofReal (hderiv_bound x ⟨hx.1, hx.2.trans hε_lt⟩)
      _ = ENNReal.ofReal Cρ * volume (Set.Ioo 0 ε) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hm_cont_Icc : ContinuousOn m (Set.Icc 0 ε) := by
    intro z hz
    rcases hz.1.eq_or_lt with rfl | hz_pos
    · have hrc := tendsto_massPotential_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le hlt
      have hge : ContinuousWithinAt m (Set.Ici 0) 0 := by
        rw [ContinuousWithinAt,
          show Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) by ext; simp [le_iff_eq_or_lt],
          nhdsWithin_insert, tendsto_sup]
        exact ⟨tendsto_pure_nhds _ _, hrc⟩
      exact hge.mono Set.Icc_subset_Ici_self
    · exact ((hm_deriv_ε₀ z ⟨hz_pos, hz.2.trans_lt hε_lt⟩).1.continuousAt).continuousWithinAt
  have hf_st_eq : ∀ z ∈ Set.Icc 0 ε, f_st z = m z := fun z hz ↦ by
    rcases hz.1.eq_or_lt with rfl | hz_pos
    · dsimp only [m]
      rw [massStieltjes_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le hlt,
        massPotential_of_bdry_lt le_rfl hlt]
    · exact rightLim_eq_of_tendsto
        (((hm_deriv_ε₀ z ⟨hz_pos, hz.2.trans_lt hε_lt⟩).1.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds)
  have hμ_sing : ∀ z ∈ Set.Ioc 0 ε, μ {z} = 0 := fun z hz ↦ by
    have hcz := (hm_deriv_ε₀ z ⟨hz.1, hz.2.trans_lt hε_lt⟩).1.continuousAt
    rw [densityMeasure_singleton hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀ z,
      rightLim_eq_of_tendsto (hcz.tendsto.mono_left nhdsWithin_le_nhds),
      leftLim_eq_of_tendsto (hcz.tendsto.mono_left nhdsWithin_le_nhds),
      sub_self, ENNReal.ofReal_zero]
  have hIoc_eq : ∀ a b : ℝ, a < b → μ₁ (Set.Ioc a b) = μ₂ (Set.Ioc a b) := fun a b _ ↦ by
    rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    set c := max a 0
    set d := min b ε
    rcases le_or_gt d c with hdc | hcd
    · have hemp : Set.Ioc a b ∩ Set.Ioo 0 ε = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨haz, hzb⟩, hz0, hzε⟩
        linarith [max_lt haz hz0, le_min hzb hzε.le]
      simp [hemp]
    · have hc0 : 0 ≤ c := le_max_right a 0
      have hdε : d ≤ ε := min_le_right b ε
      have hd_mem : d ∈ Set.Ioc 0 ε := ⟨hc0.trans_lt hcd, hdε⟩
      have hsub1 : Set.Ioo c d ⊆ Set.Ioc a b ∩ Set.Ioo 0 ε := fun z hz ↦
        ⟨⟨(le_max_left a 0).trans_lt hz.1, hz.2.le.trans (min_le_left b ε)⟩,
          hc0.trans_lt hz.1, hz.2.trans_le hdε⟩
      have hsub2 : Set.Ioc a b ∩ Set.Ioo 0 ε ⊆ Set.Ioc c d := fun z ⟨⟨h1, h2⟩, h3, h4⟩ ↦
        ⟨max_lt h1 h3, le_min h2 h4.le⟩
      have hIoc_u : Set.Ioc c d = Set.Ioo c d ∪ {d} := by
        ext z; simp [le_iff_lt_or_eq, hcd]
      have hμ_eq : μ (Set.Ioc a b ∩ Set.Ioo 0 ε) = ENNReal.ofReal (m d - m c) := by
        have hle1 := measure_mono (μ := μ) hsub1
        have hle2 := measure_mono (μ := μ) hsub2
        have hIoo_Ioc : μ (Set.Ioo c d) = μ (Set.Ioc c d) := by
          refine le_antisymm (measure_mono Set.Ioo_subset_Ioc_self) ?_
          calc
            μ (Set.Ioc c d) ≤ μ (Set.Ioo c d) + μ {d} := by rw [hIoc_u]; exact measure_union_le _ _
            _ = μ (Set.Ioo c d) := by rw [hμ_sing d hd_mem, add_zero]
        rw [le_antisymm hle2 (hIoo_Ioc ▸ hle1),
          densityMeasure_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t₀ c d,
          hf_st_eq d ⟨hc0.trans hcd.le, hdε⟩, hf_st_eq c ⟨hc0, hcd.le.trans hdε⟩]
      have hvol_eq : volume.restrict (Set.Ioc a b ∩ Set.Ioo 0 ε) =
          volume.restrict (Set.Ioo c d) := by
        refine Measure.restrict_congr_set ?_
        have hnull : volume ((Set.Ioc c d) \ (Set.Ioo c d)) = 0 := by
          have hdiff : Set.Ioc c d \ Set.Ioo c d ⊆ {d} := fun z ⟨hz1, hz2⟩ ↦
            Set.mem_singleton_iff.mpr (le_antisymm hz1.2 (not_lt.mp fun hlt ↦ hz2 ⟨hz1.1, hlt⟩))
          exact measure_mono_null hdiff (by simp)
        refine Filter.eventuallyEqSet_iff.mpr ?_
        filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
        exact ⟨fun h ↦ Classical.byContradiction fun hn ↦ hz ⟨hsub2 h, hn⟩, fun h ↦ hsub1 h⟩
      have hd_lt : d < ε₀ := lt_of_le_of_lt hdε hε_lt
      have hint_cd : IntegrableOn (deriv m) (Set.Ioo c d) volume := by
        refine (integrableOn_const (C := Cρ) (hs := measure_Ioo_lt_top.ne)).mono'
          (measurable_deriv m).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx_ε₀ : x ∈ Set.Ioo 0 ε₀ := ⟨hc0.trans_lt hx.1, hx.2.trans hd_lt⟩
        rw [Real.norm_eq_abs, abs_of_pos (hm_deriv_ε₀ x hx_ε₀).2]
        exact hderiv_bound x hx_ε₀
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le
        (hm_cont_Icc.mono (Set.Icc_subset_Icc hc0 hdε))
        (fun x hx ↦
          ((hm_deriv_ε₀ x ⟨hc0.trans_lt hx.1, hx.2.trans hd_lt⟩).1).differentiableAt.hasDerivAt)
        (by rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le])
      rw [intervalIntegral.integral_of_le hcd.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo c d)] deriv m := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hm_deriv_ε₀ x ⟨hc0.trans_lt hx.1, hx.2.trans hd_lt⟩).2.le
      rw [hμ_eq, hvol_eq, ← hftc, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_cd hnn]
  refine Measure.ext_of_Ioc_finite μ₁ μ₂ ?_ hIoc_eq
  have h1 : μ₁ Set.univ = μ₁ (Set.Ioc 0 ε) := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioc_self]
  have h2 : μ₂ Set.univ = μ₂ (Set.Ioc 0 ε) := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioc_self]
  rw [h1, h2]
  exact hIoc_eq 0 ε hε_pos

/-- Smooth/Lipschitz boundary density trace: when `t₀ > 0`, `G(0, t₀) < F(0, t₀)`, `u_b` is `C¹`
on `[0, ∞)`, and `ρ_b` is locally Lipschitz on `[0, ∞)`, the spatial density
`ρ(x, t₀) = deriv (massPotential · t₀) x` converges to `ρ_b t₀` as `x → 0⁺`. -/
theorem tendsto_deriv_massPotential_nhdsGT_zero {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    Tendsto (fun x ↦ deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x) (𝓝[>] 0)
      (𝓝 (ρ_b t₀)) := by
  rcases exists_Ioo_hasDerivAt_massPotential_and_withDensity_densityMeasure hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1
    hρb_lip with ⟨ε, hε, hm_deriv, _⟩
  have hτ_lim : Tendsto (fun x ↦ tauMin ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 t₀) := by
    simpa [tauMin_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀.le] using
      tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht₀.le
  have hρ_lim : Tendsto (fun x ↦ ρ_b (tauMin ρ_b u_b x t₀)) (𝓝[>] 0) (𝓝 (ρ_b t₀)) :=
    (hρb_lip.continuousOn.continuousAt (Ici_mem_nhds ht₀)).tendsto.comp hτ_lim
  have hu_lim : Tendsto (fun x ↦ u_b (tauMin ρ_b u_b x t₀)) (𝓝[>] 0) (𝓝 (u_b t₀)) :=
    (hub_c1.continuousOn.continuousAt (Ici_mem_nhds ht₀)).tendsto.comp hτ_lim
  have hτ'_lim := tendsto_deriv_tauMin_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip
  have hut₀ : u_b t₀ ≠ 0 := (hub_pos t₀ ht₀.le).ne'
  have hprod_lim : Tendsto (fun x ↦ -ρ_b (tauMin ρ_b u_b x t₀) * u_b (tauMin ρ_b u_b x t₀) *
      deriv (fun z ↦ tauMin ρ_b u_b z t₀) x) (𝓝[>] 0) (𝓝 (ρ_b t₀)) := by
    have h := (hρ_lim.neg.mul hu_lim).mul hτ'_lim
    rwa [show -ρ_b t₀ * u_b t₀ * (-1 / u_b t₀) = ρ_b t₀ by field_simp [hut₀]] at h
  refine hprod_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx using (hm_deriv x hx).1.deriv.symm

/-- Deterministic boundary velocity trace under `C¹` boundary velocity `u_b` and locally Lipschitz
boundary density `ρ_b` when `t₀ > 0` and `G(0, t₀) < F(0, t₀)`:
`velocity ρ₀ u₀ ρ_b u_b x t₀ → u_b t₀` as `x → 0⁺`. -/
theorem tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 (u_b t₀)) := by
  have hc₁ : ContinuousAt (fun η ↦ ρ_b η * u_b η) t₀ :=
    (hρb_lip.continuousOn.mul hub_c1.continuousOn).continuousAt (Ici_mem_nhds ht₀)
  have hc₂ : ContinuousAt (fun η ↦ ρ_b η * u_b η ^ 2) t₀ :=
    (hρb_lip.continuousOn.mul (hub_c1.continuousOn.pow 2)).continuousAt (Ici_mem_nhds ht₀)
  exact tendsto_velocity_nhdsGT_zero_of_hasDerivAt_bdry hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt
    (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd ht₀.le)
      (by fun_prop :
        Measurable fun η ↦ ρ_b η * u_b η).stronglyMeasurable.stronglyMeasurableAtFilter
      hc₁)
    (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ht₀.le)
      (by fun_prop :
        Measurable fun η ↦ ρ_b η * u_b η ^ 2).stronglyMeasurable.stronglyMeasurableAtFilter hc₂)

/-- Smooth/Lipschitz boundary mass-flux trace: when `t₀ > 0`, `G(0, t₀) < F(0, t₀)`, `u_b` is `C¹`
on `[0, ∞)`, and `ρ_b` is locally Lipschitz on `[0, ∞)`, the interior mass flux
`deriv (massPotential · t₀) x * velocity x t₀` converges to `ρ_b t₀ * u_b t₀` as `x → 0⁺`. -/
theorem tendsto_deriv_massPotential_mul_velocity_nhdsGT_zero {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hlt : bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀)
    (hub_c1 : ContDiffOn ℝ 1 u_b (Set.Ici 0))
    (hρb_lip : LocallyLipschitzOn (Set.Ici 0) ρ_b) :
    Tendsto (fun x ↦ deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x *
      velocity ρ₀ u₀ ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 (ρ_b t₀ * u_b t₀)) :=
  (tendsto_deriv_massPotential_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip).mul
    (tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip)

end SmoothBoundaryDensityTrace

/-! ### 3. Active Non-Vacuity Witness -/

section Witness

/-- Active non-vacuity witness jointly satisfying all standing initial-boundary hypotheses together
with `t₀ > 0`, `bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀`, `ContDiffOn ℝ 1 u_b
(Set.Ici 0)`, and `LocallyLipschitzOn (Set.Ici 0) ρ_b` on non-equal velocities `u₀ ≠ u_b`. -/
theorem exists_admissible_smooth_bdryTrace_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t₀ : ℝ),
      0 < t₀ ∧ u₀ 0 ≠ u_b 0 ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀ ∧
      ContDiffOn ℝ 1 u_b (Set.Ici 0) ∧
      LocallyLipschitzOn (Set.Ici 0) ρ_b := by
  let c1 : ℝ → ℝ := fun _ ↦ 1
  let c2 : ℝ → ℝ := fun _ ↦ 2
  have hb1_Icc : ∀ R ≥ 0, Bornology.IsBounded (c1 '' Set.Icc 0 R) := fun _ _ ↦
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c1]⟩
  have hb1_Ici : Bornology.IsBounded (c1 '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c1]⟩
  have hb2_Icc : ∀ R ≥ 0, Bornology.IsBounded (c2 '' Set.Icc 0 R) := fun _ _ ↦
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c2]⟩
  have hb2_Ici : Bornology.IsBounded (c2 '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c2]⟩
  have hF0 : initPotential c1 c1 0 1 = 0 := by
    refine le_antisymm (initPotential_nonpos measurable_const measurable_const
      (fun _ _ ↦ zero_lt_one) hb1_Icc hb1_Ici 0 1)
      (le_csInf ⟨initPotentialFun c1 c1 0 0 1, 0, le_rfl, rfl⟩ ?_)
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [initPotentialFun_apply]
    exact intervalIntegral.integral_nonneg hy fun η hη ↦ by dsimp only [c1]; linarith [hη.1]
  have hG_neg := bdryPotential_zero_space_neg (ρ_b := c2) (u_b := c2)
    measurable_const measurable_const
    (fun _ _ ↦ by norm_num [c2]) (fun _ _ ↦ by norm_num [c2])
    hb2_Icc hb2_Ici zero_lt_one
  exact ⟨c1, c1, c2, c2, 1, zero_lt_one, by norm_num [c1, c2], measurable_const, measurable_const,
    fun _ _ ↦ zero_lt_one, hb1_Icc, hb1_Ici, measurable_const, measurable_const,
    (fun _ _ ↦ by norm_num [c2]), (fun _ _ ↦ by norm_num [c2]), hb2_Icc, hb2_Ici, by linarith,
    contDiffOn_const, (LipschitzWith.const 2).locallyLipschitz.locallyLipschitzOn⟩

end Witness

end Papers.arxiv_2104_10537
