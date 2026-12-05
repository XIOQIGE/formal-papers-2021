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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_10537.EqualPotentialSet
public import Papers.arxiv_2104_10537.SolutionDefs

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Separable
import Papers.arxiv_2104_10537.BoundaryTrace

/-!
# Oleinik Entropy Condition up to the Boundary

This module formalizes the interior and boundary Oleinik entropy properties of the generalized
velocity $u(x, t)$ for the one-dimensional pressureless gas dynamics initial-boundary value problem
(`arXiv:2104.10537v1`, Section 5) under standard Lean axioms.

## Main declarations

- `velocityLeftLim`, `velocityRightLim`, `tendsto_velocity_nhdsLT`, `tendsto_velocity_nhdsGT`,
  `continuousAt_velocity_space_iff`, `not_continuousAt_velocity_space_iff`: exact left and right
  spatial limits $u(x^-, t)$ and $u(x^+, t)$ at every interior point $(x, t) \in (0, \infty)^2$ and
  exact characterization of spatial continuity and discontinuity points.
- `velocityRightLim_lt_velocityLeftLim_of_not_continuousAt`,
  `velocityRightLim_lt_velocity_of_not_continuousAt`,
  `velocity_lt_velocityLeftLim_of_eq_iff`, `velocity_lt_velocityLeftLim_of_ne`,
  `velocity_lt_velocityLeftLim_of_interior_equalPotentialSet_nonempty`,
  `interior_entropy_condition_of_bdryPotentialFun_lt`,
  `interior_entropy_condition_of_bdryPotential_zero_lt`,
  `interior_entropy_condition_of_u0_nonneg`: unconditional jump and right-limit entropy inequalities
  $u(x^-, t) > u(x^+, t)$ and $u(x, t) > u(x^+, t)$ at every interior discontinuity, together with
  the exact necessary and sufficient criterion for $u(x^-, t) > u(x, t)$ at isolated
  equal-potential points and unconditional corollaries.
- `erratum_entropy_isolated_eq_counterexample`: concrete admissible piecewise-constant rational
  counterexample showing that at an isolated equal-potential point $F(x_0, t_0) = G(x_0, t_0)$ in
  $(0, \infty)^2$, the left-limit inequality $u(x_0^-, t_0) > u(x_0, t_0)$ can reverse to
  $u(x_0^-, t_0) < u(x_0, t_0)$ when $F(y^*(x_0, t_0), 0, \tau^*(x_0, t_0)) <
  G(\tau^*(x_0, t_0), 0, \tau^*(x_0, t_0))$.
- `hasDerivAt_bdryPotential_zero_space`, `hasDerivAt_initPotential_zero_space_of_differentiableAt`,
  `ae_differentiableAt_initPotential_zero_space`, `ae_boundary_entropy_condition`,
  `oleinik_entropy_up_to_boundary`, `exists_admissible_entropy_shock_witness`: unconditional
  almost-everywhere boundary entropy condition at $x = 0$, combined interior-and-boundary entropy
  theorem, and genuine admissible non-vacuity witness.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Section 5 Entropy theorem, interior limits and shock/rarefaction/contact analysis
    (lines 1426--1473): `velocityLeftLim`, `velocityRightLim`, `tendsto_velocity_nhdsLT`,
    `tendsto_velocity_nhdsGT`, `continuousAt_velocity_space_iff`,
    `velocityRightLim_lt_velocityLeftLim_of_not_continuousAt`,
    `velocityRightLim_lt_velocity_of_not_continuousAt`, `velocity_lt_velocityLeftLim_of_eq_iff`,
    `interior_entropy_condition_of_bdryPotentialFun_lt`.
  - Section 5 Entropy theorem, boundary trace dichotomy at $x = 0$ (lines 1431--1435, 1474--1476):
    `ae_boundary_entropy_condition`, `oleinik_entropy_up_to_boundary`.

## Formalization Notes

- In the proof of the Section 5 entropy theorem (`IBV_PGD_ArXiv18_04_21.tex`, lines 1458--1468),
  at an isolated equal-potential point $F(x, t) = G(x, t)$ with $x > 0, t > 0$, the inequality
  $F(y^*(x, t), x, t) - G(\tau^*(x, t), x, t) <
  F(y^*(x, t), 0, \tau^*(x, t)) - G(\tau^*(x, t), 0, \tau^*(x, t))$ is asserted unconditionally
  from vanishing of the left-hand side. While $u(x^-, t) > u(x^+, t)$ and $u(x, t) > u(x^+, t)$
  hold unconditionally at every interior discontinuity, `erratum_entropy_isolated_eq_counterexample`
  exhibits admissible piecewise-constant rational data where at $(x_0, t_0) = (1, 3)$,
  $F(1, 3) = G(1, 3)$ holds at an isolated point and $u(1^-, 3) = 1 / 2 < 4 / 7 = u(1, 3)$.
  `velocity_lt_velocityLeftLim_of_eq_iff` and `interior_entropy_condition_of_bdryPotentialFun_lt`
  establish the exact sharp condition
  $G(\tau^*(x, t), 0, \tau^*(x, t)) < F(y^*(x, t), 0, \tau^*(x, t))$.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Exact Interior One-Sided Spatial Limits and Continuity Characterization -/

/-- Exact left-hand spatial velocity limit $u(x^-, t)$ for $(x, t) \in (0, \infty)^2$:
$(x - y_*(x, t)) / t$ in the strict initial regime $F(x, t) < G(x, t)$, and
$x / (t - \tau^*(x, t))$ throughout $G(x, t) \le F(x, t)$. -/
noncomputable def velocityLeftLim (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
    (x - yMin ρ₀ u₀ x t) / t
  else
    x / (t - tauMax ρ_b u_b x t)

/-- Unfolding equation for `velocityLeftLim`. -/
theorem velocityLeftLim_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    velocityLeftLim ρ₀ u₀ ρ_b u_b x t =
      if initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t then
        (x - yMin ρ₀ u₀ x t) / t
      else
        x / (t - tauMax ρ_b u_b x t) := by rfl

/-- Evaluation of `velocityLeftLim` when `initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t`. -/
theorem velocityLeftLim_of_init_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    velocityLeftLim ρ₀ u₀ ρ_b u_b x t = (x - yMin ρ₀ u₀ x t) / t := by
  rw [velocityLeftLim_def, ite_eq_left hlt]

/-- Evaluation of `velocityLeftLim` when `bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t`. -/
theorem velocityLeftLim_of_bdry_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    velocityLeftLim ρ₀ u₀ ρ_b u_b x t = x / (t - tauMax ρ_b u_b x t) := by
  rw [velocityLeftLim_def, ite_eq_right (not_lt_of_ge hle)]

/-- Exact right-hand spatial velocity limit $u(x^+, t)$ for $(x, t) \in (0, \infty)^2$:
$x / (t - \tau_*(x, t))$ in the strict boundary regime $G(x, t) < F(x, t)$, and
$(x - y^*(x, t)) / t$ throughout $F(x, t) \le G(x, t)$. -/
noncomputable def velocityRightLim (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
    x / (t - tauMin ρ_b u_b x t)
  else
    (x - yMax ρ₀ u₀ x t) / t

/-- Unfolding equation for `velocityRightLim`. -/
theorem velocityRightLim_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t =
      if bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t then
        x / (t - tauMin ρ_b u_b x t)
      else
        (x - yMax ρ₀ u₀ x t) / t := by rfl

/-- Evaluation of `velocityRightLim` when `bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t`. -/
theorem velocityRightLim_of_bdry_lt {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t = x / (t - tauMin ρ_b u_b x t) := by
  rw [velocityRightLim_def, ite_eq_left hlt]

/-- Evaluation of `velocityRightLim` when `initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t`. -/
theorem velocityRightLim_of_init_le {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t : ℝ}
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t = (x - yMax ρ₀ u₀ x t) / t := by
  rw [velocityRightLim_def, ite_eq_right (not_lt_of_ge hle)]

section InteriorLimitsAndContinuity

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

private lemma continuousAt_bdry_sub_init {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ContinuousAt (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x := by
  have hcont_within : ContinuousWithinAt
      (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) (Set.Ici 0) x :=
    ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz ↦ ⟨hz, ht⟩) x hx.le).sub
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousWithinAt
  exact hcont_within.continuousAt (Ici_mem_nhds hx)

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
private lemma tendsto_velocity_nhdsLT_bdry_aux {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hev : ∀ᶠ z in 𝓝[<] x, 0 < z ∧ bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (x / (t - tauMax ρ_b u_b x t))) := by
  have hsub_pos := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[<] x) (𝓝 x) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hτ_min := tendsto_tauMin_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  have hτ_max := tendsto_tauMax_nhdsLT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  have hlow : Tendsto (fun z ↦ z / (t - tauMin ρ_b u_b z t)) (𝓝[<] x)
      (𝓝 (x / (t - tauMax ρ_b u_b x t))) :=
    hid.div (tendsto_const_nhds.sub hτ_min) hsub_pos.ne'
  have hhigh : Tendsto (fun z ↦ z / (t - tauMax ρ_b u_b z t)) (𝓝[<] x)
      (𝓝 (x / (t - tauMax ρ_b u_b x t))) :=
    hid.div (tendsto_const_nhds.sub hτ_max) hsub_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hev] with z hz
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hz.1 ht hz.2).1
  · filter_upwards [hev] with z hz
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hz.1 ht hz.2).2

/-- Left spatial limit of `velocity` when `x > 0`, `t > 0`, and `F(x, t) < G(x, t)`. -/
theorem tendsto_velocity_nhdsLT_of_init_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 ((x - yMin ρ₀ u₀ x t) / t)) := by
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[<] x) (𝓝 x) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hy_min := tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_max := tendsto_yMax_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hlow : Tendsto (fun z ↦ (z - yMax ρ₀ u₀ z t) / t) (𝓝[<] x)
      (𝓝 ((x - yMin ρ₀ u₀ x t) / t)) := (hid.sub hy_max).div_const t
  have hhigh : Tendsto (fun z ↦ (z - yMin ρ₀ u₀ z t) / t) (𝓝[<] x)
      (𝓝 ((x - yMin ρ₀ u₀ x t) / t)) := (hid.sub hy_min).div_const t
  have hcont := continuousAt_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  have hev : ∀ᶠ z in 𝓝[<] x, 0 < z ∧ initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t := by
    filter_upwards [Ioo_mem_nhdsLT hx,
      nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (sub_pos.mpr hlt)))] with z hz hdiff
    exact ⟨hz.1, sub_pos.mp hdiff⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hev] with z hz
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hz.1.ne' ht hz.2).1
  · filter_upwards [hev] with z hz
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hz.1.ne' ht hz.2).2

/-- Left spatial limit of `velocity` when `x > 0`, `t > 0`, and `G(x, t) ≤ F(x, t)` (covering both
`G(x, t) < F(x, t)` and `F(x, t) = G(x, t)` uniformly). -/
theorem tendsto_velocity_nhdsLT_of_bdry_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (x / (t - tauMax ρ_b u_b x t))) := by
  rcases hle.eq_or_lt with heq | hlt
  · rcases nhdsLT_dichotomy_of_initPotential_eq_bdryPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx t heq.symm with
      ⟨hτ0, hev0⟩ | hev_gt
    · have hev_comb : ∀ᶠ z in 𝓝[<] x, z ∈ Set.Ioo 0 x ∧
          initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t := by
        filter_upwards [Ioo_mem_nhdsLT hx, hev0] with z hz₁ hz₂ using ⟨hz₁, hz₂.2.1⟩
      obtain ⟨z₀, hz₀_Ioo, hz₀_le⟩ := hev_comb.exists
      have hz₀_eq : initPotential ρ₀ u₀ z₀ t = bdryPotential ρ_b u_b z₀ t := by
        have hF := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
          hz₀_Ioo.2.le
        have hG := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          t hz₀_Ioo.1.le hx.le hz₀_Ioo.2.le
        linarith
      have hx_set : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hx.le, heq.symm⟩
      have hz₀_set : z₀ ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hz₀_Ioo.1.le, hz₀_eq⟩
      have hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hx_set⟩
      have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
      have hz₀_mem : z₀ ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hz₀_set
      have hx_mem : x ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
        hIcc ▸ hx_set
      have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
        (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
          ⟨hne, hz₀_mem.1.trans_lt (hz₀_Ioo.2.trans_le hx_mem.2)⟩
      have hy_zero := yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
      have hτ_zero := tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
      rw [hτ0, sub_zero]
      have hlin : Tendsto (fun z : ℝ ↦ z / t) (𝓝[<] x) (𝓝 (x / t)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div_const t
      refine hlin.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hz₀_Ioo.2] with z hz
      have hz_pos : 0 < z := hz₀_Ioo.1.trans hz.1
      have hz_eq : initPotential ρ₀ u₀ z t = bdryPotential ρ_b u_b z t := by
        have hmem : z ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          hIcc ▸ ⟨hz₀_mem.1.trans hz.1.le, hz.2.le.trans hx_mem.2⟩
        exact (mem_equalPotentialSet_iff.mp hmem).2
      exact (velocity_of_eq_of_zero hz_pos.ne' hz_eq
        (hy_zero z ⟨hz₀_mem.1.trans hz.1.le, hz.2.trans_le hx_mem.2⟩).2
        (hτ_zero z ⟨hz₀_mem.1.trans_lt hz.1, hz.2.le.trans hx_mem.2⟩).2).symm
    · exact tendsto_velocity_nhdsLT_bdry_aux hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx ht hev_gt
  · refine tendsto_velocity_nhdsLT_bdry_aux hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx ht ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with z hz
    refine ⟨hz.1, ((monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd t hz.1.le hx.le hz.2.le).trans_lt hlt).trans_le
      (antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hz.2.le)⟩

/-- Exact left spatial limit of `velocity` at every interior point `(x, t) ∈ (0, ∞)²`. -/
theorem tendsto_velocity_nhdsLT {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[<] x)
      (𝓝 (velocityLeftLim ρ₀ u₀ ρ_b u_b x t)) := by
  rcases lt_or_ge (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hlt | hge
  · rw [velocityLeftLim_of_init_lt hlt]
    exact tendsto_velocity_nhdsLT_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt
  · rw [velocityLeftLim_of_bdry_le hge]
    exact tendsto_velocity_nhdsLT_of_bdry_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hge

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma tendsto_velocity_nhdsGT_init_aux {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hev : ∀ᶠ z in 𝓝[>] x, initPotential ρ₀ u₀ z t < bdryPotential ρ_b u_b z t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 ((x - yMax ρ₀ u₀ x t) / t)) := by
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] x) (𝓝 x) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hy_min := tendsto_yMin_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_max := tendsto_yMax_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hlow : Tendsto (fun z ↦ (z - yMax ρ₀ u₀ z t) / t) (𝓝[>] x)
      (𝓝 ((x - yMax ρ₀ u₀ x t) / t)) := (hid.sub hy_max).div_const t
  have hhigh : Tendsto (fun z ↦ (z - yMin ρ₀ u₀ z t) / t) (𝓝[>] x)
      (𝓝 ((x - yMax ρ₀ u₀ x t) / t)) := (hid.sub hy_min).div_const t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev] with z hz hlt
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      (hx.trans hz).ne' ht hlt).1
  · filter_upwards [self_mem_nhdsWithin, hev] with z hz hlt
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      (hx.trans hz).ne' ht hlt).2

/-- Right spatial limit of `velocity` when `x > 0`, `t > 0`, and `G(x, t) < F(x, t)`. -/
theorem tendsto_velocity_nhdsGT_of_bdry_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hlt : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (x / (t - tauMin ρ_b u_b x t))) := by
  have hsub_pos := sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hid : Tendsto (fun z : ℝ ↦ z) (𝓝[>] x) (𝓝 x) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hτ_min := tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le
  have hτ_max := tendsto_tauMax_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le
  have hlow : Tendsto (fun z ↦ z / (t - tauMin ρ_b u_b z t)) (𝓝[>] x)
      (𝓝 (x / (t - tauMin ρ_b u_b x t))) :=
    hid.div (tendsto_const_nhds.sub hτ_min) hsub_pos.ne'
  have hhigh : Tendsto (fun z ↦ z / (t - tauMax ρ_b u_b z t)) (𝓝[>] x)
      (𝓝 (x / (t - tauMin ρ_b u_b x t))) :=
    hid.div (tendsto_const_nhds.sub hτ_max) hsub_pos.ne'
  have hcont := continuousAt_bdry_sub_init hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht.le
  have hev : ∀ᶠ z in 𝓝[>] x, bdryPotential ρ_b u_b z t < initPotential ρ₀ u₀ z t := by
    filter_upwards [nhdsWithin_le_nhds (hcont.eventually (gt_mem_nhds (sub_neg.mpr hlt)))] with z hz
    exact sub_neg.mp hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev] with z hz hlt_z
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (hx.trans hz) ht hlt_z).1
  · filter_upwards [self_mem_nhdsWithin, hev] with z hz hlt_z
    exact (velocity_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      (hx.trans hz) ht hlt_z).2

/-- Right spatial limit of `velocity` when `x > 0`, `t > 0`, and `F(x, t) ≤ G(x, t)` (covering both
`F(x, t) < G(x, t)` and `F(x, t) = G(x, t)` uniformly). -/
theorem tendsto_velocity_nhdsGT_of_init_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 ((x - yMax ρ₀ u₀ x t) / t)) := by
  rcases hle.eq_or_lt with heq | hlt
  · have hx_set : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
      mem_equalPotentialSet_iff.mpr ⟨hx.le, heq⟩
    have hne : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hx_set⟩
    have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
    have hx_mem : x ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
      hIcc ▸ hx_set
    rcases hx_mem.2.eq_or_lt with hxr_eq | hxr_lt
    · refine tendsto_velocity_nhdsGT_init_aux hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx ht ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact initPotential_lt_bdryPotential_of_equalRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne (hxr_eq ▸ hz)
    · have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
        (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
          ⟨hne, hx_mem.1.trans_lt hxr_lt⟩
      have hy_zero := yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
      have hτ_zero := tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
      rw [(hy_zero x ⟨hx_mem.1, hxr_lt⟩).2, sub_zero]
      have hlin : Tendsto (fun z : ℝ ↦ z / t) (𝓝[>] x) (𝓝 (x / t)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div_const t
      refine hlin.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hxr_lt] with z hz
      have hz_pos : 0 < z := hx.trans hz.1
      have hz_eq : initPotential ρ₀ u₀ z t = bdryPotential ρ_b u_b z t := by
        have hmem : z ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          hIcc ▸ ⟨hx_mem.1.trans hz.1.le, hz.2.le⟩
        exact (mem_equalPotentialSet_iff.mp hmem).2
      exact (velocity_of_eq_of_zero hz_pos.ne' hz_eq
        (hy_zero z ⟨hx_mem.1.trans hz.1.le, hz.2⟩).2
        (hτ_zero z ⟨hx_mem.1.trans_lt hz.1, hz.2.le⟩).2).symm
  · refine tendsto_velocity_nhdsGT_init_aux hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx ht ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
      hz.le).trans_lt hlt).trans_le
      (monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
        hx.le (hx.trans hz).le hz.le)

/-- Exact right spatial limit of `velocity` at every interior point `(x, t) ∈ (0, ∞)²`. -/
theorem tendsto_velocity_nhdsGT {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[>] x)
      (𝓝 (velocityRightLim ρ₀ u₀ ρ_b u_b x t)) := by
  rcases lt_or_ge (bdryPotential ρ_b u_b x t) (initPotential ρ₀ u₀ x t) with hlt | hge
  · rw [velocityRightLim_of_bdry_lt hlt]
    exact tendsto_velocity_nhdsGT_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt
  · rw [velocityRightLim_of_init_le hge]
    exact tendsto_velocity_nhdsGT_of_init_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hge

/-- Spatial continuity of `velocity · t` at an interior point `x > 0` (`t > 0`) is equivalent to
equality of `velocityLeftLim` and `velocityRightLim` with `velocity x t`. -/
theorem continuousAt_velocity_space_iff_limits {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x ↔
      velocityLeftLim ρ₀ u₀ ρ_b u_b x t = velocity ρ₀ u₀ ρ_b u_b x t ∧
        velocityRightLim ρ₀ u₀ ρ_b u_b x t = velocity ρ₀ u₀ ρ_b u_b x t := by
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
    ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, ContinuousWithinAt]
  have hL := tendsto_velocity_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  have hR := tendsto_velocity_nhdsGT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨tendsto_nhds_unique hL h1, tendsto_nhds_unique hR h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hL, h2 ▸ hR⟩⟩

/-- Exact regime-by-regime characterization of spatial continuity of `velocity · t` at `x > 0`
(`t > 0`). -/
theorem continuousAt_velocity_space_iff {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x ↔
      (initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∧
          yMin ρ₀ u₀ x t = yMax ρ₀ u₀ x t) ∨
        (bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∧
          tauMin ρ_b u_b x t = tauMax ρ_b u_b x t) ∨
        (initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t ∧
          yMax ρ₀ u₀ x t = 0 ∧ tauMax ρ_b u_b x t = 0) := by
  rw [continuousAt_velocity_space_iff_limits hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht]
  rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with
    hlt | heq | hgt
  · rw [velocityLeftLim_of_init_lt hlt, velocityRightLim_of_init_le hlt.le]
    constructor
    · rintro ⟨hL, hR⟩
      left
      have heq_lim : (x - yMin ρ₀ u₀ x t) / t = (x - yMax ρ₀ u₀ x t) / t := hL.trans hR.symm
      have hsub := (div_left_inj₀ ht.ne').mp heq_lim
      exact ⟨hlt, by linarith⟩
    · rintro (⟨_, hy_eq⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rw [velocity_of_init_lt_of_not_yMin_lt hx.ne' hlt (by linarith), hy_eq]
        exact ⟨rfl, rfl⟩
      · linarith
      · linarith
  · rw [velocityLeftLim_of_bdry_le heq.symm.le, velocityRightLim_of_init_le heq.le]
    constructor
    · rintro ⟨hL, hR⟩
      right; right
      have heq_lim : (x - yMax ρ₀ u₀ x t) / t = x / (t - tauMax ρ_b u_b x t) :=
        hR.trans hL.symm
      have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
      have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
      have hsub_pos := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      have hle1 : (x - yMax ρ₀ u₀ x t) / t ≤ x / t :=
        (div_le_div_iff_of_pos_right ht).mpr (by linarith)
      have hle2 : x / t ≤ x / (t - tauMax ρ_b u_b x t) :=
        div_le_div_of_nonneg_left hx.le hsub_pos (by linarith)
      have h1 : (x - yMax ρ₀ u₀ x t) / t = x / t := le_antisymm hle1 (heq_lim ▸ hle2)
      have h2 : x / t = x / (t - tauMax ρ_b u_b x t) := le_antisymm hle2 (heq_lim ▸ hle1)
      have hy_eq : yMax ρ₀ u₀ x t = 0 := by linarith [(div_left_inj₀ ht.ne').mp h1]
      have hτ_eq : tauMax ρ_b u_b x t = 0 := by
        have hmul := (div_eq_div_iff ht.ne' hsub_pos.ne').mp h2
        nlinarith
      exact ⟨heq, hy_eq, hτ_eq⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy0, hτ0⟩)
      · linarith
      · linarith
      · rw [velocity_of_eq_of_zero hx.ne' heq hy0 hτ0, hy0, hτ0, sub_zero, sub_zero]
        exact ⟨rfl, rfl⟩
  · rw [velocityLeftLim_of_bdry_le hgt.le, velocityRightLim_of_bdry_lt hgt]
    constructor
    · rintro ⟨hL, hR⟩
      right; left
      have hsub_max := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      have hsub_min := sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      have hmul := (div_eq_div_iff hsub_max.ne' hsub_min.ne').mp (hL.trans hR.symm)
      exact ⟨hgt, by nlinarith⟩
    · rintro (⟨h, _⟩ | ⟨_, hτ_eq⟩ | ⟨h, _⟩)
      · linarith
      · rw [velocity_of_bdry_lt_of_not_tauMin_lt hx.ne' hgt (by linarith), hτ_eq]
        exact ⟨rfl, rfl⟩
      · linarith

/-- Exact regime-by-regime characterization of spatial discontinuities of `velocity · t` at
`x > 0` (`t > 0`). -/
theorem not_continuousAt_velocity_space_iff {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x ↔
      (initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∧
          yMin ρ₀ u₀ x t < yMax ρ₀ u₀ x t) ∨
        (bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∧
          tauMin ρ_b u_b x t < tauMax ρ_b u_b x t) ∨
        (initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t ∧
          (0 < yMax ρ₀ u₀ x t ∨ 0 < tauMax ρ_b u_b x t)) := by
  rw [continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht]
  have hy_le := yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hτ_le := tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  rcases lt_trichotomy (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with
    hlt | heq | hgt
  · constructor
    · intro hnot
      left
      refine ⟨hlt, lt_of_le_of_ne hy_le fun heq_y ↦ hnot (Or.inl ⟨hlt, heq_y⟩)⟩
    · rintro (⟨_, hy_lt⟩ | ⟨h, _⟩ | ⟨h, _⟩) hcont
      · rcases hcont with ⟨_, hy_eq⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      · linarith
      · linarith
  · constructor
    · intro hnot
      right; right
      refine ⟨heq, ?_⟩
      by_contra! hle_zero
      exact hnot (Or.inr (Or.inr ⟨heq, le_antisymm hle_zero.1 hy0, le_antisymm hle_zero.2 hτ0⟩))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hpos⟩) hcont
      · linarith
      · linarith
      · rcases hcont with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy_z, hτ_z⟩
        · linarith
        · linarith
        · rcases hpos with hy_p | hτ_p <;> linarith
  · constructor
    · intro hnot
      right; left
      refine ⟨hgt, lt_of_le_of_ne hτ_le fun heq_τ ↦ hnot (Or.inr (Or.inl ⟨hgt, heq_τ⟩))⟩
    · rintro (⟨h, _⟩ | ⟨_, hτ_lt⟩ | ⟨h, _⟩) hcont
      · linarith
      · rcases hcont with ⟨h, _⟩ | ⟨_, hτ_eq⟩ | ⟨h, _⟩ <;> linarith
      · linarith

end InteriorLimitsAndContinuity

/-! ### 2. Interior Oleinik Entropy Inequalities and Sharp Equal-Potential Criterion -/

section InteriorEntropy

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

/-- At every interior spatial discontinuity `(x, t) ∈ (0, ∞)²`, the strict Oleinik jump inequality
`u(x⁺, t) < u(x⁻, t)` holds unconditionally. -/
theorem velocityRightLim_lt_velocityLeftLim_of_not_continuousAt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
    ⟨hlt, hy_lt⟩ | ⟨hgt, hτ_lt⟩ | ⟨heq, hpos⟩
  · rw [velocityRightLim_of_init_le hlt.le, velocityLeftLim_of_init_lt hlt]
    exact (div_lt_div_iff_of_pos_right ht).mpr (by linarith)
  · rw [velocityRightLim_of_bdry_lt hgt, velocityLeftLim_of_bdry_le hgt.le]
    have hsub_max := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    exact div_lt_div_of_pos_left hx hsub_max (by linarith)
  · rw [velocityRightLim_of_init_le heq.le, velocityLeftLim_of_bdry_le heq.symm.le]
    have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hsub_max := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    have hle1 : (x - yMax ρ₀ u₀ x t) / t ≤ x / t :=
      (div_le_div_iff_of_pos_right ht).mpr (by linarith)
    have hle2 : x / t ≤ x / (t - tauMax ρ_b u_b x t) :=
      div_le_div_of_nonneg_left hx.le hsub_max (by linarith)
    rcases hpos with hy_pos | hτ_pos
    · exact ((div_lt_div_iff_of_pos_right ht).mpr (by linarith)).trans_le hle2
    · exact hle1.trans_lt (div_lt_div_of_pos_left hx hsub_max (by linarith))

/-- At every interior spatial discontinuity `(x, t) ∈ (0, ∞)²`, the right-hand entropy inequality
`u(x⁺, t) < u(x, t)` holds unconditionally. -/
theorem velocityRightLim_lt_velocity_of_not_continuousAt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t := by
  rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
    ⟨hlt, hy_lt⟩ | ⟨hgt, hτ_lt⟩ | ⟨heq, hpos⟩
  · rw [velocityRightLim_of_init_le hlt.le]
    exact (velocity_lt_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx.ne' ht
      hlt hy_lt).1
  · rw [velocityRightLim_of_bdry_lt hgt]
    exact (velocity_lt_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      hgt hτ_lt).1
  · rw [velocityRightLim_of_init_le heq.le]
    set yS := yMax ρ₀ u₀ x t
    set τS := tauMax ρ_b u_b x t
    have hy0 : 0 ≤ yS := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hτ0 : 0 ≤ τS := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hne : yS ≠ 0 ∨ τS ≠ 0 := hpos.imp ne_of_gt ne_of_gt
    rw [velocity_of_eq_of_ne hx.ne' heq hne]
    have hden := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hne
    have hFy := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
    have hGτ := bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
    have hF_aff := initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 x t
    have hG_aff := bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ0 x t
    have hbal : bdryPotentialFun ρ_b u_b τS x t = initPotentialFun ρ₀ u₀ yS x t :=
      hGτ.trans (heq.symm.trans hFy.symm)
    have h1_nn : 0 ≤ yS * ∫ η in (0 : ℝ)..τS, ρ_b η * u_b η :=
      mul_nonneg hy0 (integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd le_rfl hτ0)
    have h2_nn : 0 ≤ ∫ η in (0 : ℝ)..τS, η * ρ_b η * u_b η ^ 2 :=
      intervalIntegral.integral_nonneg hτ0 fun η hη ↦
        mul_nonneg (mul_nonneg hη.1 (hρb_pos η hη.1).le) (sq_nonneg (u_b η))
    have hsub_id : yS * (∫ η in (0 : ℝ)..yS, ρ₀ η) - (∫ η in (0 : ℝ)..yS, η * ρ₀ η) =
        ∫ η in (0 : ℝ)..yS, (yS - η) * ρ₀ η := by
      have hρ := intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy0
      have hηρ := intervalIntegrable_id_mul_ρ₀_zero hρ₀_meas hρ₀_bdd hy0
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hρ.const_mul yS) hηρ]
      exact intervalIntegral.integral_congr fun η _ ↦ by ring
    have h3_nn : 0 ≤ ∫ η in (0 : ℝ)..yS, (yS - η) * ρ₀ η :=
      intervalIntegral.integral_nonneg hy0 fun η hη ↦
        mul_nonneg (sub_nonneg.mpr hη.2) (hρ₀_pos η hη.1).le
    have hstrict : 0 < yS * (∫ η in (0 : ℝ)..τS, ρ_b η * u_b η) +
        (∫ η in (0 : ℝ)..τS, η * ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yS, (yS - η) * ρ₀ η := by
      rcases hpos with hy_pos | hτ_pos
      · have h3_pos : 0 < ∫ η in (0 : ℝ)..yS, (yS - η) * ρ₀ η :=
          intervalIntegral.intervalIntegral_pos_of_pos_on
            ((intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy0).continuousOn_mul
              (continuousOn_const.sub continuousOn_id))
            (fun η hη ↦ mul_pos (sub_pos.mpr hη.2) (hρ₀_pos η hη.1.le)) hy_pos
        linarith
      · have h2_pos : 0 < ∫ η in (0 : ℝ)..τS, η * ρ_b η * u_b η ^ 2 :=
          intervalIntegral.intervalIntegral_pos_of_pos_on
            (intervalIntegrable_zero_id_mul_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ0)
            (fun η hη ↦ mul_pos (mul_pos hη.1 (hρb_pos η hη.1.le))
              (pow_pos (hub_pos η hη.1.le) 2)) hτ_pos
        linarith
    rw [div_lt_div_iff₀ ht hden]
    linarith

/-- Exact necessary and sufficient condition for the left-hand entropy inequality
`u(x, t) < u(x⁻, t)` at an interior equal-potential discontinuity `(x, t) ∈ (0, ∞)²`
(`F(x, t) = G(x, t)` and `y*(x, t) ≠ 0 ∨ τ*(x, t) ≠ 0`):
`u(x, t) < u(x⁻, t)` holds if and only if
`bdryPotentialFun ρ_b u_b (tauMax ρ_b u_b x t) 0 (tauMax ρ_b u_b x t) <
initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ x t) 0 (tauMax ρ_b u_b x t)`. -/
theorem velocity_lt_velocityLeftLim_of_eq_iff {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hne : yMax ρ₀ u₀ x t ≠ 0 ∨ tauMax ρ_b u_b x t ≠ 0) :
    velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t ↔
      bdryPotentialFun ρ_b u_b (tauMax ρ_b u_b x t) 0 (tauMax ρ_b u_b x t) <
        initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ x t) 0 (tauMax ρ_b u_b x t) := by
  set yS := yMax ρ₀ u₀ x t
  set τS := tauMax ρ_b u_b x t
  have hy0 : 0 ≤ yS := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hτ0 : 0 ≤ τS := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hden := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le hne
  have hsub_max := sub_tauMax_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
  rw [velocity_of_eq_of_ne hx.ne' heq hne, velocityLeftLim_of_bdry_le heq.symm.le,
    div_lt_div_iff₀ hden hsub_max]
  have hFy := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hGτ := bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hbal : initPotentialFun ρ₀ u₀ yS x t = bdryPotentialFun ρ_b u_b τS x t :=
    hFy.trans (heq.trans hGτ.symm)
  have hF1 := initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 x t
  have hF0 := initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 0 τS
  have hG1 := bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ0 x t
  have hG0 := bdryPotentialFun_eq_affine hρb_meas hub_meas hρb_bdd hub_bdd hτ0 0 τS
  constructor <;> intro h <;> linarith

/-- Whenever `F(x, t) ≠ G(x, t)` at an interior discontinuity `(x, t) ∈ (0, ∞)²`, the left-hand
entropy inequality `u(x, t) < u(x⁻, t)` holds unconditionally. -/
theorem velocity_lt_velocityLeftLim_of_ne {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hne : initPotential ρ₀ u₀ x t ≠ bdryPotential ρ_b u_b x t)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
    ⟨hlt, hy_lt⟩ | ⟨hgt, hτ_lt⟩ | ⟨heq, _⟩
  · rw [velocityLeftLim_of_init_lt hlt]
    exact (velocity_lt_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx.ne' ht
      hlt hy_lt).2
  · rw [velocityLeftLim_of_bdry_le hgt.le]
    exact (velocity_lt_squeeze_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
      hgt hτ_lt).2
  · exact absurd heq hne

/-- At an interior equal-potential discontinuity `(x, t) ∈ (0, ∞)²`, if either
`yMax ρ₀ u₀ x t = 0` or `tauMax ρ_b u_b x t = 0`, then `u(x, t) < u(x⁻, t)` holds
unconditionally. -/
theorem velocity_lt_velocityLeftLim_of_eq_of_yMax_eq_zero_or_tauMax_eq_zero {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t)
    (hzero : yMax ρ₀ u₀ x t = 0 ∨ tauMax ρ_b u_b x t = 0)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  have hpos : 0 < yMax ρ₀ u₀ x t ∨ 0 < tauMax ρ_b u_b x t := by
    rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp⟩
    · linarith
    · linarith
    · exact hp
  rw [velocity_lt_velocityLeftLim_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq (hpos.imp ne_of_gt ne_of_gt)]
  rcases hzero with hy0 | hτ0
  · have hτ_pos : 0 < tauMax ρ_b u_b x t := hpos.resolve_left (by linarith)
    rw [hy0, initPotentialFun_zero, ← bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos
      hρb_bdd hub_bdd hτ_pos.le]
    exact bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ_pos
  · have hy_pos : 0 < yMax ρ₀ u₀ x t := hpos.resolve_right (by linarith)
    rw [hτ0, bdryPotentialFun_zero,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy_pos.le 0 0]
    simpa using intervalIntegral_id_mul_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd le_rfl hy_pos

/-- Whenever the equal-potential set `I(t)` has nonempty interior (the rarefaction-wave regime
`l(t) < r(t)`), the left-hand entropy inequality `u(x, t) < u(x⁻, t)` holds unconditionally at
every spatial discontinuity `x > 0` (including the rarefaction endpoints `l(t)` and `r(t)`). -/
theorem velocity_lt_velocityLeftLim_of_interior_equalPotentialSet_nonempty {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t)
    (hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  by_cases heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t
  · obtain ⟨hne, hlr_lt⟩ := (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mp hint
    have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hne
    have hx_mem : x ∈ Set.Icc (equalLeft ρ₀ u₀ ρ_b u_b t) (equalRight ρ₀ u₀ ρ_b u_b t) :=
      hIcc ▸ mem_equalPotentialSet_iff.mpr ⟨hx.le, heq⟩
    have hzero : yMax ρ₀ u₀ x t = 0 ∨ tauMax ρ_b u_b x t = 0 := by
      rcases hx_mem.2.eq_or_lt with rfl | hxr_lt
      · right
        exact (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
          hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
          (equalRight ρ₀ u₀ ρ_b u_b t) ⟨hlr_lt, le_rfl⟩).2
      · left
        exact (yMin_eq_zero_and_yMax_eq_zero_on_Ico_equalPotentialSet hρ₀_meas hu₀_meas
          hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
          x ⟨hx_mem.1, hxr_lt⟩).2
    exact velocity_lt_velocityLeftLim_of_eq_of_yMax_eq_zero_or_tauMax_eq_zero hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq hzero
      hdisc
  · exact velocity_lt_velocityLeftLim_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq hdisc

/-- Full two-sided interior Oleinik entropy inequality `u(x⁺, t) < u(x, t) < u(x⁻, t)` at any
interior discontinuity `(x, t) ∈ (0, ∞)²` under the sharp equal-potential condition
`F(x, t) = G(x, t) → G(τ*(x, t), 0, τ*(x, t)) < F(y*(x, t), 0, τ*(x, t))`. -/
theorem interior_entropy_condition_of_bdryPotentialFun_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x)
    (hcond : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t →
      bdryPotentialFun ρ_b u_b (tauMax ρ_b u_b x t) 0 (tauMax ρ_b u_b x t) <
        initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ x t) 0 (tauMax ρ_b u_b x t)) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  refine ⟨velocityRightLim_lt_velocity_of_not_continuousAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hdisc, ?_⟩
  by_cases heq : initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t
  · have hpos : 0 < yMax ρ₀ u₀ x t ∨ 0 < tauMax ρ_b u_b x t := by
      rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp⟩
      · linarith
      · linarith
      · exact hp
    exact (velocity_lt_velocityLeftLim_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq
      (hpos.imp ne_of_gt ne_of_gt)).mpr (hcond heq)
  · exact velocity_lt_velocityLeftLim_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq hdisc

/-- Whenever `bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ` for all `τ ∈ (0, t)` (meaning
the boundary stays in the active inflow regime prior to time `t`), the full two-sided interior
Oleinik entropy inequality `u(x⁺, t) < u(x, t) < u(x⁻, t)` holds at every spatial discontinuity
`x > 0`. -/
theorem interior_entropy_condition_of_bdryPotential_zero_lt {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hbdry : ∀ τ ∈ Set.Ioo 0 t, bdryPotential ρ_b u_b 0 τ < initPotential ρ₀ u₀ 0 τ)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  refine interior_entropy_condition_of_bdryPotentialFun_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hdisc fun heq ↦ ?_
  have hτ0 := tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  rcases hτ0.eq_or_lt with hτ_eq | hτ_pos
  · have hpos : 0 < yMax ρ₀ u₀ x t ∨ 0 < tauMax ρ_b u_b x t := by
      rcases (not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht).mp hdisc with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp⟩
      · linarith
      · linarith
      · exact hp
    have hy_pos : 0 < yMax ρ₀ u₀ x t := hpos.resolve_right (by linarith)
    rw [← hτ_eq, bdryPotentialFun_zero,
      initPotentialFun_eq_affine hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy_pos.le 0 0]
    simpa using intervalIntegral_id_mul_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd le_rfl hy_pos
  · have hτ_lt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
    rw [← bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτ_pos.le]
    exact (hbdry _ ⟨hτ_pos, hτ_lt⟩).trans_le
      (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t) 0 _)

/-- When the initial velocity satisfies `0 ≤ u₀ y` for all `y ≥ 0`, the full two-sided interior
Oleinik entropy inequality `u(x⁺, t) < u(x, t) < u(x⁻, t)` holds unconditionally at every
discontinuity `(x, t) ∈ (0, ∞)²`. -/
theorem interior_entropy_condition_of_u0_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hu₀_nn : ∀ y ≥ 0, 0 ≤ u₀ y)
    (hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x) :
    velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t := by
  refine interior_entropy_condition_of_bdryPotential_zero_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (fun τ hτ ↦ ?_) hdisc
  have hF0 : 0 ≤ initPotential ρ₀ u₀ 0 τ := by
    refine le_csInf ⟨initPotentialFun ρ₀ u₀ 0 0 τ, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [initPotentialFun_apply]
    exact intervalIntegral.integral_nonneg hy fun η hη ↦
      mul_nonneg (by nlinarith [hη.1, hτ.1, hu₀_nn η hη.1]) (hρ₀_pos η hη.1).le
  exact (bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    hτ.1).trans_le hF0

end InteriorEntropy

/-! ### 3. Counterexample at an Isolated Equal-Potential Point (`F = G`) -/

private lemma isBounded_image_of_abs_le {f : ℝ → ℝ} {S : Set ℝ} (M : ℝ)
    (hf : ∀ x ∈ S, |f x| ≤ M) : Bornology.IsBounded (f '' S) :=
  (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mpr
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using hf x hx⟩

private lemma integral_affine_ce (a b c₁ c₀ : ℝ) :
    ∫ η in a..b, (c₁ * η + c₀) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hd : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]
  ring

section Counterexample

private noncomputable def ceU0 (η : ℝ) : ℝ := if η ≤ 2 then -8 else 0

private noncomputable def ceUb (η : ℝ) : ℝ := if η ≤ 1 then 2 else 1 / 4

private lemma ce_initPotentialFun_eval {y : ℝ} (hy : 0 ≤ y) :
    initPotentialFun (fun _ ↦ 1) ceU0 y 1 3 =
      if y ≤ 2 then y ^ 2 / 2 - 25 * y else y ^ 2 / 2 - y - 48 := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_image_of_abs_le 1 fun _ _ ↦ by norm_num [ρ₀]
  have hu_meas : Measurable ceU0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hu_bdd : Bornology.IsBounded (ceU0 '' Set.Ici 0) :=
    isBounded_image_of_abs_le 8 fun η _ ↦ by dsimp only [ceU0]; split_ifs <;> norm_num
  have hle2 : ∀ z ∈ Set.Icc (0 : ℝ) 2,
      initPotentialFun ρ₀ ceU0 z 1 3 = z ^ 2 / 2 - 25 * z := fun z hz ↦ by
    rw [initPotentialFun_apply]
    have hcongr : Set.EqOn (fun η ↦ ((3 : ℝ) * ceU0 η + η - 1) * ρ₀ η)
        (fun η ↦ (1 : ℝ) * η + (-25)) (Set.uIcc 0 z) := fun η hη ↦ by
      rw [Set.uIcc_of_le hz.1] at hη
      dsimp only [ceU0, ρ₀]; rw [ite_eq_left (hη.2.trans hz.2)]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_affine_ce]; ring
  split_ifs with hy2
  · exact hle2 y ⟨hy, hy2⟩
  · have hy_gt : 2 < y := not_le.mp hy2
    have hdiff := initPotentialFun_sub_eq_intervalIntegral measurable_const hu_meas hρ_bdd hu_bdd
      (by norm_num : (0 : ℝ) ≤ 2) hy 1 3
    have h2 : initPotentialFun ρ₀ ceU0 2 1 3 = -48 := by
      rw [hle2 2 ⟨by norm_num, le_rfl⟩]; norm_num
    have hgt : (∫ η in (2 : ℝ)..y, ((3 : ℝ) * ceU0 η + η - 1) * ρ₀ η) = y ^ 2 / 2 - y := by
      rw [intervalIntegral.integral_of_le hy_gt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : Set.EqOn (fun η ↦ ((3 : ℝ) * ceU0 η + η - 1) * ρ₀ η)
          (fun η ↦ (1 : ℝ) * η + (-1)) (Set.Ioo 2 y) := fun η hη ↦ by
        dsimp only [ceU0, ρ₀]; rw [ite_eq_right (not_le.mpr hη.1)]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hy_gt.le, integral_affine_ce]
      ring
    linarith

private lemma ce_bdryPotentialFun_eval {τ : ℝ} (hτ : 0 ≤ τ) :
    bdryPotentialFun (fun _ ↦ 6) ceUb τ 1 3 =
      if τ ≤ 1 then 12 * τ ^ 2 - 60 * τ else 3 / 16 * τ ^ 2 + 3 / 8 * τ - 777 / 16 := by
  let ρ_b : ℝ → ℝ := fun _ ↦ 6
  have hρ_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_image_of_abs_le 6 fun _ _ ↦ by norm_num [ρ_b]
  have hu_meas : Measurable ceUb :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hu_bdd : Bornology.IsBounded (ceUb '' Set.Ici 0) :=
    isBounded_image_of_abs_le 2 fun η _ ↦ by dsimp only [ceUb]; split_ifs <;> norm_num
  have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bdryPotentialFun ρ_b ceUb s 1 3 = 12 * s ^ 2 - 60 * s := fun s hs ↦ by
    rw [bdryPotentialFun_apply]
    have hcongr : Set.EqOn (fun η ↦ (1 - ceUb η * (3 - η)) * ρ_b η * ceUb η)
        (fun η ↦ (24 : ℝ) * η + (-60)) (Set.uIcc 0 s) := fun η hη ↦ by
      rw [Set.uIcc_of_le hs.1] at hη
      dsimp only [ceUb, ρ_b]; rw [ite_eq_left (hη.2.trans hs.2)]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_affine_ce]; ring
  split_ifs with hτ1
  · exact hle1 τ ⟨hτ, hτ1⟩
  · have hτ_gt : 1 < τ := not_le.mp hτ1
    have hdiff := bdryPotentialFun_sub_eq_intervalIntegral measurable_const hu_meas hρ_bdd hu_bdd
      zero_le_one hτ 1 3
    have h1 : bdryPotentialFun ρ_b ceUb 1 1 3 = -48 := by
      rw [hle1 1 ⟨zero_le_one, le_rfl⟩]; norm_num
    have hgt : (∫ η in (1 : ℝ)..τ, (1 - ceUb η * (3 - η)) * ρ_b η * ceUb η) =
        3 / 16 * τ ^ 2 + 3 / 8 * τ - 9 / 16 := by
      rw [intervalIntegral.integral_of_le hτ_gt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : Set.EqOn (fun η ↦ (1 - ceUb η * (3 - η)) * ρ_b η * ceUb η)
          (fun η ↦ (3 / 8 : ℝ) * η + (3 / 8)) (Set.Ioo 1 τ) := fun η hη ↦ by
        dsimp only [ceUb, ρ_b]; rw [ite_eq_right (not_le.mpr hη.1)]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ_gt.le, integral_affine_ce]
      ring
    linarith

/-- Concrete admissible counterexample showing that at an isolated equal-potential point
`F(x₀, t₀) = G(x₀, t₀)` in `(0, ∞)²`, the left-hand entropy inequality `u(x₀, t₀) < u(x₀⁻, t₀)`
need not hold unconditionally: taking `ρ₀ ≡ 1`, `u₀(η) = if η ≤ 2 then -8 else 0`, `ρ_b ≡ 6`,
and `u_b(η) = if η ≤ 1 then 2 else 1/4` at `(x₀, t₀) = (1, 3)`, all 11 standing hypotheses hold,
`F(1, 3) = G(1, 3) = -48` with `equalPotentialSet = {1}` (isolated point), `u(·, 3)` is
discontinuous at `1`, `u(1⁺, 3) = -1/3 < 4/7 = u(1, 3)`, yet `u(1⁻, 3) = 1/2 < 4/7 = u(1, 3)`. -/
theorem erratum_entropy_isolated_eq_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η ≤ 2 then -8 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 6
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 2 else 1 / 4
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      initPotential ρ₀ u₀ 1 3 = bdryPotential ρ_b u_b 1 3 ∧
      equalPotentialSet ρ₀ u₀ ρ_b u_b 3 = {1} ∧
      ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z 3) 1 ∧
      velocityRightLim ρ₀ u₀ ρ_b u_b 1 3 = -1 / 3 ∧
      velocity ρ₀ u₀ ρ_b u_b 1 3 = 4 / 7 ∧
      velocityLeftLim ρ₀ u₀ ρ_b u_b 1 3 = 1 / 2 ∧
      velocityLeftLim ρ₀ u₀ ρ_b u_b 1 3 < velocity ρ₀ u₀ ρ_b u_b 1 3 := by
  intro ρ₀ u₀ ρ_b u_b
  have hu₀_eq : u₀ = ceU0 := rfl
  have hub_eq : u_b = ceUb := rfl
  rw [hu₀_eq, hub_eq]
  have hρ₀_meas : Measurable ρ₀ := measurable_const
  have hu₀_meas : Measurable ceU0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x := fun _ _ ↦ zero_lt_one
  have hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_image_of_abs_le 1 fun _ _ ↦ by norm_num [ρ₀]
  have hu₀_bdd : Bornology.IsBounded (ceU0 '' Set.Ici 0) :=
    isBounded_image_of_abs_le 8 fun η _ ↦ by dsimp only [ceU0]; split_ifs <;> norm_num
  have hρb_meas : Measurable ρ_b := measurable_const
  have hub_meas : Measurable ceUb :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hρb_pos : ∀ t ≥ 0, 0 < ρ_b t := fun _ _ ↦ by norm_num [ρ_b]
  have hub_pos : ∀ t ≥ 0, 0 < ceUb t := fun η _ ↦ by dsimp only [ceUb]; split_ifs <;> norm_num
  have hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_image_of_abs_le 6 fun _ _ ↦ by norm_num [ρ_b]
  have hub_bdd : Bornology.IsBounded (ceUb '' Set.Ici 0) :=
    isBounded_image_of_abs_le 2 fun η _ ↦ by dsimp only [ceUb]; split_ifs <;> norm_num
  have hF2 : initPotentialFun ρ₀ ceU0 2 1 3 = -48 := by
    rw [ce_initPotentialFun_eval (by norm_num)]; norm_num
  have hF_min : initPotential ρ₀ ceU0 1 3 = -48 := by
    refine IsLeast.csInf_eq ⟨⟨2, by norm_num, hF2⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [ce_initPotentialFun_eval hy]
    split_ifs with hy2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (show 0 ≤ 48 - y by linarith)]
    · nlinarith [mul_nonneg hy (show 0 ≤ y - 2 by linarith [not_le.mp hy2])]
  have hG1 : bdryPotentialFun ρ_b ceUb 1 1 3 = -48 := by
    rw [ce_bdryPotentialFun_eval zero_le_one]; norm_num
  have hG_min : bdryPotential ρ_b ceUb 1 3 = -48 := by
    refine IsLeast.csInf_eq ⟨⟨1, zero_le_one, hG1⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    dsimp only; rw [ce_bdryPotentialFun_eval hτ]
    split_ifs with hτ1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (show 0 ≤ 4 - τ by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ τ - 1 by linarith [not_le.mp hτ1])
        (show 0 ≤ τ + 3 by linarith)]
  have heqFG : initPotential ρ₀ ceU0 1 3 = bdryPotential ρ_b ceUb 1 3 := hF_min.trans hG_min.symm
  have hargF : initArgmin ρ₀ ceU0 1 3 = {2} := by
    ext y; simp only [mem_initArgmin_iff, hF_min, Set.mem_singleton_iff]
    refine ⟨fun ⟨hy, heq⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨by norm_num, hF2⟩⟩
    rw [ce_initPotentialFun_eval hy] at heq
    split_ifs at heq with hy2
    · have : (2 - y) * (48 - y) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    · have : 0 < y * (y - 2) := mul_pos (by linarith [not_le.mp hy2]) (by linarith [not_le.mp hy2])
      linarith
  have hargG : bdryArgmin ρ_b ceUb 1 3 = {1} := by
    ext τ; simp only [mem_bdryArgmin_iff, hG_min, Set.mem_singleton_iff]
    refine ⟨fun ⟨hτ, heq⟩ ↦ ?_, ?_⟩
    · rw [ce_bdryPotentialFun_eval hτ] at heq
      split_ifs at heq with hτ1
      · have : (1 - τ) * (4 - τ) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> linarith
      · have : 0 < (τ - 1) * (τ + 3) :=
          mul_pos (by linarith [not_le.mp hτ1]) (by linarith [not_le.mp hτ1])
        linarith
    · rintro rfl; exact ⟨zero_le_one, hG1⟩
  have hyMax_eq : yMax ρ₀ ceU0 1 3 = 2 := by rw [yMax_def, hargF, csSup_singleton]
  have hτMax_eq : tauMax ρ_b ceUb 1 3 = 1 := by rw [tauMax_def, hargG, csSup_singleton]
  have hIset : equalPotentialSet ρ₀ ceU0 ρ_b ceUb 3 = {1} := by
    have h1_mem : (1 : ℝ) ∈ equalPotentialSet ρ₀ ceU0 ρ_b ceUb 3 :=
      mem_equalPotentialSet_iff.mpr ⟨zero_le_one, heqFG⟩
    have hne : (equalPotentialSet ρ₀ ceU0 ρ_b ceUb 3).Nonempty := ⟨1, h1_mem⟩
    have hsub : (equalPotentialSet ρ₀ ceU0 ρ_b ceUb 3).Subsingleton := by
      by_contra hnot
      obtain ⟨x₁, hx₁, x₂, hx₂, hne_x⟩ := Set.not_subsingleton_iff.mp hnot
      have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num) hne
      rw [hIcc] at hx₁ hx₂
      have hint : (interior (equalPotentialSet ρ₀ ceU0 ρ_b ceUb 3)).Nonempty :=
        (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num)).mpr
          ⟨hne, by rcases lt_or_gt_of_ne hne_x with h | h <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]⟩
      have h0 := (initPotential_eq_zero_and_bdryPotential_eq_zero_of_mem_equalPotentialSet
        hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd (by norm_num) hint).2 1 h1_mem
      linarith [hF_min, h0.1]
    exact hsub.eq_singleton_of_mem h1_mem
  have hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ ceU0 ρ_b ceUb z 3) 1 := by
    rw [not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd zero_lt_one (by norm_num)]
    exact Or.inr (Or.inr ⟨heqFG, Or.inl (by rw [hyMax_eq]; norm_num)⟩)
  have hRight : velocityRightLim ρ₀ ceU0 ρ_b ceUb 1 3 = -1 / 3 := by
    rw [velocityRightLim_of_init_le heqFG.le, hyMax_eq]; norm_num
  have hLeft : velocityLeftLim ρ₀ ceU0 ρ_b ceUb 1 3 = 1 / 2 := by
    rw [velocityLeftLim_of_bdry_le heqFG.symm.le, hτMax_eq]; norm_num
  have hVal : velocity ρ₀ ceU0 ρ_b ceUb 1 3 = 4 / 7 := by
    rw [velocity_of_eq_of_ne one_ne_zero heqFG (Or.inl (by rw [hyMax_eq]; norm_num)),
      hyMax_eq, hτMax_eq]
    have i1 : ∫ η in (0 : ℝ)..1, ρ_b η * ceUb η ^ 2 = 24 := by
      have hc : Set.EqOn (fun η ↦ ρ_b η * ceUb η ^ 2) (fun _ ↦ 24) (Set.uIcc 0 1) :=
        fun η hη ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hη
          dsimp only [ρ_b, ceUb]; rw [ite_eq_left hη.2]; norm_num
      rw [intervalIntegral.integral_congr hc]; norm_num
    have i2 : ∫ η in (0 : ℝ)..2, ceU0 η * ρ₀ η = -16 := by
      have hc : Set.EqOn (fun η ↦ ceU0 η * ρ₀ η) (fun _ ↦ -8) (Set.uIcc 0 2) :=
        fun η hη ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hη
          dsimp only [ρ₀, ceU0]; rw [ite_eq_left hη.2]; norm_num
      rw [intervalIntegral.integral_congr hc]; norm_num
    have i3 : ∫ η in (0 : ℝ)..1, ρ_b η * ceUb η = 12 := by
      have hc : Set.EqOn (fun η ↦ ρ_b η * ceUb η) (fun _ ↦ 12) (Set.uIcc 0 1) :=
        fun η hη ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hη
          dsimp only [ρ_b, ceUb]; rw [ite_eq_left hη.2]; norm_num
      rw [intervalIntegral.integral_congr hc]; norm_num
    have i4 : ∫ η in (0 : ℝ)..2, ρ₀ η = 2 := by dsimp only [ρ₀]; norm_num
    rw [i1, i2, i3, i4]; norm_num
  exact ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd, hρb_meas, hub_meas, hρb_pos, hub_pos,
    hρb_bdd, hub_bdd, heqFG, hIset, hdisc, hRight, hVal, hLeft, by rw [hLeft, hVal]; norm_num⟩

end Counterexample

/-! ### 4. Unconditional Almost-Everywhere Boundary Entropy Condition at `x = 0` -/

section BoundaryEntropy

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

section BoundaryDiff

include hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Exact everywhere differentiability of `t ↦ bdryPotential ρ_b u_b 0 t` on `(0, ∞)`, with
derivative `-∫ η in 0..t, ρ_b η * u_b η ^ 2`. -/
theorem hasDerivAt_bdryPotential_zero_space {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ bdryPotential ρ_b u_b 0 s)
      (-∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) t := by
  have hint_sq : ∀ R ≥ 0, IntervalIntegrable (fun η ↦ ρ_b η * u_b η ^ 2) volume 0 R :=
    fun _ hR ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hR
  have hprim_at : ContinuousAt (fun s ↦ ∫ η in (0 : ℝ)..s, ρ_b η * u_b η ^ 2) t :=
    (continuousOn_primitive_Ici hint_sq t ht.le).continuousAt (Ici_mem_nhds ht)
  let A : ℝ := ∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2
  have hbounds : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      (h < 0 → -A ≤ h⁻¹ * (bdryPotential ρ_b u_b 0 (t + h) - bdryPotential ρ_b u_b 0 t) ∧
          h⁻¹ * (bdryPotential ρ_b u_b 0 (t + h) - bdryPotential ρ_b u_b 0 t) ≤
            -∫ η in (0 : ℝ)..(t + h), ρ_b η * u_b η ^ 2) ∧
      (0 < h → (-∫ η in (0 : ℝ)..(t + h), ρ_b η * u_b η ^ 2) ≤
          h⁻¹ * (bdryPotential ρ_b u_b 0 (t + h) - bdryPotential ρ_b u_b 0 t) ∧
          h⁻¹ * (bdryPotential ρ_b u_b 0 (t + h) - bdryPotential ρ_b u_b 0 t) ≤ -A) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) ht)] with h hball
    have hth : 0 < t + h := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      linarith [(abs_lt.mp hball).1]
    have hG_t := bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
    have hG_th := bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hth.le
    have hlo_t := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl hth.le t
    have hlo_th := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd le_rfl ht.le
      (t + h)
    have hdiff_t := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd ht.le 0 (t + h) t
    have hdiff_th := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hth.le 0 (t + h) t
    refine ⟨fun hneg ↦ ⟨?_, ?_⟩, fun hpos ↦ ⟨?_, ?_⟩⟩
    · rw [inv_mul_eq_div, le_div_iff_of_neg hneg]; linarith
    · rw [inv_mul_eq_div, div_le_iff_of_neg hneg]; linarith
    · rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
    · rw [inv_mul_eq_div, div_le_iff₀ hpos]; linarith
  rw [hasDerivAt_iff_tendsto_slope_zero, ← Set.Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  have hlim : ∀ S : Set ℝ,
      Tendsto (fun h : ℝ ↦ -∫ η in (0 : ℝ)..(t + h), ρ_b η * u_b η ^ 2) (𝓝[S] 0) (𝓝 (-A)) := by
    intro S
    have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[S] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds.add
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun h : ℝ ↦ t + h) (𝓝[S] 0) (𝓝 (t + 0)))
    exact (hprim_at.tendsto.comp hadd).neg
  have hIio_le : Set.Iio (0 : ℝ) ⊆ {0}ᶜ := fun _ (hh : _ < 0) ↦ hh.ne
  have hIoi_le : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ (hh : 0 < _) ↦ hh.ne'
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim _) ?_ ?_,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim _) tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hbounds.filter_mono (nhdsWithin_mono 0 hIio_le)] with
        h hh hb
    simpa [smul_eq_mul] using (hb.1 hh).1
  · filter_upwards [self_mem_nhdsWithin, hbounds.filter_mono (nhdsWithin_mono 0 hIio_le)] with
        h hh hb
    simpa [smul_eq_mul] using (hb.1 hh).2
  · filter_upwards [self_mem_nhdsWithin, hbounds.filter_mono (nhdsWithin_mono 0 hIoi_le)] with
        h hh hb
    simpa [smul_eq_mul] using (hb.2 hh).1
  · filter_upwards [self_mem_nhdsWithin, hbounds.filter_mono (nhdsWithin_mono 0 hIoi_le)] with
        h hh hb
    simpa [smul_eq_mul] using (hb.2 hh).2

end BoundaryDiff

section InitialDiff

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd

/-- At every point `t : ℝ` where `s ↦ initPotential ρ₀ u₀ 0 s` is differentiable, its derivative
equals `∫ η in 0..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η`. -/
theorem hasDerivAt_initPotential_zero_space_of_differentiableAt {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s ↦ initPotential ρ₀ u₀ 0 s) t) :
    HasDerivAt (fun s ↦ initPotential ρ₀ u₀ 0 s)
      (∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) t := by
  set D := ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η
  set d := deriv (fun s ↦ initPotential ρ₀ u₀ 0 s) t
  have hd : HasDerivAt (fun s ↦ initPotential ρ₀ u₀ 0 s) d t := hdiff.hasDerivAt
  have hlim := hd.tendsto_slope_zero
  have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hFt := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t
  have hdiff_fun : ∀ h : ℝ,
      initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ 0 t) 0 (t + h) -
        initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ 0 t) 0 t = h * D := fun h ↦ by
    have hs := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy0 0 (t + h) t
    linarith [show (t + h - t) * D = h * D by ring]
  have hIoi_le : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ (hh : 0 < _) ↦ hh.ne'
  have hIio_le : Set.Iio (0 : ℝ) ⊆ {0}ᶜ := fun _ (hh : _ < 0) ↦ hh.ne
  have hd_le : d ≤ D := by
    refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono (0 : ℝ) hIoi_le)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hle_th := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy0 0 (t + h)
    rw [smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hh]; linarith [hdiff_fun h]
  have hD_le : D ≤ d := by
    refine ge_of_tendsto (hlim.mono_left (nhdsWithin_mono (0 : ℝ) hIio_le)) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    have hle_th := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy0 0 (t + h)
    rw [smul_eq_mul, inv_mul_eq_div, le_div_iff_of_neg hh]; linarith [hdiff_fun h]
  have heq : d = D := le_antisymm hd_le hD_le
  simpa [heq] using hd

/-- `t ↦ initPotential ρ₀ u₀ 0 t` is Lebesgue-a.e. differentiable on `(0, ∞)`. -/
theorem ae_differentiableAt_initPotential_zero_space :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      DifferentiableAt ℝ (fun s ↦ initPotential ρ₀ u₀ 0 s) t := by
  have h_ae_N : ∀ N : ℕ, ∀ᵐ t ∂volume,
      t ∈ Set.Ioo (0 : ℝ) (N + 1) →
        DifferentiableAt ℝ (fun s ↦ initPotential ρ₀ u₀ 0 s) t := by
    intro N
    rcases exists_lipschitzOnWith_initPotential_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      0 (N + 1 : ℝ) with ⟨K, hK⟩
    have hlip_t : LipschitzOnWith K (fun s : ℝ ↦ initPotential ρ₀ u₀ 0 s) (Set.Icc 0 (N + 1)) := by
      rw [lipschitzOnWith_iff_dist_le_mul] at hK ⊢
      intro s₁ hs₁ s₂ hs₂
      simpa using hK (0, s₁) ⟨⟨le_rfl, le_rfl⟩, hs₁⟩ (0, s₂) ⟨⟨le_rfl, le_rfl⟩, hs₂⟩
    rcases hlip_t.extend_real with ⟨g, hg_lip, hg_eq⟩
    filter_upwards [hg_lip.ae_differentiableAt_real] with t hdiff ht_mem
    have h_eq_nhds : (fun s ↦ initPotential ρ₀ u₀ 0 s) =ᶠ[𝓝 t] g := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      exact hg_eq ⟨hs.1.le, hs.2.le⟩
    exact h_eq_nhds.differentiableAt_iff.mpr hdiff
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [MeasureTheory.ae_all_iff.mpr h_ae_N] with t ht ht_pos
  obtain ⟨N, hN⟩ := exists_nat_gt t
  exact ht N ⟨ht_pos, by linarith⟩

end InitialDiff

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Unconditional boundary Oleinik entropy condition at `x = 0`: for Lebesgue-almost-every `t > 0`,
`u(·, t)` is either right-continuous at `x = 0` or satisfies `u(0⁺, t) < u(0, t)`. -/
theorem ae_boundary_entropy_condition :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ContinuousWithinAt (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (Set.Ici 0) 0 ∨
        ∃ uR, Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 uR) ∧
          uR < velocity ρ₀ u₀ ρ_b u_b 0 t := by
  let Z : Set ℝ :=
    {t ∈ Set.Ioi 0 | initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t}
  have hIso : Set.Countable {t ∈ Z | 𝓝[Z \ {t}] t = ⊥} :=
    countable_ofPred_isolated_within (s := Z)
  have hIso_null : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), t ∉ {t ∈ Z | 𝓝[Z \ {t}] t = ⊥} := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    simpa using (hIso.mono Set.inter_subset_left).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_tendsto_velocity_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd,
    ae_differentiableAt_initPotential_zero_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd,
    hIso_null] with t ht_pos htrace hdiff_F hnot_iso
  rcases lt_trichotomy (bdryPotential ρ_b u_b 0 t) (initPotential ρ₀ u₀ 0 t) with
    hlt_GF | heq_GF | hlt_FG
  · left
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, velocity_zero_of_bdry_lt hlt_GF]
    exact htrace hlt_GF
  · right
    have hF_deriv := hasDerivAt_initPotential_zero_space_of_differentiableAt hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hdiff_F
    have hG_deriv := hasDerivAt_bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
      hub_bdd ht_pos
    have hFG_deriv : HasDerivAt (fun s ↦ initPotential ρ₀ u₀ 0 s - bdryPotential ρ_b u_b 0 s)
        ((∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) +
          ∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) t :=
      by convert hF_deriv.sub hG_deriv using 1; ring
    have hacc : (𝓝[Z \ {t}] t).NeBot :=
      neBot_iff.mpr fun hbot ↦ hnot_iso ⟨⟨ht_pos, heq_GF.symm⟩, hbot⟩
    have hslope0 := hFG_deriv.tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ (hs : _ ∈ Z \ {t}) ↦ hs.2)
    have hslope_eq0 : Tendsto
        (slope (fun s ↦ initPotential ρ₀ u₀ 0 s - bdryPotential ρ_b u_b 0 s) t)
        (𝓝[Z \ {t}] t) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Z \ {t})
      have hs_eq : initPotential ρ₀ u₀ 0 s = bdryPotential ρ_b u_b 0 s := hs.1.2
      simp [slope_def_module, hs_eq, heq_GF]
    have hnum_zero : (∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η) +
        ∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2 = 0 :=
      tendsto_nhds_unique hslope0 hslope_eq0
    have hvel0 : velocity ρ₀ u₀ ρ_b u_b 0 t = 0 := by
      rw [velocity_zero_of_eq hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos
        heq_GF.symm]
      have hnum : (∫ η in (0 : ℝ)..t, ρ_b η * u_b η ^ 2) +
          ∫ η in (0 : ℝ)..yMax ρ₀ u₀ 0 t, u₀ η * ρ₀ η = 0 := by linarith
      rw [hnum, zero_div]
    have hy_pos : 0 < yMax ρ₀ u₀ 0 t := by
      refine lt_of_le_of_ne (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t) fun h0 ↦ ?_
      have hF0 : initPotential ρ₀ u₀ 0 t = 0 := by
        rw [← initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd 0 t, ← h0,
          initPotentialFun_zero]
      linarith [bdryPotential_zero_space_neg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        ht_pos]
    refine ⟨-yMax ρ₀ u₀ 0 t / t,
      tendsto_velocity_nhdsGT_zero_of_initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos heq_GF.symm.le, ?_⟩
    rw [hvel0]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy_pos) ht_pos
  · right
    obtain ⟨v, hv_neg, hv_lim⟩ := exists_neg_tendsto_velocity_nhdsGT_zero_of_lt hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos hlt_FG
    exact ⟨v, hv_lim, by rwa [velocity_zero_of_init_lt hlt_FG]⟩

/-- Combined Oleinik entropy theorem up to the boundary (`arXiv:2104.10537v1`, Section 5):
1. At every interior discontinuity `(x, t) ∈ (0, ∞)²`, `u(x⁺, t) < u(x⁻, t)` and
   `u(x⁺, t) < u(x, t)` hold unconditionally; additionally `u(x, t) < u(x⁻, t)` holds whenever
   `F(x, t) ≠ G(x, t)`, or `yMax(x, t) = 0`, or `tauMax(x, t) = 0`, or more generally whenever
   `F(x, t) = G(x, t) → G(τ*(x, t), 0, τ*(x, t)) < F(y*(x, t), 0, τ*(x, t))`.
2. At the boundary `x = 0`, for Lebesgue-almost-every `t > 0`, `u(·, t)` is either right-continuous
   at `x = 0` or satisfies `u(0⁺, t) < u(0, t)`. -/
theorem oleinik_entropy_up_to_boundary :
    (∀ x > 0, ∀ t > 0, ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x →
      velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t ∧
        velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t ∧
        ((initPotential ρ₀ u₀ x t = bdryPotential ρ_b u_b x t →
            bdryPotentialFun ρ_b u_b (tauMax ρ_b u_b x t) 0 (tauMax ρ_b u_b x t) <
              initPotentialFun ρ₀ u₀ (yMax ρ₀ u₀ x t) 0 (tauMax ρ_b u_b x t)) →
          velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t)) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ContinuousWithinAt (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (Set.Ici 0) 0 ∨
        ∃ uR, Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 uR) ∧
          uR < velocity ρ₀ u₀ ρ_b u_b 0 t) :=
  ⟨fun _ hx _ ht hdisc ↦
    ⟨velocityRightLim_lt_velocityLeftLim_of_not_continuousAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hdisc,
    velocityRightLim_lt_velocity_of_not_continuousAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hdisc,
    fun hcond ↦ (interior_entropy_condition_of_bdryPotentialFun_lt hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hdisc hcond).2⟩,
    ae_boundary_entropy_condition hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd⟩

end BoundaryEntropy

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete admissible non-vacuity witness demonstrating that both a strict two-sided interior
entropy shock `u(x⁺, t) < u(x, t) < u(x⁻, t)` and the strict boundary entropy jump
`u(0⁺, t) < u(0, t)` hold simultaneously on genuine piecewise-constant admissible data: take
`ρ₀ ≡ 1`, `u₀(η) = if η < 2 then -1/2 else -5/2`, `ρ_b ≡ 1`, `u_b ≡ 1/4` at `(x, t) = (1/2, 1)`,
where `F(1/2, 1) = -1/2 < -1/32 ≤ G(1/2, 1)` with `yMin = 1 < 3 = yMax` gives an interior shock
satisfying `u(1/2⁺, 1) < u(1/2, 1) < u(1/2⁻, 1)`, and `F(0, 1) ≤ -1/8 < -1/32 = G(0, 1)` yields
`u(0⁺, 1) < 0 = u(0, 1)`. -/
theorem exists_admissible_entropy_shock_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x t : ℝ),
      0 < x ∧ 0 < t ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) x ∧
      velocityRightLim ρ₀ u₀ ρ_b u_b x t < velocity ρ₀ u₀ ρ_b u_b x t ∧
      velocity ρ₀ u₀ ρ_b u_b x t < velocityLeftLim ρ₀ u₀ ρ_b u_b x t ∧
      ∃ uR, Tendsto (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z t) (𝓝[>] 0) (𝓝 uR) ∧
        uR < velocity ρ₀ u₀ ρ_b u_b 0 t := by
  let ρ₀ : ℝ → ℝ := fun _ ↦ 1
  let u₀ : ℝ → ℝ := fun η ↦ if η < 2 then -1 / 2 else -5 / 2
  let ρ_b : ℝ → ℝ := fun _ ↦ 1
  let u_b : ℝ → ℝ := fun _ ↦ 1 / 4
  have hρ₀_meas : Measurable ρ₀ := measurable_const
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hρ₀_pos : ∀ z ≥ 0, 0 < ρ₀ z := fun _ _ ↦ zero_lt_one
  have hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R) := fun _ _ ↦
    isBounded_image_of_abs_le 1 fun _ _ ↦ by norm_num [ρ₀]
  have hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0) :=
    isBounded_image_of_abs_le (5 / 2) fun _ _ ↦ by dsimp only [u₀]; split_ifs <;> norm_num
  have hρb_meas : Measurable ρ_b := measurable_const
  have hub_meas : Measurable u_b := measurable_const
  have hρb_pos : ∀ s ≥ 0, 0 < ρ_b s := fun _ _ ↦ zero_lt_one
  have hub_pos : ∀ s ≥ 0, 0 < u_b s := fun _ _ ↦ by norm_num [u_b]
  have hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R) := hρ₀_bdd
  have hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0) :=
    isBounded_image_of_abs_le (1 / 4) fun _ _ ↦ by norm_num [u_b]
  have hF_eval : ∀ y ≥ 0, initPotentialFun ρ₀ u₀ y (1 / 2) 1 =
      if y ≤ 2 then ((y - 1) ^ 2 - 1) / 2 else ((y - 3) ^ 2 - 1) / 2 := fun y hy ↦ by
    have hle2 : ∀ z ∈ Set.Icc (0 : ℝ) 2,
        initPotentialFun ρ₀ u₀ z (1 / 2) 1 = ((z - 1) ^ 2 - 1) / 2 := fun z hz ↦ by
      rw [initPotentialFun_apply, intervalIntegral.integral_of_le hz.1,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : Set.EqOn (fun η ↦ ((1 : ℝ) * u₀ η + η - 1 / 2) * ρ₀ η)
          (fun η ↦ (1 : ℝ) * η + (-1)) (Set.Ioo 0 z) := fun η hη ↦ by
        dsimp only [u₀, ρ₀]; rw [ite_eq_left (lt_of_lt_of_le hη.2 hz.2)]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hz.1, integral_affine_ce]
      ring
    split_ifs with hy2
    · exact hle2 y ⟨hy, hy2⟩
    · have hy_gt : 2 < y := not_le.mp hy2
      have hdiff := initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd
        (by norm_num : (0 : ℝ) ≤ 2) hy (1 / 2) 1
      have h2 : initPotentialFun ρ₀ u₀ 2 (1 / 2) 1 = 0 := by
        rw [hle2 2 ⟨by norm_num, le_rfl⟩]; norm_num
      have hcongr : Set.EqOn (fun η ↦ ((1 : ℝ) * u₀ η + η - 1 / 2) * ρ₀ η)
          (fun η ↦ (1 : ℝ) * η + (-3)) (Set.uIcc 2 y) := fun η hη ↦ by
        rw [Set.uIcc_of_le hy_gt.le] at hη
        dsimp only [u₀, ρ₀]; rw [ite_eq_right (not_lt.mpr hη.1)]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_affine_ce] at hdiff
      linarith
  have hf1 : initPotentialFun ρ₀ u₀ 1 (1 / 2) 1 = -1 / 2 := by
    rw [hF_eval 1 (by norm_num)]; norm_num
  have hf3 : initPotentialFun ρ₀ u₀ 3 (1 / 2) 1 = -1 / 2 := by
    rw [hF_eval 3 (by norm_num)]; norm_num
  have hF_min : initPotential ρ₀ u₀ (1 / 2) 1 = -1 / 2 := by
    refine IsLeast.csInf_eq ⟨⟨1, by norm_num, hf1⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [hF_eval y hy]
    split_ifs <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y - 3)]
  have hargF : initArgmin ρ₀ u₀ (1 / 2) 1 = {1, 3} := by
    ext y; simp only [mem_initArgmin_iff, hF_min, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
    · rw [hF_eval y hy] at heq
      split_ifs at heq
      · left; nlinarith [sq_nonneg (y - 1)]
      · right; nlinarith [sq_nonneg (y - 3)]
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, hf1⟩
      · exact ⟨by norm_num, hf3⟩
  have hy_lt : yMin ρ₀ u₀ (1 / 2) 1 < yMax ρ₀ u₀ (1 / 2) 1 := by
    have hy1 : yMin ρ₀ u₀ (1 / 2) 1 = 1 := by
      rw [yMin_def, hargF]; exact IsLeast.csInf_eq ⟨by simp, by rintro z (rfl | rfl) <;> norm_num⟩
    have hy3 : yMax ρ₀ u₀ (1 / 2) 1 = 3 := by
      rw [yMax_def, hargF]
      exact IsGreatest.csSup_eq ⟨by simp, by rintro z (rfl | rfl) <;> norm_num⟩
    rw [hy1, hy3]; norm_num
  have hG0 : bdryPotential ρ_b u_b 0 1 = -1 / 32 := by
    rw [bdryPotential_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd zero_le_one,
      bdryPotentialFun_apply]
    have hcongr : Set.EqOn (fun η ↦ (0 - u_b η * (1 - η)) * ρ_b η * u_b η)
        (fun η ↦ (1 / 16 : ℝ) * η + (-1 / 16)) (Set.uIcc 0 1) := fun η _ ↦ by
      dsimp only [ρ_b, u_b]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_affine_ce]; norm_num
  have hF0_val : initPotentialFun ρ₀ u₀ (1 / 2) 0 1 = -1 / 8 := by
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn (fun η ↦ ((1 : ℝ) * u₀ η + η - 0) * ρ₀ η)
        (fun η ↦ (1 : ℝ) * η + (-1 / 2)) (Set.Ioo 0 (1 / 2)) := fun η hη ↦ by
      dsimp only [u₀, ρ₀]; rw [ite_eq_left (lt_trans hη.2 (by norm_num))]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), integral_affine_ce]
    norm_num
  have hF0_lt : initPotential ρ₀ u₀ 0 1 < bdryPotential ρ_b u_b 0 1 := by
    have hle := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      (by norm_num : (0 : ℝ) ≤ 1 / 2) 0 1
    linarith
  have hFx_lt : initPotential ρ₀ u₀ (1 / 2) 1 < bdryPotential ρ_b u_b (1 / 2) 1 := by
    have hmono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      1 le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith
  have hdisc : ¬ ContinuousAt (fun z ↦ velocity ρ₀ u₀ ρ_b u_b z 1) (1 / 2) := by
    rw [not_continuousAt_velocity_space_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num) zero_lt_one]
    exact Or.inl ⟨hFx_lt, hy_lt⟩
  have hR := velocityRightLim_lt_velocity_of_not_continuousAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num) zero_lt_one hdisc
  have hL := velocity_lt_velocityLeftLim_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (by norm_num) zero_lt_one hFx_lt.ne hdisc
  obtain ⟨uR, huR_neg, huR_lim⟩ := exists_neg_tendsto_velocity_nhdsGT_zero_of_lt hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd zero_lt_one hF0_lt
  exact ⟨ρ₀, u₀, ρ_b, u_b, 1 / 2, 1, by norm_num, zero_lt_one, hρ₀_meas, hu₀_meas, hρ₀_pos,
    hρ₀_bdd, hu₀_bdd, hρb_meas, hub_meas, hρb_pos, hub_pos, hρb_bdd, hub_bdd, hdisc, hR, hL,
    uR, huR_lim, by rwa [velocity_zero_of_init_lt hF0_lt]⟩

end Witness

end Papers.arxiv_2104_10537

