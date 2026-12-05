module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Papers.arxiv_2104_11126.HomologousScale
public import Papers.arxiv_2104_11126.PolytropicODEBoundary

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Expanding Homologous Self-Gravitating Polytropic Elastic Balls

Formalization of Section 4.2 (`\label{homosec}`, equations `\label{deltahom}`–`\label{label}`,
boundary shear formula, and Theorem `\label{mainhomo}`) of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Polytropic homologous radial system**:
  - `IsHomologousPolyProfile`: maximal strongly regular solution of `\eqref{deltahom}`.
  - `polyBoundaryShear_homologous`: specialization `y_b = (1 - (β/4)((1+ν)/(1-ν)))^(1/β)`.
  - `bHat_poly_of_ne`, `homologous_radialODE_iff_eqdelta0pol`: explicit `\widehat{b}` formula
    `\eqref{abpol}` and equivalence between `\eqref{deltahom}` and `\eqref{eqdelta0pol}`.
  - `IsExpandingHomologousPolyBall`: continuously expanding homologous type A polytropic elastic
    ball on `[0, ∞)` with radius `R(t) = Z ω(t) → ∞`.
* **Theorem `\label{mainhomo}`**:
  - `homologous_maximal_finite_and_tendsto_zero`: for `α > 0`, `1 < β ≤ 4/3`, `θ > 0`, `δ₀c > 0`,
    the maximal solution satisfies `Z_max < ∞`, `0 < y₀(z) < 1` on `(0, Z_max)`, and
    `δ₀(z), y₀(z) → 0` as `z → Z_max⁻`.
  - `existsUnique_homologous_boundaryRadius`: existence and uniqueness of the first interior
    boundary radius `Z ∈ (0, Z_max)` with `y₀(Z) = y_b`.
  - `existsUnique_expandingHomologousPolyBall`: full existence, uniqueness, central density
    `ρ(t, 0) = K δ₀c / ω(t)³`, pressure inequality `p_rad ≤ p_tan`, and global expansion
    `R(t) → ∞` for `-1 < ν < 1/2`, `α > 0`, `1 < β ≤ 4/3`.
* **Source discrepancy counterexamples and non-vacuity**:
  - `mainhomo_central_density_cube_counterexample`: refutation of the printed `K δ₀c / ω(t)`
    formula in Theorem `\label{mainhomo}` against the true homologous scaling `K δ₀c / ω(t)³`.
  - `mainhomo_nu_half_beta_four_thirds_no_interior_zero`: at `ν = 1/2, β = 4/3`, `y_b = 0` and
    no interior radius `Z ∈ (0, Z_max)` satisfies `y₀(Z) = y_b`.
  - `mainhomo_nonvacuous`: concrete intended-domain instantiation at
    `(G, K, κ, ν, β, α, δ₀c) = (1, 1, 1, 1/4, 5/4, 1, 1)`.

## Source correspondence

* `Polytropic_prestressed12.tex` §4.2 (`\label{homosec}`, lines 1987–2047):
  - Equations `\label{deltahom}`, and boundary shear formula (line 2005) —
    `IsHomologousPolyProfile`, `polyBoundaryShear_homologous`,
    `homologous_radialODE_iff_eqdelta0pol`.
  - Theorem `\label{mainhomo}` (lines 2029–2047) — `homologous_maximal_finite_and_tendsto_zero`,
    `existsUnique_homologous_boundaryRadius`, `existsUnique_expandingHomologousPolyBall`.

## Formalization Notes

* In Theorem `\label{mainhomo}` (`Polytropic_prestressed12.tex`, line 2030), the central density
  is printed as `\rho(0, t) = \mathcal{K}\delta_0^c / \omega(t)` instead of
  `\mathcal{K}\delta_0^c / \omega(t)^3` (from `\eqref{homansatz2}`, line 1949); proved distinct
  for `t > 0` in `mainhomo_central_density_cube_counterexample`.
* In Theorem `\label{mainhomo}` (`Polytropic_prestressed12.tex`, lines 2029–2046), the parameter
  range `1 < \beta \le 4/3` with the standing Poisson ratio bound `-1 < \nu \le 1/2` admits
  `(\nu, \beta) = (1/2, 4/3)`, for which `y_\mathrm{b} = 0` and no interior zero
  `Z \in (0, Z_\mathrm{max})` exists (`mainhomo_nu_half_beta_four_thirds_no_interior_zero`).
  Requiring `-1 < \nu < 1/2` (or more generally `\beta < 4(1 - \nu)/(1 + \nu)`) guarantees
  `y_\mathrm{b} \in (0, 1)` as used in line 2046.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2104_11126

/-! ### 1. Polytropic Homologous Radial System and Equivalence with `\eqref{eqdelta0pol}` -/

section HomologousRadialSystem

/-- Maximal strongly regular solution of the homologous polytropic radial ODE `\eqref{deltahom}`
(`γ = 4/3`, `Polytropic_prestressed12.tex`, lines 1988–1995). -/
def IsHomologousPolyProfile (β θ α δ₀c : ℝ) (Z_max : WithTop ℝ) (δ₀ : ℝ → ℝ) : Prop :=
  IsMaximalPolyRadialSol (4 / 3) β θ α δ₀c Z_max δ₀

/-- Defining equation for `IsHomologousPolyProfile`. -/
theorem isHomologousPolyProfile_def (β θ α δ₀c : ℝ) (Z_max : WithTop ℝ) (δ₀ : ℝ → ℝ) :
    IsHomologousPolyProfile β θ α δ₀c Z_max δ₀ ↔
      IsMaximalPolyRadialSol (4 / 3) β θ α δ₀c Z_max δ₀ := Iff.rfl

/-- Homologous (`γ = 4/3`) boundary shear formula (`Polytropic_prestressed12.tex`, line 2005):
`y_b = (1 - (β / 4) ((1 + ν) / (1 - ν))) ^ (1 / β)`. -/
theorem polyBoundaryShear_homologous (ν β : ℝ) :
    polyBoundaryShear ν (4 / 3) β = (1 - (β / 4) * ((1 + ν) / (1 - ν))) ^ (1 / β) := by
  rw [polyBoundaryShear_def]; norm_num

/-- Parameter admissibility `polyAdmissible ν (4 / 3) β` for `-1 < ν ≤ 1 / 2` and
`1 < β ≤ 4 / 3`. -/
theorem polyAdmissible_homologous {ν β : ℝ} (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3) : polyAdmissible ν (4 / 3) β := by
  have h1ν : 0 < 1 + ν := by linarith
  have hbound : (4 : ℝ) / 3 ≤ 3 * ((1 - ν) / (1 + ν)) * (4 / 3) := by
    have h13 : (1 : ℝ) / 3 ≤ (1 - ν) / (1 + ν) := by rw [div_le_div_iff₀] <;> linarith
    nlinarith
  exact ⟨hν1, hν2, by norm_num, by linarith, hβ43.trans hbound⟩

/-- Positivity of `polyTheta G K κ ν` for `G, K, κ > 0` and `-1 < ν ≤ 1 / 2`. -/
theorem polyTheta_pos {G K κ ν : ℝ} (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ)
    (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) : 0 < polyTheta G K κ ν := by
  rw [polyTheta_def]
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma partialEta_polyPRad {κ ν γ β δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    partialEta (polyPRad κ ν γ β) δ η =
      3 * κ * ((1 - ν) / (β * (1 + ν))) *
        ((γ - β) * (δ / η) ^ β - γ * polyBoundaryShear ν γ β ^ β) * η ^ (γ - 1) := by
  set yb := polyBoundaryShear ν γ β
  have hηne := hη.ne'
  have hev : polyPRad κ ν γ β δ =ᶠ[𝓝 η]
      fun t ↦ κ * (3 * (1 - ν) / (β * (1 + ν)) *
        (δ ^ β * t ^ (γ - β) - yb ^ β * t ^ γ) - 1 / γ) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    rw [polyPRad_def]
    have hp : (δ / t) ^ β * t ^ γ = δ ^ β * t ^ (γ - β) := by
      rw [Real.div_rpow hδ.le ht.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg ht.le,
        ← Real.rpow_add ht, show -β + γ = γ - β by ring]
    rw [mul_assoc (3 * (1 - ν) / (β * (1 + ν))), sub_mul, hp]
  have hd1 : HasDerivAt (fun t ↦ δ ^ β * t ^ (γ - β))
      (δ ^ β * ((γ - β) * η ^ (γ - β - 1))) η :=
    (Real.hasDerivAt_rpow_const (Or.inl hηne)).const_mul (δ ^ β)
  have hd2 : HasDerivAt (fun t ↦ yb ^ β * t ^ γ) (yb ^ β * (γ * η ^ (γ - 1))) η :=
    (Real.hasDerivAt_rpow_const (Or.inl hηne)).const_mul (yb ^ β)
  have hder := ((((hd1.sub hd2).const_mul (3 * (1 - ν) / (β * (1 + ν)))).sub_const
    (1 / γ)).const_mul κ).congr_of_eventuallyEq hev
  rw [partialEta_eq_of_hasDerivAt hder]
  have hp : δ ^ β * η ^ (γ - β - 1) = (δ / η) ^ β * η ^ (γ - 1) := by
    rw [Real.div_rpow hδ.le hη.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hη.le,
      ← Real.rpow_add hη, show -β + (γ - 1) = γ - β - 1 by ring]
  have hrew : δ ^ β * ((γ - β) * η ^ (γ - β - 1)) = (γ - β) * (δ ^ β * η ^ (γ - β - 1)) := by ring
  rw [hrew, hp]; ring

/-- Off-diagonal shear coefficient `\widehat{b}` from `\eqref{abpol}`
(`Polytropic_prestressed12.tex`, line 1710). -/
theorem bHat_poly_of_ne {κ ν γ β δ η : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hη : 0 < η) (hne : δ ≠ η) :
    bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) δ η =
      9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) *
        (1 - δ / η)⁻¹ * polyB β (δ / η) * η ^ (γ - 1) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [h.2.1]
  have hγ : γ ≠ 0 := h.2.2.1.ne'
  have hβ : β ≠ 0 := h.2.2.2.1
  set y : ℝ := δ / η
  have hy_pos : 0 < y := div_pos hδ hη
  have hy_ne1 : y ≠ 1 := fun hy1 ↦ hne ((div_eq_one_iff_eq hη.ne').mp hy1)
  have h1my : 1 - y ≠ 0 := sub_ne_zero.mpr hy_ne1.symm
  rw [bHat_of_ne hne, mul_div_assoc, polyPTan_sub_polyPRad_div hη hne.symm,
    partialEta_polyPRad hδ hη, polyBoundaryShear_rpow_eq h]
  change 2 * (3 * κ * polyQ ν γ β y * η ^ (γ - 1)) +
      3 * (3 * κ * ((1 - ν) / (β * (1 + ν))) *
        ((γ - β) * y ^ β - γ * (1 - β / (3 * γ) * ((1 + ν) / (1 - ν)))) * η ^ (γ - 1)) =
    9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * (1 - y)⁻¹ * polyB β y * η ^ (γ - 1)
  by_cases h1 : β = 1
  · subst h1
    rw [polyQ_def, ite_eq_right hy_ne1, ite_eq_left rfl, polyB_def, ite_eq_left rfl, Real.rpow_one]
    field_simp; ring
  · have hβm1 : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [polyQ_def, ite_eq_right hy_ne1, ite_eq_right h1, polyB_def, ite_eq_right h1]
    have hy1b : y ^ (1 + β) = y * y ^ β := by rw [Real.rpow_add hy_pos, Real.rpow_one]
    rw [hy1b]; field_simp; ring

/-- Exact identity for the shear force term `\widehat{b}(δ, η) (η - δ) / z` on all `(δ, η) ∈
(0, ∞)²`, including the diagonal `δ = η`. -/
theorem bHat_poly_mul_sub_div {κ ν γ β δ η z : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hη : 0 < η) :
    bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) δ η * ((η - δ) / z) =
      9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * polyB β (δ / η) * η ^ γ / z := by
  by_cases hEq : δ = η
  · subst hEq; simp [div_self hδ.ne', polyB_one]
  · rw [bHat_poly_of_ne h hδ hη hEq]
    have hηne := hη.ne'
    have h1my : 1 - δ / η ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ hEq ((div_eq_one_iff_eq hηne).mp heq.symm))
    have hpow : η ^ (γ - 1) * η = η ^ γ := by
      rw [← Real.rpow_add_one hηne, sub_add_cancel]
    have hmul : (1 - δ / η)⁻¹ * (η - δ) = η := by field_simp
    calc 9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * (1 - δ / η)⁻¹ * polyB β (δ / η) * η ^ (γ - 1) *
          ((η - δ) / z)
        = 9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * polyB β (δ / η) *
            (η ^ (γ - 1) * ((1 - δ / η)⁻¹ * (η - δ))) / z := by ring
      _ = 9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * polyB β (δ / η) * η ^ γ / z := by
            rw [hmul, hpow]

/-- Equivalence between the separated momentum equation `\eqref{eqdelta0pol}` and the explicit
radial ODE `\eqref{deltahom}` for `γ = 4 / 3` (`Polytropic_prestressed12.tex`, lines 1974,
1990). -/
theorem homologous_radialODE_iff_eqdelta0pol {G K κ ν β α z δ η d : ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν (4 / 3) β) (hδ : 0 < δ) (hη : 0 < η) :
    (aHat (polyPRad κ ν (4 / 3) β) δ η * d =
      bHat (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) δ η * ((η - δ) / z) -
        (4 * Real.pi * G / 3) * K ^ 2 * z * δ * (η + α)) ↔
      d = polyRadialRHS (4 / 3) β (polyTheta G K κ ν) α z δ η := by
  have ha_pos : 0 < aHat (polyPRad κ ν (4 / 3) β) δ η := by
    rw [aHat_def]; exact partialDelta_polyPRad_pos hκ h hδ hη
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [h.2.1]
  have hκne := hκ.ne'
  have hβ := h.2.2.2.1
  have hy_pos : 0 < δ / η := div_pos hδ hη
  have ha_rhs : aHat (polyPRad κ ν (4 / 3) β) δ η *
      polyRadialRHS (4 / 3) β (polyTheta G K κ ν) α z δ η =
      bHat (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) δ η * ((η - δ) / z) -
        (4 * Real.pi * G / 3) * K ^ 2 * z * δ * (η + α) := by
    rw [aHat_def, partialDelta_polyPRad hβ hδ hη, polyRadialRHS_def,
      bHat_poly_mul_sub_div h hδ hη, polyTheta_def]
    have hy_cancel : (δ / η) ^ (β - 1) * (δ / η) ^ (1 - β) = 1 := by
      rw [← Real.rpow_add hy_pos, show β - 1 + (1 - β) = 0 by ring, Real.rpow_zero]
    have hη_pow1 : η ^ ((4 : ℝ) / 3 - 1) * η = η ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add_one hη.ne']; norm_num
    have hη_pow2 : η ^ ((4 : ℝ) / 3 - 1) * η ^ (1 - (4 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hη, show (4 : ℝ) / 3 - 1 + (1 - 4 / 3) = 0 by ring, Real.rpow_zero]
    calc 3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ ((4 : ℝ) / 3 - 1) *
          ((δ / η) ^ (1 - β) *
            (3 * (β - 4 / 3) / z * polyB β (δ / η) * η -
              4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν)) * z *
                η ^ (1 - (4 : ℝ) / 3) * δ * (η + α)))
        = 3 * κ * ((1 - ν) / (1 + ν)) * ((δ / η) ^ (β - 1) * (δ / η) ^ (1 - β)) *
            (3 * (β - 4 / 3) / z * polyB β (δ / η) * (η ^ ((4 : ℝ) / 3 - 1) * η) -
              4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν)) * z *
                (η ^ ((4 : ℝ) / 3 - 1) * η ^ (1 - (4 : ℝ) / 3)) * δ * (η + α)) := by ring
      _ = 3 * κ * ((1 - ν) / (1 + ν)) *
            (3 * (β - 4 / 3) / z * polyB β (δ / η) * η ^ ((4 : ℝ) / 3) -
              4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν)) * z * δ * (η + α)) := by
            rw [hy_cancel, mul_one, hη_pow1, hη_pow2, mul_one]
      _ = 9 * κ * ((1 - ν) / (1 + ν)) * (β - 4 / 3) * polyB β (δ / η) * η ^ ((4 : ℝ) / 3) / z -
            4 * Real.pi * G / 3 * K ^ 2 * z * δ * (η + α) := by field_simp; ring
  constructor
  · intro heq
    exact mul_left_cancel₀ ha_pos.ne' (heq.trans ha_rhs.symm)
  · intro hd
    rw [hd, ha_rhs]

/-- Continuously expanding homologous self-gravitating polytropic elastic ball of type A
(Section 4.2, Theorem `\label{mainhomo}`, `Polytropic_prestressed12.tex`, lines 1980–2047). -/
def IsExpandingHomologousPolyBall (G K κ ν β α δ₀c Z : ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  let ω := expandingScale ((4 * Real.pi * G / 3) * K * α)
  let R := fun t ↦ Z * ω t
  0 < Z ∧
  (∃ (Z_max : WithTop ℝ) (δ₀ : ℝ → ℝ),
    IsHomologousPolyProfile β (polyTheta G K κ ν) α δ₀c Z_max δ₀ ∧
    (Z : WithTop ℝ) < Z_max ∧ Z_max < ⊤ ∧
    ∀ t ≥ 0, ∀ r ≥ 0,
      rho t r = (if r ≤ R t then K * homologousDelta ω δ₀ t r else 0) ∧
      pRad t r = (if r ≤ R t then (ω t ^ 4)⁻¹ *
        polyFRad κ ν (4 / 3) β (δ₀ (r / ω t)) (avgDensityStatic δ₀ (r / ω t)) else 0) ∧
      pTan t r = (if r ≤ R t then (ω t ^ 4)⁻¹ *
        polyFTan κ ν (4 / 3) β (δ₀ (r / ω t)) (avgDensityStatic δ₀ (r / ω t)) else 0) ∧
      u t r = (if r ≤ R t then homologousU ω t r else 0)) ∧
  (∀ T > 0,
    IsStronglyRegularBallWith T R rho pRad pTan u ∧
    IsSelfGravitatingBall G T R rho pRad pTan u ∧
    IsElasticBallWith K (κ / (4 / 3)) T R rho pRad pTan u
      (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) ∧
    HasComovingVacuumBoundary T R pRad u) ∧
  Tendsto R atTop atTop

/-- Defining equation for `IsExpandingHomologousPolyBall`. -/
theorem isExpandingHomologousPolyBall_def (G K κ ν β α δ₀c Z : ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsExpandingHomologousPolyBall G K κ ν β α δ₀c Z rho pRad pTan u ↔
      let ω := expandingScale ((4 * Real.pi * G / 3) * K * α)
      let R := fun t ↦ Z * ω t
      0 < Z ∧
      (∃ (Z_max : WithTop ℝ) (δ₀ : ℝ → ℝ),
        IsHomologousPolyProfile β (polyTheta G K κ ν) α δ₀c Z_max δ₀ ∧
        (Z : WithTop ℝ) < Z_max ∧ Z_max < ⊤ ∧
        ∀ t ≥ 0, ∀ r ≥ 0,
          rho t r = (if r ≤ R t then K * homologousDelta ω δ₀ t r else 0) ∧
          pRad t r = (if r ≤ R t then (ω t ^ 4)⁻¹ *
            polyFRad κ ν (4 / 3) β (δ₀ (r / ω t)) (avgDensityStatic δ₀ (r / ω t)) else 0) ∧
          pTan t r = (if r ≤ R t then (ω t ^ 4)⁻¹ *
            polyFTan κ ν (4 / 3) β (δ₀ (r / ω t)) (avgDensityStatic δ₀ (r / ω t)) else 0) ∧
          u t r = (if r ≤ R t then homologousU ω t r else 0)) ∧
      (∀ T > 0,
        IsStronglyRegularBallWith T R rho pRad pTan u ∧
        IsSelfGravitatingBall G T R rho pRad pTan u ∧
        IsElasticBallWith K (κ / (4 / 3)) T R rho pRad pTan u
          (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) ∧
        HasComovingVacuumBoundary T R pRad u) ∧
      Tendsto R atTop atTop := Iff.rfl

end HomologousRadialSystem

/-! ### 2. Theorem `\label{mainhomo}` Part 1: Finite Maximal Radius and Zero Limit -/

section MainHomoRadialODE

/-- **Theorem `\label{mainhomo}` (Part 1)** (`Polytropic_prestressed12.tex`, lines 2029–2045):
for `α > 0`, `1 < β ≤ 4 / 3`, `θ > 0`, and `δ₀c > 0`, the maximal strongly regular solution
`(Z_max, δ₀)` of `\eqref{deltahom}` with `δ₀(0) = δ₀c` has finite maximal radius `Z_max = Z₀ < ∞`,
satisfies `0 < y₀(z) < 1` on `(0, Z₀)`, and obeys `δ₀(z) → 0`, `η₀(z) → η_Z > 0`, and
`y₀(z) → 0` as `z → Z₀⁻`. -/
theorem homologous_maximal_finite_and_tendsto_zero {β θ α δ₀c : ℝ} {Z_max : WithTop ℝ}
    {δ₀ : ℝ → ℝ} (hα : 0 < α) (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3) (hθ : 0 < θ) (hδ₀c : 0 < δ₀c)
    (hmax : IsHomologousPolyProfile β θ α δ₀c Z_max δ₀) :
    ∃ Z₀ > (0 : ℝ), Z_max = (Z₀ : WithTop ℝ) ∧
      (∀ z ∈ Set.Ioo 0 Z₀, 0 < δ₀ z / avgDensityStatic δ₀ z ∧
        δ₀ z / avgDensityStatic δ₀ z < 1) ∧
      Tendsto δ₀ (𝓝[<] Z₀) (𝓝 0) ∧
      (∃ η_Z > (0 : ℝ), Tendsto (avgDensityStatic δ₀) (𝓝[<] Z₀) (𝓝 η_Z)) ∧
      Tendsto (fun z ↦ δ₀ z / avgDensityStatic δ₀ z) (𝓝[<] Z₀) (𝓝 0) := by
  have hβ0 : β ≠ 0 := by linarith
  have hsol : IsPolyRadialSol (4 / 3) β θ α Z_max δ₀ := hmax.1.1
  let η₀ : ℝ → ℝ := avgDensityStatic δ₀
  have hmono := hsol.lt_avgDensityStatic_and_deriv_neg hβ0 hθ hα.le
  have hη_le : ∀ z ∈ staticInterval Z_max, η₀ z ≤ δ₀c := fun z hz ↦ by
    have hanti : AntitoneOn η₀ (Set.Icc 0 z) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 z)
        (hsol.continuousOn_avgDensityStatic.mono (icc_subset_staticInterval hz)) ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hsol.hasDerivAt_avgDensityStatic
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hz.2⟩
          ).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        exact fun s hs ↦ (hmono s
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hz.2⟩).2.le
    simpa [η₀, avgDensityStatic_zero, hmax.2.1] using hanti ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1
  let c : ℝ := θ * δ₀c ^ (β - 4 / 3)
  have hc_pos : 0 < c := mul_pos hθ (Real.rpow_pos_of_pos hδ₀c _)
  have hbound : ∀ z ∈ staticInterval Z_max,
      ((β - 1) * c * α / 2) * z ^ 2 < δ₀c ^ (β - 1) := fun z hz ↦ by
    let g : ℝ → ℝ := fun s ↦ (δ₀ s) ^ (β - 1) + ((β - 1) * c * α / 2) * s ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 z) :=
      ((hsol.2.1.mono (icc_subset_staticInterval hz)).rpow_const fun s hs ↦
        Or.inl (hsol.2.2.2.1 s (icc_subset_staticInterval hz hs)).ne').add
        (continuousOn_const.mul (continuousOn_id.pow 2))
    have hg_anti : AntitoneOn g (Set.Icc 0 z) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦
          (β - 1) * (δ₀ s) ^ (β - 2) * polyRadialRHS (4 / 3) β θ α s (δ₀ s) (η₀ s) +
            (β - 1) * c * α * s) (convex_Icc 0 z) hg_cont ?_ ?_
      · rw [interior_Icc]; intro s hs
        have hsO : s ∈ staticIntervalOpen Z_max :=
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hz.2⟩
        have hδs : 0 < δ₀ s := hsol.2.2.2.1 s (staticIntervalOpen_subset_staticInterval _ hsO)
        have h1 : HasDerivAt (fun x ↦ (δ₀ x) ^ (β - 1))
            ((β - 1) * (δ₀ s) ^ (β - 2) * polyRadialRHS (4 / 3) β θ α s (δ₀ s) (η₀ s)) s :=
          ((hsol.2.2.2.2 s hsO).rpow_const (Or.inl hδs.ne') (p := β - 1)).congr_deriv
            (by rw [show β - 1 - 1 = β - 2 by ring]; ring)
        have h2 : HasDerivAt (fun x ↦ ((β - 1) * c * α / 2) * x ^ 2) ((β - 1) * c * α * s) s :=
          ((hasDerivAt_pow 2 s).const_mul ((β - 1) * c * α / 2)).congr_deriv (by ring)
        exact (h1.fun_add h2).hasDerivWithinAt
      · rw [interior_Icc]; intro s hs
        have hsO : s ∈ staticIntervalOpen Z_max :=
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) hz.2⟩
        have hsI := staticIntervalOpen_subset_staticInterval Z_max hsO
        have hδs : 0 < δ₀ s := hsol.2.2.2.1 s hsI
        have hηs : 0 < η₀ s := hsol.avgDensityStatic_pos hsI
        have hy_lt : δ₀ s / η₀ s < 1 := (div_lt_one hηs).mpr (hmono s hsO).1
        have hy_pos : 0 < δ₀ s / η₀ s := div_pos hδs hηs
        have hterm1 : 3 * (β - 4 / 3) / s * polyB β (δ₀ s / η₀ s) * η₀ s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.1.le)
            (polyB_pos hβ0 hy_pos hy_lt.ne).le) hηs.le
        have hrhs_le : polyRadialRHS (4 / 3) β θ α s (δ₀ s) (η₀ s) ≤
            -((δ₀ s / η₀ s) ^ (1 - β) *
              (θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α))) := by
          rw [polyRadialRHS_def]
          have hsub : 3 * (β - 4 / 3) / s * polyB β (δ₀ s / η₀ s) * η₀ s -
              θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α) ≤
              -(θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α)) := by linarith
          simpa [mul_neg] using
            mul_le_mul_of_nonneg_left hsub (Real.rpow_pos_of_pos hy_pos _).le
        have hpow_simp : (δ₀ s) ^ (β - 2) * ((δ₀ s / η₀ s) ^ (1 - β) *
            (θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α))) =
            θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α) := by
          rw [Real.div_rpow hδs.le hηs.le, div_eq_mul_inv, ← Real.rpow_neg hηs.le]
          have hδp : (δ₀ s) ^ (β - 2) * (δ₀ s) ^ (1 - β) * δ₀ s = 1 := by
            rw [← Real.rpow_add hδs, show β - 2 + (1 - β) = -1 by ring,
              Real.rpow_neg_one, inv_mul_cancel₀ hδs.ne']
          have hηp : (η₀ s) ^ (-(1 - β)) * (η₀ s) ^ (1 - (4 : ℝ) / 3) = η₀ s ^ (β - 4 / 3) := by
            rw [← Real.rpow_add hηs]; congr 1; ring
          calc (δ₀ s) ^ (β - 2) * ((δ₀ s) ^ (1 - β) * (η₀ s) ^ (-(1 - β)) *
                (θ * s * (η₀ s) ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α)))
              = ((δ₀ s) ^ (β - 2) * (δ₀ s) ^ (1 - β) * δ₀ s) *
                ((η₀ s) ^ (-(1 - β)) * (η₀ s) ^ (1 - (4 : ℝ) / 3)) * θ * s * (η₀ s + α) := by ring
            _ = θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α) := by rw [hδp, hηp]; ring
        have hη_pow_ge : δ₀c ^ (β - 4 / 3) ≤ η₀ s ^ (β - 4 / 3) :=
          Real.rpow_le_rpow_of_nonpos hηs (hη_le s hsI) (by linarith)
        have hc_le : c * α * s ≤ θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α) := by
          have h1 : θ * s * δ₀c ^ (β - 4 / 3) * α ≤ θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α) := by
            have hδp := (Real.rpow_pos_of_pos hδ₀c (β - 4 / 3)).le
            have hsp := hs.1
            have hαle : α ≤ η₀ s + α := by linarith
            gcongr
          calc c * α * s = θ * s * δ₀c ^ (β - 4 / 3) * α := by dsimp [c]; ring
            _ ≤ θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α) := h1
        have hmul1 : (β - 1) * (δ₀ s) ^ (β - 2) * polyRadialRHS (4 / 3) β θ α s (δ₀ s) (η₀ s) ≤
            -((β - 1) * (θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α))) := by
          have hnn : 0 ≤ (β - 1) * (δ₀ s) ^ (β - 2) :=
            mul_nonneg (by linarith) (Real.rpow_pos_of_pos hδs _).le
          calc _ ≤ (β - 1) * (δ₀ s) ^ (β - 2) *
                (-((δ₀ s / η₀ s) ^ (1 - β) * (θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s *
                  (η₀ s + α)))) := mul_le_mul_of_nonneg_left hrhs_le hnn
            _ = -((β - 1) * ((δ₀ s) ^ (β - 2) * ((δ₀ s / η₀ s) ^ (1 - β) *
                (θ * s * η₀ s ^ (1 - (4 : ℝ) / 3) * δ₀ s * (η₀ s + α))))) := by ring
            _ = -((β - 1) * (θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α))) := by rw [hpow_simp]
        have hmul2 : (β - 1) * c * α * s ≤ (β - 1) * (θ * s * η₀ s ^ (β - 4 / 3) * (η₀ s + α)) := by
          have := mul_le_mul_of_nonneg_left hc_le (show 0 ≤ β - 1 by linarith)
          linarith
        linarith
    have hgz := hg_anti ⟨le_rfl, hz.1⟩ ⟨hz.1, le_rfl⟩ hz.1
    dsimp only [g] at hgz
    simp only [hmax.2.1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hgz
    have hpos : 0 < (δ₀ z) ^ (β - 1) := Real.rpow_pos_of_pos (hsol.2.2.2.1 z hz) _
    linarith
  have hne_top : Z_max ≠ ⊤ := by
    intro htop
    let B : ℝ := 2 * δ₀c ^ (β - 1) / ((β - 1) * c * α)
    have hB_pos : 0 < B := by
      have h1 : 0 < δ₀c ^ (β - 1) := Real.rpow_pos_of_pos hδ₀c _
      have h2 : 0 < β - 1 := by linarith
      positivity
    let z : ℝ := Real.sqrt B + 1
    have hz_mem : z ∈ staticInterval Z_max := by
      rw [htop, staticInterval_top]; exact add_nonneg (Real.sqrt_nonneg B) zero_le_one
    have hlt := hbound z hz_mem
    have hz_sq : B < z ^ 2 := by
      have hs := Real.sq_sqrt hB_pos.le
      nlinarith [Real.sqrt_nonneg B]
    have hcoeff : 0 < (β - 1) * c * α / 2 := by
      have hβm1 : 0 < β - 1 := by linarith
      positivity
    have hmul : ((β - 1) * c * α / 2) * B < ((β - 1) * c * α / 2) * z ^ 2 :=
      mul_lt_mul_of_pos_left hz_sq hcoeff
    have hsimp : ((β - 1) * c * α / 2) * B = δ₀c ^ (β - 1) := by
      dsimp only [B]
      have h1 : β - 1 ≠ 0 := by linarith
      field_simp
    linarith
  cases Z_max with
  | top => exact (hne_top rfl).elim
  | coe Z₀ =>
    have hZ₀_pos : 0 < Z₀ := WithTop.coe_pos.mp hsol.1
    obtain ⟨hδ_lim, hη_lim, hy_lim⟩ := hmax.tendsto_zero_of_lt_top hβ0 hθ hα.le
    refine ⟨Z₀, hZ₀_pos, rfl, fun z hz ↦ ?_, hδ_lim, hη_lim, hy_lim⟩
    have hzO : z ∈ staticIntervalOpen (Z₀ : WithTop ℝ) := by simpa using hz
    have hzI := staticIntervalOpen_subset_staticInterval _ hzO
    have hδz := hsol.2.2.2.1 z hzI
    have hηz := hsol.avgDensityStatic_pos hzI
    exact ⟨div_pos hδz hηz, (div_lt_one hηz).mpr (hmono z hzO).1⟩

end MainHomoRadialODE

/-! ### 3. Theorem `\label{mainhomo}` Part 2: Unique First Boundary Radius `Z ∈ (0, Z₀)` -/

section MainHomoBoundaryRadius

/-- **Theorem `\label{mainhomo}` (Part 2)** (`Polytropic_prestressed12.tex`, lines 2030, 2046):
when `0 < y_b < 1` (which holds whenever `-1 < ν ≤ 1 / 2`, `1 < β ≤ 4 / 3`, and
`β < 4 * ((1 - ν) / (1 + ν))`, in particular for all `-1 < ν < 1 / 2`), there exists a unique
first boundary radius `Z ∈ (0, Z₀)` such that `y₀(Z) = y_b` and `y_b < y₀(z)` for all
`z ∈ [0, Z)`. Moreover `F_rad(δ₀(z), η₀(z)) > 0` on `[0, Z)` and `F_rad(δ₀(Z), η₀(Z)) = 0`. -/
theorem existsUnique_homologous_boundaryRadius {ν β θ α δ₀c Z₀ : ℝ} {δ₀ : ℝ → ℝ}
    (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3)
    (hβlt : β < 4 * ((1 - ν) / (1 + ν))) (hα : 0 < α) (hθ : 0 < θ) (hδ₀c : 0 < δ₀c)
    (hmax : IsHomologousPolyProfile β θ α δ₀c (Z₀ : WithTop ℝ) δ₀) :
    ∃! Z : ℝ, Z ∈ Set.Ioo 0 Z₀ ∧
      δ₀ Z / avgDensityStatic δ₀ Z = polyBoundaryShear ν (4 / 3) β ∧
      (∀ z ∈ Set.Ico 0 Z, polyBoundaryShear ν (4 / 3) β < δ₀ z / avgDensityStatic δ₀ z) := by
  have hadm := polyAdmissible_homologous hν1 hν2 hβ1 hβ43
  set y_b : ℝ := polyBoundaryShear ν (4 / 3) β
  have hyb_mem := polyBoundaryShear_mem_Ico hadm
  have hyb_ne : y_b ≠ 0 := by
    intro h0
    have heq := (polyBoundaryShear_eq_zero_iff hadm).1 h0
    linarith
  have hyb_pos : 0 < y_b := lt_of_le_of_ne hyb_mem.1 hyb_ne.symm
  have hyb_lt1 : y_b < 1 := hyb_mem.2
  have hsol := hmax.1.1
  have hZ₀ : 0 < Z₀ := WithTop.coe_pos.mp hsol.1
  obtain ⟨Z₀', _, hZ_eq, _, _, _, hy_lim⟩ :=
    homologous_maximal_finite_and_tendsto_zero hα hβ1 hβ43 hθ hδ₀c hmax
  have hZ₀_eq : Z₀' = Z₀ := WithTop.coe_injective hZ_eq.symm
  rw [hZ₀_eq] at hy_lim
  let y₀ : ℝ → ℝ := fun z ↦ δ₀ z / avgDensityStatic δ₀ z
  have hy₀_cont : ContinuousOn y₀ (Set.Ico 0 Z₀) :=
    ContinuousOn.div (by simpa [staticInterval_coe] using hsol.2.1)
      (by simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic)
      fun z hz ↦ (hsol.avgDensityStatic_pos (by simpa [staticInterval_coe] using hz)).ne'
  have hy₀0 : y₀ 0 = 1 := by
    dsimp only [y₀]; rw [avgDensityStatic_zero, div_self hsol.pos_zero.ne']
  obtain ⟨z₁, hz₁_lt, hz₁_mem⟩ :=
    ((hy_lim.eventually (Iio_mem_nhds hyb_pos)).and (Ioo_mem_nhdsLT hZ₀)).exists
  let S : Set ℝ := {z ∈ Set.Icc 0 z₁ | y₀ z ≤ y_b}
  have hy₀_Icc : ContinuousOn y₀ (Set.Icc 0 z₁) :=
    hy₀_cont.mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hz₁_mem.2⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hy₀_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hz ↦ hz.1)
  obtain ⟨Z, hZS, hZmin⟩ := hS_comp.exists_isMinOn ⟨z₁, ⟨hz₁_mem.1.le, le_rfl⟩, hz₁_lt.le⟩
    continuousOn_id
  have hZ_pos : 0 < Z := lt_of_le_of_ne hZS.1.1 (fun h0 ↦ by
    have := hZS.2; rw [← h0, hy₀0] at this; linarith)
  have hZ_lt : Z < Z₀ := hZS.1.2.trans_lt hz₁_mem.2
  have hgt_left : ∀ z ∈ Set.Ico 0 Z, y_b < y₀ z := fun z hz ↦ by
    by_contra hle; push Not at hle
    have hmin : Z ≤ z := hZmin ⟨⟨hz.1, hz.2.le.trans hZS.1.2⟩, hle⟩
    linarith [hz.2]
  have hy₀Z_ge : y_b ≤ y₀ Z := by
    have hcontZ : ContinuousWithinAt y₀ (Set.Ioo 0 Z) Z :=
      (hy₀_cont.continuousAt (Ico_mem_nhds hZ_pos hZ_lt)).continuousWithinAt
    have hlim : Tendsto y₀ (𝓝[<] Z) (𝓝 (y₀ Z)) := by
      have hnhds : 𝓝[Set.Ioo 0 Z] Z = 𝓝[<] Z := by
        rw [← Set.Ioi_inter_Iio, Set.inter_comm,
          nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds hZ_pos))]
      rw [← hnhds]; exact hcontZ.tendsto
    exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hZ_pos)
      fun z hz ↦ (hgt_left z ⟨hz.1.le, hz.2⟩).le)
  have hy₀Z : y₀ Z = y_b := le_antisymm hZS.2 hy₀Z_ge
  refine ⟨Z, ⟨⟨hZ_pos, hZ_lt⟩, hy₀Z, hgt_left⟩, ?_⟩
  rintro Z' ⟨hZ'Ioo, hZ'eq, hZ'gt⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hgt_left Z' ⟨hZ'Ioo.1.le, hlt⟩, hZ'eq]
  · linarith [hZ'gt Z ⟨hZ_pos.le, hgt⟩, hy₀Z]

/-- Sign characterization of `polyFRad` on `[0, Z]` for the boundary radius `Z` from
`existsUnique_homologous_boundaryRadius`: `polyFRad > 0` on `[0, Z)` and `polyFRad = 0` at `Z`. -/
theorem homologous_polyFRad_pos_and_zero {κ ν β δ η : ℝ} (hκ : 0 < κ) (hν1 : -1 < ν)
    (hν2 : ν ≤ 1 / 2) (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3) (hδ : 0 < δ) (hη : 0 < η) :
    (0 < polyFRad κ ν (4 / 3) β δ η ↔ polyBoundaryShear ν (4 / 3) β < δ / η) ∧
    (polyFRad κ ν (4 / 3) β δ η = 0 ↔ δ / η = polyBoundaryShear ν (4 / 3) β) := by
  have hadm := polyAdmissible_homologous hν1 hν2 hβ1 hβ43
  have hyb_nn : 0 ≤ polyBoundaryShear ν (4 / 3) β := (polyBoundaryShear_mem_Ico hadm).1
  have h1ν : 0 < 1 + ν := by linarith
  have h1mν : 0 < 1 - ν := by linarith
  have hβpos : 0 < β := by linarith
  have hC : 0 < 3 * κ * ((1 - ν) / (1 + ν)) * (η ^ ((4 : ℝ) / 3) / β) := by
    have := Real.rpow_pos_of_pos hη (4 / 3); positivity
  have hrew : polyFRad κ ν (4 / 3) β δ η =
      (3 * κ * ((1 - ν) / (1 + ν)) * (η ^ ((4 : ℝ) / 3) / β)) *
        ((δ / η) ^ β - polyBoundaryShear ν (4 / 3) β ^ β) := by
    rw [polyFRad_eq]; ring
  rw [hrew]
  have hy_pos : 0 < δ / η := div_pos hδ hη
  constructor
  · rw [mul_pos_iff_of_pos_left hC, sub_pos, Real.rpow_lt_rpow_iff hyb_nn hy_pos.le hβpos]
  · rw [mul_eq_zero, or_iff_right hC.ne', sub_eq_zero,
      Real.rpow_left_inj hy_pos.le hyb_nn hβpos.ne']

end MainHomoBoundaryRadius

/-! ### 4. Theorem `\label{mainhomo}` Part 3: Expanding Homologous Polytropic Elastic Balls -/

section MainHomoTheorem

private lemma contDiffOn_avgDensityStatic_of_stronglyRegular {γ β θ α : ℝ} {Z₀ : ℝ}
    {δ₀ : ℝ → ℝ} (hβ : β ≠ 0) (hreg : IsStronglyRegularPolyRadialSol γ β θ α (Z₀ : WithTop ℝ) δ₀) :
    ContDiffOn ℝ 1 (avgDensityStatic δ₀) (Set.Ico 0 Z₀) ∧
      Tendsto (deriv (avgDensityStatic δ₀)) (𝓝[>] 0) (𝓝 0) := by
  let η₀ := avgDensityStatic δ₀
  have hsol := hreg.1
  have hZ₀ : 0 < Z₀ := WithTop.coe_pos.mp hsol.1
  have hη_cont : ContinuousOn η₀ (Set.Ico 0 Z₀) := by
    simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic
  have hη_der : ∀ z ∈ Set.Ioo 0 Z₀, HasDerivAt η₀ (-(3 / z) * (η₀ z - δ₀ z)) z := fun z hz ↦
    hsol.hasDerivAt_avgDensityStatic (by simpa [staticIntervalOpen_coe] using hz)
  have hη_div := (hsol.stronglyRegular_and_secondDeriv hβ).2.2.2.2
  have hid0 : Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hη'_zero : Tendsto (deriv η₀) (𝓝[>] 0) (𝓝 0) := by
    have hev : deriv η₀ =ᶠ[𝓝[>] 0] fun z ↦ z * (deriv η₀ z / z) :=
      eventually_of_mem self_mem_nhdsWithin fun z (hz : 0 < z) ↦ (mul_div_cancel₀ _ hz.ne').symm
    simpa using (hid0.mul hη_div).congr' hev.symm
  have hhd0 : HasDerivWithinAt η₀ 0 (Set.Ico 0 Z₀) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨d, hd, hcl⟩ := Metric.tendsto_nhdsWithin_nhds.mp hη'_zero ε hε
    refine ⟨min d Z₀, lt_min hd hZ₀, fun z hz hdist ↦ ?_⟩
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1.1 (Ne.symm hz.2)
    have hz_lt : z < Z₀ := hz.1.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope η₀ (deriv η₀) hz_pos
      (hη_cont.mono (Set.Icc_subset_Ico_right hz_lt))
      (fun s hs ↦ (hη_der s ⟨hs.1, hs.2.trans hz_lt⟩).deriv ▸ hη_der s ⟨hs.1, hs.2.trans hz_lt⟩)
    have hcd : dist c 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hdist
      exact hc.2.trans (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [sub_zero] at hslope
    rw [slope_def_field, sub_zero, ← hslope]
    exact hcl hc.1 hcd
  have hdw_open : ∀ z ∈ Set.Ioo 0 Z₀, derivWithin η₀ (Set.Ico 0 Z₀) z = deriv η₀ z := fun z hz ↦
    ((hη_der z hz).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 Z₀ z ⟨hz.1.le, hz.2⟩)).trans
      (hη_der z hz).deriv.symm
  have hC1 : ContDiffOn ℝ 1 η₀ (Set.Ico 0 Z₀) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 Z₀)).mpr
      ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
      · exact hhd0.differentiableWithinAt
      · exact (hη_der z ⟨hz_pos, hz.2⟩).differentiableAt.differentiableWithinAt
    · rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
      · refine (continuousWithinAt_zero_of_tendsto_nhdsGT (R := (Z₀ : WithTop ℝ)) ?_).mono
          (by rw [staticInterval_coe])
        rw [hhd0.derivWithin (uniqueDiffOn_Ico 0 Z₀ 0 ⟨le_rfl, hZ₀⟩)]
        refine hη'_zero.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hZ₀] with s hs
        exact (hdw_open s hs).symm
      · have hcont_expr : ContinuousOn (fun s ↦ -(3 / s) * (η₀ s - δ₀ s)) (Set.Ioo 0 Z₀) :=
          ((continuousOn_const.div continuousOn_id
              fun s (hs : s ∈ Set.Ioo 0 Z₀) ↦ hs.1.ne').neg).mul
            ((hη_cont.mono Set.Ioo_subset_Ico_self).sub
              (hsol.2.1.mono fun s (hs : s ∈ Set.Ioo 0 Z₀) ↦ by
                rw [staticInterval_coe]; exact ⟨hs.1.le, hs.2⟩))
        have hev : derivWithin η₀ (Set.Ico 0 Z₀) =ᶠ[𝓝 z] fun s ↦ -(3 / s) * (η₀ s - δ₀ s) := by
          filter_upwards [Ioo_mem_nhds hz_pos hz.2] with s hs
          rw [hdw_open s hs, (hη_der s hs).deriv]
        exact ((hcont_expr.continuousAt
          (Ioo_mem_nhds hz_pos hz.2)).congr hev.symm).continuousWithinAt
  exact ⟨hC1, hη'_zero⟩

private lemma tendsto_deriv_comp_polyF {f : ℝ → ℝ → ℝ} {δ₀ η₀ : ℝ → ℝ} {w Z₀ R_t : ℝ}
    (hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hw : 0 < w) (hR : 0 < R_t) (hRZ : R_t / w < Z₀)
    (hδ_cont : ContinuousOn δ₀ (Set.Ico 0 Z₀)) (hη_cont : ContinuousOn η₀ (Set.Ico 0 Z₀))
    (hδ_pos : ∀ z ∈ Set.Ico 0 Z₀, 0 < δ₀ z) (hη_pos : ∀ z ∈ Set.Ico 0 Z₀, 0 < η₀ z)
    (hδ_diff : ∀ z ∈ Set.Ioo 0 Z₀, DifferentiableAt ℝ δ₀ z)
    (hη_diff : ∀ z ∈ Set.Ioo 0 Z₀, DifferentiableAt ℝ η₀ z)
    (hδ'_zero : Tendsto (deriv δ₀) (𝓝[>] 0) (𝓝 0))
    (hη'_zero : Tendsto (deriv η₀) (𝓝[>] 0) (𝓝 0))
    {p : ℝ → ℝ}
    (hp_loc : ∀ r ∈ Set.Ioo 0 R_t, p =ᶠ[𝓝 r] fun s ↦ (w ^ 4)⁻¹ * f (δ₀ (s / w)) (η₀ (s / w))) :
    Tendsto (deriv p) (𝓝[>] 0) (𝓝 0) := by
  have hdiv_nhds : Tendsto (fun r : ℝ ↦ r / w) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).div_const w
  have hdiv0 : Tendsto (fun r : ℝ ↦ r / w) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_nhds
      (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ div_pos hr hw)
  have hZ₀ : 0 < Z₀ := (div_pos hR hw).trans hRZ
  have hdiv_ico : Tendsto (fun r : ℝ ↦ r / w) (𝓝[>] 0) (𝓝[Set.Ico 0 Z₀] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_nhds
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hR) fun r hr ↦
        ⟨(div_pos hr.1 hw).le, (div_lt_div_of_pos_right hr.2 hw).trans hRZ⟩)
  have hδ0_lim : Tendsto (fun r ↦ δ₀ (r / w)) (𝓝[>] 0) (𝓝 (δ₀ 0)) :=
    (hδ_cont 0 ⟨le_rfl, hZ₀⟩).tendsto.comp hdiv_ico
  have hη0_lim : Tendsto (fun r ↦ η₀ (r / w)) (𝓝[>] 0) (𝓝 (η₀ 0)) :=
    (hη_cont 0 ⟨le_rfl, hZ₀⟩).tendsto.comp hdiv_ico
  have hpd_c : ContinuousAt (Function.uncurry (partialDelta f)) (δ₀ 0, η₀ 0) :=
    (contDiffOn_partialDelta (n := 1) hf_c2).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hδ_pos 0 ⟨le_rfl, hZ₀⟩, hη_pos 0 ⟨le_rfl, hZ₀⟩⟩)
  have hpe_c : ContinuousAt (Function.uncurry (partialEta f)) (δ₀ 0, η₀ 0) :=
    (contDiffOn_partialEta (n := 1) hf_c2).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hδ_pos 0 ⟨le_rfl, hZ₀⟩, hη_pos 0 ⟨le_rfl, hZ₀⟩⟩)
  have hpair : Tendsto (fun r ↦ (δ₀ (r / w), η₀ (r / w))) (𝓝[>] 0) (𝓝 (δ₀ 0, η₀ 0)) :=
    hδ0_lim.prodMk_nhds hη0_lim
  have hlim_expr : Tendsto (fun r ↦ (w ^ 4)⁻¹ *
      ((deriv δ₀ (r / w) * w⁻¹) * partialDelta f (δ₀ (r / w)) (η₀ (r / w)) +
       (deriv η₀ (r / w) * w⁻¹) * partialEta f (δ₀ (r / w)) (η₀ (r / w)))) (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun r ↦ (deriv δ₀ (r / w) * w⁻¹) *
        partialDelta f (δ₀ (r / w)) (η₀ (r / w))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hδ'_zero.comp hdiv0).mul_const w⁻¹).mul (hpd_c.tendsto.comp hpair)
    have ht2 : Tendsto (fun r ↦ (deriv η₀ (r / w) * w⁻¹) *
        partialEta f (δ₀ (r / w)) (η₀ (r / w))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hη'_zero.comp hdiv0).mul_const w⁻¹).mul (hpe_c.tendsto.comp hpair)
    simpa using (ht1.add ht2).const_mul (w ^ 4)⁻¹
  refine hlim_expr.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hz : r / w ∈ Set.Ioo 0 Z₀ := ⟨div_pos hr.1 hw, (div_lt_div_of_pos_right hr.2 hw).trans hRZ⟩
  have hδz := hδ_pos (r / w) ⟨hz.1.le, hz.2⟩
  have hηz := hη_pos (r / w) ⟨hz.1.le, hz.2⟩
  have hf_diff : DifferentiableAt ℝ (Function.uncurry f) (δ₀ (r / w), η₀ (r / w)) :=
    (hf_c2.differentiableOn (by norm_num) (δ₀ (r / w), η₀ (r / w)) ⟨hδz, hηz⟩).differentiableAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hδz, hηz⟩)
  have hlin : HasDerivAt (fun s : ℝ ↦ s / w) w⁻¹ r := by
    simpa using (hasDerivAt_id' r).div_const w
  have hdδ : HasDerivAt (fun s ↦ δ₀ (s / w)) (deriv δ₀ (r / w) * w⁻¹) r := by
    simpa only [Function.comp_def] using (hδ_diff _ hz).hasDerivAt.comp r hlin
  have hdη : HasDerivAt (fun s ↦ η₀ (s / w)) (deriv η₀ (r / w) * w⁻¹) r := by
    simpa only [Function.comp_def] using (hη_diff _ hz).hasDerivAt.comp r hlin
  have hcomp : HasDerivAt (fun s ↦ f (δ₀ (s / w)) (η₀ (s / w)))
      ((deriv δ₀ (r / w) * w⁻¹) * partialDelta f (δ₀ (r / w)) (η₀ (r / w)) +
       (deriv η₀ (r / w) * w⁻¹) * partialEta f (δ₀ (r / w)) (η₀ (r / w))) r := by
    have hfull := hf_diff.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (δ₀ (s / w), η₀ (s / w))) r
      (HasDerivAt.prodMk hdδ hdη)
    refine hfull.congr_deriv ?_
    have hv : (deriv δ₀ (r / w) * w⁻¹, deriv η₀ (r / w) * w⁻¹) =
        (deriv δ₀ (r / w) * w⁻¹) • ((1 : ℝ), (0 : ℝ)) +
          (deriv η₀ (r / w) * w⁻¹) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialDelta_eq_fderiv hf_diff, ← partialEta_eq_fderiv hf_diff]
  rw [(hp_loc r hr).deriv_eq, (hcomp.const_mul (w ^ 4)⁻¹).deriv]

private def homoRho (K c Z : ℝ) (δ₀ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r ≤ Z * expandingScale c t then K * homologousDelta (expandingScale c) δ₀ t r else 0

private def homoPRad (κ ν β c Z : ℝ) (δ₀ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r ≤ Z * expandingScale c t then (expandingScale c t ^ 4)⁻¹ *
    polyFRad κ ν (4 / 3) β (δ₀ (r / expandingScale c t))
      (avgDensityStatic δ₀ (r / expandingScale c t)) else 0

private def homoPTan (κ ν β c Z : ℝ) (δ₀ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r ≤ Z * expandingScale c t then (expandingScale c t ^ 4)⁻¹ *
    polyFTan κ ν (4 / 3) β (δ₀ (r / expandingScale c t))
      (avgDensityStatic δ₀ (r / expandingScale c t)) else 0

private def homoU (c Z : ℝ) (t r : ℝ) : ℝ :=
  if r ≤ Z * expandingScale c t then homologousU (expandingScale c) t r else 0

private lemma homo_pRad_le_pTan {κ ν β θ α c Z Z₀ : ℝ} {δ₀ : ℝ → ℝ}
    (hκ : 0 < κ) (hadm : polyAdmissible ν (4 / 3) β)
    (hsol : IsPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hy_Ioo : ∀ z ∈ Set.Ioo 0 Z₀, 0 < δ₀ z / avgDensityStatic δ₀ z ∧
      δ₀ z / avgDensityStatic δ₀ z < 1)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀) :
    ∀ t ≥ 0, ∀ r ∈ Set.Icc 0 (Z * expandingScale c t),
      homoPRad κ ν β c Z δ₀ t r ≤ homoPTan κ ν β c Z δ₀ t r := fun t _ r hr ↦ by
  set ω := expandingScale c
  set η₀ := avgDensityStatic δ₀
  dsimp only [homoPRad, homoPTan]
  rw [ite_eq_left hr.2, ite_eq_left hr.2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (expandingScale_pos c t).le 4))
  set z := r / ω t
  have hzI : z ∈ staticInterval (Z₀ : WithTop ℝ) := by
    rw [staticInterval_coe]
    exact ⟨div_nonneg hr.1 (expandingScale_pos c t).le,
      ((div_le_iff₀ (expandingScale_pos c t)).mpr hr.2).trans_lt hZ_Ioo.2⟩
  have hδz := hsol.2.2.2.1 z hzI
  have hηz := hsol.avgDensityStatic_pos hzI
  have hy_le1 : δ₀ z / η₀ z ≤ 1 := by
    rcases eq_or_lt_of_le hzI.1 with h0 | hpos
    · rw [← h0]; dsimp only [η₀]; rw [avgDensityStatic_zero, div_self hsol.pos_zero.ne']
    · exact (hy_Ioo z ⟨hpos, WithTop.coe_lt_coe.mp hzI.2⟩).2.le
  rw [polyFRad_def, polyFTan_def, polyPTan_def]
  have hq := polyQ_nonneg_of_le_one hadm (div_pos hδz hηz) hy_le1
  have hηp := (Real.rpow_pos_of_pos hηz (4 / 3 : ℝ)).le
  have hdiff : 0 ≤ κ * (3 * (1 - δ₀ z / η₀ z) * polyQ ν (4 / 3) β (δ₀ z / η₀ z) *
      η₀ z ^ ((4 : ℝ) / 3)) :=
    mul_nonneg hκ.le (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy_le1))
      hq) hηp)
  linarith

private lemma contDiffOn_polyFRad (κ ν β : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (polyFRad κ ν (4 / 3) β)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ((contDiffOn_const (c := κ / (4 / 3))).add (contDiffOn_polyPRad κ ν (4 / 3) β)).congr
    fun p _ ↦ polyFRad_def κ ν (4 / 3) β p.1 p.2

private lemma contDiffOn_polyFTan {ν β : ℝ} (κ : ℝ) (h1ν : 1 + ν ≠ 0) (hβ0 : β ≠ 0) :
    ContDiffOn ℝ 2 (Function.uncurry (polyFTan κ ν (4 / 3) β)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
  ((contDiffOn_const (c := κ / (4 / 3))).add (contDiffOn_polyPTan h1ν hβ0)).congr
    fun p _ ↦ polyFTan_def κ ν (4 / 3) β p.1 p.2

private lemma homo_contDiffOn_polyF {f : ℝ → ℝ → ℝ} {β θ α c Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hβ0 : β ≠ 0) (hc_pos : 0 < c)
    (hreg : IsStronglyRegularPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀)
    (hf_c2 : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      if p.2 ≤ Z * expandingScale c p.1 then (expandingScale c p.1 ^ 4)⁻¹ *
        f (δ₀ (p.2 / expandingScale c p.1)) (avgDensityStatic δ₀ (p.2 / expandingScale c p.1))
      else 0) (ballRegionClosed T (fun t ↦ Z * expandingScale c t)) := by
  set ω := expandingScale c
  set η₀ := avgDensityStatic δ₀
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hsol := hreg.1
  have hω_c1 : ContDiff ℝ 1 ω := (contDiff_expandingScale hc_pos).of_le (by norm_num)
  have hω_fst : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ω p.1) (ballRegionClosed T R) :=
    (hω_c1.comp contDiff_fst).contDiffOn
  have hδ₀_c1 : ContDiffOn ℝ 1 δ₀ (Set.Ico 0 Z₀) := by simpa [staticInterval_coe] using hreg.2.1
  obtain ⟨hη₀_c1, _⟩ := contDiffOn_avgDensityStatic_of_stronglyRegular hβ0 hreg
  have hz_mem : ∀ {p : ℝ × ℝ}, p ∈ ballRegionClosed T R → p.2 / ω p.1 ∈ Set.Ico 0 Z₀ :=
    fun {p} hp ↦ ⟨div_nonneg hp.2.1 (expandingScale_pos c p.1).le,
      ((div_le_iff₀ (expandingScale_pos c p.1)).mpr hp.2.2).trans_lt hZ_Ioo.2⟩
  have hdiv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 / ω p.1) (ballRegionClosed T R) :=
    contDiffOn_snd.div hω_fst fun p _ ↦ (expandingScale_pos c p.1).ne'
  have hpair_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (δ₀ (p.2 / ω p.1), η₀ (p.2 / ω p.1)))
      (ballRegionClosed T R) :=
    (hδ₀_c1.comp hdiv_c1 fun _ hp ↦ hz_mem hp).prodMk (hη₀_c1.comp hdiv_c1 fun _ hp ↦ hz_mem hp)
  have hf_comp : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ f (δ₀ (p.2 / ω p.1)) (η₀ (p.2 / ω p.1))) (ballRegionClosed T R) :=
    (hf_c2.of_le (by norm_num)).comp hpair_c1 fun p hp ↦
      ⟨hsol.2.2.2.1 _ (by simpa [staticInterval_coe] using hz_mem hp),
       hsol.avgDensityStatic_pos (by simpa [staticInterval_coe] using hz_mem hp)⟩
  have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (ω p.1 ^ 4)⁻¹ *
      f (δ₀ (p.2 / ω p.1)) (η₀ (p.2 / ω p.1))) (ballRegionClosed T R) :=
    ((hω_fst.pow 4).inv fun p _ ↦ pow_ne_zero 4 (expandingScale_pos c p.1).ne').mul hf_comp
  exact h0.congr fun p hp ↦ by rw [ite_eq_left hp.2.2]

private lemma homo_contDiffOn_rho_u {K β θ α c Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hc_pos : 0 < c)
    (hreg : IsStronglyRegularPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀) :
    let R := fun t ↦ Z * expandingScale c t
    ContDiffOn ℝ 1 (Function.uncurry (homoRho K c Z δ₀)) (ballRegionClosed T R) ∧
    ContDiffOn ℝ 1 (Function.uncurry (homoU c Z)) (ballRegionClosed T R) := by
  dsimp only
  set ω := expandingScale c
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hω_c2 : ContDiff ℝ 2 ω := contDiff_expandingScale hc_pos
  have hω_c1 : ContDiff ℝ 1 ω := hω_c2.of_le (by norm_num)
  have hω'_c1 : ContDiff ℝ 1 (deriv ω) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hω_c2 |>.2.2
  have hω_fst : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ω p.1) (ballRegionClosed T R) :=
    (hω_c1.comp contDiff_fst).contDiffOn
  have hδ₀_c1 : ContDiffOn ℝ 1 δ₀ (Set.Ico 0 Z₀) := by simpa [staticInterval_coe] using hreg.2.1
  have hz_mem : ∀ {p : ℝ × ℝ}, p ∈ ballRegionClosed T R → p.2 / ω p.1 ∈ Set.Ico 0 Z₀ :=
    fun {p} hp ↦ ⟨div_nonneg hp.2.1 (expandingScale_pos c p.1).le,
      ((div_le_iff₀ (expandingScale_pos c p.1)).mpr hp.2.2).trans_lt hZ_Ioo.2⟩
  have hdiv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 / ω p.1) (ballRegionClosed T R) :=
    contDiffOn_snd.div hω_fst fun p _ ↦ (expandingScale_pos c p.1).ne'
  have hδ_comp_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ δ₀ (p.2 / ω p.1)) (ballRegionClosed T R) :=
    hδ₀_c1.comp hdiv_c1 fun _ hp ↦ hz_mem hp
  have hrho0_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ K * homologousDelta ω δ₀ p.1 p.2)
      (ballRegionClosed T R) :=
    ((contDiffOn_const (c := K)).mul (((hω_fst.pow 3).inv
      fun p _ ↦ pow_ne_zero 3 (expandingScale_pos c p.1).ne').mul hδ_comp_c1)).congr
      fun p _ ↦ by rw [homologousDelta_def, Pi.inv_apply]
  have hu0_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ homologousU ω p.1 p.2) (ballRegionClosed T R) :=
    (((hω'_c1.comp contDiff_fst).div (hω_c1.comp contDiff_fst)
      fun p ↦ (expandingScale_pos c p.1).ne').mul contDiff_snd).contDiffOn
  refine ⟨hrho0_c1.congr fun p hp ↦ ?_, hu0_c1.congr fun p hp ↦ ?_⟩
  · dsimp only [Function.uncurry, homoRho]; rw [ite_eq_left hp.2.2]
  · dsimp only [Function.uncurry, homoU]; rw [ite_eq_left hp.2.2]

private lemma homo_isStronglyRegularBallWith {K κ ν β θ α c Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3) (hc_pos : 0 < c) (hT : 0 < T)
    (hreg : IsStronglyRegularPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hy_Ioo : ∀ z ∈ Set.Ioo 0 Z₀, 0 < δ₀ z / avgDensityStatic δ₀ z ∧
      δ₀ z / avgDensityStatic δ₀ z < 1)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀)
    (hy_gt : ∀ z ∈ Set.Ico 0 Z, polyBoundaryShear ν (4 / 3) β < δ₀ z / avgDensityStatic δ₀ z) :
    IsStronglyRegularBallWith T (fun t ↦ Z * expandingScale c t)
      (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀) (homoPTan κ ν β c Z δ₀) (homoU c Z) := by
  have h1ν : 1 + ν ≠ 0 := by linarith
  have hβ0 : β ≠ 0 := by linarith
  have hadm := polyAdmissible_homologous hν1 hν2 hβ1 hβ43
  set ω := expandingScale c
  set η₀ := avgDensityStatic δ₀
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hsol := hreg.1
  have hω_c2 : ContDiff ℝ 2 ω := contDiff_expandingScale hc_pos
  have hω_c1 : ContDiff ℝ 1 ω := hω_c2.of_le (by norm_num)
  have hω'_c1 : ContDiff ℝ 1 (deriv ω) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hω_c2 |>.2.2
  obtain ⟨_, hη₀'_zero⟩ := contDiffOn_avgDensityStatic_of_stronglyRegular hβ0 hreg
  have hFRad_c2 := contDiffOn_polyFRad κ ν β
  have hFTan_c2 := contDiffOn_polyFTan κ h1ν hβ0
  obtain ⟨hrho_c1, hu_c1⟩ := homo_contDiffOn_rho_u (K := K) (T := T) hc_pos hreg hZ_Ioo
  have hpRad_c1 : ContDiffOn ℝ 1 (Function.uncurry (homoPRad κ ν β c Z δ₀))
      (ballRegionClosed T R) :=
    homo_contDiffOn_polyF hβ0 hc_pos hreg hZ_Ioo hFRad_c2
  have hpTan_c1 : ContDiffOn ℝ 1 (Function.uncurry (homoPTan κ ν β c Z δ₀))
      (ballRegionClosed T R) :=
    homo_contDiffOn_polyF hβ0 hc_pos hreg hZ_Ioo hFTan_c2
  have hp_le_tan := homo_pRad_le_pTan (c := c) hκ hadm hsol hy_Ioo hZ_Ioo
  have hsubO := ballRegionOpen_subset_ballRegionClosed T R
  refine ⟨hT, fun t _ ↦ mul_pos hZ_Ioo.1 (expandingScale_pos c t),
    (contDiff_const.mul hω_c1).contDiffOn, ?_,
    ⟨hrho_c1.continuousOn, hrho_c1.mono hsubO⟩, ⟨hpRad_c1.continuousOn, hpRad_c1.mono hsubO⟩,
    ⟨hpTan_c1.continuousOn, hpTan_c1.mono hsubO⟩, ⟨hu_c1.continuousOn, hu_c1.mono hsubO⟩,
    fun t _ r _ hr ↦ by simp [homoRho, homoPRad, homoPTan, homoU, R, ω, not_le.mpr hr],
    ?_, ?_, ?_⟩
  · intro t ht r hr
    have hz_Ico : r / ω t ∈ Set.Ico 0 Z :=
      ⟨div_nonneg hr.1 (expandingScale_pos c t).le, (div_lt_iff₀ (expandingScale_pos c t)).mpr hr.2⟩
    have hzI : r / ω t ∈ staticInterval (Z₀ : WithTop ℝ) := by
      rw [staticInterval_coe]; exact ⟨hz_Ico.1, hz_Ico.2.trans hZ_Ioo.2⟩
    have hδz := hsol.2.2.2.1 _ hzI
    have hηz := hsol.avgDensityStatic_pos hzI
    have hpr_pos : 0 < homoPRad κ ν β c Z δ₀ t r := by
      dsimp only [homoPRad]; rw [ite_eq_left hr.2.le]
      exact mul_pos (inv_pos.mpr (pow_pos (expandingScale_pos c t) 4))
        ((homologous_polyFRad_pos_and_zero hκ hν1 hν2 hβ1 hβ43 hδz hηz).1.mpr (hy_gt _ hz_Ico))
    refine ⟨?_, hpr_pos, lt_of_lt_of_le hpr_pos (hp_le_tan t ht.1 r ⟨hr.1, hr.2.le⟩)⟩
    dsimp only [homoRho]; rw [ite_eq_left hr.2.le, homologousDelta_def]
    exact mul_pos hK (mul_pos (inv_pos.mpr (pow_pos (expandingScale_pos c t) 3)) hδz)
  · intro t ht
    have hp_zero : ∀ τ ∈ Set.Icc 0 T,
        homoPRad κ ν β c Z δ₀ τ 0 = homoPTan κ ν β c Z δ₀ τ 0 := fun τ _ ↦ by
      have hRτ : 0 ≤ Z * ω τ := (mul_pos hZ_Ioo.1 (expandingScale_pos c τ)).le
      dsimp only [homoPRad, homoPTan]
      rw [ite_eq_left hRτ, ite_eq_left hRτ, zero_div, avgDensityStatic_zero, polyFRad_def,
        polyFTan_def, polyPTan_def, div_self hsol.pos_zero.ne', sub_self, mul_zero, zero_mul,
        zero_mul, mul_zero, add_zero]
    have hu_zero : ∀ τ ∈ Set.Icc 0 T, homoU c Z τ 0 = 0 := fun τ _ ↦ by
      dsimp only [homoU]
      rw [ite_eq_left (mul_pos hZ_Ioo.1 (expandingScale_pos c τ)).le, homologousU_zero_radius]
    refine ⟨hp_zero t ht, derivWithin_congr hp_zero (hp_zero t ht), hu_zero t ht, ?_⟩
    rw [derivWithin_congr hu_zero (hu_zero t ht),
      (hasDerivWithinAt_const t (Set.Icc 0 T) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hT t ht)]
  · intro t _
    have hRt : 0 < R t := mul_pos hZ_Ioo.1 (expandingScale_pos c t)
    have hwt := expandingScale_pos c t
    have hdiv0 : Tendsto (fun r : ℝ ↦ r / ω t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_id.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).div_const (ω t))
        (Filter.mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) ↦ div_pos hr hwt)
    have hρ_lim : Tendsto (deriv (homoRho K c Z δ₀ t)) (𝓝[>] 0) (𝓝 0) := by
      have hl : Tendsto (fun r ↦ K * (ω t ^ 4)⁻¹ * deriv δ₀ (r / ω t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hreg.2.2.comp hdiv0).const_mul (K * (ω t ^ 4)⁻¹)
      refine hl.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hRt] with r hr
      have hz : r / ω t ∈ Set.Ioo 0 Z₀ :=
        ⟨div_pos hr.1 hwt, ((div_lt_iff₀ hwt).mpr hr.2).trans hZ_Ioo.2⟩
      have hev : homoRho K c Z δ₀ t =ᶠ[𝓝 r] fun s ↦ K * ((ω t ^ 3)⁻¹ * δ₀ (s / ω t)) := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        rw [homoRho, ite_eq_left hs.2.le, homologousDelta_def]
      have hlin : HasDerivAt (fun s : ℝ ↦ s / ω t) (ω t)⁻¹ r := by
        simpa using (hasDerivAt_id' r).div_const (ω t)
      have hδd := (hsol.2.2.2.2 (r / ω t) (by simpa [staticIntervalOpen_coe] using hz)
        ).differentiableAt.hasDerivAt
      have hcomp : HasDerivAt (fun s ↦ K * ((ω t ^ 3)⁻¹ * δ₀ (s / ω t)))
          (K * ((ω t ^ 3)⁻¹ * (deriv δ₀ (r / ω t) * (ω t)⁻¹))) r :=
        (((hδd.comp r hlin : HasDerivAt (fun s ↦ δ₀ (s / ω t)) _ r).const_mul
          (ω t ^ 3)⁻¹).const_mul K)
      rw [hev.deriv_eq, hcomp.deriv]; field_simp [hwt.ne']
    have hRZ : R t / ω t < Z₀ := by
      dsimp only [R]; rw [mul_div_cancel_right₀ Z hwt.ne']; exact hZ_Ioo.2
    have hδ_diff : ∀ z ∈ Set.Ioo 0 Z₀, DifferentiableAt ℝ δ₀ z := fun z hz ↦
      (hsol.2.2.2.2 z (by simpa [staticIntervalOpen_coe] using hz)).differentiableAt
    have hη_diff : ∀ z ∈ Set.Ioo 0 Z₀, DifferentiableAt ℝ η₀ z := fun z hz ↦
      (hsol.hasDerivAt_avgDensityStatic (by simpa [staticIntervalOpen_coe] using hz)
        ).differentiableAt
    have hpr_lim := tendsto_deriv_comp_polyF hFRad_c2 hwt hRt hRZ
      (by simpa [staticInterval_coe] using hsol.2.1)
      (by simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic)
      (fun z hz ↦ hsol.2.2.2.1 z (by simpa [staticInterval_coe] using hz))
      (fun z hz ↦ hsol.avgDensityStatic_pos (by simpa [staticInterval_coe] using hz))
      hδ_diff hη_diff hreg.2.2 hη₀'_zero (p := homoPRad κ ν β c Z δ₀ t)
      (fun r hr ↦ by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        rw [homoPRad, ite_eq_left hs.2.le])
    have hpt_lim := tendsto_deriv_comp_polyF hFTan_c2 hwt hRt hRZ
      (by simpa [staticInterval_coe] using hsol.2.1)
      (by simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic)
      (fun z hz ↦ hsol.2.2.2.1 z (by simpa [staticInterval_coe] using hz))
      (fun z hz ↦ hsol.avgDensityStatic_pos (by simpa [staticInterval_coe] using hz))
      hδ_diff hη_diff hreg.2.2 hη₀'_zero (p := homoPTan κ ν β c Z δ₀ t)
      (fun r hr ↦ by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        rw [homoPTan, ite_eq_left hs.2.le])
    exact ⟨hρ_lim, hpr_lim, hpt_lim⟩
  · refine ⟨fun t ↦ deriv ω t / ω t,
      (hω'_c1.continuous.div hω_c1.continuous
        fun t ↦ (expandingScale_pos c t).ne').continuousOn,
      fun t _ ↦ ?_⟩
    have hRt : 0 < R t := mul_pos hZ_Ioo.1 (expandingScale_pos c t)
    refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hRt] with r hr
      have hev : homoU c Z t =ᶠ[𝓝 r] fun s ↦ (deriv ω t / ω t) * s := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
        rw [homoU, ite_eq_left hs.2.le, homologousU_def]
      rw [hev.deriv_eq, (((hasDerivAt_id' r).const_mul (deriv ω t / ω t)).congr_deriv
        (mul_one _)).deriv]
    · filter_upwards [Ioo_mem_nhdsGT hRt] with r hr
      dsimp only [homoU]
      rw [ite_eq_left hr.2.le, homologousU_def, mul_div_cancel_right₀ _ hr.1.ne']

private lemma homo_isElasticBallWith {K κ ν β θ α c Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hadm : polyAdmissible ν (4 / 3) β)
    (hsol : IsPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀)
    (hreg_ball : IsStronglyRegularBallWith T (fun t ↦ Z * expandingScale c t)
      (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀) (homoPTan κ ν β c Z δ₀) (homoU c Z)) :
    IsElasticBallWith K (κ / (4 / 3)) T (fun t ↦ Z * expandingScale c t)
      (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀) (homoPTan κ ν β c Z δ₀) (homoU c Z)
      (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) := by
  set ω := expandingScale c
  set η₀ := avgDensityStatic δ₀
  refine ⟨hK, by positivity, hreg_ball, ⟨κ, ν, isElasticConstitutive_poly hκ hadm⟩,
    fun t _ r hr ↦ ?_⟩
  have hwt := expandingScale_pos c t
  have hz_Ioo : r / ω t ∈ Set.Ioo 0 Z := ⟨div_pos hr.1 hwt, (div_lt_iff₀ hwt).mpr hr.2⟩
  have hzI : r / ω t ∈ staticInterval (Z₀ : WithTop ℝ) := by
    rw [staticInterval_coe]; exact ⟨hz_Ioo.1.le, hz_Ioo.2.trans hZ_Ioo.2⟩
  have havg : avgDensity K (homoRho K c Z δ₀) t r = (ω t ^ 3)⁻¹ * η₀ (r / ω t) := by
    rw [avgDensity_homologous (δ₀ := δ₀) hK hwt hr.1 (fun s hs ↦ by
      rw [homoRho, ite_eq_left (hs.2.trans hr.2.le)]),
      ← avgDensityStatic_of_pos δ₀ hz_Ioo.1]
  have hδ_eq : homoRho K c Z δ₀ t r / K = (ω t ^ 3)⁻¹ * δ₀ (r / ω t) := by
    rw [homoRho, ite_eq_left hr.2.le, homologousDelta_def, mul_div_cancel_left₀ _ hK.ne']
  have hηz := hsol.avgDensityStatic_pos hzI
  rw [hδ_eq, havg]
  refine ⟨?_, ?_⟩
  · dsimp only [homoPRad]
    rw [ite_eq_left hr.2.le, ← polyFRad_def, polyFRad_homologous_scaling hwt hηz]
  · dsimp only [homoPTan]
    rw [ite_eq_left hr.2.le, ← polyFTan_def, polyFTan_homologous_scaling hwt hηz]

private lemma homo_isSelfGravitatingBall {G K κ ν β α Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hα : 0 < α) (hT : 0 < T)
    (hadm : polyAdmissible ν (4 / 3) β)
    (hsol : IsPolyRadialSol (4 / 3) β (polyTheta G K κ ν) α (Z₀ : WithTop ℝ) δ₀)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀)
    (hel_ball : IsElasticBallWith K (κ / (4 / 3)) T
      (fun t ↦ Z * expandingScale ((4 * Real.pi * G / 3) * K * α) t)
      (homoRho K ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoPRad κ ν β ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoPTan κ ν β ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoU ((4 * Real.pi * G / 3) * K * α) Z)
      (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β)) :
    IsSelfGravitatingBall G T (fun t ↦ Z * expandingScale ((4 * Real.pi * G / 3) * K * α) t)
      (homoRho K ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoPRad κ ν β ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoPTan κ ν β ((4 * Real.pi * G / 3) * K * α) Z δ₀)
      (homoU ((4 * Real.pi * G / 3) * K * α) Z) := by
  set c : ℝ := (4 * Real.pi * G / 3) * K * α
  have hc_pos : 0 < c := by have := Real.pi_pos; positivity
  set ω := expandingScale c
  set η₀ := avgDensityStatic δ₀
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hβ0 : β ≠ 0 := hadm.2.2.2.1
  have hω_c1 : ContDiff ℝ 1 ω := (contDiff_expandingScale hc_pos).of_le (by norm_num)
  rw [isSelfGravitatingBall_def, isElasticBallWith_isBallMotionEq_iff hel_ball]
  have hsep := homologous_separated_of_scaleInv (G := G) (K := K) (T := T) (Z := Z) (α := α)
    (ω := ω) (δ₀ := δ₀) (η₀ := η₀) (pRadHat := polyPRad κ ν (4 / 3) β)
    (pTanHat := polyPTan κ ν (4 / 3) β) hK hT
    (fun t _ ↦ expandingScale_pos c t)
    (fun t _ ↦ (hasDerivAt_expandingScale hc_pos t).differentiableAt)
    (fun t _ ↦ (hasDerivAt_deriv_expandingScale hc_pos t).differentiableAt)
    (fun t _ ↦ expandingScale_ode hc_pos t)
    (hsol.2.1.mono fun z hz ↦ by rw [staticInterval_coe]; exact ⟨hz.1, hz.2.trans_lt hZ_Ioo.2⟩)
    (hsol.continuousOn_avgDensityStatic.mono fun z hz ↦ by
      rw [staticInterval_coe]; exact ⟨hz.1, hz.2.trans_lt hZ_Ioo.2⟩)
    (fun z hz ↦ hsol.2.2.2.1 z
      (by rw [staticInterval_coe]; exact ⟨hz.1.le, hz.2.trans hZ_Ioo.2⟩))
    (fun z hz ↦ hsol.avgDensityStatic_pos
      (by rw [staticInterval_coe]; exact ⟨hz.1.le, hz.2.trans hZ_Ioo.2⟩))
    (fun z hz ↦ (hsol.2.2.2.2 z
      (by rw [staticIntervalOpen_coe]; exact ⟨hz.1, hz.2.trans hZ_Ioo.2⟩)).differentiableAt)
    (fun _ hε _ hδ _ hη ↦ aHat_poly_scaleInv hβ0 hε hδ hη)
    (fun _ hε _ hδ _ hη ↦ bHat_poly_scaleInv hε hδ hη)
    (fun z hz ↦ by
      have hzO : z ∈ staticIntervalOpen (Z₀ : WithTop ℝ) := by
        rw [staticIntervalOpen_coe]; exact ⟨hz.1, hz.2.trans hZ_Ioo.2⟩
      exact (homologous_radialODE_iff_eqdelta0pol hκ hadm
        (hsol.2.2.2.1 z (staticIntervalOpen_subset_staticInterval _ hzO))
        (hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval _ hzO))).mpr
        (hsol.2.2.2.2 z hzO).deriv)
    (fun z hz ↦ hsol.hasDerivAt_avgDensityStatic
      (by rw [staticIntervalOpen_coe]; exact ⟨hz.1, hz.2.trans hZ_Ioo.2⟩))
  intro t ht r hr
  have hopen : IsOpen {τ : ℝ | r < R τ} := isOpen_lt continuous_const (continuous_const.mul
    hω_c1.continuous)
  have hnbhd : {τ : ℝ | r < R τ} ∈ 𝓝 t := hopen.mem_nhds hr.2
  have hρ_ev_t : (fun τ ↦ homoRho K c Z δ₀ τ r / K) =ᶠ[𝓝[Set.Icc 0 T] t]
      fun τ ↦ K * homologousDelta ω δ₀ τ r / K := by
    filter_upwards [nhdsWithin_le_nhds hnbhd] with τ hτ
    rw [homoRho, ite_eq_left hτ.le]
  have hu_ev_t : (fun τ ↦ homoU c Z τ r) =ᶠ[𝓝[Set.Icc 0 T] t] fun τ ↦ homologousU ω τ r := by
    filter_upwards [nhdsWithin_le_nhds hnbhd] with τ hτ
    rw [homoU, ite_eq_left hτ.le]
  have hρ_ev_r : (fun s ↦ homoRho K c Z δ₀ t s / K) =ᶠ[𝓝 r]
      fun s ↦ K * homologousDelta ω δ₀ t s / K := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    rw [homoRho, ite_eq_left hs.2.le]
  have hu_ev_r : homoU c Z t =ᶠ[𝓝 r] homologousU ω t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    rw [homoU, ite_eq_left hs.2.le]
  have hflux_ev : (fun s ↦ s ^ 2 * (homoRho K c Z δ₀ t s / K) * homoU c Z t s) =ᶠ[𝓝 r]
      fun s ↦ s ^ 2 * (K * homologousDelta ω δ₀ t s / K) * homologousU ω t s := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    rw [homoRho, homoU, ite_eq_left hs.2.le, ite_eq_left hs.2.le]
  have hmass_eq : enclosedMass (homoRho K c Z δ₀) t r =
      enclosedMass (fun τ s ↦ K * homologousDelta ω δ₀ τ s) t r := by
    rw [enclosedMass_def, enclosedMass_def]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1.le] at hs
    rw [homoRho, ite_eq_left (hs.2.trans hr.2.le)]
  have havg_eq : avgDensity K (homoRho K c Z δ₀) t r =
      avgDensity K (fun τ s ↦ K * homologousDelta ω δ₀ τ s) t r := by
    rw [avgDensity_def, avgDensity_def, hmass_eq]
  have hforce_eq : newtonianForce G (homoRho K c Z δ₀) t r =
      newtonianForce G (fun τ s ↦ K * homologousDelta ω δ₀ τ s) t r := by
    rw [newtonianForce_def, newtonianForce_def, hmass_eq]
  have hpt := hsep t ht r hr
  have hρ_pt : homoRho K c Z δ₀ t r = K * homologousDelta ω δ₀ t r := by
    rw [homoRho, ite_eq_left hr.2.le]
  have hu_pt : homoU c Z t r = homologousU ω t r := by
    rw [homoU, ite_eq_left hr.2.le]
  rw [hρ_ev_t.derivWithin_eq (by rw [hρ_pt]), hflux_ev.deriv_eq,
    hu_ev_t.derivWithin_eq hu_pt, hu_ev_r.deriv_eq, hρ_ev_r.deriv_eq,
    havg_eq, hforce_eq, hρ_pt, hu_pt]
  exact hpt

private lemma homo_hasComovingVacuumBoundary {κ ν β θ α c Z Z₀ T : ℝ} {δ₀ : ℝ → ℝ}
    (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2) (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3)
    (hc_pos : 0 < c) (hT : 0 < T)
    (hsol : IsPolyRadialSol (4 / 3) β θ α (Z₀ : WithTop ℝ) δ₀)
    (hZ_Ioo : Z ∈ Set.Ioo 0 Z₀)
    (hyZ : δ₀ Z / avgDensityStatic δ₀ Z = polyBoundaryShear ν (4 / 3) β) :
    HasComovingVacuumBoundary T (fun t ↦ Z * expandingScale c t)
      (homoPRad κ ν β c Z δ₀) (homoU c Z) := fun t ht ↦ by
  set ω := expandingScale c
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hwt := expandingScale_pos c t
  have hR_der : HasDerivAt R (Z * deriv ω t) t :=
    (hasDerivAt_expandingScale hc_pos t).deriv ▸ (hasDerivAt_expandingScale hc_pos t).const_mul Z
  refine ⟨?_, ?_⟩
  · dsimp only [homoU]
    rw [ite_eq_left le_rfl, homologousU_def,
      hR_der.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)]
    dsimp only [R, ω]; field_simp [hwt.ne']
  · dsimp only [homoPRad]
    rw [ite_eq_left le_rfl]
    have hdiv : R t / ω t = Z := mul_div_cancel_right₀ Z hwt.ne'
    rw [hdiv, (homologous_polyFRad_pos_and_zero hκ hν1 hν2 hβ1 hβ43
      (hsol.2.2.2.1 Z (by rw [staticInterval_coe]; exact ⟨hZ_Ioo.1.le, hZ_Ioo.2⟩))
      (hsol.avgDensityStatic_pos (by rw [staticInterval_coe]; exact ⟨hZ_Ioo.1.le, hZ_Ioo.2⟩))
      ).2.mpr hyZ, mul_zero]

/-- **Theorem `\label{mainhomo}`** (`Polytropic_prestressed12.tex`, lines 2029–2047):
for `G, K, κ > 0`, `-1 < ν ≤ 1 / 2`, `α > 0`, `1 < β ≤ 4 / 3`, `β < 4 * ((1 - ν) / (1 + ν))`
(excluding only the single zero-boundary-shear corner `(ν, β) = (1 / 2, 4 / 3)`), and `δ₀c > 0`,
there exists a unique continuously expanding homologous self-gravitating polytropic elastic ball of
type A `(Z, rho, pRad, pTan, u)` with radius `R(t) = Z ω(t)` (`ω = expandingScale ((4πG/3) K α)`),
central density `rho t 0 = K * δ₀c / ω(t) ^ 3`, and `pRad t r ≤ pTan t r` on `[0, R(t)]` for
every `t ≥ 0`. Moreover `R` is strictly increasing on `[0, ∞)` and tends to `+∞`. -/
theorem existsUnique_expandingHomologousPolyBall {G K κ ν β α δ₀c : ℝ}
    (hG : 0 < G) (hK : 0 < K) (hκ : 0 < κ) (hν1 : -1 < ν) (hν2 : ν ≤ 1 / 2)
    (hα : 0 < α) (hβ1 : 1 < β) (hβ43 : β ≤ 4 / 3) (hβlt : β < 4 * ((1 - ν) / (1 + ν)))
    (hδ₀c : 0 < δ₀c) :
    let ω := expandingScale ((4 * Real.pi * G / 3) * K * α)
    let R := fun Z t ↦ Z * ω t
    ∃ (Z : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsExpandingHomologousPolyBall G K κ ν β α δ₀c Z rho pRad pTan u ∧
      (∀ t ≥ 0, rho t 0 = K * δ₀c / ω t ^ 3) ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 (R Z t), pRad t r ≤ pTan t r) ∧
      StrictMonoOn (R Z) (Set.Ici 0) ∧
      (∀ (Z' : ℝ) (rho' pRad' pTan' u' : ℝ → ℝ → ℝ),
        IsExpandingHomologousPolyBall G K κ ν β α δ₀c Z' rho' pRad' pTan' u' →
        Z' = Z ∧ ∀ t ≥ 0, ∀ r ≥ 0,
          rho' t r = rho t r ∧ pRad' t r = pRad t r ∧ pTan' t r = pTan t r ∧ u' t r = u t r) := by
  dsimp only
  have hβ0 : β ≠ 0 := by linarith
  have hadm : polyAdmissible ν (4 / 3) β := polyAdmissible_homologous hν1 hν2 hβ1 hβ43
  have hθ_pos : 0 < polyTheta G K κ ν := polyTheta_pos hG hK hκ hν1 hν2
  set θ : ℝ := polyTheta G K κ ν
  set c : ℝ := (4 * Real.pi * G / 3) * K * α
  have hc_pos : 0 < c := by have := Real.pi_pos; positivity
  set ω : ℝ → ℝ := expandingScale c
  obtain ⟨Z_max, _, δ₀, hmax, huniq_ode⟩ :=
    existsUnique_maximalPolyRadialSol (γ := 4 / 3) (θ := θ) (α := α) hβ0 hδ₀c
  obtain ⟨Z₀, hZ₀_pos, hZmax_eq, hy_Ioo, _, _, _⟩ :=
    homologous_maximal_finite_and_tendsto_zero hα hβ1 hβ43 hθ_pos hδ₀c hmax
  subst hZmax_eq
  obtain ⟨Z, ⟨hZ_Ioo, hyZ, hy_gt⟩, hZ_uniq⟩ :=
    existsUnique_homologous_boundaryRadius hν1 hν2 hβ1 hβ43 hβlt hα hθ_pos hδ₀c hmax
  set η₀ : ℝ → ℝ := avgDensityStatic δ₀
  set R : ℝ → ℝ := fun t ↦ Z * ω t
  have hsol := hmax.1.1
  have hball_props : ∀ T > 0,
      IsStronglyRegularBallWith T R (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀)
        (homoPTan κ ν β c Z δ₀) (homoU c Z) ∧
      IsSelfGravitatingBall G T R (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀)
        (homoPTan κ ν β c Z δ₀) (homoU c Z) ∧
      IsElasticBallWith K (κ / (4 / 3)) T R (homoRho K c Z δ₀) (homoPRad κ ν β c Z δ₀)
        (homoPTan κ ν β c Z δ₀) (homoU c Z) (polyPRad κ ν (4 / 3) β) (polyPTan κ ν (4 / 3) β) ∧
      HasComovingVacuumBoundary T R (homoPRad κ ν β c Z δ₀) (homoU c Z) := fun T hT ↦ by
    have hreg_ball := homo_isStronglyRegularBallWith hK hκ hν1 hν2 hβ1 hβ43 hc_pos hT
      hmax.1 hy_Ioo hZ_Ioo hy_gt
    have hel_ball := homo_isElasticBallWith hK hκ hadm hsol hZ_Ioo hreg_ball
    have hsg_ball := homo_isSelfGravitatingBall hG hK hκ hα hT hadm hsol hZ_Ioo hel_ball
    have hbc := homo_hasComovingVacuumBoundary hκ hν1 hν2 hβ1 hβ43 hc_pos hT hsol hZ_Ioo hyZ
    exact ⟨hreg_ball, hsg_ball, hel_ball, hbc⟩
  have hR_tend : Tendsto R atTop atTop :=
    Filter.Tendsto.const_mul_atTop hZ_Ioo.1 (tendsto_expandingScale_atTop hc_pos)
  have hR_mono : StrictMonoOn R (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦
    mul_lt_mul_of_pos_left (strictMonoOn_expandingScale hc_pos ht₁ ht₂ hlt) hZ_Ioo.1
  refine ⟨Z, homoRho K c Z δ₀, homoPRad κ ν β c Z δ₀, homoPTan κ ν β c Z δ₀, homoU c Z,
    ⟨hZ_Ioo.1, ⟨(Z₀ : WithTop ℝ), δ₀, hmax, WithTop.coe_lt_coe.mpr hZ_Ioo.2, WithTop.coe_lt_top Z₀,
      fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩, hball_props, hR_tend⟩,
    fun t _ ↦ ?_, homo_pRad_le_pTan hκ hadm hsol hy_Ioo hZ_Ioo, hR_mono, ?_⟩
  · dsimp only [homoRho]
    rw [ite_eq_left (mul_pos hZ_Ioo.1 (expandingScale_pos c t)).le, homologousDelta_def, zero_div,
      hmax.2.1, div_eq_mul_inv]; ring
  · rintro Z' rho' pRad' pTan' u' ⟨hZ'_pos, ⟨Z_max', δ₀', hmax', hZ'_lt, _, hform'⟩, hprops', _⟩
    have hω_def : expandingScale ((4 * Real.pi * G / 3) * K * α) = ω := rfl
    simp only [hω_def] at hform' hprops'
    obtain ⟨hZmax_eq', hδ_eq'⟩ := huniq_ode Z_max' δ₀' hmax'
    subst hZmax_eq'
    have hZ'_lt_Z₀ : Z' < Z₀ := WithTop.coe_lt_coe.mp hZ'_lt
    have hη_eq' := avgDensityStatic_congr hδ_eq'
    obtain ⟨hreg1, _, _, hbc1⟩ := hprops' 1 zero_lt_one
    have hω0 : ω 0 = 1 := expandingScale_zero hc_pos
    have hZ'_gt : ∀ z ∈ Set.Ico 0 Z', polyBoundaryShear ν (4 / 3) β < δ₀ z / η₀ z := fun z hz ↦ by
      have hzI : z ∈ staticInterval (Z₀ : WithTop ℝ) := by
        rw [staticInterval_coe]; exact ⟨hz.1, hz.2.trans hZ'_lt_Z₀⟩
      have hpr := (hreg1.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ z ⟨hz.1, by simpa [hω0] using hz.2⟩).2.1
      rw [(hform' 0 le_rfl z hz.1).2.1, ite_eq_left (by simpa [hω0] using hz.2.le), hω0, one_pow,
        inv_one, one_mul, div_one, hδ_eq' hzI, hη_eq' hzI] at hpr
      exact (homologous_polyFRad_pos_and_zero hκ hν1 hν2 hβ1 hβ43
        (hsol.2.2.2.1 z hzI) (hsol.avgDensityStatic_pos hzI)).1.mp hpr
    have hZ'_eq_yb : δ₀ Z' / η₀ Z' = polyBoundaryShear ν (4 / 3) β := by
      have hZI : Z' ∈ staticInterval (Z₀ : WithTop ℝ) := by
        rw [staticInterval_coe]; exact ⟨hZ'_pos.le, hZ'_lt_Z₀⟩
      have hbc0 := (hbc1 0 ⟨le_rfl, zero_le_one⟩).2
      rw [(hform' 0 le_rfl (Z' * ω 0) (by rw [hω0, mul_one]; exact hZ'_pos.le)).2.1,
        ite_eq_left le_rfl, mul_div_cancel_right₀ Z' (expandingScale_pos c 0).ne', hω0, one_pow,
        inv_one, one_mul, hδ_eq' hZI, hη_eq' hZI] at hbc0
      exact (homologous_polyFRad_pos_and_zero hκ hν1 hν2 hβ1 hβ43
        (hsol.2.2.2.1 Z' hZI) (hsol.avgDensityStatic_pos hZI)).2.mp hbc0
    have hZZ' : Z' = Z := hZ_uniq Z' ⟨⟨hZ'_pos, hZ'_lt_Z₀⟩, hZ'_eq_yb, hZ'_gt⟩
    subst hZZ'
    refine ⟨rfl, fun t ht r hr ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hform' t ht r hr
    rw [h1, h2, h3, h4]
    by_cases hle : r ≤ R t
    · have hzI : r / ω t ∈ staticInterval (Z₀ : WithTop ℝ) := by
        rw [staticInterval_coe]
        exact ⟨div_nonneg hr (expandingScale_pos c t).le,
          ((div_le_iff₀ (expandingScale_pos c t)).mpr hle).trans_lt hZ_Ioo.2⟩
      dsimp only [R] at hle
      simp only [homoRho, homoPRad, homoPTan, homoU, ω, hle, ↓reduceIte,
        homologousDelta_def, hδ_eq' hzI, hη_eq' hzI, and_self]
    · dsimp only [R] at hle
      simp only [homoRho, homoPRad, homoPTan, homoU, ω, hle, ↓reduceIte, and_self]

end MainHomoTheorem

/-! ### 5. Source Discrepancy Counterexamples and Non-Vacuity Witness -/

section ErrataAndNonVacuity

/-- **Intended-domain non-vacuity of Theorem `\label{mainhomo}`**: concrete instantiation at
`(G, K, κ, ν, β, α, δ₀c) = (1, 1, 1, 1/4, 5/4, 1, 1)` producing an expanding homologous
self-gravitating polytropic elastic ball of type A with `p_rad ≤ p_tan`. -/
theorem mainhomo_nonvacuous :
    let ω := expandingScale ((4 * Real.pi * 1 / 3) * 1 * 1)
    ∃ (Z : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsExpandingHomologousPolyBall 1 1 1 (1 / 4) (5 / 4) 1 1 Z rho pRad pTan u ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 (Z * ω t), pRad t r ≤ pTan t r) := by
  dsimp only
  obtain ⟨Z, rho, pRad, pTan, u, hball, _, hle, _, _⟩ :=
    existsUnique_expandingHomologousPolyBall (G := 1) (K := 1) (κ := 1) (ν := 1 / 4)
      (β := 5 / 4) (α := 1) (δ₀c := 1) zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  exact ⟨Z, rho, pRad, pTan, u, hball, hle⟩

/-- **Boundary-segment non-vacuity of Theorem `\label{mainhomo}`** at `ν = 1 / 2`,
`β = 5 / 4 < 4 / 3`: confirms the sharp hypothesis `ν ≤ 1 / 2` and
`β < 4 * ((1 - ν) / (1 + ν))` covers the full valid segment `{ν = 1 / 2, 1 < β < 4 / 3}`. -/
theorem mainhomo_nu_half_nonvacuous :
    let ω := expandingScale ((4 * Real.pi * 1 / 3) * 1 * 1)
    ∃ (Z : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsExpandingHomologousPolyBall 1 1 1 (1 / 2) (5 / 4) 1 1 Z rho pRad pTan u ∧
      (∀ t ≥ 0, ∀ r ∈ Set.Icc 0 (Z * ω t), pRad t r ≤ pTan t r) := by
  dsimp only
  obtain ⟨Z, rho, pRad, pTan, u, hball, _, hle, _, _⟩ :=
    existsUnique_expandingHomologousPolyBall (G := 1) (K := 1) (κ := 1) (ν := 1 / 2)
      (β := 5 / 4) (α := 1) (δ₀c := 1) zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) le_rfl zero_lt_one (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  exact ⟨Z, rho, pRad, pTan, u, hball, hle⟩

/-- **Source erratum counterexample 1** (`Polytropic_prestressed12.tex`, Theorem `\label{mainhomo}`,
line 2030): the central density of every expanding homologous ball satisfies
`ρ(t, 0) = K δ₀c / ω(t)³`, which differs strictly from the printed formula `K δ₀c / ω(t)` at
every `t > 0` (since `ω(t) > 1`). -/
theorem mainhomo_central_density_cube_counterexample :
    let ω := expandingScale ((4 * Real.pi * 1 / 3) * 1 * 1)
    ∃ (Z : ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ),
      IsExpandingHomologousPolyBall 1 1 1 (1 / 4) (5 / 4) 1 1 Z rho pRad pTan u ∧
      ∀ t > 0, rho t 0 = 1 * 1 / ω t ^ 3 ∧ rho t 0 ≠ 1 * 1 / ω t := by
  dsimp only
  obtain ⟨Z, rho, pRad, pTan, u, hball, hcent, _, _, _⟩ :=
    existsUnique_expandingHomologousPolyBall (G := 1) (K := 1) (κ := 1) (ν := 1 / 4)
      (β := 5 / 4) (α := 1) (δ₀c := 1) zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one
  refine ⟨Z, rho, pRad, pTan, u, hball, fun t ht ↦ ⟨hcent t ht.le, fun heq ↦ ?_⟩⟩
  rw [hcent t ht.le] at heq
  have hc : 0 < (4 * Real.pi * 1 / 3) * 1 * 1 := by have := Real.pi_pos; positivity
  set w : ℝ := expandingScale ((4 * Real.pi * 1 / 3) * 1 * 1) t
  have hw1 : 1 < w := one_lt_expandingScale hc ht.ne'
  have hwpos : 0 < w := by linarith
  have hsq : w ^ 2 = 1 := by field_simp [hwpos.ne'] at heq; linarith
  nlinarith

/-- **Source erratum counterexample 2** (`Polytropic_prestressed12.tex`, Theorem `\label{mainhomo}`,
lines 2029–2046): at `ν = 1 / 2` and `β = 4 / 3` (permitted by `-1 < ν ≤ 1 / 2` and
`1 < β ≤ 4 / 3`), the boundary shear satisfies `y_b = 0`, so the maximal solution `(Z₀, δ₀)` of
`\eqref{deltahom}` has NO interior zero `Z ∈ (0, Z₀)` solving `y₀(Z) = y_b`. -/
theorem mainhomo_nu_half_beta_four_thirds_no_interior_zero {θ α δ₀c : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) (hδ₀c : 0 < δ₀c) :
    polyAdmissible (1 / 2) (4 / 3) (4 / 3) ∧
    polyBoundaryShear (1 / 2) (4 / 3) (4 / 3) = 0 ∧
    ∃ Z₀ > (0 : ℝ), ∃ δ₀ : ℝ → ℝ,
      IsHomologousPolyProfile (4 / 3) θ α δ₀c (Z₀ : WithTop ℝ) δ₀ ∧
      ∀ z ∈ Set.Ioo 0 Z₀,
        δ₀ z / avgDensityStatic δ₀ z ≠ polyBoundaryShear (1 / 2) (4 / 3) (4 / 3) := by
  have hadm : polyAdmissible (1 / 2) (4 / 3) (4 / 3) :=
    polyAdmissible_homologous (by norm_num) le_rfl (by norm_num) le_rfl
  have hyb0 : polyBoundaryShear (1 / 2) (4 / 3) (4 / 3) = 0 := by
    rw [polyBoundaryShear_homologous]; norm_num
  obtain ⟨Z_max, _, δ₀, hmax, _⟩ :=
    existsUnique_maximalPolyRadialSol (γ := 4 / 3) (β := 4 / 3) (θ := θ) (α := α)
      (by norm_num) hδ₀c
  obtain ⟨Z₀, hZ₀_pos, hZeq, hy_Ioo, _, _, _⟩ :=
    homologous_maximal_finite_and_tendsto_zero hα (by norm_num) le_rfl hθ hδ₀c hmax
  subst hZeq
  refine ⟨hadm, hyb0, Z₀, hZ₀_pos, δ₀, hmax, fun z hz ↦ ?_⟩
  rw [hyb0]; exact (hy_Ioo z hz).1.ne'

end ErrataAndNonVacuity

end Papers.arxiv_2104_11126
