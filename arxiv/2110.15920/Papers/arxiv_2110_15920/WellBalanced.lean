module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_15920.AtmosFluxDefs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hydrostatic Well-Balancedness for the Isothermal Atmosphere (`arXiv:2110.15920v2`)

Continuous hydrostatic balance reduction, analytic isothermal atmosphere, spatially constant
entropy variables, two-point auxiliary identities, vanishing of the Chandrashekar–Renac EC flux and
Winters matrix-dissipation surface flux, and semi-discrete entropy-projected DG well-balancedness
from Appendix B of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 2411–2504).

## Main declarations

- `Papers.arxiv_2110_15920`: `isAtmosEulerAt_stationary_vertical_iff`, `isothermalPressure`,
  `isothermalDensity`, `isothermalPressure_eq_isothermalDensity_mul`, `isothermalAtmosState`,
  `isothermalAtmosState_mem_admissible`, `isothermalAtmosState_mem_statePosAdmissible`,
  `hasDerivAt_isothermalPressure`, `isAtmosEulerAt_isothermal`, `atmosInvTemp_isothermal`,
  `erratum_isothermal_invTemp_factor_two`, `isothermalEntropyVars`,
  `atmosEntropyVars_isothermal_eq_const`, `atmosConsOfEntropyVars_isothermalEntropyVars`,
  `atmosPressureStar_isothermal`, `erratum_isothermal_pstar_factor_two`, `atmosRhoHat_isothermal`,
  `atmosRhoHat_mul_jump_phi_isothermal`, `atmosRhoHat_isothermal_eq_neg_jump_div`,
  `atmosECFlux_isothermal_decomp`, `isothermal_momentum_balance_cancel`,
  `atmosECFlux_isothermal_eq_zero`, `atmosNormalECFlux_isothermal_eq_zero`,
  `atmosMatrixDissFlux_isothermal_eq_zero`, `atmosSource_isothermal_eq_zero`,
  `qTilde_isothermal_of_const_mode`, `fluctDGRHS_isothermal_eq_zero`,
  `witness_isothermal_wellBalanced_nonvacuity`.

## Source correspondence (`blesdg.tex`, ll. 2411–2504)

- App. B: Eq. (B.1) (ll. 2429–2435): `isAtmosEulerAt_stationary_vertical_iff`;
  Eqs. (B.2a–b) (ll. 2436–2447): `isothermalPressure`, `isothermalDensity`,
  `isothermalPressure_eq_isothermalDensity_mul`, `isothermalAtmosState`,
  `isothermalAtmosState_mem_admissible`, `isothermalAtmosState_mem_statePosAdmissible`,
  `hasDerivAt_isothermalPressure`, `isAtmosEulerAt_isothermal`; Eq. (B.3) (ll. 2449–2475):
  `atmosECFlux_isothermal_decomp`; ll. 2476–2478: `atmosInvTemp_isothermal`,
  `erratum_isothermal_invTemp_factor_two`, `isothermalEntropyVars`,
  `atmosEntropyVars_isothermal_eq_const`, `atmosConsOfEntropyVars_isothermalEntropyVars`;
  ll. 2480–2485 (`p*` and `ρ̂`): `atmosPressureStar_isothermal`,
  `erratum_isothermal_pstar_factor_two`, `atmosRhoHat_isothermal`; ll. 2486–2495 (`{{ρ}}_log`):
  `atmosRhoHat_mul_jump_phi_isothermal`, `atmosRhoHat_isothermal_eq_neg_jump_div`; ll. 2496–2504
  (hydrostatic cancellation and well-balancedness): `isothermal_momentum_balance_cancel`,
  `atmosECFlux_isothermal_eq_zero`, `atmosNormalECFlux_isothermal_eq_zero`,
  `atmosMatrixDissFlux_isothermal_eq_zero`, `atmosSource_isothermal_eq_zero`,
  `qTilde_isothermal_of_const_mode`, `fluctDGRHS_isothermal_eq_zero`.

## Formalization notes

- **Factor-of-2 discrepancy in intermediate isothermal `b` and `p*` (App. B, ll. 2477, 2482,
  2500–2501)**: Under `p = ρ R_d T_0`, `b = ρ / (2 p) = 1 / (2 R_d T_0)`
  (`atmosInvTemp_isothermal`), whereas l. 2477 writes `1 / R_d T_0`
  (`erratum_isothermal_invTemp_factor_two`); hence `p* = {{ρ}} / (2 {{b}}) = R_d T_0 {{ρ}}`
  (`atmosPressureStar_isothermal`), whereas ll. 2482 and 2500 write `(R_d T_0 / 2) {{ρ}}`
  (`erratum_isothermal_pstar_factor_two`). A compensating omission of `1 / 2` in `{{ρ}}` at
  ll. 2500–2501 restores `R_d T_0 ρ⁻ - p⁻ = 0`, so `(p* + 2⁻¹ ρ̂ [[φ]]) - p⁻ = R_d T_0 {{ρ}} -
  (R_d T_0 / 2) [[ρ]] - p⁻ = 0` holds identically (`isothermal_momentum_balance_cancel`).
-/

public section

namespace Papers.arxiv_2110_15920

open NumericalAnalysis.SummationByParts
open scoped Matrix

noncomputable section

/-! ### 1. Continuous Hydrostatic Reduction and Analytic Isothermal Atmosphere -/

section ContinuousHydrostatic

private lemma fderiv_comp_proj2 {f : ℝ → ℝ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (x 2))
    (i : Fin 3) : fderiv ℝ (fun y : Fin 3 → ℝ ↦ f (y 2)) x (Pi.single i 1) =
      if i = 2 then deriv f (x 2) else 0 := by
  let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hcomp := hf.hasDerivAt.hasFDerivAt.comp x π₂.hasFDerivAt
  change (fderiv ℝ (f ∘ π₂) x) (Pi.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]; fin_cases i <;> simp [π₂]

/-- Stationary vertical reduction of the 3D rotating gravitating atmospheric Euler equations: for
any time-independent profile `q : ℝ → Fin 5 → ℝ` depending only on `x 2` with `0 < q (x 2) 0`,
zero momentum `∀ z i, q z (momIdx i) = 0`, and differentiability at `x 2`, under linear vertical
geopotential `y ↦ g * y 2` and arbitrary rotation `ω`, the PDE reduces to `p'(x 2) = -ρ(x 2) g`. -/
theorem isAtmosEulerAt_stationary_vertical_iff {γ g : ℝ} (ω : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {q : ℝ → Fin 5 → ℝ} {x : Fin 3 → ℝ} (t : ℝ) (hρ : 0 < q (x 2) 0)
    (hmom : ∀ z (i : Fin 3), q z (momIdx i) = 0) (hq : DifferentiableAt ℝ q (x 2)) :
    IsAtmosEulerAt γ (fun y ↦ g * y 2) ω (fun y _ ↦ q (y 2)) x t 0 ↔
      deriv (fun z ↦ atmosPressure γ (g * z) (q z)) (x 2) = -q (x 2) 0 * g := by
  let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hqx : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ q (y 2)) x := hq.comp x π₂.differentiableAt
  have hφ_fd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ g * y 2) (g • π₂) x := π₂.hasFDerivAt.const_mul g
  have hp_diff : DifferentiableAt ℝ (fun z ↦ atmosPressure γ (g * z) (q z)) (x 2) := by
    rw [show (fun z ↦ atmosPressure γ (g * z) (q z)) =
        fun z ↦ atmosPressure γ ((fun y : Fin 3 → ℝ ↦ g * y 2) (![0, 0, z])) (q z) from
      funext fun _ ↦ by simp]
    refine differentiableAt_atmosPressure_comp (φ := fun y : Fin 3 → ℝ ↦ g * y 2) hq ?_ hρ
      (π₂.differentiableAt.const_mul g)
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_id
  have hcor (i : Fin 3) : atmosCoriolis (ω x) (atmosVelocity (q (x 2))) i = 0 := by
    simp [atmosCoriolis_apply, hmom]
  have hmom_f (k : Fin 3) : (fun y : Fin 3 → ℝ ↦ atmosMomentum (q (y 2)) k) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [atmosMomentum_apply, hmom (y 2) k]
  have hconv_f (i k : Fin 3) :
      (fun y : Fin 3 → ℝ ↦ atmosMomentum (q (y 2)) i * atmosVelocity (q (y 2)) k) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [atmosMomentum_apply, hmom (y 2) i, zero_mul]
  have hene_f (k : Fin 3) : (fun y : Fin 3 → ℝ ↦ atmosVelocity (q (y 2)) k *
      (atmosTotalEnergy (q (y 2)) + atmosPressure γ (g * y 2) (q (y 2)))) = fun _ ↦ 0 :=
    funext fun y ↦ by rw [atmosVelocity_apply, hmom (y 2) k, zero_div, zero_mul]
  rw [isAtmosEulerAt_iff]; constructor
  · rintro ⟨_, _, _, _, _, hm, _⟩
    have hm2 := hm 2; simp_rw [hconv_f] at hm2
    rw [hcor 2, hφ_fd.fderiv, fderiv_comp_proj2 hp_diff 2] at hm2; simp [π₂] at hm2; linarith
  · intro hderiv
    refine ⟨hρ, hasDerivAt_const t (q (x 2)), hqx, hφ_fd.differentiableAt,
      by simp_rw [hmom_f]; simp, fun i ↦ ?_, by simp_rw [hene_f]; simp⟩
    simp_rw [hconv_f]; rw [hcor i, hφ_fd.fderiv, fderiv_comp_proj2 hp_diff i]
    fin_cases i <;> simp [π₂, hderiv]

/-- Analytic hydrostatic pressure profile `p(r) = p_0 exp(-g r / (R_d T_0))` of an isothermal
atmosphere with reference pressure `p0` at `r = 0`, gravity `g`, gas constant `Rd`, and `T0`. -/
def isothermalPressure (p0 g Rd T0 r : ℝ) : ℝ := p0 * Real.exp (-g * r / (Rd * T0))
theorem isothermalPressure_def (p0 g Rd T0 r : ℝ) :
    isothermalPressure p0 g Rd T0 r = p0 * Real.exp (-g * r / (Rd * T0)) := by rfl
@[simp, grind =] theorem isothermalPressure_zero_alt (p0 g Rd T0 : ℝ) :
    isothermalPressure p0 g Rd T0 0 = p0 := by simp [isothermalPressure_def]

/-- Positivity of `isothermalPressure` for `0 < p0`. -/
theorem isothermalPressure_pos {p0 : ℝ} (hp0 : 0 < p0) (g Rd T0 r : ℝ) :
    0 < isothermalPressure p0 g Rd T0 r := mul_pos hp0 (Real.exp_pos _)

/-- Analytic hydrostatic density profile `ρ(r) = (p_0 / (R_d T_0)) exp(-g r / (R_d T_0))` of an
isothermal atmosphere. -/
def isothermalDensity (p0 g Rd T0 r : ℝ) : ℝ := (p0 / (Rd * T0)) * Real.exp (-g * r / (Rd * T0))
theorem isothermalDensity_def (p0 g Rd T0 r : ℝ) :
    isothermalDensity p0 g Rd T0 r = (p0 / (Rd * T0)) * Real.exp (-g * r / (Rd * T0)) := by rfl

/-- Positivity of `isothermalDensity` for `0 < p0`, `0 < Rd`, and `0 < T0`. -/
theorem isothermalDensity_pos {p0 Rd T0 : ℝ} (hp0 : 0 < p0) (hRd : 0 < Rd) (hT0 : 0 < T0)
    (g r : ℝ) : 0 < isothermalDensity p0 g Rd T0 r :=
  mul_pos (div_pos hp0 (mul_pos hRd hT0)) (Real.exp_pos _)

/-- Ideal gas law `p(r) = ρ(r) R_d T_0` relating `isothermalPressure` and `isothermalDensity`. -/
theorem isothermalPressure_eq_isothermalDensity_mul {Rd T0 : ℝ} (hRd : Rd ≠ 0) (hT0 : T0 ≠ 0)
    (p0 g r : ℝ) :
    isothermalPressure p0 g Rd T0 r = isothermalDensity p0 g Rd T0 r * (Rd * T0) := by
  rw [isothermalPressure_def, isothermalDensity_def]; field_simp [hRd, hT0]

/-- Analytic 5-component conservative state `(ρ, 0, 0, 0, p / (γ - 1) + ρ g r)ᵀ` of the stationary
isothermal hydrostatic atmosphere at altitude `r`. -/
def isothermalAtmosState (γ p0 g Rd T0 r : ℝ) : Fin 5 → ℝ :=
  ![isothermalDensity p0 g Rd T0 r, 0, 0, 0,
    isothermalPressure p0 g Rd T0 r / (γ - 1) + isothermalDensity p0 g Rd T0 r * (g * r)]
theorem isothermalAtmosState_def (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r = ![isothermalDensity p0 g Rd T0 r, 0, 0, 0,
      isothermalPressure p0 g Rd T0 r / (γ - 1) +
        isothermalDensity p0 g Rd T0 r * (g * r)] := by rfl
@[simp, grind =] theorem isothermalAtmosState_zero (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r 0 = isothermalDensity p0 g Rd T0 r := by rfl
@[simp, grind =] theorem isothermalAtmosState_one (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r 1 = 0 := by rfl
@[simp, grind =] theorem isothermalAtmosState_two (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r 2 = 0 := by rfl
@[simp, grind =] theorem isothermalAtmosState_three (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r 3 = 0 := by rfl
@[simp, grind =] theorem isothermalAtmosState_momIdx (γ p0 g Rd T0 r : ℝ) (i : Fin 3) :
    isothermalAtmosState γ p0 g Rd T0 r (momIdx i) = 0 := by fin_cases i <;> rfl
@[simp, grind =] theorem isothermalAtmosState_four (γ p0 g Rd T0 r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r 4 = isothermalPressure p0 g Rd T0 r / (γ - 1) +
      isothermalDensity p0 g Rd T0 r * (g * r) := by rfl
@[simp, grind =] theorem atmosMomentum_isothermalAtmosState (γ p0 g Rd T0 r : ℝ) :
    atmosMomentum (isothermalAtmosState γ p0 g Rd T0 r) = 0 := by ext i; simp
@[simp, grind =] theorem atmosVelocity_isothermalAtmosState (γ p0 g Rd T0 r : ℝ) :
    atmosVelocity (isothermalAtmosState γ p0 g Rd T0 r) = 0 := by ext i; simp
@[simp, grind =] theorem atmosPressure_isothermalAtmosState {γ : ℝ} (hγ : γ ≠ 1)
    (p0 g Rd T0 r : ℝ) : atmosPressure γ (g * r) (isothermalAtmosState γ p0 g Rd T0 r) =
      isothermalPressure p0 g Rd T0 r := by
  rw [atmosPressure_def]
  simp only [isothermalAtmosState_four, isothermalAtmosState_zero, isothermalAtmosState_momIdx,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
    zero_div, sub_zero, add_sub_cancel_right]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hγ)

/-- Physical admissibility of `isothermalAtmosState` at geopotential `g * r` for `1 < γ`,
`0 < p0`, `0 < Rd`, and `0 < T0`. -/
theorem isothermalAtmosState_mem_admissible {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g r : ℝ) :
    isothermalAtmosState γ p0 g Rd T0 r ∈ atmosAdmissibleSet (g * r) := by
  rw [mem_atmosAdmissibleSet_iff]; refine ⟨isothermalDensity_pos hp0 hRd hT0 g r, ?_⟩
  simp only [isothermalAtmosState_four, isothermalAtmosState_zero, isothermalAtmosState_momIdx,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_div,
    sub_zero, add_sub_cancel_right]
  exact div_pos (isothermalPressure_pos hp0 g Rd T0 r) (sub_pos.mpr hγ)

/-- State-position admissibility of `isothermalAtmosState` for any altitude map `rFun`. -/
theorem isothermalAtmosState_mem_statePosAdmissible {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    (isothermalAtmosState γ p0 g Rd T0 (rFun x), x) ∈
      atmosStatePosAdmissibleSet (fun y ↦ g * rFun y) :=
  mem_atmosStatePosAdmissibleSet_iff.mpr (isothermalAtmosState_mem_admissible hγ hp0 hRd hT0 g _)

/-- Exact vertical hydrostatic derivative `p'(r) = -ρ(r) g` of `isothermalPressure`. -/
theorem hasDerivAt_isothermalPressure (p0 g Rd T0 r : ℝ) :
    HasDerivAt (isothermalPressure p0 g Rd T0) (-isothermalDensity p0 g Rd T0 r * g) r := by
  have hexp : HasDerivAt (fun z ↦ -g * z / (Rd * T0)) (-g / (Rd * T0)) r := by
    simpa [div_eq_mul_inv, mul_assoc] using ((hasDerivAt_id r).const_mul (-g)).mul_const (Rd * T0)⁻¹
  refine ((hexp.exp).const_mul p0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by rw [isothermalDensity_def]; ring)

private lemma differentiable_isothermalAtmosState (γ p0 g Rd T0 : ℝ) :
    Differentiable ℝ (isothermalAtmosState γ p0 g Rd T0) := by
  have hexp : Differentiable ℝ (fun r ↦ Real.exp (-g * r / (Rd * T0))) :=
    (((differentiable_id.const_mul (-g)).div_const (Rd * T0))).exp
  have hp : Differentiable ℝ (isothermalPressure p0 g Rd T0) := hexp.const_mul p0
  have hρ : Differentiable ℝ (isothermalDensity p0 g Rd T0) := hexp.const_mul (p0 / (Rd * T0))
  intro r; rw [differentiableAt_pi]; intro k; fin_cases k
  · exact hρ r
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact ((hp r).div_const (γ - 1)).add ((hρ r).mul (differentiable_id.const_mul g r))

/-- Exact satisfaction of the full 3D rotating, gravitating atmospheric Euler PDE by the stationary
vertical isothermal hydrostatic state for any planetary rotation field `ω`. -/
theorem isAtmosEulerAt_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0) (hRd : 0 < Rd)
    (hT0 : 0 < T0) (g : ℝ) (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    IsAtmosEulerAt γ (fun y ↦ g * y 2) ω
      (fun y _ ↦ isothermalAtmosState γ p0 g Rd T0 (y 2)) x t 0 := by
  rw [isAtmosEulerAt_stationary_vertical_iff ω t (isothermalDensity_pos hp0 hRd hT0 g (x 2))
    (fun z i ↦ isothermalAtmosState_momIdx γ p0 g Rd T0 z i)
    (differentiable_isothermalAtmosState γ p0 g Rd T0 (x 2)),
    show (fun z ↦ atmosPressure γ (g * z) (isothermalAtmosState γ p0 g Rd T0 z)) =
      isothermalPressure p0 g Rd T0 from
      funext fun z ↦ atmosPressure_isothermalAtmosState hγ.ne' p0 g Rd T0 z,
    isothermalAtmosState_zero]
  exact (hasDerivAt_isothermalPressure p0 g Rd T0 (x 2)).deriv

end ContinuousHydrostatic

/-! ### 2. Inverse Temperature, Constant Entropy Variables, and Pressure-Star Erratum -/

section EntropyVariablesAndErratum

/-- Constant inverse temperature parameter `b = ρ / (2 p) = 1 / (2 R_d T_0)` of the isothermal
hydrostatic state for `1 < γ`, `0 < p0`, `0 < Rd`, and `0 < T0`. -/
theorem atmosInvTemp_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0) (hRd : 0 < Rd)
    (hT0 : 0 < T0) (g r : ℝ) :
    atmosInvTemp γ (g * r) (isothermalAtmosState γ p0 g Rd T0 r) = 1 / (2 * Rd * T0) := by
  have hρ := isothermalDensity_pos hp0 hRd hT0 g r
  rw [atmosInvTemp_def, isothermalAtmosState_zero, atmosPressure_isothermalAtmosState hγ.ne',
    isothermalPressure_eq_isothermalDensity_mul hRd.ne' hT0.ne']
  field_simp [hρ.ne', hRd.ne', hT0.ne']

/-- Refutation of the factor-of-2 omission `b = 1 / (R_d T_0)` on the isothermal hydrostatic state
for all physical parameters `1 < γ`, `0 < p0`, `0 < Rd`, and `0 < T0`. -/
theorem erratum_isothermal_invTemp_factor_two {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g r : ℝ) :
    atmosInvTemp γ (g * r) (isothermalAtmosState γ p0 g Rd T0 r) ≠ 1 / (Rd * T0) := by
  rw [atmosInvTemp_isothermal hγ hp0 hRd hT0 g r]
  have hpos : 0 < 1 / (2 * Rd * T0) := div_pos one_pos (mul_pos (mul_pos two_pos hRd) hT0)
  have heq : 1 / (Rd * T0) = 2 * (1 / (2 * Rd * T0)) := by field_simp [hRd.ne', hT0.ne']
  linarith

/-- Spatially constant entropy variable vector
`β_0 = ((γ - log(p_0 (R_d T_0 / p_0)^γ)) / (γ - 1), 0, 0, 0, -1 / (R_d T_0))ᵀ`
of the isothermal hydrostatic atmosphere. -/
def isothermalEntropyVars (γ p0 Rd T0 : ℝ) : Fin 5 → ℝ :=
  ![(γ - Real.log (p0 * (Rd * T0 / p0) ^ γ)) / (γ - 1), 0, 0, 0, -1 / (Rd * T0)]
theorem isothermalEntropyVars_def (γ p0 Rd T0 : ℝ) : isothermalEntropyVars γ p0 Rd T0 =
    ![(γ - Real.log (p0 * (Rd * T0 / p0) ^ γ)) / (γ - 1), 0, 0, 0, -1 / (Rd * T0)] := by rfl
@[simp, grind =] theorem isothermalEntropyVars_zero (γ p0 Rd T0 : ℝ) :
    isothermalEntropyVars γ p0 Rd T0 0 =
      (γ - Real.log (p0 * (Rd * T0 / p0) ^ γ)) / (γ - 1) := by rfl
@[simp, grind =] theorem isothermalEntropyVars_momIdx (γ p0 Rd T0 : ℝ) (i : Fin 3) :
    isothermalEntropyVars γ p0 Rd T0 (momIdx i) = 0 := by fin_cases i <;> rfl
@[simp, grind =] theorem isothermalEntropyVars_four (γ p0 Rd T0 : ℝ) :
    isothermalEntropyVars γ p0 Rd T0 4 = -1 / (Rd * T0) := by rfl

private lemma atmosSpecificEntropy_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g r : ℝ) :
    atmosSpecificEntropy γ (g * r) (isothermalAtmosState γ p0 g Rd T0 r) =
      Real.log (p0 * (Rd * T0 / p0) ^ γ) + (γ - 1) * (g * r) / (Rd * T0) := by
  have hRT : 0 < Rd * T0 := mul_pos hRd hT0
  have hρ0 : 0 < p0 / (Rd * T0) := div_pos hp0 hRT
  have hinv : 0 < Rd * T0 / p0 := div_pos hRT hp0
  have hexp : 0 < Real.exp (-g * r / (Rd * T0)) := Real.exp_pos _
  have hp := isothermalPressure_pos hp0 g Rd T0 r
  have hρ := isothermalDensity_pos hp0 hRd hT0 g r
  rw [atmosSpecificEntropy_def, atmosPressure_isothermalAtmosState hγ.ne',
    isothermalAtmosState_zero, Real.log_div hp.ne' (Real.rpow_pos_of_pos hρ γ).ne',
    Real.log_rpow hρ, isothermalPressure_def, isothermalDensity_def,
    Real.log_mul hp0.ne' hexp.ne', Real.log_mul hρ0.ne' hexp.ne', Real.log_exp,
    Real.log_mul hp0.ne' (Real.rpow_pos_of_pos hinv γ).ne', Real.log_rpow hinv,
    Real.log_div hRT.ne' hp0.ne', Real.log_div hp0.ne' hRT.ne']; ring

/-- Spatial constancy of `atmosEntropyVars` in an isothermal hydrostatic atmosphere: for `1 < γ`,
`0 < p0`, `0 < Rd`, `0 < T0`, and ANY altitude function `rFun`, the geopotential shift `+2 φ(x) b`
cancels the altitude dependence of `s` identically, yielding `isothermalEntropyVars γ p0 Rd T0`. -/
theorem atmosEntropyVars_isothermal_eq_const {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    atmosEntropyVars γ (fun y ↦ g * rFun y) (isothermalAtmosState γ p0 g Rd T0 (rFun x)) x =
      isothermalEntropyVars γ p0 Rd T0 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  refine fin5_ext ?_ (fun i ↦ by rw [atmosEntropyVars_momIdx, isothermalEntropyVars_momIdx]; simp)
    ?_
  · rw [atmosEntropyVars_zero, isothermalEntropyVars_zero,
      atmosSpecificEntropy_isothermal hγ hp0 hRd hT0 g (rFun x),
      atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun x)]
    simp only [atmosVelocity_isothermalAtmosState, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_sub]
    field_simp [hγ1, hRd.ne', hT0.ne']; ring
  · rw [atmosEntropyVars_four, isothermalEntropyVars_four,
      atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun x)]
    field_simp [hRd.ne', hT0.ne']

/-- Exact recovery of `isothermalAtmosState γ p0 g Rd T0 r` from `isothermalEntropyVars γ p0 Rd T0`
at geopotential `g * r`. -/
theorem atmosConsOfEntropyVars_isothermalEntropyVars {γ p0 Rd T0 : ℝ} (hγ : 1 < γ)
    (hp0 : 0 < p0) (hRd : 0 < Rd) (hT0 : 0 < T0) (g r : ℝ) :
    atmosConsOfEntropyVars γ (g * r) (isothermalEntropyVars γ p0 Rd T0) =
      isothermalAtmosState γ p0 g Rd T0 r := by
  rw [← atmosEntropyVars_isothermal_eq_const hγ hp0 hRd hT0 g (fun _ ↦ r) 0]
  exact atmosConsOfEntropyVars_atmosEntropyVars hγ
    (isothermalAtmosState_mem_admissible hγ hp0 hRd hT0 g r) 0

/-- Repaired two-point auxiliary pressure identity `p* = R_d T_0 {{ρ}}` on isothermal hydrostatic
states for `1 < γ`, `0 < p0`, `0 < Rd`, and `0 < T0`. -/
theorem atmosPressureStar_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    atmosPressureStar γ (fun y ↦ g * rFun y)
        (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
        (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus =
      Rd * T0 * twoPointAvg (isothermalDensity p0 g Rd T0 (rFun xMinus))
        (isothermalDensity p0 g Rd T0 (rFun xPlus)) := by
  rw [atmosPressureStar_def, isothermalAtmosState_zero, isothermalAtmosState_zero,
    atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun xMinus),
    atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun xPlus), twoPointAvg_self]
  field_simp [hRd.ne', hT0.ne']

/-- Repaired `p*` evaluation paired with refutation of `(R_d T_0 / 2) {{ρ}}` for all `1 < γ`,
`0 < p0`, `0 < Rd`, `0 < T0`, and all point pairs `xMinus, xPlus`. -/
theorem erratum_isothermal_pstar_factor_two {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ g * rFun y
    let qMinus := isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)
    let qPlus := isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)
    let ρMinus := isothermalDensity p0 g Rd T0 (rFun xMinus)
    let ρPlus := isothermalDensity p0 g Rd T0 (rFun xPlus)
    atmosPressureStar γ φ qMinus xMinus qPlus xPlus = Rd * T0 * twoPointAvg ρMinus ρPlus ∧
      atmosPressureStar γ φ qMinus xMinus qPlus xPlus ≠
        (Rd * T0 / 2) * twoPointAvg ρMinus ρPlus := by
  intro φ qMinus qPlus ρMinus ρPlus
  have hpStar := atmosPressureStar_isothermal hγ hp0 hRd hT0 g rFun xMinus xPlus
  refine ⟨hpStar, ?_⟩; rw [hpStar]
  have havg := twoPointAvg_pos (isothermalDensity_pos hp0 hRd hT0 g (rFun xMinus))
    (isothermalDensity_pos hp0 hRd hT0 g (rFun xPlus))
  linarith [mul_pos (mul_pos hRd hT0) havg]

end EntropyVariablesAndErratum

/-! ### 3. Auxiliary Density Factor, Momentum Cancellation, and Vanishing Fluxes -/

section VanishingFluxes

/-- Simplification of the nonsymmetric two-point density factor `ρ̂ = {{ρ}}_log` on isothermal
hydrostatic states. -/
theorem atmosRhoHat_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    atmosRhoHat γ (fun y ↦ g * rFun y)
        (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
        (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus =
      Real.logarithmicMean (isothermalDensity p0 g Rd T0 (rFun xMinus))
        (isothermalDensity p0 g Rd T0 (rFun xPlus)) := by
  have hb : (1 : ℝ) / (2 * Rd * T0) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hRd.ne') hT0.ne')
  rw [atmosRhoHat_def, isothermalAtmosState_zero, isothermalAtmosState_zero,
    atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun xMinus),
    atmosInvTemp_isothermal hγ hp0 hRd hT0 g (rFun xPlus), twoPointAvg_self,
    mul_div_cancel_left₀ _ hb]

private lemma twoPointJump_log_isothermalDensity {p0 Rd T0 : ℝ} (hp0 : 0 < p0) (hRd : 0 < Rd)
    (hT0 : 0 < T0) (g rMinus rPlus : ℝ) :
    twoPointJump (Real.log (isothermalDensity p0 g Rd T0 rMinus))
        (Real.log (isothermalDensity p0 g Rd T0 rPlus)) =
      -twoPointJump (g * rMinus) (g * rPlus) / (Rd * T0) := by
  have hρ0 : (p0 / (Rd * T0)) ≠ 0 := (div_pos hp0 (mul_pos hRd hT0)).ne'
  rw [twoPointJump_def, twoPointJump_def, isothermalDensity_def, isothermalDensity_def,
    Real.log_mul hρ0 (Real.exp_pos _).ne', Real.log_mul hρ0 (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]; ring

/-- Unconditional product identity `ρ̂ [[φ]] = -R_d T_0 [[ρ]]` on isothermal hydrostatic states,
valid even when `[[φ]] = 0`. -/
theorem atmosRhoHat_mul_jump_phi_isothermal {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    atmosRhoHat γ (fun y ↦ g * rFun y)
        (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
        (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus *
      twoPointJump (g * rFun xMinus) (g * rFun xPlus) =
    -Rd * T0 * twoPointJump (isothermalDensity p0 g Rd T0 (rFun xMinus))
        (isothermalDensity p0 g Rd T0 (rFun xPlus)) := by
  let ρMinus := isothermalDensity p0 g Rd T0 (rFun xMinus)
  let ρPlus := isothermalDensity p0 g Rd T0 (rFun xPlus)
  have hjump_phi : twoPointJump (g * rFun xMinus) (g * rFun xPlus) =
      -(Rd * T0) * twoPointJump (Real.log ρMinus) (Real.log ρPlus) := by
    have hlog := twoPointJump_log_isothermalDensity hp0 hRd hT0 g (rFun xMinus) (rFun xPlus)
    dsimp only [ρMinus, ρPlus]; rw [hlog]; field_simp [hRd.ne', hT0.ne']
  rw [atmosRhoHat_isothermal hγ hp0 hRd hT0 g rFun xMinus xPlus, hjump_phi,
    show Real.logarithmicMean ρMinus ρPlus *
        (-(Rd * T0) * twoPointJump (Real.log ρMinus) (Real.log ρPlus)) =
      -Rd * T0 * (Real.logarithmicMean ρMinus ρPlus *
        twoPointJump (Real.log ρMinus) (Real.log ρPlus)) by ring,
    logarithmicMean_mul_twoPointJump_log (isothermalDensity_pos hp0 hRd hT0 g (rFun xMinus))
      (isothermalDensity_pos hp0 hRd hT0 g (rFun xPlus))]

/-- Quotient form `ρ̂ = -R_d T_0 [[ρ]] / [[φ]]` on isothermal states when `[[φ]] ≠ 0`. -/
theorem atmosRhoHat_isothermal_eq_neg_jump_div {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) {g : ℝ} {rFun : (Fin 3 → ℝ) → ℝ}
    {xMinus xPlus : Fin 3 → ℝ} (hjump : twoPointJump (g * rFun xMinus) (g * rFun xPlus) ≠ 0) :
    atmosRhoHat γ (fun y ↦ g * rFun y)
        (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
        (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus =
      -Rd * T0 * twoPointJump (isothermalDensity p0 g Rd T0 (rFun xMinus))
          (isothermalDensity p0 g Rd T0 (rFun xPlus)) /
        twoPointJump (g * rFun xMinus) (g * rFun xPlus) :=
  (eq_div_iff hjump).mpr (atmosRhoHat_mul_jump_phi_isothermal hγ hp0 hRd hT0 g rFun xMinus xPlus)

private lemma atmosMassFluxStar_isothermal_eq_zero (γ p0 g Rd T0 rMinus rPlus : ℝ) (k : Fin 3) :
    atmosMassFluxStar (isothermalAtmosState γ p0 g Rd T0 rMinus)
      (isothermalAtmosState γ p0 g Rd T0 rPlus) k = 0 := by rw [atmosMassFluxStar_def]; simp

/-- Decomposition of the third-direction Chandrashekar–Renac fluctuation flux on isothermal
hydrostatic states into `[0, 0, 0, p* + 2⁻¹ ρ̂ [[φ]], 0]ᵀ - [0, 0, 0, p⁻, 0]ᵀ` for `γ ≠ 1`. -/
theorem atmosECFlux_isothermal_decomp {γ : ℝ} (hγ : γ ≠ 1) (p0 g Rd T0 : ℝ)
    (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ g * rFun y
    let qMinus := isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)
    let qPlus := isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)
    let pStar := atmosPressureStar γ φ qMinus xMinus qPlus xPlus
    let ρHat := atmosRhoHat γ φ qMinus xMinus qPlus xPlus
    atmosECCoreFlux γ φ 2 qMinus xMinus qPlus xPlus =
        ![0, 0, 0, pStar + 2⁻¹ * ρHat * twoPointJump (φ xMinus) (φ xPlus), 0] ∧
      atmosEulerLeftFlux γ φ 2 qMinus xMinus =
        ![0, 0, 0, isothermalPressure p0 g Rd T0 (rFun xMinus), 0] := by
  intro φ qMinus qPlus pStar ρHat
  have hmStar : atmosMassFluxStar qMinus qPlus 2 = 0 :=
    atmosMassFluxStar_isothermal_eq_zero γ p0 g Rd T0 (rFun xMinus) (rFun xPlus) 2
  constructor
  · refine fin5_ext (by rw [atmosECCoreFlux_zero, hmStar]; rfl) (fun i ↦ ?_)
      (by rw [atmosECCoreFlux_four, hmStar, mul_zero, zero_add]; dsimp only [qMinus, qPlus]; simp)
    rw [atmosECCoreFlux_momIdx, hmStar, zero_mul, zero_add]; fin_cases i <;> simp [pStar, ρHat]
  · refine fin5_ext (by simp [qMinus]) (fun i ↦ ?_) (by simp [qMinus])
    rw [atmosEulerLeftFlux_apply, atmosH_momIdx]; dsimp only [qMinus, φ]
    fin_cases i <;> simp [atmosPressure_isothermalAtmosState hγ]

/-- Exact hydrostatic momentum-balance cancellation
`(p* + 2⁻¹ ρ̂ [[φ]]) - p⁻ = R_d T_0 {{ρ}} - (R_d T_0 / 2) [[ρ]] - p⁻ = 0`
on isothermal hydrostatic states. -/
theorem isothermal_momentum_balance_cancel {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xMinus xPlus : Fin 3 → ℝ) :
    let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ g * rFun y
    let qMinus := isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)
    let qPlus := isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)
    (atmosPressureStar γ φ qMinus xMinus qPlus xPlus +
        2⁻¹ * atmosRhoHat γ φ qMinus xMinus qPlus xPlus * twoPointJump (φ xMinus) (φ xPlus)) -
      isothermalPressure p0 g Rd T0 (rFun xMinus) = 0 := by
  intro φ qMinus qPlus; dsimp only [φ, qMinus, qPlus]
  rw [atmosPressureStar_isothermal hγ hp0 hRd hT0 g rFun xMinus xPlus, mul_assoc (2⁻¹ : ℝ),
    atmosRhoHat_mul_jump_phi_isothermal hγ hp0 hRd hT0 g rFun xMinus xPlus, twoPointAvg_def,
    twoPointJump_def,
    isothermalPressure_eq_isothermalDensity_mul hRd.ne' hT0.ne' p0 g (rFun xMinus)]; ring

/-- Exact vanishing of the two-point atmospheric entropy-conservative fluctuation flux `𝒟_k` in
every coordinate direction `k : Fin 3` for any altitude map `rFun` and any `xMinus, xPlus`. -/
theorem atmosECFlux_isothermal_eq_zero {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (k : Fin 3)
    (xMinus xPlus : Fin 3 → ℝ) :
    atmosECFlux γ (fun y ↦ g * rFun y) k
      (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
      (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus = 0 := by
  have hmStar := atmosMassFluxStar_isothermal_eq_zero γ p0 g Rd T0 (rFun xMinus) (rFun xPlus) k
  refine fin5_ext (by rw [atmosECFlux_apply, atmosECCoreFlux_zero, hmStar]; simp) (fun i ↦ ?_)
    (by rw [atmosECFlux_apply, atmosECCoreFlux_four, hmStar, mul_zero, zero_add]; simp)
  rw [atmosECFlux_apply, atmosECCoreFlux_momIdx, atmosEulerLeftFlux_apply, atmosH_momIdx,
    hmStar, zero_mul, zero_add]
  simp only [isothermalAtmosState_momIdx, zero_mul, zero_add, Pi.zero_apply]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte, atmosPressure_isothermalAtmosState hγ.ne']
    exact isothermal_momentum_balance_cancel hγ hp0 hRd hT0 g rFun xMinus xPlus
  · simp [hik]

/-- Exact vanishing of the normal-contracted entropy-conservative flux `𝒟_n` for any normal vector
`n : Fin 3 → ℝ` on isothermal hydrostatic states. -/
theorem atmosNormalECFlux_isothermal_eq_zero {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (xMinus xPlus : Fin 3 → ℝ) :
    atmosNormalECFlux γ (fun y ↦ g * rFun y) n
      (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
      (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus = 0 := by
  rw [atmosNormalECFlux_def]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [atmosECFlux_isothermal_eq_zero hγ hp0 hRd hT0 g rFun k xMinus xPlus, smul_zero]

/-- Exact vanishing of the Winters-style matrix-dissipation entropy-stable surface numerical flux
`𝒟*_n = 𝒟_n - (1 / 2) H_n (β⁺ - β⁻)` for any normal vector `n : Fin 3 → ℝ` on isothermal
hydrostatic states, since both `𝒟_n = 0` and `β⁺ - β⁻ = 0`. -/
theorem atmosMatrixDissFlux_isothermal_eq_zero {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (n : Fin 3 → ℝ)
    (xMinus xPlus : Fin 3 → ℝ) :
    atmosMatrixDissFlux γ (fun y ↦ g * rFun y) n
      (isothermalAtmosState γ p0 g Rd T0 (rFun xMinus)) xMinus
      (isothermalAtmosState γ p0 g Rd T0 (rFun xPlus)) xPlus = 0 := by
  rw [atmosMatrixDissFlux_def, atmosNormalECFlux_isothermal_eq_zero hγ hp0 hRd hT0 g rFun n,
    atmosEntropyVars_isothermal_eq_const hγ hp0 hRd hT0 g rFun xPlus,
    atmosEntropyVars_isothermal_eq_const hγ hp0 hRd hT0 g rFun xMinus,
    sub_self, Matrix.mulVec_zero, smul_zero, sub_self]

end VanishingFluxes

/-! ### 4. End-to-End Semi-Discrete DG Well-Balancedness and Physical Witness -/

section SemiDiscreteWellBalanced

/-- Vanishing of the Coriolis balance-law source vector `atmosSource` on `isothermalAtmosState`
for arbitrary planetary rotation `ω`. -/
@[simp, grind =] theorem atmosSource_isothermal_eq_zero (ω : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (γ p0 g Rd T0 r : ℝ) (x : Fin 3 → ℝ) :
    atmosSource ω (isothermalAtmosState γ p0 g Rd T0 r) x = 0 :=
  fin5_ext rfl (fun _ ↦ by simp [atmosCoriolis_apply]) rfl

/-- Exact entropy-projection preservation of the isothermal hydrostatic state: whenever
`volumeMassMatrix Vv wv jv` is invertible, `(Vv, Vf)` represents the constant mode `1` on both
volume and face quadrature nodes, and volume nodal states equal `isothermalAtmosState` at `xv`,
the entropy-projected state `qTilde` equals `isothermalAtmosState` at every volume and face node. -/
theorem qTilde_isothermal_of_const_mode {nv nf np : ℕ}
    {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv jv : Fin nv → ℝ}
    {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0) (hRd : 0 < Rd) (hT0 : 0 < T0)
    (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ) (xv : Fin nv → Fin 3 → ℝ) (xf : Fin nf → Fin 3 → ℝ)
    (qN : Fin 5 → Fin np → ℝ) (hM : IsUnit (volumeMassMatrix Vv wv jv))
    (hconst : ∃ c0 : Fin np → ℝ, Vv *ᵥ c0 = (fun _ ↦ 1) ∧ Vf *ᵥ c0 = (fun _ ↦ 1))
    (hqv : ∀ v : Fin nv,
      (fun c ↦ (Vv *ᵥ qN c) v) = isothermalAtmosState γ p0 g Rd T0 (rFun (xv v)))
    (r : Fin nv ⊕ Fin nf) :
    atmosConsOfEntropyVars γ (g * rFun (Sum.elim xv xf r))
      (fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv jv *ᵥ fun v ↦
          atmosEntropyVars γ (fun y ↦ g * rFun y) (fun c ↦ (Vv *ᵥ qN c) v) (xv v) α)) r) =
      isothermalAtmosState γ p0 g Rd T0 (rFun (Sum.elim xv xf r)) := by
  rcases hconst with ⟨c0, hVv1, hVf1⟩
  let β₀ := isothermalEntropyVars γ p0 Rd T0
  have hβ_vol (α : Fin 5) : (fun v : Fin nv ↦
      atmosEntropyVars γ (fun y ↦ g * rFun y) (fun c ↦ (Vv *ᵥ qN c) v) (xv v) α) =
      Vv *ᵥ (β₀ α • c0) := by
    rw [Matrix.mulVec_smul, hVv1]; ext v
    rw [hqv v, atmosEntropyVars_isothermal_eq_const hγ hp0 hRd hT0 g rFun (xv v)]; simp [β₀]
  have hβ_proj : (fun α : Fin 5 ↦ (combinedVandermonde Vv Vf *ᵥ
      (quadProj Vv wv jv *ᵥ fun v ↦
        atmosEntropyVars γ (fun y ↦ g * rFun y) (fun c ↦ (Vv *ᵥ qN c) v) (xv v) α)) r) = β₀ := by
    ext α
    rw [hβ_vol α, quadProj_mulVec_vandermonde hM, combinedVandermonde_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hVv1, hVf1]
    rcases r with v | m <;> simp
  rw [hβ_proj]
  exact atmosConsOfEntropyVars_isothermalEntropyVars hγ hp0 hRd hT0 g (rFun (Sum.elim xv xf r))

/-- End-to-end semi-discrete DG well-balancedness: when `qTilde` evaluates to `isothermalAtmosState`
at every volume and face node and the surface numerical flux `𝒟surf` vanishes, the curvilinear
skew-hybridized DG right-hand side `fluctDGRHS` with `atmosECFlux` and `atmosSource ω` vanishes. -/
theorem fluctDGRHS_isothermal_eq_zero {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (wv jv : Fin nv → ℝ)
    (Q : Fin 3 → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ)
    (Gv : Fin 3 → Fin 3 → Fin nv → ℝ) (Gf : Fin 3 → Fin 3 → Fin nf → ℝ)
    (Bf : Fin 3 → Matrix (Fin nf) (Fin nf) ℝ) {γ p0 Rd T0 : ℝ} (hγ : 1 < γ) (hp0 : 0 < p0)
    (hRd : 0 < Rd) (hT0 : 0 < T0) (g : ℝ) (rFun : (Fin 3 → ℝ) → ℝ)
    (ω : (Fin 3 → ℝ) → Fin 3 → ℝ) {𝒟surf : Fin 3 → Fin nf → Fin 5 → ℝ}
    {qTilde : Fin nv ⊕ Fin nf → Fin 5 → ℝ} (xv : Fin nv → Fin 3 → ℝ) (xf : Fin nf → Fin 3 → ℝ)
    (hqTilde : ∀ r : Fin nv ⊕ Fin nf,
      qTilde r = isothermalAtmosState γ p0 g Rd T0 (rFun (Sum.elim xv xf r)))
    (h𝒟surf : ∀ (j : Fin 3) (m : Fin nf), 𝒟surf j m = 0) (α : Fin 5) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf Bf (atmosECFlux γ (fun y ↦ g * rFun y)) (atmosSource ω)
      𝒟surf qTilde xv xf α = 0 := by
  have hsrc : (fun r : Fin nv ↦ jv r * wv r * atmosSource ω (qTilde (Sum.inl r)) (xv r) α) =
      0 := by ext r; rw [hqTilde (Sum.inl r)]; simp
  have hvol : fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k))
      (atmosECFlux γ (fun y ↦ g * rFun y)) qTilde (Sum.elim xv xf) α = 0 := by
    ext r; rw [fluctVolumeTerm_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fluctHadamardDirTerm_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hqTilde r, hqTilde s, atmosECFlux_isothermal_eq_zero hγ hp0 hRd hT0 g rFun j]; simp
  have hsurf : (∑ j : Fin 3, ∑ k : Fin 3,
      Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Bf k *ᵥ fun m ↦ 𝒟surf j m α))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hz : (fun m : Fin nf ↦ 𝒟surf j m α) = 0 := funext fun m ↦ by rw [h𝒟surf j m]; rfl
    rw [hz, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [fluctDGRHS_def, hsrc, hvol, hsurf, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self,
    sub_self, Matrix.mulVec_zero]

/-- Joint physical non-vacuity witness at terrestrial dry-air parameters (`γ = 7 / 5`,
`p0 = 100000`, `g = 981 / 100`, `Rd = 287`, `T0 = 250`) across distinct altitudes `x₁ = ![0, 0, 0]`
and `x₂ = ![0, 0, 1000]` under nonzero rotation `sampleAtmosRotation` and non-collocated
`midpointSkewHybridOp` discretization: verifies `q₁ ≠ q₂`, admissibility, continuous 3D PDE
satisfaction, vanishing `atmosECFlux` and `atmosMatrixDissFlux`, refutation of
`(R_d T_0 / 2) {{ρ}}`, exact entropy-projection recovery `qTilde`, and `fluctDGRHS = 0`. -/
theorem witness_isothermal_wellBalanced_nonvacuity :
    let γ : ℝ := 7 / 5
    let p0 : ℝ := 100000
    let g : ℝ := 981 / 100
    let Rd : ℝ := 287
    let T0 : ℝ := 250
    let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ g * y 2
    let ω := sampleAtmosRotation
    let x₁ : Fin 3 → ℝ := ![0, 0, 0]
    let x₂ : Fin 3 → ℝ := ![0, 0, 1000]
    let q₁ := isothermalAtmosState γ p0 g Rd T0 (x₁ 2)
    let q₂ := isothermalAtmosState γ p0 g Rd T0 (x₂ 2)
    let xv : Fin 2 → Fin 3 → ℝ := fun v ↦ ![0, 0, 500 + 500 * midpointVolNodes v]
    let xf : Fin 2 → Fin 3 → ℝ := fun m ↦ if m = 0 then x₁ else x₂
    let qv₀ := isothermalAtmosState γ p0 g Rd T0 (xv 0 2)
    let qv₁ := isothermalAtmosState γ p0 g Rd T0 (xv 1 2)
    let qN : Fin 5 → Fin 2 → ℝ := fun α ↦ ![2⁻¹ * (qv₀ α + qv₁ α), qv₁ α - qv₀ α]
    let qTilde : Fin 2 ⊕ Fin 2 → Fin 5 → ℝ := fun r ↦
      atmosConsOfEntropyVars γ (g * Sum.elim xv xf r 2)
        (fun c ↦ (combinedVandermonde midpointVolVandermonde refIntervalFaceVandermonde *ᵥ
          (quadProj midpointVolVandermonde midpointVolWeights midpointVolJacobian *ᵥ fun v ↦
            atmosEntropyVars γ φ (fun d ↦ (midpointVolVandermonde *ᵥ qN d) v) (xv v) c)) r)
    let 𝒟surf : Fin 3 → Fin 2 → Fin 5 → ℝ := fun j m ↦
      atmosMatrixDissFlux γ φ (Pi.single j 1) (qTilde (Sum.inr m)) (xf m)
        (isothermalAtmosState γ p0 g Rd T0 (xf m 2)) (xf m)
    q₁ ≠ q₂ ∧ ω x₁ ≠ 0 ∧
      q₁ ∈ atmosAdmissibleSet (φ x₁) ∧ q₂ ∈ atmosAdmissibleSet (φ x₂) ∧
      (∀ x t, IsAtmosEulerAt γ φ ω (fun y _ ↦ isothermalAtmosState γ p0 g Rd T0 (y 2)) x t 0) ∧
      (∀ k : Fin 3, atmosECFlux γ φ k q₁ x₁ q₂ x₂ = 0) ∧
      (∀ n : Fin 3 → ℝ, atmosMatrixDissFlux γ φ n q₁ x₁ q₂ x₂ = 0) ∧
      atmosPressureStar γ φ q₁ x₁ q₂ x₂ ≠ (Rd * T0 / 2) * twoPointAvg (q₁ 0) (q₂ 0) ∧
      (∀ r : Fin 2 ⊕ Fin 2, qTilde r = isothermalAtmosState γ p0 g Rd T0 (Sum.elim xv xf r 2)) ∧
      (∀ α : Fin 5, fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde
        midpointVolWeights midpointVolJacobian
        (fun k ↦ if k = 2 then midpointSkewHybridOp else 0)
        (fun j k _ ↦ if j = k then 1 else 0) (fun j k _ ↦ if j = k then 1 else 0)
        (fun k ↦ if k = 2 then surfaceNormalQuad refIntervalFaceWeights refIntervalFaceNormals
          refIntervalFaceJacobian else 0)
        (atmosECFlux γ φ) (atmosSource ω) 𝒟surf qTilde xv xf α = 0) := by
  intro γ p0 g Rd T0 φ ω x₁ x₂ q₁ q₂ xv xf qv₀ qv₁ qN qTilde 𝒟surf
  have hγ : 1 < γ := by norm_num [γ]
  have hp0 : 0 < p0 := by norm_num [p0]
  have hRd : 0 < Rd := by norm_num [Rd]
  have hT0 : 0 < T0 := by norm_num [T0]
  have hne : q₁ ≠ q₂ := fun heq ↦ by
    have h0 := congrFun heq 0
    have hx₁ : x₁ 2 = 0 := rfl
    have hx₂ : x₂ 2 = 1000 := rfl
    dsimp only [q₁, q₂] at h0
    rw [isothermalAtmosState_zero, isothermalAtmosState_zero, hx₁, hx₂, isothermalDensity_def,
      isothermalDensity_def] at h0
    have hlt : Real.exp (-g * 1000 / (Rd * T0)) < Real.exp (-g * 0 / (Rd * T0)) := by
      rw [Real.exp_lt_exp]; norm_num [g, Rd, T0]
    linarith [mul_lt_mul_of_pos_left hlt (by norm_num [p0, Rd, T0] : 0 < p0 / (Rd * T0))]
  have hω : ω x₁ ≠ 0 := fun hz ↦ by
    have h2 := congrFun hz 2; norm_num [ω, sampleAtmosRotation_def] at h2
  have hM := posDef_midpoint_volumeMassMatrix.isUnit
  have hconst : ∃ c0 : Fin 2 → ℝ, midpointVolVandermonde *ᵥ c0 = (fun _ ↦ 1) ∧
      refIntervalFaceVandermonde *ᵥ c0 = (fun _ ↦ 1) :=
    ⟨![1, 0], by ext v; fin_cases v <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hqv (v : Fin 2) : (fun c ↦ (midpointVolVandermonde *ᵥ qN c) v) =
      isothermalAtmosState γ p0 g Rd T0 (xv v 2) := by
    ext c; fin_cases v <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qN, qv₀, qv₁] <;> ring
  have hqTilde : ∀ r : Fin 2 ⊕ Fin 2,
      qTilde r = isothermalAtmosState γ p0 g Rd T0 (Sum.elim xv xf r 2) :=
    qTilde_isothermal_of_const_mode hγ hp0 hRd hT0 g (fun y ↦ y 2) xv xf qN hM hconst hqv
  have h𝒟surf (j : Fin 3) (m : Fin 2) : 𝒟surf j m = 0 := by
    dsimp only [𝒟surf]; rw [hqTilde (Sum.inr m), Sum.elim_inr]
    exact atmosMatrixDissFlux_isothermal_eq_zero hγ hp0 hRd hT0 g (fun y ↦ y 2) _ (xf m) (xf m)
  exact ⟨hne, hω, isothermalAtmosState_mem_admissible hγ hp0 hRd hT0 g (x₁ 2),
    isothermalAtmosState_mem_admissible hγ hp0 hRd hT0 g (x₂ 2),
    fun x t ↦ isAtmosEulerAt_isothermal hγ hp0 hRd hT0 g ω x t,
    fun k ↦ atmosECFlux_isothermal_eq_zero hγ hp0 hRd hT0 g (fun y ↦ y 2) k x₁ x₂,
    fun n ↦ atmosMatrixDissFlux_isothermal_eq_zero hγ hp0 hRd hT0 g (fun y ↦ y 2) n x₁ x₂,
    (erratum_isothermal_pstar_factor_two hγ hp0 hRd hT0 g (fun y ↦ y 2) x₁ x₂).2, hqTilde,
    fluctDGRHS_isothermal_eq_zero midpointVolVandermonde refIntervalFaceVandermonde
      midpointVolWeights midpointVolJacobian _ _ _ _ hγ hp0 hRd hT0 g (fun y ↦ y 2) ω xv xf
      hqTilde h𝒟surf⟩

end SemiDiscreteWellBalanced

end

end Papers.arxiv_2110_15920
