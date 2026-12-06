module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Effect of nonlocal
   transformations on the linearizability and exact solvability of the nonlinear generalized
   modified Emden type equations", arXiv:2109.12059 (v1), https://arxiv.org/abs/2109.12059, DOI:
   https://doi.org/10.1142/S0219887822501584. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12059.Defs
public import PaperLib.Analysis.Variational.NullLagrangian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlocal Linearization and Variational Derivations for Generalized Modified Emden Equations

Proves the special-case collapses of the generalized modified Emden equation (`GMEE0`) into MEE,
DHO, and HO, the logarithmic-derivative rules (`NLT` and `NL1`) for the Chandrasekar et al.
nonlocal exponential transformation `U(t) = q(t) exp(F(t))`, the master second-order nonlocal
linearization identity mapping `GMEE01` to linear DHO/HO equations (`GMEE1`, `GMEE2`, `MEE1`),
the Euler–Lagrange plus Rayleigh dissipation derivations from the quartic Duffing Lagrangian, and
explicit counterexamples to three printed typographical errors in the source paper.

## Main declarations

- `gmeeResidual_zero_a1`, `gmeeResidual_zero_k`, `gmeeResidual_zero_a1_zero_k`:
  collapses of `GMEE0` into MEE, DHO, and HO.
- `hasDerivAt_nonlocalTransform`, `deriv_nonlocalTransform`, `deriv_nonlocalTransform_div`,
  `deriv_nonlocalTransform_linear_div`, `nonlocalTransform_iff_logDeriv_eq`,
  `nonlocalTransform_linear_iff_logDeriv_eq`: differentiation and logarithmic-derivative
  formulas and equivalences (`NLT` and `NL1`).
- `dhoResidual_nonlocalTransform`, `dhoResidual_nonlocalTransform_eq_zero_iff`:
  master second-order nonlocal linearization identity and equivalence.
- `hoResidual_nonlocalTransform_eq_zero_iff`,
  `dhoPlusResidual_nonlocalTransform_gmeeDHO_eq_zero_iff`,
  `dhoPlusResidual_nonlocalTransform_mee_eq_zero_iff`:
  linearization equivalences for `GMEE1` → HO, `GMEE2` → DHO, and `MEE1` → DHO.
- `eulerLagrange_rayleighGeneral_eq_gmeeParamResidual`, `gmeeParamResidual_eq_gmeeResidual`,
  `eulerLagrange_rayleighHO_eq_gmeeHOResidual`, `eulerLagrange_rayleighDHOPlus_eq_gmeeDHOResidual`,
  `eulerLagrange_rayleighMEE_eq_meeResidual`:
  variational Euler–Lagrange + Rayleigh derivations.
- `erratum_gmee1_param_identification_counterexample`,
  `erratum_rayleighHO_printed_counterexample`, `erratum_rayleighDHOPlus_printed_counterexample`:
  explicit counterexamples to the three source typographical errors.

## Source correspondence

- `GMEE0` specializations (`GMEE-PDM.tex:59-68`), `NLT` (`GMEE-PDM.tex:71-75`),
  `NL1` (`GMEE-PDM.tex:91-98`)
- `EL0` and `GMEE01` (`GMEE-PDM.tex:124-133`)
- `GMEE1`, `R1`, `Euler-Lagrange` (`GMEE-PDM.tex:148-189`)
- `GMEE2`, `R2` (`GMEE-PDM.tex:244-268`)
- `MEE1`, `R3` (`GMEE-PDM.tex:318-332`)

## Formalization Notes

- `erratum_gmee1_param_identification_counterexample` refutes the printed parameter identification
  `γ₀(ζ) = -ζ^2, γ₁(ζ) = 0` at `GMEE-PDM.tex:154` (the valid values from `GMEE-PDM.tex:136` are
  `γ₀(ζ) = ζ^2, γ₁(ζ) = 2 ζ`).
- `erratum_rayleighHO_printed_counterexample` and `erratum_rayleighDHOPlus_printed_counterexample`
  refute the printed Rayleigh formulas `R1` (`GMEE-PDM.tex:161-163`) and `R2`
  (`GMEE-PDM.tex:263-266`), which omit a factor of `q` in the linear-in-velocity term.
-/

public section

namespace Papers.arxiv_2109_12059

open Filter
open scoped ContDiff Topology

/-! ### Special Cases of `GMEE0` -/

/-- For `a₁ = 0`, the generalized modified Emden equation `GMEE0` collapses into the
modified Emden equation (MEE). -/
theorem gmeeResidual_zero_a1 (k a₂ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeResidual k 0 a₂ q t =
      deriv (deriv q) t + 3 * k * q t * deriv q t + a₂ * q t + k ^ 2 * q t ^ 3 := by
  simp only [gmeeResidual_apply]; ring

/-- For `k = 0` and `a₂ = ω ^ 2`, `GMEE0` collapses into the linear damped harmonic oscillator
(DHO). -/
theorem gmeeResidual_zero_k (a₁ ω₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeResidual 0 a₁ (ω₀ ^ 2) q t = dhoResidual a₁ ω₀ q t := by
  simp only [gmeeResidual_apply, dhoResidual_apply]; ring

/-- For `a₁ = 0`, `k = 0`, and `a₂ = ω ^ 2`, `GMEE0` collapses into the simple harmonic
oscillator (HO). -/
theorem gmeeResidual_zero_a1_zero_k (ω₀ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeResidual 0 0 (ω₀ ^ 2) q t = hoResidual ω₀ q t := by
  simp only [gmeeResidual_apply, hoResidual_apply]; ring

/-! ### Nonlocal Exponential Transformation Derivatives (`NLT` and `NL1`) -/

/-- First derivative of the Chandrasekar et al. nonlocal transformation
`U(t) = q(t) exp(F(t))`. -/
theorem hasDerivAt_nonlocalTransform {q F : ℝ → ℝ} {q' F' t : ℝ}
    (hq : HasDerivAt q q' t) (hF : HasDerivAt F F' t) :
    HasDerivAt (nonlocalTransform q F) ((q' + q t * F') * Real.exp (F t)) t := by
  rw [nonlocalTransform_def]
  refine (hq.fun_mul ((Real.hasDerivAt_exp (F t)).comp t hF)).congr_deriv ?_
  dsimp [Function.comp_def]; ring

/-- Pointwise `deriv` of `nonlocalTransform q F` at `t`. -/
theorem deriv_nonlocalTransform {q F : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hF : DifferentiableAt ℝ F t) :
    deriv (nonlocalTransform q F) t = (deriv q t + q t * deriv F t) * Real.exp (F t) :=
  (hasDerivAt_nonlocalTransform hq.hasDerivAt hF.hasDerivAt).deriv

/-- Logarithmic-derivative forward rule (`NLT`, eq. 2):
`U'(t) / U(t) = q'(t) / q(t) + F'(t)` whenever `q(t) ≠ 0`. -/
theorem deriv_nonlocalTransform_div {q F : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hF : DifferentiableAt ℝ F t) (hqt : q t ≠ 0) :
    deriv (nonlocalTransform q F) t / nonlocalTransform q F t =
      deriv q t / q t + deriv F t := by
  rw [deriv_nonlocalTransform hq hF, nonlocalTransform_apply]
  have hexp : Real.exp (F t) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Linear nonlocal transformation logarithmic derivative (`NL1`, eq. 4):
when `F'(t) = α q(t) + s ζ` and `q(t) ≠ 0`,
`U'(t) / U(t) = q'(t) / q(t) + α q(t) + s ζ`. -/
theorem deriv_nonlocalTransform_linear_div {α s ζ : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hF : HasDerivAt F (α * q t + s * ζ) t) (hqt : q t ≠ 0) :
    deriv (nonlocalTransform q F) t / nonlocalTransform q F t =
      deriv q t / q t + α * q t + s * ζ := by
  rw [deriv_nonlocalTransform_div hq hF.differentiableAt hqt, hF.deriv]
  ring

/-- Bidirectional nonlocal transformation equivalence (`NLT`, eq. 2) on a connected open set `S`:
if `F'(τ) = f (q τ)` on `S` and `U, q` are differentiable and nonzero on `S` with `U t₀ / q t₀ > 0`
at some `t₀ ∈ S`, then `U(τ) = q(τ) exp(F(τ) + c)` on `S` for some constant `c` if and only if
`U'(τ) / U(τ) = q'(τ) / q(τ) + f(q(τ))` on `S`. -/
theorem nonlocalTransform_iff_logDeriv_eq {S : Set ℝ} {t₀ : ℝ} {f U q F : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (ht₀ : t₀ ∈ S)
    (hU_diff : ∀ τ ∈ S, DifferentiableAt ℝ U τ) (hU_ne : ∀ τ ∈ S, U τ ≠ 0)
    (hq_diff : ∀ τ ∈ S, DifferentiableAt ℝ q τ) (hq_ne : ∀ τ ∈ S, q τ ≠ 0)
    (hF : ∀ τ ∈ S, HasDerivAt F (f (q τ)) τ) (hsign : 0 < U t₀ / q t₀) :
    (∃ c : ℝ, ∀ τ ∈ S, U τ = nonlocalTransform q (fun r ↦ F r + c) τ) ↔
      ∀ τ ∈ S, deriv U τ / U τ = deriv q τ / q τ + f (q τ) := by
  constructor
  · rintro ⟨c, hU_eq⟩ τ hτ
    have hev : U =ᶠ[𝓝 τ] nonlocalTransform q (fun r ↦ F r + c) :=
      Filter.eventuallyEq_of_mem (hS_open.mem_nhds hτ) hU_eq
    have hFc : HasDerivAt (fun r ↦ F r + c) (f (q τ)) τ := (hF τ hτ).add_const c
    rw [hev.deriv_eq, hU_eq τ hτ,
      deriv_nonlocalTransform_div (hq_diff τ hτ) hFc.differentiableAt (hq_ne τ hτ), hFc.deriv]
  · intro hlog
    let c : ℝ := Real.log (U t₀ / (q t₀ * Real.exp (F t₀)))
    have hpos : 0 < U t₀ / (q t₀ * Real.exp (F t₀)) := by
      have heq : U t₀ / (q t₀ * Real.exp (F t₀)) = (U t₀ / q t₀) / Real.exp (F t₀) := by ring
      rw [heq]
      exact div_pos hsign (Real.exp_pos _)
    let g : ℝ → ℝ := fun τ ↦ U τ / nonlocalTransform q (fun r ↦ F r + c) τ
    have hg_deriv : ∀ τ ∈ S, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have hFc : HasDerivAt (fun r ↦ F r + c) (f (q τ)) τ := (hF τ hτ).add_const c
      have hnl : HasDerivAt (nonlocalTransform q (fun r ↦ F r + c))
          ((deriv q τ + q τ * f (q τ)) * Real.exp (F τ + c)) τ :=
        hasDerivAt_nonlocalTransform (hq_diff τ hτ).hasDerivAt hFc
      have hnl_ne : nonlocalTransform q (fun r ↦ F r + c) τ ≠ 0 := by
        rw [nonlocalTransform_apply]
        exact mul_ne_zero (hq_ne τ hτ) (Real.exp_ne_zero _)
      have hU' : deriv U τ = U τ * (deriv q τ / q τ + f (q τ)) := by
        rw [← hlog τ hτ]
        field_simp [hU_ne τ hτ]
      refine ((hU_diff τ hτ).hasDerivAt.div hnl hnl_ne).congr_deriv ?_
      rw [nonlocalTransform_apply, hU']
      have hqτ : q τ ≠ 0 := hq_ne τ hτ
      have hexpτ : Real.exp (F τ + c) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqτ, hexpτ]
      ring
    have hg_diff : DifferentiableOn ℝ g S := fun τ hτ ↦
      (hg_deriv τ hτ).differentiableAt.differentiableWithinAt
    have hg_zero : S.EqOn (deriv g) 0 := fun τ hτ ↦ (hg_deriv τ hτ).deriv
    have hnl_t₀ : nonlocalTransform q (fun r ↦ F r + c) t₀ = U t₀ := by
      rw [nonlocalTransform_apply, Real.exp_add, Real.exp_log hpos]
      have hqt₀ : q t₀ ≠ 0 := hq_ne t₀ ht₀
      have hexpt₀ : Real.exp (F t₀) ≠ 0 := Real.exp_ne_zero _
      field_simp [hqt₀, hexpt₀]
    refine ⟨c, fun τ hτ ↦ ?_⟩
    have hconst : g τ = g t₀ := hS_open.is_const_of_deriv_eq_zero hS_conn hg_diff hg_zero hτ ht₀
    have hg_t₀ : g t₀ = 1 := by
      simp only [g, hnl_t₀, div_self (hU_ne t₀ ht₀)]
    have hnl_ne : nonlocalTransform q (fun r ↦ F r + c) τ ≠ 0 := by
      rw [nonlocalTransform_apply]
      exact mul_ne_zero (hq_ne τ hτ) (Real.exp_ne_zero _)
    rw [hg_t₀] at hconst
    exact (div_eq_one_iff_eq hnl_ne).mp hconst

/-- Bidirectional linear nonlocal transformation equivalence (`NL1`, eq. 4) on a connected open
set `S`: if `F'(τ) = α q(τ) + s ζ` on `S` and `U, q` are differentiable and nonzero on `S` with
`U t₀ / q t₀ > 0` at some `t₀ ∈ S`, then `U(τ) = q(τ) exp(F(τ) + c)` on `S` for some constant `c`
if and only if `U'(τ) / U(τ) = q'(τ) / q(τ) + α q(τ) + s ζ` on `S`. -/
theorem nonlocalTransform_linear_iff_logDeriv_eq {S : Set ℝ} {t₀ α s ζ : ℝ} {U q F : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (ht₀ : t₀ ∈ S)
    (hU_diff : ∀ τ ∈ S, DifferentiableAt ℝ U τ) (hU_ne : ∀ τ ∈ S, U τ ≠ 0)
    (hq_diff : ∀ τ ∈ S, DifferentiableAt ℝ q τ) (hq_ne : ∀ τ ∈ S, q τ ≠ 0)
    (hF : ∀ τ ∈ S, HasDerivAt F (α * q τ + s * ζ) τ) (hsign : 0 < U t₀ / q t₀) :
    (∃ c : ℝ, ∀ τ ∈ S, U τ = nonlocalTransform q (fun r ↦ F r + c) τ) ↔
      ∀ τ ∈ S, deriv U τ / U τ = deriv q τ / q τ + α * q τ + s * ζ := by
  simpa [add_assoc] using
    nonlocalTransform_iff_logDeriv_eq (f := fun y ↦ α * y + s * ζ)
      hS_open hS_conn ht₀ hU_diff hU_ne hq_diff hq_ne hF hsign

/-! ### Master Nonlocal Linearization Identity and Specializations -/

/-- Master second-order nonlocal linearization identity: if `q` is twice differentiable at `t`
and `F'(τ) = α q(τ) + c` locally near `t`, then applying the linear damped harmonic oscillator
operator `dhoResidual μ ω` to `U(t) = q(t) exp(F(t))` yields `exp(F(t))` times the generalized
modified Emden residual. -/
theorem dhoResidual_nonlocalTransform {μ ω₀ α c : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hq₁ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hq₂ : DifferentiableAt ℝ (deriv q) t)
    (hF : ∀ᶠ τ in 𝓝 t, HasDerivAt F (α * q τ + c) τ) :
    dhoResidual μ ω₀ (nonlocalTransform q F) t =
      Real.exp (F t) * (deriv (deriv q) t + (3 * α * q t + 2 * c + μ) * deriv q t +
        (ω₀ ^ 2 + c ^ 2 + μ * c) * q t + (2 * c + μ) * α * q t ^ 2 + α ^ 2 * q t ^ 3) := by
  have hd1_ev : deriv (nonlocalTransform q F) =ᶠ[𝓝 t]
      fun τ ↦ (deriv q τ + q τ * (α * q τ + c)) * Real.exp (F τ) := by
    filter_upwards [hq₁, hF] with τ hqτ hFτ
    rw [deriv_nonlocalTransform hqτ hFτ.differentiableAt, hFτ.deriv]
  have hq0 : HasDerivAt q (deriv q t) t := hq₁.self_of_nhds.hasDerivAt
  have hlin : HasDerivAt (fun τ ↦ α * q τ + c) (α * deriv q t) t :=
    (hq0.const_mul α).add_const c
  have hfac : HasDerivAt (fun τ ↦ deriv q τ + q τ * (α * q τ + c))
      (deriv (deriv q) t + (deriv q t * (α * q t + c) + q t * (α * deriv q t))) t :=
    hq₂.hasDerivAt.fun_add (hq0.fun_mul hlin)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (F τ)) (Real.exp (F t) * (α * q t + c)) t :=
    (Real.hasDerivAt_exp (F t)).comp t hF.self_of_nhds
  have hd2 : deriv (deriv (nonlocalTransform q F)) t =
      (deriv (deriv q) t + (deriv q t * (α * q t + c) + q t * (α * deriv q t))) *
        Real.exp (F t) +
      (deriv q t + q t * (α * q t + c)) * (Real.exp (F t) * (α * q t + c)) := by
    rw [hd1_ev.deriv_eq]
    exact (hfac.fun_mul hexp).deriv
  have hd1 : deriv (nonlocalTransform q F) t =
      (deriv q t + q t * (α * q t + c)) * Real.exp (F t) :=
    hd1_ev.self_of_nhds
  rw [dhoResidual_apply, hd2, hd1, nonlocalTransform_apply]
  ring

/-- Equivalence form of the master nonlocal linearization identity: `U = q exp(F)` solves the
linear damped harmonic oscillator `U'' + μ U' + ω^2 U = 0` at `t` if and only if `q` solves the
corresponding generalized modified Emden equation at `t`. -/
theorem dhoResidual_nonlocalTransform_eq_zero_iff {μ ω₀ α c : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hq₁ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hq₂ : DifferentiableAt ℝ (deriv q) t)
    (hF : ∀ᶠ τ in 𝓝 t, HasDerivAt F (α * q τ + c) τ) :
    dhoResidual μ ω₀ (nonlocalTransform q F) t = 0 ↔
      deriv (deriv q) t + (3 * α * q t + 2 * c + μ) * deriv q t +
        (ω₀ ^ 2 + c ^ 2 + μ * c) * q t + (2 * c + μ) * α * q t ^ 2 + α ^ 2 * q t ^ 3 = 0 := by
  rw [dhoResidual_nonlocalTransform hq₁ hq₂ hF, mul_eq_zero,
    or_iff_right (Real.exp_ne_zero (F t))]

/-- Linearization equivalence into the simple harmonic oscillator (`GMEE1`, eq. 11):
for `s ^ 2 = 1` and `F'(τ) = α q(τ) + s ζ` near `t`, `U'' + ω^2 U = 0` at `t` if and only if
`gmeeHOResidual s α ω ζ q t = 0`. -/
theorem hoResidual_nonlocalTransform_eq_zero_iff {s α ω₀ ζ : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hs : s ^ 2 = 1) (hq₁ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ)
    (hq₂ : DifferentiableAt ℝ (deriv q) t)
    (hF : ∀ᶠ τ in 𝓝 t, HasDerivAt F (α * q τ + s * ζ) τ) :
    hoResidual ω₀ (nonlocalTransform q F) t = 0 ↔ gmeeHOResidual s α ω₀ ζ q t = 0 := by
  have h : hoResidual ω₀ (nonlocalTransform q F) t =
      dhoResidual 0 ω₀ (nonlocalTransform q F) t := by
    simp only [hoResidual_apply, dhoResidual_apply]; ring
  rw [h, dhoResidual_nonlocalTransform_eq_zero_iff hq₁ hq₂ hF, gmeeHOResidual_apply]
  have hpoly :
      deriv (deriv q) t + (3 * α * q t + 2 * (s * ζ) + 0) * deriv q t +
        (ω₀ ^ 2 + (s * ζ) ^ 2 + 0 * (s * ζ)) * q t +
        (2 * (s * ζ) + 0) * α * q t ^ 2 + α ^ 2 * q t ^ 3 =
      deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
        (ζ ^ 2 + ω₀ ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
    calc deriv (deriv q) t + (3 * α * q t + 2 * (s * ζ) + 0) * deriv q t +
            (ω₀ ^ 2 + (s * ζ) ^ 2 + 0 * (s * ζ)) * q t +
            (2 * (s * ζ) + 0) * α * q t ^ 2 + α ^ 2 * q t ^ 3
        = deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
            (s ^ 2 * ζ ^ 2 + ω₀ ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by ring
      _ = deriv (deriv q) t + (3 * α * q t + 2 * s * ζ) * deriv q t +
            (ζ ^ 2 + ω₀ ^ 2) * q t + 2 * s * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by
          rw [hs, one_mul]
  rw [hpoly]

/-- Linearization equivalence into the damped harmonic oscillator (`GMEE2`, eq. 21):
for `F'(τ) = α q(τ) + ζ` near `t`, `U'' + 2 ζ U' + ω^2 U = 0` at `t` if and only if
`gmeeDHOResidual α ω ζ q t = 0`. -/
theorem dhoPlusResidual_nonlocalTransform_gmeeDHO_eq_zero_iff {α ω₀ ζ : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hq₁ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hq₂ : DifferentiableAt ℝ (deriv q) t)
    (hF : ∀ᶠ τ in 𝓝 t, HasDerivAt F (α * q τ + ζ) τ) :
    dhoPlusResidual ζ ω₀ (nonlocalTransform q F) t = 0 ↔ gmeeDHOResidual α ω₀ ζ q t = 0 := by
  have h : dhoPlusResidual ζ ω₀ (nonlocalTransform q F) t =
      dhoResidual (2 * ζ) ω₀ (nonlocalTransform q F) t := by
    simp only [dhoPlusResidual_apply, dhoResidual_apply]
  rw [h, dhoResidual_nonlocalTransform_eq_zero_iff hq₁ hq₂ hF, gmeeDHOResidual_apply]
  have hpoly :
      deriv (deriv q) t + (3 * α * q t + 2 * ζ + 2 * ζ) * deriv q t +
        (ω₀ ^ 2 + ζ ^ 2 + 2 * ζ * ζ) * q t +
        (2 * ζ + 2 * ζ) * α * q t ^ 2 + α ^ 2 * q t ^ 3 =
      deriv (deriv q) t + (3 * α * q t + 4 * ζ) * deriv q t +
        (3 * ζ ^ 2 + ω₀ ^ 2) * q t + 4 * ζ * α * q t ^ 2 + α ^ 2 * q t ^ 3 := by ring
  rw [hpoly]

/-- Linearization equivalence of the modified Emden equation into the damped harmonic oscillator
(`MEE1`, eq. 27): for `F'(τ) = α q(τ) - ζ` near `t`, `U'' + 2 ζ U' + ω^2 U = 0` at `t` if and
only if `meeResidual α ω ζ q t = 0`. -/
theorem dhoPlusResidual_nonlocalTransform_mee_eq_zero_iff {α ω₀ ζ : ℝ} {q F : ℝ → ℝ} {t : ℝ}
    (hq₁ : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ q τ) (hq₂ : DifferentiableAt ℝ (deriv q) t)
    (hF : ∀ᶠ τ in 𝓝 t, HasDerivAt F (α * q τ + (-ζ)) τ) :
    dhoPlusResidual ζ ω₀ (nonlocalTransform q F) t = 0 ↔ meeResidual α ω₀ ζ q t = 0 := by
  have h : dhoPlusResidual ζ ω₀ (nonlocalTransform q F) t =
      dhoResidual (2 * ζ) ω₀ (nonlocalTransform q F) t := by
    simp only [dhoPlusResidual_apply, dhoResidual_apply]
  rw [h, dhoResidual_nonlocalTransform_eq_zero_iff hq₁ hq₂ hF, meeResidual_apply]
  have hpoly :
      deriv (deriv q) t + (3 * α * q t + 2 * (-ζ) + 2 * ζ) * deriv q t +
        (ω₀ ^ 2 + (-ζ) ^ 2 + 2 * ζ * (-ζ)) * q t +
        (2 * (-ζ) + 2 * ζ) * α * q t ^ 2 + α ^ 2 * q t ^ 3 =
      deriv (deriv q) t + 3 * α * q t * deriv q t +
        (ω₀ ^ 2 - ζ ^ 2) * q t + α ^ 2 * q t ^ 3 := by ring
  rw [hpoly]

/-! ### Euler–Lagrange and Rayleigh Force Derivations -/

private lemma eulerLagrange1D_duffingLagrangian (ω₀ α : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t =
      deriv (deriv q) t + ω₀ ^ 2 * q t + α ^ 2 * q t ^ 3 := by
  have hL : duffingLagrangian ω₀ α =
      fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / 2 - duffingPotential ω₀ α p.2.1 := by
    ext p; simp [duffingLagrangian_apply]
  have hkin : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / 2) (deriv q t, q t, t) :=
    (contDiffAt_fst.pow 2).div_const 2
  have hpot : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ duffingPotential ω₀ α p.2.1)
      (deriv q t, q t, t) := by
    have hq_coord : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (deriv q t, q t, t) :=
      contDiffAt_snd.fst
    have hq2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ ω₀ ^ 2 * p.2.1 ^ 2 / 2)
        (deriv q t, q t, t) :=
      (contDiffAt_const.mul (hq_coord.pow 2)).div_const 2
    have hq4 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ α ^ 2 * p.2.1 ^ 4 / 4)
        (deriv q t, q t, t) :=
      (contDiffAt_const.mul (hq_coord.pow 4)).div_const 4
    simpa [duffingPotential_apply] using hq2.add hq4
  rw [hL, TauCeti.eulerLagrange1D_sub hkin hpot hq]
  have hm_kin : TauCeti.lagrangianMomentum (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / 2) q = deriv q := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) (deriv q s) (deriv q s) := by
      simpa using ((hasDerivAt_pow 2 (deriv q s)).div_const 2)
    exact hd.deriv
  have hel_kin : TauCeti.eulerLagrange1D (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 / 2) q t =
      deriv (deriv q) t := by
    rw [TauCeti.eulerLagrange1D_def, hm_kin, TauCeti.lagrangianPosDeriv_def]
    simp
  have hel_pot :
      TauCeti.eulerLagrange1D (fun p : ℝ × ℝ × ℝ ↦ duffingPotential ω₀ α p.2.1) q t =
        -(ω₀ ^ 2 * q t + α ^ 2 * q t ^ 3) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ duffingPotential ω₀ α p.2.1) =
        fun (_, y, s) ↦ (fun qt : ℝ × ℝ ↦ duffingPotential ω₀ α qt.1) (y, s) := rfl
    rw [heq,
      TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst
        (U := fun qt : ℝ × ℝ ↦ duffingPotential ω₀ α qt.1)]
    change -(deriv (fun y : ℝ ↦ duffingPotential ω₀ α y) (q t)) = _
    have hd : HasDerivAt (fun y : ℝ ↦ duffingPotential ω₀ α y)
        (ω₀ ^ 2 * q t + α ^ 2 * q t ^ 3) (q t) := by
      simp only [duffingPotential_apply]
      have h1 : HasDerivAt (fun y : ℝ ↦ ω₀ ^ 2 * y ^ 2 / 2) (ω₀ ^ 2 * q t) (q t) :=
        (((hasDerivAt_pow 2 (q t)).const_mul (ω₀ ^ 2)).div_const 2).congr_deriv
          (by simp; ring)
      have h2 : HasDerivAt (fun y : ℝ ↦ α ^ 2 * y ^ 4 / 4) (α ^ 2 * q t ^ 3) (q t) :=
        (((hasDerivAt_pow 4 (q t)).const_mul (α ^ 2)).div_const 4).congr_deriv
          (by simp; ring)
      exact h1.fun_add h2
    rw [hd.deriv]
  rw [hel_kin, hel_pot]; ring

private lemma lagrangianVelDeriv_rayleighGeneral (s α γ₀ γ₁ v y τ : ℝ) :
    TauCeti.lagrangianVelDeriv (rayleighGeneral s α γ₀ γ₁) v y τ =
      (3 * α * y + s * γ₁) * v + γ₀ * y + s * γ₁ * α * y ^ 2 := by
  rw [TauCeti.lagrangianVelDeriv_def]
  have hd : HasDerivAt (fun w : ℝ ↦ rayleighGeneral s α γ₀ γ₁ (w, y, τ))
      ((3 * α * y + s * γ₁) * v + γ₀ * y + s * γ₁ * α * y ^ 2) v := by
    simp only [rayleighGeneral_apply]
    have h1 : HasDerivAt (fun w : ℝ ↦ (3 * α * y + s * γ₁) * w ^ 2 / 2)
        ((3 * α * y + s * γ₁) * v) v :=
      (((hasDerivAt_pow 2 v).const_mul (3 * α * y + s * γ₁)).div_const 2).congr_deriv
        (by simp; ring)
    have h2 : HasDerivAt (fun w : ℝ ↦ (γ₀ * y + s * γ₁ * α * y ^ 2) * w)
        (γ₀ * y + s * γ₁ * α * y ^ 2) v := by
      simpa using (hasDerivAt_id v).const_mul (γ₀ * y + s * γ₁ * α * y ^ 2)
    exact (h1.fun_add h2).congr_deriv (by ring)
  exact hd.deriv

/-- Euler–Lagrange plus general Rayleigh force derivation of `GMEE01` (eq. 9). -/
theorem eulerLagrange_rayleighGeneral_eq_gmeeParamResidual (s α ω₀ γ₀ γ₁ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
      TauCeti.lagrangianVelDeriv (rayleighGeneral s α γ₀ γ₁) (deriv q t) (q t) t =
        gmeeParamResidual s α ω₀ γ₀ γ₁ q t := by
  rw [eulerLagrange1D_duffingLagrangian ω₀ α hq,
    lagrangianVelDeriv_rayleighGeneral, gmeeParamResidual_apply]
  ring

/-- Identification of the parameterized GMEE residual `gmeeParamResidual` (`GMEE01`, eq. 9)
with the standard GMEE residual `gmeeResidual` (`GMEE0`, eq. 1). -/
theorem gmeeParamResidual_eq_gmeeResidual (s α ω₀ γ₀ γ₁ : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    gmeeParamResidual s α ω₀ γ₀ γ₁ q t = gmeeResidual α (s * γ₁) (ω₀ ^ 2 + γ₀) q t := by
  simp only [gmeeParamResidual_apply, gmeeResidual_apply]; ring

/-- Euler–Lagrange plus corrected Rayleigh force `rayleighHO` derivation of `GMEE1`
(eqs. 11–15). -/
theorem eulerLagrange_rayleighHO_eq_gmeeHOResidual (s α ω₀ ζ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
      TauCeti.lagrangianVelDeriv (rayleighHO s α ζ) (deriv q t) (q t) t =
        gmeeHOResidual s α ω₀ ζ q t := by
  have hR : rayleighHO s α ζ = rayleighGeneral s α (ζ ^ 2) (2 * ζ) := by
    ext p; simp [rayleighHO_apply, rayleighGeneral_apply]; ring
  rw [hR, eulerLagrange_rayleighGeneral_eq_gmeeParamResidual s α ω₀ (ζ ^ 2) (2 * ζ) hq,
    gmeeParamResidual_apply, gmeeHOResidual_apply]
  ring

/-- Euler–Lagrange plus corrected Rayleigh force `rayleighDHOPlus` derivation of `GMEE2`
(eqs. 21–22). -/
theorem eulerLagrange_rayleighDHOPlus_eq_gmeeDHOResidual (α ω₀ ζ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
      TauCeti.lagrangianVelDeriv (rayleighDHOPlus α ζ) (deriv q t) (q t) t =
        gmeeDHOResidual α ω₀ ζ q t := by
  have hR : rayleighDHOPlus α ζ = rayleighGeneral 1 α (3 * ζ ^ 2) (4 * ζ) := by
    ext p; simp [rayleighDHOPlus_apply, rayleighGeneral_apply]
  rw [hR, eulerLagrange_rayleighGeneral_eq_gmeeParamResidual 1 α ω₀ (3 * ζ ^ 2) (4 * ζ) hq,
    gmeeParamResidual_apply, gmeeDHOResidual_apply]
  ring

/-- Euler–Lagrange plus Rayleigh force `rayleighMEE` derivation of `MEE1` (eqs. 27–28). -/
theorem eulerLagrange_rayleighMEE_eq_meeResidual (α ω₀ ζ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
      TauCeti.lagrangianVelDeriv (rayleighMEE α ζ) (deriv q t) (q t) t =
        meeResidual α ω₀ ζ q t := by
  have hR : rayleighMEE α ζ = rayleighGeneral 1 α (-(ζ ^ 2)) 0 := by
    ext p; simp [rayleighMEE_apply, rayleighGeneral_apply]; ring
  rw [hR, eulerLagrange_rayleighGeneral_eq_gmeeParamResidual 1 α ω₀ (-(ζ ^ 2)) 0 hq,
    gmeeParamResidual_apply, meeResidual_apply]
  ring

/-! ### Counterexamples to Printed Source Discrepancies -/

/-- Counterexample to the parameter identification `γ₀(ζ) = -ζ^2, γ₁(ζ) = 0` printed at
`GMEE-PDM.tex:154` for `GMEE1` (eq. 11): for `s = 1, α = 1, ω = 1, ζ = 1` and `q(t) = 1`,
`gmeeParamResidual 1 1 1 (-(1 ^ 2)) 0 (fun _ ↦ 1) 0 ≠ gmeeHOResidual 1 1 1 1 (fun _ ↦ 1) 0`
(the valid identification from `GMEE-PDM.tex:136` is `γ₀(ζ) = ζ^2, γ₁(ζ) = 2 ζ`). -/
theorem erratum_gmee1_param_identification_counterexample :
    ∃ (s α ω₀ ζ : ℝ) (q : ℝ → ℝ) (t : ℝ),
      s ^ 2 = 1 ∧ 0 < α ∧ 0 < ω₀ ∧ 0 < ζ ∧ ContDiffAt ℝ 2 q t ∧
        gmeeParamResidual s α ω₀ (-(ζ ^ 2)) 0 q t ≠ gmeeHOResidual s α ω₀ ζ q t := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiffAt_const, ?_⟩
  simp [gmeeParamResidual_apply, gmeeHOResidual_apply]
  norm_num

/-- Counterexample to the printed Rayleigh function `R1` (`GMEE-PDM.tex:161-163`, eq. 13),
which omits the factor `q` in `ζ^2 q q'`: for `s = 1, α = 1, ω = 1, ζ = 1` and the trivial
equilibrium `q(t) = 0`, `gmeeHOResidual 1 1 1 1 (fun _ ↦ 0) 0 = 0`, whereas the Euler–Lagrange
equation with `rayleighHOPaper` evaluates to `1 ≠ 0`. -/
theorem erratum_rayleighHO_printed_counterexample :
    ∃ (s α ω₀ ζ : ℝ) (q : ℝ → ℝ) (t : ℝ),
      s ^ 2 = 1 ∧ 0 < α ∧ 0 < ω₀ ∧ 0 < ζ ∧ ContDiffAt ℝ 2 q t ∧
        gmeeHOResidual s α ω₀ ζ q t = 0 ∧
        TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
          TauCeti.lagrangianVelDeriv (rayleighHOPaper s α ζ) (deriv q t) (q t) t ≠ 0 := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiffAt_const, ?_, ?_⟩
  · simp [gmeeHOResidual_apply]
  · rw [eulerLagrange1D_duffingLagrangian 1 1 contDiffAt_const, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ rayleighHOPaper 1 1 1 (w, (0 : ℝ), (0 : ℝ))) 1 0 := by
      rw [rayleighHOPaper_def]
      have h1 : HasDerivAt (fun w : ℝ ↦ (3 * 1 * 0 + 2 * 1 * 1) * w ^ 2 / 2) 0 0 :=
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * 1 * 0 + 2 * 1 * 1)).div_const 2).congr_deriv
          (by norm_num)
      have h2 : HasDerivAt (fun w : ℝ ↦ (1 ^ 2 + 2 * 1 * 1 * 1 * 0 ^ 2) * w) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (1 ^ 2 + 2 * 1 * 1 * 1 * 0 ^ 2)).congr_deriv
          (by norm_num)
      exact (h1.fun_add h2).congr_deriv (by norm_num)
    simp only [deriv_const', hd.deriv]
    norm_num

/-- Counterexample to the printed Rayleigh function `R2` (`GMEE-PDM.tex:263-266`, eq. 22),
which omits the factor `q` in `3 ζ^2 q q'`: for `α = 1, ω = 1, ζ = 1` and the trivial
equilibrium `q(t) = 0`, `gmeeDHOResidual 1 1 1 (fun _ ↦ 0) 0 = 0`, whereas the Euler–Lagrange
equation with `rayleighDHOPlusPaper` evaluates to `3 ≠ 0`. -/
theorem erratum_rayleighDHOPlus_printed_counterexample :
    ∃ (α ω₀ ζ : ℝ) (q : ℝ → ℝ) (t : ℝ),
      0 < α ∧ 0 < ω₀ ∧ 0 < ζ ∧ ContDiffAt ℝ 2 q t ∧
        gmeeDHOResidual α ω₀ ζ q t = 0 ∧
        TauCeti.eulerLagrange1D (duffingLagrangian ω₀ α) q t +
          TauCeti.lagrangianVelDeriv (rayleighDHOPlusPaper α ζ) (deriv q t) (q t) t ≠ 0 := by
  refine ⟨1, 1, 1, fun _ ↦ 0, 0, by norm_num, by norm_num, by norm_num,
    contDiffAt_const, ?_, ?_⟩
  · simp [gmeeDHOResidual_apply]
  · rw [eulerLagrange1D_duffingLagrangian 1 1 contDiffAt_const, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ rayleighDHOPlusPaper 1 1 (w, (0 : ℝ), (0 : ℝ))) 3 0 := by
      rw [rayleighDHOPlusPaper_def]
      have h1 : HasDerivAt (fun w : ℝ ↦ (3 * 1 * 0 + 4 * 1) * w ^ 2 / 2) 0 0 :=
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * 1 * 0 + 4 * 1)).div_const 2).congr_deriv
          (by norm_num)
      have h2 : HasDerivAt (fun w : ℝ ↦ (3 * 1 ^ 2 + 4 * 1 * 1 * 0 ^ 2) * w) 3 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (3 * 1 ^ 2 + 4 * 1 * 1 * 0 ^ 2)).congr_deriv
          (by norm_num)
      exact (h1.fun_add h2).congr_deriv (by norm_num)
    simp only [deriv_const', hd.deriv]
    norm_num

end Papers.arxiv_2109_12059
