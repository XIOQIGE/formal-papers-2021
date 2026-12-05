module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric W. Hester, Geoffrey M. Vasil, Martin
   Wechselberger, "On the stability of isothermal shocks in black hole accretion disks",
   arXiv:2112.01665 (v1), https://arxiv.org/abs/2112.01665, DOI:
   https://doi.org/10.1093/mnras/stac731. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2112_01665.Equations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth Subsonic and Supersonic Linear Stability (`arXiv:2112.01665v1`)

This module formalizes Section 3.2.2 and Appendix B of Hester, Vasil, and Wechselberger
(`arXiv:2112.01665v1`):

1. **Subsonic leading-order linear system and sound-wave PDE** (Eqs. (531)–(546)): advection of
   specific angular momentum perturbations $\tilde\ell$ along characteristics
   $\gamma'(t) = u(\gamma(t))$, positivity of the acoustic weight $h(u) = u - 1/u$ in the
   subsonic accretion regime $-1 < u < 0$, and derivation of the second-order sound-wave equation
   $\partial_t^2 \tilde u + \partial_r(2 u \partial_t \tilde u + u \partial_r(h \tilde u)) = 0$.
2. **Subsonic perturbation energy and exact dissipation identity** (Eqs. (550)–(562)):
   nonnegativity of the energy density $\mathcal{E} = \frac{1}{2}(h (\partial_t \tilde u)^2 -
   u (\partial_r(h \tilde u))^2)$, the exact pointwise and integrated energy identities (preserving
   the factor of $2$ in the bulk dissipation term $-2 \int (u'/|u|)(\partial_t \tilde u)^2\,dr$),
   boundary cancellation at the sonic point $h(r_*) = 0$, subsonic energy decay ($u' \ge 0$), and
   supersonic energy growth ($u' \le 0$).
3. **Supersonic normal modes and Liouville–Sturm–Liouville reduction** (Eqs. (566)–(578)):
   stream-function reduction $\psi = \int \tilde u\,dr$, the Liouville coordinate
   $x(r) = \int_{r_h}^r \frac{-u}{u^2 - 1}\,ds$, exact equivalence with the Sturm–Liouville ODE
   $w''(x) = (\lambda^2 / u(r(x))^2) w(x)$ via $\psi(r(x)) = w(x) e^{\lambda x}$, and rigorous
   nonexistence of zero-Dirichlet modes for $\lambda \ge 0$ via blowup of $|\tilde u(r)|$ as
   $r \to r_*^-$.
4. **WKB asymptotic analysis near the sonic point** (Appendix B, Eqs. (1002)–(1035)): exact
   verification of the WKB ansatz $w(x) = A \exp(-|\lambda| x - f(x))$, the phase correction
   $f(x) = \frac{\lambda^2}{2(|\lambda| + u'_*)} e^{-2 u'_* x}$, and the positive sonic-point
   velocity limit $\tilde u_{\mathrm{WKB}}(x) \to \frac{\lambda^2}{2(\lambda + u'_*)} > 0$ for
   $\lambda > 0$ (preserving the factor of $2$ in the denominator).

## Main declarations

* `Papers.arxiv_2112_01665.subsonicSoundWeight`: acoustic weight $h(u) = u - 1/u$.
* `Papers.arxiv_2112_01665.angMomPerturbation_const_along_characteristic`: constancy of
  $\tilde\ell$ along characteristics $\gamma'(t) = u(\gamma(t))$.
* `Papers.arxiv_2112_01665.sound_wave_pde_of_linear_system`: derivation of Eq. (545).
* `Papers.arxiv_2112_01665.energyDensity`, `Papers.arxiv_2112_01665.subsonicEnergy`,
  `Papers.arxiv_2112_01665.hasDerivAt_subsonicEnergy`: energy functional and exact dissipation
  identity (Eqs. (550)–(562)).
* `Papers.arxiv_2112_01665.liouvilleCoord`, `Papers.arxiv_2112_01665.liouville_transform_iff`,
  `Papers.arxiv_2112_01665.liouville_isSturmLiouvilleSolOn`: Liouville transformation to
  `ODE.IsSturmLiouvilleSolOn`.
* `Papers.arxiv_2112_01665.supersonic_nonneg_mode_blowup_at_sonic`: rigorous blowup at $r_*$ for
  all nontrivial modes with $\lambda \ge 0$ and $w(0) = 0$.
* `Papers.arxiv_2112_01665.wkbPhaseCorrection`, `Papers.arxiv_2112_01665.wkbVelocityLeading`,
  `Papers.arxiv_2112_01665.tendsto_wkbVelocityLeading_atTop`: Appendix B WKB analysis.

## Source correspondence

- Compiled source: `black-hole-paper.tex` (v1),
  `\label{sec:smooth-stability}` (L524–L590), `\label{sec:smooth-supersonic}` (L994–L1036).

## Formalization Notes

- In Eq. (555) (L555), the bulk dissipation integral is written
  $-\int_{r_*}^\infty \frac{u'}{|u|}(\partial_t \tilde u)^2\,dr$, omitting the factor of $2$
  arising from $(u h)' - 2 h u' = 2 u' / u = -2 u' / |u|$ for $u < 0$.
- In Eqs. (1031)–(1032) (L1031–L1032), the leading WKB velocity amplitude is written
  $\frac{\lambda^2}{\lambda + \partial_r u}$ instead of
  $\frac{\lambda^2}{2(\lambda + \partial_r u)}$, dropping the factor of $2$ in the denominator
  of Eq. (1006).
-/

public section

namespace Papers.arxiv_2112_01665

open Real Set Filter MeasureTheory

/-! ### Acoustic Weight and Subsonic Linear System (Eqs. (531)–(546)) -/

/-- Acoustic wave-speed weight `h(u) = u - 1 / u` in Section 3.2.2 (Eq. (551)). -/
noncomputable def subsonicSoundWeight (u : ℝ) : ℝ :=
  u - 1 / u

theorem subsonicSoundWeight_def (u : ℝ) :
    subsonicSoundWeight u = u - 1 / u := by rfl

@[simp, grind =]
theorem subsonicSoundWeight_apply (u : ℝ) :
    subsonicSoundWeight u = u - 1 / u := by rfl

theorem subsonicSoundWeight_neg_one :
    subsonicSoundWeight (-1) = 0 := by
  rw [subsonicSoundWeight_apply]
  norm_num

/-- In the subsonic accretion regime `-1 < u < 0`, `h(u) = u - 1 / u > 0` (Eq. (551)). -/
theorem subsonicSoundWeight_pos_of_subsonic {u : ℝ} (hu1 : -1 < u) (hu0 : u < 0) :
    0 < subsonicSoundWeight u := by
  rw [subsonicSoundWeight_apply]
  have hne : u ≠ 0 := hu0.ne
  have heq : u - 1 / u = ((u - 1) * (u + 1) * u) / u ^ 2 := by field_simp [hne]; ring
  rw [heq]
  exact div_pos (by nlinarith) (sq_pos_of_ne_zero hne)

/-- In the supersonic accretion regime `u < -1`, `h(u) = u - 1 / u < 0`. -/
theorem subsonicSoundWeight_neg_of_supersonic {u : ℝ} (hu1 : u < -1) :
    subsonicSoundWeight u < 0 := by
  rw [subsonicSoundWeight_apply]
  have hne : u ≠ 0 := by linarith
  have heq : u - 1 / u = ((u - 1) * (u + 1) * u) / u ^ 2 := by field_simp [hne]; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero hne)

/-- Radial derivative of `h(u(r)) = u(r) - 1 / u(r)`: `∂_r h = u' (1 + 1 / u^2)`. -/
theorem hasDerivAt_subsonicSoundWeight {u : ℝ → ℝ} {u' r : ℝ} (hu : u r ≠ 0)
    (hdu : HasDerivAt u u' r) :
    HasDerivAt (fun s ↦ subsonicSoundWeight (u s)) (u' * (1 + 1 / u r ^ 2)) r := by
  refine ((hdu.sub (hdu.inv hu)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [subsonicSoundWeight_apply, one_div])
  field_simp [hu]; ring

/-- Reduction of the linearized continuity equation with steady logarithmic density
`δ_0(r) = -log(-r u(r))` (`hasDerivAt_logDensitySteady`) to Eq. (532). -/
theorem linear_continuity_of_logDensitySteady {u u' tu tδ_t tδ_r tu_r r : ℝ}
    (hr : r ≠ 0) (hu : u ≠ 0) :
    tδ_t + tu * (-(1 / r) - u' / u) + u * tδ_r + tu_r + tu / r =
      tδ_t + u * tδ_r + tu_r - (u' / u) * tu := by
  field_simp [hr, hu]; ring

/-- Advection of specific angular momentum perturbations `(∂_t + u ∂_r) ℓ̃ = 0` (Eq. (536)):
along any characteristic curve `γ` satisfying `γ'(t) = u(γ(t))` on a convex interval `I`,
`t ↦ ℓ̃(t, γ(t))` is constant. -/
theorem angMomPerturbation_const_along_characteristic {I : Set ℝ} (hI : Convex ℝ I)
    {u γ : ℝ → ℝ} {tℓ tℓ_t tℓ_r : ℝ → ℝ → ℝ}
    (hγ : ∀ t ∈ I, HasDerivAt γ (u (γ t)) t)
    (hf : ∀ t ∈ I, HasFDerivAt (Function.uncurry tℓ)
      (tℓ_t t (γ t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        tℓ_r t (γ t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, γ t))
    (hadv : ∀ t ∈ I, tℓ_t t (γ t) + u (γ t) * tℓ_r t (γ t) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    tℓ t₁ (γ t₁) = tℓ t₂ (γ t₂) := by
  have hderiv : ∀ t ∈ I, HasDerivWithinAt (fun τ ↦ tℓ τ (γ τ)) 0 I t := fun t ht ↦ by
    have hcomp := ((hf t ht).comp t ((hasDerivAt_id t).prodMk (hγ t ht))).hasDerivAt
    refine (hcomp.congr_deriv ?_).hasDerivWithinAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    linear_combination hadv t ht
  have hdist := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 0)
    (fun _ _ ↦ norm_zero.le) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist
  exact hdist.symm

/-- Pointwise algebraic elimination of `∂_r δ̃` between Eq. (532) and Eq. (534) (with `ℓ̃ = 0`),
expressing `∂_t δ̃ = u ∂_t ũ + u ∂_r(h ũ)`. -/
theorem linear_elimination_time_deriv_density {u u' tu tu_t tu_r tδ_t tδ_r : ℝ} (hu : u ≠ 0)
    (hcont : tδ_t + u * tδ_r + tu_r - (u' / u) * tu = 0)
    (hmom : tδ_r + tu_t + u' * tu + u * tu_r = 0) :
    tδ_t = u * tu_t + u * (u' * (1 + 1 / u ^ 2) * tu + subsonicSoundWeight u * tu_r) := by
  rw [subsonicSoundWeight_apply]
  field_simp [hu] at hcont ⊢
  linear_combination hcont - u ^ 2 * hmom

/-- Derivation of the second-order sound-wave equation (Eq. (545)):
`∂_t^2 ũ + ∂_r(2 u ∂_t ũ + u ∂_r(h ũ)) = 0` from the linear continuity and radial momentum
equations (Eqs. (532) and (534) with `ℓ̃ = 0`) and Schwarz mixed-partial symmetry. -/
theorem sound_wave_pde_of_linear_system {u : ℝ → ℝ} {tu tδ : ℝ → ℝ → ℝ}
    {u' t r u_tt u_tr u_rt δ_tr δ_rt : ℝ}
    (hdu : HasDerivAt u u' r) (hu : u r ≠ 0)
    (hdu_near : ∀ᶠ s in nhds r, DifferentiableAt ℝ u s)
    (htu_t0 : HasDerivAt (fun τ ↦ tu τ r) (deriv (fun τ ↦ tu τ r) t) t)
    (h_tr : HasDerivAt (fun s ↦ deriv (fun τ ↦ tδ τ s) t) δ_tr r)
    (h_rt : HasDerivAt (fun τ ↦ deriv (fun s ↦ tδ τ s) r) δ_rt t)
    (hu_tt : HasDerivAt (fun τ ↦ deriv (fun σ ↦ tu σ r) τ) u_tt t)
    (hu_tr : HasDerivAt (fun s ↦ deriv (fun τ ↦ tu τ s) t) u_tr r)
    (hu_rt : HasDerivAt (fun τ ↦ deriv (fun s ↦ tu τ s) r) u_rt t)
    (hschwarz_δ : δ_tr = δ_rt) (hschwarz_u : u_tr = u_rt)
    (htu_r_near : ∀ᶠ s in nhds r, DifferentiableAt ℝ (fun y ↦ tu t y) s)
    (hcont_near : ∀ᶠ s in nhds r,
      deriv (fun τ ↦ tδ τ s) t + u s * deriv (fun y ↦ tδ t y) s +
        deriv (fun y ↦ tu t y) s - (deriv u s / u s) * tu t s = 0)
    (hmom_near_r : ∀ᶠ s in nhds r,
      deriv (fun y ↦ tδ t y) s + deriv (fun τ ↦ tu τ s) t +
        deriv u s * tu t s + u s * deriv (fun y ↦ tu t y) s = 0)
    (hmom_near_t : ∀ᶠ τ in nhds t,
      deriv (fun s ↦ tδ τ s) r + deriv (fun σ ↦ tu σ r) τ +
        u' * tu τ r + u r * deriv (fun s ↦ tu τ s) r = 0) :
    u_tt + deriv (fun s ↦ 2 * u s * deriv (fun τ ↦ tu τ s) t +
      u s * deriv (fun y ↦ subsonicSoundWeight (u y) * tu t y) s) r = 0 := by
  have hflux_eq : ∀ᶠ s in nhds r,
      deriv (fun τ ↦ tδ τ s) t = u s * deriv (fun τ ↦ tu τ s) t +
        u s * deriv (fun y ↦ subsonicSoundWeight (u y) * tu t y) s := by
    filter_upwards [hcont_near, hmom_near_r, hdu.continuousAt.eventually_ne hu,
      hdu_near, htu_r_near] with s hcs hms hus hds hts
    have hprod_deriv :
        deriv (fun y ↦ subsonicSoundWeight (u y) * tu t y) s =
          deriv u s * (1 + 1 / u s ^ 2) * tu t s +
            subsonicSoundWeight (u s) * deriv (fun y ↦ tu t y) s :=
      ((hasDerivAt_subsonicSoundWeight hus hds.hasDerivAt).mul hts.hasDerivAt).deriv
    rw [hprod_deriv]
    exact linear_elimination_time_deriv_density hus hcs hms
  have h_tr_flux := h_tr.congr_of_eventuallyEq (Filter.EventuallyEq.symm hflux_eq)
  have h_rt_sum := ((h_rt.add hu_tt).add (htu_t0.const_mul u')).add (hu_rt.const_mul (u r))
  have h_rt_zero := h_rt_sum.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hmom_near_t)
  have h_tot : HasDerivAt
      (fun s ↦ 2 * u s * deriv (fun τ ↦ tu τ s) t +
        u s * deriv (fun y ↦ subsonicSoundWeight (u y) * tu t y) s)
      (δ_tr + (u' * deriv (fun τ ↦ tu τ r) t + u r * u_tr)) r :=
    ((h_tr_flux.add (hdu.mul hu_tr)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [h_tot.deriv, hschwarz_δ, hschwarz_u]; linarith

/-! ### Subsonic Energy Functional and Exact Dissipation Identity (Eqs. (550)–(562)) -/

/-- Pointwise perturbation energy density
`ℰ = (1/2) (h(u) (∂_t ũ)^2 - u (∂_r(h(u) ũ))^2)` in Eq. (550). -/
noncomputable def energyDensity (u u_t hx_r : ℝ) : ℝ :=
  (1 / 2) * (subsonicSoundWeight u * u_t ^ 2 - u * hx_r ^ 2)

theorem energyDensity_def (u u_t hx_r : ℝ) :
    energyDensity u u_t hx_r = (1 / 2) * (subsonicSoundWeight u * u_t ^ 2 - u * hx_r ^ 2) := by rfl

@[simp, grind =]
theorem energyDensity_apply (u u_t hx_r : ℝ) :
    energyDensity u u_t hx_r = (1 / 2) * (subsonicSoundWeight u * u_t ^ 2 - u * hx_r ^ 2) := by rfl

/-- In the subsonic accretion regime `-1 ≤ u < 0`, `energyDensity u u_t hx_r ≥ 0`. -/
theorem energyDensity_nonneg_of_subsonic {u u_t hx_r : ℝ} (hu1 : -1 ≤ u) (hu0 : u < 0) :
    0 ≤ energyDensity u u_t hx_r := by
  rw [energyDensity_apply]
  have hh : 0 ≤ subsonicSoundWeight u := by
    rcases eq_or_lt_of_le hu1 with rfl | hgt
    · rw [subsonicSoundWeight_neg_one]
    · exact (subsonicSoundWeight_pos_of_subsonic hgt hu0).le
  nlinarith [sq_nonneg u_t, sq_nonneg hx_r]

/-- Pointwise acoustic energy flux `ℱ = -u h (∂_r(h ũ) + ∂_t ũ) ∂_t ũ` in Eq. (555). -/
noncomputable def energyFlux (u u_t hx_r : ℝ) : ℝ :=
  -u * subsonicSoundWeight u * (hx_r + u_t) * u_t

theorem energyFlux_def (u u_t hx_r : ℝ) :
    energyFlux u u_t hx_r = -u * subsonicSoundWeight u * (hx_r + u_t) * u_t := by rfl

@[simp, grind =]
theorem energyFlux_apply (u u_t hx_r : ℝ) :
    energyFlux u u_t hx_r = -u * subsonicSoundWeight u * (hx_r + u_t) * u_t := by rfl

theorem energyFlux_eq_zero_at_sonic {u u_t hx_r : ℝ} (hu : u = -1) :
    energyFlux u u_t hx_r = 0 := by
  rw [energyFlux_apply, hu, subsonicSoundWeight_neg_one]; ring

/-- Exact pointwise energy-dissipation identity (fixing the missing factor of `2` in Eq. (555)):
for `u(r) < 0`, `∂_t ℰ = ∂_r ℱ - 2 (u'(r) / |u(r)|) (∂_t ũ)^2` whenever the sound-wave PDE
holds. -/
theorem hasDerivAt_energyDensity_t_eq_flux_sub_dissipation
    {u : ℝ → ℝ} {u_t hx_r : ℝ → ℝ → ℝ} {u' u_tt u_tr hx_rt hx_rr t r : ℝ}
    (hu : u r < 0) (hdu : HasDerivAt u u' r)
    (hu_tt : HasDerivAt (fun τ ↦ u_t τ r) u_tt t)
    (hu_tr : HasDerivAt (fun s ↦ u_t t s) u_tr r)
    (hhx_rt : HasDerivAt (fun τ ↦ hx_r τ r) hx_rt t)
    (hhx_rr : HasDerivAt (fun s ↦ hx_r t s) hx_rr r)
    (hmixed : hx_rt = u' * (1 + 1 / u r ^ 2) * u_t t r + subsonicSoundWeight (u r) * u_tr)
    (hpde : u_tt + (2 * u' * u_t t r + 2 * u r * u_tr + u' * hx_r t r + u r * hx_rr) = 0) :
    let fluxDeriv := -(2 * u r * u') * (hx_r t r + u_t t r) * u_t t r -
      u r * subsonicSoundWeight (u r) * (hx_rr + u_tr) * u_t t r -
      u r * subsonicSoundWeight (u r) * (hx_r t r + u_t t r) * u_tr
    HasDerivAt (fun τ ↦ energyDensity (u r) (u_t τ r) (hx_r τ r))
      (fluxDeriv - 2 * (u' / |u r|) * u_t t r ^ 2) t ∧
    HasDerivAt (fun s ↦ energyFlux (u s) (u_t t s) (hx_r t s)) fluxDeriv r := by
  intro fluxDeriv
  have hune : u r ≠ 0 := hu.ne
  have h_ut_sq : HasDerivAt (fun τ ↦ u_t τ r ^ 2) (2 * u_t t r * u_tt) t :=
    (hu_tt.pow 2).congr_deriv (by simp)
  have h_hx_sq : HasDerivAt (fun τ ↦ hx_r τ r ^ 2) (2 * hx_r t r * hx_rt) t :=
    (hhx_rt.pow 2).congr_deriv (by simp)
  have he_t : HasDerivAt (fun τ ↦ energyDensity (u r) (u_t τ r) (hx_r τ r))
      ((1 / 2) * (subsonicSoundWeight (u r) * (2 * u_t t r * u_tt) -
        u r * (2 * hx_r t r * hx_rt))) t := by
    refine (((h_ut_sq.const_mul (subsonicSoundWeight (u r))).sub
      (h_hx_sq.const_mul (u r))).const_mul (1 / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [energyDensity_apply])
  have huh : HasDerivAt (fun s ↦ -u s * subsonicSoundWeight (u s)) (-(2 * u r * u')) r := by
    refine (hdu.neg.mul (hasDerivAt_subsonicSoundWeight hune hdu)).congr_deriv ?_
    simp only [Pi.neg_apply, subsonicSoundWeight_apply]
    field_simp [hune]; ring
  have hF_r : HasDerivAt (fun s ↦ energyFlux (u s) (u_t t s) (hx_r t s)) fluxDeriv r := by
    refine (((huh.mul (hhx_rr.add hu_tr)).mul hu_tr).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [energyFlux_apply])
    dsimp only [fluxDeriv, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
  refine ⟨he_t.congr_deriv ?_, hF_r⟩
  dsimp only [fluxDeriv]
  rw [abs_of_neg hu, hmixed, subsonicSoundWeight_apply,
    show u_tt = -(2 * u' * u_t t r + 2 * u r * u_tr + u' * hx_r t r + u r * hx_rr) by linarith]
  field_simp [hune]; ring

/-- Integrated perturbation energy functional `E_{[a, b]}(t)` (Eq. (550)). -/
noncomputable def subsonicEnergy (u : ℝ → ℝ) (tu : ℝ → ℝ → ℝ) (a b t : ℝ) : ℝ :=
  ∫ r in a..b, energyDensity (u r) (deriv (fun τ ↦ tu τ r) t)
    (deriv (fun s ↦ subsonicSoundWeight (u s) * tu t s) r)

theorem subsonicEnergy_def (u : ℝ → ℝ) (tu : ℝ → ℝ → ℝ) (a b t : ℝ) :
    subsonicEnergy u tu a b t =
      ∫ r in a..b, energyDensity (u r) (deriv (fun τ ↦ tu τ r) t)
        (deriv (fun s ↦ subsonicSoundWeight (u s) * tu t s) r) := by rfl

/-- Nonnegativity of `subsonicEnergy` on `[a, b]` (`a ≤ b`) in the subsonic regime `-1 ≤ u < 0`. -/
theorem subsonicEnergy_nonneg {u : ℝ → ℝ} {tu : ℝ → ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hu : ∀ r ∈ Icc a b, -1 ≤ u r ∧ u r < 0) :
    0 ≤ subsonicEnergy u tu a b t := by
  rw [subsonicEnergy_def]
  exact intervalIntegral.integral_nonneg hab fun r hr ↦
    energyDensity_nonneg_of_subsonic (hu r hr).1 (hu r hr).2

private theorem hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {a b t₀ δ : ℝ} (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc (t₀ - δ) (t₀ + δ) ×ˢ uIcc a b))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (t₀ - δ) (t₀ + δ) ×ˢ uIcc a b))
    (hdiff : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ r ∈ uIcc a b,
      HasDerivAt (fun τ ↦ F τ r) (F' t r) t) :
    HasDerivAt (fun t ↦ ∫ r in a..b, F t r) (∫ r in a..b, F' t₀ r) t₀ := by
  have hcomp_ne : ((Icc (t₀ - δ) (t₀ + δ)) ×ˢ uIcc a b).Nonempty :=
    ⟨(t₀, a), ⟨by linarith, by linarith⟩, left_mem_uIcc⟩
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_isMaxOn hcomp_ne
    (continuous_norm.comp_continuousOn hF'_cont)
  have hs_nhds : Ioo (t₀ - δ) (t₀ + δ) ∈ nhds t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (F t) (volume.restrict (uIoc a b)) := by
    filter_upwards [hs_nhds] with t ht
    exact ((hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr ↦ ⟨Ioo_subset_Icc_self ht, hr⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F t₀) volume a b :=
    (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr ↦ ⟨⟨by linarith, by linarith⟩, hr⟩)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (uIoc a b)) :=
    ((hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr ↦ ⟨⟨by linarith, by linarith⟩, hr⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas
    (Filter.Eventually.of_forall fun r hr t ht ↦
      hp₀_max (a := (t, r)) ⟨Ioo_subset_Icc_self ht, uIoc_subset_uIcc hr⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun r hr t ht ↦
      hdiff t (Ioo_subset_Icc_self ht) r (uIoc_subset_uIcc hr))).2

/-- Exact finite-interval energy-dissipation identity (Eq. (555) with corrected factor of `2`):
`d/dt E_{[a, b]}(t₀) = ℱ(t₀, b) - ℱ(t₀, a) - 2 ∫_a^b (u'(r) / |u(r)|) (∂_t ũ(t₀, r))^2 dr`. -/
theorem hasDerivAt_subsonicEnergy {u u' : ℝ → ℝ} {tu : ℝ → ℝ → ℝ} {a b t₀ δ : ℝ}
    (hδ : 0 < δ)
    (hE_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ energyDensity (u p.2) (deriv (fun τ ↦ tu τ p.2) p.1)
        (deriv (fun s ↦ subsonicSoundWeight (u s) * tu p.1 s) p.2))
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ uIcc a b))
    (hdE_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ energyDensity (u p.2) (deriv (fun σ ↦ tu σ p.2) τ)
        (deriv (fun s ↦ subsonicSoundWeight (u s) * tu τ s) p.2)) p.1)
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ uIcc a b))
    (hE_diff : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ r ∈ uIcc a b,
      HasDerivAt (fun τ ↦ energyDensity (u r) (deriv (fun σ ↦ tu σ r) τ)
        (deriv (fun s ↦ subsonicSoundWeight (u s) * tu τ s) r))
        (deriv (fun τ ↦ energyDensity (u r) (deriv (fun σ ↦ tu σ r) τ)
          (deriv (fun s ↦ subsonicSoundWeight (u s) * tu τ s) r)) t) t)
    (hF_diff : ∀ r ∈ uIcc a b,
      HasDerivAt (fun s ↦ energyFlux (u s) (deriv (fun τ ↦ tu τ s) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) s))
        (deriv (fun s ↦ energyFlux (u s) (deriv (fun τ ↦ tu τ s) t₀)
          (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) s)) r) r)
    (hF'_cont : ContinuousOn
      (fun r ↦ deriv (fun s ↦ energyFlux (u s) (deriv (fun τ ↦ tu τ s) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) s)) r) (uIcc a b))
    (hdiss_cont : ContinuousOn
      (fun r ↦ 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2) (uIcc a b))
    (hpt : ∀ r ∈ uIcc a b,
      deriv (fun τ ↦ energyDensity (u r) (deriv (fun σ ↦ tu σ r) τ)
        (deriv (fun s ↦ subsonicSoundWeight (u s) * tu τ s) r)) t₀ =
      deriv (fun s ↦ energyFlux (u s) (deriv (fun τ ↦ tu τ s) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) s)) r -
      2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2) :
    HasDerivAt (subsonicEnergy u tu a b)
      (energyFlux (u b) (deriv (fun τ ↦ tu τ b) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) b) -
       energyFlux (u a) (deriv (fun τ ↦ tu τ a) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) a) -
       ∫ r in a..b, 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2) t₀ := by
  have hE_unc : ContinuousOn (Function.uncurry fun t r ↦ energyDensity (u r)
      (deriv (fun τ ↦ tu τ r) t) (deriv (fun s ↦ subsonicSoundWeight (u s) * tu t s) r)) _ :=
    hE_cont
  have hdE_unc : ContinuousOn (Function.uncurry fun t r ↦ deriv (fun τ ↦ energyDensity (u r)
      (deriv (fun σ ↦ tu σ r) τ) (deriv (fun s ↦ subsonicSoundWeight (u s) * tu τ s) r)) t) _ :=
    hdE_cont
  have hint_deriv := hasDerivAt_intervalIntegral_of_continuousOn hδ hE_unc hdE_unc hE_diff
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_diff hF'_cont.intervalIntegrable
  rw [intervalIntegral.integral_congr (μ := volume) hpt,
    intervalIntegral.integral_sub hF'_cont.intervalIntegrable hdiss_cont.intervalIntegrable,
    hftc] at hint_deriv
  exact hint_deriv

/-- Subsonic energy decay (Section 3.2.2, L558–L559): on `[a, b]` (`a ≤ b`) with `0 ≤ u'`, if
the net outgoing boundary flux `ℱ(t, b) - ℱ(t, a) ≤ 0` (e.g. `u a = -1` at the sonic point and
`ℱ(t, b) ≤ 0`), then the energy derivative is nonpositive (`≤ 0`). -/
theorem subsonicEnergy_deriv_nonpos_of_monotone {u u' : ℝ → ℝ} {tu : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a ≤ b) (hu' : ∀ r ∈ Icc a b, 0 ≤ u' r)
    (hflux : energyFlux (u b) (deriv (fun τ ↦ tu τ b) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) b) -
      energyFlux (u a) (deriv (fun τ ↦ tu τ a) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) a) ≤ 0) :
    energyFlux (u b) (deriv (fun τ ↦ tu τ b) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) b) -
      energyFlux (u a) (deriv (fun τ ↦ tu τ a) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) a) -
      ∫ r in a..b, 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2 ≤ 0 := by
  have hint_nonneg : 0 ≤ ∫ r in a..b, 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun r hr ↦
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (hu' r hr) (abs_nonneg _))) (sq_nonneg _)
  linarith

/-- Supersonic energy growth when decelerating (`u' ≤ 0`, Eq. (562)): on `[a, b]` (`a ≤ b`), if
`u' ≤ 0` and `0 ≤ ℱ(t, b) - ℱ(t, a)`, then the energy derivative is nonnegative (`≥ 0`). -/
theorem subsonicEnergy_deriv_nonneg_of_antitone {u u' : ℝ → ℝ} {tu : ℝ → ℝ → ℝ} {a b t₀ : ℝ}
    (hab : a ≤ b) (hu' : ∀ r ∈ Icc a b, u' r ≤ 0)
    (hflux : 0 ≤ energyFlux (u b) (deriv (fun τ ↦ tu τ b) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) b) -
      energyFlux (u a) (deriv (fun τ ↦ tu τ a) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) a)) :
    0 ≤ energyFlux (u b) (deriv (fun τ ↦ tu τ b) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) b) -
      energyFlux (u a) (deriv (fun τ ↦ tu τ a) t₀)
        (deriv (fun y ↦ subsonicSoundWeight (u y) * tu t₀ y) a) -
      ∫ r in a..b, 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2 := by
  have hint_neg : 0 ≤ ∫ r in a..b, -(2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2) :=
    intervalIntegral.integral_nonneg hab fun r hr ↦ by
      have hle : 2 * (u' r / |u r|) * deriv (fun τ ↦ tu τ r) t₀ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (hu' r hr)
            (abs_nonneg _)))
          (sq_nonneg _)
      linarith
  rw [intervalIntegral.integral_neg] at hint_neg
  linarith

/-! ### Supersonic Normal Modes & Liouville–Sturm–Liouville Reduction (Eqs. (566)–(578)) -/

/-- Integrated stream-function reduction (Eqs. (566) and (571)): if `ψ' = ũ` and
`λ^2 ψ + u ∂_r(2 λ ψ + h ψ') = C` (constant) on a neighborhood of `r`, then `ũ` solves the
normal-mode ODE `λ^2 ũ + ∂_r(2 u λ ũ + u ∂_r(h ũ)) = 0`. -/
theorem normal_mode_of_integrated_stream {u ψ : ℝ → ℝ} {lam C r : ℝ}
    (hψ_diff : ∀ᶠ s in nhds r, DifferentiableAt ℝ ψ s)
    (hhψ'_diff : ∀ᶠ s in nhds r,
      DifferentiableAt ℝ (fun y ↦ subsonicSoundWeight (u y) * deriv ψ y) s)
    (hψ_ode : ∀ᶠ s in nhds r,
      lam ^ 2 * ψ s + u s * deriv (fun y ↦ 2 * lam * ψ y +
        subsonicSoundWeight (u y) * deriv ψ y) s = C)
    (hflux_diff : DifferentiableAt ℝ
      (fun s ↦ u s * deriv (fun y ↦ 2 * lam * ψ y + subsonicSoundWeight (u y) * deriv ψ y) s) r) :
    lam ^ 2 * deriv ψ r + deriv (fun s ↦ 2 * u s * lam * deriv ψ s +
      u s * deriv (fun y ↦ subsonicSoundWeight (u y) * deriv ψ y) s) r = 0 := by
  have hd_const := (hasDerivAt_const r C).congr_of_eventuallyEq hψ_ode
  have hd_sum := (hψ_diff.self_of_nhds.hasDerivAt.const_mul (lam ^ 2)).add hflux_diff.hasDerivAt
  have hcongr_inner :
      (fun s ↦ u s * deriv (fun y ↦ 2 * lam * ψ y + subsonicSoundWeight (u y) * deriv ψ y) s)
        =ᶠ[nhds r] (fun s ↦ 2 * u s * lam * deriv ψ s +
          u s * deriv (fun y ↦ subsonicSoundWeight (u y) * deriv ψ y) s) := by
    filter_upwards [hψ_diff, hhψ'_diff] with s hs h2
    have h1 := hs.hasDerivAt.const_mul (2 * lam)
    have hsum_deriv :
        deriv (fun y ↦ 2 * lam * ψ y + subsonicSoundWeight (u y) * deriv ψ y) s =
          2 * lam * deriv ψ s + deriv (fun y ↦ subsonicSoundWeight (u y) * deriv ψ y) s :=
      (h1.add h2.hasDerivAt).deriv
    rw [hsum_deriv]; ring
  have hsum0 := hd_sum.unique hd_const
  rwa [hcongr_inner.deriv_eq] at hsum0

/-- Liouville spatial coordinate `x(r) = ∫_{r_h}^r (-u(s)) / (u(s)^2 - 1) ds` (Eq. (577)). -/
noncomputable def liouvilleCoord (u : ℝ → ℝ) (rH r : ℝ) : ℝ :=
  ∫ s in rH..r, (-u s) / (u s ^ 2 - 1)

theorem liouvilleCoord_def (u : ℝ → ℝ) (rH r : ℝ) :
    liouvilleCoord u rH r = ∫ s in rH..r, (-u s) / (u s ^ 2 - 1) := by rfl

theorem liouvilleCoord_self (u : ℝ → ℝ) (rH : ℝ) :
    liouvilleCoord u rH rH = 0 := by
  rw [liouvilleCoord_def, intervalIntegral.integral_same]

/-- Derivative and positivity of `liouvilleCoord` in the supersonic regime `u < -1` (Eq. (577)). -/
theorem hasDerivAt_liouvilleCoord {u : ℝ → ℝ} {a b rH r : ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hu_sup : ∀ s ∈ Icc a b, u s < -1)
    (hrH : rH ∈ Icc a b) (hr : r ∈ Ioo a b) :
    HasDerivAt (liouvilleCoord u rH) ((-u r) / (u r ^ 2 - 1)) r ∧
      0 < (-u r) / (u r ^ 2 - 1) := by
  have hden_ne : ∀ s ∈ Icc a b, u s ^ 2 - 1 ≠ 0 := fun s hs ↦ by nlinarith [hu_sup s hs]
  have hf_cont : ContinuousOn (fun s ↦ (-u s) / (u s ^ 2 - 1)) (Icc a b) :=
    hu_cont.neg.div ((hu_cont.pow 2).sub continuousOn_const) hden_ne
  have hint : IntervalIntegrable (fun s ↦ (-u s) / (u s ^ 2 - 1)) volume rH r :=
    (hf_cont.mono (uIcc_subset_Icc hrH (Ioo_subset_Icc_self hr))).intervalIntegrable
  have hcb := (hf_cont r (Ioo_subset_Icc_self hr)).continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hsm : StronglyMeasurableAtFilter (fun s ↦ (-u s) / (u s ^ 2 - 1)) (nhds r) volume :=
    ⟨Icc a b, Icc_mem_nhds hr.1 hr.2, hf_cont.aestronglyMeasurable measurableSet_Icc⟩
  refine ⟨intervalIntegral.integral_hasDerivAt_right hint hsm hcb, ?_⟩
  have hlt := hu_sup r (Ioo_subset_Icc_self hr)
  exact div_pos (by linarith) (by nlinarith)

/-- Strict positivity of `liouvilleCoord u rH r` for `rH < r` when `u < -1` on `[rH, r]`. -/
theorem liouvilleCoord_pos {u : ℝ → ℝ} {rH r : ℝ} (hHr : rH < r)
    (hu_cont : ContinuousOn u (Icc rH r)) (hu_sup : ∀ s ∈ Icc rH r, u s < -1) :
    0 < liouvilleCoord u rH r := by
  have hden_ne : ∀ s ∈ Icc rH r, u s ^ 2 - 1 ≠ 0 := fun s hs ↦ by nlinarith [hu_sup s hs]
  have hf_cont : ContinuousOn (fun s ↦ (-u s) / (u s ^ 2 - 1)) (Icc rH r) :=
    hu_cont.neg.div ((hu_cont.pow 2).sub continuousOn_const) hden_ne
  rw [liouvilleCoord_def]
  exact intervalIntegral.integral_pos hHr hf_cont
    (fun s hs ↦ div_nonneg (by linarith [hu_sup s (Ioc_subset_Icc_self hs)])
      (by nlinarith [hu_sup s (Ioc_subset_Icc_self hs)]))
    ⟨rH, left_mem_Icc.mpr hHr.le,
      div_pos (by linarith [hu_sup rH (left_mem_Icc.mpr hHr.le)])
        (by nlinarith [hu_sup rH (left_mem_Icc.mpr hHr.le)])⟩

/-- Exact Liouville transformation identity (Eqs. (573)–(577)): under `ψ(r) = w(x(r)) exp(λ x(r))`
with `x'(r) = (-u(r)) / (u(r)^2 - 1)` and `u < -1` near `r`,
`λ^2 ψ + u ∂_r(2 λ ψ + h ∂_r ψ) = (u^2 / (u^2 - 1)) exp(λ x) (w''(x) - (λ^2 / u^2) w(x))`. -/
theorem liouville_transform_eq {u x ψ ψ' w w' w'' : ℝ → ℝ} {lam r : ℝ}
    (hu_sup : ∀ᶠ s in nhds r, u s < -1)
    (hdx_near : ∀ᶠ s in nhds r, HasDerivAt x ((-u s) / (u s ^ 2 - 1)) s)
    (hdw_near : ∀ᶠ s in nhds r, HasDerivAt w (w' (x s)) (x s))
    (hdw' : HasDerivAt w' (w'' (x r)) (x r))
    (hψ_near : ∀ᶠ s in nhds r, ψ s = w (x s) * Real.exp (lam * x s))
    (hψ'_near : ∀ᶠ s in nhds r, HasDerivAt ψ (ψ' s) s) :
    ψ' r = (w' (x r) + lam * w (x r)) * Real.exp (lam * x r) * ((-u r) / (u r ^ 2 - 1)) ∧
    lam ^ 2 * ψ r + u r * deriv (fun s ↦ 2 * lam * ψ s + subsonicSoundWeight (u s) * ψ' s) r =
      (u r ^ 2 / (u r ^ 2 - 1)) * Real.exp (lam * x r) *
        (w'' (x r) - (lam ^ 2 / u r ^ 2) * w (x r)) := by
  have hψ'_formula : ∀ᶠ s in nhds r,
      ψ' s = (w' (x s) + lam * w (x s)) * Real.exp (lam * x s) * ((-u s) / (u s ^ 2 - 1)) := by
    filter_upwards [hdx_near, hdw_near, hψ_near.eventually_nhds, hψ'_near] with
      s hdxs hdws hψs_nhds hψ's
    have hcomp_w := hdws.comp s hdxs
    have hcomp_e := (Real.hasDerivAt_exp (lam * x s)).comp s (hdxs.const_mul lam)
    refine hψ's.unique (((hcomp_w.mul hcomp_e).congr_deriv ?_).congr_of_eventuallyEq
      (hψs_nhds.mono fun y hy ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; exact hy))
    dsimp only [Function.comp_apply]; ring
  refine ⟨hψ'_formula.self_of_nhds, ?_⟩
  have hinner_eq :
      (fun s ↦ 2 * lam * ψ s + subsonicSoundWeight (u s) * ψ' s) =ᶠ[nhds r]
        (fun s ↦ (lam * w (x s) - w' (x s)) * Real.exp (lam * x s)) := by
    filter_upwards [hu_sup, hψ_near, hψ'_formula] with s hus hψs hψ's
    have hus0 : u s ≠ 0 := by linarith
    have hus2 : u s ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hψs, hψ's, subsonicSoundWeight_apply]
    field_simp [hus0, hus2]; ring
  have hd_rhs : HasDerivAt (fun s ↦ (lam * w (x s) - w' (x s)) * Real.exp (lam * x s))
      ((lam ^ 2 * w (x r) - w'' (x r)) * Real.exp (lam * x r) * ((-u r) / (u r ^ 2 - 1))) r := by
    have hdxr := hdx_near.self_of_nhds
    have hd1 := ((hdw_near.self_of_nhds.comp r hdxr).const_mul lam).sub (hdw'.comp r hdxr)
    have hd2 := (Real.hasDerivAt_exp (lam * x r)).comp r (hdxr.const_mul lam)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [Pi.sub_apply, Function.comp_apply]; ring
  have hd_inner := hd_rhs.congr_of_eventuallyEq hinner_eq
  have hur : u r < -1 := hu_sup.self_of_nhds
  have hur0 : u r ≠ 0 := by linarith
  have hur2 : u r ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hd_inner.deriv, hψ_near.self_of_nhds]
  field_simp [hur0, hur2]; ring

/-- Equivalence between the integrated stream-function ODE (Eq. (571) with zero constant) and the
Liouville–Sturm–Liouville ODE `w''(x(r)) = (λ^2 / u(r)^2) w(x(r))` (Eq. (575)). -/
theorem liouville_transform_iff {u x ψ ψ' w w' w'' : ℝ → ℝ} {lam r : ℝ}
    (hu_sup : ∀ᶠ s in nhds r, u s < -1)
    (hdx_near : ∀ᶠ s in nhds r, HasDerivAt x ((-u s) / (u s ^ 2 - 1)) s)
    (hdw_near : ∀ᶠ s in nhds r, HasDerivAt w (w' (x s)) (x s))
    (hdw' : HasDerivAt w' (w'' (x r)) (x r))
    (hψ_near : ∀ᶠ s in nhds r, ψ s = w (x s) * Real.exp (lam * x s))
    (hψ'_near : ∀ᶠ s in nhds r, HasDerivAt ψ (ψ' s) s) :
    lam ^ 2 * ψ r + u r * deriv (fun s ↦ 2 * lam * ψ s + subsonicSoundWeight (u s) * ψ' s) r = 0 ↔
      w'' (x r) = (lam ^ 2 / u r ^ 2) * w (x r) := by
  rw [(liouville_transform_eq hu_sup hdx_near hdw_near hdw' hψ_near hψ'_near).2]
  have hur : u r < -1 := hu_sup.self_of_nhds
  have hfac_pos : 0 < (u r ^ 2 / (u r ^ 2 - 1)) * Real.exp (lam * x r) :=
    mul_pos (div_pos (by nlinarith) (by nlinarith)) (Real.exp_pos _)
  rw [mul_eq_zero, or_iff_right hfac_pos.ne', sub_eq_zero]

/-- Embedding of the Liouville normal-mode ODE `w'' = (λ^2 / U(x)^2) w` into
`ODE.IsSturmLiouvilleSolOn` (`PaperLib.Analysis.ODE.Sturm`) with unit weight `p = 1` and
nonpositive potential `q(x) = -(λ^2 / U(x)^2)`. -/
theorem liouville_isSturmLiouvilleSolOn {U w w' : ℝ → ℝ} {lam : ℝ} {S : Set ℝ}
    (hw : ∀ x ∈ S, HasDerivWithinAt w (w' x) S x)
    (hw' : ∀ x ∈ S, HasDerivWithinAt w' ((lam ^ 2 / U x ^ 2) * w x) S x) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ -(lam ^ 2 / U x ^ 2)) w w' S :=
  ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦
    ⟨by norm_num, (hw x hx).congr_deriv (by simp), (hw' x hx).congr_deriv (by ring)⟩

/-- For `λ ≥ 0` and any solution of `w''(x) = (λ^2 / U(x)^2) w(x)` on `[0, X]` (`0 ≤ X`) with
Dirichlet condition `w(0) = 0`, `|(w'(X) + λ w(X)) exp(λ X)| ≥ |w'(0)|`. -/
theorem liouville_mode_lower_bound_of_nonneg_growth {U w w' : ℝ → ℝ} {lam X : ℝ}
    (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hw0 : w 0 = 0)
    (hw : ∀ x ∈ Icc 0 X, HasDerivWithinAt w (w' x) (Icc 0 X) x)
    (hw' : ∀ x ∈ Icc 0 X, HasDerivWithinAt w' ((lam ^ 2 / U x ^ 2) * w x) (Icc 0 X) x) :
    |(w' X + lam * w X) * Real.exp (lam * X)| ≥ |w' 0| := by
  have hrec : ∀ z z' : ℝ → ℝ, z 0 = 0 → 0 < z' 0 →
      (∀ x ∈ Icc 0 X, HasDerivWithinAt z (z' x) (Icc 0 X) x) →
      (∀ x ∈ Icc 0 X, HasDerivWithinAt z' ((lam ^ 2 / U x ^ 2) * z x) (Icc 0 X) x) →
      z' 0 ≤ (z' X + lam * z X) * Real.exp (lam * X) := by
    intro z z' hz0 hz'0 hz hz'
    have hz'_cont : ContinuousOn z' (Icc 0 X) := fun x hx ↦ (hz' x hx).continuousWithinAt
    have hz'_pos : ∀ x ∈ Icc 0 X, 0 < z' x := by
      by_contra hnot
      push Not at hnot
      let B : Set ℝ := {x ∈ Icc 0 X | z' x ≤ 0}
      have hB_ne : B.Nonempty := let ⟨x₁, hx₁, hle⟩ := hnot; ⟨x₁, hx₁, hle⟩
      have hB_closed : IsClosed B := isClosed_Icc.isClosed_le hz'_cont continuousOn_const
      obtain ⟨x₀, hx₀B, hx₀_min⟩ :=
        (isCompact_Icc.of_isClosed_subset hB_closed fun _ h ↦ h.1).exists_isMinOn
          hB_ne continuous_id.continuousOn
      have hx₀_icc : x₀ ∈ Icc 0 X := hx₀B.1
      have hx₀_pos : 0 < x₀ := by
        rcases eq_or_lt_of_le hx₀_icc.1 with rfl | hgt
        · linarith [hx₀B.2]
        · exact hgt
      have hz'_pos_on : ∀ x ∈ Ico 0 x₀, 0 < z' x := fun x hx ↦ by
        by_contra hle; push Not at hle
        exact hx.2.not_ge (hx₀_min ⟨⟨hx.1, hx.2.le.trans hx₀_icc.2⟩, hle⟩)
      have hz_mono : MonotoneOn z (Icc 0 x₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x₀)
          (fun x hx ↦ (hz x ⟨hx.1, hx.2.trans hx₀_icc.2⟩).continuousWithinAt.mono
            (Icc_subset_Icc_right hx₀_icc.2))
          (fun x hx ↦ by
            have hxi := hx
            rw [interior_Icc] at hxi
            exact (hz x ⟨hxi.1.le, hxi.2.le.trans hx₀_icc.2⟩).mono
              (interior_subset.trans (Icc_subset_Icc_right hx₀_icc.2)))
          (fun x hx ↦ by
            rw [interior_Icc] at hx; exact (hz'_pos_on x ⟨hx.1.le, hx.2⟩).le)
      have hz_nonneg : ∀ x ∈ Icc 0 x₀, 0 ≤ z x := fun x hx ↦ by
        rw [← hz0]; exact hz_mono (left_mem_Icc.mpr hx₀_pos.le) hx hx.1
      have hz'_mono : MonotoneOn z' (Icc 0 x₀) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x₀)
          (hz'_cont.mono (Icc_subset_Icc_right hx₀_icc.2))
          (fun x hx ↦ by
            have hxi := hx
            rw [interior_Icc] at hxi
            exact (hz' x ⟨hxi.1.le, hxi.2.le.trans hx₀_icc.2⟩).mono
              (interior_subset.trans (Icc_subset_Icc_right hx₀_icc.2)))
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
              (hz_nonneg x ⟨hx.1.le, hx.2.le⟩))
      have hge : z' 0 ≤ z' x₀ :=
        hz'_mono (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le) hx₀_pos.le
      linarith [hx₀B.2]
    have hz_mono : MonotoneOn z (Icc 0 X) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 X)
        (fun x hx ↦ (hz x hx).continuousWithinAt)
        (fun x hx ↦ (hz x (interior_subset hx)).mono interior_subset)
        (fun x hx ↦ (hz'_pos x (interior_subset hx)).le)
    have hzX_nonneg : 0 ≤ z X := by
      rw [← hz0]; exact hz_mono (left_mem_Icc.mpr hX) (right_mem_Icc.mpr hX) hX
    have hz'_mono : MonotoneOn z' (Icc 0 X) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 X) hz'_cont
        (fun x hx ↦ (hz' x (interior_subset hx)).mono interior_subset)
        (fun x hx ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
          (by
            rw [← hz0]
            exact hz_mono (left_mem_Icc.mpr hX) (interior_subset hx) (interior_subset hx).1))
    have hz'X : z' 0 ≤ z' X := hz'_mono (left_mem_Icc.mpr hX) (right_mem_Icc.mpr hX) hX
    have hexp : 1 ≤ Real.exp (lam * X) := Real.one_le_exp (mul_nonneg hlam hX)
    calc
      z' 0 ≤ z' X + lam * z X := by linarith [mul_nonneg hlam hzX_nonneg]
      _ = (z' X + lam * z X) * 1 := (mul_one _).symm
      _ ≤ (z' X + lam * z X) * Real.exp (lam * X) :=
        mul_le_mul_of_nonneg_left hexp (by linarith [mul_nonneg hlam hzX_nonneg])
  rcases lt_trichotomy (w' 0) 0 with hneg | hzero | hpos
  · have hbound := hrec (fun x ↦ -w x) (fun x ↦ -w' x) (by simp [hw0]) (by linarith)
      (fun x hx ↦ (hw x hx).neg)
      (fun x hx ↦ ((hw' x hx).neg).congr_deriv (by ring))
    rw [abs_of_neg hneg]
    have hneg_val : (w' X + lam * w X) * Real.exp (lam * X) ≤ w' 0 := by linarith
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [hzero, abs_zero]; exact abs_nonneg _
  · have hbound := hrec w w' hw0 hpos hw hw'
    rw [abs_of_pos hpos]
    exact le_trans hbound (le_abs_self _)

/-- Rigorous nonexistence of zero-Dirichlet supersonic normal modes with nonnegative growth rate
`λ ≥ 0` (Section 3.2.2, L581–L585 & Appendix B, L997–L1035): if `u < -1` on `[r_h, r_*)` with
`u(r) → -1` as `r → r_*^-`, and a mode has `w(0) = 0` at `r_h` (`x(r_h) = 0`) with `w'(0) ≠ 0`,
then `|ũ(r)| = |ψ'(r)| → +∞` as `r → r_*^-` (hence `ũ(r)` cannot approach `0` at `r_*`). -/
theorem supersonic_nonneg_mode_blowup_at_sonic {u x tu w w' U : ℝ → ℝ} {rH rStar lam : ℝ}
    (hr : rH < rStar) (hlam : 0 ≤ lam)
    (hu_sup : ∀ r ∈ Ico rH rStar, u r < -1)
    (hu_lim : Tendsto u (nhdsWithin rStar (Iio rStar)) (nhds (-1)))
    (hx_nonneg : ∀ r ∈ Ico rH rStar, 0 ≤ x r)
    (hw0 : w 0 = 0) (hw'0 : w' 0 ≠ 0)
    (hw_sol : ∀ r ∈ Ico rH rStar, ∀ y ∈ Icc 0 (x r),
      HasDerivWithinAt w (w' y) (Icc 0 (x r)) y ∧
      HasDerivWithinAt w' ((lam ^ 2 / U y ^ 2) * w y) (Icc 0 (x r)) y)
    (htu_eq : ∀ r ∈ Ico rH rStar,
      tu r = (w' (x r) + lam * w (x r)) * Real.exp (lam * x r) * ((-u r) / (u r ^ 2 - 1))) :
    Tendsto (fun r ↦ |tu r|) (nhdsWithin rStar (Iio rStar)) atTop := by
  have hfactor_atTop : Tendsto (fun r ↦ (-u r) / (u r ^ 2 - 1))
      (nhdsWithin rStar (Iio rStar)) atTop := by
    have hnum : Tendsto (fun r ↦ -u r) (nhdsWithin rStar (Iio rStar)) (nhds 1) := by
      simpa using hu_lim.neg
    have hden0 : Tendsto (fun r ↦ u r ^ 2 - 1) (nhdsWithin rStar (Iio rStar)) (nhds 0) := by
      simpa using (hu_lim.pow 2).sub_const 1
    have hden_pos : ∀ᶠ r in nhdsWithin rStar (Iio rStar), 0 < u r ^ 2 - 1 := by
      filter_upwards [Ioo_mem_nhdsLT hr] with r hr_mem
      nlinarith [hu_sup r (Ioo_subset_Ico_self hr_mem)]
    have hden_nhds : Tendsto (fun r ↦ u r ^ 2 - 1) (nhdsWithin rStar (Iio rStar))
        (nhdsWithin 0 (Ioi 0)) := tendsto_nhdsWithin_iff.mpr ⟨hden0, hden_pos⟩
    exact Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hnum
      (tendsto_inv_nhdsGT_zero.comp hden_nhds)
  have hc_pos : 0 < |w' 0| := abs_pos.mpr hw'0
  have hprod_atTop : Tendsto (fun r ↦ |w' 0| * ((-u r) / (u r ^ 2 - 1)))
      (nhdsWithin rStar (Iio rStar)) atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos hfactor_atTop
  refine tendsto_atTop_mono' _ ?_ hprod_atTop
  filter_upwards [Ioo_mem_nhdsLT hr] with r hr_mem
  have hr_ico : r ∈ Ico rH rStar := Ioo_subset_Ico_self hr_mem
  have hlt := hu_sup r hr_ico
  have hfac_pos : 0 < (-u r) / (u r ^ 2 - 1) := div_pos (by linarith) (by nlinarith)
  have hlow := liouville_mode_lower_bound_of_nonneg_growth hlam (hx_nonneg r hr_ico) hw0
    (fun y hy ↦ (hw_sol r hr_ico y hy).1) (fun y hy ↦ (hw_sol r hr_ico y hy).2)
  rw [htu_eq r hr_ico, abs_mul, abs_of_pos hfac_pos]
  exact mul_le_mul_of_nonneg_right hlow hfac_pos.le

/-! ### WKB Asymptotic Analysis Near the Sonic Point (Appendix B, Eqs. (1002)–(1035)) -/

/-- Exact algebraic verification of the WKB ansatz `w(x) = A exp(-|λ| x - f(x))` (Eqs. (1015) and
(1019)): `w''(x) = (-f''(x) + f'(x)^2 + 2 |λ| f'(x) + |λ|^2) w(x)` (noting that Eq. (1019) writes
an extra factor of `A` on the right-hand side for normalized `A = 1`). -/
theorem hasDerivAt_wkbAnsatz_second {f f' : ℝ → ℝ} {A lam x f'' : ℝ}
    (hf : ∀ᶠ y in nhds x, HasDerivAt f (f' y) y)
    (hf' : HasDerivAt f' f'' x) :
    let w := fun y ↦ A * Real.exp (-|lam| * y - f y)
    let w' := fun y ↦ (-|lam| - f' y) * w y
    (∀ᶠ y in nhds x, HasDerivAt w (w' y) y) ∧
      HasDerivAt w' ((-f'' + f' x ^ 2 + 2 * |lam| * f' x + |lam| ^ 2) * w x) x := by
  intro w w'
  have hw_near : ∀ᶠ y in nhds x, HasDerivAt w (w' y) y := by
    filter_upwards [hf] with y hfy
    have harg : HasDerivAt (fun z ↦ -|lam| * z - f z) (-|lam| - f' y) y :=
      (((hasDerivAt_id y).const_mul (-|lam|)).congr_deriv (by ring)).sub hfy
    exact (((Real.hasDerivAt_exp _).comp y harg).const_mul A).congr_deriv (by dsimp [w, w']; ring)
  refine ⟨hw_near, ?_⟩
  have hwx : HasDerivAt w (w' x) x := hw_near.self_of_nhds
  have hfac : HasDerivAt (fun y ↦ -|lam| - f' y) (-f'') x :=
    ((hasDerivAt_const x (-|lam|)).sub hf').congr_deriv (by simp)
  refine (hfac.mul hwx).congr_deriv ?_
  dsimp only [w']
  ring

/-- WKB phase correction `f(x) = (λ^2 / (2 (|λ| + u'_*))) exp(-2 u'_* x)` in Eq. (1025). -/
noncomputable def wkbPhaseCorrection (lam uPrimeStar x : ℝ) : ℝ :=
  (lam ^ 2 / (2 * (|lam| + uPrimeStar))) * Real.exp (-2 * uPrimeStar * x)

theorem wkbPhaseCorrection_def (lam uPrimeStar x : ℝ) :
    wkbPhaseCorrection lam uPrimeStar x =
      (lam ^ 2 / (2 * (|lam| + uPrimeStar))) * Real.exp (-2 * uPrimeStar * x) := by rfl

@[simp, grind =]
theorem wkbPhaseCorrection_apply (lam uPrimeStar x : ℝ) :
    wkbPhaseCorrection lam uPrimeStar x =
      (lam ^ 2 / (2 * (|lam| + uPrimeStar))) * Real.exp (-2 * uPrimeStar * x) := by rfl

/-- Positivity and decay of `wkbPhaseCorrection` as `x → +∞` when `λ ≠ 0` and `u'_* > 0`
(Eq. (1015)). -/
theorem wkbPhaseCorrection_pos_and_tendsto_zero {lam uPrimeStar : ℝ}
    (hlam : lam ≠ 0) (hu' : 0 < uPrimeStar) :
    (∀ x, 0 < wkbPhaseCorrection lam uPrimeStar x) ∧
      Tendsto (wkbPhaseCorrection lam uPrimeStar) atTop (nhds 0) := by
  have hden : 0 < 2 * (|lam| + uPrimeStar) := by positivity
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [wkbPhaseCorrection_apply]
    exact mul_pos (div_pos (sq_pos_of_ne_zero hlam) hden) (Real.exp_pos _)
  · have hexp : Tendsto (fun x ↦ Real.exp (-2 * uPrimeStar * x)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg : -2 * uPrimeStar < 0 := by linarith
      exact Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    have hlim0 : Tendsto (fun x ↦ (lam ^ 2 / (2 * (|lam| + uPrimeStar))) *
        Real.exp (-2 * uPrimeStar * x)) atTop (nhds 0) := by
      simpa only [mul_zero] using hexp.const_mul (lam ^ 2 / (2 * (|lam| + uPrimeStar)))
    exact hlim0.congr fun x ↦ (wkbPhaseCorrection_def lam uPrimeStar x).symm

/-- Exact verification that `wkbPhaseCorrection` solves the linearized WKB phase ODE (Eq. (1024)):
`-f''(x) + 2 |λ| f'(x) = -2 u'_* |λ|^2 exp(-2 u'_* x)`. -/
theorem wkbPhaseCorrection_ode {lam uPrimeStar x : ℝ} (hden : |lam| + uPrimeStar ≠ 0) :
    let f := wkbPhaseCorrection lam uPrimeStar
    let f' := fun y ↦ -2 * uPrimeStar * f y
    let f'' := fun y ↦ 4 * uPrimeStar ^ 2 * f y
    HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧
      -f'' x + 2 * |lam| * f' x = -2 * uPrimeStar * |lam| ^ 2 * Real.exp (-2 * uPrimeStar * x) := by
  intro f f' f''
  have hdf : ∀ y, HasDerivAt f (f' y) y := fun y ↦ by
    have hexp : HasDerivAt (fun z ↦ Real.exp (-2 * uPrimeStar * z))
        (Real.exp (-2 * uPrimeStar * y) * (-2 * uPrimeStar)) y :=
      (Real.hasDerivAt_exp _).comp y
        (((hasDerivAt_id y).const_mul (-2 * uPrimeStar)).congr_deriv (by ring))
    refine (hexp.const_mul (lam ^ 2 / (2 * (|lam| + uPrimeStar)))).congr_deriv ?_
    dsimp only [f', f]; rw [wkbPhaseCorrection_apply]; ring
  have hdf' : HasDerivAt f' (f'' x) x :=
    ((hdf x).const_mul (-2 * uPrimeStar)).congr_deriv (by dsimp only [f', f'']; ring)
  refine ⟨hdf x, hdf', ?_⟩
  dsimp only [f', f'', f]
  rw [wkbPhaseCorrection_apply, sq_abs]
  have h2 : 2 * (|lam| + uPrimeStar) ≠ 0 := mul_ne_zero two_ne_zero hden
  field_simp [h2]; ring

/-- Leading WKB physical velocity profile for `λ > 0` near `r_*` (Eqs. (1006), (1030)–(1031),
preserving the factor of `2` in the denominator):
`ũ_WKB(x) = (exp(2 u'_* x) / (2 u'_*)) ∂_x (exp(-f(x)))`. -/
noncomputable def wkbVelocityLeading (lam uPrimeStar x : ℝ) : ℝ :=
  (lam ^ 2 / (2 * (lam + uPrimeStar))) * Real.exp (-wkbPhaseCorrection lam uPrimeStar x)

theorem wkbVelocityLeading_def (lam uPrimeStar x : ℝ) :
    wkbVelocityLeading lam uPrimeStar x =
      (lam ^ 2 / (2 * (lam + uPrimeStar))) * Real.exp (-wkbPhaseCorrection lam uPrimeStar x) := by
  rfl

@[simp, grind =]
theorem wkbVelocityLeading_apply (lam uPrimeStar x : ℝ) :
    wkbVelocityLeading lam uPrimeStar x =
      (lam ^ 2 / (2 * (lam + uPrimeStar))) * Real.exp (-wkbPhaseCorrection lam uPrimeStar x) := by
  rfl

/-- Exact derivation of `wkbVelocityLeading` from Eq. (1006) and Eq. (1030) for `λ > 0` and
`u'_* > 0`, and convergence to `λ^2 / (2 (λ + u'_*)) > 0` as `x → +∞` (`r → r_*^-`, Eq. (1032)). -/
theorem tendsto_wkbVelocityLeading_atTop {lam uPrimeStar : ℝ}
    (hlam : 0 < lam) (hu' : 0 < uPrimeStar) :
    (∀ x, (Real.exp (2 * uPrimeStar * x) / (2 * uPrimeStar)) *
        deriv (fun y ↦ Real.exp (-wkbPhaseCorrection lam uPrimeStar y)) x =
      wkbVelocityLeading lam uPrimeStar x) ∧
    Tendsto (wkbVelocityLeading lam uPrimeStar) atTop
      (nhds (lam ^ 2 / (2 * (lam + uPrimeStar)))) ∧
    0 < lam ^ 2 / (2 * (lam + uPrimeStar)) := by
  have hden_pos : 0 < lam + uPrimeStar := add_pos hlam hu'
  have hden_abs : |lam| + uPrimeStar ≠ 0 := by rw [abs_of_pos hlam]; exact hden_pos.ne'
  refine ⟨fun x ↦ ?_, ?_, div_pos (sq_pos_of_pos hlam) (by positivity)⟩
  · obtain ⟨hdf, _, _⟩ := wkbPhaseCorrection_ode (x := x) hden_abs
    have hd_psi : HasDerivAt (fun y ↦ Real.exp (-wkbPhaseCorrection lam uPrimeStar y))
        (Real.exp (-wkbPhaseCorrection lam uPrimeStar x) *
          (2 * uPrimeStar * wkbPhaseCorrection lam uPrimeStar x)) x := by
      refine ((Real.hasDerivAt_exp _).comp x hdf.neg).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    rw [hd_psi.deriv, wkbVelocityLeading_apply, wkbPhaseCorrection_apply, abs_of_pos hlam]
    have hu'0 : 2 * uPrimeStar ≠ 0 := by positivity
    have hexp_cancel : Real.exp (2 * uPrimeStar * x) * Real.exp (-2 * uPrimeStar * x) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      (Real.exp (2 * uPrimeStar * x) / (2 * uPrimeStar)) *
          (Real.exp (-((lam ^ 2 / (2 * (lam + uPrimeStar))) * Real.exp (-2 * uPrimeStar * x))) *
            (2 * uPrimeStar * ((lam ^ 2 / (2 * (lam + uPrimeStar))) *
              Real.exp (-2 * uPrimeStar * x))))
        = (lam ^ 2 / (2 * (lam + uPrimeStar))) *
            Real.exp (-((lam ^ 2 / (2 * (lam + uPrimeStar))) * Real.exp (-2 * uPrimeStar * x))) *
            ((2 * uPrimeStar / (2 * uPrimeStar)) *
              (Real.exp (2 * uPrimeStar * x) * Real.exp (-2 * uPrimeStar * x))) := by ring
      _ = (lam ^ 2 / (2 * (lam + uPrimeStar))) *
            Real.exp (-((lam ^ 2 / (2 * (lam + uPrimeStar))) *
              Real.exp (-2 * uPrimeStar * x))) := by
            rw [div_self hu'0, hexp_cancel, mul_one, mul_one]
  · obtain ⟨_, hf_zero⟩ := wkbPhaseCorrection_pos_and_tendsto_zero hlam.ne' hu'
    have hexp1 : Tendsto (fun x ↦ Real.exp (-wkbPhaseCorrection lam uPrimeStar x)) atTop
        (nhds 1) := by
      have h0 : Tendsto (fun x ↦ Real.exp (-wkbPhaseCorrection lam uPrimeStar x)) atTop
          (nhds (Real.exp (-0))) :=
        Real.continuous_exp.continuousAt.tendsto.comp hf_zero.neg
      rwa [neg_zero, Real.exp_zero] at h0
    have hlim : Tendsto (fun x ↦ (lam ^ 2 / (2 * (lam + uPrimeStar))) *
        Real.exp (-wkbPhaseCorrection lam uPrimeStar x)) atTop
        (nhds (lam ^ 2 / (2 * (lam + uPrimeStar)))) := by
      simpa only [mul_one] using hexp1.const_mul (lam ^ 2 / (2 * (lam + uPrimeStar)))
    exact hlim.congr fun x ↦ (wkbVelocityLeading_def lam uPrimeStar x).symm

end Papers.arxiv_2112_01665
