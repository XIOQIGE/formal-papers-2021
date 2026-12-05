module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.RigidityTheorem

import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Counterexamples and Boundary Clarifications for `arXiv:2107.01541`

Formalizes machine-checked counterexamples and boundary clarifications in Lean with standard Lean
axioms for Markus Kunze, *A second look at the Kurth solution in galactic dynamics*
(`arXiv:2107.01541`):

1. **Omission of non-stationarity (`R(t, r) \not\equiv r`) in Theorem `\ref{mainthm}`**:
   For the unbounded-support steady-state Plummer sphere (`Papers.«arxiv-2107.01541».plummerDist`,
   `Papers.«arxiv-2107.01541».plummerPotential`, `Papers.«arxiv-2107.01541».plummerReducedDist`),
   the time-independent identity transformation `R(t, r) = r`, `P(t, r, p_r) = p_r`, `B = \beta`
   with `H \equiv 0` satisfies every hypothesis of
   `Papers.«arxiv-2107.01541».kurth_rigidity_theorem` with `I = Set.Ioi 0` globally on
   `\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3` (`C^3` regularity) except non-stationarity
   `\exists t_0, \sigma(t_0) \neq 1` (here `\sigma \equiv 1`), yet `uQ'(r) = r (1 + r^2)^{-3/2}` is
   not linear in `r` on `closure (Set.Ioi 0) = [0, \infty)`
   (`Papers.«arxiv-2107.01541».not_kurth_rigidity_stationary_plummer`).
2. **Global vs. support-restricted potential conclusion `U'_Q(r) = \alpha r` in Theorem
   `\ref{mainthm}`**: Even for the genuinely time-dependent Kurth family at `\varepsilon = 1/2`
   (`Papers.«arxiv-2107.01541».kurthFamily (1 / 2)`), `U'_{Q_{\mathrm{K}}}(r) = r` holds only on
   `closure (0, 1) = [0, 1]` and fails for all `r > 1`
   (`Papers.«arxiv-2107.01541».not_kurthPotentialProfile_deriv_linear_global`), because dividing by
   `\partial_e \tilde{Q}` and evaluating at `p_r = 0` only constrains `(R, P)` inside the support
   of `Q`.
3. **Analysis of Remark 1.2(b) for non-unit Jacobian constants `\det DZ(0) = c \neq 1`**:
   * **Genuine Vlasov-Poisson counterexample at `c = -1`**: the momentum-reversed Kurth
     transformation `(R_\varepsilon, -P_\varepsilon)` with Hamiltonian
     `H^{\mathrm{rev}}_\varepsilon(t, R, P) = -(\dot{\phi}/\phi) R P
     + \frac{1}{2}(\dot{\phi}^2 - \phi \ddot{\phi}) R^2` satisfies the 3D Vlasov-Poisson ansatz,
     the Hamiltonian ODE, and all hypotheses (a)–(c) with `\det DZ(0) = -1` and `\sigma > 0`, yet
     violates the printed formula `P = \phi p_r - \dot{\phi} r`
     (`Papers.«arxiv-2107.01541».kurthR_neg_kurthP_solve_ham`,
     `Papers.«arxiv-2107.01541».not_neg_kurthP_eq_kurthP`).
   * **Ansatz incompatibility / vacuity for `|c| \neq 1` (`c \neq 0`)**: the Section 2
     generating-function / Vlasov balance (`\ref{rk47}`) forces `\partial_r R = |c|^{2/3} R / r`
     instead of `\partial_r R = R / r`; its positive solutions `a(t) r^{|c|^{2/3}}` admit no finite
     positive origin slope `\sigma(t) > 0`
     (`Papers.«arxiv-2107.01541».no_pos_limit_of_radial_power_ode`), and no `C^1`-at-`r = 0`
     transformation with `R(t, 0, p_r) = 0` and `\det DZ(0, 0, p_r) = c \neq 0` can realize
     `\sigma(t) = 0` either (since `\partial_{p_r} R(t, 0, p_r) = 0` gives
     `\det DZ(t, 0, p_r) = \sigma(t)\,\partial_{p_r} P(t, 0, p_r)`). Thus for `|c| \neq 1`, the
     hypotheses become vacuous rather than admitting smooth non-unit-Jacobian solutions.

## Main declarations

* `Papers.«arxiv-2107.01541».plummerPotentialProfile`,
  `Papers.«arxiv-2107.01541».plummerPotential`, `Papers.«arxiv-2107.01541».plummerDensityProfile`,
  `Papers.«arxiv-2107.01541».plummerDensity`, `Papers.«arxiv-2107.01541».plummerReducedDist`,
  `Papers.«arxiv-2107.01541».plummerDist`.
* `Papers.«arxiv-2107.01541».plummerDist_isGravitationalVlasovPoissonOn`: global classical
  Vlasov-Poisson solution proof for the Plummer sphere (`ΩVlasov = univ`, `ΩPois = univ`).
* `Papers.«arxiv-2107.01541».mem_activePlanarSupport_plummer_iff`,
  `Papers.«arxiv-2107.01541».not_plummerPotentialProfile_deriv_linear`,
  `Papers.«arxiv-2107.01541».not_kurth_rigidity_stationary_plummer`: counterexample to Theorem
  `\ref{mainthm}` (`I = Set.Ioi 0`) without non-stationarity.
* `Papers.«arxiv-2107.01541».not_kurthPotentialProfile_deriv_linear_global`,
  `Papers.«arxiv-2107.01541».not_kurth_rigidity_global_potential_kurth`: counterexample to the
  global `U'_Q(r) = \alpha r` conclusion on the time-periodic Kurth solution at `\varepsilon = 1/2`.
* `Papers.«arxiv-2107.01541».not_neg_kurthP_eq_kurthP`,
  `Papers.«arxiv-2107.01541».kurthR_neg_kurthP_solve_ham`,
  `Papers.«arxiv-2107.01541».no_pos_limit_of_radial_power_ode`: Remark 1.2(b) counterexample at
  `c = -1` and radial power-ODE incompatibility for `|c| \neq 1` (`c \neq 0`).

## Source correspondence

* `main.tex`:
  * Section 1, Theorem `\ref{mainthm}` (lines 287--316) and Remark 1.2(b) (lines 325--326).
  * Section 2, lines 413--414, 476--509, 578--585, and 594--630 (`\ref{rk47}`--`\ref{sepi}`).

## Formalization Notes

All items above document the exact boundary conditions for `arXiv:2107.01541`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace Topology

/-! ### 1. Plummer Sphere Steady State and Stationary Counterexample to Theorem `\ref{mainthm}` -/

section PlummerCounterexample

/-- Radial profile of the Plummer potential: $u_{\mathrm{Pl}}(r) = -(1 + r^2)^{-1/2}$. -/
def plummerPotentialProfile (r : ℝ) : ℝ := -((1 + r ^ 2) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerPotentialProfile`. -/
theorem plummerPotentialProfile_def (r : ℝ) :
    plummerPotentialProfile r = -((1 + r ^ 2) ^ (-(1 / 2 : ℝ))) := rfl

/-- Value of `Papers.«arxiv-2107.01541».plummerPotentialProfile` at $r = 0$. -/
@[simp, grind =]
theorem plummerPotentialProfile_zero : plummerPotentialProfile 0 = -1 := by
  simp [plummerPotentialProfile_def]

/-- Radial Plummer density profile $\rho_{\mathrm{Pl}}(r) = \frac{3}{4\pi}(1 + r^2)^{-5/2}$. -/
def plummerDensityProfile (r : ℝ) : ℝ := (3 / (4 * π)) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ))

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerDensityProfile`. -/
theorem plummerDensityProfile_def (r : ℝ) :
    plummerDensityProfile r = (3 / (4 * π)) * (1 + r ^ 2) ^ (-(5 / 2 : ℝ)) := rfl

/-- Value of `Papers.«arxiv-2107.01541».plummerDensityProfile` at $r = 0$. -/
@[simp, grind =]
theorem plummerDensityProfile_zero : plummerDensityProfile 0 = 3 / (4 * π) := by
  simp [plummerDensityProfile_def]

/-- Spatial Plummer potential $U_{\mathrm{Pl}}(x) = -(1 + \|x\|^2)^{-1/2}$. -/
def plummerPotential (x : Vec3) : ℝ := plummerPotentialProfile ‖x‖

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerPotential`. -/
theorem plummerPotential_def (x : Vec3) :
    plummerPotential x = plummerPotentialProfile ‖x‖ := rfl

/-- Value of `Papers.«arxiv-2107.01541».plummerPotential` at the origin. -/
@[simp, grind =]
theorem plummerPotential_zero : plummerPotential 0 = -1 := by
  simp [plummerPotential_def]

/-- Sign-reversal symmetry of `Papers.«arxiv-2107.01541».plummerPotential`. -/
@[simp, grind =]
theorem plummerPotential_neg (x : Vec3) : plummerPotential (-x) = plummerPotential x := by
  simp [plummerPotential_def]

/-- Spatial Plummer mass density $\rho_{\mathrm{Pl}}(x) = \frac{3}{4\pi}(1 + \|x\|^2)^{-5/2}$. -/
def plummerDensity (x : Vec3) : ℝ := plummerDensityProfile ‖x‖

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerDensity`. -/
theorem plummerDensity_def (x : Vec3) :
    plummerDensity x = plummerDensityProfile ‖x‖ := rfl

/-- Value of `Papers.«arxiv-2107.01541».plummerDensity` at the origin. -/
@[simp, grind =]
theorem plummerDensity_zero : plummerDensity 0 = 3 / (4 * π) := by
  simp [plummerDensity_def]

/-- Sign-reversal symmetry of `Papers.«arxiv-2107.01541».plummerDensity`. -/
@[simp, grind =]
theorem plummerDensity_neg (x : Vec3) : plummerDensity (-x) = plummerDensity x := by
  simp [plummerDensity_def]

/-- Reduced isotropic Jeans distribution $\tilde{Q}_{\mathrm{Pl}}(e, \beta) =
\frac{24\sqrt{2}}{7\pi^3} (-e)_+^{7/2}$ of the Plummer sphere. -/
def plummerReducedDist (e _β : ℝ) : ℝ :=
  if e < 0 then (24 * √2 / (7 * π ^ 3)) * (-e) ^ (7 / 2 : ℝ) else 0

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerReducedDist`. -/
theorem plummerReducedDist_def (e β : ℝ) :
    plummerReducedDist e β =
      if e < 0 then (24 * √2 / (7 * π ^ 3)) * (-e) ^ (7 / 2 : ℝ) else 0 := rfl

/-- Vanishing of `Papers.«arxiv-2107.01541».plummerReducedDist` for nonnegative energy $e \ge 0$. -/
@[simp, grind =]
theorem plummerReducedDist_of_nonneg {e : ℝ} (he : 0 ≤ e) (β : ℝ) :
    plummerReducedDist e β = 0 := by
  rw [plummerReducedDist_def, ite_eq_right (not_lt_of_ge he)]

/-- Full phase-space distribution $Q_{\mathrm{Pl}}(x, v) =
\tilde{Q}_{\mathrm{Pl}}(\frac{1}{2}\|v\|^2 + U_{\mathrm{Pl}}(x), \|x \wedge v\|^2)$ of the
Plummer sphere. -/
def plummerDist (x v : Vec3) : ℝ :=
  plummerReducedDist (particleEnergy plummerPotential x v) (angMomSq x v)

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».plummerDist`. -/
theorem plummerDist_def (x v : Vec3) :
    plummerDist x v =
      plummerReducedDist (particleEnergy plummerPotential x v) (angMomSq x v) := rfl

/-- Spatial sign-reversal symmetry of `Papers.«arxiv-2107.01541».plummerDist`. -/
@[simp, grind =]
theorem plummerDist_neg_left (x v : Vec3) : plummerDist (-x) v = plummerDist x v := by
  simp [plummerDist_def, particleEnergy_def, plummerReducedDist_def]

/-- Velocity sign-reversal symmetry of `Papers.«arxiv-2107.01541».plummerDist`. -/
@[simp, grind =]
theorem plummerDist_neg_right (x v : Vec3) : plummerDist x (-v) = plummerDist x v := by
  simp [plummerDist_def, particleEnergy_def, plummerReducedDist_def]

private lemma one_add_sq_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

/-- Strict negativity of the Plummer potential everywhere. -/
theorem plummerPotentialProfile_neg (r : ℝ) : plummerPotentialProfile r < 0 := by
  rw [plummerPotentialProfile_def]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (one_add_sq_pos r) _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `Papers.«arxiv-2107.01541».plummerPotentialProfile`. -/
theorem contDiff_plummerPotentialProfile : ContDiff ℝ ⊤ plummerPotentialProfile := by
  have heq : plummerPotentialProfile = fun r : ℝ ↦ -((1 + r ^ 2) ^ (-(1 / 2 : ℝ))) :=
    funext plummerPotentialProfile_def
  rw [heq]
  exact ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
    fun r ↦ (one_add_sq_pos r).ne').neg

/-- Explicit first derivative $u'_{\mathrm{Pl}}(r) = r (1 + r^2)^{-3/2}$. -/
theorem hasDerivAt_plummerPotentialProfile (r : ℝ) :
    HasDerivAt plummerPotentialProfile (r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
  have hrpow := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (one_add_sq_pos r).ne')
  refine ((hrpow.neg).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (plummerPotentialProfile_def s).symm)).congr_deriv ?_
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
  ring

/-- `deriv plummerPotentialProfile 0 = 0`. -/
theorem deriv_plummerPotentialProfile_zero : deriv plummerPotentialProfile 0 = 0 := by
  simpa using (hasDerivAt_plummerPotentialProfile 0).deriv

/-- `deriv (deriv plummerPotentialProfile) 0 = 1`. -/
theorem deriv_deriv_plummerPotentialProfile_zero :
    deriv (deriv plummerPotentialProfile) 0 = 1 := by
  have heq : deriv plummerPotentialProfile = fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) :=
    funext fun r ↦ (hasDerivAt_plummerPotentialProfile r).deriv
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) 0 0 := by
    have hb : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
    simpa using hb.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (one_add_sq_pos 0).ne')
  have hd : HasDerivAt (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-(3 / 2 : ℝ))) 1 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).mul h1).congr_deriv ?_
    simp
  rw [heq]
  exact hd.deriv

/-- Global smoothness (`ContDiff ℝ ⊤`) of `Papers.«arxiv-2107.01541».plummerPotential`. -/
theorem contDiff_plummerPotential : ContDiff ℝ ⊤ plummerPotential := by
  have heq : plummerPotential = fun x : Vec3 ↦ -((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) :=
    funext fun x ↦ plummerPotentialProfile_def ‖x‖
  rw [heq]
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
    fun x ↦ (by positivity : (1 + ‖x‖ ^ 2) ≠ 0)).neg

/-- Far-field decay `plummerPotential x → 0` along `Bornology.cobounded Vec3`. -/
theorem tendsto_plummerPotential_cobounded :
    Tendsto plummerPotential (Bornology.cobounded Vec3) (𝓝 0) := by
  have hsq : Tendsto (fun x : Vec3 ↦ 1 + ‖x‖ ^ 2) (Bornology.cobounded Vec3) atTop :=
    tendsto_const_nhds.add_atTop
      (Filter.Tendsto.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        (tendsto_norm_cobounded_atTop (E := Vec3)))
  have hrpow : Tendsto (fun s : ℝ ↦ -(s ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).neg
  simpa only [Function.comp_def, ← plummerPotentialProfile_def, ← plummerPotential_def] using
    hrpow.comp hsq

/-- Global Laplacian identity $\Delta U_{\mathrm{Pl}}(x) = 4\pi \rho_{\mathrm{Pl}}(x)$. -/
theorem laplacian_plummerPotential (x : Vec3) :
    Δ plummerPotential x = 4 * π * plummerDensity x := by
  let ρ : ℝ → ℝ := fun s ↦ -((1 + s) ^ (-(1 / 2 : ℝ)))
  have hρ_cd : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2) :=
    ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne
      (by dsimp; positivity)).neg
  have hρ_d1 : ∀ s : ℝ, -1 < s → HasDerivAt ρ ((1 / 2 : ℝ) * (1 + s) ^ (-(3 / 2 : ℝ))) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    refine ((h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by linarith))).neg).congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hρ_d2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s) ^ (-(3 / 2 : ℝ)))
      (-(3 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ))) (‖x‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (‖x‖ ^ 2) := (hasDerivAt_id (‖x‖ ^ 2)).const_add 1
    have hpos1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    refine ((h1.rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl hpos1.ne')).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hlt1 : (-1 : ℝ) < ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have hd1 : deriv ρ (‖x‖ ^ 2) = (1 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
    (hρ_d1 (‖x‖ ^ 2) hlt1).deriv
  have hd2 : deriv (deriv ρ) (‖x‖ ^ 2) = -(3 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    have hev : deriv ρ =ᶠ[𝓝 (‖x‖ ^ 2)] fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s) ^ (-(3 / 2 : ℝ)) :=
      Filter.Eventually.mono ((isOpen_Ioi (a := (-1 : ℝ))).mem_nhds hlt1)
        fun s hs ↦ (hρ_d1 s hs).deriv
    exact (hρ_d2.congr_of_eventuallyEq hev).deriv
  have hcomp_eq : plummerPotential =ᶠ[𝓝 x] ρ ∘ fun y : Vec3 ↦ ‖y‖ ^ 2 :=
    Eventually.of_forall fun y ↦ by simp [plummerPotential_def, plummerPotentialProfile_def, ρ]
  have hlap : Δ (ρ ∘ fun y : Vec3 ↦ ‖y‖ ^ 2) x =
      deriv (deriv ρ) (‖x‖ ^ 2) * ‖∇ (fun y : Vec3 ↦ ‖y‖ ^ 2) x‖ ^ 2 +
        deriv ρ (‖x‖ ^ 2) * Δ (fun y : Vec3 ↦ ‖y‖ ^ 2) x :=
    ContDiffAt.laplacian_comp hρ_cd ((contDiff_norm_sq ℝ).contDiffAt (x := x))
  have hq_norm : ‖∇ (fun y : Vec3 ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hEq_q : (fun y : Vec3 ↦ ‖y‖ ^ 2) = fun y : Vec3 ↦ ‖y - (0 : Vec3)‖ ^ 2 := by
      ext y; simp
    rw [hEq_q, TauCeti.gradient_norm_sq_sub (0 : Vec3) x]
    simp only [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    ring
  have hq_lap : Δ (fun y : Vec3 ↦ ‖y‖ ^ 2) x = 6 := by
    have hid : ContDiff ℝ 2 (fun s : ℝ ↦ s) := contDiff_id
    rw [show (fun y : Vec3 ↦ ‖y‖ ^ 2) = fun y : Vec3 ↦ (fun s : ℝ ↦ s) (‖y‖ ^ 2) from rfl,
      hid.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin]
    have hd_id : deriv (fun s : ℝ ↦ s) (‖x‖ ^ 2) = 1 := by simp
    have hdd_id : deriv (deriv (fun s : ℝ ↦ s)) (‖x‖ ^ 2) = 0 := by
      rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp, deriv_const]
    rw [hd_id, hdd_id]
    norm_num
  rw [(laplacian_congr_nhds hcomp_eq).eq_of_nhds, hlap, hq_norm, hq_lap, hd1, hd2,
    plummerDensity_def, plummerDensityProfile_def]
  have hpow : (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) =
      (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' (by positivity) (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)]
    congr 1; norm_num
  rw [hpow]
  field_simp [Real.pi_ne_zero]
  ring

private lemma contDiff_three_posPart_rpow_seven_halves :
    ContDiff ℝ 3 fun t : ℝ ↦ if 0 ≤ t then (t : ℝ) ^ (7 / 2 : ℝ) else 0 := by
  have hf : ContDiff ℝ (3 : ℕ) (fun t : ℝ ↦ t ^ (7 / 2 : ℝ)) :=
    Real.contDiff_rpow_const_of_le (by norm_num)
  have hg : ContDiff ℝ (3 : ℕ) (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  refine hf.if_nonneg hg fun i hi ↦ ?_
  have hiter : iteratedDeriv i (fun t : ℝ ↦ t ^ (7 / 2 : ℝ)) 0 = 0 := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    have hexp : (7 / 2 : ℝ) - (i : ℝ) ≠ 0 := by
      have hi3 : (i : ℝ) ≤ 3 := by exact_mod_cast hi
      linarith
    rw [Real.zero_rpow hexp, mul_zero]
  rw [hiter]
  symm
  rw [iteratedDeriv_eq_iterate]
  clear hiter
  have h0 : ∀ m : ℕ, deriv^[m] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      have hk : (deriv^[k + 1] fun _ : ℝ ↦ (0 : ℝ)) = deriv^[k] (deriv fun _ : ℝ ↦ (0 : ℝ)) :=
        Function.iterate_succ_apply (f := deriv) k (fun _ : ℝ ↦ (0 : ℝ))
      have hconst : (deriv fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
        funext fun _ ↦ deriv_const _ _
      rw [hk, hconst, ih]
  rw [h0 i]

/-- Global regularity `ContDiff ℝ 3 (plummerReducedDist · β)` for every `β : ℝ`. -/
theorem contDiff_three_plummerReducedDist (β : ℝ) :
    ContDiff ℝ 3 (fun e : ℝ ↦ plummerReducedDist e β) := by
  have heq : (fun e : ℝ ↦ plummerReducedDist e β) =
      fun e : ℝ ↦ (24 * √2 / (7 * π ^ 3)) *
        (if 0 ≤ -e then (-e) ^ (7 / 2 : ℝ) else 0) := by
    ext e
    rw [plummerReducedDist_def]
    rcases lt_trichotomy e 0 with he | rfl | he
    · have hne : 0 ≤ -e := by linarith
      simp [he, hne]
    · simp [Real.zero_rpow (by norm_num : (7 / 2 : ℝ) ≠ 0)]
    · have hne : ¬(0 ≤ -e) := by linarith
      simp [not_lt_of_gt he, hne]
  rw [heq]
  exact contDiff_const.mul (contDiff_three_posPart_rpow_seven_halves.comp contDiff_neg)

/-- Explicit energy derivative of `plummerReducedDist` for `e < 0`. -/
theorem hasDerivAt_plummerReducedDist {e : ℝ} (he : e < 0) (β : ℝ) :
    HasDerivAt (fun s : ℝ ↦ plummerReducedDist s β)
      (-(12 * √2 / π ^ 3) * (-e) ^ (5 / 2 : ℝ)) e := by
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) e := (hasDerivAt_id e).neg
  have hrpow := hneg.rpow_const (p := (7 / 2 : ℝ)) (Or.inl (by linarith))
  have hev : (fun s : ℝ ↦ plummerReducedDist s β) =ᶠ[𝓝 e]
      fun s : ℝ ↦ (24 * √2 / (7 * π ^ 3)) * (-s) ^ (7 / 2 : ℝ) := by
    filter_upwards [Iio_mem_nhds he] with s (hs : s < 0)
    rw [plummerReducedDist_def, ite_eq_left hs]
  refine ((hrpow.const_mul (24 * √2 / (7 * π ^ 3))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show (7 / 2 : ℝ) - 1 = (5 / 2 : ℝ) by norm_num]
  ring

/-- Nonvanishing of $\partial_e \tilde{Q}_{\mathrm{Pl}}(e, \beta)$ whenever $e < 0$. -/
theorem deriv_plummerReducedDist_ne_zero {e : ℝ} (he : e < 0) (β : ℝ) :
    deriv (fun s : ℝ ↦ plummerReducedDist s β) e ≠ 0 := by
  rw [(hasDerivAt_plummerReducedDist he β).deriv]
  have hpos : 0 < (-e) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hc : 0 < 12 * √2 / π ^ 3 := by positivity
  linarith [mul_pos hc hpos]

/-- Global `C^3` smoothness of `(x, v) ↦ plummerDist x v` on `Vec3 × Vec3`. -/
theorem contDiff_three_plummerDist :
    ContDiff ℝ 3 (fun q : Vec3 × Vec3 ↦ plummerDist q.1 q.2) := by
  have hE : ContDiff ℝ 3 (fun q : Vec3 × Vec3 ↦ particleEnergy plummerPotential q.1 q.2) := by
    have heq : (fun q : Vec3 × Vec3 ↦ particleEnergy plummerPotential q.1 q.2) =
        fun q : Vec3 × Vec3 ↦ ‖q.2‖ ^ 2 / 2 + plummerPotential q.1 := rfl
    rw [heq]
    exact (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const 2).add
      ((contDiff_plummerPotential.comp contDiff_fst).of_le le_top)
  have heq : (fun q : Vec3 × Vec3 ↦ plummerDist q.1 q.2) =
      fun q : Vec3 × Vec3 ↦ plummerReducedDist (particleEnergy plummerPotential q.1 q.2) 0 := by
    ext q
    simp [plummerDist_def, plummerReducedDist_def]
  rw [heq]
  exact (contDiff_three_plummerReducedDist 0).comp hE

private lemma beta_three_halves_nine_halves :
    ProbabilityTheory.beta (3 / 2 : ℝ) (9 / 2 : ℝ) = 7 * π / 256 := by
  have h1 : ProbabilityTheory.beta (3 / 2 : ℝ) (9 / 2 : ℝ) =
      (7 / 2 : ℝ) / 5 * ProbabilityTheory.beta (3 / 2 : ℝ) (7 / 2 : ℝ) := by
    rw [ProbabilityTheory.beta_comm (3 / 2) (9 / 2),
      show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
      ProbabilityTheory.beta_comm (7 / 2) (3 / 2)]
    norm_num
  have h2 : ProbabilityTheory.beta (3 / 2 : ℝ) (7 / 2 : ℝ) =
      (5 / 2 : ℝ) / 4 * ProbabilityTheory.beta (3 / 2 : ℝ) (5 / 2 : ℝ) := by
    rw [ProbabilityTheory.beta_comm (3 / 2) (7 / 2),
      show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
      ProbabilityTheory.beta_comm (5 / 2) (3 / 2)]
    norm_num
  have h3 : ProbabilityTheory.beta (3 / 2 : ℝ) (5 / 2 : ℝ) =
      (3 / 2 : ℝ) / 3 * ProbabilityTheory.beta (3 / 2 : ℝ) (3 / 2 : ℝ) := by
    rw [ProbabilityTheory.beta_comm (3 / 2) (5 / 2),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      ProbabilityTheory.beta_add_one_left (by norm_num) (by norm_num),
      ProbabilityTheory.beta_comm (3 / 2) (3 / 2)]
    norm_num
  rw [h1, h2, h3, ProbabilityTheory.beta_three_halves_three_halves]
  ring

private lemma integral_Ioo_sq_mul_one_sub_sq_rpow :
    ∫ s in Set.Ioo (0 : ℝ) 1, s ^ 2 * (1 - s ^ 2) ^ (7 / 2 : ℝ) = 7 * π / 512 := by
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
    · intro hu
      refine ⟨√u, ⟨Real.sqrt_pos.mpr hu.1, ?_⟩, Real.sq_sqrt hu.1.le⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hu.1.le hu.2
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    dsimp [ψ] at hxy
    nlinarith [hx.1, hy.1]
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (2 * s) (Set.Ioo (0 : ℝ) 1) s := fun s _ ↦ by
    simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * (1 - u) ^ (7 / 2 : ℝ))
  rw [himg] at hchg
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ |2 * s| • (ψ s ^ (1 / 2 : ℝ) * (1 - ψ s) ^ (7 / 2 : ℝ)))
      (fun s : ℝ ↦ 2 * (s ^ 2 * (1 - s ^ 2) ^ (7 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    dsimp only [ψ]
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hs0),
      show (s ^ 2) ^ (1 / 2 : ℝ) = s by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul] at hchg
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := (3 / 2 : ℝ)) (b := (9 / 2 : ℝ))
    (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hbeta
  have hcongr2 : Set.EqOn (fun t : ℝ ↦ t ^ ((3 / 2 : ℝ) - 1) * (1 - t) ^ ((9 / 2 : ℝ) - 1))
      (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ (7 / 2 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro t _
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr2, beta_three_halves_nine_halves] at hbeta
  have hchg' : ∫ (x : ℝ) in Set.Ioo (0 : ℝ) 1, x ^ (1 / 2 : ℝ) * (1 - x) ^ (7 / 2 : ℝ) =
      2 * ∫ (a : ℝ) in Set.Ioo (0 : ℝ) 1, a ^ 2 * (1 - a ^ 2) ^ (7 / 2 : ℝ) := hchg
  linarith

/-- Exact spatial mass density of the Plummer sphere:
$\int_{\mathbb{R}^3} Q_{\mathrm{Pl}}(x, v)\,dv = \rho_{\mathrm{Pl}}(x)$. -/
theorem spatialDensity_plummerDist (x : Vec3) :
    Integrable (fun v : Vec3 ↦ plummerDist x v) ∧
      ∫ v : Vec3, plummerDist x v = plummerDensity x := by
  let U := -plummerPotential x
  have hU_pos : 0 < U := neg_pos.mpr (plummerPotentialProfile_neg ‖x‖)
  let R : ℝ := √(2 * U)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 2 * U := Real.sq_sqrt (by linarith)
  let C : ℝ := 24 * √2 / (7 * π ^ 3)
  let g : ℝ → ℝ := (Set.Iio R).indicator fun s ↦
    C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))
  have hfun : (fun v : Vec3 ↦ plummerDist x v) = fun v : Vec3 ↦ g ‖v‖ := by
    ext v
    rw [plummerDist_def, plummerReducedDist_def, particleEnergy_def]
    have hcond : ‖v‖ ^ 2 / 2 + plummerPotential x < 0 ↔ ‖v‖ < R := by
      have h1 : ‖v‖ ^ 2 / 2 + plummerPotential x < 0 ↔ ‖v‖ ^ 2 < R ^ 2 := by
        rw [hR_sq]; dsimp [U]; constructor <;> intro h <;> linarith
      rw [h1]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg v, hR_pos],
        fun h ↦ by nlinarith [norm_nonneg v]⟩
    by_cases hv : ‖v‖ < R
    · have hlt : ‖v‖ ^ 2 / 2 + plummerPotential x < 0 := hcond.mpr hv
      rw [ite_eq_left hlt]
      dsimp only [g]
      rw [Set.indicator_of_mem (show ‖v‖ ∈ Set.Iio R from hv)]
      dsimp only [C]
      rw [show -(‖v‖ ^ 2 / 2 + plummerPotential x) = (1 / 2 : ℝ) * (R ^ 2 - ‖v‖ ^ 2) by
        rw [hR_sq]; dsimp [U]; ring, Real.mul_rpow (by positivity) (by nlinarith [hR_sq, hv])]
    · have hnlt : ¬(‖v‖ ^ 2 / 2 + plummerPotential x < 0) := fun h ↦ hv (hcond.mp h)
      rw [ite_eq_right hnlt]
      dsimp only [g]
      rw [Set.indicator_of_notMem (show ‖v‖ ∉ Set.Iio R from hv)]
  have hrad_int : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ Vec3 - 1) • g s)
      (Set.Ioi 0) volume := by
    rw [finrank_euclideanSpace_fin]
    have hEq : Set.EqOn
        (fun s : ℝ ↦ s ^ (3 - 1) • g s)
        ((Set.Ioo 0 R).indicator fun s : ℝ ↦
          s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))))
        (Set.Ioi 0) := by
      intro s (hs : 0 < s)
      by_cases hslt : s < R
      · simp [g, hs, hslt, smul_eq_mul]
      · simp [g, hslt]
    have hint_oo : IntegrableOn (fun s : ℝ ↦
        s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))))
        (Set.Ioo 0 R) := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioo_subset_Icc_self
      exact Continuous.continuousOn (by fun_prop)
    have hint_ind : Integrable
        ((Set.Ioo 0 R).indicator fun s : ℝ ↦
          s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ)))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint_oo
    exact hint_ind.integrableOn.congr_fun hEq.symm measurableSet_Ioi
  have hint_v : Integrable (fun v : Vec3 ↦ g ‖v‖) :=
    (integrable_fun_norm_addHaar (volume : Measure Vec3) (f := g)).mpr hrad_int
  refine ⟨hfun ▸ hint_v, ?_⟩
  rw [hfun, integral_fun_norm_addHaar (volume : Measure Vec3) g, finrank_euclideanSpace_fin]
  have hball : (3 : ℝ) * (volume : Measure Vec3).real (Metric.ball 0 1) = 4 * π := by
    simpa [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin] using
      volume_toSphere_fin_three
  have hEq : Set.EqOn
      (fun s : ℝ ↦ s ^ (3 - 1) • g s)
      ((Set.Ioo 0 R).indicator fun s : ℝ ↦
        s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))))
      (Set.Ioi 0) := by
    intro s (hs : 0 < s)
    by_cases hslt : s < R
    · simp [g, hs, hslt, smul_eq_mul]
    · simp [g, hslt]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioo,
    Set.Ioi_inter_Ioo, show max (0 : ℝ) 0 = 0 from max_self 0]
  have hsub : ∫ s in Set.Ioo (0 : ℝ) R,
      s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))) =
      C * (1 / 2 : ℝ) ^ (7 / 2 : ℝ) * R ^ 10 *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ 2 * (1 - t ^ 2) ^ (7 / 2 : ℝ) := by
    have himg : (fun t : ℝ ↦ R * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) R := by
      ext s; refine ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨mul_pos hR_pos ht.1, by nlinarith [ht.2]⟩
      · intro hs; refine ⟨s / R, ⟨div_pos hs.1 hR_pos, (div_lt_one hR_pos).mpr hs.2⟩, ?_⟩
        field_simp [hR_pos.ne']
    have hchg := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul R).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hR_pos.ne' h)
      (fun s : ℝ ↦ s ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) * (R ^ 2 - s ^ 2) ^ (7 / 2 : ℝ))))
    rw [himg] at hchg
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ |R| • ((R * t) ^ 2 * (C * ((1 / 2 : ℝ) ^ (7 / 2 : ℝ) *
          (R ^ 2 - (R * t) ^ 2) ^ (7 / 2 : ℝ)))))
        (fun t : ℝ ↦ C * (1 / 2 : ℝ) ^ (7 / 2 : ℝ) * R ^ 10 *
          (t ^ 2 * (1 - t ^ 2) ^ (7 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      dsimp only
      have hfac : R ^ 2 - (R * t) ^ 2 = R ^ 2 * (1 - t ^ 2) := by ring
      have hpow : (R ^ 2) ^ (7 / 2 : ℝ) = R ^ 7 := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
          show ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [smul_eq_mul, abs_of_pos hR_pos, hfac, Real.mul_rpow (sq_nonneg R)
        (by nlinarith [ht.1, ht.2]), hpow]
      ring
    rw [hchg, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  rw [hsub, integral_Ioo_sq_mul_one_sub_sq_rpow]
  have hhalf : (1 / 2 : ℝ) ^ (7 / 2 : ℝ) = √2 / 16 := by
    have h2 : (1 / 2 : ℝ) ^ (7 / 2 : ℝ) = (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_add (by positivity)]
      congr 1; norm_num
    have hs : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = √2 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
        div_eq_div_iff (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2, hs]; ring
  have hR10 : R ^ 10 = 32 * U ^ 5 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hR_sq, mul_pow]
    ring
  have hU5 : U ^ 5 = (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    have hU_eq : U = (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      dsimp [U]; rw [plummerPotential_def, plummerPotentialProfile_def, neg_neg]
    rw [hU_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [← mul_assoc, hball]
  calc
    4 * π * (C * (1 / 2 : ℝ) ^ (7 / 2 : ℝ) * R ^ 10 * (7 * π / 512))
        = (4 * π) * (C * (√2 / 16) * (32 * U ^ 5) * (7 * π / 512)) := by
          rw [hhalf, hR10]
    _ = (3 / (4 * π)) * U ^ 5 := by
          dsimp [C]
          have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hnum : 4 * π * (24 * √2 / (7 * π ^ 3) * (√2 / 16) * (32 * U ^ 5) * (7 * π / 512)) =
              (3 / (4 * π)) * U ^ 5 * (√2 ^ 2 / 2) := by
            field_simp [Real.pi_ne_zero]
            ring
          rw [hnum, hsq2]
          ring
    _ = plummerDensity x := by
          rw [plummerDensity_def, plummerDensityProfile_def, hU5]

private lemma integrable_plummerDensity_div_norm (x : Vec3) :
    Integrable (fun y : Vec3 ↦ spatialDensity (fun _ ↦ plummerDist) 0 y / ‖y - x‖) := by
  have hEq : (fun y : Vec3 ↦ spatialDensity (fun _ ↦ plummerDist) 0 y / ‖y - x‖) =
      fun y : Vec3 ↦ plummerDensity y / ‖y - x‖ := funext fun y ↦ by
    rw [spatialDensity_def, (spatialDensity_plummerDist y).2]
  rw [hEq]
  have hcont_pl : Continuous plummerDensity := by
    have heq : plummerDensity = fun y : Vec3 ↦ (3 / (4 * π)) * (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) :=
      funext fun y ↦ plummerDensityProfile_def ‖y‖
    rw [heq]
    exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun y ↦ Or.inl (one_add_sq_pos ‖y‖).ne')
  let B : Set Vec3 := Metric.ball x 1
  have hB_int : IntegrableOn (fun y : Vec3 ↦ plummerDensity y / ‖y - x‖) B volume := by
    have hnorm : IntegrableOn (fun y : Vec3 ↦ ‖x - y‖ ^ (-1 : ℝ)) B volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (s := -1)
        (by rw [finrank_euclideanSpace_fin]; norm_num) x
    have hle : ∀ y ∈ B, ‖plummerDensity y / ‖y - x‖‖ ≤ (3 / (4 * π)) * ‖x - y‖ ^ (-1 : ℝ) := by
      intro y _
      have hρ_le : plummerDensity y ≤ 3 / (4 * π) := by
        rw [plummerDensity_def, plummerDensityProfile_def]
        have h1 : (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
          have : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
          exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)
        nlinarith [show (0 : ℝ) ≤ 3 / (4 * π) by positivity]
      have hρ_nn : 0 ≤ plummerDensity y := by
        rw [plummerDensity_def, plummerDensityProfile_def]
        positivity
      rw [Real.norm_of_nonneg (div_nonneg hρ_nn (norm_nonneg _)), div_eq_mul_inv,
        norm_sub_rev y x, Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right hρ_le (inv_nonneg.mpr (norm_nonneg _))
    refine (hnorm.const_mul (3 / (4 * π))).mono' ?_ ?_
    · exact (hcont_pl.measurable.div
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hle y hy
  have hBc_int : IntegrableOn (fun y : Vec3 ↦ plummerDensity y / ‖y - x‖) Bᶜ volume := by
    have hglob : Integrable (fun y : Vec3 ↦ (1 + ‖y‖ ^ 2) ^ (-(5 / 2 : ℝ))) volume := by
      have h0 := TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure Vec3) one_ne_zero
        (r := 5) (by rw [finrank_euclideanSpace_fin]; norm_num)
      simpa only [one_pow, show (-(5 : ℝ) / 2) = -(5 / 2 : ℝ) by norm_num] using h0
    refine (hglob.const_mul (3 / (4 * π))).integrableOn.mono' ?_ ?_
    · exact (hcont_pl.measurable.div
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      have hge : 1 ≤ ‖y - x‖ := by
        have hmem : ¬dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        rw [dist_eq_norm] at hmem
        exact not_lt.mp hmem
      have hρ_nn : 0 ≤ plummerDensity y := by
        rw [plummerDensity_def, plummerDensityProfile_def]
        positivity
      rw [Real.norm_of_nonneg (div_nonneg hρ_nn (norm_nonneg _)), plummerDensity_def,
        plummerDensityProfile_def]
      exact div_le_self (by positivity) hge
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hB_int.union hBc_int

private lemma integral_Ioo_sq_mul_one_add_sq_five_halves (r : ℝ) (hr : 0 ≤ r) :
    ∫ s in Set.Ioo (0 : ℝ) r, s ^ 2 * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)) =
      (r ^ 3 / 3) * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let F : ℝ → ℝ := fun s ↦ (s ^ 3 / 3) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ))
  have hderiv : ∀ s ∈ Set.uIcc 0 r, HasDerivAt F (s ^ 2 * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (s ^ 2) s := by
      simpa using ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ)))
        (-3 * s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) s := by
      have hb : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
      refine (hb.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (one_add_sq_pos s).ne')).congr_deriv ?_
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
      ring
    refine (h1.mul h2).congr_deriv ?_
    have hpow : (1 + s ^ 2) ^ (-(3 / 2 : ℝ)) =
        (1 + s ^ 2) * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' (one_add_sq_pos s).le (by norm_num : (1 : ℝ) + -(5 / 2 : ℝ) ≠ 0)]
      congr 1; norm_num
    rw [hpow]; ring
  have hcont : Continuous (fun s : ℝ ↦ s ^ 2 * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) :=
    (continuous_pow 2).mul ((continuous_const.add (continuous_pow 2)).rpow_const
      fun s ↦ Or.inl (one_add_sq_pos s).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo] at hftc
  simpa [F] using hftc

private lemma integral_Ioi_mul_one_add_sq_five_halves (r : ℝ) (hr : 0 ≤ r) :
    ∫ s in Set.Ioi r, s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)) =
      (1 / 3 : ℝ) * (1 + r ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let F : ℝ → ℝ := fun s ↦ -(1 / 3 : ℝ) * (1 + s ^ 2) ^ (-(3 / 2 : ℝ))
  have hderiv : ∀ s ∈ Set.Ici r, HasDerivAt F (s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) s := by
    intro s _
    have hb : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    refine ((hb.rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl (one_add_sq_pos s).ne')).const_mul (-(1 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
    ring
  have hint : IntegrableOn (fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) (Set.Ioi r) := by
    have hrad := TauCeti.integrable_norm_rpow_mul_rpow_neg_one_add_norm_sq
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (p := 0) (r := 5) le_rfl
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    have hrad' := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (f := fun s : ℝ ↦ (1 + s ^ 2) ^ (-(5 / 2 : ℝ)))).mp (by
        simpa only [Real.rpow_zero, one_mul, show (-(5 : ℝ) / 2) = -(5 / 2 : ℝ) by norm_num] using
          hrad)
    have hIoi0 : IntegrableOn (fun s : ℝ ↦ s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) (Set.Ioi 0) := by
      simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hrad'
    exact hIoi0.mono_set (Set.Ioi_subset_Ioi hr)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ ↦ 1 + s ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Filter.Tendsto.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) tendsto_id)
    have hrpow : Tendsto (fun t : ℝ ↦ -(1 / 3 : ℝ) * t ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (-(1 / 3 : ℝ))
    exact hrpow.comp hsq
  have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa [F] using hIoi

/-- Global Newtonian potential identity $U_{\mathrm{Pl}}(x) =
-\int_{\mathbb{R}^3} \frac{\rho_{\mathrm{Pl}}(y)}{\|y - x\|}\,dy$. -/
theorem plummerPotential_eq_newtonianPotential (x : Vec3) :
    plummerPotential x = newtonianPotential (spatialDensity (fun _ ↦ plummerDist) 0) x := by
  have hEq : spatialDensity (fun _ ↦ plummerDist) 0 = fun y : Vec3 ↦ plummerDensityProfile ‖y‖ :=
    funext fun y ↦ by rw [spatialDensity_def, (spatialDensity_plummerDist y).2, plummerDensity_def]
  have hint := integrable_plummerDensity_div_norm x
  rw [hEq] at hint ⊢
  rcases eq_or_ne x 0 with rfl | hx
  · rw [newtonianPotential_radial_eq hint, plummerPotential_def, norm_zero,
      plummerPotentialProfile_zero]
    have hcongr1 : Set.EqOn
        (fun s : ℝ ↦ s ^ 2 * plummerDensityProfile s / max s 0)
        (fun s : ℝ ↦ (3 / (4 * π)) * (s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)))) (Set.Ioi 0) := by
      intro s (hs : 0 < s)
      dsimp only
      rw [max_eq_left hs.le, plummerDensityProfile_def]
      field_simp [hs.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr1, integral_const_mul,
      integral_Ioi_mul_one_add_sq_five_halves 0 le_rfl]
    norm_num
    field_simp [Real.pi_ne_zero]
  · have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [newtonianPotential_radial_eq_split hx hint, plummerPotential_def,
      plummerPotentialProfile_def]
    have hinner : (∫ s in Set.Ioo (0 : ℝ) ‖x‖, s ^ 2 * plummerDensityProfile s) =
        (3 / (4 * π)) * ((‖x‖ ^ 3 / 3) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by
      simp_rw [plummerDensityProfile_def, show ∀ s : ℝ, s ^ 2 * ((3 / (4 * π)) *
          (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) = (3 / (4 * π)) * (s ^ 2 * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)))
        from fun s ↦ by ring, integral_const_mul,
        integral_Ioo_sq_mul_one_add_sq_five_halves ‖x‖ hr0.le]
    have houter : (∫ s in Set.Ioi ‖x‖, s * plummerDensityProfile s) =
        (3 / (4 * π)) * ((1 / 3 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by
      simp_rw [plummerDensityProfile_def, show ∀ s : ℝ, s * ((3 / (4 * π)) *
          (1 + s ^ 2) ^ (-(5 / 2 : ℝ))) = (3 / (4 * π)) * (s * (1 + s ^ 2) ^ (-(5 / 2 : ℝ)))
        from fun s ↦ by ring, integral_const_mul, integral_Ioi_mul_one_add_sq_five_halves ‖x‖
          hr0.le]
    rw [hinner, houter]
    have hpow : (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num : (1 : ℝ) + -(3 / 2 : ℝ) ≠ 0)]
      congr 1; norm_num
    rw [hpow]
    field_simp [Real.pi_ne_zero, hr0.ne']
    ring

/-- **Global steady-state Vlasov-Poisson solution proof for the Plummer sphere**:
`(plummerDist, plummerPotential)` satisfies `IsGravitationalVlasovPoissonOn` on all of
`(Set.univ, Set.univ)`. -/
theorem plummerDist_isGravitationalVlasovPoissonOn :
    IsGravitationalVlasovPoissonOn (fun _ ↦ plummerDist) (fun _ ↦ plummerPotential)
      Set.univ Set.univ := by
  rw [isGravitationalVlasovPoissonOn_iff]
  refine ⟨fun t x v _ ↦ ?_, fun t x _ ↦ ?_,
    fun _ ↦ tendsto_plummerPotential_cobounded, fun _ x ↦ ?_⟩
  · have hU_diff : DifferentiableAt ℝ plummerPotential x :=
      (contDiff_plummerPotential.differentiable (by norm_num)) x
    have hred_diff : Differentiable ℝ (fun e : ℝ ↦ plummerReducedDist e 0) :=
      (contDiff_three_plummerReducedDist 0).differentiable (by norm_num)
    have hE_x : HasFDerivAt (fun y : Vec3 ↦ particleEnergy plummerPotential y v)
        (fderiv ℝ plummerPotential x) x := by
      have hid : (fun y : Vec3 ↦ particleEnergy plummerPotential y v) =
          fun y : Vec3 ↦ ‖v‖ ^ 2 / 2 + plummerPotential y := funext fun y ↦ rfl
      rw [hid]
      exact ((hasFDerivAt_const (‖v‖ ^ 2 / 2) x).add hU_diff.hasFDerivAt).congr_fderiv
        (by ext w; simp)
    have hE_v : HasFDerivAt (fun w : Vec3 ↦ particleEnergy plummerPotential x w)
        (innerSL ℝ v) v := by
      have hid : (fun w : Vec3 ↦ particleEnergy plummerPotential x w) =
          fun w : Vec3 ↦ ‖w‖ ^ 2 / 2 + plummerPotential x := funext fun w ↦ rfl
      rw [hid]
      have hsq : HasFDerivAt (fun w : Vec3 ↦ ‖w‖ ^ 2) (2 • innerSL ℝ v) v := by
        have h := TauCeti.hasFDerivAt_norm_sq_sub (0 : Vec3) v
        simpa using h
      have hkin : HasFDerivAt (fun w : Vec3 ↦ ‖w‖ ^ 2 / 2) (innerSL ℝ v) v := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) (‖v‖ ^ 2) :=
          (hasDerivAt_id (‖v‖ ^ 2)).div_const 2
        refine (hdiv.comp_hasFDerivAt v hsq).congr_fderiv ?_
        ext w; simp
      exact (hkin.add (hasFDerivAt_const (plummerPotential x) v)).congr_fderiv (by ext w; simp)
    have hf_x : HasFDerivAt (fun y : Vec3 ↦ plummerDist y v)
        (deriv (fun e : ℝ ↦ plummerReducedDist e 0) (particleEnergy plummerPotential x v) •
          fderiv ℝ plummerPotential x) x := by
      have heq : (fun y : Vec3 ↦ plummerDist y v) =
          (fun e : ℝ ↦ plummerReducedDist e 0) ∘
            (fun y : Vec3 ↦ particleEnergy plummerPotential y v) :=
        funext fun y ↦ by simp [plummerDist_def, plummerReducedDist_def]
      rw [heq]
      exact (hred_diff (particleEnergy plummerPotential x v)).hasDerivAt.comp_hasFDerivAt x hE_x
    have hf_v : HasFDerivAt (fun w : Vec3 ↦ plummerDist x w)
        (deriv (fun e : ℝ ↦ plummerReducedDist e 0) (particleEnergy plummerPotential x v) •
          innerSL ℝ v) v := by
      have heq : (fun w : Vec3 ↦ plummerDist x w) =
          (fun e : ℝ ↦ plummerReducedDist e 0) ∘
            (fun w : Vec3 ↦ particleEnergy plummerPotential x w) :=
        funext fun w ↦ by simp [plummerDist_def, plummerReducedDist_def]
      rw [heq]
      exact (hred_diff (particleEnergy plummerPotential x v)).hasDerivAt.comp_hasFDerivAt v hE_v
    have hgrad_x : gradient (fun y : Vec3 ↦ plummerDist y v) x =
        deriv (fun e : ℝ ↦ plummerReducedDist e 0) (particleEnergy plummerPotential x v) •
          gradient plummerPotential x := by
      have hfd : HasFDerivAt (fun y : Vec3 ↦ plummerDist y v)
          (toDual ℝ Vec3 (deriv (fun e : ℝ ↦ plummerReducedDist e 0)
            (particleEnergy plummerPotential x v) • gradient plummerPotential x)) x := by
        refine hf_x.congr_fderiv ?_
        ext w; simp
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    have hgrad_v : gradient (fun w : Vec3 ↦ plummerDist x w) v =
        deriv (fun e : ℝ ↦ plummerReducedDist e 0) (particleEnergy plummerPotential x v) • v := by
      have hfd : HasFDerivAt (fun w : Vec3 ↦ plummerDist x w)
          (toDual ℝ Vec3 (deriv (fun e : ℝ ↦ plummerReducedDist e 0)
            (particleEnergy plummerPotential x v) • v)) v := by
        refine hf_v.congr_fderiv ?_
        ext w; simp
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    refine ⟨differentiableAt_const _, hf_x.differentiableAt, hf_v.differentiableAt, hU_diff, ?_⟩
    rw [vlasovResidual_def, deriv_const, zero_add, hgrad_x, hgrad_v, inner_smul_right,
      inner_smul_right, real_inner_comm v (gradient plummerPotential x), sub_self]
  · refine ⟨(contDiff_plummerPotential.of_le le_top).contDiffAt, ?_⟩
    rw [laplacian_plummerPotential, spatialDensity_def, (spatialDensity_plummerDist x).2]
  · exact ⟨(spatialDensity_plummerDist x).1, integrable_plummerDensity_div_norm x,
      plummerPotential_eq_newtonianPotential x⟩

/-- Exact characterization of the open planar active support of the Plummer sphere:
`(R', P') ∈ activePlanarSupport plummerReducedDist plummerPotentialProfile` iff
`0 < R'` and `P' ^ 2 / 2 + plummerPotentialProfile R' < 0` (so its radial projection is all of
`Set.Ioi 0`). -/
theorem mem_activePlanarSupport_plummer_iff (w : ℝ × ℝ) :
    w ∈ activePlanarSupport plummerReducedDist plummerPotentialProfile ↔
      0 < w.1 ∧ w.2 ^ 2 / 2 + plummerPotentialProfile w.1 < 0 := by
  rcases w with ⟨R', P'⟩
  constructor
  · rintro ⟨hR', β, hβ, hQpos⟩
    refine ⟨hR', ?_⟩
    by_contra hge
    have he_nn : 0 ≤ P' ^ 2 / 2 + plummerPotentialProfile R' + β / (2 * R' ^ 2) :=
      add_nonneg (not_lt.mp hge) (div_nonneg hβ.le (by positivity))
    rw [plummerReducedDist_of_nonneg he_nn] at hQpos
    exact lt_irrefl 0 hQpos
  · rintro ⟨hR', hlt⟩
    let β : ℝ := -R' ^ 2 * (P' ^ 2 / 2 + plummerPotentialProfile R')
    have hβ_pos : 0 < β := by
      dsimp [β]
      nlinarith [sq_pos_of_pos hR']
    refine ⟨hR', β, hβ_pos, ?_⟩
    have he_eq : P' ^ 2 / 2 + plummerPotentialProfile R' + β / (2 * R' ^ 2) =
        (P' ^ 2 / 2 + plummerPotentialProfile R') / 2 := by
      dsimp [β]
      field_simp [hR'.ne']
      ring
    have he_lt : P' ^ 2 / 2 + plummerPotentialProfile R' + β / (2 * R' ^ 2) < 0 := by
      rw [he_eq]; linarith
    rw [plummerReducedDist_def, ite_eq_left he_lt]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (neg_pos.mpr he_lt) _)

/-- Refutation of linear potential gradient $u'_{\mathrm{Pl}}(r) = \alpha r$ on $(0, \infty)$:
for any $\alpha \in \mathbb{R}$, there exists $r > 0$ (e.g. $r \in \{1, 2\}$) where
$u'_{\mathrm{Pl}}(r) \neq \alpha r$. -/
theorem not_plummerPotentialProfile_deriv_linear :
    ¬ ∃ α : ℝ, ∀ r : ℝ, 0 < r → deriv plummerPotentialProfile r = α * r := by
  rintro ⟨α, hlin⟩
  have h1 : deriv plummerPotentialProfile 1 = α * 1 := hlin 1 zero_lt_one
  have h2 : deriv plummerPotentialProfile 2 = α * 2 := hlin 2 (by norm_num)
  rw [(hasDerivAt_plummerPotentialProfile 1).deriv] at h1
  rw [(hasDerivAt_plummerPotentialProfile 2).deriv] at h2
  have h12 : (1 + (1 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + (2 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) := by
    linarith
  have heq_pows : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simpa only [one_pow, show (1 : ℝ) + 1 = 2 by norm_num,
      show (1 : ℝ) + (2 : ℝ) ^ 2 = 5 by norm_num] using h12
  have hlt : (5 : ℝ) ^ (-(3 / 2 : ℝ)) < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
  linarith

/-- Stationary counterexample to radial-harmonic rigidity without non-stationarity:
the unbounded-support steady-state Plummer sphere `(plummerDist, plummerPotential)` together with
the identity transformation `R(t, r, p_r) = r`, `P(t, r, p_r) = p_r`, `B = β`, `H ≡ 0`, and
`I = Set.Ioi 0` (`δ₀ = 1`, `ε₀ = 1`) satisfies **every** hypothesis of
`Papers.«arxiv-2107.01541».kurth_rigidity_theorem` except `∃ t₀, σ t₀ ≠ 1` (since `σ ≡ 1`), yet
`deriv plummerPotentialProfile r = α * r` fails on `closure (Set.Ioi 0) = Set.Ici 0`. -/
theorem not_kurth_rigidity_stationary_plummer :
    let R : ℝ → ℝ → ℝ → ℝ := fun _ r _ ↦ r
    let P : ℝ → ℝ → ℝ → ℝ := fun _ _ p_r ↦ p_r
    let H : ℝ → ℝ × ℝ → ℝ := fun _ _ ↦ 0
    let I : Set ℝ := Set.Ioi 0
    let S_Q : Set (ℝ × ℝ) := activePlanarSupport plummerReducedDist plummerPotentialProfile
    IsPreconnected I ∧ I ⊆ Set.Ioi 0 ∧
    IsGravitationalVlasovPoissonOn (fun _ ↦ plummerDist) (fun _ ↦ plummerPotential)
      Set.univ {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (∅ : Set ℝ)} ∧
    ContDiff ℝ 3 (fun q : Vec3 × Vec3 ↦ plummerDist q.1 q.2) ∧
    (∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      plummerDist x v = jeansPhaseFunc plummerReducedDist plummerPotentialProfile x v) ∧
    (∀ x : Vec3, plummerPotential x = plummerPotentialProfile ‖x‖) ∧
    ContDiff ℝ 1 plummerPotential ∧
    DifferentiableAt ℝ (deriv plummerPotentialProfile) 0 ∧
    deriv plummerPotentialProfile 0 = 0 ∧
    (∀ e β : ℝ, 0 ≤ β → 0 ≤ plummerReducedDist e β) ∧
    Measurable (Function.uncurry plummerReducedDist) ∧
    IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < plummerReducedDist q.1 q.2} ∧
    (∀ q : ℝ × ℝ, 0 < q.2 → 0 < plummerReducedDist q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry plummerReducedDist) q ∧
        deriv (fun e ↦ plummerReducedDist e q.2) q.1 ≠ 0) ∧
    S_Q ⊆ I ×ˢ Set.univ ∧
    (∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ S_Q}).Nonempty ∧ IsPreconnected {P' : ℝ | (R', P') ∈ S_Q}) ∧
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-(1 : ℝ)) 1 ⊆ S_Q) ∧
    (∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      plummerDist x v = ansatzPhaseFunc plummerReducedDist plummerPotentialProfile R P t x v) ∧
    ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)) ∧
    (∀ t : ℝ, Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ)) ∧
    ContDiff ℝ 2 (Function.uncurry H) ∧
    (∀ r p_r s : ℝ, HasDerivAt (fun τ ↦ (R τ r p_r, P τ r p_r))
      (partialSnd (H s) (R s r p_r, P s r p_r), -partialFst (H s) (R s r p_r, P s r p_r)) s) ∧
    (∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) ∧
    (∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ r p_r : ℝ, jacobianDet2 R P 0 r p_r = 1) ∧
    (¬ ∃ α : ℝ, ∀ r ∈ closure I, deriv plummerPotentialProfile r = α * r) := by
  dsimp only
  have hvp_sub : IsGravitationalVlasovPoissonOn (fun _ ↦ plummerDist) (fun _ ↦ plummerPotential)
      Set.univ {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (∅ : Set ℝ)} := by
    have h0 := plummerDist_isGravitationalVlasovPoissonOn
    rw [isGravitationalVlasovPoissonOn_iff] at h0 ⊢
    exact ⟨h0.1, fun t x _ ↦ h0.2.1 t x (Set.mem_univ _), h0.2.2.1, h0.2.2.2⟩
  have huQ_c2_zero : DifferentiableAt ℝ (deriv plummerPotentialProfile) 0 := by
    have hcd : ContDiff ℝ ⊤ (deriv plummerPotentialProfile) := by
      have heq : deriv plummerPotentialProfile = fun r : ℝ ↦ fderiv ℝ plummerPotentialProfile r 1 :=
        funext fun r ↦ by simp
      rw [heq]
      exact (contDiff_plummerPotentialProfile.fderiv_right (m := ⊤) le_rfl).clm_apply contDiff_const
    exact hcd.differentiable (by norm_num) 0
  have hQ_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ plummerReducedDist e β := fun e β _ ↦ by
    rw [plummerReducedDist_def]
    split_ifs with he
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    · exact le_rfl
  have hQ_meas : Measurable (Function.uncurry plummerReducedDist) := by
    have heq : Function.uncurry plummerReducedDist =
        (fun e : ℝ ↦ plummerReducedDist e 0) ∘ Prod.fst :=
      funext fun ⟨e, β⟩ ↦ by simp [Function.uncurry, plummerReducedDist_def]
    rw [heq]
    exact (contDiff_three_plummerReducedDist 0).continuous.measurable.comp measurable_fst
  have hQ_pos_eq : {q : ℝ × ℝ | 0 < q.2 ∧ 0 < plummerReducedDist q.1 q.2} =
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 < 0} := by
    ext ⟨e, β⟩
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    rw [plummerReducedDist_def]
    split_ifs with he
    · exact ⟨fun _ ↦ he, fun _ ↦ mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)⟩
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h he⟩
  have hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < plummerReducedDist q.1 q.2} := by
    rw [hQ_pos_eq]
    exact (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst continuous_const)
  have hQ_reg : ∀ q : ℝ × ℝ, 0 < q.2 → 0 < plummerReducedDist q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry plummerReducedDist) q ∧
        deriv (fun e ↦ plummerReducedDist e q.2) q.1 ≠ 0 := by
    rintro ⟨e, β⟩ hβ hpos
    have he : e < 0 := ((Set.ext_iff.mp hQ_pos_eq (e, β)).mp ⟨hβ, hpos⟩).2
    have heq_f : Function.uncurry plummerReducedDist =
        (fun s : ℝ ↦ plummerReducedDist s 0) ∘ Prod.fst :=
      funext fun ⟨s, _⟩ ↦ by simp [Function.uncurry, plummerReducedDist_def]
    refine ⟨?_, deriv_plummerReducedDist_ne_zero he β⟩
    rw [heq_f]
    exact ((contDiff_three_plummerReducedDist 0).differentiable (by norm_num) e).comp (e, β)
      differentiableAt_fst
  refine ⟨isPreconnected_Ioi, Subset.rfl, hvp_sub, contDiff_three_plummerDist,
    fun _ _ _ ↦ rfl, plummerPotential_def, contDiff_plummerPotential.of_le le_top, huQ_c2_zero,
    deriv_plummerPotentialProfile_zero, hQ_nn, hQ_meas, hQ_open, hQ_reg,
    fun w hw ↦ ⟨((mem_activePlanarSupport_plummer_iff w).mp hw).1, Set.mem_univ _⟩,
    fun R' (hR' : 0 < R') ↦ ?_, ?_, fun t x hx v ↦ ?_,
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd),
    fun _ ↦ Set.bijOn_id _, contDiff_const,
    fun r p_r s ↦ by simpa using (hasDerivAt_const s r).prodMk (hasDerivAt_const s p_r),
    fun _ _ _ _ ↦ by simp, fun _ _ ↦ ?_, fun _ _ ↦ by simp [jacobianDet2_def], ?_⟩
  · have hlt : plummerPotentialProfile R' < 0 := plummerPotentialProfile_neg R'
    refine ⟨⟨0, (mem_activePlanarSupport_plummer_iff (R', 0)).mpr ⟨hR', by simpa using hlt⟩⟩, ?_⟩
    let B : ℝ := √(-2 * plummerPotentialProfile R')
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have heq : {P' : ℝ | (R', P') ∈ activePlanarSupport plummerReducedDist plummerPotentialProfile}
        = Set.Ioo (-B) B := by
      ext P'
      have hpos : 0 < -2 * plummerPotentialProfile R' := by linarith
      have hBsq : B ^ 2 = -2 * plummerPotentialProfile R' := Real.sq_sqrt hpos.le
      simp only [Set.mem_ofPred_eq, mem_activePlanarSupport_plummer_iff, Set.mem_Ioo, hR', true_and]
      constructor
      · intro h
        have habs : |P'| < |B| := sq_lt_sq.mp (by linarith)
        rw [abs_of_nonneg hB_nn] at habs
        exact abs_lt.mp habs
      · intro ⟨h1, h2⟩
        have habs : |P'| < B := abs_lt.mpr ⟨h1, h2⟩
        nlinarith [abs_nonneg P', sq_abs P']
    rw [heq]
    exact isPreconnected_Ioo
  · rintro ⟨R', P'⟩ ⟨⟨hR0, hR1⟩, ⟨hP1, hP2⟩⟩
    rw [mem_activePlanarSupport_plummer_iff]
    refine ⟨hR0, ?_⟩
    have hPsq : P' ^ 2 < 1 := by
      have habs : |P'| < 1 := abs_lt.mpr ⟨hP1, hP2⟩
      nlinarith [abs_nonneg P', sq_abs P']
    have h1R2 : 1 + R' ^ 2 < 2 := by nlinarith [hR0, hR1]
    have hgt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (1 + R' ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + R' ^ 2)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_lt_rpow (by positivity) h1R2 (by norm_num))
    have h2_gt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
      have hsqrt2_lt : √2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
      exact (one_div (2 : ℝ)) ▸ inv_strictAnti₀ (Real.sqrt_pos.mpr two_pos) hsqrt2_lt
    rw [plummerPotentialProfile_def]
    linarith
  · rw [ansatzPhaseFunc_def, ansatzRadial_def, plummerDist_def, particleEnergy_def,
      plummerPotential_def, norm_v_sq_eq_radialMomentum_sq_add_angMomSq_div hx v]
    congr 1
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp [hδ.ne']
  · rintro ⟨α, hlin⟩
    exact not_plummerPotentialProfile_deriv_linear ⟨α, fun r hr ↦ hlin r (subset_closure hr)⟩

end PlummerCounterexample

/-! ### 2. Global vs. Support-Restricted Potential Conclusion on the Periodic Kurth Family -/

section KurthGlobalPotentialCounterexample

/-- Refutation of a global linear potential gradient for `kurthPotentialProfile`: there is no
`α ∈ ℝ` with `deriv kurthPotentialProfile r = α * r` for all `r > 0`, since `u'_{Q_K}(r) = r`
on `(0, 1]` whereas `u'_{Q_K}(r) = r⁻²` on `(1, ∞)`. -/
theorem not_kurthPotentialProfile_deriv_linear_global :
    ¬ ∃ α : ℝ, ∀ r : ℝ, 0 < r → deriv kurthPotentialProfile r = α * r := by
  rintro ⟨α, hlin⟩
  have h1 : deriv kurthPotentialProfile 1 = α * 1 := hlin 1 zero_lt_one
  have h2 : deriv kurthPotentialProfile 2 = α * 2 := hlin 2 (by norm_num)
  rw [(hasDerivAt_kurthPotentialProfile 1).deriv] at h1
  rw [(hasDerivAt_kurthPotentialProfile 2).deriv] at h2
  norm_num at h1 h2
  linarith

/-- Non-stationary time-periodic Kurth family `kurthFamily (1 / 2)`: it solves the classical
Vlasov-Poisson system on its regular open locus and has `kurthR (1 / 2) t r 0 ≠ r` for some
`t, r`, while `deriv kurthPotentialProfile r = r` holds on `(0, 1]` and fails for all `1 < r`,
so no global linear law `deriv kurthPotentialProfile r = α * r` holds on `(0, ∞)`. -/
theorem not_kurth_rigidity_global_potential_kurth :
    let ε : ℝ := 1 / 2
    IsGravitationalVlasovPoissonOn (kurthFamily ε) (kurthFamilyPotential ε)
      {q : ℝ × Vec3 × Vec3 |
        kurthRegularPhase (kurthShear ε q.1 q.2.1 q.2.2).1 (kurthShear ε q.1 q.2.1 q.2.2).2}
      {q : ℝ × Vec3 | ‖q.2‖ ≠ kurthScale ε q.1} ∧
    (∃ t r : ℝ, 0 < r ∧ kurthR ε t r 0 ≠ r) ∧
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, deriv kurthPotentialProfile r = 1 * r) ∧
    (∀ r : ℝ, 1 < r → deriv kurthPotentialProfile r ≠ 1 * r) ∧
    (¬ ∃ α : ℝ, ∀ r : ℝ, 0 < r → deriv kurthPotentialProfile r = α * r) := by
  dsimp only
  refine ⟨kurthFamily_isGravitationalVlasovPoissonOn (1 / 2), ?_, fun r hr ↦ ?_,
    fun r hr ↦ ?_, not_kurthPotentialProfile_deriv_linear_global⟩
  · have hwit := kurthScale_half_witness
    have hder : deriv (kurthScale (1 / 2)) 0 = 1 / 2 := hwit.2.2.1
    have hne_const : ∃ t : ℝ, kurthScale (1 / 2) t ≠ 1 := by
      by_contra hconst
      push Not at hconst
      have h0 : deriv (kurthScale (1 / 2)) 0 = 0 := by
        rw [show kurthScale (1 / 2) = fun _ ↦ (1 : ℝ) from funext hconst, deriv_const]
      linarith
    rcases hne_const with ⟨t, hne⟩
    refine ⟨t, 1, zero_lt_one, ?_⟩
    rw [kurthR_def]
    intro heq
    have hpos : 0 < kurthScale (1 / 2) t := kurthScale_pos (1 / 2) t
    have : kurthScale (1 / 2) t = 1 := by
      field_simp [hpos.ne'] at heq
      linarith
    exact hne this
  · rw [(hasDerivAt_kurthPotentialProfile r).deriv, ite_eq_left hr.2, one_mul]
  · rw [(hasDerivAt_kurthPotentialProfile r).deriv, ite_eq_right (not_le_of_gt hr)]
    intro heq
    have hmul : r ^ 3 = 1 := by
      have hpos : 0 < r := zero_lt_one.trans hr
      field_simp [hpos.ne'] at heq
      linarith
    nlinarith [sq_nonneg (r - 1)]

end KurthGlobalPotentialCounterexample

/-! ### 3. Analysis of Remark 1.2(b) for Non-Unit Jacobian Constants `det DZ(0) = c ≠ 1` -/

section RemarkBCounterexamples

/-- Momentum-reversed Kurth transformation `(kurthR ε, -kurthP ε)` (`c = -1` counterexample): its
Jacobian determinant is `-1`, it reproduces `kurthFamily ε t x v` away from `x = 0` via the reduced
Jeans ansatz, and it solves the Hamiltonian ODE system for the momentum-reversed Hamiltonian
`H_rev(t, R, P) = -(φ'/φ) R P + (φ'^2 - φ φ'') R^2 / 2`. -/
theorem kurthR_neg_kurthP_solve_ham (ε t r p_r : ℝ) :
    let Pneg : ℝ → ℝ → ℝ → ℝ := fun s x y ↦ -kurthP ε s x y
    let Hrev : ℝ → ℝ × ℝ → ℝ := fun s q ↦
      -(deriv (kurthScale ε) s / kurthScale ε s) * q.1 * q.2 +
        (deriv (kurthScale ε) s ^ 2 - kurthScale ε s * deriv (deriv (kurthScale ε)) s) *
          q.1 ^ 2 / 2
    (∀ s : ℝ, jacobianDet2 (kurthR ε) Pneg s r p_r = -1) ∧
    (∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      ansatzPhaseFunc kurthReducedDist kurthPotentialProfile (kurthR ε) Pneg t x v =
        kurthFamily ε t x v) ∧
    HasDerivAt (fun s ↦ (kurthR ε s r p_r, Pneg s r p_r))
      (partialSnd (Hrev t) (kurthR ε t r p_r, Pneg t r p_r),
        -partialFst (Hrev t) (kurthR ε t r p_r, Pneg t r p_r)) t := by
  dsimp only
  refine ⟨fun s ↦ ?_, fun x hx v ↦ ?_, ?_⟩
  · have hdet := det_fderiv_kurthR_kurthP ε s (r, p_r)
    have hdiffR : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ kurthR ε s q.1 q.2) (r, p_r) := by
      have heq : (fun q : ℝ × ℝ ↦ kurthR ε s q.1 q.2) = fun q : ℝ × ℝ ↦ q.1 * (kurthScale ε s)⁻¹ :=
        funext fun q ↦ by rw [kurthR_def, div_eq_mul_inv]
      rw [heq]
      exact (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, p_r))).mul_const
        (kurthScale ε s)⁻¹
    have hdiffP : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ kurthP ε s q.1 q.2) (r, p_r) := by
      have heq : (fun q : ℝ × ℝ ↦ kurthP ε s q.1 q.2) =
          fun q : ℝ × ℝ ↦ kurthScale ε s * q.2 - deriv (kurthScale ε) s * q.1 :=
        funext fun q ↦ kurthP_def ε s q.1 q.2
      rw [heq]
      exact ((differentiableAt_const _).mul
        (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, p_r)))).sub
        ((differentiableAt_const _).mul
          (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, p_r))))
    rw [det_fderiv_prodMk_eq_jacobianDet2 hdiffR hdiffP] at hdet
    have hP_neg : partialFst (fun q : ℝ × ℝ ↦ -kurthP ε s q.1 q.2) (r, p_r) =
        deriv (kurthScale ε) s := by
      have hfd_neg : HasDerivAt (fun x : ℝ ↦ -kurthP ε s x p_r) (deriv (kurthScale ε) s) r := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -(kurthScale ε s * p_r - deriv (kurthScale ε) s * x))
            (deriv (kurthScale ε) s) r :=
          ((((hasDerivAt_id r).const_mul (deriv (kurthScale ε) s)).const_sub _).neg).congr_deriv
            (by ring)
        simpa only [kurthP_def] using hlin
      rw [partialFst_def, hfd_neg.deriv]
    have hP_orig : partialFst (fun q : ℝ × ℝ ↦ kurthP ε s q.1 q.2) (r, p_r) =
        -deriv (kurthScale ε) s := by
      have hfd : HasDerivAt (fun x : ℝ ↦ kurthP ε s x p_r) (-deriv (kurthScale ε) s) r := by
        simp only [kurthP_def]
        exact (((hasDerivAt_id r).const_mul (deriv (kurthScale ε) s)).const_sub _).congr_deriv
          (by ring)
      rw [partialFst_def, hfd.deriv]
    have hP_snd : partialSnd (fun q : ℝ × ℝ ↦ -kurthP ε s q.1 q.2) (r, p_r) =
        -kurthScale ε s := by
      have hfd_neg : HasDerivAt (fun y : ℝ ↦ -kurthP ε s r y) (-kurthScale ε s) p_r := by
        have hlin : HasDerivAt (fun y : ℝ ↦ -(kurthScale ε s * y - deriv (kurthScale ε) s * r))
            (-kurthScale ε s) p_r :=
          ((((hasDerivAt_id p_r).const_mul (kurthScale ε s)).sub_const _).neg).congr_deriv
            (by ring)
        simpa only [kurthP_def] using hlin
      rw [partialSnd_def, hfd_neg.deriv]
    have hP_snd_orig : partialSnd (fun q : ℝ × ℝ ↦ kurthP ε s q.1 q.2) (r, p_r) =
        kurthScale ε s := by
      have hfd : HasDerivAt (fun y : ℝ ↦ kurthP ε s r y) (kurthScale ε s) p_r := by
        simp only [kurthP_def]
        exact (((hasDerivAt_id p_r).const_mul (kurthScale ε s)).sub_const _).congr_deriv
          (by ring)
      rw [partialSnd_def, hfd.deriv]
    have hR_snd : partialSnd (fun q : ℝ × ℝ ↦ kurthR ε s q.1 q.2) (r, p_r) = 0 := by
      simp [partialSnd_def, kurthR_def]
    rw [jacobianDet2_def] at hdet ⊢
    change partialFst (fun q : ℝ × ℝ ↦ kurthR ε s q.1 q.2) (r, p_r) *
        partialSnd (fun q : ℝ × ℝ ↦ -kurthP ε s q.1 q.2) (r, p_r) -
        partialSnd (fun q : ℝ × ℝ ↦ kurthR ε s q.1 q.2) (r, p_r) *
        partialFst (fun q : ℝ × ℝ ↦ -kurthP ε s q.1 q.2) (r, p_r) = -1
    rw [hP_neg, hP_snd, hR_snd]
    rw [hP_orig, hP_snd_orig, hR_snd] at hdet
    linarith
  · rw [kurthFamily_eq_kurthReducedDist_sphericalVars ε t hx v,
      ansatzPhaseFunc_def, ansatzRadial_def, kurthEffPotential_def, kurthB_apply, neg_sq]
    ring_nf
  · have hsol := kurthR_kurthP_solve_ham ε t r p_r
    have h1 := hsol.1
    have h2 := hsol.2.neg
    have hSnd_orig : deriv (fun p ↦ kurthHam ε t (kurthR ε t r p_r) p) (kurthP ε t r p_r) =
        -(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r := by
      have hfd : HasDerivAt (fun y : ℝ ↦ kurthHam ε t (kurthR ε t r p_r) y)
          (-(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r)
          (kurthP ε t r p_r) := by
        simp only [kurthHam_def]
        exact (((hasDerivAt_id _).const_mul _).sub_const _).congr_deriv (by ring)
      exact hfd.deriv
    have hSnd_rev : partialSnd (fun q : ℝ × ℝ ↦
          -(deriv (kurthScale ε) t / kurthScale ε t) * q.1 * q.2 +
            (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) *
              q.1 ^ 2 / 2) (kurthR ε t r p_r, -kurthP ε t r p_r) =
        -(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r := by
      have hfd : HasDerivAt (fun y : ℝ ↦
          -(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r * y +
            (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) *
              kurthR ε t r p_r ^ 2 / 2)
          (-(deriv (kurthScale ε) t / kurthScale ε t) * kurthR ε t r p_r)
          (-kurthP ε t r p_r) :=
        (((hasDerivAt_id _).const_mul _).add_const _).congr_deriv (by ring)
      rw [partialSnd_def, hfd.deriv]
    have hFst_orig : -deriv (fun r' ↦ kurthHam ε t r' (kurthP ε t r p_r)) (kurthR ε t r p_r) =
        (deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r +
          (deriv (kurthScale ε) t ^ 2 -
            kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r := by
      have hfd : HasDerivAt (fun x : ℝ ↦ kurthHam ε t x (kurthP ε t r p_r))
          (-(deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r -
            (deriv (kurthScale ε) t ^ 2 -
              kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r)
          (kurthR ε t r p_r) := by
        simp only [kurthHam_def]
        have ha : HasDerivAt (fun x : ℝ ↦ -(deriv (kurthScale ε) t / kurthScale ε t) * x *
            kurthP ε t r p_r)
            (-(deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r)
            (kurthR ε t r p_r) :=
          (((hasDerivAt_id _).const_mul _).mul_const _).congr_deriv (by ring)
        have hb : HasDerivAt (fun x : ℝ ↦ (deriv (kurthScale ε) t ^ 2 -
            kurthScale ε t * deriv (deriv (kurthScale ε)) t) * x ^ 2 / 2)
            ((deriv (kurthScale ε) t ^ 2 -
              kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r)
            (kurthR ε t r p_r) :=
          (((hasDerivAt_pow 2 _).const_mul _).div_const 2).congr_deriv (by ring)
        exact ha.sub hb
      rw [hfd.deriv]
      ring
    have hFst_rev : -partialFst (fun q : ℝ × ℝ ↦
          -(deriv (kurthScale ε) t / kurthScale ε t) * q.1 * q.2 +
            (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) *
              q.1 ^ 2 / 2) (kurthR ε t r p_r, -kurthP ε t r p_r) =
        -((deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r +
          (deriv (kurthScale ε) t ^ 2 -
            kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r) := by
      have hfd : HasDerivAt (fun x : ℝ ↦
          -(deriv (kurthScale ε) t / kurthScale ε t) * x * (-kurthP ε t r p_r) +
            (deriv (kurthScale ε) t ^ 2 - kurthScale ε t * deriv (deriv (kurthScale ε)) t) *
              x ^ 2 / 2)
          ((deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r +
            (deriv (kurthScale ε) t ^ 2 -
              kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r)
          (kurthR ε t r p_r) := by
        have h1' : HasDerivAt (fun x : ℝ ↦ -(deriv (kurthScale ε) t / kurthScale ε t) * x *
            (-kurthP ε t r p_r))
            ((deriv (kurthScale ε) t / kurthScale ε t) * kurthP ε t r p_r) (kurthR ε t r p_r) :=
          (((hasDerivAt_id _).const_mul _).mul_const _).congr_deriv (by ring)
        have h2' : HasDerivAt (fun x : ℝ ↦ (deriv (kurthScale ε) t ^ 2 -
            kurthScale ε t * deriv (deriv (kurthScale ε)) t) * x ^ 2 / 2)
            ((deriv (kurthScale ε) t ^ 2 -
              kurthScale ε t * deriv (deriv (kurthScale ε)) t) * kurthR ε t r p_r)
            (kurthR ε t r p_r) :=
          (((hasDerivAt_pow 2 _).const_mul _).div_const 2).congr_deriv (by ring)
        exact h1'.add h2'
      rw [partialFst_def, hfd.deriv]
    rw [hSnd_orig] at h1
    rw [hFst_orig] at h2
    rw [hSnd_rev, hFst_rev]
    exact h1.prodMk (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))

/-- Explicit point refutation for `c = -1`: `-kurthP ε 0 0 1 = -1 ≠ 1 = kurthP ε 0 0 1`. -/
theorem not_neg_kurthP_eq_kurthP (ε : ℝ) :
    -kurthP ε 0 0 1 ≠ kurthP ε 0 0 1 := by
  simp [kurthP_def, kurthScale_zero]
  norm_num

/-- Power-law incompatibility for `|c| ≠ 1` (`c ≠ 0`): when
`deriv R₀ r = (c ^ 2) ^ (1 / 3) * R₀ r / r` on `(0, r_max)`, every positive solution has the
power-law form `a * r ^ p` with `p = (c ^ 2) ^ (1 / 3) ≠ 1`, so `R₀ δ / δ = a * δ ^ (p - 1)`
diverges to `+∞` if `p < 1` and converges to `0` if `p > 1`, admitting no positive origin slope
`σ > 0` (nor any `C^1`-at-`0` map with `R(t, 0, p_r) = 0` and `det DZ(0, 0, p_r) = c ≠ 0`). -/
theorem no_pos_limit_of_radial_power_ode {c : ℝ} (hc0 : c ≠ 0) (hc1 : |c| ≠ 1)
    {r_max : ℝ} (hr_max : 0 < r_max) {R₀ : ℝ → ℝ}
    (hR_pos : ∀ r ∈ Set.Ioo 0 r_max, 0 < R₀ r)
    (hR_diff : ∀ r ∈ Set.Ioo 0 r_max, DifferentiableAt ℝ R₀ r)
    (hode : ∀ r ∈ Set.Ioo 0 r_max, deriv R₀ r = (c ^ 2) ^ (1 / 3 : ℝ) * R₀ r / r) :
    ¬ ∃ σ : ℝ, 0 < σ ∧ Tendsto (fun δ ↦ R₀ δ / δ) (𝓝[>] 0) (𝓝 σ) := by
  rintro ⟨σ, hσ, hlim⟩
  let p : ℝ := (c ^ 2) ^ (1 / 3 : ℝ)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have hp_ne : p ≠ 1 := by
    intro hp1
    have hpow := congrArg (· ^ 3) hp1
    dsimp [p] at hpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc2.le,
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, one_pow] at hpow
    have habs : |c| = 1 := by
      have : |c| ^ 2 = 1 := by simpa [sq_abs] using hpow
      nlinarith [abs_nonneg c]
    exact hc1 habs
  have hconst : ∃ a : ℝ, 0 < a ∧ ∀ r ∈ Set.Ioo 0 r_max, R₀ r = a * r ^ p := by
    have hq_diff : ∀ r ∈ Set.Ioo 0 r_max, DifferentiableAt ℝ (fun x ↦ R₀ x * x ^ (-p)) r := by
      intro r hr
      exact (hR_diff r hr).mul (Real.differentiableAt_rpow_const_of_ne (-p) hr.1.ne')
    have hq_deriv : ∀ r ∈ Set.Ioo 0 r_max, deriv (fun x ↦ R₀ x * x ^ (-p)) r = 0 := by
      intro r hr
      have hd1 := (hR_diff r hr).hasDerivAt
      have hd2 := Real.hasDerivAt_rpow_const (x := r) (p := -p) (Or.inl hr.1.ne')
      have hmul : HasDerivAt (fun x ↦ R₀ x * x ^ (-p))
          (deriv R₀ r * r ^ (-p) + R₀ r * (-p * r ^ (-p - 1))) r := hd1.mul hd2
      rw [hmul.deriv, hode r hr]
      have hpow : r ^ (-p - 1) = r⁻¹ * r ^ (-p) := by
        rw [show (-p - 1 : ℝ) = -1 + (-p) by ring, Real.rpow_add hr.1, Real.rpow_neg_one]
      rw [hpow]
      change (p * R₀ r / r) * r ^ (-p) + R₀ r * (-p * (r⁻¹ * r ^ (-p))) = 0
      field_simp [hr.1.ne']
      ring
    let r₀ : ℝ := r_max / 2
    have hr₀ : r₀ ∈ Set.Ioo 0 r_max := ⟨half_pos hr_max, half_lt_self hr_max⟩
    refine ⟨R₀ r₀ * r₀ ^ (-p), mul_pos (hR_pos r₀ hr₀) (Real.rpow_pos_of_pos hr₀.1 _),
      fun r hr ↦ ?_⟩
    have hEq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hq_diff x hx).differentiableWithinAt) hq_deriv hr hr₀
    have hinv : r ^ (-p) * r ^ p = 1 := by
      rw [← Real.rpow_add hr.1, neg_add_cancel, Real.rpow_zero]
    calc
      R₀ r = (R₀ r * r ^ (-p)) * r ^ p := by rw [mul_assoc, hinv, mul_one]
      _ = (R₀ r₀ * r₀ ^ (-p)) * r ^ p := by rw [hEq]
  obtain ⟨a, ha, hR_form⟩ := hconst
  have hratio_ev : (fun δ ↦ R₀ δ / δ) =ᶠ[𝓝[>] 0] fun δ ↦ a * δ ^ (p - 1) := by
    filter_upwards [Ioo_mem_nhdsGT hr_max] with δ hδ
    rw [hR_form δ hδ, div_eq_mul_inv, ← Real.rpow_neg_one δ, mul_assoc,
      ← Real.rpow_add hδ.1, sub_eq_add_neg]
  have hlim_pow : Tendsto (fun δ : ℝ ↦ a * δ ^ (p - 1)) (𝓝[>] 0) (𝓝 σ) :=
    hlim.congr' hratio_ev
  rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
  · have hbot : Tendsto (fun δ : ℝ ↦ a * δ ^ (p - 1)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (p - 1)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp_lt)
      exact Filter.Tendsto.const_mul_atTop ha h1
    exact not_tendsto_atTop_of_tendsto_nhds hlim_pow hbot
  · have hzero : Tendsto (fun δ : ℝ ↦ a * δ ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hpos : 0 < p - 1 := sub_pos.mpr hp_gt
      have h1 : Tendsto (fun δ : ℝ ↦ δ ^ (p - 1)) (𝓝[>] 0) (𝓝 (0 ^ (p - 1))) :=
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr hpos.le)).continuousWithinAt.tendsto
      rw [Real.zero_rpow hpos.ne'] at h1
      simpa using h1.const_mul a
    have heq0 : σ = 0 := tendsto_nhds_unique hlim_pow hzero
    linarith

end RemarkBCounterexamples

end Papers.arxiv_2107_01541

end
