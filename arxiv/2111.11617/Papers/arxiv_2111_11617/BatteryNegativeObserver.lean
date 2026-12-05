module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.BatterySPMModel
public import Papers.arxiv_2111_11617.BatteryPositiveObserverModel
public import Papers.arxiv_2111_11617.BatteryObserverStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 5.3.3: Coupled Negative-Electrode Observer, Mass Conservation, and Convergence

Formalizes Section 5.3.3 of Koga and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms:
`negObserverGainQ`, `negObserverGainP`, `observerMassFluxCoeff_eq_zero`,
`IsCoupledBatteryObserver`, `hasDerivAt_observerTotalLithium_eq`,
`observer_lithium_mass_conservation`, `isBatteryPosObserver_of_coupled`,
`volAvg_neg_exp_converge_of_equal_init`, and `exists_nontrivial_isCoupledBatteryObserver`.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 5.3.3:
  `\eqref{Ch8:eqn:cs:neg:obs}`–`\eqref{Ch8:eqn:n-der}` and line 1570.

## Source notes

* `root.tex:1570` concludes negative-electrode observer error convergence directly from
  `d\hat{n}_{Li}/dt = 0` and Theorem 3 (`Ch8:thm:main`); this formalization makes explicit the
  initial total-lithium matching condition `n_{Li}(0) = \hat{n}_{Li}(0)` required so that
  `n_{Li}(t) = \hat{n}_{Li}(t)` and proves exponential convergence of the negative-electrode
  volumetric average error `|\bar{c}_{s,-}(t) - \bar{\hat{c}}_{s,-}(t)|` at half the Theorem 3
  energy rate.
-/

public section

noncomputable section

open Filter MeasureTheory PDE.Backstepping Set Topology

namespace Papers.arxiv_2111_11617

/-! ### 1. Negative-Electrode Observer Gains and Mass-Flux Cancellation -/

/-- Boundary observer gain `Q_-` for the negative electrode chosen to cancel the surface and
moving-interface error-injection flux of the positive-electrode observer. -/
def negObserverGainQ (epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos rphat : ℝ) : ℝ :=
  -(interfacialArea epsPos RpPos * LPos / (interfacialArea epsNeg RpNeg * LNeg)) *
    (Qpos + (κ / RpPos ^ 2) * rphat ^ 2)

/-- Definitional unfolding of `negObserverGainQ`. -/
theorem negObserverGainQ_def (epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos rphat : ℝ) :
    negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos rphat =
      -(interfacialArea epsPos RpPos * LPos / (interfacialArea epsNeg RpNeg * LNeg)) *
        (Qpos + (κ / RpPos ^ 2) * rphat ^ 2) := by rfl

/-- In-domain observer gain `P_-` for the negative electrode chosen to cancel the distributed
error-injection volume integral of the positive-electrode observer. -/
def negObserverGainP (epsPos LPos RpPos epsNeg LNeg rphat : ℝ) (Ppos : ℝ → ℝ) : ℝ :=
  -(epsPos * LPos / (epsNeg * LNeg)) * (3 / RpPos ^ 3) *
    ∫ r in rphat..RpPos, Ppos r * r ^ 2

/-- Definitional unfolding of `negObserverGainP`. -/
theorem negObserverGainP_def (epsPos LPos RpPos epsNeg LNeg rphat : ℝ) (Ppos : ℝ → ℝ) :
    negObserverGainP epsPos LPos RpPos epsNeg LNeg rphat Ppos =
      -(epsPos * LPos / (epsNeg * LNeg)) * (3 / RpPos ^ 3) *
        ∫ r in rphat..RpPos, Ppos r * r ^ 2 := by rfl

/-- Net lithium mass-injection coefficient `F` multiplying the surface concentration error
`\tilde{c}_{s,+}(R_{p,+}, t)` in `d\hat{n}_{Li}/dt`. -/
def observerMassFluxCoeff
    (epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos Qneg Pneg rphat : ℝ) (Ppos : ℝ → ℝ) : ℝ :=
  interfacialArea epsPos RpPos * LPos * ((κ / RpPos ^ 2) * rphat ^ 2 + Qpos) +
    interfacialArea epsNeg RpNeg * LNeg * Qneg +
    (3 * epsPos * LPos / RpPos ^ 3) * (∫ r in rphat..RpPos, Ppos r * r ^ 2) +
    epsNeg * LNeg * Pneg

/-- Definitional unfolding of `observerMassFluxCoeff`. -/
theorem observerMassFluxCoeff_def
    (epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos Qneg Pneg rphat : ℝ) (Ppos : ℝ → ℝ) :
    observerMassFluxCoeff epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos Qneg Pneg rphat Ppos =
      interfacialArea epsPos RpPos * LPos * ((κ / RpPos ^ 2) * rphat ^ 2 + Qpos) +
        interfacialArea epsNeg RpNeg * LNeg * Qneg +
        (3 * epsPos * LPos / RpPos ^ 3) * (∫ r in rphat..RpPos, Ppos r * r ^ 2) +
        epsNeg * LNeg * Pneg := by rfl

/-- Choosing `Q_- = negObserverGainQ` and `P_- = negObserverGainP` makes the net lithium
mass-injection coefficient `F` vanish identically. -/
theorem observerMassFluxCoeff_eq_zero
    {epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos rphat : ℝ} {Ppos : ℝ → ℝ}
    (hepsNeg : epsNeg ≠ 0) (hLNeg : LNeg ≠ 0) (hRpNeg : RpNeg ≠ 0) :
    observerMassFluxCoeff epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos
      (negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ Qpos rphat)
      (negObserverGainP epsPos LPos RpPos epsNeg LNeg rphat Ppos)
      rphat Ppos = 0 := by
  rw [observerMassFluxCoeff_def, negObserverGainQ_def, negObserverGainP_def]
  have haNeg : interfacialArea epsNeg RpNeg ≠ 0 := by
    rw [interfacialArea_def]; exact div_ne_zero (mul_ne_zero (by norm_num) hepsNeg) hRpNeg
  field_simp [haNeg, hepsNeg, hLNeg]; ring

/-! ### 2. Coupled Observer System and Lithium Mass Conservation -/

/-- A classical solution of the coupled positive- and negative-electrode PDE-ODE observer with
surface output injection `cssErr(t) = c_{ss,+}(t) - \hat{c}_{s,+}(R_{p,+}, t)`. -/
structure IsCoupledBatteryObserver
    (epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ : ℝ)
    (I cssErr rphat Qpos Qneg Pneg : ℝ → ℝ)
    (Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ) : Prop where
  /-- Positive negative-electrode active volume fraction. -/
  epsNeg_pos : 0 < epsNeg
  /-- Positive negative-electrode thickness. -/
  LNeg_pos : 0 < LNeg
  /-- Positive negative-electrode particle radius. -/
  RpNeg_pos : 0 < RpNeg
  /-- Positive negative-electrode diffusion coefficient. -/
  DNeg_pos : 0 < DNeg
  /-- Positive positive-electrode active volume fraction. -/
  epsPos_pos : 0 < epsPos
  /-- Positive positive-electrode thickness. -/
  LPos_pos : 0 < LPos
  /-- Positive positive-electrode particle radius. -/
  RpPos_pos : 0 < RpPos
  /-- Positive positive-electrode diffusion coefficient. -/
  DPos_pos : 0 < DPos
  /-- Positive Faraday constant. -/
  F_pos : 0 < F
  /-- Estimated moving interface stays inside `[0, RpPos]`. -/
  rphat_bounds : ∀ t ≥ 0, 0 ≤ rphat t ∧ rphat t ≤ RpPos
  /-- Continuity of the estimated moving interface on `[0, ∞)`. -/
  rphat_cont : ContinuousOn rphat (Set.Ici 0)
  /-- Differentiability of the estimated moving interface on `(0, ∞)`. -/
  rphat_diff : ∀ t > 0, DifferentiableAt ℝ rphat t
  /-- Joint continuity of the estimated negative-electrode concentration. -/
  chatNeg_cont :
    ContinuousOn (fun p : ℝ × ℝ ↦ chatNeg p.1 p.2) (Set.Icc 0 RpNeg ×ˢ Set.Ici 0)
  /-- Joint continuity of the negative-electrode observer time derivative. -/
  chatNeg_t_cont :
    ContinuousOn (fun p : ℝ × ℝ ↦ chatNeg_t p.1 p.2) (Set.Icc 0 RpNeg ×ˢ Set.Ioi 0)
  /-- Time differentiability of the negative-electrode observer state. -/
  chatNeg_hasDeriv_t : ∀ r ∈ Set.Icc 0 RpNeg, ∀ t > 0,
    HasDerivAt (fun τ ↦ chatNeg r τ) (chatNeg_t r t) t
  /-- Spatial differentiability of the negative-electrode observer state matching `chatNeg_r`. -/
  chatNeg_hasDeriv_r : ∀ t > 0, ∀ r ∈ Set.Icc 0 RpNeg,
    HasDerivWithinAt (fun ρ ↦ chatNeg ρ t) (chatNeg_r r t) (Set.Icc 0 RpNeg) r
  /-- Continuity of the negative-electrode weighted radial flux. -/
  chatNeg_flux_cont : ∀ t > 0,
    ContinuousOn (fun r ↦ DNeg * r ^ 2 * chatNeg_r r t) (Set.Icc 0 RpNeg)
  /-- Negative-electrode observer PDE with constant-in-`r` output injection `P_-(t) cssErr(t)`. -/
  chatNeg_pde : ∀ t > 0, ∀ r ∈ Set.Ioo 0 RpNeg,
    HasDerivAt (fun ρ ↦ DNeg * ρ ^ 2 * chatNeg_r ρ t)
      ((chatNeg_t r t - Pneg t * cssErr t) * r ^ 2) r
  /-- Negative-electrode observer symmetry boundary condition at `r = 0`. -/
  chatNeg_bc_zero : ∀ t > 0, chatNeg_r 0 t = 0
  /-- Negative-electrode observer surface boundary condition at `r = RpNeg`. -/
  chatNeg_bc_surf : ∀ t > 0,
    DNeg * chatNeg_r RpNeg t = -molarFluxNeg epsNeg RpNeg LNeg F (I t) + Qneg t * cssErr t
  /-- Joint continuity of the positive-electrode observer concentration on the moving shell. -/
  chatPos_cont : ContinuousOn (fun p : ℝ × ℝ ↦ chatPos p.1 p.2)
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Joint continuity of the positive-electrode observer time derivative on the moving shell. -/
  chatPos_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ chatPos_t p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Time differentiability of the positive-electrode observer concentration. -/
  chatPos_hasDeriv_t : ∀ r t, 0 < t → rphat t < r → r ≤ RpPos →
    HasDerivAt (fun τ ↦ chatPos r τ) (chatPos_t r t) t
  /-- Spatial differentiability of the positive-electrode observer concentration matching
  `chatPos_r`. -/
  chatPos_hasDeriv_r : ∀ t > 0, ∀ r ∈ Set.Icc (rphat t) RpPos,
    HasDerivWithinAt (fun ρ ↦ chatPos ρ t) (chatPos_r r t) (Set.Icc (rphat t) RpPos) r
  /-- Second spatial differentiability of `chatPos_r` on `[rphat(t), RpPos]`. -/
  chatPos_diff_rr : ∀ t > 0, ∀ r ∈ Set.Icc (rphat t) RpPos,
    DifferentiableWithinAt ℝ (fun ρ ↦ chatPos_r ρ t) (Set.Icc (rphat t) RpPos) r
  /-- Joint continuity of the positive-electrode observer spatial derivative on the shell. -/
  chatPos_r_cont : ContinuousOn (fun p : ℝ × ℝ ↦ chatPos_r p.1 p.2)
    {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Joint continuity of the positive-electrode observer second spatial derivative on the
  shell. -/
  chatPos_rr_cont : ContinuousOn
    (fun p : ℝ × ℝ ↦ derivWithin (fun ρ ↦ chatPos_r ρ p.2) (Set.Icc (rphat p.2) RpPos) p.1)
    {p : ℝ × ℝ | 0 < p.2 ∧ rphat p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  /-- Continuity of the positive-electrode observer weighted radial flux. -/
  chatPos_flux_cont : ∀ t > 0,
    ContinuousOn (fun r ↦ DPos * r ^ 2 * chatPos_r r t) (Set.Icc (rphat t) RpPos)
  /-- Integrability of the positive-electrode observer gain `r ↦ Ppos(r, t) r^2` on the shell. -/
  Ppos_int : ∀ t > 0, IntervalIntegrable (fun r ↦ Ppos r t * r ^ 2) volume (rphat t) RpPos
  /-- Positive-electrode observer PDE with distributed output injection `Ppos(r, t) cssErr(t)`. -/
  chatPos_pde : ∀ t > 0, ∀ r ∈ Set.Ioo (rphat t) RpPos,
    HasDerivAt (fun ρ ↦ DPos * ρ ^ 2 * chatPos_r ρ t)
      ((chatPos_t r t - Ppos r t * cssErr t) * r ^ 2) r
  /-- Positive-electrode observer phase-equilibrium boundary condition at `r = rphat(t)`. -/
  chatPos_bc_int : ∀ t ≥ 0, chatPos (rphat t) t = cβ
  /-- Positive-electrode observer surface boundary condition at `r = RpPos`. -/
  chatPos_bc_surf : ∀ t > 0,
    DPos * chatPos_r RpPos t = -molarFluxPos epsPos RpPos LPos F (I t) + Qpos t * cssErr t
  /-- Moving-interface estimator ODE with output injection `-κ cssErr(t)`. -/
  rphat_ode : ∀ t > 0,
    (cβ - cα) * deriv rphat t = -κ * cssErr t - DPos * chatPos_r (rphat t) t

/-- Exact time derivative of estimated total solid-phase lithium `\hat{n}_{Li}(t)` along the
coupled positive/negative electrode observer. -/
theorem hasDerivAt_observerTotalLithium_eq
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ : ℝ}
    {I cssErr rphat Qpos Qneg Pneg : ℝ → ℝ}
    {Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ}
    (hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I cssErr rphat Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos)
      (-(interfacialArea epsPos RpPos * LPos * molarFluxPos epsPos RpPos LPos F (I t)) -
        interfacialArea epsNeg RpNeg * LNeg * molarFluxNeg epsNeg RpNeg LNeg F (I t) +
        observerMassFluxCoeff epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos t) (Qneg t) (Pneg t)
          (rphat t) (fun r ↦ Ppos r t) * cssErr t) t := by
  have hPneg_int : IntervalIntegrable (fun r : ℝ ↦ Pneg t * cssErr t * r ^ 2) volume 0 RpNeg :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 RpNeg
  have hNeg := (hasDerivAt_volAvgSinglePhase_forced (P := fun _ τ ↦ Pneg τ * cssErr τ)
    hobs.RpNeg_pos ht hobs.chatNeg_cont hobs.chatNeg_t_cont hobs.chatNeg_hasDeriv_t
    (hobs.chatNeg_flux_cont t ht) hPneg_int (hobs.chatNeg_pde t ht)).const_mul (epsNeg * LNeg)
  have hPpos_int : IntervalIntegrable (fun r : ℝ ↦ Ppos r t * cssErr t * r ^ 2)
      volume (rphat t) RpPos := by
    simpa only [mul_assoc, mul_left_comm] using (hobs.Ppos_int t ht).const_mul (cssErr t)
  have hPos := (hasDerivAt_volAvgTwoPhase_forced (cα := cα) (P := fun r τ ↦ Ppos r τ * cssErr τ)
    ht (fun τ hτ ↦ (hobs.rphat_bounds τ hτ).2) hobs.rphat_cont (hobs.rphat_diff t ht)
    hobs.chatPos_cont hobs.chatPos_t_cont hobs.chatPos_hasDeriv_t (hobs.chatPos_flux_cont t ht)
    hPpos_int (hobs.chatPos_pde t ht) (hobs.chatPos_bc_int t ht.le)).const_mul (epsPos * LPos)
  have hPneg_eval : (∫ r in (0 : ℝ)..RpNeg, Pneg t * cssErr t * r ^ 2) =
      Pneg t * cssErr t * (RpNeg ^ 3 / 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Pneg t * cssErr t *
        (x ^ 3 / 3)) (fun r _ ↦ by
      convert ((hasDerivAt_pow 3 r).div_const 3).const_mul (Pneg t * cssErr t) using 1; ring)
      hPneg_int]
    ring
  have hPpos_eval : (∫ r in rphat t..RpPos, Ppos r t * cssErr t * r ^ 2) =
      cssErr t * ∫ r in rphat t..RpPos, Ppos r t * r ^ 2 := by
    rw [show (fun r : ℝ ↦ Ppos r t * cssErr t * r ^ 2) = fun r ↦ cssErr t * (Ppos r t * r ^ 2) by
      ext r; ring, intervalIntegral.integral_const_mul]
  rw [hPneg_eval] at hNeg; rw [hPpos_eval] at hPos
  have hode : deriv rphat t * (cβ - cα) + DPos * chatPos_r (rphat t) t = -κ * cssErr t := by
    linarith [hobs.rphat_ode t ht]
  have hN : DNeg * RpNeg ^ 2 * chatNeg_r RpNeg t =
      RpNeg ^ 2 * (-molarFluxNeg epsNeg RpNeg LNeg F (I t) + Qneg t * cssErr t) := by
    linear_combination RpNeg ^ 2 * hobs.chatNeg_bc_surf t ht
  have hP : DPos * RpPos ^ 2 * chatPos_r RpPos t =
      RpPos ^ 2 * (-molarFluxPos epsPos RpPos LPos F (I t) + Qpos t * cssErr t) := by
    linear_combination RpPos ^ 2 * hobs.chatPos_bc_surf t ht
  convert hNeg.add hPos using 1
  · ext τ; simp [totalLithium_def]
  · rw [observerMassFluxCoeff_def, interfacialArea_def, interfacialArea_def, hode, hN, hP]
    field_simp [hobs.RpNeg_pos.ne', hobs.RpPos_pos.ne']; ring

/-- Conservation of estimated total solid-phase lithium in the coupled positive/negative electrode
observer when `(Q_-, P_-)` are chosen via `negObserverGainQ` and `negObserverGainP`:
`d\hat{n}_{Li}/dt = 0` for `t > 0` and `\hat{n}_{Li}(t) = \hat{n}_{Li}(0)` for `t ≥ 0`. -/
theorem observer_lithium_mass_conservation
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ : ℝ}
    {I cssErr rphat Qpos Qneg Pneg : ℝ → ℝ}
    {Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ}
    (hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I cssErr rphat Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t)
    (hQneg : ∀ t > 0,
      Qneg t = negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos t) (rphat t))
    (hPneg : ∀ t > 0,
      Pneg t = negObserverGainP epsPos LPos RpPos epsNeg LNeg (rphat t) (fun r ↦ Ppos r t)) :
    (∀ t > 0,
      HasDerivAt (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos) 0 t) ∧
    ∀ t ≥ 0,
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos t =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos 0 := by
  have hderiv : ∀ t > 0, HasDerivAt
      (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos) 0 t := by
    intro t ht
    have hNeg_ne : interfacialArea epsNeg RpNeg * LNeg ≠ 0 := by
      rw [interfacialArea_def]; have := hobs.epsNeg_pos; have := hobs.RpNeg_pos
      have := hobs.LNeg_pos; positivity
    have hPos_ne : interfacialArea epsPos RpPos * LPos ≠ 0 := by
      rw [interfacialArea_def]; have := hobs.epsPos_pos; have := hobs.RpPos_pos
      have := hobs.LPos_pos; positivity
    have hbal := molarFlux_balance (I := I t) hNeg_ne hPos_ne hobs.F_pos.ne'
    have hFzero : observerMassFluxCoeff epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos t) (Qneg t)
        (Pneg t) (rphat t) (fun r ↦ Ppos r t) = 0 := by
      rw [hQneg t ht, hPneg t ht]
      exact observerMassFluxCoeff_eq_zero hobs.epsNeg_pos.ne' hobs.LNeg_pos.ne' hobs.RpNeg_pos.ne'
    convert hasDerivAt_observerTotalLithium_eq hobs ht using 1
    rw [hFzero, zero_mul, add_zero]; linarith [hbal]
  refine ⟨hderiv, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · have hcont : ContinuousOn (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat
        chatNeg chatPos) (Set.Icc 0 t) := by
      convert ((continuousOn_const (c := epsNeg * LNeg)).mul
          (continuousOn_volAvgSinglePhase ht hobs.RpNeg_pos.le hobs.chatNeg_cont)).add
        ((continuousOn_const (c := epsPos * LPos)).mul
          (continuousOn_volAvgTwoPhase (cα := cα) ht hobs.RpPos_pos.le hobs.rphat_bounds
            hobs.rphat_cont hobs.chatPos_cont)) using 1
      ext τ; simp [totalLithium_def]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope _ ht_pos hcont fun τ hτ ↦
      (hderiv τ hτ.1).differentiableAt.differentiableWithinAt
    rw [(hderiv c hc.1).deriv, sub_zero] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne']

/-! ### 3. Positive-Electrode Observer Compatibility and Negative-Electrode Convergence -/

private lemma hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

/-- Compatibility bridge from `IsCoupledBatteryObserver` to `IsBatteryPosObserver` when the
estimated interface satisfies `r̂_p(t) < R_{p,+}` with continuous velocity and `Ppos(r, t)` matches
`Ppos_fn (r̂_p(t)) r` (continuous at `R_{p,+}`). -/
theorem isBatteryPosObserver_of_coupled
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ : ℝ}
    {I cssErr rphat Qpos Qneg Pneg css Qpos_fn : ℝ → ℝ}
    {Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t Ppos_fn : ℝ → ℝ → ℝ}
    (hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I cssErr rphat Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t)
    (hrphat_lt : ∀ t ≥ 0, rphat t < RpPos)
    (hrphat_deriv_cont : ContinuousOn (deriv rphat) (Set.Ioi 0))
    (hcssErr : ∀ t > 0, cssErr t = css t - chatPos RpPos t)
    (hQpos : ∀ t > 0, Qpos t = Qpos_fn (rphat t))
    (hPpos : ∀ t > 0, ∀ r ∈ Set.Ioo (rphat t) RpPos, Ppos r t = Ppos_fn (rphat t) r)
    (hPpos_cont : ∀ t > 0,
      ContinuousWithinAt (fun ρ ↦ Ppos_fn (rphat t) ρ) (Set.Icc (rphat t) RpPos) RpPos) :
    IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ I css rphat Ppos_fn Qpos_fn chatPos := by
  have hrp_bds : ∀ t ≥ 0, 0 ≤ rphat t ∧ rphat t < RpPos :=
    fun t ht ↦ ⟨(hobs.rphat_bounds t ht).1, hrphat_lt t ht⟩
  have hdr_eq : ∀ t > 0, ∀ r ∈ Set.Icc (rphat t) RpPos,
      derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (rphat t) RpPos) r = chatPos_r r t :=
    fun t ht r hr ↦
      (hobs.chatPos_hasDeriv_r t ht r hr).derivWithin (uniqueDiffOn_Icc (hrp_bds t ht.le).2 r hr)
  refine
    { rphat_bounds := hrp_bds, rphat_cont := hobs.rphat_cont, rphat_diff := hobs.rphat_diff
      rphat_deriv_cont := hrphat_deriv_cont
      chatPos_cont := by rw [batterySphericalDomain_def]; exact hobs.chatPos_cont
      chatPos_diff_r := fun t ht r hr ↦ (hobs.chatPos_hasDeriv_r t ht r hr).differentiableWithinAt
      chatPos_diff_rr := fun t ht r hr ↦
        (hobs.chatPos_diff_rr t ht r hr).congr (fun ρ hρ ↦ hdr_eq t ht ρ hρ) (hdr_eq t ht r hr)
      chatPos_deriv_r_cont := hobs.chatPos_r_cont.congr fun p hp ↦ hdr_eq p.2 hp.1 p.1 hp.2
      chatPos_deriv_rr_cont := hobs.chatPos_rr_cont.congr fun p hp ↦
        derivWithin_congr (fun ρ hρ ↦ hdr_eq p.2 hp.1 ρ hρ) (hdr_eq p.2 hp.1 p.1 hp.2)
      chatPos_pde := ?_, chatPos_bc_int := hobs.chatPos_bc_int
      chatPos_bc_surf := fun t ht ↦ by
        rw [hdr_eq t ht RpPos ⟨(hrp_bds t ht.le).2.le, le_rfl⟩, ← hQpos t ht, ← hcssErr t ht]
        exact hobs.chatPos_bc_surf t ht
      rphat_ode := fun t ht ↦ by
        rw [hdr_eq t ht (rphat t) ⟨le_rfl, (hrp_bds t ht.le).2.le⟩, ← hcssErr t ht]
        exact hobs.rphat_ode t ht }
  intro t ht r hr
  set I_r := Set.Icc (rphat t) RpPos; have hrp_lt : rphat t < RpPos := (hrp_bds t ht.le).2
  have hflux_prod : ∀ ρ ∈ I_r,
      derivWithin (fun ξ ↦ ξ ^ 2 * derivWithin (fun η ↦ chatPos η t) I_r ξ) I_r ρ =
        2 * ρ * chatPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ chatPos_r ξ t) I_r ρ :=
    fun ρ hρ ↦ by
      have h1 := ((hasDerivAt_sq_id ρ).hasDerivWithinAt.fun_mul
        (hobs.chatPos_diff_rr t ht ρ hρ).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc hrp_lt ρ hρ)
      rw [← h1]
      exact derivWithin_congr (fun ξ hξ ↦ by rw [hdr_eq t ht ξ hξ]) (by rw [hdr_eq t ht ρ hρ])
  have hpde_oo : ∀ ρ ∈ Set.Ioo (rphat t) RpPos,
      chatPos_t ρ t = (DPos / ρ ^ 2) *
        (2 * ρ * chatPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ chatPos_r ξ t) I_r ρ) +
        Ppos_fn (rphat t) ρ * (css t - chatPos RpPos t) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (hrp_bds t ht.le).1 hρ.1
    have hρ_Icc : ρ ∈ I_r := ⟨hρ.1.le, hρ.2.le⟩
    have hdw := (hobs.chatPos_pde t ht ρ hρ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hrp_lt ρ hρ_Icc)
    have hmul : derivWithin (fun ξ ↦ DPos * (ξ ^ 2 * chatPos_r ξ t)) I_r ρ =
        DPos * derivWithin (fun ξ ↦ ξ ^ 2 * chatPos_r ξ t) I_r ρ :=
      derivWithin_const_mul DPos ((hasDerivAt_sq_id ρ).differentiableAt.differentiableWithinAt.mul
        (hobs.chatPos_diff_rr t ht ρ hρ_Icc))
    have hflux_eq : derivWithin (fun ξ ↦ ξ ^ 2 * chatPos_r ξ t) I_r ρ =
        2 * ρ * chatPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ chatPos_r ξ t) I_r ρ := by
      rw [← hflux_prod ρ hρ_Icc]
      exact derivWithin_congr (fun ξ hξ ↦ by rw [hdr_eq t ht ξ hξ]) (by rw [hdr_eq t ht ρ hρ_Icc])
    have hD_mul : DPos * (2 * ρ * chatPos_r ρ t +
        ρ ^ 2 * derivWithin (fun ξ ↦ chatPos_r ξ t) I_r ρ) =
        (chatPos_t ρ t - Ppos ρ t * cssErr t) * ρ ^ 2 := by
      rw [← hflux_eq, ← hmul]; convert hdw using 2; ext ξ; ring
    rw [div_mul_eq_mul_div, hD_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 hρ_pos.ne'),
      hPpos t ht ρ hρ, hcssErr t ht]; ring
  refine (hobs.chatPos_hasDeriv_t r t ht hr.1 hr.2).congr_deriv ?_
  rcases eq_or_lt_of_le hr.2 with hr_eq | hr_lt
  · have hr_Icc : r ∈ I_r := ⟨hr.1.le, hr.2⟩
    have h_rhs_cont : ContinuousWithinAt (fun ρ ↦ (DPos / ρ ^ 2) *
        (2 * ρ * chatPos_r ρ t + ρ ^ 2 * derivWithin (fun ξ ↦ chatPos_r ξ t) I_r ρ) +
        Ppos_fn (rphat t) ρ * (css t - chatPos RpPos t)) I_r r := by
      have hcr_t := hobs.chatPos_r_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩
      have hcrr_t := hobs.chatPos_rr_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩
      have hr_pos : r ≠ 0 := by rw [hr_eq]; exact hobs.RpPos_pos.ne'
      have hP_c : ContinuousWithinAt (fun ρ ↦ Ppos_fn (rphat t) ρ) I_r r := by
        rw [hr_eq]; exact hPpos_cont t ht
      exact ((continuousWithinAt_const.div (continuousWithinAt_id.pow 2)
        (pow_ne_zero 2 hr_pos)).mul
        (((continuousWithinAt_const.mul continuousWithinAt_id).mul (hcr_t _ hr_Icc)).add
          ((continuousWithinAt_id.pow 2).mul (hcrr_t _ hr_Icc)))).add
        (hP_c.mul continuousWithinAt_const)
    have hct_t : ContinuousWithinAt (fun ρ ↦ chatPos_t ρ t) I_r r :=
      (hobs.chatPos_t_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun ρ (hρ : ρ ∈ I_r) ↦ ⟨ht, hρ.1, hρ.2⟩) r hr_Icc
    have hne : (𝓝[Set.Ioo (rphat t) r] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hr_eq ▸ hrp_lt).ne]; exact Set.right_mem_Icc.mpr hr.1.le)
    have hsub_oo : Set.Ioo (rphat t) r ⊆ I_r :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
    rw [hflux_prod r hr_Icc]
    exact tendsto_nhds_unique
      ((hct_t.mono_left (nhdsWithin_mono r hsub_oo)).congr'
        (eventually_nhdsWithin_of_forall fun ρ (hρ : ρ ∈ Set.Ioo (rphat t) r) ↦
          hpde_oo ρ ⟨hρ.1, hρ.2.trans_eq hr_eq⟩))
      (h_rhs_cont.mono_left (nhdsWithin_mono r hsub_oo))
  · rw [hflux_prod r ⟨hr.1.le, hr.2⟩]; exact hpde_oo r ⟨hr.1, hr_lt⟩

private lemma continuousAt_batteryGainP {D Rp lam rphat r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (fun ρ ↦ batteryGainP D Rp lam rphat ρ) r := by
  have h1 : ContinuousAt (fun ρ ↦ D * (lam / D) ^ 2 * (Rp / ρ) * (ρ - rphat) * (Rp - rphat)) r :=
    (((continuousAt_const.mul (continuousAt_const.div continuousAt_id hr)).mul
      (continuousAt_id.sub continuousAt_const)).mul continuousAt_const)
  have h2 : ContinuousAt (fun ρ ↦ normalizedBesselI 2
      ((lam / D) * ((Rp - rphat) ^ 2 - (ρ - rphat) ^ 2))) r :=
    (continuous_normalizedBesselI 2).continuousAt.comp (continuous_const.mul
      (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).continuousAt
  simpa only [batteryGainP_def] using h1.fun_mul h2

/-- Coupled negative-electrode volumetric-average exponential convergence (`root.tex:1570`):
when the plant and coupled observer match in initial total lithium `n_{Li}(0) = \hat{n}_{Li}(0)`,
known moving interface `r̂_p ≡ r_p`, and `dr_p/dt ≤ 0`, the negative-electrode volumetric average
error `|\bar{c}_{s,-}(t) - \bar{\hat{c}}_{s,-}(t)|` decays exponentially at rate
`(D_{s,+}/(4 R_{p,+}^2) + λ)/2` and tends to `0` as `t → ∞`. -/
theorem volAvg_neg_exp_converge_of_equal_init
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ lam κ : ℝ}
    (hlam : 0 < lam)
    {I rp rphat Qneg Pneg css : ℝ → ℝ}
    {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    {chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I (fun t ↦ css t - chatPos RpPos t) rphat
      (fun t ↦ batteryGainQ DPos RpPos lam (rphat t)) Qneg Pneg
      (fun r t ↦ batteryGainP DPos RpPos lam (rphat t) r)
      chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t)
    (hQneg : ∀ t > 0,
      Qneg t = negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ
        (batteryGainQ DPos RpPos lam (rphat t)) (rphat t))
    (hPneg : ∀ t > 0,
      Pneg t = negObserverGainP epsPos LPos RpPos epsNeg LNeg (rphat t)
        (fun r ↦ batteryGainP DPos RpPos lam (rphat t) r))
    (hrphat : ∀ t ≥ 0, rphat t = rp t)
    (hplant : IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos)
    (hcss : ∀ t > 0, css t = cPos RpPos t)
    (hrp_noninc : ∀ t > 0, deriv rp t ≤ 0)
    (hinit : totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 =
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos 0) :
    (∃ M > 0, ∀ t ≥ 0,
      |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤
        ((epsPos * LPos) / (epsNeg * LNeg)) * (3 / RpPos ^ 3) *
          Real.sqrt (M * (RpPos ^ 3 / 3) *
            ∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2) *
          Real.exp (-((DPos / (4 * RpPos ^ 2) + lam) / 2) * t)) ∧
    (∃ C > 0, ∀ t ≥ 0,
      |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤
        C * Real.exp (-((DPos / (4 * RpPos ^ 2) + lam) / 2) * t)) ∧
    Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
      atTop (𝓝 0) := by
  have hcons_plant := (lemma2_lithium_mass_conservation hsol).2
  have hcons_obs := (observer_lithium_mass_conservation hobs hQneg hPneg).2
  have hpos_obs : IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ I css rphat
      (batteryGainP DPos RpPos lam) (batteryGainQ DPos RpPos lam) chatPos :=
    isBatteryPosObserver_of_coupled hobs
      (fun t ht ↦ hrphat t ht ▸ (hplant.rp_bounds t ht).2)
      (hplant.rp_deriv_cont.congr fun t (ht : 0 < t) ↦
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ (hτ : 0 < τ) ↦ hrphat τ hτ.le).deriv_eq)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ (continuousAt_batteryGainP hsol.RpPos_pos.ne').continuousWithinAt)
  obtain ⟨M, hM_pos, hstab_err⟩ :=
    theorem3_battery_observer_exp_stable hsol.DPos_pos hsol.RpPos_pos hlam
  have hstab := hstab_err rp (fun r t ↦ cPos r t - chatPos r t) hrp_noninc
    (isBatterySphericalError_sub hplant hpos_obs hrphat hcss)
  set b : ℝ := DPos / (4 * RpPos ^ 2) + lam
  set E0 : ℝ := ∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2
  set pref : ℝ := ((epsPos * LPos) / (epsNeg * LNeg)) * (3 / RpPos ^ 3)
  have hb_pos : 0 < b := by have := hsol.DPos_pos; have := hsol.RpPos_pos; positivity
  have hpref_pos : 0 < pref := by
    have := hsol.epsPos_pos; have := hsol.LPos_pos; have := hsol.epsNeg_pos
    have := hsol.LNeg_pos; have := hsol.RpPos_pos; positivity
  have hE0_nn : 0 ≤ E0 := intervalIntegral.integral_nonneg (hsol.rp_bounds 0 le_rfl).2
    (fun _ _ ↦ by positivity)
  have hexplicit : ∀ t ≥ 0,
      |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤
        pref * Real.sqrt (M * (RpPos ^ 3 / 3) * E0) * Real.exp (-(b / 2) * t) := by
    intro t ht
    have hli_eq : totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rphat chatNeg chatPos t := by
      rw [hcons_plant t ht, hcons_obs t ht, hinit]
    have hcPos_slice : ContinuousOn (fun r ↦ cPos r t) (Set.Icc (rp t) RpPos) :=
      hsol.cPos_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨ht, hr.1, hr.2⟩
    have hchatPos_slice : ContinuousOn (fun r ↦ chatPos r t) (Set.Icc (rp t) RpPos) :=
      hobs.chatPos_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hr ↦ ⟨ht, hrphat t ht ▸ hr.1, hr.2⟩
    have hi1 : IntervalIntegrable (fun r ↦ cPos r t * r ^ 2) volume (rp t) RpPos :=
      (hcPos_slice.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc (hsol.rp_bounds t ht).2
    have hi2 : IntervalIntegrable (fun r ↦ chatPos r t * r ^ 2) volume (rp t) RpPos :=
      (hchatPos_slice.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc
        (hsol.rp_bounds t ht).2
    have hneg_eq : volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t =
        -(pref * ∫ r in rp t..RpPos, (cPos r t - chatPos r t) * r ^ 2) := by
      simp only [totalLithium_def] at hli_eq
      have hEN : epsNeg * LNeg ≠ 0 := mul_ne_zero hsol.epsNeg_pos.ne' hsol.LNeg_pos.ne'
      have hvol_diff : volAvgTwoPhase RpPos cα rp cPos t -
          volAvgTwoPhase RpPos cα rphat chatPos t =
          (3 / RpPos ^ 3) * ∫ r in rp t..RpPos, (cPos r t - chatPos r t) * r ^ 2 := by
        rw [volAvgTwoPhase_def, volAvgTwoPhase_def, hrphat t ht, ← mul_sub,
          show (cα * rp t ^ 3 / 3 + ∫ r in rp t..RpPos, cPos r t * r ^ 2) -
            (cα * rp t ^ 3 / 3 + ∫ r in rp t..RpPos, chatPos r t * r ^ 2) =
            (∫ r in rp t..RpPos, cPos r t * r ^ 2) - ∫ r in rp t..RpPos, chatPos r t * r ^ 2 by
              ring,
          ← intervalIntegral.integral_sub hi1 hi2]
        congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by ring
      have hbal : epsNeg * LNeg *
          (volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t) =
          -(epsPos * LPos * (volAvgTwoPhase RpPos cα rp cPos t -
            volAvgTwoPhase RpPos cα rphat chatPos t)) := by linarith
      rw [hvol_diff] at hbal; rw [← mul_right_inj' hEN, hbal]; dsimp only [pref]
      field_simp [hsol.epsNeg_pos.ne', hsol.LNeg_pos.ne', hsol.RpPos_pos.ne']
    have hcs := sq_integral_mul_le_mul_integral_sq (hsol.rp_bounds t ht).2
      (f := fun r ↦ r * (cPos r t - chatPos r t)) (g := fun r ↦ r)
      (continuousOn_id.mul (hcPos_slice.sub hchatPos_slice)) continuousOn_id
    have hr2_le : ∫ r in rp t..RpPos, r ^ 2 ≤ RpPos ^ 3 / 3 := by
      have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 3 / 3)
        (fun r _ ↦ by convert (hasDerivAt_pow 3 r).div_const 3 using 1; ring)
        ((continuous_pow 2).intervalIntegrable (rp t) RpPos)
      have : 0 ≤ rp t ^ 3 / 3 := div_nonneg (pow_nonneg (hsol.rp_bounds t ht).1 3) (by norm_num)
      linarith
    have hr2_nn : 0 ≤ ∫ r in rp t..RpPos, r ^ 2 :=
      intervalIntegral.integral_nonneg (hsol.rp_bounds t ht).2 (fun _ _ ↦ sq_nonneg _)
    rw [show (∫ r in rp t..RpPos, (r * (cPos r t - chatPos r t)) * r) =
          ∫ r in rp t..RpPos, (cPos r t - chatPos r t) * r ^ 2 from
        intervalIntegral.integral_congr fun r _ ↦ by ring,
      show (∫ r in rp t..RpPos, (r * (cPos r t - chatPos r t)) ^ 2) =
          ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 from
        intervalIntegral.integral_congr fun r _ ↦ by ring] at hcs
    have hsq_bound : (∫ r in rp t..RpPos, (cPos r t - chatPos r t) * r ^ 2) ^ 2 ≤
        (M * (RpPos ^ 3 / 3) * E0) * Real.exp (-b * t) := by
      have h1 := mul_le_mul (hstab t ht) hr2_le hr2_nn
        (mul_nonneg (mul_nonneg hM_pos.le hE0_nn) (Real.exp_pos _).le)
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    have hcoeff_nn : 0 ≤ M * (RpPos ^ 3 / 3) * E0 := mul_nonneg (mul_nonneg hM_pos.le
      (div_nonneg (pow_nonneg hsol.RpPos_pos.le 3) (by norm_num))) hE0_nn
    have hexp_sqrt : Real.sqrt (Real.exp (-b * t)) = Real.exp (-(b / 2) * t) := by
      rw [show Real.exp (-b * t) = Real.exp (-(b / 2) * t) * Real.exp (-(b / 2) * t) by
        rw [← Real.exp_add]; congr 1; ring, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hcoeff_nn, hexp_sqrt] at hsqrt
    rw [hneg_eq, abs_neg, abs_mul, abs_of_pos hpref_pos]
    calc pref * |∫ r in rp t..RpPos, (cPos r t - chatPos r t) * r ^ 2|
        ≤ pref * (Real.sqrt (M * (RpPos ^ 3 / 3) * E0) * Real.exp (-(b / 2) * t)) :=
          mul_le_mul_of_nonneg_left hsqrt hpref_pos.le
      _ = pref * Real.sqrt (M * (RpPos ^ 3 / 3) * E0) * Real.exp (-(b / 2) * t) := by ring
  set C : ℝ := pref * Real.sqrt (M * (RpPos ^ 3 / 3) * E0) + 1
  have hC_bound : ∀ t ≥ 0,
      |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤
        C * Real.exp (-(b / 2) * t) := fun t ht ↦
    (hexplicit t ht).trans (by dsimp only [C]; nlinarith [(Real.exp_pos (-(b / 2) * t)).le])
  refine ⟨⟨M, hM_pos, hexplicit⟩, ⟨C, by positivity, hC_bound⟩, ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hC_exp : Tendsto (fun t ↦ C * Real.exp (-(b / 2) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(b / 2) < 0))).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_exp
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ hC_bound t ht⟩)

/-! ### 4. Joint Non-Vacuity Witness (Table 3 LFP Parameters) -/

private lemma integral_mul_deriv_eq_sub {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hg' : ContinuousOn g' (Set.Icc a b))
    (hdf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hdg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hi1 : IntervalIntegrable (fun x ↦ f' x * g x) volume a b :=
    (hf'.mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hi2 : IntervalIntegrable (fun x ↦ f x * g' x) volume a b :=
    (hf.mul hg').intervalIntegrable_of_Icc (μ := volume) hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mul hg)
    (fun x hx ↦ (hdf x hx).fun_mul (hdg x hx)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc; simp only [Pi.mul_apply] at hftc; linarith

private lemma hasDerivAt_shifted_volterra_smooth {s₀ x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {K Ku : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKu : Continuous (fun p : ℝ × ℝ ↦ Ku p.1 p.2))
    (hdK : ∀ u v, HasDerivAt (fun ξ ↦ K ξ v) (Ku u v) u) (hf : Continuous f) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, K (s₀ - x) (s₀ - y) * f y)
      (K (s₀ - x₀) (s₀ - x₀) * f x₀ - ∫ y in (0 : ℝ)..x₀, Ku (s₀ - x₀) (s₀ - y) * f y) x₀ := by
  let G : ℝ → ℝ → ℝ := fun x y ↦ K (s₀ - x) (s₀ - y) * f y
  let Gx : ℝ → ℝ → ℝ := fun x y ↦ -Ku (s₀ - x) (s₀ - y) * f y
  have hsh : Continuous (fun p : ℝ × ℝ ↦ (s₀ - p.1, s₀ - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := (hK.comp hsh).mul (hf.comp continuous_snd)
  have hGx : Continuous (fun p : ℝ × ℝ ↦ Gx p.1 p.2) :=
    (hKu.comp hsh).neg.mul (hf.comp continuous_snd)
  have hd : ∀ x y, HasDerivAt (fun ξ ↦ G ξ y) (Gx x y) x := fun x y ↦
    (((hdK (s₀ - x) (s₀ - y)).comp x ((hasDerivAt_id' x).const_sub s₀)).mul_const
      (f y)).congr_deriv (by simp only [Gx]; ring)
  have hsub :=
    (hasDerivAt_integral_upper_self (a := -1) (x₀ := x₀) (δ := 1) one_pos (by linarith)
      hG.continuousOn hGx.continuousOn (fun x y _ _ _ ↦ hd x y)).fun_sub
    (hasDerivAt_integral_param_const (a := -1) (b := 0) (t₀ := x₀) (δ := 1) (by norm_num)
      one_pos (hG.comp continuous_swap).continuousOn (hGx.comp continuous_swap).continuousOn
      (fun y _ x _ ↦ hd x y))
  have hIntG : ∀ x a b : ℝ, IntervalIntegrable (fun y ↦ G x y) volume a b := fun x a b ↦
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hIntGx : ∀ x a b : ℝ, IntervalIntegrable (fun y ↦ Gx x y) volume a b := fun x a b ↦
    (hGx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [show (fun x ↦ (∫ y in (-1 : ℝ)..x, G x y) - ∫ y in (-1 : ℝ)..0, G x y) =
      fun x ↦ ∫ y in (0 : ℝ)..x, G x y from funext fun x ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIntG x (-1) 0) (hIntG x 0 x)]; ring]
    at hsub
  refine hsub.congr_deriv ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hIntGx x₀ (-1) 0) (hIntGx x₀ 0 x₀)]
  simp only [G, Gx, neg_mul, intervalIntegral.integral_neg]; ring

private lemma exists_coupled_pos_eigenmode
    {D Rp lam : ℝ} (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam) :
    ∃ (χ χ' χ'' : ℝ → ℝ) (μ d0 : ℝ),
      0 < μ ∧ μ = D * (Real.pi / Rp) ^ 2 + lam ∧ 0 < d0 ∧ χ Rp = 1 / Rp ∧ χ (Rp / 2) = 0 ∧
      χ' (Rp / 2) = d0 ∧ (∀ r ∈ Set.Icc (Rp / 2) Rp, HasDerivAt χ (χ' r) r) ∧
      (∀ r ∈ Set.Icc (Rp / 2) Rp, HasDerivAt χ' (χ'' r) r) ∧
      ContinuousOn χ (Set.Icc (Rp / 2) Rp) ∧ ContinuousOn χ' (Set.Icc (Rp / 2) Rp) ∧
      ContinuousOn χ'' (Set.Icc (Rp / 2) Rp) ∧
      (∀ r ∈ Set.Ioo (Rp / 2) Rp, (D / r ^ 2) * (2 * r * χ' r + r ^ 2 * χ'' r) -
        batteryGainP D Rp lam (Rp / 2) r * (1 / Rp) = -μ * χ r) ∧
      D * χ' Rp = -batteryGainQ D Rp lam (Rp / 2) * (1 / Rp) ∧
      0 < ∫ r in (Rp / 2)..Rp, r ^ 2 * χ r ^ 2 := by
  set s₀ := Rp / 2; have hs₀_pos : 0 < s₀ := half_pos hRp
  have hlt : s₀ < Rp := by dsimp only [s₀]; linarith
  set σ := lam / D; set k : ℝ := Real.pi / (2 * s₀)
  have hk_eq : k = Real.pi / Rp := by dsimp only [k, s₀]; ring
  have hk_pos : 0 < k := div_pos Real.pi_pos (by positivity)
  set μ := D * k ^ 2 + lam; have hμ_pos : 0 < μ := by positivity
  let φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  let φ' : ℝ → ℝ := fun x ↦ -k * Real.sin (k * x)
  let φ'' : ℝ → ℝ := fun x ↦ -(k ^ 2) * Real.cos (k * x)
  let ψ : ℝ → ℝ := fun x ↦ φ x + ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y
  let ψ' : ℝ → ℝ := fun x ↦ φ' x + goursatKernel σ (s₀ - x) (s₀ - x) * φ x -
    ∫ y in (0 : ℝ)..x, goursatKernelDu σ (s₀ - x) (s₀ - y) * φ y
  let ψ'' : ℝ → ℝ := fun x ↦ φ'' x + (-(σ / 2) - goursatKernelDu σ (s₀ - x) (s₀ - x)) * φ x +
    goursatKernel σ (s₀ - x) (s₀ - x) * φ' x +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu σ (s₀ - x) (s₀ - y) * φ y
  have hφ_c : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hφ'_c : Continuous φ' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hφ_d : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).congr_deriv
      (by simp only [φ']; ring)
  have hφ'_d : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦
    (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
      (-k)).congr_deriv (by simp only [φ'']; ring)
  have hψ_d : ∀ x, 0 ≤ x → HasDerivAt ψ (ψ' x) x := fun x hx ↦
    ((hφ_d x).add (hasDerivAt_shifted_volterra_smooth hx (continuous_goursatKernel σ)
      (continuous_goursatKernelDu σ) (hasDerivAt_goursatKernel_fst σ) hφ_c)).congr_deriv
      (by simp only [ψ']; ring)
  have hψ'_d : ∀ x, 0 ≤ x → HasDerivAt ψ' (ψ'' x) x := fun x hx ↦ by
    have hdiag : HasDerivAt (fun ξ ↦ goursatKernel σ (s₀ - ξ) (s₀ - ξ)) (-(σ / 2)) x := by
      rw [show (fun ξ ↦ goursatKernel σ (s₀ - ξ) (s₀ - ξ)) = fun ξ ↦ (σ / 2) * (s₀ - ξ) from
        funext fun ξ ↦ goursatKernel_diag σ (s₀ - ξ)]
      exact (((hasDerivAt_id' x).const_sub s₀).const_mul (σ / 2)).congr_deriv (by ring)
    exact (((hφ'_d x).add (hdiag.fun_mul (hφ_d x))).sub
      (hasDerivAt_shifted_volterra_smooth hx (continuous_goursatKernelDu σ)
        (continuous_goursatKernelDuu σ) (hasDerivAt_goursatKernelDu_fst σ) hφ_c)).congr_deriv
      (by simp only [ψ'']; ring)
  have hψ_ode : ∀ x ∈ Set.Icc 0 s₀,
      D * ψ'' x - D * goursatKernelDv σ (s₀ - x) s₀ * ψ 0 = -μ * ψ x := fun x hx ↦ by
    have hsnd : ∀ K : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) →
        Continuous (fun y ↦ K (s₀ - x) (s₀ - y)) := fun _ hK ↦
      hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    have h1 := integral_mul_deriv_eq_sub hx.1
      (hsnd _ (continuous_goursatKernel σ)).continuousOn
      (hsnd _ (continuous_goursatKernelDv σ)).neg.continuousOn hφ'_c.continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -(k ^ 2)) (Set.Icc 0 x)).mul
        hφ_c.continuousOn) (fun y _ ↦ ((hasDerivAt_goursatKernel_snd σ (s₀ - x) (s₀ - y)).comp y
        ((hasDerivAt_id' y).const_sub s₀)).congr_deriv (by simp only [Pi.neg_apply]; ring))
      (fun y _ ↦ hφ'_d y)
    have h2 := integral_mul_deriv_eq_sub hx.1
      (hsnd _ (continuous_goursatKernelDv σ)).continuousOn
      (hsnd _ (continuous_goursatKernelDvv σ)).neg.continuousOn hφ_c.continuousOn
      hφ'_c.continuousOn (fun y _ ↦ ((hasDerivAt_goursatKernelDv_snd σ (s₀ - x) (s₀ - y)).comp y
        ((hasDerivAt_id' y).const_sub s₀)).congr_deriv (by simp only [Pi.neg_apply]; ring))
      (fun y _ ↦ hφ_d y)
    simp only [sub_zero, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg] at h1 h2
    have hgoursat : (∫ y in (0 : ℝ)..x, goursatKernelDuu σ (s₀ - x) (s₀ - y) * φ y) -
        (∫ y in (0 : ℝ)..x, goursatKernelDvv σ (s₀ - x) (s₀ - y) * φ y) =
        -σ * ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y := by
      have hi_uu : IntervalIntegrable
          (fun y ↦ goursatKernelDuu σ (s₀ - x) (s₀ - y) * φ y) volume 0 x :=
        ((hsnd _ (continuous_goursatKernelDuu σ)).mul
          hφ_c).continuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1
      have hi_vv : IntervalIntegrable
          (fun y ↦ goursatKernelDvv σ (s₀ - x) (s₀ - y) * φ y) volume 0 x :=
        ((hsnd _ (continuous_goursatKernelDvv σ)).mul
          hφ_c).continuousOn.intervalIntegrable_of_Icc (μ := volume) hx.1
      rw [← intervalIntegral.integral_sub hi_uu hi_vv, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        linear_combination φ y * goursatKernel_goursat_pde σ (s₀ - x) (s₀ - y)
    have hφ''_int : ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ'' y =
        -(k ^ 2) * ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp only [φ, φ'']; ring
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    have hDσ : D * (lam / D) = lam := mul_div_cancel₀ lam hD.ne'
    rw [show ψ 0 = φ 0 by simp [ψ]]; simp only [ψ, ψ'', φ'', μ] at hφ''_int ⊢
    linear_combination -D * (h1 + h2) + D * hφ''_int + D * hgoursat -
      D * φ x * goursatKernelDu_add_Dv_diag σ (s₀ - x) + D * goursatKernel σ (s₀ - x) s₀ * hφ'0 -
      (φ x + ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y) * hDσ
  let χ : ℝ → ℝ := fun r ↦ ψ (Rp - r) / r
  let χ' : ℝ → ℝ := fun r ↦ (-ψ' (Rp - r) * r - ψ (Rp - r)) / r ^ 2
  let χ'' : ℝ → ℝ := fun r ↦
    (ψ'' (Rp - r) * r ^ 2 + 2 * ψ' (Rp - r) * r + 2 * ψ (Rp - r)) / r ^ 3
  have hψ_comp : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt (fun ρ ↦ ψ (Rp - ρ)) (-ψ' (Rp - r)) r :=
    fun r hr ↦ ((hψ_d (Rp - r) (sub_nonneg.mpr hr.2)).comp r
      ((hasDerivAt_id' r).const_sub Rp)).congr_deriv (by ring)
  have hχ_d : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt χ (χ' r) r := fun r hr ↦
    ((hψ_comp r hr).fun_div (hasDerivAt_id' r) (lt_of_lt_of_le hs₀_pos hr.1).ne').congr_deriv
      (by simp only [χ']; ring)
  have hχ'_d : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt χ' (χ'' r) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hs₀_pos hr.1
    have h2 : HasDerivAt (fun ρ ↦ ψ' (Rp - ρ)) (-ψ'' (Rp - r)) r := ((hψ'_d (Rp - r)
      (sub_nonneg.mpr hr.2)).comp r ((hasDerivAt_id' r).const_sub Rp)).congr_deriv (by ring)
    refine (((h2.neg.fun_mul (hasDerivAt_id' r)).fun_sub (hψ_comp r hr)).fun_div
      (hasDerivAt_sq_id r) (pow_ne_zero 2 hr_pos.ne')).congr_deriv ?_
    simp only [χ'', Pi.neg_apply]; field_simp [hr_pos.ne']; ring
  have hχ_c : ContinuousOn χ (Set.Icc s₀ Rp) :=
    fun r hr ↦ (hχ_d r hr).continuousAt.continuousWithinAt
  have hχ'_c : ContinuousOn χ' (Set.Icc s₀ Rp) :=
    fun r hr ↦ (hχ'_d r hr).continuousAt.continuousWithinAt
  have hχ''_c : ContinuousOn χ'' (Set.Icc s₀ Rp) := by
    have hψ''_c : Continuous ψ'' := (((continuous_const.mul hφ_c).add ((continuous_const.sub
      ((continuous_goursatKernelDu σ).comp ((continuous_const.sub continuous_id).prodMk
        (continuous_const.sub continuous_id)))).mul hφ_c)).add (((continuous_goursatKernel σ).comp
      ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))).mul
      hφ'_c)).add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (((continuous_goursatKernelDuu σ).comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd))).mul (hφ_c.comp continuous_snd)) continuous_id)
    have hflip : MapsTo (fun r ↦ Rp - r) (Set.Icc s₀ Rp) (Set.Icc 0 s₀) := fun r hr ↦
      ⟨sub_nonneg.mpr hr.2, by dsimp only [s₀] at hr ⊢; linarith [hr.1]⟩
    have hsub : ContinuousOn (fun r ↦ Rp - r) (Set.Icc s₀ Rp) :=
      (continuous_const.sub continuous_id).continuousOn
    have hψ'_c : ContinuousOn ψ' (Set.Icc 0 s₀) :=
      fun x hx ↦ (hψ'_d x hx.1).continuousAt.continuousWithinAt
    have hψ_c : ContinuousOn ψ (Set.Icc 0 s₀) :=
      fun x hx ↦ (hψ_d x hx.1).continuousAt.continuousWithinAt
    exact ((((hψ''_c.continuousOn.comp hsub hflip).mul (continuousOn_id.pow 2)).add
      ((continuousOn_const.mul (hψ'_c.comp hsub hflip)).mul continuousOn_id)).add
      (continuousOn_const.mul (hψ_c.comp hsub hflip))).div (continuousOn_id.pow 3)
      fun r hr ↦ pow_ne_zero 3 (lt_of_lt_of_le hs₀_pos hr.1).ne'
  have hψ0 : ψ 0 = 1 := by simp [ψ, φ]
  have hκs : k * s₀ = Real.pi / 2 := by dsimp only [k]; field_simp [hs₀_pos.ne']
  have hψs : ψ s₀ = 0 := by
    simp only [ψ, φ, hκs, Real.cos_pi_div_two, sub_self, zero_add]
    rw [show (fun y ↦ goursatKernel σ 0 (s₀ - y) * Real.cos (k * y)) = fun _ ↦ 0 from
      funext fun y ↦ by rw [goursatKernel_zero_left, zero_mul], intervalIntegral.integral_zero]
  have hs1 : Rp - s₀ = s₀ := by dsimp only [s₀]; ring
  have hχ's_pos : 0 < χ' s₀ := by
    have hσ_pos : 0 < σ := div_pos hlam hD
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..s₀, goursatKernelDu σ 0 (s₀ - y) * φ y := by
      refine intervalIntegral.integral_nonneg hs₀_pos.le fun y hy ↦ ?_
      rw [goursatKernelDu_def]; simp only [zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg hσ_pos.le (normalizedBesselI_pos_of_nonneg 1
        (mul_nonneg hσ_pos.le (sq_nonneg (s₀ - y)))).le) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [mul_nonneg hk_pos.le hy.1, Real.pi_pos],
          by rw [← hκs]; exact mul_le_mul_of_nonneg_left hy.2 hk_pos.le⟩)
    have hψ's_neg : ψ' s₀ < 0 := by
      rw [show ψ' s₀ = -k - ∫ y in (0 : ℝ)..s₀, goursatKernelDu σ 0 (s₀ - y) * φ y by
        simp only [ψ', φ', hκs, Real.sin_pi_div_two, sub_self, goursatKernel_zero_left, zero_mul,
          add_zero]; ring]
      linarith
    simp only [χ', hs1, hψs, sub_zero]
    rw [show (-ψ' s₀ * s₀) / s₀ ^ 2 = -ψ' s₀ / s₀ by field_simp [hs₀_pos.ne']]
    exact div_pos (neg_pos.mpr hψ's_neg) hs₀_pos
  have henergy : 0 < ∫ r in s₀..Rp, r ^ 2 * χ r ^ 2 := by
    have hg_c : ContinuousOn (fun r ↦ r ^ 2 * χ r ^ 2) (Set.Icc s₀ Rp) :=
      (continuousOn_id.pow 2).mul (hχ_c.pow 2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg_c Rp ⟨hlt.le, le_rfl⟩)
      (1 / 2) (by norm_num)
    set a := max s₀ (Rp - δ / 2); have ha_lt : a < Rp := max_lt hlt (by linarith)
    have ha_ge : s₀ ≤ a := le_max_left _ _
    have hlo : ∫ r in a..Rp, (1 / 2 : ℝ) ≤ ∫ r in a..Rp, r ^ 2 * χ r ^ 2 :=
      intervalIntegral.integral_mono_on ha_lt.le intervalIntegrable_const
        ((hg_c.mono (Set.Icc_subset_Icc_left ha_ge)).intervalIntegrable_of_Icc ha_lt.le)
        fun r hr ↦ by
          have hdist : dist r Rp < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith [le_max_right s₀ (Rp - δ / 2), hr.1]
          have hval : Rp ^ 2 * χ Rp ^ 2 = 1 := by
            simp only [χ, hψ0, sub_self]; field_simp [hRp.ne']
          have hcl := hδ ⟨ha_ge.trans hr.1, hr.2⟩ hdist; rw [Real.dist_eq, hval, abs_lt] at hcl
          linarith
    have hhead : 0 ≤ ∫ r in s₀..a, r ^ 2 * χ r ^ 2 :=
      intervalIntegral.integral_nonneg ha_ge fun _ _ ↦ by positivity
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hg_c.mono (Set.Icc_subset_Icc_right ha_lt.le)).intervalIntegrable_of_Icc
        (μ := volume) ha_ge)
      ((hg_c.mono (Set.Icc_subset_Icc_left ha_ge)).intervalIntegrable_of_Icc
        (μ := volume) ha_lt.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo; nlinarith
  refine ⟨χ, χ', χ'', μ, χ' s₀, hμ_pos, by rw [← hk_eq], hχ's_pos, by simp [χ, hψ0],
    by simp [χ, hs1, hψs], rfl, hχ_d, hχ'_d, hχ_c, hχ'_c, hχ''_c, ?_, ?_, henergy⟩
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hs₀_pos hr.1.le
    have hP_eq : batteryGainP D Rp lam s₀ r =
        (Rp / r) * (D * goursatKernelDv σ (s₀ - (Rp - r)) s₀) := by
      have hbt := batteryTransformedGainP_eq_p_deriv (D := D) (Rp := Rp) (lam := lam)
        (st := s₀) (x := Rp - r) hRp (by dsimp only [s₀] at hr ⊢; linarith [hr.1]) hlt.le
      rw [batteryTransformedGainP_def, show Rp - (Rp - r) = r by ring, hs1] at hbt
      field_simp [hRp.ne', hr_pos.ne'] at hbt ⊢; linarith
    have hode := hψ_ode (Rp - r)
      ⟨sub_nonneg.mpr hr.2.le, by dsimp only [s₀] at hr ⊢; linarith [hr.1]⟩
    rw [hψ0] at hode
    have hnum : 2 * r * χ' r + r ^ 2 * χ'' r = r * ψ'' (Rp - r) := by
      simp only [χ', χ'']; field_simp [hr_pos.ne']; ring
    rw [hnum, hP_eq]
    calc (D / r ^ 2) * (r * ψ'' (Rp - r)) -
            Rp / r * (D * goursatKernelDv σ (s₀ - (Rp - r)) s₀) * (1 / Rp)
        = (D * ψ'' (Rp - r) - D * goursatKernelDv σ (s₀ - (Rp - r)) s₀ * 1) / r := by
          field_simp [hRp.ne', hr_pos.ne']
      _ = (-μ * ψ (Rp - r)) / r := by rw [hode]
      _ = -μ * χ r := by simp only [χ]; ring
  · have hψ'0 : ψ' 0 = (σ / 2) * s₀ * ψ 0 := by
      simp only [ψ', ψ, φ', φ, sub_zero, intervalIntegral.integral_same, add_zero, mul_zero,
        Real.sin_zero, Real.cos_zero, mul_one, zero_add, goursatKernel_diag]
    simp only [χ', sub_self, hψ'0, hψ0, batteryGainQ_def]
    rw [hs1]; dsimp only [σ]; field_simp [hRp.ne', hD.ne']; ring

private lemma lfp_neg_denom_pos :
    let DPos : ℝ := 8e-18; let RpPos : ℝ := 52e-9; let DNeg : ℝ := 9e-14; let RpNeg : ℝ := 11e-6
    let μ : ℝ := DPos * (Real.pi / RpPos) ^ 2 + 1
    let ω : ℝ := Real.sqrt (μ / DNeg)
    0 < RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω := by
  intro DPos RpPos DNeg RpNeg μ ω
  have hDNeg : (0 : ℝ) < DNeg := by norm_num
  have hRpNeg : (0 : ℝ) < RpNeg := by norm_num
  have hμ_ge : 1 ≤ μ := by
    have : 0 ≤ DPos * (Real.pi / RpPos) ^ 2 := by positivity
    dsimp only [μ]; linarith
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hμ_lt : μ < 1.03 := by
    have hpi_sq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_pos]
    have hμ_eq : μ = (8 / 2704 : ℝ) * Real.pi ^ 2 + 1 := by
      dsimp only [μ, DPos, RpPos]; norm_num; ring
    linarith
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos (by linarith) hDNeg)
  have harg_sq : (ω * RpNeg) ^ 2 = (12100 / 9 : ℝ) * μ := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hDNeg.le)]; dsimp only [RpNeg, DNeg]; ring
  have hlow_sq : (23 * Real.pi / 2) ^ 2 < (ω * RpNeg) ^ 2 := by
    rw [harg_sq]; nlinarith [Real.pi_pos]
  have hhi_sq : (ω * RpNeg) ^ 2 < (12 * Real.pi) ^ 2 := by rw [harg_sq]; nlinarith [Real.pi_pos]
  have hlow : 23 * Real.pi / 2 < ω * RpNeg := by
    nlinarith [Real.pi_pos, mul_nonneg hω_pos.le hRpNeg.le]
  have hhi : ω * RpNeg < 12 * Real.pi := by nlinarith [Real.pi_pos, mul_nonneg hω_pos.le hRpNeg.le]
  set u : ℝ := 12 * Real.pi - ω * RpNeg
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_lt : u < Real.pi / 2 := by dsimp only [u]; linarith
  have hsin_eq : Real.sin (ω * RpNeg) = -Real.sin u := by
    rw [show ω * RpNeg = -u + ↑(6 : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hcos_eq : Real.cos (ω * RpNeg) = Real.cos u := by
    rw [show ω * RpNeg = -u + ↑(6 : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
  have hnum : 0 < (ω * RpNeg) * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) := by
    rw [hsin_eq, hcos_eq]; nlinarith [mul_pos hω_pos hRpNeg]
  have hmul : ω * (RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω) =
      (ω * RpNeg) * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) := by field_simp [hω_pos.ne']
  exact pos_of_mul_pos_right (hmul.symm ▸ hnum) hω_pos.le

private lemma abs_sinc_le_one (x : ℝ) : |Real.sinc x| ≤ 1 := by
  have hpos : ∀ u : ℝ, 0 < u → |Real.sinc u| ≤ 1 := fun u hu ↦ by
    obtain ⟨η, _, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hu
      Real.continuous_sin.continuousOn (fun v _ ↦ Real.hasDerivAt_sin v)
    have hval : Real.sinc u = Real.cos η := by
      rw [Real.sinc_of_ne_zero hu.ne', hslope]; simp
    rw [hval, abs_le]
    have hsq := Real.sin_sq_add_cos_sq η
    exact ⟨by nlinarith [sq_nonneg (Real.sin η)], by nlinarith [sq_nonneg (Real.sin η)]⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h := hpos (-x) (neg_pos.mpr hlt)
    rw [Real.sinc_of_ne_zero (neg_pos.mpr hlt).ne', Real.sin_neg, neg_div_neg_eq,
      ← Real.sinc_of_ne_zero hlt.ne] at h
    exact h
  · simp [Real.sinc_zero]
  · exact hpos x hgt

private lemma hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpos_case : ∀ x : ℝ, 0 < x → |Real.sinc x - 1| ≤ x ^ 2 / 2 := fun x hx ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.sin u - u)
      (fun u ↦ Real.cos u - 1) hx (Real.continuous_sin.sub continuous_id).continuousOn
      (fun u _ ↦ (Real.hasDerivAt_sin u).sub (hasDerivAt_id' u))
    have hsinc_eq : Real.sinc x - 1 = Real.cos ξ - 1 := by
      rw [Real.sinc_of_ne_zero hx.ne', hslope]; simp; field_simp [hx.ne']
    have hcos_eq : Real.cos ξ - 1 = -2 * Real.sin (ξ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (ξ / 2)
      rw [show 2 * (ξ / 2) = ξ by ring] at h2
      have hsq := Real.sin_sq_add_cos_sq (ξ / 2)
      linarith
    obtain ⟨η, _, hη⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos (half_pos hξ.1)
      Real.continuous_sin.continuousOn (fun v _ ↦ Real.hasDerivAt_sin v)
    have hsin_eq : Real.sin (ξ / 2) = Real.cos η * (ξ / 2) := by
      simp only [Real.sin_zero, sub_zero] at hη
      exact (div_eq_iff (half_pos hξ.1).ne').mp hη.symm
    have hcos_sq : Real.cos η ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq η; nlinarith [sq_nonneg (Real.sin η)]
    have hsin_le : Real.sin (ξ / 2) ^ 2 ≤ (ξ / 2) ^ 2 := by
      rw [hsin_eq, mul_pow]; nlinarith [sq_nonneg (ξ / 2)]
    rw [hsinc_eq, hcos_eq, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hξ.1, hξ.2]
  have hbound : ∀ t : ℝ, t ≠ 0 → |t⁻¹ * (Real.sinc t - 1)| ≤ |t| / 2 := fun t ht ↦ by
    have hsync : |Real.sinc t - 1| ≤ |t| ^ 2 / 2 := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have h := hpos_case (-t) (neg_pos.mpr hlt)
        rw [Real.sinc_of_ne_zero (neg_pos.mpr hlt).ne', Real.sin_neg, neg_div_neg_eq,
          ← Real.sinc_of_ne_zero hlt.ne, ← abs_of_neg hlt] at h
        exact h
      · simpa only [abs_of_pos hgt] using hpos_case t hgt
    rw [abs_mul, abs_inv, show |t|⁻¹ * |Real.sinc t - 1| = |Real.sinc t - 1| / |t| by ring,
      div_le_iff₀ (abs_pos.mpr ht)]
    linarith [show |t| / 2 * |t| = |t| ^ 2 / 2 by ring]
  have htend : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝 0) (𝓝 (|(0 : ℝ)| / 2)) :=
      (continuous_abs.div_const 2).continuousAt
    simpa only [abs_zero, zero_div] using h1.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      simpa only [Function.comp_def, smul_eq_mul, zero_add, Real.sinc_zero] using hbound t ht)

/-- Joint non-vacuity witness on positive Table 3 LFP parameters:
exhibits a concrete equilibrium SPM plant (`cNeg ≡ 13880`, `cPos ≡ 0.892 * 20950`,
`r_p ≡ 26e-9`, `I ≡ 0`) together with a positive interface gain `κ > 0` and nontrivial coupled
observer (`IsCoupledBatteryObserver`, `IsBatteryPosObserver`, strictly positive `chatNeg`,
matched initial total lithium, mass conservation, and exponential volumetric-average convergence
in the negative electrode). -/
theorem exists_nontrivial_isCoupledBatteryObserver :
    ∃ (κ : ℝ) (chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ),
      let epsNeg : ℝ := 0.33; let LNeg : ℝ := 50e-6
      let RpNeg : ℝ := 11e-6; let DNeg : ℝ := 9e-14
      let epsPos : ℝ := 0.27; let LPos : ℝ := 74e-6
      let RpPos : ℝ := 52e-9; let DPos : ℝ := 8e-18
      let F : ℝ := 96487; let cα : ℝ := 0.048 * 20950; let cβ : ℝ := 0.892 * 20950
      let I : ℝ → ℝ := fun _ ↦ 0; let rp : ℝ → ℝ := fun _ ↦ 26e-9
      let cNeg : ℝ → ℝ → ℝ := fun _ _ ↦ 13880; let cPos : ℝ → ℝ → ℝ := fun _ _ ↦ cβ
      let Ppos : ℝ → ℝ → ℝ := fun r _ ↦ batteryGainP DPos RpPos 1 26e-9 r
      let Qpos : ℝ → ℝ := fun _ ↦ batteryGainQ DPos RpPos 1 26e-9
      let Qneg : ℝ → ℝ := fun _ ↦
        negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos 0) 26e-9
      let Pneg : ℝ → ℝ := fun _ ↦
        negObserverGainP epsPos LPos RpPos epsNeg LNeg 26e-9 (fun r ↦ Ppos r 0)
      let cssErr : ℝ → ℝ := fun t ↦ cPos RpPos t - chatPos RpPos t
      0 < κ ∧
      IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
        I rp cNeg (fun _ _ ↦ 0) (fun _ _ ↦ 0) cPos (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos ∧
      IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
        I cssErr rp Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t ∧
      IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ
        I (fun t ↦ cPos RpPos t) rp (batteryGainP DPos RpPos 1) (batteryGainQ DPos RpPos 1)
        chatPos ∧
      (∀ t ≥ 0, ∀ r, 0 < chatNeg r t) ∧
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0 ∧
      0 < ∫ r in (26e-9 : ℝ)..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2 ∧
      (∀ t ≥ 0,
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos t =
          totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0) ∧
      (∃ C > 0, ∀ t ≥ 0,
        |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤
          C * Real.exp (-((DPos / (4 * RpPos ^ 2) + 1) / 2) * t)) ∧
      Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 0) := by
  extract_lets epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
    I rp cNeg cPos Ppos Qpos
  have hDPos : (0 : ℝ) < DPos := by norm_num
  have hRpPos : (0 : ℝ) < RpPos := by norm_num
  have hDNeg : (0 : ℝ) < DNeg := by norm_num
  have hRpNeg : (0 : ℝ) < RpNeg := by norm_num
  have hhalf : RpPos / 2 = (26e-9 : ℝ) := by dsimp only [RpPos]; norm_num
  obtain ⟨χ, χ', χ'', μ, d0, hμ_pos, hμ_eq, hd0_pos, hχ_surf, hχ_int, hχ'_int, hχ_d, hχ'_d,
    hχ_c, hχ'_c, hχ''_c, hχ_pde, hχ_robin, henergy⟩ :=
    exists_coupled_pos_eigenmode hDPos hRpPos one_pos
  rw [hhalf] at hχ_int hχ'_int hχ_d hχ'_d hχ_c hχ'_c hχ''_c hχ_pde hχ_robin henergy
  set κ : ℝ := DPos * d0 * RpPos
  have hκ_pos : 0 < κ := by positivity
  set Qneg : ℝ → ℝ := fun _ ↦
    negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos 0) 26e-9
  set Pneg : ℝ → ℝ := fun _ ↦
    negObserverGainP epsPos LPos RpPos epsNeg LNeg 26e-9 (fun r ↦ Ppos r 0)
  set A : ℝ := 1 / RpPos; set ω : ℝ := Real.sqrt (μ / DNeg)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hμ_pos hDNeg)
  have hω_sq : DNeg * ω ^ 2 = μ := by
    rw [Real.sq_sqrt (div_nonneg hμ_pos.le hDNeg.le)]; field_simp [hDNeg.ne']
  set denom : ℝ := RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω
  have hdenom_pos : 0 < denom := by simpa only [denom, ω, hμ_eq] using lfp_neg_denom_pos
  set B : ℝ := Qneg 0 * A * RpNeg ^ 2 / (DNeg * denom)
  set φ_neg : ℝ → ℝ := fun r ↦ -(Pneg 0 * A / μ) + B * Real.sinc (ω * r)
  set φ_neg_r : ℝ → ℝ := fun r ↦
    if r = 0 then 0 else B * (r * Real.cos (ω * r) - Real.sin (ω * r) / ω) / r ^ 2
  set sc : ℝ := 1 / (1 + |Pneg 0 * A / μ| + |B|)
  have hsc_pos : 0 < sc := by positivity
  set et : ℝ → ℝ := fun t ↦ sc * Real.exp (-μ * t)
  set chatNeg : ℝ → ℝ → ℝ := fun r t ↦ 13880 + et t * φ_neg r
  set chatNeg_r : ℝ → ℝ → ℝ := fun r t ↦ et t * φ_neg_r r
  set chatNeg_t : ℝ → ℝ → ℝ := fun r t ↦ -μ * et t * φ_neg r
  set chatPos : ℝ → ℝ → ℝ := fun r t ↦ cβ - et t * χ r
  set chatPos_r : ℝ → ℝ → ℝ := fun r t ↦ -et t * χ' r
  set chatPos_t : ℝ → ℝ → ℝ := fun r t ↦ μ * et t * χ r
  have hspm := exists_nontrivial_isSPMBatterySolution
  have hplant : IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos :=
    isBatteryPosPlant_of_isSPMBatterySolution hspm (by norm_num)
      (fun _ _ ↦ le_of_eq (deriv_const _ _))
      ((continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ deriv_const _ _)
      (fun _ _ r _ ↦ (hasDerivWithinAt_const r _ (0 : ℝ)).differentiableWithinAt)
      continuousOn_const ((continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦
        (hasDerivWithinAt_const p.1 (Set.Icc (26e-9 : ℝ) (52e-9 : ℝ)) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc (by norm_num) p.1 hp.2))
  have het_c : Continuous (fun p : ℝ × ℝ ↦ et p.2) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
  have het_d : ∀ t : ℝ, HasDerivAt et (-μ * et t) t := fun t ↦
    (((hasDerivAt_id' t |>.const_mul (-μ)).exp).const_mul sc).congr_deriv
      (by simp only [et]; ring)
  have hφ_neg_c : Continuous φ_neg := continuous_const.add
    (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id)))
  have hφ_neg_d : ∀ r : ℝ, HasDerivAt φ_neg (φ_neg_r r) r := fun r ↦ by
    by_cases hr : r = 0
    · subst hr
      have h0 : HasDerivAt (fun ρ ↦ Real.sinc (ω * ρ)) 0 0 :=
        ((show HasDerivAt Real.sinc 0 (ω * 0) by
          simpa only [mul_zero] using hasDerivAt_sinc_zero).comp (0 : ℝ)
            ((hasDerivAt_id' (0 : ℝ)).const_mul ω)).congr_deriv (by ring)
      exact ((hasDerivAt_const (0 : ℝ) _).add (h0.const_mul B)).congr_deriv
        (by simp [φ_neg_r])
    · have hsin : HasDerivAt (fun ρ ↦ Real.sin (ω * ρ)) (Real.cos (ω * r) * ω) r :=
        ((Real.hasDerivAt_sin (ω * r)).comp r
          ((hasDerivAt_id' r).const_mul ω)).congr_deriv (by ring)
      have hden : HasDerivAt (fun ρ ↦ ω * ρ) ω r :=
        ((hasDerivAt_id' r).const_mul ω).congr_deriv (by ring)
      have hq : HasDerivAt (fun ρ ↦ Real.sinc (ω * ρ))
          ((Real.cos (ω * r) * ω * (ω * r) - Real.sin (ω * r) * ω) / (ω * r) ^ 2) r :=
        (hsin.fun_div hden (mul_ne_zero hω_pos.ne' hr)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hr) fun ρ (hρ : ρ ≠ 0) ↦
            Real.sinc_of_ne_zero (mul_ne_zero hω_pos.ne' hρ))
      refine ((hasDerivAt_const r _).add (hq.const_mul B)).congr_deriv ?_
      simp only [φ_neg_r, hr, ↓reduceIte]; field_simp [hω_pos.ne', hr]; ring
  have hPpos_c : ContinuousOn (fun r ↦ Ppos r 0) (Set.Icc (26e-9 : ℝ) RpPos) := fun r hr ↦
    (continuousAt_batteryGainP (lt_of_lt_of_le (by norm_num) hr.1).ne').continuousWithinAt
  have hcssErr_eq : ∀ t : ℝ, cPos RpPos t - chatPos RpPos t = et t * A := fun t ↦ by
    simp only [cPos, chatPos, hχ_surf, A]; ring
  have hflux_neg_eq : ∀ r t : ℝ, DNeg * r ^ 2 * chatNeg_r r t =
      et t * DNeg * B * (r * Real.cos (ω * r) - Real.sin (ω * r) / ω) := by
    intro r t; simp only [chatNeg_r, φ_neg_r]
    by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte]; field_simp [hr]
  have hIcc_lt : (26e-9 : ℝ) < RpPos := by norm_num
  set S_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ RpPos}
  have hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I (fun t ↦ cPos RpPos t - chatPos RpPos t) rp Qpos Qneg Pneg Ppos
      chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t :=
    { epsNeg_pos := by norm_num, LNeg_pos := by norm_num, RpNeg_pos := hRpNeg
      DNeg_pos := hDNeg, epsPos_pos := by norm_num, LPos_pos := by norm_num
      RpPos_pos := hRpPos, DPos_pos := hDPos, F_pos := by norm_num
      rphat_bounds := fun _ _ ↦ by norm_num, rphat_cont := continuousOn_const
      rphat_diff := fun _ _ ↦ differentiableAt_const _
      chatNeg_cont := (continuous_const.add
        (het_c.mul (hφ_neg_c.comp continuous_fst))).continuousOn
      chatNeg_t_cont := ((continuous_const.mul het_c).mul
        (hφ_neg_c.comp continuous_fst)).continuousOn
      chatNeg_hasDeriv_t := fun r _ t _ ↦
        ((hasDerivAt_const t (13880 : ℝ)).add ((het_d t).mul_const (φ_neg r))).congr_deriv
          (by simp only [chatNeg_t]; ring)
      chatNeg_hasDeriv_r := fun t _ r _ ↦
        (((hasDerivAt_const r (13880 : ℝ)).add ((hφ_neg_d r).const_mul (et t))).congr_deriv
          (by simp only [chatNeg_r]; ring)).hasDerivWithinAt
      chatNeg_flux_cont := fun t _ ↦ by
        rw [show (fun r ↦ DNeg * r ^ 2 * chatNeg_r r t) = fun r ↦ et t * DNeg * B *
            (r * Real.cos (ω * r) - Real.sin (ω * r) / ω) from funext fun r ↦ hflux_neg_eq r t]
        exact continuousOn_const.mul ((continuousOn_id.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).sub
          ((Real.continuous_sin.comp
            (continuous_const.mul continuous_id)).continuousOn.div_const ω))
      chatNeg_pde := fun t _ r hr ↦ by
        rw [show (fun ρ ↦ DNeg * ρ ^ 2 * chatNeg_r ρ t) = fun ρ ↦ et t * DNeg * B *
            (ρ * Real.cos (ω * ρ) - Real.sin (ω * ρ) / ω) from funext fun ρ ↦ hflux_neg_eq ρ t]
        have hcos : HasDerivAt (fun ρ ↦ Real.cos (ω * ρ)) (-Real.sin (ω * r) * ω) r :=
          (Real.hasDerivAt_cos (ω * r)).comp r
            ((hasDerivAt_id' r).const_mul ω |>.congr_deriv (by ring))
        have hsin : HasDerivAt (fun ρ ↦ Real.sin (ω * ρ) / ω) (Real.cos (ω * r)) r :=
          (((Real.hasDerivAt_sin (ω * r)).comp r
            ((hasDerivAt_id' r).const_mul ω |>.congr_deriv (by ring))).div_const ω).congr_deriv
            (by field_simp [hω_pos.ne'])
        refine ((((hasDerivAt_id' r).mul hcos).sub hsin).const_mul
          (et t * DNeg * B)).congr_deriv ?_
        have hsinc := Real.sinc_of_ne_zero (mul_ne_zero hω_pos.ne' hr.1.ne')
        simp only [chatNeg_t, Pneg, φ_neg, hcssErr_eq]; rw [hsinc]
        have hrel : et t * DNeg * B *
            (1 * Real.cos (ω * r) + r * (-Real.sin (ω * r) * ω) - Real.cos (ω * r)) =
            -et t * (DNeg * ω ^ 2) * B * (r ^ 2 * (Real.sin (ω * r) / (ω * r))) := by
          field_simp [hω_pos.ne', hr.1.ne']; ring
        rw [hrel, hω_sq]; field_simp [hμ_pos.ne', hr.1.ne']; ring
      chatNeg_bc_zero := fun t _ ↦ by simp [chatNeg_r, φ_neg_r]
      chatNeg_bc_surf := fun t _ ↦ by
        simp only [chatNeg_r, φ_neg_r, hRpNeg.ne', ↓reduceIte, molarFluxNeg_def, I, zero_div,
          neg_zero, zero_add, hcssErr_eq]
        have hBd : B * (RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω) =
            Qneg 0 * A * RpNeg ^ 2 / DNeg := by
          change B * denom = _; dsimp only [B]; field_simp [hdenom_pos.ne']
        have hLHS : DNeg * (et t *
              (B * (RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω) / RpNeg ^ 2)) =
            et t * (DNeg *
              (B * (RpNeg * Real.cos (ω * RpNeg) - Real.sin (ω * RpNeg) / ω)) / RpNeg ^ 2) := by
          ring
        rw [hLHS, hBd, show Qneg t = Qneg 0 from rfl]
        field_simp [hDNeg.ne', hRpNeg.ne']
      chatPos_cont := continuousOn_const.sub (het_c.continuousOn.mul
        (hχ_c.comp continuousOn_fst fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩))
      chatPos_t_cont := (continuousOn_const.mul het_c.continuousOn).mul
        (hχ_c.comp continuousOn_fst fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
      chatPos_hasDeriv_t := fun r t _ _ _ ↦
        ((hasDerivAt_const t cβ).sub ((het_d t).mul_const (χ r))).congr_deriv
          (by simp only [chatPos_t]; ring)
      chatPos_hasDeriv_r := fun t _ r hr ↦
        (((hasDerivAt_const r cβ).fun_sub ((hχ_d r hr).const_mul (et t))).congr_deriv
          (by simp only [chatPos_r]; ring)).hasDerivWithinAt
      chatPos_diff_rr := fun t _ r hr ↦
        ((hχ'_d r hr).const_mul (-et t)).hasDerivWithinAt.differentiableWithinAt
      chatPos_r_cont := ((het_c.continuousOn.neg).mul
        (hχ'_c.comp continuousOn_fst fun p (hp : p ∈ S_pos) ↦ ⟨hp.2.1, hp.2.2⟩)).congr
        fun p _ ↦ by simp only [chatPos_r, Pi.mul_apply, Pi.neg_apply, Function.comp_def]
      chatPos_rr_cont := ((het_c.continuousOn.neg).mul
        (hχ''_c.comp continuousOn_fst fun p (hp : p ∈ S_pos) ↦ ⟨hp.2.1, hp.2.2⟩)).congr
        fun p (hp : p ∈ S_pos) ↦ by
          have hd := (hχ'_d p.1 ⟨hp.2.1, hp.2.2⟩).const_mul (-et p.2)
          rw [show (fun ρ ↦ -et p.2 * χ' ρ) = fun ρ ↦ chatPos_r ρ p.2 from funext fun _ ↦ rfl]
            at hd
          rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hIcc_lt p.1 ⟨hp.2.1, hp.2.2⟩)]
          simp only [Pi.mul_apply, Pi.neg_apply, Function.comp_def]
      chatPos_flux_cont := fun t _ ↦
        (continuousOn_const.mul (continuousOn_id.pow 2)).mul (continuousOn_const.mul hχ'_c)
      Ppos_int := fun _ _ ↦ (hPpos_c.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc
        (by norm_num)
      chatPos_pde := fun t _ r hr ↦ by
        have h1 := ((hasDerivAt_sq_id r).fun_mul
          (hχ'_d r ⟨hr.1.le, hr.2.le⟩)).const_mul (DPos * (-et t))
        rw [show (fun ρ ↦ DPos * -et t * (ρ ^ 2 * χ' ρ)) =
            fun ρ ↦ DPos * ρ ^ 2 * chatPos_r ρ t from funext fun ρ ↦ by
          simp only [chatPos_r]; ring] at h1
        refine h1.congr_deriv ?_
        have hr_sq : r ^ 2 ≠ 0 := pow_ne_zero 2 (lt_of_lt_of_le (by norm_num) hr.1.le).ne'
        have hmul : -et t * r ^ 2 *
            ((DPos / r ^ 2) * (2 * r * χ' r + r ^ 2 * χ'' r) - Ppos r t * A) =
            -et t * r ^ 2 * (-μ * χ r) := by
          congr 1; simpa only [Ppos, A] using hχ_pde r hr
        simp only [chatPos_t, hcssErr_eq]
        rw [show DPos * -et t * (2 * r * χ' r + r ^ 2 * χ'' r) =
            -et t * r ^ 2 * ((DPos / r ^ 2) * (2 * r * χ' r + r ^ 2 * χ'' r)) by
          field_simp [hr_sq]]
        linarith
      chatPos_bc_int := fun t _ ↦ by simp only [chatPos, rp, hχ_int, mul_zero, sub_zero]
      chatPos_bc_surf := fun t _ ↦ by
        simp only [chatPos_r, hcssErr_eq, molarFluxPos_def, I, zero_div, neg_zero, zero_add,
          Qpos, A]
        rw [show DPos * (-et t * χ' RpPos) = -et t * (DPos * χ' RpPos) by ring, hχ_robin]
        simp only [A]; ring
      rphat_ode := fun t _ ↦ by
        simp only [rp, deriv_const, mul_zero, chatPos_r, hχ'_int, hcssErr_eq, κ, A]; ring }
  have hpos_obs : IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ
      I (fun t ↦ cPos RpPos t) rp (batteryGainP DPos RpPos 1) (batteryGainQ DPos RpPos 1)
      chatPos :=
    isBatteryPosObserver_of_coupled hobs (fun _ _ ↦ hIcc_lt)
      ((continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ deriv_const _ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ (continuousAt_batteryGainP hRpPos.ne').continuousWithinAt)
  have hchatNeg_pos : ∀ t ≥ 0, ∀ r, 0 < chatNeg r t := fun t ht r ↦ by
    have hexp_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have het_pos : 0 < et t := mul_pos hsc_pos (Real.exp_pos _)
    have het_le : et t ≤ sc := by dsimp only [et]; nlinarith
    have hφ_bd : |φ_neg r| ≤ |Pneg 0 * A / μ| + |B| := by
      calc |-(Pneg 0 * A / μ) + B * Real.sinc (ω * r)|
          ≤ |-(Pneg 0 * A / μ)| + |B * Real.sinc (ω * r)| := abs_add_le _ _
        _ = |Pneg 0 * A / μ| + |B| * |Real.sinc (ω * r)| := by rw [abs_neg, abs_mul]
        _ ≤ |Pneg 0 * A / μ| + |B| * 1 := by
            gcongr; exact abs_sinc_le_one (ω * r)
        _ = |Pneg 0 * A / μ| + |B| := by ring
    have hprod_lt : |et t * φ_neg r| < 1 := by
      rw [abs_mul, abs_of_pos het_pos]
      have hden_pos : 0 < 1 + |Pneg 0 * A / μ| + |B| := by positivity
      calc et t * |φ_neg r|
          ≤ sc * (|Pneg 0 * A / μ| + |B|) :=
            mul_le_mul het_le hφ_bd (abs_nonneg _) hsc_pos.le
        _ < sc * (1 + |Pneg 0 * A / μ| + |B|) := mul_lt_mul_of_pos_left (by linarith) hsc_pos
        _ = 1 := by dsimp only [sc]; field_simp [hden_pos.ne']
    have habs := (abs_lt.mp hprod_lt).1
    dsimp only [chatNeg]; linarith
  have hcons := (observer_lithium_mass_conservation hobs (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).2
  have hinit : totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 =
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0 := by
    let C0 : ℝ :=
      epsNeg * LNeg * ((3 / RpNeg ^ 3) * ∫ r in (0 : ℝ)..RpNeg, (-φ_neg r) * r ^ 2) +
      epsPos * LPos * ((3 / RpPos ^ 3) * ∫ r in (26e-9 : ℝ)..RpPos, χ r * r ^ 2)
    have hdiff_t : ∀ t : ℝ,
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t -
          totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos t =
        et t * C0 := fun t ↦ by
      have hiN1 : IntervalIntegrable (fun r ↦ cNeg r t * r ^ 2) volume (0 : ℝ) RpNeg :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable (0 : ℝ) RpNeg
      have hiN2 : IntervalIntegrable (fun r ↦ chatNeg r t * r ^ 2) volume (0 : ℝ) RpNeg :=
        ((continuous_const.add (continuous_const.mul hφ_neg_c)).mul
          (continuous_pow 2)).intervalIntegrable (0 : ℝ) RpNeg
      have hiP1 : IntervalIntegrable (fun r ↦ cPos r t * r ^ 2) volume (26e-9 : ℝ) RpPos :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable (26e-9 : ℝ) RpPos
      have hiP2 : IntervalIntegrable (fun r ↦ chatPos r t * r ^ 2) volume (26e-9 : ℝ) RpPos :=
        ((continuousOn_const.sub (continuousOn_const.mul hχ_c)).mul
          (continuousOn_id.pow 2)).intervalIntegrable_of_Icc (μ := volume)
          (by linarith : (26e-9 : ℝ) ≤ RpPos)
      have hN : volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t =
          et t * ((3 / RpNeg ^ 3) * ∫ r in (0 : ℝ)..RpNeg, (-φ_neg r) * r ^ 2) := by
        rw [volAvgSinglePhase_def, volAvgSinglePhase_def, ← mul_sub,
          ← intervalIntegral.integral_sub hiN1 hiN2,
          show (fun r ↦ cNeg r t * r ^ 2 - chatNeg r t * r ^ 2) =
              fun r ↦ et t * ((-φ_neg r) * r ^ 2) from funext fun r ↦ by
            simp only [cNeg, chatNeg]; ring, intervalIntegral.integral_const_mul]; ring
      have hP : volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t =
          et t * ((3 / RpPos ^ 3) * ∫ r in (26e-9 : ℝ)..RpPos, χ r * r ^ 2) := by
        rw [volAvgTwoPhase_def, volAvgTwoPhase_def, ← mul_sub,
          show (cα * rp t ^ 3 / 3 + ∫ r in rp t..RpPos, cPos r t * r ^ 2) -
              (cα * rp t ^ 3 / 3 + ∫ r in rp t..RpPos, chatPos r t * r ^ 2) =
              (∫ r in (26e-9 : ℝ)..RpPos, cPos r t * r ^ 2) -
                ∫ r in (26e-9 : ℝ)..RpPos, chatPos r t * r ^ 2 by simp only [rp]; ring,
          ← intervalIntegral.integral_sub hiP1 hiP2,
          show (fun r ↦ cPos r t * r ^ 2 - chatPos r t * r ^ 2) =
              fun r ↦ et t * (χ r * r ^ 2) from funext fun r ↦ by
            simp only [cPos, chatPos]; ring, intervalIntegral.integral_const_mul]; ring
      calc totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t -
            totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos t
          = epsNeg * LNeg * (volAvgSinglePhase RpNeg cNeg t -
              volAvgSinglePhase RpNeg chatNeg t) +
            epsPos * LPos * (volAvgTwoPhase RpPos cα rp cPos t -
              volAvgTwoPhase RpPos cα rp chatPos t) := by
            simp only [totalLithium_def]; ring
        _ = epsNeg * LNeg * (et t * ((3 / RpNeg ^ 3) *
              ∫ r in (0 : ℝ)..RpNeg, (-φ_neg r) * r ^ 2)) +
            epsPos * LPos * (et t * ((3 / RpPos ^ 3) *
              ∫ r in (26e-9 : ℝ)..RpPos, χ r * r ^ 2)) := by
            rw [hN, hP]
        _ = et t * C0 := by dsimp only [C0]; ring
    have h01 : et 1 * C0 = et 0 * C0 := by
      rw [← hdiff_t 1, ← hdiff_t 0, (lemma2_lithium_mass_conservation hspm).2 1 zero_le_one,
        hcons 1 zero_le_one]
    have hC0 : C0 = 0 := by
      by_contra h
      have hlt : et 1 < et 0 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hsc_pos
      exact hlt.ne (mul_right_cancel₀ h h01)
    have h0 := hdiff_t 0; rw [hC0, mul_zero, sub_eq_zero] at h0; exact h0
  obtain ⟨_, ⟨C, hC_pos, hC_bound⟩, htend⟩ := volAvg_neg_exp_converge_of_equal_init
    one_pos hspm hobs (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hplant (fun _ _ ↦ rfl) (fun _ _ ↦ le_of_eq (deriv_const _ _)) hinit
  have henergy' : 0 < ∫ r in (26e-9 : ℝ)..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2 := by
    have heq : (∫ r in (26e-9 : ℝ)..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2) =
        sc ^ 2 * ∫ r in (26e-9 : ℝ)..RpPos, r ^ 2 * χ r ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        simp only [cPos, chatPos, et, mul_zero, Real.exp_zero, mul_one, sub_sub_cancel]; ring
    rw [heq]; exact mul_pos (sq_pos_of_pos hsc_pos) henergy
  exact ⟨κ, chatNeg, chatNeg_r, chatNeg_t, chatPos, chatPos_r, chatPos_t, hκ_pos, hspm, hplant,
    hobs, hpos_obs, hchatNeg_pos, hinit, henergy', hcons, ⟨C, hC_pos, hC_bound⟩, htend⟩

end Papers.arxiv_2111_11617

end

end
