module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McMillan, Yin Lu Young, Mary
   Robinson, "Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
   Function Method Approach", arXiv:2110.12021, https://arxiv.org/abs/2110.12021, DOI:
   https://doi.org/10.1063/5.0076248. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AuxiliaryFunction.Basic
public import PaperLib.Dynamics.Flow.AuxiliaryFunction.SOSProgram
public import Papers.arxiv_2110_12021.CoupledOscillator

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Stability Certificates and Parameter Scaling

Formalization of Sections 5.2 and 5.3 (`template.tex`, lines 325–359, Figs. 2–4 mathematical
content) of Andrew McMillan, Yin Lu Young, and Mary Robinson, *"Stability of a Parametrically
Driven, Coupled Oscillator System: An Auxillary Function Method Approach"* (`arXiv:2110.12021v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5.4
(`Parametric Phase Effects`) is formalized in `PhaseTongueSelection.lean`.

## Main declarations

* `Papers.arxiv_2110_12021.IsAsymptoticallyMeanSqZero`,
  `Papers.arxiv_2110_12021.IsGloballyMeanSqStable`,
  `Papers.arxiv_2110_12021.HasUnboundedOscillatorTrajectory`,
  `Papers.arxiv_2110_12021.not_forall_bounded_of_hasUnboundedOscillatorTrajectory`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_of_isEqualitySOSCert`,
  `Papers.arxiv_2110_12021.isGloballyMeanSqStable_of_isEqualitySOSCert_coercive`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness`:
  asymptotic mean-square classification via $\Phi(x) = x_1^2 + x_2^2$, global coercive Lyapunov-SOS
  stability ruling out blow-up, and the hyperbolic counterexample separating bounded-trajectory
  averages from global stability.
* `Papers.arxiv_2110_12021.dampingCouplingStabilityBound`,
  `Papers.arxiv_2110_12021.dampingStabilityBound`,
  `Papers.arxiv_2110_12021.uniformQuadAuxV`, `Papers.arxiv_2110_12021.uniformQuadCircleS`,
  `Papers.arxiv_2110_12021.isEqualitySOSCert_uniform_all_freq_all_phase`,
  `Papers.arxiv_2110_12021.isGloballyMeanSqStable_uniform_all_freq_all_phase`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_uniform_all_freq_all_phase`:
  explicit coercive quadratic SOS certificate and global `U = 0` stability theorem valid uniformly
  across all modulation frequencies $\gamma \in \mathbb{R}$ and phases $\phi \in \mathbb{R}$.
* `Papers.arxiv_2110_12021.hasUnboundedOscillatorTrajectory_antiPhase_neg`,
  `Papers.arxiv_2110_12021.hasUnboundedOscillatorTrajectory_antiPhase_pos`,
  `Papers.arxiv_2110_12021.hasUnboundedOscillatorTrajectory_damped_antiPhase`,
  `Papers.arxiv_2110_12021.fig2TestPoints`,
  `Papers.arxiv_2110_12021.oscillatorEnergy₁`, `Papers.arxiv_2110_12021.oscillatorEnergy₁_def`,
  `Papers.arxiv_2110_12021.oscillatorEnergy₂`, `Papers.arxiv_2110_12021.oscillatorEnergy₂_def`,
  `Papers.arxiv_2110_12021.hasDerivAt_oscillatorEnergy_sub`:
  explicit unbounded trajectories and the asymmetric $\pm 2 \omega_0 r y_1 y_2$ energy transfer
  between individual oscillators.
* `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_neg_coupling_iff`,
  `Papers.arxiv_2110_12021.hasUnboundedOscillatorTrajectory_neg_coupling_iff`,
  `Papers.arxiv_2110_12021.zeroPhaseQuadCircleS`,
  `Papers.arxiv_2110_12021.isEqualitySOSCert_zeroPhase_dampingStabilityBound`,
  `Papers.arxiv_2110_12021.isGloballyMeanSqStable_zeroPhase_dampingStabilityBound`,
  `Papers.arxiv_2110_12021.strictMonoOn_dampingStabilityBound`,
  `Papers.arxiv_2110_12021.strictMonoOn_dampingCouplingStabilityBound`,
  `Papers.arxiv_2110_12021.isGloballyMeanSqStable_benchmark_r02`,
  `Papers.arxiv_2110_12021.isGloballyMeanSqStable_benchmark_r04`:
  coupling sign-reversal invariance $r \mapsto -r$, zero-phase SOS certification of
  `dampingStabilityBound`, strict monotonicity in damping $g > 0$, and benchmark witnesses at
  $g = 0.01$, $r \in \{0.2, 0.4\}$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2110.12021v1`), Sections 5.2–5.3 (lines 325–359):
* Section 5.2 (lines 325–347, Figs. 2–3): `IsAsymptoticallyMeanSqZero`,
  `IsGloballyMeanSqStable`, `HasUnboundedOscillatorTrajectory`,
  `isGloballyMeanSqStable_of_isEqualitySOSCert_coercive`,
  `isEqualitySOSCert_uniform_all_freq_all_phase`, `hasUnboundedOscillatorTrajectory_antiPhase_neg`,
  `hasUnboundedOscillatorTrajectory_antiPhase_pos`, `fig2TestPoints`,
  `hasDerivAt_oscillatorEnergy_sub`.
* Section 5.3 (lines 349–359, Fig. 4): `isAsymptoticallyMeanSqZero_neg_coupling_iff`,
  `hasUnboundedOscillatorTrajectory_neg_coupling_iff`,
  `isEqualitySOSCert_zeroPhase_dampingStabilityBound`, `strictMonoOn_dampingStabilityBound`,
  `isGloballyMeanSqStable_benchmark_r02`, `isGloballyMeanSqStable_benchmark_r04`.

## Formalization Notes

- `IsAsymptoticallyMeanSqZero` mirrors the paper's bounded-trajectory average criterion
  $\overline{\Phi}^* = 0$, which alone does not exclude hyperbolic blow-up (see
  `isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness`); global stability ruling out
  unbounded trajectories is captured by `IsGloballyMeanSqStable` via coercivity of
  `uniformQuadAuxV`.
-/

public section

open Filter MvPolynomial PaperLib Set
open scoped Topology

namespace Papers.arxiv_2110_12021

/-! ### 1. Asymptotic Mean-Square Stability, Unboundedness, and SOS Soundness -/

/-- A parameter tuple `(ω₀, g, h, γ, r, φ)` is **asymptotically mean-square zero** if every
phase-space bounded solution `(x₁, x₂)` of `IsCoupledOscillatorSol ω₀ g h γ r φ` has vanishing
long-time average `limsup_{T → ∞} T⁻¹ ∫_0^T (x₁(t)² + x₂(t)²) dt = 0`. Note that restricting to
phase-space bounded trajectories alone does not rule out unbounded solutions on unstable manifolds
(see `isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness`); full dynamical stability
ruling out blow-up is captured by `IsGloballyMeanSqStable`. -/
@[expose, nolint defsWithUnderscore]
def IsAsymptoticallyMeanSqZero (ω₀ g h γ r φ : ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ → ℝ,
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
    (∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) →
    Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop = 0

/-- Definitional formula for `IsAsymptoticallyMeanSqZero`. -/
theorem isAsymptoticallyMeanSqZero_def (ω₀ g h γ r φ : ℝ) :
    IsAsymptoticallyMeanSqZero ω₀ g h γ r φ =
      (∀ x₁ x₂ : ℝ → ℝ,
        IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
        (∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) →
        Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
          Filter.atTop = 0) := rfl

/-- Characterization of `IsAsymptoticallyMeanSqZero`. -/
@[simp, grind =] theorem isAsymptoticallyMeanSqZero_iff {ω₀ g h γ r φ : ℝ} :
    IsAsymptoticallyMeanSqZero ω₀ g h γ r φ ↔
      ∀ x₁ x₂ : ℝ → ℝ,
        IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
        (∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) →
        Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
          Filter.atTop = 0 := Iff.rfl

/-- A parameter tuple `(ω₀, g, h, γ, r, φ)` is **globally mean-square stable** if **every**
solution `(x₁, x₂)` of `IsCoupledOscillatorSol ω₀ g h γ r φ` is phase-space bounded on `[0, ∞)`
and satisfies `T⁻¹ ∫_0^T (x₁(t)² + x₂(t)²) dt → 0` as `T → +∞`. -/
@[expose, nolint defsWithUnderscore]
def IsGloballyMeanSqStable (ω₀ g h γ r φ : ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ → ℝ,
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
    (∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) ∧
    Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop (𝓝 0)

/-- Definitional formula for `IsGloballyMeanSqStable`. -/
theorem isGloballyMeanSqStable_def (ω₀ g h γ r φ : ℝ) :
    IsGloballyMeanSqStable ω₀ g h γ r φ =
      (∀ x₁ x₂ : ℝ → ℝ,
        IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
        (∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M) ∧
        Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
          Filter.atTop (𝓝 0)) := rfl

/-- A parameter tuple `(ω₀, g, h, γ, r, φ)` **has an unbounded oscillator trajectory** if there
exists a solution `(x₁, x₂)` whose squared amplitude `x₁(t)² + x₂(t)²` is unbounded on `[0, ∞)`. -/
@[expose, nolint defsWithUnderscore]
def HasUnboundedOscillatorTrajectory (ω₀ g h γ r φ : ℝ) : Prop :=
  ∃ x₁ x₂ : ℝ → ℝ,
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ∧
    ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < x₁ t ^ 2 + x₂ t ^ 2

/-- Definitional formula for `HasUnboundedOscillatorTrajectory`. -/
theorem hasUnboundedOscillatorTrajectory_def (ω₀ g h γ r φ : ℝ) :
    HasUnboundedOscillatorTrajectory ω₀ g h γ r φ =
      (∃ x₁ x₂ : ℝ → ℝ,
        IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ∧
        ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < x₁ t ^ 2 + x₂ t ^ 2) := rfl

/-- Characterization of `HasUnboundedOscillatorTrajectory`. -/
@[simp, grind =] theorem hasUnboundedOscillatorTrajectory_iff {ω₀ g h γ r φ : ℝ} :
    HasUnboundedOscillatorTrajectory ω₀ g h γ r φ ↔
      ∃ x₁ x₂ : ℝ → ℝ,
        IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ∧
        ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < x₁ t ^ 2 + x₂ t ^ 2 := Iff.rfl

/-- **Dichotomy / Incompatibility**: if the system admits an unbounded trajectory, then not all
solutions have uniformly bounded squared amplitude on `[0, ∞)`. -/
theorem not_forall_bounded_of_hasUnboundedOscillatorTrajectory {ω₀ g h γ r φ : ℝ}
    (hunb : HasUnboundedOscillatorTrajectory ω₀ g h γ r φ) :
    ¬ ∀ x₁ x₂ : ℝ → ℝ,
      IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
      ∃ M : ℝ, ∀ t ≥ 0, x₁ t ^ 2 + x₂ t ^ 2 ≤ M := by
  intro hall
  obtain ⟨x₁, x₂, hsol, hgrowth⟩ := hunb
  obtain ⟨M, hM⟩ := hall x₁ x₂ hsol
  obtain ⟨t, ht, hgt⟩ := hgrowth M
  exact not_lt_of_ge (hM t ht) hgt

/-- **Phase-space boundedness incompatibility**: an unbounded trajectory also precludes all
solutions from being bounded in `(x₁, x₂, deriv x₁, deriv x₂)` on `[0, ∞)`. -/
theorem not_forall_phase_bounded_of_hasUnboundedOscillatorTrajectory {ω₀ g h γ r φ : ℝ}
    (hunb : HasUnboundedOscillatorTrajectory ω₀ g h γ r φ) :
    ¬ ∀ x₁ x₂ : ℝ → ℝ,
      IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ →
      ∃ M : ℝ, ∀ t ≥ 0, |x₁ t| ≤ M ∧ |x₂ t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv x₂ t| ≤ M := by
  intro hall
  refine not_forall_bounded_of_hasUnboundedOscillatorTrajectory hunb fun x₁ x₂ hsol ↦ ?_
  obtain ⟨M, hM⟩ := hall x₁ x₂ hsol
  refine ⟨2 * M ^ 2, fun t ht ↦ ?_⟩
  have hm := hM t ht
  nlinarith [sq_abs (x₁ t), sq_abs (x₂ t), abs_nonneg (x₁ t), abs_nonneg (x₂ t)]

/-- Global mean-square stability implies `IsAsymptoticallyMeanSqZero`. -/
theorem isAsymptoticallyMeanSqZero_of_isGloballyMeanSqStable {ω₀ g h γ r φ : ℝ}
    (hstab : IsGloballyMeanSqStable ω₀ g h γ r φ) :
    IsAsymptoticallyMeanSqZero ω₀ g h γ r φ := by
  intro x₁ x₂ hsol _
  exact (hstab x₁ x₂ hsol).2.limsup_eq

/-- Global mean-square stability rules out any unbounded trajectory. -/
theorem not_hasUnboundedOscillatorTrajectory_of_isGloballyMeanSqStable {ω₀ g h γ r φ : ℝ}
    (hstab : IsGloballyMeanSqStable ω₀ g h γ r φ) :
    ¬ HasUnboundedOscillatorTrajectory ω₀ g h γ r φ :=
  fun hunb ↦ not_forall_phase_bounded_of_hasUnboundedOscillatorTrajectory hunb
    fun x₁ x₂ hsol ↦ (hstab x₁ x₂ hsol).1

/-- **SOS `U = 0` Stability Certificate Soundness**: any equality SOS certificate at upper bound
`U = 0` implies `IsAsymptoticallyMeanSqZero ω₀ g h γ r φ`. -/
theorem isAsymptoticallyMeanSqZero_of_isEqualitySOSCert {ω₀ g h γ r φ : ℝ}
    {V S : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly circleConstraintPoly6 0 V S) :
    IsAsymptoticallyMeanSqZero ω₀ g h γ r φ := by
  intro x₁ x₂ hsol hbox
  have hle := limsup_timeAvg_le_of_isEqualitySOSCert hcert hsol hbox
  have hge : 0 ≤ Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
      Filter.atTop := by
    obtain ⟨M, hM⟩ := hbox
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2)) := by
      refine ⟨2 * M ^ 2, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩
      have hT0 : 0 < T := by linarith
      have hx_cont : ContinuousOn (fun t ↦ x₁ t ^ 2 + x₂ t ^ 2) (Set.uIcc 0 T) := by
        obtain ⟨y₁, y₂, hy⟩ := isCoupledOscillatorSol_iff.mp hsol
        exact (((continuous_iff_continuousAt.mpr fun t ↦ (hy t).1.continuousAt).pow 2).add
          ((continuous_iff_continuousAt.mpr fun t ↦ (hy t).2.1.continuousAt).pow 2)).continuousOn
      have hint := intervalIntegral.integral_mono_on hT0.le hx_cont.intervalIntegrable
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := 2 * M ^ 2)) fun t ht ↦ by
        have hm := hM t ht.1
        nlinarith [sq_abs (x₁ t), sq_abs (x₂ t), abs_nonneg (x₁ t), abs_nonneg (x₂ t)]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT0.le)).trans_eq
        (by field_simp [hT0.ne'])
    refine Filter.le_limsup_of_frequently_le
      ((Filter.eventually_ge_atTop (1 : ℝ)).frequently.mono fun T hT ↦ ?_) hbdd
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity)
  exact le_antisymm hle hge

/-- **Coercive Lyapunov-SOS Global Stability Theorem**: any `U = 0` equality SOS certificate whose
auxiliary polynomial `V` is coercive in `(x₁, x₂, y₁, y₂)` on the unit circle `x₃² + x₄² = 1`
certifies `IsGloballyMeanSqStable ω₀ g h γ r φ` (hence every trajectory is phase-space bounded,
has `T⁻¹ ∫_0^T (x₁² + x₂²) → 0`, and no blow-up can occur). -/
theorem isGloballyMeanSqStable_of_isEqualitySOSCert_coercive {ω₀ g h γ r φ : ℝ}
    {V S : MvPolynomial (Fin 6) ℝ}
    (hcert : Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase ω₀ g h γ r φ)
      meanSqAmpPoly circleConstraintPoly6 0 V S)
    (hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ z : Fin 6 → ℝ, eval z circleConstraintPoly6 = 0 →
      c * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≤ eval z V) :
    IsGloballyMeanSqStable ω₀ g h γ r φ := by
  obtain ⟨c, hc, hV_low⟩ := hcoerc
  intro x₁ x₂ hsol
  obtain ⟨z, hz_proj, hz_ode, hz4, hz5⟩ := isCoupledOscillatorSol_iff_exists_polyLift.mp hsol
  have hz_phase := (hasDerivAt_coupledOscPolyFieldPhase_zero_phase_iff ω₀ g h γ r φ (z := z)).mp
    ⟨hz_ode, hz4, hz5⟩
  have hdx₁ (t : ℝ) : deriv x₁ t = z t 2 := by
    have hx₁_eq : x₁ = fun s ↦ z s 0 := funext fun s ↦ (hz_proj s).1.symm
    rw [hx₁_eq]
    exact (hz_phase.1 t).1.deriv
  have hdx₂ (t : ℝ) : deriv x₂ t = z t 3 := by
    have hx₂_eq : x₂ = fun s ↦ z s 1 := funext fun s ↦ (hz_proj s).2.symm
    rw [hx₂_eq]
    exact (hz_phase.1 t).2.1.deriv
  have hcirc (t : ℝ) : eval (z t) circleConstraintPoly6 = 0 := by
    rw [eval_circleConstraintPoly6_eq_zero_iff, (hz_phase.2 t).1, (hz_phase.2 t).2]
    exact Real.sin_sq_add_cos_sq (γ * t)
  have hV_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ eval (z s) V)
        (eval (z t) (Dynamics.AuxiliaryFunction.polyLieDeriv
          (coupledOscPolyFieldPhase ω₀ g h γ r φ) V)) t :=
    Dynamics.AuxiliaryFunction.hasDerivAt_mvPolynomial_eval_comp V (hz_ode t)
  have hV_noninc (t : ℝ) :
      eval (z t) (Dynamics.AuxiliaryFunction.polyLieDeriv
        (coupledOscPolyFieldPhase ω₀ g h γ r φ) V) ≤ 0 := by
    have hpt := hcert.eval_add_polyLieDeriv_le (hcirc t)
    have hphi : 0 ≤ eval (z t) meanSqAmpPoly := by
      rw [eval_meanSqAmpPoly]; positivity
    linarith
  have hV_anti : Antitone (fun t ↦ eval (z t) V) :=
    antitone_of_hasDerivAt_nonpos hV_deriv hV_noninc
  have hV_nonneg (t : ℝ) : 0 ≤ eval (z t) V := by
    have hlow := hV_low (z t) (hcirc t)
    have hsq : 0 ≤ c * (z t 0 ^ 2 + z t 1 ^ 2 + z t 2 ^ 2 + z t 3 ^ 2) := by positivity
    linarith
  let M : ℝ := Real.sqrt (eval (z 0) V / c)
  have hM_sq : M ^ 2 = eval (z 0) V / c :=
    Real.sq_sqrt (div_nonneg (hV_nonneg 0) hc.le)
  have hbox : ∃ M' : ℝ,
      ∀ t ≥ 0, |x₁ t| ≤ M' ∧ |x₂ t| ≤ M' ∧ |deriv x₁ t| ≤ M' ∧ |deriv x₂ t| ≤ M' := by
    refine ⟨M, fun t ht ↦ ?_⟩
    have hle : c * (z t 0 ^ 2 + z t 1 ^ 2 + z t 2 ^ 2 + z t 3 ^ 2) ≤ eval (z 0) V :=
      (hV_low (z t) (hcirc t)).trans (hV_anti ht)
    have hdiv : z t 0 ^ 2 + z t 1 ^ 2 + z t 2 ^ 2 + z t 3 ^ 2 ≤ M ^ 2 := by
      rw [hM_sq, le_div_iff₀ hc]
      linarith
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have h0 : |x₁ t| ≤ M := by
      have h0sq : |z t 0| ≤ |M| :=
        sq_le_sq.mp (by nlinarith [sq_nonneg (z t 1), sq_nonneg (z t 2), sq_nonneg (z t 3)])
      rw [← (hz_proj t).1, ← abs_of_nonneg hM0]
      exact h0sq
    have h1 : |x₂ t| ≤ M := by
      have h1sq : |z t 1| ≤ |M| :=
        sq_le_sq.mp (by nlinarith [sq_nonneg (z t 0), sq_nonneg (z t 2), sq_nonneg (z t 3)])
      rw [← (hz_proj t).2, ← abs_of_nonneg hM0]
      exact h1sq
    have h2 : |deriv x₁ t| ≤ M := by
      have h2sq : |z t 2| ≤ |M| :=
        sq_le_sq.mp (by nlinarith [sq_nonneg (z t 0), sq_nonneg (z t 1), sq_nonneg (z t 3)])
      rw [hdx₁ t, ← abs_of_nonneg hM0]
      exact h2sq
    have h3 : |deriv x₂ t| ≤ M := by
      have h3sq : |z t 3| ≤ |M| :=
        sq_le_sq.mp (by nlinarith [sq_nonneg (z t 0), sq_nonneg (z t 1), sq_nonneg (z t 2)])
      rw [hdx₂ t, ← abs_of_nonneg hM0]
      exact h3sq
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨hbox, ?_⟩
  have hupper : Filter.Tendsto (fun T : ℝ ↦ eval (z 0) V / T) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle_ev :
      ∀ᶠ T : ℝ in Filter.atTop,
        0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ∧
          T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤ eval (z 0) V / T := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT0 : 0 < T := by linarith
    have hnonneg : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hT0.le)
        (intervalIntegral.integral_nonneg hT0.le fun t _ ↦ by positivity)
    have htime := timeAvg_le_of_isEqualitySOSCert hcert hsol hT0
    have hz0_eq :
        ![x₁ 0, x₂ 0, deriv x₁ 0, deriv x₂ 0, (0 : ℝ), 1] = z 0 := by
      ext i; fin_cases i
      · exact (hz_proj 0).1.symm
      · exact (hz_proj 0).2.symm
      · exact hdx₁ 0
      · exact hdx₂ 0
      · exact (hz4).symm
      · exact (hz5).symm
    have hzT_eq :
        ![x₁ T, x₂ T, deriv x₁ T, deriv x₂ T, Real.sin (γ * T), Real.cos (γ * T)] = z T := by
      ext i; fin_cases i
      · exact (hz_proj T).1.symm
      · exact (hz_proj T).2.symm
      · exact hdx₁ T
      · exact hdx₂ T
      · exact (hz_phase.2 T).1.symm
      · exact (hz_phase.2 T).2.symm
    rw [hz0_eq, hzT_eq, zero_add] at htime
    have hVT : 0 ≤ eval (z T) V := hV_nonneg T
    have hdiv : (eval (z 0) V - eval (z T) V) / T ≤ eval (z 0) V / T :=
      div_le_div_of_nonneg_right (by linarith) hT0.le
    exact ⟨hnonneg, htime.trans hdiv⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)

private lemma exists_exp_sq_gt (M : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ M < Real.exp t ^ 2 := by
  refine ⟨max 0 (max M 1), le_max_left _ _, ?_⟩
  set t := max 0 (max M 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htM : M ≤ t := (le_max_left M 1).trans (le_max_right 0 _)
  have hexp_gt : M < Real.exp t := by linarith [Real.add_one_le_exp t]
  have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  nlinarith

/-- **Hyperbolic witness separating `IsAsymptoticallyMeanSqZero` from `IsGloballyMeanSqStable`**:
at `(ω₀, g, h, γ, r, φ) = (1, 1, 3, 0, 0, π)`, every phase-space bounded trajectory decays to `0`
(so `IsAsymptoticallyMeanSqZero` holds), yet the unstable anti-phase mode `(0, exp t)` blows up
exponentially (`HasUnboundedOscillatorTrajectory` holds). -/
theorem isAsymptoticallyMeanSqZero_and_hasUnbounded_hyperbolic_witness :
    IsAsymptoticallyMeanSqZero 1 1 3 0 0 Real.pi ∧
      HasUnboundedOscillatorTrajectory 1 1 3 0 0 Real.pi := by
  constructor
  · intro x₁ x₂ hsol hbox
    obtain ⟨M, hM⟩ := hbox
    obtain ⟨y₁, y₂, hy⟩ := isCoupledOscillatorSol_iff.mp hsol
    have hode₁ (t : ℝ) :
        HasDerivAt x₁ (y₁ t) t ∧ HasDerivAt y₁ (-4 * x₁ t - y₁ t) t := by
      have ht := hy t
      have hsin : Real.sin (0 * t + Real.pi / 2) = 1 := by simp
      refine ⟨ht.1, ht.2.2.1.congr_deriv ?_⟩
      rw [hsin]; ring
    have hode₂ (t : ℝ) :
        HasDerivAt x₂ (y₂ t) t ∧ HasDerivAt y₂ (2 * x₂ t - y₂ t) t := by
      have ht := hy t
      have hsin : Real.sin (0 * t - Real.pi / 2) = -1 := by simp
      refine ⟨ht.2.1, ht.2.2.2.congr_deriv ?_⟩
      rw [hsin]; ring
    -- 1) First component `x₁'' + x₁' + 4 x₁ = 0`: `V₁(x₁, y₁) = 4 x₁² + x₁ y₁ + y₁²` gives
    -- `V₁' = -4 x₁² - x₁ y₁ - y₁² ≤ -x₁²`.
    let V₁ : ℝ → ℝ := fun t ↦ 4 * x₁ t ^ 2 + x₁ t * y₁ t + y₁ t ^ 2
    have hV₁_deriv (t : ℝ) : HasDerivAt V₁ (-4 * x₁ t ^ 2 - x₁ t * y₁ t - y₁ t ^ 2) t := by
      have h1 := ((hode₁ t).1.pow 2).const_mul 4
      have h2 := (hode₁ t).1.mul (hode₁ t).2
      have h3 := (hode₁ t).2.pow 2
      have hsum := (h1.add h2).add h3
      refine hsum.congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      ring
    -- 2) Second component `x₂'' + x₂' - 2 x₂ = 0`:
    -- integrating factors yield `x₂(t) = -(c/3) e^{-2t}`.
    let c : ℝ := y₂ 0 - x₂ 0
    have hdiff_c (t : ℝ) : y₂ t - x₂ t = c * Real.exp (-2 * t) := by
      let u : ℝ → ℝ := fun s ↦ Real.exp (2 * s) * (y₂ s - x₂ s)
      have hu_deriv (s : ℝ) : HasDerivAt u 0 s := by
        have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * s)) s := by
          have hmul : HasDerivAt (fun τ ↦ 2 * τ) 2 s := by
            simpa using (hasDerivAt_id s).const_mul 2
          exact (hmul.exp).congr_deriv (by ring)
        have hprod := hexp.mul ((hode₂ s).2.sub (hode₂ s).1)
        refine hprod.congr_deriv ?_
        simp only [Pi.sub_apply]
        ring
      have hu_const : u t = u 0 :=
        is_const_of_deriv_eq_zero (fun s ↦ (hu_deriv s).differentiableAt)
          (fun s ↦ (hu_deriv s).deriv) t 0
      dsimp only [u] at hu_const
      simp only [mul_zero, Real.exp_zero, one_mul] at hu_const
      calc y₂ t - x₂ t
          = Real.exp (-2 * t) * (Real.exp (2 * t) * (y₂ t - x₂ t)) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
        _ = c * Real.exp (-2 * t) := by rw [hu_const]; dsimp only [c]; ring
    have hw_const (t : ℝ) :
        Real.exp (-t) * x₂ t + (c / 3) * Real.exp (-3 * t) = x₂ 0 + c / 3 := by
      let w : ℝ → ℝ := fun s ↦ Real.exp (-s) * x₂ s + (c / 3) * Real.exp (-3 * s)
      have hw_deriv (s : ℝ) : HasDerivAt w 0 s := by
        have hexp1 : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id s).neg.exp
        have hexp3 : HasDerivAt (fun τ ↦ Real.exp (-3 * τ)) (-3 * Real.exp (-3 * s)) s := by
          have hmul : HasDerivAt (fun τ ↦ -3 * τ) (-3) s := by
            simpa using (hasDerivAt_id s).const_mul (-3)
          exact (hmul.exp).congr_deriv (by ring)
        have h1 := hexp1.mul (hode₂ s).1
        have h2 := hexp3.const_mul (c / 3)
        refine (h1.add h2).congr_deriv ?_
        have hlin := hdiff_c s
        have hexp_mul : Real.exp (-s) * Real.exp (-2 * s) = Real.exp (-3 * s) := by
          rw [← Real.exp_add]; ring_nf
        calc -Real.exp (-s) * x₂ s + Real.exp (-s) * y₂ s + c / 3 * (-3 * Real.exp (-3 * s))
            = Real.exp (-s) * (y₂ s - x₂ s) - c * Real.exp (-3 * s) := by ring
          _ = Real.exp (-s) * (c * Real.exp (-2 * s)) - c * Real.exp (-3 * s) := by rw [hlin]
          _ = c * (Real.exp (-s) * Real.exp (-2 * s)) - c * Real.exp (-3 * s) := by ring
          _ = 0 := by rw [hexp_mul]; ring
      have hc0 := is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
        (fun s ↦ (hw_deriv s).deriv) t 0
      dsimp only [w] at hc0
      simpa using hc0
    have hx₂_const0 : x₂ 0 + c / 3 = 0 := by
      have htend_x₂ : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * x₂ t) Filter.atTop (𝓝 0) := by
        have hexp : Filter.Tendsto (fun t : ℝ ↦ M * Real.exp (-t)) Filter.atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.const_mul M)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hexp.neg) hexp ?_ ?_
        · refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
          have hab := abs_le.mp (hM t ht).2.1
          nlinarith [Real.exp_pos (-t)]
        · refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
          have hab := abs_le.mp (hM t ht).2.1
          nlinarith [Real.exp_pos (-t)]
      have htend_e3 :
          Filter.Tendsto (fun t : ℝ ↦ (c / 3) * Real.exp (-3 * t)) Filter.atTop (𝓝 0) := by
        have hneg3 : Filter.Tendsto (fun t : ℝ ↦ -3 * t) Filter.atTop Filter.atBot :=
          tendsto_id.const_mul_atTop_of_neg (by norm_num)
        simpa using (Real.tendsto_exp_atBot.comp hneg3).const_mul (c / 3)
      have htend_sum := htend_x₂.add htend_e3
      rw [add_zero] at htend_sum
      have hconst : (fun t : ℝ ↦ Real.exp (-t) * x₂ t + (c / 3) * Real.exp (-3 * t)) =
          fun _ ↦ x₂ 0 + c / 3 := funext hw_const
      rw [hconst] at htend_sum
      exact (tendsto_nhds_unique htend_sum tendsto_const_nhds).symm
    have hx₂_eq (t : ℝ) : x₂ t = -(c / 3) * Real.exp (-2 * t) := by
      have h0 := hw_const t
      rw [hx₂_const0] at h0
      have h1 : Real.exp (-t) * x₂ t = -(c / 3) * Real.exp (-3 * t) := by linarith
      calc x₂ t = Real.exp t * (Real.exp (-t) * x₂ t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ = Real.exp t * (-(c / 3) * Real.exp (-3 * t)) := by rw [h1]
        _ = -(c / 3) * (Real.exp t * Real.exp (-3 * t)) := by ring
        _ = -(c / 3) * Real.exp (-2 * t) := by rw [← Real.exp_add]; ring_nf
    -- Bound the time average of `x₁² + x₂²` by `(V₁(0) + (c/3)²/4) / T → 0`.
    have hV₁_nonneg (t : ℝ) : 0 ≤ V₁ t := by
      dsimp only [V₁]
      nlinarith [sq_nonneg (2 * x₁ t + y₁ t / 4), sq_nonneg (y₁ t)]
    have hV₁_cont : Continuous (fun t ↦ -4 * x₁ t ^ 2 - x₁ t * y₁ t - y₁ t ^ 2) := by
      have hcx₁ : Continuous x₁ := continuous_iff_continuousAt.mpr fun t ↦ (hode₁ t).1.continuousAt
      have hcy₁ : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hode₁ t).2.continuousAt
      fun_prop
    have hx₁_cont : Continuous (fun t ↦ x₁ t ^ 2) := by
      have hcx₁ : Continuous x₁ := continuous_iff_continuousAt.mpr fun t ↦ (hode₁ t).1.continuousAt
      fun_prop
    have hx₂_cont : Continuous (fun t ↦ x₂ t ^ 2) := by
      have hcx₂ : Continuous x₂ := continuous_iff_continuousAt.mpr fun t ↦ (hode₂ t).1.continuousAt
      fun_prop
    have htend :
        Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2))
          Filter.atTop (𝓝 0) := by
      let B : ℝ := V₁ 0 + (c / 3) ^ 2 / 4
      have hB_tend : Filter.Tendsto (fun T : ℝ ↦ B / T) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hle_ev :
          ∀ᶠ T : ℝ in Filter.atTop,
            0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ∧
              T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤ B / T := by
        refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
        have hT0 : 0 < T := by linarith
        have hnonneg : 0 ≤ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) :=
          mul_nonneg (inv_nonneg.mpr hT0.le)
            (intervalIntegral.integral_nonneg hT0.le fun t _ ↦ by positivity)
        have hftc₁ : ∫ t in (0 : ℝ)..T, (-4 * x₁ t ^ 2 - x₁ t * y₁ t - y₁ t ^ 2) = V₁ T - V₁ 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hV₁_deriv t)
            (hV₁_cont.intervalIntegrable 0 T)
        have hint₁ : ∫ t in (0 : ℝ)..T, x₁ t ^ 2 ≤ V₁ 0 := by
          have hV₁_neg_cont : Continuous (fun t ↦ -(-4 * x₁ t ^ 2 - x₁ t * y₁ t - y₁ t ^ 2)) :=
            hV₁_cont.neg
          have hmono := intervalIntegral.integral_mono_on hT0.le
            (hx₁_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
            (hV₁_neg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 T) fun t _ ↦ by
            nlinarith [sq_nonneg (x₁ t + 2 * y₁ t), sq_nonneg (x₁ t)]
          rw [intervalIntegral.integral_neg, hftc₁] at hmono
          linarith [hV₁_nonneg T]
        have hint₂ : ∫ t in (0 : ℝ)..T, x₂ t ^ 2 ≤ (c / 3) ^ 2 / 4 := by
          have hsq (t : ℝ) : x₂ t ^ 2 = (c / 3) ^ 2 * Real.exp (-4 * t) := by
            rw [hx₂_eq t]
            have hexp : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
              rw [sq, ← Real.exp_add]; ring_nf
            linear_combination (c / 3) ^ 2 * hexp
          simp_rw [hsq, intervalIntegral.integral_const_mul]
          have he4_deriv (t : ℝ) :
              HasDerivAt (fun s ↦ (-1 / 4 : ℝ) * Real.exp (-4 * s)) (Real.exp (-4 * t)) t := by
            have hd := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp.const_mul (-1 / 4 : ℝ)
            refine hd.congr_deriv ?_
            simp only [id_eq]
            ring
          have hftc₂ :
              ∫ t in (0 : ℝ)..T, Real.exp (-4 * t) = (1 - Real.exp (-4 * T)) / 4 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ he4_deriv t)
              (Continuous.intervalIntegrable (by fun_prop) 0 T)]
            simp; ring
          rw [hftc₂]
          nlinarith [Real.exp_pos (-4 * T), sq_nonneg (c / 3)]
        have hadd :
            ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) =
              (∫ t in (0 : ℝ)..T, x₁ t ^ 2) + ∫ t in (0 : ℝ)..T, x₂ t ^ 2 :=
          intervalIntegral.integral_add (hx₁_cont.intervalIntegrable 0 T)
            (hx₂_cont.intervalIntegrable 0 T)
        have htot : ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤ B := by
          dsimp only [B]; linarith
        have hdiv : T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) ≤ B / T := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hT0.le)
        exact ⟨hnonneg, hdiv⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
        (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)
    exact htend.limsup_eq
  · refine ⟨fun _ ↦ 0, Real.exp, ?_, fun M ↦ ?_⟩
    · rw [isCoupledOscillatorSol_iff]
      refine ⟨fun _ ↦ 0, Real.exp, fun t ↦ ?_⟩
      refine ⟨hasDerivAt_const t 0, Real.hasDerivAt_exp t, ?_, ?_⟩
      · simpa using hasDerivAt_const t 0
      · have hsin : Real.sin (0 * t - Real.pi / 2) = -1 := by simp
        have hval :
            -(1 : ℝ) ^ 2 * (1 + 3 * Real.sin (0 * t - Real.pi / 2)) * Real.exp t -
              1 * 1 * Real.exp t - 1 * 0 * 0 = Real.exp t := by
          rw [hsin]; ring
        rw [hval]
        exact Real.hasDerivAt_exp t
    · obtain ⟨t, ht, hgt⟩ := exists_exp_sq_gt M
      exact ⟨t, ht, by simpa using hgt⟩

/-! ### 2. Uniform All-Frequency, All-Phase Quadratic SOS Stability Theorem -/

/-- Certified parametric-driving stability radius `g / (4 * (1 + g + 2 * |r|))` valid uniformly
for all modulation frequencies `γ ∈ ℝ` and phases `φ ∈ ℝ` at `ω₀ = 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dampingCouplingStabilityBound (g r : ℝ) : ℝ :=
  g / (4 * (1 + g + 2 * |r|))

/-- Definitional formula for `dampingCouplingStabilityBound`. -/
theorem dampingCouplingStabilityBound_def (g r : ℝ) :
    dampingCouplingStabilityBound g r = g / (4 * (1 + g + 2 * |r|)) := rfl

/-- Positivity of `dampingCouplingStabilityBound` whenever `0 < g`. -/
theorem dampingCouplingStabilityBound_pos {g : ℝ} (hg : 0 < g) (r : ℝ) :
    0 < dampingCouplingStabilityBound g r := by
  rw [dampingCouplingStabilityBound_def]
  have hden : 0 < 4 * (1 + g + 2 * |r|) := by linarith [abs_nonneg r]
  exact div_pos hg hden

/-- Explicit quadratic auxiliary polynomial `V` for uniform all-frequency, all-phase stability
certification at `ω₀ = 1`, `g > 0`, and `r ∈ ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformQuadAuxV (g r : ℝ) : MvPolynomial (Fin 6) ℝ :=
  C (2 / g + g + r ^ 2 / g) * (X 0 ^ 2 + X 1 ^ 2) +
    C 2 * (X 0 * X 2 + X 1 * X 3) +
    C (2 / g) * (X 2 ^ 2 + X 3 ^ 2) +
    C (2 * r / g) * (X 0 * X 3 - X 1 * X 2)

/-- Definitional formula for `uniformQuadAuxV`. -/
theorem uniformQuadAuxV_def (g r : ℝ) :
    uniformQuadAuxV g r =
      C (2 / g + g + r ^ 2 / g) * (X 0 ^ 2 + X 1 ^ 2) +
        C 2 * (X 0 * X 2 + X 1 * X 3) +
        C (2 / g) * (X 2 ^ 2 + X 3 ^ 2) +
        C (2 * r / g) * (X 0 * X 3 - X 1 * X 2) := rfl

/-- Explicit quadratic $\mathcal{S}$-procedure circle multiplier `S` pairing with
`uniformQuadAuxV`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def uniformQuadCircleS (g h r φ : ℝ) : MvPolynomial (Fin 6) ℝ :=
  -(C ((4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2) * X 0 ^ 2 +
      C ((4 / g ^ 2 + 4) * h ^ 2) * X 1 ^ 2)

/-- Definitional formula for `uniformQuadCircleS`. -/
theorem uniformQuadCircleS_def (g h r φ : ℝ) :
    uniformQuadCircleS g h r φ =
      -(C ((4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2) * X 0 ^ 2 +
          C ((4 / g ^ 2 + 4) * h ^ 2) * X 1 ^ 2) := rfl

private lemma eval_polyLieDeriv_uniformQuadAuxV {g h γ r φ : ℝ} (hg : g ≠ 0) (z : Fin 6 → ℝ) :
    eval z (Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 g h γ r φ)
    (uniformQuadAuxV g r)) =
      -(2 * z 0 ^ 2 + 2 * z 1 ^ 2 + 2 * z 2 ^ 2 + 2 * z 3 ^ 2 +
        h * (Real.cos (φ / 2) * z 4 + Real.sin (φ / 2) * z 5) *
          (2 * z 0 ^ 2 + (4 / g) * z 0 * z 2) +
        h * (Real.cos (φ / 2) * z 4 - Real.sin (φ / 2) * z 5) *
          (2 * z 1 ^ 2 + (4 / g) * z 1 * z 3) -
        (4 * r / g) * h * Real.sin (φ / 2) * z 5 * z 0 * z 1) := by
  rw [uniformQuadAuxV_def]
  simp only [sq, Dynamics.AuxiliaryFunction.polyLieDeriv_add,
    Dynamics.AuxiliaryFunction.polyLieDeriv_sub, Dynamics.AuxiliaryFunction.polyLieDeriv_mul,
    Dynamics.AuxiliaryFunction.polyLieDeriv_C, Dynamics.AuxiliaryFunction.polyLieDeriv_X, map_add,
    map_sub, map_mul, map_zero, eval_C,
    eval_X, eval_coupledOscPolyFieldPhase, Matrix.cons_val]
  field_simp [hg]
  ring

private noncomputable def uniformRemainderSOS (g h r φ : ℝ) : MvPolynomial (Fin 6) ℝ :=
  let α := C (Real.cos (φ / 2))
  let β := C (Real.sin (φ / 2))
  let u₁ := α * X 4 + β * X 5
  let v₁ := β * X 4 - α * X 5
  let u₂ := α * X 4 - β * X 5
  let v₂ := β * X 4 + α * X 5
  let c₀ := 3 / 4 - (4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2
  let c₁ := 1 / 2 - (4 / g ^ 2 + 4) * h ^ 2
  (C (2 / g * h) * X 0 * u₁ + X 2) ^ 2 + (C (2 / g * h) * X 0 * v₁) ^ 2 +
    (C (2 / g * h) * X 1 * u₂ + X 3) ^ 2 + (C (2 / g * h) * X 1 * v₂) ^ 2 +
    (C (2 * h) * X 0 * u₁ + C (1 / 2) * X 0) ^ 2 + (C (2 * h) * X 0 * v₁) ^ 2 +
    (C (2 * h) * X 1 * u₂ + C (1 / 2) * X 1) ^ 2 + (C (2 * h) * X 1 * v₂) ^ 2 +
    (C (4 * r / g * h * Real.sin (φ / 2)) * X 5 * X 0 - C (1 / 2) * X 1) ^ 2 +
    (C (4 * r / g * h * Real.sin (φ / 2)) * X 4 * X 0) ^ 2 +
    (C (Real.sqrt c₀) * X 0) ^ 2 + (C (Real.sqrt c₁) * X 1) ^ 2 + X 2 ^ 2 + X 3 ^ 2

private lemma isSumSq_sq (p : MvPolynomial (Fin 6) ℝ) : IsSumSq (p ^ 2) :=
  (IsSquare.sq p).isSumSq

private lemma isSumSq_uniformRemainderSOS (g h r φ : ℝ) :
    IsSumSq (uniformRemainderSOS g h r φ) := by
  dsimp only [uniformRemainderSOS]
  exact (((((((((((((isSumSq_sq _).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)

private lemma uniform_coeff_nonneg {g h r φ : ℝ} (hg : 0 < g)
    (hh : |h| ≤ dampingCouplingStabilityBound g r) :
    0 ≤ 3 / 4 - (4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2 ∧
      0 ≤ 1 / 2 - (4 / g ^ 2 + 4) * h ^ 2 := by
  have hden : 0 < 4 * (1 + g + 2 * |r|) := by linarith [abs_nonneg r]
  have habs_sq : h ^ 2 ≤ (g / (4 * (1 + g + 2 * |r|))) ^ 2 := by
    rw [← sq_abs h]
    exact sq_le_sq.mpr
      (by rw [abs_of_pos (div_pos hg hden), abs_of_nonneg (abs_nonneg h)]; exact hh)
  have hden_sq : 1 + g ^ 2 + 4 * r ^ 2 ≤ (1 + g + 2 * |r|) ^ 2 := by
    have : (1 + g + 2 * |r|) ^ 2 =
        1 + g ^ 2 + 4 * r ^ 2 + 2 * g + 4 * |r| + 4 * g * |r| := by
      have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
      nlinarith [hr2]
    nlinarith [abs_nonneg r]
  have hpos_coeff : 0 ≤ 4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2 := by positivity
  have hsin_le : Real.sin (φ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (φ / 2)
  have hbound0 :
      (4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2 ≤ 1 / 4 := by
    have h1 : 4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2 ≤
        4 * (1 + g ^ 2 + 4 * r ^ 2) / g ^ 2 := by
      have : 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2 ≤ 16 * r ^ 2 * 1 / g ^ 2 := by
        gcongr
      linarith [show (4 * (1 + g ^ 2 + 4 * r ^ 2)) / g ^ 2 =
        4 / g ^ 2 + 4 + 16 * r ^ 2 * 1 / g ^ 2 by field_simp [hg.ne']; ring]
    calc (4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2
        ≤ (4 * (1 + g ^ 2 + 4 * r ^ 2) / g ^ 2) * (g / (4 * (1 + g + 2 * |r|))) ^ 2 :=
          mul_le_mul h1 habs_sq (sq_nonneg h) (by positivity)
      _ = (1 + g ^ 2 + 4 * r ^ 2) / (4 * (1 + g + 2 * |r|) ^ 2) := by
          field_simp [hg.ne', hden.ne']
      _ ≤ (1 + g + 2 * |r|) ^ 2 / (4 * (1 + g + 2 * |r|) ^ 2) := by
          gcongr
      _ = 1 / 4 := by
          have : (1 + g + 2 * |r|) ^ 2 ≠ 0 := by positivity
          field_simp [this]
  have hbound1 :
      (4 / g ^ 2 + 4) * h ^ 2 ≤
        (4 / g ^ 2 + 4 + 16 * r ^ 2 * Real.sin (φ / 2) ^ 2 / g ^ 2) * h ^ 2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg h)
  exact ⟨by linarith, by linarith [hbound1.trans hbound0]⟩

/-- **Uniform All-Frequency, All-Phase Quadratic SOS Stability Theorem**: at `ω₀ = 1`, for every
damping `g > 0`, coupling `r ∈ ℝ`, modulation frequency `γ ∈ ℝ`, and phase `φ ∈ ℝ`, whenever
`|h| ≤ g / (4 * (1 + g + 2 * |r|))`, `(uniformQuadAuxV g r, uniformQuadCircleS g h r φ)` is a
valid `Dynamics.AuxiliaryFunction.IsEqualitySOSCert` certifying `U = 0`. -/
theorem isEqualitySOSCert_uniform_all_freq_all_phase {g h : ℝ} (hg : 0 < g) (γ r φ : ℝ)
    (hh : |h| ≤ dampingCouplingStabilityBound g r) :
    Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase 1 g h γ r φ)
      meanSqAmpPoly circleConstraintPoly6 0 (uniformQuadAuxV g r) (uniformQuadCircleS g h r φ) := by
  rw [Dynamics.AuxiliaryFunction.isEqualitySOSCert_iff]
  obtain ⟨hc₀, hc₁⟩ := uniform_coeff_nonneg (φ := φ) hg hh
  have hid : C (0 : ℝ) - meanSqAmpPoly -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 g h γ r φ)
      (uniformQuadAuxV g r) +
        uniformQuadCircleS g h r φ * circleConstraintPoly6 = uniformRemainderSOS g h r φ := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, eval_C, eval_meanSqAmpPoly,
      eval_circleConstraintPoly6, uniformQuadCircleS_def, uniformRemainderSOS, eval_X]
    rw [eval_polyLieDeriv_uniformQuadAuxV hg.ne']
    have hrt₀ := Real.sq_sqrt hc₀
    have hrt₁ := Real.sq_sqrt hc₁
    simp only [mul_pow]
    rw [hrt₀, hrt₁]
    field_simp [hg.ne']
    ring_nf
    rw [Real.cos_sq' (φ * (1 / 2))]
    ring
  rw [hid]
  exact isSumSq_uniformRemainderSOS g h r φ

/-- **Asymptotic Mean-Square Stability Corollary**: under the hypotheses of
`isEqualitySOSCert_uniform_all_freq_all_phase`, every phase-space bounded trajectory has
asymptotic mean-squared amplitude `0`, uniformly in `γ` and `φ`. -/
theorem isAsymptoticallyMeanSqZero_uniform_all_freq_all_phase {g h : ℝ} (hg : 0 < g) (γ r φ : ℝ)
    (hh : |h| ≤ dampingCouplingStabilityBound g r) :
    IsAsymptoticallyMeanSqZero 1 g h γ r φ :=
  isAsymptoticallyMeanSqZero_of_isEqualitySOSCert
    (isEqualitySOSCert_uniform_all_freq_all_phase hg γ r φ hh)

/-- **Uniform coercivity of `uniformQuadAuxV`**: for any `g > 0` and `r ∈ ℝ`,
`1 / (2 * g * (1 + g²)) * (z₀² + z₁² + z₂² + z₃²) ≤ eval z (uniformQuadAuxV g r)`
everywhere on `ℝ⁶`. -/
theorem uniformQuadAuxV_coercive {g : ℝ} (hg : 0 < g) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Fin 6 → ℝ, eval z circleConstraintPoly6 = 0 →
      c * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≤ eval z (uniformQuadAuxV g r) := by
  refine ⟨1 / (2 * g * (1 + g ^ 2)), by positivity, fun z _ ↦ ?_⟩
  have hden : 0 < 2 * g * (1 + g ^ 2) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, one_mul, uniformQuadAuxV_def]
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  have hid :
      eval z (C (2 / g + g + r ^ 2 / g) * (X 0 ^ 2 + X 1 ^ 2) + C 2 * (X 0 * X 2 + X 1 * X 3) +
          C (2 / g) * (X 2 ^ 2 + X 3 ^ 2) + C (2 * r / g) * (X 0 * X 3 - X 1 * X 2)) *
          (2 * g * (1 + g ^ 2)) - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) =
        2 * (1 + g ^ 2) * ((r * z 0 + z 3) ^ 2 + (r * z 1 - z 2) ^ 2) +
          ((z 2 + 2 * g * z 0) ^ 2 + 2 * g ^ 2 * (z 2 + g * z 0) ^ 2 + (3 + 2 * g ^ 2) * z 0 ^ 2) +
          ((z 3 + 2 * g * z 1) ^ 2 +
            2 * g ^ 2 * (z 3 + g * z 1) ^ 2 + (3 + 2 * g ^ 2) * z 1 ^ 2) := by
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
    field_simp [hg.ne']
    ring
  have hpos :
      0 ≤ 2 * (1 + g ^ 2) * ((r * z 0 + z 3) ^ 2 + (r * z 1 - z 2) ^ 2) +
        ((z 2 + 2 * g * z 0) ^ 2 + 2 * g ^ 2 * (z 2 + g * z 0) ^ 2 + (3 + 2 * g ^ 2) * z 0 ^ 2) +
        ((z 3 + 2 * g * z 1) ^ 2 +
          2 * g ^ 2 * (z 3 + g * z 1) ^ 2 + (3 + 2 * g ^ 2) * z 1 ^ 2) := by
    positivity
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X] at hid
  linarith

/-- **Uniform All-Frequency, All-Phase Global Mean-Square Stability Theorem**: at `ω₀ = 1`, for
every `g > 0`, `r, γ, φ ∈ ℝ`, and `|h| ≤ dampingCouplingStabilityBound g r`, **every** solution of
Eq. (11) is phase-space bounded on `[0, ∞)` and satisfies `T⁻¹ ∫_0^T (x₁² + x₂²) → 0`. -/
theorem isGloballyMeanSqStable_uniform_all_freq_all_phase {g h : ℝ} (hg : 0 < g) (γ r φ : ℝ)
    (hh : |h| ≤ dampingCouplingStabilityBound g r) :
    IsGloballyMeanSqStable 1 g h γ r φ :=
  isGloballyMeanSqStable_of_isEqualitySOSCert_coercive
    (isEqualitySOSCert_uniform_all_freq_all_phase hg γ r φ hh)
    (uniformQuadAuxV_coercive hg r)

/-- **Uniform Absence of Unbounded Trajectories**: under the hypotheses of
`isGloballyMeanSqStable_uniform_all_freq_all_phase`, no unbounded trajectory can exist. -/
theorem not_hasUnboundedOscillatorTrajectory_uniform_all_freq_all_phase {g h : ℝ} (hg : 0 < g)
    (γ r φ : ℝ) (hh : |h| ≤ dampingCouplingStabilityBound g r) :
    ¬ HasUnboundedOscillatorTrajectory 1 g h γ r φ :=
  not_hasUnboundedOscillatorTrajectory_of_isGloballyMeanSqStable
    (isGloballyMeanSqStable_uniform_all_freq_all_phase hg γ r φ hh)

/-! ### 3. Instability Witnesses, Fig. 2–3 Test Points, and Energy-Transfer Asymmetry -/

/-- **Anti-phase unboundedness witness (`h = -2`, `φ = π`)**: at `(ω₀, g, h, γ, r, φ) =
(1, 0, -2, 0, 0, π)`, the trajectory `(x₁(t), x₂(t)) = (exp t, 0)` solves the coupled oscillator
system and blows up exponentially. -/
theorem hasUnboundedOscillatorTrajectory_antiPhase_neg :
    HasUnboundedOscillatorTrajectory 1 0 (-2) 0 0 Real.pi := by
  refine ⟨Real.exp, 0, ⟨Real.exp, 0, fun t ↦ ?_⟩, fun M ↦ ?_⟩
  · simp only [zero_mul, zero_add, sub_zero, Real.sin_pi_div_two, Pi.zero_apply,
      mul_zero, add_zero]
    exact ⟨Real.hasDerivAt_exp t, hasDerivAt_const t 0,
      (Real.hasDerivAt_exp t).congr_deriv (by ring),
      (hasDerivAt_const t 0).congr_deriv (by ring)⟩
  · obtain ⟨t, ht, hgt⟩ := exists_exp_sq_gt M
    refine ⟨t, ht, ?_⟩
    simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] using hgt

/-- **Anti-phase unboundedness witness (`h = 2`, `φ = π`)**: at `(ω₀, g, h, γ, r, φ) =
(1, 0, 2, 0, 0, π)`, the second component `(x₁(t), x₂(t)) = (0, exp t)` solves the coupled
oscillator system and blows up exponentially. -/
theorem hasUnboundedOscillatorTrajectory_antiPhase_pos :
    HasUnboundedOscillatorTrajectory 1 0 2 0 0 Real.pi := by
  refine ⟨0, Real.exp, ⟨0, Real.exp, fun t ↦ ?_⟩, fun M ↦ ?_⟩
  · have hsin : Real.sin (0 * t - Real.pi / 2) = -1 := by
      rw [zero_mul, zero_sub, Real.sin_neg, Real.sin_pi_div_two]
    simp only [hsin, Pi.zero_apply, mul_zero, sub_zero]
    exact ⟨hasDerivAt_const t 0, Real.hasDerivAt_exp t,
      (hasDerivAt_const t 0).congr_deriv (by ring),
      (Real.hasDerivAt_exp t).congr_deriv (by ring)⟩
  · obtain ⟨t, ht, hgt⟩ := exists_exp_sq_gt M
    refine ⟨t, ht, ?_⟩
    simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] using hgt

/-- **Damped anti-phase instability witness**: for any damping `g : ℝ`, at `h = 2 + g` and
`(ω₀, γ, r, φ) = (1, 0, 0, π)`, `(0, exp t)` is an unbounded trajectory, showing that sufficiently
large parametric driving overcomes linear damping. -/
theorem hasUnboundedOscillatorTrajectory_damped_antiPhase (g : ℝ) :
    HasUnboundedOscillatorTrajectory 1 g (2 + g) 0 0 Real.pi := by
  refine ⟨0, Real.exp, ⟨0, Real.exp, fun t ↦ ?_⟩, fun M ↦ ?_⟩
  · have hsin : Real.sin (0 * t - Real.pi / 2) = -1 := by
      rw [zero_mul, zero_sub, Real.sin_neg, Real.sin_pi_div_two]
    simp only [hsin, Pi.zero_apply, mul_zero, sub_zero]
    exact ⟨hasDerivAt_const t 0, Real.hasDerivAt_exp t,
      (hasDerivAt_const t 0).congr_deriv (by ring),
      (Real.hasDerivAt_exp t).congr_deriv (by ring)⟩
  · obtain ⟨t, ht, hgt⟩ := exists_exp_sq_gt M
    refine ⟨t, ht, ?_⟩
    simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] using hgt

/-- The four `(γ, h)` direct numerical simulation test points examined in Figs. 2–3
(`template.tex`, line 346): `(-1.13, 0.650)`, `(-1.00, 0.650)`, `(-0.660, 0.390)`, and
`(-0.660, 0.490)`. -/
@[expose, nolint defsWithUnderscore]
def fig2TestPoints : Fin 4 → ℝ × ℝ :=
  ![(-1.13, 0.650), (-1.00, 0.650), (-0.660, 0.390), (-0.660, 0.490)]

/-- Definitional formula for `fig2TestPoints`. -/
theorem fig2TestPoints_def :
    fig2TestPoints = ![(-1.13, 0.650), (-1.00, 0.650), (-0.660, 0.390), (-0.660, 0.490)] := rfl

/-- All four Fig. 2–3 test points lie in the focus frequency band `γ ∈ [-1.5, 1.5]` with
positive parametric driving amplitude `0 < h`. -/
theorem fig2TestPoints_mem_band (i : Fin 4) :
    (fig2TestPoints i).1 ∈ Set.Icc (-1.5 : ℝ) 1.5 ∧ 0 < (fig2TestPoints i).2 := by
  fin_cases i <;> simp only [fig2TestPoints_def, Set.mem_Icc] <;> constructor <;> norm_num

/-- Individual mechanical energy `(y₁(t)² + ω₀² x₁(t)²) / 2` of the first oscillator. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oscillatorEnergy₁ (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2

/-- Definitional formula for `oscillatorEnergy₁`. -/
theorem oscillatorEnergy₁_def (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) :
    oscillatorEnergy₁ ω₀ x₁ y₁ = fun t ↦ (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2 := rfl

/-- Pointwise evaluation of `oscillatorEnergy₁`. -/
@[simp, grind =] theorem oscillatorEnergy₁_apply (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) (t : ℝ) :
    oscillatorEnergy₁ ω₀ x₁ y₁ t = (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2 := rfl

/-- Individual mechanical energy `(y₂(t)² + ω₀² x₂(t)²) / 2` of the second oscillator. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oscillatorEnergy₂ (ω₀ : ℝ) (x₂ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y₂ t ^ 2 + ω₀ ^ 2 * x₂ t ^ 2) / 2

/-- Definitional formula for `oscillatorEnergy₂`. -/
theorem oscillatorEnergy₂_def (ω₀ : ℝ) (x₂ y₂ : ℝ → ℝ) :
    oscillatorEnergy₂ ω₀ x₂ y₂ = fun t ↦ (y₂ t ^ 2 + ω₀ ^ 2 * x₂ t ^ 2) / 2 := rfl

/-- Pointwise evaluation of `oscillatorEnergy₂`. -/
@[simp, grind =] theorem oscillatorEnergy₂_apply (ω₀ : ℝ) (x₂ y₂ : ℝ → ℝ) (t : ℝ) :
    oscillatorEnergy₂ ω₀ x₂ y₂ t = (y₂ t ^ 2 + ω₀ ^ 2 * x₂ t ^ 2) / 2 := rfl

/-- The individual oscillator energies sum to the total mechanical energy `coupledOscEnergy`. -/
theorem oscillatorEnergy₁_add_oscillatorEnergy₂ (ω₀ : ℝ) (x₁ x₂ y₁ y₂ : ℝ → ℝ) (t : ℝ) :
    oscillatorEnergy₁ ω₀ x₁ y₁ t + oscillatorEnergy₂ ω₀ x₂ y₂ t =
      coupledOscEnergy ω₀ x₁ x₂ y₁ y₂ t := by
  simp only [oscillatorEnergy₁_apply, oscillatorEnergy₂_apply, coupledOscEnergy_apply]
  ring

/-- **Oscillator Energy-Transfer Asymmetry Identity** (`template.tex`, line 343): along any
solution of Eq. (11), the energy difference `E₁ - E₂` satisfies
`(E₁ - E₂)' = -ω₀ g (y₁² - y₂²) + 2 ω₀ r y₁ y₂`
`- ω₀² h (sin(γ t + φ/2) x₁ y₁ - sin(γ t - φ/2) x₂ y₂)`,
exhibiting the asymmetric `+2 ω₀ r y₁ y₂` energy flux from `x₂` into `x₁`. -/
theorem hasDerivAt_oscillatorEnergy_sub {ω₀ g h γ r φ : ℝ} {x₁ x₂ y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ (y₁ t) t) (hx₂ : HasDerivAt x₂ (y₂ t) t)
    (hy₁ : HasDerivAt y₁ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ t -
      ω₀ * g * y₁ t + ω₀ * r * y₂ t) t)
    (hy₂ : HasDerivAt y₂ (-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ t -
      ω₀ * g * y₂ t - ω₀ * r * y₁ t) t) :
    HasDerivAt (fun s ↦ oscillatorEnergy₁ ω₀ x₁ y₁ s - oscillatorEnergy₂ ω₀ x₂ y₂ s)
      (-ω₀ * g * (y₁ t ^ 2 - y₂ t ^ 2) + 2 * ω₀ * r * y₁ t * y₂ t -
        ω₀ ^ 2 * h * (Real.sin (γ * t + φ / 2) * x₁ t * y₁ t -
          Real.sin (γ * t - φ / 2) * x₂ t * y₂ t)) t := by
  have hd₁ := ((hy₁.pow 2).add ((hx₁.pow 2).const_mul (ω₀ ^ 2))).div_const 2
  have hd₂ := ((hy₂.pow 2).add ((hx₂.pow 2).const_mul (ω₀ ^ 2))).div_const 2
  refine (hd₁.sub hd₂).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-! ### 4. Coupling Sign Symmetry and Damping Parameter Scaling (Section 5.3) -/

/-- **Coupling sign symmetry for asymptotic stability** (`template.tex`, line 350): negating
the coupling parameter `r ↦ -r` preserves `IsAsymptoticallyMeanSqZero` for arbitrary phase `φ`. -/
theorem isAsymptoticallyMeanSqZero_neg_coupling_iff (ω₀ g h γ r φ : ℝ) :
    IsAsymptoticallyMeanSqZero ω₀ g h γ (-r) φ ↔ IsAsymptoticallyMeanSqZero ω₀ g h γ r φ := by
  have half : ∀ r₀ : ℝ,
      IsAsymptoticallyMeanSqZero ω₀ g h γ r₀ φ →
      IsAsymptoticallyMeanSqZero ω₀ g h γ (-r₀) φ := by
    intro r₀ hzero x₁ x₂ hsol hbox
    have hsol' : IsCoupledOscillatorSol ω₀ g h γ r₀ φ x₁ (-x₂) :=
      (isCoupledOscillatorSol_neg_coupling_snd_neg (x₂ := -x₂)).mp
        (by simpa only [neg_neg] using hsol)
    obtain ⟨y₁, y₂, hy⟩ := isCoupledOscillatorSol_iff.mp hsol
    obtain ⟨M, hM⟩ := hbox
    have hbox' : ∃ M : ℝ, ∀ t ≥ 0,
        |x₁ t| ≤ M ∧ |(-x₂) t| ≤ M ∧ |deriv x₁ t| ≤ M ∧ |deriv (-x₂) t| ≤ M := by
      refine ⟨M, fun t ht ↦ ?_⟩
      have hm := hM t ht
      have hderiv : deriv (-x₂) t = -deriv x₂ t := by
        rw [(hy t).2.1.neg.deriv, (hy t).2.1.deriv]
      simp only [Pi.neg_apply, abs_neg, hderiv]
      exact hm
    have hlim := hzero x₁ (-x₂) hsol' hbox'
    have heq : (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + (-x₂) t ^ 2)) =
        fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2) := by
      ext T; congr 2; ext t; simp only [Pi.neg_apply, neg_sq]
    rwa [← heq]
  exact ⟨fun hneg ↦ by simpa only [neg_neg] using half (-r) hneg, half r⟩

/-- **Zero-phase swap specialization of coupling sign symmetry**: at `φ = 0`, `r ↦ -r` swaps
`(x₁, x₂)` and leaves `IsAsymptoticallyMeanSqZero` invariant. -/
theorem isAsymptoticallyMeanSqZero_neg_coupling_zero_phase_iff (ω₀ g h γ r : ℝ) :
    IsAsymptoticallyMeanSqZero ω₀ g h γ (-r) 0 ↔ IsAsymptoticallyMeanSqZero ω₀ g h γ r 0 :=
  isAsymptoticallyMeanSqZero_neg_coupling_iff ω₀ g h γ r 0

/-- **Coupling sign symmetry for unbounded trajectories**: negating `r ↦ -r` preserves
`HasUnboundedOscillatorTrajectory` for arbitrary phase `φ` (and by swapping `(x₁, x₂)` at
`φ = 0`). -/
theorem hasUnboundedOscillatorTrajectory_neg_coupling_iff (ω₀ g h γ r φ : ℝ) :
    HasUnboundedOscillatorTrajectory ω₀ g h γ (-r) φ ↔
      HasUnboundedOscillatorTrajectory ω₀ g h γ r φ := by
  have half : ∀ r₀ : ℝ,
      HasUnboundedOscillatorTrajectory ω₀ g h γ r₀ φ →
      HasUnboundedOscillatorTrajectory ω₀ g h γ (-r₀) φ := by
    intro r₀ ⟨x₁, x₂, hsol, hgrowth⟩
    refine ⟨x₁, -x₂, isCoupledOscillatorSol_neg_coupling_snd_neg.mpr hsol, fun M ↦ ?_⟩
    obtain ⟨t, ht, hgt⟩ := hgrowth M
    refine ⟨t, ht, ?_⟩
    simpa only [Pi.neg_apply, neg_sq] using hgt
  exact ⟨fun hneg ↦ by simpa only [neg_neg] using half (-r) hneg, half r⟩

/-- Damping stability bound `g / (2 * (1 + g))` (`template.tex`, line 359). -/
@[expose, nolint defsWithUnderscore]
noncomputable def dampingStabilityBound (g : ℝ) : ℝ := g / (2 * (1 + g))

/-- Definitional formula for `dampingStabilityBound`. -/
theorem dampingStabilityBound_def (g : ℝ) : dampingStabilityBound g = g / (2 * (1 + g)) := rfl

/-- Explicit quadratic $\mathcal{S}$-procedure circle multiplier `S` certifying
`dampingStabilityBound g = g / (2 * (1 + g))` uniformly in `γ, r ∈ ℝ` at zero phase `φ = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def zeroPhaseQuadCircleS (g h : ℝ) : MvPolynomial (Fin 6) ℝ :=
  -(C ((4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2) * (X 0 ^ 2 + X 1 ^ 2))

/-- Definitional formula for `zeroPhaseQuadCircleS`. -/
theorem zeroPhaseQuadCircleS_def (g h : ℝ) :
    zeroPhaseQuadCircleS g h =
      -(C ((4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) := rfl

private noncomputable def zeroPhaseRemainderSOS (g h : ℝ) : MvPolynomial (Fin 6) ℝ :=
  let c := dampingStabilityBound g
  let α := (4 / g ^ 2 + 1 / c) * h ^ 2
  let c₀ := 1 - c - α
  (C (2 / g * h) * X 0 * X 4 + X 2) ^ 2 + (C (2 / g * h) * X 0 * X 5) ^ 2 +
    (C (2 / g * h) * X 1 * X 4 + X 3) ^ 2 + (C (2 / g * h) * X 1 * X 5) ^ 2 +
    (C (Real.sqrt c) * X 0 + C (h / Real.sqrt c) * X 0 * X 4) ^ 2 +
    (C (h / Real.sqrt c) * X 0 * X 5) ^ 2 +
    (C (Real.sqrt c) * X 1 + C (h / Real.sqrt c) * X 1 * X 4) ^ 2 +
    (C (h / Real.sqrt c) * X 1 * X 5) ^ 2 +
    (C (Real.sqrt c₀) * X 0) ^ 2 + (C (Real.sqrt c₀) * X 1) ^ 2 + X 2 ^ 2 + X 3 ^ 2

private lemma isSumSq_zeroPhaseRemainderSOS (g h : ℝ) :
    IsSumSq (zeroPhaseRemainderSOS g h) := by
  dsimp only [zeroPhaseRemainderSOS]
  exact (((((((((((isSumSq_sq _).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add (isSumSq_sq _)).add
    (isSumSq_sq _)

private lemma zeroPhase_coeff_nonneg {g h : ℝ} (hg : 0 < g)
    (hh : |h| ≤ dampingStabilityBound g) :
    0 < dampingStabilityBound g ∧
      0 ≤ 1 - dampingStabilityBound g -
        (4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2 := by
  have hden : 0 < 2 * (1 + g) := by linarith
  have hc_pos : 0 < dampingStabilityBound g := div_pos hg hden
  refine ⟨hc_pos, ?_⟩
  have habs_sq : h ^ 2 ≤ dampingStabilityBound g ^ 2 := by
    rw [← sq_abs h]
    exact sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_nonneg (abs_nonneg h)]; exact hh)
  have h1 : h ^ 2 / dampingStabilityBound g ≤ dampingStabilityBound g := by
    rw [div_le_iff₀ hc_pos, ← sq]
    exact habs_sq
  have h2 : (4 / g ^ 2) * h ^ 2 ≤ 1 / (1 + g) ^ 2 := by
    calc (4 / g ^ 2) * h ^ 2
        ≤ (4 / g ^ 2) * dampingStabilityBound g ^ 2 :=
          mul_le_mul_of_nonneg_left habs_sq (by positivity)
      _ = 1 / (1 + g) ^ 2 := by
          rw [dampingStabilityBound_def]
          field_simp [hg.ne', hden.ne']
          ring
  have h3 : 2 * dampingStabilityBound g + 1 / (1 + g) ^ 2 ≤ 1 := by
    rw [dampingStabilityBound_def]
    have hdiff : 1 - (2 * (g / (2 * (1 + g))) + 1 / (1 + g) ^ 2) = g / (1 + g) ^ 2 := by
      have h1g : (1 + g) ≠ 0 := by linarith
      field_simp [h1g]
      ring
    have hpos : 0 ≤ g / (1 + g) ^ 2 := div_nonneg hg.le (by positivity)
    linarith
  have hsplit : (4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2 =
      (4 / g ^ 2) * h ^ 2 + h ^ 2 / dampingStabilityBound g := by ring
  linarith

/-- **Zero-Phase SOS Certification of `dampingStabilityBound`**: at `ω₀ = 1` and `φ = 0`, for
every `g > 0`, `r ∈ ℝ`, and `γ ∈ ℝ`, whenever `|h| ≤ dampingStabilityBound g = g / (2 * (1 + g))`,
`(uniformQuadAuxV g r, zeroPhaseQuadCircleS g h)` is a valid `IsEqualitySOSCert` certifying `U = 0`.
-/
theorem isEqualitySOSCert_zeroPhase_dampingStabilityBound {g h : ℝ} (hg : 0 < g) (γ r : ℝ)
    (hh : |h| ≤ dampingStabilityBound g) :
    Dynamics.AuxiliaryFunction.IsEqualitySOSCert (coupledOscPolyFieldPhase 1 g h γ r 0)
      meanSqAmpPoly circleConstraintPoly6 0 (uniformQuadAuxV g r) (zeroPhaseQuadCircleS g h) := by
  rw [Dynamics.AuxiliaryFunction.isEqualitySOSCert_iff]
  obtain ⟨hc_pos, hc₀⟩ := zeroPhase_coeff_nonneg hg hh
  have hrt_c : Real.sqrt (dampingStabilityBound g) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hc_pos)
  have hid : C (0 : ℝ) - meanSqAmpPoly -
      Dynamics.AuxiliaryFunction.polyLieDeriv (coupledOscPolyFieldPhase 1 g h γ r 0)
      (uniformQuadAuxV g r) +
        zeroPhaseQuadCircleS g h * circleConstraintPoly6 = zeroPhaseRemainderSOS g h := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, eval_C, eval_meanSqAmpPoly,
      eval_circleConstraintPoly6, zeroPhaseQuadCircleS_def, zeroPhaseRemainderSOS, eval_X]
    rw [eval_polyLieDeriv_uniformQuadAuxV hg.ne']
    have hsin0 : Real.sin ((0 : ℝ) / 2) = 0 := by simp
    have hcos0 : Real.cos ((0 : ℝ) / 2) = 1 := by simp
    rw [hsin0, hcos0]
    have hrtc_sq : Real.sqrt (dampingStabilityBound g) ^ 2 = dampingStabilityBound g :=
      Real.sq_sqrt hc_pos.le
    have hrtc₀_sq :
        Real.sqrt (1 - dampingStabilityBound g -
          (4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2) ^ 2 =
          1 - dampingStabilityBound g - (4 / g ^ 2 + 1 / dampingStabilityBound g) * h ^ 2 :=
      Real.sq_sqrt hc₀
    simp only [mul_pow, div_pow, hrtc_sq, hrtc₀_sq]
    field_simp [hg.ne', hc_pos.ne', hrt_c]
    rw [hrtc_sq]
    ring
  rw [hid]
  exact isSumSq_zeroPhaseRemainderSOS g h

/-- **Zero-Phase Global Mean-Square Stability under `dampingStabilityBound`**: at `ω₀ = 1` and
`φ = 0`, for all `g > 0`, `γ, r ∈ ℝ`, and `|h| ≤ g / (2 * (1 + g))`, every trajectory is
phase-space bounded and satisfies `T⁻¹ ∫_0^T (x₁² + x₂²) → 0`. -/
theorem isGloballyMeanSqStable_zeroPhase_dampingStabilityBound {g h : ℝ} (hg : 0 < g) (γ r : ℝ)
    (hh : |h| ≤ dampingStabilityBound g) :
    IsGloballyMeanSqStable 1 g h γ r 0 :=
  isGloballyMeanSqStable_of_isEqualitySOSCert_coercive
    (isEqualitySOSCert_zeroPhase_dampingStabilityBound hg γ r hh)
    (uniformQuadAuxV_coercive hg r)

/-- **Zero-Phase Asymptotic Mean-Square Stability under `dampingStabilityBound`**: corollary of
`isEqualitySOSCert_zeroPhase_dampingStabilityBound`. -/
theorem isAsymptoticallyMeanSqZero_zeroPhase_dampingStabilityBound {g h : ℝ} (hg : 0 < g)
    (γ r : ℝ) (hh : |h| ≤ dampingStabilityBound g) :
    IsAsymptoticallyMeanSqZero 1 g h γ r 0 :=
  isAsymptoticallyMeanSqZero_of_isGloballyMeanSqStable
    (isGloballyMeanSqStable_zeroPhase_dampingStabilityBound hg γ r hh)

/-- **Zero-Phase Absence of Unbounded Trajectories under `dampingStabilityBound`**. -/
theorem not_hasUnboundedOscillatorTrajectory_zeroPhase_dampingStabilityBound {g h : ℝ}
    (hg : 0 < g) (γ r : ℝ) (hh : |h| ≤ dampingStabilityBound g) :
    ¬ HasUnboundedOscillatorTrajectory 1 g h γ r 0 :=
  not_hasUnboundedOscillatorTrajectory_of_isGloballyMeanSqStable
    (isGloballyMeanSqStable_zeroPhase_dampingStabilityBound hg γ r hh)

/-- **Strict monotonicity of `dampingStabilityBound` on `(0, ∞)`** (`template.tex`, line 359):
increasing the damping coefficient `g > 0` strictly enlarges the certified stability interval
in `h`. -/
theorem strictMonoOn_dampingStabilityBound :
    StrictMonoOn dampingStabilityBound (Set.Ioi (0 : ℝ)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  rw [dampingStabilityBound_def, dampingStabilityBound_def]
  have hd₁ : 0 < 2 * (1 + g₁) := by linarith [Set.mem_Ioi.mp hg₁]
  have hd₂ : 0 < 2 * (1 + g₂) := by linarith [Set.mem_Ioi.mp hg₂]
  rw [div_lt_div_iff₀ hd₁ hd₂]
  linarith

/-- **Strict monotonicity of `dampingCouplingStabilityBound` in `g > 0`** for every fixed
`r ∈ ℝ`. -/
theorem strictMonoOn_dampingCouplingStabilityBound (r : ℝ) :
    StrictMonoOn (fun g ↦ dampingCouplingStabilityBound g r) (Set.Ioi (0 : ℝ)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  dsimp only
  rw [dampingCouplingStabilityBound_def, dampingCouplingStabilityBound_def]
  have hr : 0 ≤ |r| := abs_nonneg r
  have hd₁ : 0 < 4 * (1 + g₁ + 2 * |r|) := by linarith [Set.mem_Ioi.mp hg₁]
  have hd₂ : 0 < 4 * (1 + g₂ + 2 * |r|) := by linarith [Set.mem_Ioi.mp hg₂]
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- **Benchmark global stability witness at `g = 0.01`, `r = 0.2`** (Fig. 2 parameters): every
trajectory at `(ω₀, g, r) = (1, 1 / 100, 1 / 5)` with `|h| ≤ 1 / 564` is globally mean-square
stable for all `γ` and `φ`. -/
theorem isGloballyMeanSqStable_benchmark_r02 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 564) :
    IsGloballyMeanSqStable 1 (1 / 100) h γ (1 / 5) φ := by
  refine isGloballyMeanSqStable_uniform_all_freq_all_phase (by norm_num) γ (1 / 5) φ ?_
  rw [dampingCouplingStabilityBound_def]
  have habs : |(1 / 5 : ℝ)| = 1 / 5 := abs_of_pos (by norm_num)
  rw [habs]
  linarith

/-- **Benchmark stability witness at `g = 0.01`, `r = 0.2`** (Fig. 2 parameters): every
phase-space bounded trajectory at `(ω₀, g, r) = (1, 1 / 100, 1 / 5)` with `|h| ≤ 1 / 564` has
asymptotic mean-squared amplitude `0` for all `γ` and `φ`. -/
theorem isAsymptoticallyMeanSqZero_benchmark_r02 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 564) :
    IsAsymptoticallyMeanSqZero 1 (1 / 100) h γ (1 / 5) φ :=
  isAsymptoticallyMeanSqZero_of_isGloballyMeanSqStable (isGloballyMeanSqStable_benchmark_r02 γ φ hh)

/-- **Benchmark global stability witness at `g = 0.01`, `r = 0.4`** (Fig. 4 parameters): every
trajectory at `(ω₀, g, r) = (1, 1 / 100, 2 / 5)` with `|h| ≤ 1 / 724` is globally mean-square
stable for all `γ` and `φ`. -/
theorem isGloballyMeanSqStable_benchmark_r04 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 724) :
    IsGloballyMeanSqStable 1 (1 / 100) h γ (2 / 5) φ := by
  refine isGloballyMeanSqStable_uniform_all_freq_all_phase (by norm_num) γ (2 / 5) φ ?_
  rw [dampingCouplingStabilityBound_def]
  have habs : |(2 / 5 : ℝ)| = 2 / 5 := abs_of_pos (by norm_num)
  rw [habs]
  linarith

/-- **Benchmark stability witness at `g = 0.01`, `r = 0.4`** (Fig. 4 parameters): every
phase-space bounded trajectory at `(ω₀, g, r) = (1, 1 / 100, 2 / 5)` with `|h| ≤ 1 / 724` has
asymptotic mean-squared amplitude `0` for all `γ` and `φ`. -/
theorem isAsymptoticallyMeanSqZero_benchmark_r04 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 724) :
    IsAsymptoticallyMeanSqZero 1 (1 / 100) h γ (2 / 5) φ :=
  isAsymptoticallyMeanSqZero_of_isGloballyMeanSqStable (isGloballyMeanSqStable_benchmark_r04 γ φ hh)

end Papers.arxiv_2110_12021
