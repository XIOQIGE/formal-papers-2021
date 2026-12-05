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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2110_12021.CoupledOscillator

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Stability Certificates, Parameter Scaling, and Phase-Dependent Tongue Multiplicity

Formalization of Sections 5.2, 5.3, and 5.4 (`template.tex`,
lines 325–371, Figs. 2–5 mathematical content) of Andrew McMillan, Yin Lu Young, and Mary
Robinson, *"Stability of a Parametrically Driven, Coupled Oscillator System: An Auxillary
Function Method Approach"* (`arXiv:2110.12021v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_12021.IsAsymptoticallyMeanSqZero`,
  `Papers.arxiv_2110_12021.HasUnboundedOscillatorTrajectory`,
  `Papers.arxiv_2110_12021.not_forall_bounded_of_hasUnboundedOscillatorTrajectory`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_of_isEqualitySOSCert`:
  asymptotic mean-square stability classification via $\Phi(x) = x_1^2 + x_2^2$, unboundedness
  incompatibility, and soundness of `U = 0` SOS certificates.
* `Papers.arxiv_2110_12021.dampingCouplingStabilityBound`,
  `Papers.arxiv_2110_12021.dampingStabilityBound`,
  `Papers.arxiv_2110_12021.uniformQuadAuxV`, `Papers.arxiv_2110_12021.uniformQuadCircleS`,
  `Papers.arxiv_2110_12021.isEqualitySOSCert_uniform_all_freq_all_phase`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_uniform_all_freq_all_phase`:
  explicit quadratic SOS certificate and `U = 0` stability theorem valid uniformly across all
  modulation frequencies $\gamma \in \mathbb{R}$ and phases $\phi \in \mathbb{R}$.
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
  `Papers.arxiv_2110_12021.strictMonoOn_dampingStabilityBound`,
  `Papers.arxiv_2110_12021.strictMonoOn_dampingCouplingStabilityBound`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_benchmark_r02`,
  `Papers.arxiv_2110_12021.isAsymptoticallyMeanSqZero_benchmark_r04`:
  coupling sign-reversal invariance $r \mapsto -r$, strict monotonicity of certified stability
  bounds with respect to damping $g > 0$, and benchmark witnesses at $g = 0.01$,
  $r \in \{0.2, 0.4\}$.
* `Papers.arxiv_2110_12021.normalModePlus`, `Papers.arxiv_2110_12021.normalModeMinus`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_zero`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_pi`,
  `Papers.arxiv_2110_12021.parametricForcing_phase_half_pi`,
  `Papers.arxiv_2110_12021.isCoupledOscillatorSol_iff_complexNormalMode`,
  `Papers.arxiv_2110_12021.complexNormalMode_iteratedDeriv`,
  `Papers.arxiv_2110_12021.three_regime_tongue_selection`:
  complex normal-mode equations for $x_\pm = x_1 \pm i x_2$ at arbitrary phase $\phi$ and the
  one-, two-, and three-tongue resonance selection theorem for $\phi \in \{0, \pi, \pi/2\}$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2110.12021v1`),
Sections 5.2–5.4 (lines 325–371):
* Section 5.2 (lines 325–347, Figs. 2–3): `IsAsymptoticallyMeanSqZero`,
  `HasUnboundedOscillatorTrajectory`, `isAsymptoticallyMeanSqZero_of_isEqualitySOSCert`,
  `isEqualitySOSCert_uniform_all_freq_all_phase`, `hasUnboundedOscillatorTrajectory_antiPhase_neg`,
  `hasUnboundedOscillatorTrajectory_antiPhase_pos`, `fig2TestPoints`,
  `hasDerivAt_oscillatorEnergy_sub`.
* Section 5.3 (lines 349–359, Fig. 4): `isAsymptoticallyMeanSqZero_neg_coupling_iff`,
  `hasUnboundedOscillatorTrajectory_neg_coupling_iff`, `strictMonoOn_dampingStabilityBound`,
  `isAsymptoticallyMeanSqZero_benchmark_r02`, `isAsymptoticallyMeanSqZero_benchmark_r04`.
* Section 5.4 (lines 360–370, Fig. 5): `parametricForcing_phase_zero`,
  `parametricForcing_phase_pi`, `parametricForcing_phase_half_pi`,
  `isCoupledOscillatorSol_iff_complexNormalMode`, `complexNormalMode_iteratedDeriv`,
  `three_regime_tongue_selection`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MvPolynomial PaperLib Set
open scoped Topology

namespace Papers.arxiv_2110_12021

/-! ### 1. Asymptotic Mean-Square Stability, Unboundedness, and SOS Soundness -/

/-- A parameter tuple `(ω₀, g, h, γ, r, φ)` is **asymptotically mean-square zero** if every
phase-space bounded solution `(x₁, x₂)` of `IsCoupledOscillatorSol ω₀ g h γ r φ` has vanishing
long-time average `limsup_{T → ∞} T⁻¹ ∫_0^T (x₁(t)² + x₂(t)²) dt = 0`. -/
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

/-- A parameter tuple `(ω₀, g, h, γ, r, φ)` **has an unbounded oscillator trajectory** if there
exists a solution `(x₁, x₂)` whose squared amplitude `x₁(t)² + x₂(t)²` is unbounded on `[0, ∞)`. -/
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

/-! ### 2. Uniform All-Frequency, All-Phase Quadratic SOS Stability Theorem -/

/-- Certified parametric-driving stability radius `g / (4 * (1 + g + 2 * |r|))` valid uniformly
for all modulation frequencies `γ ∈ ℝ` and phases `φ ∈ ℝ` at `ω₀ = 1`. -/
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

/-! ### 3. Instability Witnesses, Fig. 2–3 Test Points, and Energy-Transfer Asymmetry -/

private lemma exists_exp_sq_gt (M : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ M < Real.exp t ^ 2 := by
  refine ⟨max 0 (max M 1), le_max_left _ _, ?_⟩
  set t := max 0 (max M 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htM : M ≤ t := (le_max_left M 1).trans (le_max_right 0 _)
  have hexp_gt : M < Real.exp t := by linarith [Real.add_one_le_exp t]
  have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  nlinarith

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
noncomputable def oscillatorEnergy₁ (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2

/-- Definitional formula for `oscillatorEnergy₁`. -/
theorem oscillatorEnergy₁_def (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) :
    oscillatorEnergy₁ ω₀ x₁ y₁ = fun t ↦ (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2 := rfl

/-- Pointwise evaluation of `oscillatorEnergy₁`. -/
@[simp, grind =] theorem oscillatorEnergy₁_apply (ω₀ : ℝ) (x₁ y₁ : ℝ → ℝ) (t : ℝ) :
    oscillatorEnergy₁ ω₀ x₁ y₁ t = (y₁ t ^ 2 + ω₀ ^ 2 * x₁ t ^ 2) / 2 := rfl

/-- Individual mechanical energy `(y₂(t)² + ω₀² x₂(t)²) / 2` of the second oscillator. -/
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
noncomputable def dampingStabilityBound (g : ℝ) : ℝ := g / (2 * (1 + g))

/-- Definitional formula for `dampingStabilityBound`. -/
theorem dampingStabilityBound_def (g : ℝ) : dampingStabilityBound g = g / (2 * (1 + g)) := rfl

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

/-- **Benchmark stability witness at `g = 0.01`, `r = 0.2`** (Fig. 2 parameters): every
phase-space bounded trajectory at `(ω₀, g, r) = (1, 1 / 100, 1 / 5)` with `|h| ≤ 1 / 564` has
asymptotic mean-squared amplitude `0` for all `γ` and `φ`. -/
theorem isAsymptoticallyMeanSqZero_benchmark_r02 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 564) :
    IsAsymptoticallyMeanSqZero 1 (1 / 100) h γ (1 / 5) φ := by
  refine isAsymptoticallyMeanSqZero_uniform_all_freq_all_phase (by norm_num) γ (1 / 5) φ ?_
  rw [dampingCouplingStabilityBound_def]
  have habs : |(1 / 5 : ℝ)| = 1 / 5 := abs_of_pos (by norm_num)
  rw [habs]
  linarith

/-- **Benchmark stability witness at `g = 0.01`, `r = 0.4`** (Fig. 4 parameters): every
phase-space bounded trajectory at `(ω₀, g, r) = (1, 1 / 100, 2 / 5)` with `|h| ≤ 1 / 724` has
asymptotic mean-squared amplitude `0` for all `γ` and `φ`. -/
theorem isAsymptoticallyMeanSqZero_benchmark_r04 {h : ℝ} (γ φ : ℝ)
    (hh : |h| ≤ 1 / 724) :
    IsAsymptoticallyMeanSqZero 1 (1 / 100) h γ (2 / 5) φ := by
  refine isAsymptoticallyMeanSqZero_uniform_all_freq_all_phase (by norm_num) γ (2 / 5) φ ?_
  rw [dampingCouplingStabilityBound_def]
  have habs : |(2 / 5 : ℝ)| = 2 / 5 := abs_of_pos (by norm_num)
  rw [habs]
  linarith

/-! ### 5. Parametric Phase Effects and Three-Regime Tongue Multiplicity (Section 5.4) -/

/-- Complex normal-mode coordinate `x₊(t) = x₁(t) + i x₂(t)`. -/
noncomputable def normalModePlus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ)

/-- Definitional formula for `normalModePlus`. -/
theorem normalModePlus_def (x₁ x₂ : ℝ → ℝ) :
    normalModePlus x₁ x₂ = fun t ↦ (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ) := rfl

/-- Pointwise evaluation of `normalModePlus`. -/
@[simp, grind =] theorem normalModePlus_apply (x₁ x₂ : ℝ → ℝ) (t : ℝ) :
    normalModePlus x₁ x₂ t = (x₁ t : ℂ) + Complex.I * (x₂ t : ℂ) := rfl

/-- Complex normal-mode coordinate `x₋(t) = x₁(t) - i x₂(t)`. -/
noncomputable def normalModeMinus (x₁ x₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ)

/-- Definitional formula for `normalModeMinus`. -/
theorem normalModeMinus_def (x₁ x₂ : ℝ → ℝ) :
    normalModeMinus x₁ x₂ = fun t ↦ (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ) := rfl

/-- Pointwise evaluation of `normalModeMinus`. -/
@[simp, grind =] theorem normalModeMinus_apply (x₁ x₂ : ℝ → ℝ) (t : ℝ) :
    normalModeMinus x₁ x₂ t = (x₁ t : ℂ) - Complex.I * (x₂ t : ℂ) := rfl

/-- Exact parametric forcing factors at `φ = 0`: both oscillators receive identical modulation
`1 + h * sin(γ t)`. -/
theorem parametricForcing_phase_zero (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + 0 / 2) = 1 + h * Real.sin (γ * t) ∧
      1 + h * Real.sin (γ * t - 0 / 2) = 1 + h * Real.sin (γ * t) := by
  simp only [zero_div, add_zero, sub_zero, and_self]

/-- Exact parametric forcing factors at `φ = π`: the two oscillators receive anti-phase
modulations `1 + h * cos(γ t)` and `1 - h * cos(γ t)`. -/
theorem parametricForcing_phase_pi (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + Real.pi / 2) = 1 + h * Real.cos (γ * t) ∧
      1 + h * Real.sin (γ * t - Real.pi / 2) = 1 - h * Real.cos (γ * t) := by
  refine ⟨by rw [Real.sin_add_pi_div_two], ?_⟩
  have hsub : Real.sin (γ * t - Real.pi / 2) = -Real.cos (γ * t) := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hsub]; ring

/-- Exact parametric forcing factors at `φ = π / 2`: the two oscillators receive quadrature-shifted
modulations `1 + h * (√2 / 2) * (sin(γ t) ± cos(γ t))`. -/
theorem parametricForcing_phase_half_pi (h γ t : ℝ) :
    1 + h * Real.sin (γ * t + (Real.pi / 2) / 2) =
        1 + h * (Real.sqrt 2 / 2) * (Real.sin (γ * t) + Real.cos (γ * t)) ∧
      1 + h * Real.sin (γ * t - (Real.pi / 2) / 2) =
        1 + h * (Real.sqrt 2 / 2) * (Real.sin (γ * t) - Real.cos (γ * t)) := by
  have harg : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  rw [harg]
  refine ⟨?_, ?_⟩
  · rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring

private lemma complexNormalMode_algebra_plus (ω₀ g h γ r φ t x₁ x₂ y₁ y₂ : ℝ) :
    ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ - ω₀ * g * y₁ + ω₀ * r * y₂ : ℝ) : ℂ) +
      Complex.I *
        ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ - ω₀ * g * y₂ - ω₀ * r * y₁ : ℝ) : ℂ) =
      -((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          ((x₁ : ℂ) + Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          ((x₁ : ℂ) - Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * ((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) := by
  push_cast
  rw [Complex.sin_add, Complex.sin_sub]
  linear_combination (ω₀ : ℂ) * (r : ℂ) * (y₂ : ℂ) * Complex.I_sq

private lemma complexNormalMode_algebra_minus (ω₀ g h γ r φ t x₁ x₂ y₁ y₂ : ℝ) :
    ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t + φ / 2)) * x₁ - ω₀ * g * y₁ + ω₀ * r * y₂ : ℝ) : ℂ) -
      Complex.I *
        ((-ω₀ ^ 2 * (1 + h * Real.sin (γ * t - φ / 2)) * x₂ - ω₀ * g * y₂ - ω₀ * r * y₁ : ℝ) : ℂ) =
      -((ω₀ : ℂ) ^ 2 *
          (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
          ((x₁ : ℂ) - Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          ((x₁ : ℂ) + Complex.I * (x₂ : ℂ)) -
        (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * ((y₁ : ℂ) - Complex.I * (y₂ : ℂ)) := by
  push_cast
  rw [Complex.sin_add, Complex.sin_sub]
  linear_combination (ω₀ : ℂ) * (r : ℂ) * (y₂ : ℂ) * Complex.I_sq

/-- **Complex Normal-Mode Parametric Coupling Theorem (First-Order Equivalence)**: for arbitrary
phase `φ ∈ ℝ`, `(x₁, x₂)` solves Eq. (11) if and only if the complex normal-mode coordinates
`x₊ = x₁ + i x₂` and `x₋ = x₁ - i x₂` satisfy the coupled complex first-order system with
diagonal modulation `cos(φ / 2) sin(γ t)` and cross-mode coupling `sin(φ / 2) cos(γ t)`. -/
theorem isCoupledOscillatorSol_iff_complexNormalMode (ω₀ g h γ r φ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂ ↔
      ∃ vPlus vMinus : ℝ → ℂ,
        (∀ t : ℝ, HasDerivAt (normalModePlus x₁ x₂) (vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt (normalModeMinus x₁ x₂) (vMinus t) t) ∧
        (∀ t : ℝ, HasDerivAt vPlus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
              normalModePlus x₁ x₂ t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              normalModeMinus x₁ x₂ t -
            (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * vPlus t) t) ∧
        (∀ t : ℝ, HasDerivAt vMinus
          (-((ω₀ : ℂ) ^ 2 *
              (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ))) *
              normalModeMinus x₁ x₂ t -
            (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
              normalModePlus x₁ x₂ t -
            (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * vMinus t) t) := by
  constructor
  · rintro ⟨y₁, y₂, hy⟩
    refine ⟨fun t ↦ (y₁ t : ℂ) + Complex.I * (y₂ t : ℂ),
      fun t ↦ (y₁ t : ℂ) - Complex.I * (y₂ t : ℂ), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).1).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.1).const_mul Complex.I)
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).1).fun_sub
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.1).const_mul Complex.I)
    · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.1).fun_add
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.2).const_mul
          Complex.I)).congr_deriv ?_
      simpa only [Complex.ofRealCLM_apply, normalModePlus_apply, normalModeMinus_apply] using
        complexNormalMode_algebra_plus ω₀ g h γ r φ t (x₁ t) (x₂ t) (y₁ t) (y₂ t)
    · refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.1).fun_sub
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hy t).2.2.2).const_mul
          Complex.I)).congr_deriv ?_
      simpa only [Complex.ofRealCLM_apply, normalModePlus_apply, normalModeMinus_apply] using
        complexNormalMode_algebra_minus ω₀ g h γ r φ t (x₁ t) (x₂ t) (y₁ t) (y₂ t)
  · rintro ⟨vPlus, vMinus, hxPlus, hxMinus, hvPlus, hvMinus⟩
    refine ⟨fun t ↦ (2 : ℝ)⁻¹ * (vPlus t + vMinus t).re,
      fun t ↦ (2 : ℝ)⁻¹ * (vPlus t - vMinus t).im, fun t ↦ ?_⟩
    have hvPlus_t := hvPlus t; have hvMinus_t := hvMinus t
    have hx_sum : (fun s : ℝ ↦ (2 : ℝ)⁻¹ *
        Complex.reCLM (normalModePlus x₁ x₂ s + normalModeMinus x₁ x₂ s)) = x₁ := funext fun s ↦ by
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.reCLM_apply,
        add_add_sub_cancel, Complex.add_re, Complex.ofReal_re]; ring
    have hx_diff : (fun s : ℝ ↦ (2 : ℝ)⁻¹ *
        Complex.imCLM (normalModePlus x₁ x₂ s - normalModeMinus x₁ x₂ s)) = x₂ := funext fun s ↦ by
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.imCLM_apply,
        add_sub_sub_cancel, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hxPlus t).fun_add (hxMinus t))).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (congrFun hx_sum s).symm)
    · exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        ((hxPlus t).fun_sub (hxMinus t))).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (congrFun hx_diff s).symm)
    · refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hvPlus_t.fun_add hvMinus_t)).const_mul
        (2 : ℝ)⁻¹).congr_deriv ?_
      have hsin_add := Real.sin_add (γ * t) (φ / 2)
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.reCLM_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq]
      rw [hsin_add]; ring
    · refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hvPlus_t.fun_sub hvMinus_t)).const_mul
        (2 : ℝ)⁻¹).congr_deriv ?_
      have hsin_sub := Real.sin_sub (γ * t) (φ / 2)
      simp only [normalModePlus_apply, normalModeMinus_apply, Complex.imCLM_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq]
      rw [hsin_sub]; ring

/-- **Complex Normal-Mode Parametric Coupling Theorem (Second-Order ODEs)**: along any solution
`(x₁, x₂)` of Eq. (11), the complex normal modes `x₊ = x₁ + i x₂` and `x₋ = x₁ - i x₂` satisfy
the exact second-order `iteratedDeriv 2` equations. -/
theorem complexNormalMode_iteratedDeriv {ω₀ g h γ r φ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : IsCoupledOscillatorSol ω₀ g h γ r φ x₁ x₂) (t : ℝ) :
    iteratedDeriv 2 (normalModePlus x₁ x₂) t +
        (ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ)) *
          normalModePlus x₁ x₂ t +
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          normalModeMinus x₁ x₂ t +
        (ω₀ : ℂ) * ((g : ℂ) + Complex.I * (r : ℂ)) * deriv (normalModePlus x₁ x₂) t = 0 ∧
      iteratedDeriv 2 (normalModeMinus x₁ x₂) t +
        (ω₀ : ℂ) ^ 2 * (1 + (h : ℂ) * (Real.cos (φ / 2) : ℂ) * (Real.sin (γ * t) : ℂ)) *
          normalModeMinus x₁ x₂ t +
        (ω₀ : ℂ) ^ 2 * (h : ℂ) * (Real.sin (φ / 2) : ℂ) * (Real.cos (γ * t) : ℂ) *
          normalModePlus x₁ x₂ t +
        (ω₀ : ℂ) * ((g : ℂ) - Complex.I * (r : ℂ)) * deriv (normalModeMinus x₁ x₂) t = 0 := by
  obtain ⟨vPlus, vMinus, hxPlus, hxMinus, hvPlus, hvMinus⟩ :=
    (isCoupledOscillatorSol_iff_complexNormalMode ω₀ g h γ r φ x₁ x₂).mp hsol
  have hvPlus_eq : vPlus = deriv (normalModePlus x₁ x₂) := funext fun s ↦ (hxPlus s).deriv.symm
  have hvMinus_eq : vMinus = deriv (normalModeMinus x₁ x₂) := funext fun s ↦ (hxMinus s).deriv.symm
  have h2Plus : iteratedDeriv 2 (normalModePlus x₁ x₂) t = deriv vPlus t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hvPlus_eq]
  have h2Minus : iteratedDeriv 2 (normalModeMinus x₁ x₂) t = deriv vMinus t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hvMinus_eq]
  rw [h2Plus, h2Minus, (hvPlus t).deriv, (hvMinus t).deriv, (hxPlus t).deriv, (hxMinus t).deriv]
  exact ⟨by ring, by ring⟩

/-- Central parametric resonance frequency pair `{-2 Ω_r, 2 Ω_r}` (`template.tex`, line 369). -/
noncomputable def centralTongueFreqs (ω₀ g r : ℝ) : Set ℝ :=
  {-2 * omegaR ω₀ g r, 2 * omegaR ω₀ g r}

/-- Definitional formula for `centralTongueFreqs`. -/
theorem centralTongueFreqs_def (ω₀ g r : ℝ) :
    centralTongueFreqs ω₀ g r = {-2 * omegaR ω₀ g r, 2 * omegaR ω₀ g r} := rfl

/-- Cross-mode sideband resonance frequency pairs `{-2 Ω_r ± ω₀ r, 2 Ω_r ± ω₀ r}`
(`template.tex`, line 369). -/
noncomputable def sidebandTongueFreqs (ω₀ g r : ℝ) : Set ℝ :=
  {-2 * omegaR ω₀ g r - ω₀ * r, -2 * omegaR ω₀ g r + ω₀ * r,
    2 * omegaR ω₀ g r - ω₀ * r, 2 * omegaR ω₀ g r + ω₀ * r}

/-- Definitional formula for `sidebandTongueFreqs`. -/
theorem sidebandTongueFreqs_def (ω₀ g r : ℝ) :
    sidebandTongueFreqs ω₀ g r =
      {-2 * omegaR ω₀ g r - ω₀ * r, -2 * omegaR ω₀ g r + ω₀ * r,
        2 * omegaR ω₀ g r - ω₀ * r, 2 * omegaR ω₀ g r + ω₀ * r} := rfl

/-- Active parametric resonance tongue frequencies selected by the nonvanishing diagonal
(`cos(φ / 2)`) and cross-mode (`sin(φ / 2)`) couplings in `complexNormalMode_iteratedDeriv`. -/
noncomputable def activeTongueFreqs (ω₀ g r φ : ℝ) : Set ℝ :=
  (if Real.cos (φ / 2) ≠ 0 then centralTongueFreqs ω₀ g r else ∅) ∪
    (if Real.sin (φ / 2) ≠ 0 then sidebandTongueFreqs ω₀ g r else ∅)

/-- Definitional formula for `activeTongueFreqs`. -/
theorem activeTongueFreqs_def (ω₀ g r φ : ℝ) :
    activeTongueFreqs ω₀ g r φ =
      (if Real.cos (φ / 2) ≠ 0 then centralTongueFreqs ω₀ g r else ∅) ∪
        (if Real.sin (φ / 2) ≠ 0 then sidebandTongueFreqs ω₀ g r else ∅) := rfl

/-- **Three-Regime Tongue Selection Corollary** (`template.tex`, line 369, Fig. 5):
1. At `φ = 0`: `cos(0 / 2) = 1 ≠ 0` and `sin(0 / 2) = 0` (purely diagonal modulation; cross-mode
   coupling vanishes), selecting the single central resonance pair `γ = ± 2 Ω_r`.
2. At `φ = π`: `cos(π / 2) = 0` and `sin(π / 2) = 1 ≠ 0` (diagonal modulation vanishes; purely
   cross-mode coupling), selecting the two sideband resonance pairs `γ = ± 2 Ω_r ± ω₀ r`.
3. At `φ = π / 2`: `cos(π / 4) = √2 / 2 ≠ 0` and `sin(π / 4) = √2 / 2 ≠ 0` (both diagonal and
   cross-mode couplings are nonzero), exciting all three resonance pairs
   `γ = ± 2 Ω_r` and `γ = ± 2 Ω_r ± ω₀ r`. -/
theorem three_regime_tongue_selection (ω₀ g r : ℝ) :
    (Real.cos ((0 : ℝ) / 2) = 1 ∧ Real.cos ((0 : ℝ) / 2) ≠ 0 ∧
        Real.sin ((0 : ℝ) / 2) = 0 ∧
        activeTongueFreqs ω₀ g r 0 = centralTongueFreqs ω₀ g r) ∧
      (Real.cos (Real.pi / 2) = 0 ∧ Real.sin (Real.pi / 2) = 1 ∧
        Real.sin (Real.pi / 2) ≠ 0 ∧
        activeTongueFreqs ω₀ g r Real.pi = sidebandTongueFreqs ω₀ g r) ∧
      (Real.cos ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 ∧
        Real.cos ((Real.pi / 2) / 2) ≠ 0 ∧
        Real.sin ((Real.pi / 2) / 2) = Real.sqrt 2 / 2 ∧
        Real.sin ((Real.pi / 2) / 2) ≠ 0 ∧
        activeTongueFreqs ω₀ g r (Real.pi / 2) =
          centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r) := by
  have hsqrt : Real.sqrt 2 / 2 ≠ 0 := div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero
  have hquarter : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [zero_div, Real.cos_zero, ne_eq, one_ne_zero, not_false_eq_true, Real.sin_zero,
      not_true_eq_false, activeTongueFreqs_def, ↓reduceIte, union_empty, and_self]
  · simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, ne_eq, one_ne_zero,
      not_false_eq_true, not_true_eq_false, activeTongueFreqs_def, ↓reduceIte, empty_union,
      and_self]
  · simp only [activeTongueFreqs_def, hquarter, Real.cos_pi_div_four, Real.sin_pi_div_four,
      ne_eq, hsqrt, not_false_eq_true, ↓reduceIte, and_self]

/-- **Distinctness of all six tongue frequencies in the underdamped regime**: when `0 < ω₀`,
`r ≠ 0`, and `|g| < 2`, the three positive tongue frequencies `2 Ω_r - ω₀ r`, `2 Ω_r`, and
`2 Ω_r + ω₀ r` are strictly positive and pairwise distinct, so the full `φ = π / 2` resonance
set `centralTongueFreqs ω₀ g r ∪ sidebandTongueFreqs ω₀ g r` consists of six distinct
frequencies. -/
theorem six_tongue_freqs_pairwise_distinct {ω₀ g r : ℝ}
    (hω : 0 < ω₀) (hr : r ≠ 0) (hg : |g| < 2) :
    let f₁ := -2 * omegaR ω₀ g r - ω₀ * r
    let f₂ := -2 * omegaR ω₀ g r
    let f₃ := -2 * omegaR ω₀ g r + ω₀ * r
    let f₄ := 2 * omegaR ω₀ g r - ω₀ * r
    let f₅ := 2 * omegaR ω₀ g r
    let f₆ := 2 * omegaR ω₀ g r + ω₀ * r
    f₁ < 0 ∧ f₂ < 0 ∧ f₃ < 0 ∧ 0 < f₄ ∧ 0 < f₅ ∧ 0 < f₆ ∧
      f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ ∧ f₄ ≠ f₅ ∧ f₄ ≠ f₆ ∧ f₅ ≠ f₆ := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := resonance_freq_pos_of_abs_lt_two hω hg
  obtain ⟨hd₁, hd₂, hd₃⟩ := resonance_freq_distinct (g := g) hω.ne' hr
  refine ⟨by linarith, by linarith, by linarith, hp₁, hp₂, hp₃,
    fun h ↦ hd₂ (by linarith), fun h ↦ hd₃ (by linarith), fun h ↦ hd₁ (by linarith),
    hd₁, hd₃, hd₂⟩

end Papers.arxiv_2110_12021
