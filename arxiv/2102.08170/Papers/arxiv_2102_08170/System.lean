module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2102_08170.Defs
public import Papers.arxiv_2102_08170.HermiteCutoff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone

/-!
# Static Massless Einstein–Vlasov Equations, Trace Identity, and TOV Equivalence

Formalizes the static spherically symmetric massless Einstein–Vlasov PDE system in weak
(distributional), characteristic, and almost-everywhere classical form, the ansatz solution
theorems for `f(r, w, L) = Φ(e^{μ(r)} ε(r, w, L), L)` and the polytropic cutoff ansatz
`(E₀ - E)_+^k (L - L₀)_+^l` (`k ≥ 0`), the massless trace identity `p + 2 p_T = ρ`, and the
equivalence between the reduced Einstein equations and the full system under
Tolman–Oppenheimer–Volkoff hydrostatic conservation.

## Main declarations

- **Static Vlasov equation & ansatz**: `vlasovResidual`, `vlasovAdjointOp`,
  `IsVlasovCharacteristicOn`, `IsStaticVlasovSolutionOn`,
  `conservedEnergy_eq_of_isVlasovCharacteristicOn`, `vlasovResidual_comp_eq_zero`,
  `isStaticVlasovSolution_comp_conservedEnergy`, `vlasovResidual_polytropicAnsatz_eq_zero`,
  `isStaticVlasovSolution_polytropicAnsatz`, `isStaticVlasovSolutionOn_zero`,
  `isStaticVlasovSolutionOn_sub_const`, `IsStaticVlasovSolutionOn.mono`,
  `IsStaticVlasovSolutionOn.congr_of_isOpen`, `eq_along_characteristic_of_support_in_open`.
- **Matter trace identity**: `radialPressure_add_two_mul_tangentialPressure`.
- **Einstein field equations & TOV equivalence**: `einsteinEq12`, `einsteinEq22`, `einsteinEq4`,
  `tovConservation`, `einsteinEq4_of_reduced_and_tov`, `tov_of_einsteinEq12_22_4`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 2):
Einstein equations `\eqref{ee12}`–`\eqref{ee4}`, static Vlasov equation `\eqref{vlasov}`, ansatz
`\eqref{ansatz}`, polytropic ansatz `\eqref{pol}`, trace identity `p + 2 p_T = ρ`, and
reduced-to-full equivalence.

## Formalization notes

Because the `(k = 0, l = 1 / 2)` polytropic ansatz `Φ(E, L) = (E₀ - E)_+^0 (L - L₀)_+^{1/2}` has a
jump discontinuity across the energy hypersurface `E(r, w, L) = E₀`, `IsStaticVlasovSolutionOn`
combines local Bochner integrability on compact subsets of `U × ℝ`, the weak distributional Vlasov
equation against `C_c¹(U × ℝ)` test functions, invariance along all Vlasov characteristic curves in
`U × ℝ`, Lebesgue-almost-everywhere differentiability in `w` for each `(r, L) ∈ U × (0, ∞)`, and
vanishing of `vlasovResidual` at all points of differentiability.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section StaticVlasov

/-- Residual of the static spherically symmetric massless Vlasov equation
`(w / ε) ∂_r f - (μ_r ε - L / (r³ ε)) ∂_w f = 0`. -/
noncomputable def vlasovResidual (f : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (r w L : ℝ) : ℝ :=
  (w / particleEnergy r w L) * deriv (fun s ↦ f s w L) r -
    (deriv μ r * particleEnergy r w L - L / (r ^ 3 * particleEnergy r w L)) *
      deriv (fun u ↦ f r u L) w

theorem vlasovResidual_def (f : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (r w L : ℝ) :
    vlasovResidual f μ r w L =
      (w / particleEnergy r w L) * deriv (fun s ↦ f s w L) r -
        (deriv μ r * particleEnergy r w L - L / (r ^ 3 * particleEnergy r w L)) *
          deriv (fun u ↦ f r u L) w := by rfl

/-- Formal adjoint Vlasov transport operator acting on a test function `φ : ℝ × ℝ → ℝ` at fixed
squared angular momentum `L`:
`∂_r ((w / ε(r, w, L)) φ(r, w)) - ∂_w ((μ'(r) ε(r, w, L) - L / (r³ ε(r, w, L))) φ(r, w))`. -/
noncomputable def vlasovAdjointOp (μ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (r w L : ℝ) : ℝ :=
  deriv (fun s ↦ (w / particleEnergy s w L) * φ (s, w)) r -
    deriv (fun u ↦
      (deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L)) * φ (r, u)) w

theorem vlasovAdjointOp_def (μ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (r w L : ℝ) :
    vlasovAdjointOp μ φ r w L =
      deriv (fun s ↦ (w / particleEnergy s w L) * φ (s, w)) r -
        deriv (fun u ↦
          (deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L)) * φ (r, u)) w :=
  by rfl

/-- Phase-space trajectory `(γ_r, γ_w)` on a convex parameter interval `I ⊆ ℝ` solving the
characteristic ODE system of the static spherically symmetric massless Vlasov equation in `U × ℝ`
at squared angular momentum `L`:
`γ_r'(s) = γ_w(s) / ε(γ_r(s), γ_w(s), L)`,
`γ_w'(s) = -(μ'(γ_r(s)) ε(γ_r(s), γ_w(s), L) - L / (γ_r(s)³ ε(γ_r(s), γ_w(s), L)))`. -/
def IsVlasovCharacteristicOn (μ : ℝ → ℝ) (U : Set ℝ) (L : ℝ) (γ_r γ_w : ℝ → ℝ)
    (I : Set ℝ) : Prop :=
  Convex ℝ I ∧
    (∀ s ∈ I, γ_r s ∈ U) ∧
    (∀ s ∈ I, HasDerivWithinAt γ_r (γ_w s / particleEnergy (γ_r s) (γ_w s) L) I s) ∧
    (∀ s ∈ I, HasDerivWithinAt γ_w
      (-(deriv μ (γ_r s) * particleEnergy (γ_r s) (γ_w s) L -
        L / ((γ_r s) ^ 3 * particleEnergy (γ_r s) (γ_w s) L))) I s)

@[simp, grind =]
theorem isVlasovCharacteristicOn_iff (μ : ℝ → ℝ) (U : Set ℝ) (L : ℝ) (γ_r γ_w : ℝ → ℝ)
    (I : Set ℝ) :
    IsVlasovCharacteristicOn μ U L γ_r γ_w I ↔
      Convex ℝ I ∧
        (∀ s ∈ I, γ_r s ∈ U) ∧
        (∀ s ∈ I, HasDerivWithinAt γ_r (γ_w s / particleEnergy (γ_r s) (γ_w s) L) I s) ∧
        (∀ s ∈ I, HasDerivWithinAt γ_w
          (-(deriv μ (γ_r s) * particleEnergy (γ_r s) (γ_w s) L -
            L / ((γ_r s) ^ 3 * particleEnergy (γ_r s) (γ_w s) L))) I s) := Iff.rfl

/-- Predicate expressing that `f` solves the static spherically symmetric massless Vlasov equation
`(w / ε) ∂_r f - (μ_r ε - L / (r³ ε)) ∂_w f = 0` on `U × ℝ × (0, ∞)`:
1. `(r, w) ↦ f(r, w, L)` is Bochner integrable on every compact subset of `U × ℝ` for `L > 0`;
2. `f(·, ·, L)` satisfies the distributional Vlasov equation against every compactly supported `C¹`
   test function `φ` with `tsupport φ ⊆ U × ℝ`;
3. `f(·, ·, L)` is constant along every characteristic curve `(γ_r, γ_w)` of the Vlasov flow in
   `U × ℝ`; and
4. for every `r ∈ U` and `L > 0`, `f` is differentiable in `r` and `w` at `(r, w)` for
   Lebesgue-almost-every `w ∈ ℝ`, and `vlasovResidual f μ r w L = 0` at every point of
   differentiability. -/
def IsStaticVlasovSolutionOn (f : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ L : ℝ, 0 < L → ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ U ×ˢ Set.univ →
    IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 L) K volume) ∧
  (∀ L : ℝ, 0 < L → ∀ φ : ℝ × ℝ → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U ×ˢ Set.univ →
      ∫ p : ℝ × ℝ, f p.1 p.2 L * vlasovAdjointOp μ φ p.1 p.2 L = 0) ∧
  (∀ L : ℝ, 0 < L → ∀ γ_r γ_w : ℝ → ℝ, ∀ I : Set ℝ,
    IsVlasovCharacteristicOn μ U L γ_r γ_w I →
      ∀ s₁ ∈ I, ∀ s₂ ∈ I, f (γ_r s₁) (γ_w s₁) L = f (γ_r s₂) (γ_w s₂) L) ∧
  (∀ r ∈ U, ∀ L : ℝ, 0 < L →
    ∀ᵐ w ∂volume, DifferentiableAt ℝ (fun s ↦ f s w L) r ∧
      DifferentiableAt ℝ (fun u ↦ f r u L) w) ∧
  (∀ r ∈ U, ∀ w : ℝ, ∀ L : ℝ, 0 < L →
    DifferentiableAt ℝ (fun s ↦ f s w L) r →
    DifferentiableAt ℝ (fun u ↦ f r u L) w →
    vlasovResidual f μ r w L = 0)

@[simp, grind =]
theorem isStaticVlasovSolutionOn_iff (f : ℝ → ℝ → ℝ → ℝ) (μ : ℝ → ℝ) (U : Set ℝ) :
    IsStaticVlasovSolutionOn f μ U ↔
      (∀ L : ℝ, 0 < L → ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ U ×ˢ Set.univ →
        IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 L) K volume) ∧
      (∀ L : ℝ, 0 < L → ∀ φ : ℝ × ℝ → ℝ,
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U ×ˢ Set.univ →
          ∫ p : ℝ × ℝ, f p.1 p.2 L * vlasovAdjointOp μ φ p.1 p.2 L = 0) ∧
      (∀ L : ℝ, 0 < L → ∀ γ_r γ_w : ℝ → ℝ, ∀ I : Set ℝ,
        IsVlasovCharacteristicOn μ U L γ_r γ_w I →
          ∀ s₁ ∈ I, ∀ s₂ ∈ I, f (γ_r s₁) (γ_w s₁) L = f (γ_r s₂) (γ_w s₂) L) ∧
      (∀ r ∈ U, ∀ L : ℝ, 0 < L →
        ∀ᵐ w ∂volume, DifferentiableAt ℝ (fun s ↦ f s w L) r ∧
          DifferentiableAt ℝ (fun u ↦ f r u L) w) ∧
      (∀ r ∈ U, ∀ w : ℝ, ∀ L : ℝ, 0 < L →
        DifferentiableAt ℝ (fun s ↦ f s w L) r →
        DifferentiableAt ℝ (fun u ↦ f r u L) w →
        vlasovResidual f μ r w L = 0) := Iff.rfl

/-- Radial derivative `∂_r ε(r, w, L) = -L / (r³ ε(r, w, L))` for `r ≠ 0` and `L > 0`. -/
theorem hasDerivAt_particleEnergy_r {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun s ↦ particleEnergy s w L)
      (-L / (r ^ 3 * particleEnergy r w L)) r := by
  have hε : 0 < particleEnergy r w L := particleEnergy_pos hr hL
  have hrad : 0 < w ^ 2 + L / r ^ 2 := by positivity
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have hdiv : HasDerivAt (fun s : ℝ ↦ L / s ^ 2) (-(L * (2 * r * ((r ^ 2) ^ 2)⁻¹))) r := by
    simpa [div_eq_mul_inv] using (hpow.inv (pow_ne_zero 2 hr)).const_mul L
  have hsum : HasDerivAt (fun s : ℝ ↦ w ^ 2 + L / s ^ 2)
      (-(L * (2 * r * ((r ^ 2) ^ 2)⁻¹))) r := hdiv.const_add (w ^ 2)
  have hsqrt := hsum.sqrt hrad.ne'
  convert hsqrt using 1
  · ext s
    simp [particleEnergy_def]
  · rw [← particleEnergy_def]
    field_simp [hr, hε.ne']

/-- Momentum derivative `∂_w ε(r, w, L) = w / ε(r, w, L)` for `r ≠ 0` and `L > 0`. -/
theorem hasDerivAt_particleEnergy_w {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun u ↦ particleEnergy r u L) (w / particleEnergy r w L) w := by
  have hε : 0 < particleEnergy r w L := particleEnergy_pos hr hL
  have hrad : 0 < w ^ 2 + L / r ^ 2 := by positivity
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * w) w := by
    simpa [pow_one] using hasDerivAt_pow 2 w
  have hsum : HasDerivAt (fun u : ℝ ↦ u ^ 2 + L / r ^ 2) (2 * w) w := hpow.add_const (L / r ^ 2)
  have hsqrt := hsum.sqrt hrad.ne'
  convert hsqrt using 1
  · ext u
    simp [particleEnergy_def]
  · rw [← particleEnergy_def]
    field_simp [hε.ne']

/-- Radial derivative of conserved energy `E(r, w, L) = e^{μ(r)} ε(r, w, L)`. -/
theorem hasDerivAt_conservedEnergy_r {μ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hμ : DifferentiableAt ℝ μ r) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun s ↦ conservedEnergy μ s w L)
      (Real.exp (μ r) * (deriv μ r * particleEnergy r w L -
        L / (r ^ 3 * particleEnergy r w L))) r := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (μ s)) (Real.exp (μ r) * deriv μ r) r := by
    simpa [Function.comp_def, mul_comm] using hμ.hasDerivAt.exp
  convert hexp.mul (hasDerivAt_particleEnergy_r hr w hL) using 1
  · ext s
    simp [conservedEnergy_def]
  · ring

/-- Radial-momentum derivative of conserved energy `E(r, w, L) = e^{μ(r)} ε(r, w, L)`. -/
theorem hasDerivAt_conservedEnergy_w (μ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ}
    (hL : 0 < L) :
    HasDerivAt (fun u ↦ conservedEnergy μ r u L)
      (Real.exp (μ r) * (w / particleEnergy r w L)) w := by
  convert (hasDerivAt_particleEnergy_w hr w hL).const_mul (Real.exp (μ r)) using 1
  ext u
  simp [conservedEnergy_def]

/-- Any function of the form `f(r, w, L) = Φ(e^{μ(r)} ε(r, w, L), L)` annihilates the static
massless Vlasov operator wherever `μ` and `E ↦ Φ(E, L)` are differentiable. -/
theorem vlasovResidual_comp_eq_zero (Φ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0)
    (w : ℝ) {L : ℝ} (hL : 0 < L) (hμ : DifferentiableAt ℝ μ r)
    (hΦ : DifferentiableAt ℝ (fun E ↦ Φ E L) (conservedEnergy μ r w L)) :
    vlasovResidual (fun s u M ↦ Φ (conservedEnergy μ s u M) M) μ r w L = 0 := by
  have hdr : HasDerivAt (fun s ↦ Φ (conservedEnergy μ s w L) L)
      (deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
        (Real.exp (μ r) * (deriv μ r * particleEnergy r w L -
          L / (r ^ 3 * particleEnergy r w L)))) r :=
    HasDerivAt.comp (h := fun s ↦ conservedEnergy μ s w L) r
      hΦ.hasDerivAt (hasDerivAt_conservedEnergy_r hr hμ w hL)
  have hdw : HasDerivAt (fun u ↦ Φ (conservedEnergy μ r u L) L)
      (deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
        (Real.exp (μ r) * (w / particleEnergy r w L))) w :=
    HasDerivAt.comp (h := fun u ↦ conservedEnergy μ r u L) w
      hΦ.hasDerivAt (hasDerivAt_conservedEnergy_w μ hr w hL)
  rw [vlasovResidual_def, hdr.deriv, hdw.deriv]
  ring

/-- Conservation of `conservedEnergy μ` along any Vlasov characteristic `(γ_r, γ_w)` in
`U ⊆ ℝ \ {0}` where `μ` is differentiable. -/
theorem conservedEnergy_eq_of_isVlasovCharacteristicOn {μ : ℝ → ℝ} {U : Set ℝ}
    (hU : ∀ r ∈ U, r ≠ 0) (hμ : ∀ r ∈ U, DifferentiableAt ℝ μ r) {L : ℝ} (hL : 0 < L)
    {γ_r γ_w : ℝ → ℝ} {I : Set ℝ} (hchar : IsVlasovCharacteristicOn μ U L γ_r γ_w I)
    {s₁ : ℝ} (hs₁ : s₁ ∈ I) {s₂ : ℝ} (hs₂ : s₂ ∈ I) :
    conservedEnergy μ (γ_r s₁) (γ_w s₁) L = conservedEnergy μ (γ_r s₂) (γ_w s₂) L := by
  obtain ⟨hI_conv, hγU, hdr, hdw⟩ := hchar
  let g : ℝ → ℝ := fun s ↦ conservedEnergy μ (γ_r s) (γ_w s) L
  have hg_deriv : ∀ s ∈ I, HasDerivWithinAt g 0 I s := by
    intro s hs
    have hr_ne : γ_r s ≠ 0 := hU (γ_r s) (hγU s hs)
    have hε : 0 < particleEnergy (γ_r s) (γ_w s) L := particleEnergy_pos hr_ne hL
    have hrad : 0 < (γ_w s) ^ 2 + L / (γ_r s) ^ 2 := by positivity
    have hd_μ : HasDerivWithinAt (fun t ↦ μ (γ_r t))
        (deriv μ (γ_r s) * (γ_w s / particleEnergy (γ_r s) (γ_w s) L)) I s :=
      (hμ (γ_r s) (hγU s hs)).hasDerivAt.comp_hasDerivWithinAt s (hdr s hs)
    have hd_exp : HasDerivWithinAt (fun t ↦ Real.exp (μ (γ_r t)))
        (Real.exp (μ (γ_r s)) *
          (deriv μ (γ_r s) * (γ_w s / particleEnergy (γ_r s) (γ_w s) L))) I s := by
      simpa [Function.comp_def, mul_comm] using hd_μ.exp
    let dw₀ : ℝ := -(deriv μ (γ_r s) * particleEnergy (γ_r s) (γ_w s) L -
      L / ((γ_r s) ^ 3 * particleEnergy (γ_r s) (γ_w s) L))
    let dr₀ : ℝ := γ_w s / particleEnergy (γ_r s) (γ_w s) L
    have hd_w2 : HasDerivWithinAt (fun t ↦ (γ_w t) ^ 2) (2 * γ_w s * dw₀) I s := by
      have hm : HasDerivWithinAt (fun t ↦ γ_w t * γ_w t) (dw₀ * γ_w s + γ_w s * dw₀) I s :=
        (hdw s hs).mul (hdw s hs)
      simpa only [sq, show dw₀ * γ_w s + γ_w s * dw₀ = 2 * γ_w s * dw₀ by ring] using hm
    have hd_r2 : HasDerivWithinAt (fun t ↦ (γ_r t) ^ 2) (2 * γ_r s * dr₀) I s := by
      have hm : HasDerivWithinAt (fun t ↦ γ_r t * γ_r t) (dr₀ * γ_r s + γ_r s * dr₀) I s :=
        (hdr s hs).mul (hdr s hs)
      simpa only [sq, show dr₀ * γ_r s + γ_r s * dr₀ = 2 * γ_r s * dr₀ by ring] using hm
    have hd_div : HasDerivWithinAt (fun t ↦ L / (γ_r t) ^ 2)
        (-(L * (2 * γ_r s * dr₀ * (((γ_r s) ^ 2) ^ 2)⁻¹))) I s := by
      simpa [div_eq_mul_inv] using (hd_r2.inv (pow_ne_zero 2 hr_ne)).const_mul L
    have hd_sum : HasDerivWithinAt (fun t ↦ (γ_w t) ^ 2 + L / (γ_r t) ^ 2)
        (2 * γ_w s * dw₀ + -(L * (2 * γ_r s * dr₀ * (((γ_r s) ^ 2) ^ 2)⁻¹))) I s :=
      hd_w2.add hd_div
    have hd_sqrt : HasDerivWithinAt (fun t ↦ particleEnergy (γ_r t) (γ_w t) L)
        ((2 * γ_w s * dw₀ + -(L * (2 * γ_r s * dr₀ * (((γ_r s) ^ 2) ^ 2)⁻¹))) /
          (2 * Real.sqrt ((γ_w s) ^ 2 + L / (γ_r s) ^ 2))) I s := by
      simpa only [particleEnergy_def] using hd_sum.sqrt hrad.ne'
    have hprod : HasDerivWithinAt (fun t ↦ Real.exp (μ (γ_r t)) * particleEnergy (γ_r t) (γ_w t) L)
        _ I s := hd_exp.mul hd_sqrt
    have hg_eq : g = fun t ↦ Real.exp (μ (γ_r t)) * particleEnergy (γ_r t) (γ_w t) L := by
      ext t
      exact conservedEnergy_def μ (γ_r t) (γ_w t) L
    rw [hg_eq]
    refine hprod.congr_deriv ?_
    dsimp only [dw₀, dr₀]
    rw [← particleEnergy_def]
    field_simp [hr_ne, hε.ne']
    ring
  have hconst_le : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → g a = g b := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    have hg_cont : ContinuousOn g (Icc a b) :=
      fun s hs ↦ (hg_deriv s (hsub hs)).continuousWithinAt.mono hsub
    have hd_int : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s :=
      fun s hs ↦ (hg_deriv s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hd_int
      fun _ _ ↦ le_rfl
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hd_int
      fun _ _ ↦ le_rfl
    exact le_antisymm (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  rcases le_total s₁ s₂ with hle | hge
  · exact hconst_le hs₁ hs₂ hle
  · exact (hconst_le hs₂ hs₁ hge).symm

private theorem hasDerivAt_fst_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (r w : ℝ) :
    HasDerivAt (fun s ↦ φ (s, w)) (fderiv ℝ φ (r, w) (1, 0)) r :=
  (hφ.differentiable one_ne_zero (r, w)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r w))

private theorem hasDerivAt_snd_of_contDiff {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (r w : ℝ) :
    HasDerivAt (fun u ↦ φ (r, u)) (fderiv ℝ φ (r, w) (0, 1)) w :=
  (hφ.differentiable one_ne_zero (r, w)).hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w r).prodMk (hasDerivAt_id w))

private theorem hasDerivAt_vlasovCoeff_r {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun s ↦ w / particleEnergy s w L)
      (w * L / (r ^ 3 * particleEnergy r w L ^ 3)) r := by
  have hε : 0 < particleEnergy r w L := particleEnergy_pos hr hL
  refine ((hasDerivAt_const r w).div (hasDerivAt_particleEnergy_r hr w hL) hε.ne').congr_deriv ?_
  field_simp [hr, hε.ne']
  ring

private theorem hasDerivAt_vlasovCoeff_w (μ : ℝ → ℝ) {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ}
    (hL : 0 < L) :
    HasDerivAt (fun u ↦ deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L))
      (deriv μ r * (w / particleEnergy r w L) +
        L * w / (r ^ 3 * particleEnergy r w L ^ 3)) w := by
  have hε : 0 < particleEnergy r w L := particleEnergy_pos hr hL
  have h1 := (hasDerivAt_particleEnergy_w hr w hL).const_mul (deriv μ r)
  have h2 := ((hasDerivAt_particleEnergy_w hr w hL).const_mul (r ^ 3)).inv
    (mul_ne_zero (pow_ne_zero 3 hr) hε.ne')
  refine (h1.sub (h2.const_mul L)).congr_deriv ?_
  field_simp [hr, hε.ne']
  ring

/-- Vanishing of `vlasovAdjointOp μ φ r w L` outside `tsupport φ`. -/
theorem vlasovAdjointOp_eq_zero_of_notMem_tsupport (μ : ℝ → ℝ) {φ : ℝ × ℝ → ℝ} (L : ℝ)
    {p : ℝ × ℝ} (hp : p ∉ tsupport φ) :
    vlasovAdjointOp μ φ p.1 p.2 L = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hev_r : (fun s ↦ (p.2 / particleEnergy s p.2 L) * φ (s, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
    have hmem : {s : ℝ | (s, p.2) ∈ (tsupport φ)ᶜ} ∈ 𝓝 p.1 :=
      (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
    filter_upwards [hmem] with s hs
    rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
  have hev_w : (fun u ↦ (deriv μ p.1 * particleEnergy p.1 u L -
      L / (p.1 ^ 3 * particleEnergy p.1 u L)) * φ (p.1, u)) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
    have hmem : {u : ℝ | (p.1, u) ∈ (tsupport φ)ᶜ} ∈ 𝓝 p.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
    filter_upwards [hmem] with u hu
    rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  rw [vlasovAdjointOp_def, hev_r.deriv_eq, hev_w.deriv_eq, deriv_const, deriv_const, sub_self]

private theorem hasDerivAt_vlasovFlux_r {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {r : ℝ}
    (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun s ↦ (w / particleEnergy s w L) * φ (s, w))
      ((w * L / (r ^ 3 * particleEnergy r w L ^ 3)) * φ (r, w) +
        (w / particleEnergy r w L) * fderiv ℝ φ (r, w) (1, 0)) r :=
  (hasDerivAt_vlasovCoeff_r hr w hL).mul (hasDerivAt_fst_of_contDiff hφ r w)

private theorem hasDerivAt_vlasovFlux_w (μ : ℝ → ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {r : ℝ} (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt
      (fun u ↦ (deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L)) * φ (r, u))
      ((deriv μ r * (w / particleEnergy r w L) +
          L * w / (r ^ 3 * particleEnergy r w L ^ 3)) * φ (r, w) +
        (deriv μ r * particleEnergy r w L - L / (r ^ 3 * particleEnergy r w L)) *
          fderiv ℝ φ (r, w) (0, 1)) w :=
  (hasDerivAt_vlasovCoeff_w μ hr w hL).mul (hasDerivAt_snd_of_contDiff hφ r w)

private theorem continuousOn_particleEnergy {U : Set ℝ} (hU : ∀ r ∈ U, r ≠ 0) (L : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ particleEnergy q.1 q.2 L) (U ×ˢ Set.univ) := by
  have hrad : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ 2 + L / q.1 ^ 2) (U ×ˢ Set.univ) :=
    (continuousOn_snd.pow 2).add
      (continuousOn_const.div (continuousOn_fst.pow 2) fun q hq ↦ pow_ne_zero 2 (hU q.1 hq.1))
  exact (Real.continuous_sqrt.comp_continuousOn hrad).congr fun q _ ↦ particleEnergy_def q.1 q.2 L

private theorem continuousOn_conservedEnergy {μ : ℝ → ℝ} {U : Set ℝ} (hU : ∀ r ∈ U, r ≠ 0)
    (hμ : ContinuousOn μ U) (L : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ conservedEnergy μ q.1 q.2 L) (U ×ˢ Set.univ) := by
  have hexp : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (μ q.1)) (U ×ˢ Set.univ) :=
    Real.continuous_exp.comp_continuousOn (hμ.comp continuousOn_fst fun q hq ↦ hq.1)
  exact (hexp.mul (continuousOn_particleEnergy hU L)).congr
    fun q _ ↦ conservedEnergy_def μ q.1 q.2 L

private theorem continuousOn_vlasovFluxDerivs {μ : ℝ → ℝ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU : ∀ r ∈ U, r ≠ 0) (hμ : ContDiffOn ℝ 1 μ U) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {L : ℝ} (hL : 0 < L) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun s ↦ (q.2 / particleEnergy s q.2 L) * φ (s, q.2)) q.1)
      (U ×ˢ Set.univ) ∧
    ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun u ↦
        (deriv μ q.1 * particleEnergy q.1 u L - L / (q.1 ^ 3 * particleEnergy q.1 u L)) *
          φ (q.1, u)) q.2)
      (U ×ˢ Set.univ) := by
  let O : Set (ℝ × ℝ) := U ×ˢ Set.univ
  have hμ'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv μ q.1) O :=
    (hμ.continuousOn_deriv_of_isOpen hU_open le_rfl).comp continuousOn_fst fun q hq ↦ hq.1
  have hε_cont : ContinuousOn (fun q : ℝ × ℝ ↦ particleEnergy q.1 q.2 L) O :=
    continuousOn_particleEnergy hU L
  have hε_ne : ∀ q ∈ O, particleEnergy q.1 q.2 L ≠ 0 :=
    fun q hq ↦ (particleEnergy_pos (hU q.1 hq.1) hL).ne'
  have hr3_ne : ∀ q ∈ O, q.1 ^ 3 * particleEnergy q.1 q.2 L ≠ 0 :=
    fun q hq ↦ mul_ne_zero (pow_ne_zero 3 (hU q.1 hq.1)) (hε_ne q hq)
  have hr3ε3_ne : ∀ q ∈ O, q.1 ^ 3 * particleEnergy q.1 q.2 L ^ 3 ≠ 0 :=
    fun q hq ↦ mul_ne_zero (pow_ne_zero 3 (hU q.1 hq.1)) (pow_ne_zero 3 (hε_ne q hq))
  have hf1 : Continuous (fun q : ℝ × ℝ ↦ fderiv ℝ φ q (1, 0)) :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hf2 : Continuous (fun q : ℝ × ℝ ↦ fderiv ℝ φ q (0, 1)) :=
    (hφ.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)
  have hφ_on : ContinuousOn φ O := hφ.continuous.continuousOn
  have hw_div_ε : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 / particleEnergy q.1 q.2 L) O :=
    continuousOn_snd.div hε_cont hε_ne
  have hterm1 : ContinuousOn (fun q : ℝ × ℝ ↦
      ((q.2 * L / (q.1 ^ 3 * particleEnergy q.1 q.2 L ^ 3)) * φ q +
        (q.2 / particleEnergy q.1 q.2 L) * fderiv ℝ φ q (1, 0))) O :=
    (((continuousOn_snd.mul continuousOn_const).div
      ((continuousOn_fst.pow 3).mul (hε_cont.pow 3)) hr3ε3_ne).mul hφ_on).add
      (hw_div_ε.mul hf1.continuousOn)
  have hterm2 : ContinuousOn (fun q : ℝ × ℝ ↦
      ((deriv μ q.1 * (q.2 / particleEnergy q.1 q.2 L) +
          L * q.2 / (q.1 ^ 3 * particleEnergy q.1 q.2 L ^ 3)) * φ q +
        (deriv μ q.1 * particleEnergy q.1 q.2 L - L / (q.1 ^ 3 * particleEnergy q.1 q.2 L)) *
          fderiv ℝ φ q (0, 1))) O :=
    (((hμ'_cont.mul hw_div_ε).add
      ((continuousOn_const.mul continuousOn_snd).div
        ((continuousOn_fst.pow 3).mul (hε_cont.pow 3)) hr3ε3_ne)).mul hφ_on).add
      (((hμ'_cont.mul hε_cont).sub
        (continuousOn_const.div ((continuousOn_fst.pow 3).mul hε_cont) hr3_ne)).mul
        hf2.continuousOn)
  exact ⟨hterm1.congr fun q hq ↦ (hasDerivAt_vlasovFlux_r hφ (hU q.1 hq.1) q.2 hL).deriv,
    hterm2.congr fun q hq ↦ (hasDerivAt_vlasovFlux_w μ hφ (hU q.1 hq.1) q.2 hL).deriv⟩

/-- Global continuity of `(r, w) ↦ vlasovAdjointOp μ φ r w L` when `U` is open (`0 ∉ U`), `μ` is
`C¹` on `U`, and `φ ∈ C_c¹(U × ℝ)`. -/
theorem continuous_vlasovAdjointOp {μ : ℝ → ℝ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU : ∀ r ∈ U, r ≠ 0) (hμ : ContDiffOn ℝ 1 μ U) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ U ×ˢ Set.univ) {L : ℝ} (hL : 0 < L) :
    Continuous (fun p : ℝ × ℝ ↦ vlasovAdjointOp μ φ p.1 p.2 L) := by
  let O : Set (ℝ × ℝ) := U ×ˢ Set.univ
  have hO : IsOpen O := hU_open.prod isOpen_univ
  obtain ⟨hd1, hd2⟩ := continuousOn_vlasovFluxDerivs hU_open hU hμ hφ hL
  have hcont_O : ContinuousOn (fun q : ℝ × ℝ ↦ vlasovAdjointOp μ φ q.1 q.2 L) O :=
    (hd1.sub hd2).congr fun _ _ ↦ rfl
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ O
  · exact hcont_O.continuousAt (hO.mem_nhds hp)
  · have hp_not : p ∈ (tsupport φ)ᶜ := fun hmem ↦ hp (hsupp hmem)
    have hev : (fun q : ℝ × ℝ ↦ vlasovAdjointOp μ φ q.1 q.2 L) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_not] with q hq
      exact vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L hq
    exact continuousAt_const.congr_of_eventuallyEq hev

private theorem integral_deriv_eq_zero_of_compact_support_1d {F dF : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : ∀ x : ℝ, HasDerivAt F (dF x) x) (hdF_cont : Continuous dF)
    (hFmR : F (-R) = 0) (hFR : F R = 0) (hdF_zero : ∀ x : ℝ, x ∉ Ioo (-R) R → dF x = 0) :
    ∫ x : ℝ, dF x = 0 := by
  have hsub : ∫ x : ℝ, dF x = ∫ x in Ioc (-R) R, dF x := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      MeasurableSet.univ.nullMeasurableSet (subset_univ _) ?_
    exact Eventually.of_forall fun x hx ↦
      hdF_zero x fun hmem ↦ hx.2 ⟨hmem.1, hmem.2.le⟩
  rw [hsub, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hdF_cont.intervalIntegrable (-R) R),
    hFR, hFmR, sub_self]

/-- Global smooth ansatz theorem: if `U` is open with `0 ∉ U`, `μ` is `C¹` on `U`, and
`E ↦ Φ(E, L)` is `C¹` on `ℝ` for every `L > 0`, then
`f(r, w, L) = Φ(e^{μ(r)} ε(r, w, L), L)` solves `IsStaticVlasovSolutionOn` on `U`. -/
theorem isStaticVlasovSolution_comp_conservedEnergy (Φ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ) {U : Set ℝ}
    (hU_open : IsOpen U) (hU : ∀ r ∈ U, r ≠ 0) (hμ : ContDiffOn ℝ 1 μ U)
    (hΦ : ∀ L : ℝ, 0 < L → ContDiff ℝ 1 (fun E ↦ Φ E L)) :
    IsStaticVlasovSolutionOn (fun r w L ↦ Φ (conservedEnergy μ r w L) L) μ U := by
  have hμ_diff : ∀ r ∈ U, DifferentiableAt ℝ μ r :=
    fun r hr ↦ (hμ.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hr)
  let O : Set (ℝ × ℝ) := U ×ˢ Set.univ
  have hO : IsOpen O := hU_open.prod isOpen_univ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL K hK hK_sub
    have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Φ (conservedEnergy μ p.1 p.2 L) L) O :=
      (hΦ L hL).continuous.comp_continuousOn (continuousOn_conservedEnergy hU hμ.continuousOn L)
    exact (hg_cont.mono hK_sub).integrableOn_compact hK
  · intro L hL φ hφ hφ_comp hφ_supp
    have hΦL := hΦ L hL
    have hΦ_diff : Differentiable ℝ (fun E ↦ Φ E L) := hΦL.differentiable one_ne_zero
    have hΦ'_cont : Continuous (deriv fun E ↦ Φ E L) := (contDiff_one_iff_deriv.mp hΦL).2
    let g : ℝ × ℝ → ℝ := fun p ↦ Φ (conservedEnergy μ p.1 p.2 L) L
    let P : ℝ → ℝ → ℝ := fun r w ↦ g (r, w) * ((w / particleEnergy r w L) * φ (r, w))
    let Q : ℝ → ℝ → ℝ := fun r w ↦
      g (r, w) * ((deriv μ r * particleEnergy r w L - L / (r ^ 3 * particleEnergy r w L)) *
        φ (r, w))
    let dP : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ P s p.2) p.1
    let dQ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ Q p.1 u) p.2
    have hPQ_on : ∀ r ∈ U, ∀ w : ℝ,
        HasDerivAt (fun s ↦ P s w)
          ((deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
              (Real.exp (μ r) * (deriv μ r * particleEnergy r w L -
                L / (r ^ 3 * particleEnergy r w L)))) *
            ((w / particleEnergy r w L) * φ (r, w)) +
            g (r, w) * deriv (fun s ↦ (w / particleEnergy s w L) * φ (s, w)) r) r ∧
        HasDerivAt (fun u ↦ Q r u)
          ((deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
              (Real.exp (μ r) * (w / particleEnergy r w L))) *
            ((deriv μ r * particleEnergy r w L - L / (r ^ 3 * particleEnergy r w L)) * φ (r, w)) +
            g (r, w) * deriv (fun u ↦
              (deriv μ r * particleEnergy r u L - L / (r ^ 3 * particleEnergy r u L)) *
                φ (r, u)) w) w := by
      intro r hr w
      have hr_ne := hU r hr
      have hgr : HasDerivAt (fun s ↦ g (s, w))
          (deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
            (Real.exp (μ r) * (deriv μ r * particleEnergy r w L -
              L / (r ^ 3 * particleEnergy r w L)))) r :=
        HasDerivAt.comp (h := fun s ↦ conservedEnergy μ s w L) r
          (hΦ_diff _).hasDerivAt (hasDerivAt_conservedEnergy_r hr_ne (hμ_diff r hr) w hL)
      have hgw : HasDerivAt (fun u ↦ g (r, u))
          (deriv (fun E ↦ Φ E L) (conservedEnergy μ r w L) *
            (Real.exp (μ r) * (w / particleEnergy r w L))) w :=
        HasDerivAt.comp (h := fun u ↦ conservedEnergy μ r u L) w
          (hΦ_diff _).hasDerivAt (hasDerivAt_conservedEnergy_w μ hr_ne w hL)
      have hAr := hasDerivAt_vlasovFlux_r hφ hr_ne w hL
      have hBw := hasDerivAt_vlasovFlux_w μ hφ hr_ne w hL
      have hmP : HasDerivAt (fun s ↦ P s w) _ r := hgr.mul hAr
      have hmQ : HasDerivAt (fun u ↦ Q r u) _ w := hgw.mul hBw
      exact ⟨hmP.congr_deriv (by rw [hAr.deriv]), hmQ.congr_deriv (by rw [hBw.deriv])⟩
    have hPQ_off : ∀ p : ℝ × ℝ, p ∉ tsupport φ →
        HasDerivAt (fun s ↦ P s p.2) 0 p.1 ∧ HasDerivAt (fun u ↦ Q p.1 u) 0 p.2 := by
      intro p hp
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hevP : (fun s ↦ P s p.2) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp]
          with s hs
        have h0 : φ (s, p.2) = 0 := image_eq_zero_of_notMem_tsupport hs
        dsimp only [P]
        rw [h0, mul_zero, mul_zero]
      have hevQ : (fun u ↦ Q p.1 u) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp]
          with u hu
        have h0 : φ (p.1, u) = 0 := image_eq_zero_of_notMem_tsupport hu
        dsimp only [Q]
        rw [h0, mul_zero, mul_zero]
      exact ⟨(hasDerivAt_const p.1 0).congr_of_eventuallyEq hevP,
        (hasDerivAt_const p.2 0).congr_of_eventuallyEq hevQ⟩
    have hdP_deriv : ∀ r w : ℝ, HasDerivAt (fun s ↦ P s w) (dP (r, w)) r := by
      intro r w
      by_cases hr : r ∈ U
      · have h := (hPQ_on r hr w).1
        simpa only [dP, h.deriv] using h
      · have hp : (r, w) ∉ tsupport φ := fun hm ↦ hr (hφ_supp hm).1
        have h := (hPQ_off (r, w) hp).1
        simpa only [dP, h.deriv] using h
    have hdQ_deriv : ∀ r w : ℝ, HasDerivAt (fun u ↦ Q r u) (dQ (r, w)) w := by
      intro r w
      by_cases hr : r ∈ U
      · have h := (hPQ_on r hr w).2
        simpa only [dQ, h.deriv] using h
      · have hp : (r, w) ∉ tsupport φ := fun hm ↦ hr (hφ_supp hm).1
        have h := (hPQ_off (r, w) hp).2
        simpa only [dQ, h.deriv] using h
    have hdiff_eq : (fun p : ℝ × ℝ ↦
        Φ (conservedEnergy μ p.1 p.2 L) L * vlasovAdjointOp μ φ p.1 p.2 L) =
        fun p : ℝ × ℝ ↦ dP p - dQ p := by
      ext ⟨r, w⟩
      by_cases hr : r ∈ U
      · obtain ⟨h1, h2⟩ := hPQ_on r hr w
        simp only [dP, dQ, g, h1.deriv, h2.deriv, vlasovAdjointOp_def]
        ring
      · have hp : (r, w) ∉ tsupport φ := fun hm ↦ hr (hφ_supp hm).1
        obtain ⟨h1, h2⟩ := hPQ_off (r, w) hp
        rw [vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L hp, mul_zero,
          show dP (r, w) = 0 from h1.deriv, show dQ (r, w) = 0 from h2.deriv, sub_self]
    have hCE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ conservedEnergy μ q.1 q.2 L) O :=
      continuousOn_conservedEnergy hU hμ.continuousOn L
    have hg_cont : ContinuousOn g O := hΦL.continuous.comp_continuousOn hCE_cont
    have hg'_cont : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv (fun E ↦ Φ E L) (conservedEnergy μ q.1 q.2 L)) O :=
      hΦ'_cont.comp_continuousOn hCE_cont
    have hexp_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.exp (μ q.1)) O :=
      Real.continuous_exp.comp_continuousOn (hμ.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1)
    have hμ'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv μ q.1) O :=
      (hμ.continuousOn_deriv_of_isOpen hU_open le_rfl).comp continuousOn_fst fun q hq ↦ hq.1
    have hε_cont : ContinuousOn (fun q : ℝ × ℝ ↦ particleEnergy q.1 q.2 L) O :=
      continuousOn_particleEnergy hU L
    have hε_ne : ∀ q ∈ O, particleEnergy q.1 q.2 L ≠ 0 :=
      fun q hq ↦ (particleEnergy_pos (hU q.1 hq.1) hL).ne'
    have hr3_ne : ∀ q ∈ O, q.1 ^ 3 * particleEnergy q.1 q.2 L ≠ 0 :=
      fun q hq ↦ mul_ne_zero (pow_ne_zero 3 (hU q.1 hq.1)) (hε_ne q hq)
    have hw_div_ε : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 / particleEnergy q.1 q.2 L) O :=
      continuousOn_snd.div hε_cont hε_ne
    have hb_coeff : ContinuousOn
        (fun q : ℝ × ℝ ↦ deriv μ q.1 * particleEnergy q.1 q.2 L -
          L / (q.1 ^ 3 * particleEnergy q.1 q.2 L)) O :=
      (hμ'_cont.mul hε_cont).sub
        (continuousOn_const.div ((continuousOn_fst.pow 3).mul hε_cont) hr3_ne)
    obtain ⟨hdA_cont, hdB_cont⟩ := continuousOn_vlasovFluxDerivs hU_open hU hμ hφ hL
    have hdP_cont_O : ContinuousOn dP O := by
      refine (((hg'_cont.mul (hexp_cont.mul hb_coeff)).mul
        (hw_div_ε.mul hφ.continuous.continuousOn)).add (hg_cont.mul hdA_cont)).congr fun q hq ↦ ?_
      exact (hPQ_on q.1 hq.1 q.2).1.deriv
    have hdQ_cont_O : ContinuousOn dQ O := by
      refine (((hg'_cont.mul (hexp_cont.mul hw_div_ε)).mul
        (hb_coeff.mul hφ.continuous.continuousOn)).add (hg_cont.mul hdB_cont)).congr fun q hq ↦ ?_
      exact (hPQ_on q.1 hq.1 q.2).2.deriv
    have hdP_cont : Continuous dP := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ O
      · exact hdP_cont_O.continuousAt (hO.mem_nhds hp)
      · have hp_not : p ∈ (tsupport φ)ᶜ := fun hm ↦ hp (hφ_supp hm)
        have hev : dP =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_not] with q hq
          exact (hPQ_off q hq).1.deriv
        exact continuousAt_const.congr_of_eventuallyEq hev
    have hdQ_cont : Continuous dQ := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p ∈ O
      · exact hdQ_cont_O.continuousAt (hO.mem_nhds hp)
      · have hp_not : p ∈ (tsupport φ)ᶜ := fun hm ↦ hp (hφ_supp hm)
        have hev : dQ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp_not] with q hq
          exact (hPQ_off q hq).2.deriv
        exact continuousAt_const.congr_of_eventuallyEq hev
    have hdP_supp : HasCompactSupport dP :=
      HasCompactSupport.of_support_subset_isCompact hφ_comp fun p hp ↦
        by_contra fun hp_not ↦ hp (hPQ_off p hp_not).1.deriv
    have hdQ_supp : HasCompactSupport dQ :=
      HasCompactSupport.of_support_subset_isCompact hφ_comp fun p hp ↦
        by_contra fun hp_not ↦ hp (hPQ_off p hp_not).2.deriv
    have hdP_int : Integrable dP volume := hdP_cont.integrable_of_hasCompactSupport hdP_supp
    have hdQ_int : Integrable dQ volume := hdQ_cont.integrable_of_hasCompactSupport hdQ_supp
    obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mp hφ_comp.isBounded
    let R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by
      dsimp only [R]
      linarith [le_max_right R₀ 0]
    have hbox : ∀ p ∈ tsupport φ, p.1 ∈ Ioo (-R) R ∧ p.2 ∈ Ioo (-R) R := by
      intro p hp
      have hball : ‖p‖ ≤ R₀ := by simpa using hR₀ hp
      have hlt_R : R₀ < R := by
        dsimp only [R]
        linarith [le_max_left R₀ 0]
      have h1 : |p.1| < R := lt_of_le_of_lt ((norm_fst_le p).trans hball) hlt_R
      have h2 : |p.2| < R := lt_of_le_of_lt ((norm_snd_le p).trans hball) hlt_R
      exact ⟨abs_lt.mp h1, abs_lt.mp h2⟩
    have hint_P : ∫ p : ℝ × ℝ, dP p = 0 := by
      rw [Measure.volume_eq_prod, integral_prod_symm dP (by rwa [← Measure.volume_eq_prod])]
      have hw0 : ∀ w : ℝ, ∫ r : ℝ, dP (r, w) = 0 := by
        intro w
        refine integral_deriv_eq_zero_of_compact_support_1d hR_pos
          (fun r ↦ hdP_deriv r w) (hdP_cont.comp (continuous_id.prodMk continuous_const)) ?_ ?_ ?_
        · have hnot : (-R, w) ∉ tsupport φ := fun hm ↦ (hbox _ hm).1.1.ne rfl
          dsimp only [P]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
        · have hnot : (R, w) ∉ tsupport φ := fun hm ↦ (hbox _ hm).1.2.ne' rfl
          dsimp only [P]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
        · intro r hr
          have hnot : (r, w) ∉ tsupport φ := fun hm ↦ hr (hbox _ hm).1
          exact (hPQ_off (r, w) hnot).1.deriv
      simp_rw [hw0, integral_zero]
    have hint_Q : ∫ p : ℝ × ℝ, dQ p = 0 := by
      rw [Measure.volume_eq_prod, integral_prod dQ (by rwa [← Measure.volume_eq_prod])]
      have hr0 : ∀ r : ℝ, ∫ w : ℝ, dQ (r, w) = 0 := by
        intro r
        refine integral_deriv_eq_zero_of_compact_support_1d hR_pos
          (fun w ↦ hdQ_deriv r w) (hdQ_cont.comp (continuous_const.prodMk continuous_id)) ?_ ?_ ?_
        · have hnot : (r, -R) ∉ tsupport φ := fun hm ↦ (hbox _ hm).2.1.ne rfl
          dsimp only [Q]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
        · have hnot : (r, R) ∉ tsupport φ := fun hm ↦ (hbox _ hm).2.2.ne' rfl
          dsimp only [Q]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]
        · intro w hw
          have hnot : (r, w) ∉ tsupport φ := fun hm ↦ hw (hbox _ hm).2
          exact (hPQ_off (r, w) hnot).2.deriv
      simp_rw [hr0, integral_zero]
    rw [hdiff_eq, integral_sub hdP_int hdQ_int, hint_P, hint_Q, sub_self]
  · intro L hL γ_r γ_w I hchar s₁ hs₁ s₂ hs₂
    dsimp only
    rw [conservedEnergy_eq_of_isVlasovCharacteristicOn hU hμ_diff hL hchar hs₁ hs₂]
  · intro r hr L hL
    refine Eventually.of_forall fun w ↦ ?_
    have hΦ_d := (hΦ L hL).differentiable one_ne_zero (conservedEnergy μ r w L)
    have hdr : HasDerivAt (fun s ↦ Φ (conservedEnergy μ s w L) L) _ r :=
      HasDerivAt.comp (h := fun s ↦ conservedEnergy μ s w L) r
        hΦ_d.hasDerivAt (hasDerivAt_conservedEnergy_r (hU r hr) (hμ_diff r hr) w hL)
    have hdw : HasDerivAt (fun u ↦ Φ (conservedEnergy μ r u L) L) _ w :=
      HasDerivAt.comp (h := fun u ↦ conservedEnergy μ r u L) w
        hΦ_d.hasDerivAt (hasDerivAt_conservedEnergy_w μ (hU r hr) w hL)
    exact ⟨hdr.differentiableAt, hdw.differentiableAt⟩
  · intro r hr w L hL _ _
    exact vlasovResidual_comp_eq_zero Φ μ (hU r hr) w hL (hμ_diff r hr)
      ((hΦ L hL).differentiable one_ne_zero _)

/-- The polytropic ansatz `f(r, w, L) = (E₀ - E)_+^k (L - L₀)_+^l` satisfies the static
massless Vlasov equation at every point `(r, w, L)` (`r ≠ 0`, `L > 0`) away from the threshold
hypersurface `E = E₀`. -/
theorem vlasovResidual_polytropicAnsatz_eq_zero (E₀ L₀ k l : ℝ) (μ : ℝ → ℝ) {r : ℝ}
    (hr : r ≠ 0) (w : ℝ) {L : ℝ} (hL : 0 < L) (hμ : DifferentiableAt ℝ μ r)
    (hE : conservedEnergy μ r w L ≠ E₀) :
    vlasovResidual
      (fun s u M ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s u M) M) μ r w L = 0 := by
  refine vlasovResidual_comp_eq_zero (polytropicAnsatz E₀ L₀ k l) μ hr w hL hμ ?_
  set E := conservedEnergy μ r w L
  rcases lt_or_gt_of_ne hE with hlt | hgt
  · have hsub : (fun x : ℝ ↦ E₀ - x) E ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hd : DifferentiableAt ℝ
        (fun E' ↦ (E₀ - E') ^ k * (max (L - L₀) 0) ^ l) E :=
      (((differentiableAt_const E₀).sub differentiableAt_id).rpow_const (Or.inl hsub)).mul_const _
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt] with E' hE'
    simp [polytropicAnsatz_def, hE']
  · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with E' hE'
    exact polytropicAnsatz_eq_zero_of_lt hE'

/-- Global polytropic ansatz theorem: for every `k ≥ 0` (including the step-cutoff case `k = 0`)
and any `E₀, L₀, l ∈ ℝ`, if `U` is open with `0 ∉ U` and `μ` is `C¹` on `U`, then
`f(r, w, L) = polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L` satisfies
`IsStaticVlasovSolutionOn f μ U`. -/
theorem isStaticVlasovSolution_polytropicAnsatz (E₀ L₀ k l : ℝ) (hk : 0 ≤ k) (μ : ℝ → ℝ)
    {U : Set ℝ} (hU_open : IsOpen U) (hU : ∀ r ∈ U, r ≠ 0) (hμ : ContDiffOn ℝ 1 μ U) :
    IsStaticVlasovSolutionOn
      (fun r w L ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L) μ U := by
  have hμ_diff : ∀ r ∈ U, DifferentiableAt ℝ μ r :=
    fun r hr ↦ (hμ.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hr)
  let Φn : ℕ → ℝ → ℝ → ℝ := fun n E M ↦
    smoothPolytropicEnergyCutoff E₀ k n E * (max (M - L₀) 0) ^ l
  have hΦn_c1 : ∀ n : ℕ, ∀ M : ℝ, 0 < M → ContDiff ℝ 1 (fun E ↦ Φn n E M) :=
    fun n M _ ↦ (contDiff_smoothPolytropicEnergyCutoff E₀ k n).mul contDiff_const
  have hsol_n : ∀ n : ℕ,
      IsStaticVlasovSolutionOn (fun r w L ↦ Φn n (conservedEnergy μ r w L) L) μ U :=
    fun n ↦ isStaticVlasovSolution_comp_conservedEnergy (Φn n) μ hU_open hU hμ (hΦn_c1 n)
  have hlim_pt : ∀ r w L : ℝ,
      Tendsto (fun n : ℕ ↦ Φn n (conservedEnergy μ r w L) L) atTop
        (𝓝 (polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L)) := by
    intro r w L
    have h1 := (tendsto_smoothPolytropicEnergyCutoff E₀ hk
      (conservedEnergy μ r w L)).mul_const ((max (L - L₀) 0) ^ l)
    convert h1 using 2
    rw [polytropicAnsatz_def]
    split_ifs
    · ring
    · ring
  have hbnd_pt : ∀ n : ℕ, ∀ r w L : ℝ,
      ‖Φn n (conservedEnergy μ r w L) L‖ ≤ (max E₀ 0 + 1) ^ k * (max (L - L₀) 0) ^ l := by
    intro n r w L
    obtain ⟨hnn, hle⟩ := smoothPolytropicEnergyCutoff_bounds E₀ hk n
      (conservedEnergy_nonneg μ r w L)
    have hL_nn : 0 ≤ (max (L - L₀) 0) ^ l := Real.rpow_nonneg (le_max_right _ _) l
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hL_nn)]
    exact mul_le_mul_of_nonneg_right hle hL_nn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL K hK hK_sub
    let C : ℝ := (max E₀ 0 + 1) ^ k * (max (L - L₀) 0) ^ l
    have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Φn n (conservedEnergy μ p.1 p.2 L) L) (volume.restrict K) :=
      fun n ↦ ((hsol_n n).1 L hL K hK hK_sub).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ p.1 p.2 L) L)
        (volume.restrict K) :=
      aestronglyMeasurable_of_tendsto_ae atTop hmeas_n
        (Eventually.of_forall fun p ↦ hlim_pt p.1 p.2 L)
    refine IntegrableOn.of_bound hK.measure_lt_top hmeas C ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p _
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim_pt p.1 p.2 L))
      (Eventually.of_forall fun n ↦ hbnd_pt n p.1 p.2 L)
  · intro L hL φ hφ hφ_comp hφ_supp
    let K : Set (ℝ × ℝ) := tsupport φ
    have hK_comp : IsCompact K := hφ_comp
    have hadj_cont : Continuous (fun p : ℝ × ℝ ↦ vlasovAdjointOp μ φ p.1 p.2 L) :=
      continuous_vlasovAdjointOp hU_open hU hμ hφ hφ_supp hL
    let C : ℝ := (max E₀ 0 + 1) ^ k * (max (L - L₀) 0) ^ l
    let bound : ℝ × ℝ → ℝ := fun p ↦ C * ‖vlasovAdjointOp μ φ p.1 p.2 L‖
    have hbound_int : Integrable bound volume :=
      (hadj_cont.norm.const_mul C).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hK_comp fun p hp ↦
          by_contra fun hp_not ↦ hp (by
            dsimp only [bound]
            rw [vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L hp_not, norm_zero, mul_zero]))
    have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Φn n (conservedEnergy μ p.1 p.2 L) L *
          vlasovAdjointOp μ φ p.1 p.2 L) volume := by
      intro n
      have hon : IntegrableOn
          (fun p : ℝ × ℝ ↦ Φn n (conservedEnergy μ p.1 p.2 L) L *
            vlasovAdjointOp μ φ p.1 p.2 L) K volume := by
        have hf_int := (hsol_n n).1 L hL K hK_comp hφ_supp
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hadj_cont.continuousOn
        refine IntegrableOn.of_bound hK_comp.measure_lt_top
          (hf_int.aestronglyMeasurable.mul
            (hadj_cont.continuousOn.aestronglyMeasurable hK_comp.measurableSet)) (C * M) ?_
        filter_upwards [ae_restrict_mem hK_comp.measurableSet] with p hp
        rw [norm_mul]
        exact mul_le_mul (hbnd_pt n p.1 p.2 L) (hM p hp) (norm_nonneg _) (by positivity)
      have hsupp_sub : Function.support
          (fun p : ℝ × ℝ ↦ Φn n (conservedEnergy μ p.1 p.2 L) L *
            vlasovAdjointOp μ φ p.1 p.2 L) ⊆ K :=
        fun p hp ↦ by_contra fun hp_not ↦
          hp (by simp [vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L hp_not])
      exact ((integrableOn_iff_integrable_of_support_subset hsupp_sub).mp hon).aestronglyMeasurable
    have hlim_int := tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int
      (fun n ↦ Eventually.of_forall fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbnd_pt n p.1 p.2 L) (norm_nonneg _))
      (Eventually.of_forall fun p ↦ (hlim_pt p.1 p.2 L).mul_const _)
    have hzero_seq : (fun n : ℕ ↦ ∫ p : ℝ × ℝ,
        Φn n (conservedEnergy μ p.1 p.2 L) L * vlasovAdjointOp μ φ p.1 p.2 L) = fun _ ↦ 0 := by
      ext n
      exact (hsol_n n).2.1 L hL φ hφ hφ_comp hφ_supp
    rw [hzero_seq] at hlim_int
    dsimp only
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  · intro L hL γ_r γ_w I hchar s₁ hs₁ s₂ hs₂
    dsimp only
    rw [conservedEnergy_eq_of_isVlasovCharacteristicOn hU hμ_diff hL hchar hs₁ hs₂]
  · intro r hr L hL
    let c : ℝ := Real.sqrt ((E₀ * Real.exp (-μ r)) ^ 2 - L / r ^ 2)
    have hfin : ({c, -c} : Set ℝ).Finite := by simp
    have hae : ∀ᵐ w ∂volume, w ∉ ({c, -c} : Set ℝ) :=
      compl_mem_ae_iff.mpr (hfin.measure_zero volume)
    filter_upwards [hae] with w hw
    have hE_ne : conservedEnergy μ r w L ≠ E₀ := by
      intro hE
      have hexp_pos : 0 < Real.exp (μ r) := Real.exp_pos _
      have hsqrt_eq : Real.sqrt (w ^ 2 + L / r ^ 2) = E₀ * Real.exp (-μ r) := by
        rw [conservedEnergy_def, particleEnergy_def] at hE
        calc Real.sqrt (w ^ 2 + L / r ^ 2)
            = Real.exp (-μ r) * (Real.exp (μ r) * Real.sqrt (w ^ 2 + L / r ^ 2)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ = E₀ * Real.exp (-μ r) := by
              rw [hE, mul_comm]
      have hsq : w ^ 2 + L / r ^ 2 = (E₀ * Real.exp (-μ r)) ^ 2 := by
        rw [← hsqrt_eq, Real.sq_sqrt (by positivity)]
      have hw2 : w ^ 2 = c ^ 2 := by
        dsimp only [c]
        rw [Real.sq_sqrt (by linarith [sq_nonneg w])]
        linarith
      exact hw (by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
          sq_eq_sq_iff_eq_or_eq_neg.mp hw2)
    have hCE_r_cont : ContinuousAt (fun s ↦ conservedEnergy μ s w L) r :=
      (hasDerivAt_conservedEnergy_r (hU r hr) (hμ_diff r hr) w hL).continuousAt
    have hCE_w_cont : ContinuousAt (fun u ↦ conservedEnergy μ r u L) w :=
      (hasDerivAt_conservedEnergy_w μ (hU r hr) w hL).continuousAt
    rcases lt_or_gt_of_ne hE_ne with hlt | hgt
    · have hsub_ne : E₀ - conservedEnergy μ r w L ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hdE : DifferentiableAt ℝ (fun E' ↦ (E₀ - E') ^ k * (max (L - L₀) 0) ^ l)
          (conservedEnergy μ r w L) :=
        (((differentiableAt_const E₀).sub differentiableAt_id).rpow_const
          (Or.inl hsub_ne)).mul_const _
      have hdr_d : HasDerivAt
          (fun s ↦ (E₀ - conservedEnergy μ s w L) ^ k * (max (L - L₀) 0) ^ l) _ r :=
        HasDerivAt.comp (h := fun s ↦ conservedEnergy μ s w L) r
          hdE.hasDerivAt (hasDerivAt_conservedEnergy_r (hU r hr) (hμ_diff r hr) w hL)
      have hdw_d : HasDerivAt
          (fun u ↦ (E₀ - conservedEnergy μ r u L) ^ k * (max (L - L₀) 0) ^ l) _ w :=
        HasDerivAt.comp (h := fun u ↦ conservedEnergy μ r u L) w
          hdE.hasDerivAt (hasDerivAt_conservedEnergy_w μ (hU r hr) w hL)
      refine ⟨hdr_d.differentiableAt.congr_of_eventuallyEq ?_,
        hdw_d.differentiableAt.congr_of_eventuallyEq ?_⟩
      · filter_upwards [hCE_r_cont.eventually (eventually_lt_nhds hlt)] with s hs
        simp [polytropicAnsatz_def, hs.le]
      · filter_upwards [hCE_w_cont.eventually (eventually_lt_nhds hlt)] with u hu
        simp [polytropicAnsatz_def, hu.le]
    · refine ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_,
          (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_⟩
      · filter_upwards [hCE_r_cont.eventually (eventually_gt_nhds hgt)] with s hs
        exact polytropicAnsatz_eq_zero_of_lt hs
      · filter_upwards [hCE_w_cont.eventually (eventually_gt_nhds hgt)] with u hu
        exact polytropicAnsatz_eq_zero_of_lt hu
  · intro r hr w L hL hdiff_r hdiff_w
    by_cases hE : conservedEnergy μ r w L = E₀
    · let cL : ℝ := (max (L - L₀) 0) ^ l
      rcases eq_or_ne cL 0 with hcL0 | hcL_ne
      · have h0_r : (fun s ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s w L) L) =
            fun _ ↦ 0 := by
          ext s
          rw [polytropicAnsatz_def]
          split_ifs
          · change (E₀ - conservedEnergy μ s w L) ^ k * cL = 0
            rw [hcL0, mul_zero]
          · rfl
        have h0_w : (fun u ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r u L) L) =
            fun _ ↦ 0 := by
          ext u
          rw [polytropicAnsatz_def]
          split_ifs
          · change (E₀ - conservedEnergy μ r u L) ^ k * cL = 0
            rw [hcL0, mul_zero]
          · rfl
        rw [vlasovResidual_def, h0_r, h0_w, deriv_const, deriv_const]
        ring
      · have hcL_pos : 0 < cL := lt_of_le_of_ne (Real.rpow_nonneg (le_max_right _ _) l) hcL_ne.symm
        rcases eq_or_lt_of_le hk with rfl | hk_pos
        · exfalso
          have hw_val : polytropicAnsatz E₀ L₀ 0 l (conservedEnergy μ r w L) L = cL := by
            rw [hE, polytropicAnsatz_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
              sub_self, Real.rpow_zero, one_mul]
          have hE_gt : ∀ u : ℝ, w ^ 2 < u ^ 2 → E₀ < conservedEnergy μ r u L := by
            intro u hsq
            have hlt : particleEnergy r w L < particleEnergy r u L := by
              rw [particleEnergy_def, particleEnergy_def]
              exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
            rw [← hE, conservedEnergy_def, conservedEnergy_def]
            exact mul_lt_mul_of_pos_left hlt (Real.exp_pos (μ r))
          have hcontra : ∀ {F : Filter ℝ}, F.NeBot → F ≤ 𝓝 w →
              (∀ᶠ u in F, w ^ 2 < u ^ 2) → False := by
            intro F _ hF hsq
            have h0 : Tendsto
                (fun u ↦ polytropicAnsatz E₀ L₀ 0 l (conservedEnergy μ r u L) L) F (𝓝 0) :=
              tendsto_const_nhds.congr' (by
                filter_upwards [hsq] with u hu
                exact (polytropicAnsatz_eq_zero_of_lt (hE_gt u hu)).symm)
            have hlim_w : Tendsto
                (fun u ↦ polytropicAnsatz E₀ L₀ 0 l (conservedEnergy μ r u L) L) F (𝓝 cL) := by
              rw [← hw_val]
              exact hdiff_w.continuousAt.tendsto.mono_left hF
            exact hcL_pos.ne' (tendsto_nhds_unique hlim_w h0)
          rcases le_or_gt 0 w with hw_nn | hw_neg
          · exact hcontra (inferInstance : (𝓝[>] w).NeBot) nhdsWithin_le_nhds (by
              filter_upwards [self_mem_nhdsWithin] with u hu
              nlinarith [hu.out])
          · exact hcontra (inferInstance : (𝓝[<] w).NeBot) nhdsWithin_le_nhds (by
              filter_upwards [self_mem_nhdsWithin] with u hu
              nlinarith [hu.out])
        · have hval0 : polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r w L) L = 0 := by
            rw [hE, polytropicAnsatz_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
              sub_self, Real.zero_rpow hk_pos.ne', zero_mul]
          have hmin_r : IsLocalMin
              (fun s ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ s w L) L) r :=
            Eventually.of_forall fun s ↦ by
              dsimp only
              rw [hval0]
              exact polytropicAnsatz_nonneg E₀ L₀ k l _ L
          have hmin_w : IsLocalMin
              (fun u ↦ polytropicAnsatz E₀ L₀ k l (conservedEnergy μ r u L) L) w :=
            Eventually.of_forall fun u ↦ by
              dsimp only
              rw [hval0]
              exact polytropicAnsatz_nonneg E₀ L₀ k l _ L
          rw [vlasovResidual_def, hmin_r.deriv_eq_zero, hmin_w.deriv_eq_zero]
          ring
    · exact vlasovResidual_polytropicAnsatz_eq_zero E₀ L₀ k l μ (hU r hr) w hL (hμ_diff r hr) hE

/-- The zero phase-space distribution `f = 0` satisfies `IsStaticVlasovSolutionOn` for any `μ` and
`U`. -/
theorem isStaticVlasovSolutionOn_zero (μ : ℝ → ℝ) (U : Set ℝ) :
    IsStaticVlasovSolutionOn (fun _ _ _ ↦ 0) μ U := by
  refine ⟨fun _ _ _ _ _ ↦ integrableOn_zero, ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · intro _ _ _ _ _ _
    simp
  · intro _ _ _ _
    exact Eventually.of_forall fun _ ↦ ⟨differentiableAt_const 0, differentiableAt_const 0⟩
  · intro _ _ _ _ _ _ _
    simp [vlasovResidual_def]

/-- Monotonicity of `IsStaticVlasovSolutionOn` under domain restriction `V ⊆ U`. -/
theorem IsStaticVlasovSolutionOn.mono {f : ℝ → ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {U V : Set ℝ}
    (h : IsStaticVlasovSolutionOn f μ U) (hsub : V ⊆ U) :
    IsStaticVlasovSolutionOn f μ V := by
  have hprod : V ×ˢ (Set.univ : Set ℝ) ⊆ U ×ˢ Set.univ := Set.prod_mono_left hsub
  refine ⟨fun L hL K hK hKV ↦ h.1 L hL K hK (hKV.trans hprod),
    fun L hL φ hφ hcomp hsupp ↦ h.2.1 L hL φ hφ hcomp (hsupp.trans hprod),
    fun L hL γ_r γ_w I hchar ↦ h.2.2.1 L hL γ_r γ_w I
      ⟨hchar.1, fun s hs ↦ hsub (hchar.2.1 s hs), hchar.2.2.1, hchar.2.2.2⟩,
    fun r hr L hL ↦ h.2.2.2.1 r (hsub hr) L hL,
    fun r hr w L hL hdr hdw ↦ h.2.2.2.2 r (hsub hr) w L hL hdr hdw⟩

/-- Invariance of `IsStaticVlasovSolutionOn` under subtracting an additive gauge constant `c` from
`μ`. -/
theorem isStaticVlasovSolutionOn_sub_const {f : ℝ → ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {U : Set ℝ} (c : ℝ)
    (h : IsStaticVlasovSolutionOn f μ U) :
    IsStaticVlasovSolutionOn f (fun s ↦ μ s - c) U := by
  have hadj : ∀ φ r w L, vlasovAdjointOp (fun s ↦ μ s - c) φ r w L = vlasovAdjointOp μ φ r w L :=
    fun φ r w L ↦ by simp only [vlasovAdjointOp_def, deriv_sub_const]
  refine ⟨h.1, ?_, ?_, h.2.2.2.1, ?_⟩
  · intro L hL φ hφ hcomp hsupp
    simp_rw [hadj]
    exact h.2.1 L hL φ hφ hcomp hsupp
  · intro L hL γ_r γ_w I hchar
    refine h.2.2.1 L hL γ_r γ_w I ⟨hchar.1, hchar.2.1, hchar.2.2.1, fun s hs ↦ ?_⟩
    simpa only [deriv_sub_const] using hchar.2.2.2 s hs
  · intro r hr w L hL hdr hdw
    simpa only [vlasovResidual_def, deriv_sub_const] using h.2.2.2.2 r hr w L hL hdr hdw

/-- Congruence of `IsStaticVlasovSolutionOn` on an open radial domain `U`. -/
theorem IsStaticVlasovSolutionOn.congr_of_isOpen {f₁ f₂ : ℝ → ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    {U : Set ℝ} (h : IsStaticVlasovSolutionOn f₁ μ₁ U) (hU_open : IsOpen U)
    (hf : ∀ r ∈ U, ∀ w : ℝ, ∀ L : ℝ, 0 < L → f₁ r w L = f₂ r w L)
    (hμ : ∀ r ∈ U, μ₁ r = μ₂ r) :
    IsStaticVlasovSolutionOn f₂ μ₂ U := by
  have hderiv_μ : ∀ r ∈ U, deriv μ₁ r = deriv μ₂ r := by
    intro r hr
    have hev : μ₁ =ᶠ[𝓝 r] μ₂ := by
      filter_upwards [hU_open.mem_nhds hr] with s hs using hμ s hs
    exact hev.deriv_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL K hK hK_sub
    exact (h.1 L hL K hK hK_sub).congr_fun
      (fun p hp ↦ hf p.1 (hK_sub hp).1 p.2 L hL) hK.measurableSet
  · intro L hL φ hφ hcomp hsupp
    have heq : (fun p : ℝ × ℝ ↦ f₂ p.1 p.2 L * vlasovAdjointOp μ₂ φ p.1 p.2 L) =
        fun p : ℝ × ℝ ↦ f₁ p.1 p.2 L * vlasovAdjointOp μ₁ φ p.1 p.2 L := by
      ext p
      by_cases hp : p ∈ tsupport φ
      · have hr : p.1 ∈ U := (hsupp hp).1
        rw [← hf p.1 hr p.2 L hL, vlasovAdjointOp_def, vlasovAdjointOp_def, hderiv_μ p.1 hr]
      · rw [vlasovAdjointOp_eq_zero_of_notMem_tsupport μ₂ L hp,
          vlasovAdjointOp_eq_zero_of_notMem_tsupport μ₁ L hp, mul_zero, mul_zero]
    rw [heq]
    exact h.2.1 L hL φ hφ hcomp hsupp
  · intro L hL γ_r γ_w I hchar s₁ hs₁ s₂ hs₂
    have hchar₁ : IsVlasovCharacteristicOn μ₁ U L γ_r γ_w I :=
      ⟨hchar.1, hchar.2.1, hchar.2.2.1, fun s hs ↦ by
        rw [hderiv_μ (γ_r s) (hchar.2.1 s hs)]
        exact hchar.2.2.2 s hs⟩
    rw [← hf (γ_r s₁) (hchar.2.1 s₁ hs₁) (γ_w s₁) L hL,
      ← hf (γ_r s₂) (hchar.2.1 s₂ hs₂) (γ_w s₂) L hL]
    exact h.2.2.1 L hL γ_r γ_w I hchar₁ s₁ hs₁ s₂ hs₂
  · intro r hr L hL
    filter_upwards [h.2.2.2.1 r hr L hL] with w hw
    have hev_r : (fun s ↦ f₁ s w L) =ᶠ[𝓝 r] fun s ↦ f₂ s w L := by
      filter_upwards [hU_open.mem_nhds hr] with s hs using hf s hs w L hL
    have hev_w : (fun u ↦ f₁ r u L) = fun u ↦ f₂ r u L := funext fun u ↦ hf r hr u L hL
    exact ⟨hw.1.congr_of_eventuallyEq hev_r.symm, hev_w ▸ hw.2⟩
  · intro r hr w L hL hdr hdw
    have hev_r : (fun s ↦ f₁ s w L) =ᶠ[𝓝 r] fun s ↦ f₂ s w L := by
      filter_upwards [hU_open.mem_nhds hr] with s hs using hf s hs w L hL
    have hev_w : (fun u ↦ f₁ r u L) = fun u ↦ f₂ r u L := funext fun u ↦ hf r hr u L hL
    have hres := h.2.2.2.2 r hr w L hL (hdr.congr_of_eventuallyEq hev_r) (hev_w.symm ▸ hdw)
    rw [vlasovResidual_def] at hres ⊢
    rwa [← hev_r.deriv_eq, ← hev_w, ← hderiv_μ r hr]

/-- Characteristic-invariance localization lemma: if `g` is constant along any `μ`-characteristic
segment staying in `V ⊆ U`, and `g(r, w) = 0` outside an open set `U₀` whose closure in `U` lies in
`F ⊆ ℝ` (`IsClosed F`, `U₀ ⊆ F`, `U ∩ F ⊆ V`), then `g` is constant along every `μ`-characteristic
in `U`. -/
theorem eq_along_characteristic_of_support_in_open {μ : ℝ → ℝ} {U V U₀ F : Set ℝ} {L : ℝ}
    (hU₀_open : IsOpen U₀) (hF_closed : IsClosed F) (hU₀_F : U₀ ⊆ F) (hUF_V : U ∩ F ⊆ V)
    {g : ℝ → ℝ → ℝ}
    (hV_const : ∀ γ_r γ_w : ℝ → ℝ, ∀ J : Set ℝ,
      IsVlasovCharacteristicOn μ V L γ_r γ_w J →
        ∀ t₁ ∈ J, ∀ t₂ ∈ J, g (γ_r t₁) (γ_w t₁) = g (γ_r t₂) (γ_w t₂))
    (hzero : ∀ r : ℝ, r ∉ U₀ → ∀ w : ℝ, g r w = 0)
    {γ_r γ_w : ℝ → ℝ} {I : Set ℝ} (hchar : IsVlasovCharacteristicOn μ U L γ_r γ_w I)
    {s₁ : ℝ} (hs₁ : s₁ ∈ I) {s₂ : ℝ} (hs₂ : s₂ ∈ I) :
    g (γ_r s₁) (γ_w s₁) = g (γ_r s₂) (γ_w s₂) := by
  have hle_case : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b →
      g (γ_r a) (γ_w a) = g (γ_r b) (γ_w b) := by
    intro a b ha hb hab
    have hJ_sub : Icc a b ⊆ I := hchar.1.ordConnected.out ha hb
    have hγ_cont : ContinuousOn γ_r (Icc a b) :=
      fun s hs ↦ (hchar.2.2.1 s (hJ_sub hs)).continuousWithinAt.mono hJ_sub
    have hsub_char : ∀ {c d : ℝ}, Icc c d ⊆ Icc a b → (∀ t ∈ Icc c d, γ_r t ∈ F) →
        ∀ t₁ ∈ Icc c d, ∀ t₂ ∈ Icc c d, g (γ_r t₁) (γ_w t₁) = g (γ_r t₂) (γ_w t₂) := by
      intro c d hcd hF_cd
      refine hV_const γ_r γ_w (Icc c d) ⟨convex_Icc c d, ?_, ?_, ?_⟩
      · exact fun t ht ↦ hUF_V ⟨hchar.2.1 t (hJ_sub (hcd ht)), hF_cd t ht⟩
      · exact fun t ht ↦ (hchar.2.2.1 t (hJ_sub (hcd ht))).mono (hcd.trans hJ_sub)
      · exact fun t ht ↦ (hchar.2.2.2 t (hJ_sub (hcd ht))).mono (hcd.trans hJ_sub)
    by_cases hall : ∀ s ∈ Icc a b, γ_r s ∈ F
    · exact hsub_char Subset.rfl hall a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
    · push Not at hall
      obtain ⟨s₀, hs₀_mem, hs₀_notF⟩ := hall
      have hs₀_notU₀ : γ_r s₀ ∈ U₀ᶜ := fun hm ↦ hs₀_notF (hU₀_F hm)
      have ha_zero : g (γ_r a) (γ_w a) = 0 := by
        by_cases ha_in : γ_r a ∈ U₀
        · let B : Set ℝ := Icc a s₀ ∩ γ_r ⁻¹' U₀ᶜ
          have hB_closed : IsClosed B :=
            (hγ_cont.mono (Icc_subset_Icc_right hs₀_mem.2)).preimage_isClosed_of_isClosed
              isClosed_Icc hU₀_open.isClosed_compl
          have hB_ne : B.Nonempty := ⟨s₀, ⟨hs₀_mem.1, le_rfl⟩, hs₀_notU₀⟩
          have hB_bdd : BddBelow B := ⟨a, fun t ht ↦ ht.1.1⟩
          let t₁ := sInf B
          have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
          have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ ht₁_mem.2 (heq ▸ ha_in)
          have hF_on : ∀ t ∈ Icc a t₁, γ_r t ∈ F := by
            intro t ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · have hlim : Tendsto γ_r (𝓝[<] t₁) (𝓝 (γ_r t₁)) :=
                (hγ_cont t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans hs₀_mem.2⟩).mono
                  (fun x (hx : x ∈ Ioo a t₁) ↦
                    ⟨hx.1.le, hx.2.le.trans (ht₁_mem.1.2.trans hs₀_mem.2)⟩) |>.mono_left
                  (nhdsWithin_le_iff.mpr (by
                    have hIoo_eq : Ioo a t₁ = Iio t₁ ∩ Ioi a := by
                      ext x
                      simp [and_comm]
                    rw [hIoo_eq]
                    exact inter_mem_nhdsWithin _ (Ioi_mem_nhds ha_lt_t₁)))
              refine hF_closed.mem_of_tendsto hlim ?_
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha_lt_t₁), self_mem_nhdsWithin]
                with x hxa hxt₁
              have hx_notB : x ∉ B := notMem_of_lt_csInf hxt₁ hB_bdd
              have hx_U₀ : γ_r x ∈ U₀ := by_contra fun hnot ↦
                hx_notB ⟨⟨hxa.out.le, hxt₁.out.le.trans ht₁_mem.1.2⟩, hnot⟩
              exact hU₀_F hx_U₀
            · have ht_notB : t ∉ B := notMem_of_lt_csInf hlt hB_bdd
              have ht_U₀ : γ_r t ∈ U₀ := by_contra fun hnot ↦
                ht_notB ⟨⟨ht.1, hlt.le.trans ht₁_mem.1.2⟩, hnot⟩
              exact hU₀_F ht_U₀
          rw [hsub_char (Icc_subset_Icc_right (ht₁_mem.1.2.trans hs₀_mem.2)) hF_on
            a ⟨le_rfl, ha_lt_t₁.le⟩ t₁ ⟨ha_lt_t₁.le, le_rfl⟩]
          exact hzero (γ_r t₁) ht₁_mem.2 (γ_w t₁)
        · exact hzero (γ_r a) ha_in (γ_w a)
      have hb_zero : g (γ_r b) (γ_w b) = 0 := by
        by_cases hb_in : γ_r b ∈ U₀
        · let B' : Set ℝ := Icc s₀ b ∩ γ_r ⁻¹' U₀ᶜ
          have hB'_closed : IsClosed B' :=
            (hγ_cont.mono (Icc_subset_Icc_left hs₀_mem.1)).preimage_isClosed_of_isClosed
              isClosed_Icc hU₀_open.isClosed_compl
          have hB'_ne : B'.Nonempty := ⟨s₀, ⟨le_rfl, hs₀_mem.2⟩, hs₀_notU₀⟩
          have hB'_bdd : BddAbove B' := ⟨b, fun t ht ↦ ht.1.2⟩
          let t₂ := sSup B'
          have ht₂_mem : t₂ ∈ B' := hB'_closed.csSup_mem hB'_ne hB'_bdd
          have ht₂_lt_b : t₂ < b := lt_of_le_of_ne ht₂_mem.1.2 fun heq ↦ ht₂_mem.2 (heq ▸ hb_in)
          have hF_on : ∀ t ∈ Icc t₂ b, γ_r t ∈ F := by
            intro t ht
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · have hlim : Tendsto γ_r (𝓝[>] t₂) (𝓝 (γ_r t₂)) :=
                (hγ_cont t₂ ⟨hs₀_mem.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩).mono
                  (fun x (hx : x ∈ Ioo t₂ b) ↦
                    ⟨hs₀_mem.1.trans (ht₂_mem.1.1.trans hx.1.le), hx.2.le⟩) |>.mono_left
                  (nhdsWithin_le_iff.mpr (inter_mem_nhdsWithin _ (Iio_mem_nhds ht₂_lt_b)))
              refine hF_closed.mem_of_tendsto hlim ?_
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₂_lt_b), self_mem_nhdsWithin]
                with x hxb hxt₂
              have hx_notB' : x ∉ B' := notMem_of_csSup_lt hxt₂ hB'_bdd
              have hx_U₀ : γ_r x ∈ U₀ := by_contra fun hnot ↦
                hx_notB' ⟨⟨ht₂_mem.1.1.trans hxt₂.out.le, hxb.out.le⟩, hnot⟩
              exact hU₀_F hx_U₀
            · have ht_notB' : t ∉ B' := notMem_of_csSup_lt hgt hB'_bdd
              have ht_U₀ : γ_r t ∈ U₀ := by_contra fun hnot ↦
                ht_notB' ⟨⟨ht₂_mem.1.1.trans hgt.le, ht.2⟩, hnot⟩
              exact hU₀_F ht_U₀
          rw [← hsub_char (Icc_subset_Icc_left (hs₀_mem.1.trans ht₂_mem.1.1)) hF_on
            t₂ ⟨le_rfl, ht₂_lt_b.le⟩ b ⟨ht₂_lt_b.le, le_rfl⟩]
          exact hzero (γ_r t₂) ht₂_mem.2 (γ_w t₂)
        · exact hzero (γ_r b) hb_in (γ_w b)
      rw [ha_zero, hb_zero]
  rcases le_total s₁ s₂ with hle | hge
  · exact hle_case hs₁ hs₂ hle
  · exact (hle_case hs₂ hs₁ hge).symm

end StaticVlasov

section TraceIdentity

/-- Massless trace identity `p(r) + 2 p_T(r) = ρ(r)` for any radius `r > 0` and integrable
phase-space distribution `f(r, ·, ·)`. -/
theorem radialPressure_add_two_mul_tangentialPressure (f : ℝ → ℝ → ℝ → ℝ) {r : ℝ}
    (hr : 0 < r)
    (hpIn : ∀ w, IntegrableOn (fun L ↦ (w ^ 2 / particleEnergy r w L) * f r w L) (Set.Ioi 0))
    (hpTIn : ∀ w, IntegrableOn (fun L ↦ (L / particleEnergy r w L) * f r w L) (Set.Ioi 0))
    (hpOut : Integrable (fun w ↦
      ∫ L in Set.Ioi (0 : ℝ), (w ^ 2 / particleEnergy r w L) * f r w L))
    (hpTOut : Integrable (fun w ↦
      ∫ L in Set.Ioi (0 : ℝ), (L / particleEnergy r w L) * f r w L)) :
    radialPressure f r + 2 * tangentialPressure f r = energyDensity f r := by
  rw [radialPressure_def, tangentialPressure_def, energyDensity_def]
  have hpre : 2 * (Real.pi / (2 * r ^ 4)) = (Real.pi / r ^ 2) * (1 / r ^ 2) := by
    field_simp [hr.ne']
  rw [← mul_assoc, hpre, mul_assoc (Real.pi / r ^ 2) (1 / r ^ 2), ← mul_add]
  congr 1
  have hcmul : (1 / r ^ 2) * ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ),
      (L / particleEnergy r w L) * f r w L =
      ∫ w : ℝ, (1 / r ^ 2) * ∫ L in Set.Ioi (0 : ℝ), (L / particleEnergy r w L) * f r w L := by
    rw [← integral_const_mul]
  rw [hcmul, ← integral_add hpOut (hpTOut.const_mul (1 / r ^ 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_add (hpIn w) ((hpTIn w).const_mul (1 / r ^ 2))]
  refine setIntegral_congr_fun measurableSet_Ioi fun L hL ↦ ?_
  have hε : particleEnergy r w L ≠ 0 := (particleEnergy_pos hr.ne' hL).ne'
  have hsq : particleEnergy r w L ^ 2 = w ^ 2 + L / r ^ 2 := sq_particleEnergy hL.le
  calc (w ^ 2 / particleEnergy r w L) * f r w L +
        (1 / r ^ 2) * ((L / particleEnergy r w L) * f r w L)
      = ((w ^ 2 + L / r ^ 2) / particleEnergy r w L) * f r w L := by ring
    _ = (particleEnergy r w L ^ 2 / particleEnergy r w L) * f r w L := by rw [hsq]
    _ = particleEnergy r w L * f r w L := by
        rw [sq, mul_div_cancel_right₀ _ hε]

end TraceIdentity

section EinsteinEquationsAndTOV

/-- First radial Einstein equation: `e^{-2λ(r)} (2 r λ'(r) - 1) + 1 = 8π r² ρ(r)`. -/
noncomputable def einsteinEq12 (lam ρ : ℝ → ℝ) (r : ℝ) : Prop :=
  Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1 = 8 * Real.pi * r ^ 2 * ρ r

@[simp, grind =]
theorem einsteinEq12_iff (lam ρ : ℝ → ℝ) (r : ℝ) :
    einsteinEq12 lam ρ r ↔
      Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1 = 8 * Real.pi * r ^ 2 * ρ r :=
  Iff.rfl

/-- Second radial Einstein equation: `e^{-2λ(r)} (2 r μ'(r) + 1) - 1 = 8π r² p(r)`. -/
noncomputable def einsteinEq22 (μ lam p : ℝ → ℝ) (r : ℝ) : Prop :=
  Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1 = 8 * Real.pi * r ^ 2 * p r

@[simp, grind =]
theorem einsteinEq22_iff (μ lam p : ℝ → ℝ) (r : ℝ) :
    einsteinEq22 μ lam p r ↔
      Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1 = 8 * Real.pi * r ^ 2 * p r :=
  Iff.rfl

/-- Angular Einstein equation:
`μ''(r) + (μ'(r) - λ'(r)) (μ'(r) + 1 / r) = 8π p_T(r) e^{2λ(r)}`. -/
noncomputable def einsteinEq4 (μ lam pT : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv (deriv μ) r + (deriv μ r - deriv lam r) * (deriv μ r + 1 / r) =
    8 * Real.pi * pT r * Real.exp (2 * lam r)

@[simp, grind =]
theorem einsteinEq4_iff (μ lam pT : ℝ → ℝ) (r : ℝ) :
    einsteinEq4 μ lam pT r ↔
      deriv (deriv μ) r + (deriv μ r - deriv lam r) * (deriv μ r + 1 / r) =
        8 * Real.pi * pT r * Real.exp (2 * lam r) :=
  Iff.rfl

/-- Tolman–Oppenheimer–Volkoff hydrostatic equilibrium conservation law:
`p'(r) + (2 / r) (p(r) - p_T(r)) + μ'(r) (ρ(r) + p(r)) = 0`. -/
noncomputable def tovConservation (μ ρ p pT : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv p r + (2 / r) * (p r - pT r) + deriv μ r * (ρ r + p r) = 0

@[simp, grind =]
theorem tovConservation_iff (μ ρ p pT : ℝ → ℝ) (r : ℝ) :
    tovConservation μ ρ p pT r ↔
      deriv p r + (2 / r) * (p r - pT r) + deriv μ r * (ρ r + p r) = 0 :=
  Iff.rfl

private theorem hasDerivAt_ee22_lhs {μ lam : ℝ → ℝ} {r : ℝ}
    (hμ' : DifferentiableAt ℝ (deriv μ) r) (hlam : DifferentiableAt ℝ lam r) :
    HasDerivAt (fun s ↦ Real.exp (-2 * lam s) * (2 * s * deriv μ s + 1) - 1)
      (Real.exp (-2 * lam r) * (2 * r * deriv (deriv μ) r + 2 * deriv μ r -
        2 * deriv lam r * (2 * r * deriv μ r + 1))) r := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * lam s))
      (Real.exp (-2 * lam r) * (-2 * deriv lam r)) r := by
    simpa [Function.comp_def, mul_comm] using (hlam.hasDerivAt.const_mul (-2)).exp
  have hinner : HasDerivAt (fun s ↦ 2 * s * deriv μ s + 1)
      (2 * deriv μ r + 2 * r * deriv (deriv μ) r) r := by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
      simpa using (hasDerivAt_id r).const_mul 2
    exact (h2s.mul hμ'.hasDerivAt).add_const 1
  convert (hexp.mul hinner).sub_const 1 using 1
  ring

private theorem hasDerivAt_eight_pi_sq_mul {p : ℝ → ℝ} {r : ℝ} (hp : DifferentiableAt ℝ p r) :
    HasDerivAt (fun s ↦ 8 * Real.pi * s ^ 2 * p s)
      (8 * Real.pi * (r ^ 2 * deriv p r + 2 * r * p r)) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ 8 * Real.pi * s ^ 2) (8 * Real.pi * (2 * r)) r := by
    simpa [pow_one, mul_assoc] using (hasDerivAt_pow 2 r).const_mul (8 * Real.pi)
  convert hsq.mul hp.hasDerivAt using 1
  ring

/-- **Reduction of the Einstein system**: any solution `(μ, λ)` of the reduced system
(`einsteinEq12` and `einsteinEq22` on a neighborhood of `r ≠ 0`) satisfying the TOV conservation
law `tovConservation` also satisfies the angular Einstein equation `einsteinEq4` at `r`. -/
theorem einsteinEq4_of_reduced_and_tov {μ lam ρ p pT : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hμ' : DifferentiableAt ℝ (deriv μ) r)
    (hlam : DifferentiableAt ℝ lam r) (hp : DifferentiableAt ℝ p r)
    (hee12 : einsteinEq12 lam ρ r)
    (hee22 : ∀ᶠ s in 𝓝 r, einsteinEq22 μ lam p s)
    (htov : tovConservation μ ρ p pT r) :
    einsteinEq4 μ lam pT r := by
  have hlhs := hasDerivAt_ee22_lhs hμ' hlam
  have hrhs := (hasDerivAt_eight_pi_sq_mul hp).congr_of_eventuallyEq
    (hee22.mono fun s hs ↦ (einsteinEq22_iff μ lam p s).mp hs)
  have heq_deriv : Real.exp (-2 * lam r) * (2 * r * deriv (deriv μ) r + 2 * deriv μ r -
      2 * deriv lam r * (2 * r * deriv μ r + 1)) =
      8 * Real.pi * (r ^ 2 * deriv p r + 2 * r * p r) :=
    hlhs.unique hrhs
  have h8ρ : 8 * Real.pi * r ^ 2 * ρ r =
      Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1 := hee12.symm
  have h8p : 8 * Real.pi * r ^ 2 * p r =
      Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1 := hee22.self_of_nhds.symm
  have htov_mul : 8 * Real.pi * (r ^ 2 * deriv p r + 2 * r * p r) =
      16 * Real.pi * r * pT r -
        deriv μ r * (8 * Real.pi * r ^ 2 * ρ r + 8 * Real.pi * r ^ 2 * p r) := by
    have h0 : r ^ 2 * (deriv p r + (2 / r) * (p r - pT r) + deriv μ r * (ρ r + p r)) = 0 := by
      rw [htov, mul_zero]
    have h1 : r ^ 2 * deriv p r + 2 * r * p r =
        2 * r * pT r - deriv μ r * (r ^ 2 * ρ r + r ^ 2 * p r) := by
      field_simp [hr] at h0
      linarith
    linear_combination 8 * Real.pi * h1
  rw [h8ρ, h8p] at htov_mul
  have hcancel : 2 * r * Real.exp (-2 * lam r) *
      (deriv (deriv μ) r + (deriv μ r - deriv lam r) * (deriv μ r + 1 / r)) =
      2 * r * Real.exp (-2 * lam r) * (8 * Real.pi * pT r * Real.exp (2 * lam r)) := by
    calc 2 * r * Real.exp (-2 * lam r) *
          (deriv (deriv μ) r + (deriv μ r - deriv lam r) * (deriv μ r + 1 / r))
        = Real.exp (-2 * lam r) * (2 * r * deriv (deriv μ) r + 2 * deriv μ r -
            2 * deriv lam r * (2 * r * deriv μ r + 1)) +
          deriv μ r * ((Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1) +
            (Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1)) := by
          field_simp [hr]
          ring
      _ = 16 * Real.pi * r * pT r := by
          rw [heq_deriv, htov_mul]
          ring
      _ = 2 * r * (Real.exp (-2 * lam r) * Real.exp (2 * lam r) * (8 * Real.pi * pT r)) := by
          rw [← Real.exp_add, show -2 * lam r + 2 * lam r = 0 by ring, Real.exp_zero, one_mul]
          ring
      _ = 2 * r * Real.exp (-2 * lam r) * (8 * Real.pi * pT r * Real.exp (2 * lam r)) := by ring
  have hfac : 2 * r * Real.exp (-2 * lam r) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hr) (Real.exp_ne_zero _)
  exact mul_left_cancel₀ hfac hcancel

/-- Conversely, any solution `(μ, λ)` of the full Einstein equations (`einsteinEq12`,
`einsteinEq22`, `einsteinEq4`) at `r ≠ 0` satisfies the TOV conservation law `tovConservation`. -/
theorem tov_of_einsteinEq12_22_4 {μ lam ρ p pT : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hμ' : DifferentiableAt ℝ (deriv μ) r)
    (hlam : DifferentiableAt ℝ lam r) (hp : DifferentiableAt ℝ p r)
    (hee12 : einsteinEq12 lam ρ r)
    (hee22 : ∀ᶠ s in 𝓝 r, einsteinEq22 μ lam p s)
    (hee4 : einsteinEq4 μ lam pT r) :
    tovConservation μ ρ p pT r := by
  have hlhs := hasDerivAt_ee22_lhs hμ' hlam
  have hrhs := (hasDerivAt_eight_pi_sq_mul hp).congr_of_eventuallyEq
    (hee22.mono fun s hs ↦ (einsteinEq22_iff μ lam p s).mp hs)
  have heq_deriv : Real.exp (-2 * lam r) * (2 * r * deriv (deriv μ) r + 2 * deriv μ r -
      2 * deriv lam r * (2 * r * deriv μ r + 1)) =
      8 * Real.pi * (r ^ 2 * deriv p r + 2 * r * p r) :=
    hlhs.unique hrhs
  have h8ρ : 8 * Real.pi * r ^ 2 * ρ r =
      Real.exp (-2 * lam r) * (2 * r * deriv lam r - 1) + 1 := hee12.symm
  have h8p : 8 * Real.pi * r ^ 2 * p r =
      Real.exp (-2 * lam r) * (2 * r * deriv μ r + 1) - 1 := hee22.self_of_nhds.symm
  have h16pT : 16 * Real.pi * r * pT r =
      2 * r * Real.exp (-2 * lam r) * (8 * Real.pi * pT r * Real.exp (2 * lam r)) := by
    calc 16 * Real.pi * r * pT r
        = 2 * r * (Real.exp (-2 * lam r) * Real.exp (2 * lam r) * (8 * Real.pi * pT r)) := by
          rw [← Real.exp_add, show -2 * lam r + 2 * lam r = 0 by ring, Real.exp_zero, one_mul]
          ring
      _ = 2 * r * Real.exp (-2 * lam r) * (8 * Real.pi * pT r * Real.exp (2 * lam r)) := by ring
  rw [← hee4] at h16pT
  have hcomb : 8 * Real.pi * r ^ 2 *
      (deriv p r + (2 / r) * (p r - pT r) + deriv μ r * (ρ r + p r)) = 0 := by
    calc 8 * Real.pi * r ^ 2 *
          (deriv p r + (2 / r) * (p r - pT r) + deriv μ r * (ρ r + p r))
        = 8 * Real.pi * (r ^ 2 * deriv p r + 2 * r * p r) - 16 * Real.pi * r * pT r +
            deriv μ r * (8 * Real.pi * r ^ 2 * ρ r + 8 * Real.pi * r ^ 2 * p r) := by
          field_simp [hr]
          ring
      _ = 0 := by
          rw [← heq_deriv, h16pT, h8ρ, h8p]
          field_simp [hr]
          ring
  have hpre : 8 * Real.pi * r ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 hr)
  exact (mul_eq_zero.mp hcomb).resolve_left hpre

end EinsteinEquationsAndTOV

end Papers.arxiv_2102_08170
