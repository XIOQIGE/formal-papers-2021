module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Cen, Francisco Correa, Andreas Fring,
   Takanobu Taira, "Stability in integrable nonlocal nonlinear equations", arXiv:2112.12206
   (v1), https://arxiv.org/abs/2112.12206, DOI: https://doi.org/10.1016/j.physleta.2022.128060.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2112_12206.HirotaHamiltonian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Standard Oscillatory One-Soliton Stability for the Nonlocal Hirota Equation

Formalization of the first half of Section 2.2.2 of Julia Cen, Francisco Correa, Andreas Fring,
and Takanobu Taira, *Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`,
`NonlocalStability.tex`, lines 229–240):

## Main declarations

* `oscOneSoliton`, `oscNonstOneSolitonC`, `oscPertOdd`, `oscPertEven`,
  `oscPertEven_eq_mul_oscOneSoliton`, `nonstToSt_conversion`, `errata_line233_counterexample`:
  standard oscillatory one-soliton, odd and even perturbations, repaired parameter/coordinate
  conversion `x ↦ x + π / (2 μ)`, and counterexample to `x ↦ x - i π / (2 μ)`.
* `oscOneSoliton_sol`, `sin_oscArg_ne_zero`, `oscOneSoliton_sol_of_ne_zero`,
  `oscPertOdd_linSol`, `oscPertOdd_linSol_of_ne_zero`, `oscPertEven_linSol`,
  `oscPertEven_linSol_of_ne_zero`, `oscPertOdd_not_isHirotaSol`, `oscPertEven_not_isHirotaSol`:
  nonlinear and linearized nonlocal Hirota PDE solutions and genuine-perturbation proofs.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, Section 2.2.2):
  - Eq. (233) (parameter and coordinate conversion): `oscNonstOneSolitonC`,
    `nonstToSt_conversion`, `errata_line233_counterexample`.
  - Eqs. (237)–(238) and Sturm–Liouville / cubic NLS perturbation analysis:
    `oscOneSoliton`, `oscPertOdd`, `oscPertEven`, `oscOneSoliton_sol`, `oscPertOdd_linSol`,
    `oscPertEven_linSol`, `oscPertOdd_not_isHirotaSol`, `oscPertEven_not_isHirotaSol`.

## Formalization Notes

* In `NonlocalStability.tex` (`arXiv:2112.12206v1`, line 233),
  `i q_{\mathrm{nonst,s}}^{(1)}[\mu \to i\mu, x \to x - i\pi/(2\mu)] = q_{\mathrm{st,s}}^{(1)}`
  uses the imaginary shift `x - i\pi/(2\mu)`, which yields `cosh(i\mu x + \pi/2)` in the
  denominator rather than `-i sinh(\mu x)`; the valid real shift `x \mapsto x + \pi/(2\mu)` is
  proved in `nonstToSt_conversion`, and `errata_line233_counterexample` refutes the printed
  identity at `α = 0, δ = 0, μ = 1, x = π / 2, t = 0`.
-/

noncomputable section

public section

namespace Papers.arxiv_2112_12206

open Filter Set
open scoped ComplexConjugate Topology

/-! ### Oscillatory one-soliton, perturbations, and parameter conversion -/

/-- Simplified standard oscillatory one-soliton solution
`q_{st,s}^{(1)}(x, t) = μ e^{-i α μ^2 t} csc[μ (x + i δ μ^2 t)]`. -/
def oscOneSoliton (α δ μ x t : ℝ) : ℂ :=
  (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `oscOneSoliton`. -/
theorem oscOneSoliton_def (α δ μ x t : ℝ) :
    oscOneSoliton α δ μ x t =
      (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by rfl

/-- Complex-parameter analytic continuation of the simplified nonstandard one-soliton solution
`q_{nonst,s}^{(1)}(α, δ, μ, x, t) = μ e^{i α μ^2 t} sech[μ (x - i δ μ^2 t)]`. -/
def oscNonstOneSolitonC (α δ : ℝ) (μ x : ℂ) (t : ℝ) : ℂ :=
  μ * Complex.exp (Complex.I * (α : ℂ) * μ ^ 2 * (t : ℂ)) *
    Complex.sech (μ * (x - Complex.I * (δ : ℂ) * μ ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `oscNonstOneSolitonC`. -/
theorem oscNonstOneSolitonC_def (α δ : ℝ) (μ x : ℂ) (t : ℝ) :
    oscNonstOneSolitonC α δ μ x t =
      μ * Complex.exp (Complex.I * (α : ℂ) * μ ^ 2 * (t : ℂ)) *
        Complex.sech (μ * (x - Complex.I * (δ : ℂ) * μ ^ 2 * (t : ℂ))) := by rfl

/-- Odd-origin oscillatory perturbation
`σ_o(x, t) = i a e^{-i α μ^2 t} csc[μ (x + i δ μ^2 t)] cot[μ (x + i δ μ^2 t)]`. -/
def oscPertOdd (α δ μ a x t : ℝ) : ℂ :=
  Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
    Complex.cot ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `oscPertOdd`. -/
theorem oscPertOdd_def (α δ μ a x t : ℝ) :
    oscPertOdd α δ μ a x t =
      Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
        Complex.cot ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by rfl

/-- Unit-amplitude `a = 1` specialization of `oscPertOdd`. -/
theorem oscPertOdd_one (α δ μ x t : ℝ) :
    oscPertOdd α δ μ 1 x t =
      Complex.I * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
        Complex.cot ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by
  rw [oscPertOdd_def]; simp

/-- Scaling linearity of `oscPertOdd` in the perturbation amplitude. -/
theorem oscPertOdd_smul (α δ μ ε a x t : ℝ) :
    oscPertOdd α δ μ (ε * a) x t = (ε : ℂ) * oscPertOdd α δ μ a x t := by
  rw [oscPertOdd_def, oscPertOdd_def]; push_cast; ring

/-- Even-origin oscillatory perturbation
`σ_e(x, t) = i a e^{-i α μ^2 t} csc[μ (x + i δ μ^2 t)]`. -/
def oscPertEven (α δ μ a x t : ℝ) : ℂ :=
  Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `oscPertEven`. -/
theorem oscPertEven_def (α δ μ a x t : ℝ) :
    oscPertEven α δ μ a x t =
      Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by rfl

/-- Unit-amplitude `a = 1` specialization of `oscPertEven`. -/
theorem oscPertEven_one (α δ μ x t : ℝ) :
    oscPertEven α δ μ 1 x t =
      Complex.I * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by
  rw [oscPertEven_def]; simp

/-- Scaling linearity of `oscPertEven` in the perturbation amplitude. -/
theorem oscPertEven_smul (α δ μ ε a x t : ℝ) :
    oscPertEven α δ μ (ε * a) x t = (ε : ℂ) * oscPertEven α δ μ a x t := by
  rw [oscPertEven_def, oscPertEven_def]; push_cast; ring

/-- Proportionality `σ_e = (i a / μ) q_{st,s}^{(1)}` for `μ ≠ 0`. -/
theorem oscPertEven_eq_mul_oscOneSoliton (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    oscPertEven α δ μ a x t = (Complex.I * (a : ℂ) / (μ : ℂ)) * oscOneSoliton α δ μ x t := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [oscPertEven_def, oscOneSoliton_def]; field_simp [hμc]

/-- Repaired parameter and coordinate conversion from `q_{nonst,s}^{(1)}` to `q_{st,s}^{(1)}`
via `μ ↦ i μ` and `x ↦ x + π / (2 μ)` for `μ ≠ 0`. -/
theorem nonstToSt_conversion {μ : ℝ} (hμ : μ ≠ 0) (α δ x t : ℝ) :
    Complex.I * oscNonstOneSolitonC α δ (Complex.I * (μ : ℂ))
        ((x : ℂ) + (Real.pi : ℂ) / (2 * (μ : ℂ))) t =
      oscOneSoliton α δ μ x t := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [oscNonstOneSolitonC_def, oscOneSoliton_def]
  have hsq : (Complex.I * (μ : ℂ)) ^ 2 = -((μ : ℂ) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  rw [show Complex.I * (α : ℂ) * (Complex.I * (μ : ℂ)) ^ 2 * (t : ℂ) =
      -Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) by rw [hsq]; ring,
    show Complex.I * (μ : ℂ) * ((x : ℂ) + (Real.pi : ℂ) / (2 * (μ : ℂ)) -
        Complex.I * (δ : ℂ) * (Complex.I * (μ : ℂ)) ^ 2 * (t : ℂ)) =
      Complex.I * ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) +
        Complex.I * (Real.pi : ℂ) / 2 by rw [hsq]; field_simp [hμc]; ring,
    Complex.sech_I_mul_add_I_mul_pi_div_two]
  calc _ = -(Complex.I * Complex.I) * (μ : ℂ) *
          Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
          Complex.csc ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) := by
        ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- Counterexample to the printed conversion shift `x ↦ x - i π / (2 μ)` (`arXiv:2112.12206v1`,
line 233): at `α = 0, δ = 0, μ = 1, x = π / 2, t = 0`, the printed LHS has `re = 0` while the
RHS equals `1`. -/
theorem errata_line233_counterexample :
    let lhs := Complex.I * oscNonstOneSolitonC 0 0 (Complex.I * 1)
      ((Real.pi / 2 : ℝ) - Complex.I * (Real.pi : ℂ) / (2 * 1)) 0
    let rhs := oscOneSoliton 0 0 1 (Real.pi / 2) 0
    lhs.re = 0 ∧ rhs = 1 ∧ lhs ≠ rhs := by
  intro lhs rhs
  have hsh_ne : (Real.sinh (Real.pi / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hlhs_re : lhs.re = 0 := by
    have hlhs_eq : lhs = Complex.I / (Real.sinh (Real.pi / 2) : ℂ) := by
      dsimp only [lhs]; rw [oscNonstOneSolitonC_def]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, Complex.exp_zero, mul_one]
      rw [show Complex.I * (↑(Real.pi / 2) - Complex.I * (Real.pi : ℂ) / 2) =
          (Real.pi / 2 : ℂ) + Complex.I * (Real.pi : ℂ) / 2 by
          push_cast
          calc _ = (Real.pi : ℂ) / 2 * Complex.I - (Complex.I * Complex.I) * Real.pi / 2 := by
                ring
            _ = _ := by rw [Complex.I_mul_I]; ring,
        Complex.sech_def, Complex.cosh_add_I_mul_pi_div_two,
        show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sinh]
      field_simp [hsh_ne]
    rw [hlhs_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hrhs_eq : rhs = 1 := by
    dsimp only [rhs]; rw [oscOneSoliton_def, Complex.csc_def]; simp [Complex.sin_pi_div_two]
  refine ⟨hlhs_re, hrhs_eq, fun h ↦ ?_⟩
  have hre := congrArg Complex.re h; rw [hlhs_re, hrhs_eq, Complex.one_re] at hre
  exact zero_ne_one hre

/-! ### Analyticity, derivatives, nonlinear PDE, and linearized stability -/

private lemma isOpen_sin_ne_zero : IsOpen {z : ℂ | Complex.sin z ≠ 0} :=
  isOpen_ne.preimage Complex.continuous_sin

private lemma contDiffOn_csc_open : ContDiffOn ℂ 3 Complex.csc {z : ℂ | Complex.sin z ≠ 0} := by
  rw [show Complex.csc = fun z ↦ (Complex.sin z)⁻¹ from funext Complex.csc_def]
  exact Complex.contDiff_sin.contDiffOn.inv fun _ hz ↦ hz

private lemma contDiffOn_csc_mul_cot_open :
    ContDiffOn ℂ 3 (fun z ↦ Complex.csc z * Complex.cot z) {z : ℂ | Complex.sin z ≠ 0} := by
  rw [show Complex.cot = fun z ↦ Complex.cos z / Complex.sin z from
    funext Complex.cot_eq_cos_div_sin]
  exact contDiffOn_csc_open.mul
    (Complex.contDiff_cos.contDiffOn.div Complex.contDiff_sin.contDiffOn fun _ hz ↦ hz)

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_oscArg_space (δ μ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (μ : ℂ) * coordZBar δ μ y t) (μ : ℂ) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ coordZBar δ μ y t) 1 x :=
    ((hasDerivAt_ofReal x).add_const _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ coordZBar_def δ μ y t)
  simpa [mul_one] using h2.const_mul (μ : ℂ)

private lemma hasDerivAt_oscArg_time (δ μ x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (μ : ℂ) * coordZBar δ μ x s)
      (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) t := by
  have h1 := ((hasDerivAt_ofReal t).const_mul
    (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun s : ℝ ↦ coordZBar δ μ x s) (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2) t :=
    (h1.const_add (x : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ coordZBar_def δ μ x s)
  exact (h2.const_mul (μ : ℂ)).congr_deriv (by ring)

private lemma eventuallyEq_oscArg_space {U : Set ℂ} (hU : IsOpen U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZBar δ μ x t ∈ U) : ∀ᶠ y in nhds x, (μ : ℂ) * coordZBar δ μ y t ∈ U :=
  (show Continuous fun y : ℝ ↦ (μ : ℂ) * coordZBar δ μ y t by
    simp only [coordZBar_def]; fun_prop).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)

private lemma eventuallyEq_oscArg_time {U : Set ℂ} (hU : IsOpen U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZBar δ μ x t ∈ U) : ∀ᶠ s in nhds t, (μ : ℂ) * coordZBar δ μ x s ∈ U :=
  (show Continuous fun s : ℝ ↦ (μ : ℂ) * coordZBar δ μ x s by
    simp only [coordZBar_def]; fun_prop).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)

private lemma contDiffOn_complex_layers {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℂ 3 f U) : DifferentiableOn ℂ f U ∧
      DifferentiableOn ℂ (deriv f) U ∧ DifferentiableOn ℂ (deriv (deriv f)) U :=
  let hf1 := hf.deriv_of_isOpen hU (m := 2) (by decide)
  ⟨hf.differentiableOn (by decide), hf1.differentiableOn (by decide),
    (hf1.deriv_of_isOpen hU (m := 1) (by decide)).differentiableOn (by decide)⟩

private lemma dxC_osc_of_eqOn {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (g : ℝ → ℝ → ℂ) (c : ℂ) (δ μ t : ℝ)
    (hg : ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U → g y t = c * F ((μ : ℂ) * coordZBar δ μ y t)) :
    ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC g y t = (c * (μ : ℂ)) * deriv F ((μ : ℂ) * coordZBar δ μ y t) := fun y hy ↦ by
  have hd := (((hF.differentiableAt (hU.mem_nhds hy)).hasDerivAt.scomp y
    (hasDerivAt_oscArg_space δ μ y t)).const_mul c).congr_of_eventuallyEq
    ((eventuallyEq_oscArg_space hU δ μ y t hy).mono fun z hz ↦ hg z hz)
  rw [dxC_def, hd.deriv, smul_eq_mul]; ring

private lemma osc_dx_tower {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : ContDiffOn ℂ 3 F U) (g : ℝ → ℝ → ℂ) (c : ℂ) (δ μ t : ℝ)
    (hg : ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U → g y t = c * F ((μ : ℂ) * coordZBar δ μ y t)) :
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC g y t = (c * (μ : ℂ)) * deriv F ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC2 g y t = (c * (μ : ℂ) ^ 2) * deriv (deriv F) ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC3 g y t = (c * (μ : ℂ) ^ 3) * deriv (deriv (deriv F)) ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U → DifferentiableAt ℝ (fun z ↦ g z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC g z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 g z t) y) := by
  obtain ⟨hF0, hF1, hF2⟩ := contDiffOn_complex_layers hU hF
  have h1 := dxC_osc_of_eqOn hU hF0 g c δ μ t hg
  have h2 := dxC_osc_of_eqOn hU hF1 (dxC g) (c * (μ : ℂ)) δ μ t h1
  have h3 := dxC_osc_of_eqOn hU hF2 (dxC2 g) (c * (μ : ℂ) * (μ : ℂ)) δ μ t
    (fun y hy ↦ by simpa [dxC2_def] using h2 y hy)
  refine ⟨h1, fun y hy ↦ by rw [dxC2_def, h2 y hy]; ring,
    fun y hy ↦ by rw [dxC3_def, h3 y hy]; ring, fun y hy ↦ ?_⟩
  have hd (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H U) :=
    ((hH.differentiableAt (hU.mem_nhds hy)).hasDerivAt.scomp y
      (hasDerivAt_oscArg_space δ μ y t)).differentiableAt
  have hev := eventuallyEq_oscArg_space hU δ μ y t hy
  exact ⟨((hd _ hF0).const_mul c).congr_of_eventuallyEq (hev.mono fun z hz ↦ hg z hz),
    ((hd _ hF1).const_mul _).congr_of_eventuallyEq (hev.mono fun z hz ↦ h1 z hz),
    ((hd _ hF2).const_mul _).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ by simp only [dxC2_def]; exact h2 z hz)⟩

private lemma osc_time_deriv {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (g : ℝ → ℝ → ℂ) (c₀ : ℂ) (α δ μ x t : ℝ)
    (hg : ∀ s : ℝ, (μ : ℂ) * coordZBar δ μ x s ∈ U →
      g x s = c₀ * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        F ((μ : ℂ) * coordZBar δ μ x s)) (hx : (μ : ℂ) * coordZBar δ μ x t ∈ U) :
    DifferentiableAt ℝ (fun s ↦ g x s) t ∧
    dtC g x t = c₀ * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * F ((μ : ℂ) * coordZBar δ μ x t) +
        Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * deriv F ((μ : ℂ) * coordZBar δ μ x t)) := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ F ((μ : ℂ) * coordZBar δ μ x s))
      ((Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) * deriv F ((μ : ℂ) * coordZBar δ μ x t)) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hF.differentiableAt (hU.mem_nhds hx)).hasDerivAt.scomp t (hasDerivAt_oscArg_time δ μ x t)
  have hphase : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)))
      ((-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2) *
        Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) t := by
    convert ((hasDerivAt_ofReal t).const_mul (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2)).cexp
      using 1; ring
  have hev : (fun s : ℝ ↦ g x s) =ᶠ[nhds t] fun s ↦
      c₀ * (Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        F ((μ : ℂ) * coordZBar δ μ x s)) := by
    filter_upwards [eventuallyEq_oscArg_time hU δ μ x t hx] with s hs
    rw [hg s hs]; ring
  have hmul := ((hphase.mul hcomp).const_mul c₀).congr_of_eventuallyEq hev
  exact ⟨hmul.differentiableAt, by rw [dtC_def, hmul.deriv]; ring⟩

private lemma oscOneSoliton_eq_coordZBar (α δ μ x t : ℝ) : oscOneSoliton α δ μ x t =
    (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x t) := by rw [oscOneSoliton_def, coordZBar_def]

private lemma oscPertOdd_eq_coordZBar (α δ μ a x t : ℝ) : oscPertOdd α δ μ a x t =
    Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      (Complex.csc ((μ : ℂ) * coordZBar δ μ x t) *
        Complex.cot ((μ : ℂ) * coordZBar δ μ x t)) := by rw [oscPertOdd_def, coordZBar_def]; ring

private lemma oscPertEven_eq_coordZBar (α δ μ a x t : ℝ) : oscPertEven α δ μ a x t =
    Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x t) := by rw [oscPertEven_def, coordZBar_def]

private lemma parityConj_oscArg (δ μ x t : ℝ) :
    (μ : ℂ) * coordZBar δ μ (-x) t = -starRingEnd ℂ ((μ : ℂ) * coordZBar δ μ x t) := by
  rw [coordZBar_def, coordZBar_def]
  simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma cot_neg (z : ℂ) : Complex.cot (-z) = -Complex.cot z := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg,
    div_neg]

private lemma cot_conj (z : ℂ) : Complex.cot (starRingEnd ℂ z) = starRingEnd ℂ (Complex.cot z) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, map_div₀, Complex.cos_conj,
    Complex.sin_conj]

private lemma cexp_neg_imag_conj (α μ t : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma cexp_imag_pair (α μ t : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add, show -Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) +
    Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) = 0 by ring, Complex.exp_zero]

private lemma parityConj_oscOneSoliton (α δ μ x t : ℝ) : parityConj (oscOneSoliton α δ μ) x t =
    -(μ : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x t) := by
  simp only [parityConj_def, oscOneSoliton_eq_coordZBar, parityConj_oscArg, map_mul, map_neg,
    Complex.conj_ofReal, cexp_neg_imag_conj, Complex.csc_neg, ← Complex.csc_conj,
    Complex.conj_conj]; ring

private lemma parityConj_oscPertOdd (α δ μ a x t : ℝ) : parityConj (oscPertOdd α δ μ a) x t =
    -Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      (Complex.csc ((μ : ℂ) * coordZBar δ μ x t) *
        Complex.cot ((μ : ℂ) * coordZBar δ μ x t)) := by
  simp only [parityConj_def, oscPertOdd_eq_coordZBar, parityConj_oscArg, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, cexp_neg_imag_conj, Complex.csc_neg, cot_neg,
    ← Complex.csc_conj, ← cot_conj, Complex.conj_conj]; ring

private lemma parityConj_oscPertEven (α δ μ a x t : ℝ) : parityConj (oscPertEven α δ μ a) x t =
    Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x t) := by
  simp only [parityConj_def, oscPertEven_eq_coordZBar, parityConj_oscArg, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, cexp_neg_imag_conj, Complex.csc_neg,
    ← Complex.csc_conj, Complex.conj_conj]; ring

private def oscAux1 (u ψ : ℂ → ℂ) (κ par : ℝ) (ξ : ℂ) : ℂ :=
  (2 * (κ : ℂ) * ((par : ℂ) + 2) * u ξ ^ 2 + 1) * ψ ξ + deriv (deriv ψ) ξ

private def oscAux2 (u ψ : ℂ → ℂ) (κ par μ : ℝ) (ξ : ℂ) : ℂ :=
  (μ : ℂ) * (-6 * (κ : ℂ) * ((par : ℂ) + 1) * u ξ * deriv u ξ * ψ ξ -
    (1 + 6 * (κ : ℂ) * u ξ ^ 2) * deriv ψ ξ - deriv (deriv (deriv ψ)) ξ)

private lemma deriv_oscAux1_add_oscAux2 (κ par μ : ℝ) {U : Set ℂ} (hU : IsOpen U) {u ψ : ℂ → ℂ}
    (hu : ContDiffOn ℂ 1 u U) (hψ : ContDiffOn ℂ 3 ψ U) {ξ : ℂ} (hξ : ξ ∈ U) :
    (μ : ℂ) * deriv (oscAux1 u ψ κ par) ξ + oscAux2 u ψ κ par μ ξ =
      2 * (κ : ℂ) * ((par : ℂ) - 1) * (μ : ℂ) * u ξ * wronskian u ψ ξ := by
  have hu0 := ((hu.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hξ)).hasDerivAt
  obtain ⟨hψ0, _, hψ2⟩ := contDiffOn_complex_layers hU hψ
  have haux := (((hu0.fun_pow 2).const_mul (2 * (κ : ℂ) * ((par : ℂ) + 2)) |>.add_const 1).mul
    (hψ0.differentiableAt (hU.mem_nhds hξ)).hasDerivAt).add
    (hψ2.differentiableAt (hU.mem_nhds hξ)).hasDerivAt
  change HasDerivAt (oscAux1 u ψ κ par) _ ξ at haux
  rw [haux.deriv, oscAux2, wronskian_def]; norm_num; ring

private lemma hirotaLinResidual_osc_ansatz (α δ κ μ a par : ℝ) {U : Set ℂ} (hU : IsOpen U)
    {u ψ : ℂ → ℂ} (hu : ContDiffOn ℂ 3 u U) (hψ : ContDiffOn ℂ 3 ψ U)
    (q₀ σ : ℝ → ℝ → ℂ) (x t : ℝ) (hx : (μ : ℂ) * coordZBar δ μ x t ∈ U)
    (hq₀ : ∀ y s, (μ : ℂ) * coordZBar δ μ y s ∈ U →
      q₀ y s = (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        u ((μ : ℂ) * coordZBar δ μ y s))
    (hσ : ∀ y s, (μ : ℂ) * coordZBar δ μ y s ∈ U →
      σ y s = Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        ψ ((μ : ℂ) * coordZBar δ μ y s))
    (hq₀_conj : parityConj q₀ x t = -(μ : ℂ) *
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) * u ((μ : ℂ) * coordZBar δ μ x t))
    (hσ_conj : parityConj σ x t = -Complex.I * (a : ℂ) *
      Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) * (par : ℂ) *
      ψ ((μ : ℂ) * coordZBar δ μ x t)) :
    hirotaLinResidual α δ κ q₀ σ x t = Complex.I * (a : ℂ) * (μ : ℂ) ^ 2 *
      Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      ((α : ℂ) * oscAux1 u ψ κ par ((μ : ℂ) * coordZBar δ μ x t) +
        (δ : ℂ) * oscAux2 u ψ κ par μ ((μ : ℂ) * coordZBar δ μ x t)) := by
  set E : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Ep : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set ξ : ℂ := (μ : ℂ) * coordZBar δ μ x t
  obtain ⟨hq1, _, _, _⟩ := osc_dx_tower hU hu q₀ ((μ : ℂ) * E) δ μ t
    (fun y hy ↦ by simpa [E, mul_assoc] using hq₀ y t hy)
  obtain ⟨hσ1, hσ2, hσ3, _⟩ := osc_dx_tower hU hψ σ (Complex.I * (a : ℂ) * E) δ μ t
    (fun y hy ↦ by simpa [E, mul_assoc] using hσ y t hy)
  obtain ⟨_, hdt_σ⟩ := osc_time_deriv hU (hψ.differentiableOn (by decide)) σ
    (Complex.I * (a : ℂ)) α δ μ x t (fun s hs ↦ by simpa [mul_assoc] using hσ x s hs) hx
  rw [hirotaLinResidual_def, hdt_σ, hq₀ x t hx, hσ x t hx, hq1 x hx, hσ1 x hx, hσ2 x hx,
    hσ3 x hx, hq₀_conj, hσ_conj, oscAux1, oscAux2]
  calc _ = Complex.I * (a : ℂ) * (μ : ℂ) ^ 2 * E *
          ((α : ℂ) * ((2 * (κ : ℂ) * ((par : ℂ) * (E * Ep) + 2 * (E * Ep)) * u ξ ^ 2 -
              Complex.I ^ 2) * ψ ξ + deriv (deriv ψ) ξ) +
            (δ : ℂ) * ((μ : ℂ) * (-6 * (κ : ℂ) * ((par : ℂ) * (E * Ep) + (E * Ep)) *
                u ξ * deriv u ξ * ψ ξ - (-Complex.I ^ 2 + 6 * (κ : ℂ) * (E * Ep) * u ξ ^ 2) *
                deriv ψ ξ - deriv (deriv (deriv ψ)) ξ))) := by ring
    _ = _ := by rw [cexp_imag_pair, Complex.I_sq]; ring

private lemma deriv_eq_zero_of_eqOn_sin {f : ℂ → ℂ}
    (hf : ∀ ξ, Complex.sin ξ ≠ 0 → f ξ = 0) {ξ : ℂ} (hξ : Complex.sin ξ ≠ 0) : deriv f ξ = 0 :=
  (Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_sin_ne_zero.mem_nhds hξ) hf)).trans (deriv_const ξ (0 : ℂ))

/-- Pointwise PDE solution theorem for `oscOneSoliton`: solves the nonlocal Hirota equation
with `κ = -1` wherever `Complex.sin (μ * (x + i δ μ^2 t)) ≠ 0`. -/
theorem oscOneSoliton_sol (α δ μ x t : ℝ)
    (hsin :
      Complex.sin ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠ 0) :
    hirotaResidual α δ (-1) (oscOneSoliton α δ μ) x t = 0 := by
  have hx : (μ : ℂ) * coordZBar δ μ x t ∈ {z : ℂ | Complex.sin z ≠ 0} := by
    simpa [coordZBar_def] using hsin
  set E : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Ep : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set ξ : ℂ := (μ : ℂ) * coordZBar δ μ x t
  obtain ⟨hu0, _, hu2⟩ := contDiffOn_complex_layers isOpen_sin_ne_zero contDiffOn_csc_open
  obtain ⟨hdx1, hdx2, hdx3, _⟩ := osc_dx_tower isOpen_sin_ne_zero contDiffOn_csc_open
    (oscOneSoliton α δ μ) ((μ : ℂ) * E) δ μ t
    (fun y _ ↦ by simpa [E, mul_assoc] using oscOneSoliton_eq_coordZBar α δ μ y t)
  obtain ⟨_, hdt⟩ := osc_time_deriv isOpen_sin_ne_zero hu0 (oscOneSoliton α δ μ) (μ : ℂ) α δ μ
    x t (fun s _ ↦ by simpa [mul_assoc] using oscOneSoliton_eq_coordZBar α δ μ x s) hx
  have hode : ∀ z, Complex.sin z ≠ 0 →
      Complex.csc z + deriv (deriv Complex.csc) z - 2 * Complex.csc z ^ 3 = 0 := fun z hz ↦ by
    rw [Complex.deriv_deriv_csc hz]; ring
  have hd_term : deriv Complex.csc ξ + deriv (deriv (deriv Complex.csc)) ξ -
      6 * Complex.csc ξ ^ 2 * deriv Complex.csc ξ = 0 := by
    have hmem := isOpen_sin_ne_zero.mem_nhds hx
    have heq := (((hu0.differentiableAt hmem).hasDerivAt.add
      (hu2.differentiableAt hmem).hasDerivAt).sub
      (((hu0.differentiableAt hmem).hasDerivAt.pow 3).const_mul (2 : ℂ))).deriv
    change deriv (fun z ↦ Complex.csc z + deriv (deriv Complex.csc) z -
      2 * Complex.csc z ^ 3) ξ = _ at heq
    rw [deriv_eq_zero_of_eqOn_sin hode hx] at heq; norm_num at heq; linear_combination -heq
  rw [hirotaResidual_def, hdt, oscOneSoliton_eq_coordZBar, hdx1 x hx, hdx2 x hx, hdx3 x hx,
    parityConj_oscOneSoliton]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  calc _ = (μ : ℂ) ^ 3 * E * ((α : ℂ) * (-Complex.I ^ 2 * Complex.csc ξ +
            deriv (deriv Complex.csc) ξ - 2 * (E * Ep) * Complex.csc ξ ^ 3) -
          (δ : ℂ) * (μ : ℂ) * (-Complex.I ^ 2 * deriv Complex.csc ξ +
            deriv (deriv (deriv Complex.csc)) ξ -
            6 * (E * Ep) * Complex.csc ξ ^ 2 * deriv Complex.csc ξ)) := by
          dsimp only [E, Ep, ξ]; ring
    _ = (μ : ℂ) ^ 3 * E * ((α : ℂ) * (Complex.csc ξ + deriv (deriv Complex.csc) ξ -
            2 * Complex.csc ξ ^ 3) - (δ : ℂ) * (μ : ℂ) * (deriv Complex.csc ξ +
            deriv (deriv (deriv Complex.csc)) ξ -
              6 * Complex.csc ξ ^ 2 * deriv Complex.csc ξ)) := by
          rw [cexp_imag_pair, Complex.I_sq]; ring
    _ = 0 := by rw [hode ξ hx, hd_term]; ring

/-- Sufficient nonvanishing criterion `sin(μ(x + i δ μ^2 t)) ≠ 0` when `μ ≠ 0`, `δ ≠ 0`,
and `t ≠ 0`. -/
theorem sin_oscArg_ne_zero {μ δ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    Complex.sin ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠ 0 := by
  apply Complex.sin_ne_zero_of_im_ne_zero
  rw [show ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))).im =
      δ * μ ^ 3 * t by simp [Complex.mul_im, Complex.add_im, sq]; ring]
  exact mul_ne_zero (mul_ne_zero hδ (pow_ne_zero 3 hμ)) ht

/-- Global PDE solution property of `oscOneSoliton` on `ℝ` whenever `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscOneSoliton_sol_of_ne_zero (α : ℝ) {δ μ t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    hirotaResidual α δ (-1) (oscOneSoliton α δ μ) x t = 0 :=
  oscOneSoliton_sol α δ μ x t (sin_oscArg_ne_zero hμ hδ ht x)

/-- Pointwise linearized PDE solution theorem for `oscPertOdd`: `σ_o` solves the linearized
nonlocal Hirota equation around `oscOneSoliton` wherever `Complex.sin (μ (x + i δ μ^2 t)) ≠ 0`. -/
theorem oscPertOdd_linSol (α δ μ a x t : ℝ)
    (hsin :
      Complex.sin ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠ 0) :
    hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertOdd α δ μ a) x t = 0 := by
  have hx : (μ : ℂ) * coordZBar δ μ x t ∈ {z : ℂ | Complex.sin z ≠ 0} := by
    simpa [coordZBar_def] using hsin
  have haux1 : ∀ ξ ∈ {z : ℂ | Complex.sin z ≠ 0},
      oscAux1 Complex.csc (fun w ↦ Complex.csc w * Complex.cot w) (-1) 1 ξ = 0 := fun ξ hξ ↦ by
    rw [oscAux1, Complex.deriv_deriv_csc_mul_cot hξ]; push_cast; ring
  have haux2 : oscAux2 Complex.csc (fun w ↦ Complex.csc w * Complex.cot w) (-1) 1 μ
      ((μ : ℂ) * coordZBar δ μ x t) = 0 := by
    have h := deriv_oscAux1_add_oscAux2 (-1) 1 μ isOpen_sin_ne_zero
      (contDiffOn_csc_open.of_le (by decide)) contDiffOn_csc_mul_cot_open hx
    rw [deriv_eq_zero_of_eqOn_sin haux1 hx] at h; norm_num at h; exact h
  rw [hirotaLinResidual_osc_ansatz α δ (-1) μ a 1 isOpen_sin_ne_zero
      contDiffOn_csc_open contDiffOn_csc_mul_cot_open (oscOneSoliton α δ μ)
      (oscPertOdd α δ μ a) x t hx (fun y s _ ↦ oscOneSoliton_eq_coordZBar α δ μ y s)
      (fun y s _ ↦ oscPertOdd_eq_coordZBar α δ μ a y s) (parityConj_oscOneSoliton α δ μ x t)
      (by simpa using parityConj_oscPertOdd α δ μ a x t), haux1 _ hx, haux2]; ring

/-- Global linearized PDE solution property of `oscPertOdd` whenever `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPertOdd_linSol_of_ne_zero (α : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertOdd α δ μ a) x t = 0 :=
  oscPertOdd_linSol α δ μ a x t (sin_oscArg_ne_zero hμ hδ ht x)

/-- Pointwise linearized PDE solution theorem for `oscPertEven`: `σ_e` solves the linearized
nonlocal Hirota equation around `oscOneSoliton` wherever `Complex.sin (μ (x + i δ μ^2 t)) ≠ 0`. -/
theorem oscPertEven_linSol (α δ μ a x t : ℝ)
    (hsin :
      Complex.sin ((μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠ 0) :
    hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertEven α δ μ a) x t = 0 := by
  have hx : (μ : ℂ) * coordZBar δ μ x t ∈ {z : ℂ | Complex.sin z ≠ 0} := by
    simpa [coordZBar_def] using hsin
  have haux1 : ∀ ξ ∈ {z : ℂ | Complex.sin z ≠ 0},
      oscAux1 Complex.csc Complex.csc (-1) (-1) ξ = 0 := fun ξ hξ ↦ by
    rw [oscAux1, Complex.deriv_deriv_csc hξ]; push_cast; ring
  have haux2 : oscAux2 Complex.csc Complex.csc (-1) (-1) μ ((μ : ℂ) * coordZBar δ μ x t) = 0 := by
    have h := deriv_oscAux1_add_oscAux2 (-1) (-1) μ isOpen_sin_ne_zero
      (contDiffOn_csc_open.of_le (by decide)) contDiffOn_csc_open hx
    have hwr : wronskian Complex.csc Complex.csc ((μ : ℂ) * coordZBar δ μ x t) = 0 := by
      rw [wronskian_def]; ring
    rw [deriv_eq_zero_of_eqOn_sin haux1 hx, hwr] at h; norm_num at h; exact h
  rw [hirotaLinResidual_osc_ansatz α δ (-1) μ a (-1) isOpen_sin_ne_zero
      contDiffOn_csc_open contDiffOn_csc_open (oscOneSoliton α δ μ) (oscPertEven α δ μ a) x t hx
      (fun y s _ ↦ oscOneSoliton_eq_coordZBar α δ μ y s)
      (fun y s _ ↦ oscPertEven_eq_coordZBar α δ μ a y s) (parityConj_oscOneSoliton α δ μ x t)
      (by rw [parityConj_oscPertEven]; push_cast; ring), haux1 _ hx, haux2]; ring

/-- Global linearized PDE solution property of `oscPertEven` whenever `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPertEven_linSol_of_ne_zero (α : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) (x : ℝ) :
    hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertEven α δ μ a) x t = 0 :=
  oscPertEven_linSol α δ μ a x t (sin_oscArg_ne_zero hμ hδ ht x)

private lemma dxC_add_const_mul_nhds (q₁ q₂ : ℝ → ℝ → ℂ) (c : ℂ) (x t : ℝ)
    (hq₁ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ q₁ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₁ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₁ z t) y)
    (hq₂ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ q₂ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₂ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₂ z t) y) :
    (∀ᶠ y in nhds x, dxC (fun z s ↦ q₁ z s + c * q₂ z s) y t = dxC q₁ y t + c * dxC q₂ y t) ∧
    (∀ᶠ y in nhds x, dxC2 (fun z s ↦ q₁ z s + c * q₂ z s) y t = dxC2 q₁ y t + c * dxC2 q₂ y t) ∧
    dxC3 (fun z s ↦ q₁ z s + c * q₂ z s) x t = dxC3 q₁ x t + c * dxC3 q₂ x t := by
  have h1 : (fun y ↦ dxC (fun z s ↦ q₁ z s + c * q₂ z s) y t) =ᶠ[nhds x]
      fun y ↦ dxC q₁ y t + c * dxC q₂ y t := by
    filter_upwards [hq₁, hq₂] with y hy1 hy2
    rw [dxC_def, dxC_def, dxC_def, deriv_fun_add hy1.1 (hy2.1.const_mul c), deriv_const_mul_field]
  have h2 : (fun y ↦ dxC2 (fun z s ↦ q₁ z s + c * q₂ z s) y t) =ᶠ[nhds x]
      fun y ↦ dxC2 q₁ y t + c * dxC2 q₂ y t := by
    filter_upwards [h1.eventually_nhds, hq₁, hq₂] with y hy1 hy1' hy2'
    rw [dxC2_def, dxC_def, Filter.EventuallyEq.deriv_eq hy1,
      deriv_fun_add hy1'.2.1 (hy2'.2.1.const_mul c), deriv_const_mul_field]
    simp only [dxC2_def, dxC_def]
  exact ⟨h1, h2, by
    rw [dxC3_def, dxC_def, Filter.EventuallyEq.deriv_eq h2,
      deriv_fun_add hq₁.self_of_nhds.2.2 (hq₂.self_of_nhds.2.2.const_mul c),
      deriv_const_mul_field]; simp only [dxC3_def, dxC_def]⟩

private lemma dxC_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC (fun z s ↦ c * q z s) x t = c * dxC q x t := by rw [dxC_def, dxC_def, deriv_const_mul_field]

private lemma dxC2_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC2 (fun z s ↦ c * q z s) x t = c * dxC2 q x t := by
  simp only [dxC2_def, dxC_def, deriv_const_mul_field]

private lemma dxC3_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC3 (fun z s ↦ c * q z s) x t = c * dxC3 q x t := by
  rw [dxC3_def, dxC_def]; simp_rw [dxC2_const_mul]
  rw [deriv_const_mul_field, ← dxC_def, ← dxC3_def]

private lemma hirotaResidual_add_smul_nhds (α δ κ : ℝ) (q₀ σ : ℝ → ℝ → ℂ) (x t ε : ℝ)
    (hq₀x : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ q₀ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₀ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₀ z t) y)
    (hσx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ σ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC σ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 σ z t) y)
    (hq₀t : DifferentiableAt ℝ (fun s ↦ q₀ x s) t) (hσt : DifferentiableAt ℝ (fun s ↦ σ x s) t) :
    hirotaResidual α δ κ (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t =
      hirotaResidual α δ κ q₀ x t + (ε : ℂ) * hirotaLinResidual α δ κ q₀ σ x t +
        (ε : ℂ) ^ 2 * (-2 * α * κ * (σ x t ^ 2 * parityConj q₀ x t +
            2 * q₀ x t * σ x t * parityConj σ x t) +
          6 * δ * κ * (q₀ x t * parityConj σ x t * dxC σ x t +
            σ x t * parityConj σ x t * dxC q₀ x t + σ x t * parityConj q₀ x t * dxC σ x t)) +
        (ε : ℂ) ^ 3 * (-2 * α * κ * σ x t ^ 2 * parityConj σ x t +
          6 * δ * κ * σ x t * parityConj σ x t * dxC σ x t) := by
  have hdt : dtC (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t = dtC q₀ x t + (ε : ℂ) * dtC σ x t := by
    rw [dtC_def, dtC_def, dtC_def, deriv_fun_add hq₀t (hσt.const_mul (ε : ℂ)),
      deriv_const_mul_field]
  obtain ⟨hdx1, hdx2, hdx3⟩ := dxC_add_const_mul_nhds q₀ σ (ε : ℂ) x t hq₀x hσx
  have hpc : parityConj (fun y s ↦ q₀ y s + (ε : ℂ) * σ y s) x t =
      parityConj q₀ x t + (ε : ℂ) * parityConj σ x t := by simp [parityConj_def]
  rw [hirotaResidual_def, hdt, hdx1.self_of_nhds, hdx2.self_of_nhds, hdx3, hpc,
    hirotaResidual_def, hirotaLinResidual_def]; ring

private lemma hirotaResidual_const_mul (α δ κ : ℝ) (c : ℂ) (q₀ : ℝ → ℝ → ℂ) (x t : ℝ) :
    hirotaResidual α δ κ (fun y s ↦ c * q₀ y s) x t = c * hirotaResidual α δ κ q₀ x t +
      c * (c * starRingEnd ℂ c - 1) * (-2 * α * κ * q₀ x t ^ 2 * parityConj q₀ x t +
        6 * δ * κ * q₀ x t * parityConj q₀ x t * dxC q₀ x t) := by
  rw [hirotaResidual_def, show dtC (fun y s ↦ c * q₀ y s) x t = c * dtC q₀ x t by
      rw [dtC_def, dtC_def, deriv_const_mul_field],
    dxC_const_mul, dxC2_const_mul, dxC3_const_mul,
    show parityConj (fun y s ↦ c * q₀ y s) x t = starRingEnd ℂ c * parityConj q₀ x t by
      simp [parityConj_def], hirotaResidual_def]; ring

private lemma oscOneSoliton_zero_data (α δ μ x : ℝ)
    (hsin : Complex.sin ((μ : ℂ) * coordZBar δ μ x 0) ≠ 0) :
    (∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ oscOneSoliton α δ μ z 0) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC (oscOneSoliton α δ μ) z 0) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC2 (oscOneSoliton α δ μ) z 0) y) ∧
    DifferentiableAt ℝ (fun s ↦ oscOneSoliton α δ μ x s) 0 ∧
    dxC (oscOneSoliton α δ μ) x 0 = -(μ : ℂ) ^ 2 *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x 0) * Complex.cot ((μ : ℂ) * coordZBar δ μ x 0) ∧
    oscOneSoliton α δ μ x 0 = (μ : ℂ) * Complex.csc ((μ : ℂ) * coordZBar δ μ x 0) ∧
    parityConj (oscOneSoliton α δ μ) x 0 = -(μ : ℂ) * Complex.csc ((μ : ℂ) * coordZBar δ μ x 0) ∧
    hirotaResidual α δ (-1) (oscOneSoliton α δ μ) x 0 = 0 := by
  obtain ⟨hF0, _, _⟩ := contDiffOn_complex_layers isOpen_sin_ne_zero contDiffOn_csc_open
  obtain ⟨hdxq, _, _, hq_diff⟩ := osc_dx_tower isOpen_sin_ne_zero contDiffOn_csc_open
    (oscOneSoliton α δ μ) (μ : ℂ) δ μ 0 (fun y _ ↦ by
      simpa using oscOneSoliton_eq_coordZBar α δ μ y 0)
  obtain ⟨hqt, _⟩ := osc_time_deriv isOpen_sin_ne_zero hF0 (oscOneSoliton α δ μ) (μ : ℂ) α δ μ
    x 0 (fun s _ ↦ by simpa [mul_assoc] using oscOneSoliton_eq_coordZBar α δ μ x s) hsin
  refine ⟨(eventuallyEq_oscArg_space isOpen_sin_ne_zero δ μ x 0 hsin).mono hq_diff, hqt,
    by rw [hdxq x hsin, (Complex.hasDerivAt_csc hsin).deriv]; ring,
    by rw [oscOneSoliton_eq_coordZBar]; simp, by rw [parityConj_oscOneSoliton]; simp,
    oscOneSoliton_sol α δ μ x 0 (by simpa [coordZBar_def] using hsin)⟩

private lemma osc_pi_div_four_data {μ : ℝ} (hμ : μ ≠ 0) (δ : ℝ) :
    let x₀ : ℝ := Real.pi / (4 * μ)
    (μ : ℂ) * coordZBar δ μ x₀ 0 = ((Real.pi / 4 : ℝ) : ℂ) ∧
      Complex.sin ((μ : ℂ) * coordZBar δ μ x₀ 0) ≠ 0 ∧
      Complex.csc ((μ : ℂ) * coordZBar δ μ x₀ 0) = (Real.csc (Real.pi / 4) : ℂ) ∧
      Complex.cot ((μ : ℂ) * coordZBar δ μ x₀ 0) = 1 ∧
      Real.csc (Real.pi / 4) ^ 2 = 2 ∧ Real.csc (Real.pi / 4) ≠ 0 := by
  intro x₀
  have harg : (μ : ℂ) * coordZBar δ μ x₀ 0 = ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [coordZBar_def]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
    push_cast [x₀]; field_simp [hμ]
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin_ne : Complex.sin ((μ : ℂ) * coordZBar δ μ x₀ 0) ≠ 0 := by
    rw [harg, ← Complex.ofReal_sin, hsin_pi4]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hu_sq : Real.csc (Real.pi / 4) ^ 2 = 2 := by
    rw [Real.csc_def, inv_pow, hsin_pi4, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  refine ⟨harg, hsin_ne, by rw [harg, ← Complex.ofReal_csc], ?_, hu_sq,
    fun h ↦ by rw [h] at hu_sq; norm_num at hu_sq⟩
  rw [harg, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, hsin_pi4]
  exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))

private lemma csc_mul_cot_deriv_one (z : ℂ) (hz : Complex.sin z ≠ 0) :
    deriv (fun w ↦ Complex.csc w * Complex.cot w) z = Complex.csc z - 2 * Complex.csc z ^ 3 := by
  have hcot : Complex.cot z ^ 2 = Complex.csc z ^ 2 - 1 := by
    linear_combination Complex.cot_sq_add_one hz
  have hd : HasDerivAt (fun w ↦ Complex.csc w * Complex.cot w)
      (-Complex.csc z * Complex.cot z * Complex.cot z + Complex.csc z * -Complex.csc z ^ 2) z :=
    (Complex.hasDerivAt_csc hz).mul (Complex.hasDerivAt_cot hz)
  rw [hd.deriv]
  calc _ = -Complex.csc z * Complex.cot z ^ 2 - Complex.csc z ^ 3 := by ring
    _ = _ := by rw [hcot]; ring

/-- `oscPertOdd` is a genuine perturbation: for `μ ≠ 0`, `ε ≠ 0`, `a ≠ 0`, and `(α, δ) ≠ (0, 0)`,
`oscOneSoliton + ε * oscPertOdd` is not a solution of the nonlocal Hirota PDE. -/
theorem oscPertOdd_not_isHirotaSol (α δ : ℝ) {μ ε a : ℝ}
    (hμ : μ ≠ 0) (hε : ε ≠ 0) (ha : a ≠ 0) (hαδ : α ≠ 0 ∨ δ ≠ 0) :
    ¬ IsHirotaSol α δ (-1)
        (fun x t ↦ oscOneSoliton α δ μ x t + (ε : ℂ) * oscPertOdd α δ μ a x t) := by
  intro hsol
  set x₀ : ℝ := Real.pi / (4 * μ); set u : ℝ := Real.csc (Real.pi / 4)
  obtain ⟨_, hsin_ne, hcsc_val, hcot_val, hu_sq, hu_ne⟩ := osc_pi_div_four_data hμ δ
  have hcsc_u : Complex.csc ((μ : ℂ) * coordZBar δ μ x₀ 0) = (u : ℂ) := hcsc_val
  obtain ⟨hq_diff, hq₀t, hdxq, hq_val, hpcq_val, hresq⟩ :=
    oscOneSoliton_zero_data α δ μ x₀ hsin_ne
  obtain ⟨hG0, _, _⟩ := contDiffOn_complex_layers isOpen_sin_ne_zero contDiffOn_csc_mul_cot_open
  obtain ⟨hdxσ_eq, _, _, hσ_diff⟩ := osc_dx_tower isOpen_sin_ne_zero contDiffOn_csc_mul_cot_open
    (oscPertOdd α δ μ a) (Complex.I * (a : ℂ)) δ μ 0 (fun y _ ↦ by
      simpa using oscPertOdd_eq_coordZBar α δ μ a y 0)
  obtain ⟨hσt, _⟩ := osc_time_deriv isOpen_sin_ne_zero hG0 (oscPertOdd α δ μ a)
    (Complex.I * (a : ℂ)) α δ μ x₀ 0
    (fun s _ ↦ by simpa [mul_assoc] using oscPertOdd_eq_coordZBar α δ μ a x₀ s) hsin_ne
  have hres := hsol x₀ 0
  rw [hirotaResidual_add_smul_nhds α δ (-1) (oscOneSoliton α δ μ) (oscPertOdd α δ μ a) x₀ 0 ε
      hq_diff ((eventuallyEq_oscArg_space isOpen_sin_ne_zero δ μ x₀ 0 hsin_ne).mono hσ_diff)
      hq₀t hσt, hresq,
    oscPertOdd_linSol α δ μ a x₀ 0 (by simpa [x₀, coordZBar_def] using hsin_ne),
    zero_add, mul_zero, zero_add] at hres
  have hu2c : (u : ℂ) ^ 2 = 2 := by exact_mod_cast hu_sq
  have hdxσ : dxC (oscPertOdd α δ μ a) x₀ 0 = -3 * Complex.I * (a : ℂ) * (μ : ℂ) * (u : ℂ) := by
    rw [hdxσ_eq x₀ hsin_ne, csc_mul_cot_deriv_one _ hsin_ne, hcsc_u]
    calc _ = Complex.I * (a : ℂ) * (μ : ℂ) * ((u : ℂ) - 2 * (u : ℂ) ^ 2 * (u : ℂ)) := by ring
      _ = _ := by rw [hu2c]; ring
  have hσ_val : oscPertOdd α δ μ a x₀ 0 = Complex.I * (a : ℂ) * (u : ℂ) := by
    rw [oscPertOdd_eq_coordZBar, hcsc_u, hcot_val]; simp
  have hpcσ_val : parityConj (oscPertOdd α δ μ a) x₀ 0 = -Complex.I * (a : ℂ) * (u : ℂ) := by
    rw [parityConj_oscPertOdd, hcsc_u, hcot_val]; simp
  rw [hq_val, hpcq_val, hdxq, hcsc_u, hcot_val, hσ_val, hpcσ_val, hdxσ] at hres
  have hsimp : ((12 * ε ^ 2 * a ^ 2 * μ * u * (α + 7 * δ * μ) : ℝ) : ℂ) +
      ((4 * ε ^ 3 * a ^ 3 * u * (α + 9 * δ * μ) : ℝ) : ℂ) * Complex.I = 0 := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hu3c : (u : ℂ) ^ 3 = 2 * (u : ℂ) := by rw [pow_succ, hu2c]
    rw [← hres]; ring_nf; rw [Complex.I_sq, hI3, hu3c]; push_cast; ring
  have hre := congrArg Complex.re hsimp; have him := congrArg Complex.im hsimp
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  have heq1 : α + 7 * δ * μ = 0 := (mul_eq_zero.mp hre).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε))
      (pow_ne_zero 2 ha)) hμ) hu_ne)
  have heq2 : α + 9 * δ * μ = 0 := (mul_eq_zero.mp him).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hε))
      (pow_ne_zero 3 ha)) hu_ne)
  have hδ0 : δ = 0 := (mul_eq_zero.mp (by linarith : δ * μ = 0)).resolve_right hμ
  have hα0 : α = 0 := by linarith
  rcases hαδ with hα | hδ <;> contradiction

/-- `oscPertEven` is a genuine perturbation: for `μ ≠ 0`, `ε ≠ 0`, `a ≠ 0`, and `(α, δ) ≠ (0, 0)`,
`oscOneSoliton + ε * oscPertEven` is not a solution of the nonlocal Hirota PDE. -/
theorem oscPertEven_not_isHirotaSol (α δ : ℝ) {μ ε a : ℝ}
    (hμ : μ ≠ 0) (hε : ε ≠ 0) (ha : a ≠ 0) (hαδ : α ≠ 0 ∨ δ ≠ 0) :
    ¬ IsHirotaSol α δ (-1)
        (fun x t ↦ oscOneSoliton α δ μ x t + (ε : ℂ) * oscPertEven α δ μ a x t) := by
  intro hsol
  set r : ℝ := ε * a / μ; set c : ℂ := 1 + Complex.I * (r : ℂ)
  have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hε ha) hμ
  have hc_ne : c ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [c] at hre
  have hnorm_sub : c * starRingEnd ℂ c - 1 = ((r ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; simp only [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc (1 + Complex.I * (r : ℂ)) * (1 + -Complex.I * (r : ℂ)) - 1
        = -(Complex.I * Complex.I) * (r : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hc_fun : (fun x t ↦ oscOneSoliton α δ μ x t + (ε : ℂ) * oscPertEven α δ μ a x t) =
      fun x t ↦ c * oscOneSoliton α δ μ x t := by
    ext x t; rw [oscPertEven_eq_mul_oscOneSoliton α δ hμ]; dsimp only [c, r]; push_cast; ring
  rw [hc_fun] at hsol
  have hα0 : α = 0 := by
    set x₁ : ℝ := Real.pi / (2 * μ)
    have harg1 : (μ : ℂ) * coordZBar δ μ x₁ 0 = ((Real.pi / 2 : ℝ) : ℂ) := by
      rw [coordZBar_def]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      push_cast [x₁]; field_simp [hμ]
    have hsin1 : Complex.sin ((μ : ℂ) * coordZBar δ μ x₁ 0) ≠ 0 := by
      rw [harg1, ← Complex.ofReal_sin, Real.sin_pi_div_two]; exact one_ne_zero
    obtain ⟨_, _, hdx1, hq1, hpcq1, hres1⟩ := oscOneSoliton_zero_data α δ μ x₁ hsin1
    have hres := hsol x₁ 0
    rw [hirotaResidual_const_mul α δ (-1) c (oscOneSoliton α δ μ) x₁ 0, hres1, mul_zero,
      zero_add, hnorm_sub, hq1, hpcq1, hdx1,
      show Complex.csc ((μ : ℂ) * coordZBar δ μ x₁ 0) = 1 by
        rw [harg1, Complex.csc_def, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp,
      show Complex.cot ((μ : ℂ) * coordZBar δ μ x₁ 0) = 0 by
        rw [harg1, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp]
      at hres
    have hprod : c * (-2 * ((r ^ 2 * α * μ ^ 3 : ℝ) : ℂ)) = 0 := by
      convert hres using 1; push_cast; ring
    have hreal : ((r ^ 2 * α * μ ^ 3 : ℝ) : ℂ) = 0 := by
      have h2 := (mul_eq_zero.mp hprod).resolve_left hc_ne; linear_combination -h2 / 2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hreal)).resolve_right
      (pow_ne_zero 3 hμ))).resolve_left (pow_ne_zero 2 hr)
  have hδ0 : δ = 0 := by
    set x₂ : ℝ := Real.pi / (4 * μ); set u : ℝ := Real.csc (Real.pi / 4)
    obtain ⟨_, hsin2, hcsc2, hcot2, _, hu_ne⟩ := osc_pi_div_four_data hμ δ
    obtain ⟨_, _, hdx2, hq2, hpcq2, hres2⟩ := oscOneSoliton_zero_data α δ μ x₂ hsin2
    have hres := hsol x₂ 0
    rw [hirotaResidual_const_mul α δ (-1) c (oscOneSoliton α δ μ) x₂ 0, hres2, mul_zero,
      zero_add, hnorm_sub, hq2, hpcq2, hdx2, hcsc2, hcot2, hα0] at hres
    have hprod : c * (-6 * ((r ^ 2 * δ * μ ^ 4 * u ^ 3 : ℝ) : ℂ)) = 0 := by
      convert hres using 1; dsimp only [u]; push_cast; ring
    have hreal : ((r ^ 2 * δ * μ ^ 4 * u ^ 3 : ℝ) : ℂ) = 0 := by
      have h2 := (mul_eq_zero.mp hprod).resolve_left hc_ne; linear_combination -h2 / 6
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
      (Complex.ofReal_eq_zero.mp hreal)).resolve_right (pow_ne_zero 3 hu_ne))).resolve_right
      (pow_ne_zero 4 hμ))).resolve_left (pow_ne_zero 2 hr)
  rcases hαδ with hα | hδ <;> contradiction

end Papers.arxiv_2112_12206

end

end
