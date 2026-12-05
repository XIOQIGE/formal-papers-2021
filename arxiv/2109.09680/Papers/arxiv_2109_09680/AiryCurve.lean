module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João N. Esteves, "A Quantization of the
   Loday-Ronco Hopf Algebra", arXiv:2109.09680 (v2), https://arxiv.org/abs/2109.09680, DOI:
   https://doi.org/10.1007/s10468-024-10253-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.AiryFourier
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Airy Spectral Curve and Topological Recursion Correlation Functions

This module formalizes the Airy spectral curve and its Eynard–Orantin topological recursion
correlation functions from Section 3 of João N. Esteves, *A Quantization of the Loday-Ronco Hopf
Algebra* (`arXiv:2109.09680v2`), proved under standard Lean axioms on canonical `PaperLib`,
`TauCeti`, and `Mathlib` special-function, polynomial, interval-integral, and contour-residue
carriers.

## Main declarations

- **Oscillatory phase, Fourier integral representation, Airy ODE, and Schrödinger quantization**:
  `airyFourierPhase`, `airyFourierPhase_eq_mul_exp`,
  `tendsto_intervalIntegral_airyFourierPhase`, `tendsto_symm_intervalIntegral_airyFourierPhase`,
  `tendsto_symm_intervalIntegral_airyFourierPhase_complex`,
  `tendsto_symm_intervalIntegral_cos_airyFourierPhase`, `deriv_deriv_sub_mul_airyFourierPhase`,
  `intervalIntegral_deriv_deriv_sub_mul_airyFourierPhase`, `airyAi_real_ode`,
  `airyAi_complex_ode`, `airyFourierLimit_ode_and_schrodinger`, `airyCurvePoly`,
  `airyCurveLocus`, `airyPositionOp`, `airyMomentumOp`, `airySchrodingerOp`,
  `airySchrodingerOp_eq_neg_ode`, `airySchrodingerOp_airyAi`, `airyRealPositionOp`,
  `airyRealMomentumOp`, `airyRealSchrodingerOp`, `airyRealSchrodingerOp_airyAi`.
- **Rational parametrization, branch point, and Galois sheet involution**:
  `airyX`, `airyY`, `airyParam_mem_locus`, `exists_airyParam_eq_of_mem_locus`,
  `deriv_airyX_eq_zero_iff`, `airyConj`, `airyConj_involutive`, `airyX_airyConj`,
  `airyY_airyConj`, `deriv_airyConj`, `airyConj_eq_self_iff`.
- **Bergman kernel and topological recursion kernel**:
  `airyBergman`, `airyW02`, `airyBergman_comm`, `analyticAt_airyBergman_right`,
  `meromorphicOrderAt_airyBergman_diag`, `residue_airyBergman_diag`, `airyOmega`,
  `airyRecKernel`, `hasDerivAt_airyBergman_primitive`, `airyBergmanPrimitiveDiff`,
  `intervalIntegral_airyBergman_eq_primitiveDiff`,
  `airyRecKernel_eq_half_inv_airyOmega_mul_primitiveDiff`,
  `airyRecKernel_unhalved_ne_at_two_one`.
- **Residue evaluations of $W^0_3(p, p_1, p_2)$ and $W^1_1(p)$**:
  `airyW03Integrand`, `airyW03`, `airyW03_eq`, `airyW11Integrand`, `airyW11`,
  `airyW11Integrand_eq`, `airyW11_eq_neg_sixteenth_residue_zero`,
  `residue_airyW11_rational_zero`, `residue_airyW11_rational_pos`,
  `residue_airyW11_rational_neg`, `airyW11_eq_sixteenth_sum_residues_poles`, `airyW11_eq`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 3 (The relation with Eynard-Orantin topological
  recursion formula), Example 1 (The Airy spectral curve, lines 265–327):
  - Lines 266–274 (oscillatory Fourier phase $e^{i(px + p^3/3)}$, improper Fourier integral
    $\mathrm{Ai}(x) = (2\pi)^{-1} \int_{-\infty}^\infty e^{i(px + p^3/3)}\,dp$, and Airy equation
    $(d^2/dx^2 - x)\,\mathrm{Ai}(x) = 0$): `airyFourierPhase`, `airyFourierPhase_eq_mul_exp`,
    `tendsto_intervalIntegral_airyFourierPhase`, `tendsto_symm_intervalIntegral_airyFourierPhase`,
    `tendsto_symm_intervalIntegral_airyFourierPhase_complex`,
    `tendsto_symm_intervalIntegral_cos_airyFourierPhase`, `deriv_deriv_sub_mul_airyFourierPhase`,
    `intervalIntegral_deriv_deriv_sub_mul_airyFourierPhase`, `airyAi_real_ode`,
    `airyAi_complex_ode`, `airyFourierLimit_ode_and_schrodinger`.
  - Lines 275–283 (algebraic curve $y^2 - x = 0$ and Schrödinger quantization
    $((-i\,d/dx)^2 + x)\,\mathrm{Ai}(x) = 0$): `airyCurvePoly`, `airyCurveLocus`,
    `eval_airyCurvePoly`, `mem_airyCurveLocus_iff_eval`, `airyPositionOp`, `airyMomentumOp`,
    `airySchrodingerOp`, `airySchrodingerOp_eq_neg_ode`, `airySchrodingerOp_airyAi`,
    `airyRealPositionOp`, `airyRealMomentumOp`, `airyRealSchrodingerOp`,
    `airyRealSchrodingerOp_eq_neg_ode`, `airyRealSchrodingerOp_airyAi`.
  - Lines 286–291 (rational parametrization $x(z) = z^2$, $y(z) = z$, unique branch point
    $\alpha = 0$ of $dx(z) = 0$, and Galois sheet involution $\overline{q} = -q$):
    `airyX`, `airyY`, `airyParam_mem_locus`, `exists_airyParam_eq_of_mem_locus`,
    `deriv_airyX`, `deriv_airyX_eq_zero_iff`, `airyConj`, `airyConj_involutive`,
    `airyX_airyConj`, `airyY_airyConj`, `airyX_eq_iff`, `deriv_airyConj`,
    `airyConj_eq_self_iff`.
  - Lines 292–308 (Bergman kernel $B(p, q) = (p - q)^{-2}$, $W^0_2(p, p_1) = B(p, p_1)$,
    differential $\omega(q) = (y(q) - y(\overline{q}))\,dx(q)$, and recursion kernel
    $K_p(q, \overline{q}) = (4q(q^2 - p^2))^{-1}$): `airyBergman`, `airyW02`,
    `airyBergman_comm`, `analyticAt_airyBergman_right`, `meromorphicAt_airyBergman_right`,
    `meromorphicOrderAt_airyBergman_diag`, `residue_airyBergman_diag`,
    `residue_airyBergman_right`, `airyOmega`, `airyOmega_eq`, `airyRecKernel`,
    `hasDerivAt_airyBergman_primitive`, `airyBergmanPrimitiveDiff`, `airyBergmanPrimitiveDiff_eq`,
    `intervalIntegral_airyBergman_eq_primitiveDiff`,
    `airyRecKernel_eq_half_inv_airyOmega_mul_primitiveDiff`,
    `airyRecKernel_unhalved_ne_at_two_one`,
    `airyRecKernel_unhalved_intervalIntegral_ne_at_two_one`.
  - Lines 309–317 (residue evaluation
    $W^0_3(p, p_1, p_2) = (2 p^2 p_1^2 p_2^2)^{-1}$): `airyW03Integrand`, `airyW03`,
    `airyW03_eq`.
  - Lines 319–326 (residue evaluations of $W^1_1(p) = (2p)^{-4}$ at $q = 0$ and via the poles
    $q = \pm p$): `airyW11Integrand`, `airyW11`, `airyW11Integrand_eq`,
    `airyW11_eq_neg_sixteenth_residue_zero`, `residue_airyW11_rational_zero`,
    `residue_airyW11_rational_pos`, `residue_airyW11_rational_neg`,
    `airyW11_eq_sixteenth_sum_residues_poles`, `airyW11_eq`.

## Formalization notes

* In `arXiv:2109.09680v2`, Section 3, Example 1
  (`Loday-Ronco-quantum-revised-arxiv.tex:296-304`), the display
  $K_p(q, \overline{q}) = \frac{1}{\omega(q)} \int_q^{\overline{q}} B(\cdot, p)$ omits the
  standard Eynard–Orantin normalization factor $\frac{1}{2}$: since $\omega(q) = 4q^2$ and
  $\int_q^{-q} (z - p)^{-2}\,dz = \frac{2q}{q^2 - p^2}$, the unhalved expression evaluates to
  $\frac{1}{2q(q^2 - p^2)}$ rather than the explicit kernel $\frac{1}{4q(q^2 - p^2)}$ stated
  immediately afterward (`airyRecKernel_unhalved_ne_at_two_one` and
  `airyRecKernel_unhalved_intervalIntegral_ne_at_two_one` witness $-1/6 \neq -1/12$ at
  $p = 2, q = 1$). Restoring the $\frac{1}{2}$ factor yields $\frac{1}{4q(q^2 - p^2)}$
  (`airyRecKernel_eq_half_inv_airyOmega_mul_primitiveDiff`), matching the paper's explicit formula
  for $K_p(q, \overline{q})$ and downstream evaluations of $W^0_3$ and $W^1_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09680

open Complex Filter Set TauCeti.Contour
open scoped Interval Topology

/-! ### 1. Oscillatory Fourier Phase, Airy ODE, and Schrödinger Quantization -/

/-- The oscillatory Fourier phase kernel $\exp(i(px + p^3/3))$ appearing in the integral
representation of the Airy function for real arguments $x, p \in \mathbb{R}$. -/
def airyFourierPhase (x p : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ) + (p : ℂ) ^ 3 / 3))

/-- Definitional unfolding of `airyFourierPhase`. -/
theorem airyFourierPhase_def (x p : ℝ) :
    airyFourierPhase x p = Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ) + (p : ℂ) ^ 3 / 3)) := by
  rfl

/-- Factorization of `airyFourierPhase x p` into $\exp(ipx)\,\exp(ip^3/3)$. -/
theorem airyFourierPhase_eq_mul_exp (x p : ℝ) :
    airyFourierPhase x p =
      Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ))) *
        Complex.exp (Complex.I * ((p : ℂ) ^ 3 / 3)) := by
  rw [airyFourierPhase_def, mul_add, Complex.exp_add]

private theorem hasDerivAt_airyFourierPhase_left (x p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ airyFourierPhase t p)
      (Complex.I * (p : ℂ) * airyFourierPhase x p) x := by
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((p : ℂ) * (t : ℂ) + (p : ℂ) ^ 3 / 3))
      (Complex.I * (p : ℂ)) x := by
    simpa [mul_one] using ((ht.const_mul (p : ℂ)).add_const ((p : ℂ) ^ 3 / 3)).const_mul Complex.I
  simpa [airyFourierPhase_def, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp

private theorem hasDerivAt_deriv_airyFourierPhase_left (x p : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ airyFourierPhase t p))
      (-((p : ℂ) ^ 2) * airyFourierPhase x p) x := by
  have hfun : deriv (fun t : ℝ ↦ airyFourierPhase t p) =
      fun t : ℝ ↦ Complex.I * (p : ℂ) * airyFourierPhase t p :=
    funext fun t ↦ (hasDerivAt_airyFourierPhase_left t p).deriv
  rw [hfun]
  refine ((hasDerivAt_airyFourierPhase_left x p).const_mul (Complex.I * (p : ℂ))).congr_deriv ?_
  calc
    Complex.I * (p : ℂ) * (Complex.I * (p : ℂ) * airyFourierPhase x p) =
        (Complex.I ^ 2 * (p : ℂ) ^ 2) * airyFourierPhase x p := by ring
    _ = -((p : ℂ) ^ 2) * airyFourierPhase x p := by rw [Complex.I_sq]; ring

private theorem hasDerivAt_airyFourierPhase_right (x p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ airyFourierPhase x q)
      (Complex.I * ((x : ℂ) + (p : ℂ) ^ 2) * airyFourierPhase x p) p := by
  have hq : HasDerivAt (fun q : ℝ ↦ (q : ℂ)) 1 p := Complex.ofRealCLM.hasDerivAt
  have hpoly : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * (x : ℂ) + (q : ℂ) ^ 3 / 3)
      ((x : ℂ) + (p : ℂ) ^ 2) p :=
    ((hq.mul_const (x : ℂ)).add ((hq.pow 3).div_const 3)).congr_deriv (by ring)
  refine ((hpoly.const_mul Complex.I).cexp.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [airyFourierPhase_def]
  ring

/-- Differential identity relating the Airy operator in $x$ to a total derivative in $p$ on the
oscillatory Fourier kernel:
$(\partial_x^2 - x)\,e^{i(px + p^3/3)} = i\,\partial_p e^{i(px + p^3/3)}$. -/
theorem deriv_deriv_sub_mul_airyFourierPhase (x p : ℝ) :
    deriv (deriv (fun t : ℝ ↦ airyFourierPhase t p)) x - (x : ℂ) * airyFourierPhase x p =
      Complex.I * deriv (fun q : ℝ ↦ airyFourierPhase x q) p := by
  rw [(hasDerivAt_deriv_airyFourierPhase_left x p).deriv,
    (hasDerivAt_airyFourierPhase_right x p).deriv]
  calc
    -((p : ℂ) ^ 2) * airyFourierPhase x p - (x : ℂ) * airyFourierPhase x p =
        (Complex.I ^ 2) * (((x : ℂ) + (p : ℂ) ^ 2) * airyFourierPhase x p) := by
        rw [Complex.I_sq]; ring
    _ = Complex.I * (Complex.I * ((x : ℂ) + (p : ℂ) ^ 2) * airyFourierPhase x p) := by ring

/-- Over any finite momentum interval $[a, b]$, integrating $(\partial_x^2 - x)\,e^{i(px + p^3/3)}$
with respect to $p$ yields the boundary difference $i(e^{i(bx + b^3/3)} - e^{i(ax + a^3/3)})$. -/
theorem intervalIntegral_deriv_deriv_sub_mul_airyFourierPhase (x a b : ℝ) :
    (∫ p in a..b,
      (deriv (deriv (fun t : ℝ ↦ airyFourierPhase t p)) x - (x : ℂ) * airyFourierPhase x p)) =
      Complex.I * (airyFourierPhase x b - airyFourierPhase x a) := by
  have hfun : (fun p : ℝ ↦
      deriv (deriv (fun t : ℝ ↦ airyFourierPhase t p)) x - (x : ℂ) * airyFourierPhase x p) =
      fun p : ℝ ↦ Complex.I *
        (Complex.I * ((x : ℂ) + (p : ℂ) ^ 2) * airyFourierPhase x p) :=
    funext fun p ↦ by
      rw [deriv_deriv_sub_mul_airyFourierPhase, (hasDerivAt_airyFourierPhase_right x p).deriv]
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  have hcont : Continuous fun p : ℝ ↦
      Complex.I * ((x : ℂ) + (p : ℂ) ^ 2) * airyFourierPhase x p := by
    unfold airyFourierPhase; fun_prop
  exact congrArg (Complex.I * ·) (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ ↦ hasDerivAt_airyFourierPhase_right x p) (hcont.intervalIntegrable a b))

/-- Improper two-sided Fourier integral representation of the Airy function
(`Loday-Ronco-quantum-revised-arxiv.tex`, line 269): for every $x \in \mathbb{R}$,
$\frac{1}{2\pi} \int_{-R_1}^{R_2} e^{i(px + p^3/3)}\,dp \to \mathrm{Ai}(x)$ as
$(R_1, R_2) \to (+\infty, +\infty)$. -/
theorem tendsto_intervalIntegral_airyFourierPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ × ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ * ∫ p in (-R.1)..R.2, airyFourierPhase x p)
      (atTop ×ˢ atTop) (𝓝 (Real.airyAi x : ℂ)) := by
  have hbase := (Real.tendsto_intervalIntegral_exp_I_airyPhase x).const_mul (2 * Real.pi : ℂ)⁻¹
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlim : (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi * Real.airyAi x : ℝ) : ℂ) =
      (Real.airyAi x : ℂ) := by
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [hlim] at hbase
  refine hbase.congr fun R ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  rw [airyFourierPhase_def, add_comm, mul_comm (p : ℂ)]

/-- Symmetric-truncation improper Fourier integral representation of the Airy function: for every
$x \in \mathbb{R}$,
$\frac{1}{2\pi} \int_{-R}^{R} e^{i(px + p^3/3)}\,dp \to \mathrm{Ai}(x)$ as $R \to +\infty$. -/
theorem tendsto_symm_intervalIntegral_airyFourierPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p in (-R)..R, airyFourierPhase x p)
      atTop (𝓝 (Real.airyAi x : ℂ)) :=
  (tendsto_intervalIntegral_airyFourierPhase x).comp (tendsto_id.prodMk tendsto_id)

/-- Complex-valued `TauCeti.airyAi` form of the improper Fourier integral representation on
$\mathbb{R}$:
$\frac{1}{2\pi} \int_{-R}^{R} e^{i(px + p^3/3)}\,dp \to \mathrm{Ai}_{\mathbb{C}}(x)$ as
$R \to +\infty$. -/
theorem tendsto_symm_intervalIntegral_airyFourierPhase_complex (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p in (-R)..R, airyFourierPhase x p)
      atTop (𝓝 (TauCeti.airyAi (x : ℂ))) := by
  rw [TauCeti.airyAi_ofReal]
  exact tendsto_symm_intervalIntegral_airyFourierPhase x

/-- Real cosine improper Fourier integral representation of the Airy function: for every
$x \in \mathbb{R}$,
$\frac{1}{2\pi} \int_{-R}^{R} \cos(px + p^3/3)\,dp \to \mathrm{Ai}(x)$ as $R \to +\infty$. -/
theorem tendsto_symm_intervalIntegral_cos_airyFourierPhase (x : ℝ) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ p in (-R)..R, Real.cos (p * x + p ^ 3 / 3))
      atTop (𝓝 (Real.airyAi x)) := by
  have hbase := (Real.tendsto_symm_intervalIntegral_cos_airyPhase x).const_mul (2 * Real.pi)⁻¹
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul] at hbase
  refine hbase.congr fun R ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun p _ ↦ ?_
  rw [add_comm, mul_comm p x]

/-- Real Airy differential equation: $(d^2/dx^2 - x)\,\mathrm{Ai}(x) = 0$ for all
$x \in \mathbb{R}$. -/
theorem airyAi_real_ode (x : ℝ) : deriv (deriv Real.airyAi) x - x * Real.airyAi x = 0 :=
  sub_eq_zero.mpr (Real.deriv_deriv_airyAi x)

/-- Complex Airy differential equation:
$(d^2/dz^2 - z)\,\mathrm{Ai}(z) = 0$ for all $z \in \mathbb{C}$. -/
theorem airyAi_complex_ode (z : ℂ) : deriv (deriv TauCeti.airyAi) z - z * TauCeti.airyAi z = 0 :=
  sub_eq_zero.mpr (TauCeti.deriv_deriv_airyAi z)

/-- The defining bivariate polynomial $y^2 - x \in \mathbb{C}[X_0, X_1]$ of the Airy curve. -/
def airyCurvePoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0

/-- Definitional unfolding of `airyCurvePoly`. -/
theorem airyCurvePoly_def : airyCurvePoly = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 := by rfl

/-- Evaluation of `airyCurvePoly` at $(x, y) \in \mathbb{C}^2$ equals $y^2 - x$. -/
@[simp]
theorem eval_airyCurvePoly (x y : ℂ) : MvPolynomial.eval ![x, y] airyCurvePoly = y ^ 2 - x := by
  simp [airyCurvePoly_def]

/-- The affine complex Airy spectral curve $\{(x, y) \in \mathbb{C}^2 \mid y^2 - x = 0\}$. -/
def airyCurveLocus : Set (ℂ × ℂ) := {p | p.2 ^ 2 - p.1 = 0}

/-- Definitional unfolding of `airyCurveLocus`. -/
theorem airyCurveLocus_def : airyCurveLocus = {p : ℂ × ℂ | p.2 ^ 2 - p.1 = 0} := by rfl

/-- Membership characterization for `airyCurveLocus`. -/
@[simp]
theorem mem_airyCurveLocus_iff (p : ℂ × ℂ) : p ∈ airyCurveLocus ↔ p.2 ^ 2 - p.1 = 0 := by rfl

/-- A pair $(x, y) \in \mathbb{C}^2$ lies on `airyCurveLocus` iff `airyCurvePoly` vanishes at it. -/
theorem mem_airyCurveLocus_iff_eval (p : ℂ × ℂ) :
    p ∈ airyCurveLocus ↔ MvPolynomial.eval ![p.1, p.2] airyCurvePoly = 0 := by
  rw [eval_airyCurvePoly, mem_airyCurveLocus_iff]

/-- Complex position multiplication operator $(X f)(z) = z\,f(z)$ in the Airy quantization. -/
def airyPositionOp (f : ℂ → ℂ) : ℂ → ℂ := fun z ↦ z * f z

/-- Definitional unfolding of `airyPositionOp`. -/
theorem airyPositionOp_def (f : ℂ → ℂ) (z : ℂ) : airyPositionOp f z = z * f z := by rfl

/-- Complex momentum operator $(Y f)(z) = -i\,f'(z)$ in the Airy quantization. -/
def airyMomentumOp (f : ℂ → ℂ) : ℂ → ℂ := fun z ↦ -Complex.I * deriv f z

/-- Definitional unfolding of `airyMomentumOp`. -/
theorem airyMomentumOp_def (f : ℂ → ℂ) (z : ℂ) : airyMomentumOp f z = -Complex.I * deriv f z := by
  rfl

/-- Complex Airy Schrödinger operator $((-i\,d/dz)^2 + z) f$ quantizing $y^2 - x = 0$. -/
def airySchrodingerOp (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ airyMomentumOp (airyMomentumOp f) z + airyPositionOp f z

/-- Definitional unfolding of `airySchrodingerOp`. -/
theorem airySchrodingerOp_def (f : ℂ → ℂ) (z : ℂ) :
    airySchrodingerOp f z = airyMomentumOp (airyMomentumOp f) z + airyPositionOp f z := by rfl

/-- Whenever `deriv f` is complex differentiable at $z$, `airySchrodingerOp f z` equals
$-(f''(z) - z\,f(z))$. -/
theorem airySchrodingerOp_eq_neg_ode {f : ℂ → ℂ} {z : ℂ}
    (hf' : DifferentiableAt ℂ (deriv f) z) :
    airySchrodingerOp f z = -(deriv (deriv f) z - z * f z) := by
  have hm : airyMomentumOp f = fun y ↦ -Complex.I * deriv f y := rfl
  rw [airySchrodingerOp_def, airyMomentumOp_def, hm, (hf'.hasDerivAt.const_mul (-Complex.I)).deriv,
    airyPositionOp_def]
  calc
    -Complex.I * (-Complex.I * deriv (deriv f) z) + z * f z =
        Complex.I ^ 2 * deriv (deriv f) z + z * f z := by ring
    _ = -(deriv (deriv f) z - z * f z) := by rw [Complex.I_sq]; ring

/-- `TauCeti.airyAi` lies in the kernel of `airySchrodingerOp` everywhere on $\mathbb{C}$. -/
@[simp]
theorem airySchrodingerOp_airyAi (z : ℂ) : airySchrodingerOp TauCeti.airyAi z = 0 := by
  rw [airySchrodingerOp_eq_neg_ode (TauCeti.analyticAt_airyAi z).deriv.differentiableAt,
    airyAi_complex_ode, neg_zero]

/-- Real-line position operator $(X g)(x) = x\,g(x)$ on complex-valued wavefunctions. -/
def airyRealPositionOp (g : ℝ → ℂ) : ℝ → ℂ := fun x ↦ (x : ℂ) * g x

/-- Definitional unfolding of `airyRealPositionOp`. -/
theorem airyRealPositionOp_def (g : ℝ → ℂ) (x : ℝ) : airyRealPositionOp g x = (x : ℂ) * g x := by
  rfl

/-- Real-line momentum operator $(Y g)(x) = -i\,g'(x)$ on complex-valued wavefunctions. -/
def airyRealMomentumOp (g : ℝ → ℂ) : ℝ → ℂ := fun x ↦ -Complex.I * deriv g x

/-- Definitional unfolding of `airyRealMomentumOp`. -/
theorem airyRealMomentumOp_def (g : ℝ → ℂ) (x : ℝ) :
    airyRealMomentumOp g x = -Complex.I * deriv g x := by rfl

/-- Real-line Airy Schrödinger operator $((-i\,d/dx)^2 + x) g$ on complex-valued wavefunctions. -/
def airyRealSchrodingerOp (g : ℝ → ℂ) : ℝ → ℂ :=
  fun x ↦ airyRealMomentumOp (airyRealMomentumOp g) x + airyRealPositionOp g x

/-- Definitional unfolding of `airyRealSchrodingerOp`. -/
theorem airyRealSchrodingerOp_def (g : ℝ → ℂ) (x : ℝ) :
    airyRealSchrodingerOp g x =
      airyRealMomentumOp (airyRealMomentumOp g) x + airyRealPositionOp g x := by rfl

/-- Whenever `deriv g` is differentiable at $x \in \mathbb{R}$, `airyRealSchrodingerOp g x` equals
$-(g''(x) - x\,g(x))$. -/
theorem airyRealSchrodingerOp_eq_neg_ode {g : ℝ → ℂ} {x : ℝ}
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    airyRealSchrodingerOp g x = -(deriv (deriv g) x - (x : ℂ) * g x) := by
  have hm : airyRealMomentumOp g = fun y ↦ -Complex.I * deriv g y := rfl
  rw [airyRealSchrodingerOp_def, airyRealMomentumOp_def, hm,
    (hg'.hasDerivAt.const_mul (-Complex.I)).deriv, airyRealPositionOp_def]
  calc
    -Complex.I * (-Complex.I * deriv (deriv g) x) + (x : ℂ) * g x =
        Complex.I ^ 2 * deriv (deriv g) x + (x : ℂ) * g x := by ring
    _ = -(deriv (deriv g) x - (x : ℂ) * g x) := by rw [Complex.I_sq]; ring

/-- On $\mathbb{R}$, `Real.airyAi` coerced to $\mathbb{C}$ satisfies the quantized Schrödinger
equation `airyRealSchrodingerOp (fun t ↦ (Real.airyAi t : ℂ)) x = 0`. -/
@[simp]
theorem airyRealSchrodingerOp_airyAi (x : ℝ) :
    airyRealSchrodingerOp (fun t : ℝ ↦ (Real.airyAi t : ℂ)) x = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ (Real.airyAi t : ℂ)) =
      fun t : ℝ ↦ ((deriv Real.airyAi t : ℝ) : ℂ) :=
    funext fun t ↦ (Real.differentiable_airyAi t).hasDerivAt.ofReal_comp.deriv
  have hd_diff : Differentiable ℝ (deriv Real.airyAi) := by
    have heq : deriv Real.airyAi = fun t : ℝ ↦ (deriv TauCeti.airyAi (t : ℂ)).re :=
      funext fun t ↦ by rw [TauCeti.deriv_airyAi_ofReal, Complex.ofReal_re]
    rw [heq]
    exact fun t ↦
      (TauCeti.analyticAt_airyAi (t : ℂ)).deriv.differentiableAt.hasDerivAt.real_of_complex
        |>.differentiableAt
  rw [airyRealSchrodingerOp_eq_neg_ode
      (hd1 ▸ (hd_diff x).hasDerivAt.ofReal_comp.differentiableAt),
    hd1, (hd_diff x).hasDerivAt.ofReal_comp.deriv, Real.deriv_deriv_airyAi x]
  push_cast; ring

/-- Combined statement of Example 1 (`Loday-Ronco-quantum-revised-arxiv.tex`, lines 267–282):
the improper
Fourier integral
$\mathrm{Ai}(x) = \frac{1}{2\pi} \int_{-\infty}^{\infty} e^{i(px + p^3/3)}\,dp$ solves both the
real Airy differential equation $(d^2/dx^2 - x)\,\mathrm{Ai}(x) = 0$ and the quantized Airy
Schrödinger equation $((-i\,d/dx)^2 + x)\,\mathrm{Ai}(x) = 0$ for every $x \in \mathbb{R}$. -/
theorem airyFourierLimit_ode_and_schrodinger (x : ℝ) :
    Tendsto
        (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p in (-R)..R, airyFourierPhase x p)
        atTop (𝓝 (Real.airyAi x : ℂ)) ∧
      deriv (deriv Real.airyAi) x - x * Real.airyAi x = 0 ∧
      airyRealSchrodingerOp (fun t : ℝ ↦ (Real.airyAi t : ℂ)) x = 0 :=
  ⟨tendsto_symm_intervalIntegral_airyFourierPhase x, airyAi_real_ode x,
    airyRealSchrodingerOp_airyAi x⟩

/-! ### 2. Spectral Curve Parametrization, Branch Point, and Galois Involution -/

/-- Rational $x$-coordinate $x(z) = z^2$ of the Airy spectral curve. -/
def airyX (z : ℂ) : ℂ := z ^ 2

/-- Definitional unfolding of `airyX`. -/
theorem airyX_def (z : ℂ) : airyX z = z ^ 2 := by rfl

/-- Rational $y$-coordinate $y(z) = z$ of the Airy spectral curve. -/
def airyY (z : ℂ) : ℂ := z

/-- Definitional unfolding of `airyY`. -/
theorem airyY_def (z : ℂ) : airyY z = z := by rfl

/-- Every point $(x(z), y(z)) = (z^2, z)$ lies on the Airy spectral curve $y^2 - x = 0$. -/
theorem airyParam_mem_locus (z : ℂ) : (airyX z, airyY z) ∈ airyCurveLocus := by
  simp [airyX_def, airyY_def]

/-- Surjectivity of the rational parametrization $z \mapsto (x(z), y(z))$ onto `airyCurveLocus`. -/
theorem exists_airyParam_eq_of_mem_locus {p : ℂ × ℂ} (hp : p ∈ airyCurveLocus) :
    ∃ z : ℂ, (airyX z, airyY z) = p :=
  ⟨p.2, Prod.ext (sub_eq_zero.mp hp) rfl⟩

/-- Derivative of the spectral projection: $x'(z) = 2z$. -/
@[simp]
theorem deriv_airyX (z : ℂ) : deriv airyX z = 2 * z := by
  unfold airyX
  exact ((hasDerivAt_pow 2 z).congr_deriv (by ring)).deriv

/-- Characterization of the unique branch point of the Airy curve: $x'(z) = 0 \iff z = 0$. -/
theorem deriv_airyX_eq_zero_iff (z : ℂ) : deriv airyX z = 0 ↔ z = 0 := by simp [deriv_airyX]

/-- Galois sheet involution $\overline{q} = -q$ of the Airy spectral curve around $z = 0$. -/
def airyConj (q : ℂ) : ℂ := -q

/-- Definitional unfolding of `airyConj`. -/
theorem airyConj_def (q : ℂ) : airyConj q = -q := by rfl

/-- Applying `airyConj` twice returns the original coordinate. -/
@[simp]
theorem airyConj_airyConj (q : ℂ) : airyConj (airyConj q) = q := neg_neg q

/-- `airyConj` is an involution on $\mathbb{C}$. -/
theorem airyConj_involutive : Function.Involutive airyConj := airyConj_airyConj

/-- Invariance of the spectral $x$-projection under `airyConj`: $x(\overline{q}) = x(q)$. -/
@[simp]
theorem airyX_airyConj (q : ℂ) : airyX (airyConj q) = airyX q := by simp [airyX_def, airyConj_def]

/-- Antisymmetry of the spectral $y$-coordinate under `airyConj`: $y(\overline{q}) = -y(q)$. -/
@[simp]
theorem airyY_airyConj (q : ℂ) : airyY (airyConj q) = -airyY q := by rfl

/-- Two points lie in the same $x$-fiber iff they are equal or Galois conjugates. -/
theorem airyX_eq_iff (q₁ q₂ : ℂ) : airyX q₁ = airyX q₂ ↔ q₁ = q₂ ∨ q₁ = airyConj q₂ := by
  rw [airyX_def, airyX_def, airyConj_def, sq_eq_sq_iff_eq_or_eq_neg]

/-- Derivative of the Galois involution: $d\overline{q}/dq = -1$. -/
@[simp]
theorem deriv_airyConj (q : ℂ) : deriv airyConj q = -1 := by
  unfold airyConj; exact (hasDerivAt_id q).neg.deriv

/-- The unique fixed point of `airyConj` is the branch point $q = 0$. -/
@[simp]
theorem airyConj_eq_self_iff (q : ℂ) : airyConj q = q ↔ q = 0 := by
  rw [airyConj_def, neg_eq_iff_add_eq_zero, ← two_mul]; simp

/-! ### 3. Bergman Kernel and Topological Recursion Kernel -/

/-- Coefficient $(p - q)^{-2}$ of the genus-$0$ Bergman kernel $B(p, q)$ on the Airy curve. -/
def airyBergman (p q : ℂ) : ℂ := 1 / (p - q) ^ 2

/-- Definitional unfolding of `airyBergman`. -/
theorem airyBergman_def (p q : ℂ) : airyBergman p q = 1 / (p - q) ^ 2 := by rfl

/-- Coefficient of the genus-$0$ cylinder $2$-point function $W^0_2(p, p_1) = B(p, p_1)$. -/
def airyW02 (p p₁ : ℂ) : ℂ := airyBergman p p₁

/-- Definitional unfolding of `airyW02`. -/
theorem airyW02_def (p p₁ : ℂ) : airyW02 p p₁ = airyBergman p p₁ := by rfl

/-- Symmetry of the Bergman kernel: $B(p, q) = B(q, p)$. -/
theorem airyBergman_comm (p q : ℂ) : airyBergman p q = airyBergman q p := by
  rw [airyBergman_def, airyBergman_def, sub_sq_comm]

/-- Away from the diagonal $p = q$, $z \mapsto B(p, z)$ is complex analytic at $q$. -/
theorem analyticAt_airyBergman_right {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun z ↦ airyBergman p z) q := by
  unfold airyBergman
  have hsub : (p - q) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hpq)
  fun_prop (disch := assumption)

/-- For every $p, q \in \mathbb{C}$, $z \mapsto B(p, z)$ is meromorphic at $q$. -/
theorem meromorphicAt_airyBergman_right (p q : ℂ) :
    MeromorphicAt (fun z ↦ airyBergman p z) q := by
  unfold airyBergman; fun_prop

/-- Along the diagonal $q = p$, $q \mapsto B(p, q)$ has meromorphic order $-2$ (a double pole). -/
theorem meromorphicOrderAt_airyBergman_diag (p : ℂ) :
    meromorphicOrderAt (fun q ↦ airyBergman p q) p = (-2 : ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_airyBergman_right p p)).mpr
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun q ↦ ?_⟩
  rw [airyBergman_def, sub_sq_comm, smul_eq_mul, mul_one, zpow_neg, zpow_ofNat, one_div]

/-- At the diagonal pole $q = p$, the Bergman kernel $q \mapsto B(p, q)$ has residue $0$. -/
theorem residue_airyBergman_diag (p : ℂ) : residue (fun q ↦ airyBergman p q) p = 0 := by
  have heq : (fun q : ℂ ↦ airyBergman p q) = fun q : ℂ ↦ (1 : ℂ) / (q - p) ^ (1 + 1) :=
    funext fun q ↦ by rw [airyBergman_def, sub_sq_comm]
  rw [heq, residue_const_div_sub_pow]; simp

/-- The Bergman kernel $z \mapsto B(p, z)$ has vanishing residue at every $q \in \mathbb{C}$. -/
@[simp]
theorem residue_airyBergman_right (p q : ℂ) : residue (fun z ↦ airyBergman p z) q = 0 := by
  by_cases hpq : p = q
  · exact hpq ▸ residue_airyBergman_diag p
  · exact residue_eq_zero_of_analyticAt (analyticAt_airyBergman_right hpq)

/-- Coefficient $(y(q) - y(\overline{q}))\,x'(q)$ of the spectral 1-form $\omega(q)$. -/
def airyOmega (q : ℂ) : ℂ := (airyY q - airyY (airyConj q)) * deriv airyX q

/-- Definitional unfolding of `airyOmega`. -/
theorem airyOmega_def (q : ℂ) :
    airyOmega q = (airyY q - airyY (airyConj q)) * deriv airyX q := by rfl

/-- Explicit polynomial evaluation of `airyOmega`: $\omega(q) = 4q^2$. -/
theorem airyOmega_eq (q : ℂ) : airyOmega q = 4 * q ^ 2 := by
  rw [airyOmega_def, airyY_airyConj, airyY_def, deriv_airyX]; ring

/-- Coefficient $(4q(q^2 - p^2))^{-1}$ of the Airy recursion kernel $K_p(q, \overline{q})$. -/
def airyRecKernel (p q : ℂ) : ℂ := 1 / (4 * q * (q ^ 2 - p ^ 2))

/-- Definitional unfolding of `airyRecKernel`. -/
theorem airyRecKernel_def (p q : ℂ) : airyRecKernel p q = 1 / (4 * q * (q ^ 2 - p ^ 2)) := by rfl

/-- Away from $z = p$, $w \mapsto -1 / (w - p)$ is a holomorphic primitive of
$w \mapsto B(p, w)$. -/
theorem hasDerivAt_airyBergman_primitive {p z : ℂ} (hz : z ≠ p) :
    HasDerivAt (fun w : ℂ ↦ -1 / (w - p)) (airyBergman p z) z := by
  have hd := (((hasDerivAt_id z).sub_const p).inv (sub_ne_zero.mpr hz)).neg
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · simp only [Pi.neg_apply, Pi.inv_apply, id_eq]; ring
  · simp only [id_eq, airyBergman_def, sub_sq_comm]; ring

/-- Antiderivative difference $(-1 / (\overline{q} - p)) - (-1 / (q - p))$ representing
$\int_q^{\overline{q}} B(z, p)\,dz$ away from $z = p$. -/
def airyBergmanPrimitiveDiff (p q : ℂ) : ℂ := (-1 / (airyConj q - p)) - (-1 / (q - p))

/-- Definitional unfolding of `airyBergmanPrimitiveDiff`. -/
theorem airyBergmanPrimitiveDiff_def (p q : ℂ) :
    airyBergmanPrimitiveDiff p q = (-1 / (airyConj q - p)) - (-1 / (q - p)) := by rfl

/-- For $q^2 \neq p^2$, `airyBergmanPrimitiveDiff p q` simplifies to $2q / (q^2 - p^2)$. -/
theorem airyBergmanPrimitiveDiff_eq {p q : ℂ} (hqp : q ^ 2 ≠ p ^ 2) :
    airyBergmanPrimitiveDiff p q = 2 * q / (q ^ 2 - p ^ 2) := by
  have hsub : q ^ 2 - p ^ 2 ≠ 0 := sub_ne_zero.mpr hqp
  have hfac : (q - p) * (q + p) = q ^ 2 - p ^ 2 := by ring
  have hqm : q - p ≠ 0 := fun h ↦ hsub (hfac ▸ by rw [h, zero_mul])
  have hqp' : -q - p ≠ 0 := fun h ↦
    hsub (hfac ▸ by rw [show q + p = 0 by linear_combination -h, mul_zero])
  rw [airyBergmanPrimitiveDiff_def, airyConj_def]
  field_simp [hqm, hqp', hsub]; ring

/-- Along $\mathbb{R}$, whenever $p \notin \mathrm{uIcc}(q, -q)$, $\int_q^{-q} B(x, p)\,dx$
coincides with `airyBergmanPrimitiveDiff p q`. -/
theorem intervalIntegral_airyBergman_eq_primitiveDiff {p q : ℝ} (hp : p ∉ Set.uIcc q (-q)) :
    (∫ x in q..(-q), airyBergman (p : ℂ) (x : ℂ)) = airyBergmanPrimitiveDiff (p : ℂ) (q : ℂ) := by
  have hderiv : ∀ x ∈ Set.uIcc q (-q),
      HasDerivAt (fun t : ℝ ↦ -1 / ((t : ℂ) - (p : ℂ))) (airyBergman (p : ℂ) (x : ℂ)) x := by
    intro x hx
    have hsub : (x : ℂ) - (p : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast fun h : x = p ↦ hp (h ▸ hx))
    have ht := (Complex.ofRealCLM.hasDerivAt (x := x).sub_const (p : ℂ)).inv hsub |>.neg
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply, Pi.inv_apply, Complex.ofRealCLM_apply]; ring
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; rw [airyBergman_def, sub_sq_comm]
      ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ airyBergman (p : ℂ) (x : ℂ))
      MeasureTheory.volume q (-q) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hxp2 : ((p : ℂ) - (x : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by
      exact_mod_cast fun h : p = x ↦ hp (h ▸ hx)))
    unfold airyBergman; fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, airyBergmanPrimitiveDiff_def,
    airyConj_def, Complex.ofReal_neg]

/-- With Eynard–Orantin's factor $1/2$, $(2\,\omega(q))^{-1}$ times `airyBergmanPrimitiveDiff p q`
equals `airyRecKernel p q` for all $q \neq 0$ with $q^2 \neq p^2$. -/
theorem airyRecKernel_eq_half_inv_airyOmega_mul_primitiveDiff {p q : ℂ}
    (hq : q ≠ 0) (hqp : q ^ 2 ≠ p ^ 2) :
    (1 / (2 * airyOmega q)) * airyBergmanPrimitiveDiff p q = airyRecKernel p q := by
  have hsub : q ^ 2 - p ^ 2 ≠ 0 := sub_ne_zero.mpr hqp
  rw [airyOmega_eq, airyBergmanPrimitiveDiff_eq hqp, airyRecKernel_def]
  field_simp [hq, hsub]

/-- Counterexample showing that omitting the factor $1/2$ before $\omega(q)^{-1}$ produces
$-1/6 \neq -1/12 = K_2(1, -1)$ at $p = 2, q = 1$. -/
theorem airyRecKernel_unhalved_ne_at_two_one :
    (1 / airyOmega 1) * airyBergmanPrimitiveDiff 2 1 ≠ airyRecKernel 2 1 := by
  rw [airyOmega_eq, airyBergmanPrimitiveDiff_def, airyConj_def, airyRecKernel_def]; norm_num

/-- Real-interval-integral form of the $p = 2, q = 1$ discrepancy ($2 \notin [-1, 1]$). -/
theorem airyRecKernel_unhalved_intervalIntegral_ne_at_two_one :
    (1 / airyOmega 1) * (∫ x in (1 : ℝ)..(-1 : ℝ), airyBergman 2 (x : ℂ)) ≠
      airyRecKernel 2 1 := by
  have hp : (2 : ℝ) ∉ Set.uIcc (1 : ℝ) (-1 : ℝ) := by
    rw [Set.uIcc_of_ge (by norm_num), Set.mem_Icc]; norm_num
  have hint := intervalIntegral_airyBergman_eq_primitiveDiff hp
  norm_num at hint
  exact hint ▸ airyRecKernel_unhalved_ne_at_two_one

/-! ### 4. Topological Recursion Residue Evaluations of $W^0_3(p, p_1, p_2)$ and $W^1_1(p)$ -/

/-- Meromorphic $1$-form coefficient in $q$ for the topological recursion integrand of
$W^0_3(p, p_1, p_2)$, including the pullback factor $\overline{q}'(q) = -1$ from
$d\overline{q} = -dq$. -/
def airyW03Integrand (p p₁ p₂ q : ℂ) : ℂ :=
  airyRecKernel p q *
    (airyW02 p₁ q * (airyW02 p₂ (airyConj q) * deriv airyConj q) +
      airyW02 p₂ q * (airyW02 p₁ (airyConj q) * deriv airyConj q))

/-- Definitional unfolding of `airyW03Integrand`. -/
theorem airyW03Integrand_def (p p₁ p₂ q : ℂ) :
    airyW03Integrand p p₁ p₂ q =
      airyRecKernel p q *
        (airyW02 p₁ q * (airyW02 p₂ (airyConj q) * deriv airyConj q) +
          airyW02 p₂ q * (airyW02 p₁ (airyConj q) * deriv airyConj q)) := by rfl

/-- Genus-$0$ $3$-point correlation function $W^0_3(p, p_1, p_2)$ defined by the residue at
$q = 0$. -/
def airyW03 (p p₁ p₂ : ℂ) : ℂ := residue (airyW03Integrand p p₁ p₂) 0

/-- Definitional unfolding of `airyW03`. -/
theorem airyW03_def (p p₁ p₂ : ℂ) : airyW03 p p₁ p₂ = residue (airyW03Integrand p p₁ p₂) 0 := by
  rfl

/-- Explicit residue evaluation of $W^0_3(p, p_1, p_2) = (2 p^2 p_1^2 p_2^2)^{-1}$ for regular
punctures $p, p_1, p_2 \neq 0$. -/
theorem airyW03_eq {p p₁ p₂ : ℂ} (hp : p ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    airyW03 p p₁ p₂ = 1 / (2 * p ^ 2 * p₁ ^ 2 * p₂ ^ 2) := by
  let g : ℂ → ℂ := fun q ↦
    -(1 / (4 * (q ^ 2 - p ^ 2))) *
      (1 / ((p₁ - q) ^ 2 * (p₂ + q) ^ 2) + 1 / ((p₂ - q) ^ 2 * (p₁ + q) ^ 2))
  have hg : AnalyticAt ℂ g 0 := by
    have hd0 : (4 : ℂ) * ((0 : ℂ) ^ 2 - p ^ 2) ≠ 0 := by simp [hp]
    have hd1 : (p₁ - 0) ^ 2 * (p₂ + 0) ^ 2 ≠ 0 := by simp [hp₁, hp₂]
    have hd2 : (p₂ - 0) ^ 2 * (p₁ + 0) ^ 2 ≠ 0 := by simp [hp₁, hp₂]
    dsimp [g]; fun_prop (disch := assumption)
  have heq : airyW03Integrand p p₁ p₂ =ᶠ[𝓝[≠] 0] fun q ↦ g q / (q - 0) ^ (0 + 1) := by
    refine Eventually.of_forall fun q ↦ ?_
    dsimp [g]
    simp only [airyW03Integrand_def, airyRecKernel_def, airyW02_def, airyBergman_def,
      airyConj_def, deriv_airyConj, sub_neg_eq_add, sub_zero, pow_one, mul_inv_rev,
      div_eq_mul_inv]
    ring
  rw [airyW03_def, residue_congr_nhdsNE heq, residue_div_sub_pow_of_analyticAt hg 0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, g]
  field_simp [hp, hp₁, hp₂]; ring

/-- Meromorphic $1$-form coefficient in $q$ for the topological recursion integrand of $W^1_1(p)$,
including the pullback factor $\overline{q}'(q) = -1$ from $d\overline{q} = -dq$. -/
def airyW11Integrand (p q : ℂ) : ℂ :=
  airyRecKernel p q * (airyW02 q (airyConj q) * deriv airyConj q)

/-- Definitional unfolding of `airyW11Integrand`. -/
theorem airyW11Integrand_def (p q : ℂ) :
    airyW11Integrand p q = airyRecKernel p q * (airyW02 q (airyConj q) * deriv airyConj q) := by rfl

/-- Genus-$1$ $1$-point correlation function $W^1_1(p)$ defined by the residue at $q = 0$. -/
def airyW11 (p : ℂ) : ℂ := residue (airyW11Integrand p) 0

/-- Definitional unfolding of `airyW11`. -/
theorem airyW11_def (p : ℂ) : airyW11 p = residue (airyW11Integrand p) 0 := by rfl

/-- Rational factorization of `airyW11Integrand`:
$K_p(q, \overline{q})\,W^0_2(q, \overline{q})\,\overline{q}'(q) =
  -\frac{1}{16}\,\frac{1}{q^3(q - p)(q + p)}$. -/
theorem airyW11Integrand_eq (p q : ℂ) :
    airyW11Integrand p q = -(1 / 16) * (1 / (q ^ 3 * (q - p) * (q + p))) := by
  rw [airyW11Integrand_def, airyRecKernel_def, airyW02_def, airyBergman_def, airyConj_def,
    deriv_airyConj, show q - -q = 2 * q by ring, show (2 * q) ^ 2 = 4 * q ^ 2 by ring,
    show q ^ 2 - p ^ 2 = (q - p) * (q + p) by ring]
  simp only [one_div, mul_inv_rev]
  have h4 : (4 : ℂ)⁻¹ * (4 : ℂ)⁻¹ = (16 : ℂ)⁻¹ := by norm_num
  have hq : (q ^ 2)⁻¹ * q⁻¹ = (q ^ 3)⁻¹ := by rw [← mul_inv, show q ^ 2 * q = q ^ 3 by ring]
  linear_combination -(q + p)⁻¹ * (q - p)⁻¹ * ((q ^ 3)⁻¹ * h4 + (16 : ℂ)⁻¹ * hq)

/-- Residue-scaling formula
$W^1_1(p) = -\frac{1}{16}\,\mathrm{Res}_{q \to 0} \frac{1}{q^3(q - p)(q + p)}$. -/
theorem airyW11_eq_neg_sixteenth_residue_zero (p : ℂ) :
    airyW11 p = -(1 / 16) * residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) 0 := by
  rw [airyW11_def, funext (airyW11Integrand_eq p), residue_const_mul]

/-- For every $p \neq 0$, $q \mapsto \frac{1}{q^3(q - p)(q + p)}$ has residue $-1 / p^4$ at
$q = 0$. -/
theorem residue_airyW11_rational_zero {p : ℂ} (hp : p ≠ 0) :
    residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) 0 = -1 / p ^ 4 := by
  let g : ℂ → ℂ := fun q ↦ q / (p ^ 4 * (q ^ 2 - p ^ 2))
  let a : Fin 3 → ℂ := ![-1 / p ^ 4, 0, -1 / p ^ 2]
  have hg : AnalyticAt ℂ g 0 := by
    have hd : p ^ 4 * ((0 : ℂ) ^ 2 - p ^ 2) ≠ 0 := by simp [hp]
    dsimp [g]; fun_prop (disch := assumption)
  have hqp_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ^ 2 - p ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun q : ℂ ↦ q ^ 2 - p ^ 2) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hc.eventually_ne (by simp [hp]))
  have hlaurent : ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      1 / (q ^ 3 * (q - p) * (q + p)) = g q + ∑ k : Fin 3, a k / (q - 0) ^ (k.val + 1) := by
    filter_upwards [eventually_mem_nhdsWithin, hqp_ev] with q hq0 hqp
    have hq_ne : q ≠ 0 := hq0
    rw [Fin.sum_univ_three]; dsimp [a, g]
    rw [sub_zero, show q ^ 3 * (q - p) * (q + p) = q ^ 3 * (q ^ 2 - p ^ 2) by ring]
    field_simp [hp, hq_ne, hqp]; ring
  simpa [a] using residue_of_laurent_expansion hg hlaurent

/-- For every $p \neq 0$, $q \mapsto \frac{1}{q^3(q - p)(q + p)}$ has simple-pole residue
$1 / (2 p^4)$ at $q = p$. -/
theorem residue_airyW11_rational_pos {p : ℂ} (hp : p ≠ 0) :
    residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) p = 1 / (2 * p ^ 4) := by
  let g : ℂ → ℂ := fun q ↦ 1 / (q ^ 3 * (q + p))
  have hg : AnalyticAt ℂ g p := by
    have hd : p ^ 3 * (p + p) ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero (pow_ne_zero 3 hp) (mul_ne_zero two_ne_zero hp)
    dsimp [g]; fun_prop (disch := assumption)
  have heq : (fun q : ℂ ↦ 1 / (q ^ 3 * (q - p) * (q + p))) =
      fun q : ℂ ↦ g q / (q - p) ^ (0 + 1) := by
    ext q; dsimp [g]; simp only [pow_one, div_eq_mul_inv, mul_inv_rev]; ring
  rw [heq, residue_div_sub_pow_of_analyticAt hg 0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, g]; ring

/-- For every $p \neq 0$, $q \mapsto \frac{1}{q^3(q - p)(q + p)}$ has simple-pole residue
$1 / (2 p^4)$ at $q = -p$. -/
theorem residue_airyW11_rational_neg {p : ℂ} (hp : p ≠ 0) :
    residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) (-p) = 1 / (2 * p ^ 4) := by
  let g : ℂ → ℂ := fun q ↦ 1 / (q ^ 3 * (q - p))
  have hg : AnalyticAt ℂ g (-p) := by
    have hd : (-p) ^ 3 * (-p - p) ≠ 0 := mul_ne_zero (pow_ne_zero 3 (neg_ne_zero.mpr hp))
      (by rw [show -p - p = -(2 * p) by ring]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hp))
    dsimp [g]; fun_prop (disch := assumption)
  have heq : (fun q : ℂ ↦ 1 / (q ^ 3 * (q - p) * (q + p))) =
      fun q : ℂ ↦ g q / (q - -p) ^ (0 + 1) := by
    ext q; dsimp [g]; simp only [sub_neg_eq_add, pow_one, div_eq_mul_inv, mul_inv_rev]; ring
  rw [heq, residue_div_sub_pow_of_analyticAt hg 0]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, g]; ring

/-- Reformulation of $W^1_1(p)$ as $\frac{1}{16}$ times the sum of the residues at $q = \pm p$. -/
theorem airyW11_eq_sixteenth_sum_residues_poles {p : ℂ} (hp : p ≠ 0) :
    airyW11 p =
      (1 / 16) *
        (residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) p +
          residue (fun q ↦ 1 / (q ^ 3 * (q - p) * (q + p))) (-p)) := by
  rw [airyW11_eq_neg_sixteenth_residue_zero, residue_airyW11_rational_zero hp,
    residue_airyW11_rational_pos hp, residue_airyW11_rational_neg hp]
  field_simp [hp]; ring

/-- Closed form of the genus-$1$ $1$-point correlation function on the Airy spectral curve:
for every regular point $p \neq 0$, $W^1_1(p) = 1 / (2p)^4$. -/
theorem airyW11_eq {p : ℂ} (hp : p ≠ 0) : airyW11 p = 1 / (2 * p) ^ 4 := by
  rw [airyW11_eq_neg_sixteenth_residue_zero, residue_airyW11_rational_zero hp]
  field_simp [hp]; ring

end Papers.arxiv_2109_09680

end
