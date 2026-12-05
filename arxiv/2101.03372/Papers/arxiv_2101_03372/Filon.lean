module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.FilonQuadrature

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Composite Filon Quadrature Formulas and Lagrange Exactness

Classical composite Filon quadrature rules for oscillatory integrals
$\int_a^b \sin(kx + z)\,\psi(x)\,\mathrm{d}x$ and $\int_a^b \cos(kx)\,\psi(x)\,\mathrm{d}x$ on
uniform $2n$-subinterval grids ($b = a + 2nh$, $\theta = kh$) from Section 3 of
R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic oscillators driven by
time-varying and random forces* (`arXiv:2101.03372v1`), together with exactness on panel-wise
quadratic Lagrange interpolants and on quadratic polynomials.

## Main declarations

* `Papers.«arxiv-2101.03372».filonAlpha`, `Papers.«arxiv-2101.03372».filonBeta`,
  `Papers.«arxiv-2101.03372».filonGamma`: classical Filon trigonometric weights $\alpha(\theta)$,
  $\beta(\theta)$, $\gamma(\theta)$.
* `Papers.«arxiv-2101.03372».filonNode`, `Papers.«arxiv-2101.03372».filonEvenSum`,
  `Papers.«arxiv-2101.03372».filonOddSum`, `Papers.«arxiv-2101.03372».filonShiftQuad`,
  `Papers.«arxiv-2101.03372».filonSinQuad`, `Papers.«arxiv-2101.03372».filonCosQuad`,
  `Papers.«arxiv-2101.03372».filonOscSinQuad`, `Papers.«arxiv-2101.03372».filonOscCosQuad`,
  `Papers.«arxiv-2101.03372».filonPanelQuad`: composite and single-panel Filon quadrature
  operators, panel decomposition (`filonShiftQuad_eq_sum_panels`), and linearity.
* `Papers.«arxiv-2101.03372».panelQuadInterp`,
  `Papers.«arxiv-2101.03372».filonPanelQuad_eq_integral_panelQuadInterp`,
  `Papers.«arxiv-2101.03372».filonShiftQuad_eq_sum_panel_interpolant`,
  `Papers.«arxiv-2101.03372».filonShiftQuad_eq_integral_of_quad`: exact equivalence with the
  oscillatory integral of the panel-wise quadratic Lagrange interpolant.

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 3 (`\label{filon}`): Equations `\eqref{integrale_filon}`, `\eqref{formula_filon}`,
    and the shifted sine/cosine formulas.

## Formalization notes

Typographical discrepancies in Section 3's display for $S_{2r}$ and $S_{2r-1}$ (missing factor $k$
inside the sine nodes, factor $2$ vs trapezoidal $1/2$ in $S_{2r}$, and index typo $S_{2r+1}$) are
repaired here, with counterexamples in `FilonErrata.lean` and notes under `## Formalization Notes`
in `Papers/arxiv-2101.03372/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory Set Polynomial
open scoped Polynomial

/-! ### 1. Classical Filon Coefficients and Composite Quadrature Rules -/

section FilonDefinitions

/-- Classical Filon coefficient
$\alpha(\theta) = \frac{1}{\theta} + \frac{\cos\theta\sin\theta}{\theta^2} -
  \frac{2\sin^2\theta}{\theta^3}$. -/
def filonAlpha (θ : ℝ) : ℝ :=
  1 / θ + Real.cos θ * Real.sin θ / θ ^ 2 - 2 * Real.sin θ ^ 2 / θ ^ 3

/-- Classical Filon coefficient
$\beta(\theta) = 2\left(\frac{1 + \cos^2\theta}{\theta^2} -
  \frac{2\cos\theta\sin\theta}{\theta^3}\right)$. -/
def filonBeta (θ : ℝ) : ℝ :=
  2 * ((1 + Real.cos θ ^ 2) / θ ^ 2 - 2 * Real.cos θ * Real.sin θ / θ ^ 3)

/-- Classical Filon coefficient
$\gamma(\theta) = 4\left(\frac{\sin\theta}{\theta^3} - \frac{\cos\theta}{\theta^2}\right)$. -/
def filonGamma (θ : ℝ) : ℝ :=
  4 * (Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 2)

theorem filonAlpha_def (θ : ℝ) :
    filonAlpha θ = 1 / θ + Real.cos θ * Real.sin θ / θ ^ 2 - 2 * Real.sin θ ^ 2 / θ ^ 3 := by
  rfl

theorem filonBeta_def (θ : ℝ) :
    filonBeta θ = 2 * ((1 + Real.cos θ ^ 2) / θ ^ 2 - 2 * Real.cos θ * Real.sin θ / θ ^ 3) := by
  rfl

theorem filonGamma_def (θ : ℝ) :
    filonGamma θ = 4 * (Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 2) := by rfl

/-- Uniform grid node $x_r = a + r h$ ($r \in \mathbb{N}$). -/
def filonNode (a h : ℝ) (r : ℕ) : ℝ := a + r * h

theorem filonNode_def (a h : ℝ) (r : ℕ) : filonNode a h r = a + r * h := by rfl

@[simp, grind =] lemma filonNode_zero (a h : ℝ) : filonNode a h 0 = a := by
  simp [filonNode]

/-- Even-node trapezoidal Filon sum
$S_{2r} = \sum_{r=0}^{n} \psi(x_{2r})\sin(k x_{2r} + z) -
  \frac{1}{2}(\psi(a)\sin(ka + z) + \psi(b)\sin(kb + z))$
with $b = a + 2nh$. -/
def filonEvenSum (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.range (n + 1),
      ψ (filonNode a h (2 * r)) * Real.sin (k * filonNode a h (2 * r) + z)) -
    (1 / 2 : ℝ) * (ψ a * Real.sin (k * a + z) +
      ψ (filonNode a h (2 * n)) * Real.sin (k * filonNode a h (2 * n) + z))

theorem filonEvenSum_def (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) :
    filonEvenSum ψ a h k z n =
      (∑ r ∈ Finset.range (n + 1),
          ψ (filonNode a h (2 * r)) * Real.sin (k * filonNode a h (2 * r) + z)) -
        (1 / 2 : ℝ) * (ψ a * Real.sin (k * a + z) +
          ψ (filonNode a h (2 * n)) * Real.sin (k * filonNode a h (2 * n) + z)) := by rfl

/-- Odd-node Filon sum $S_{2r-1} = \sum_{r=0}^{n-1} \psi(x_{2r+1})\sin(k x_{2r+1} + z)$. -/
def filonOddSum (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n,
    ψ (filonNode a h (2 * r + 1)) * Real.sin (k * filonNode a h (2 * r + 1) + z)

theorem filonOddSum_def (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) :
    filonOddSum ψ a h k z n =
      ∑ r ∈ Finset.range n,
        ψ (filonNode a h (2 * r + 1)) * Real.sin (k * filonNode a h (2 * r + 1) + z) := by rfl

/-- Classical composite Filon quadrature formula for
$\int_a^{a + 2nh} \sin(kx + z)\,\psi(x)\,\mathrm{d}x$
(Equation `\eqref{formula_filon}` and its phase-shifted companion in Section 3, with the standard
trapezoidal even-node weights and frequency factor $k$ restored). -/
def filonShiftQuad (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) : ℝ :=
  h * (filonAlpha (k * h) * (ψ a * Real.cos (k * a + z) -
        ψ (filonNode a h (2 * n)) * Real.cos (k * filonNode a h (2 * n) + z)) +
      filonBeta (k * h) * filonEvenSum ψ a h k z n +
      filonGamma (k * h) * filonOddSum ψ a h k z n)

/-- Classical composite Filon sine quadrature ($z = 0$) for
$\int_a^{a+2nh} \sin(kx)\,\psi(x)\,\mathrm{d}x$. -/
def filonSinQuad (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) : ℝ :=
  filonShiftQuad ψ a h k 0 n

/-- Classical composite Filon cosine quadrature ($z = \pi / 2$) for
$\int_a^{a+2nh} \cos(kx)\,\psi(x)\,\mathrm{d}x$. -/
def filonCosQuad (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) : ℝ :=
  filonShiftQuad ψ a h k (Real.pi / 2) n

theorem filonShiftQuad_def (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) :
    filonShiftQuad ψ a h k z n =
      h * (filonAlpha (k * h) * (ψ a * Real.cos (k * a + z) -
            ψ (filonNode a h (2 * n)) * Real.cos (k * filonNode a h (2 * n) + z)) +
          filonBeta (k * h) * filonEvenSum ψ a h k z n +
          filonGamma (k * h) * filonOddSum ψ a h k z n) := by rfl

theorem filonSinQuad_def (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) :
    filonSinQuad ψ a h k n = filonShiftQuad ψ a h k 0 n := by rfl

theorem filonCosQuad_def (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) :
    filonCosQuad ψ a h k n = filonShiftQuad ψ a h k (Real.pi / 2) n := by rfl

/-- Variation-of-constants subinterval Filon sine quadrature $\mathcal{Q}_F^S(a, b, \omega)$
approximating $\int_a^b \sin((b - s)\omega)\,g(s)\,\mathrm{d}s$ with $n$ double-panels
($2n + 1$ nodes, sub-step $h_1 = (b - a) / (2n)$): uses $k = -\omega$ and phase $z = b\omega$. -/
def filonOscSinQuad (g : ℝ → ℝ) (a b ω : ℝ) (n : ℕ) : ℝ :=
  filonShiftQuad g a ((b - a) / (2 * (n : ℝ))) (-ω) (b * ω) n

/-- Variation-of-constants subinterval Filon cosine quadrature $\mathcal{Q}_F^C(a, b, \omega)$
approximating $\int_a^b \cos((b - s)\omega)\,g(s)\,\mathrm{d}s$ with $n$ double-panels
($2n + 1$ nodes, sub-step $h_1 = (b - a) / (2n)$): uses $k = -\omega$ and phase
$z = b\omega + \pi/2$. -/
def filonOscCosQuad (g : ℝ → ℝ) (a b ω : ℝ) (n : ℕ) : ℝ :=
  filonShiftQuad g a ((b - a) / (2 * (n : ℝ))) (-ω) (b * ω + Real.pi / 2) n

theorem filonOscSinQuad_def (g : ℝ → ℝ) (a b ω : ℝ) (n : ℕ) :
    filonOscSinQuad g a b ω n =
      filonShiftQuad g a ((b - a) / (2 * (n : ℝ))) (-ω) (b * ω) n := by rfl

theorem filonOscCosQuad_def (g : ℝ → ℝ) (a b ω : ℝ) (n : ℕ) :
    filonOscCosQuad g a b ω n =
      filonShiftQuad g a ((b - a) / (2 * (n : ℝ))) (-ω) (b * ω + Real.pi / 2) n := by rfl

/-- Single-panel Filon quadrature on `[a, a + 2h]` (the $n = 1$ case). -/
def filonPanelQuad (ψ : ℝ → ℝ) (a h k z : ℝ) : ℝ :=
  h * (filonAlpha (k * h) * (ψ a * Real.cos (k * a + z) -
        ψ (a + 2 * h) * Real.cos (k * (a + 2 * h) + z)) +
      (filonBeta (k * h) / 2) * (ψ a * Real.sin (k * a + z) +
        ψ (a + 2 * h) * Real.sin (k * (a + 2 * h) + z)) +
      filonGamma (k * h) * (ψ (a + h) * Real.sin (k * (a + h) + z)))

theorem filonPanelQuad_def (ψ : ℝ → ℝ) (a h k z : ℝ) :
    filonPanelQuad ψ a h k z =
      h * (filonAlpha (k * h) * (ψ a * Real.cos (k * a + z) -
            ψ (a + 2 * h) * Real.cos (k * (a + 2 * h) + z)) +
          (filonBeta (k * h) / 2) * (ψ a * Real.sin (k * a + z) +
            ψ (a + 2 * h) * Real.sin (k * (a + 2 * h) + z)) +
          filonGamma (k * h) * (ψ (a + h) * Real.sin (k * (a + h) + z))) := by rfl

/-- Composite Filon quadrature decomposes additively into the sum of $n$ single-panel Filon rules
over `[x_{2r}, x_{2r+2}]` ($r = 0, \dots, n - 1$). -/
theorem filonShiftQuad_eq_sum_panels (ψ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) :
    filonShiftQuad ψ a h k z n =
      ∑ r ∈ Finset.range n, filonPanelQuad ψ (filonNode a h (2 * r)) h k z := by
  induction n with
  | zero =>
    simp only [filonShiftQuad, filonEvenSum, filonOddSum, filonNode, Nat.cast_zero, zero_mul,
      add_zero, zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, mul_zero]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [filonShiftQuad, filonPanelQuad, filonEvenSum, filonOddSum,
      Finset.sum_range_succ, filonNode]
    have h1 : a + ((2 * (n + 1) : ℕ) : ℝ) * h = a + ((2 * n : ℕ) : ℝ) * h + 2 * h := by
      push_cast; ring
    have h2 : a + ((2 * n + 1 : ℕ) : ℝ) * h = a + ((2 * n : ℕ) : ℝ) * h + h := by
      push_cast; ring
    rw [h1, h2]
    ring

/-- Linearity of `filonPanelQuad` in the integrand. -/
theorem filonPanelQuad_sub (ψ₁ ψ₂ : ℝ → ℝ) (a h k z : ℝ) :
    filonPanelQuad (fun x ↦ ψ₁ x - ψ₂ x) a h k z =
      filonPanelQuad ψ₁ a h k z - filonPanelQuad ψ₂ a h k z := by
  simp only [filonPanelQuad]; ring

/-- Linearity of `filonShiftQuad` in the integrand. -/
theorem filonShiftQuad_sub (ψ₁ ψ₂ : ℝ → ℝ) (a h k z : ℝ) (n : ℕ) :
    filonShiftQuad (fun x ↦ ψ₁ x - ψ₂ x) a h k z n =
      filonShiftQuad ψ₁ a h k z n - filonShiftQuad ψ₂ a h k z n := by
  simp only [filonShiftQuad_eq_sum_panels, filonPanelQuad_sub, Finset.sum_sub_distrib]

end FilonDefinitions

/-! ### 2. Exact Equivalence with Quadratic Lagrange Interpolation on Each Panel -/

section PanelExactness

/-- Quadratic Lagrange interpolant of `ψ` at the three equidistant panel nodes
$x_0, x_0 + h, x_0 + 2h$ (centered at $x_m = x_0 + h$ via $u = (x - x_m)/h \in [-1, 1]$):
$$
  P(x) = \frac{u(u - 1)}{2} \psi(x_0) + (1 - u^2) \psi(x_0 + h) + \frac{u(u + 1)}{2} \psi(x_0 + 2h).
$$ -/
def panelQuadInterp (ψ : ℝ → ℝ) (x₀ h x : ℝ) : ℝ :=
  let u := (x - (x₀ + h)) / h
  (u * (u - 1) / 2) * ψ x₀ + (1 - u ^ 2) * ψ (x₀ + h) + (u * (u + 1) / 2) * ψ (x₀ + 2 * h)

theorem panelQuadInterp_def (ψ : ℝ → ℝ) (x₀ h x : ℝ) :
    panelQuadInterp ψ x₀ h x =
      let u := (x - (x₀ + h)) / h
      (u * (u - 1) / 2) * ψ x₀ + (1 - u ^ 2) * ψ (x₀ + h) + (u * (u + 1) / 2) * ψ (x₀ + 2 * h) := by
  rfl

/-- Continuity of `panelQuadInterp ψ x₀ h` in $x$ for any $h \ne 0$. -/
@[fun_prop] lemma continuous_panelQuadInterp (ψ : ℝ → ℝ) (x₀ h : ℝ) :
    Continuous (panelQuadInterp ψ x₀ h) := by
  have hfun : panelQuadInterp ψ x₀ h = fun x ↦
      (((x - (x₀ + h)) / h) * (((x - (x₀ + h)) / h) - 1) / 2) * ψ x₀ +
        (1 - ((x - (x₀ + h)) / h) ^ 2) * ψ (x₀ + h) +
        (((x - (x₀ + h)) / h) * (((x - (x₀ + h)) / h) + 1) / 2) * ψ (x₀ + 2 * h) :=
    funext fun _ ↦ rfl
  rw [hfun]
  fun_prop

lemma panelQuadInterp_left (ψ : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    panelQuadInterp ψ x₀ h x₀ = ψ x₀ := by
  simp only [panelQuadInterp]
  have hu : (x₀ - (x₀ + h)) / h = -1 := by field_simp [hh]; ring
  rw [hu]; ring

lemma panelQuadInterp_mid (ψ : ℝ → ℝ) (x₀ h : ℝ) :
    panelQuadInterp ψ x₀ h (x₀ + h) = ψ (x₀ + h) := by
  simp [panelQuadInterp]

lemma panelQuadInterp_right (ψ : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    panelQuadInterp ψ x₀ h (x₀ + 2 * h) = ψ (x₀ + 2 * h) := by
  simp only [panelQuadInterp]
  have hu : (x₀ + 2 * h - (x₀ + h)) / h = 1 := by field_simp [hh]; ring
  rw [hu]; ring

/-- On any quadratic polynomial $p(x) = c_0 + c_1 x + c_2 x^2$, `panelQuadInterp` reproduces $p$
identically ($h \ne 0$). -/
theorem panelQuadInterp_of_quad (c₀ c₁ c₂ x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    panelQuadInterp (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) x₀ h x = c₀ + c₁ * x + c₂ * x ^ 2 := by
  simp only [panelQuadInterp]
  field_simp [hh]
  ring

private lemma integral_one_mul_cos_symm {θ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, Real.cos (θ * u) = 2 * Real.sin θ / θ := by
  have h := Quadrature.integral_poly_C_mul_cos_eq hθ 1 (-1) 1
  simp only [Polynomial.eval_C, one_mul, mul_neg, mul_one, Real.sin_neg] at h
  rw [h]; ring

private lemma integral_u_mul_sin_symm {θ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, u * Real.sin (θ * u) = 2 * (Real.sin θ / θ ^ 2 - Real.cos θ / θ) := by
  have h := Quadrature.integral_poly_X_mul_sin_eq hθ (-1) 1
  simp only [Polynomial.eval_X, mul_neg, mul_one, Real.cos_neg, Real.sin_neg] at h
  rw [h]; ring

private lemma integral_u_sq_mul_cos_symm {θ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, u ^ 2 * Real.cos (θ * u) =
      2 * ((1 / θ - 2 / θ ^ 3) * Real.sin θ + 2 * Real.cos θ / θ ^ 2) := by
  have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 / θ - 2 / θ ^ 3) * Real.sin (θ * x) +
        (2 * x / θ ^ 2) * Real.cos (θ * x)) (u ^ 2 * Real.cos (θ * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ θ * x) θ u := by
      simpa using (hasDerivAt_id u).const_mul θ
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / θ - 2 / θ ^ 3) (2 * u / θ) u := by
      simpa [mul_div_assoc] using ((hasDerivAt_pow 2 u).div_const θ).sub_const (2 / θ ^ 3)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x / θ ^ 2) (2 / θ ^ 2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).div_const (θ ^ 2)
    have hcomb := (h1.mul hlin.sin).add (h2.mul hlin.cos)
    refine hcomb.congr_deriv ?_
    field_simp [hθ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_neg, Real.sin_neg, Real.cos_neg, one_pow, neg_sq]
  ring

private lemma integral_odd_symm {f : ℝ → ℝ} (hodd : ∀ u : ℝ, f (-u) = -f u) :
    ∫ u in (-1 : ℝ)..1, f u = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
  linarith

private lemma integral_L0_mul_sinShift {θ φ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.sin (θ * u + φ) =
      filonGamma θ * Real.sin φ := by
  have hsplit : ∀ u : ℝ, (1 - u ^ 2) * Real.sin (θ * u + φ) =
      Real.sin φ * ((1 - u ^ 2) * Real.cos (θ * u)) +
        Real.cos φ * ((1 - u ^ 2) * Real.sin (θ * u)) := fun u ↦ by
    rw [Real.sin_add]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.sin (θ * u) = 0 :=
    integral_odd_symm fun u ↦ by rw [neg_sq, mul_neg, Real.sin_neg]; ring
  have heven : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) * Real.cos (θ * u) = filonGamma θ := by
    have hsub : ∀ u : ℝ, (1 - u ^ 2) * Real.cos (θ * u) =
        Real.cos (θ * u) - u ^ 2 * Real.cos (θ * u) := fun u ↦ by ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_one_mul_cos_symm hθ, integral_u_sq_mul_cos_symm hθ, filonGamma_def]
    field_simp [hθ]; ring
  rw [hodd, heven]; ring

private lemma integral_Lneg_mul_sinShift {θ φ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, (u * (u - 1) / 2) * Real.sin (θ * u + φ) =
      filonAlpha θ * Real.cos (φ - θ) + (filonBeta θ / 2) * Real.sin (φ - θ) := by
  have hsplit : ∀ u : ℝ, (u * (u - 1) / 2) * Real.sin (θ * u + φ) =
      (Real.sin φ / 2) * (u ^ 2 * Real.cos (θ * u)) +
        (Real.cos φ / 2) * (u ^ 2 * Real.sin (θ * u)) -
        (Real.sin φ / 2) * (u * Real.cos (θ * u)) -
        (Real.cos φ / 2) * (u * Real.sin (θ * u)) := fun u ↦ by
    rw [Real.sin_add]; ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun u ↦ (Real.sin φ / 2) * (u ^ 2 * Real.cos (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun u ↦ (Real.cos φ / 2) * (u ^ 2 * Real.sin (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable (fun u ↦ (Real.sin φ / 2) * (u * Real.cos (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint4 : IntervalIntegrable (fun u ↦ (Real.cos φ / 2) * (u * Real.sin (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub ((hint1.add hint2).sub hint3) hint4,
    intervalIntegral.integral_sub (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd1 : ∫ u in (-1 : ℝ)..1, u ^ 2 * Real.sin (θ * u) = 0 :=
    integral_odd_symm fun u ↦ by rw [neg_sq, mul_neg, Real.sin_neg]; ring
  have hodd2 : ∫ u in (-1 : ℝ)..1, u * Real.cos (θ * u) = 0 :=
    integral_odd_symm fun u ↦ by rw [mul_neg, Real.cos_neg]; ring
  rw [hodd1, hodd2, integral_u_sq_mul_cos_symm hθ, integral_u_mul_sin_symm hθ,
    filonAlpha_def, filonBeta_def, Real.cos_sub, Real.sin_sub]
  field_simp [hθ]
  linear_combination (-2 * Real.sin φ * θ * Real.cos θ + 4 * Real.sin φ * Real.sin θ) *
    Real.cos_sq_add_sin_sq θ

private lemma integral_Lpos_mul_sinShift {θ φ : ℝ} (hθ : θ ≠ 0) :
    ∫ u in (-1 : ℝ)..1, (u * (u + 1) / 2) * Real.sin (θ * u + φ) =
      -filonAlpha θ * Real.cos (φ + θ) + (filonBeta θ / 2) * Real.sin (φ + θ) := by
  have hsplit : ∀ u : ℝ, (u * (u + 1) / 2) * Real.sin (θ * u + φ) =
      (Real.sin φ / 2) * (u ^ 2 * Real.cos (θ * u)) +
        (Real.cos φ / 2) * (u ^ 2 * Real.sin (θ * u)) +
        (Real.sin φ / 2) * (u * Real.cos (θ * u)) +
        (Real.cos φ / 2) * (u * Real.sin (θ * u)) := fun u ↦ by
    rw [Real.sin_add]; ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun u ↦ (Real.sin φ / 2) * (u ^ 2 * Real.cos (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun u ↦ (Real.cos φ / 2) * (u ^ 2 * Real.sin (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable (fun u ↦ (Real.sin φ / 2) * (u * Real.cos (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint4 : IntervalIntegrable (fun u ↦ (Real.cos φ / 2) * (u * Real.sin (θ * u)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add ((hint1.add hint2).add hint3) hint4,
    intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hodd1 : ∫ u in (-1 : ℝ)..1, u ^ 2 * Real.sin (θ * u) = 0 :=
    integral_odd_symm fun u ↦ by rw [neg_sq, mul_neg, Real.sin_neg]; ring
  have hodd2 : ∫ u in (-1 : ℝ)..1, u * Real.cos (θ * u) = 0 :=
    integral_odd_symm fun u ↦ by rw [mul_neg, Real.cos_neg]; ring
  rw [hodd1, hodd2, integral_u_sq_mul_cos_symm hθ, integral_u_mul_sin_symm hθ,
    filonAlpha_def, filonBeta_def, Real.cos_add, Real.sin_add]
  field_simp [hθ]
  linear_combination (-2 * Real.sin φ * θ * Real.cos θ + 4 * Real.sin φ * Real.sin θ) *
    Real.cos_sq_add_sin_sq θ

/-- **Fundamental single-panel Filon identity**: for any $h \ne 0$ and $k \ne 0$, the single-panel
Filon rule `filonPanelQuad ψ x₀ h k z` equals the exact oscillatory integral of the quadratic
Lagrange interpolant `panelQuadInterp ψ x₀ h` over $[x_0, x_0 + 2h]$. -/
theorem filonPanelQuad_eq_integral_panelQuadInterp (ψ : ℝ → ℝ) (x₀ : ℝ) {h k : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) (z : ℝ) :
    filonPanelQuad ψ x₀ h k z =
      ∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * panelQuadInterp ψ x₀ h x := by
  have hθ : k * h ≠ 0 := mul_ne_zero hk hh
  set φ := k * (x₀ + h) + z
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun x ↦ Real.sin (k * x + z) * panelQuadInterp ψ x₀ h x) (a := (-1 : ℝ)) (b := 1)
    hh (x₀ + h)
  have ha : h * (-1) + (x₀ + h) = x₀ := by ring
  have hb : h * 1 + (x₀ + h) = x₀ + 2 * h := by ring
  rw [ha, hb] at hcomp
  have hmul := congrArg (h * ·) hcomp
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh, one_mul] at hmul
  rw [← hmul, filonPanelQuad_def]
  congr 1
  have hsub : ∀ u : ℝ,
      Real.sin (k * (h * u + (x₀ + h)) + z) * panelQuadInterp ψ x₀ h (h * u + (x₀ + h)) =
        ψ x₀ * ((u * (u - 1) / 2) * Real.sin (k * h * u + φ)) +
        ψ (x₀ + h) * ((1 - u ^ 2) * Real.sin (k * h * u + φ)) +
        ψ (x₀ + 2 * h) * ((u * (u + 1) / 2) * Real.sin (k * h * u + φ)) := fun u ↦ by
    simp only [panelQuadInterp, add_sub_cancel_right, mul_div_cancel_left₀ u hh, φ]
    have harg : k * (h * u + (x₀ + h)) + z = k * h * u + (k * (x₀ + h) + z) := by ring
    rw [harg]; ring
  simp_rw [hsub]
  have hint1 : IntervalIntegrable
      (fun u ↦ ψ x₀ * ((u * (u - 1) / 2) * Real.sin (k * h * u + φ))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable
      (fun u ↦ ψ (x₀ + h) * ((1 - u ^ 2) * Real.sin (k * h * u + φ))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable
      (fun u ↦ ψ (x₀ + 2 * h) * ((u * (u + 1) / 2) * Real.sin (k * h * u + φ))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_Lneg_mul_sinShift hθ, integral_L0_mul_sinShift hθ, integral_Lpos_mul_sinShift hθ]
  have hφ_sub : φ - k * h = k * x₀ + z := by dsimp only [φ]; ring
  have hφ_add : φ + k * h = k * (x₀ + 2 * h) + z := by dsimp only [φ]; ring
  rw [hφ_sub, hφ_add]
  dsimp only [φ]
  ring

/-- **Composite Filon–Lagrange equivalence**: for $h \ne 0$ and $k \ne 0$, composite Filon
quadrature equals the sum over all $n$ double-panels of the exact oscillatory integral of the
panel-wise quadratic Lagrange interpolant. -/
theorem filonShiftQuad_eq_sum_panel_interpolant (ψ : ℝ → ℝ) (a : ℝ) {h k : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) (z : ℝ) (n : ℕ) :
    filonShiftQuad ψ a h k z n =
      ∑ r ∈ Finset.range n,
        ∫ x in filonNode a h (2 * r)..(filonNode a h (2 * r) + 2 * h),
          Real.sin (k * x + z) * panelQuadInterp ψ (filonNode a h (2 * r)) h x := by
  rw [filonShiftQuad_eq_sum_panels]
  exact Finset.sum_congr rfl fun r _ ↦
    filonPanelQuad_eq_integral_panelQuadInterp ψ (filonNode a h (2 * r)) hh hk z

/-- **Exactness of composite Filon quadrature on quadratic polynomials**: for any quadratic
$p(x) = c_0 + c_1 x + c_2 x^2$, $h \ne 0$, and $k \ne 0$, `filonShiftQuad p a h k z n` equals
$\int_a^{a + 2nh} \sin(kx + z)\,p(x)\,\mathrm{d}x$ exactly. -/
theorem filonShiftQuad_eq_integral_of_quad (c₀ c₁ c₂ a : ℝ) {h k : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) (z : ℝ) (n : ℕ) :
    filonShiftQuad (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) a h k z n =
      ∫ x in a..filonNode a h (2 * n),
        Real.sin (k * x + z) * (c₀ + c₁ * x + c₂ * x ^ 2) := by
  rw [filonShiftQuad_eq_sum_panel_interpolant _ a hh hk z n]
  have hpanel : ∀ r ∈ Finset.range n,
      (∫ x in filonNode a h (2 * r)..(filonNode a h (2 * r) + 2 * h),
          Real.sin (k * x + z) *
            panelQuadInterp (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2) (filonNode a h (2 * r)) h x) =
      ∫ x in filonNode a h (2 * r)..filonNode a h (2 * (r + 1)),
        Real.sin (k * x + z) * (c₀ + c₁ * x + c₂ * x ^ 2) := fun r _ ↦ by
    have hend : filonNode a h (2 * r) + 2 * h = filonNode a h (2 * (r + 1)) := by
      simp only [filonNode]; push_cast; ring
    rw [hend]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [panelQuadInterp_of_quad c₀ c₁ c₂ _ hh x]
  rw [Finset.sum_congr rfl hpanel]
  have h0 : filonNode a h (2 * 0) = a := by simp [filonNode]
  rw [show (∫ x in a..filonNode a h (2 * n),
        Real.sin (k * x + z) * (c₀ + c₁ * x + c₂ * x ^ 2)) =
      ∫ x in filonNode a h (2 * 0)..filonNode a h (2 * n),
        Real.sin (k * x + z) * (c₀ + c₁ * x + c₂ * x ^ 2) by rw [h0]]
  exact intervalIntegral.sum_integral_adjacent_intervals (a := fun r ↦ filonNode a h (2 * r))
    (f := fun x ↦ Real.sin (k * x + z) * (c₀ + c₁ * x + c₂ * x ^ 2))
    fun r _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _

end PanelExactness

end Papers.arxiv_2101_03372
