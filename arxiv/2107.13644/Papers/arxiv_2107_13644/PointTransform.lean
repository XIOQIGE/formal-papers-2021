module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, Aynur Özcan, "Spin and
   Pseudo-Spin Symmetries in Radial Dirac Equation and Exceptional Hermite Polynomials",
   arXiv:2107.13644 (v1), https://arxiv.org/abs/2107.13644. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Point Transformations, Gauge Reductions, and Isotonic Normal Forms

Formalization of Section 3 (pre-3.2 and Section 3.2 equations `(03)`–`(h1)`, `(5)`–`(60)`,
`(11)`–`(16)`, `(155)`, `(21)`–`(23)`, and `(315)`–`(317)`) of `arXiv:2107.13644v1`, formulated on
canonical `ODE.secondOrderLinearOp 1`, `ODE.schrodingerOp`, `Polynomial.sturmLiouvilleAnalyticOp`,
and `Dynamics.schwarzian`.

## Main declarations

- `secondOrderLinearOp_one_apply`, `secondOrderLinearOp_one_eq_sturmLiouvilleAnalyticOp`,
  `secondOrderLinearOp_one_congr`, `secondOrderLinearOp_one_smul`,
  `secondOrderLinearOp_one_zero_eq_neg_schrodingerOp`: evaluation, Sturm–Liouville bridge,
  germ invariance, scaling, and Schrödinger reduction for `ODE.secondOrderLinearOp 1`.
- `secondOrderLinearOp_expGauge`, `secondOrderLinearOp_expGauge_eq_zero_iff`,
  `secondOrderLinearOp_spinGauge`, `secondOrderLinearOp_pseudospinGauge`: exponential gauge
  transformation $G(r) = \exp(M(r)) G_1(r)$ and spin/pseudospin coefficient specializations.
- `liouvilleNormalPot`, `liouvilleNormalPot_eq_schwarzian`,
  `secondOrderLinearOp_liouvilleTransform`, `schrodingerOp_liouvilleTransform`,
  `secondOrderLinearOp_liouvilleTransform_of_inv`: Liouville–Schwarzian normal-form
  transformation.
- `exceptionalHermiteG`, `exceptionalHermiteH`, `liouvilleNormalPot_exceptionalHermite`,
  `hermiteWronskianOneOne`, `isotonicNormalPot`, `liouvilleNormalPot_one_one_linear`,
  `isotonicWave`, `isotonicWave_eq_sol`, `schrodingerOp_isotonicWave_eq_zero`,
  `exceptionalHermite_one_one_cubic_sol`, `isotonicWave_cubic_witness`: specialization to
  exceptional Hermite Sturm–Liouville equations and the nonlinear isotonic oscillator.

## Source correspondence

- Equations `(03)`, `(0030)`: `ODE.secondOrderLinearOp 1`, `secondOrderLinearOp_one_apply`
- Equations `(004)` → `(0030)`: `secondOrderLinearOp_expGauge`,
  `secondOrderLinearOp_expGauge_eq_zero_iff`
- Equations `(003)`, `(4)`, `(g1)`, `(h1)`: `spinBarG`, `spinBarH`, `spinGaugeG`, `spinGaugeH`,
  `secondOrderLinearOp_spinGauge`
- Equations `(21)`–`(23)`, `(24)`–`(030)`, `(315)`–`(317)`: `pseudospinBarG`, `pseudospinBarH`,
  `pseudospinGaugeG`, `pseudospinGaugeH`, `secondOrderLinearOp_pseudospinGauge`
- Corrected `(5)` → `(60)` / `(6)`: `liouvilleNormalPot`, `liouvilleNormalPot_eq_schwarzian`,
  `secondOrderLinearOp_liouvilleTransform`, `schrodingerOp_liouvilleTransform`,
  `secondOrderLinearOp_liouvilleTransform_of_inv`
- Equations `(11)`–`(16)`, `(155)`: `exceptionalHermiteG`, `exceptionalHermiteH`,
  `liouvilleNormalPot_exceptionalHermite`, `hermiteWronskianOneOne`, `isotonicNormalPot`,
  `liouvilleNormalPot_one_one_linear`, `isotonicWave`, `isotonicWave_eq_sol`,
  `schrodingerOp_isotonicWave_eq_zero`

## Formalization Notes

In `SpinPseudoSpin-02april.tex` (`arXiv:2107.13644v1`):
1. Equations `(h1)`, `(23)`, and the unnumbered pseudospin `h(r)` omit `-(E^2 - M^2)` inside the
   outer negation; the pseudospin `h(r)` also omits `-2 \mu(r) V'(r) / (E + M - 2 V(r))`.
2. Equation `(5)` inverts the gauge factor; `(60)` and `(6)` include a spurious
   `+ g(r(z)) r'(z)^2 / 2` term (absent in `(13)`).
3. Equation `(16)` omits `+ 1 * \alpha^2`, writes `32 \alpha^2 z^2` instead of `32 \alpha^4 z^2`,
   and writes `\bar{G}''_1(z)` in the potential term instead of `\bar{G}_1(z)`.
-/

public section

namespace Papers.arxiv_2107_13644

open Filter
open scoped ContDiff Topology

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_of_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 1 f x) :
    HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_deriv_of_three {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
  (((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt

/-! ### 1. Second-Order Linear ODE Operator and Exponential Gauge Transformation -/

/-- Expansion of the canonical second-order linear ODE operator `ODE.secondOrderLinearOp 1` as
$y''(r) + g(r) y'(r) + h(r) y(r)$. -/
theorem secondOrderLinearOp_one_apply (g h y : ℝ → ℝ) (r : ℝ) :
    ODE.secondOrderLinearOp 1 g h y r = deriv (deriv y) r + g r * deriv y r + h r * y r := by
  simp only [ODE.secondOrderLinearOp_apply, Pi.one_apply, one_mul, iteratedDeriv_succ,
    iteratedDeriv_zero]

/-- Bridge identifying `ODE.secondOrderLinearOp 1` with `Polynomial.sturmLiouvilleAnalyticOp 1`.
-/
theorem secondOrderLinearOp_one_eq_sturmLiouvilleAnalyticOp (g h y : ℝ → ℝ) (r : ℝ) :
    ODE.secondOrderLinearOp 1 g h y r = Polynomial.sturmLiouvilleAnalyticOp 1 g h y r := by
  rw [secondOrderLinearOp_one_apply, Polynomial.sturmLiouvilleAnalyticOp_def, Pi.one_apply, one_mul]

/-- Germ invariance of `ODE.secondOrderLinearOp 1`. -/
theorem secondOrderLinearOp_one_congr {g₁ g₂ h₁ h₂ y₁ y₂ : ℝ → ℝ} {r : ℝ}
    (hg : g₁ r = g₂ r) (hh : h₁ r = h₂ r) (hy : y₁ =ᶠ[𝓝 r] y₂) :
    ODE.secondOrderLinearOp 1 g₁ h₁ y₁ r = ODE.secondOrderLinearOp 1 g₂ h₂ y₂ r := by
  simp only [secondOrderLinearOp_one_apply, hg, hh, hy.eq_of_nhds, hy.deriv.deriv_eq, hy.deriv_eq]

/-- When $g = 0$, `ODE.secondOrderLinearOp 1 0 h y` equals `-ODE.schrodingerOp (-h) y`. -/
theorem secondOrderLinearOp_one_zero_eq_neg_schrodingerOp (h y : ℝ → ℝ) (r : ℝ) :
    ODE.secondOrderLinearOp 1 0 h y r = -ODE.schrodingerOp (fun t ↦ -h t) y r := by
  simp only [secondOrderLinearOp_one_apply, Pi.zero_apply, zero_mul, add_zero,
    ODE.schrodingerOp_apply]
  ring

/-- Scalar homogeneity of `ODE.secondOrderLinearOp 1`. -/
theorem secondOrderLinearOp_one_smul (g h : ℝ → ℝ) (c : ℝ) (y : ℝ → ℝ) (r : ℝ) :
    ODE.secondOrderLinearOp 1 g h (fun t ↦ c * y t) r =
      c * ODE.secondOrderLinearOp 1 g h y r := by
  simpa only [Pi.smul_def, smul_eq_mul] using ODE.secondOrderLinearOp_smul 1 g h c y r

private lemma secondOrderLinearOp_expGauge_nhds {M μ g_bar h_bar G G1 : ℝ → ℝ} {r : ℝ}
    (hM : ∀ᶠ t in 𝓝 r, HasDerivAt M (μ t) t) (hG : G =ᶠ[𝓝 r] fun t ↦ Real.exp (M t) * G1 t)
    (hμ : ContDiffAt ℝ 1 μ r) (hG1 : ContDiffAt ℝ 2 G1 r) :
    ODE.secondOrderLinearOp 1 g_bar h_bar G r = Real.exp (M r) *
      ODE.secondOrderLinearOp 1 (fun t ↦ 2 * μ t + g_bar t)
        (fun t ↦ h_bar t + μ t ^ 2 + deriv μ t + g_bar t * μ t) G1 r := by
  have hG1_ev : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 2 G1 t := hG1.eventually (by simp)
  have hdG : deriv G =ᶠ[𝓝 r] fun t ↦ Real.exp (M t) * (μ t * G1 t + deriv G1 t) := by
    filter_upwards [hM, hG.eventuallyEq_nhds, hG1_ev] with t hMt hGt hG1t
    have hD : HasDerivAt (fun s ↦ Real.exp (M s) * G1 s)
        (Real.exp (M t) * μ t * G1 t + Real.exp (M t) * deriv G1 t) t :=
      ((Real.hasDerivAt_exp (M t)).comp t hMt).fun_mul (hasDerivAt_of_two hG1t)
    exact hGt.deriv_eq.trans (hD.deriv.trans (by ring))
  have hEr : HasDerivAt (fun t ↦ Real.exp (M t)) (Real.exp (M r) * μ r) r :=
    (Real.hasDerivAt_exp (M r)).comp r hM.self_of_nhds
  have hprod : HasDerivAt (fun t ↦ μ t * G1 t + deriv G1 t)
      (deriv μ r * G1 r + μ r * deriv G1 r + deriv (deriv G1) r) r :=
    ((hasDerivAt_of_one hμ).fun_mul (hasDerivAt_of_two hG1)).fun_add (hasDerivAt_deriv_of_two hG1)
  have hddG : deriv (deriv G) r = Real.exp (M r) *
      (deriv (deriv G1) r + 2 * μ r * deriv G1 r + (μ r ^ 2 + deriv μ r) * G1 r) := by
    rw [hdG.deriv_eq, (hEr.fun_mul hprod).deriv]; ring
  simp only [secondOrderLinearOp_one_apply, hddG, hdG.self_of_nhds, hG.self_of_nhds]; ring

/-- **Exponential gauge transformation**: if $M'(t) = \mu(t)$ and $G(t) = e^{M(t)} G_1(t)$ on
an open neighborhood $\Omega$ of $r$, with $\mu$ $C^1$ and $G_1$ $C^2$ at $r$, then
$G'' + \bar{g} G' + \bar{h} G = e^M (G_1'' + (2\mu + \bar{g}) G_1' +
(\bar{h} + \mu^2 + \mu' + \bar{g}\mu) G_1)$. -/
theorem secondOrderLinearOp_expGauge {Ω : Set ℝ} {M μ g_bar h_bar G G1 : ℝ → ℝ} {r : ℝ}
    (hΩ : IsOpen Ω) (hr : r ∈ Ω) (hM : ∀ t ∈ Ω, HasDerivAt M (μ t) t)
    (hG : ∀ t ∈ Ω, G t = Real.exp (M t) * G1 t)
    (hμ : ContDiffAt ℝ 1 μ r) (hG1 : ContDiffAt ℝ 2 G1 r) :
    ODE.secondOrderLinearOp 1 g_bar h_bar G r = Real.exp (M r) *
      ODE.secondOrderLinearOp 1 (fun t ↦ 2 * μ t + g_bar t)
        (fun t ↦ h_bar t + μ t ^ 2 + deriv μ t + g_bar t * μ t) G1 r :=
  secondOrderLinearOp_expGauge_nhds (Filter.eventually_of_mem (hΩ.mem_nhds hr) hM)
    (Filter.eventually_of_mem (hΩ.mem_nhds hr) hG) hμ hG1

/-- Equivalence of homogeneous ODE solutions under the exponential gauge transformation. -/
theorem secondOrderLinearOp_expGauge_eq_zero_iff {Ω : Set ℝ} {M μ g_bar h_bar G G1 : ℝ → ℝ}
    {r : ℝ} (hΩ : IsOpen Ω) (hr : r ∈ Ω) (hM : ∀ t ∈ Ω, HasDerivAt M (μ t) t)
    (hG : ∀ t ∈ Ω, G t = Real.exp (M t) * G1 t)
    (hμ : ContDiffAt ℝ 1 μ r) (hG1 : ContDiffAt ℝ 2 G1 r) :
    ODE.secondOrderLinearOp 1 g_bar h_bar G r = 0 ↔
      ODE.secondOrderLinearOp 1 (fun t ↦ 2 * μ t + g_bar t)
        (fun t ↦ h_bar t + μ t ^ 2 + deriv μ t + g_bar t * μ t) G1 r = 0 := by
  rw [secondOrderLinearOp_expGauge hΩ hr hM hG hμ hG1, mul_eq_zero,
    or_iff_right (Real.exp_ne_zero (M r))]

/-- Spin-symmetry first-order coefficient $\bar{g}(r) = 2 V'(r) / (E - M - 2 V(r))$. -/
noncomputable def spinBarG (E M : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * deriv V r / (E - M - 2 * V r)
/-- Unapplied definitional formula for `spinBarG`. -/
theorem spinBarG_def (E M : ℝ) (V : ℝ → ℝ) :
    spinBarG E M V = fun r ↦ 2 * deriv V r / (E - M - 2 * V r) := (rfl)
@[simp, grind =]
theorem spinBarG_apply (E M : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    spinBarG E M V r = 2 * deriv V r / (E - M - 2 * V r) := (rfl)

/-- Spin-symmetry zeroth-order coefficient $\bar{h}(r)$. -/
noncomputable def spinBarH (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
    2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2))
/-- Unapplied definitional formula for `spinBarH`. -/
theorem spinBarH_def (E M k : ℝ) (V U : ℝ → ℝ) :
    spinBarH E M k V U = fun r ↦
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2)) := (rfl)
@[simp, grind =]
theorem spinBarH_apply (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    spinBarH E M k V U r =
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2)) := (rfl)

/-- Spin-symmetry gauge-transformed first-order coefficient $g(r)$. -/
noncomputable def spinGaugeG (E M : ℝ) (V μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * μ r + 2 * deriv V r / (E - M - 2 * V r)
/-- Unapplied definitional formula for `spinGaugeG`. -/
theorem spinGaugeG_def (E M : ℝ) (V μ : ℝ → ℝ) :
    spinGaugeG E M V μ = fun r ↦ 2 * μ r + 2 * deriv V r / (E - M - 2 * V r) := (rfl)
@[simp, grind =]
theorem spinGaugeG_apply (E M : ℝ) (V μ : ℝ → ℝ) (r : ℝ) :
    spinGaugeG E M V μ r = 2 * μ r + 2 * deriv V r / (E - M - 2 * V r) := (rfl)

/-- Spin-symmetry gauge-transformed zeroth-order coefficient $h(r)$, with $-(E^2 - M^2)$
retained. -/
noncomputable def spinGaugeH (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
    2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2) -
    μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r)
/-- Unapplied definitional formula for `spinGaugeH`. -/
theorem spinGaugeH_def (E M k : ℝ) (V U μ : ℝ → ℝ) :
    spinGaugeH E M k V U μ = fun r ↦
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r) := (rfl)
@[simp, grind =]
theorem spinGaugeH_apply (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    spinGaugeH E M k V U μ r =
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) - (E ^ 2 - M ^ 2) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r) := (rfl)

/-- Specialization of `secondOrderLinearOp_expGauge` to spin-symmetric Dirac coefficients. -/
theorem secondOrderLinearOp_spinGauge {Ω : Set ℝ} {E mass k : ℝ} {M μ V U G G1 : ℝ → ℝ}
    {r : ℝ} (hΩ : IsOpen Ω) (hr : r ∈ Ω) (hM : ∀ t ∈ Ω, HasDerivAt M (μ t) t)
    (hG : ∀ t ∈ Ω, G t = Real.exp (M t) * G1 t)
    (hμ : ContDiffAt ℝ 1 μ r) (hG1 : ContDiffAt ℝ 2 G1 r) :
    ODE.secondOrderLinearOp 1 (spinBarG E mass V) (spinBarH E mass k V U) G r =
      Real.exp (M r) *
        ODE.secondOrderLinearOp 1 (spinGaugeG E mass V μ) (spinGaugeH E mass k V U μ) G1 r := by
  rw [secondOrderLinearOp_expGauge hΩ hr hM hG hμ hG1]
  refine congrArg (Real.exp (M r) * ·) (secondOrderLinearOp_one_congr ?_ ?_ EventuallyEq.rfl)
  · simp [spinBarG_apply, spinGaugeG_apply]
  · simp only [spinBarH_apply, spinBarG_apply, spinGaugeH_apply]; ring

/-- Pseudospin-symmetry first-order coefficient $\bar{g}(r) = 2 V'(r) / (E + M - 2 V(r))$. -/
noncomputable def pseudospinBarG (E M : ℝ) (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * deriv V r / (E + M - 2 * V r)
/-- Unapplied definitional formula for `pseudospinBarG`. -/
theorem pseudospinBarG_def (E M : ℝ) (V : ℝ → ℝ) :
    pseudospinBarG E M V = fun r ↦ 2 * deriv V r / (E + M - 2 * V r) := (rfl)
@[simp, grind =]
theorem pseudospinBarG_apply (E M : ℝ) (V : ℝ → ℝ) (r : ℝ) :
    pseudospinBarG E M V r = 2 * deriv V r / (E + M - 2 * V r) := (rfl)

/-- Pseudospin-symmetry zeroth-order coefficient $\bar{h}(r)$, with $-(E^2 - M^2)$ retained. -/
noncomputable def pseudospinBarH (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
    2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2))
/-- Unapplied definitional formula for `pseudospinBarH`. -/
theorem pseudospinBarH_def (E M k : ℝ) (V U : ℝ → ℝ) :
    pseudospinBarH E M k V U = fun r ↦
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2)) := (rfl)
@[simp, grind =]
theorem pseudospinBarH_apply (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    pseudospinBarH E M k V U r =
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2)) := (rfl)

/-- Pseudospin-symmetry gauge-transformed first-order coefficient $g(r)$. -/
noncomputable def pseudospinGaugeG (E M : ℝ) (V μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * μ r + 2 * deriv V r / (E + M - 2 * V r)
/-- Unapplied definitional formula for `pseudospinGaugeG`. -/
theorem pseudospinGaugeG_def (E M : ℝ) (V μ : ℝ → ℝ) :
    pseudospinGaugeG E M V μ = fun r ↦ 2 * μ r + 2 * deriv V r / (E + M - 2 * V r) := (rfl)
@[simp, grind =]
theorem pseudospinGaugeG_apply (E M : ℝ) (V μ : ℝ → ℝ) (r : ℝ) :
    pseudospinGaugeG E M V μ r = 2 * μ r + 2 * deriv V r / (E + M - 2 * V r) := (rfl)

/-- Pseudospin-symmetry gauge-transformed zeroth-order coefficient $h(r)$, with $-(E^2 - M^2)$
and $-2\mu(r) V'(r) / (E + M - 2 V(r))$ retained. -/
noncomputable def pseudospinGaugeH (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
    2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2) -
    μ r ^ 2 - 2 * μ r * deriv V r / (E + M - 2 * V r) - deriv μ r)
/-- Unapplied definitional formula for `pseudospinGaugeH`. -/
theorem pseudospinGaugeH_def (E M k : ℝ) (V U μ : ℝ → ℝ) :
    pseudospinGaugeH E M k V U μ = fun r ↦
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E + M - 2 * V r) - deriv μ r) := (rfl)
@[simp, grind =]
theorem pseudospinGaugeH_apply (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    pseudospinGaugeH E M k V U μ r =
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - (E ^ 2 - M ^ 2) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E + M - 2 * V r) - deriv μ r) := (rfl)

/-- Specialization of `secondOrderLinearOp_expGauge` to pseudospin-symmetric Dirac
coefficients. -/
theorem secondOrderLinearOp_pseudospinGauge {Ω : Set ℝ} {E mass k : ℝ} {M μ V U F F1 : ℝ → ℝ}
    {r : ℝ} (hΩ : IsOpen Ω) (hr : r ∈ Ω) (hM : ∀ t ∈ Ω, HasDerivAt M (μ t) t)
    (hF : ∀ t ∈ Ω, F t = Real.exp (M t) * F1 t)
    (hμ : ContDiffAt ℝ 1 μ r) (hF1 : ContDiffAt ℝ 2 F1 r) :
    ODE.secondOrderLinearOp 1 (pseudospinBarG E mass V) (pseudospinBarH E mass k V U) F r =
      Real.exp (M r) *
        ODE.secondOrderLinearOp 1 (pseudospinGaugeG E mass V μ) (pseudospinGaugeH E mass k V U μ)
          F1 r := by
  rw [secondOrderLinearOp_expGauge hΩ hr hM hF hμ hF1]
  refine congrArg (Real.exp (M r) * ·) (secondOrderLinearOp_one_congr ?_ ?_ EventuallyEq.rfl)
  · simp [pseudospinBarG_apply, pseudospinGaugeG_apply]
  · simp only [pseudospinBarH_apply, pseudospinBarG_apply, pseudospinGaugeH_apply]; ring

/-! ### 2. Liouville–Schwarzian Point Transformation -/

/-- The Liouville–Schwarzian normal-form potential arising from eliminating the first-order term
in $G_1''(r) + g(r) G_1'(r) + h(r) G_1(r)$ along $r(z)$. -/
noncomputable def liouvilleNormalPot (g h r : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(g (r z) ^ 2 * deriv r z ^ 2) / 4 + h (r z) * deriv r z ^ 2 -
    deriv g (r z) * deriv r z ^ 2 / 2 - 3 * deriv (deriv r) z ^ 2 / (4 * deriv r z ^ 2) +
    deriv (deriv (deriv r)) z / (2 * deriv r z)
/-- Unapplied definitional formula for `liouvilleNormalPot`. -/
theorem liouvilleNormalPot_def (g h r : ℝ → ℝ) :
    liouvilleNormalPot g h r = fun z ↦
      -(g (r z) ^ 2 * deriv r z ^ 2) / 4 + h (r z) * deriv r z ^ 2 -
        deriv g (r z) * deriv r z ^ 2 / 2 - 3 * deriv (deriv r) z ^ 2 / (4 * deriv r z ^ 2) +
        deriv (deriv (deriv r)) z / (2 * deriv r z) := (rfl)
@[simp, grind =]
theorem liouvilleNormalPot_apply (g h r : ℝ → ℝ) (z : ℝ) :
    liouvilleNormalPot g h r z =
      -(g (r z) ^ 2 * deriv r z ^ 2) / 4 + h (r z) * deriv r z ^ 2 -
        deriv g (r z) * deriv r z ^ 2 / 2 - 3 * deriv (deriv r) z ^ 2 / (4 * deriv r z ^ 2) +
        deriv (deriv (deriv r)) z / (2 * deriv r z) := (rfl)

/-- Identification of the geometric part of `liouvilleNormalPot` with $\frac{1}{2} S(r)(z)$. -/
theorem liouvilleNormalPot_eq_schwarzian (g h r : ℝ → ℝ) (z : ℝ) :
    liouvilleNormalPot g h r z =
      (-(g (r z) ^ 2) / 4 + h (r z) - deriv g (r z) / 2) * deriv r z ^ 2 +
        (1 / 2) * Dynamics.schwarzian r z := by
  rw [liouvilleNormalPot_apply]
  by_cases hr' : deriv r z = 0
  · rw [Dynamics.schwarzian_of_deriv_eq_zero hr', hr']; simp
  · rw [Dynamics.schwarzian_def]; simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    field_simp; ring

private lemma secondOrderLinearOp_liouvilleTransform_nhds {g h r B G1 Y : ℝ → ℝ} {z : ℝ}
    (hr : ContDiffAt ℝ 3 r z) (hr' : 0 < deriv r z)
    (hg : ContDiffAt ℝ 1 g (r z)) (hG1 : ContDiffAt ℝ 2 G1 (r z))
    (hB : ∀ᶠ t in 𝓝 z, HasDerivAt B (g (r t) * deriv r t / 2) t)
    (hY : Y =ᶠ[𝓝 z] fun t ↦ Real.exp (B t) / Real.sqrt (deriv r t) * G1 (r t)) :
    deriv (deriv Y) z + liouvilleNormalPot g h r z * Y z =
      Real.exp (B z) / Real.sqrt (deriv r z) * deriv r z ^ 2 *
        ODE.secondOrderLinearOp 1 g h G1 (r z) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (B t) / Real.sqrt (deriv r t)
  let p : ℝ → ℝ := fun t ↦ g (r t) * deriv r t / 2 - deriv (deriv r) t / (2 * deriv r t)
  have hr2_ev : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 2 r t :=
    (hr.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have hr1'_ev : ∀ᶠ t in 𝓝 z, 0 < deriv r t :=
    (hr.derivWithin (m := 2) (by norm_num)).continuousAt.eventually (lt_mem_nhds hr')
  have hG1_ev : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 2 G1 (r t) :=
    hr.continuousAt.eventually (hG1.eventually (by simp))
  have hw_deriv : ∀ {t : ℝ}, ContDiffAt ℝ 2 r t → 0 < deriv r t →
      HasDerivAt B (g (r t) * deriv r t / 2) t → HasDerivAt w (w t * p t) t := by
    intro t hrt hrt_pos hBt
    have hE := (Real.hasDerivAt_exp (B t)).comp t hBt
    have hS := (Real.hasDerivAt_sqrt hrt_pos.ne').comp t (hasDerivAt_deriv_of_two hrt)
    refine (hE.fun_div hS (Real.sqrt_ne_zero'.mpr hrt_pos)).congr_deriv ?_
    have hsq : Real.sqrt (deriv r t) ^ 2 = deriv r t := Real.sq_sqrt hrt_pos.le
    have hsne : Real.sqrt (deriv r t) ≠ 0 := Real.sqrt_ne_zero'.mpr hrt_pos
    simp only [w, p, Function.comp_apply]; field_simp; rw [hsq]; ring
  have hdY_ev : deriv Y =ᶠ[𝓝 z]
      fun t ↦ w t * (p t * G1 (r t) + deriv G1 (r t) * deriv r t) := by
    filter_upwards [hr2_ev, hr1'_ev, hB, hG1_ev, hY.eventuallyEq_nhds] with
      t hrt hrt_pos hBt hG1t hYt
    have hu : HasDerivAt (fun s ↦ G1 (r s)) (deriv G1 (r t) * deriv r t) t :=
      (hasDerivAt_of_two hG1t).comp t (hasDerivAt_of_two hrt)
    exact hYt.deriv_eq.trans (((hw_deriv hrt hrt_pos hBt).fun_mul hu).deriv.trans (by ring))
  have hrz : ContDiffAt ℝ 2 r z := hr.of_le (by norm_num)
  have hwz : HasDerivAt w (w z * p z) z := hw_deriv hrz hr' hB.self_of_nhds
  have hgr : HasDerivAt (fun t ↦ g (r t)) (deriv g (r z) * deriv r z) z :=
    (hasDerivAt_of_one hg).comp z (hasDerivAt_of_two hrz)
  have hpz : HasDerivAt p
      ((deriv g (r z) * deriv r z * deriv r z + g (r z) * deriv (deriv r) z) / 2 -
        (deriv (deriv (deriv r)) z * (2 * deriv r z) -
          deriv (deriv r) z * (2 * deriv (deriv r) z)) / (2 * deriv r z) ^ 2) z :=
    ((hgr.fun_mul (hasDerivAt_deriv_of_two hrz)).div_const 2).fun_sub
      ((hasDerivAt_deriv_deriv_of_three hr).fun_div
        ((hasDerivAt_deriv_of_two hrz).const_mul 2) (by positivity))
  have hG1r : HasDerivAt (fun t ↦ G1 (r t)) (deriv G1 (r z) * deriv r z) z :=
    (hasDerivAt_of_two hG1).comp z (hasDerivAt_of_two hrz)
  have hdG1r : HasDerivAt (fun t ↦ deriv G1 (r t)) (deriv (deriv G1) (r z) * deriv r z) z :=
    (hasDerivAt_deriv_of_two hG1).comp z (hasDerivAt_of_two hrz)
  have hq := (hpz.fun_mul hG1r).fun_add (hdG1r.fun_mul (hasDerivAt_deriv_of_two hrz))
  rw [hdY_ev.deriv_eq, (hwz.fun_mul hq).deriv, hY.self_of_nhds,
    liouvilleNormalPot_apply, secondOrderLinearOp_one_apply]
  have hr'_ne : deriv r z ≠ 0 := hr'.ne'
  simp only [w, p]; field_simp; ring

/-- **Liouville–Schwarzian point transformation**: on an open neighborhood $\Omega$ of $z$
where $B'(t) = g(r(t)) r'(t) / 2$ and $Y(t) = (e^{B(t)} / \sqrt{r'(t)}) G_1(r(t))$, with
$r$ $C^3$ at $z$, $r'(z) > 0$, $g$ $C^1$ at $r(z)$, and $G_1$ $C^2$ at $r(z)$, we have
$Y''(z) + V_{\mathrm{norm}}(z) Y(z) =
(e^{B(z)} / \sqrt{r'(z)}) r'(z)^2 (G_1'' + g G_1' + h G_1)(r(z))$. -/
theorem secondOrderLinearOp_liouvilleTransform {Ω : Set ℝ} {g h r B G1 Y : ℝ → ℝ} {z : ℝ}
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (hr : ContDiffAt ℝ 3 r z) (hr' : 0 < deriv r z)
    (hg : ContDiffAt ℝ 1 g (r z)) (hG1 : ContDiffAt ℝ 2 G1 (r z))
    (hB : ∀ t ∈ Ω, HasDerivAt B (g (r t) * deriv r t / 2) t)
    (hY : ∀ t ∈ Ω, Y t = Real.exp (B t) / Real.sqrt (deriv r t) * G1 (r t)) :
    deriv (deriv Y) z + liouvilleNormalPot g h r z * Y z =
      Real.exp (B z) / Real.sqrt (deriv r z) * deriv r z ^ 2 *
        ODE.secondOrderLinearOp 1 g h G1 (r z) :=
  secondOrderLinearOp_liouvilleTransform_nhds hr hr' hg hG1
    (Filter.eventually_of_mem (hΩ.mem_nhds hz) hB)
    (Filter.eventually_of_mem (hΩ.mem_nhds hz) hY)

/-- Connection between `secondOrderLinearOp_liouvilleTransform` and `ODE.schrodingerOp`. -/
theorem schrodingerOp_liouvilleTransform {Ω : Set ℝ} {g h r B G1 Y : ℝ → ℝ} {z : ℝ}
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (hr : ContDiffAt ℝ 3 r z) (hr' : 0 < deriv r z)
    (hg : ContDiffAt ℝ 1 g (r z)) (hG1 : ContDiffAt ℝ 2 G1 (r z))
    (hB : ∀ t ∈ Ω, HasDerivAt B (g (r t) * deriv r t / 2) t)
    (hY : ∀ t ∈ Ω, Y t = Real.exp (B t) / Real.sqrt (deriv r t) * G1 (r t)) :
    ODE.schrodingerOp (fun t ↦ -liouvilleNormalPot g h r t) Y z =
      -(Real.exp (B z) / Real.sqrt (deriv r z) * deriv r z ^ 2 *
        ODE.secondOrderLinearOp 1 g h G1 (r z)) := by
  have htr := secondOrderLinearOp_liouvilleTransform (h := h) hΩ hz hr hr' hg hG1 hB hY
  rw [ODE.schrodingerOp_apply]; linarith

/-- Inverse-gauge formulation: if $G_1(r(t)) = \sqrt{r'(t)} e^{-B(t)} Y(t)$ on $\Omega$, then
$G_1$ solves $G_1'' + g G_1' + h G_1 = 0$ at $r(z)$ iff
$Y$ solves $Y'' + V_{\mathrm{norm}} Y = 0$ at $z$. -/
theorem secondOrderLinearOp_liouvilleTransform_of_inv {Ω : Set ℝ} {g h r B G1 Y : ℝ → ℝ} {z : ℝ}
    (hΩ : IsOpen Ω) (hz : z ∈ Ω) (hr : ContDiffAt ℝ 3 r z) (hr' : 0 < deriv r z)
    (hg : ContDiffAt ℝ 1 g (r z)) (hG1 : ContDiffAt ℝ 2 G1 (r z))
    (hB : ∀ t ∈ Ω, HasDerivAt B (g (r t) * deriv r t / 2) t)
    (hG1_eq : ∀ t ∈ Ω, G1 (r t) = Real.sqrt (deriv r t) * Real.exp (-B t) * Y t) :
    deriv (deriv Y) z + liouvilleNormalPot g h r z * Y z = 0 ↔
      ODE.secondOrderLinearOp 1 g h G1 (r z) = 0 := by
  have hr1'_ev : ∀ᶠ t in 𝓝 z, 0 < deriv r t :=
    (hr.derivWithin (m := 2) (by norm_num)).continuousAt.eventually (lt_mem_nhds hr')
  have hY : Y =ᶠ[𝓝 z] fun t ↦ Real.exp (B t) / Real.sqrt (deriv r t) * G1 (r t) := by
    filter_upwards [hΩ.mem_nhds hz, hr1'_ev] with t htΩ htpos
    have hsne : Real.sqrt (deriv r t) ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
    rw [hG1_eq t htΩ, Real.exp_neg]; field_simp
  rw [secondOrderLinearOp_liouvilleTransform_nhds hr hr' hg hG1
    (Filter.eventually_of_mem (hΩ.mem_nhds hz) hB) hY]
  have hfac : Real.exp (B z) / Real.sqrt (deriv r z) * deriv r z ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.exp_ne_zero (B z)) (Real.sqrt_ne_zero'.mpr hr'))
      (pow_ne_zero 2 hr'.ne')
  exact mul_eq_zero.trans (or_iff_right hfac)

/-! ### 3. Exceptional Hermite Coefficients and Isotonic Oscillator Specialization -/

/-- Exceptional Hermite first-order coefficient $g(r) = -2(r + H'(r)/H(r))$. -/
noncomputable def exceptionalHermiteG (H : ℝ → ℝ) (r : ℝ) : ℝ :=
  -2 * (r + deriv H r / H r)
/-- Unapplied definitional formula for `exceptionalHermiteG`. -/
theorem exceptionalHermiteG_def (H : ℝ → ℝ) :
    exceptionalHermiteG H = fun r ↦ -2 * (r + deriv H r / H r) := (rfl)
@[simp, grind =]
theorem exceptionalHermiteG_apply (H : ℝ → ℝ) (r : ℝ) :
    exceptionalHermiteG H r = -2 * (r + deriv H r / H r) := (rfl)

/-- Exceptional Hermite zeroth-order coefficient
$h(r) = H''(r)/H(r) + 2r H'(r)/H(r) + 2n - 2m$. -/
noncomputable def exceptionalHermiteH (H : ℝ → ℝ) (n : ℕ) (m : ℤ) (r : ℝ) : ℝ :=
  deriv (deriv H) r / H r + 2 * r * deriv H r / H r + 2 * (n : ℝ) - 2 * (m : ℝ)
/-- Unapplied definitional formula for `exceptionalHermiteH`. -/
theorem exceptionalHermiteH_def (H : ℝ → ℝ) (n : ℕ) (m : ℤ) :
    exceptionalHermiteH H n m = fun r ↦
      deriv (deriv H) r / H r + 2 * r * deriv H r / H r + 2 * (n : ℝ) - 2 * (m : ℝ) := (rfl)
@[simp, grind =]
theorem exceptionalHermiteH_apply (H : ℝ → ℝ) (n : ℕ) (m : ℤ) (r : ℝ) :
    exceptionalHermiteH H n m r =
      deriv (deriv H) r / H r + 2 * r * deriv H r / H r + 2 * (n : ℝ) - 2 * (m : ℝ) := (rfl)

/-- Normal-form potential `liouvilleNormalPot` specialized to `(exceptionalHermiteG H,
exceptionalHermiteH H n m)`. -/
theorem liouvilleNormalPot_exceptionalHermite {H r : ℝ → ℝ} {n : ℕ} {m : ℤ} {z : ℝ}
    (hH : ContDiffAt ℝ 2 H (r z)) (hHz : H (r z) ≠ 0) :
    liouvilleNormalPot (exceptionalHermiteG H) (exceptionalHermiteH H n m) r z =
      (1 - 2 * (m : ℝ) + 2 * (n : ℝ) - r z ^ 2) * deriv r z ^ 2 +
        (-2 * (deriv H (r z) / H (r z)) ^ 2 + 2 * (deriv (deriv H) (r z) / H (r z))) *
          deriv r z ^ 2 -
        3 * deriv (deriv r) z ^ 2 / (4 * deriv r z ^ 2) +
        deriv (deriv (deriv r)) z / (2 * deriv r z) := by
  have hd_ratio := (hasDerivAt_deriv_of_two hH).fun_div (hasDerivAt_of_two hH) hHz
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (r z) := hasDerivAt_id (r z)
  have hsum := (hid.fun_add hd_ratio).const_mul (-2 : ℝ)
  have hdg : deriv (exceptionalHermiteG H) (r z) =
      -2 * (1 + (deriv (deriv H) (r z) * H (r z) - deriv H (r z) ^ 2) / H (r z) ^ 2) := by
    rw [exceptionalHermiteG_def]; exact hsum.deriv.trans (by ring)
  rw [liouvilleNormalPot_apply, hdg, exceptionalHermiteG_apply, exceptionalHermiteH_apply]
  field_simp; ring

/-- Generalized Hermite Wronskian $H_{1,1}(r) = 4(1 + 2r^2)$ for $\lambda = \{1, 1\}$. -/
noncomputable def hermiteWronskianOneOne (r : ℝ) : ℝ := 4 * (1 + 2 * r ^ 2)
/-- Unapplied definitional formula for `hermiteWronskianOneOne`. -/
theorem hermiteWronskianOneOne_def :
    hermiteWronskianOneOne = fun r : ℝ ↦ 4 * (1 + 2 * r ^ 2) := (rfl)
@[simp, grind =]
theorem hermiteWronskianOneOne_apply (r : ℝ) :
    hermiteWronskianOneOne r = 4 * (1 + 2 * r ^ 2) := (rfl)

/-- Positivity of $H_{1,1}(r) = 4(1 + 2r^2)$ everywhere on $\mathbb{R}$. -/
theorem hermiteWronskianOneOne_pos (r : ℝ) : 0 < hermiteWronskianOneOne r := by
  rw [hermiteWronskianOneOne_apply]; positivity

/-- Nonvanishing of $H_{1,1}(r) = 4(1 + 2r^2)$ everywhere on $\mathbb{R}$. -/
theorem hermiteWronskianOneOne_ne_zero (r : ℝ) : hermiteWronskianOneOne r ≠ 0 :=
  (hermiteWronskianOneOne_pos r).ne'

/-- Smoothness of `hermiteWronskianOneOne`. -/
theorem contDiff_hermiteWronskianOneOne (k : ℕ∞ω) : ContDiff ℝ k hermiteWronskianOneOne := by
  rw [hermiteWronskianOneOne_def]; fun_prop

/-- First derivative $H_{1,1}'(r) = 16 r$. -/
theorem deriv_hermiteWronskianOneOne : deriv hermiteWronskianOneOne = fun r : ℝ ↦ 16 * r := by
  ext r; rw [hermiteWronskianOneOne_def]
  have hd : HasDerivAt (fun t : ℝ ↦ 4 * (1 + 2 * t ^ 2))
      (4 * (0 + 2 * (2 * r ^ (2 - 1) * 1))) r := by
    simpa using (((hasDerivAt_const r (1 : ℝ)).fun_add
      (((hasDerivAt_id r).fun_pow 2).const_mul 2))).const_mul 4
  exact hd.deriv.trans (by ring)

/-- Second derivative $H_{1,1}''(r) = 16$. -/
theorem deriv_deriv_hermiteWronskianOneOne :
    deriv (deriv hermiteWronskianOneOne) = fun _ : ℝ ↦ 16 := by
  ext r; rw [deriv_hermiteWronskianOneOne]
  have hd : HasDerivAt (fun t : ℝ ↦ 16 * t) 16 r := by
    simpa using (hasDerivAt_id r).const_mul (16 : ℝ)
  exact hd.deriv

/-- Nonlinear isotonic oscillator potential for $H_{1,1}$ and $r(z) = \alpha z$
(corrected `(16)`). -/
noncomputable def isotonicNormalPot (α : ℝ) (n : ℕ) (m : ℤ) (z : ℝ) : ℝ :=
  (1 + 2 * ((n : ℝ) - (m : ℝ))) * α ^ 2 - α ^ 4 * z ^ 2 -
    32 * α ^ 4 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 + 8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2)
/-- Unapplied definitional formula for `isotonicNormalPot`. -/
theorem isotonicNormalPot_def (α : ℝ) (n : ℕ) (m : ℤ) :
    isotonicNormalPot α n m = fun z ↦
      (1 + 2 * ((n : ℝ) - (m : ℝ))) * α ^ 2 - α ^ 4 * z ^ 2 -
        32 * α ^ 4 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 +
        8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) := (rfl)
@[simp, grind =]
theorem isotonicNormalPot_apply (α : ℝ) (n : ℕ) (m : ℤ) (z : ℝ) :
    isotonicNormalPot α n m z =
      (1 + 2 * ((n : ℝ) - (m : ℝ))) * α ^ 2 - α ^ 4 * z ^ 2 -
        32 * α ^ 4 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 +
        8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) := (rfl)

/-- Evaluation of `liouvilleNormalPot` for $H_{1,1}$ and $r(t) = \alpha t$, yielding
`isotonicNormalPot`. -/
theorem liouvilleNormalPot_one_one_linear (α : ℝ) (n : ℕ) (m : ℤ) (z : ℝ) :
    liouvilleNormalPot (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne n m) (fun t ↦ α * t) z =
      isotonicNormalPot α n m z := by
  have hdr : deriv (fun t : ℝ ↦ α * t) = fun _ ↦ α := funext fun t ↦ by simp
  have hddr : deriv (deriv (fun t : ℝ ↦ α * t)) = fun _ ↦ 0 := by
    rw [hdr]; exact funext fun t ↦ deriv_const t α
  have hdddr : deriv (deriv (deriv (fun t : ℝ ↦ α * t))) z = 0 := by
    rw [hddr]; exact deriv_const z (0 : ℝ)
  rw [liouvilleNormalPot_exceptionalHermite (contDiff_hermiteWronskianOneOne 2).contDiffAt
    (hermiteWronskianOneOne_ne_zero (α * z)), hdddr, hddr, hdr,
    deriv_deriv_hermiteWronskianOneOne, deriv_hermiteWronskianOneOne,
    hermiteWronskianOneOne_apply, isotonicNormalPot_apply]
  by_cases hα : α = 0
  · subst hα; simp
  · have hden : 1 + 2 * α ^ 2 * z ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- Isotonic oscillator wavefunction $\bar{G}_1(z) = N e^{-(\alpha z)^2 / 2} /
(H_{1,1}(\alpha z) \sqrt{\alpha}) P(\alpha z)$ associated to a solution $P$ of the
exceptional Hermite ODE. -/
noncomputable def isotonicWave (N α : ℝ) (P : ℝ → ℝ) (z : ℝ) : ℝ :=
  N * Real.exp (-(α * z) ^ 2 / 2) / (hermiteWronskianOneOne (α * z) * Real.sqrt α) * P (α * z)
/-- Unapplied definitional formula for `isotonicWave`. -/
theorem isotonicWave_def (N α : ℝ) (P : ℝ → ℝ) :
    isotonicWave N α P = fun z ↦
      N * Real.exp (-(α * z) ^ 2 / 2) / (hermiteWronskianOneOne (α * z) * Real.sqrt α) *
        P (α * z) := (rfl)
@[simp, grind =]
theorem isotonicWave_apply (N α : ℝ) (P : ℝ → ℝ) (z : ℝ) :
    isotonicWave N α P z =
      N * Real.exp (-(α * z) ^ 2 / 2) / (hermiteWronskianOneOne (α * z) * Real.sqrt α) *
        P (α * z) := (rfl)

/-- **Isotonic oscillator wave equation**: if $\alpha > 0$ and $P$ is a $C^2$ solution at
$\alpha z$ of the exceptional Hermite ODE with weight $H_{1,1}(r) = 4(1 + 2r^2)$, then
`isotonicWave N α P` satisfies the nonlinear isotonic Schrödinger ODE at $z$. -/
theorem isotonicWave_eq_sol {N α : ℝ} {n : ℕ} {m : ℤ} {P : ℝ → ℝ} {z : ℝ}
    (hα : 0 < α) (hP : ContDiffAt ℝ 2 P (α * z))
    (hsol : ODE.secondOrderLinearOp 1 (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne n m) P (α * z) = 0) :
    deriv (deriv (isotonicWave N α P)) z +
      isotonicNormalPot α n m z * isotonicWave N α P z = 0 := by
  let B : ℝ → ℝ := fun t ↦ -(α * t) ^ 2 / 2 - Real.log (hermiteWronskianOneOne (α * t))
  have hdr : ∀ t, deriv (fun s : ℝ ↦ α * s) t = α := fun t ↦ by simp
  have hB : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt B
      (exceptionalHermiteG hermiteWronskianOneOne (α * t) *
        deriv (fun s : ℝ ↦ α * s) t / 2) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h1 : HasDerivAt (fun s : ℝ ↦ -(α * s) ^ 2 / 2) (-(α ^ 2 * t)) t :=
      (((hlin.pow 2).neg).div_const 2).congr_deriv (by ring)
    have hH := ((contDiff_hermiteWronskianOneOne 2).differentiable (by norm_num)
      (α * t)).hasDerivAt
    rw [deriv_hermiteWronskianOneOne] at hH
    have h3 : HasDerivAt (fun s ↦ Real.log (hermiteWronskianOneOne (α * s)))
        (16 * (α * t) * α / hermiteWronskianOneOne (α * t)) t := by
      simpa only [Function.comp_def] using
        (hH.comp t hlin).log (hermiteWronskianOneOne_ne_zero (α * t))
    refine (h1.sub h3).congr_deriv ?_
    rw [hdr t, exceptionalHermiteG_apply, deriv_hermiteWronskianOneOne]; ring
  have hY : ∀ t ∈ (Set.univ : Set ℝ), isotonicWave N α P t =
      Real.exp (B t) / Real.sqrt (deriv (fun s : ℝ ↦ α * s) t) * (N * P (α * t)) := fun t _ ↦ by
    rw [isotonicWave_apply, hdr t]
    simp only [B, Real.exp_sub, Real.exp_log (hermiteWronskianOneOne_pos (α * t))]; ring
  have hg : ContDiffAt ℝ 1 (exceptionalHermiteG hermiteWronskianOneOne) (α * z) := by
    have hfn : exceptionalHermiteG hermiteWronskianOneOne =
        fun t ↦ -2 * (t + 16 * t / hermiteWronskianOneOne t) := by
      ext t; rw [exceptionalHermiteG_apply, deriv_hermiteWronskianOneOne]
    rw [hfn]
    exact contDiffAt_const.mul (contDiffAt_id.add ((contDiffAt_const.mul contDiffAt_id).div
      (contDiff_hermiteWronskianOneOne 1).contDiffAt (hermiteWronskianOneOne_ne_zero (α * z))))
  have htr := secondOrderLinearOp_liouvilleTransform
    (h := exceptionalHermiteH hermiteWronskianOneOne n m) isOpen_univ (Set.mem_univ z)
    (show ContDiffAt ℝ 3 (fun t : ℝ ↦ α * t) z from contDiffAt_const.mul contDiffAt_id)
    (by rw [hdr z]; exact hα) hg (contDiffAt_const.mul hP) hB hY
  rw [liouvilleNormalPot_one_one_linear, secondOrderLinearOp_one_smul, hsol, mul_zero,
    mul_zero] at htr
  exact htr

/-- Formulation of `isotonicWave_eq_sol` in terms of `ODE.schrodingerOp`. -/
theorem schrodingerOp_isotonicWave_eq_zero {N α : ℝ} {n : ℕ} {m : ℤ} {P : ℝ → ℝ} {z : ℝ}
    (hα : 0 < α) (hP : ContDiffAt ℝ 2 P (α * z))
    (hsol : ODE.secondOrderLinearOp 1 (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne n m) P (α * z) = 0) :
    ODE.schrodingerOp (fun t ↦ -isotonicNormalPot α n m t) (isotonicWave N α P) z = 0 := by
  rw [ODE.schrodingerOp_apply]; linarith [isotonicWave_eq_sol (N := N) hα hP hsol]

/-- Non-vacuous degree-3 exceptional Hermite polynomial solution $P_3(r) = r(2r^2 + 3)$ to the
$X_2$-Hermite ODE with $n = 3$, $m = 2$. -/
theorem exceptionalHermite_one_one_cubic_sol (r : ℝ) :
    ODE.secondOrderLinearOp 1 (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne 3 2) (fun t ↦ t * (2 * t ^ 2 + 3)) r = 0 := by
  have hd1 : deriv (fun t : ℝ ↦ t * (2 * t ^ 2 + 3)) = fun t : ℝ ↦ 6 * t ^ 2 + 3 :=
    funext fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * (2 * s ^ 2 + 3))
          (1 * (2 * t ^ 2 + 3) + t * (2 * (2 * t ^ (2 - 1) * 1) + 0)) t := by
        simpa using (hasDerivAt_id t).fun_mul
          ((((hasDerivAt_id t).fun_pow 2).const_mul 2).fun_add (hasDerivAt_const t 3))
      exact h1.deriv.trans (by ring)
  have hd2 : deriv (deriv (fun t : ℝ ↦ t * (2 * t ^ 2 + 3))) = fun t : ℝ ↦ 12 * t := by
    rw [hd1]; exact funext fun t ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ 6 * s ^ 2 + 3) (6 * (2 * t ^ (2 - 1) * 1) + 0) t := by
        simpa using (((hasDerivAt_id t).fun_pow 2).const_mul 6).fun_add (hasDerivAt_const t 3)
      exact h2.deriv.trans (by ring)
  rw [secondOrderLinearOp_one_apply, hd2, hd1, exceptionalHermiteG_apply, exceptionalHermiteH_apply,
    deriv_deriv_hermiteWronskianOneOne, deriv_hermiteWronskianOneOne,
    hermiteWronskianOneOne_apply]
  have hden : 4 * (1 + 2 * r ^ 2) ≠ 0 := hermiteWronskianOneOne_ne_zero r
  push_cast; field_simp; ring

/-- Non-vacuity witness for the isotonic oscillator wave equation using $P_3(r) = r(2r^2 + 3)$. -/
theorem isotonicWave_cubic_witness {N α : ℝ} (hα : 0 < α) (z : ℝ) :
    deriv (deriv (isotonicWave N α (fun t ↦ t * (2 * t ^ 2 + 3)))) z +
      isotonicNormalPot α 3 2 z * isotonicWave N α (fun t ↦ t * (2 * t ^ 2 + 3)) z = 0 :=
  isotonicWave_eq_sol hα (by fun_prop) (exceptionalHermite_one_one_cubic_sol (α * z))

end Papers.arxiv_2107_13644
