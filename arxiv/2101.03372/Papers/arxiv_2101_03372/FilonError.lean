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
public import Papers.arxiv_2101_03372.Filon

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Error Bounds for Composite Filon Quadrature

Frequency-independent error bounds for composite Filon quadrature on piecewise quadratic
approximations and $C^3$ integrands from Section 3 (`\label{filon}`) and Section 4
(`Remark \ref{rem1}`) of R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic
oscillators driven by time-varying and random forces* (`arXiv:2101.03372v1`).

## Main declarations

* `Papers.«arxiv-2101.03372».abs_panelQuadInterp_le`: Lebesgue-constant stability bound
  $|P(x)| \le \frac{5}{4}\delta$ for three-point quadratic Lagrange interpolation on
  $[x_0, x_0 + 2h]$.
* `Papers.«arxiv-2101.03372».abs_filonPanelQuad_sub_integral_le`,
  `Papers.«arxiv-2101.03372».abs_filonShiftQuad_sub_integral_le`: frequency-independent composite
  Filon error bound $|E_F(\psi)| \le \frac{9}{4}(b - a)\delta$ when $\psi$ is approximated within
  $\delta$ by a piecewise quadratic function on the Filon panels.
* `Papers.«arxiv-2101.03372».abs_filonOscSinQuad_sub_integral_le`,
  `Papers.«arxiv-2101.03372».abs_filonOscCosQuad_sub_integral_le`: specialization to the
  variation-of-constants subinterval sine and cosine Filon quadrature operators.
* `Papers.«arxiv-2101.03372».exists_quad_approx_of_contDiffOn_three`,
  `Papers.«arxiv-2101.03372».abs_filonOscSinQuad_sub_integral_of_contDiff_three`,
  `Papers.«arxiv-2101.03372».abs_filonOscCosQuad_sub_integral_of_contDiff_three`,
  `Papers.«arxiv-2101.03372».filonH`: $O(h_1^3)$ error bounds for $C^3$ integrands and the
  asymptotic coefficient $H(\theta)$ from Equation `\eqref{filon_error}`.

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 3 (`\label{filon}`): piecewise quadratic approximation error bound and
    Equation `\eqref{filon_error}`.
  - Section 4 (`\label{convergence}`): Remark 1 (`\eqref{filon_error}` bound for $C^3$ forcing).

## Formalization notes

Section 3 states the uniform piecewise-quadratic error bound as $(b - a)\delta$ without the
quadratic Lagrange Lebesgue factor $1 + \Lambda_2 = 9/4$; Section 3's expression for $H(\theta)$
in `\eqref{filon_error}` also exhibits a pole as $\theta \to 0$. Both are noted under
`## Formalization Notes` in `Papers/arxiv-2101.03372/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory Set

/-! ### 1. Quadratic Lagrange Lebesgue Bound and Piecewise-Quadratic Filon Error -/

section PiecewiseQuadraticError

private lemma abs_quadLagrangeBasis_sum_le {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    |u * (u - 1) / 2| + |1 - u ^ 2| + |u * (u + 1) / 2| ≤ 5 / 4 := by
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith
  rw [abs_of_nonneg h1]
  rcases le_or_gt 0 u with hu0 | hu0
  · have hneg : u * (u - 1) / 2 ≤ 0 := by nlinarith
    have hpos : 0 ≤ u * (u + 1) / 2 := by nlinarith
    rw [abs_of_nonpos hneg, abs_of_nonneg hpos]
    nlinarith [sq_nonneg (u - 1 / 2)]
  · have hpos : 0 ≤ u * (u - 1) / 2 := by nlinarith
    have hneg : u * (u + 1) / 2 ≤ 0 := by nlinarith
    rw [abs_of_nonneg hpos, abs_of_nonpos hneg]
    nlinarith [sq_nonneg (u + 1 / 2)]

/-- Pointwise stability bound for `panelQuadInterp`: if $|e(x)| \le \delta$ on $[x_0, x_0 + 2h]$
with $h > 0$, then $|P(e)(x)| \le \frac{5}{4}\delta$ on $[x_0, x_0 + 2h]$. -/
theorem abs_panelQuadInterp_le {e : ℝ → ℝ} {x₀ h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (he : ∀ x ∈ Set.Icc x₀ (x₀ + 2 * h), |e x| ≤ δ)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ (x₀ + 2 * h)) :
    |panelQuadInterp e x₀ h x| ≤ (5 / 4) * δ := by
  rw [panelQuadInterp_def]
  dsimp only
  set u := (x - (x₀ + h)) / h
  have hu1 : -1 ≤ u := by
    rw [le_div_iff₀ hh]
    linarith [hx.1]
  have hu2 : u ≤ 1 := by
    rw [div_le_iff₀ hh]
    linarith [hx.2]
  have he0 : |e x₀| ≤ δ := he x₀ ⟨le_rfl, by linarith⟩
  have he1 : |e (x₀ + h)| ≤ δ := he (x₀ + h) ⟨by linarith, by linarith⟩
  have he2 : |e (x₀ + 2 * h)| ≤ δ := he (x₀ + 2 * h) ⟨by linarith, le_rfl⟩
  have htri1 : |(u * (u - 1) / 2) * e x₀ + (1 - u ^ 2) * e (x₀ + h) +
      (u * (u + 1) / 2) * e (x₀ + 2 * h)| ≤
      |(u * (u - 1) / 2) * e x₀| + |(1 - u ^ 2) * e (x₀ + h)| +
      |(u * (u + 1) / 2) * e (x₀ + 2 * h)| := by
    linarith [abs_add_le ((u * (u - 1) / 2) * e x₀ + (1 - u ^ 2) * e (x₀ + h))
        ((u * (u + 1) / 2) * e (x₀ + 2 * h)),
      abs_add_le ((u * (u - 1) / 2) * e x₀) ((1 - u ^ 2) * e (x₀ + h))]
  have hmul_le : |u * (u - 1) / 2| * |e x₀| + |1 - u ^ 2| * |e (x₀ + h)| +
      |u * (u + 1) / 2| * |e (x₀ + 2 * h)| ≤
      |u * (u - 1) / 2| * δ + |1 - u ^ 2| * δ + |u * (u + 1) / 2| * δ :=
    add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left he0 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left he2 (abs_nonneg _))
  calc |(u * (u - 1) / 2) * e x₀ + (1 - u ^ 2) * e (x₀ + h) +
          (u * (u + 1) / 2) * e (x₀ + 2 * h)|
      ≤ |(u * (u - 1) / 2) * e x₀| + |(1 - u ^ 2) * e (x₀ + h)| +
          |(u * (u + 1) / 2) * e (x₀ + 2 * h)| := htri1
    _ = |u * (u - 1) / 2| * |e x₀| + |1 - u ^ 2| * |e (x₀ + h)| +
          |u * (u + 1) / 2| * |e (x₀ + 2 * h)| := by
          rw [abs_mul, abs_mul, abs_mul]
    _ ≤ |u * (u - 1) / 2| * δ + |1 - u ^ 2| * δ + |u * (u + 1) / 2| * δ := hmul_le
    _ = (|u * (u - 1) / 2| + |1 - u ^ 2| + |u * (u + 1) / 2|) * δ := by ring
    _ ≤ (5 / 4) * δ := mul_le_mul_of_nonneg_right (abs_quadLagrangeBasis_sum_le hu1 hu2) hδ

/-- Single-panel Filon quadrature error bound: if $\psi$ is continuous and approximated within
$\delta$ on $[x_0, x_0 + 2h]$ by a quadratic polynomial $q(x) = c_0 + c_1 x + c_2 x^2$, then for
every $k \ne 0$ and phase $z \in \mathbb{R}$,
$$
  \left|\int_{x_0}^{x_0 + 2h} \sin(kx + z)\,\psi(x)\,\mathrm{d}x -
    \mathrm{filonPanelQuad}(\psi, x_0, h, k, z)\right| \le \frac{9}{4}(2h)\delta.
$$ -/
theorem abs_filonPanelQuad_sub_integral_le {ψ : ℝ → ℝ} {x₀ h δ : ℝ} {k : ℝ}
    (hh : 0 < h) (hk : k ≠ 0) (hδ : 0 ≤ δ)
    (hψ : ContinuousOn ψ (Set.Icc x₀ (x₀ + 2 * h)))
    (happrox : ∃ c₀ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc x₀ (x₀ + 2 * h),
      |ψ x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ) (z : ℝ) :
    |(∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * ψ x) -
        filonPanelQuad ψ x₀ h k z| ≤ (9 / 4) * (2 * h) * δ := by
  obtain ⟨c₀, c₁, c₂, hq⟩ := happrox
  let q : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * x ^ 2
  have hq_exact : filonPanelQuad q x₀ h k z =
      ∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * q x := by
    have h1 := filonShiftQuad_eq_sum_panels q x₀ h k z 1
    rw [Finset.range_one, Finset.sum_singleton, filonNode_zero] at h1
    rw [← h1, filonShiftQuad_eq_integral_of_quad c₀ c₁ c₂ x₀ hh.ne' hk z 1]
    have hend : filonNode x₀ h (2 * 1) = x₀ + 2 * h := by
      rw [filonNode_def]; push_cast; ring
    rw [hend]
  have hsub_quad : filonPanelQuad ψ x₀ h k z - filonPanelQuad q x₀ h k z =
      ∫ x in x₀..(x₀ + 2 * h),
        Real.sin (k * x + z) * panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x := by
    rw [← filonPanelQuad_sub, filonPanelQuad_eq_integral_panelQuadInterp _ x₀ hh.ne' hk z]
  have hint_ψ : IntervalIntegrable (fun x ↦ Real.sin (k * x + z) * ψ x)
      volume x₀ (x₀ + 2 * h) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact ((Real.continuous_sin.comp (by fun_prop)).continuousOn.mul hψ).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_q : IntervalIntegrable (fun x ↦ Real.sin (k * x + z) * q x)
      volume x₀ (x₀ + 2 * h) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hdecomp : (∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * ψ x) -
      filonPanelQuad ψ x₀ h k z =
      (∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * (ψ x - q x)) -
        ∫ x in x₀..(x₀ + 2 * h),
          Real.sin (k * x + z) * panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x := by
    have hlin : (∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * ψ x) -
        (∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * q x) =
        ∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * (ψ x - q x) := by
      rw [← intervalIntegral.integral_sub hint_ψ hint_q]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith [hq_exact, hsub_quad, hlin]
  have h1 : ‖∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * (ψ x - q x)‖ ≤
      δ * |(x₀ + 2 * h) - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.sin (k * x + z)| * |ψ x - q x|
        ≤ 1 * δ := mul_le_mul (Real.abs_sin_le_one _) (hq x (Ioc_subset_Icc_self hx))
          (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have h2 : ‖∫ x in x₀..(x₀ + 2 * h),
      Real.sin (k * x + z) * panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x‖ ≤
      ((5 / 4) * δ) * |(x₀ + 2 * h) - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.sin (k * x + z)| * |panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x|
        ≤ 1 * ((5 / 4) * δ) := mul_le_mul (Real.abs_sin_le_one _)
          (abs_panelQuadInterp_le hh hδ (fun y hy ↦ hq y hy) (Ioc_subset_Icc_self hx))
          (abs_nonneg _) zero_le_one
      _ = (5 / 4) * δ := one_mul _
  have hw : |(x₀ + 2 * h) - x₀| = 2 * h := by
    rw [show (x₀ + 2 * h) - x₀ = 2 * h by ring, abs_of_pos (by linarith)]
  rw [hdecomp]
  rw [Real.norm_eq_abs] at h1 h2
  rw [hw] at h1 h2
  calc |(∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * (ψ x - q x)) -
          ∫ x in x₀..(x₀ + 2 * h),
            Real.sin (k * x + z) * panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x|
      ≤ |∫ x in x₀..(x₀ + 2 * h), Real.sin (k * x + z) * (ψ x - q x)| +
          |∫ x in x₀..(x₀ + 2 * h),
            Real.sin (k * x + z) * panelQuadInterp (fun x ↦ ψ x - q x) x₀ h x| :=
        abs_sub _ _
    _ ≤ δ * (2 * h) + ((5 / 4) * δ) * (2 * h) := add_le_add h1 h2
    _ = (9 / 4) * (2 * h) * δ := by ring

/-- Composite Filon quadrature error bound on $n$ double-panels $[a, a + 2nh]$: if $\psi$ is
continuous and approximated within $\delta$ on each panel $[x_{2r}, x_{2r+2}]$ ($r < n$) by a
quadratic polynomial, then
$$
  \left|\int_a^{a + 2nh} \sin(kx + z)\,\psi(x)\,\mathrm{d}x -
    \mathrm{filonShiftQuad}(\psi, a, h, k, z, n)\right| \le \frac{9}{4}(2nh)\delta.
$$ -/
theorem abs_filonShiftQuad_sub_integral_le {ψ : ℝ → ℝ} {a h δ k : ℝ} {n : ℕ}
    (hh : 0 < h) (hk : k ≠ 0) (hδ : 0 ≤ δ)
    (hψ : ContinuousOn ψ (Set.Icc a (filonNode a h (2 * n))))
    (happrox : ∀ r < n, ∃ c₀ c₁ c₂ : ℝ,
      ∀ x ∈ Set.Icc (filonNode a h (2 * r)) (filonNode a h (2 * r) + 2 * h),
        |ψ x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ) (z : ℝ) :
    |(∫ x in a..filonNode a h (2 * n), Real.sin (k * x + z) * ψ x) -
        filonShiftQuad ψ a h k z n| ≤ (9 / 4) * (2 * (n : ℝ) * h) * δ := by
  have hint_all : ∀ r < n, IntervalIntegrable (fun x ↦ Real.sin (k * x + z) * ψ x)
      volume (filonNode a h (2 * r)) (filonNode a h (2 * (r + 1))) := fun r hr ↦ by
    have hsub : Set.Icc (filonNode a h (2 * r)) (filonNode a h (2 * (r + 1))) ⊆
        Set.Icc a (filonNode a h (2 * n)) := by
      refine Set.Icc_subset_Icc ?_ ?_
      · rw [filonNode_def]; nlinarith [show (0 : ℝ) ≤ (2 * r : ℕ) by positivity]
      · simp only [filonNode_def]; push_cast
        have : (r + 1 : ℝ) ≤ n := by exact_mod_cast hr
        nlinarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by
      simp only [filonNode_def]; push_cast; nlinarith)]
    exact ((Real.continuous_sin.comp (by fun_prop)).continuousOn.mul
      (hψ.mono hsub)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsplit : (∫ x in a..filonNode a h (2 * n), Real.sin (k * x + z) * ψ x) =
      ∑ r ∈ Finset.range n,
        ∫ x in filonNode a h (2 * r)..(filonNode a h (2 * r) + 2 * h),
          Real.sin (k * x + z) * ψ x := by
    have h0 : filonNode a h (2 * 0) = a := by rw [filonNode_def]; simp
    rw [show (∫ x in a..filonNode a h (2 * n), Real.sin (k * x + z) * ψ x) =
          ∫ x in filonNode a h (2 * 0)..filonNode a h (2 * n),
            Real.sin (k * x + z) * ψ x by rw [h0],
      ← intervalIntegral.sum_integral_adjacent_intervals
        (a := fun r ↦ filonNode a h (2 * r)) fun r hr ↦ hint_all r hr]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hend : filonNode a h (2 * (r + 1)) = filonNode a h (2 * r) + 2 * h := by
      simp only [filonNode_def]; push_cast; ring
    rw [hend]
  rw [hsplit, filonShiftQuad_eq_sum_panels, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ Finset.range n,
          ((∫ x in filonNode a h (2 * r)..(filonNode a h (2 * r) + 2 * h),
              Real.sin (k * x + z) * ψ x) -
            filonPanelQuad ψ (filonNode a h (2 * r)) h k z)|
      ≤ ∑ r ∈ Finset.range n,
          |(∫ x in filonNode a h (2 * r)..(filonNode a h (2 * r) + 2 * h),
              Real.sin (k * x + z) * ψ x) -
            filonPanelQuad ψ (filonNode a h (2 * r)) h k z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range n, (9 / 4) * (2 * h) * δ := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrn : r < n := Finset.mem_range.mp hr
        have hsub : Set.Icc (filonNode a h (2 * r)) (filonNode a h (2 * r) + 2 * h) ⊆
            Set.Icc a (filonNode a h (2 * n)) := by
          refine Set.Icc_subset_Icc ?_ ?_
          · rw [filonNode_def]; nlinarith [show (0 : ℝ) ≤ (2 * r : ℕ) by positivity]
          · simp only [filonNode_def]; push_cast
            have : (r + 1 : ℝ) ≤ n := by exact_mod_cast hrn
            nlinarith
        exact abs_filonPanelQuad_sub_integral_le hh hk hδ (hψ.mono hsub) (happrox r hrn) z
    _ = (9 / 4) * (2 * (n : ℝ) * h) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Variation-of-constants subinterval Filon sine quadrature error bound on $[a, b]$ ($a < b$,
$\omega \ne 0$, $r \ge 1$ double-panels):
$$
  \left|\int_a^b \sin((b - s)\omega)\,g(s)\,\mathrm{d}s -
    \mathcal{Q}_F^S(a, b, \omega)\right| \le \frac{9}{4}(b - a)\delta.
$$ -/
theorem abs_filonOscSinQuad_sub_integral_le {g : ℝ → ℝ} {a b ω δ : ℝ} {r : ℕ}
    (hab : a < b) (hω : ω ≠ 0) (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (hg : ContinuousOn g (Set.Icc a b))
    (happrox : ∀ m < r, ∃ c₀ c₁ c₂ : ℝ,
      ∀ x ∈ Set.Icc (filonNode a ((b - a) / (2 * (r : ℝ))) (2 * m))
        (filonNode a ((b - a) / (2 * (r : ℝ))) (2 * m) + 2 * ((b - a) / (2 * (r : ℝ)))),
        |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ) :
    |(∫ s in a..b, Real.sin ((b - s) * ω) * g s) - filonOscSinQuad g a b ω r| ≤
      (9 / 4) * (b - a) * δ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  set h₁ := (b - a) / (2 * (r : ℝ))
  have hh₁ : 0 < h₁ := div_pos (sub_pos.mpr hab) (by positivity)
  have hend : filonNode a h₁ (2 * r) = b := by
    rw [filonNode_def]; dsimp only [h₁]; push_cast; field_simp [hr_pos.ne']; ring
  have hwid : 2 * (r : ℝ) * h₁ = b - a := by
    dsimp only [h₁]; field_simp [hr_pos.ne']
  have hsin_eq : ∀ s : ℝ, Real.sin ((b - s) * ω) * g s =
      Real.sin (-ω * s + b * ω) * g s := fun s ↦ by
    have : (b - s) * ω = -ω * s + b * ω := by ring
    rw [this]
  have hg' : ContinuousOn g (Set.Icc a (filonNode a h₁ (2 * r))) := by rwa [hend]
  simp_rw [hsin_eq]
  rw [filonOscSinQuad_def]
  have hmain := abs_filonShiftQuad_sub_integral_le hh₁ (neg_ne_zero.mpr hω) hδ
    hg' happrox (b * ω)
  rwa [hend, hwid] at hmain

/-- Variation-of-constants subinterval Filon cosine quadrature error bound on $[a, b]$ ($a < b$,
$\omega \ne 0$, $r \ge 1$ double-panels):
$$
  \left|\int_a^b \cos((b - s)\omega)\,g(s)\,\mathrm{d}s -
    \mathcal{Q}_F^C(a, b, \omega)\right| \le \frac{9}{4}(b - a)\delta.
$$ -/
theorem abs_filonOscCosQuad_sub_integral_le {g : ℝ → ℝ} {a b ω δ : ℝ} {r : ℕ}
    (hab : a < b) (hω : ω ≠ 0) (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (hg : ContinuousOn g (Set.Icc a b))
    (happrox : ∀ m < r, ∃ c₀ c₁ c₂ : ℝ,
      ∀ x ∈ Set.Icc (filonNode a ((b - a) / (2 * (r : ℝ))) (2 * m))
        (filonNode a ((b - a) / (2 * (r : ℝ))) (2 * m) + 2 * ((b - a) / (2 * (r : ℝ)))),
        |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ) :
    |(∫ s in a..b, Real.cos ((b - s) * ω) * g s) - filonOscCosQuad g a b ω r| ≤
      (9 / 4) * (b - a) * δ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  set h₁ := (b - a) / (2 * (r : ℝ))
  have hh₁ : 0 < h₁ := div_pos (sub_pos.mpr hab) (by positivity)
  have hend : filonNode a h₁ (2 * r) = b := by
    rw [filonNode_def]; dsimp only [h₁]; push_cast; field_simp [hr_pos.ne']; ring
  have hwid : 2 * (r : ℝ) * h₁ = b - a := by
    dsimp only [h₁]; field_simp [hr_pos.ne']
  have hcos_eq : ∀ s : ℝ, Real.cos ((b - s) * ω) * g s =
      Real.sin (-ω * s + (b * ω + Real.pi / 2)) * g s := fun s ↦ by
    have : -ω * s + (b * ω + Real.pi / 2) = (b - s) * ω + Real.pi / 2 := by ring
    rw [this, Real.sin_add_pi_div_two]
  have hg' : ContinuousOn g (Set.Icc a (filonNode a h₁ (2 * r))) := by rwa [hend]
  simp_rw [hcos_eq]
  rw [filonOscCosQuad_def]
  have hmain := abs_filonShiftQuad_sub_integral_le hh₁ (neg_ne_zero.mpr hω) hδ
    hg' happrox (b * ω + Real.pi / 2)
  rwa [hend, hwid] at hmain

end PiecewiseQuadraticError

/-! ### 2. Smooth $C^3$ Error Bounds and Asymptotic Coefficient $H(\theta)$ -/

section SmoothFilonError

/-- Asymptotic coefficient
$H(\theta) = \left|\frac{\sin\theta}{3\theta^2} + \frac{\sin\theta}{\theta^3} -
  \frac{\cos\theta}{\theta^4}\right|$
from Equation `\eqref{filon_error}` in Section 3. -/
def filonH (θ : ℝ) : ℝ :=
  |Real.sin θ / (3 * θ ^ 2) + Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 4|

theorem filonH_def (θ : ℝ) :
    filonH θ = |Real.sin θ / (3 * θ ^ 2) + Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 4| := by rfl

/-- On any panel $[x_0, x_0 + 2h]$ ($h > 0$), a $C^3$ function $g$ with $|g^{(3)}| \le M$ is
approximated within $\frac{2}{3} M h^3$ by its three-point quadratic Lagrange interpolant. -/
theorem exists_quad_approx_of_contDiffOn_three {g : ℝ → ℝ} {x₀ h M : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hg : ContDiffOn ℝ 3 g (Set.Icc x₀ (x₀ + 2 * h)))
    (hB : ∀ s ∈ Set.Icc x₀ (x₀ + 2 * h),
      |iteratedDerivWithin 3 g (Set.Icc x₀ (x₀ + 2 * h)) s| ≤ M) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc x₀ (x₀ + 2 * h),
      |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ (2 / 3) * M * h ^ 3 := by
  let ξ : Fin 3 → ℝ := ![x₀, x₀ + h, x₀ + 2 * h]
  have hξ_inj : Function.Injective ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ξ] at hij ⊢ <;> linarith
  have hξ_mem : ∀ j : Fin 3, ξ j ∈ Set.Icc x₀ (x₀ + 2 * h) := fun j ↦ by
    fin_cases j
    · exact ⟨by simp [ξ], by simp [ξ]; linarith⟩
    · refine ⟨?_, ?_⟩ <;> simp [ξ] <;> linarith
    · exact ⟨by simp [ξ]; linarith, by simp [ξ]⟩
  let c₀ : ℝ :=
    (x₀ + h) * (x₀ + 2 * h) / (2 * h ^ 2) * g x₀ -
      x₀ * (x₀ + 2 * h) / h ^ 2 * g (x₀ + h) +
      x₀ * (x₀ + h) / (2 * h ^ 2) * g (x₀ + 2 * h)
  let c₁ : ℝ :=
    -(2 * x₀ + 3 * h) / (2 * h ^ 2) * g x₀ +
      2 * (x₀ + h) / h ^ 2 * g (x₀ + h) -
      (2 * x₀ + h) / (2 * h ^ 2) * g (x₀ + 2 * h)
  let c₂ : ℝ :=
    1 / (2 * h ^ 2) * g x₀ - 1 / h ^ 2 * g (x₀ + h) + 1 / (2 * h ^ 2) * g (x₀ + 2 * h)
  refine ⟨c₀, c₁, c₂, fun x hx ↦ ?_⟩
  have hξ0 : ξ 0 = x₀ := by simp [ξ]
  have hξ1 : ξ 1 = x₀ + h := by simp [ξ]
  have hξ2 : ξ 2 = x₀ + 2 * h := by simp [ξ]
  have hrecon_eq : Lagrange.nodalReconstruct ξ (fun j ↦ g (ξ j)) x =
      c₀ + c₁ * x + c₂ * x ^ 2 := by
    rw [Lagrange.nodalReconstruct_apply, Fin.sum_univ_three]
    have hb0 : (Lagrange.basis Finset.univ ξ 0).eval x =
        ((x - (x₀ + h)) / (-h)) * ((x - (x₀ + 2 * h)) / (-(2 * h))) := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      simp only [Lagrange.basis, Lagrange.basisDivisor, herase, Finset.prod_pair
        (by decide : (1 : Fin 3) ≠ 2), Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hξ0, hξ1, hξ2]
      field_simp [hh.ne']
      ring
    have hb1 : (Lagrange.basis Finset.univ ξ 1).eval x =
        ((x - x₀) / h) * ((x - (x₀ + 2 * h)) / (-h)) := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      simp only [Lagrange.basis, Lagrange.basisDivisor, herase, Finset.prod_pair
        (by decide : (0 : Fin 3) ≠ 2), Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hξ0, hξ1, hξ2]
      ring_nf
    have hb2 : (Lagrange.basis Finset.univ ξ 2).eval x =
        ((x - x₀) / (2 * h)) * ((x - (x₀ + h)) / h) := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      simp only [Lagrange.basis, Lagrange.basisDivisor, herase, Finset.prod_pair
        (by decide : (0 : Fin 3) ≠ 1), Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hξ0, hξ1, hξ2]
      ring_nf
    rw [hb0, hb1, hb2, hξ0, hξ1, hξ2]
    simp only [smul_eq_mul, c₀, c₁, c₂]
    field_simp [hh.ne']
    ring
  have hrem := Lagrange.norm_sub_nodalReconstruct_le (M := 2) (by linarith) hξ_inj
    hξ_mem hg (fun s hs ↦ by simpa [Real.norm_eq_abs] using hB s hs) hx
  rw [Real.norm_eq_abs, hrecon_eq] at hrem
  have hprod : ∏ j : Fin 3, |x - ξ j| ≤ 4 * h ^ 3 := by
    rw [Fin.prod_univ_three, hξ0, hξ1, hξ2]
    have d0 : |x - x₀| ≤ 2 * h := by
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have d1 : |x - (x₀ + h)| ≤ h := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have d2 : |x - (x₀ + 2 * h)| ≤ 2 * h := by
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
    calc |x - x₀| * |x - (x₀ + h)| * |x - (x₀ + 2 * h)|
        ≤ (2 * h) * h * (2 * h) := by gcongr
      _ = 4 * h ^ 3 := by ring
  have hrem' : |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ M / 6 * (4 * h ^ 3) := by
    have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at hrem
    exact hrem.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  linarith

/-- Unconditional $O(h_1^3)$ variation-of-constants Filon sine quadrature error bound for $C^3$
forcing $g$ with $|g^{(3)}| \le M$ on $[a, b]$, where $h_1 = (b - a) / (2r)$. -/
theorem abs_filonOscSinQuad_sub_integral_of_contDiff_three {g : ℝ → ℝ} {a b ω M : ℝ} {r : ℕ}
    (hab : a < b) (hω : ω ≠ 0) (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 3 g)
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDeriv 3 g s| ≤ M) :
    |(∫ s in a..b, Real.sin ((b - s) * ω) * g s) - filonOscSinQuad g a b ω r| ≤
      (3 / 2) * M * (b - a) * ((b - a) / (2 * (r : ℝ))) ^ 3 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  set h₁ := (b - a) / (2 * (r : ℝ))
  have hh₁ : 0 < h₁ := div_pos (sub_pos.mpr hab) (by positivity)
  have hbound := abs_filonOscSinQuad_sub_integral_le hab hω hr
    (δ := (2 / 3) * M * h₁ ^ 3) (by positivity) hg.continuous.continuousOn fun m hm ↦ ?_
  · calc |(∫ s in a..b, Real.sin ((b - s) * ω) * g s) - filonOscSinQuad g a b ω r|
        ≤ (9 / 4) * (b - a) * ((2 / 3) * M * h₁ ^ 3) := hbound
      _ = (3 / 2) * M * (b - a) * h₁ ^ 3 := by ring
  · have hsub : Set.Icc (filonNode a h₁ (2 * m)) (filonNode a h₁ (2 * m) + 2 * h₁) ⊆
        Set.Icc a b := by
      refine Set.Icc_subset_Icc ?_ ?_
      · rw [filonNode_def]; nlinarith [show (0 : ℝ) ≤ (2 * m : ℕ) by positivity]
      · simp only [filonNode_def]; push_cast
        have hm1 : (m + 1 : ℝ) ≤ r := by exact_mod_cast hm
        have hend : a + 2 * (r : ℝ) * h₁ = b := by
          dsimp only [h₁]; field_simp [hr_pos.ne']; ring
        nlinarith
    exact exists_quad_approx_of_contDiffOn_three hh₁ hM hg.contDiffOn
      fun s hs ↦ by
        have heq : iteratedDerivWithin 3 g
            (Set.Icc (filonNode a h₁ (2 * m)) (filonNode a h₁ (2 * m) + 2 * h₁)) s =
            iteratedDeriv 3 g s := by
          simp only [iteratedDerivWithin, iteratedDeriv]
          rw [iteratedFDerivWithin_eq_iteratedFDeriv
            (uniqueDiffOn_Icc (by linarith)) hg.contDiffAt hs]
        rw [heq]; exact hB s (hsub hs)

/-- Unconditional $O(h_1^3)$ variation-of-constants Filon cosine quadrature error bound for $C^3$
forcing $g$ with $|g^{(3)}| \le M$ on $[a, b]$, where $h_1 = (b - a) / (2r)$. -/
theorem abs_filonOscCosQuad_sub_integral_of_contDiff_three {g : ℝ → ℝ} {a b ω M : ℝ} {r : ℕ}
    (hab : a < b) (hω : ω ≠ 0) (hr : 1 ≤ r) (hM : 0 ≤ M)
    (hg : ContDiff ℝ 3 g)
    (hB : ∀ s ∈ Set.Icc a b, |iteratedDeriv 3 g s| ≤ M) :
    |(∫ s in a..b, Real.cos ((b - s) * ω) * g s) - filonOscCosQuad g a b ω r| ≤
      (3 / 2) * M * (b - a) * ((b - a) / (2 * (r : ℝ))) ^ 3 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  set h₁ := (b - a) / (2 * (r : ℝ))
  have hh₁ : 0 < h₁ := div_pos (sub_pos.mpr hab) (by positivity)
  have hbound := abs_filonOscCosQuad_sub_integral_le hab hω hr
    (δ := (2 / 3) * M * h₁ ^ 3) (by positivity) hg.continuous.continuousOn fun m hm ↦ ?_
  · calc |(∫ s in a..b, Real.cos ((b - s) * ω) * g s) - filonOscCosQuad g a b ω r|
        ≤ (9 / 4) * (b - a) * ((2 / 3) * M * h₁ ^ 3) := hbound
      _ = (3 / 2) * M * (b - a) * h₁ ^ 3 := by ring
  · have hsub : Set.Icc (filonNode a h₁ (2 * m)) (filonNode a h₁ (2 * m) + 2 * h₁) ⊆
        Set.Icc a b := by
      refine Set.Icc_subset_Icc ?_ ?_
      · rw [filonNode_def]; nlinarith [show (0 : ℝ) ≤ (2 * m : ℕ) by positivity]
      · simp only [filonNode_def]; push_cast
        have hm1 : (m + 1 : ℝ) ≤ r := by exact_mod_cast hm
        have hend : a + 2 * (r : ℝ) * h₁ = b := by
          dsimp only [h₁]; field_simp [hr_pos.ne']; ring
        nlinarith
    exact exists_quad_approx_of_contDiffOn_three hh₁ hM hg.contDiffOn
      fun s hs ↦ by
        have heq : iteratedDerivWithin 3 g
            (Set.Icc (filonNode a h₁ (2 * m)) (filonNode a h₁ (2 * m) + 2 * h₁)) s =
            iteratedDeriv 3 g s := by
          simp only [iteratedDerivWithin, iteratedDeriv]
          rw [iteratedFDerivWithin_eq_iteratedFDeriv
            (uniqueDiffOn_Icc (by linarith)) hg.contDiffAt hs]
        rw [heq]; exact hB s (hsub hs)

end SmoothFilonError

end Papers.arxiv_2101_03372
