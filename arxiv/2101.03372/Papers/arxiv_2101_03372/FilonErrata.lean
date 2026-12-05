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

public import Papers.arxiv_2101_03372.FilonConvergence
public import Papers.arxiv_2101_03372.FilonError
public import Papers.arxiv_2101_03372.Propagator

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Typographical and Algebraic Discrepancies

Formal counterexamples on genuine mathematical objects witnessing the typographical and algebraic
discrepancies in compiled Sections 3 and 4 of R. D'Ambrosio and C. Scalone, *On the numerical
solution of stochastic oscillators driven by time-varying and random forces*
(`arXiv:2101.03372v1`).

## Main declarations

* `Papers.«arxiv-2101.03372».printedFilonEvenSum`,
  `Papers.«arxiv-2101.03372».printedFilonSinQuad`: verbatim Section 3 displays for $S_{2r}$ and
  Equation `\eqref{formula_filon}` (lines 255–264).
* `Papers.«arxiv-2101.03372».printedFilonSinQuad_counterexample`: counterexample on
  $\psi(x) \equiv 1$, $[0, \pi]$, $k = 3$, $n = 1$ showing `printedFilonSinQuad` gives
  $2/3 - 32/(27\pi^2) \ne 2/3 = \int_0^\pi \sin(3x)\,\mathrm{d}x$.
* `Papers.«arxiv-2101.03372».printedFilonBound_counterexample`: counterexample on $[0, \pi]$
  showing the Filon quadrature error can exceed $(b - a)\delta$ (requiring the quadratic Lagrange
  Lebesgue factor $9/4$ proved in `abs_filonShiftQuad_sub_integral_le`).
* `Papers.«arxiv-2101.03372».filonH_unbounded_near_zero`: proof that Section 3's expression
  $H(\theta)$ in `\eqref{filon_error}` (line 280) blows up as $\theta \to 0^+$.
* `Papers.«arxiv-2101.03372».printedDetForcing_spurious_eps_counterexample`,
  `Papers.«arxiv-2101.03372».printedStochVelCoeff_sign_counterexample`: counterexamples for the
  spurious $\varepsilon$ factor in $\hat{d}_1, \hat{d}_2$ (lines 341–359) and the opposite sign in
  the $s_2$ coefficient $\sin(jh\omega)\sin(h\omega) - \cos(h\omega)\cos(jh\omega)$ (line 345).
* `Papers.«arxiv-2101.03372».printedTheorem1_posBound_counterexample`,
  `Papers.«arxiv-2101.03372».printedTheorem1_velBound_counterexample`: counterexamples on canonical
  infinite-dimensional Brownian motion (`stdWienerInfinitePi`) showing that the literal printed
  Theorem 1 position bound $\mathbb{E}|X_n - X_{t_n}|^2 \le C h^2 + D \omega^{-2} h^4$ (line 326)
  and velocity bound $\mathbb{E}|V_n - V_{t_n}|^2 \le (C + \delta^2 h^2) T^2$ (line 331) fail
  when $\delta$ is independent of $h$.

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 3 (`\label{filon}`): lines 255–264, line 277, and line 280.
  - Section 4 (`\label{convergence}`): Theorem 1 and proof, lines 326, 331, and 341–359.
* See `Papers/arxiv-2101.03372/README.md` (`## Formalization Notes`) for details on all
  discrepancies and their repaired formal counterparts.
-/

public section

namespace Papers.arxiv_2101_03372

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Section 3 Filon Sum Display (`\eqref{formula_filon}`, lines 255–264) -/

/-- Verbatim even sum $S_{2r}$ printed in Section 3 (line 263), with leading factor $2$ instead of
trapezoidal endpoint weight $1/2$ and omitting $k$ inside $\sin(x_{2r})$. -/
def printedFilonEvenSum (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) : ℝ :=
  2 * (∑ r ∈ Finset.range (n + 1), ψ (filonNode a h (2 * r)) * Real.sin (filonNode a h (2 * r))) -
    ψ a * Real.sin (k * a) - ψ (filonNode a h (2 * n)) * Real.sin (k * filonNode a h (2 * n))

/-- Verbatim odd sum $S_{2r+1}$ printed in Section 3 (line 264), omitting $k$ inside
$\sin(x_{2r-1})$. -/
def printedFilonOddSum (ψ : ℝ → ℝ) (a h : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, ψ (filonNode a h (2 * r + 1)) * Real.sin (filonNode a h (2 * r + 1))

/-- Verbatim Filon sine formula printed in Equation `\eqref{formula_filon}` (line 255). -/
def printedFilonSinQuad (ψ : ℝ → ℝ) (a h k : ℝ) (n : ℕ) : ℝ :=
  h * (filonAlpha (k * h) * (ψ a * Real.cos (k * a) -
        ψ (filonNode a h (2 * n)) * Real.cos (k * filonNode a h (2 * n))) +
      filonBeta (k * h) * printedFilonEvenSum ψ a h k n +
      filonGamma (k * h) * printedFilonOddSum ψ a h n)

/-- **Counterexample to printed Equation `\eqref{formula_filon}` (lines 255–264)**: for the
constant integrand $\psi(x) = 1$ on $[0, \pi]$ ($a = 0$, $n = 1$, $h = \pi/2$, $k = 3$), the exact
integral $\int_0^\pi \sin(3x)\,\mathrm{d}x = 2/3$ and the corrected rule `filonSinQuad` evaluates to
$2/3$, whereas `printedFilonSinQuad` evaluates to $2/3 - 32/(27\pi^2) \ne 2/3$. -/
theorem printedFilonSinQuad_counterexample :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin (3 * x) * (1 : ℝ)) = 2 / 3 ∧
      filonSinQuad (fun _ ↦ 1) 0 (Real.pi / 2) 3 1 = 2 / 3 ∧
      printedFilonSinQuad (fun _ ↦ 1) 0 (Real.pi / 2) 3 1 ≠ 2 / 3 := by
  have hint : (∫ x in (0 : ℝ)..Real.pi, Real.sin (3 * x) * (1 : ℝ)) = 2 / 3 := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u)
      (three_ne_zero : (3 : ℝ) ≠ 0) (a := 0) (b := Real.pi)
    have h3pi : Real.cos (3 * Real.pi) = -1 := by
      have h1 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [h1, Real.cos_add_two_pi, Real.cos_pi]
    simp only [mul_one]
    rw [hcomp]
    simp only [mul_zero, integral_sin, Real.cos_zero, h3pi, smul_eq_mul]
    norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : Real.pi / 2 ≠ 0 := div_ne_zero hpi two_ne_zero
  have hcorr : filonSinQuad (fun _ ↦ 1) 0 (Real.pi / 2) 3 1 = 2 / 3 := by
    have hfn : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ 1 + 0 * t + 0 * t ^ 2 := by ext t; ring
    rw [filonSinQuad_def, hfn,
      filonShiftQuad_eq_integral_of_quad 1 0 0 0 hpi2 three_ne_zero 0 1]
    have hend : filonNode 0 (Real.pi / 2) (2 * 1) = Real.pi := by
      rw [filonNode_def]; push_cast; ring
    rw [hend]
    simp only [zero_mul, add_zero]
    exact hint
  have hprint :
      printedFilonSinQuad (fun _ ↦ 1) 0 (Real.pi / 2) 3 1 = 2 / 3 - 32 / (27 * Real.pi ^ 2) := by
    simp only [printedFilonSinQuad, printedFilonEvenSum, printedFilonOddSum, filonAlpha_def,
      filonBeta_def, filonGamma_def, filonNode_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    push_cast
    have ha : 0 + (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    have hb : 0 + (1 : ℝ) * (Real.pi / 2) = Real.pi / 2 := by ring
    have h3pi2_cos : Real.cos (3 * (Real.pi / 2)) = 0 := by
      rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have h3pi2_sin : Real.sin (3 * (Real.pi / 2)) = -1 := by
      rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    have h3pi_sin : Real.sin (3 * Real.pi) = 0 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
    have h3pi_cos : Real.cos (3 * Real.pi) = -1 := by
      rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
    rw [ha, hb, h3pi2_cos, h3pi2_sin, h3pi_sin, h3pi_cos]
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, Real.cos_zero, Real.sin_zero,
      Real.sin_pi, Real.sin_pi_div_two]
    field_simp [hpi]
    ring
  refine ⟨hint, hcorr, ?_⟩
  rw [hprint]
  intro heq
  have h0 : 32 / (27 * Real.pi ^ 2) = 0 := by linarith
  have hpos : 0 < 32 / (27 * Real.pi ^ 2) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (sq_pos_of_ne_zero hpi))
  linarith

/-! ### 2. Section 3 Piecewise-Quadratic Error Constant (`(b - a)\delta`, line 277) -/

/-- **Counterexample to the unscaled $(b - a)\delta$ bound in Section 3 (line 277)**: for $a = 0$,
$n = 1$, $h = \pi/2$, $k = 1$, $p \equiv 0$, $\delta = 1$, and the continuous function
$f(x) = 1 - 2\max(0, 1 - 200|x - \pi/2|)$ with $f(0) = f(\pi) = 1$ and $f(\pi/2) = -1$, we have
$|f(x) - 0| \le 1$ everywhere on $[0, \pi]$, while the Filon quadrature error exceeds
$\pi = (\pi - 0)\cdot 1$ (it is bounded instead by $\frac{9}{4}(b - a)\delta$ via
`abs_filonShiftQuad_sub_integral_le`). -/
theorem printedFilonBound_counterexample :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |f x - 0| ≤ 1) ∧
      (Real.pi - 0) * 1 <
        |(∫ x in (0 : ℝ)..Real.pi, Real.sin x * f x) -
          filonSinQuad f 0 (Real.pi / 2) 1 1| := by
  let w : ℝ := 1 / 200
  let hat : ℝ → ℝ := fun x ↦ max 0 (1 - |x - Real.pi / 2| / w)
  let f : ℝ → ℝ := fun x ↦ 1 - 2 * hat x
  refine ⟨f, by dsimp only [f, hat]; fun_prop, ?_, ?_⟩
  · intro x _
    have h0 : 0 ≤ hat x := le_max_left _ _
    have h1 : hat x ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
    simp only [sub_zero, f]
    rw [abs_le]
    constructor <;> linarith
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have hhat0 : hat 0 = 0 := by
      simp only [hat, w, zero_sub, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
      exact max_eq_left (by linarith)
    have hhat_mid : hat (Real.pi / 2) = 1 := by
      simp [hat]
    have hhat_pi : hat Real.pi = 0 := by
      simp only [hat, w]
      have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [hsub, abs_of_pos (half_pos Real.pi_pos)]
      exact max_eq_left (by linarith)
    have hquad : filonSinQuad f 0 (Real.pi / 2) 1 1 = 2 - 32 / Real.pi ^ 2 := by
      simp only [filonSinQuad_def, filonShiftQuad_def, filonEvenSum_def, filonOddSum_def,
        filonAlpha_def, filonBeta_def, filonGamma_def, filonNode_def, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty]
      push_cast
      have ha : 0 + (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
      have hb : 0 + (1 : ℝ) * (Real.pi / 2) = Real.pi / 2 := by ring
      have hc : 1 * (Real.pi / 2) = Real.pi / 2 := one_mul _
      rw [ha, hb, hc]
      simp only [zero_mul, add_zero, zero_add, one_mul, Real.cos_zero, Real.cos_pi,
        Real.sin_zero, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hf0 : f 0 = 1 := by simp [f, hhat0]
      have hfmid : f (Real.pi / 2) = -1 := by simp [f, hhat_mid]; ring
      have hfpi : f Real.pi = 1 := by simp [f, hhat_pi]
      rw [hf0, hfmid, hfpi]
      field_simp [hpi]
      ring
    have hint_ge : 2 - 4 * w ≤ ∫ x in (0 : ℝ)..Real.pi, Real.sin x * f x := by
      have hsplit : (fun x ↦ Real.sin x * f x) = fun x ↦ Real.sin x - 2 * (Real.sin x * hat x) := by
        ext x; simp only [f]; ring
      have hint_sin : IntervalIntegrable (fun x ↦ Real.sin x) volume 0 Real.pi :=
        Real.continuous_sin.intervalIntegrable _ _
      have hint_prod : IntervalIntegrable (fun x ↦ Real.sin x * hat x) volume 0 Real.pi :=
        (Real.continuous_sin.mul (by dsimp only [hat]; fun_prop)).intervalIntegrable _ _
      rw [hsplit, intervalIntegral.integral_sub hint_sin (hint_prod.const_mul 2),
        intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      have hhat_int : ∫ x in (0 : ℝ)..Real.pi, Real.sin x * hat x ≤ 2 * w := by
        let box : ℝ → ℝ := (Set.Icc (Real.pi / 2 - w) (Real.pi / 2 + w)).indicator (fun _ ↦ 1)
        have hbox_int : IntervalIntegrable box volume 0 Real.pi := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
          exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator
            measurableSet_Icc).mono_set Ioc_subset_Icc_self
        have hle : ∫ x in (0 : ℝ)..Real.pi, Real.sin x * hat x ≤
            ∫ x in (0 : ℝ)..Real.pi, box x := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le hint_prod hbox_int fun x hx ↦ ?_
          by_cases hmem : x ∈ Set.Icc (Real.pi / 2 - w) (Real.pi / 2 + w)
          · simp only [box, Set.indicator_of_mem hmem]
            have hsin : Real.sin x ≤ 1 := Real.sin_le_one x
            have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc hx
            have hhat1 : hat x ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
            have hhat0' : 0 ≤ hat x := le_max_left _ _
            nlinarith
          · simp only [box, Set.indicator_of_notMem hmem]
            have hhat_zero : hat x = 0 := by
              simp only [hat, max_eq_left_iff, sub_nonpos,
                le_div_iff₀ (show (0 : ℝ) < w by norm_num), one_mul]
              by_contra hlt
              push Not at hlt
              rw [abs_lt] at hlt
              exact hmem ⟨by linarith, by linarith⟩
            simp [hhat_zero]
        have hbox_val : ∫ x in (0 : ℝ)..Real.pi, box x = 2 * w := by
          rw [intervalIntegral.integral_of_le Real.pi_pos.le]
          have hsub : Set.Icc (Real.pi / 2 - w) (Real.pi / 2 + w) ⊆ Set.Ioc 0 Real.pi :=
            fun x hx ↦ ⟨by dsimp [w] at hx; linarith [hx.1], by dsimp [w] at hx; linarith [hx.2]⟩
          simp only [box]
          rw [MeasureTheory.integral_indicator measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hsub,
            MeasureTheory.integral_const, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Icc, ENNReal.toReal_ofReal (by dsimp [w]; linarith),
            smul_eq_mul, mul_one]
          ring
        linarith
      linarith
    rw [hquad]
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hgt_pi : Real.pi < 32 / Real.pi ^ 2 - 4 * w := by
      dsimp only [w]
      have hsq : Real.pi ^ 2 < 10 := by nlinarith
      have hdiv : (3.2 : ℝ) < 32 / Real.pi ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_ne_zero hpi)]; linarith
      linarith [hpi_lt, hdiv]
    have hdiff : (2 - 4 * w) - (2 - 32 / Real.pi ^ 2) = 32 / Real.pi ^ 2 - 4 * w := by ring
    have h1 : Real.pi < (2 - 4 * w) - (2 - 32 / Real.pi ^ 2) := by
      rw [hdiff]; exact hgt_pi
    have h2 : (2 - 4 * w) - (2 - 32 / Real.pi ^ 2) ≤
        (∫ x in (0 : ℝ)..Real.pi, Real.sin x * f x) - (2 - 32 / Real.pi ^ 2) :=
      sub_le_sub_right hint_ge _
    have hgt : (Real.pi - 0) * 1 <
        (∫ x in (0 : ℝ)..Real.pi, Real.sin x * f x) - (2 - 32 / Real.pi ^ 2) := by
      simpa only [sub_zero, mul_one] using lt_of_lt_of_le h1 h2
    have hpos : 0 < (∫ x in (0 : ℝ)..Real.pi, Real.sin x * f x) - (2 - 32 / Real.pi ^ 2) :=
      lt_trans (by linarith [Real.pi_pos]) hgt
    rw [abs_of_pos hpos]
    exact hgt

/-! ### 3. Section 3 Coefficient $H(\theta)$ (`\eqref{filon_error}`, line 280) -/

/-- **Unboundedness of Section 3's $H(\theta)$ as $\theta \to 0^+$ (line 280)**: for every $B > 0$,
there exists $\theta \in (0, 1)$ with `filonH θ > B` (due to the $-\cos\theta / \theta^4$ pole). -/
theorem filonH_unbounded_near_zero {B : ℝ} (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ B < filonH θ := by
  let θ : ℝ := min (1 / 2) ((6 * B + 20) ^ (-(1 / 4 : ℝ)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_lt_one : θ < 1 := lt_of_le_of_lt hθ_half (by norm_num)
  refine ⟨θ, hθ_pos, hθ_lt_one, ?_⟩
  have hcos : 1 / 2 ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le
    (by linarith [Real.pi_gt_three])
  have hθ4_le : θ ^ 4 ≤ (6 * B + 20)⁻¹ := by
    have hle : θ ≤ (6 * B + 20) ^ (-(1 / 4 : ℝ)) := min_le_right _ _
    calc θ ^ 4 ≤ ((6 * B + 20) ^ (-(1 / 4 : ℝ))) ^ 4 := by gcongr
      _ = (6 * B + 20) ^ ((-(1 / 4 : ℝ)) * 4) := by
          rw [← Real.rpow_mul_natCast (by linarith)]; push_cast; rfl
      _ = (6 * B + 20) ^ (-1 : ℝ) := by norm_num
      _ = (6 * B + 20)⁻¹ := Real.rpow_neg_one _
  have hinv_ge : 6 * B + 20 ≤ (θ ^ 4)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) (pow_pos hθ_pos 4)]
    exact hθ4_le
  have hterm3 : (2 * θ ^ 4)⁻¹ ≤ Real.cos θ / θ ^ 4 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (pow_pos hθ_pos 4)]
    nlinarith [pow_pos hθ_pos 4]
  rw [filonH_def]
  have hpos4 : 0 < (θ ^ 4)⁻¹ := inv_pos.mpr (pow_pos hθ_pos 4)
  have hlow : (1 / 6) * (θ ^ 4)⁻¹ ≤
      -(Real.sin θ / (3 * θ ^ 2) + Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 4) := by
    have hsin_le_θ : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    have h2 : 4 * θ ^ 2 ≤ 1 := by nlinarith
    have hsq : 4 * θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
    have hterm1' : Real.sin θ / (3 * θ ^ 2) ≤ (12 * θ ^ 4)⁻¹ := by
      calc Real.sin θ / (3 * θ ^ 2) ≤ 1 / (3 * θ ^ 2) := by gcongr; exact Real.sin_le_one θ
        _ ≤ 1 / (12 * θ ^ 4) := one_div_le_one_div_of_le (by positivity) (by linarith [hsq])
        _ = (12 * θ ^ 4)⁻¹ := one_div _
    have hterm2' : Real.sin θ / θ ^ 3 ≤ (4 * θ ^ 4)⁻¹ := by
      calc Real.sin θ / θ ^ 3 ≤ θ / θ ^ 3 := by gcongr
        _ = 1 / θ ^ 2 := by field_simp [hθ_pos.ne']
        _ ≤ 1 / (4 * θ ^ 4) := one_div_le_one_div_of_le (by positivity) hsq
        _ = (4 * θ ^ 4)⁻¹ := one_div _
    have h12 : (12 * θ ^ 4)⁻¹ = (1 / 12) * (θ ^ 4)⁻¹ := by ring
    have h4 : (4 * θ ^ 4)⁻¹ = (1 / 4) * (θ ^ 4)⁻¹ := by ring
    have h2inv : (2 * θ ^ 4)⁻¹ = (1 / 2) * (θ ^ 4)⁻¹ := by ring
    linarith [hterm1', hterm2', hterm3, h12, h4, h2inv]
  have hneg : Real.sin θ / (3 * θ ^ 2) + Real.sin θ / θ ^ 3 - Real.cos θ / θ ^ 4 < 0 := by
    linarith [hlow, hpos4]
  rw [abs_of_neg hneg]
  linarith [hinv_ge, hlow]

/-! ### 4. Section 4 Proof of Theorem 1 Discrepancies (lines 341–359) -/

/-- **Counterexample to the spurious $\varepsilon$ factor in $\hat{d}_1$ (line 352)**: for the
purely deterministic forced oscillator ($\varepsilon = 0$, $\omega = 1$, $g(t) \equiv 1$, $t = 1$),
the exact forcing term `detPositionForce 1 (fun _ ↦ 1) 1 = 1 - Real.cos 1 ≠ 0`, whereas line 352's
expression `ω⁻¹ * ε * ∫ ...` vanishes at $\varepsilon = 0$. -/
theorem printedDetForcing_spurious_eps_counterexample :
    detPositionForce 1 (fun _ ↦ 1) 1 ≠
      (1 : ℝ)⁻¹ * (0 : ℝ) * ∫ s in (0 : ℝ)..1, Real.sin ((1 - s) * 1) * 1 := by
  rw [detPositionForce_def]
  simp only [inv_one, one_mul, zero_mul]
  have hint : ∫ s in (0 : ℝ)..1, Real.sin (1 - s) = 1 - Real.cos 1 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.sin u) (1 : ℝ)
      (a := 0) (b := 1)
    simp only [sub_zero, sub_self, integral_sin, Real.cos_zero] at hcomp
    exact hcomp
  simp only [mul_one]
  rw [hint]
  intro heq
  have hcos : Real.cos 1 = 1 := by linarith
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hsq := Real.sin_sq_add_cos_sq 1
  nlinarith

/-- **Counterexample to the sign in the $s_2$ coefficient (line 345)**: for $j = 1$, $h = 1$,
$\omega = 1$, the printed coefficient $\sin(1)\sin(1) - \cos(1)\cos(1) = -\cos 2$ has the opposite
sign to the true coefficient $\cos((j + 1)h\omega) = \cos 2$ in `fullyDiscrStateL2_eq_unrolled`. -/
theorem printedStochVelCoeff_sign_counterexample :
    Real.sin 1 * Real.sin 1 - Real.cos 1 * Real.cos 1 ≠ Real.cos 2 := by
  have hcos2 : Real.cos 2 = Real.cos 1 * Real.cos 1 - Real.sin 1 * Real.sin 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.cos_add]
  rw [hcos2]
  intro heq
  have hzero : Real.cos 2 = 0 := by linarith
  have hcos_neg : Real.cos 2 < 0 := by
    rw [← Real.sin_pi_div_two_sub]
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · linarith [Real.pi_lt_four]
    · linarith [Real.pi_gt_three]
  linarith

/-! ### 5. Section 4 Printed Theorem 1 Bounds (lines 326 and 331) -/

private lemma oscSpike_eq_zero_at_grid (δ : ℝ) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    δ * Real.sin (2 * Real.pi * (n : ℝ) * ((k : ℝ) / (2 * (n : ℝ)))) ^ 2 = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) = (k : ℝ) * Real.pi := by
    field_simp [hn_ne]
  rw [harg, Real.sin_nat_mul_pi]
  ring

private lemma filonPanelQuad_oscSpike_eq_zero (δ : ℝ) {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k z : ℝ) :
    filonPanelQuad (fun s : ℝ ↦ δ * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2)
      ((m : ℝ) * (1 / (n : ℝ)))
      ((((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) - (m : ℝ) * (1 / (n : ℝ))) / (2 * (1 : ℕ)))
      k z = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h0 : (m : ℝ) * (1 / (n : ℝ)) = ((2 * m : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    push_cast; field_simp [hn_ne]
  have h1 : (m : ℝ) * (1 / (n : ℝ)) +
      (((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) - (m : ℝ) * (1 / (n : ℝ))) / (2 * (1 : ℕ)) =
      ((2 * m + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    push_cast; field_simp [hn_ne]; ring
  have h2 : (m : ℝ) * (1 / (n : ℝ)) +
      2 * ((((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) - (m : ℝ) * (1 / (n : ℝ))) / (2 * (1 : ℕ))) =
      ((2 * m + 2 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    push_cast; field_simp [hn_ne]; ring
  rw [filonPanelQuad_def, h1, h2, h0]
  rw [oscSpike_eq_zero_at_grid δ hn (2 * m),
    oscSpike_eq_zero_at_grid δ hn (2 * m + 1),
    oscSpike_eq_zero_at_grid δ hn (2 * m + 2)]
  ring

private lemma filonOscSinQuad_oscSpike_eq_zero (δ : ℝ) {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    filonOscSinQuad (fun s : ℝ ↦ δ * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2)
      ((m : ℝ) * (1 / (n : ℝ))) (((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) 1 1 = 0 := by
  rw [filonOscSinQuad_def, filonShiftQuad_eq_sum_panels, Finset.range_one,
    Finset.sum_singleton, filonNode_zero]
  exact filonPanelQuad_oscSpike_eq_zero δ hn m (-1) (((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) * 1)

private lemma filonOscCosQuad_oscSpike_eq_zero (δ : ℝ) {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    filonOscCosQuad (fun s : ℝ ↦ δ * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2)
      ((m : ℝ) * (1 / (n : ℝ))) (((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) 1 1 = 0 := by
  rw [filonOscCosQuad_def, filonShiftQuad_eq_sum_panels, Finset.range_one,
    Finset.sum_singleton, filonNode_zero]
  exact filonPanelQuad_oscSpike_eq_zero δ hn m (-1)
    (((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) * 1 + Real.pi / 2)

private lemma wienerStepL2_sum_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (h : ℝ≥0) (n : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, c m • wienerStepL2 hW h m =
      hW.wienerIntegralL2 (n * h)
        (∑ m ∈ Finset.range n,
          indicatorConstLp 2 (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
            measurableSet_Ioc (measure_ne_top _ _) (c m)) := by
  symm
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := Finset.mem_range.mp hm
  have hle1 : (m : ℝ≥0) * h ≤ ((m + 1 : ℕ) : ℝ≥0) * h := by
    gcongr; exact_mod_cast Nat.le_succ m
  have hle2 : ((m + 1 : ℕ) : ℝ≥0) * h ≤ n * h := by
    gcongr; exact_mod_cast hmn
  have hle3 : (m : ℝ≥0) * h ≤ n * h := hle1.trans hle2
  rw [hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le (n * h) hle1,
    min_eq_left hle2, min_eq_left hle3, wienerStepL2_def]
  congr 2
  simp [add_mul]

private lemma lpConstOfPreBrownian_zero_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (b : ℝ) :
    lpConstOfPreBrownian hW 0 - lpConstOfPreBrownian hW b = lpConstOfPreBrownian hW (-b) := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  simp only [lpConstOfPreBrownian_def]
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 P (0 : ℝ), Lp.coeFn_const 2 P b,
    Lp.coeFn_const 2 P (-b), Lp.coeFn_sub (Lp.const 2 P (0 : ℝ)) (Lp.const 2 P b)]
    with ω h1 h2 h3 h4
  change (Lp.const 2 P (0 : ℝ) - Lp.const 2 P b) ω = (Lp.const 2 P (-b)) ω
  simp only [h4, Pi.sub_apply, h1, h2, h3, Function.const_apply, zero_sub]

private lemma filonDiscrPosL2_sub_exactPositionL2_sq_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (ε : ℝ) (g : ℝ → ℝ) (h : ℝ≥0) (n : ℕ)
    (hqS : ∀ m : ℕ, filonOscSinQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1 = 0)
    (hqC : ∀ m : ℕ, filonOscCosQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1 = 0) :
    (detPositionForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 ≤
      ‖filonDiscrPosL2 hW 1 ε 0 0 g h 1 n - exactPositionL2 hW 1 ε 0 0 g (n * h)‖ ^ 2 := by
  have hqS' : (fun m : ℕ ↦ filonOscSinQuad g ((m : ℝ) * (h : ℝ))
      (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1) = fun _ ↦ 0 := funext hqS
  have hqC' : (fun m : ℕ ↦ filonOscCosQuad g ((m : ℝ) * (h : ℝ))
      (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1) = fun _ ↦ 0 := funext hqC
  have hpos_eq : filonDiscrPosL2 hW 1 ε 0 0 g h 1 n =
      (fullyDiscrStateL2 hW 1 ε 0 0 h (fun _ ↦ 0) (fun _ ↦ 0) n).1 := by
    rw [filonDiscrPosL2_def, filonDiscrStateL2_def, hqS', hqC']
  have hunroll := fullyDiscrStateL2_eq_unrolled hW one_ne_zero ε 0 0 h (fun _ ↦ 0) (fun _ ↦ 0) n
  let stepLp : Lp ℝ 2 (timeMeasure (n * h)) :=
    ∑ m ∈ Finset.range n,
      indicatorConstLp 2 (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
        measurableSet_Ioc (measure_ne_top _ _) (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * 1))
  have hdecomp : filonDiscrPosL2 hW 1 ε 0 0 g h 1 n - exactPositionL2 hW 1 ε 0 0 g (n * h) =
      lpConstOfPreBrownian hW (-detPositionForce 1 g ((n * h : ℝ≥0) : ℝ)) +
        hW.wienerIntegralL2 (n * h) ((ε * 1⁻¹) • stepLp - (ε * 1⁻¹) • sinKernelL2 1 (n * h)) := by
    rw [hpos_eq, hunroll, exactPositionL2_def, detPosition_def, stochPositionL2_def]
    simp only [mul_zero, inv_one, one_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [add_sub_add_comm, lpConstOfPreBrownian_zero_sub,
      wienerStepL2_sum_eq_wienerIntegralL2 hW h n
        (fun m ↦ Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * 1)),
      ← map_smul, ← map_smul, ← map_sub]
  rw [hdecomp, norm_lpConst_add_wienerIntegralL2_sq, neg_sq]
  linarith [sq_nonneg
    ‖(ε * 1⁻¹) • stepLp - (ε * 1⁻¹) • sinKernelL2 1 (n * h)‖]

private lemma filonDiscrVelL2_sub_exactVelocityL2_sq_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (ε : ℝ) (g : ℝ → ℝ) (h : ℝ≥0) (n : ℕ)
    (hqS : ∀ m : ℕ, filonOscSinQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1 = 0)
    (hqC : ∀ m : ℕ, filonOscCosQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1 = 0) :
    (detVelocityForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 ≤
      ‖filonDiscrVelL2 hW 1 ε 0 0 g h 1 n - exactVelocityL2 hW 1 ε 0 0 g (n * h)‖ ^ 2 := by
  have hqS' : (fun m : ℕ ↦ filonOscSinQuad g ((m : ℝ) * (h : ℝ))
      (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1) = fun _ ↦ 0 := funext hqS
  have hqC' : (fun m : ℕ ↦ filonOscCosQuad g ((m : ℝ) * (h : ℝ))
      (((m + 1 : ℕ) : ℝ) * (h : ℝ)) 1 1) = fun _ ↦ 0 := funext hqC
  have hvel_eq : filonDiscrVelL2 hW 1 ε 0 0 g h 1 n =
      (fullyDiscrStateL2 hW 1 ε 0 0 h (fun _ ↦ 0) (fun _ ↦ 0) n).2 := by
    rw [filonDiscrVelL2_def, filonDiscrStateL2_def, hqS', hqC']
  have hunroll := fullyDiscrStateL2_eq_unrolled hW one_ne_zero ε 0 0 h (fun _ ↦ 0) (fun _ ↦ 0) n
  let stepLp : Lp ℝ 2 (timeMeasure (n * h)) :=
    ∑ m ∈ Finset.range n,
      indicatorConstLp 2 (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
        measurableSet_Ioc (measure_ne_top _ _) (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * 1))
  have hdecomp : filonDiscrVelL2 hW 1 ε 0 0 g h 1 n - exactVelocityL2 hW 1 ε 0 0 g (n * h) =
      lpConstOfPreBrownian hW (-detVelocityForce 1 g ((n * h : ℝ≥0) : ℝ)) +
        hW.wienerIntegralL2 (n * h) (ε • stepLp - ε • cosKernelL2 1 (n * h)) := by
    rw [hvel_eq, hunroll, exactVelocityL2_def, detVelocity_def, stochVelocityL2_def]
    simp only [mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    rw [add_sub_add_comm, lpConstOfPreBrownian_zero_sub,
      wienerStepL2_sum_eq_wienerIntegralL2 hW h n
        (fun m ↦ Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * 1)),
      ← map_smul, ← map_smul, ← map_sub]
  rw [hdecomp, norm_lpConst_add_wienerIntegralL2_sq, neg_sq]
  linarith [sq_nonneg ‖ε • stepLp - ε • cosKernelL2 1 (n * h)‖]

private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])

private lemma one_sub_cos_one_pos : 0 < 1 - Real.cos 1 := by
  have hsin := sin_one_pos
  have hcos : Real.cos 1 ≤ 1 := Real.cos_le_one 1
  have hsq := Real.sin_sq_add_cos_sq 1
  nlinarith

private lemma integral_sin_one_sub_mul_sin_sq {n : ℕ} (hn : 1 ≤ n) :
    (1 - Real.cos 1) / 2 <
      ∫ s in (0 : ℝ)..1, Real.sin (1 - s) * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2 := by
  set α : ℝ := 4 * Real.pi * (n : ℝ)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_gt : 1 < α := by dsimp only [α]; nlinarith [Real.pi_gt_three]
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα_gt.ne'
  have hα_add : α + 1 ≠ 0 := by linarith
  have hα_sq : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hcos_α : Real.cos α = 1 := by
    rw [show α = ((4 * n : ℕ) : ℝ) * Real.pi by dsimp only [α]; push_cast; ring,
      Real.cos_nat_mul_pi, show 4 * n = 2 * (2 * n) by omega, pow_mul]
    norm_num
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (1 - x) +
        Real.cos (1 + (α - 1) * x) / (4 * (α - 1)) -
        Real.cos (1 - (α + 1) * x) / (4 * (α + 1)))
        (Real.sin (1 - s) * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (α - 1) * x) (α - 1) s := by
      simpa using ((hasDerivAt_id s).const_mul (α - 1)).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - (α + 1) * x) (-(α + 1)) s := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id s).const_mul (α + 1)).neg.const_add (1 : ℝ)
    have hcomb : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos (1 - x) +
        Real.cos (1 + (α - 1) * x) / (4 * (α - 1)) -
        Real.cos (1 - (α + 1) * x) / (4 * (α + 1)))
        ((1 / 2 : ℝ) * (-Real.sin (1 - s) * -1) +
          (-Real.sin (1 + (α - 1) * s) * (α - 1)) / (4 * (α - 1)) -
          (-Real.sin (1 - (α + 1) * s) * -(α + 1)) / (4 * (α + 1))) s :=
      ((h1.cos.const_mul (1 / 2 : ℝ)).add (h2.cos.div_const (4 * (α - 1)))).sub
        (h3.cos.div_const (4 * (α + 1)))
    refine hcomb.congr_deriv ?_
    set β : ℝ := 2 * Real.pi * (n : ℝ) * s
    have ha1 : 1 + (α - 1) * s = (1 - s) + 2 * β := by dsimp only [α, β]; ring
    have ha2 : 1 - (α + 1) * s = (1 - s) - 2 * β := by dsimp only [α, β]; ring
    have hs1 : Real.sin ((1 - s) + 2 * β) =
        Real.sin (1 - s) * Real.cos (2 * β) + Real.cos (1 - s) * Real.sin (2 * β) :=
      Real.sin_add _ _
    have hs2 : Real.sin ((1 - s) - 2 * β) =
        Real.sin (1 - s) * Real.cos (2 * β) - Real.cos (1 - s) * Real.sin (2 * β) :=
      Real.sin_sub _ _
    rw [ha1, ha2, hs1, hs2, Real.cos_two_mul']
    field_simp [hα_sub, hα_add]
    linear_combination -4 * Real.sin (1 - s) * Real.cos_sq_add_sin_sq β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have ha1 : 1 + (α - 1) * (1 : ℝ) = α := by ring
  have ha2 : 1 - (α + 1) * (1 : ℝ) = -α := by ring
  have hval :
      ((1 / 2 : ℝ) * Real.cos (1 - 1) +
          Real.cos (1 + (α - 1) * 1) / (4 * (α - 1)) -
          Real.cos (1 - (α + 1) * 1) / (4 * (α + 1))) -
        ((1 / 2 : ℝ) * Real.cos (1 - 0) +
          Real.cos (1 + (α - 1) * 0) / (4 * (α - 1)) -
          Real.cos (1 - (α + 1) * 0) / (4 * (α + 1))) =
      (1 - Real.cos 1) / 2 + (1 - Real.cos 1) / (2 * (α ^ 2 - 1)) := by
    rw [sub_self, Real.cos_zero, ha1, ha2, Real.cos_neg, hcos_α]
    simp only [sub_zero, mul_zero, add_zero]
    field_simp [hα_sub, hα_add, hα_sq]
    ring
  rw [hval]
  have hrem : 0 < (1 - Real.cos 1) / (2 * (α ^ 2 - 1)) :=
    div_pos one_sub_cos_one_pos (by nlinarith)
  linarith

private lemma integral_cos_one_sub_mul_sin_sq {n : ℕ} (hn : 1 ≤ n) :
    Real.sin 1 / 2 <
      ∫ s in (0 : ℝ)..1, Real.cos (1 - s) * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2 := by
  set α : ℝ := 4 * Real.pi * (n : ℝ)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_gt : 1 < α := by dsimp only [α]; nlinarith [Real.pi_gt_three]
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα_gt.ne'
  have hα_add : α + 1 ≠ 0 := by linarith
  have hα_sq : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hsin_α : Real.sin α = 0 := by
    rw [show α = ((4 * n : ℕ) : ℝ) * Real.pi by dsimp only [α]; push_cast; ring,
      Real.sin_nat_mul_pi]
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (1 - x) -
        Real.sin (1 + (α - 1) * x) / (4 * (α - 1)) +
        Real.sin (1 - (α + 1) * x) / (4 * (α + 1)))
        (Real.cos (1 - s) * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id s).neg.const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + (α - 1) * x) (α - 1) s := by
      simpa using ((hasDerivAt_id s).const_mul (α - 1)).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - (α + 1) * x) (-(α + 1)) s := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id s).const_mul (α + 1)).neg.const_add (1 : ℝ)
    have hcomb : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (1 - x) -
        Real.sin (1 + (α - 1) * x) / (4 * (α - 1)) +
        Real.sin (1 - (α + 1) * x) / (4 * (α + 1)))
        (-(1 / 2 : ℝ) * (Real.cos (1 - s) * -1) -
          (Real.cos (1 + (α - 1) * s) * (α - 1)) / (4 * (α - 1)) +
          (Real.cos (1 - (α + 1) * s) * -(α + 1)) / (4 * (α + 1))) s :=
      ((h1.sin.const_mul (-(1 / 2 : ℝ))).sub (h2.sin.div_const (4 * (α - 1)))).add
        (h3.sin.div_const (4 * (α + 1)))
    refine hcomb.congr_deriv ?_
    set β : ℝ := 2 * Real.pi * (n : ℝ) * s
    have ha1 : 1 + (α - 1) * s = (1 - s) + 2 * β := by dsimp only [α, β]; ring
    have ha2 : 1 - (α + 1) * s = (1 - s) - 2 * β := by dsimp only [α, β]; ring
    have hc1 : Real.cos ((1 - s) + 2 * β) =
        Real.cos (1 - s) * Real.cos (2 * β) - Real.sin (1 - s) * Real.sin (2 * β) :=
      Real.cos_add _ _
    have hc2 : Real.cos ((1 - s) - 2 * β) =
        Real.cos (1 - s) * Real.cos (2 * β) + Real.sin (1 - s) * Real.sin (2 * β) :=
      Real.cos_sub _ _
    rw [ha1, ha2, hc1, hc2, Real.cos_two_mul']
    field_simp [hα_sub, hα_add]
    linear_combination -4 * Real.cos (1 - s) * Real.cos_sq_add_sin_sq β
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have ha1 : 1 + (α - 1) * (1 : ℝ) = α := by ring
  have ha2 : 1 - (α + 1) * (1 : ℝ) = -α := by ring
  have hval :
      (-(1 / 2 : ℝ) * Real.sin (1 - 1) -
          Real.sin (1 + (α - 1) * 1) / (4 * (α - 1)) +
          Real.sin (1 - (α + 1) * 1) / (4 * (α + 1))) -
        (-(1 / 2 : ℝ) * Real.sin (1 - 0) -
          Real.sin (1 + (α - 1) * 0) / (4 * (α - 1)) +
          Real.sin (1 - (α + 1) * 0) / (4 * (α + 1))) =
      Real.sin 1 / 2 + Real.sin 1 / (2 * (α ^ 2 - 1)) := by
    rw [sub_self, Real.sin_zero, ha1, ha2, Real.sin_neg, hsin_α]
    simp only [sub_zero, mul_zero, add_zero]
    field_simp [hα_sub, hα_add, hα_sq]
    ring
  rw [hval]
  have hrem : 0 < Real.sin 1 / (2 * (α ^ 2 - 1)) :=
    div_pos sin_one_pos (by nlinarith)
  linarith

private lemma oscSpike_quad_approx (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) (a b : ℝ) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ x ∈ Set.Icc a b,
      |(fun s : ℝ ↦ δ * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2) x -
        (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ := by
  refine ⟨0, 0, 0, fun x _ ↦ ?_⟩
  have hsub : δ * Real.sin (2 * Real.pi * (n : ℝ) * x) ^ 2 - (0 + 0 * x + 0 * x ^ 2) =
      δ * Real.sin (2 * Real.pi * (n : ℝ) * x) ^ 2 := by ring
  have h0 : 0 ≤ δ * Real.sin (2 * Real.pi * (n : ℝ) * x) ^ 2 :=
    mul_nonneg hδ (sq_nonneg _)
  have h1 : δ * Real.sin (2 * Real.pi * (n : ℝ) * x) ^ 2 ≤ δ := by
    nlinarith [Real.sin_sq_le_one (2 * Real.pi * (n : ℝ) * x)]
  dsimp only
  rw [hsub, abs_of_nonneg h0]
  exact h1

/-- **Counterexample to the literal printed Theorem 1 position bound (line 326)**:
on canonical infinite-dimensional Brownian motion (`stdWienerInfinitePi`) with $\omega = 1$,
$T = 1$, $c_0 = 1$, $\delta = 1$, $r = 1$, $X_0 = 0$, $V_0 = 0$, for every positive step-size
threshold $h_0 > 0$ and every pair of constants $C, D \in \mathbb{R}$, choosing $n \in \mathbb{N}$
sufficiently large with $h = \varepsilon = 1/n \le h_0$ and $g(s) = \sin^2(2\pi n s)$ yields
$|g(x) - 0| \le 1$ everywhere while $\mathbb{E}|X_n - X_{t_n}|^2 > C h^2 + D \omega^{-2} h^4$
because $\delta$ does not shrink as $O(h^2)$. -/
theorem printedTheorem1_posBound_counterexample {h₀ : ℝ} (hh₀ : 0 < h₀) (C D : ℝ) :
    ∃ (n : ℕ) (h : ℝ≥0) (ε : ℝ) (g : ℝ → ℝ),
      1 ≤ n ∧ (0 : ℝ≥0) < h ∧ (h : ℝ) ≤ h₀ ∧ 0 < ε ∧ (1 : ℝ) ≤ (h : ℝ) / ε ∧
      (n : ℝ) * (h : ℝ) ≤ 1 ∧ Continuous g ∧
      (∀ m < n, ∀ p < (1 : ℕ), ∃ c₀ c₁ c₂ : ℝ,
        ∀ x ∈ Set.Icc
          (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (1 : ℝ))) (2 * p))
          (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (1 : ℝ))) (2 * p) +
            2 * ((h : ℝ) / (2 * (1 : ℝ)))),
          |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ 1) ∧
      C * (h : ℝ) ^ 2 + D * (1 : ℝ)⁻¹ ^ 2 * (h : ℝ) ^ 4 <
        ‖filonDiscrPosL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g h 1 n -
          exactPositionL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g (n * h)‖ ^ 2 := by
  set c_pos : ℝ := ((1 - Real.cos 1) / 2) ^ 2
  have hc_pos : 0 < c_pos := sq_pos_of_pos (half_pos one_sub_cos_one_pos)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max ((|C| + |D|) / c_pos) (1 / h₀))
  set n : ℕ := n₀ + 1
  have hn_ge : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn_ge)
  have hn_ne : n ≠ 0 := by omega
  let h : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
  have hh_coe : (h : ℝ) = 1 / (n : ℝ) := rfl
  let ε : ℝ := 1 / (n : ℝ)
  let g : ℝ → ℝ := fun s ↦ 1 * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2
  refine ⟨n, h, ε, g, hn_ge, ?_, ?_, ?_, ?_, ?_, by dsimp only [g]; fun_prop, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < 1 / (n : ℝ) by positivity)
  · rw [hh_coe, div_le_iff₀ hn_pos]
    have h1 : 1 / h₀ < (n : ℝ) :=
      (le_max_right _ _).trans_lt (hn₀.trans (by dsimp only [n]; push_cast; linarith))
    have h2 : 1 < h₀ * (n : ℝ) := by
      have := (div_lt_iff₀ hh₀).mp h1
      linarith
    linarith
  · dsimp only [ε]; positivity
  · rw [hh_coe]; dsimp only [ε]; rw [div_self (by positivity)]
  · rw [hh_coe, mul_one_div_cancel hn_pos.ne']
  · intro m _ p _
    exact oscSpike_quad_approx 1 zero_le_one n _ _
  · have hnh : ((n * h : ℝ≥0) : ℝ) = 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_natCast, hh_coe]
      exact mul_one_div_cancel hn_pos.ne'
    have hdet_gt : (1 - Real.cos 1) / 2 < detPositionForce 1 g ((n * h : ℝ≥0) : ℝ) := by
      rw [hnh, detPositionForce_def, inv_one, one_mul]
      simpa only [g, one_mul, mul_one] using integral_sin_one_sub_mul_sin_sq hn_ge
    have hdet_sq : c_pos < (detPositionForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 := by
      have hnonneg : 0 ≤ (1 - Real.cos 1) / 2 := (half_pos one_sub_cos_one_pos).le
      dsimp only [c_pos]
      nlinarith
    have hnorm_ge :
        (detPositionForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 ≤
          ‖filonDiscrPosL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g h 1 n -
            exactPositionL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g (n * h)‖ ^ 2 := by
      refine filonDiscrPosL2_sub_exactPositionL2_sq_ge isPreBrownianReal_gluedWienerProcess
        ε g h n (fun m ↦ ?_) (fun m ↦ ?_)
      · simpa only [hh_coe] using filonOscSinQuad_oscSpike_eq_zero 1 hn_ne m
      · simpa only [hh_coe] using filonOscCosQuad_oscSpike_eq_zero 1 hn_ne m
    have hh_le_one : (h : ℝ) ≤ 1 := by
      rw [hh_coe]; exact div_le_self zero_le_one (by exact_mod_cast hn_ge)
    have hh2_le_one : (h : ℝ) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (h : ℝ) := h.coe_nonneg
      nlinarith
    have hh4_le : (h : ℝ) ^ 4 ≤ (h : ℝ) ^ 2 := by
      have hsq : (h : ℝ) ^ 4 = (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := by ring
      rw [hsq]
      exact mul_le_of_le_one_right (sq_nonneg _) hh2_le_one
    have hcd_le : C * (h : ℝ) ^ 2 + D * (1 : ℝ)⁻¹ ^ 2 * (h : ℝ) ^ 4 ≤
        (|C| + |D|) * (h : ℝ) ^ 2 := by
      have h1 : C * (h : ℝ) ^ 2 ≤ |C| * (h : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
      have h2 : D * (1 : ℝ)⁻¹ ^ 2 * (h : ℝ) ^ 4 ≤ |D| * (h : ℝ) ^ 2 := by
        simp only [inv_one, one_pow, mul_one]
        calc D * (h : ℝ) ^ 4
            ≤ |D| * (h : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg h.coe_nonneg 4)
          _ ≤ |D| * (h : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hh4_le (abs_nonneg D)
      linarith
    have hh2_le : (h : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [hh_coe]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      rw [one_div_pow, one_div, one_div, inv_le_inv₀ (sq_pos_of_pos hn_pos) hn_pos]
      nlinarith
    have hbound_lt : (|C| + |D|) * (h : ℝ) ^ 2 < c_pos := by
      have hn_gt : (|C| + |D|) / c_pos < (n : ℝ) := by
        have hlt : (n₀ : ℝ) < (n : ℝ) := by dsimp only [n]; push_cast; linarith
        exact (le_max_left _ _).trans_lt (hn₀.trans hlt)
      have hmul : |C| + |D| < c_pos * (n : ℝ) := by
        linarith [(div_lt_iff₀ hc_pos).mp hn_gt]
      have hdiv : (|C| + |D|) * (1 / (n : ℝ)) < c_pos := by
        rw [← div_eq_mul_one_div, div_lt_iff₀ hn_pos]
        linarith
      have hle : (|C| + |D|) * (h : ℝ) ^ 2 ≤ (|C| + |D|) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hh2_le (by positivity)
      linarith
    linarith

/-- **Counterexample to the literal printed Theorem 1 velocity bound (line 331)**:
on canonical infinite-dimensional Brownian motion (`stdWienerInfinitePi`) with $\omega = 1$,
$T = 1$, $c_0 = 1$, $r = 1$, $X_0 = 0$, $V_0 = 0$, for every positive step-size threshold
$h_0 > 0$ and every constant $C \in \mathbb{R}$, choosing $\delta > 0$ large enough that
$\delta^2 (\sin 1 / 2)^2 \ge C + 1$ and then $n \in \mathbb{N}$ large enough that
$h = \varepsilon = 1/n \le h_0$ and $\delta^2 h^2 \le 1$ with
$g(s) = \delta \sin^2(2\pi n s)$ yields $|g(x) - 0| \le \delta$ everywhere while
$\mathbb{E}|V_n - V_{t_n}|^2 > (C + \delta^2 h^2) T^2$. -/
theorem printedTheorem1_velBound_counterexample {h₀ : ℝ} (hh₀ : 0 < h₀) (C : ℝ) :
    ∃ (δ : ℝ) (n : ℕ) (h : ℝ≥0) (ε : ℝ) (g : ℝ → ℝ),
      0 < δ ∧ 1 ≤ n ∧ (0 : ℝ≥0) < h ∧ (h : ℝ) ≤ h₀ ∧ 0 < ε ∧ (1 : ℝ) ≤ (h : ℝ) / ε ∧
      (n : ℝ) * (h : ℝ) ≤ 1 ∧ Continuous g ∧
      (∀ m < n, ∀ p < (1 : ℕ), ∃ c₀ c₁ c₂ : ℝ,
        ∀ x ∈ Set.Icc
          (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (1 : ℝ))) (2 * p))
          (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (1 : ℝ))) (2 * p) +
            2 * ((h : ℝ) / (2 * (1 : ℝ)))),
          |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δ) ∧
      (C + δ ^ 2 * (h : ℝ) ^ 2) * (1 : ℝ) ^ 2 <
        ‖filonDiscrVelL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g h 1 n -
          exactVelocityL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g (n * h)‖ ^ 2 := by
  set c_vel : ℝ := (Real.sin 1 / 2) ^ 2
  have hc_vel : 0 < c_vel := sq_pos_of_pos (half_pos sin_one_pos)
  set δ : ℝ := max 1 ((max C 0 + 1) / c_vel)
  have hδ_ge_one : 1 ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one hδ_ge_one
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max δ (1 / h₀))
  set n : ℕ := n₀ + 1
  have hn_ge : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn_ge)
  have hn_ne : n ≠ 0 := by omega
  let h : ℝ≥0 := ⟨1 / (n : ℝ), by positivity⟩
  have hh_coe : (h : ℝ) = 1 / (n : ℝ) := rfl
  let ε : ℝ := 1 / (n : ℝ)
  let g : ℝ → ℝ := fun s ↦ δ * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2
  refine ⟨δ, n, h, ε, g, hδ_pos, hn_ge, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [g]; fun_prop, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < 1 / (n : ℝ) by positivity)
  · rw [hh_coe, div_le_iff₀ hn_pos]
    have h1 : 1 / h₀ < (n : ℝ) :=
      (le_max_right _ _).trans_lt (hn₀.trans (by dsimp only [n]; push_cast; linarith))
    have h2 : 1 < h₀ * (n : ℝ) := by
      have := (div_lt_iff₀ hh₀).mp h1
      linarith
    linarith
  · dsimp only [ε]; positivity
  · rw [hh_coe]; dsimp only [ε]; rw [div_self (by positivity)]
  · rw [hh_coe, mul_one_div_cancel hn_pos.ne']
  · intro m _ p _
    exact oscSpike_quad_approx δ hδ_pos.le n _ _
  · have hnh : ((n * h : ℝ≥0) : ℝ) = 1 := by
      simp only [NNReal.coe_mul, NNReal.coe_natCast, hh_coe]
      exact mul_one_div_cancel hn_pos.ne'
    have hdet_gt : δ * (Real.sin 1 / 2) < detVelocityForce 1 g ((n * h : ℝ≥0) : ℝ) := by
      rw [hnh, detVelocityForce_def]
      have hpull :
          ∫ s in (0 : ℝ)..1, Real.cos ((1 - s) * 1) * g s =
            δ * ∫ s in (0 : ℝ)..1, Real.cos (1 - s) * Real.sin (2 * Real.pi * (n : ℝ) * s) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [g]
        rw [mul_one]
        ring
      rw [hpull]
      exact mul_lt_mul_of_pos_left (integral_cos_one_sub_mul_sin_sq hn_ge) hδ_pos
    have hdet_sq : δ ^ 2 * c_vel < (detVelocityForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 := by
      have hnonneg : 0 ≤ δ * (Real.sin 1 / 2) := mul_nonneg hδ_pos.le (half_pos sin_one_pos).le
      have hsq : (δ * (Real.sin 1 / 2)) ^ 2 = δ ^ 2 * c_vel := by dsimp only [c_vel]; ring
      rw [← hsq]
      nlinarith
    have hnorm_ge :
        (detVelocityForce 1 g ((n * h : ℝ≥0) : ℝ)) ^ 2 ≤
          ‖filonDiscrVelL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g h 1 n -
            exactVelocityL2 isPreBrownianReal_gluedWienerProcess 1 ε 0 0 g (n * h)‖ ^ 2 := by
      refine filonDiscrVelL2_sub_exactVelocityL2_sq_ge isPreBrownianReal_gluedWienerProcess
        ε g h n (fun m ↦ ?_) (fun m ↦ ?_)
      · simpa only [hh_coe] using filonOscSinQuad_oscSpike_eq_zero δ hn_ne m
      · simpa only [hh_coe] using filonOscCosQuad_oscSpike_eq_zero δ hn_ne m
    have hδh_le : δ ^ 2 * (h : ℝ) ^ 2 ≤ 1 := by
      have hn_gt : δ < (n : ℝ) := by
        have hlt : (n₀ : ℝ) < (n : ℝ) := by dsimp only [n]; push_cast; linarith
        exact (le_max_left _ _).trans_lt (hn₀.trans hlt)
      have hsq_le : δ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hh_coe, one_div, inv_pow, ← div_eq_mul_inv]
      exact (div_le_one (sq_pos_of_pos hn_pos)).mpr hsq_le
    have hδ_sq_ge : C + 1 ≤ δ ^ 2 * c_vel := by
      have h1 : (max C 0 + 1) / c_vel ≤ δ := le_max_right _ _
      have h2 : max C 0 + 1 ≤ δ * c_vel := (div_le_iff₀ hc_vel).mp h1
      have h3 : δ ≤ δ ^ 2 := by nlinarith
      have h4 : δ * c_vel ≤ δ ^ 2 * c_vel := mul_le_mul_of_nonneg_right h3 hc_vel.le
      linarith [le_max_left C 0]
    have hlhs_le : (C + δ ^ 2 * (h : ℝ) ^ 2) * (1 : ℝ) ^ 2 ≤ C + 1 := by
      simp only [one_pow, mul_one]
      linarith
    linarith

end

end Papers.arxiv_2101_03372
