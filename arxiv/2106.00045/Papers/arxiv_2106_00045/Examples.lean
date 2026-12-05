module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Illustrative Fractional Boundary Value Examples

Formalizes Section 4 of Faouzi Haddouchi, *Existence results for a generalized fractional boundary
value problem in $b$-metric space* (`arXiv:2106.00045v1`), applying the abstract existence and
uniqueness theorems from Section 3 (`thmm2` and `thmm1`) to the two concrete fractional boundary
value problems whose problem data are defined in `Papers.arxiv_2106_00045.Defs`:

- **Example 4.1 (`\eqref{eq4.1}`)**: for $\alpha = 5 / 2$, $\varphi_1(t) = \sin(\pi t / 4)$,
  $\beta = 2$, $\eta = 1 / 2$, $\psi = \mathrm{id}$, $\theta(t) = \frac{1 + t^2}{6 + 4 t^2}$, and
  $\tau(x, y) = x y$, uses the linear nonnegative source $f_1(t, u) = c u$ (with the paper's
  closed-form constant
  $c = \frac{1}{16\sqrt{2}} \frac{\mu \Gamma(\alpha)}{\varphi_1'(1) [\Phi_1(1)]^{\alpha - 1}}$),
  proves existence of a nonnegative solution via `Papers.arxiv_2106_00045.thmm2`, and proves that
  $u \equiv 0$ is the unique solution on $[0, 1]$ via `Papers.arxiv_2106_00045.thmm1`.
- **Example 4.2 (`\eqref{eq4.2}`)**: for $\alpha = 5 / 2$, $\varphi_2(t) = \frac{1}{2}\sqrt{1 + t}$,
  $\beta = 4$, $\eta = 1 / 3$, and the nonlinear source
  $f_2(t, u) = \frac{1}{10}\tan\bigl(\frac{\pi}{3} t\bigr)\cos^2 u -
  \frac{1}{3} e^{t / 2} \frac{|u|}{1 + |u|}$, verifies hypotheses `(H1)`–`(H2)` with
  $g(t) = \frac{1}{5}\tan\bigl(\frac{\pi}{3} t\bigr) + \frac{1}{3} e^{t / 2}$ and `\eqref{eq3.2}`,
  and proves existence and uniqueness of a solution via `Papers.arxiv_2106_00045.thmm1`.

## Main declarations

- `Papers.arxiv_2106_00045.ex4_1_threshold`, `Papers.arxiv_2106_00045.ex4_1_exists`,
  `Papers.arxiv_2106_00045.ex4_1_unique_zero`.
- `Papers.arxiv_2106_00045.ex4_2_threshold`, `Papers.arxiv_2106_00045.ex4_2_unique`.

## Source correspondence

- `main.tex`, Section 4 (`arXiv:2106.00045v1`):
  - `\eqref{eq4.1}`: `Papers.arxiv_2106_00045.ex4_1_threshold`,
    `Papers.arxiv_2106_00045.ex4_1_exists`, `Papers.arxiv_2106_00045.ex4_1_unique_zero`.
  - `\eqref{eq4.2}`: `Papers.arxiv_2106_00045.ex4_2_threshold`,
    `Papers.arxiv_2106_00045.ex4_2_unique`.

## Formalization notes

- Example 4.1 (`\eqref{eq4.1}`) states a `"positive solution"` as an application of Theorem 3.2
  (``) with $f_1(t, u) = c u$. Because $f_1(t, 0) = 0$ and the contraction constant
  $c$ lies strictly below the Banach contraction threshold of Theorem 3.1 (``),
  `Papers.arxiv_2106_00045.ex4_1_exists` establishes existence of a nonnegative solution
  $u \ge 0$, and `Papers.arxiv_2106_00045.ex4_1_unique_zero` shows that every solution
  of `\eqref{eq4.1}` vanishes identically on $[0, 1]$.
-/

public section

namespace Papers.arxiv_2106_00045

open Filter MeasureTheory PaperLib.MeasureTheory Real Set
open scoped ContDiff Interval Topology

section Examples

private lemma sqrt_two_bounds : (1.414 : ℝ) < √2 ∧ √2 < 1.415 :=
  ⟨(lt_sqrt (by norm_num)).mpr (by norm_num), (sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_three_bounds : (1.732 : ℝ) < √3 ∧ √3 < 1.733 :=
  ⟨(lt_sqrt (by norm_num)).mpr (by norm_num), (sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hpos, rpow_one, sqrt_eq_rpow]

private lemma sin_pi_div_eight_bounds : (0.382 : ℝ) < sin (π / 8) ∧ sin (π / 8) < 0.383 := by
  have hcos : cos (π / 4) = 1 - 2 * sin (π / 8) ^ 2 := by
    have h := cos_two_mul (π / 8)
    rw [show 2 * (π / 8) = π / 4 by ring, cos_sq'] at h
    linarith
  have hs_pos : 0 < sin (π / 8) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hc4 : cos (π / 4) = √2 / 2 := cos_pi_div_four
  have hsq : sin (π / 8) ^ 2 = (2 - √2) / 4 := by linarith
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  constructor
  · have h1 : (0.382 : ℝ) ^ 2 < sin (π / 8) ^ 2 := by rw [hsq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le h1
  · have h1 : sin (π / 8) ^ 2 < (0.383 : ℝ) ^ 2 := by rw [hsq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1

/-! ### 1. First Illustrative Problem ($\alpha = 5 / 2$, $\varphi_1(t) = \sin(\pi t / 4)$) -/

private lemma deriv_ex1Scale (t : ℝ) : deriv ex1Scale t = (π / 4) * cos (π * t / 4) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ π * x / 4) (π / 4) t := by
    have hlin := ((hasDerivAt_id t).const_mul π).div_const 4
    exact hlin.congr_deriv (by ring)
  have h2 : HasDerivAt (sin ∘ fun x : ℝ ↦ π * x / 4) (cos (π * t / 4) * (π / 4)) t :=
    (hasDerivAt_sin (π * t / 4)).comp t h1
  have h2' : HasDerivAt ex1Scale (cos (π * t / 4) * (π / 4)) t :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ex1Scale_def x)
  exact h2'.deriv.trans (by ring)

private lemma isPsiScale_ex1Scale : IsPsiScale ex1Scale 0 1 := by
  refine IsPsiScale.of_hasDerivAt zero_lt_one ?_ ?_ ?_
  · intro t _
    have hdiff : DifferentiableAt ℝ (sin ∘ fun x : ℝ ↦ π * x / 4) t :=
      (differentiableAt_sin).comp t ((differentiableAt_id.const_mul π).div_const 4)
    exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ex1Scale_def x)
  · refine ContinuousOn.congr ?_ fun t _ ↦ deriv_ex1Scale t
    exact continuousOn_const.mul
      (continuous_cos.comp ((continuous_const.mul continuous_id).div_const 4)).continuousOn
  · intro t ht
    rw [deriv_ex1Scale]
    have hlt : π * t / 4 < π / 2 := by nlinarith [ht.2, pi_pos]
    have hgt : -(π / 2) < π * t / 4 := by nlinarith [ht.1, pi_pos]
    exact mul_pos (by positivity) (cos_pos_of_mem_Ioo ⟨hgt, hlt⟩)

private lemma contDiffOn_ex1Scale :
    ContDiffOn ℝ (Nat.floor (5 / 2 : ℝ) + 1) ex1Scale (Icc 0 1) := by
  have hcd : ContDiff ℝ (Nat.floor (5 / 2 : ℝ) + 1) (fun x : ℝ ↦ sin (π * x / 4)) :=
    contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 4)
  exact hcd.contDiffOn.congr fun x _ ↦ ex1Scale_def x

private lemma range_ex1Scale : ∀ x ∈ Icc (0 : ℝ) 1, ex1Scale x ∈ Icc (0 : ℝ) 1 := by
  intro x hx
  rw [ex1Scale_def]
  have h0 : 0 ≤ π * x / 4 := mul_nonneg (mul_nonneg pi_pos.le hx.1) (by norm_num)
  have hπ : π * x / 4 ≤ π := by nlinarith [hx.2, pi_pos]
  exact ⟨sin_nonneg_of_nonneg_of_le_pi h0 hπ, sin_le_one _⟩

/-- Boundary parameter threshold verification for `ex1Scale` at $\alpha = 5 / 2$, $\beta = 2$, and
$\eta = 1 / 2$: $2 < (3 / 2)\varphi_1'(1) \frac{[\Phi_1(1)]^{1 / 2}}{[\Phi_1(1 / 2)]^{3 / 2}}$
and $0 < \mu(\varphi_1, 5 / 2, 2, 1 / 2)$. -/
theorem ex4_1_threshold :
    (2 : ℝ) < (5 / 2 - 1 : ℝ) * deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 2 : ℝ) /
      (phiShift ex1Scale (1 / 2)) ^ (5 / 2 - 1 : ℝ) ∧
      0 < muConst ex1Scale (5 / 2) 2 (1 / 2) := by
  have hd1 : deriv ex1Scale 1 = (π / 4) * cos (π / 4) := by
    rw [deriv_ex1Scale, mul_one]
  have hΦ1 : phiShift ex1Scale 1 = sin (π / 4) := by
    simp [phiShift_def, ex1Scale_def]
  have hΦη : phiShift ex1Scale (1 / 2) = sin (π / 8) := by
    rw [phiShift_def, ex1Scale_def, ex1Scale_def, mul_zero, zero_div, sin_zero, sub_zero,
      show π * (1 / 2 : ℝ) / 4 = π / 8 by ring]
  rw [muConst_def, hd1, hΦ1, hΦη]
  obtain ⟨hs2_lo, _⟩ := sqrt_two_bounds
  obtain ⟨_, hs8_hi⟩ := sin_pi_div_eight_bounds
  have hpi_lo : (3.1415 : ℝ) < π := pi_gt_d4
  have hΦ1_eq : sin (π / 4) = √2 / 2 := sin_pi_div_four
  have hd1_eq : (π / 4) * cos (π / 4) = π / 4 * (√2 / 2) := by rw [cos_pi_div_four]
  have hΦη_pos : 0 < sin (π / 8) := by positivity
  have hΦ1_pow : sin (π / 4) ^ (5 / 2 - 2 : ℝ) = √(sin (π / 4)) := by
    rw [show (5 / 2 - 2 : ℝ) = 1 / 2 by norm_num, sqrt_eq_rpow]
  have hΦη_pow : sin (π / 8) ^ (5 / 2 - 1 : ℝ) = sin (π / 8) * √(sin (π / 8)) := by
    rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num]
    exact rpow_three_halves hΦη_pos.le
  have hΦ1_lo : (0.707 : ℝ) < sin (π / 4) := by rw [hΦ1_eq]; linarith
  have hsqrt_Φ1_lo : (0.84 : ℝ) < √(sin (π / 4)) := by
    rw [lt_sqrt (by norm_num)]
    linarith [show (0.84 : ℝ) ^ 2 < 0.707 by norm_num]
  have hd1_lo : (0.555 : ℝ) < (π / 4) * cos (π / 4) := by
    rw [hd1_eq]
    have h1 : (3.1415 : ℝ) / 4 * (1.414 / 2) < π / 4 * (√2 / 2) :=
      mul_lt_mul'' (div_lt_div_of_pos_right hpi_lo (by norm_num))
        (div_lt_div_of_pos_right hs2_lo (by norm_num)) (by norm_num) (by norm_num)
    linarith
  have hnum_lo : (0.699 : ℝ) <
      (5 / 2 - 1 : ℝ) * ((π / 4) * cos (π / 4)) * sin (π / 4) ^ (5 / 2 - 2 : ℝ) := by
    rw [hΦ1_pow, show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num]
    have h1 : (3 / 2 : ℝ) * 0.555 * 0.84 < (3 / 2) * ((π / 4) * cos (π / 4)) * √(sin (π / 4)) :=
      mul_lt_mul'' (by linarith) hsqrt_Φ1_lo (by norm_num) (by norm_num)
    linarith
  have hsqrt_Φη_hi : √(sin (π / 8)) < 0.619 := by
    rw [sqrt_lt' (by norm_num)]
    linarith [show (0.383 : ℝ) < 0.619 ^ 2 by norm_num]
  have hΦη_pow_hi : sin (π / 8) ^ (5 / 2 - 1 : ℝ) < 0.238 := by
    rw [hΦη_pow]
    have h1 : sin (π / 8) * √(sin (π / 8)) < 0.383 * 0.619 :=
      mul_lt_mul'' hs8_hi hsqrt_Φη_hi hΦη_pos.le (sqrt_nonneg _)
    linarith
  have hsub_pos :
      0 < (5 / 2 - 1 : ℝ) * ((π / 4) * cos (π / 4)) * sin (π / 4) ^ (5 / 2 - 2 : ℝ) -
        2 * sin (π / 8) ^ (5 / 2 - 1 : ℝ) := by linarith
  refine ⟨?_, hsub_pos⟩
  rw [lt_div_iff₀ (rpow_pos_of_pos hΦη_pos _)]
  linarith

/-- Existence of a nonnegative solution $u \in C([0, 1], [0, \infty))$ for the fractional
boundary value problem with $\varphi_1(t) = \sin(\pi t / 4)$, $\alpha = 5 / 2$, $\beta = 2$,
$\eta = 1 / 2$, and nonlinearity `ex1Nonlinearity`, via `thmm2`. -/
theorem ex4_1_exists :
    ∃ u : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      IsBvpSolution ex1Scale (5 / 2) 2 (1 / 2)
        (fun t ↦ ex1Nonlinearity t (Function.extend Subtype.val u.1 (fun _ ↦ 0) t))
        (Function.extend Subtype.val u.1 (fun _ ↦ 0)) := by
  have hφ := isPsiScale_ex1Scale
  have hφcd := contDiffOn_ex1Scale
  have hφ_ran := range_ex1Scale
  have hη : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hβ_lt, hμ_pos⟩ := ex4_1_threshold
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΦ1_pos : 0 < phiShift ex1Scale 1 := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc h1_cc zero_lt_one)
  have hd1_pos : 0 < deriv ex1Scale 1 := hφ.deriv_pos 1 h1_cc
  have hΓ_pos : 0 < Gamma (5 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  let c : ℝ := (1 / (16 * √2)) *
    (muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
      (deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ)))
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ex1Nonlinearity p.1 p.2) (Icc 0 1 ×ˢ Ici 0) :=
    ((continuousOn_const (c := c)).mul continuousOn_snd).congr
      fun p _ ↦ ex1Nonlinearity_def p.1 p.2
  have hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ ex1Nonlinearity s y := fun s _ y hy ↦ by
    rw [ex1Nonlinearity_def]
    exact mul_nonneg hc_nn hy
  let θ : ℝ → ℝ := fun t ↦ (1 + t ^ 2) / (6 + 4 * t ^ 2)
  let τ : ℝ → ℝ → ℝ := fun x y ↦ x * y
  refine thmm2 hφ hφcd hφ_ran (by norm_num) (by norm_num) hη (by norm_num) hβ_lt
    hf_cont hf_nn BMetric.isGeraghtyPsi_id BMetric.isGeraghtyTheta_rat_two
    ?_ ?_ ?_ ?_ (τ := τ)
  · intro s u v
    let C0 : ℝ := (1 / (2 * √2)) *
      (muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
        (deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ)))
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
    have hdiff_eq : |ex1Nonlinearity s.1 (u.1 s) - ex1Nonlinearity s.1 (v.1 s)| =
        C0 * (|u.1 s - v.1 s| / 8) := by
      rw [ex1Nonlinearity_def, ex1Nonlinearity_def, ← mul_sub, abs_mul, abs_of_nonneg hc_nn]
      dsimp only [C0]
      ring
    have hduv_nn : 0 ≤ BMetric.continuousMapSqDist u.1 v.1 :=
      BMetric.isBMetric_two_continuousMapSqDist.nonneg u.1 v.1
    have hsq_le : |u.1 s - v.1 s| ≤ √(BMetric.continuousMapSqDist u.1 v.1) := by
      rw [← sqrt_sq (abs_nonneg _), sq_abs]
      exact sqrt_le_sqrt (BMetric.sq_sub_le_continuousMapSqDist u.1 v.1 s)
    have hθ_ge : (1 / 8 : ℝ) ≤ θ (BMetric.continuousMapSqDist u.1 v.1) := by
      have h16 : (1 / 6 : ℝ) ≤ θ (BMetric.continuousMapSqDist u.1 v.1) := by
        dsimp only [θ]
        rw [le_div_iff₀ (by positivity)]
        linarith [sq_nonneg (BMetric.continuousMapSqDist u.1 v.1)]
      linarith
    have hθ_le_sqrt : θ (BMetric.continuousMapSqDist u.1 v.1) ≤
        √(θ (BMetric.continuousMapSqDist u.1 v.1)) := by
      have hθ_nn : 0 ≤ θ (BMetric.continuousMapSqDist u.1 v.1) := by dsimp [θ]; positivity
      have hθ_le1 : θ (BMetric.continuousMapSqDist u.1 v.1) ≤ 1 :=
        (BMetric.isGeraghtyTheta_rat_two.lt_one one_le_two hduv_nn).le
      have hsq_le_self : θ (BMetric.continuousMapSqDist u.1 v.1) ^ 2 ≤
          θ (BMetric.continuousMapSqDist u.1 v.1) := by
        rw [sq]
        exact mul_le_of_le_one_right hθ_nn hθ_le1
      exact le_of_eq_of_le (sqrt_sq hθ_nn).symm (sqrt_le_sqrt hsq_le_self)
    have hchain : |u.1 s - v.1 s| / 8 ≤
        √(BMetric.continuousMapSqDist u.1 v.1 * θ (BMetric.continuousMapSqDist u.1 v.1)) := by
      calc
        |u.1 s - v.1 s| / 8
            ≤ √(BMetric.continuousMapSqDist u.1 v.1) * (1 / 8) := by linarith
        _ ≤ √(BMetric.continuousMapSqDist u.1 v.1) * θ (BMetric.continuousMapSqDist u.1 v.1) :=
          mul_le_mul_of_nonneg_left hθ_ge (sqrt_nonneg _)
        _ ≤ √(BMetric.continuousMapSqDist u.1 v.1) * √(θ (BMetric.continuousMapSqDist u.1 v.1)) :=
          mul_le_mul_of_nonneg_left hθ_le_sqrt (sqrt_nonneg _)
        _ = √(BMetric.continuousMapSqDist u.1 v.1 * θ (BMetric.continuousMapSqDist u.1 v.1)) :=
          (sqrt_mul hduv_nn _).symm
    rw [hdiff_eq]
    change C0 * (|u.1 s - v.1 s| / 8) ≤ C0 * √(BMetric.continuousMapSqDist u.1 v.1 *
      θ (BMetric.continuousMapSqDist u.1 v.1))
    exact mul_le_mul_of_nonneg_left hchain hC0_nn
  · refine ⟨⟨0, fun _ ↦ le_rfl⟩, fun t ↦ ?_⟩
    simp [τ]
  · intro u v _ t
    exact mul_nonneg
      ((bvpNonnegOperator hφ (by norm_num) hη (by norm_num) hβ_lt hf_cont hf_nn u).2 t)
      ((bvpNonnegOperator hφ (by norm_num) hη (by norm_num) hβ_lt hf_cont hf_nn v).2 t)
  · intro seq l _ _ n t
    exact mul_nonneg ((seq n).2 t) (l.2 t)

/-- Every classical solution of Example 4.1 (`\eqref{eq4.1}`) vanishes identically on $[0, 1]$:
the linear source $f_1(t, u) = c u$ satisfies `(H1)`–`(H2)` with constant Lipschitz envelope
$g(t) = c < \frac{\mu \Gamma(5 / 2)}{\sqrt{2} [\Phi_1(1)]^{3 / 2} \varphi_1'(1)}$, and
$u \equiv 0$ solves the problem, so `thmm1` forces $v(t) = 0$ for all $t \in [0, 1]$. -/
theorem ex4_1_unique_zero :
    ∀ v : ℝ → ℝ, IsBvpSolution ex1Scale (5 / 2) 2 (1 / 2)
      (fun t ↦ ex1Nonlinearity t (v t)) v →
      ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 := by
  have hφ := isPsiScale_ex1Scale
  have hφcd := contDiffOn_ex1Scale
  have hφ_ran := range_ex1Scale
  have hη : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hβ_lt, hμ_pos⟩ := ex4_1_threshold
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΦ1_pos : 0 < phiShift ex1Scale 1 := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc h1_cc zero_lt_one)
  have hd1_pos : 0 < deriv ex1Scale 1 := hφ.deriv_pos 1 h1_cc
  have hΓ_pos : 0 < Gamma (5 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  let c : ℝ := (1 / (16 * √2)) *
    (muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
      (deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ)))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ ex1Nonlinearity p.1 p.2) (Icc 0 1 ×ˢ univ) :=
    ((continuousOn_const (c := c)).mul continuousOn_snd).congr
      fun p _ ↦ ex1Nonlinearity_def p.1 p.2
  have hg_cont : ContinuousOn (fun _ : ℝ ↦ c) (Icc 0 1) := continuousOn_const
  have hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c := fun _ _ ↦ hc_pos.le
  have hg_ne : ∃ t ∈ Icc (0 : ℝ) 1, c ≠ 0 := ⟨0, h0_cc, hc_pos.ne'⟩
  have hH2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ,
      |ex1Nonlinearity t u - ex1Nonlinearity t v| ≤ c * |u - v| := fun _ _ u v ↦ by
    rw [ex1Nonlinearity_def, ex1Nonlinearity_def, ← mul_sub, abs_mul, abs_of_nonneg hc_pos.le]
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      c < muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
        (√2 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ) * deriv ex1Scale 1) := by
    intro _ _
    set B : ℝ := muConst ex1Scale (5 / 2) 2 (1 / 2) * Gamma (5 / 2) /
      (√2 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ) * deriv ex1Scale 1)
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hc_eq : c = B / 16 := by
      dsimp only [c, B]
      have hs2 : √2 ≠ 0 := by positivity
      have hden : deriv ex1Scale 1 * (phiShift ex1Scale 1) ^ (5 / 2 - 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs2, hden]
    rw [hc_eq]
    linarith
  obtain ⟨u, _, hu_uniq⟩ := thmm1 hφ hφcd hφ_ran (by norm_num) (by norm_num) hη (by norm_num)
    hf hg_cont hg_nn hg_ne hH2 hbound
  have hzero_sol : IsBvpSolution ex1Scale (5 / 2) 2 (1 / 2)
      (fun t ↦ ex1Nonlinearity t ((0 : ℝ → ℝ) t)) 0 := by
    refine ⟨continuousOn_const, ?_, ?_, ?_, rfl,
      (hasDerivWithinAt_const 0 (Icc 0 1) (0 : ℝ)).congr (fun _ _ ↦ rfl) rfl, ?_⟩
    · have h0_fun : (unitalPsiRiemannLiouvilleIntegral ex1Scale (3 - 5 / 2) 0 (0 : ℝ → ℝ) ∘
          IsPsiScale.invFun ex1Scale 0 1) = fun _ ↦ 0 := by
        ext w
        simp [unitalPsiRiemannLiouvilleIntegral_zero]
      rw [h0_fun]
      exact contDiffOn_const
    · have h0_fun : (unitalPsiRiemannLiouvilleIntegral ex1Scale (3 - 5 / 2) 0 (0 : ℝ → ℝ) ∘
          IsPsiScale.invFun ex1Scale 0 1) = fun _ ↦ 0 := by
        ext w
        simp [unitalPsiRiemannLiouvilleIntegral_zero]
      rw [h0_fun]
      exact contDiffOn_const
    · intro t _
      simp [psiRiemannLiouvilleDeriv_zero_fun, ex1Nonlinearity_def]
    · have h0_val : (2 : ℝ) * (0 : ℝ → ℝ) (1 / 2) = 0 := by simp
      rw [h0_val]
      exact (hasDerivWithinAt_const 1 (Icc 0 1) (0 : ℝ)).congr
        (fun _ _ ↦ rfl) rfl
  intro v hv t ht
  have hv_eq := hu_uniq v hv ⟨t, ht⟩
  have h0_eq := hu_uniq 0 hzero_sol ⟨t, ht⟩
  exact hv_eq.trans h0_eq.symm

/-! ### 2. Second Illustrative Problem ($\varphi_2(t) = \frac{1}{2}\sqrt{1 + t}$) -/

private lemma deriv_ex2Scale {t : ℝ} (ht : -1 < t) :
    deriv ex2Scale t = 1 / (4 * √(1 + t)) := by
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ √(1 + x)) (1 / (2 * √(1 + t))) t := by
    simpa only [Function.comp_def, one_mul, mul_one] using hlin.sqrt h1t
  have hscaled : HasDerivAt ex2Scale ((1 / 2 : ℝ) * (1 / (2 * √(1 + t)))) t :=
    (hsqrt.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ex2Scale_def x)
  exact hscaled.deriv.trans (by ring)

private lemma isPsiScale_ex2Scale : IsPsiScale ex2Scale 0 1 := by
  refine IsPsiScale.of_hasDerivAt zero_lt_one ?_ ?_ ?_
  · intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    exact ((((differentiableAt_const (1 : ℝ)).add differentiableAt_id).sqrt h1t).const_mul
      _).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ex2Scale_def x)
  · refine ContinuousOn.congr ?_ fun t ht ↦ deriv_ex2Scale (by linarith [ht.1] : -1 < t)
    refine continuousOn_const.div ?_ fun t ht ↦ ?_
    · exact continuousOn_const.mul ((continuous_const.add continuous_id).sqrt).continuousOn
    · have h1t : 0 < √(1 + t) := sqrt_pos.mpr (by linarith [ht.1])
      positivity
  · intro t ht
    rw [deriv_ex2Scale (by linarith [ht.1] : -1 < t)]
    have h1t : 0 < √(1 + t) := sqrt_pos.mpr (by linarith [ht.1])
    positivity

private lemma contDiffOn_ex2Scale :
    ContDiffOn ℝ (Nat.floor (5 / 2 : ℝ) + 1) ex2Scale (Icc 0 1) := by
  intro t ht
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
  have hcd : ContDiffAt ℝ (↑⌊(5 / 2 : ℝ)⌋₊ + 1) (fun x : ℝ ↦ √(1 + x)) t :=
    (contDiffAt_const.add contDiffAt_id).sqrt h1t
  exact ((contDiffAt_const.mul hcd).contDiffWithinAt).congr
    (fun x _ ↦ ex2Scale_def x) (ex2Scale_def t)

private lemma range_ex2Scale : ∀ x ∈ Icc (0 : ℝ) 1, ex2Scale x ∈ Icc (0 : ℝ) 1 := by
  intro x hx
  rw [ex2Scale_def]
  have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * √(1 + x) := by positivity
  have h2 : (1 / 2 : ℝ) * √(1 + x) ≤ 1 := by
    have hle : √(1 + x) ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by linarith [hx.2])
    linarith
  exact ⟨h1, h2⟩

private lemma cos_pi_mul_div_three_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cos (π * t / 3) ≠ 0 := by
  have hlt : π * t / 3 < π / 2 := by nlinarith [ht.2, pi_pos]
  have hgt : -(π / 2) < π * t / 3 := by nlinarith [ht.1, pi_pos]
  exact (cos_pos_of_mem_Ioo ⟨hgt, hlt⟩).ne'

private lemma ex4_2_num_bounds :
    let d1 : ℝ := 1 / (4 * √2)
    let Φ1 : ℝ := (√2 - 1) / 2
    let Φη : ℝ := (√(4 / 3) - 1) / 2
    (4 : ℝ) < (5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) / Φη ^ (5 / 2 - 1 : ℝ) ∧
      0 < (5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ) ∧
      (1.6 : ℝ) < ((5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ)) *
        Gamma (5 / 2) / (√2 * Φ1 ^ (5 / 2 - 1 : ℝ) * d1) := by
  intro d1 Φ1 Φη
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  have hΦ1_lo : (0.207 : ℝ) < Φ1 := by dsimp [Φ1]; linarith
  have hΦ1_hi : Φ1 < 0.2075 := by dsimp [Φ1]; linarith
  have hΦ1_pos : 0 < Φ1 := by linarith
  have hd1_lo : (0.176 : ℝ) < d1 := by
    dsimp [d1]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hd1_hi : d1 < 0.177 := by
    dsimp [d1]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hsqrt43_hi : √(4 / 3 : ℝ) < 1.155 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have hΦη_pos : 0 < Φη := by
    dsimp [Φη]
    have h1 : 1 < √(4 / 3 : ℝ) := (lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hΦη_hi : Φη < 0.0775 := by dsimp [Φη]; linarith
  have hsqrt_Φ1_lo : (0.454 : ℝ) < √Φ1 := by
    rw [lt_sqrt (by norm_num)]
    linarith [show (0.454 : ℝ) ^ 2 < 0.207 by norm_num]
  have hsqrt_Φ1_hi : √Φ1 < 0.456 := by
    rw [sqrt_lt' (by norm_num)]
    linarith [show (0.2075 : ℝ) < 0.456 ^ 2 by norm_num]
  have hsqrt_Φη_hi : √Φη < 0.279 := by
    rw [sqrt_lt' (by norm_num)]
    linarith [show (0.0775 : ℝ) < 0.279 ^ 2 by norm_num]
  have hΦ1_pow_lo : (0.454 : ℝ) < Φ1 ^ (5 / 2 - 2 : ℝ) := by
    rw [show (5 / 2 - 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    exact hsqrt_Φ1_lo
  have hΦη_pow_hi : Φη ^ (5 / 2 - 1 : ℝ) < 0.0217 := by
    rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, rpow_three_halves hΦη_pos.le]
    have h1 : Φη * √Φη < 0.0775 * 0.279 :=
      mul_lt_mul'' hΦη_hi hsqrt_Φη_hi hΦη_pos.le (sqrt_nonneg _)
    linarith
  have hterm_lo : (0.119 : ℝ) < (5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) := by
    rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num]
    have h1 : (3 / 2 : ℝ) * 0.176 * 0.454 < (3 / 2) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) :=
      mul_lt_mul'' (by linarith) hΦ1_pow_lo (by norm_num) (by norm_num)
    linarith
  have hμ_lo :
      (0.032 : ℝ) < (5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ) := by
    linarith
  have hthresh :
      (4 : ℝ) < (5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) / Φη ^ (5 / 2 - 1 : ℝ) := by
    rw [lt_div_iff₀ (rpow_pos_of_pos hΦη_pos _)]
    linarith
  have hΓ_lo : (1.32 : ℝ) < Gamma (5 / 2 : ℝ) := by
    have h1 : Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Gamma (3 / 2 : ℝ) := by
      have h := Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
      rwa [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
    have h2 : Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Gamma (1 / 2 : ℝ) := by
      have h := Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
      rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
    have hΓeq : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
      rw [h1, h2, Gamma_one_half_eq]; ring
    have hsqrt_pi_lo : (1.77 : ℝ) < √π := by
      rw [lt_sqrt (by norm_num)]
      linarith [pi_gt_d4, show (1.77 : ℝ) ^ 2 < 3.1415 by norm_num]
    rw [hΓeq]
    linarith
  have hΦ1_pow1_hi : Φ1 ^ (5 / 2 - 1 : ℝ) < 0.095 := by
    rw [show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num, rpow_three_halves hΦ1_pos.le]
    have h1 : Φ1 * √Φ1 < 0.2075 * 0.456 :=
      mul_lt_mul'' hΦ1_hi hsqrt_Φ1_hi hΦ1_pos.le (sqrt_nonneg _)
    linarith
  have hden_hi : √2 * Φ1 ^ (5 / 2 - 1 : ℝ) * d1 < 0.025 := by
    have h1 : √2 * Φ1 ^ (5 / 2 - 1 : ℝ) < 1.415 * 0.095 :=
      mul_lt_mul'' hs2_hi hΦ1_pow1_hi (sqrt_nonneg _) (rpow_nonneg hΦ1_pos.le _)
    have h2 : √2 * Φ1 ^ (5 / 2 - 1 : ℝ) * d1 < (1.415 * 0.095) * 0.177 :=
      mul_lt_mul'' h1 hd1_hi (by positivity) (by positivity)
    linarith
  have hnum_lo :
      (0.04 : ℝ) < ((5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ)) *
        Gamma (5 / 2 : ℝ) := by
    have h1 : (0.032 : ℝ) * 1.32 <
        ((5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ)) *
          Gamma (5 / 2 : ℝ) :=
      mul_lt_mul'' hμ_lo hΓ_lo (by norm_num) (by norm_num)
    linarith
  have hrhs_lo :
      (1.6 : ℝ) < ((5 / 2 - 1 : ℝ) * d1 * Φ1 ^ (5 / 2 - 2 : ℝ) - 4 * Φη ^ (5 / 2 - 1 : ℝ)) *
        Gamma (5 / 2) / (√2 * Φ1 ^ (5 / 2 - 1 : ℝ) * d1) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : (1.6 : ℝ) * (√2 * Φ1 ^ (5 / 2 - 1 : ℝ) * d1) < 1.6 * 0.025 := by linarith
    linarith
  exact ⟨hthresh, by linarith, hrhs_lo⟩

/-- Threshold and contraction bound verification for `ex2Scale` and `ex2LipBound` at
$\alpha = 5 / 2$, $\beta = 4$, and $\eta = 1 / 3$:
$4 < (3 / 2)\varphi_2'(1) \frac{[\Phi_2(1)]^{1 / 2}}{[\Phi_2(1 / 3)]^{3 / 2}}$, $0 < \mu_2$,
and $g(t) < \frac{\mu_2 \Gamma(5 / 2)}{\sqrt{2} [\Phi_2(1)]^{3 / 2} \varphi_2'(1)}$
for all $t \in [0, 1]$. -/
theorem ex4_2_threshold :
    (4 : ℝ) < (5 / 2 - 1 : ℝ) * deriv ex2Scale 1 * (phiShift ex2Scale 1) ^ (5 / 2 - 2 : ℝ) /
      (phiShift ex2Scale (1 / 3)) ^ (5 / 2 - 1 : ℝ) ∧
      0 < muConst ex2Scale (5 / 2) 4 (1 / 3) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ex2LipBound t <
          muConst ex2Scale (5 / 2) 4 (1 / 3) * Gamma (5 / 2) /
            (√2 * (phiShift ex2Scale 1) ^ (5 / 2 - 1 : ℝ) * deriv ex2Scale 1) := by
  have hd1 : deriv ex2Scale 1 = 1 / (4 * √2) := by
    rw [deriv_ex2Scale (by norm_num)]
    norm_num
  have hΦ1 : phiShift ex2Scale 1 = (√2 - 1) / 2 := by
    simp only [phiShift_def, ex2Scale_def]
    norm_num
    ring
  have hΦη : phiShift ex2Scale (1 / 3) = (√(4 / 3) - 1) / 2 := by
    simp only [phiShift_def, ex2Scale_def]
    rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, sqrt_one]
    ring
  obtain ⟨hthresh, hμ_pos, hrhs_lo⟩ := ex4_2_num_bounds
  obtain ⟨_, hs3_hi⟩ := sqrt_three_bounds
  rw [muConst_def, hd1, hΦ1, hΦη]
  refine ⟨hthresh, hμ_pos, fun t ht ↦ ?_⟩
  have htan_le : tan (π * t / 3) ≤ √3 := by
    have h0 : -(π / 2) < π * t / 3 := by nlinarith [ht.1, pi_pos]
    have h1 : π * t / 3 ≤ π / 3 := by nlinarith [ht.2, pi_pos]
    have h2 : π * t / 3 < π / 2 := by nlinarith [ht.2, pi_pos]
    have h3 : -(π / 2) < π / 3 := by linarith [pi_pos]
    have h4 : π / 3 < π / 2 := by linarith [pi_pos]
    have htan_mono := strictMonoOn_tan.monotoneOn ⟨h0, h2⟩ ⟨h3, h4⟩ h1
    exact htan_mono.trans_eq tan_pi_div_three
  have hexp_le : exp (t / 2) ≤ √(exp 1) := by
    have h1 : exp (t / 2) ^ 2 ≤ exp 1 := by
      rw [← exp_nat_mul]
      push_cast
      rw [show (2 : ℝ) * (t / 2) = t by ring]
      exact exp_le_exp.mpr ht.2
    exact (le_sqrt (exp_nonneg _) (exp_nonneg 1)).mpr h1
  have hexp_hi : √(exp 1) < 1.65 := by
    rw [sqrt_lt' (by norm_num)]
    linarith [exp_one_lt_d9]
  have hg_hi : ex2LipBound t < 0.9 := by
    rw [ex2LipBound_def]
    linarith
  exact hg_hi.trans (lt_trans (by norm_num) hrhs_lo)

/-- Existence and uniqueness of a solution $u \in C([0, 1], \mathbb{R})$ for the fractional
boundary value problem with $\varphi_2(t) = \frac{1}{2}\sqrt{1 + t}$, $\alpha = 5 / 2$,
$\beta = 4$, $\eta = 1 / 3$, and nonlinearity `ex2Nonlinearity`, via `thmm1`. -/
theorem ex4_2_unique :
    ∃ u : C(Icc (0 : ℝ) 1, ℝ),
      IsBvpSolution ex2Scale (5 / 2) 4 (1 / 3)
        (fun t ↦ ex2Nonlinearity t (Function.extend Subtype.val u (fun _ ↦ 0) t))
        (Function.extend Subtype.val u (fun _ ↦ 0)) ∧
      ∀ v : ℝ → ℝ, IsBvpSolution ex2Scale (5 / 2) 4 (1 / 3)
        (fun t ↦ ex2Nonlinearity t (v t)) v →
        ∀ t : Icc (0 : ℝ) 1, v t.1 = u t := by
  have hφ := isPsiScale_ex2Scale
  have hφcd := contDiffOn_ex2Scale
  have hφ_ran := range_ex2Scale
  have hη : (1 / 3 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hbound⟩ := ex4_2_threshold
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ ex2Nonlinearity p.1 p.2) (Icc 0 1 ×ˢ univ) := by
    have htan : ContinuousOn (fun p : ℝ × ℝ ↦ tan (π * p.1 / 3)) (Icc 0 1 ×ˢ univ) := by
      have harg : Continuous (fun p : ℝ × ℝ ↦ π * p.1 / 3) :=
        (continuous_const.mul continuous_fst).div_const 3
      have hsin : ContinuousOn (fun p : ℝ × ℝ ↦ sin (π * p.1 / 3)) (Icc 0 1 ×ˢ univ) :=
        (continuous_sin.comp harg).continuousOn
      have hcos : ContinuousOn (fun p : ℝ × ℝ ↦ cos (π * p.1 / 3)) (Icc 0 1 ×ˢ univ) :=
        (continuous_cos.comp harg).continuousOn
      refine (hsin.div hcos fun p hp ↦ cos_pi_mul_div_three_ne_zero hp.1).congr fun p _ ↦ ?_
      exact tan_eq_sin_div_cos (π * p.1 / 3)
    have hcos2 : ContinuousOn (fun p : ℝ × ℝ ↦ (cos p.2) ^ 2) (Icc 0 1 ×ˢ univ) :=
      ((continuous_cos.comp continuous_snd).pow 2).continuousOn
    have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ exp (p.1 / 2)) (Icc 0 1 ×ˢ univ) :=
      (continuous_exp.comp (continuous_fst.div_const 2)).continuousOn
    have habs : ContinuousOn (fun p : ℝ × ℝ ↦ |p.2| / (1 + |p.2|)) (Icc 0 1 ×ˢ univ) := by
      refine (continuous_abs.comp continuous_snd).continuousOn.div
        (continuousOn_const.add (continuous_abs.comp continuous_snd).continuousOn) fun p _ ↦ ?_
      have : 0 ≤ |p.2| := abs_nonneg p.2
      linarith
    exact ((((continuousOn_const (c := (1 / 10 : ℝ))).mul htan).mul hcos2).sub
      (((continuousOn_const (c := (1 / 3 : ℝ))).mul hexp).mul habs)).congr fun p _ ↦
        ex2Nonlinearity_def p.1 p.2
  have hg_cont : ContinuousOn ex2LipBound (Icc 0 1) := by
    have harg : Continuous (fun t : ℝ ↦ π * t / 3) :=
      (continuous_const.mul continuous_id).div_const 3
    have htan : ContinuousOn (fun t : ℝ ↦ tan (π * t / 3)) (Icc 0 1) := by
      refine ((continuous_sin.comp harg).continuousOn.div
        (continuous_cos.comp harg).continuousOn
        fun t ht ↦ cos_pi_mul_div_three_ne_zero ht).congr fun t _ ↦ ?_
      exact tan_eq_sin_div_cos (π * t / 3)
    have hexp : ContinuousOn (fun t : ℝ ↦ exp (t / 2)) (Icc 0 1) :=
      (continuous_exp.comp (continuous_id.div_const 2)).continuousOn
    exact (((continuousOn_const (c := (1 / 5 : ℝ))).mul htan).add
      ((continuousOn_const (c := (1 / 3 : ℝ))).mul hexp)).congr
      fun t _ ↦ ex2LipBound_def t
  have hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ex2LipBound t := fun t ht ↦ by
    have htan_nn : 0 ≤ tan (π * t / 3) := by
      have h0 : 0 ≤ π * t / 3 := mul_nonneg (mul_nonneg pi_pos.le ht.1) (by norm_num)
      have h1 : π * t / 3 ≤ π / 2 := by nlinarith [ht.2, pi_pos]
      exact tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1
    rw [ex2LipBound_def]
    positivity
  have hg_ne : ∃ t ∈ Icc (0 : ℝ) 1, ex2LipBound t ≠ 0 := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [ex2LipBound_def]
    norm_num
  have hH2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ,
      |ex2Nonlinearity t u - ex2Nonlinearity t v| ≤ ex2LipBound t * |u - v| := by
    intro t ht u v
    have htan_nn : 0 ≤ tan (π * t / 3) := by
      have h0 : 0 ≤ π * t / 3 := mul_nonneg (mul_nonneg pi_pos.le ht.1) (by norm_num)
      have h1 : π * t / 3 ≤ π / 2 := by nlinarith [ht.2, pi_pos]
      exact tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1
    have hcos_bd : |(cos u) ^ 2 - (cos v) ^ 2| ≤ 2 * |u - v| := by
      have hsq : (cos u) ^ 2 - (cos v) ^ 2 = (cos u + cos v) * (cos u - cos v) := by ring
      rw [hsq, abs_mul]
      have hsum : |cos u + cos v| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [abs_cos_le_one u, abs_cos_le_one v])
      exact mul_le_mul hsum (abs_cos_sub_cos_le u v) (abs_nonneg _) (by norm_num)
    have hfrac_bd : |(|u| / (1 + |u|) - |v| / (1 + |v|))| ≤ |u - v| := by
      have hu1 : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have hv1 : 0 < 1 + |v| := by linarith [abs_nonneg v]
      have hrew : |u| / (1 + |u|) - |v| / (1 + |v|) =
          (|u| - |v|) / ((1 + |u|) * (1 + |v|)) := by
        field_simp [hu1.ne', hv1.ne']
        ring
      rw [hrew, abs_div, abs_of_pos (mul_pos hu1 hv1)]
      have hden1 : 1 ≤ (1 + |u|) * (1 + |v|) := by nlinarith [abs_nonneg u, abs_nonneg v]
      exact (div_le_self (abs_nonneg _) hden1).trans (abs_abs_sub_abs_le u v)
    have hrew : ex2Nonlinearity t u - ex2Nonlinearity t v =
        (1 / 10 : ℝ) * tan (π * t / 3) * ((cos u) ^ 2 - (cos v) ^ 2) -
          (1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|) - |v| / (1 + |v|)) := by
      rw [ex2Nonlinearity_def, ex2Nonlinearity_def]
      ring
    rw [hrew]
    have htri :
        |(1 / 10 : ℝ) * tan (π * t / 3) * ((cos u) ^ 2 - (cos v) ^ 2) -
          (1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|) - |v| / (1 + |v|))| ≤
          |(1 / 10 : ℝ) * tan (π * t / 3) * ((cos u) ^ 2 - (cos v) ^ 2)| +
            |(1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|) - |v| / (1 + |v|))| :=
      abs_sub _ _
    have h1 : |(1 / 10 : ℝ) * tan (π * t / 3) * ((cos u) ^ 2 - (cos v) ^ 2)| ≤
        (1 / 5 : ℝ) * tan (π * t / 3) * |u - v| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hcos_bd (by positivity)).trans_eq (by ring)
    have h2 : |(1 / 3 : ℝ) * exp (t / 2) * (|u| / (1 + |u|) - |v| / (1 + |v|))| ≤
        (1 / 3 : ℝ) * exp (t / 2) * |u - v| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hfrac_bd (by positivity)
    rw [ex2LipBound_def]
    linarith
  exact thmm1 hφ hφcd hφ_ran (by norm_num) (by norm_num) hη (by norm_num)
    hf hg_cont hg_nn hg_ne hH2 hbound

end Examples

end Papers.arxiv_2106_00045
