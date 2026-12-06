module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Lau Raket, "Differential equations,
   splines and Gaussian processes", arXiv:2102.03306, https://arxiv.org/abs/2102.03306. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03306.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Papers.arxiv_2102_03306.FourierGreen
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Examples of Green's Functions Under Shape and Subspace Constraints

This module formalizes Section 2.5 (Examples 2.13–2.18) and Exercise 5 of Section 5 from Lars Lau
Raket, *Differential equations, splines and Gaussian processes* (`arXiv:2102.03306`), deriving
closed-form Green's functions for the Laplace operator $-\partial_t^2$ on balanced periodic,
reflection-odd, zero-integral mixed/Dirichlet, and polynomial ($\ker(\partial_t^3)$,
$\ker(\partial_t^4)$) subspaces.

## Main declarations

* `Papers.arxiv_2102_03306.laplaceOp_eq_zero_and_zeroIntegral_iff`,
  `Papers.arxiv_2102_03306.eq_zero_of_laplaceOp_eq_zero_of_zeroIntegral_and_periodic`,
  `Papers.arxiv_2102_03306.fourierGreenSeries_eq_balancedPeriodicGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_balancedPeriodicGreen`,
  `Papers.arxiv_2102_03306.balancedPeriodicGreen_requires_equalEndpointDeriv_counterexample`:
  Example 2.13 balanced periodic Green's function
  $\frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$ (Eq. (18), `1note.tex:471`) and
  counterexample showing the necessity of $f'(0) = f'(1)$.
* `Papers.arxiv_2102_03306.isOddAboutHalf_endpoint_tfae`,
  `Papers.arxiv_2102_03306.hasZeroIntegralOnUnit_of_isOddAboutHalf`,
  `Papers.arxiv_2102_03306.oddGreen_eq_half_sub_dirichletGreen`,
  `Papers.arxiv_2102_03306.sineGreenSeries_eq_oddGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_oddGreen`: Example 2.14 reflection-odd Green's
  function (`1note.tex:485-501`).
* `Papers.arxiv_2102_03306.integral_mixedGreen`,
  `Papers.arxiv_2102_03306.integral_mixedZeroMeanGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_mixedZeroMeanGreen`: Example 2.15 mixed-boundary
  zero-integral Green's function (`1note.tex:503-528`).
* `Papers.arxiv_2102_03306.integral_dirichletGreen`,
  `Papers.arxiv_2102_03306.integral_dirichletZeroMeanGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_dirichletZeroMeanGreen`: Example 2.16 Dirichlet
  zero-integral Green's function (Eq. (19), `1note.tex:531-557`).
* `Papers.arxiv_2102_03306.eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero`,
  `Papers.arxiv_2102_03306.quadratic_satisfiesMixedBoundary_iff`,
  `Papers.arxiv_2102_03306.integral_polyMotionGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_polyMotionGreen`: Example 2.17 second-order
  polynomial motion Green's function (`1note.tex:560-582`).
* `Papers.arxiv_2102_03306.quadratic_satisfiesHomogeneousDirichlet_iff`,
  `Papers.arxiv_2102_03306.integral_polyBridgeGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_polyBridgeGreen`: Example 2.18 second-order
  polynomial bridge Green's function (`1note.tex:584-610`).
* `Papers.arxiv_2102_03306.eq_cubic_on_unit_of_iteratedDeriv_four_eq_zero`,
  `Papers.arxiv_2102_03306.cubic_satisfiesHomogeneousDirichlet_iff`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_cubicBridgeGreen`: Exercise 5 fourth-order
  constrained cubic polynomial bridge Green's function (`1note.tex:908`).

## Source correspondence

* `1note.tex`, lines 462–610 and 908 (Eq. (18), Eq. (19), Examples 2.13–2.18, Exercise 5).

## Formalization Notes

* In Example 2.13 (`1note.tex:463-483`), the text states only $\int_0^1 f(t)\,\mathrm{d}t = 0$
  and $f(0) = f(1)$ when introducing `balancedPeriodicGreen`
  $\mathcal{G}(s, t) = \frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$, omitting the
  periodic derivative condition $f'(0) = f'(1)$ required for $\mathcal{G}$ to reproduce $f$ from
  $-\partial_t^2 f$. For $f(t) = t^2 - t + 1/6$, we have $f \in \mathcal{C}^2$,
  $\int_0^1 f(t)\,\mathrm{d}t = 0$, and $f(0) = f(1) = 1/6$, yet
  $\int_0^1 \mathcal{G}(0, t)(-\partial_t^2 f(t))\,\mathrm{d}t = 0 \neq 1/6 = f(0)$
  (`balancedPeriodicGreen_requires_equalEndpointDeriv_counterexample`); adding $f'(0) = f'(1)$
  repairs the Green's function theorem (`isGreenFunctionOn_balancedPeriodicGreen`).
-/

public section

namespace Papers.arxiv_2102_03306

open MeasureTheory Set Real intervalIntegral

/-! ### Section 2.5: Examples 2.13–2.18 and Exercise 5 -/

private theorem hasDerivAt_affine_aux (a b t : ℝ) :
    HasDerivAt (fun u ↦ a * u + b) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const b

private theorem eq_affine_of_laplaceOp_eq_zero_aux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) : f t = deriv f 0 * t + f 0 := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  have hdd : ∀ x, deriv (deriv f) x = 0 := fun x ↦ neg_eq_zero.mp (by simpa using hL x)
  have hdf : ∀ x, deriv f x = deriv f 0 := fun x ↦
    is_const_of_deriv_eq_zero hf.differentiable_deriv_two hdd x 0
  let g : ℝ → ℝ := fun x ↦ f x - (deriv f 0 * x + f 0)
  have hg_deriv : ∀ x, HasDerivAt g 0 x := fun x ↦ by
    have h1 : HasDerivAt f (deriv f 0) x := by rw [← hdf x]; exact (hdiff_f x).hasDerivAt
    simpa [g] using h1.fun_sub (hasDerivAt_affine_aux (deriv f 0) (f 0) x)
  have hgt : g t = g 0 := is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
    (fun x ↦ (hg_deriv x).deriv) t 0
  dsimp [g] at hgt
  linarith

/-- **Example 2.13** (`1note.tex:464-467`): on the subspace of $\mathcal{C}^2$ functions satisfying
$\int_0^1 f(t)\,\mathrm{d}t = 0$, the kernel of the Laplace operator $-\partial_t^2$ consists
precisely of the lines $f(t) = a(t - 1/2)$ vanishing at $t = 1/2$. -/
theorem laplaceOp_eq_zero_and_zeroIntegral_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (HasZeroIntegralOnUnit f ∧ ∀ t, laplaceOp f t = 0) ↔
      ∃ a : ℝ, ∀ t, f t = a * (t - 1 / 2) := by
  constructor
  · rintro ⟨hz, hL⟩
    rw [hasZeroIntegralOnUnit_iff] at hz
    have haff : ∀ t, f t = deriv f 0 * t + f 0 := eq_affine_of_laplaceOp_eq_zero_aux hf hL
    have hint : (∫ t in (0 : ℝ)..1, f t) = (1 / 2 : ℝ) * deriv f 0 + f 0 := by
      have hq := integral_quad_mul_laplaceOp hf 1 0 0 0 1
      have h0 : (∫ t in (0 : ℝ)..1, (1 * t ^ 2 + 0 * t + 0) * laplaceOp f t) = 0 := by
        simp_rw [hL, mul_zero, intervalIntegral.integral_zero]
      rw [h0, haff 1, haff 0] at hq
      have hdf1 : deriv f 1 = deriv f 0 :=
        is_const_of_deriv_eq_zero hf.differentiable_deriv_two
          (fun x ↦ neg_eq_zero.mp (by simpa using hL x)) 1 0
      rw [hdf1] at hq
      linarith
    refine ⟨deriv f 0, fun t ↦ ?_⟩
    rw [haff t]
    linarith
  · rintro ⟨a, hfa⟩
    have hfeq : f = fun t ↦ a * t + (-a / 2) := funext fun t ↦ by rw [hfa t]; ring
    have hderiv : deriv f = fun _ ↦ a := by
      rw [hfeq]; ext t; exact (hasDerivAt_affine_aux a (-a / 2) t).deriv
    refine ⟨?_, fun t ↦ by rw [laplaceOp_apply, hderiv, deriv_const, neg_zero]⟩
    rw [hasZeroIntegralOnUnit_iff]
    let F : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * a * t ^ 2 - (1 / 2 : ℝ) * a * t
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f t) t := fun t _ ↦ by
      rw [hfa t]
      have hp2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * a * x ^ 2)
          ((1 / 2 : ℝ) * a * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * a)
      have hp1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * a * x) ((1 / 2 : ℝ) * a) t := by
        simpa using (hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * a)
      exact (hp2.sub hp1).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF (hf.continuous.intervalIntegrable 0 1)]
    dsimp [F]
    ring

/-- **Example 2.13** (`1note.tex:467-468`): adding the periodic endpoint condition $f(0) = f(1)$ to
$\int_0^1 f(t)\,\mathrm{d}t = 0$ makes the kernel of $-\partial_t^2$ trivial. -/
theorem eq_zero_of_laplaceOp_eq_zero_of_zeroIntegral_and_periodic {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hz : HasZeroIntegralOnUnit f) (hp : HasPeriodicEndpoints f)
    (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) :
    f t = 0 := by
  rcases (laplaceOp_eq_zero_and_zeroIntegral_iff hf).mp ⟨hz, hL⟩ with ⟨a, hfa⟩
  rw [hasPeriodicEndpoints_iff, hfa 0, hfa 1] at hp
  have ha : a = 0 := by linarith
  rw [hfa t, ha, zero_mul]

/-- **Example 2.13, Eq. (18)** (`1note.tex:471-479`): for all
$s, t \in [0, 1]$, the balanced periodic Fourier Green's function series `fourierGreenSeries s t`
equals `balancedPeriodicGreen s t`
$= \frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$. -/
theorem fourierGreenSeries_eq_balancedPeriodicGreen {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    fourierGreenSeries s t = balancedPeriodicGreen s t := by
  have hterm :
      (fun i : ℕ ↦ (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierCosBasis (i + 1) s * fourierCosBasis (i + 1) t +
          fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)) =
      fun i : ℕ ↦
        (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) |s - t| := by
    ext i
    rw [fourierCosBasis_mul_add_fourierSinBasis_mul, fourierCosBasis_sub_eq_abs]
  rw [fourierGreenSeries_def, hterm,
    tsum_fourierCosBasis_div_two_sq_pi_sq (abs_sub_mem_Icc hs ht),
    balancedPeriodicGreen_apply]
  ring

/-- **Example 2.13** (`1note.tex:463-482`): the kernel
$\mathcal{G}(s, t) = \frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$ is the Green's
function for $-\partial_t^2$ on the subspace of periodic $\mathcal{C}^2$ functions ($f(0) = f(1)$,
$f'(0) = f'(1)$) with zero integral $\int_0^1 f(t)\,\mathrm{d}t = 0$. -/
theorem isGreenFunctionOn_balancedPeriodicGreen :
    IsGreenFunctionOn balancedPeriodicGreen
      {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ HasZeroIntegralOnUnit f ∧
        HasPeriodicEndpoints f ∧ SatisfiesEqualEndpointDeriv f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ balancedPeriodicGreen_comm s t, ?_⟩
  rintro f ⟨hf, hz, hp, hd⟩ s hs
  rw [hasZeroIntegralOnUnit_iff] at hz
  rw [hasPeriodicEndpoints_iff] at hp
  rw [satisfiesEqualEndpointDeriv_iff] at hd
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have heq1 : EqOn
      (fun t ↦ ((1 / 2 : ℝ) * t ^ 2 + ((1 / 2 : ℝ) - s) * t +
        ((1 / 2 : ℝ) * s ^ 2 - (1 / 2 : ℝ) * s + 1 / 12)) * laplaceOp f t)
      (fun t ↦ balancedPeriodicGreen s t * laplaceOp f t) (uIcc 0 s) := fun t ht ↦ by
    rw [uIcc_of_le hs.1] at ht
    simp only [balancedPeriodicGreen_apply, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  have heq2 : EqOn
      (fun t ↦ ((1 / 2 : ℝ) * t ^ 2 + (-s - 1 / 2) * t +
        ((1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s + 1 / 12)) * laplaceOp f t)
      (fun t ↦ balancedPeriodicGreen s t * laplaceOp f t) (uIcc s 1) := fun t ht ↦ by
    rw [uIcc_of_le hs.2] at ht
    simp only [balancedPeriodicGreen_apply, abs_of_nonpos (sub_nonpos.mpr ht.1)]
    ring
  have hG_cont : Continuous (fun t ↦ balancedPeriodicGreen s t * laplaceOp f t) := by
    simp only [balancedPeriodicGreen_apply]
    exact ((((continuous_const.mul ((continuous_const.sub continuous_id).abs.pow 2)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).add
        continuous_const).mul hcont_L)
  have hf_int := integral_add_adjacent_intervals
    (hf.continuous.intervalIntegrable (μ := volume) 0 s)
    (hf.continuous.intervalIntegrable (μ := volume) s 1)
  rw [hz] at hf_int
  rw [← integral_add_adjacent_intervals (hG_cont.intervalIntegrable (μ := volume) 0 s)
    (hG_cont.intervalIntegrable (μ := volume) s 1), ← integral_congr heq1, ← integral_congr heq2,
    integral_quad_mul_laplaceOp hf, integral_quad_mul_laplaceOp hf, hp, hd]
  linear_combination -1 * hf_int

/-- **Example 2.13 counterexample** (`1note.tex:463-483`): omitting the periodic derivative
condition $f'(0) = f'(1)$ invalidates the Green's function reproduction identity for
`balancedPeriodicGreen`. For $f(t) = t^2 - t + 1/6$, we have $f \in \mathcal{C}^2$,
$\int_0^1 f(t)\,\mathrm{d}t = 0$, and $f(0) = f(1) = 1/6$, yet
$\int_0^1 \mathcal{G}(0, t)(-\partial_t^2 f(t))\,\mathrm{d}t = 0 \neq 1/6 = f(0)$. -/
theorem balancedPeriodicGreen_requires_equalEndpointDeriv_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - t + 1 / 6
    ContDiff ℝ 2 f ∧ HasZeroIntegralOnUnit f ∧ HasPeriodicEndpoints f ∧
      (∫ t in (0 : ℝ)..1, balancedPeriodicGreen 0 t * laplaceOp f t) = 0 ∧
      f 0 = 1 / 6 ∧
      ¬ IsGreenFunctionOn balancedPeriodicGreen
        {g : ℝ → ℝ | ContDiff ℝ 2 g ∧ HasZeroIntegralOnUnit g ∧ HasPeriodicEndpoints g} := by
  intro f
  have hf_smooth : ContDiff ℝ 2 f :=
    ((contDiff_id.pow 2).sub contDiff_id).add contDiff_const
  have hf_int : HasZeroIntegralOnUnit f := by
    rw [hasZeroIntegralOnUnit_iff]
    let F : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - t ^ 2 / 2 + t / 6
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f t) t := fun t _ ↦ by
      have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (3 * t ^ 2 / 3) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 3
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hp1 : HasDerivAt (fun x : ℝ ↦ x / 6) (1 / 6) t := by
        simpa using (hasDerivAt_id t).div_const 6
      exact ((hp3.sub hp2).add hp1).congr_deriv (by dsimp [f]; ring)
    rw [integral_eq_sub_of_hasDerivAt hF (hf_smooth.continuous.intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hf_per : HasPeriodicEndpoints f := by
    rw [hasPeriodicEndpoints_iff]
    dsimp [f]
    ring
  have hf_lap : ∀ t : ℝ, laplaceOp f t = -2 := fun t ↦ by
    have hd1 : deriv f = fun u ↦ 2 * u + (-1) := by
      ext u
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact (((hp2.sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).congr_deriv (by ring)).deriv
    rw [laplaceOp_apply, hd1, (hasDerivAt_affine_aux 2 (-1) t).deriv]
  have hgreen0 : (∫ t in (0 : ℝ)..1, balancedPeriodicGreen 0 t * laplaceOp f t) = 0 := by
    have hcongr : EqOn (fun t ↦ balancedPeriodicGreen 0 t * laplaceOp f t) (fun t ↦ -f t)
        (uIcc 0 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [balancedPeriodicGreen_apply, hf_lap t, zero_sub, abs_neg, abs_of_nonneg ht.1]
      dsimp [f]
      ring
    rw [integral_congr hcongr, intervalIntegral.integral_neg,
      (hasZeroIntegralOnUnit_iff f).mp hf_int, neg_zero]
  have hf0 : f 0 = 1 / 6 := by dsimp [f]; norm_num
  have hnot :
      ¬ IsGreenFunctionOn balancedPeriodicGreen
        {g : ℝ → ℝ | ContDiff ℝ 2 g ∧ HasZeroIntegralOnUnit g ∧ HasPeriodicEndpoints g} := by
    intro hG
    have hrep := (isGreenFunctionOn_def _ _).mp hG |>.2 f ⟨hf_smooth, hf_int, hf_per⟩ 0
      ⟨le_rfl, zero_le_one⟩
    rw [hgreen0, hf0] at hrep
    norm_num at hrep
  exact ⟨hf_smooth, hf_int, hf_per, hgreen0, hf0, hnot⟩

/-- **Example 2.14** (`1note.tex:486-487`): under the reflection-oddness constraint
$f(t) = -f(1 - t)$ on $[0, 1]$, the three endpoint conditions $f(0) = f(1)$, $f(0) = 0$, and
$f(1) = 0$ are pairwise equivalent. -/
theorem isOddAboutHalf_endpoint_tfae {f : ℝ → ℝ} (hodd : IsOddAboutHalf f) :
    (f 0 = f 1 ↔ f 0 = 0) ∧ (f 0 = 0 ↔ f 1 = 0) := by
  have h0 : f 0 = -f 1 := by
    simpa using (isOddAboutHalf_iff f).mp hodd 0 ⟨le_rfl, zero_le_one⟩
  constructor <;> constructor <;> intro h <;> linarith

/-- **Example 2.14** (`1note.tex:488`): any function $f : \mathbb{R} \to \mathbb{R}$ satisfying the
reflection-oddness condition $f(t) = -f(1 - t)$ on $[0, 1]$ has zero integral
$\int_0^1 f(t)\,\mathrm{d}t = 0$. -/
theorem hasZeroIntegralOnUnit_of_isOddAboutHalf {f : ℝ → ℝ} (hodd : IsOddAboutHalf f) :
    HasZeroIntegralOnUnit f := by
  rw [hasZeroIntegralOnUnit_iff]
  have hsub : (∫ t in (0 : ℝ)..1, f (1 - t)) = ∫ t in (1 : ℝ) - 1..1 - 0, f t :=
    integral_comp_sub_left f (1 : ℝ)
  rw [sub_self, sub_zero] at hsub
  have hneg : (∫ t in (0 : ℝ)..1, f (1 - t)) = -∫ t in (0 : ℝ)..1, f t := by
    have hcongr : EqOn (fun t ↦ f (1 - t)) (fun t ↦ -f t) (uIcc 0 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      linarith [(isOddAboutHalf_iff f).mp hodd t ht]
    rw [integral_congr hcongr, intervalIntegral.integral_neg]
  linarith

/-- Decomposition of `oddGreen s t` as
$\frac{1}{2}(\mathcal{G}_{\mathrm{Dir}}(s, t) - \mathcal{G}_{\mathrm{Dir}}(s, 1 - t))$
(`1note.tex:494-498`). -/
theorem oddGreen_eq_half_sub_dirichletGreen (s t : ℝ) :
    oddGreen s t = (1 / 2 : ℝ) * (dirichletGreen s t - dirichletGreen s (1 - t)) := by
  rw [oddGreen_def, dirichletGreen_apply, dirichletGreen_apply]
  split_ifs with hsum
  · rw [min_eq_left (by linarith : s ≤ 1 - t)]
    ring
  · rw [min_eq_right (by linarith : 1 - t ≤ s)]
    linarith [min_add_max s t]

/-- **Example 2.14** (`1note.tex:489-498`): for all $s, t \in [0, 1]$, the odd-function sine
Fourier Green's function series `sineGreenSeries s t` equals `oddGreen s t`. -/
theorem sineGreenSeries_eq_oddGreen {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sineGreenSeries s t = oddGreen s t := by
  have h1 := hasSum_fourierCosBasis_div_four_sq_pi_sq (abs_sub_mem_Icc hs ht)
  have h2 := hasSum_fourierCosBasis_div_four_sq_pi_sq (add_sub_indicator_mem_Icc hs ht)
  have hsub := h1.sub h2
  have hterm :
      (fun i : ℕ ↦ (1 / (2 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
        (fourierSinBasis (i + 1) s * fourierSinBasis (i + 1) t)) =
      fun i : ℕ ↦
        (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * fourierCosBasis (i + 1) |s - t| -
          (1 / (4 * ((i + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) *
            fourierCosBasis (i + 1) (s + t - if 1 ≤ s + t ∧ s + t ≤ 2 then (1 : ℝ) else 0) := by
    ext i
    rw [fourierSinBasis_mul_self, fourierCosBasis_sub_eq_abs,
      fourierCosBasis_add_eq_sub_indicator]
    ring
  rw [sineGreenSeries_def, hterm, hsub.tsum_eq, oddGreen_def]
  have habs_sq : |s - t| * |s - t| = (s - t) ^ 2 := by rw [← sq, sq_abs]
  have habs_min : |s - t| = s + t - 2 * min s t := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), min_eq_left hst]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hts), min_eq_right hts]; ring
  have hmax : min s t + max s t = s + t := min_add_max s t
  split_ifs with h1 h2
  · have heq : s + t = 1 := by linarith [h1.1, h2]
    linarith [habs_sq, habs_min]
  · linarith [habs_sq, habs_min, hmax]
  · linarith [habs_sq, habs_min]
  · exfalso
    exact h1 ⟨by linarith, by linarith [hs.2, ht.2]⟩

private theorem continuous_dirichletGreen_right (s : ℝ) :
    Continuous (fun t ↦ dirichletGreen s t) := by
  simp only [dirichletGreen_apply]
  exact (continuous_const.min continuous_id).sub (continuous_const.mul continuous_id)

private theorem continuous_mixedGreen_right (s : ℝ) :
    Continuous (fun t ↦ mixedGreen s t) := by
  simp only [mixedGreen_apply]
  exact continuous_const.min continuous_id

private theorem integral_dirichletGreen_mul_laplaceOp_aux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesHomogeneousDirichlet f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, dirichletGreen s t * laplaceOp f t) = f s := by
  rcases (satisfiesHomogeneousDirichlet_iff f).mp hbc with ⟨hf0, hf1⟩
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have heq1 : EqOn (fun t ↦ (0 * t ^ 2 + (1 - s) * t + 0) * laplaceOp f t)
      (fun t ↦ dirichletGreen s t * laplaceOp f t) (uIcc 0 s) := fun t ht ↦ by
    rw [uIcc_of_le hs.1] at ht
    simp only [dirichletGreen_apply, min_eq_right ht.2]
    ring
  have heq2 : EqOn (fun t ↦ (0 * t ^ 2 + (-s) * t + s) * laplaceOp f t)
      (fun t ↦ dirichletGreen s t * laplaceOp f t) (uIcc s 1) := fun t ht ↦ by
    rw [uIcc_of_le hs.2] at ht
    simp only [dirichletGreen_apply, min_eq_left ht.1]
    ring
  have hG_cont : Continuous (fun t ↦ dirichletGreen s t * laplaceOp f t) :=
    Continuous.mul (continuous_dirichletGreen_right s) hcont_L
  rw [← integral_add_adjacent_intervals (hG_cont.intervalIntegrable (μ := volume) 0 s)
    (hG_cont.intervalIntegrable (μ := volume) s 1),
    ← integral_congr heq1, ← integral_congr heq2,
    integral_quad_mul_laplaceOp hf, integral_quad_mul_laplaceOp hf, hf0, hf1]
  ring

/-- **Example 2.14** (`1note.tex:485-500`): `oddGreen` is the Green's function for the Laplace
operator $-\partial_t^2$ on the subspace of reflection-odd $\mathcal{C}^2$ functions
($f(t) = -f(1 - t)$ on $[0, 1]$) satisfying homogeneous Dirichlet boundary conditions
$f(0) = f(1) = 0$. -/
theorem isGreenFunctionOn_oddGreen :
    IsGreenFunctionOn oddGreen
      {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ IsOddAboutHalf f ∧ SatisfiesHomogeneousDirichlet f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ oddGreen_comm s t, ?_⟩
  rintro f ⟨hf, hodd, hbc⟩ s hs
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsym : ∀ t, dirichletGreen s (1 - t) = dirichletGreen (1 - s) t := fun t ↦ by
    simp only [dirichletGreen_apply]
    rcases le_total s (1 - t) with hle | hge
    · rw [min_eq_left hle, min_eq_right (by linarith : t ≤ 1 - s)]; ring
    · rw [min_eq_right hge, min_eq_left (by linarith : 1 - s ≤ t)]; ring
  have hcongr : EqOn (fun t ↦ oddGreen s t * laplaceOp f t)
      (fun t ↦ (1 / 2 : ℝ) *
        (dirichletGreen s t * laplaceOp f t -
          dirichletGreen (1 - s) t * laplaceOp f t)) (uIcc 0 1) := fun t _ ↦ by
    dsimp
    rw [oddGreen_eq_half_sub_dirichletGreen s t, hsym t]
    ring
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have hint1 : IntervalIntegrable (fun t ↦ dirichletGreen s t * laplaceOp f t) volume 0 1 :=
    (Continuous.mul (continuous_dirichletGreen_right s) hcont_L).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ dirichletGreen (1 - s) t * laplaceOp f t) volume 0 1 :=
    (Continuous.mul (continuous_dirichletGreen_right (1 - s)) hcont_L).intervalIntegrable 0 1
  rw [integral_congr hcongr, intervalIntegral.integral_const_mul, integral_sub hint1 hint2,
    integral_dirichletGreen_mul_laplaceOp_aux hf hbc hs,
    integral_dirichletGreen_mul_laplaceOp_aux hf hbc hs',
    (isOddAboutHalf_iff f).mp hodd s hs]
  ring

/-- **Example 2.15** (`1note.tex:514`): for $s \in [0, 1]$, the integral of the mixed-boundary
Green's function $\mathcal{G}(s, t) = \min(s, t)$ over $t \in [0, 1]$ equals
$-\frac{s^2 - 2s}{2}$. -/
theorem integral_mixedGreen {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, mixedGreen s t) = -(s ^ 2 - 2 * s) / 2 := by
  have heq1 : EqOn (fun t : ℝ ↦ t) (fun t ↦ mixedGreen s t) (uIcc 0 s) := fun t ht ↦ by
    rw [uIcc_of_le hs.1] at ht; simp [mixedGreen_apply, min_eq_right ht.2]
  have heq2 : EqOn (fun _ : ℝ ↦ s) (fun t ↦ mixedGreen s t) (uIcc s 1) := fun t ht ↦ by
    rw [uIcc_of_le hs.2] at ht; simp [mixedGreen_apply, min_eq_left ht.1]
  have h1 : (∫ t in (0 : ℝ)..s, t) = s ^ 2 / 2 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    have hF : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt F t t := fun t _ ↦
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF (continuous_id.intervalIntegrable 0 s)]
    dsimp [F]
    ring
  rw [← integral_add_adjacent_intervals
    ((continuous_mixedGreen_right s).intervalIntegrable (μ := volume) 0 s)
    ((continuous_mixedGreen_right s).intervalIntegrable (μ := volume) s 1),
    ← integral_congr heq1, ← integral_congr heq2,
    h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Example 2.15** (`1note.tex:516-526`): for $s \in [0, 1]$, the mixed-boundary zero-mean
Green's function $\mathcal{G}(s, t) = \min(s, t) - \frac{3}{4}(s^2 - 2s)(t^2 - 2t)$ has zero
integral over $t \in [0, 1]$. -/
theorem integral_mixedZeroMeanGreen {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, mixedZeroMeanGreen s t) = 0 := by
  have hint1 : IntervalIntegrable (fun t ↦ mixedGreen s t) volume 0 1 :=
    (continuous_mixedGreen_right s).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ (3 / 4 : ℝ) * (s ^ 2 - 2 * s) * (t ^ 2 - 2 * t)) volume 0 1 :=
    (continuous_const.mul ((continuous_pow 2).sub
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hq : (∫ t in (0 : ℝ)..1, t ^ 2 - 2 * t) = -2 / 3 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - t ^ 2
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (t ^ 2 - 2 * t) t := fun t _ ↦
      (((hasDerivAt_pow 3 t).div_const 3).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF
      (((continuous_pow 2).sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hdef : (fun t ↦ mixedZeroMeanGreen s t) =
      fun t ↦ mixedGreen s t - (3 / 4 : ℝ) * (s ^ 2 - 2 * s) * (t ^ 2 - 2 * t) :=
    funext fun _ ↦ by simp [mixedZeroMeanGreen_apply, mixedGreen_apply]
  rw [hdef, integral_sub hint1 hint2, integral_mixedGreen hs,
    intervalIntegral.integral_const_mul, hq]
  ring

private theorem integral_mixedGreen_mul_laplaceOp_aux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesMixedBoundary f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, mixedGreen s t * laplaceOp f t) = f s := by
  rcases (satisfiesMixedBoundary_iff f).mp hbc with ⟨hf0, hdf1⟩
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have heq1 : EqOn (fun t ↦ (0 * t ^ 2 + 1 * t + 0) * laplaceOp f t)
      (fun t ↦ mixedGreen s t * laplaceOp f t) (uIcc 0 s) := fun t ht ↦ by
    rw [uIcc_of_le hs.1] at ht; simp only [mixedGreen_apply, min_eq_right ht.2]; ring
  have heq2 : EqOn (fun t ↦ (0 * t ^ 2 + 0 * t + s) * laplaceOp f t)
      (fun t ↦ mixedGreen s t * laplaceOp f t) (uIcc s 1) := fun t ht ↦ by
    rw [uIcc_of_le hs.2] at ht; simp only [mixedGreen_apply, min_eq_left ht.1]; ring
  have hG_cont : Continuous (fun t ↦ mixedGreen s t * laplaceOp f t) :=
    Continuous.mul (continuous_mixedGreen_right s) hcont_L
  rw [← integral_add_adjacent_intervals (hG_cont.intervalIntegrable (μ := volume) 0 s)
    (hG_cont.intervalIntegrable (μ := volume) s 1),
    ← integral_congr heq1, ← integral_congr heq2,
    integral_quad_mul_laplaceOp hf, integral_quad_mul_laplaceOp hf, hf0, hdf1]
  ring

/-- **Example 2.15** (`1note.tex:503-528`): `mixedZeroMeanGreen` is a Green's function for the
Laplace operator $-\partial_t^2$ on the subspace of $\mathcal{C}^2$ functions satisfying the mixed
boundary conditions $f(0) = f'(1) = 0$ and the zero-integral constraint
$\int_0^1 f(t)\,\mathrm{d}t = 0$. -/
theorem isGreenFunctionOn_mixedZeroMeanGreen :
    IsGreenFunctionOn mixedZeroMeanGreen
      {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ SatisfiesMixedBoundary f ∧ HasZeroIntegralOnUnit f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ mixedZeroMeanGreen_comm s t, ?_⟩
  rintro f ⟨hf, hbc, hz⟩ s hs
  rcases (satisfiesMixedBoundary_iff f).mp hbc with ⟨hf0, hdf1⟩
  rw [hasZeroIntegralOnUnit_iff] at hz
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have hint1 : IntervalIntegrable (fun t ↦ mixedGreen s t * laplaceOp f t) volume 0 1 :=
    (Continuous.mul (continuous_mixedGreen_right s) hcont_L).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ ((3 / 4 : ℝ) * (s ^ 2 - 2 * s) * t ^ 2 +
        (-(3 / 2 : ℝ) * (s ^ 2 - 2 * s)) * t + 0) * laplaceOp f t) volume 0 1 :=
    ((((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).mul
        hcont_L).intervalIntegrable 0 1
  have hdef : (fun t ↦ mixedZeroMeanGreen s t * laplaceOp f t) =
      fun t ↦ mixedGreen s t * laplaceOp f t -
        ((3 / 4 : ℝ) * (s ^ 2 - 2 * s) * t ^ 2 +
          (-(3 / 2 : ℝ) * (s ^ 2 - 2 * s)) * t + 0) * laplaceOp f t :=
    funext fun _ ↦ by simp only [mixedZeroMeanGreen_apply, mixedGreen_apply]; ring
  rw [hdef, integral_sub hint1 hint2, integral_mixedGreen_mul_laplaceOp_aux hf hbc hs,
    integral_quad_mul_laplaceOp hf, hf0, hdf1, hz]
  ring

/-- **Example 2.16** (`1note.tex:542`): for $s \in [0, 1]$, the integral of the Dirichlet Green's
function $\mathcal{G}(s, t) = \min(s, t) - s t$ over $t \in [0, 1]$ equals
$\frac{1}{2}(1 - s)s$. -/
theorem integral_dirichletGreen {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, dirichletGreen s t) = (1 / 2 : ℝ) * (1 - s) * s := by
  have hint1 : IntervalIntegrable (fun t ↦ mixedGreen s t) volume 0 1 :=
    (continuous_mixedGreen_right s).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ s * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have h1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F t t := fun t _ ↦
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF (continuous_id.intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hdef : (fun t ↦ dirichletGreen s t) = fun t ↦ mixedGreen s t - s * t :=
    funext fun _ ↦ by simp [dirichletGreen_apply, mixedGreen_apply]
  rw [hdef, integral_sub hint1 hint2, integral_mixedGreen hs,
    intervalIntegral.integral_const_mul, h1]
  ring

/-- **Example 2.16, Eq. (19)** (`1note.tex:542-554`): for $s \in [0, 1]$, the
Dirichlet zero-mean Green's function
$\mathcal{G}(s, t) = \min(s, t) - s t - 3(1 - s)s(1 - t)t$ has zero integral over
$t \in [0, 1]$. -/
theorem integral_dirichletZeroMeanGreen {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, dirichletZeroMeanGreen s t) = 0 := by
  have hint1 : IntervalIntegrable (fun t ↦ dirichletGreen s t) volume 0 1 :=
    (continuous_dirichletGreen_right s).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ 3 * (1 - s) * s * ((1 - t) * t)) volume 0 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul
      continuous_id)).intervalIntegrable 0 1
  have hq : (∫ t in (0 : ℝ)..1, (1 - t) * t) = 1 / 6 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t ^ 3 / 3
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * t) t := fun t _ ↦
      (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv
        (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hdef : (fun t ↦ dirichletZeroMeanGreen s t) =
      fun t ↦ dirichletGreen s t - 3 * (1 - s) * s * ((1 - t) * t) :=
    funext fun _ ↦ by simp only [dirichletZeroMeanGreen_apply, dirichletGreen_apply]; ring
  rw [hdef, integral_sub hint1 hint2, integral_dirichletGreen hs,
    intervalIntegral.integral_const_mul, hq]
  ring

/-- **Example 2.16, Eq. (19)** (`1note.tex:531-557`): `dirichletZeroMeanGreen`
is a Green's function for the Laplace operator $-\partial_t^2$ on the subspace of $\mathcal{C}^2$
functions satisfying homogeneous Dirichlet boundary conditions $f(0) = f(1) = 0$ and the
zero-integral constraint $\int_0^1 f(t)\,\mathrm{d}t = 0$. -/
theorem isGreenFunctionOn_dirichletZeroMeanGreen :
    IsGreenFunctionOn dirichletZeroMeanGreen
      {f : ℝ → ℝ |
        ContDiff ℝ 2 f ∧ SatisfiesHomogeneousDirichlet f ∧ HasZeroIntegralOnUnit f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ dirichletZeroMeanGreen_comm s t, ?_⟩
  rintro f ⟨hf, hbc, hz⟩ s hs
  rcases (satisfiesHomogeneousDirichlet_iff f).mp hbc with ⟨hf0, hf1⟩
  rw [hasZeroIntegralOnUnit_iff] at hz
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]; exact hf.deriv'.continuous_deriv_one.neg
  have hint1 : IntervalIntegrable (fun t ↦ dirichletGreen s t * laplaceOp f t) volume 0 1 :=
    (Continuous.mul (continuous_dirichletGreen_right s) hcont_L).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ ((-3 * (1 - s) * s) * t ^ 2 + (3 * (1 - s) * s) * t + 0) *
        laplaceOp f t) volume 0 1 :=
    ((((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).add continuous_const).mul
        hcont_L).intervalIntegrable 0 1
  have hdef : (fun t ↦ dirichletZeroMeanGreen s t * laplaceOp f t) =
      fun t ↦ dirichletGreen s t * laplaceOp f t -
        ((-3 * (1 - s) * s) * t ^ 2 + (3 * (1 - s) * s) * t + 0) * laplaceOp f t :=
    funext fun _ ↦ by simp only [dirichletZeroMeanGreen_apply, dirichletGreen_apply]; ring
  rw [hdef, integral_sub hint1 hint2, integral_dirichletGreen_mul_laplaceOp_aux hf hbc hs,
    integral_quad_mul_laplaceOp hf, hf0, hf1, hz]
  ring

private theorem eq_const_on_Icc_of_deriv_eq_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g t = g 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht0
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans_le ht.2⟩)
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht0.ne'
    have hsub : g t - g 0 = 0 := by
      have := (eq_div_iff hne).mp hslope
      linarith
    linarith

private theorem laplaceOp_eq_neg_iteratedDeriv_two (f : ℝ → ℝ) (t : ℝ) :
    laplaceOp f t = -iteratedDeriv 2 f t := by
  rw [laplaceOp_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- **Example 2.17** (`1note.tex:560-562`): any $\mathcal{C}^3$ function $f$ satisfying
$f'''(t) = 0$ on $[0, 1]$ coincides on $[0, 1]$ with a quadratic polynomial
$c_2 t^2 + c_1 t + c_0$, with $f'(t) = 2 c_2 t + c_1$ and $(-\partial_t^2 f)(t) = -2 c_2$ on
$[0, 1]$. -/
theorem eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (h3 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 3 f t = 0) :
    ∃ c₂ c₁ c₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      f t = c₂ * t ^ 2 + c₁ * t + c₀ ∧
        deriv f t = 2 * c₂ * t + c₁ ∧
        laplaceOp f t = -(2 * c₂) := by
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 f t = iteratedDeriv 2 f 0 := by
    refine fun t ht ↦ eq_const_on_Icc_of_deriv_eq_zero
      (hf.continuous_iteratedDeriv 2 (by norm_num)).continuousOn (fun x hx ↦ ?_) ht
    have hdiff := (hf.differentiable_iteratedDeriv 2 (by norm_num)) x
    have hder : deriv (iteratedDeriv 2 f) x = 0 := by
      rw [← iteratedDeriv_succ]; exact h3 x (Ioo_subset_Icc_self hx)
    exact hder ▸ hdiff.hasDerivAt
  let c₂ : ℝ := iteratedDeriv 2 f 0 / 2
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t = 2 * c₂ * t + deriv f 0 := by
    let g₁ : ℝ → ℝ := fun t ↦ deriv f t - 2 * c₂ * t
    have hg₁_cont : Continuous g₁ :=
      (hf.continuous_iteratedDeriv 1 (by norm_num) |>.congr fun x ↦ by
        rw [iteratedDeriv_one]).sub (continuous_const.mul continuous_id)
    have hg₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g₁ 0 t := fun t ht ↦ by
      have hdiff1 : DifferentiableAt ℝ (deriv f) t := by
        simpa only [iteratedDeriv_one] using (hf.differentiable_iteratedDeriv 1 (by norm_num)) t
      have hder1 : deriv (deriv f) t = 2 * c₂ := by
        rw [show deriv (deriv f) t = iteratedDeriv 2 f t by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
        rw [hd2 t (Ioo_subset_Icc_self ht)]
        dsimp [c₂]; ring
      have ha : HasDerivAt (fun x : ℝ ↦ 2 * c₂ * x) (2 * c₂) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c₂)
      exact ((hder1 ▸ hdiff1.hasDerivAt).sub ha).congr_deriv (by ring)
    intro t ht
    have heq := eq_const_on_Icc_of_deriv_eq_zero hg₁_cont.continuousOn hg₁_deriv ht
    dsimp [g₁] at heq
    linarith
  let c₁ : ℝ := deriv f 0
  let c₀ : ℝ := f 0
  have hf0 : ∀ t ∈ Icc (0 : ℝ) 1, f t = c₂ * t ^ 2 + c₁ * t + c₀ := by
    let g₀ : ℝ → ℝ := fun t ↦ f t - (c₂ * t ^ 2 + c₁ * t)
    have hg₀_cont : Continuous g₀ :=
      hf.continuous.sub ((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul continuous_id))
    have hg₀_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g₀ 0 t := fun t ht ↦ by
      have hdiff0 : DifferentiableAt ℝ f t :=
        (hf.differentiable (by norm_num)) t
      have hder0 : deriv f t = 2 * c₂ * t + c₁ := hd1 t (Ioo_subset_Icc_self ht)
      have hp2 : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ 2) (2 * c₂ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul c₂).congr_deriv (by ring)
      have hp1 : HasDerivAt (fun x : ℝ ↦ c₁ * x) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁
      exact ((hder0 ▸ hdiff0.hasDerivAt).sub (hp2.add hp1)).congr_deriv (by ring)
    intro t ht
    have heq := eq_const_on_Icc_of_deriv_eq_zero hg₀_cont.continuousOn hg₀_deriv ht
    dsimp [g₀, c₀] at heq
    linarith
  refine ⟨c₂, c₁, c₀, fun t ht ↦ ⟨hf0 t ht, hd1 t ht, ?_⟩⟩
  rw [laplaceOp_eq_neg_iteratedDeriv_two, hd2 t ht]
  dsimp [c₂]
  ring

/-- **Exercise 5** (`1note.tex:908`): any $\mathcal{C}^4$ function $f$ satisfying $f^{(4)}(t) = 0$
on $[0, 1]$ coincides on $[0, 1]$ with a cubic polynomial
$c_3 t^3 + c_2 t^2 + c_1 t + c_0$, with $f'(t) = 3 c_3 t^2 + 2 c_2 t + c_1$ and
$(-\partial_t^2 f)(t) = -(6 c_3 t + 2 c_2)$ on $[0, 1]$. -/
theorem eq_cubic_on_unit_of_iteratedDeriv_four_eq_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (h4 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 4 f t = 0) :
    ∃ c₃ c₂ c₁ c₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      f t = c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ ∧
        deriv f t = 3 * c₃ * t ^ 2 + 2 * c₂ * t + c₁ ∧
        laplaceOp f t = -(6 * c₃ * t + 2 * c₂) := by
  have hd3 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 3 f t = iteratedDeriv 3 f 0 := by
    refine fun t ht ↦ eq_const_on_Icc_of_deriv_eq_zero
      (hf.continuous_iteratedDeriv 3 (by norm_num)).continuousOn (fun x hx ↦ ?_) ht
    have hdiff := (hf.differentiable_iteratedDeriv 3 (by norm_num)) x
    have hder : deriv (iteratedDeriv 3 f) x = 0 := by
      rw [← iteratedDeriv_succ]; exact h4 x (Ioo_subset_Icc_self hx)
    exact hder ▸ hdiff.hasDerivAt
  let c₃ : ℝ := iteratedDeriv 3 f 0 / 6
  let c₂ : ℝ := iteratedDeriv 2 f 0 / 2
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 f t = 6 * c₃ * t + 2 * c₂ := by
    let g₂ : ℝ → ℝ := fun t ↦ iteratedDeriv 2 f t - 6 * c₃ * t
    have hg₂_cont : Continuous g₂ :=
      (hf.continuous_iteratedDeriv 2 (by norm_num)).sub (continuous_const.mul continuous_id)
    have hg₂_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g₂ 0 t := fun t ht ↦ by
      have hdiff2 := (hf.differentiable_iteratedDeriv 2 (by norm_num)) t
      have hder2 : deriv (iteratedDeriv 2 f) t = 6 * c₃ := by
        rw [← iteratedDeriv_succ, hd3 t (Ioo_subset_Icc_self ht)]
        dsimp [c₃]; ring
      have ha : HasDerivAt (fun x : ℝ ↦ 6 * c₃ * x) (6 * c₃) t := by
        simpa using (hasDerivAt_id t).const_mul (6 * c₃)
      exact ((hder2 ▸ hdiff2.hasDerivAt).sub ha).congr_deriv (by ring)
    intro t ht
    have heq := eq_const_on_Icc_of_deriv_eq_zero hg₂_cont.continuousOn hg₂_deriv ht
    have hc₂ : iteratedDeriv 2 f 0 = 2 * c₂ := by dsimp [c₂]; ring
    dsimp [g₂] at heq
    linarith
  let c₁ : ℝ := deriv f 0
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t = 3 * c₃ * t ^ 2 + 2 * c₂ * t + c₁ := by
    let g₁ : ℝ → ℝ := fun t ↦ deriv f t - (3 * c₃ * t ^ 2 + 2 * c₂ * t)
    have hg₁_cont : Continuous g₁ :=
      (hf.continuous_iteratedDeriv 1 (by norm_num) |>.congr fun x ↦ by
        rw [iteratedDeriv_one]).sub
        ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
    have hg₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g₁ 0 t := fun t ht ↦ by
      have hdiff1 : DifferentiableAt ℝ (deriv f) t := by
        simpa only [iteratedDeriv_one] using (hf.differentiable_iteratedDeriv 1 (by norm_num)) t
      have hder1 : deriv (deriv f) t = 6 * c₃ * t + 2 * c₂ := by
        rw [show deriv (deriv f) t = iteratedDeriv 2 f t by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
        exact hd2 t (Ioo_subset_Icc_self ht)
      have hp2 : HasDerivAt (fun x : ℝ ↦ 3 * c₃ * x ^ 2) (6 * c₃ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (3 * c₃)).congr_deriv (by ring)
      have hp1 : HasDerivAt (fun x : ℝ ↦ 2 * c₂ * x) (2 * c₂) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * c₂)
      exact ((hder1 ▸ hdiff1.hasDerivAt).sub (hp2.add hp1)).congr_deriv (by ring)
    intro t ht
    have heq := eq_const_on_Icc_of_deriv_eq_zero hg₁_cont.continuousOn hg₁_deriv ht
    dsimp [g₁, c₁] at heq
    linarith
  let c₀ : ℝ := f 0
  have hf0 : ∀ t ∈ Icc (0 : ℝ) 1, f t = c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀ := by
    let g₀ : ℝ → ℝ := fun t ↦ f t - (c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t)
    have hg₀_cont : Continuous g₀ :=
      hf.continuous.sub (((continuous_const.mul (continuous_pow 3)).add
        (continuous_const.mul (continuous_pow 2))).add (continuous_const.mul continuous_id))
    have hg₀_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g₀ 0 t := fun t ht ↦ by
      have hdiff0 : DifferentiableAt ℝ f t := (hf.differentiable (by norm_num)) t
      have hder0 : deriv f t = 3 * c₃ * t ^ 2 + 2 * c₂ * t + c₁ :=
        hd1 t (Ioo_subset_Icc_self ht)
      have hp3 : HasDerivAt (fun x : ℝ ↦ c₃ * x ^ 3) (3 * c₃ * t ^ 2) t :=
        ((hasDerivAt_pow 3 t).const_mul c₃).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ 2) (2 * c₂ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul c₂).congr_deriv (by ring)
      have hp1 : HasDerivAt (fun x : ℝ ↦ c₁ * x) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁
      exact ((hder0 ▸ hdiff0.hasDerivAt).sub ((hp3.add hp2).add hp1)).congr_deriv (by ring)
    intro t ht
    have heq := eq_const_on_Icc_of_deriv_eq_zero hg₀_cont.continuousOn hg₀_deriv ht
    dsimp [g₀, c₀] at heq
    linarith
  refine ⟨c₃, c₂, c₁, c₀, fun t ht ↦ ⟨hf0 t ht, hd1 t ht, ?_⟩⟩
  rw [laplaceOp_eq_neg_iteratedDeriv_two, hd2 t ht]

/-- **Example 2.17** (`1note.tex:561-563`): a quadratic polynomial
$f(t) = c_2 t^2 + c_1 t + c_0$ satisfies the mixed boundary conditions $f(0) = f'(1) = 0$ if and
only if $f(t) = c_2 (t - 2) t$. -/
theorem quadratic_satisfiesMixedBoundary_iff (c₂ c₁ c₀ : ℝ) :
    SatisfiesMixedBoundary (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) ↔
      (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) = fun t ↦ c₂ * (t - 2) * t := by
  have hd : ∀ t, deriv (fun x ↦ c₂ * x ^ 2 + c₁ * x + c₀) t = 2 * c₂ * t + c₁ := fun t ↦ by
    have hp2 : HasDerivAt (fun x : ℝ ↦ c₂ * x ^ 2) (c₂ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul c₂
    have hp1 : HasDerivAt (fun x : ℝ ↦ c₁ * x) c₁ t := by
      simpa using (hasDerivAt_id t).const_mul c₁
    exact (((hp2.add hp1).add_const c₀).congr_deriv (by ring)).deriv
  rw [satisfiesMixedBoundary_iff, hd 1]
  constructor
  · rintro ⟨h0, h1⟩
    have hc₀ : c₀ = 0 := by linarith
    have hc₁ : c₁ = -2 * c₂ := by linarith
    ext t
    rw [hc₀, hc₁]
    ring
  · intro heq
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    exact ⟨by linarith, by linarith⟩

/-- **Example 2.17** (`1note.tex:575-579`): for all $s \in \mathbb{R}$,
the integral of `polyMotionGreen s t` $= \frac{3}{4}(s - 2)s(t - 2)t$ over $t \in [0, 1]$ equals
$-\frac{1}{2}(s - 2)s$. -/
theorem integral_polyMotionGreen (s : ℝ) :
    (∫ t in (0 : ℝ)..1, polyMotionGreen s t) = -(1 / 2 : ℝ) * (s - 2) * s := by
  have hq : (∫ t in (0 : ℝ)..1, (t - 2) * t) = -2 / 3 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - t ^ 2
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((t - 2) * t) t := fun t _ ↦
      (((hasDerivAt_pow 3 t).div_const 3).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF
      (((continuous_id.sub continuous_const).mul continuous_id).intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hdef : (fun t ↦ polyMotionGreen s t) =
      fun t ↦ ((3 / 4 : ℝ) * (s - 2) * s) * ((t - 2) * t) :=
    funext fun _ ↦ by simp only [polyMotionGreen_apply]; ring
  rw [hdef, intervalIntegral.integral_const_mul, hq]
  ring

/-- **Example 2.17** (`1note.tex:560-581`): `polyMotionGreen` is the
Green's function for the Laplace operator $-\partial_t^2$ on the subspace
$\mathscr{H} = \{f \in \mathcal{C}^3 : f'''(t) = 0 \text{ on } [0, 1],\; f(0) = f'(1) = 0\}$
of second-order polynomials satisfying mixed boundary conditions. -/
theorem isGreenFunctionOn_polyMotionGreen :
    IsGreenFunctionOn polyMotionGreen
      {f : ℝ → ℝ |
        ContDiff ℝ 3 f ∧ (∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 3 f t = 0) ∧
          SatisfiesMixedBoundary f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ polyMotionGreen_comm s t, ?_⟩
  rintro f ⟨hf, h3, hbc⟩ s hs
  obtain ⟨c₂, c₁, c₀, hquad⟩ := eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero hf h3
  rw [satisfiesMixedBoundary_iff] at hbc
  have hf0 : c₀ = 0 := by
    have := (hquad 0 ⟨le_rfl, zero_le_one⟩).1
    linarith [hbc.1]
  have hd1 : c₁ = -2 * c₂ := by
    have := (hquad 1 ⟨zero_le_one, le_rfl⟩).2.1
    linarith [hbc.2]
  have hcongr : EqOn (fun t ↦ polyMotionGreen s t * laplaceOp f t)
      (fun t ↦ (-(2 * c₂)) * polyMotionGreen s t) (uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [(hquad t ht).2.2]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_polyMotionGreen, (hquad s hs).1, hf0, hd1]
  ring

/-- **Example 2.18** (`1note.tex:584-587`): a quadratic polynomial $f(t) = c_2 t^2 + c_1 t + c_0$
satisfies homogeneous Dirichlet boundary conditions $f(0) = f(1) = 0$ if and only if
$f(t) = c_2 (t - 1) t$. -/
theorem quadratic_satisfiesHomogeneousDirichlet_iff (c₂ c₁ c₀ : ℝ) :
    SatisfiesHomogeneousDirichlet (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) ↔
      (fun t ↦ c₂ * t ^ 2 + c₁ * t + c₀) = fun t ↦ c₂ * (t - 1) * t := by
  rw [satisfiesHomogeneousDirichlet_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hc₀ : c₀ = 0 := by linarith
    have hc₁ : c₁ = -c₂ := by linarith
    ext t
    rw [hc₀, hc₁]
    ring
  · intro heq
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    exact ⟨by linarith, by linarith⟩

/-- **Example 2.18** (`1note.tex:603-607`): for all $s \in \mathbb{R}$, the integral of
`polyBridgeGreen s t` $= 3 s(1 - s)t(1 - t)$ over $t \in [0, 1]$ equals $-\frac{1}{2}(s - 1)s$. -/
theorem integral_polyBridgeGreen (s : ℝ) :
    (∫ t in (0 : ℝ)..1, polyBridgeGreen s t) = -(1 / 2 : ℝ) * (s - 1) * s := by
  have hq : (∫ t in (0 : ℝ)..1, t * (1 - t)) = 1 / 6 := by
    let F : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t ^ 3 / 3
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (t * (1 - t)) t := fun t _ ↦
      (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv
        (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1)]
    dsimp [F]
    ring
  have hdef : (fun t ↦ polyBridgeGreen s t) =
      fun t ↦ (3 * s * (1 - s)) * (t * (1 - t)) :=
    funext fun _ ↦ by simp only [polyBridgeGreen_apply]; ring
  rw [hdef, intervalIntegral.integral_const_mul, hq]
  ring

/-- **Example 2.18** (`1note.tex:584-609`): `polyBridgeGreen` is the Green's function for the
Laplace operator $-\partial_t^2$ on the subspace
$\mathscr{H} = \{f \in \mathcal{C}^3 : f'''(t) = 0 \text{ on } [0, 1],\; f(0) = f(1) = 0\}$
of second-order polynomial bridges satisfying homogeneous Dirichlet boundary conditions. -/
theorem isGreenFunctionOn_polyBridgeGreen :
    IsGreenFunctionOn polyBridgeGreen
      {f : ℝ → ℝ |
        ContDiff ℝ 3 f ∧ (∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 3 f t = 0) ∧
          SatisfiesHomogeneousDirichlet f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ polyBridgeGreen_comm s t, ?_⟩
  rintro f ⟨hf, h3, hbc⟩ s hs
  obtain ⟨c₂, c₁, c₀, hquad⟩ := eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero hf h3
  rw [satisfiesHomogeneousDirichlet_iff] at hbc
  have hf0 : c₀ = 0 := by
    have := (hquad 0 ⟨le_rfl, zero_le_one⟩).1
    linarith [hbc.1]
  have hf1 : c₁ = -c₂ := by
    have := (hquad 1 ⟨zero_le_one, le_rfl⟩).1
    linarith [hbc.2]
  have hcongr : EqOn (fun t ↦ polyBridgeGreen s t * laplaceOp f t)
      (fun t ↦ (-(2 * c₂)) * polyBridgeGreen s t) (uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [(hquad t ht).2.2]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_polyBridgeGreen, (hquad s hs).1, hf0, hf1]
  ring

/-- **Exercise 5** (`1note.tex:908`): a cubic polynomial $f(t) = c_3 t^3 + c_2 t^2 + c_1 t + c_0$
($f^{(4)}(t) = 0$) satisfies homogeneous Dirichlet boundary conditions $f(0) = f(1) = 0$ if and
only if it lies in the two-dimensional span
$f(t) = a t(1 - t) + b t(1 - t)(2t - 1)$. -/
theorem cubic_satisfiesHomogeneousDirichlet_iff (c₃ c₂ c₁ c₀ : ℝ) :
    SatisfiesHomogeneousDirichlet (fun t ↦ c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) ↔
      ∃ a b : ℝ,
        (fun t ↦ c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) =
          fun t ↦ a * t * (1 - t) + b * t * (1 - t) * (2 * t - 1) := by
  rw [satisfiesHomogeneousDirichlet_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hc₀ : c₀ = 0 := by linarith
    have hc₁ : c₁ = -c₃ - c₂ := by linarith
    refine ⟨-(3 / 2 : ℝ) * c₃ - c₂, -c₃ / 2, ?_⟩
    ext t
    rw [hc₀, hc₁]
    ring
  · rintro ⟨a, b, heq⟩
    have h0 := congr_fun heq 0
    have h1 := congr_fun heq 1
    exact ⟨by linarith, by linarith⟩

/-- **Exercise 5** (`1note.tex:908`): `cubicBridgeGreen`
$\mathcal{G}(s, t) = 3 s(1 - s)t(1 - t) + 5 s(1 - s)(2s - 1)t(1 - t)(2t - 1)$ is the Green's
function for the Laplace operator $-\partial_t^2$ on the subspace
$\mathscr{H} = \{f \in \mathcal{C}^4 : f^{(4)}(t) = 0 \text{ on } [0, 1],\; f(0) = f(1) = 0\}$
of cubic polynomials vanishing at $0$ and $1$. -/
theorem isGreenFunctionOn_cubicBridgeGreen :
    IsGreenFunctionOn cubicBridgeGreen
      {f : ℝ → ℝ |
        ContDiff ℝ 4 f ∧ (∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 4 f t = 0) ∧
          SatisfiesHomogeneousDirichlet f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ cubicBridgeGreen_comm s t, ?_⟩
  rintro f ⟨hf, h4, hbc⟩ s hs
  obtain ⟨c₃, c₂, c₁, c₀, hcub⟩ := eq_cubic_on_unit_of_iteratedDeriv_four_eq_zero hf h4
  rw [satisfiesHomogeneousDirichlet_iff] at hbc
  have hc₀ : c₀ = 0 := by
    have := (hcub 0 ⟨le_rfl, zero_le_one⟩).1
    linarith [hbc.1]
  have hc₁ : c₁ = -c₃ - c₂ := by
    have := (hcub 1 ⟨zero_le_one, le_rfl⟩).1
    linarith [hbc.2]
  let a : ℝ := -(3 / 2 : ℝ) * c₃ - c₂
  let b : ℝ := -c₃ / 2
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, laplaceOp f t = 12 * b * t + (2 * a - 6 * b) := fun t ht ↦ by
    rw [(hcub t ht).2.2]
    dsimp [a, b]
    ring
  let A : ℝ := 3 * s * (1 - s)
  let B : ℝ := 5 * s * (1 - s) * (2 * s - 1)
  let c₄ : ℝ := -24 * B * b
  let d₃ : ℝ := -12 * A * b - 4 * B * a + 48 * B * b
  let d₂ : ℝ := 18 * A * b - 2 * A * a + 6 * B * a - 30 * B * b
  let d₁ : ℝ := 2 * A * a - 6 * A * b - 2 * B * a + 6 * B * b
  let F : ℝ → ℝ := fun t ↦
    c₄ * (t ^ 5 / 5) + d₃ * (t ^ 4 / 4) + d₂ * (t ^ 3 / 3) + d₁ * (t ^ 2 / 2)
  have hcongr : EqOn (fun t ↦ cubicBridgeGreen s t * laplaceOp f t)
      (fun t ↦ cubicBridgeGreen s t * (12 * b * t + (2 * a - 6 * b))) (uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [hL t ht]
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (cubicBridgeGreen s t * (12 * b * t + (2 * a - 6 * b))) t := fun t _ ↦ by
    have hp5 := ((hasDerivAt_pow 5 t).div_const 5).const_mul c₄
    have hp4 := ((hasDerivAt_pow 4 t).div_const 4).const_mul d₃
    have hp3 := ((hasDerivAt_pow 3 t).div_const 3).const_mul d₂
    have hp2 := ((hasDerivAt_pow 2 t).div_const 2).const_mul d₁
    refine (((hp5.add hp4).add hp3).add hp2).congr_deriv ?_
    rw [cubicBridgeGreen_apply]
    dsimp [c₄, d₃, d₂, d₁, A, B]
    ring
  have hint : IntervalIntegrable
      (fun t ↦ cubicBridgeGreen s t * (12 * b * t + (2 * a - 6 * b))) volume 0 1 := by
    have hG : Continuous (fun t ↦ cubicBridgeGreen s t) := by
      simp only [cubicBridgeGreen_def]; fun_prop
    exact (hG.mul
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr hcongr, integral_eq_sub_of_hasDerivAt hF hint]
  rw [(hcub s hs).1, hc₀, hc₁]
  dsimp [F, c₄, d₃, d₂, d₁, A, B, a, b]
  ring

end Papers.arxiv_2102_03306
