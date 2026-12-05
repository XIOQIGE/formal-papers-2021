module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2106_07603.MajorantSequences
public import Papers.arxiv_2106_07603.ScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Scalar Numerical Examples and Rescaling Analysis for the ASIS Method

This module formalizes, under standard Lean axioms, the scalar ASIS iteration and the scalar
numerical examples of Section 6 of Vicente F. Candela, *On the Adimensional Scale Invariant
Steffensen (ASIS) Method* (`arXiv:2106.07603`).

## Main declarations

* `Papers.arxiv_2106_07603.scalarNewtonIter`, `Papers.arxiv_2106_07603.scalarAsisDualIter`,
  `Papers.arxiv_2106_07603.scalarAsisIter`: scalar Newton, dual ASIS, and primal ASIS iterate
  sequences on `ℝ`, together with rescaling equivariance (`scalarNewtonIter_rescaledFun`,
  `scalarAsisDualIter_rescaledFun`, `scalarAsisIter_rescaledFun`) and primal step realization via
  `dampedSteffensenStep (-1)` (`scalarAsisIter_succ_eq_dampedSteffensenStep`).
* `Papers.arxiv_2106_07603.example1Fun`, `Papers.arxiv_2106_07603.example1KantThreshold`:
  the first scalar benchmark $f_1(x) = \exp(x - 1) - 1$, its Kantorovich threshold
  $1 - \log\left(\frac{1 + \sqrt{3}}{2}\right) \approx 0.6881$ (`example1_kantorovich_le_half_iff`,
  `example1KantThreshold_bounds`), adimensional form (`scalarAdimForm_example1Fun_zero`),
  majorization by `adimQuad` (`scalarAdimForm_example1Fun_le_adimQuad`), global convergence of
  Newton, classic Steffensen, and ASIS from $x_0 = 0$, and strict error ordering
  $|x_n^{\mathrm{ASIS}} - 1| < |x_n^{\mathrm{Newton}} - 1| < |x_n^{\mathrm{Steff}} - 1|$ for all
  $n \ge 1$.
* `Papers.arxiv_2106_07603.example2Fun`: the rescaled benchmark $f_2(x) = \exp(2x - 1) - 1 =
  f_1(2x)$, exact invariance of the adimensional form and error halving for Newton and ASIS, and
  scale breakdown of classic Steffensen (`scalarSteffensenIter_example2Fun_one_ne`,
  `one_half_lt_abs_scalarSteffensenIter_example2Fun_one_sub`).

## Source correspondence

* §5 & §6 introductory ASIS scalar recurrence: `scalarNewtonIter`, `scalarAsisDualIter`,
  `scalarAsisIter`, `scalarAsisDualIter_rescaledFun`, `scalarAsisIter_rescaledFun`.
* §6, Example 1 (`\label{sec6}`, lines 762–780): `example1Fun`,
  `example1KantThreshold`, `example1_kantorovich_le_half_iff`, `example1KantThreshold_bounds`,
  `scalarAdimForm_example1Fun_zero`, `scalarAsisIter_example1Fun_zero_eq`,
  `tendsto_scalarNewtonIter_example1Fun_zero`, `tendsto_scalarSteffensenIter_example1Fun_zero`,
  `tendsto_scalarAsisIter_example1Fun_zero`, `abs_scalarNewtonIter_example1Fun_lt_steffensen`,
  `abs_scalarAsisIter_example1Fun_lt_newton`.
* §6, Example 2 (lines 791–805): `example2Fun`, `example2Fun_eq_rescaledFun`,
  `scalarAdimForm_example2Fun_zero`, `scalarNewtonIter_example2Fun_zero`,
  `scalarAsisIter_example2Fun_zero`, `abs_scalarAsisIter_example2Fun_lt_newton`,
  `scalarSteffensenIter_example2Fun_one_ne`,
  `one_half_lt_abs_scalarSteffensenIter_example2Fun_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2106_07603

/-! ### 1. Scalar Newton and ASIS Iterate Sequences and Scale Equivariance -/

/-- Iterates `(scalarNewtonStep f)^[n] x₀` of the scalar Newton method starting from `x₀`. -/
noncomputable def scalarNewtonIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  fun n ↦ (scalarNewtonStep f)^[n] x₀

theorem scalarNewtonIter_def (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarNewtonIter f x₀ = fun n ↦ (scalarNewtonStep f)^[n] x₀ := rfl

@[grind =]
theorem scalarNewtonIter_apply (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter f x₀ n = (scalarNewtonStep f)^[n] x₀ := rfl

@[simp, grind =]
theorem scalarNewtonIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : scalarNewtonIter f x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem scalarNewtonIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter f x₀ (n + 1) = scalarNewtonStep f (scalarNewtonIter f x₀ n) :=
  Function.iterate_succ_apply' (scalarNewtonStep f) n x₀

/-- Dual adimensional iterates `s_n` of the scalar ASIS method, defined by running classic
Steffensen iteration from `0` on `scalarAdimForm f x₀`. -/
noncomputable def scalarAsisDualIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  scalarSteffensenIter (scalarAdimForm f x₀) 0

theorem scalarAsisDualIter_def (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarAsisDualIter f x₀ = scalarSteffensenIter (scalarAdimForm f x₀) 0 := rfl

@[grind =]
theorem scalarAsisDualIter_apply (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarAsisDualIter f x₀ n = scalarSteffensenIter (scalarAdimForm f x₀) 0 n := rfl

@[simp, grind =]
theorem scalarAsisDualIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : scalarAsisDualIter f x₀ 0 = 0 := by
  rw [scalarAsisDualIter_apply, scalarSteffensenIter_apply, Function.iterate_zero_apply]

@[simp, grind =]
theorem scalarAsisDualIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarAsisDualIter f x₀ (n + 1) =
      scalarSteffensenStep (scalarAdimForm f x₀) (scalarAsisDualIter f x₀ n) := by
  rw [scalarAsisDualIter_apply, scalarAsisDualIter_apply, scalarSteffensenIter_apply,
    scalarSteffensenIter_apply, Function.iterate_succ_apply']

/-- Primal iterates `x_n = x₀ - (f x₀ / deriv f x₀) * s_n` of the scalar ASIS method. -/
noncomputable def scalarAsisIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  fun n ↦ x₀ - (f x₀ / deriv f x₀) * scalarAsisDualIter f x₀ n

theorem scalarAsisIter_def (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarAsisIter f x₀ = fun n ↦ x₀ - (f x₀ / deriv f x₀) * scalarAsisDualIter f x₀ n := rfl

@[grind =]
theorem scalarAsisIter_apply (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarAsisIter f x₀ n = x₀ - (f x₀ / deriv f x₀) * scalarAsisDualIter f x₀ n := rfl

@[simp, grind =]
theorem scalarAsisIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : scalarAsisIter f x₀ 0 = x₀ := by
  simp [scalarAsisIter_apply]

@[simp, grind =]
theorem scalarAsisIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarAsisIter f x₀ (n + 1) =
      x₀ - (f x₀ / deriv f x₀) *
        scalarSteffensenStep (scalarAdimForm f x₀) (scalarAsisDualIter f x₀ n) := by
  simp [scalarAsisIter_apply]

/-- Initial step of `scalarSteffensenIter`. -/
theorem scalarSteffensenIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : scalarSteffensenIter f x₀ 0 = x₀ := by
  rw [scalarSteffensenIter_apply, Function.iterate_zero_apply]

/-- One-step recurrence of `scalarSteffensenIter`. -/
theorem scalarSteffensenIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarSteffensenIter f x₀ (n + 1) =
      scalarSteffensenStep f (scalarSteffensenIter f x₀ n) := by
  rw [scalarSteffensenIter_apply, scalarSteffensenIter_apply, Function.iterate_succ_apply']

/-- Exact rescaling equivariance of `scalarNewtonIter` under `rescaledFun c k f`. -/
theorem scalarNewtonIter_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ)
    (n : ℕ) :
    scalarNewtonIter (rescaledFun c k f) (c * x₀) n = c * scalarNewtonIter f x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, scalarNewtonIter_succ, ih, scalarNewtonStep_rescaledFun hc hk]

/-- Exact scale invariance of the dual ASIS iterates `scalarAsisDualIter` under independent
domain and codomain rescalings. -/
theorem scalarAsisDualIter_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ)
    (n : ℕ) :
    scalarAsisDualIter (rescaledFun c k f) (c * x₀) n = scalarAsisDualIter f x₀ n := by
  rw [scalarAsisDualIter_apply, scalarAsisDualIter_apply,
    show scalarAdimForm (rescaledFun c k f) (c * x₀) = scalarAdimForm f x₀ from
      funext (scalarAdimForm_rescaledFun hc hk f x₀)]

/-- Exact rescaling equivariance of the primal ASIS iterates `scalarAsisIter` under independent
domain and codomain rescalings. -/
theorem scalarAsisIter_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x₀ : ℝ)
    (n : ℕ) :
    scalarAsisIter (rescaledFun c k f) (c * x₀) n = c * scalarAsisIter f x₀ n := by
  rw [scalarAsisIter_apply, scalarAsisIter_apply, scalarAsisDualIter_rescaledFun hc hk,
    rescaledFun_apply, deriv_rescaledFun_mul hc, mul_div_cancel_left₀ x₀ hc]
  by_cases hdf : deriv f x₀ = 0
  · simp [hdf]
  · field_simp

/-- In primal coordinates, each step of `scalarAsisIter` coincides with
`dampedSteffensenStep (-1) f x₀` whenever `f x₀ ≠ 0` and `deriv f x₀ ≠ 0`. -/
theorem scalarAsisIter_succ_eq_dampedSteffensenStep {f : ℝ → ℝ} {x₀ : ℝ} (hf₀ : f x₀ ≠ 0)
    (hdf₀ : deriv f x₀ ≠ 0) (n : ℕ) :
    scalarAsisIter f x₀ (n + 1) = dampedSteffensenStep (-1) f x₀ (scalarAsisIter f x₀ n) := by
  rw [scalarAsisIter_succ, scalarAsisIter_apply]
  set s := scalarAsisDualIter f x₀ n
  set x := x₀ - (f x₀ / deriv f x₀) * s
  rw [scalarSteffensenStep_apply, dampedSteffensenStep_apply]
  have hgs : scalarAdimForm f x₀ s = f x / f x₀ := by rw [scalarAdimForm_apply]
  by_cases hfx : f x = 0
  · rw [hgs, hfx]; simp [x]
  · have hgs_ne : scalarAdimForm f x₀ s ≠ 0 := by rw [hgs]; exact div_ne_zero hfx hf₀
    have hs_ne : s + scalarAdimForm f x₀ s ≠ s := by intro h; exact hgs_ne (by linarith)
    set y := x + (-1) * f x / deriv f x₀
    have hy_eq : x₀ - (f x₀ / deriv f x₀) * (s + scalarAdimForm f x₀ s) = y := by
      rw [hgs]; dsimp only [x, y]; field_simp [hf₀, hdf₀]; ring
    have hxy : x ≠ y := by
      intro h
      have hzero : (-1 * f x) / deriv f x₀ = 0 := by dsimp only [y] at h; linarith
      exact div_ne_zero (mul_ne_zero (by norm_num) hfx) hdf₀ hzero
    have hg_step : scalarAdimForm f x₀ (s + scalarAdimForm f x₀ s) = f y / f x₀ := by
      rw [scalarAdimForm_apply, hy_eq]
    have hg_dd : scalarDividedDiff (scalarAdimForm f x₀) (s + scalarAdimForm f x₀ s) s =
        (f y - f x) / f x := by
      rw [scalarDividedDiff_of_ne _ hs_ne, hg_step, hgs]
      field_simp [hf₀, hfx]; ring
    have hf_dd : scalarDividedDiff f x y = -deriv f x₀ * ((f y - f x) / f x) := by
      rw [scalarDividedDiff_of_ne f hxy, show y - x = -f x / deriv f x₀ by dsimp only [y]; ring]
      field_simp [hfx, hdf₀]
    rw [hg_dd, hf_dd, hgs]
    by_cases hfyx : f y - f x = 0
    · simp [hfyx, x]
    · dsimp only [x]; field_simp [hf₀, hdf₀, hfx, hfyx]; ring

/-- Iterate representation `scalarAsisIter f x₀ n = (dampedSteffensenStep (-1) f x₀)^[n] x₀`
whenever `f x₀ ≠ 0` and `deriv f x₀ ≠ 0`. -/
theorem scalarAsisIter_eq_iterate_dampedSteffensenStep {f : ℝ → ℝ} {x₀ : ℝ} (hf₀ : f x₀ ≠ 0)
    (hdf₀ : deriv f x₀ ≠ 0) (n : ℕ) :
    scalarAsisIter f x₀ n = (dampedSteffensenStep (-1) f x₀)^[n] x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarAsisIter_succ_eq_dampedSteffensenStep hf₀ hdf₀ n, ih, Function.iterate_succ_apply']

/-! ### 2. First Scalar Benchmark: $f_1(x) = \exp(x - 1) - 1$ -/

/-- The first scalar benchmark function $f_1(x) = \exp(x - 1) - 1$. -/
noncomputable def example1Fun (x : ℝ) : ℝ := Real.exp (x - 1) - 1

theorem example1Fun_def : example1Fun = fun x ↦ Real.exp (x - 1) - 1 := rfl

@[simp, grind =]
theorem example1Fun_apply (x : ℝ) : example1Fun x = Real.exp (x - 1) - 1 := rfl

/-- `HasDerivAt` certificate for `example1Fun` at `x`. -/
theorem hasDerivAt_example1Fun (x : ℝ) : HasDerivAt example1Fun (Real.exp (x - 1)) x := by
  rw [example1Fun_def]
  simpa using (((hasDerivAt_id x).sub_const (1 : ℝ)).exp).sub_const (1 : ℝ)

/-- Differentiability of `example1Fun` on `ℝ`. -/
theorem differentiable_example1Fun : Differentiable ℝ example1Fun :=
  fun x ↦ (hasDerivAt_example1Fun x).differentiableAt

/-- Continuity of `example1Fun` on `ℝ`. -/
theorem continuous_example1Fun : Continuous example1Fun := differentiable_example1Fun.continuous

@[simp, grind =]
theorem deriv_example1Fun (x : ℝ) : deriv example1Fun x = Real.exp (x - 1) :=
  (hasDerivAt_example1Fun x).deriv

@[simp, grind =]
theorem deriv_deriv_example1Fun (x : ℝ) : deriv (deriv example1Fun) x = Real.exp (x - 1) := by
  rw [funext deriv_example1Fun]
  have hd : HasDerivAt (fun z : ℝ ↦ Real.exp (z - 1)) (Real.exp (x - 1) * 1) x :=
    ((hasDerivAt_id x).sub_const (1 : ℝ)).exp
  rw [mul_one] at hd
  exact hd.deriv

/-- Unique real root characterization `example1Fun x = 0 ↔ x = 1`. -/
@[grind =]
theorem example1Fun_eq_zero_iff {x : ℝ} : example1Fun x = 0 ↔ x = 1 := by
  rw [example1Fun_apply, sub_eq_zero, Real.exp_eq_one_iff, sub_eq_zero]

/-- Sign characterization `example1Fun x < 0 ↔ x < 1`. -/
theorem example1Fun_neg_iff {x : ℝ} : example1Fun x < 0 ↔ x < 1 := by
  rw [example1Fun_apply, sub_lt_zero, Real.exp_lt_one_iff]; constructor <;> intro h <;> linarith

/-- Sign characterization `0 < example1Fun x ↔ 1 < x`. -/
theorem example1Fun_pos_iff {x : ℝ} : 0 < example1Fun x ↔ 1 < x := by
  rw [example1Fun_apply, sub_pos, Real.one_lt_exp_iff]; constructor <;> intro h <;> linarith

/-- Second-derivative bound `|deriv (deriv example1Fun) x| ≤ 1` (`K₂ = 1`) on `(-∞, 1]`. -/
theorem abs_deriv_deriv_example1Fun_le_one {x : ℝ} (hx : x ≤ 1) :
    |deriv (deriv example1Fun) x| ≤ 1 := by
  rw [deriv_deriv_example1Fun, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith

/-- Exact inverse-derivative parameter `(deriv example1Fun x₀)⁻¹ = Real.exp (1 - x₀)`. -/
theorem inv_deriv_example1Fun (x₀ : ℝ) : (deriv example1Fun x₀)⁻¹ = Real.exp (1 - x₀) := by
  rw [deriv_example1Fun, ← Real.exp_neg, neg_sub]

/-- Kantorovich initial-guess threshold $1 - \log\left(\frac{1 + \sqrt{3}}{2}\right)$ for
`example1Fun` on `(-∞, 1]`. -/
noncomputable def example1KantThreshold : ℝ := 1 - Real.log ((1 + Real.sqrt 3) / 2)

@[grind =]
theorem example1KantThreshold_def :
    example1KantThreshold = 1 - Real.log ((1 + Real.sqrt 3) / 2) := rfl

private lemma one_add_sqrt_three_div_two_pos : 0 < (1 + Real.sqrt 3) / 2 := by positivity

/-- Exact Kantorovich condition `K₂ * B(x₀) * η(x₀) ≤ 1 / 2` (`K₂ = 1`) on `x₀ ≤ 1`: holds if
and only if `example1KantThreshold ≤ x₀`. -/
theorem example1_kantorovich_le_half_iff {x₀ : ℝ} (hx₀ : x₀ ≤ 1) :
    (1 : ℝ) * Real.exp (1 - x₀) * |example1Fun x₀ / deriv example1Fun x₀| ≤ 1 / 2 ↔
      example1KantThreshold ≤ x₀ := by
  set t := Real.exp (1 - x₀)
  have ht_ge_one : 1 ≤ t := Real.one_le_exp (by linarith)
  have hratio : example1Fun x₀ / deriv example1Fun x₀ = 1 - t := by
    rw [example1Fun_apply, deriv_example1Fun, sub_div, div_self (Real.exp_pos _).ne', one_div,
      ← Real.exp_neg, neg_sub]
  have habs : |example1Fun x₀ / deriv example1Fun x₀| = t - 1 := by
    rw [hratio, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [one_mul, habs, example1KantThreshold_def]
  have hquad : t * (t - 1) ≤ 1 / 2 ↔ t ≤ (1 + Real.sqrt 3) / 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    constructor
    · intro h
      have hsq : (2 * t - 1) ^ 2 ≤ Real.sqrt 3 ^ 2 := by linarith
      have hle : 2 * t - 1 ≤ Real.sqrt 3 := by
        simpa [abs_of_nonneg (by linarith : 0 ≤ 2 * t - 1),
          abs_of_nonneg (Real.sqrt_nonneg 3)] using sq_le_sq.mp hsq
      linarith
    · intro h
      have hle : (2 * t - 1) ^ 2 ≤ Real.sqrt 3 ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  rw [hquad, ← Real.log_le_log_iff (Real.exp_pos _) one_add_sqrt_three_div_two_pos, Real.log_exp]
  constructor <;> intro h <;> linarith

private lemma one_add_add_half_sq_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  rw [show 3 = 0 + 1 + 1 + 1 from rfl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  linarith

private lemma exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hexp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := one_add_add_half_sq_le_exp hu
  have hpos : 0 < 1 + u + u ^ 2 / 2 := by positivity
  have hinv : (Real.exp u)⁻¹ ≤ (1 + u + u ^ 2 / 2)⁻¹ := inv_anti₀ hpos hexp
  rw [Real.exp_neg]
  refine hinv.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith [sq_nonneg u]

private lemma exp_lt_four_add_div_four_sub_sq {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    Real.exp u < ((4 + u) / (4 - u)) ^ 2 := by
  have hhalf : Real.exp (u / 2) < (2 + u / 2) / (2 - u / 2) :=
    Real.exp_lt_two_add_div_two_sub (by linarith) (by linarith)
  have heq : (2 + u / 2) / (2 - u / 2) = (4 + u) / (4 - u) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [heq] at hhalf
  have hexp2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp2]
  exact pow_lt_pow_left₀ hhalf (Real.exp_nonneg _) (by decide)

/-- Tight rational enclosure `688 / 1000 < example1KantThreshold ∧
example1KantThreshold < 689 / 1000` (matching $\approx 0.6881$). -/
theorem example1KantThreshold_bounds :
    688 / 1000 < example1KantThreshold ∧ example1KantThreshold < 689 / 1000 := by
  set r := (1 + Real.sqrt 3) / 2
  have hr_pos : 0 < r := one_add_sqrt_three_div_two_pos
  have hs3_gt : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173205 / 100000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_lt : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [example1KantThreshold_def]
    suffices hlog : Real.log r < 312 / 1000 by linarith
    rw [Real.log_lt_iff_lt_exp hr_pos]
    have hsum := Real.sum_le_exp_of_nonneg (x := (312 : ℝ) / 1000) (by norm_num) 5
    rw [show 5 = 0 + 1 + 1 + 1 + 1 + 1 from rfl] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hr_lt : r < 136603 / 100000 := by dsimp only [r]; linarith
    linarith
  · rw [example1KantThreshold_def]
    suffices hlog : 311 / 1000 < Real.log r by linarith
    rw [Real.lt_log_iff_exp_lt hr_pos]
    have hexp := exp_lt_four_add_div_four_sub_sq (u := (311 : ℝ) / 1000) (by norm_num) (by norm_num)
    have hnum : (((4 + (311 : ℝ) / 1000) / (4 - 311 / 1000)) ^ 2) < 273205 / 200000 := by norm_num
    have hr_gt : 273205 / 200000 < r := by dsimp only [r]; linarith
    linarith

/-- Rational enclosure `3 / 5 < example1KantThreshold ∧ example1KantThreshold < 7 / 10`. -/
theorem three_fifths_lt_example1KantThreshold_lt_seven_tenths :
    3 / 5 < example1KantThreshold ∧ example1KantThreshold < 7 / 10 := by
  rcases example1KantThreshold_bounds with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < example1KantThreshold`. -/
theorem example1KantThreshold_pos : 0 < example1KantThreshold := by
  linarith [example1KantThreshold_bounds.1]

/-- Strict upper bound `example1KantThreshold < 1`. -/
theorem example1KantThreshold_lt_one : example1KantThreshold < 1 := by
  linarith [example1KantThreshold_bounds.2]

/-- Starting at `x₀ = 0` violates the Kantorovich bound `a ≤ 1 / 2` for `example1Fun`. -/
theorem example1_kantorovich_zero_gt_half :
    1 / 2 < (1 : ℝ) * Real.exp (1 - 0) * |example1Fun 0 / deriv example1Fun 0| := by
  by_contra! hle
  have h := (example1_kantorovich_le_half_iff (x₀ := 0) (by norm_num)).mp hle
  linarith [example1KantThreshold_pos]

/-- For every `x₀ < 1` and `0 ≤ a`, `scalarAdimForm example1Fun x₀` is bounded above by the
linear tangent `1 - s` and hence by `adimQuad a s`. -/
theorem scalarAdimForm_example1Fun_le_adimQuad {x₀ a : ℝ} (hx₀ : x₀ < 1) (ha : 0 ≤ a) (s : ℝ) :
    scalarAdimForm example1Fun x₀ s ≤ adimQuad a s := by
  have hexp_lt : Real.exp (x₀ - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set η := 1 - Real.exp (x₀ - 1)
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have harg : x₀ - (example1Fun x₀ / deriv example1Fun x₀) * s =
      x₀ + (η / Real.exp (x₀ - 1)) * s := by
    rw [example1Fun_apply, deriv_example1Fun]; dsimp only [η]
    field_simp [(Real.exp_pos (x₀ - 1)).ne']; ring
  have hlin : scalarAdimForm example1Fun x₀ s ≤ 1 - s := by
    rw [scalarAdimForm_apply, harg, example1Fun_apply]
    have h1 : 1 + (η / Real.exp (x₀ - 1)) * s ≤ Real.exp ((η / Real.exp (x₀ - 1)) * s) := by
      linarith [Real.add_one_le_exp ((η / Real.exp (x₀ - 1)) * s)]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (x₀ - 1)).le
    rw [← Real.exp_add, show x₀ - 1 + η / Real.exp (x₀ - 1) * s =
      x₀ + η / Real.exp (x₀ - 1) * s - 1 by ring] at hmul
    have hexp_prod : Real.exp (x₀ - 1) * (1 + η / Real.exp (x₀ - 1) * s) =
        Real.exp (x₀ - 1) + η * s := by
      field_simp [(Real.exp_pos (x₀ - 1)).ne']
    rw [hexp_prod] at hmul
    have hnum : 1 - Real.exp (x₀ + η / Real.exp (x₀ - 1) * s - 1) ≤ η * (1 - s) := by
      dsimp only [η] at hmul ⊢; linarith
    have hdiv : (Real.exp (x₀ + η / Real.exp (x₀ - 1) * s - 1) - 1) / example1Fun x₀ =
        (1 - Real.exp (x₀ + η / Real.exp (x₀ - 1) * s - 1)) / η := by
      rw [example1Fun_apply]; dsimp only [η]; rw [← neg_div_neg_eq]; ring_nf
    rw [hdiv, div_le_iff₀ hη_pos]; linarith
  rw [adimQuad_apply]
  linarith [show 0 ≤ (a / 2) * s ^ 2 by positivity]

/-- Whenever `example1KantThreshold ≤ x₀` and `x₀ < 1`, the Kantorovich parameter
`a = Real.exp (1 - x₀) * |example1Fun x₀ / deriv example1Fun x₀|` satisfies `0 < a ≤ 1 / 2`, so
both `quadNewtonIter a` and `quadSteffIter a` converge to the root `sStar a` of `adimQuad a`. -/
theorem example1_kantorovich_adimQuad_convergence {x₀ : ℝ} (hx_low : example1KantThreshold ≤ x₀)
    (hx_lt : x₀ < 1) :
    let a := Real.exp (1 - x₀) * |example1Fun x₀ / deriv example1Fun x₀|
    0 < a ∧ a ≤ 1 / 2 ∧ adimQuad a (sStar a) = 0 ∧
      Tendsto (quadNewtonIter a) atTop (𝓝 (sStar a)) ∧
      Tendsto (quadSteffIter a) atTop (𝓝 (sStar a)) := by
  intro a
  have hf_ne : example1Fun x₀ ≠ 0 := (example1Fun_neg_iff.mpr hx_lt).ne
  have hd_ne : deriv example1Fun x₀ ≠ 0 := by rw [deriv_example1Fun]; positivity
  have ha_pos : 0 < a := mul_pos (Real.exp_pos _) (abs_pos.mpr (div_ne_zero hf_ne hd_ne))
  have ha_le : a ≤ 1 / 2 := by
    have h := (example1_kantorovich_le_half_iff hx_lt.le).mpr hx_low
    rwa [one_mul] at h
  exact ⟨ha_pos, ha_le, adimQuad_sStar ha_le, tendsto_quadNewtonIter ha_pos.le ha_le,
    tendsto_quadSteffIter ha_pos.le ha_le⟩

/-- Explicit adimensional form of `example1Fun` at `x₀ = 0`:
$g(s) = \frac{\exp((e - 1) s - 1) - 1}{\exp(-1) - 1}$. -/
theorem scalarAdimForm_example1Fun_zero (s : ℝ) :
    scalarAdimForm example1Fun 0 s =
      (Real.exp ((Real.exp 1 - 1) * s - 1) - 1) / (Real.exp (-1) - 1) := by
  have hratio : -(example1Fun 0 / deriv example1Fun 0) = Real.exp 1 - 1 := by
    rw [example1Fun_apply, deriv_example1Fun, zero_sub, sub_div,
      div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]; ring
  rw [scalarAdimForm_apply, show 0 - (example1Fun 0 / deriv example1Fun 0) * s =
    -(example1Fun 0 / deriv example1Fun 0) * s by ring, hratio, example1Fun_apply,
    example1Fun_apply, zero_sub]

/-- Primal-dual change of variable $x_n = (e - 1) s_n$ for `example1Fun` initialized at `0`. -/
theorem scalarAsisIter_example1Fun_zero_eq (n : ℕ) :
    scalarAsisIter example1Fun 0 n = (Real.exp 1 - 1) * scalarAsisDualIter example1Fun 0 n := by
  have hratio : example1Fun 0 / deriv example1Fun 0 = 1 - Real.exp 1 := by
    rw [example1Fun_apply, deriv_example1Fun, zero_sub, sub_div,
      div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]
  rw [scalarAsisIter_apply, hratio]; ring

/-- Unique root characterization `scalarAdimForm example1Fun 0 s = 0 ↔ s = 1 / (Real.exp 1 - 1)`. -/
theorem scalarAdimForm_example1Fun_zero_eq_zero_iff {s : ℝ} :
    scalarAdimForm example1Fun 0 s = 0 ↔ s = 1 / (Real.exp 1 - 1) := by
  have hden : Real.exp (-1) - 1 ≠ 0 := by linarith [Real.exp_neg_one_lt_half]
  have he1 : Real.exp 1 - 1 ≠ 0 := by linarith [Real.exp_one_gt_two]
  rw [scalarAdimForm_example1Fun_zero, div_eq_zero_iff, or_iff_left hden, sub_eq_zero,
    Real.exp_eq_one_iff, sub_eq_zero, mul_comm, eq_div_iff he1]

/-! #### 2a. Global Convergence of Newton's Method on Example 1 from `x₀ = 0` -/

/-- Closed formula `scalarNewtonStep example1Fun x = x - 1 + Real.exp (1 - x)`. -/
theorem scalarNewtonStep_example1Fun (x : ℝ) :
    scalarNewtonStep example1Fun x = x - 1 + Real.exp (1 - x) := by
  rw [scalarNewtonStep_apply, example1Fun_apply, deriv_example1Fun, sub_div,
    div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_sub]; ring

/-- First Newton iterate from `0` equals `Real.exp 1 - 1`. -/
theorem scalarNewtonIter_example1Fun_zero_one :
    scalarNewtonIter example1Fun 0 1 = Real.exp 1 - 1 := by
  rw [scalarNewtonIter_succ, scalarNewtonIter_zero, scalarNewtonStep_example1Fun, sub_zero]; ring

/-- First Newton iterate from `0` overshoots `1`: `1 < scalarNewtonIter example1Fun 0 1`. -/
theorem one_lt_scalarNewtonIter_example1Fun_zero_one :
    1 < scalarNewtonIter example1Fun 0 1 := by
  rw [scalarNewtonIter_example1Fun_zero_one]; linarith [Real.exp_one_gt_two]

/-- For every `x > 1`, Newton's step stays strictly above `1` and strictly decreases `x`. -/
theorem scalarNewtonStep_example1Fun_mem_Ioo {x : ℝ} (hx : 1 < x) :
    1 < scalarNewtonStep example1Fun x ∧ scalarNewtonStep example1Fun x < x := by
  rw [scalarNewtonStep_example1Fun]
  have hu : 0 < x - 1 := sub_pos.mpr hx
  have h1 : 1 - (x - 1) < Real.exp (-(x - 1)) := Real.one_sub_lt_exp_neg hu.ne'
  have h2 : Real.exp (1 - x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [show -(x - 1) = 1 - x by ring] at h1
  exact ⟨by linarith, by linarith⟩

/-- `scalarNewtonStep example1Fun` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_scalarNewtonStep_example1Fun :
    StrictMonoOn (scalarNewtonStep example1Fun) (Ici 1) := by
  intro x hx y hy hxy
  rw [scalarNewtonStep_example1Fun, scalarNewtonStep_example1Fun]
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hexp_le : Real.exp (1 - x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hx])
  have hsub : Real.exp (1 - x) - Real.exp (1 - y) =
      Real.exp (1 - x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hlt : 1 - Real.exp (-(y - x)) < y - x := by linarith [Real.one_sub_lt_exp_neg hd.ne']
  have hlt_pos : 0 < 1 - Real.exp (-(y - x)) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(y - x) < 0 by linarith)]
  have hprod : Real.exp (1 - x) * (1 - Real.exp (-(y - x))) ≤ 1 * (1 - Real.exp (-(y - x))) :=
    mul_le_mul_of_nonneg_right hexp_le hlt_pos.le
  linarith

/-- `scalarNewtonStep example1Fun` is monotone on `[1, ∞)`. -/
theorem monotoneOn_scalarNewtonStep_example1Fun :
    MonotoneOn (scalarNewtonStep example1Fun) (Ici 1) :=
  strictMonoOn_scalarNewtonStep_example1Fun.monotoneOn

/-- For all `n ≥ 1`, Newton iterates stay above `1` and strictly decrease. -/
theorem scalarNewtonIter_example1Fun_gt_one_and_decreasing {n : ℕ} (hn : 1 ≤ n) :
    1 < scalarNewtonIter example1Fun 0 n ∧
      scalarNewtonIter example1Fun 0 (n + 1) < scalarNewtonIter example1Fun 0 n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := one_lt_scalarNewtonIter_example1Fun_zero_one
    rw [scalarNewtonIter_succ _ _ 1]
    exact ⟨h1, (scalarNewtonStep_example1Fun_mem_Ioo h1).2⟩
  | succ n _ ih =>
    have hgt : 1 < scalarNewtonIter example1Fun 0 (n + 1) := by
      rw [scalarNewtonIter_succ]; exact (scalarNewtonStep_example1Fun_mem_Ioo ih.1).1
    rw [scalarNewtonIter_succ _ _ (n + 1)]
    exact ⟨hgt, (scalarNewtonStep_example1Fun_mem_Ioo hgt).2⟩

/-- Global convergence `scalarNewtonIter example1Fun 0 → 1` despite violating Kantorovich at `0`. -/
theorem tendsto_scalarNewtonIter_example1Fun_zero :
    Tendsto (scalarNewtonIter example1Fun 0) atTop (𝓝 1) := by
  set y : ℕ → ℝ := fun k ↦ scalarNewtonIter example1Fun 0 (k + 1)
  have hanti : Antitone y := antitone_nat_of_succ_le fun k ↦
    (scalarNewtonIter_example1Fun_gt_one_and_decreasing (Nat.succ_le_succ (Nat.zero_le k))).2.le
  have hbdd : BddBelow (range y) := ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact (scalarNewtonIter_example1Fun_gt_one_and_decreasing
      (Nat.succ_le_succ (Nat.zero_le k))).1.le⟩
  set L := ⨅ k, y k
  have htendL : Tendsto y atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_ge : 1 ≤ L := le_ciInf fun k ↦
    (scalarNewtonIter_example1Fun_gt_one_and_decreasing (Nat.succ_le_succ (Nat.zero_le k))).1.le
  have hcont : Continuous (scalarNewtonStep example1Fun) := by
    rw [funext scalarNewtonStep_example1Fun]; fun_prop
  have hstep : Tendsto (fun k ↦ scalarNewtonStep example1Fun (y k)) atTop
      (𝓝 (scalarNewtonStep example1Fun L)) := (hcont.tendsto L).comp htendL
  have hshift : Tendsto (fun k ↦ scalarNewtonStep example1Fun (y k)) atTop (𝓝 L) :=
    (htendL.comp (tendsto_add_atTop_nat 1)).congr fun k ↦
      scalarNewtonIter_succ example1Fun 0 (k + 1)
  have hfix : scalarNewtonStep example1Fun L = L := tendsto_nhds_unique hstep hshift
  have hL_eq : L = 1 := by
    by_contra hne
    linarith [(scalarNewtonStep_example1Fun_mem_Ioo (lt_of_le_of_ne hL_ge (Ne.symm hne))).2, hfix]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [y, hL_eq] using htendL

/-! #### 2b. Global Convergence & Slower Error of Classic Steffensen on Example 1 -/

private lemma steffensen_rescaled_example1Fun_step_zero {c : ℝ} (hc : 0 < c) :
    scalarSteffensenIter (fun x ↦ example1Fun (c * x)) 0 1 =
      Real.exp 1 * (1 - Real.exp (-1)) ^ 2 / (1 - Real.exp (-c * (1 - Real.exp (-1)))) := by
  rw [scalarSteffensenIter_succ, scalarSteffensenIter_zero, scalarSteffensenStep_apply]
  set h := 1 - Real.exp (-1)
  have hh_pos : 0 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_half]
  have hf0 : example1Fun (c * 0) = -h := by
    rw [mul_zero, example1Fun_apply, zero_sub]; dsimp only [h]; ring
  have hne : 0 + example1Fun (c * 0) ≠ 0 := by rw [hf0]; linarith
  rw [scalarDividedDiff_of_ne _ hne, hf0, zero_add, example1Fun_apply]
  have hnum : -h - (Real.exp (c * -h - 1) - 1) = Real.exp (-1) * (1 - Real.exp (-c * h)) := by
    rw [show c * -h - 1 = -1 + (-c * h) by ring, Real.exp_add]
    dsimp only [h]; ring
  rw [hnum, show (0 : ℝ) - -h = h by ring, inv_div,
    show 0 - h / (Real.exp (-1) * (1 - Real.exp (-c * h))) * -h =
      h ^ 2 / (Real.exp (-1) * (1 - Real.exp (-c * h))) by ring]
  have hden_pos : 0 < 1 - Real.exp (-c * h) := by
    linarith [Real.exp_lt_one_iff.mpr (show -c * h < 0 by nlinarith)]
  rw [div_eq_div_iff (mul_ne_zero (Real.exp_pos (-1)).ne' hden_pos.ne') hden_pos.ne']
  have he1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -(h ^ 2 * (1 - Real.exp (-c * h))) * he1

/-- Closed formula for the first classic Steffensen iterate on `example1Fun` from `x₀ = 0`. -/
theorem scalarSteffensenIter_example1Fun_zero_one :
    scalarSteffensenIter example1Fun 0 1 =
      Real.exp 1 * (1 - Real.exp (-1)) ^ 2 / (1 - Real.exp (-(1 - Real.exp (-1)))) := by
  have h := steffensen_rescaled_example1Fun_step_zero zero_lt_one
  simpa only [one_mul, neg_one_mul] using h

/-- At step `1` from `x₀ = 0`, classic Steffensen overshoots `1` strictly farther than Newton. -/
theorem scalarNewtonIter_lt_scalarSteffensenIter_example1Fun_one :
    scalarNewtonIter example1Fun 0 1 < scalarSteffensenIter example1Fun 0 1 := by
  rw [scalarNewtonIter_example1Fun_zero_one, scalarSteffensenIter_example1Fun_zero_one]
  set h := 1 - Real.exp (-1)
  have hh_pos : 0 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_half]
  have hden_pos : 0 < 1 - Real.exp (-h) := by
    linarith [Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)]
  have hden_lt : 1 - Real.exp (-h) < h := by linarith [Real.one_sub_lt_exp_neg hh_pos.ne']
  have heh : Real.exp 1 * h = Real.exp 1 - 1 := by
    dsimp only [h]; rw [mul_sub, mul_one, ← Real.exp_add]; simp
  rw [lt_div_iff₀ hden_pos]
  calc (Real.exp 1 - 1) * (1 - Real.exp (-h))
      < (Real.exp 1 - 1) * h :=
        mul_lt_mul_of_pos_left hden_lt (by linarith [Real.exp_one_gt_two])
    _ = Real.exp 1 * h ^ 2 := by rw [← heh]; ring

/-- On `(1, ∞)`, classic Steffensen lies strictly between Newton's step and `x`. -/
theorem scalarSteffensenStep_example1Fun_bounds {x : ℝ} (hx : 1 < x) :
    1 < scalarNewtonStep example1Fun x ∧
      scalarNewtonStep example1Fun x < scalarSteffensenStep example1Fun x ∧
      scalarSteffensenStep example1Fun x < x := by
  have hN := scalarNewtonStep_example1Fun_mem_Ioo hx
  set w := example1Fun x
  have hw_pos : 0 < w := example1Fun_pos_iff.mpr hx
  have hne : x + w ≠ x := by linarith
  have hdd : scalarDividedDiff example1Fun (x + w) x =
      Real.exp (x - 1) * ((Real.exp w - 1) / w) := by
    rw [scalarDividedDiff_of_ne _ hne, example1Fun_apply, example1Fun_apply,
      show x + w - 1 = (x - 1) + w by ring, Real.exp_add]
    field_simp [hw_pos.ne']; ring
  have hratio_gt : 1 < (Real.exp w - 1) / w := by
    rw [one_lt_div hw_pos]; linarith [Real.add_one_lt_exp hw_pos.ne']
  have hdd_gt : deriv example1Fun x < scalarDividedDiff example1Fun (x + w) x := by
    rw [deriv_example1Fun, hdd]
    exact lt_mul_of_one_lt_right (Real.exp_pos _) hratio_gt
  have hd_pos : 0 < deriv example1Fun x := by rw [deriv_example1Fun]; positivity
  have hdd_pos : 0 < scalarDividedDiff example1Fun (x + w) x := hd_pos.trans hdd_gt
  have hstep_pos : 0 < (scalarDividedDiff example1Fun (x + w) x)⁻¹ * w := by positivity
  have hstep_lt : (scalarDividedDiff example1Fun (x + w) x)⁻¹ * w < w / deriv example1Fun x := by
    rw [inv_mul_eq_div]
    exact div_lt_div_of_pos_left hw_pos hd_pos hdd_gt
  refine ⟨hN.1, ?_, ?_⟩
  · rw [scalarNewtonStep_apply, scalarSteffensenStep_apply]; dsimp only [w] at hstep_lt; linarith
  · rw [scalarSteffensenStep_apply]; dsimp only [w] at hstep_pos; linarith

/-- For all `n ≥ 1`, classic Steffensen iterates stay strictly above Newton iterates while strictly
decreasing. -/
theorem scalarSteffensenIter_example1Fun_comparison {n : ℕ} (hn : 1 ≤ n) :
    1 < scalarNewtonIter example1Fun 0 n ∧
      scalarNewtonIter example1Fun 0 n < scalarSteffensenIter example1Fun 0 n ∧
      scalarSteffensenIter example1Fun 0 (n + 1) < scalarSteffensenIter example1Fun 0 n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := one_lt_scalarNewtonIter_example1Fun_zero_one
    have hNS := scalarNewtonIter_lt_scalarSteffensenIter_example1Fun_one
    rw [scalarSteffensenIter_succ _ _ 1]
    exact ⟨h1, hNS, (scalarSteffensenStep_example1Fun_bounds (h1.trans hNS)).2.2⟩
  | succ n _ ih =>
    rcases ih with ⟨h1N, hNS, _⟩
    have h1S : 1 < scalarSteffensenIter example1Fun 0 n := h1N.trans hNS
    have hN_next : 1 < scalarNewtonIter example1Fun 0 (n + 1) := by
      rw [scalarNewtonIter_succ]; exact (scalarNewtonStep_example1Fun_mem_Ioo h1N).1
    have hmono : scalarNewtonStep example1Fun (scalarNewtonIter example1Fun 0 n) <
        scalarNewtonStep example1Fun (scalarSteffensenIter example1Fun 0 n) :=
      strictMonoOn_scalarNewtonStep_example1Fun (mem_Ici.mpr h1N.le) (mem_Ici.mpr h1S.le) hNS
    have hNS_next : scalarNewtonIter example1Fun 0 (n + 1) <
        scalarSteffensenIter example1Fun 0 (n + 1) := by
      rw [scalarNewtonIter_succ, scalarSteffensenIter_succ]
      exact hmono.trans (scalarSteffensenStep_example1Fun_bounds h1S).2.1
    have h1S_next : 1 < scalarSteffensenIter example1Fun 0 (n + 1) := hN_next.trans hNS_next
    rw [scalarSteffensenIter_succ _ _ (n + 1)]
    exact ⟨hN_next, hNS_next, (scalarSteffensenStep_example1Fun_bounds h1S_next).2.2⟩

/-- Global convergence `scalarSteffensenIter example1Fun 0 → 1` from `x₀ = 0`. -/
theorem tendsto_scalarSteffensenIter_example1Fun_zero :
    Tendsto (scalarSteffensenIter example1Fun 0) atTop (𝓝 1) := by
  set z : ℕ → ℝ := fun k ↦ scalarSteffensenIter example1Fun 0 (k + 1)
  have hcomp := fun k : ℕ ↦
    scalarSteffensenIter_example1Fun_comparison (Nat.succ_le_succ (Nat.zero_le k))
  have hanti : Antitone z := antitone_nat_of_succ_le fun k ↦ (hcomp k).2.2.le
  have hbdd : BddBelow (range z) := ⟨1, by
    rintro _ ⟨k, rfl⟩; exact ((hcomp k).1.trans (hcomp k).2.1).le⟩
  set L := ⨅ k, z k
  have htendL : Tendsto z atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_ge : 1 ≤ L := le_ciInf fun k ↦ ((hcomp k).1.trans (hcomp k).2.1).le
  have hdiff_pos_of_gt : ∀ x : ℝ, 1 < x → 0 < example1Fun (x + example1Fun x) - example1Fun x := by
    intro x hx
    have hfx : 0 < example1Fun x := example1Fun_pos_iff.mpr hx
    have hexp : Real.exp (x - 1) < Real.exp (x + example1Fun x - 1) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [example1Fun_apply (x + example1Fun x), example1Fun_apply x]
  have hL_eq : L = 1 := by
    by_contra hne
    have hL_gt : 1 < L := lt_of_le_of_ne hL_ge (Ne.symm hne)
    have hg_pos : 0 < example1Fun (L + example1Fun L) - example1Fun L := hdiff_pos_of_gt L hL_gt
    let φ : ℝ → ℝ := fun x ↦ x - (example1Fun x) ^ 2 /
      (example1Fun (x + example1Fun x) - example1Fun x)
    have hφ_cont : ContinuousAt φ L := by
      refine continuousAt_id.sub ((continuous_example1Fun.continuousAt.pow 2).div ?_ hg_pos.ne')
      exact (continuous_example1Fun.comp
        (continuous_id.add continuous_example1Fun)).continuousAt.sub
        continuous_example1Fun.continuousAt
    have hev : scalarSteffensenStep example1Fun =ᶠ[𝓝 L] φ := by
      filter_upwards [lt_mem_nhds hL_gt] with x hx
      have hfx : 0 < example1Fun x := example1Fun_pos_iff.mpr hx
      have hdiff_pos : 0 < example1Fun (x + example1Fun x) - example1Fun x := hdiff_pos_of_gt x hx
      rw [scalarSteffensenStep_apply,
        scalarDividedDiff_of_ne _ (by linarith : x + example1Fun x ≠ x)]
      have hdd_eq : (example1Fun x - example1Fun (x + example1Fun x)) /
          (x - (x + example1Fun x)) =
          (example1Fun (x + example1Fun x) - example1Fun x) / example1Fun x := by
        rw [div_eq_div_iff (by linarith) hfx.ne']; ring
      rw [hdd_eq, inv_div]; dsimp only [φ]; ring
    have hstep : Tendsto (fun k ↦ scalarSteffensenStep example1Fun (z k)) atTop
        (𝓝 (scalarSteffensenStep example1Fun L)) :=
      ((hφ_cont.congr hev.symm).tendsto).comp htendL
    have hfix : scalarSteffensenStep example1Fun L = L := by
      refine tendsto_nhds_unique hstep ?_
      exact (htendL.comp (tendsto_add_atTop_nat 1)).congr fun k ↦
        scalarSteffensenIter_succ example1Fun 0 (k + 1)
    linarith [(scalarSteffensenStep_example1Fun_bounds hL_gt).2.2, hfix]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [z, hL_eq] using htendL

/-- For every `n ≥ 1`, Newton's error on `example1Fun` from `x₀ = 0` is strictly smaller than
classic Steffensen's error. -/
theorem abs_scalarNewtonIter_example1Fun_lt_steffensen {n : ℕ} (hn : 1 ≤ n) :
    |scalarNewtonIter example1Fun 0 n - 1| < |scalarSteffensenIter example1Fun 0 n - 1| := by
  rcases scalarSteffensenIter_example1Fun_comparison hn with ⟨h1N, hNS, _⟩
  rw [abs_of_pos (sub_pos.mpr h1N), abs_of_pos (sub_pos.mpr (h1N.trans hNS))]; linarith

/-! #### 2c. Global Monotone Convergence & Superior Accuracy of ASIS on Example 1 -/

private lemma example1_asis_aux_node_gt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 < x + Real.exp 1 - Real.exp x := by
  have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hsub_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hexp_sub : 1 - x < Real.exp (1 - x) - 1 := by
    linarith [Real.add_one_lt_exp hsub_pos.ne']
  have hprod : 1 - x < Real.exp x * (Real.exp (1 - x) - 1) := by
    calc 1 - x ≤ Real.exp x * (1 - x) := le_mul_of_one_le_left hsub_pos.le hexp_ge
      _ < Real.exp x * (Real.exp (1 - x) - 1) := mul_lt_mul_of_pos_left hexp_sub (Real.exp_pos x)
  have hexp1 : Real.exp x * (Real.exp (1 - x) - 1) = Real.exp 1 - Real.exp x := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  linarith

private lemma example1_asis_step_error_formula {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    let ε := 1 - x
    let t := x + Real.exp 1 - Real.exp x - 1
    1 - dampedSteffensenStep (-1) example1Fun 0 x =
      (ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε))) / (Real.exp t - Real.exp (-ε)) := by
  intro ε t
  have hε_pos : 0 < ε := sub_pos.mpr hx1
  have ht_pos : 0 < t := by dsimp only [t]; linarith [example1_asis_aux_node_gt_one hx0 hx1]
  set y := x + (-1) * example1Fun x / deriv example1Fun 0
  have hy_eq : y = 1 + t := by
    dsimp only [y, t]
    rw [example1Fun_apply, deriv_example1Fun, zero_sub, div_eq_mul_inv, Real.exp_neg, inv_inv,
      show (-1) * (Real.exp (x - 1) - 1) * Real.exp 1 =
        Real.exp 1 - Real.exp (x - 1) * Real.exp 1 by ring,
      ← Real.exp_add, show x - 1 + 1 = x by ring]
    ring
  have hxy : x ≠ y := by rw [hy_eq]; dsimp only [ε] at hε_pos; linarith
  have hfx : example1Fun x = Real.exp (-ε) - 1 := by
    rw [example1Fun_apply]; congr 2; dsimp only [ε]; ring
  have hfy : example1Fun y = Real.exp t - 1 := by
    rw [hy_eq, example1Fun_apply]; ring_nf
  have hden_pos : 0 < Real.exp t - Real.exp (-ε) := by
    have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht_pos
    linarith
  rw [dampedSteffensenStep_apply]
  change 1 - (x - (scalarDividedDiff example1Fun x y)⁻¹ * example1Fun x) = _
  rw [scalarDividedDiff_of_ne _ hxy, hfx, hfy, show y - x = t + ε by rw [hy_eq]; dsimp [ε]; ring]
  have hx_eq : x = 1 - ε := by dsimp only [ε]; ring
  rw [hx_eq]
  field_simp [hden_pos.ne', (show t + ε ≠ 0 by linarith)]; ring

/-- On `[0, 1)`, the primal ASIS step `dampedSteffensenStep (-1) example1Fun 0` strictly increases
`x` while remaining strictly below `1`. -/
theorem dampedSteffensenStep_example1Fun_mem_Ioo {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x < dampedSteffensenStep (-1) example1Fun 0 x ∧
      dampedSteffensenStep (-1) example1Fun 0 x < 1 := by
  have herr := example1_asis_step_error_formula hx0 hx1
  dsimp only at herr
  set ε := 1 - x
  set t := x + Real.exp 1 - Real.exp x - 1
  have hε_pos : 0 < ε := sub_pos.mpr hx1
  have ht_pos : 0 < t := by dsimp only [t]; linarith [example1_asis_aux_node_gt_one hx0 hx1]
  have hexp_t : t < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht_pos.ne']
  have hexp_ε : 1 - Real.exp (-ε) < ε := by linarith [Real.one_sub_lt_exp_neg hε_pos.ne']
  have hexp_ε_pos : 0 < 1 - Real.exp (-ε) := by
    linarith [Real.exp_lt_one_iff.mpr (show -ε < 0 by linarith)]
  have hden_pos : 0 < Real.exp t - Real.exp (-ε) := by linarith
  have hnum_pos : 0 < ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε)) := by
    nlinarith [mul_lt_mul_of_pos_left hexp_t hε_pos, mul_lt_mul_of_pos_left hexp_ε ht_pos]
  have herr_pos : 0 < 1 - dampedSteffensenStep (-1) example1Fun 0 x := by
    rw [herr]; exact div_pos hnum_pos hden_pos
  have herr_lt : 1 - dampedSteffensenStep (-1) example1Fun 0 x < ε := by
    rw [herr, div_lt_iff₀ hden_pos]
    nlinarith [show 0 < (t + ε) * (1 - Real.exp (-ε)) by positivity]
  exact ⟨by dsimp only [ε] at herr_lt; linarith, by linarith⟩

/-- For all `n`, `0 ≤ scalarAsisIter example1Fun 0 n < scalarAsisIter example1Fun 0 (n + 1) < 1`. -/
theorem scalarAsisIter_example1Fun_strictMono_and_lt_one (n : ℕ) :
    0 ≤ scalarAsisIter example1Fun 0 n ∧
      scalarAsisIter example1Fun 0 n < scalarAsisIter example1Fun 0 (n + 1) ∧
      scalarAsisIter example1Fun 0 (n + 1) < 1 := by
  have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
  induction n with
  | zero =>
    rw [scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 0, scalarAsisIter_zero]
    have hb := dampedSteffensenStep_example1Fun_mem_Ioo le_rfl zero_lt_one
    exact ⟨le_rfl, hb.1, hb.2⟩
  | succ n ih =>
    rcases ih with ⟨hx0, hx_lt, hx1⟩
    have hx1_nonneg : 0 ≤ scalarAsisIter example1Fun 0 (n + 1) := hx0.trans hx_lt.le
    rw [scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 (n + 1)]
    have hb := dampedSteffensenStep_example1Fun_mem_Ioo hx1_nonneg hx1
    exact ⟨hx1_nonneg, hb.1, hb.2⟩

/-- `scalarAsisIter example1Fun 0` is strictly increasing. -/
theorem strictMono_scalarAsisIter_example1Fun_zero :
    StrictMono (scalarAsisIter example1Fun 0) :=
  strictMono_nat_of_lt_succ fun n ↦ (scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.1

/-- Global convergence `scalarAsisIter example1Fun 0 → 1`. -/
theorem tendsto_scalarAsisIter_example1Fun_zero :
    Tendsto (scalarAsisIter example1Fun 0) atTop (𝓝 1) := by
  have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
  set x := scalarAsisIter example1Fun 0
  have hmono : Monotone x := strictMono_scalarAsisIter_example1Fun_zero.monotone
  have hbdd : BddAbove (range x) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact ((scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.1.trans
      (scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.2).le⟩
  set L := ⨆ n, x n
  have htendL : Tendsto x atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_nonneg : 0 ≤ L := le_ciSup_of_le hbdd 0 (by simp [x])
  have hL_le : L ≤ 1 := ciSup_le fun n ↦
    ((scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.1.trans
      (scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.2).le
  have hL_eq : L = 1 := by
    by_contra hne
    have hL_lt : L < 1 := lt_of_le_of_ne hL_le hne
    let ψ : ℝ → ℝ := fun z ↦ 1 -
      ((1 - z) * (Real.exp (z + Real.exp 1 - Real.exp z - 1) - 1) -
        (z + Real.exp 1 - Real.exp z - 1) * (1 - Real.exp (-(1 - z)))) /
      (Real.exp (z + Real.exp 1 - Real.exp z - 1) - Real.exp (-(1 - z)))
    have hdenL : Real.exp (L + Real.exp 1 - Real.exp L - 1) - Real.exp (-(1 - L)) ≠ 0 := by
      have htL : 0 < L + Real.exp 1 - Real.exp L - 1 := by
        linarith [example1_asis_aux_node_gt_one hL_nonneg hL_lt]
      have h1 : Real.exp (-(1 - L)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 : 1 < Real.exp (L + Real.exp 1 - Real.exp L - 1) := Real.one_lt_exp_iff.mpr htL
      linarith
    have hψ_cont : ContinuousAt ψ L := by
      dsimp only [ψ]; refine continuousAt_const.sub (ContinuousAt.div ?_ ?_ hdenL) <;> fun_prop
    have hx_step : ∀ n : ℕ, x (n + 1) = ψ (x n) := fun n ↦ by
      have hrec := scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 n
      have hx0 := (scalarAsisIter_example1Fun_strictMono_and_lt_one n).1
      have hx1 := (scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.1.trans
        (scalarAsisIter_example1Fun_strictMono_and_lt_one n).2.2
      have herr := example1_asis_step_error_formula hx0 hx1
      dsimp only [x, ψ] at hrec herr ⊢; linarith
    have hψL_eq : ψ L = dampedSteffensenStep (-1) example1Fun 0 L := by
      have herr := example1_asis_step_error_formula hL_nonneg hL_lt
      dsimp only [ψ] at herr ⊢; linarith
    have hlim1 : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 L) := htendL.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 (ψ L)) := by
      rw [funext hx_step]; exact hψ_cont.tendsto.comp htendL
    have hfix : dampedSteffensenStep (-1) example1Fun 0 L = L := by
      rw [← hψL_eq]; exact (tendsto_nhds_unique hlim1 hlim2).symm
    linarith [(dampedSteffensenStep_example1Fun_mem_Ioo hL_nonneg hL_lt).1, hfix]
  rwa [← hL_eq]

/-- Dual ASIS iterates on `example1Fun` from `0` converge to `1 / (Real.exp 1 - 1)`. -/
theorem tendsto_scalarAsisDualIter_example1Fun_zero :
    Tendsto (scalarAsisDualIter example1Fun 0) atTop (𝓝 (1 / (Real.exp 1 - 1))) := by
  have he1 : Real.exp 1 - 1 ≠ 0 := by linarith [Real.exp_one_gt_two]
  have heq : scalarAsisDualIter example1Fun 0 =
      fun n ↦ scalarAsisIter example1Fun 0 n / (Real.exp 1 - 1) := by
    ext n; rw [scalarAsisIter_example1Fun_zero_eq]; field_simp [he1]
  rw [heq]
  exact tendsto_scalarAsisIter_example1Fun_zero.div_const (Real.exp 1 - 1)

/-- Closed form of the first primal ASIS iterate on `example1Fun` from `x₀ = 0`:
$x_1 = \frac{(e - 1)^2}{\exp(e - 1) - 1}$. -/
theorem scalarAsisIter_example1Fun_zero_one :
    scalarAsisIter example1Fun 0 1 =
      (Real.exp 1 - 1) ^ 2 / (Real.exp (Real.exp 1 - 1) - 1) := by
  have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
  rw [scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 0, scalarAsisIter_zero,
    dampedSteffensenStep_apply]
  set u := Real.exp 1 - 1
  have hu_pos : 0 < u := by dsimp only [u]; linarith [Real.exp_one_gt_two]
  have hf_zero : example1Fun 0 = -Real.exp (-1) * u := by
    rw [example1Fun_apply, zero_sub]; dsimp only [u]
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hy0 : 0 + (-1) * example1Fun 0 / deriv example1Fun 0 = u := by
    rw [hf_zero, deriv_example1Fun, zero_sub]
    field_simp [(Real.exp_pos (-1)).ne']; ring
  rw [hy0, scalarDividedDiff_of_ne _ hu_pos.ne, hf_zero, example1Fun_apply]
  have hnum : Real.exp (u - 1) - 1 - -Real.exp (-1) * u =
      Real.exp (-1) * (Real.exp u - 1) := by
    rw [show u - 1 = -1 + u by ring, Real.exp_add]
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    dsimp only [u]; linarith
  rw [hnum, sub_zero, inv_div]
  have hden_ne : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos)).ne'
  field_simp [(Real.exp_pos (-1)).ne', hden_ne]; ring

private lemma example1_asis_err_one_bounds :
    345 / 1000 < 1 - scalarAsisIter example1Fun 0 1 ∧
      1 - scalarAsisIter example1Fun 0 1 < 356 / 1000 := by
  rw [scalarAsisIter_example1Fun_zero_one]
  set u := Real.exp 1 - 1
  have hu_gt : (17182818283 : ℝ) / 10000000000 < u := by
    dsimp only [u]; linarith [Real.exp_one_gt_d9]
  have hu_lt : u < (17182818286 : ℝ) / 10000000000 := by
    dsimp only [u]; linarith [Real.exp_one_lt_d9]
  have hexp_u_eq8 : Real.exp u = Real.exp (u / 8) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_u_gt : (5512 : ℝ) / 1000 < Real.exp u := by
    have hlow := one_add_add_half_sq_le_exp (u := u / 8) (by linarith)
    have hbase : (123785 : ℝ) / 100000 < Real.exp (u / 8) := by nlinarith
    have hp := pow_lt_pow_left₀ hbase (by norm_num) (by decide : 8 ≠ 0)
    have hpow_num : (5512 : ℝ) / 1000 < ((123785 : ℝ) / 100000) ^ 8 := by norm_num
    rw [← hexp_u_eq8] at hp; linarith
  have hexp_u_lt : Real.exp u < (55845 : ℝ) / 10000 := by
    have hup := exp_lt_four_add_div_four_sub_sq (u := u / 8) (by linarith) (by linarith)
    have h4_pos : 0 < 4 - u / 8 := by linarith
    have hfrac_nonneg : 0 ≤ (4 + u / 8) / (4 - u / 8) := div_nonneg (by linarith) h4_pos.le
    have hfrac : (4 + u / 8) / (4 - u / 8) < (11134865 : ℝ) / 10000000 := by
      rw [div_lt_iff₀ h4_pos]; linarith
    have hp2 : ((4 + u / 8) / (4 - u / 8)) ^ 2 < ((11134865 : ℝ) / 10000000) ^ 2 :=
      pow_lt_pow_left₀ hfrac hfrac_nonneg (by decide)
    have hp8 := pow_lt_pow_left₀ (hup.trans hp2) (Real.exp_nonneg _) (by decide : 8 ≠ 0)
    rw [← hexp_u_eq8, ← pow_mul] at hp8
    have hpow_num : ((11134865 : ℝ) / 10000000) ^ (2 * 8) < (55845 : ℝ) / 10000 := by norm_num
    linarith
  have hden_pos : 0 < Real.exp u - 1 := by linarith
  constructor
  · have hdiv : u ^ 2 / (Real.exp u - 1) < 655 / 1000 := by
      rw [div_lt_iff₀ hden_pos]; nlinarith
    linarith
  · have hdiv : 644 / 1000 < u ^ 2 / (Real.exp u - 1) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    linarith

/-- At step `1` from `x₀ = 0`, ASIS has strictly smaller error than Newton on `example1Fun`. -/
theorem abs_scalarAsisIter_example1Fun_one_lt_newton :
    |scalarAsisIter example1Fun 0 1 - 1| < |scalarNewtonIter example1Fun 0 1 - 1| := by
  have hA_lt1 := (scalarAsisIter_example1Fun_strictMono_and_lt_one 0).2.2
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hA_lt1), scalarNewtonIter_example1Fun_zero_one,
    abs_of_pos (by linarith [Real.exp_one_gt_two] : 0 < Real.exp 1 - 1 - 1)]
  linarith [example1_asis_err_one_bounds.2, Real.exp_one_gt_d9]

private lemma example1_asis_num_upper {ε t : ℝ} (hε_pos : 0 < ε) (ht_pos : 0 < t) (ht4 : t < 4) :
    ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε)) <
      ε * t * (8 * t / (4 - t) ^ 2 + ε / 2) := by
  have h4_pos : 0 < 4 - t := by linarith
  have hexp_t_lt : Real.exp t - 1 < 16 * t / (4 - t) ^ 2 := by
    have h := exp_lt_four_add_div_four_sub_sq ht_pos ht4
    have halg : ((4 + t) / (4 - t)) ^ 2 - 1 = 16 * t / (4 - t) ^ 2 := by
      field_simp [h4_pos.ne']; ring
    linarith
  have h1_sub_ge : ε - ε ^ 2 / 2 ≤ 1 - Real.exp (-ε) := by
    linarith [exp_neg_le_one_sub_add_half_sq hε_pos.le]
  have hterm1 : ε * (Real.exp t - 1) < ε * (16 * t / (4 - t) ^ 2) :=
    mul_lt_mul_of_pos_left hexp_t_lt hε_pos
  have hterm2 : t * (ε - ε ^ 2 / 2) ≤ t * (1 - Real.exp (-ε)) :=
    mul_le_mul_of_nonneg_left h1_sub_ge ht_pos.le
  have halg : ε * (16 * t / (4 - t) ^ 2) - t * (ε - ε ^ 2 / 2) =
      ε * t * ((8 * t - t ^ 2) / (4 - t) ^ 2 + ε / 2) := by field_simp [h4_pos.ne']; ring
  have hsub_lt : (8 * t - t ^ 2) / (4 - t) ^ 2 + ε / 2 < 8 * t / (4 - t) ^ 2 + ε / 2 := by
    have hnum_lt : 8 * t - t ^ 2 < 8 * t := by linarith [sq_pos_of_pos ht_pos]
    linarith [div_lt_div_of_pos_right hnum_lt (pow_pos h4_pos 2)]
  have hmul_lt := mul_lt_mul_of_pos_left hsub_lt (mul_pos hε_pos ht_pos)
  linarith

private lemma example1_asis_quadratic_step_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hε_le : 1 - x ≤ 96 / 1000) :
    1 - dampedSteffensenStep (-1) example1Fun 0 x < (47 / 50) * (1 - x) ^ 2 := by
  have herr := example1_asis_step_error_formula hx0 hx1
  dsimp only at herr
  set ε := 1 - x
  set t := x + Real.exp 1 - Real.exp x - 1
  have hε_pos : 0 < ε := sub_pos.mpr hx1
  have ht_pos : 0 < t := by dsimp only [t]; linarith [example1_asis_aux_node_gt_one hx0 hx1]
  have ht_eq : t = Real.exp 1 * (1 - Real.exp (-ε)) - ε := by
    dsimp only [t, ε]
    have hprod : Real.exp 1 * Real.exp (-(1 - x)) = Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have h1_sub_ge : ε - ε ^ 2 / 2 ≤ 1 - Real.exp (-ε) := by
    linarith [exp_neg_le_one_sub_add_half_sq hε_pos.le]
  have h1_lin_gt : (9 / 10) * ε < 1 - Real.exp (-ε) := by nlinarith
  have h1_sub_lt : 1 - Real.exp (-ε) < ε := by linarith [Real.one_sub_lt_exp_neg hε_pos.ne']
  have ht_gt_ε : ε < t := by
    have hmul : (2718 / 1000) * ((9 / 10) * ε) < Real.exp 1 * (1 - Real.exp (-ε)) :=
      mul_lt_mul'' (by linarith [Real.exp_one_gt_d9]) h1_lin_gt (by positivity) (by positivity)
    rw [ht_eq]; linarith
  have ht_lt : t < (Real.exp 1 - 1) * ε := by
    rw [ht_eq]
    have hmul := mul_lt_mul_of_pos_left h1_sub_lt (Real.exp_pos 1)
    linarith
  have ht_lt_num : t < 17 / 100 := by
    have ht_lin : (Real.exp 1 - 1) * ε < (172 / 100) * ε :=
      mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9]) hε_pos
    linarith
  have hexp_t_ge : t + t ^ 2 / 2 ≤ Real.exp t - 1 := by
    linarith [one_add_add_half_sq_le_exp ht_pos.le]
  have hden_gt : t + ε < Real.exp t - Real.exp (-ε) := by
    have hsq_gt : ε ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_gt_ε hε_pos.le (by decide)
    linarith
  have hnum_lt := example1_asis_num_upper hε_pos ht_pos (by linarith)
  have hnum_pos : 0 < ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε)) := by
    have h1 : t < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left h1 hε_pos, mul_lt_mul_of_pos_left h1_sub_lt ht_pos]
  have h4_pos : 0 < 4 - t := by linarith
  have hcoeff : 8 * t / (4 - t) ^ 2 + ε / 2 < (546 / 1000) * (t + ε) := by
    have h4_sq : (383 / 100) ^ 2 < (4 - t) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have h8 : 8 * t / (4 - t) ^ 2 < (546 / 1000) * t := by
      rw [div_lt_iff₀ (pow_pos h4_pos 2)]
      have hnum_c : 8 < (546 / 1000 : ℝ) * (383 / 100) ^ 2 := by norm_num
      have h1 := mul_lt_mul_of_pos_left h4_sq (by norm_num : (0 : ℝ) < 546 / 1000)
      have h2 := mul_lt_mul_of_pos_right (hnum_c.trans h1) ht_pos
      linarith
    linarith
  rw [herr]
  calc (ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε))) / (Real.exp t - Real.exp (-ε))
      < (ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε))) / (t + ε) :=
        div_lt_div_of_pos_left hnum_pos (by positivity) hden_gt
    _ < (ε * t * ((546 / 1000) * (t + ε))) / (t + ε) := by
        refine div_lt_div_of_pos_right ?_ (by positivity)
        exact hnum_lt.trans (mul_lt_mul_of_pos_left hcoeff (by positivity))
    _ = (546 / 1000) * ε * t := by field_simp [show t + ε ≠ 0 by linarith]
    _ < (47 / 50) * ε ^ 2 := by
        have ht_lin : t < (172 / 100) * ε := by
          calc t < (Real.exp 1 - 1) * ε := ht_lt
            _ < (172 / 100) * ε :=
              mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9]) hε_pos
        nlinarith

private lemma example1_asis_err_two_lt :
    1 - scalarAsisIter example1Fun 0 2 < 96 / 1000 := by
  have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
  have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
  rw [scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 1]
  set x₁ := scalarAsisIter example1Fun 0 1
  have hx0 : 0 ≤ x₁ := (scalarAsisIter_example1Fun_strictMono_and_lt_one 1).1
  have hx1 : x₁ < 1 := (scalarAsisIter_example1Fun_strictMono_and_lt_one 0).2.2
  have herr := example1_asis_step_error_formula hx0 hx1
  dsimp only at herr
  set ε := 1 - x₁
  set t := x₁ + Real.exp 1 - Real.exp x₁ - 1
  have hε_gt : 345 / 1000 < ε := example1_asis_err_one_bounds.1
  have hε_lt : ε < 356 / 1000 := example1_asis_err_one_bounds.2
  have hε_pos : 0 < ε := by linarith
  have ht_pos : 0 < t := by dsimp only [t]; linarith [example1_asis_aux_node_gt_one hx0 hx1]
  have ht_eq : t = Real.exp 1 * (1 - Real.exp (-ε)) - ε := by
    dsimp only [t, ε]
    have hprod : Real.exp 1 * Real.exp (-(1 - x₁)) = Real.exp x₁ := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have h1_sub_lt : 1 - Real.exp (-ε) < 16 * ε / (4 + ε) ^ 2 := by
    have hup := exp_lt_four_add_div_four_sub_sq hε_pos (by linarith)
    have hinv : (((4 + ε) / (4 - ε)) ^ 2)⁻¹ < (Real.exp ε)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos ε) hup
    rw [← Real.exp_neg] at hinv
    have halg : 1 - (((4 + ε) / (4 - ε)) ^ 2)⁻¹ = 16 * ε / (4 + ε) ^ 2 := by
      field_simp [show 4 + ε ≠ 0 by linarith, show 4 - ε ≠ 0 by linarith]; ring
    linarith
  have ht_lt : t < 4643 / 10000 := by
    have hfrac : 16 / (4 + ε) ^ 2 < 8476 / 10000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hsq : (4345 / 1000) ^ 2 < (4 + ε) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
      have hc : (16 : ℝ) < (8476 / 10000) * (4345 / 1000) ^ 2 := by norm_num
      linarith
    have hmul1 : 1 - Real.exp (-ε) < (8476 / 10000) * ε := by
      have h1 := mul_lt_mul_of_pos_right hfrac hε_pos
      have heq : 16 * ε / (4 + ε) ^ 2 = (16 / (4 + ε) ^ 2) * ε := by ring
      linarith
    have h1_pos : 0 ≤ 1 - Real.exp (-ε) := by
      linarith [Real.exp_lt_one_iff.mpr (show -ε < 0 by linarith)]
    have hmul2 : Real.exp 1 * (1 - Real.exp (-ε)) < (271829 / 100000) * ((8476 / 10000) * ε) :=
      mul_lt_mul'' (by linarith [Real.exp_one_lt_d9]) hmul1 (Real.exp_nonneg 1) h1_pos
    rw [ht_eq]; linarith
  have h1_sub_ge : ε - ε ^ 2 / 2 ≤ 1 - Real.exp (-ε) := by
    linarith [exp_neg_le_one_sub_add_half_sq hε_pos.le]
  have h1_lin_gt : (82 / 100) * ε < 1 - Real.exp (-ε) := by nlinarith
  have ht_gt_ε : ε < t := by
    have hmul : (2718 / 1000) * ((82 / 100) * ε) < Real.exp 1 * (1 - Real.exp (-ε)) :=
      mul_lt_mul'' (by linarith [Real.exp_one_gt_d9]) h1_lin_gt (by positivity) (by positivity)
    rw [ht_eq]; linarith
  have hexp_t_ge : t + t ^ 2 / 2 ≤ Real.exp t - 1 := by
    linarith [one_add_add_half_sq_le_exp ht_pos.le]
  have hden_gt : t + ε < Real.exp t - Real.exp (-ε) := by
    have hsq_gt : ε ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht_gt_ε hε_pos.le (by decide)
    linarith
  have hnum_lt := example1_asis_num_upper hε_pos ht_pos (by linarith)
  have hnum_pos : 0 < ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε)) := by
    have h1 : t < Real.exp t - 1 := by linarith [Real.add_one_lt_exp ht_pos.ne']
    have h2 : 1 - Real.exp (-ε) < ε := by linarith [Real.one_sub_lt_exp_neg hε_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left h1 hε_pos, mul_lt_mul_of_pos_left h2 ht_pos]
  have hharm : ε * t / (t + ε) < 2016 / 10000 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have h4_pos : 0 < 4 - t := by linarith
  have hcoeff : 8 * t / (4 - t) ^ 2 + ε / 2 < 4755 / 10000 := by
    have h4_sq : (35357 / 10000) ^ 2 < (4 - t) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have h8 : 8 * t / (4 - t) ^ 2 < 2972 / 10000 := by
      rw [div_lt_iff₀ (pow_pos h4_pos 2)]
      have hc : 8 * (4643 / 10000 : ℝ) < (2972 / 10000) * (35357 / 10000) ^ 2 := by norm_num
      linarith
    linarith
  rw [herr]
  calc (ε * (Real.exp t - 1) - t * (1 - Real.exp (-ε))) / (Real.exp t - Real.exp (-ε))
      < (ε * t * (8 * t / (4 - t) ^ 2 + ε / 2)) / (t + ε) := by
        refine (div_lt_div_of_pos_left hnum_pos (by linarith) hden_gt).trans ?_
        exact div_lt_div_of_pos_right hnum_lt (by linarith)
    _ = (ε * t / (t + ε)) * (8 * t / (4 - t) ^ 2 + ε / 2) := by ring
    _ < (2016 / 10000) * (4755 / 10000) :=
        mul_lt_mul'' hharm hcoeff (by positivity) (by positivity)
    _ < 96 / 1000 := by norm_num

private lemma example1_newton_step_lower_bound_cubic {x : ℝ} (hx1 : 1 < x) (hδ_lt : x - 1 < 4) :
    (8 * (x - 1) ^ 2 + (x - 1) ^ 3) / (4 + (x - 1)) ^ 2 <
      scalarNewtonStep example1Fun x - 1 := by
  rw [scalarNewtonStep_example1Fun]
  set δ := x - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hx1
  have hup := exp_lt_four_add_div_four_sub_sq hδ_pos hδ_lt
  have hinv : (((4 + δ) / (4 - δ)) ^ 2)⁻¹ < (Real.exp δ)⁻¹ :=
    inv_strictAnti₀ (Real.exp_pos δ) hup
  rw [← Real.exp_neg, show -δ = 1 - x by dsimp [δ]; ring] at hinv
  have halg : δ - 1 + (((4 + δ) / (4 - δ)) ^ 2)⁻¹ = (8 * δ ^ 2 + δ ^ 3) / (4 + δ) ^ 2 := by
    field_simp [show 4 + δ ≠ 0 by linarith, show 4 - δ ≠ 0 by linarith]; ring
  linarith

private lemma example1_newton_step_lower_bound {x : ℝ} (hx1 : 1 < x) (hδ_lt : x - 1 < 4) :
    (8 * (x - 1) ^ 2) / (4 + (x - 1)) ^ 2 < scalarNewtonStep example1Fun x - 1 := by
  have hcub := example1_newton_step_lower_bound_cubic hx1 hδ_lt
  have hδ_pos : 0 < x - 1 := sub_pos.mpr hx1
  have hlt : (8 * (x - 1) ^ 2) / (4 + (x - 1)) ^ 2 <
      (8 * (x - 1) ^ 2 + (x - 1) ^ 3) / (4 + (x - 1)) ^ 2 :=
    div_lt_div_of_pos_right (by linarith [pow_pos hδ_pos 3]) (by positivity)
  exact hlt.trans hcub

private lemma example1_newton_err_two_bounds :
    202 / 1000 < scalarNewtonIter example1Fun 0 2 - 1 ∧
      scalarNewtonIter example1Fun 0 2 - 1 < 212 / 1000 := by
  rw [scalarNewtonIter_succ _ _ 1]
  set x₁ := scalarNewtonIter example1Fun 0 1
  have hx₁_eq : x₁ = Real.exp 1 - 1 := scalarNewtonIter_example1Fun_zero_one
  set δ := x₁ - 1
  have hδ_gt : (7182818283 : ℝ) / 10000000000 < δ := by
    dsimp only [δ]; rw [hx₁_eq]; linarith [Real.exp_one_gt_d9]
  have hδ_lt : δ < (7182818286 : ℝ) / 10000000000 := by
    dsimp only [δ]; rw [hx₁_eq]; linarith [Real.exp_one_lt_d9]
  constructor
  · have hlow := example1_newton_step_lower_bound_cubic (x := x₁) (by linarith) (by linarith)
    have hsq : ((71828 : ℝ) / 100000) ^ 2 < δ ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hcub : ((71828 : ℝ) / 100000) ^ 3 < δ ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hden_sq : (4 + δ) ^ 2 < ((471829 : ℝ) / 100000) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have hc : (202 / 1000 : ℝ) * ((471829 : ℝ) / 100000) ^ 2 <
        8 * ((71828 : ℝ) / 100000) ^ 2 + ((71828 : ℝ) / 100000) ^ 3 := by norm_num
    have hdiv : 202 / 1000 < (8 * δ ^ 2 + δ ^ 3) / (4 + δ) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    exact hdiv.trans hlow
  · rw [scalarNewtonStep_example1Fun]
    have hexp_ge := one_add_add_half_sq_le_exp (u := δ / 2) (by linarith)
    have hbase : (14236 : ℝ) / 10000 < 1 + δ / 2 + (δ / 2) ^ 2 / 2 := by nlinarith
    have hexp_δ : ((14236 : ℝ) / 10000) ^ 2 < Real.exp δ := by
      have hp := pow_lt_pow_left₀ hbase (by norm_num) (by decide : 2 ≠ 0)
      have hexp2 : Real.exp (δ / 2) ^ 2 = Real.exp δ := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [pow_le_pow_left₀ (by positivity) hexp_ge 2]
    have hinv : Real.exp (1 - x₁) < (((14236 : ℝ) / 10000) ^ 2)⁻¹ := by
      rw [show 1 - x₁ = -δ by dsimp [δ]; ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_δ
    have hinv_num : (((14236 : ℝ) / 10000) ^ 2)⁻¹ < (4935 : ℝ) / 10000 := by norm_num
    dsimp only [δ] at hδ_lt; linarith

/-- For every `n ≥ 1`, ASIS beats Newton in error on `example1Fun` from `x₀ = 0`. -/
theorem abs_scalarAsisIter_example1Fun_lt_newton {n : ℕ} (hn : 1 ≤ n) :
    |scalarAsisIter example1Fun 0 n - 1| < |scalarNewtonIter example1Fun 0 n - 1| := by
  rcases eq_or_lt_of_le hn with rfl | hgt1
  · exact abs_scalarAsisIter_example1Fun_one_lt_newton
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hf0 : example1Fun 0 ≠ 0 := (example1Fun_neg_iff.mpr zero_lt_one).ne
    have hdf0 : deriv example1Fun 0 ≠ 0 := by rw [deriv_example1Fun]; positivity
    have hind : ∀ m : ℕ,
        1 - scalarAsisIter example1Fun 0 (m + 2) < 96 / 1000 ∧
        scalarNewtonIter example1Fun 0 (m + 2) - 1 < 212 / 1000 ∧
        (47 / 50) * (1 - scalarAsisIter example1Fun 0 (m + 2)) <
          (9 / 20) * (scalarNewtonIter example1Fun 0 (m + 2) - 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨example1_asis_err_two_lt, example1_newton_err_two_bounds.2, ?_⟩
        linarith [example1_asis_err_two_lt, example1_newton_err_two_bounds.1]
      | succ m ih =>
        rcases ih with ⟨hε_lt, hδ_lt, hscale⟩
        set xm := scalarAsisIter example1Fun 0 (m + 2)
        set ym := scalarNewtonIter example1Fun 0 (m + 2)
        have hxm0 : 0 ≤ xm := (scalarAsisIter_example1Fun_strictMono_and_lt_one (m + 2)).1
        have hxm1 : xm < 1 := (scalarAsisIter_example1Fun_strictMono_and_lt_one (m + 1)).2.2
        have hym1 : 1 < ym :=
          (scalarNewtonIter_example1Fun_gt_one_and_decreasing (by omega : 1 ≤ m + 2)).1
        have hym_dec : scalarNewtonIter example1Fun 0 (m + 3) < ym :=
          (scalarNewtonIter_example1Fun_gt_one_and_decreasing (by omega : 1 ≤ m + 2)).2
        have hA_step : 1 - scalarAsisIter example1Fun 0 (m + 3) < (47 / 50) * (1 - xm) ^ 2 := by
          rw [show m + 3 = (m + 2) + 1 by omega,
            scalarAsisIter_succ_eq_dampedSteffensenStep hf0 hdf0 (m + 2)]
          exact example1_asis_quadratic_step_bound hxm0 hxm1 hε_lt.le
        have hN_step : (9 / 20) * (ym - 1) ^ 2 < scalarNewtonIter example1Fun 0 (m + 3) - 1 := by
          rw [show m + 3 = (m + 2) + 1 by omega, scalarNewtonIter_succ]
          have hlow := example1_newton_step_lower_bound hym1 (by linarith)
          have hdenom_lt : (9 / 20) * (4 + (ym - 1)) ^ 2 < 8 := by nlinarith
          have h8 : (9 / 20) * (ym - 1) ^ 2 < (8 * (ym - 1) ^ 2) / (4 + (ym - 1)) ^ 2 := by
            rw [lt_div_iff₀ (by positivity)]
            have hmul := mul_lt_mul_of_pos_right hdenom_lt (sq_pos_of_pos (sub_pos.mpr hym1))
            linarith
          exact h8.trans hlow
        have hε_pos : 0 < 1 - xm := sub_pos.mpr hxm1
        refine ⟨by nlinarith, by linarith, ?_⟩
        have hsq_lt : ((47 / 50) * (1 - xm)) ^ 2 < ((9 / 20) * (ym - 1)) ^ 2 :=
          pow_lt_pow_left₀ hscale (by positivity) (by decide)
        nlinarith
    rcases hind k with ⟨_, _, hscale⟩
    have hA1 : scalarAsisIter example1Fun 0 (k + 2) < 1 :=
      (scalarAsisIter_example1Fun_strictMono_and_lt_one (k + 1)).2.2
    have hN1 : 1 < scalarNewtonIter example1Fun 0 (k + 2) :=
      (scalarNewtonIter_example1Fun_gt_one_and_decreasing (by omega)).1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hA1), abs_of_pos (sub_pos.mpr hN1)]
    linarith

/-! ### 3. Second Scalar Benchmark: Rescaled Equation $f_2(x) = \exp(2x - 1) - 1$ -/

/-- The rescaled scalar benchmark function $f_2(x) = \exp(2x - 1) - 1$. -/
noncomputable def example2Fun (x : ℝ) : ℝ := Real.exp (2 * x - 1) - 1

theorem example2Fun_def : example2Fun = fun x ↦ Real.exp (2 * x - 1) - 1 := rfl

@[simp, grind =]
theorem example2Fun_apply (x : ℝ) : example2Fun x = Real.exp (2 * x - 1) - 1 := rfl

/-- Pointwise rescaling relation `example2Fun x = example1Fun (2 * x)`. -/
theorem example2Fun_eq_example1Fun_mul (x : ℝ) : example2Fun x = example1Fun (2 * x) := rfl

/-- Exact representation `example2Fun = rescaledFun (1 / 2) 1 example1Fun`. -/
theorem example2Fun_eq_rescaledFun : example2Fun = rescaledFun (1 / 2) 1 example1Fun := by
  ext x; rw [rescaledFun_apply, example2Fun_apply, example1Fun_apply]; ring_nf

/-- Unique real root characterization `example2Fun x = 0 ↔ x = 1 / 2`. -/
@[grind =]
theorem example2Fun_eq_zero_iff {x : ℝ} : example2Fun x = 0 ↔ x = 1 / 2 := by
  rw [example2Fun_eq_example1Fun_mul, example1Fun_eq_zero_iff]
  constructor <;> intro h <;> linarith

@[simp, grind =]
theorem deriv_example2Fun (x : ℝ) : deriv example2Fun x = 2 * Real.exp (2 * x - 1) := by
  rw [example2Fun_eq_rescaledFun, deriv_rescaledFun (by norm_num), deriv_example1Fun]; ring_nf

/-- Exact coincidence of the adimensional forms of `example2Fun` and `example1Fun` at `x₀ = 0`. -/
theorem scalarAdimForm_example2Fun_zero :
    scalarAdimForm example2Fun 0 = scalarAdimForm example1Fun 0 := by
  ext s
  simpa [example2Fun_eq_rescaledFun] using
    scalarAdimForm_rescaledFun (c := 1 / 2) (k := 1) (by norm_num) (by norm_num) example1Fun 0 s

/-- Exact coincidence of the dual ASIS iterates on `example2Fun` and `example1Fun` at `x₀ = 0`. -/
theorem scalarAsisDualIter_example2Fun_zero (n : ℕ) :
    scalarAsisDualIter example2Fun 0 n = scalarAsisDualIter example1Fun 0 n := by
  simpa [example2Fun_eq_rescaledFun] using
    scalarAsisDualIter_rescaledFun (c := 1 / 2) (k := 1) (by norm_num) (by norm_num) example1Fun 0 n

/-- Exact halving of Newton iterates on `example2Fun` from `x₀ = 0`. -/
theorem scalarNewtonIter_example2Fun_zero (n : ℕ) :
    scalarNewtonIter example2Fun 0 n = (1 / 2) * scalarNewtonIter example1Fun 0 n := by
  simpa [example2Fun_eq_rescaledFun] using
    scalarNewtonIter_rescaledFun (c := 1 / 2) (k := 1) (by norm_num) (by norm_num) example1Fun 0 n

/-- Exact halving of Newton's errors on `example2Fun` relative to `example1Fun`. -/
theorem abs_scalarNewtonIter_example2Fun_sub (n : ℕ) :
    |scalarNewtonIter example2Fun 0 n - 1 / 2| =
      (1 / 2) * |scalarNewtonIter example1Fun 0 n - 1| := by
  rw [scalarNewtonIter_example2Fun_zero,
    show (1 / 2 : ℝ) * scalarNewtonIter example1Fun 0 n - 1 / 2 =
      (1 / 2) * (scalarNewtonIter example1Fun 0 n - 1) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Exact halving of primal ASIS iterates on `example2Fun` from `x₀ = 0`. -/
theorem scalarAsisIter_example2Fun_zero (n : ℕ) :
    scalarAsisIter example2Fun 0 n = (1 / 2) * scalarAsisIter example1Fun 0 n := by
  simpa [example2Fun_eq_rescaledFun] using
    scalarAsisIter_rescaledFun (c := 1 / 2) (k := 1) (by norm_num) (by norm_num) example1Fun 0 n

/-- Exact halving of primal ASIS errors on `example2Fun` relative to `example1Fun`. -/
theorem abs_scalarAsisIter_example2Fun_sub (n : ℕ) :
    |scalarAsisIter example2Fun 0 n - 1 / 2| =
      (1 / 2) * |scalarAsisIter example1Fun 0 n - 1| := by
  rw [scalarAsisIter_example2Fun_zero,
    show (1 / 2 : ℝ) * scalarAsisIter example1Fun 0 n - 1 / 2 =
      (1 / 2) * (scalarAsisIter example1Fun 0 n - 1) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Global convergence `scalarNewtonIter example2Fun 0 → 1 / 2`. -/
theorem tendsto_scalarNewtonIter_example2Fun_zero :
    Tendsto (scalarNewtonIter example2Fun 0) atTop (𝓝 (1 / 2)) := by
  rw [funext scalarNewtonIter_example2Fun_zero]
  simpa using tendsto_scalarNewtonIter_example1Fun_zero.const_mul (1 / 2 : ℝ)

/-- Global convergence `scalarAsisIter example2Fun 0 → 1 / 2`. -/
theorem tendsto_scalarAsisIter_example2Fun_zero :
    Tendsto (scalarAsisIter example2Fun 0) atTop (𝓝 (1 / 2)) := by
  rw [funext scalarAsisIter_example2Fun_zero]
  simpa using tendsto_scalarAsisIter_example1Fun_zero.const_mul (1 / 2 : ℝ)

/-- At step `1` from `x₀ = 0`, ASIS has strictly smaller error than Newton on `example2Fun`. -/
theorem abs_scalarAsisIter_example2Fun_one_lt_newton :
    |scalarAsisIter example2Fun 0 1 - 1 / 2| < |scalarNewtonIter example2Fun 0 1 - 1 / 2| := by
  rw [abs_scalarAsisIter_example2Fun_sub, abs_scalarNewtonIter_example2Fun_sub]
  exact mul_lt_mul_of_pos_left abs_scalarAsisIter_example1Fun_one_lt_newton (by norm_num)

/-- For every `n ≥ 1`, ASIS beats Newton in error on `example2Fun` from `x₀ = 0`. -/
theorem abs_scalarAsisIter_example2Fun_lt_newton {n : ℕ} (hn : 1 ≤ n) :
    |scalarAsisIter example2Fun 0 n - 1 / 2| < |scalarNewtonIter example2Fun 0 n - 1 / 2| := by
  rw [abs_scalarAsisIter_example2Fun_sub, abs_scalarNewtonIter_example2Fun_sub]
  exact mul_lt_mul_of_pos_left (abs_scalarAsisIter_example1Fun_lt_newton hn) (by norm_num)

/-! #### 3a. Scale Breakdown of Classic Steffensen on `example2Fun` and General `f₁(cx)` -/

/-- Closed form of the first classic Steffensen iterate on `example2Fun` from `x₀ = 0`. -/
theorem scalarSteffensenIter_example2Fun_zero_one :
    scalarSteffensenIter example2Fun 0 1 =
      Real.exp 1 * (1 - Real.exp (-1)) ^ 2 / (1 - Real.exp (-2 * (1 - Real.exp (-1)))) := by
  rw [funext example2Fun_eq_example1Fun_mul]
  exact steffensen_rescaled_example1Fun_step_zero zero_lt_two

/-- Exact ratio between step `1` of classic Steffensen on `example2Fun` and on `example1Fun`. -/
theorem scalarSteffensenIter_example2Fun_one_eq_div :
    scalarSteffensenIter example2Fun 0 1 =
      scalarSteffensenIter example1Fun 0 1 / (1 + Real.exp (-(1 - Real.exp (-1)))) := by
  rw [scalarSteffensenIter_example2Fun_zero_one, scalarSteffensenIter_example1Fun_zero_one]
  set h := 1 - Real.exp (-1)
  have hh_pos : 0 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_half]
  have hexp2 : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hden1 : 1 - Real.exp (-h) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)]
  have hden2 : 1 + Real.exp (-h) ≠ 0 := by positivity
  have hden3 : 1 - Real.exp (-2 * h) = (1 - Real.exp (-h)) * (1 + Real.exp (-h)) := by
    rw [hexp2]; ring
  rw [hden3]; field_simp [hden1, hden2]

/-- Classic Steffensen fails scale equivariance on `example2Fun`: step `1` strictly exceeds half
of step `1` on `example1Fun`, and in particular is unequal to `(1 / 2) * x₁^{(1)}`. -/
theorem half_mul_lt_scalarSteffensenIter_example2Fun_one :
    (1 / 2) * scalarSteffensenIter example1Fun 0 1 < scalarSteffensenIter example2Fun 0 1 := by
  rw [scalarSteffensenIter_example2Fun_one_eq_div]
  have hx1_pos : 0 < scalarSteffensenIter example1Fun 0 1 :=
    lt_trans zero_lt_one (one_lt_scalarNewtonIter_example1Fun_zero_one.trans
      scalarNewtonIter_lt_scalarSteffensenIter_example1Fun_one)
  set h := 1 - Real.exp (-1)
  have hh_pos : 0 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_half]
  have hexp_lt : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Scale-equivariance breakdown `scalarSteffensenIter example2Fun 0 1 ≠
(1 / 2) * scalarSteffensenIter example1Fun 0 1`. -/
theorem scalarSteffensenIter_example2Fun_one_ne :
    scalarSteffensenIter example2Fun 0 1 ≠ (1 / 2) * scalarSteffensenIter example1Fun 0 1 :=
  half_mul_lt_scalarSteffensenIter_example2Fun_one.ne'

/-- Step `1` of classic Steffensen on `example2Fun` jumps past `3 / 2` (`x₁ > 1.5`), more than
doubling the initial error `|0 - 1 / 2| = 1 / 2`. -/
theorem three_halves_lt_scalarSteffensenIter_example2Fun_one :
    3 / 2 < scalarSteffensenIter example2Fun 0 1 := by
  rw [scalarSteffensenIter_example2Fun_zero_one]
  set h := 1 - Real.exp (-1)
  have hh_gt : (63212 : ℝ) / 100000 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_d9]
  have hh_lt : h < (63213 : ℝ) / 100000 := by dsimp only [h]; linarith [Real.exp_neg_one_gt_d9]
  have hexp2h_lt : Real.exp (2 * h) < (358 : ℝ) / 100 := by
    have hup := exp_lt_four_add_div_four_sub_sq (u := h) (by linarith) (by linarith)
    have h4h : 0 < 4 - h := by linarith
    have hfrac_nonneg : 0 ≤ (4 + h) / (4 - h) := div_nonneg (by linarith) h4h.le
    have hfrac : (4 + h) / (4 - h) < (13755 : ℝ) / 10000 := by
      rw [div_lt_iff₀ h4h]; linarith
    have hp2 : Real.exp h < ((13755 : ℝ) / 10000) ^ 2 :=
      hup.trans (pow_lt_pow_left₀ hfrac hfrac_nonneg (by decide))
    have hp4 := pow_lt_pow_left₀ hp2 (Real.exp_nonneg h) (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul, show (2 : ℕ) * h = 2 * h by ring, ← pow_mul] at hp4
    have hnum : ((13755 : ℝ) / 10000) ^ (2 * 2) < (358 : ℝ) / 100 := by norm_num
    linarith
  have hexp_neg_gt : (100 : ℝ) / 358 < Real.exp (-2 * h) := by
    have hinv := inv_strictAnti₀ (Real.exp_pos (2 * h)) hexp2h_lt
    rw [← Real.exp_neg, show -(2 * h) = -2 * h by ring] at hinv
    have hinv_eq : ((358 : ℝ) / 100)⁻¹ = 100 / 358 := by norm_num
    linarith
  have hden_pos : 0 < 1 - Real.exp (-2 * h) := by
    linarith [Real.exp_lt_one_iff.mpr (show -2 * h < 0 by linarith)]
  rw [lt_div_iff₀ hden_pos]
  have hprod : 3 / 2 * (1 - (100 : ℝ) / 358) < (271828 : ℝ) / 100000 * (63212 / 100000) ^ 2 := by
    norm_num
  have hsq : ((63212 : ℝ) / 100000) ^ 2 < h ^ 2 :=
    pow_lt_pow_left₀ hh_gt (by norm_num) (by decide)
  have hmul : (271828 : ℝ) / 100000 * ((63212 : ℝ) / 100000) ^ 2 < Real.exp 1 * h ^ 2 :=
    mul_lt_mul'' (by linarith [Real.exp_one_gt_d9]) hsq (by norm_num) (by norm_num)
  linarith

/-- On `example2Fun` from `x₀ = 0`, step `1` of classic Steffensen has error strictly exceeding
the initial error `1 / 2` (in fact `> 1`). -/
theorem one_half_lt_abs_scalarSteffensenIter_example2Fun_one_sub :
    1 / 2 < |scalarSteffensenIter example2Fun 0 1 - 1 / 2| := by
  have h32 := three_halves_lt_scalarSteffensenIter_example2Fun_one
  rw [abs_of_pos (by linarith)]; linarith

/-- Under arbitrary positive variable rescaling `f_c(x) = example1Fun (c * x)` (`0 < c`, root
`1 / c`), step `1` of classic Steffensen from `0` always exceeds `1`, whereas ASIS scales linearly
as `c⁻¹ * scalarAsisIter example1Fun 0 1`. -/
theorem scalarSteffensenIter_rescaled_example1Fun_one_gt_one {c : ℝ} (hc : 0 < c) :
    1 < scalarSteffensenIter (fun x ↦ example1Fun (c * x)) 0 1 ∧
      scalarAsisIter (fun x ↦ example1Fun (c * x)) 0 1 =
        c⁻¹ * scalarAsisIter example1Fun 0 1 := by
  have hfun : (fun x ↦ example1Fun (c * x)) = rescaledFun c⁻¹ 1 example1Fun := by
    ext x; rw [rescaledFun_apply, one_mul, div_inv_eq_mul, mul_comm]
  refine ⟨?_, by
    rw [hfun]
    simpa using scalarAsisIter_rescaledFun (inv_ne_zero hc.ne') one_ne_zero example1Fun 0 1⟩
  rw [steffensen_rescaled_example1Fun_step_zero hc]
  set h := 1 - Real.exp (-1)
  have hh_gt : (632 : ℝ) / 1000 < h := by dsimp only [h]; linarith [Real.exp_neg_one_lt_d9]
  have hden_pos : 0 < 1 - Real.exp (-c * h) := by
    linarith [Real.exp_lt_one_iff.mpr (show -c * h < 0 by nlinarith)]
  have hden_lt_one : 1 - Real.exp (-c * h) < 1 := by linarith [Real.exp_pos (-c * h)]
  rw [one_lt_div hden_pos]
  have hsq : ((632 : ℝ) / 1000) ^ 2 < h ^ 2 :=
    pow_lt_pow_left₀ hh_gt (by norm_num) (by decide)
  have hmul : (2718 : ℝ) / 1000 * ((632 : ℝ) / 1000) ^ 2 < Real.exp 1 * h ^ 2 :=
    mul_lt_mul'' (by linarith [Real.exp_one_gt_d9]) hsq (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) < 2718 / 1000 * (632 / 1000) ^ 2 by norm_num]

end Papers.arxiv_2106_07603
