module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.SchrodingerNeumannSeries

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Linear Schrödinger Benchmark Problems and Analytical Boundary Transform Evaluations

Formalization of the Dirichlet and Neumann linear Schrödinger benchmark initial-boundary value
problems in §§6.1–6.2 and the analytical boundary time-transform evaluation in §7 of
Cisneros–Deconinck (`arXiv:2112.01631v1`), formalized under standard Lean axioms.

## Main declarations

* `lsDirichletBenchmarkPhi`, `lsDirichletBenchmarkPhi_zero`, `lsDirichletBenchmarkPhi_one`,
  `lsDirichletBenchmarkPhi_corner_compat`: Dirichlet benchmark initial profile
  `φ(x) = 2(6 + 5i) x - 10(1 + i) x^2 + (1/2) sin(4 π x^3)` on `(0, 1)` and exact corner
  compatibility with `u₀ = 0` and `v₀ = 2`.
* `timeTransform_zero_profile`, `timeTransform_two_profile`,
  `exp_neg_mul_timeTransform_two_profile`, `lsSeriesSol_dirichletBenchmark_bc`,
  `erratum_ls_sec7_g0_factor`, `erratum_ls_sec7_g0_factor_lsMode`: closed-form boundary time
  transforms for `u₀ = 0` and `v₀ = 2`, evaluation of `lsSeriesSol`, and genuine-carrier
  counterexamples for the §7 damped-vs-undamped `g₀(W_ℓ, T)` discrepancy.
* `lsNeumannBenchmarkPhi`, `lsDirichletBenchmarkPhi_re`, `hasDerivAt_lsNeumannBenchmarkPhi`,
  `deriv_lsNeumannBenchmarkPhi`, `deriv_lsNeumannBenchmarkPhi_zero`,
  `deriv_lsNeumannBenchmarkPhi_one`, `lsNeumannBenchmarkPhi_bc_compat`: Neumann benchmark initial
  profile `φ(x) = 12 x - 10 x^2 + (1/2) sin(4 π x^3)` and exact boundary-derivative compatibility
  with `u₁ = 12` and `v₁ = 6π - 8`.

## Source correspondence

* `main.tex:1649–1656` (`\eqref{LS_numerical1_FI}`): `lsDirichletBenchmarkPhi`,
  `lsDirichletBenchmarkPhi_zero`, `lsDirichletBenchmarkPhi_one`,
  `lsDirichletBenchmarkPhi_corner_compat`.
* `main.tex:1752–1760` (`\eqref{LS_numerical1_FI_N}`): `lsNeumannBenchmarkPhi`,
  `lsDirichletBenchmarkPhi_re`, `hasDerivAt_lsNeumannBenchmarkPhi`, `deriv_lsNeumannBenchmarkPhi`,
  `deriv_lsNeumannBenchmarkPhi_zero`, `deriv_lsNeumannBenchmarkPhi_one`,
  `lsNeumannBenchmarkPhi_bc_compat`.
* `main.tex:1802` (§7 computational comparison analytical boundary evaluation):
  `timeTransform_zero_profile`, `timeTransform_two_profile`,
  `exp_neg_mul_timeTransform_two_profile`, `lsSeriesSol_dirichletBenchmark_bc`.

## Formalization notes

* `main.tex:1802` (§7): In evaluating the Dirichlet series `\eqref{class_soln_LS_centered_FI}` for
  the benchmark problem `\eqref{LS_numerical1_FI}` (`u^{(0)}(t) = 0`, `v^{(0)}(t) = 2`), the prose
  writes `g_0(W_ℓ, T) = 2(1 - e^{-W_ℓ T}) / W_ℓ`. Because `g_0(W, T) = ∫_0^T e^{W t} v^{(0)}(t) dt`
  by `\eqref{G}` and `main.tex:1645`, the undamped transform is `g_0(W_ℓ, T) = 2(e^{W_ℓ T} - 1) /
  W_ℓ` (`timeTransform_two_profile`), while `2(1 - e^{-W_ℓ T}) / W_ℓ` is the damped product
  `e^{-W_ℓ T} g_0(W_ℓ, T)` after multiplying by the outer factor `e^{-W_ℓ T}` in
  `\eqref{class_soln_LS_centered_FI}` (`exp_neg_mul_timeTransform_two_profile`,
  `lsSeriesSol_dirichletBenchmark_bc`). Witnessed by `erratum_ls_sec7_g0_factor` at `W = 1, T = 1`
  and on the benchmark Schrödinger mode `L = 1, N = 1, ℓ = 1, T = π / 4 ∈ [10⁻², 10¹]` in
  `erratum_ls_sec7_g0_factor_lsMode`.
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma exp_neg_mul_exp (a : ℂ) : exp (-a) * exp a = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, exp_zero]

private lemma hasDerivAt_ofReal_mul (W : ℂ) (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ W * ↑τ) W t := by
  simpa using (hasDerivAt_const t W).fun_mul (ofRealCLM.hasDerivAt (x := t))

/-! ### Benchmark Profiles and Closed-Form Boundary Time Transforms -/

section BenchmarksAndAnalyticalEvaluation

/-- Initial profile `φ(x) = 2(6 + 5i) x - 10(1 + i) x^2 + (1/2) sin(4 π x^3)` for the Dirichlet
linear Schrödinger benchmark on `(0, 1)`. -/
def lsDirichletBenchmarkPhi (x : ℝ) : ℂ :=
  2 * (6 + 5 * I) * ↑x - 10 * (1 + I) * ↑x ^ 2 + (Real.sin (4 * π * x ^ 3) / 2 : ℝ)

/-- Definitional formula for `lsDirichletBenchmarkPhi`. -/
theorem lsDirichletBenchmarkPhi_def : lsDirichletBenchmarkPhi = fun (x : ℝ) ↦
    2 * (6 + 5 * I) * ↑x - 10 * (1 + I) * ↑x ^ 2 + (Real.sin (4 * π * x ^ 3) / 2 : ℝ) := by
  rfl

/-- Evaluation of `lsDirichletBenchmarkPhi`. -/
@[simp, grind =]
theorem lsDirichletBenchmarkPhi_apply (x : ℝ) : lsDirichletBenchmarkPhi x =
    2 * (6 + 5 * I) * ↑x - 10 * (1 + I) * ↑x ^ 2 + (Real.sin (4 * π * x ^ 3) / 2 : ℝ) := by
  rfl

/-- Left-endpoint corner compatibility `lsDirichletBenchmarkPhi 0 = 0` matching `u₀ = 0`. -/
theorem lsDirichletBenchmarkPhi_zero : lsDirichletBenchmarkPhi 0 = 0 := by
  simp [lsDirichletBenchmarkPhi_apply]

/-- Right-endpoint corner compatibility `lsDirichletBenchmarkPhi 1 = 2` matching `v₀ = 2`. -/
theorem lsDirichletBenchmarkPhi_one : lsDirichletBenchmarkPhi 1 = 2 := by
  rw [lsDirichletBenchmarkPhi_apply]
  have hsin : Real.sin (4 * π * 1 ^ 3) = 0 := by
    rw [show 4 * π * (1 : ℝ) ^ 3 = ((4 : ℕ) : ℝ) * π by ring, Real.sin_nat_mul_pi]
  rw [hsin]; push_cast; ring

/-- Combined corner compatibility of `lsDirichletBenchmarkPhi` with `u₀ = 0` and `v₀ = 2`. -/
theorem lsDirichletBenchmarkPhi_corner_compat :
    lsDirichletBenchmarkPhi 0 = 0 ∧ lsDirichletBenchmarkPhi 1 = 2 :=
  ⟨lsDirichletBenchmarkPhi_zero, lsDirichletBenchmarkPhi_one⟩

/-- Temporal transform of the identically zero boundary profile `u₀ = 0`. -/
theorem timeTransform_zero_profile (W : ℂ) (T : ℝ) :
    timeTransform (fun _ ↦ (0 : ℂ)) W 0 T = 0 := by
  simp [timeTransform_apply]

/-- Undamped temporal transform `g₀(W, T) = 2 (e^{W T} - 1) / W` of the constant boundary profile
`v₀ = 2` for `W ≠ 0`. -/
theorem timeTransform_two_profile {W : ℂ} (hW : W ≠ 0) (T : ℝ) :
    timeTransform (fun _ ↦ (2 : ℂ)) W 0 T = 2 * (exp (W * ↑T) - 1) / W := by
  rw [timeTransform_apply]
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun τ : ℝ ↦ 2 * exp (W * ↑τ) / W) (exp (W * ↑t) * 2) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_exp _).comp t (hasDerivAt_ofReal_mul W t)).const_mul 2).div_const W
    exact h1.congr_deriv (by field_simp [hW])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ exp (W * ↑t) * (2 : ℂ)).intervalIntegrable 0 T)]
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one]; ring

/-- Closed-form damped product `e^{-W T} g₀(W, T) = 2 (1 - e^{-W T}) / W` for the constant
boundary profile `v₀ = 2` and `W ≠ 0`. -/
theorem exp_neg_mul_timeTransform_two_profile {W : ℂ} (hW : W ≠ 0) (T : ℝ) :
    exp (-W * ↑T) * timeTransform (fun _ ↦ (2 : ℂ)) W 0 T =
      2 * (1 - exp (-W * ↑T)) / W := by
  rw [timeTransform_two_profile hW T]
  have hcancel : exp (-W * ↑T) * exp (W * ↑T) = 1 := by rw [neg_mul, exp_neg_mul_exp]
  calc exp (-W * ↑T) * (2 * (exp (W * ↑T) - 1) / W)
      = 2 * (exp (-W * ↑T) * exp (W * ↑T) - exp (-W * ↑T)) / W := by ring
    _ = 2 * (1 - exp (-W * ↑T)) / W := by rw [hcancel]

/-- Closed-form evaluation of the Dirichlet discrete sine series `lsSeriesSol` for the constant
benchmark boundary data `u₀ = 0` and `v₀ = 2` on `(0, L)` (`L > 0`). -/
theorem lsSeriesSol_dirichletBenchmark_bc {L : ℝ} (hL : 0 < L) (N : ℕ) (φ : ℤ → ℂ)
    (n : ℤ) (T : ℝ) :
    lsSeriesSol L N φ (fun _ ↦ (0 : ℂ)) (fun _ ↦ (2 : ℂ)) n T =
      let h := meshStep L N
      ∑ ℓ ∈ Finset.Icc 1 N, sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) *
        (exp (-lsDispersion h (↑π * ↑ℓ / ↑L) * ↑T) * lsFourierSineCoeff L N φ ℓ +
          (I / (↑L * ↑h)) * sin (↑π * ↑ℓ * ↑h / ↑L) * (-1 : ℂ) ^ (ℓ + 1) *
            (2 * (1 - exp (-lsDispersion h (↑π * ↑ℓ / ↑L) * ↑T)) /
              lsDispersion h (↑π * ↑ℓ / ↑L))) := by
  rw [lsSeriesSol_def]; dsimp only
  let h := meshStep L N
  have hh : 0 < h := meshStep_pos hL N
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  simp only [Finset.mem_Icc] at hℓ
  let W : ℂ := lsDispersion h (↑π * ↑ℓ / ↑L)
  have hW_ne : W ≠ 0 := by
    dsimp only [W]; rw [lsDispersion_eq_cos]
    have harg : (↑π * ↑ℓ / ↑L : ℂ) * ↑h = ((π * ↑ℓ / ((N : ℝ) + 1) : ℝ) : ℂ) := by
      dsimp only [h]; rw [meshStep_apply]; push_cast
      field_simp [ofReal_ne_zero.mpr hL.ne',
        (show ((N : ℂ) + 1) ≠ 0 by exact_mod_cast (Nat.succ_pos N).ne')]
    have hcos_lt : Real.cos (π * ↑ℓ / ((N : ℝ) + 1)) < 1 := by
      have hpos : 0 < π * (ℓ : ℝ) / ((N : ℝ) + 1) := by
        have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.1
        positivity
      have hlt : π * (ℓ : ℝ) / ((N : ℝ) + 1) < 2 * π := by
        have hle : (ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hℓ.2
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      by_contra hge
      have heq1 : Real.cos (π * ↑ℓ / ((N : ℝ) + 1)) = 1 :=
        le_antisymm (Real.cos_le_one _) (not_lt.mp hge)
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp heq1
      rcases lt_trichotomy m 0 with hm0 | rfl | hm0
      · have : (m : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hm0) (by positivity)
        linarith [Real.pi_pos]
      · linarith
      · have : 1 * (2 * π) ≤ (m : ℝ) * (2 * π) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm0) (by positivity)
        linarith [Real.pi_pos]
    have h1cos : (1 : ℂ) - cos ((↑π * ↑ℓ / ↑L) * ↑h) ≠ 0 := by
      rw [harg, ← ofReal_cos, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith
    exact mul_ne_zero (div_ne_zero I_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr hh.ne'))) h1cos
  change exp (-W * ↑T) * sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) *
    (lsFourierSineCoeff L N φ ℓ + (I / (↑L * ↑h)) * sin (↑π * ↑ℓ * ↑h / ↑L) *
      (timeTransform (fun _ ↦ (0 : ℂ)) W 0 T +
        (-1 : ℂ) ^ (ℓ + 1) * timeTransform (fun _ ↦ (2 : ℂ)) W 0 T)) =
    sin (↑π * ↑ℓ * ↑n * ↑h / ↑L) * (exp (-W * ↑T) * lsFourierSineCoeff L N φ ℓ +
      (I / (↑L * ↑h)) * sin (↑π * ↑ℓ * ↑h / ↑L) * (-1 : ℂ) ^ (ℓ + 1) *
        (2 * (1 - exp (-W * ↑T)) / W))
  rw [timeTransform_zero_profile, zero_add, ← exp_neg_mul_timeTransform_two_profile hW_ne T]
  ring

/-- Counterexample at `W = 1, T = 1` witnessing that the undamped boundary transform
`g₀(W, T) = timeTransform (fun _ ↦ 2) W 0 T` differs from the damped formula
`2 (1 - e^{-W T}) / W`. -/
theorem erratum_ls_sec7_g0_factor :
    timeTransform (fun _ ↦ (2 : ℂ)) 1 0 1 ≠ 2 * (1 - exp (-(1 : ℂ) * ↑(1 : ℝ))) / 1 := by
  rw [timeTransform_two_profile one_ne_zero 1]
  intro heq
  have hre := congrArg Complex.re heq
  rw [show (1 : ℂ) * ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    show -(1 : ℂ) * ((1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
    ← ofReal_exp, ← ofReal_exp] at hre
  simp only [div_one, one_re, sub_re, mul_re, ofReal_re, im_ofNat, re_ofNat] at hre
  have he1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  linarith [Real.exp_pos (-1)]

/-- Intended-domain counterexample on the Schrödinger benchmark grid (`L = 1, N = 1, ℓ = 1`) at
`T = π / 4 ∈ [10⁻², 10¹]` witnessing `g₀(W₁, T) ≠ 2 (1 - e^{-W₁ T}) / W₁`. -/
theorem erratum_ls_sec7_g0_factor_lsMode :
    let W₁ := lsDispersion (meshStep 1 1) (↑π * (1 : ℕ) / ↑(1 : ℝ))
    let T : ℝ := π / 4
    T ∈ Icc ((1 : ℝ) / 100) 10 ∧ W₁ ≠ 0 ∧
      timeTransform (fun _ ↦ (2 : ℂ)) W₁ 0 T ≠ 2 * (1 - exp (-W₁ * ↑T)) / W₁ := by
  intro W₁ T
  have hT_mem : T ∈ Icc ((1 : ℝ) / 100) 10 := by
    dsimp only [T]; constructor <;> linarith [Real.two_le_pi, Real.pi_le_four]
  have hW₁ : W₁ = 4 * I := by
    dsimp only [W₁]; rw [lsDispersion_eq_cos, meshStep_apply]
    have hcos : cos ((↑π * ↑(1 : ℕ) / ↑(1 : ℝ)) * ↑((1 : ℝ) / ((1 : ℕ) + 1))) = 0 := by
      rw [show (↑π * ↑(1 : ℕ) / ↑(1 : ℝ)) * ↑((1 : ℝ) / ((1 : ℕ) + 1)) = ((π / 2 : ℝ) : ℂ) by
        push_cast; ring, ← ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
    rw [hcos]; push_cast; norm_num; ring
  have hW₁_ne : W₁ ≠ 0 := by rw [hW₁]; exact mul_ne_zero (by norm_num) I_ne_zero
  refine ⟨hT_mem, hW₁_ne, ?_⟩
  rw [timeTransform_two_profile hW₁_ne T, hW₁]
  have hexp1 : exp (4 * I * ↑T) = -1 := by
    dsimp only [T]; rw [show 4 * I * ((π / 4 : ℝ) : ℂ) = ↑π * I by push_cast; ring, exp_pi_mul_I]
  have hexp2 : exp (-(4 * I) * ↑T) = -1 := by
    rw [show -(4 * I) * (T : ℂ) = -(4 * I * ↑T) by ring, exp_neg, hexp1]; norm_num
  rw [hexp1, hexp2]
  intro heq
  have hmul := congrArg (· * (4 * I)) heq
  have h4I : (4 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [div_mul_cancel₀ _ h4I, div_mul_cancel₀ _ h4I] at hmul
  norm_num at hmul

/-- Initial profile `φ(x) = 12 x - 10 x^2 + (1/2) sin(4 π x^3)` for the Neumann linear
Schrödinger benchmark on `(0, 1)`. -/
def lsNeumannBenchmarkPhi (x : ℝ) : ℝ :=
  12 * x - 10 * x ^ 2 + Real.sin (4 * π * x ^ 3) / 2

/-- Definitional formula for `lsNeumannBenchmarkPhi`. -/
theorem lsNeumannBenchmarkPhi_def : lsNeumannBenchmarkPhi = fun (x : ℝ) ↦
    12 * x - 10 * x ^ 2 + Real.sin (4 * π * x ^ 3) / 2 := by
  rfl

/-- Evaluation of `lsNeumannBenchmarkPhi`. -/
@[simp, grind =]
theorem lsNeumannBenchmarkPhi_apply (x : ℝ) : lsNeumannBenchmarkPhi x =
    12 * x - 10 * x ^ 2 + Real.sin (4 * π * x ^ 3) / 2 := by
  rfl

/-- The Neumann benchmark initial profile `lsNeumannBenchmarkPhi` is the real part of
`lsDirichletBenchmarkPhi`. -/
theorem lsDirichletBenchmarkPhi_re (x : ℝ) :
    (lsDirichletBenchmarkPhi x).re = lsNeumannBenchmarkPhi x := by
  rw [lsDirichletBenchmarkPhi_apply, lsNeumannBenchmarkPhi_apply]
  have hx2 : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← ofReal_pow, ofReal_re]
  have hx2_im : ((x : ℂ) ^ 2).im = 0 := by rw [← ofReal_pow, ofReal_im]
  simp only [add_re, sub_re, mul_re, mul_im, ofReal_re, ofReal_im, hx2, hx2_im,
    one_re, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-- Pointwise derivative of `lsNeumannBenchmarkPhi` on `ℝ`. -/
theorem hasDerivAt_lsNeumannBenchmarkPhi (x : ℝ) :
    HasDerivAt lsNeumannBenchmarkPhi
      (12 - 20 * x + 6 * π * x ^ 2 * Real.cos (4 * π * x ^ 3)) x := by
  have hd_lin : HasDerivAt (fun y : ℝ ↦ 12 * y) 12 x := by
    simpa using (hasDerivAt_id' x).const_mul 12
  have hd_quad : HasDerivAt (fun y : ℝ ↦ 10 * y ^ 2) (20 * x) x := by
    have h1 := ((hasDerivAt_pow 2 x).const_mul 10)
    exact h1.congr_deriv (by ring)
  have hd_arg : HasDerivAt (fun y : ℝ ↦ 4 * π * y ^ 3) (12 * π * x ^ 2) x := by
    have h1 := ((hasDerivAt_pow 3 x).const_mul (4 * π))
    exact h1.congr_deriv (by ring)
  have hd_sin : HasDerivAt (fun y : ℝ ↦ Real.sin (4 * π * y ^ 3) / 2)
      (6 * π * x ^ 2 * Real.cos (4 * π * x ^ 3)) x :=
    (((Real.hasDerivAt_sin _).comp x hd_arg).div_const 2).congr_deriv (by ring)
  exact ((hd_lin.sub hd_quad).add hd_sin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [lsNeumannBenchmarkPhi_apply])

/-- Closed-form derivative `deriv lsNeumannBenchmarkPhi x`. -/
theorem deriv_lsNeumannBenchmarkPhi (x : ℝ) :
    deriv lsNeumannBenchmarkPhi x =
      12 - 20 * x + 6 * π * x ^ 2 * Real.cos (4 * π * x ^ 3) :=
  (hasDerivAt_lsNeumannBenchmarkPhi x).deriv

/-- Left-endpoint Neumann derivative compatibility `deriv lsNeumannBenchmarkPhi 0 = 12` matching
`u₁ = 12`. -/
theorem deriv_lsNeumannBenchmarkPhi_zero : deriv lsNeumannBenchmarkPhi 0 = 12 := by
  rw [deriv_lsNeumannBenchmarkPhi]; norm_num

/-- Right-endpoint Neumann derivative compatibility `deriv lsNeumannBenchmarkPhi 1 = 6 * π - 8`
matching `v₁ = 6 * π - 8`. -/
theorem deriv_lsNeumannBenchmarkPhi_one : deriv lsNeumannBenchmarkPhi 1 = 6 * π - 8 := by
  rw [deriv_lsNeumannBenchmarkPhi]
  have hcos : Real.cos (4 * π * 1 ^ 3) = 1 := by
    rw [show 4 * π * (1 : ℝ) ^ 3 = ((2 : ℕ) : ℝ) * (2 * π) by ring, Real.cos_nat_mul_two_pi]
  rw [hcos]; ring

/-- Combined Neumann boundary-derivative compatibility of `lsNeumannBenchmarkPhi` at `x = 0` and
`x = 1`. -/
theorem lsNeumannBenchmarkPhi_bc_compat :
    deriv lsNeumannBenchmarkPhi 0 = 12 ∧ deriv lsNeumannBenchmarkPhi 1 = 6 * π - 8 :=
  ⟨deriv_lsNeumannBenchmarkPhi_zero, deriv_lsNeumannBenchmarkPhi_one⟩

end BenchmarksAndAnalyticalEvaluation

end

end Papers.arxiv_2112_01631

end
