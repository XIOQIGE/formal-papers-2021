module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Bateman and Havelock Functions, Saddle-Point Phases, Appendix B Paths, and Airy Reduction

This module formalizes the foundational definitions and exact identities from Section 1,
Section 2 (preliminaries), Section 3 (preliminaries), Section 4 (preliminaries), Section 6,
and Appendix B of R. B. Paris, *The asymptotic expansion of the Bateman and Havelock functions
of large order and argument* (`arXiv:2109.00529v1`):

1. **Section 1 (``, ``, ``)**:
   - The Bateman function
     $k_\nu(x) = \frac{2}{\pi} \int_0^{\pi/2} \cos(x\tan u - \nu u)\,\mathrm{d}u$
     (`batemanK`) and Havelock function
     $h_\nu(x) = \frac{2}{\pi} \int_0^{\pi/2} \sin(x\tan u - \nu u)\,\mathrm{d}u$ (`havelockH`).
   - Interval integrability on $[0, \pi/2]$, uniform bound $|k_\nu(x)| \le 1$ and
     $|h_\nu(x)| \le 1$, exact evaluations at $x = 0$, negative-argument integral representations
     (1.4) and Section 4, and the closed-form solutions $e^{-x}$ ($\nu = 0$) and
     $2x e^{-x}$ ($\nu = 2$) of Bateman's differential equation $x u''(x) = (x - \nu) u(x)$.
2. **Sections 2–4 Saddle-Point Phases (``, ``, ``,
   ``, ``)**:
   - Even integral representation (2.1) of $k_{ax}(x)$ and complex exponential representations of
     $k_{ax}(x)$ and $h_{ax}(x)$.
   - Phase functions $\phi(a, u) = \tan u - a u$ and $\psi(a, u) = i(\tan u - a u)$, saddle-point
     equation $\psi'(a, u) = i(\sec^2 u - a) = 0$ at $u_0 = \pm\arctan\sqrt{a-1}$ ($a > 1$),
     $u_0 = \pm i\,\mathrm{artanh}\sqrt{1-a}$ ($0 < a < 1$), and $u_0 = 0$ ($a = 1$).
   - Saddle phase constants $\phi(u_0) = \sqrt{a-1} - a\arctan\sqrt{a-1}$,
     $\Phi(a, x) = x\phi(u_0) + \pi/4$, $\Psi(a) = \sqrt{1-a} - a\,\mathrm{artanh}\sqrt{1-a} > 0$,
     and $\Omega(a) = \sqrt{1+a} + a\,\mathrm{artanh}(1/\sqrt{1+a}) > 0$.
3. **Appendix B (``, ``)**:
   - Steepest-descent path equation $\Im \psi(\xi + i\eta) = -c(a)$ for $a > 1$, where
     $c(a) = a\arctan\sqrt{a-1} - \sqrt{a-1} > 0$, explicit $\tanh^2\eta$ representation (B.1),
     and vertical asymptote $\Re(u) = \pm c(a)/a$ (B.2).
4. **Section 6 (``)**:
   - Uniform Airy scaling variable $\zeta(a)$,
     uniform Airy approximation (6.1) in terms of `Real.airyAi`, and reduction of (6.1) to the
     leading asymptotic terms of Theorems 1, 2, and 3 for $a > 1$, $0 < a < 1$, and $a = 1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real BigOperators Interval

namespace Papers.arxiv_2109_00529

/-! ### 1. Bateman and Havelock Integrals (Section 1) -/

/-- The Bateman function
$k_\nu(x) = \frac{2}{\pi} \int_0^{\pi/2} \cos(x\tan u - \nu u)\,\mathrm{d}u$
(Eq. 1.1, ``). -/
def batemanK (ν x : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u)

/-- Unfolding lemma for `batemanK`. -/
theorem batemanK_def (ν x : ℝ) :
    batemanK ν x =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u) := by
  rfl

/-- Pointwise evaluation lemma for `batemanK`. -/
theorem batemanK_apply (ν x : ℝ) :
    batemanK ν x =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u) := by
  rfl

/-- The Havelock function
$h_\nu(x) = \frac{2}{\pi} \int_0^{\pi/2} \sin(x\tan u - \nu u)\,\mathrm{d}u$
(Eq. 1.2, ``). -/
def havelockH (ν x : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u - ν * u)

/-- Unfolding lemma for `havelockH`. -/
theorem havelockH_def (ν x : ℝ) :
    havelockH ν x =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u - ν * u) := by
  rfl

/-- Pointwise evaluation lemma for `havelockH`. -/
theorem havelockH_apply (ν x : ℝ) :
    havelockH ν x =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u - ν * u) := by
  rfl

/-- Rising Pochhammer evaluation $(a)_k$ on $\mathbb{R}$ used in Eq. (1.5) and Theorems 1 and 4. -/
def pochhammerReal (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a

/-- Unfolding lemma for `pochhammerReal`. -/
theorem pochhammerReal_def (a : ℝ) (k : ℕ) :
    pochhammerReal a k = (ascPochhammer ℝ k).eval a := by
  rfl

@[simp]
theorem pochhammerReal_zero (a : ℝ) : pochhammerReal a 0 = 1 := by
  simp [pochhammerReal]

theorem pochhammerReal_succ (a : ℝ) (k : ℕ) :
    pochhammerReal a (k + 1) = pochhammerReal a k * (a + (k : ℝ)) := by
  simp [pochhammerReal, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast]

theorem pochhammerReal_eq_gamma_div {a : ℝ} (ha : 0 < a) (k : ℕ) :
    pochhammerReal a k = Real.Gamma (a + (k : ℝ)) / Real.Gamma a := by
  induction k with
  | zero =>
    simp [pochhammerReal_zero, div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ k ih =>
    have hpos : 0 < a + (k : ℝ) := by positivity
    rw [pochhammerReal_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one hpos.ne']
    ring

/-- The Bateman integrand $u \mapsto \cos(x\tan u - \nu u)$ is interval-integrable on
$[-\pi/2, \pi/2]$ and on $[0, \pi/2]$ for all $\nu, x \in \mathbb{R}$. -/
theorem intervalIntegrable_batemanIntegrand (ν x a b : ℝ)
    (ha : -Real.pi / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    IntervalIntegrable (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u)) (Ioo a b) := by
    refine Real.continuous_cos.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).sub (continuousOn_const.mul continuousOn_id)
    intro u hu
    refine (Real.continuousAt_tan.mpr ?_).continuousWithinAt
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne'
  have hae : AEStronglyMeasurable (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u))
      (volume.restrict (Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
  simpa using Real.abs_cos_le_one (x * Real.tan u - ν * u)

/-- The Havelock integrand $u \mapsto \sin(x\tan u - \nu u)$ is interval-integrable on
$[-\pi/2, \pi/2]$ and on $[0, \pi/2]$ for all $\nu, x \in \mathbb{R}$. -/
theorem intervalIntegrable_havelockIntegrand (ν x a b : ℝ)
    (ha : -Real.pi / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    IntervalIntegrable (fun u : ℝ ↦ Real.sin (x * Real.tan u - ν * u)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.sin (x * Real.tan u - ν * u)) (Ioo a b) := by
    refine Real.continuous_sin.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).sub (continuousOn_const.mul continuousOn_id)
    intro u hu
    refine (Real.continuousAt_tan.mpr ?_).continuousWithinAt
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne'
  have hae : AEStronglyMeasurable (fun u : ℝ ↦ Real.sin (x * Real.tan u - ν * u))
      (volume.restrict (Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
  simpa using Real.abs_sin_le_one (x * Real.tan u - ν * u)

/-- Uniform bound $|k_\nu(x)| \le 1$ for all $\nu, x \in \mathbb{R}$. -/
theorem abs_batemanK_le_one (ν x : ℝ) : |batemanK ν x| ≤ 1 := by
  rw [batemanK_def, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
  have hle : ‖∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u)‖ ≤
      (1 : ℝ) * |Real.pi / 2 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one (x * Real.tan u - ν * u)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos Real.pi_pos), one_mul] at hle
  calc 2 / Real.pi * |∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u)|
      ≤ 2 / Real.pi * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_pos.ne']

/-- Uniform bound $|h_\nu(x)| \le 1$ for all $\nu, x \in \mathbb{R}$. -/
theorem abs_havelockH_le_one (ν x : ℝ) : |havelockH ν x| ≤ 1 := by
  rw [havelockH_def, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
  have hle : ‖∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u - ν * u)‖ ≤
      (1 : ℝ) * |Real.pi / 2 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one (x * Real.tan u - ν * u)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos Real.pi_pos), one_mul] at hle
  calc 2 / Real.pi * |∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u - ν * u)|
      ≤ 2 / Real.pi * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_pos.ne']

/-- At $x = 0$ and $\nu = 0$, $k_0(0) = 1$. -/
@[simp]
theorem batemanK_zero_zero : batemanK 0 0 = 1 := by
  rw [batemanK_def]
  simp [Real.pi_pos.ne']

/-- At $x = 0$ and $\nu = 0$, $h_0(0) = 0$. -/
@[simp]
theorem havelockH_zero_zero : havelockH 0 0 = 0 := by
  rw [havelockH_def]
  simp

/-- Negative-argument integral identity (1.4) (``) and Section 4 (line 425):
$k_\nu(-x) = \frac{2}{\pi} \int_0^{\pi/2} \cos(x\tan u + \nu u)\,\mathrm{d}u$. -/
theorem batemanK_neg (ν x : ℝ) :
    batemanK ν (-x) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u + ν * u) := by
  rw [batemanK_def]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Real.cos_neg]
  congr 1
  ring

/-- Negative-argument integral identity for the Havelock function (Section 4, line 426):
$h_\nu(-x) = -\frac{2}{\pi} \int_0^{\pi/2} \sin(x\tan u + \nu u)\,\mathrm{d}u$. -/
theorem havelockH_neg (ν x : ℝ) :
    havelockH ν (-x) =
      -(2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.sin (x * Real.tan u + ν * u) := by
  rw [havelockH_def, neg_mul, neg_mul_eq_mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Real.sin_neg]
  congr 1
  ring

/-- Reflection symmetry $k_{-\nu}(-x) = k_\nu(x)$. -/
theorem batemanK_neg_neg (ν x : ℝ) : batemanK (-ν) (-x) = batemanK ν x := by
  rw [batemanK_neg, batemanK_def]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  ring

/-- Reflection antisymmetry $h_{-\nu}(-x) = -h_\nu(x)$. -/
theorem havelockH_neg_neg (ν x : ℝ) : havelockH (-ν) (-x) = -havelockH ν x := by
  rw [havelockH_neg, havelockH_def, neg_mul]
  congr 2
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  congr 1
  ring

/-- At $\nu = 0$, $k_0(x)$ is an even function of $x$: $k_0(-x) = k_0(x)$. -/
theorem batemanK_zero_neg (x : ℝ) : batemanK 0 (-x) = batemanK 0 x := by
  simpa only [neg_zero] using batemanK_neg_neg 0 x

/-- Even integral representation of the Bateman function on $[-\pi/2, \pi/2]$ (Eq. 2.1,
``):
$k_\nu(x) = \frac{1}{\pi} \int_{-\pi/2}^{\pi/2} \cos(x\tan u - \nu u)\,\mathrm{d}u$. -/
theorem batemanK_eq_integral_Icc_symm (ν x : ℝ) :
    batemanK ν x =
      (1 / Real.pi) *
        ∫ u in (-Real.pi / 2)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u) := by
  have hint_left : IntervalIntegrable (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u))
      volume (-Real.pi / 2) 0 :=
    intervalIntegrable_batemanIntegrand ν x (-Real.pi / 2) 0 le_rfl
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hint_right : IntervalIntegrable (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u))
      volume 0 (Real.pi / 2) :=
    intervalIntegrable_batemanIntegrand ν x 0 (Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hsymm : (∫ u in (-Real.pi / 2)..(0 : ℝ), Real.cos (x * Real.tan u - ν * u)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos (x * Real.tan u - ν * u) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ Real.cos (x * Real.tan u - ν * u)) (a := 0) (b := Real.pi / 2)
    rw [neg_zero, ← neg_div] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Real.tan_neg, ← Real.cos_neg]
    congr 1
    ring
  rw [hsymm, batemanK_def]
  ring

/-- Bateman's ordinary differential equation $x u''(x) = (x - \nu) u(x)$ from Section 1
(line 77). -/
def SatisfiesBatemanODE (ν : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, x * iteratedDeriv 2 u x = (x - ν) * u x

@[simp]
theorem satisfiesBatemanODE_iff (ν : ℝ) (u : ℝ → ℝ) :
    SatisfiesBatemanODE ν u ↔ ∀ x : ℝ, x * iteratedDeriv 2 u x = (x - ν) * u x := by
  rfl

/-- For $\nu = 0$, $u_0(x) = \mathrm{e}^{-x}$ satisfies Bateman's ODE $x u''(x) = x u(x)$. -/
theorem satisfiesBatemanODE_zero_exp_neg :
    SatisfiesBatemanODE 0 (fun x : ℝ ↦ Real.exp (-x)) := by
  intro x
  have hd1 : deriv (fun y : ℝ ↦ Real.exp (-y)) = fun y : ℝ ↦ -Real.exp (-y) := by
    ext y
    exact (((hasDerivAt_neg y).exp).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ Real.exp (-y)) x = Real.exp (-x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)).deriv
  rw [hd2, sub_zero]

/-- For $\nu = 2$, $u_2(x) = 2x \mathrm{e}^{-x}$ satisfies Bateman's ODE
$x u''(x) = (x - 2) u(x)$. -/
theorem satisfiesBatemanODE_two_mul_exp_neg :
    SatisfiesBatemanODE 2 (fun x : ℝ ↦ 2 * x * Real.exp (-x)) := by
  intro x
  have hd1 : deriv (fun y : ℝ ↦ 2 * y * Real.exp (-y)) =
      fun y : ℝ ↦ (2 - 2 * y) * Real.exp (-y) := by
    ext y
    have h : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.exp (-y))
        ((2 - 2 * y) * Real.exp (-y)) y := by
      refine (((hasDerivAt_id y).const_mul 2).mul (hasDerivAt_neg y).exp).congr_deriv ?_
      dsimp only [id]
      ring
    exact h.deriv
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ 2 * y * Real.exp (-y)) x =
      (2 * x - 4) * Real.exp (-x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h : HasDerivAt (fun y : ℝ ↦ (2 - 2 * y) * Real.exp (-y))
        ((2 * x - 4) * Real.exp (-x)) x := by
      refine ((((hasDerivAt_id x).const_mul 2).const_sub 2).mul
        (hasDerivAt_neg x).exp).congr_deriv ?_
      dsimp only [id]
      ring
    exact h.deriv
  rw [hd2]
  ring

/-! ### 2. Saddle-Point Phases and Constants (Sections 2, 3, and 4) -/

/-- The real oscillatory phase $\phi(a, u) = \tan u - a u$ (Eq. 2.2, ``). -/
def batemanPhi (a u : ℝ) : ℝ :=
  Real.tan u - a * u

theorem batemanPhi_def (a u : ℝ) : batemanPhi a u = Real.tan u - a * u := by
  rfl

theorem batemanPhi_apply (a u : ℝ) : batemanPhi a u = Real.tan u - a * u := by
  rfl

/-- The complex steepest-descent phase $\psi(a, u) = i(\tan u - a u)$ (Eq. 2.2,
``). -/
def batemanPsi (a : ℝ) (u : ℂ) : ℂ :=
  Complex.I * (Complex.tan u - (a : ℂ) * u)

theorem batemanPsi_def (a : ℝ) (u : ℂ) :
    batemanPsi a u = Complex.I * (Complex.tan u - (a : ℂ) * u) := by
  rfl

@[simp]
theorem batemanPsi_apply (a : ℝ) (u : ℂ) :
    batemanPsi a u = Complex.I * (Complex.tan u - (a : ℂ) * u) := by
  rfl

/-- The negative-argument complex steepest-descent phase $\psi_-(a, u) = i(\tan u + a u)$
(Section 4, line 428). -/
def batemanPsiNeg (a : ℝ) (u : ℂ) : ℂ :=
  Complex.I * (Complex.tan u + (a : ℂ) * u)

theorem batemanPsiNeg_def (a : ℝ) (u : ℂ) :
    batemanPsiNeg a u = Complex.I * (Complex.tan u + (a : ℂ) * u) := by
  rfl

@[simp]
theorem batemanPsiNeg_apply (a : ℝ) (u : ℂ) :
    batemanPsiNeg a u = Complex.I * (Complex.tan u + (a : ℂ) * u) := by
  rfl

/-- Helper identity $\tan(iy) = i \tanh y$ for $y \in \mathbb{R}$. -/
theorem tan_ofReal_mul_I (y : ℝ) :
    Complex.tan ((y : ℂ) * Complex.I) = Complex.I * (Real.tanh y : ℂ) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Real.tanh_eq_sinh_div_cosh,
    Complex.ofReal_div]
  ring

/-- For $u = iy$ on the imaginary axis, $\psi(a, iy) = a y - \tanh y$ (Section 2.1, line 143). -/
theorem batemanPsi_mul_I (a y : ℝ) :
    batemanPsi a ((y : ℂ) * Complex.I) = ((a * y - Real.tanh y : ℝ) : ℂ) := by
  rw [batemanPsi_def, tan_ofReal_mul_I, Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination ((Real.tanh y : ℂ) - (a : ℂ) * (y : ℂ)) * Complex.I_sq

/-- For $u = iy$ on the imaginary axis, $\psi_-(a, iy) = -(a y + \tanh y)$
(Section 4, line 460). -/
theorem batemanPsiNeg_mul_I (a y : ℝ) :
    batemanPsiNeg a ((y : ℂ) * Complex.I) = ((-(a * y + Real.tanh y) : ℝ) : ℂ) := by
  rw [batemanPsiNeg_def, tan_ofReal_mul_I, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul]
  linear_combination ((Real.tanh y : ℂ) + (a : ℂ) * (y : ℂ)) * Complex.I_sq

/-- The positive real saddle point $u_0(a) = \arctan\sqrt{a-1}$ for $a > 1$ (Section 2,
line 134). -/
def saddleU0 (a : ℝ) : ℝ :=
  Real.arctan (Real.sqrt (a - 1))

theorem saddleU0_def (a : ℝ) : saddleU0 a = Real.arctan (Real.sqrt (a - 1)) := by
  rfl

@[simp]
theorem tan_saddleU0 (a : ℝ) :
    Real.tan (saddleU0 a) = Real.sqrt (a - 1) := by
  rw [saddleU0_def, Real.tan_arctan]

theorem saddleU0_mem_Ioo {a : ℝ} (ha : 1 < a) :
    saddleU0 a ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
  ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ha)), Real.arctan_lt_pi_div_two _⟩

/-- At the positive saddle point $u_0 = \arctan\sqrt{a-1}$ ($a \ge 1$), the stationary-phase
condition $\sec^2 u_0 - a = 0$ holds (Section 2, line 133). -/
theorem inv_cos_sq_saddleU0_sub_eq_zero {a : ℝ} (ha : 1 ≤ a) :
    ((Real.cos (saddleU0 a)) ^ 2)⁻¹ - a = 0 := by
  rw [saddleU0_def, Real.cos_arctan, div_pow, one_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.sqrt (a - 1) ^ 2),
    Real.sq_sqrt (sub_nonneg.mpr ha), one_div, inv_inv]
  ring

/-- The real saddle value $\phi(u_0) = \sqrt{a-1} - a\arctan\sqrt{a-1}$ for $a \ge 1$
(Section 2.1, line 159). -/
def saddlePhi0 (a : ℝ) : ℝ :=
  Real.sqrt (a - 1) - a * Real.arctan (Real.sqrt (a - 1))

theorem saddlePhi0_def (a : ℝ) :
    saddlePhi0 a = Real.sqrt (a - 1) - a * Real.arctan (Real.sqrt (a - 1)) := by
  rfl

@[simp]
theorem batemanPhi_saddleU0 (a : ℝ) :
    batemanPhi a (saddleU0 a) = saddlePhi0 a := by
  rw [batemanPhi_def, saddleU0_def, Real.tan_arctan, saddlePhi0_def]

/-- The oscillatory phase $\Phi(a, x) = x(\sqrt{a-1} - a\arctan\sqrt{a-1}) + \frac{\pi}{4}$
for $a > 1$ (Eq. 2.5a, ``). -/
def saddlePhasePhi (a x : ℝ) : ℝ :=
  x * saddlePhi0 a + Real.pi / 4

theorem saddlePhasePhi_def (a x : ℝ) :
    saddlePhasePhi a x =
      x * (Real.sqrt (a - 1) - a * Real.arctan (Real.sqrt (a - 1))) + Real.pi / 4 := by
  rfl

@[simp]
theorem saddlePhasePhi_apply (a x : ℝ) :
    saddlePhasePhi a x = x * saddlePhi0 a + Real.pi / 4 := by
  rfl

/-- The positive constant $c(a) = a\arctan\sqrt{a-1} - \sqrt{a-1} = -\phi(u_0)$ for $a > 1$
(Section 2.1, line 143 and Appendix B, line 682). -/
def steepestAsymptoteC (a : ℝ) : ℝ :=
  a * Real.arctan (Real.sqrt (a - 1)) - Real.sqrt (a - 1)

theorem steepestAsymptoteC_def (a : ℝ) :
    steepestAsymptoteC a = a * Real.arctan (Real.sqrt (a - 1)) - Real.sqrt (a - 1) := by
  rfl

theorem steepestAsymptoteC_eq_neg_saddlePhi0 (a : ℝ) :
    steepestAsymptoteC a = -saddlePhi0 a := by
  rw [steepestAsymptoteC_def, saddlePhi0_def]; ring

/-- For $a > 1$, $c(a) = a\arctan\sqrt{a-1} - \sqrt{a-1} > 0$ (Section 2.1, line 143). -/
theorem steepestAsymptoteC_pos {a : ℝ} (ha : 1 < a) : 0 < steepestAsymptoteC a := by
  set s : ℝ := Real.sqrt (a - 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have ha_eq : a = 1 + s ^ 2 := by
    dsimp [s]; rw [Real.sq_sqrt (sub_nonneg.mpr ha.le)]; ring
  have htarget : steepestAsymptoteC a = (1 + s ^ 2) * Real.arctan s - s := by
    rw [steepestAsymptoteC_def]; dsimp [s]; rw [← ha_eq]
  rw [htarget]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t - t) (2 * t * Real.arctan t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have h2 := (h1.mul (Real.hasDerivAt_arctan t)).sub (hasDerivAt_id t)
    refine h2.congr_deriv ?_
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t - t)
    (fun t : ℝ ↦ 2 * t * Real.arctan t) hs
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have h0 : ((1 + (0 : ℝ) ^ 2) * Real.arctan 0 - 0) = 0 := by simp
  rw [h0, sub_zero, sub_zero, eq_div_iff hs.ne'] at hEq
  rw [← hEq]
  exact mul_pos (mul_pos (mul_pos zero_lt_two hξ.1) (Real.arctan_pos.mpr hξ.1)) hs

/-- For $a > 1$, the real saddle value $\phi(u_0)$ is strictly negative: $\phi(u_0) < 0$. -/
theorem saddlePhi0_neg {a : ℝ} (ha : 1 < a) : saddlePhi0 a < 0 := by
  linarith [steepestAsymptoteC_pos ha, steepestAsymptoteC_eq_neg_saddlePhi0 a]

/-- The imaginary saddle height $|u_0| = \mathrm{artanh}\sqrt{1-a}$ for $0 < a < 1$
(Section 2.2, line 199 and Section 3.2, line 341). -/
def saddleImU0 (a : ℝ) : ℝ :=
  Real.artanh (Real.sqrt (1 - a))

theorem saddleImU0_def (a : ℝ) : saddleImU0 a = Real.artanh (Real.sqrt (1 - a)) := by
  rfl

theorem saddleImU0_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < saddleImU0 a := by
  rw [saddleImU0_def]
  refine Real.artanh_pos ⟨Real.sqrt_pos.mpr (sub_pos.mpr ha1), ?_⟩
  rw [Real.sqrt_lt' zero_lt_one]
  linarith

@[simp]
theorem tanh_saddleImU0 {a : ℝ} (ha0 : 0 < a) :
    Real.tanh (saddleImU0 a) = Real.sqrt (1 - a) := by
  rw [saddleImU0_def, Real.tanh_artanh]
  refine ⟨by linarith [Real.sqrt_nonneg (1 - a)], ?_⟩
  rw [Real.sqrt_lt' zero_lt_one]
  linarith

/-- The exponential decay rate $\Psi(a) = \sqrt{1-a} - a\,\mathrm{artanh}\sqrt{1-a}$ for
$0 < a \le 1$ (Eq. 2.8, ``). -/
def saddlePsi (a : ℝ) : ℝ :=
  Real.sqrt (1 - a) - a * Real.artanh (Real.sqrt (1 - a))

theorem saddlePsi_def (a : ℝ) :
    saddlePsi a = Real.sqrt (1 - a) - a * Real.artanh (Real.sqrt (1 - a)) := by
  rfl

theorem saddlePsi_apply (a : ℝ) :
    saddlePsi a = Real.sqrt (1 - a) - a * Real.artanh (Real.sqrt (1 - a)) := by
  rfl

@[simp]
theorem saddlePsi_one : saddlePsi 1 = 0 := by
  simp [saddlePsi_def]

/-- At the imaginary saddle point $u_0 = i\,\mathrm{artanh}\sqrt{1-a}$ ($0 < a \le 1$),
$\psi(a, u_0) = -\Psi(a)$ (Eq. 2.8, ``). -/
theorem batemanPsi_saddleImU0 {a : ℝ} (ha0 : 0 < a) :
    batemanPsi a ((saddleImU0 a : ℂ) * Complex.I) = ((-saddlePsi a : ℝ) : ℂ) := by
  rw [batemanPsi_mul_I, tanh_saddleImU0 ha0, saddlePsi_def, saddleImU0_def]
  push_cast
  ring

/-- For $0 < a < 1$, $\Psi(a) = \sqrt{1-a} - a\,\mathrm{artanh}\sqrt{1-a} > 0$. -/
theorem saddlePsi_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < saddlePsi a := by
  set s : ℝ := Real.sqrt (1 - a)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have ha_eq : a = 1 - s ^ 2 := by
    dsimp [s]; rw [Real.sq_sqrt (sub_nonneg.mpr ha1.le)]; ring
  have htarget : saddlePsi a = s - (1 - s ^ 2) * Real.artanh s := by
    rw [saddlePsi_def]; dsimp [s]; rw [← ha_eq]
  rw [htarget]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t) (2 * t * Real.artanh t) t := by
    intro t ht
    have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hs1⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := (hasDerivAt_id t).sub (h1.mul ((hasDerivAt_id t).artanh ht_mem))
    refine h2.congr_deriv ?_
    dsimp only [id]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
    field_simp [hne]
    ring
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ t - (1 - t ^ 2) * Real.artanh t)
    (fun t : ℝ ↦ 2 * t * Real.artanh t) hs0
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have h0 : ((0 : ℝ) - (1 - (0 : ℝ) ^ 2) * Real.artanh 0) = 0 := by simp
  rw [h0, sub_zero, sub_zero, eq_div_iff hs0.ne'] at hEq
  rw [← hEq]
  have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨hξ.1, hξ.2.trans hs1⟩
  exact mul_pos (mul_pos (mul_pos zero_lt_two hξ.1) (Real.artanh_pos hξ_mem)) hs0

/-- The negative-argument saddle height $\beta(a) = \mathrm{artanh}(1/\sqrt{1+a})$ for $a > 0$
(Section 4, line 430). -/
def saddleBeta (a : ℝ) : ℝ :=
  Real.artanh ((Real.sqrt (1 + a))⁻¹)

theorem saddleBeta_def (a : ℝ) :
    saddleBeta a = Real.artanh ((Real.sqrt (1 + a))⁻¹) := by
  rfl

theorem saddleBeta_pos {a : ℝ} (ha : 0 < a) : 0 < saddleBeta a := by
  rw [saddleBeta_def]
  refine Real.artanh_pos ⟨inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)), ?_⟩
  rw [inv_lt_one_iff₀]
  right
  rw [Real.lt_sqrt zero_le_one]
  linarith

@[simp]
theorem tanh_saddleBeta {a : ℝ} (ha : 0 < a) :
    Real.tanh (saddleBeta a) = (Real.sqrt (1 + a))⁻¹ := by
  rw [saddleBeta_def, Real.tanh_artanh]
  refine ⟨by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < 1 + a))], ?_⟩
  rw [inv_lt_one_iff₀]
  right
  rw [Real.lt_sqrt zero_le_one]
  linarith

/-- The negative-argument exponential decay constant
$\Omega(a) = \sqrt{1+a} + a\,\mathrm{artanh}(1/\sqrt{1+a})$ for $a > 0$
(Eq. 4.2, ``). -/
def saddleOmega (a : ℝ) : ℝ :=
  Real.sqrt (1 + a) + a * Real.artanh ((Real.sqrt (1 + a))⁻¹)

theorem saddleOmega_def (a : ℝ) :
    saddleOmega a = Real.sqrt (1 + a) + a * Real.artanh ((Real.sqrt (1 + a))⁻¹) := by
  rfl

@[simp]
theorem saddleOmega_apply (a : ℝ) :
    saddleOmega a = Real.sqrt (1 + a) + a * Real.artanh ((Real.sqrt (1 + a))⁻¹) := by
  rfl

theorem saddleOmega_pos {a : ℝ} (ha : 0 < a) : 0 < saddleOmega a := by
  rw [saddleOmega_def]
  exact add_pos (Real.sqrt_pos.mpr (by linarith)) (mul_pos ha (saddleBeta_pos ha))

/-! ### 3. Appendix B: Steepest-Descent Path Equation and Vertical Asymptote -/

/-- The right-hand side of the squared steepest-descent path relation (B.1) (``):
$R(a, \xi) = \frac{\tan\xi - a\xi + c(a)}{\tan\xi\,(1 + (a\xi - c(a))\tan\xi)}$. -/
def steepestPathRhsSq (a ξ : ℝ) : ℝ :=
  (Real.tan ξ - a * ξ + steepestAsymptoteC a) /
    (Real.tan ξ * (1 + (a * ξ - steepestAsymptoteC a) * Real.tan ξ))

theorem steepestPathRhsSq_def (a ξ : ℝ) :
    steepestPathRhsSq a ξ =
      (Real.tan ξ - a * ξ + steepestAsymptoteC a) /
        (Real.tan ξ * (1 + (a * ξ - steepestAsymptoteC a) * Real.tan ξ)) := by
  rfl

/-- Appendix B eq. (B.1) (``): on $u = \xi + i\eta$ with $\tan\xi \ne 0$ and
$1 + (a\xi - c(a))\tan\xi \ne 0$, the steepest-descent level condition
$\frac{\tan\xi\,(1 - \tanh^2\eta)}{1 + \tan^2\xi \tanh^2\eta} - a\xi = -c(a)$ holds if and only
if $\tanh^2\eta = \frac{\tan\xi - a\xi + c(a)}{\tan\xi\,(1 + (a\xi - c(a))\tan\xi)}$. -/
theorem steepestPath_im_eq_iff_tanh_sq (a ξ η : ℝ)
    (htan : Real.tan ξ ≠ 0)
    (hden : 1 + (a * ξ - steepestAsymptoteC a) * Real.tan ξ ≠ 0) :
    Real.tan ξ * (1 - Real.tanh η ^ 2) / (1 + Real.tan ξ ^ 2 * Real.tanh η ^ 2) - a * ξ =
        -steepestAsymptoteC a ↔
      Real.tanh η ^ 2 = steepestPathRhsSq a ξ := by
  have hpos : 0 < 1 + Real.tan ξ ^ 2 * Real.tanh η ^ 2 := by positivity
  rw [steepestPathRhsSq_def, sub_eq_iff_eq_add, div_eq_iff hpos.ne',
    eq_div_iff (mul_ne_zero htan hden)]
  constructor <;> intro h <;> linear_combination -h

/-- Algebraic difference identity underlying Appendix B eq. (B.2) (``):
$\tan\xi\,(1 + (a\xi - c(a))\tan\xi) - (\tan\xi - a\xi + c(a)) =
(a\xi - c(a))(1 + \tan^2\xi)$. -/
theorem steepestPath_denom_sub_num (a ξ : ℝ) :
    Real.tan ξ * (1 + (a * ξ - steepestAsymptoteC a) * Real.tan ξ) -
        (Real.tan ξ - a * ξ + steepestAsymptoteC a) =
      (a * ξ - steepestAsymptoteC a) * (1 + Real.tan ξ ^ 2) := by
  ring

/-- Appendix B eq. (B.2) (``): for $a > 0$ and $\xi$ with $\tan\xi \ne 0$ and
$1 + (a\xi - c(a))\tan\xi \ne 0$, the steepest-descent path reaches $\tanh^2\eta \to 1$
($\eta \to \pm\infty$) if and only if $\xi = c(a)/a$. -/
theorem steepestPathRhsSq_eq_one_iff {a ξ : ℝ} (ha : a ≠ 0) (htan : Real.tan ξ ≠ 0)
    (hden : 1 + (a * ξ - steepestAsymptoteC a) * Real.tan ξ ≠ 0) :
    steepestPathRhsSq a ξ = 1 ↔ ξ = steepestAsymptoteC a / a := by
  rw [steepestPathRhsSq_def, div_eq_one_iff_eq (mul_ne_zero htan hden), ← sub_eq_zero,
    ← neg_eq_zero, neg_sub, steepestPath_denom_sub_num, mul_eq_zero]
  have hsec : 1 + Real.tan ξ ^ 2 ≠ 0 := by positivity
  rw [or_iff_left hsec, sub_eq_zero, eq_div_iff ha, mul_comm]

/-! ### 4. Section 6: Uniform Airy Approximation and Reduction to Theorems 1–3 -/

/-- The Langer–Olver Airy scaling variable $\zeta(a)$ from Section 6 (lines 616–619):
- $\zeta(a) = (\frac{3}{2}\Psi(a))^{2/3} \ge 0$ for $a \le 1$,
- $\zeta(a) = -(\frac{3}{2}c(a))^{2/3} \le 0$ for $a > 1$. -/
def airyZeta (a : ℝ) : ℝ :=
  if a ≤ 1 then ((3 / 2 : ℝ) * saddlePsi a) ^ (2 / 3 : ℝ)
  else -(((3 / 2 : ℝ) * steepestAsymptoteC a) ^ (2 / 3 : ℝ))

theorem airyZeta_def (a : ℝ) :
    airyZeta a =
      if a ≤ 1 then ((3 / 2 : ℝ) * saddlePsi a) ^ (2 / 3 : ℝ)
      else -(((3 / 2 : ℝ) * steepestAsymptoteC a) ^ (2 / 3 : ℝ)) := by
  rfl

theorem airyZeta_of_le_one {a : ℝ} (ha : a ≤ 1) :
    airyZeta a = ((3 / 2 : ℝ) * saddlePsi a) ^ (2 / 3 : ℝ) := by
  rw [airyZeta_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

theorem airyZeta_of_gt_one {a : ℝ} (ha : 1 < a) :
    airyZeta a = -(((3 / 2 : ℝ) * steepestAsymptoteC a) ^ (2 / 3 : ℝ)) := by
  rw [airyZeta_def, ite_eq_right_iff.mpr fun h ↦ absurd ha (not_lt.mpr h)]

@[simp]
theorem airyZeta_one : airyZeta 1 = 0 := by
  rw [airyZeta_of_le_one le_rfl, saddlePsi_one, mul_zero,
    Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]

theorem airyZeta_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < airyZeta a := by
  rw [airyZeta_of_le_one ha1.le]
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (saddlePsi_pos ha0 ha1)) _

theorem airyZeta_neg {a : ℝ} (ha : 1 < a) : airyZeta a < 0 := by
  rw [airyZeta_of_gt_one ha, neg_lt_zero]
  exact Real.rpow_pos_of_pos (mul_pos (by norm_num) (steepestAsymptoteC_pos ha)) _

/-- First defining relation in Section 6 (line 617): for $0 < a \le 1$,
$\frac{2}{3} \zeta(a)^{3/2} = \Psi(a) = \sqrt{1-a} - a\,\mathrm{artanh}\sqrt{1-a}$. -/
theorem two_div_three_mul_airyZeta_rpow {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (2 / 3 : ℝ) * (airyZeta a) ^ (3 / 2 : ℝ) = saddlePsi a := by
  rcases ha1.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < (3 / 2 : ℝ) * saddlePsi a := mul_pos (by norm_num) (saddlePsi_pos ha0 hlt)
    rw [airyZeta_of_le_one ha1, ← Real.rpow_mul hpos.le,
      show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by ring, Real.rpow_one]
    ring

/-- Second defining relation in Section 6 (line 618): for $a \ge 1$,
$\frac{2}{3} (-\zeta(a))^{3/2} = c(a) = a\arctan\sqrt{a-1} - \sqrt{a-1}$. -/
theorem two_div_three_mul_neg_airyZeta_rpow {a : ℝ} (ha : 1 ≤ a) :
    (2 / 3 : ℝ) * (-airyZeta a) ^ (3 / 2 : ℝ) = steepestAsymptoteC a := by
  rcases ha.eq_or_lt with rfl | hlt
  · simp [steepestAsymptoteC_def]
  · have hpos : 0 < (3 / 2 : ℝ) * steepestAsymptoteC a :=
      mul_pos (by norm_num) (steepestAsymptoteC_pos hlt)
    rw [airyZeta_of_gt_one hlt, neg_neg, ← Real.rpow_mul hpos.le,
      show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by ring, Real.rpow_one]
    ring

/-- The Airy amplitude factor $(\zeta(a)/(1-a))^{1/4}$ from Eq. (6.1), extended continuously
to $1$ at $a = 1$ (Section 6, line 626: $\zeta/(1-a) \to 1$ as $a \to 1$). -/
def airyAmplitudeFactor (a : ℝ) : ℝ :=
  if a = 1 then 1 else (airyZeta a / (1 - a)) ^ (1 / 4 : ℝ)

theorem airyAmplitudeFactor_def (a : ℝ) :
    airyAmplitudeFactor a = if a = 1 then 1 else (airyZeta a / (1 - a)) ^ (1 / 4 : ℝ) := by
  rfl

@[simp]
theorem airyAmplitudeFactor_one : airyAmplitudeFactor 1 = 1 := by
  rw [airyAmplitudeFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem airyAmplitudeFactor_of_ne_one {a : ℝ} (ha : a ≠ 1) :
    airyAmplitudeFactor a = (airyZeta a / (1 - a)) ^ (1 / 4 : ℝ) := by
  rw [airyAmplitudeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

/-- The uniform Airy approximation to $k_{ax}(x)$ for $a \simeq 1$ and $x > 0$
(Eq. 6.1, ``):
$k_{\mathrm{Ai}}(a, x) = \frac{2}{a^{1/2} x^{1/3}} \left(\frac{\zeta(a)}{1-a}\right)^{1/4}
\mathrm{Ai}(x^{2/3}\zeta(a))$. -/
def batemanAiryApprox (a x : ℝ) : ℝ :=
  (2 / (Real.sqrt a * x ^ (1 / 3 : ℝ))) * airyAmplitudeFactor a *
    Real.airyAi (x ^ (2 / 3 : ℝ) * airyZeta a)

theorem batemanAiryApprox_def (a x : ℝ) :
    batemanAiryApprox a x =
      (2 / (Real.sqrt a * x ^ (1 / 3 : ℝ))) * airyAmplitudeFactor a *
        Real.airyAi (x ^ (2 / 3 : ℝ) * airyZeta a) := by
  rfl

/-- Leading asymptotic model $\frac{e^{-\frac{2}{3}z^{3/2}}}{2\sqrt{\pi} z^{1/4}}$ of
$\mathrm{Ai}(z)$ for $z > 0$ (Section 6, line 625). -/
def airyAiLeadingPos (z : ℝ) : ℝ :=
  Real.exp (-((2 / 3 : ℝ) * z ^ (3 / 2 : ℝ))) / (2 * Real.sqrt Real.pi * z ^ (1 / 4 : ℝ))

/-- Leading asymptotic model $\frac{1}{\sqrt{\pi} z^{1/4}} \cos(\frac{2}{3}z^{3/2} - \frac{\pi}{4})$
of $\mathrm{Ai}(-z)$ for $z > 0$ (Section 6, line 625). -/
def airyAiLeadingNeg (z : ℝ) : ℝ :=
  Real.cos ((2 / 3 : ℝ) * z ^ (3 / 2 : ℝ) - Real.pi / 4) /
    (Real.sqrt Real.pi * z ^ (1 / 4 : ℝ))

/-- Exact evaluation $\mathrm{Ai}(0) = \frac{\Gamma(1/3)}{2 \cdot 3^{1/6}\pi}$ (Section 6,
line 626), derived from `Real.airyAi_zero` and Euler's reflection formula
$\Gamma(1/3)\,\Gamma(2/3) = \pi / \sin(\pi/3) = 2\pi / \sqrt{3}$. -/
theorem airyAi_zero_eq_gamma_one_third :
    Real.airyAi 0 = Real.Gamma (1 / 3) / (2 * (3 : ℝ) ^ (1 / 6 : ℝ) * Real.pi) := by
  have hrefl : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
    rw [h]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3]
  have h3_comb : (3 : ℝ) ^ (-2 / 3 : ℝ) * Real.sqrt 3 = ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; norm_num
  have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3_16 : (3 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [Real.airyAi_zero, div_eq_div_iff hG23 (by positivity)]
  have h1 : (3 : ℝ) ^ (-2 / 3 : ℝ) * (2 * (3 : ℝ) ^ (1 / 6 : ℝ) * Real.pi) * Real.sqrt 3 =
      2 * Real.pi := by
    calc (3 : ℝ) ^ (-2 / 3 : ℝ) * (2 * (3 : ℝ) ^ (1 / 6 : ℝ) * Real.pi) * Real.sqrt 3
        = ((3 : ℝ) ^ (-2 / 3 : ℝ) * Real.sqrt 3) * (3 : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.pi) := by
          ring
      _ = ((3 : ℝ) ^ (1 / 6 : ℝ))⁻¹ * (3 : ℝ) ^ (1 / 6 : ℝ) * (2 * Real.pi) := by rw [h3_comb]
      _ = 2 * Real.pi := by rw [inv_mul_cancel₀ h3_16, one_mul]
  have h2 : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt 3 = 2 * Real.pi := by
    rw [hrefl, div_mul_cancel₀ _ hsq3]
  exact mul_right_cancel₀ hsq3 (h1.trans h2.symm)

/-- Section 6 limit (line 626): $\zeta(a) / (1 - a) \to 1$ as $a \to 1^-$. -/
theorem tendsto_airyZeta_div_one_sub_nhdsLT :
    Tendsto (fun a : ℝ ↦ airyZeta a / (1 - a)) (𝓝[<] 1) (𝓝 1) := by
  have hupper : Tendsto (fun a : ℝ ↦ a ^ (-(2 / 3 : ℝ))) (𝓝[<] 1) (𝓝 1) := by
    have h1 : Tendsto (fun a : ℝ ↦ a ^ (-(2 / 3 : ℝ))) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) ^ (-(2 / 3 : ℝ)))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (-(2 / 3 : ℝ)) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  all_goals
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ⟨ha0, ha1⟩
    set s : ℝ := Real.sqrt (1 - a)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
    have hs1 : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have hs_sq : s ^ 2 = 1 - a := Real.sq_sqrt h1a.le
    have ha_eq : a = 1 - s ^ 2 := by linarith
    have hpsi_eq : saddlePsi a = s - (1 - s ^ 2) * Real.artanh s := by
      rw [saddlePsi_def]; dsimp [s]; rw [← ha_eq]
    have hf_deriv : ∀ t ∈ Icc (0 : ℝ) s,
        HasDerivAt (fun u : ℝ ↦ u - (1 - u ^ 2) * Real.artanh u) (2 * t * Real.artanh t) t := by
      intro t ht
      have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hs1⟩
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub 1
      refine ((hasDerivAt_id t).sub (h1.mul ((hasDerivAt_id t).artanh ht_mem))).congr_deriv ?_
      dsimp only [id]; have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht_mem.1, ht_mem.2]
      field_simp [hne]; ring
    have hartanh_ge : ∀ t ∈ Icc (0 : ℝ) s, t ≤ Real.artanh t := fun t ht ↦ by
      have hd : ∀ u ∈ Icc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ Real.artanh x - x) ((1 - u ^ 2)⁻¹ - 1) u := fun u hu ↦ by
        have hum : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], lt_of_le_of_lt (hu.2.trans ht.2) hs1⟩
        simpa [id] using ((hasDerivAt_id u).artanh hum).fun_sub (hasDerivAt_id u)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hum := interior_subset hu
          rw [(hd u hum).deriv]
          have h1u : 0 < 1 - u ^ 2 := by
            have hlt1 : u < 1 := lt_of_le_of_lt (hum.2.trans ht.2) hs1
            nlinarith [hum.1, hlt1]
          have hle1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
          linarith [one_le_inv_iff₀.mpr ⟨h1u, hle1⟩]
      have h0 := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
      simp only [Real.artanh_zero, sub_self] at h0; linarith
    have hartanh_le : ∀ t ∈ Icc (0 : ℝ) s, Real.artanh t ≤ t / a := fun t ht ↦ by
      have hd : ∀ u ∈ Icc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ x / a - Real.artanh x) (1 / a - (1 - u ^ 2)⁻¹) u := fun u hu ↦ by
        have hum : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], lt_of_le_of_lt (hu.2.trans ht.2) hs1⟩
        simpa [id, one_div] using
          ((hasDerivAt_id u).div_const a).fun_sub ((hasDerivAt_id u).artanh hum)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hum := interior_subset hu
          rw [(hd u hum).deriv, one_div, sub_nonneg]
          have hu_le : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hum.1 (hum.2.trans ht.2) 2
          exact inv_anti₀ ha0 (by linarith)
      have h0 := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
      simp only [zero_div, Real.artanh_zero, sub_self] at h0; linarith
    have hpow_s : (s ^ 3) ^ (2 / 3 : ℝ) = 1 - a := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs0.le,
        show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hs_sq]
  · have hlo : (2 / 3 : ℝ) * s ^ 3 ≤ saddlePsi a := by
      rw [hpsi_eq]
      have hd : ∀ t ∈ Icc (0 : ℝ) s,
          HasDerivAt (fun u : ℝ ↦ u - (1 - u ^ 2) * Real.artanh u - (2 / 3 : ℝ) * u ^ 3)
            (2 * t * (Real.artanh t - t)) t := fun t ht ↦ by
        refine ((hf_deriv t ht).sub ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))).congr_deriv ?_
        ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hd t htm).deriv]
          exact mul_nonneg (by linarith [htm.1]) (sub_nonneg.mpr (hartanh_ge t htm))
      have h0 := hmono (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le) hs0.le
      simp only [Real.artanh_zero, mul_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0)] at h0
      linarith
    rw [airyZeta_of_le_one ha1.le, one_le_div h1a, ← hpow_s]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  · have hhi : saddlePsi a ≤ (2 / 3 : ℝ) * s ^ 3 / a := by
      rw [hpsi_eq]
      have hd : ∀ t ∈ Icc (0 : ℝ) s,
          HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ 3 / a - (u - (1 - u ^ 2) * Real.artanh u))
            (2 * t * (t / a - Real.artanh t)) t := fun t ht ↦ by
        refine ((((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).div_const a).sub
          (hf_deriv t ht)).congr_deriv ?_
        ring
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have htm := interior_subset ht
          rw [(hd t htm).deriv]
          exact mul_nonneg (by linarith [htm.1]) (sub_nonneg.mpr (hartanh_le t htm))
      have h0 := hmono (left_mem_Icc.mpr hs0.le) (right_mem_Icc.mpr hs0.le) hs0.le
      simp only [Real.artanh_zero, mul_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div]
        at h0
      linarith
    have hcomb : a ^ (-(2 / 3 : ℝ)) * (1 - a) = (s ^ 3 / a) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow (by positivity) ha0.le, hpow_s, Real.rpow_neg ha0.le, div_eq_mul_inv,
        mul_comm]
      ring
    have hhi' : (3 / 2 : ℝ) * saddlePsi a ≤ s ^ 3 / a := by
      have h1 : (2 / 3 : ℝ) * (s ^ 3 / a) = (2 / 3 : ℝ) * s ^ 3 / a := by ring
      linarith
    rw [airyZeta_of_le_one ha1.le, div_le_iff₀ h1a, hcomb]
    exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (saddlePsi_pos ha0 ha1).le)
      hhi' (by norm_num)

/-- Section 6 reduction at $a = 1$ (line 626): substituting
$\mathrm{Ai}(0) = \frac{\Gamma(1/3)}{2 \cdot 3^{1/6}\pi}$ (`airyAi_zero_eq_gamma_one_third`)
into `batemanAiryApprox 1 ν` produces the exact leading term
$\frac{3^{-1/6}}{\pi \nu^{1/3}} \Gamma(1/3)$ of Theorem 3 (``). -/
theorem batemanAiryApprox_one_eq_leading_thm3 {ν : ℝ} (hν : 0 < ν) :
    batemanAiryApprox 1 ν =
      (3 : ℝ) ^ (-(1 / 6 : ℝ)) / (Real.pi * ν ^ (1 / 3 : ℝ)) * Real.Gamma (1 / 3) := by
  rw [batemanAiryApprox_def, airyAmplitudeFactor_one, airyZeta_one, mul_zero, Real.sqrt_one,
    one_mul, mul_one, airyAi_zero_eq_gamma_one_third, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  have hν3 : ν ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
  have h3 : (3 : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [Real.pi_pos.ne', hν3, h3]

/-- Section 6 reduction for $0 < a < 1$ (lines 625–626): replacing $\mathrm{Ai}(x^{2/3}\zeta(a))$
by its positive-argument leading asymptotic form `airyAiLeadingPos (x^(2/3) * airyZeta a)`
reduces Eq. (6.1) to the exact leading term
$\frac{(1-a)^{-1/4}}{\sqrt{\pi a x}} \mathrm{e}^{-x\Psi(a)}$ of Theorem 2 (``). -/
theorem batemanAiryApprox_leading_pos_eq_thm2 {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx : 0 < x) :
    (2 / (Real.sqrt a * x ^ (1 / 3 : ℝ))) * airyAmplitudeFactor a *
        airyAiLeadingPos (x ^ (2 / 3 : ℝ) * airyZeta a) =
      (1 - a) ^ (-(1 / 4 : ℝ)) / Real.sqrt (Real.pi * a * x) *
        Real.exp (-x * saddlePsi a) := by
  have hζ : 0 < airyZeta a := airyZeta_pos ha0 ha1
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hx23 : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [airyAmplitudeFactor_of_ne_one ha1.ne, airyAiLeadingPos,
    Real.div_rpow hζ.le h1a.le,
    Real.mul_rpow hx23.le hζ.le, ← Real.rpow_mul hx.le,
    show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by ring, Real.rpow_one,
    Real.mul_rpow hx23.le hζ.le, ← Real.rpow_mul hx.le,
    show (2 / 3 : ℝ) * (1 / 4 : ℝ) = 1 / 6 by ring]
  have hphase : -((2 / 3 : ℝ) * (x * airyZeta a ^ (3 / 2 : ℝ))) = -x * saddlePsi a := by
    have h := two_div_three_mul_airyZeta_rpow ha0 ha1.le
    linarith [congrArg (fun t ↦ x * t) h]
  rw [hphase]
  have hx_comb : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hsqrt_split : Real.sqrt (Real.pi * a * x) =
      Real.sqrt Real.pi * Real.sqrt a * Real.sqrt x := by
    rw [Real.sqrt_mul (mul_nonneg Real.pi_pos.le ha0.le), Real.sqrt_mul Real.pi_pos.le]
  rw [hsqrt_split, Real.rpow_neg h1a.le]
  have hζ4 : airyZeta a ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hζ _).ne'
  have h1a4 : (1 - a) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1a _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha_sq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hx13 : x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx16 : x ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc 2 / (Real.sqrt a * x ^ (1 / 3 : ℝ)) * (airyZeta a ^ (1 / 4 : ℝ) / (1 - a) ^ (1 / 4 : ℝ)) *
          (Real.exp (-x * saddlePsi a) /
            (2 * Real.sqrt Real.pi * (x ^ (1 / 6 : ℝ) * airyZeta a ^ (1 / 4 : ℝ))))
      = ((1 - a) ^ (1 / 4 : ℝ))⁻¹ /
          (Real.sqrt Real.pi * Real.sqrt a * (x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ))) *
          Real.exp (-x * saddlePsi a) := by
        field_simp [hζ4, h1a4, hpi, ha_sq, hx13, hx16]
    _ = ((1 - a) ^ (1 / 4 : ℝ))⁻¹ / (Real.sqrt Real.pi * Real.sqrt a * Real.sqrt x) *
          Real.exp (-x * saddlePsi a) := by
        rw [hx_comb]

/-- Section 6 reduction for $a > 1$ (lines 625–626): replacing $\mathrm{Ai}(x^{2/3}\zeta(a))$
by its negative-argument leading asymptotic form `airyAiLeadingNeg (x^(2/3) * (-airyZeta a))`
reduces Eq. (6.1) to the exact leading term
$\frac{2(a-1)^{-1/4}}{\sqrt{\pi a x}} \cos\Phi(a, x)$ of Theorem 1 (``). -/
theorem batemanAiryApprox_leading_neg_eq_thm1 {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    (2 / (Real.sqrt a * x ^ (1 / 3 : ℝ))) * airyAmplitudeFactor a *
        airyAiLeadingNeg (x ^ (2 / 3 : ℝ) * (-airyZeta a)) =
      2 * (a - 1) ^ (-(1 / 4 : ℝ)) / Real.sqrt (Real.pi * a * x) *
        Real.cos (saddlePhasePhi a x) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hζ : 0 < -airyZeta a := neg_pos.mpr (airyZeta_neg ha)
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hx23 : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  have hdiv_eq : airyZeta a / (1 - a) = (-airyZeta a) / (a - 1) := by
    rw [show 1 - a = -(a - 1) by ring, div_neg, neg_div]
  rw [airyAmplitudeFactor_of_ne_one ha.ne', hdiv_eq, airyAiLeadingNeg,
    Real.div_rpow hζ.le ha1.le,
    Real.mul_rpow hx23.le hζ.le, ← Real.rpow_mul hx.le,
    show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by ring, Real.rpow_one,
    Real.mul_rpow hx23.le hζ.le, ← Real.rpow_mul hx.le,
    show (2 / 3 : ℝ) * (1 / 4 : ℝ) = 1 / 6 by ring]
  have hcos : Real.cos ((2 / 3 : ℝ) * (x * (-airyZeta a) ^ (3 / 2 : ℝ)) - Real.pi / 4) =
      Real.cos (saddlePhasePhi a x) := by
    have h := two_div_three_mul_neg_airyZeta_rpow ha.le
    rw [steepestAsymptoteC_eq_neg_saddlePhi0 a] at h
    have h1 : (2 / 3 : ℝ) * (x * (-airyZeta a) ^ (3 / 2 : ℝ)) - Real.pi / 4 =
        -saddlePhasePhi a x := by
      rw [saddlePhasePhi_apply]
      linarith [congrArg (fun t ↦ x * t) h]
    rw [h1, Real.cos_neg]
  rw [hcos]
  have hx_comb : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hsqrt_split : Real.sqrt (Real.pi * a * x) =
      Real.sqrt Real.pi * Real.sqrt a * Real.sqrt x := by
    rw [Real.sqrt_mul (mul_nonneg Real.pi_pos.le ha0.le), Real.sqrt_mul Real.pi_pos.le]
  rw [hsqrt_split, Real.rpow_neg ha1.le]
  have hζ4 : (-airyZeta a) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hζ _).ne'
  have ha14 : (a - 1) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha1 _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha_sq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hx13 : x ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx16 : x ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  calc 2 / (Real.sqrt a * x ^ (1 / 3 : ℝ)) *
          ((-airyZeta a) ^ (1 / 4 : ℝ) / (a - 1) ^ (1 / 4 : ℝ)) *
          (Real.cos (saddlePhasePhi a x) /
            (Real.sqrt Real.pi * (x ^ (1 / 6 : ℝ) * (-airyZeta a) ^ (1 / 4 : ℝ))))
      = 2 * ((a - 1) ^ (1 / 4 : ℝ))⁻¹ /
          (Real.sqrt Real.pi * Real.sqrt a * (x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ))) *
          Real.cos (saddlePhasePhi a x) := by
        field_simp [hζ4, ha14, hpi, ha_sq, hx13, hx16]
    _ = 2 * ((a - 1) ^ (1 / 4 : ℝ))⁻¹ / (Real.sqrt Real.pi * Real.sqrt a * Real.sqrt x) *
          Real.cos (saddlePhasePhi a x) := by
        rw [hx_comb]

end Papers.arxiv_2109_00529

end
