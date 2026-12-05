module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12196.Criterion
public import Papers.arxiv_2104_12196.AssociatedSeries
public import Papers.arxiv_2104_12196.RatFuncTwoVar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quartets, Fertile Quartets, and the Kolbergization Transcendence Criterion

This module formalizes Sections *Les quatuors*, *Opérations sur les quatuors*, and *Description
de la kolbergisation* (including *Remarque*) from Labib Haddad's `arXiv:2104.12196`
(`main.tex`, lines 219–298 and 310–350).

## Main declarations

* `Papers.arxiv_2104_12196.Quartet`, `Papers.arxiv_2104_12196.Quartet.ofH`: quartet
  structure $(F, G, H, K)$ with differential/integral relations `(2k)`–`(8k)`, `Quartet` domain
  helpers (`mem_ball_of_kd`, `mem_ball_ofReal`, `one_sub_ne_zero_of_kd`), and
  `Quartet.{shift,smul,add,zero,linearComb}`.
* `Papers.arxiv_2104_12196.analytic_ode_five_k_unique`: uniqueness of analytic solutions to
  $\frac{t}{1 - t} D'(t) + y D(t) = 0$ on `kolbergDomain`.
* `Papers.arxiv_2104_12196.FertileQuartet`, `Papers.arxiv_2104_12196.FertileQuartet.shift`,
  `Papers.arxiv_2104_12196.FertileQuartet.linearComb`,
  `Papers.arxiv_2104_12196.kolbergization_criterion`: fertile quartets and the repaired
  Kolbergization transcendence criterion.
* `Papers.arxiv_2104_12196.unitFertileQuartet`,
  `Papers.arxiv_2104_12196.unitFertileQuartet_nonvacuity`,
  `Papers.arxiv_2104_12196.kolbergization_criterion_missing_exceptional_counterexample`,
  `Papers.arxiv_2104_12196.not_summable_kolberg_series_at_one`: non-vacuity and Erratum 2
  counterexamples.

## Formalization Notes

2. `main.tex` lines 328–330 (`arXiv:2104.12196`): the stated Kolbergization criterion omits
   `g ≠ 0`, `r ∉ E(g)`, and `‖x‖ < exp (-1)`. Both gaps are witnessed by
   `kolbergization_criterion_missing_exceptional_counterexample` and
   `not_summable_kolberg_series_at_one`, and repaired in `kolbergization_criterion`.
-/

namespace Papers.arxiv_2104_12196
public section
noncomputable section
open Complex MeasureTheory
open scoped Topology RatFunc Polynomial

section Quartets
/-- A **quartet** $(F, G, H, K)$ of $\mathbb{Z}$-indexed function families linked by
$K_k(x, y) = x^y H_k(x, y)$, $G_k(t, y) = H_k(t e^{-t}, y)$, $F_k(t, y) = K_k(t e^{-t}, y)$,
analyticity of $H_k(\cdot, y)$ on `Metric.ball 0 (Real.exp (-1))`, and relation `(1k)`. -/
@[ext]
structure Quartet where
  /-- The family $F_k(t, y)$ on `kolbergDomain`. -/
  F : ℤ → ℂ → ℂ → ℂ
  /-- The family $G_k(t, y)$ on `kolbergDomain`. -/
  G : ℤ → ℂ → ℂ → ℂ
  /-- The family $H_k(x, y)$ analytic on `Metric.ball 0 (Real.exp (-1))`. -/
  H : ℤ → ℂ → ℂ → ℂ
  /-- The family $K_k(x, y) = x^y H_k(x, y)$. -/
  K : ℤ → ℂ → ℂ → ℂ
  /-- Parameter domain $Y_k \subseteq \mathbb{C}$ for the variable $y$. -/
  domainY : ℤ → Set ℂ
  /-- Analyticity of $x \mapsto H_k(x, y)$ on $\|x\| < e^{-1}$ for $y \in Y_k$. -/
  analytic_H : ∀ k : ℤ, ∀ y ∈ domainY k,
    AnalyticOnNhd ℂ (fun x ↦ H k x y) (Metric.ball 0 (Real.exp (-1)))
  /-- Branch factorization $K_k(x, y) = x^y H_k(x, y)$ on $\|x\| < e^{-1}$. -/
  K_eq : ∀ k : ℤ, ∀ y ∈ domainY k, ∀ x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)),
    K k x y = x ^ y * H k x y
  /-- Substitution relation $G_k(t, y) = H_k(t e^{-t}, y)$ on `kolbergDomain`. -/
  G_eq : ∀ k : ℤ, ∀ y ∈ domainY k, ∀ t ∈ kolbergDomain, G k t y = H k (t * Complex.exp (-t)) y
  /-- Substitution relation $F_k(t, y) = K_k(t e^{-t}, y)$ on `kolbergDomain`. -/
  F_eq : ∀ k : ℤ, ∀ y ∈ domainY k, ∀ t ∈ kolbergDomain, F k t y = K k (t * Complex.exp (-t)) y
  /-- Differential relation `(1k)`: $x \frac{d}{dx} K_{k+1}(x, y) = K_k(x, y)$ on slit disk. -/
  rel1 : ∀ k : ℤ, ∀ y ∈ domainY k ∩ domainY (k + 1),
    ∀ x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) ∩ Complex.slitPlane,
      x * deriv (fun z ↦ K (k + 1) z y) x = K k x y
/-- Every point of the real open interval `(0, 1)` belongs to `kolbergDomain`. -/
theorem real_mem_kolbergDomain {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ kolbergDomain := by
  refine mem_kolbergDomain_iff.mpr
    ⟨by simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2, ?_⟩
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ht.1.le (Real.exp_pos _).le)]
  have hle : t * Real.exp (-t) < Real.exp (t - 1) * Real.exp (-t) := mul_lt_mul_of_pos_right
    (by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr ht.2.ne)]) (Real.exp_pos (-t))
  simpa [← Real.exp_add, show t - 1 + -t = -1 by ring] using hle
namespace Quartet
/-- For `t ∈ kolbergDomain`, `t * Complex.exp (-t)` lies in `Metric.ball 0 (Real.exp (-1))`. -/
theorem mem_ball_of_kd {t : ℂ} (ht : t ∈ kolbergDomain) :
    t * Complex.exp (-t) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
  simpa [Metric.mem_ball, dist_zero_right] using ht.2
/-- Any nonnegative real `x < Real.exp (-1)` lies in `Metric.ball 0 (Real.exp (-1))`. -/
theorem mem_ball_ofReal {x : ℝ} (hx0 : 0 ≤ x) (hx : x < Real.exp (-1)) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) := by
  simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0] using hx
/-- Every `t ∈ kolbergDomain` satisfies `1 - t ≠ 0`. -/
theorem one_sub_ne_zero_of_kd {t : ℂ} (ht : t ∈ kolbergDomain) : 1 - t ≠ 0 :=
  fun h ↦ lt_irrefl 1 (by simpa [(sub_eq_zero.mp h).symm] using ht.1)
private lemma hasDerivAt_cpow_mul {f : ℂ → ℂ} {f' y x : ℂ} (hx : x ∈ Complex.slitPlane)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z ↦ z ^ y * f z) (y * x ^ (y - 1) * f x + x ^ y * f') x :=
  (by simpa using (hasDerivAt_id x).cpow_const (c := y) hx :
    HasDerivAt (fun z : ℂ ↦ z ^ y) (y * x ^ (y - 1)) x).mul hf
private lemma mul_cpow_sub_one {x y : ℂ} (hx0 : x ≠ 0) : x * x ^ (y - 1) = x ^ y := by
  rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, mul_div_cancel₀ _ hx0]
/-- Smart constructor for a `Quartet` from $H_k(x, y)$ analytic on $\|x\| < e^{-1}$ and
satisfying relation `(3k)`. -/
def ofH (H : ℤ → ℂ → ℂ → ℂ) (domainY : ℤ → Set ℂ)
    (analytic_H : ∀ k : ℤ, ∀ y ∈ domainY k,
      AnalyticOnNhd ℂ (fun x ↦ H k x y) (Metric.ball 0 (Real.exp (-1))))
    (rel3 : ∀ k : ℤ, ∀ y ∈ domainY k ∩ domainY (k + 1),
      ∀ x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)),
        x * deriv (fun z ↦ H (k + 1) z y) x + y * H (k + 1) x y = H k x y) : Quartet where
  F k t y := (t * Complex.exp (-t)) ^ y * H k (t * Complex.exp (-t)) y
  G k t y := H k (t * Complex.exp (-t)) y; H := H; K k x y := x ^ y * H k x y
  domainY := domainY; analytic_H := analytic_H
  K_eq _ _ _ _ _ := rfl; G_eq _ _ _ _ _ := rfl; F_eq _ _ _ _ _ := rfl
  rel1 k y hy x hx := by
    rw [(hasDerivAt_cpow_mul hx.2
      ((analytic_H (k + 1) y hy.2 x hx.1).differentiableAt.hasDerivAt)).deriv]
    linear_combination x ^ y * rel3 k y hy x hx.1 +
      y * H (k + 1) x y * mul_cpow_sub_one (y := y) (Complex.slitPlane_ne_zero hx.2)
@[simp] theorem ofH_F (H : ℤ → ℂ → ℂ → ℂ) (dY : ℤ → Set ℂ) (ha hr3) (k : ℤ) (t y : ℂ) :
    (ofH H dY ha hr3).F k t y =
      (t * Complex.exp (-t)) ^ y * H k (t * Complex.exp (-t)) y := by rfl
@[simp] theorem ofH_G (H : ℤ → ℂ → ℂ → ℂ) (dY : ℤ → Set ℂ) (ha hr3) (k : ℤ) (t y : ℂ) :
    (ofH H dY ha hr3).G k t y = H k (t * Complex.exp (-t)) y := by rfl
@[simp] theorem ofH_H (H : ℤ → ℂ → ℂ → ℂ) (dY : ℤ → Set ℂ) (ha hr3) (k : ℤ) (x y : ℂ) :
    (ofH H dY ha hr3).H k x y = H k x y := by rfl
@[simp] theorem ofH_K (H : ℤ → ℂ → ℂ → ℂ) (dY : ℤ → Set ℂ) (ha hr3) (k : ℤ) (x y : ℂ) :
    (ofH H dY ha hr3).K k x y = x ^ y * H k x y := by rfl
@[simp] theorem ofH_domainY (H : ℤ → ℂ → ℂ → ℂ) (dY : ℤ → Set ℂ) (ha hr3) (k : ℤ) :
    (ofH H dY ha hr3).domainY k = dY k := by rfl
/-- Branch factorization $F_k(t, y) = t^y e^{-y t} G_k(t, y)$ on `kolbergDomain`. -/
theorem F_eq_cpow_mul_exp_mul_G (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k)
    {t : ℂ} (ht : t ∈ kolbergDomain) : Q.F k t y = t ^ y * Complex.exp (-y * t) * Q.G k t y := by
  rw [Q.F_eq k y hy t ht, Q.K_eq k y hy _ (mem_ball_of_kd ht), cpow_mul_exp_neg ht.1 y,
    Q.G_eq k y hy t ht]
/-- Analyticity of $t \mapsto G_k(t, y)$ on `kolbergDomain` for $y \in Y_k$. -/
theorem analytic_G (Q : Quartet) (k : ℤ) {y : ℂ} (hy : y ∈ Q.domainY k) :
    AnalyticOnNhd ℂ (fun t ↦ Q.G k t y) kolbergDomain := fun t ht ↦
  ((Q.analytic_H k y hy _ (mem_ball_of_kd ht)).comp (f := fun w : ℂ ↦ w * Complex.exp (-w))
    (by fun_prop)).congr (Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds ht)
    fun z hz ↦ (Q.G_eq k y hy z hz).symm)
/-- Differential relation `(3k)`: $x \frac{d}{dx} H_{k+1}(x, y) + y H_{k+1}(x, y) = H_k(x, y)$
on $\|x\| < e^{-1}$. -/
theorem rel3 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) :
    x * deriv (fun z ↦ Q.H (k + 1) z y) x + y * Q.H (k + 1) x y = Q.H k x y := by
  have hx₀ := mem_ball_ofReal (Real.exp_pos (-2)).le (Real.exp_lt_exp.mpr (by norm_num))
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun z ↦
      z * deriv (fun w ↦ Q.H (k + 1) w y) z + y * Q.H (k + 1) z y)
    (fun z hz ↦ (analyticAt_id.mul ((Q.analytic_H (k + 1) y hy.2).deriv z hz)).add
      (analyticAt_const.mul (Q.analytic_H (k + 1) y hy.2 z hz))) (Q.analytic_H k y hy.1)
    (convex_ball (0 : ℂ) (Real.exp (-1))).isPreconnected hx₀ ?_ hx
  filter_upwards [(Metric.isOpen_ball.inter Complex.isOpen_slitPlane).mem_nhds
    ⟨hx₀, Complex.ofReal_mem_slitPlane.mpr (Real.exp_pos (-2))⟩] with z hz
  have hrel := Q.rel1 k y hy z hz
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds hz.1) (Q.K_eq (k + 1) y hy.2)),
    (hasDerivAt_cpow_mul hz.2
      (Q.analytic_H (k + 1) y hy.2 z hz.1).differentiableAt.hasDerivAt).deriv,
    Q.K_eq k y hy.1 z hz.1] at hrel
  refine mul_left_cancel₀ (a := z ^ y) (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.slitPlane_ne_zero hz.2))) ?_
  linear_combination hrel -
    y * Q.H (k + 1) z y * mul_cpow_sub_one (Complex.slitPlane_ne_zero hz.2)
/-- Differential relation `(5k)`:
$\frac{t}{1-t} \frac{d}{dt} G_{k+1}(t, y) + y G_{k+1}(t, y) = G_k(t, y)$ on `kolbergDomain`. -/
theorem rel5 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    {t : ℂ} (ht : t ∈ kolbergDomain) :
    (t / (1 - t)) * deriv (fun z ↦ Q.G (k + 1) z y) t + y * Q.G (k + 1) t y = Q.G k t y := by
  have hcompd : deriv (fun z ↦ Q.H (k + 1) (z * Complex.exp (-z)) y) t = deriv
      (fun w ↦ Q.H (k + 1) w y) (t * Complex.exp (-t)) * ((1 - t) * Complex.exp (-t)) := by
    simpa only [Function.comp_def, Pi.mul_apply, Pi.neg_apply, id_eq] using
      (((Q.analytic_H (k + 1) y hy.2 _ (mem_ball_of_kd ht)).differentiableAt.hasDerivAt).comp t
        (((hasDerivAt_id t).mul (hasDerivAt_id t).neg.cexp).congr_deriv (by dsimp; ring))).deriv
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (isOpen_kolbergDomain.mem_nhds ht) (Q.G_eq (k + 1) y hy.2)),
    hcompd, Q.G_eq (k + 1) y hy.2 t ht, Q.G_eq k y hy.1 t ht, ← Q.rel3 hy (mem_ball_of_kd ht)]
  field_simp [one_sub_ne_zero_of_kd ht]
/-- Differential relation `(7k)`: $\frac{d}{dt} F_{k+1}(t, y) = \frac{1-t}{t} F_k(t, y)$
on `kolbergDomain ∩ Complex.slitPlane`. -/
theorem rel7 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    {t : ℂ} (ht : t ∈ kolbergDomain ∩ Complex.slitPlane) :
    deriv (fun z ↦ Q.F (k + 1) z y) t = ((1 - t) / t) * Q.F k t y := by
  have hd := (hasDerivAt_cpow_mul (y := y) ht.2 (((hasDerivAt_id' t).const_mul (-y)).cexp.mul
    (Q.analytic_G (k + 1) hy.2 t ht.1).differentiableAt.hasDerivAt)).deriv
  dsimp only [Pi.mul_def] at hd
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
      (isOpen_kolbergDomain.mem_nhds ht.1) fun z hz ↦
        (Q.F_eq_cpow_mul_exp_mul_G hy.2 hz).trans (mul_assoc _ _ _)),
    hd, Q.F_eq_cpow_mul_exp_mul_G hy.1 ht.1, ← Q.rel5 hy ht.1,
    Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero ht.2), Complex.cpow_one]
  field_simp [Complex.slitPlane_ne_zero ht.2, one_sub_ne_zero_of_kd ht.1]; ring
private lemma cpow_mul_eq_integral {b : ℝ} (hb : 0 < b) {y : ℂ} (hy : 0 < y.re)
    {F g : ℝ → ℂ} (hF0 : ContinuousAt F 0) (hFb : ContinuousAt F b)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 b)
    (hderiv : ∀ z ∈ Set.Ioo 0 b, HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ y * F w) (g z) z) :
    (b : ℂ) ^ y * F b = ∫ z in (0 : ℝ)..b, g z := by
  have ht0 : Filter.Tendsto (fun z : ℝ ↦ (z : ℂ) ^ y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| Filter.Tendsto.congr' (Filter.eventually_of_mem
      self_mem_nhdsWithin fun z hz ↦ (Complex.norm_cpow_eq_rpow_re_of_pos hz y).symm)
      (by simpa [Real.zero_rpow hy.ne'] using (Real.continuousAt_rpow_const 0 y.re
        (Or.inr hy.le)).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [zero_mul, sub_zero, Pi.mul_apply] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv hg
      (ht0.mul (hF0.tendsto.mono_left nhdsWithin_le_nhds))
      (((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hb)).mul hFb).tendsto.mono_left
        nhdsWithin_le_nhds)).symm
private lemma continuousAt_ofReal_comp {f : ℂ → ℂ} {a : ℝ} (hf : ContinuousAt f (a : ℂ)) :
    ContinuousAt (fun z : ℝ ↦ f (z : ℂ)) a := hf.comp Complex.continuous_ofReal.continuousAt
private lemma intervalIntegrable_cpow_mul {a b : ℝ} (hab : a ≤ b) {y : ℂ} (hy : -1 < y.re)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun z : ℝ ↦ (z : ℂ) ^ y * f z) MeasureTheory.volume a b :=
  (intervalIntegral.intervalIntegrable_cpow' hy).mul_continuousOn (by simpa [Set.uIcc_of_le hab])
/-- Integral relation `(4k)`: for $\mathrm{Re}(y) > 0$ and $0 < x < e^{-1}$,
$x^y H_{k+1}(x, y) = \int_0^x z^{y-1} H_k(z, y)\,dz$. -/
theorem rel4 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    (hy_re : 0 < y.re) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    (x : ℂ) ^ y * Q.H (k + 1) (x : ℂ) y =
      ∫ z in (0 : ℝ)..x, (z : ℂ) ^ (y - 1) * Q.H k (z : ℂ) y := by
  have hmem : ∀ z ∈ Set.Icc (0 : ℝ) x, (z : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) :=
    fun z hz ↦ mem_ball_ofReal hz.1 (hz.2.trans_lt hx.2)
  refine cpow_mul_eq_integral hx.1 hy_re (continuousAt_ofReal_comp (a := 0) (by simpa using
      (Q.analytic_H (k + 1) y hy.2 0 (Metric.mem_ball_self (Real.exp_pos (-1)))).continuousAt))
    (continuousAt_ofReal_comp
      (Q.analytic_H (k + 1) y hy.2 _ (hmem x ⟨hx.1.le, le_rfl⟩)).continuousAt)
    (intervalIntegrable_cpow_mul hx.1.le (y := y - 1) (by simp; linarith) fun z hz ↦
      (continuousAt_ofReal_comp
        (Q.analytic_H k y hy.1 _ (hmem z hz)).continuousAt).continuousWithinAt) fun z hz ↦ ?_
  have hzb := hmem z ⟨hz.1.le, hz.2.le⟩
  refine ((hasDerivAt_cpow_mul (y := y) (Complex.ofReal_mem_slitPlane.mpr hz.1)
    (Q.analytic_H (k + 1) y hy.2 _ hzb).differentiableAt.hasDerivAt).congr_deriv ?_).comp_ofReal
  rw [← Q.rel3 hy hzb, ← mul_cpow_sub_one (y := y) (Complex.ofReal_ne_zero.mpr hz.1.ne')]; ring
/-- Integral relation `(2k)`: for $\mathrm{Re}(y) > 0$ and $0 < x < e^{-1}$,
$K_{k+1}(x, y) = \int_0^x \frac{K_k(z, y)}{z}\,dz$. -/
theorem rel2 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    (hy_re : 0 < y.re) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.exp (-1))) :
    Q.K (k + 1) (x : ℂ) y = ∫ z in (0 : ℝ)..x, Q.K k (z : ℂ) y / (z : ℂ) := by
  rw [Q.K_eq (k + 1) y hy.2 _ (mem_ball_ofReal hx.1.le hx.2), Q.rel4 hy hy_re hx]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
  rw [Set.uIoc_of_le hx.1.le] at hz
  rw [Q.K_eq k y hy.1 _ (mem_ball_ofReal hz.1.le (hz.2.trans_lt hx.2)),
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hz.1.ne'), Complex.cpow_one]; ring
/-- Integral relation `(6k)`: for $\mathrm{Re}(y) > 0$ and $0 < t < 1$,
$t^y e^{-y t} G_{k+1}(t, y) = \int_0^t \frac{1-z}{z} z^y e^{-y z} G_k(z, y)\,dz$. -/
theorem rel6 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    (hy_re : 0 < y.re) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ^ y * Complex.exp (-y * (t : ℂ)) * Q.G (k + 1) (t : ℂ) y =
      ∫ z in (0 : ℝ)..t, ((1 - (z : ℂ)) / (z : ℂ)) *
        (z : ℂ) ^ y * Complex.exp (-y * (z : ℂ)) * Q.G k (z : ℂ) y := by
  have hkd (z : ℝ) (hz : z ∈ Set.Icc 0 t) : (z : ℂ) ∈ kolbergDomain := (eq_or_lt_of_le hz.1).elim
    (fun h ↦ by simpa [← h] using zero_mem_kolbergDomain)
    fun hz0 ↦ real_mem_kolbergDomain ⟨hz0, hz.2.trans_lt ht.2⟩
  have hce (a : ℝ) : ContinuousAt (fun z : ℝ ↦ Complex.exp (-y * z)) a := by fun_prop
  have hint : IntervalIntegrable (fun z : ℝ ↦ ((1 - (z : ℂ)) / (z : ℂ)) * (z : ℂ) ^ y *
      Complex.exp (-y * (z : ℂ)) * Q.G k (z : ℂ) y) MeasureTheory.volume 0 t :=
    (intervalIntegrable_cpow_mul ht.1.le (y := y - 1) (by simp; linarith) ((by fun_prop :
      Continuous fun z : ℝ ↦ (1 - (z : ℂ)) * Complex.exp (-y * z)).continuousOn.mul fun z hz ↦
      (continuousAt_ofReal_comp
        (Q.analytic_G k hy.1 _ (hkd z hz)).continuousAt).continuousWithinAt)).congr
    (fun z hz ↦ by rw [Set.uIoc_of_le ht.1.le] at hz; dsimp only [Pi.mul_apply]; rw
      [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hz.1.ne'), Complex.cpow_one]; ring)
  rw [mul_assoc]; refine cpow_mul_eq_integral
    (F := fun w : ℝ ↦ Complex.exp (-y * (w : ℂ)) * Q.G (k + 1) (w : ℂ) y) ht.1 hy_re
    ((hce 0).mul (continuousAt_ofReal_comp (a := 0) (by simpa using
      (Q.analytic_G (k + 1) hy.2 0 zero_mem_kolbergDomain).continuousAt)))
    ((hce t).mul (continuousAt_ofReal_comp (Q.analytic_G (k + 1) hy.2 _
      (hkd t ⟨ht.1.le, le_rfl⟩)).continuousAt)) hint fun z hz ↦ ?_
  have hzk := hkd z ⟨hz.1.le, hz.2.le⟩
  refine ((hasDerivAt_cpow_mul (Complex.ofReal_mem_slitPlane.mpr hz.1) (((hasDerivAt_id
    (z : ℂ)).const_mul (-y)).cexp.mul
    (Q.analytic_G (k + 1) hy.2 _ hzk).differentiableAt.hasDerivAt)).congr_deriv ?_).comp_ofReal
  simp only [Pi.mul_apply, id_eq]; rw [← Q.rel5 hy hzk, Complex.cpow_sub _ _
    (Complex.ofReal_ne_zero.mpr hz.1.ne'), Complex.cpow_one]
  field_simp [Complex.ofReal_ne_zero.mpr hz.1.ne', one_sub_ne_zero_of_kd hzk]; ring
/-- Integral relation `(8k)`: for $\mathrm{Re}(y) > 0$ and $0 < t < 1$,
$F_{k+1}(t, y) = \int_0^t \frac{1-z}{z} F_k(z, y)\,dz$. -/
theorem rel8 (Q : Quartet) {k : ℤ} {y : ℂ} (hy : y ∈ Q.domainY k ∩ Q.domainY (k + 1))
    (hy_re : 0 < y.re) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Q.F (k + 1) (t : ℂ) y =
      ∫ z in (0 : ℝ)..t, ((1 - (z : ℂ)) / (z : ℂ)) * Q.F k (z : ℂ) y := by
  rw [Q.F_eq_cpow_mul_exp_mul_G hy.2 (real_mem_kolbergDomain ht), Q.rel6 hy hy_re ht]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
  rw [Set.uIoc_of_le ht.1.le] at hz
  rw [Q.F_eq_cpow_mul_exp_mul_G hy.1 (real_mem_kolbergDomain ⟨hz.1, hz.2.trans_lt ht.2⟩)]; ring

/-! ### Operations on quartets -/

/-- Index shift $\mathcal{Q}^{\to d}$ of a quartet $\mathcal{Q}$ by $d \in \mathbb{Z}$. -/
def shift (Q : Quartet) (d : ℤ) : Quartet where
  F k := Q.F (k + d); G k := Q.G (k + d); H k := Q.H (k + d); K k := Q.K (k + d)
  domainY k := Q.domainY (k + d); analytic_H k := Q.analytic_H (k + d); K_eq k := Q.K_eq (k + d)
  G_eq k := Q.G_eq (k + d); F_eq k := Q.F_eq (k + d)
  rel1 k y hy := by
    simpa [add_right_comm] using Q.rel1 (k + d) y (by simpa [add_right_comm] using hy)
@[simp] theorem shift_F (Q : Quartet) (d k : ℤ) (t y : ℂ) :
    (Q.shift d).F k t y = Q.F (k + d) t y := by rfl
@[simp] theorem shift_G (Q : Quartet) (d k : ℤ) (t y : ℂ) :
    (Q.shift d).G k t y = Q.G (k + d) t y := by rfl
@[simp] theorem shift_H (Q : Quartet) (d k : ℤ) (x y : ℂ) :
    (Q.shift d).H k x y = Q.H (k + d) x y := by rfl
@[simp] theorem shift_K (Q : Quartet) (d k : ℤ) (x y : ℂ) :
    (Q.shift d).K k x y = Q.K (k + d) x y := by rfl
@[simp] theorem shift_domainY (Q : Quartet) (d k : ℤ) :
    (Q.shift d).domainY k = Q.domainY (k + d) := by rfl
/-- Scalar multiple $c \mathcal{Q}$ of a quartet $\mathcal{Q}$ by $c \in \mathbb{C}$. -/
def smul (c : ℂ) (Q : Quartet) : Quartet where
  F k t y := c * Q.F k t y; G k t y := c * Q.G k t y; H k x y := c * Q.H k x y
  K k x y := c * Q.K k x y; domainY := Q.domainY
  analytic_H k y hy := analyticOnNhd_const.mul (Q.analytic_H k y hy)
  K_eq k y hy x hx := by rw [Q.K_eq k y hy x hx]; ring
  G_eq k y hy t ht := by rw [Q.G_eq k y hy t ht]
  F_eq k y hy t ht := by rw [Q.F_eq k y hy t ht]
  rel1 k y hy x hx := by rw [deriv_const_mul_field, mul_left_comm, Q.rel1 k y hy x hx]
@[simp] theorem smul_F (c : ℂ) (Q : Quartet) (k : ℤ) (t y : ℂ) :
    (Q.smul c).F k t y = c * Q.F k t y := by rfl
@[simp] theorem smul_G (c : ℂ) (Q : Quartet) (k : ℤ) (t y : ℂ) :
    (Q.smul c).G k t y = c * Q.G k t y := by rfl
@[simp] theorem smul_H (c : ℂ) (Q : Quartet) (k : ℤ) (x y : ℂ) :
    (Q.smul c).H k x y = c * Q.H k x y := by rfl
@[simp] theorem smul_K (c : ℂ) (Q : Quartet) (k : ℤ) (x y : ℂ) :
    (Q.smul c).K k x y = c * Q.K k x y := by rfl
@[simp] theorem smul_domainY (c : ℂ) (Q : Quartet) (k : ℤ) :
    (Q.smul c).domainY k = Q.domainY k := by rfl
private lemma differentiableAt_K_of_ball (Q : Quartet) {k : ℤ} {y x : ℂ} (hy : y ∈ Q.domainY k)
    (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) ∩ Complex.slitPlane) :
    DifferentiableAt ℂ (fun z ↦ Q.K k z y) x :=
  (((hasDerivAt_id x).cpow_const (c := y) hx.2).differentiableAt.mul
    (Q.analytic_H k y hy x hx.1).differentiableAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx.1) (Q.K_eq k y hy))
/-- Sum $\mathcal{Q}_1 + \mathcal{Q}_2$ of two quartets on `Q₁.domainY k ∩ Q₂.domainY k`. -/
def add (Q₁ Q₂ : Quartet) : Quartet where
  F k t y := Q₁.F k t y + Q₂.F k t y; G k t y := Q₁.G k t y + Q₂.G k t y
  H k x y := Q₁.H k x y + Q₂.H k x y; K k x y := Q₁.K k x y + Q₂.K k x y
  domainY k := Q₁.domainY k ∩ Q₂.domainY k
  analytic_H k y hy := (Q₁.analytic_H k y hy.1).add (Q₂.analytic_H k y hy.2)
  K_eq k y hy x hx := by rw [Q₁.K_eq k y hy.1 x hx, Q₂.K_eq k y hy.2 x hx, mul_add]
  G_eq k y hy t ht := by rw [Q₁.G_eq k y hy.1 t ht, Q₂.G_eq k y hy.2 t ht]
  F_eq k y hy t ht := by rw [Q₁.F_eq k y hy.1 t ht, Q₂.F_eq k y hy.2 t ht]
  rel1 k y hy x hx := by rw [deriv_fun_add (differentiableAt_K_of_ball Q₁ hy.2.1 hx)
    (differentiableAt_K_of_ball Q₂ hy.2.2 hx), mul_add,
    Q₁.rel1 k y ⟨hy.1.1, hy.2.1⟩ x hx, Q₂.rel1 k y ⟨hy.1.2, hy.2.2⟩ x hx]
@[simp] theorem add_F (Q₁ Q₂ : Quartet) (k : ℤ) (t y : ℂ) :
    (Q₁.add Q₂).F k t y = Q₁.F k t y + Q₂.F k t y := by rfl
@[simp] theorem add_G (Q₁ Q₂ : Quartet) (k : ℤ) (t y : ℂ) :
    (Q₁.add Q₂).G k t y = Q₁.G k t y + Q₂.G k t y := by rfl
@[simp] theorem add_H (Q₁ Q₂ : Quartet) (k : ℤ) (x y : ℂ) :
    (Q₁.add Q₂).H k x y = Q₁.H k x y + Q₂.H k x y := by rfl
@[simp] theorem add_K (Q₁ Q₂ : Quartet) (k : ℤ) (x y : ℂ) :
    (Q₁.add Q₂).K k x y = Q₁.K k x y + Q₂.K k x y := by rfl
@[simp] theorem add_domainY (Q₁ Q₂ : Quartet) (k : ℤ) :
    (Q₁.add Q₂).domainY k = Q₁.domainY k ∩ Q₂.domainY k := by rfl
/-- The zero quartet with `domainY k = Set.univ`. -/
def zero : Quartet where
  F _ _ _ := 0; G _ _ _ := 0; H _ _ _ := 0; K _ _ _ := 0; domainY _ := Set.univ
  analytic_H _ _ _ := analyticOnNhd_const; K_eq _ _ _ _ _ := by simp
  G_eq _ _ _ _ _ := rfl; F_eq _ _ _ _ _ := rfl; rel1 _ _ _ _ _ := by simp
@[simp] theorem zero_F (k : ℤ) (t y : ℂ) : zero.F k t y = 0 := by rfl
@[simp] theorem zero_G (k : ℤ) (t y : ℂ) : zero.G k t y = 0 := by rfl
@[simp] theorem zero_H (k : ℤ) (x y : ℂ) : zero.H k x y = 0 := by rfl
@[simp] theorem zero_K (k : ℤ) (x y : ℂ) : zero.K k x y = 0 := by rfl
@[simp] theorem zero_domainY (k : ℤ) : zero.domainY k = Set.univ := by rfl
/-- Finite linear combination $\sum_{i \in s} c_i \mathcal{Q}_i$ of quartets. -/
def linearComb {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet) : Quartet where
  F k t y := ∑ i ∈ s, c i * (Q i).F k t y; G k t y := ∑ i ∈ s, c i * (Q i).G k t y
  H k x y := ∑ i ∈ s, c i * (Q i).H k x y; K k x y := ∑ i ∈ s, c i * (Q i).K k x y
  domainY k := ⋂ i ∈ s, (Q i).domainY k
  analytic_H k y hy := Finset.analyticOnNhd_fun_sum s fun i hi ↦
    analyticOnNhd_const.mul ((Q i).analytic_H k y (Set.mem_iInter₂.mp hy i hi))
  K_eq k y hy x hx := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(Q i).K_eq k y (Set.mem_iInter₂.mp hy i hi) x hx]; ring
  G_eq k y hy t ht := Finset.sum_congr rfl fun i hi ↦
    congrArg (c i * ·) ((Q i).G_eq k y (Set.mem_iInter₂.mp hy i hi) t ht)
  F_eq k y hy t ht := Finset.sum_congr rfl fun i hi ↦
    congrArg (c i * ·) ((Q i).F_eq k y (Set.mem_iInter₂.mp hy i hi) t ht)
  rel1 k y hy x hx := by
    rw [deriv_fun_sum fun i hi ↦ (differentiableAt_K_of_ball (Q i)
        (Set.mem_iInter₂.mp hy.2 i hi) hx).const_mul (c i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [deriv_const_mul_field, mul_left_comm,
      (Q i).rel1 k y ⟨Set.mem_iInter₂.mp hy.1 i hi, Set.mem_iInter₂.mp hy.2 i hi⟩ x hx]
@[simp] theorem linearComb_F {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet)
    (k : ℤ) (t y : ℂ) : (linearComb s c Q).F k t y = ∑ i ∈ s, c i * (Q i).F k t y := by rfl
@[simp] theorem linearComb_G {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet)
    (k : ℤ) (t y : ℂ) : (linearComb s c Q).G k t y = ∑ i ∈ s, c i * (Q i).G k t y := by rfl
@[simp] theorem linearComb_H {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet)
    (k : ℤ) (x y : ℂ) : (linearComb s c Q).H k x y = ∑ i ∈ s, c i * (Q i).H k x y := by rfl
@[simp] theorem linearComb_K {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet)
    (k : ℤ) (x y : ℂ) : (linearComb s c Q).K k x y = ∑ i ∈ s, c i * (Q i).K k x y := by rfl
@[simp] theorem linearComb_domainY {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Q : ι → Quartet)
    (k : ℤ) : (linearComb s c Q).domainY k = ⋂ i ∈ s, (Q i).domainY k := by rfl
end Quartet
end Quartets

section ODEUniqueness
private lemma contDiffAt_lin {n : WithTop ℕ∞} (a b : ℂ) : ContDiffAt ℂ n (fun z ↦ a + b * z) 0 :=
  contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fun_id)
private lemma iteratedDeriv_linear_zero {n : ℕ} (a b : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ a + b * z) 0 = if n = 0 then a else if n = 1 then b else 0 := by
  rw [iteratedDeriv_fun_add contDiffAt_const (contDiffAt_const.mul contDiffAt_fun_id),
    iteratedDeriv_const, iteratedDeriv_const_mul (f := fun x : ℂ ↦ x) b contDiffAt_fun_id,
    iteratedDeriv_fun_id]; rcases n with _ | _ | k <;> simp
private lemma iteratedDeriv_linear_mul_zero (a b : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ (a + b * z) * f z) 0 =
      a * iteratedDeriv n f 0 + n * b * iteratedDeriv (n - 1) f 0
  | 0 => by simp
  | n + 1 => by
    rw [iteratedDeriv_fun_mul (contDiffAt_lin a b) hf.contDiffAt, Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_eq_zero fun _ _ ↦ by
        rw [iteratedDeriv_linear_zero]; simp]
    simp only [iteratedDeriv_linear_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one,
      Nat.choose_one_right, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte, zero_add]; push_cast; ring
/-- Uniqueness of analytic solutions to the `(5k)` homogeneous ODE on `kolbergDomain`:
if $D$ is analytic on `kolbergDomain`, $y \notin -\mathbb{N}$, and
$\frac{t}{1 - t} D'(t) + y D(t) = 0$ on `kolbergDomain`, then $D = 0$ on `kolbergDomain`. -/
theorem analytic_ode_five_k_unique {D : ℂ → ℂ} {y : ℂ}
    (hD : AnalyticOnNhd ℂ D kolbergDomain) (hy : ∀ n : ℕ, y ≠ -(n : ℂ))
    (hode : ∀ t ∈ kolbergDomain, (t / (1 - t)) * deriv D t + y * D t = 0) :
    ∀ t ∈ kolbergDomain, D t = 0 := by
  have hD0 := hD 0 zero_mem_kolbergDomain
  let F : ℂ → ℂ := fun t ↦ (0 + 1 * t) * deriv D t + (y + (-y) * t) * D t
  have hFeq0 : F =ᶠ[𝓝 (0 : ℂ)] 0 := Filter.eventually_of_mem
    (isOpen_kolbergDomain.mem_nhds zero_mem_kolbergDomain) fun t ht ↦ by
      have heq := hode t ht; dsimp only [F, Pi.zero_apply]
      field_simp [Quartet.one_sub_ne_zero_of_kd ht] at heq; linear_combination heq
  have hiter : ∀ n : ℕ, iteratedDeriv n D 0 = 0 := fun n ↦ by
    induction n with
    | zero =>
      exact (mul_eq_zero.mp (by simpa using hode 0 zero_mem_kolbergDomain)).resolve_left
        (by simpa using hy 0)
    | succ m ih =>
      have hFiter : iteratedDeriv (m + 1) F 0 = 0 := by rw [hFeq0.iteratedDeriv_eq]; simp
      dsimp only [F] at hFiter
      rw [iteratedDeriv_fun_add ((contDiffAt_lin 0 1).mul hD0.deriv.contDiffAt)
          ((contDiffAt_lin y (-y)).mul hD0.contDiffAt),
        iteratedDeriv_linear_mul_zero 0 1 hD0.deriv, iteratedDeriv_linear_mul_zero y (-y) hD0]
        at hFiter
      simp only [zero_mul, mul_one, zero_add, Nat.add_sub_cancel, ← iteratedDeriv_succ', ih,
        mul_zero, add_zero] at hFiter
      exact (mul_eq_zero.mp (show (((m + 1 : ℕ) : ℂ) + y) * iteratedDeriv (m + 1) D 0 = 0 by
        linear_combination hFiter)).resolve_left fun hs ↦ hy (m + 1) (by linear_combination hs)
  refine fun t ht ↦ hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_kolbergDomain zero_mem_kolbergDomain (analyticOrderAt_eq_top.mp ?_) ht
  by_contra hne; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD0).mpr fun i _ ↦ hiter i
  exact Nat.not_succ_le_self m (Nat.cast_le.mp (hm ▸ hle))
end ODEUniqueness

section
open Polynomial (aeval aeval_def coeff_map map_C eval₂_mul eval₂_id)

section FertileQuartets
/-- A **fertile quartet** is a quartet `toQuartet` together with nonzero two-variable rational
functions $R_k(t, y) \in \overline{\mathbb{Q}}(y)(t)^*$ such that each $Y_k$ is cofinite inside
the complement of `ratFuncCoeffPoles (R k)` and $F_k(t, y) = t^y R_k(t, y)$ away from $t = 0$
and poles of $R_k(\cdot, y)$. -/
@[ext]
structure FertileQuartet extends Quartet where
  /-- Rational factors $R_k(t, y) \in \overline{\mathbb{Q}}(y)(t)^*$. -/
  R : ℤ → RatFunc (RatFunc AlgC)
  /-- Nonvanishing of $R_k(t, y)$ for every $k \in \mathbb{Z}$. -/
  R_ne_zero : ∀ k : ℤ, R k ≠ 0
  /-- Domain compatibility $Y_k \subseteq \mathbb{C} \setminus \mathrm{poles}(R_k)$. -/
  domainY_subset : ∀ k : ℤ, toQuartet.domainY k ⊆ (ratFuncCoeffPoles (R k))ᶜ
  /-- Cofiniteness of each parameter domain $Y_k$. -/
  domainY_cofinite : ∀ k : ℤ, (toQuartet.domainY k)ᶜ.Finite
  /-- Rationality $F_k(t, y) = t^y R_k(t, y)$ on `kolbergDomain \ {0}` away from $t$-poles. -/
  F_eq_ratFunc : ∀ k : ℤ, ∀ y ∈ toQuartet.domainY k, ∀ t ∈ kolbergDomain \ {0},
    Polynomial.aeval t (ratFuncEvalYComplex (R k) y).denom ≠ 0 →
      F k t y = t ^ y * ratFuncEvalXY (R k) t y

namespace FertileQuartet
/-- The pole set $Y(I) = \bigcup_{k \in I} \mathrm{poles}(R_k)$ for $I \subseteq \mathbb{Z}$. -/
def poleSet (Q : FertileQuartet) (I : Set ℤ) : Set ℂ := ⋃ k ∈ I, ratFuncCoeffPoles (Q.R k)
theorem poleSet_def (Q : FertileQuartet) (I : Set ℤ) :
    Q.poleSet I = ⋃ k ∈ I, ratFuncCoeffPoles (Q.R k) := by rfl
@[simp, grind =] theorem mem_poleSet_iff {Q : FertileQuartet} {I : Set ℤ} {y : ℂ} :
    y ∈ Q.poleSet I ↔ ∃ k ∈ I, y ∈ ratFuncCoeffPoles (Q.R k) := by simp [poleSet_def]
theorem finite_poleSet (Q : FertileQuartet) {I : Set ℤ} (hI : I.Finite) :
    (Q.poleSet I).Finite := hI.biUnion fun k _ ↦ finite_ratFuncCoeffPoles (Q.R k)

/-- Index shift $\mathcal{Q}^{\to d}$ of a fertile quartet. -/
def shift (Q : FertileQuartet) (d : ℤ) : FertileQuartet where
  toQuartet := Q.toQuartet.shift d; R k := Q.R (k + d); R_ne_zero k := Q.R_ne_zero (k + d)
  domainY_subset k := Q.domainY_subset (k + d); domainY_cofinite k := Q.domainY_cofinite (k + d)
  F_eq_ratFunc k y hy t ht hden := Q.F_eq_ratFunc (k + d) y hy t ht hden
@[simp] theorem shift_toQuartet (Q : FertileQuartet) (d : ℤ) :
    (Q.shift d).toQuartet = Q.toQuartet.shift d := by rfl
@[simp] theorem shift_R (Q : FertileQuartet) (d k : ℤ) : (Q.shift d).R k = Q.R (k + d) := by rfl
private lemma sum_div_eq_sum_prod_erase {α L : Type*} [DecidableEq α] [Field L] (s : Finset α)
    (c n d : α → L) (hd : ∀ i ∈ s, d i ≠ 0) :
    (∑ i ∈ s, c i * (n i * ∏ j ∈ s.erase i, d j)) / (∏ i ∈ s, d i) =
      ∑ i ∈ s, c i * (n i / d i) := by
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [← Finset.mul_prod_erase s d hi, ← mul_div_assoc', mul_div_mul_right _ _
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hd j (Finset.erase_subset _ _ hj))]
private lemma linearComb_evalYComplex {ι : Type*} (s : Finset ι) (c : ι → ℂ) (cAlg : ι → AlgC)
    (hca : ∀ i ∈ s, algebraMap AlgC ℂ (cAlg i) = c i) (R : ι → AlgC⟮X⟯⟮X⟯) {y : ℂ}
    (hyi : ∀ i ∈ s, y ∉ ratFuncCoeffPoles (R i))
    (hys : y ∉ ratFuncCoeffPoles (∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * R i)) :
    ratFuncEvalYComplex (∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * R i) y =
      ∑ i ∈ s, RatFunc.C (c i) * ratFuncEvalYComplex (R i) y := by
  classical
  let ι_sub := (ratFuncAvoidSubring y).subtype
  let hpn (i : s) := polyEvalYComplex_eq_map fun j ↦
    mem_ratFuncAvoidSubring_iff.mpr (mem_ratFuncPoles_iff.not.mp
      ((not_mem_ratFuncCoeffPoles_iff.mp (hyi i.1 i.2)).1 j))
  let hpd (i : s) := polyEvalYComplex_eq_map fun j ↦
    mem_ratFuncAvoidSubring_iff.mpr (mem_ratFuncPoles_iff.not.mp
      ((not_mem_ratFuncCoeffPoles_iff.mp (hyi i.1 i.2)).2 j))
  let pn (i : s) := (hpn i).choose; let pd (i : s) := (hpd i).choose
  let cSub (i : ι) : ratFuncAvoidSubring y := ⟨RatFunc.C (cAlg i), by simp [RatFunc.denom_C]⟩
  let P_tot : (ratFuncAvoidSubring y)[X] :=
    ∑ i ∈ s.attach, Polynomial.C (cSub i.1) * (pn i * ∏ j ∈ s.attach.erase i, pd j)
  let Q_tot : (ratFuncAvoidSubring y)[X] := ∏ i ∈ s.attach, pd i
  have hRsum : ∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * R i =
      algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (P_tot.map ι_sub) /
        algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (Q_tot.map ι_sub) := by
    simp only [P_tot, Q_tot, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul, map_C,
      map_sum, map_prod, map_mul, RatFunc.algebraMap_C]
    rw [sum_div_eq_sum_prod_erase s.attach _ _ _ fun i _ ↦ (hpd i).choose_spec.1 ▸
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (R i.1)), ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hpn i).choose_spec.1, (hpd i).choose_spec.1, RatFunc.num_div_denom]; rfl
  have hQ_ne : polyEvalYComplex y (Q_tot.map ι_sub) ≠ 0 := by
    rw [polyEvalYComplex_map_subtype]; simp only [Q_tot, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpd i).choose_spec.2 ▸
      (polyEvalYComplex_denom_monic (R i.1) y).ne_zero
  rw [hRsum, ratFuncEvalYComplex_eq_div (fun j ↦ by rw [coeff_map]; exact (P_tot.coeff j).2)
      (fun j ↦ by rw [coeff_map]; exact (Q_tot.coeff j).2) hQ_ne (hRsum ▸ hys),
    polyEvalYComplex_map_subtype P_tot, polyEvalYComplex_map_subtype Q_tot]
  simp only [P_tot, Q_tot, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul, map_C,
    map_sum, map_prod, map_mul, RatFunc.algebraMap_C]
  rw [sum_div_eq_sum_prod_erase s.attach _ _ _ fun i _ ↦ (hpd i).choose_spec.2 ▸
      RatFunc.algebraMap_ne_zero (polyEvalYComplex_denom_monic _ y).ne_zero,
    ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show evalAtYHom y (cSub i.1) = c i.1 by simp [cSub, RatFunc.eval_C, hca i.1 i.2],
      ← (hpn i).choose_spec.2, ← (hpd i).choose_spec.2]; rw [ratFuncEvalYComplex_def]
private lemma linearComb_F_eq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (cAlg : ι → AlgC)
    (hca : ∀ i ∈ s, algebraMap AlgC ℂ (cAlg i) = c i) (Q : ι → FertileQuartet) (k : ℤ) {y : ℂ}
    (hyi : y ∈ ⋂ i ∈ s, (Q i).toQuartet.domainY k)
    (hys : y ∉ ratFuncCoeffPoles (∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k))
    {t₀ : ℂ} (ht₀ : t₀ ∈ kolbergDomain \ {0})
    (ht₀_den : aeval t₀ (ratFuncEvalYComplex
      (∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k) y).denom ≠ 0) :
    ∑ i ∈ s, c i * (Q i).F k t₀ y =
      t₀ ^ y * ratFuncEvalXY (∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k) t₀ y := by
  let R_sum := ∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k
  have hsplit := linearComb_evalYComplex s c cAlg hca (fun i ↦ (Q i).R k)
    (fun i hi ↦ (Q i).domainY_subset k (Set.mem_iInter₂.mp hyi i hi)) hys
  let f₁ : ℂ → ℂ := fun t ↦ Complex.exp (-y * t) * (∑ i ∈ s, c i * (Q i).G k t y)
  have hf₁ : ContinuousAt f₁ t₀ := (by fun_prop : ContinuousAt (fun t ↦ Complex.exp (-y * t))
    t₀).mul ((Finset.analyticOnNhd_fun_sum s fun i hi ↦ analyticOnNhd_const.mul
      ((Q i).analytic_G k (Set.mem_iInter₂.mp hyi i hi))) t₀ ht₀.1).continuousAt
  have hsum_F (t : ℂ) (ht : t ∈ kolbergDomain) :
      ∑ i ∈ s, c i * (Q i).F k t y = t ^ y * f₁ t := by
    simp only [f₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(Q i).F_eq_cpow_mul_exp_mul_G (Set.mem_iInter₂.mp hyi i hi) ht]; ring
  rw [hsum_F t₀ ht₀.1, ratFuncEvalXY_def]; congr 1
  refine continuousAt_eq_of_open_diff_finite isOpen_kolbergDomain ht₀.1
    ((s.finite_toSet.biUnion fun i _ ↦
      finite_aeval_zero _ (RatFunc.denom_ne_zero (ratFuncEvalYComplex ((Q i).R k) y))).insert 0)
    hf₁ (hasDerivAt_ratFunc_eval (ratFuncEvalYComplex R_sum y) ht₀_den).continuousAt
    fun t ⟨ht_kd, ht_not⟩ ↦ ?_
  have ht0 : t ≠ 0 := fun h0 ↦ ht_not (Set.mem_insert_iff.mpr (Or.inl h0))
  have hden_i (i) (hi : i ∈ s) : aeval t (ratFuncEvalYComplex ((Q i).R k) y).denom ≠ 0 :=
    fun h0 ↦ ht_not (Set.mem_insert_of_mem 0 (Set.mem_biUnion hi h0))
  have hterm_d (i) (hi : i ∈ s) : Polynomial.eval₂ (RingHom.id ℂ) t
      (RatFunc.C (c i) * ratFuncEvalYComplex ((Q i).R k) y).denom ≠ 0 :=
    let ⟨_, hk⟩ := denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
      (RatFunc.denom_ne_zero _))
      (ratFunc_mul_eq (RatFunc.C (c i)) (ratFuncEvalYComplex ((Q i).R k) y))
    fun h0 ↦ hden_i i hi (by
      simpa [aeval_def, Algebra.algebraMap_self, RatFunc.denom_C, eval₂_mul,
        eval₂_id.symm.trans h0] using congrArg (Polynomial.eval₂ (RingHom.id ℂ) t) hk)
  refine mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl ht0))
    ((hsum_F t ht_kd).symm.trans ?_)
  dsimp only [R_sum]
  rw [hsplit, (ratFunc_eval_sum (RingHom.id ℂ) t s _ hterm_d).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ by
    rw [RatFunc.eval_mul (RingHom.id ℂ) t (by simp [RatFunc.denom_C])
        (by simpa [aeval_def, Algebra.algebraMap_self] using hden_i i hi), RatFunc.eval_C,
      (Q i).F_eq_ratFunc k y (Set.mem_iInter₂.mp hyi i hi) t ⟨ht_kd, ht0⟩ (hden_i i hi),
      ratFuncEvalXY_def, RingHom.id_apply]; ring

/-- Linear combination $\sum_{i \in s} c_i \mathcal{Q}_i$ of fertile quartets with algebraic
coefficients, provided it does not vanish identically. -/
def linearComb {ι : Type*} (s : Finset ι) (c : ι → ℂ) (hc : ∀ i ∈ s, IsAlgebraic ℚ (c i))
    (Q : ι → FertileQuartet)
    (hne : ∃ k₀ : ℤ, ∃ y₀ ∈ ⋂ i ∈ s, (Q i).toQuartet.domainY k₀,
      ∃ t ∈ kolbergDomain, ∑ i ∈ s, c i * (Q i).G k₀ t y₀ ≠ 0) : FertileQuartet := by
  classical
  let cAlg : ι → AlgC := fun i ↦
    if hi : i ∈ s then ⟨c i, mem_algebraicClosure_iff.mpr (hc i hi)⟩ else 0
  have hca : ∀ i ∈ s, algebraMap AlgC ℂ (cAlg i) = c i := fun i hi ↦ by simp [cAlg, hi]
  let R_sum : ℤ → AlgC⟮X⟯⟮X⟯ := fun k ↦ ∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k
  let QL := Quartet.linearComb s c (fun i ↦ (Q i).toQuartet)
  have hQL_cof (k : ℤ) : (QL.domainY k)ᶜ.Finite :=
    (show (QL.domainY k)ᶜ = ⋃ i ∈ s, ((Q i).toQuartet.domainY k)ᶜ by ext y; simp [QL]) ▸
      s.finite_toSet.biUnion fun i _ ↦ (Q i).domainY_cofinite k
  have hR_ne : ∀ k : ℤ, R_sum k ≠ 0 := fun k₁ hk₁ ↦ by
    have hk₁' : ∑ i ∈ s, RatFunc.C (RatFunc.C (cAlg i)) * (Q i).R k₁ = 0 := hk₁
    have hG_k1 (y) (hy : y ∈ QL.domainY k₁) (t) (ht : t ∈ kolbergDomain) : QL.G k₁ t y = 0 :=
      continuousAt_eq_of_open_diff_finite isOpen_kolbergDomain ht (Set.finite_singleton 0)
        (QL.analytic_G k₁ hy t ht).continuousAt continuousAt_const fun z hz ↦ (mul_eq_zero.mp (by
          rw [← QL.F_eq_cpow_mul_exp_mul_G hy hz.1, Quartet.linearComb_F]
          simpa [hk₁', ratFuncEvalXY_zero] using linearComb_F_eq s c cAlg hca Q k₁ hy
            (by rw [hk₁', ratFuncCoeffPoles_zero]; simp) hz
            (by simp [hk₁', ratFuncEvalYComplex_zero, RatFunc.denom_zero]))).resolve_left
          (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz.2)) (Complex.exp_ne_zero _))
    obtain ⟨k₀, y₀, hy₀, t₀, ht₀, hne₀⟩ := hne
    let J : Finset ℤ := Finset.Icc (min k₀ k₁) (max k₀ k₁)
    have hJ0 (y) (hy : y ∈ ⋂ j ∈ J, QL.domainY j) (hnat : ∀ n : ℕ, y ≠ -(n : ℂ)) :
        ∀ t ∈ kolbergDomain, QL.G k₀ t y = 0 := by
      have hyJ (j : ℤ) (hj1 : min k₀ k₁ ≤ j) (hj2 : j ≤ max k₀ k₁) : y ∈ QL.domainY j :=
        Set.mem_iInter₂.mp hy j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
      have hk1 := hyJ k₁ (min_le_right _ _) (le_max_right _ _)
      have hdown : ∀ m : ℕ, k₀ ≤ k₁ - m → ∀ t ∈ kolbergDomain, QL.G (k₁ - m) t y = 0 := by
        intro m; induction m with
        | zero => intro _ t ht; simpa using hG_k1 y hk1 t ht
        | succ m ih =>
          intro hm t ht
          have heq : k₁ - ((m + 1 : ℕ) : ℤ) + 1 = k₁ - (m : ℤ) := by push_cast; omega
          have hrel := QL.rel5 ⟨hyJ _ (le_trans (min_le_left _ _) hm) (by omega),
            heq ▸ hyJ _ (by omega) (by omega)⟩ ht
          rw [((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
              (isOpen_kolbergDomain.mem_nhds ht) fun z hz ↦ heq ▸ ih (by omega) z hz)).deriv,
            mul_zero, zero_add, heq, ih (by omega) t ht, mul_zero] at hrel; exact hrel.symm
      have hup : ∀ m : ℕ, k₁ + m ≤ k₀ → ∀ t ∈ kolbergDomain, QL.G (k₁ + m) t y = 0 := by
        intro m; induction m with
        | zero => intro _ t ht; simpa using hG_k1 y hk1 t ht
        | succ m ih =>
          intro hm t ht
          have heq : k₁ + (m : ℤ) + 1 = k₁ + ((m + 1 : ℕ) : ℤ) := by push_cast; omega
          refine analytic_ode_five_k_unique (QL.analytic_G _ (hyJ _ (by omega)
            (hm.trans (le_max_left _ _)))) hnat (fun z hz ↦ ?_) t ht
          rw [← heq, QL.rel5 ⟨hyJ _ (by omega) (by omega),
            heq ▸ hyJ _ (by omega) (hm.trans (le_max_left _ _))⟩ hz]; exact ih (by omega) z hz
      exact (le_total k₀ k₁).elim (fun _ ↦ (show k₁ - ((k₁ - k₀).toNat : ℤ) = k₀ by omega) ▸
        hdown _ (by omega)) fun _ ↦ (show k₁ + ((k₀ - k₁).toNat : ℤ) = k₀ by omega) ▸
          hup _ (by omega)
    obtain ⟨t₁, ⟨ht₁_kd, ht₁_g⟩, ht₁_not⟩ := exists_mem_nhds_diff_finite
      (Filter.inter_mem (isOpen_kolbergDomain.mem_nhds ht₀)
        ((QL.analytic_G k₀ hy₀ t₀ ht₀).continuousAt.eventually_ne hne₀))
      ((Set.finite_singleton 0).union (s.finite_toSet.biUnion fun i _ ↦
        finite_aeval_zero _ (polyEvalYComplex_denom_monic ((Q i).R k₀) y₀).ne_zero))
    have ht₁_0 : t₁ ≠ 0 := fun h ↦ ht₁_not (Or.inl h)
    have ht₁_den (i) (hi : i ∈ s) : aeval t₁ (polyEvalYComplex y₀ ((Q i).R k₀).denom) ≠ 0 :=
      fun h0 ↦ ht₁_not (Or.inr (Set.mem_biUnion hi h0))
    let ψ (y : ℂ) := ∑ i ∈ s, c i * (Complex.exp (y * t₁) * ratFuncEvalXY ((Q i).R k₀) t₁ y)
    have hG_eq_ψ (i) (y) (hyi : y ∈ (Q i).toQuartet.domainY k₀)
        (hpd : aeval t₁ (polyEvalYComplex y ((Q i).R k₀).denom) ≠ 0) :
        (Q i).G k₀ t₁ y = Complex.exp (y * t₁) * ratFuncEvalXY ((Q i).R k₀) t₁ y := by
      have hF := (Q i).F_eq_ratFunc k₀ y hyi t₁ ⟨ht₁_kd, ht₁_0⟩
        (aeval_ne_zero_of_dvd (denom_dvd_of_div (fun h0 ↦ hpd (by simp [h0]))
          (ratFuncEvalYComplex_def _ _)) hpd)
      rw [(Q i).F_eq_cpow_mul_exp_mul_G hyi ht₁_kd, mul_assoc] at hF
      rw [← mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl ht₁_0)) hF, ← mul_assoc,
        ← Complex.exp_add, show y * t₁ + -y * t₁ = 0 by ring, Complex.exp_zero, one_mul]
    have hψ₀ : ψ y₀ ≠ 0 := (show ψ y₀ = QL.G k₀ t₁ y₀ by
      rw [Quartet.linearComb_G]; exact Finset.sum_congr rfl fun i hi ↦
        by rw [hG_eq_ψ i y₀ (Set.mem_iInter₂.mp hy₀ i hi) (ht₁_den i hi)]).symm ▸ ht₁_g
    have hψ_cont : ContinuousAt ψ y₀ := continuousAt_fun_sum s fun i hi ↦ continuousAt_const.mul
      ((by fun_prop : ContinuousAt (fun y : ℂ ↦ Complex.exp (y * t₁)) y₀).mul
        (continuousAt_ratFuncEvalXY_of_denom_ne_zero ((Q i).R k₀)
          ((Q i).domainY_subset k₀ (Set.mem_iInter₂.mp hy₀ i hi)) (ht₁_den i hi)))
    have hden_ev : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ s, aeval t₁ (polyEvalYComplex y ((Q i).R k₀).denom) ≠ 0 :=
      (Finset.eventually_all s).mpr fun i hi ↦
        (continuousAt_aeval_polyEvalYComplex ((Q i).R k₀).denom (not_mem_ratFuncCoeffPoles_iff.mp
          ((Q i).domainY_subset k₀ (Set.mem_iInter₂.mp hy₀ i hi))).2).eventually_ne (ht₁_den i hi)
    obtain ⟨y₁, ⟨hy₁_1, hψ_ne, hden_y₁⟩, hy₁_not⟩ := exists_mem_nhds_diff_finite
      (Filter.inter_mem (Metric.ball_mem_nhds y₀ one_pos)
        ((hψ_cont.eventually_ne hψ₀).and hden_ev))
      (((by ext y; simp : (⋂ j ∈ J, QL.domainY j)ᶜ = ⋃ j ∈ J, (QL.domainY j)ᶜ) ▸
        J.finite_toSet.biUnion fun j _ ↦ hQL_cof j).union (Finset.finite_toSet
          ((Finset.range (Nat.floor ‖y₀‖ + 2)).image fun n : ℕ ↦ -(n : ℂ))))
    have hy₁_J : y₁ ∈ ⋂ j ∈ J, QL.domainY j := by_contra fun hnot ↦ hy₁_not (Or.inl hnot)
    have hy₁_nat : ∀ n : ℕ, y₁ ≠ -(n : ℂ) := fun n hn ↦ hy₁_not (Or.inr (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr <| by
        exact_mod_cast (show (n : ℝ) < (Nat.floor ‖y₀‖ : ℝ) + 2 by
          linarith [norm_le_norm_sub_add y₁ y₀, Nat.lt_floor_add_one ‖y₀‖,
            Complex.dist_eq y₁ y₀ ▸ Metric.mem_ball.mp hy₁_1,
            show (n : ℝ) = ‖y₁‖ by simp [hn]]), hn.symm⟩)))
    exact hψ_ne ((show QL.G k₀ t₁ y₁ = ψ y₁ by
      rw [Quartet.linearComb_G]; exact Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·)
        (hG_eq_ψ i y₁ (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hy₁_J k₀ (Finset.mem_Icc.mpr
          ⟨min_le_left _ _, le_max_left _ _⟩)) i hi) (hden_y₁ i hi))) ▸
      hJ0 y₁ hy₁_J hy₁_nat t₁ ht₁_kd)
  exact {
    toQuartet := { QL with
      domainY := fun k ↦ QL.domainY k ∩ (ratFuncCoeffPoles (R_sum k))ᶜ
      analytic_H := fun k y hy ↦ QL.analytic_H k y hy.1, K_eq := fun k y hy ↦ QL.K_eq k y hy.1
      G_eq := fun k y hy ↦ QL.G_eq k y hy.1, F_eq := fun k y hy ↦ QL.F_eq k y hy.1
      rel1 := fun k y hy ↦ QL.rel1 k y ⟨hy.1.1, hy.2.1⟩ }
    R := R_sum, R_ne_zero := hR_ne, domainY_subset := fun _ ↦ Set.inter_subset_right
    domainY_cofinite := fun k ↦ Set.compl_inter _ _ ▸ (hQL_cof k).union
      (by rw [compl_compl]; exact finite_ratFuncCoeffPoles _)
    F_eq_ratFunc := fun k y hy t ht hden ↦ linearComb_F_eq s c cAlg hca Q k hy.1 hy.2 ht hden }
end FertileQuartet
/-- **Repaired Kolbergization transcendence criterion** (`main.tex` lines 328–332):
for a fertile quartet `Q`, finite index set `I`, algebraic coefficients `A k` ($k \in I$),
rational $r \in \mathbb{Q}$ in $\bigcap_{k \in I} Y_k$ such that the linear combination
$g(t) = \sum_{k \in I} A_k R_k(t, r) \in \overline{\mathbb{Q}}(t)$ is nonzero and
$r \notin E(g)$, and any nonzero algebraic $x$ with $\|x\| < e^{-1}$, the sum
$\sum_{k \in I} A_k K_k(x, r)$ is transcendental over $\mathbb{Q}$. -/
theorem kolbergization_criterion (Q : FertileQuartet) (I : Finset ℤ) (A : ℤ → ℂ)
    (hA : ∀ k ∈ I, IsAlgebraic ℚ (A k)) (r : ℚ)
    (hr : ∀ k ∈ I, (r : ℂ) ∈ Q.toQuartet.domainY k) {x : ℂ} (hx0 : x ≠ 0)
    (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x)
    (hg0 : (∑ k ∈ I.attach,
      RatFunc.C ⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ *
        ratFuncEvalYAlg (Q.R k.1) r) ≠ 0)
    (hrE : ∀ n ∈ monomialExceptionalSet (∑ k ∈ I.attach,
      RatFunc.C ⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ *
        ratFuncEvalYAlg (Q.R k.1) r), r ≠ (n : ℚ)) :
    Transcendental ℚ (∑ k ∈ I, A k * Q.K k x (r : ℂ)) := by
  let t := treeSeries x; have ht_kd := treeSeries_mem_kolbergDomain hx_norm
  have ht_eq := treeSeries_mul_exp_neg hx_norm
  have ht_trans := complex_transcendental_of_mul_exp_neg_isAlgebraic
    (ht_eq.symm ▸ hx0) (ht_eq.symm ▸ hx_alg)
  have ht_ac : Transcendental AlgC t := complex_transcendental_algebraicClosure_iff.mpr ht_trans
  rw [show ∑ k ∈ I, A k * Q.K k x (r : ℂ) = t ^ (r : ℂ) * RatFunc.eval (algebraMap AlgC ℂ) t
      (∑ k ∈ I.attach, RatFunc.C ⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ *
        ratFuncEvalYAlg (Q.R k.1) r) by
    rw [ratFunc_eval_sum_of_transcendental ht_ac, Finset.mul_sum, ← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hden_C : aeval t (ratFuncEvalYComplex (Q.R k) (r : ℂ)).denom ≠ 0 := by
      simpa [ratFuncEvalYComplex_denom_rat, aeval_def, Polynomial.eval₂_map,
        Algebra.algebraMap_self] using
        ratFunc_aeval_denom_ne_zero_of_transcendental ht_ac (ratFuncEvalYAlg (Q.R k) r)
    rw [show Q.K k x (r : ℂ) = Q.F k t (r : ℂ) by rw [← ht_eq, Q.F_eq k _ (hr k hk) t ht_kd],
      Q.F_eq_ratFunc k (r : ℂ) (hr k hk) t ⟨ht_kd, treeSeries_ne_zero hx0 hx_norm⟩ hden_C,
      ratFuncEvalXY_rat_eq_eval_alg, ratFunc_eval_mul_of_transcendental ht_ac, RatFunc.eval_C]
    exact mul_left_comm _ _ _]
  exact complex_transcendental_cpow_mul_eval hg0 hrE ht_trans

/-- Pole-set formulation of `kolbergization_criterion` when `Q.domainY k` equals
`(ratFuncCoeffPoles (Q.R k))ᶜ`. -/
theorem kolbergization_criterion_of_not_mem_poleSet (Q : FertileQuartet) (I : Finset ℤ)
    (A : ℤ → ℂ) (hA : ∀ k ∈ I, IsAlgebraic ℚ (A k))
    (hdom : ∀ k : ℤ, (ratFuncCoeffPoles (Q.R k))ᶜ ⊆ Q.toQuartet.domainY k) (r : ℚ)
    (hr : (r : ℂ) ∉ Q.poleSet (I : Set ℤ)) {x : ℂ} (hx0 : x ≠ 0)
    (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x)
    (hg0 : (∑ k ∈ I.attach,
      RatFunc.C ⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ *
        ratFuncEvalYAlg (Q.R k.1) r) ≠ 0)
    (hrE : ∀ n ∈ monomialExceptionalSet (∑ k ∈ I.attach,
      RatFunc.C ⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ *
        ratFuncEvalYAlg (Q.R k.1) r), r ≠ (n : ℚ)) :
    Transcendental ℚ (∑ k ∈ I, A k * Q.K k x (r : ℂ)) :=
  kolbergization_criterion Q I A hA r (fun k hk ↦ hdom k fun hmem ↦
    hr (FertileQuartet.mem_poleSet_iff.mpr ⟨k, hk, hmem⟩)) hx0 hx_norm hx_alg hg0 hrE
end FertileQuartets

section UnitQuartet
private def unitPolyPosStep (Q : AlgC⟮X⟯[X]) : AlgC⟮X⟯[X] :=
  let R : AlgC⟮X⟯[X] := (1 - Polynomial.X) * Q
  ∑ j ∈ R.support, Polynomial.C (R.coeff j * (RatFunc.X + (j : AlgC⟮X⟯))⁻¹) * Polynomial.X ^ j
private lemma unitPolyPosStep_ode (Q : AlgC⟮X⟯[X]) : Polynomial.C RatFunc.X * unitPolyPosStep Q +
    Polynomial.X * (unitPolyPosStep Q).derivative = (1 - Polynomial.X) * Q := by
  ext j; have hL : (Polynomial.C RatFunc.X * unitPolyPosStep Q + Polynomial.X *
      (unitPolyPosStep Q).derivative).coeff j = (RatFunc.X + (j : AlgC⟮X⟯)) *
        (unitPolyPosStep Q).coeff j := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases j <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; ring
  rw [hL, unitPolyPosStep, coeff_sum_C_mul_X_pow]; split_ifs with hj
  · rw [mul_left_comm, mul_inv_cancel₀ (by
      rw [← map_natCast RatFunc.C j, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
      exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (j : AlgC))), mul_one]
  · rw [mul_zero, Polynomial.notMem_support_iff.mp hj]
private def unitPolyPos : ℕ → AlgC⟮X⟯[X]
  | 0 => 1 | m + 1 => unitPolyPosStep (unitPolyPos m)
private lemma unitPolyPos_ne_zero (m : ℕ) : unitPolyPos m ≠ 0 := by
  have h0 : (unitPolyPos m).coeff 0 = (RatFunc.X : AlgC⟮X⟯)⁻¹ ^ m := by
    induction m with
    | zero => simp [unitPolyPos]
    | succ m ih =>
      have hR0 : ((1 - Polynomial.X) * unitPolyPos m).coeff 0 = (unitPolyPos m).coeff 0 := by
        simp [sub_mul]
      rw [unitPolyPos, unitPolyPosStep, coeff_sum_C_mul_X_pow]; split_ifs with hmem
      · simp [hR0, ih, pow_succ]
      · exact absurd (hR0 ▸ Polynomial.notMem_support_iff.mp hmem)
          (ih ▸ pow_ne_zero m (inv_ne_zero RatFunc.X_ne_zero))
  exact fun hm ↦ pow_ne_zero m (inv_ne_zero RatFunc.X_ne_zero)
    (by rw [← h0, hm, Polynomial.coeff_zero])
private def unitRNeg : ℕ → AlgC⟮X⟯⟮X⟯
  | 0 => 1 | n + 1 => (RatFunc.C (RatFunc.X : AlgC⟮X⟯) * unitRNeg n +
      RatFunc.X * RatFunc.deriv (unitRNeg n)) / (1 - RatFunc.X)
private lemma one_sub_ratFunc_X_ne_zero : (1 - RatFunc.X : AlgC⟮X⟯⟮X⟯) ≠ 0 := fun h0 ↦ by
  rw [← map_one (algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯), ← RatFunc.algebraMap_X, ← map_sub] at h0
  simpa using congrArg (Polynomial.eval 0)
    (RatFunc.algebraMap_injective AlgC⟮X⟯ (h0.trans (map_zero _).symm))
private lemma unitRNeg_prop (n : ℕ) :
    ∃ d : ℕ, ∃ P : AlgC⟮X⟯[X], P.eval 0 ≠ 0 ∧ unitRNeg n = algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ P /
      algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ ((Polynomial.X - 1) ^ d) := by
  let aM := algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯; induction n with
  | zero => exact ⟨0, 1, by simp, by simp [unitRNeg]⟩
  | succ n ih =>
    obtain ⟨d, P, hP0, hR⟩ := ih; let Q : AlgC⟮X⟯[X] := (Polynomial.X - 1) ^ d
    let P' := -(Polynomial.C RatFunc.X * P * Q + Polynomial.X *
      (Q * P.derivative - P * Q.derivative))
    have hQ_a : aM Q = (RatFunc.X - 1) ^ d := by simp [aM, Q, RatFunc.algebraMap_X]
    refine ⟨2 * d + 1, P', by simp [P', Q, hP0, RatFunc.X_ne_zero], ?_⟩
    rw [unitRNeg, hR, RatFunc.deriv_div P Q, map_pow aM Q 2,
      show (1 - RatFunc.X : AlgC⟮X⟯⟮X⟯) = -(RatFunc.X - 1) by ring,
      show aM ((Polynomial.X - 1) ^ (2 * d + 1)) = aM Q ^ 2 * (RatFunc.X - 1) by
        simp only [aM, Q, map_pow, map_sub, map_one, RatFunc.algebraMap_X]; ring, hQ_a]
    simp only [P', aM, map_neg, map_add, map_sub, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, hQ_a]; field_simp [show (RatFunc.X - 1 : AlgC⟮X⟯⟮X⟯) ≠ 0 from
        fun h ↦ one_sub_ratFunc_X_ne_zero (by linear_combination -h)]
private def unitR (k : ℤ) : AlgC⟮X⟯⟮X⟯ := if 1 ≤ k then
  algebraMap AlgC⟮X⟯[X] AlgC⟮X⟯⟮X⟯ (unitPolyPos (k - 1).toNat) else unitRNeg (1 - k).toNat
private lemma unitR_ne_zero (k : ℤ) : unitR k ≠ 0 := by
  rw [unitR]; split_ifs
  · exact RatFunc.algebraMap_ne_zero (unitPolyPos_ne_zero _)
  · obtain ⟨d, P, hP0, hR⟩ := unitRNeg_prop (1 - k).toNat; rw [hR]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero fun h0 ↦ hP0 (by simp [h0]))
      (RatFunc.algebraMap_ne_zero ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero)
private lemma unitR_denom_dvd (k : ℤ) : ∃ d : ℕ, (unitR k).denom ∣ (Polynomial.X - 1) ^ d := by
  rw [unitR]; split_ifs
  · exact ⟨0, (RatFunc.denom_dvd (one_ne_zero (α := AlgC⟮X⟯[X]))).mpr
      ⟨unitPolyPos (k - 1).toNat, by simp⟩⟩
  · obtain ⟨d, _, _, hR⟩ := unitRNeg_prop (1 - k).toNat
    exact ⟨d, denom_dvd_of_div ((Polynomial.monic_X_sub_C (1 : AlgC⟮X⟯)).pow d).ne_zero hR⟩
private lemma unitR_ode (k : ℤ) : RatFunc.C (RatFunc.X : AlgC⟮X⟯) * unitR (k + 1) +
    RatFunc.X * RatFunc.deriv (unitR (k + 1)) = (1 - RatFunc.X) * unitR k := by
  by_cases hk : 1 ≤ k
  · let p := unitPolyPos (k - 1).toNat
    simp only [unitR, hk, show 1 ≤ k + 1 by omega, ↓reduceIte,
      show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega, unitPolyPos]
    rw [RatFunc.deriv_algebraMap,
      ← RatFunc.algebraMap_C (RatFunc.X : AlgC⟮X⟯), ← map_mul,
      ← RatFunc.algebraMap_X (K := AlgC⟮X⟯), ← map_mul, ← map_add, unitPolyPosStep_ode, map_mul,
      map_sub, map_one, RatFunc.algebraMap_X]
  · by_cases hk0 : k = 0
    · subst hk0; simp [unitR, unitPolyPos, unitRNeg, mul_div_cancel₀ _ one_sub_ratFunc_X_ne_zero]
    · simp only [unitR, hk, show ¬1 ≤ k + 1 by omega, ↓reduceIte, show (1 - k).toNat =
        (1 - (k + 1)).toNat + 1 by omega, unitRNeg, mul_div_cancel₀ _ one_sub_ratFunc_X_ne_zero]
private def unitH (k : ℤ) (x y : ℂ) : ℂ :=
  Complex.exp (y * treeSeries x) * ratFuncEvalXY (unitR k) (treeSeries x) y
private lemma unitH_analytic (k : ℤ) (y : ℂ) (hy : y ∉ ratFuncCoeffPoles (unitR k)) :
    AnalyticOnNhd ℂ (fun x ↦ unitH k x y) (Metric.ball 0 (Real.exp (-1))) := fun x hx ↦ by
  have hxn : ‖x‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hT := analyticOnNhd_treeSeries x hx; let g := ratFuncEvalYComplex (unitR k) y
  have hpoly (p : ℂ[X]) : AnalyticAt ℂ (fun z ↦ aeval (treeSeries z) p) x := by
    simpa only [aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Pi.mul_def, Pi.pow_def,
      Algebra.algebraMap_self] using
      Finset.analyticAt_fun_sum p.support fun i _ ↦ analyticAt_const.mul (hT.pow i)
  exact (analyticAt_const.mul hT).cexp.mul <| by
    simpa only [ratFuncEvalXY_def, RatFunc.eval, aeval_def, Algebra.algebraMap_self,
      Pi.div_def] using (hpoly g.num).div (hpoly g.denom)
      (aeval_polyEvalYComplex_denom_ne_zero (unitR_denom_dvd k).choose_spec hy
        (treeSeries_ne_one hxn)).2
private lemma unitH_rel3 (k : ℤ) {y : ℂ}
    (hy : y ∈ (ratFuncCoeffPoles (unitR k))ᶜ ∩ (ratFuncCoeffPoles (unitR (k + 1)))ᶜ)
    {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) :
    x * deriv (fun z ↦ unitH (k + 1) z y) x + y * unitH (k + 1) x y = unitH k x y := by
  have hxn : ‖x‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hx
  let t := treeSeries x; have ht_ne1 : 1 - t ≠ 0 := sub_ne_zero.mpr (treeSeries_ne_one hxn).symm
  let g₁ := ratFuncEvalYComplex (unitR (k + 1)) y
  obtain ⟨hp₁, hden₁⟩ := aeval_polyEvalYComplex_denom_ne_zero
    (unitR_denom_dvd (k + 1)).choose_spec hy.2 (treeSeries_ne_one hxn)
  obtain ⟨hp₀, _⟩ := aeval_polyEvalYComplex_denom_ne_zero
    (unitR_denom_dvd k).choose_spec hy.1 (treeSeries_ne_one hxn)
  have hT := hasDerivAt_treeSeries hxn
  have hR_der : HasDerivAt (fun z ↦ ratFuncEvalXY (unitR (k + 1)) (treeSeries z) y)
      (RatFunc.eval (RingHom.id ℂ) t (RatFunc.deriv g₁) * deriv treeSeries x) x := by
    simpa only [Function.comp_def, ratFuncEvalXY_def] using
      (hasDerivAt_ratFunc_eval g₁ hden₁).comp x hT
  have hH_der := ((hT.const_mul y).cexp.mul hR_der).deriv
  simp only [Pi.mul_def] at hH_der
  dsimp only [unitH]; rw [hH_der]; simp only [ratFuncEvalXY_def]; apply mul_left_cancel₀ ht_ne1
  linear_combination Complex.exp (y * t) * ((y * RatFunc.eval (RingHom.id ℂ) t g₁ +
      RatFunc.eval (RingHom.id ℂ) t (RatFunc.deriv g₁)) *
    (by rw [mul_deriv_treeSeries hxn, mul_div_cancel₀ _ ht_ne1] :
      (1 - t) * (x * deriv treeSeries x) = t) +
    ratFuncEvalYComplex_ode_eval (unitR_ode k) hy.2 hy.1
      (by simpa [aeval_def, Algebra.algebraMap_self] using hp₁)
      (by simpa [aeval_def, Algebra.algebraMap_self] using hp₀))
/-- The canonical fertile quartet $\mathcal{K}_{\mathrm{unit}}$ generated from $F_1(t, y) = t^y$
(so $R_1(t, y) = 1$, $H_1(x, y) = e^{y T(x)}$, $K_1(x, y) = x^y e^{y T(x)}$). -/
def unitFertileQuartet : FertileQuartet where
  toQuartet :=
    Quartet.ofH unitH (fun k ↦ (ratFuncCoeffPoles (unitR k))ᶜ) unitH_analytic unitH_rel3
  R := unitR; R_ne_zero := unitR_ne_zero; domainY_subset _ := Set.Subset.rfl
  domainY_cofinite k := by rw [Quartet.ofH_domainY, compl_compl]; exact finite_ratFuncCoeffPoles _
  F_eq_ratFunc k y _ t ht _ := by
    rw [Quartet.ofH_F, cpow_mul_exp_neg ht.1.1 y, mul_assoc, unitH,
      treeSeries_mul_exp_neg_eq_self ht.1, ← mul_assoc (Complex.exp (-y * t)), ← Complex.exp_add,
      show -y * t + y * t = 0 by ring, Complex.exp_zero, one_mul]
@[simp] theorem unitFertileQuartet_R_one : unitFertileQuartet.R 1 = 1 := by
  simp [unitFertileQuartet, unitR, unitPolyPos]
@[simp] theorem unitFertileQuartet_K_one (x y : ℂ) :
    unitFertileQuartet.K 1 x y = x ^ y * Complex.exp (y * treeSeries x) := by
  simp [unitFertileQuartet, unitH, ratFuncEvalXY_def, unitR, unitPolyPos]
private lemma norm_quarter_lt_exp_neg_one : ‖(1 / 4 : ℂ)‖ < Real.exp (-1) := by
  simpa [norm_div, Complex.norm_ofNat, ← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring]
    using (by nlinarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)] :
      (1 / 4 : ℝ) < Real.exp (-1 / 2) * Real.exp (-1 / 2))
/-- Non-vacuity of `kolbergization_criterion`: `unitFertileQuartet.K 1 (1 / 4) 1` is
transcendental over $\mathbb{Q}$. -/
theorem unitFertileQuartet_nonvacuity :
    Transcendental ℚ (unitFertileQuartet.K 1 (1 / 4 : ℂ) (1 : ℚ)) := by
  have hg1 : (∑ k ∈ ({1} : Finset ℤ).attach,
      RatFunc.C ⟨(1 : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_one⟩ *
        ratFuncEvalYAlg (unitFertileQuartet.R k.1) (1 : ℚ)) = 1 := by
    simp only [show (⟨(1 : ℂ), mem_algebraicClosure_iff.mpr isAlgebraic_one⟩ : AlgC) = 1 from rfl,
      map_one, one_mul]
    rw [Finset.sum_attach ({1} : Finset ℤ)
      fun k ↦ ratFuncEvalYAlg (unitFertileQuartet.R k) 1]; simp
  simpa using kolbergization_criterion unitFertileQuartet {1} (fun _ ↦ 1)
    (fun _ _ ↦ isAlgebraic_one) (1 : ℚ) (fun k hk ↦ by
      simp [Finset.mem_singleton.mp hk, unitFertileQuartet, unitR, unitPolyPos])
    (x := (1 / 4 : ℂ)) (by norm_num) norm_quarter_lt_exp_neg_one
    (by simpa using (isAlgebraic_algebraMap (1 / 4 : ℚ) : IsAlgebraic ℚ (((1 / 4 : ℚ) : ℂ))))
    (by rw [hg1]; exact one_ne_zero) fun n hn ↦ by
      rw [hg1] at hn; rw [subsingleton_monomialExceptionalSet (one_ne_zero (α := AlgC⟮X⟯)) hn
        (mem_monomialExceptionalSet_iff (n := 0).mpr ⟨1, by simp⟩)]; norm_num
/-- Erratum 2 counterexample 1 (`main.tex` lines 328–330): omitting `r ∉ E(g)` renders the literal
Kolbergization criterion false, since for `Q = unitFertileQuartet`, `I = {1}`, `A 1 = 1`, `r = 0`,
and `x = 1 / 4`, all stated hypotheses hold while `∑ k ∈ I, A k * Q.K k x r = 1` is algebraic. -/
theorem kolbergization_criterion_missing_exceptional_counterexample :
    ∃ (Q : FertileQuartet) (I : Finset ℤ) (A : ℤ → ℂ) (r : ℚ) (x : ℂ),
      (∀ k ∈ I, IsAlgebraic ℚ (A k)) ∧ (∃ k ∈ I, A k ≠ 0) ∧
      (∀ k ∈ I, (r : ℂ) ∈ Q.toQuartet.domainY k) ∧ (r : ℂ) ∉ Q.poleSet (I : Set ℤ) ∧
      x ≠ 0 ∧ ‖x‖ < Real.exp (-1) ∧ IsAlgebraic ℚ x ∧
      ¬Transcendental ℚ (∑ k ∈ I, A k * Q.K k x (r : ℂ)) := by
  refine ⟨unitFertileQuartet, {1}, fun _ ↦ 1, 0, 1 / 4, fun _ _ ↦ isAlgebraic_one,
    ⟨1, by simp, one_ne_zero⟩, fun k hk ↦ by
      simp [Finset.mem_singleton.mp hk, unitFertileQuartet, unitR, unitPolyPos],
    by simp [FertileQuartet.poleSet_def, unitFertileQuartet_R_one], by norm_num,
    norm_quarter_lt_exp_neg_one, by simpa using (isAlgebraic_algebraMap (1 / 4 : ℚ) :
      IsAlgebraic ℚ (((1 / 4 : ℚ) : ℂ))), by simpa [Transcendental, unitFertileQuartet_K_one]
      using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))⟩
/-- Erratum 2 note (`main.tex` line 330): Kolberg's series at `x = 1`, `r = 1`, `k = 0` diverges
since `1 ≤ ‖(1 + n)^n / n!‖` for all `n : ℕ`, confirming why `‖x‖ < exp (-1)` is essential. -/
theorem not_summable_kolberg_series_at_one :
    ¬Summable fun n : ℕ ↦ (1 + (n : ℂ)) ^ n / (n.factorial : ℂ) := by
  intro hsum
  have hfac : ∀ n : ℕ, n.factorial ≤ (n + 1) ^ n := Nat.rec (by simp) fun n ih ↦ by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.le_succ _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
  have hge : ∀ n : ℕ, 1 ≤ ‖(1 + (n : ℂ)) ^ n / (n.factorial : ℂ)‖ := fun n ↦ by
    rw [norm_div, norm_pow, show (1 + (n : ℂ)) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast, Complex.norm_natCast, one_le_div (Nat.cast_pos.mpr n.factorial_pos)]
    exact_mod_cast hfac n
  exact absurd (ge_of_tendsto (by simpa using hsum.tendsto_atTop_zero.norm)
    (Filter.Eventually.of_forall hge)) (by norm_num)
end UnitQuartet
end
end
end
end Papers.arxiv_2104_12196
