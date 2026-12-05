module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11874.VariationalFunctional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kac Integral Equations, Eigenvalues, and Schur Quadratic-Form Bounds

Formalizes the mean kernel integrals $k(a)$ and $k_2(a)$, the transcendental root equations for
the Kac integral operators associated with the stationary and zero-initialized
Ornstein–Uhlenbeck kernels, full eigenpair characterizations, largest-eigenvalue inequalities, and
positive ground-state Schur quadratic-form bounds, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11874.ouMeanKernel1`, `Papers.arxiv_2106_11874.ouMeanKernel2`
* `Papers.arxiv_2106_11874.kacRoot1`, `Papers.arxiv_2106_11874.kacEigenvalue1`
* `Papers.arxiv_2106_11874.kacRoot2`, `Papers.arxiv_2106_11874.kacEigenvalue2`
* `Papers.arxiv_2106_11874.IsKernelEigenpair`
* `Papers.arxiv_2106_11874.propKac1_eigenpair_iff`,
  `Papers.arxiv_2106_11874.propKac1_largest_eigenvalue`
* `Papers.arxiv_2106_11874.propKac2_eigenpair_iff`,
  `Papers.arxiv_2106_11874.propKac2_largest_eigenvalue`
* `Papers.arxiv_2106_11874.ouKernel1_quad_le`, `Papers.arxiv_2106_11874.ouKernel2_quad_le`

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 4 (``, ``, ``,
    ``, ``)
  - Section 4.1 (``, ``, ``)

## Formalization Notes

* In `` (`paper.tex:621-662`), the statement and proof omit the odd-eigenfunction
  branch `\tan(ay/2) = -y` (equivalently `\sin(ay/2) + y \cos(ay/2) = 0`), corresponding to
  odd eigenfunctions `\sin(ay(x - 1/2))` around `x = 1/2`. The largest eigenvalue `\eta_0` is
  unaffected because every positive root of `\tan(ay/2) = -y` exceeds `\pi/a > y_0(a)`.
* In `` (`paper.tex:713`), `\lambda_0^{(2)}(a)` omits the square on `y_0^{(2)}(a)`
  in the denominator; the value from `` and Table 2 is
  `\frac{1}{a^2(1 + (y_0^{(2)}(a))^2)}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2106_11874

section MeanKernels

/-- Mean integral `k(a) = ∫_0^1 ∫_0^1 K(y, z) dz dy` of the stationary OU kernel. -/
def ouMeanKernel1 (a : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ouKernel1 a y z

theorem ouMeanKernel1_def (a : ℝ) :
    ouMeanKernel1 a = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ouKernel1 a y z := by
  unfold ouMeanKernel1; rfl

/-- Mean integral `k₂(a) = ∫_0^1 ∫_0^1 K₂(y, z) dz dy` of the zero-initialized OU kernel. -/
def ouMeanKernel2 (a : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ouKernel2 a y z

theorem ouMeanKernel2_def (a : ℝ) :
    ouMeanKernel2 a = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ouKernel2 a y z := by
  unfold ouMeanKernel2; rfl

private lemma hasDerivAt_const_mul_exp {c k : ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (k * s)) (k * c * Real.exp (k * t)) t :=
  (((hasDerivAt_id t).const_mul k).exp.const_mul c).congr_deriv (by simp; ring)

private lemma integral_exp_mul_sub {c s t : ℝ} (hc : c ≠ 0) :
    ∫ u in s..t, Real.exp (c * u) = (Real.exp (c * t) - Real.exp (c * s)) / c := by
  have hderiv : ∀ x ∈ uIcc s t,
      HasDerivAt (fun u ↦ (1 / c) * Real.exp (c * u)) (Real.exp (c * x)) x :=
    fun x _ ↦ (hasDerivAt_const_mul_exp (c := 1 / c) (k := c) x).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]; ring

private lemma integral_exp_add_mul {b c s t : ℝ} (hc : c ≠ 0) :
    ∫ u in s..t, Real.exp (b + c * u) = (Real.exp (b + c * t) - Real.exp (b + c * s)) / c := by
  simp_rw [Real.exp_add, intervalIntegral.integral_const_mul, integral_exp_mul_sub hc]; ring_nf

private lemma inner_exp_abs_integral {a y : ℝ} (ha : a ≠ 0) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1, Real.exp (-a * |y - z|) =
      (2 - Real.exp (-a * y) - Real.exp (-a * (1 - y))) / a := by
  have hint : IntervalIntegrable (fun z ↦ Real.exp (-a * |y - z|)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint0y : IntervalIntegrable _ volume 0 y := hint.mono_set
    (by rw [uIcc_of_le zero_le_one, uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2)
  have hinty1 : IntervalIntegrable _ volume y 1 := hint.mono_set
    (by rw [uIcc_of_le zero_le_one, uIcc_of_le hy.2]; exact Icc_subset_Icc_left hy.1)
  have hleft : ∫ z in (0 : ℝ)..y, Real.exp (-a * |y - z|) = (1 - Real.exp (-a * y)) / a := by
    have hc : ∫ z in (0 : ℝ)..y, Real.exp (-a * |y - z|) =
        ∫ z in (0 : ℝ)..y, Real.exp (-a * y + a * z) :=
      intervalIntegral.integral_congr fun z hz ↦ congrArg Real.exp <| by
        rw [uIcc_of_le hy.1] at hz; rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; ring
    rw [hc, integral_exp_add_mul ha]; simp [mul_zero]
  have hright : ∫ z in y..(1 : ℝ), Real.exp (-a * |y - z|) =
      (1 - Real.exp (-a * (1 - y))) / a := by
    have hc : ∫ z in y..(1 : ℝ), Real.exp (-a * |y - z|) =
        ∫ z in y..(1 : ℝ), Real.exp (a * y + -a * z) :=
      intervalIntegral.integral_congr fun z hz ↦ congrArg Real.exp <| by
        rw [uIcc_of_le hy.2] at hz; rw [abs_of_nonpos (sub_nonpos.mpr hz.1)]; ring
    rw [hc, integral_exp_add_mul (neg_ne_zero.mpr ha), show a * y + -a * y = 0 by ring,
      Real.exp_zero, show a * y + -a * 1 = -a * (1 - y) by ring]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0y hinty1, hleft, hright]; ring

/-- Closed-form expression `k(a) = (a + exp (-a) - 1) / a ^ 3` for `a ≠ 0`. -/
theorem ouMeanKernel1_eq {a : ℝ} (ha : a ≠ 0) :
    ouMeanKernel1 a = (a + Real.exp (-a) - 1) / a ^ 3 := by
  rw [ouMeanKernel1_def]; simp_rw [ouKernel1_apply, intervalIntegral.integral_const_mul]
  have hc : ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, Real.exp (-a * |y - z|) =
      ∫ y in (0 : ℝ)..1, (2 - Real.exp (-a * y) - Real.exp (-a * (1 - y))) / a :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy; exact inner_exp_abs_integral ha hy
  have hie1 : IntervalIntegrable (fun y ↦ Real.exp (-a * y)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have he1 : ∫ y in (0 : ℝ)..1, Real.exp (-a * y) = (1 - Real.exp (-a)) / a := by
    rw [integral_exp_mul_sub (neg_ne_zero.mpr ha)]; simp; ring
  have he2 : ∫ y in (0 : ℝ)..1, Real.exp (-a * (1 - y)) = (1 - Real.exp (-a)) / a := by
    have hc2 : ∫ y in (0 : ℝ)..1, Real.exp (-a * (1 - y)) =
        ∫ y in (0 : ℝ)..1, Real.exp (-a + a * y) :=
      intervalIntegral.integral_congr fun y _ ↦ congrArg Real.exp (by ring)
    rw [hc2, integral_exp_add_mul ha]; simp
  rw [hc, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (intervalIntegrable_const.sub hie1)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable,
    intervalIntegral.integral_sub intervalIntegrable_const hie1,
    show ∫ _ in (0 : ℝ)..1, (2 : ℝ) = 2 by simp, he1, he2]; field_simp; ring

/-- Positivity `0 < ouMeanKernel1 a` of the stationary OU kernel average for `a > 0`. -/
theorem ouMeanKernel1_pos {a : ℝ} (ha : 0 < a) : 0 < ouMeanKernel1 a := by
  rw [ouMeanKernel1_eq ha.ne']
  exact div_pos (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ha.ne')]) (pow_pos ha 3)

/-- Closed-form expression `k₂(a) = (1 + 2 * a - (2 - exp (-a)) ^ 2) / (2 * a ^ 3)` for
`a ≠ 0`. -/
theorem ouMeanKernel2_eq {a : ℝ} (ha : a ≠ 0) :
    ouMeanKernel2 a = (1 + 2 * a - (2 - Real.exp (-a)) ^ 2) / (2 * a ^ 3) := by
  rw [ouMeanKernel2_def]
  have hiCont : ∀ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) →
      IntervalIntegrable (fun y ↦ ∫ z in (0 : ℝ)..1, f y z) volume 0 1 := fun _ hc ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1).continuousOn
      |>.intervalIntegrable
  have hsub1 : ∀ y : ℝ, (∫ z in (0 : ℝ)..1, Real.exp (-a * |y - z|) - Real.exp (-a * (y + z))) =
      (∫ z in (0 : ℝ)..1, Real.exp (-a * |y - z|)) -
        (∫ z in (0 : ℝ)..1, Real.exp (-a * (y + z))) := fun y ↦
    intervalIntegral.integral_sub (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hsplit : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ouKernel2 a y z) = ouMeanKernel1 a -
      (1 / (2 * a)) * (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, Real.exp (-a * (y + z))) := by
    rw [ouMeanKernel1_def]
    simp_rw [ouKernel2_apply, ouKernel1_apply, intervalIntegral.integral_const_mul, hsub1]
    rw [intervalIntegral.integral_sub (hiCont (fun y z ↦ Real.exp (-a * |y - z|)) (by fun_prop))
      (hiCont (fun y z ↦ Real.exp (-a * (y + z))) (by fun_prop))]; ring
  have hexp : ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, Real.exp (-a * (y + z)) =
      ((1 - Real.exp (-a)) / a) ^ 2 := by
    have hinner : ∀ y : ℝ, ∫ z in (0 : ℝ)..1, Real.exp (-a * (y + z)) =
        Real.exp (-a * y) * ((1 - Real.exp (-a)) / a) := fun y ↦ by
      have hc : ∫ z in (0 : ℝ)..1, Real.exp (-a * (y + z)) =
          ∫ z in (0 : ℝ)..1, Real.exp (-a * y + -a * z) :=
        intervalIntegral.integral_congr fun z _ ↦ congrArg Real.exp (by ring)
      rw [hc, integral_exp_add_mul (neg_ne_zero.mpr ha), mul_zero, add_zero,
        Real.exp_add, mul_one]; ring
    simp_rw [hinner, intervalIntegral.integral_mul_const]
    rw [integral_exp_mul_sub (neg_ne_zero.mpr ha)]; simp; ring
  rw [hsplit, hexp, ouMeanKernel1_eq ha]; field_simp; ring

/-- Positivity `0 < ouMeanKernel2 a` of the zero-initialized OU kernel average for `a > 0`. -/
theorem ouMeanKernel2_pos {a : ℝ} (ha : 0 < a) : 0 < ouMeanKernel2 a := by
  rw [ouMeanKernel2_eq ha.ne']; refine div_pos ?_ (by positivity)
  let f : ℝ → ℝ := fun t ↦ 1 + 2 * t - (2 - Real.exp (-t)) ^ 2
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (2 * (1 - Real.exp (-t)) ^ 2) t := fun t ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 - Real.exp (-t)) (Real.exp (-t)) t := by
      simpa using (hasDerivAt_const_mul_exp (c := 1) (k := -1) t).const_sub 2
    exact ((((hasDerivAt_id t).const_mul (2 : ℝ)).const_add 1).fun_sub (h2.pow 2)).congr_deriv
      (by ring)
  have hf_mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [(hf_deriv t).deriv]
    have hne : 1 - Real.exp (-t) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
    positivity
  linarith [hf_mono (mem_Ici.mpr le_rfl) ha.le ha, show f 0 = 0 by norm_num [f]]

/-- Strict inequality `ouMeanKernel2 a < ouMeanKernel1 a` for `a > 0`. -/
theorem ouMeanKernel2_lt_ouMeanKernel1 {a : ℝ} (ha : 0 < a) :
    ouMeanKernel2 a < ouMeanKernel1 a := by
  rw [ouMeanKernel2_eq ha.ne', ouMeanKernel1_eq ha.ne', ← sub_pos]
  have hne : 1 - Real.exp (-a) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
  rw [show (a + Real.exp (-a) - 1) / a ^ 3 - (1 + 2 * a - (2 - Real.exp (-a)) ^ 2) / (2 * a ^ 3) =
      (1 - Real.exp (-a)) ^ 2 / (2 * a ^ 3) by field_simp; ring]
  positivity

end MeanKernels

section KacRoots

private lemma kac1_existsUnique {a : ℝ} (ha : 0 < a) :
    ∃! y ∈ Ioo 0 (Real.pi / a), y * Real.sin (a * y / 2) = Real.cos (a * y / 2) := by
  let g : ℝ → ℝ := fun y ↦ y * Real.sin (a * y / 2) - Real.cos (a * y / 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ y : ℝ, HasDerivAt g
      ((1 + a / 2) * Real.sin (a * y / 2) + (a / 2) * y * Real.cos (a * y / 2)) y := fun y ↦
    let harg := ((hasDerivAt_id y).const_mul a).div_const 2
    (((hasDerivAt_id y).fun_mul harg.sin).fun_sub harg.cos).congr_deriv (by dsimp only [id]; ring)
  have hg_mono : StrictMonoOn g (Icc 0 (Real.pi / a)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / a)) hg_cont.continuousOn ?_
    intro y hy; rw [interior_Icc] at hy; rw [(hg_deriv y).deriv]
    have harg_lt : a * y / 2 < Real.pi / 2 := by
      have : a * y < Real.pi := (lt_div_iff₀' ha).mp hy.2; linarith
    have hs : 0 < Real.sin (a * y / 2) := Real.sin_pos_of_pos_of_lt_pi
      (by have : 0 < y := hy.1; positivity) (harg_lt.trans (by linarith [Real.pi_pos]))
    have hc : 0 < Real.cos (a * y / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos ha hy.1, Real.pi_pos], harg_lt⟩
    have hy0 : 0 < y := hy.1; positivity
  have hg0 : g 0 = -1 := by simp [g]
  have hgpi : g (Real.pi / a) = Real.pi / a := by
    simp only [g, show a * (Real.pi / a) / 2 = Real.pi / 2 by field_simp,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (div_pos Real.pi_pos ha).le
    hg_cont.continuousOn (⟨by linarith, by linarith [div_pos Real.pi_pos ha]⟩ :
      (0 : ℝ) ∈ Icc (g 0) (g (Real.pi / a)))
  have hy_ioo : y ∈ Ioo 0 (Real.pi / a) := ⟨lt_of_le_of_ne hy_mem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hy_mem.2 (by rintro rfl; linarith [div_pos Real.pi_pos ha])⟩
  refine ⟨y, ⟨hy_ioo, sub_eq_zero.mp hy_eq⟩, fun z ⟨hz_ioo, hz_eq⟩ ↦ hg_mono.injOn
    (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hy_ioo)
    (by dsimp only [g] at hy_eq ⊢; rw [hz_eq, sub_self, hy_eq])⟩

/-- Smallest positive root `y₀(a) ∈ (0, π / a)` of `y * tan (a * y / 2) = 1`. -/
def kacRoot1 (a : ℝ) : ℝ :=
  if ha : 0 < a then Classical.choose (kac1_existsUnique ha).exists else 0

/-- Specification of `kacRoot1 a`: `kacRoot1 a ∈ (0, π / a)` and
`kacRoot1 a * sin (a * kacRoot1 a / 2) = cos (a * kacRoot1 a / 2)` for `a > 0`. -/
theorem kacRoot1_spec {a : ℝ} (ha : 0 < a) : kacRoot1 a ∈ Ioo 0 (Real.pi / a) ∧
    kacRoot1 a * Real.sin (a * kacRoot1 a / 2) = Real.cos (a * kacRoot1 a / 2) := by
  simp only [kacRoot1, ha, ↓reduceDIte]; exact Classical.choose_spec (kac1_existsUnique ha).exists

/-- Tangent form `kacRoot1 a * tan (a * kacRoot1 a / 2) = 1` of the ground-state root equation
for `a > 0`. -/
theorem kacRoot1_tan_eq {a : ℝ} (ha : 0 < a) :
    kacRoot1 a * Real.tan (a * kacRoot1 a / 2) = 1 := by
  obtain ⟨hmem, heq⟩ := kacRoot1_spec ha
  have hcos : 0 < Real.cos (a * kacRoot1 a / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos ha hmem.1, Real.pi_pos],
     by have : a * kacRoot1 a < Real.pi := (lt_div_iff₀' ha).mp hmem.2; linarith⟩
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', heq, div_self hcos.ne']

/-- Uniqueness of `kacRoot1 a` as the sole root of `y * sin (a * y / 2) = cos (a * y / 2)`
in `(0, π / a)`. -/
theorem kacRoot1_unique {a y : ℝ} (ha : 0 < a) (hy : y ∈ Ioo 0 (Real.pi / a))
    (heq : y * Real.sin (a * y / 2) = Real.cos (a * y / 2)) : y = kacRoot1 a := by
  obtain ⟨_, _, huniq⟩ := kac1_existsUnique ha
  exact (huniq y ⟨hy, heq⟩).trans (huniq (kacRoot1 a) (kacRoot1_spec ha)).symm

/-- Minimality `kacRoot1 a ≤ y` among all positive solutions `y > 0` of either the even or the
odd Kac spectral branch for `ouKernel1 a`. -/
theorem kacRoot1_le_of_branch {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (h : y * Real.sin (a * y / 2) = Real.cos (a * y / 2) ∨
      Real.sin (a * y / 2) + y * Real.cos (a * y / 2) = 0) : kacRoot1 a ≤ y := by
  by_contra hlt; push Not at hlt
  have hmem : y ∈ Ioo 0 (Real.pi / a) := ⟨hy, hlt.trans (kacRoot1_spec ha).1.2⟩
  rcases h with heven | hodd
  · exact hlt.ne (kacRoot1_unique ha hmem heven)
  · have harg_lt : a * y / 2 < Real.pi / 2 := by
      have : a * y < Real.pi := (lt_div_iff₀' ha).mp hmem.2; linarith
    have hs : 0 < Real.sin (a * y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (harg_lt.trans (by linarith [Real.pi_pos]))
    have hc : 0 < Real.cos (a * y / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos ha hy, Real.pi_pos], harg_lt⟩
    linarith [mul_pos hy hc]

/-- Largest eigenvalue `λ₀(a) = 1 / (a ^ 2 * (1 + y₀(a) ^ 2))` of `ouKernel1 a`. -/
def kacEigenvalue1 (a : ℝ) : ℝ := 1 / (a ^ 2 * (1 + kacRoot1 a ^ 2))

theorem kacEigenvalue1_def (a : ℝ) :
    kacEigenvalue1 a = 1 / (a ^ 2 * (1 + kacRoot1 a ^ 2)) := by unfold kacEigenvalue1; rfl

/-- Positivity `0 < kacEigenvalue1 a` of the largest eigenvalue of `ouKernel1 a` for `a > 0`. -/
theorem kacEigenvalue1_pos {a : ℝ} (ha : 0 < a) : 0 < kacEigenvalue1 a := by
  rw [kacEigenvalue1_def]; positivity

private lemma kac2_existsUnique {a : ℝ} (ha : 0 < a) :
    ∃! y ∈ Ioo (Real.pi / (2 * a)) (Real.pi / a),
      Real.sin (a * y) + y * Real.cos (a * y) = 0 := by
  let g : ℝ → ℝ := fun y ↦ Real.sin (a * y) + y * Real.cos (a * y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g
      ((a + 1) * Real.cos (a * y) - a * y * Real.sin (a * y)) y := fun y ↦
    let harg := (hasDerivAt_id y).const_mul a
    (harg.sin.fun_add ((hasDerivAt_id y).fun_mul harg.cos)).congr_deriv (by dsimp only [id]; ring)
  have hg_anti : StrictAntiOn g (Icc (Real.pi / (2 * a)) (Real.pi / a)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop : Continuous g).continuousOn ?_
    intro y hy; rw [interior_Icc] at hy; rw [(hg_deriv y).deriv]
    have harg_gt : Real.pi / 2 < a * y := by
      have := (div_lt_iff₀' (by positivity : 0 < 2 * a)).mp hy.1; linarith
    have harg_lt : a * y < Real.pi := (lt_div_iff₀' ha).mp hy.2
    have hs : 0 < Real.sin (a * y) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) harg_lt
    have hc : Real.cos (a * y) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt harg_gt (harg_lt.trans (by linarith [Real.pi_pos]))
    have hy_pos : 0 < y := lt_trans (by positivity) hy.1; nlinarith
  have hgl : g (Real.pi / (2 * a)) = 1 := by
    simp only [g, show a * (Real.pi / (2 * a)) = Real.pi / 2 by field_simp,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hgr : g (Real.pi / a) = -(Real.pi / a) := by
    simp only [g, show a * (Real.pi / a) = Real.pi by field_simp, Real.sin_pi, Real.cos_pi]; ring
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc'
    (div_le_div_of_nonneg_left Real.pi_pos.le ha (by linarith))
    (by fun_prop : Continuous g).continuousOn
    (⟨by linarith [div_pos Real.pi_pos ha], by linarith⟩ :
      (0 : ℝ) ∈ Icc (g (Real.pi / a)) (g (Real.pi / (2 * a))))
  have hy_ioo : y ∈ Ioo (Real.pi / (2 * a)) (Real.pi / a) :=
    ⟨lt_of_le_of_ne hy_mem.1 (by rintro rfl; linarith),
     lt_of_le_of_ne hy_mem.2 (by rintro rfl; linarith [div_pos Real.pi_pos ha])⟩
  refine ⟨y, ⟨hy_ioo, hy_eq⟩, fun z ⟨hz_ioo, hz_eq⟩ ↦ hg_anti.injOn
    (Ioo_subset_Icc_self hz_ioo) (Ioo_subset_Icc_self hy_ioo)
    (by dsimp only [g] at hy_eq ⊢; rw [hz_eq, hy_eq])⟩

/-- Smallest positive root `y₀⁽²⁾(a) ∈ (π / (2a), π / a)` of `tan (a * y) + y = 0`. -/
def kacRoot2 (a : ℝ) : ℝ :=
  if ha : 0 < a then Classical.choose (kac2_existsUnique ha).exists else 0

/-- Specification of `kacRoot2 a`: `kacRoot2 a ∈ (π / (2 * a), π / a)` and
`sin (a * kacRoot2 a) + kacRoot2 a * cos (a * kacRoot2 a) = 0` for `a > 0`. -/
theorem kacRoot2_spec {a : ℝ} (ha : 0 < a) :
    kacRoot2 a ∈ Ioo (Real.pi / (2 * a)) (Real.pi / a) ∧
      Real.sin (a * kacRoot2 a) + kacRoot2 a * Real.cos (a * kacRoot2 a) = 0 := by
  simp only [kacRoot2, ha, ↓reduceDIte]; exact Classical.choose_spec (kac2_existsUnique ha).exists

/-- Tangent form `tan (a * kacRoot2 a) + kacRoot2 a = 0` of the ground-state root equation
for `ouKernel2 a` when `a > 0`. -/
theorem kacRoot2_tan_eq {a : ℝ} (ha : 0 < a) : Real.tan (a * kacRoot2 a) + kacRoot2 a = 0 := by
  obtain ⟨hmem, heq⟩ := kacRoot2_spec ha
  have hcos : Real.cos (a * kacRoot2 a) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by have := (div_lt_iff₀' (by positivity : 0 < 2 * a)).mp hmem.1; linarith)
    (((lt_div_iff₀' ha).mp hmem.2).trans (by linarith [Real.pi_pos]))
  rw [Real.tan_eq_sin_div_cos]
  simpa [add_div, mul_div_cancel_right₀ _ hcos.ne] using
    congrArg (· / Real.cos (a * kacRoot2 a)) heq

/-- Uniqueness of `kacRoot2 a` as the sole root of `sin (a * y) + y * cos (a * y) = 0` in
`(π / (2 * a), π / a)`. -/
theorem kacRoot2_unique {a y : ℝ} (ha : 0 < a)
    (hy : y ∈ Ioo (Real.pi / (2 * a)) (Real.pi / a))
    (heq : Real.sin (a * y) + y * Real.cos (a * y) = 0) : y = kacRoot2 a := by
  obtain ⟨_, _, huniq⟩ := kac2_existsUnique ha
  exact (huniq y ⟨hy, heq⟩).trans (huniq (kacRoot2 a) (kacRoot2_spec ha)).symm

/-- Minimality `kacRoot2 a ≤ y` among all positive solutions `y > 0` of
`sin (a * y) + y * cos (a * y) = 0`. -/
theorem kacRoot2_le_of_root {a y : ℝ} (ha : 0 < a) (hy : 0 < y)
    (h : Real.sin (a * y) + y * Real.cos (a * y) = 0) : kacRoot2 a ≤ y := by
  by_contra hlt; push Not at hlt
  have hlt_pi : y < Real.pi / a := hlt.trans (kacRoot2_spec ha).1.2
  by_cases hle : y ≤ Real.pi / (2 * a)
  · have harg_le : a * y ≤ Real.pi / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * a)).mp hle; linarith
    have hs : 0 < Real.sin (a * y) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hy) (harg_le.trans_lt (by linarith [Real.pi_pos]))
    have hc : 0 ≤ Real.cos (a * y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_pos ha hy, Real.pi_pos], harg_le⟩
    linarith [mul_nonneg hy.le hc]
  · push Not at hle; exact hlt.ne (kacRoot2_unique ha ⟨hle, hlt_pi⟩ h)

/-- Largest eigenvalue `λ₀⁽²⁾(a) = 1 / (a ^ 2 * (1 + y₀⁽²⁾(a) ^ 2))` of `ouKernel2 a`. -/
def kacEigenvalue2 (a : ℝ) : ℝ := 1 / (a ^ 2 * (1 + kacRoot2 a ^ 2))

theorem kacEigenvalue2_def (a : ℝ) :
    kacEigenvalue2 a = 1 / (a ^ 2 * (1 + kacRoot2 a ^ 2)) := by unfold kacEigenvalue2; rfl

/-- Positivity `0 < kacEigenvalue2 a` of the largest eigenvalue of `ouKernel2 a` for `a > 0`. -/
theorem kacEigenvalue2_pos {a : ℝ} (ha : 0 < a) : 0 < kacEigenvalue2 a := by
  rw [kacEigenvalue2_def]; positivity

end KacRoots

section Eigenpairs

/-- A continuous nonzero function `f` on `[0, 1]` satisfying `∫_0^1 K(y, x) f(y) dy = η f(x)`
for all `x ∈ [0, 1]`. -/
def IsKernelEigenpair (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ (∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, K y x * f y) = η * f x

theorem isKernelEigenpair_def (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) :
    IsKernelEigenpair K f η = (ContinuousOn f (Icc 0 1) ∧ (∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, K y x * f y) = η * f x) := by
  unfold IsKernelEigenpair; rfl

theorem isKernelEigenpair_iff (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) :
    IsKernelEigenpair K f η ↔ ContinuousOn f (Icc 0 1) ∧ (∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, K y x * f y) = η * f x := by
  rw [isKernelEigenpair_def]

private lemma isKernelEigenpair_const_mul {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {c η : ℝ} (hc : c ≠ 0) :
    IsKernelEigenpair (fun y x ↦ c * K y x) f (c * η) ↔ IsKernelEigenpair K f η := by
  simp only [isKernelEigenpair_iff]
  refine ⟨fun ⟨hcont, hne, heq⟩ ↦ ⟨hcont, hne, fun x hx ↦ ?_⟩,
      fun ⟨hcont, hne, heq⟩ ↦ ⟨hcont, hne, fun x hx ↦ ?_⟩⟩
  · have hmul := heq x hx; simp_rw [mul_assoc, intervalIntegral.integral_const_mul] at hmul
    exact mul_left_cancel₀ hc (by simpa [mul_assoc] using hmul)
  · simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; rw [heq x hx]

private def clamp01 (y : ℝ) : ℝ := max 0 (min y 1)
private lemma clamp01_mem_Icc (y : ℝ) : clamp01 y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
private lemma clamp01_eq_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : clamp01 y = y := by
  simp [clamp01, min_eq_left hy.2, max_eq_right hy.1]

private lemma continuous_clamp01 : Continuous clamp01 := by unfold clamp01; fun_prop

private lemma intervalIntegral_eq_zero_of_continuousOn_nonneg {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x)
    (hint0 : ∫ x in (0 : ℝ)..1, g x = 0) : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hint0
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), 0 ≤ g x :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun x hx ↦
      hg_nonneg x (Ioc_subset_Icc_self hx)
  have hzero_ae : g =ᵐ[volume.restrict (Ioc 0 1)] 0 := (integral_eq_zero_iff_of_nonneg_ae hae
    (hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint0
  have hzero_ioo : ∀ x ∈ Ioo (0 : ℝ) 1, g x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hg_nonneg x (Ioo_subset_Icc_self hx)) (Ne.symm hne)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := eventually_nhds_iff.mp
      ((((hg_cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually
        (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hx.1 hx.2))
    have hle_null : volume U ≤ (volume.restrict (Ioc 0 1)) {y | g y ≠ 0} := by
      rw [show volume U = (volume.restrict (Ioc 0 1)) U from by rw [Measure.restrict_apply
        hU_open.measurableSet, inter_eq_self_of_subset_left
        fun y hy ↦ Ioo_subset_Ioc_self (hU_sub y hy).2]]
      exact measure_mono fun y hy ↦ (hU_sub y hy).1.ne'
    exact (hU_open.measure_pos volume ⟨x, hxU⟩).ne'
      (le_antisymm (hle_null.trans_eq (ae_iff.mp hzero_ae)) bot_le)
  intro x hx
  have hnebot : (𝓝[Ioo (0 : ℝ) 1] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
  exact tendsto_nhds_unique ((hg_cont x hx).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hzero_ioo y hy).symm))

private lemma ode_energy_identity {u v : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (κ * u x) x) :
    ∫ x in (0 : ℝ)..1, (v x ^ 2 + κ * u x ^ 2) = u 1 * v 1 - u 0 * v 0 := by
  have huc : ContinuousOn u (Icc 0 1) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc 0 1) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun x ↦ v x ^ 2 + κ * u x ^ 2) volume 0 1 := by
    change IntervalIntegrable (v ^ 2 + (fun _ ↦ κ) * u ^ 2) volume 0 1
    exact ((hvc.pow 2).add (continuousOn_const.mul (huc.pow 2))).intervalIntegrable_of_Icc
      zero_le_one
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx; exact ((hu x hx).fun_mul (hv x hx)).congr_deriv (by ring))
    hint

private lemma ode_bvp_zero {u v : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hpos : 0 < κ ∨ u 0 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (κ * u x) x)
    (hbc0 : 0 ≤ u 0 * v 0) (hbc1 : u 1 * v 1 ≤ 0) : ∀ x ∈ Icc (0 : ℝ) 1, u x = 0 := by
  have henergy := ode_energy_identity hu hv
  have huc : ContinuousOn u (Icc 0 1) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc 0 1) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hg_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ v x ^ 2 + κ * u x ^ 2 := fun x _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hκ (sq_nonneg _))
  have hpt := intervalIntegral_eq_zero_of_continuousOn_nonneg (by
    change ContinuousOn (v ^ 2 + (fun _ ↦ κ) * u ^ 2) (Icc 0 1)
    exact (hvc.pow 2).add (continuousOn_const.mul (huc.pow 2))) hg_nn
    (le_antisymm (by linarith) (intervalIntegral.integral_nonneg zero_le_one hg_nn))
  rcases hpos with hκp | hu0
  · exact fun x hx ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      have := hpt x hx; nlinarith [sq_nonneg (v x),
        mul_nonneg hκp.le (sq_nonneg (u x))])).resolve_left hκp.ne')
  · intro x hx
    have hv0 : ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 := fun t ht ↦ sq_eq_zero_iff.mp
      (by have := hpt t ht; linarith [sq_nonneg (v t), mul_nonneg hκ (sq_nonneg (u t))])
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by rw [uIcc_of_le hx.1] at ht; exact hu t ⟨ht.1, ht.2.trans hx.2⟩)
      ((hvc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    have hz : ∫ t in (0 : ℝ)..x, v t = ∫ _ in (0 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.1] at ht; exact hv0 t ⟨ht.1, ht.2.trans hx.2⟩
    rw [intervalIntegral.integral_zero] at hz; linarith

private lemma hasDerivAt_cos_lin (A ω c t : ℝ) :
    HasDerivAt (fun s ↦ A * Real.cos (ω * (s - c))) (-ω * A * Real.sin (ω * (t - c))) t :=
  (((((hasDerivAt_id t).sub_const c).const_mul ω).cos).const_mul A).congr_deriv
    (by dsimp only [id]; ring)

private lemma hasDerivAt_sin_lin (A ω c t : ℝ) :
    HasDerivAt (fun s ↦ A * Real.sin (ω * (s - c))) (ω * A * Real.cos (ω * (t - c))) t :=
  (((((hasDerivAt_id t).sub_const c).const_mul ω).sin).const_mul A).congr_deriv
    (by dsimp only [id]; ring)

private lemma ode_trig_sol {u v : ℝ → ℝ} {ω c : ℝ} (hω : 0 < ω) (hc : c ∈ Icc (0 : ℝ) 1)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (-ω ^ 2 * u x) x) :
    let A := u c; let B := v c / ω
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = A * Real.cos (ω * (x - c)) + B * Real.sin (ω * (x - c)) ∧
      v x = -ω * A * Real.sin (ω * (x - c)) + ω * B * Real.cos (ω * (x - c)) := by
  intro A B x hx
  let e : ℝ → ℝ := fun t ↦ u t - (A * Real.cos (ω * (t - c)) + B * Real.sin (ω * (t - c)))
  let w : ℝ → ℝ := fun t ↦
    v t - (-ω * A * Real.sin (ω * (t - c)) + ω * B * Real.cos (ω * (t - c)))
  have he_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt e (w t) t := fun t ht ↦
    (hu t ht).fun_sub ((hasDerivAt_cos_lin A ω c t).fun_add (hasDerivAt_sin_lin B ω c t))
  have hw_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (-ω ^ 2 * e t) t := fun t ht ↦
    ((hv t ht).fun_sub ((hasDerivAt_sin_lin (-ω * A) ω c t).fun_add
      (hasDerivAt_cos_lin (ω * B) ω c t))).congr_deriv (by dsimp only [e]; ring)
  have hinv : ∀ t ∈ uIcc c x, HasDerivAt (fun s ↦ w s ^ 2 + ω ^ 2 * e s ^ 2) 0 t :=
    fun t ht ↦ have ht_icc : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hc hx ht
      (((hw_deriv t ht_icc).pow 2).fun_add
        (((he_deriv t ht_icc).pow 2).const_mul (ω ^ 2))).congr_deriv (by ring)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hinv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hsub
  have hc0 : w c ^ 2 + ω ^ 2 * e c ^ 2 = 0 := by simp [e, w, A, B, mul_div_cancel₀ _ hω.ne']
  have he0 : e x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm
    (by linarith [sq_nonneg (w x)]) (by positivity) : ω ^ 2 * e x ^ 2 = 0)).resolve_left
    (pow_ne_zero 2 hω.ne'))
  have hw0 : w x = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg (e x))]) (sq_nonneg _))
  exact ⟨sub_eq_zero.mp he0, sub_eq_zero.mp hw0⟩

private structure Kac1Transform (a : ℝ) (f : ℝ → ℝ) where
  H : ℝ → ℝ
  G : ℝ → ℝ
  C0 : ℝ

private def mkKac1Transform (a : ℝ) (f : ℝ → ℝ) : Kac1Transform a f :=
  let fc : ℝ → ℝ := fun y ↦ f (clamp01 y)
  let P : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Real.exp (a * y) * fc y
  let Q : ℝ → ℝ := fun x ↦ ∫ y in x..(1 : ℝ), Real.exp (-a * y) * fc y
  { H := fun x ↦ Real.exp (-a * x) * P x + Real.exp (a * x) * Q x
    G := fun x ↦ -a * Real.exp (-a * x) * P x + a * Real.exp (a * x) * Q x
    C0 := Q 0 }

private lemma mkKac1Transform_H_eq {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (mkKac1Transform a f).H x = ∫ y in (0 : ℝ)..1, Real.exp (-a * |y - x|) * f y := by
  have hint : IntervalIntegrable (fun y ↦ Real.exp (-a * |y - x|) * f y) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) hf).intervalIntegrable_of_Icc zero_le_one
  have hint0x : IntervalIntegrable _ volume 0 x := hint.mono_set
    (by rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have hintx1 : IntervalIntegrable _ volume x 1 := hint.mono_set
    (by rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)
  have hL : ∫ y in (0 : ℝ)..x, Real.exp (-a * |y - x|) * f y =
      Real.exp (-a * x) * ∫ y in (0 : ℝ)..x, Real.exp (a * y) * f (clamp01 y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.1] at hy; rw [clamp01_eq_of_mem ⟨hy.1, hy.2.trans hx.2⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hy.2), ← mul_assoc, ← Real.exp_add]; ring_nf
  have hR : ∫ y in x..(1 : ℝ), Real.exp (-a * |y - x|) * f y =
      Real.exp (a * x) * ∫ y in x..(1 : ℝ), Real.exp (-a * y) * f (clamp01 y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx.2] at hy; rw [clamp01_eq_of_mem ⟨hx.1.trans hy.1, hy.2⟩,
      abs_of_nonneg (sub_nonneg.mpr hy.1), ← mul_assoc, ← Real.exp_add]; ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0x hintx1, hL, hR]; rfl

private lemma mkKac1Transform_P_deriv {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, Real.exp (a * y) * f (clamp01 y))
      (Real.exp (a * x) * f (clamp01 x)) x := by
  have hg : Continuous (fun y ↦ Real.exp (a * y) * f (clamp01 y)) :=
    (by fun_prop : Continuous fun y ↦ Real.exp (a * y)).mul
      (hf.comp_continuous continuous_clamp01 clamp01_mem_Icc)
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private lemma mkKac1Transform_Q_deriv {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in t..(1 : ℝ), Real.exp (-a * y) * f (clamp01 y))
      (-(Real.exp (-a * x) * f (clamp01 x))) x := by
  have hg : Continuous (fun y ↦ Real.exp (-a * y) * f (clamp01 y)) :=
    (by fun_prop : Continuous fun y ↦ Real.exp (-a * y)).mul
      (hf.comp_continuous continuous_clamp01 clamp01_mem_Icc)
  have heq : (fun t ↦ ∫ y in t..(1 : ℝ), Real.exp (-a * y) * f (clamp01 y)) =
      (-fun u ↦ ∫ y in (1 : ℝ)..u, Real.exp (-a * y) * f (clamp01 y)) := by
    ext t; simp only [Pi.neg_apply]; exact intervalIntegral.integral_symm 1 t
  rw [heq]; exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 1 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).neg

private lemma mkKac1Transform_H_deriv {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (x : ℝ) :
    HasDerivAt (mkKac1Transform a f).H ((mkKac1Transform a f).G x) x := by
  have he1 : HasDerivAt (fun t ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
    simpa using hasDerivAt_const_mul_exp (c := 1) (k := -a) x
  have he2 : HasDerivAt (fun t ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
    simpa using hasDerivAt_const_mul_exp (c := 1) (k := a) x
  refine ((he1.fun_mul (mkKac1Transform_P_deriv hf x)).fun_add
    (he2.fun_mul (mkKac1Transform_Q_deriv hf x))).congr_deriv ?_
  simp only [mkKac1Transform]; ring

private lemma mkKac1Transform_G_deriv {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (mkKac1Transform a f).G (a ^ 2 * (mkKac1Transform a f).H x - 2 * a * f x) x := by
  have he1 := (hasDerivAt_const_mul_exp (c := -a) (k := -a) x).congr_deriv
    (by ring : -a * -a * Real.exp (-a * x) = a ^ 2 * Real.exp (-a * x))
  have he2 := (hasDerivAt_const_mul_exp (c := a) (k := a) x).congr_deriv
    (by ring : a * a * Real.exp (a * x) = a ^ 2 * Real.exp (a * x))
  refine ((he1.fun_mul (mkKac1Transform_P_deriv hf x)).fun_add
    (he2.fun_mul (mkKac1Transform_Q_deriv hf x))).congr_deriv ?_
  simp only [mkKac1Transform, clamp01_eq_of_mem hx]
  have h1 : Real.exp (-a * x) * Real.exp (a * x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination -2 * a * f x * h1

private lemma mkKac1Transform_bc0 {a : ℝ} {f : ℝ → ℝ} :
    (mkKac1Transform a f).G 0 = a * (mkKac1Transform a f).H 0 := by simp [mkKac1Transform]

private lemma mkKac1Transform_bc1 {a : ℝ} {f : ℝ → ℝ} :
    (mkKac1Transform a f).G 1 = -a * (mkKac1Transform a f).H 1 := by simp [mkKac1Transform]; ring

private lemma mkKac1Transform_H0_sub_C0 {a : ℝ} {f : ℝ → ℝ} :
    (mkKac1Transform a f).H 0 - (mkKac1Transform a f).C0 = 0 := by simp [mkKac1Transform]

private lemma mkKac2_H_eq {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (mkKac1Transform a f).H x - (mkKac1Transform a f).C0 * Real.exp (-a * x) =
      ∫ y in (0 : ℝ)..1, (Real.exp (-a * |y - x|) - Real.exp (-a * (y + x))) * f y := by
  have hC0 : (mkKac1Transform a f).C0 * Real.exp (-a * x) =
      ∫ y in (0 : ℝ)..1, Real.exp (-a * (y + x)) * f y := by
    change (∫ y in (0 : ℝ)..1, Real.exp (-a * y) * f (clamp01 y)) * Real.exp (-a * x) = _
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy; rw [clamp01_eq_of_mem hy,
      show Real.exp (-a * y) * f y * Real.exp (-a * x) =
        (Real.exp (-a * y) * Real.exp (-a * x)) * f y by ring, ← Real.exp_add]; ring_nf
  have hi1 : IntervalIntegrable (fun y ↦ Real.exp (-a * |y - x|) * f y) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) hf).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun y ↦ Real.exp (-a * (y + x)) * f y) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) hf).intervalIntegrable_of_Icc zero_le_one
  rw [mkKac1Transform_H_eq hf hx, hC0, ← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

private lemma mkKac2_H_deriv {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (x : ℝ) :
    HasDerivAt (fun t ↦ (mkKac1Transform a f).H t - (mkKac1Transform a f).C0 * Real.exp (-a * t))
      ((mkKac1Transform a f).G x + a * (mkKac1Transform a f).C0 * Real.exp (-a * x)) x :=
  ((mkKac1Transform_H_deriv hf x).fun_sub
    (hasDerivAt_const_mul_exp (c := (mkKac1Transform a f).C0) (k := -a) x)).congr_deriv (by ring)

private lemma mkKac2_G_deriv {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt
      (fun t ↦ (mkKac1Transform a f).G t + a * (mkKac1Transform a f).C0 * Real.exp (-a * t))
      (a ^ 2 * ((mkKac1Transform a f).H x - (mkKac1Transform a f).C0 * Real.exp (-a * x)) -
        2 * a * f x) x :=
  ((mkKac1Transform_G_deriv hf hx).fun_add
    (hasDerivAt_const_mul_exp (c := a * (mkKac1Transform a f).C0) (k := -a) x)).congr_deriv
      (by ring)

private lemma zero_of_H_zero_on_Icc {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {H G : ℝ → ℝ}
    (hH_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (G x) x)
    (hG_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G (a ^ 2 * H x - 2 * a * f x) x)
    (hH0 : ∀ x ∈ Icc (0 : ℝ) 1, H x = 0) : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  have hG0 : ∀ x ∈ Ioo (0 : ℝ) 1, G x = 0 := fun x hx ↦
    (hH_deriv x (Ioo_subset_Icc_self hx)).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hH0 y hy))
  have hf_ioo : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 0 := fun x hx ↦ by
    have heq := (hG_deriv x (Ioo_subset_Icc_self hx)).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hG0 y hy))
    rw [hH0 x (Ioo_subset_Icc_self hx)] at heq; nlinarith
  intro x hx
  have hnebot : (𝓝[Ioo (0 : ℝ) 1] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact hx)
  exact tendsto_nhds_unique ((hf x hx).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hf_ioo y hy).symm))

private lemma kac_bvp_solve {a : ℝ} (y : ℝ) (ha : 0 < a) {f f' H G : ℝ → ℝ}
    (hH_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (G t) t)
    (hG_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (a ^ 2 * H t - 2 * a * f t) t)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t : ℝ, HasDerivAt f' (-(a * y) ^ 2 * f t) t)
    (hbc0 : 0 ≤ (H 0 - (2 / (a * (1 + y ^ 2))) * f 0) *
      (G 0 - (2 / (a * (1 + y ^ 2))) * f' 0))
    (hbc1 : (H 1 - (2 / (a * (1 + y ^ 2))) * f 1) *
      (G 1 - (2 / (a * (1 + y ^ 2))) * f' 1) ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, H x = (2 / (a * (1 + y ^ 2))) * f x := by
  let η : ℝ := 2 / (a * (1 + y ^ 2)); let u : ℝ → ℝ := fun t ↦ H t - η * f t
  have hv_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ G s - η * f' s) (a ^ 2 * u t) t :=
    fun t ht ↦ by
      have hsub := (hG_deriv t ht).fun_sub ((hf'_deriv t).const_mul η)
      rwa [show a ^ 2 * H t - 2 * a * f t - η * (-(a * y) ^ 2 * f t) = a ^ 2 * u t by
        simp only [u, η]; field_simp; ring] at hsub
  exact fun x hx ↦ sub_eq_zero.mp (ode_bvp_zero (sq_nonneg a) (Or.inl (pow_pos ha 2))
    (fun t ht ↦ (hH_deriv t ht).fun_sub ((hf_deriv t).const_mul η)) hv_deriv hbc0 hbc1 x hx)

private lemma kac_ode_setup {a η : ℝ} (ha : 0 < a) {f H G : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) {x₀ : ℝ} (hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1)
    (hx₀_ne : f x₀ ≠ 0) (hH_eq : ∀ x ∈ Icc (0 : ℝ) 1, H x = η * f x)
    (hH_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (G x) x)
    (hG_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G (a ^ 2 * H x - 2 * a * f x) x)
    (hbc0 : a * H 0 ^ 2 ≤ H 0 * G 0 ∨ H 0 = 0) (hbc1 : H 1 * G 1 ≤ 0) :
    let y : ℝ := Real.sqrt (-(a ^ 2 - 2 * a / η)) / a
    0 < y ∧ η = 2 / (a * (1 + y ^ 2)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G (-(a * y) ^ 2 * H x) x := by
  have hη_ne : η ≠ 0 := fun h0 ↦ hx₀_ne (zero_of_H_zero_on_Icc ha hf_cont hH_deriv hG_deriv
    (fun x hx ↦ by simp [hH_eq x hx, h0]) x₀ hx₀_mem)
  let κ : ℝ := a ^ 2 - 2 * a / η
  have hG_ode : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G (κ * H x) x := fun x hx ↦ by
    have hfx : f x = H x / η := by rw [hH_eq x hx]; field_simp
    rw [show κ * H x = a ^ 2 * H x - 2 * a * f x by rw [hfx]; simp only [κ]; ring]
    exact hG_deriv x hx
  have hbc0_nn : 0 ≤ H 0 * G 0 :=
    hbc0.elim (fun h ↦ le_trans (by positivity) h) (fun hz ↦ by rw [hz, zero_mul])
  have hκ_neg : κ < 0 := by
    by_contra hκ_nonneg; push Not at hκ_nonneg
    have hpos : 0 < κ ∨ H 0 = 0 := by
      by_cases hκp : 0 < κ
      · exact Or.inl hκp
      · right; have he := ode_energy_identity hH_deriv hG_ode
        rw [le_antisymm (not_lt.mp hκp) hκ_nonneg] at he
        have hint0 : 0 ≤ ∫ x in (0 : ℝ)..1, (G x ^ 2 + 0 * H x ^ 2) :=
          intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by positivity
        exact hbc0.elim (fun hle ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm
          (by linarith) (by positivity) : a * H 0 ^ 2 = 0)).resolve_left ha.ne')) id
    have hH0 := ode_bvp_zero hκ_nonneg hpos hH_deriv hG_ode hbc0_nn hbc1 x₀ hx₀_mem
    have := hH_eq x₀ hx₀_mem; rw [hH0] at this
    exact hx₀_ne ((mul_eq_zero.mp this.symm).resolve_left hη_ne)
  dsimp only
  let y : ℝ := Real.sqrt (-κ) / a
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hκ_neg)) ha
  have h1 : a ^ 2 * y ^ 2 = -κ := by
    rw [← mul_pow, show a * y = Real.sqrt (-κ) by simp only [y]; field_simp,
      Real.sq_sqrt (neg_pos.mpr hκ_neg).le]
  have h2 : a ^ 2 * (1 + y ^ 2) = 2 * a / η := by simp only [κ] at h1; linarith
  have hη_val : η = 2 / (a * (1 + y ^ 2)) := by
    have hmul : η * (a ^ 2 * (1 + y ^ 2)) = 2 * a := by rw [h2]; field_simp
    exact (eq_div_iff (by positivity)).mpr (mul_left_cancel₀ ha.ne' (by linarith))
  refine ⟨hy_pos, hη_val, fun x hx ↦ ?_⟩
  rw [show -(a * y) ^ 2 = κ by linarith]; exact hG_ode x hx

private lemma kac1_eigenpair_of_ode {a y : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hne : ∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t : ℝ, HasDerivAt f' (-(a * y) ^ 2 * f t) t)
    (hf0 : f' 0 = a * f 0) (hf1 : f' 1 = -a * f 1) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|)) f (2 / (a * (1 + y ^ 2))) := by
  refine (isKernelEigenpair_iff _ _ _).mpr ⟨hf_cont, hne, fun x hx ↦ ?_⟩
  have hT := kac_bvp_solve (f := f) (f' := f') y ha
    (fun t _ ↦ mkKac1Transform_H_deriv hf_cont t) (fun t ht ↦ mkKac1Transform_G_deriv hf_cont ht)
    hf_deriv hf'_deriv
    (by rw [mkKac1Transform_bc0, hf0]
        linarith [sq_nonneg ((mkKac1Transform a f).H 0 - 2 / (a * (1 + y ^ 2)) * f 0)
          |> mul_nonneg ha.le])
    (by rw [mkKac1Transform_bc1, hf1]
        linarith [sq_nonneg ((mkKac1Transform a f).H 1 - 2 / (a * (1 + y ^ 2)) * f 1)
          |> mul_nonneg ha.le])
    x hx
  rw [← hT, mkKac1Transform_H_eq hf_cont hx]

private lemma kac1_even_eigenpair {a y : ℝ} (ha : 0 < a)
    (heven : y * Real.sin (a * y / 2) = Real.cos (a * y / 2)) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|))
      (fun x ↦ Real.cos (a * y * (x - 1 / 2))) (2 / (a * (1 + y ^ 2))) := by
  let f : ℝ → ℝ := fun x ↦ Real.cos (a * y * (x - 1 / 2))
  let f' : ℝ → ℝ := fun t ↦ -(a * y) * Real.sin (a * y * (t - 1 / 2))
  refine kac1_eigenpair_of_ode (f := f) (f' := f') ha (by fun_prop)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp only [f]; simp⟩
    (fun t ↦ by simpa only [one_mul, mul_one] using hasDerivAt_cos_lin 1 (a * y) (1 / 2) t)
    (fun t ↦ (hasDerivAt_sin_lin (-(a * y)) (a * y) (1 / 2) t).congr_deriv
      (by dsimp only [f]; ring))
    (by dsimp only [f, f']; rw [show a * y * ((0 : ℝ) - 1 / 2) = -(a * y / 2) by ring,
      Real.sin_neg, Real.cos_neg, ← heven]; ring)
    (by dsimp only [f, f']
        rw [show a * y * ((1 : ℝ) - 1 / 2) = a * y / 2 by ring, ← heven]; ring)

private lemma kac1_odd_eigenpair {a y : ℝ} (ha : 0 < a) (hy_pos : 0 < y)
    (hodd : Real.sin (a * y / 2) + y * Real.cos (a * y / 2) = 0) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|))
      (fun x ↦ Real.sin (a * y * (x - 1 / 2))) (2 / (a * (1 + y ^ 2))) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (a * y * (x - 1 / 2))
  let f' : ℝ → ℝ := fun t ↦ (a * y) * Real.cos (a * y * (t - 1 / 2))
  have hf1_ne : f 1 ≠ 0 := fun hsin0 ↦ by
    dsimp only [f] at hsin0; rw [show a * y * ((1 : ℝ) - 1 / 2) = a * y / 2 by ring] at hsin0
    have hcos0 : Real.cos (a * y / 2) = 0 :=
      (mul_eq_zero.mp (by linarith : y * Real.cos (a * y / 2) = 0)).resolve_left hy_pos.ne'
    have hid := Real.sin_sq_add_cos_sq (a * y / 2); rw [hsin0, hcos0] at hid; norm_num at hid
  have hcos : y * Real.cos (a * y / 2) = -Real.sin (a * y / 2) := by linarith
  refine kac1_eigenpair_of_ode (f := f) (f' := f') ha (by fun_prop)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hf1_ne⟩
    (fun t ↦ by simpa only [one_mul, mul_one] using hasDerivAt_sin_lin 1 (a * y) (1 / 2) t)
    (fun t ↦ (hasDerivAt_cos_lin (a * y) (a * y) (1 / 2) t).congr_deriv (by dsimp only [f]; ring))
    (by dsimp only [f, f']; rw [show a * y * ((0 : ℝ) - 1 / 2) = -(a * y / 2) by ring,
      Real.cos_neg, Real.sin_neg]; linear_combination a * hcos)
    (by dsimp only [f, f']; rw [show a * y * ((1 : ℝ) - 1 / 2) = a * y / 2 by ring]
        linear_combination a * hcos)

/-- Spectral characterization for `exp (-a * |y - x|)`: eigenpairs exist iff
`η = 2 / (a * (1 + y ^ 2))` for some `y > 0` satisfying either the even branch
`y * sin (a * y / 2) = cos (a * y / 2)` or the odd branch
`sin (a * y / 2) + y * cos (a * y / 2) = 0`. -/
theorem propKac1_eigenpair_iff {a η : ℝ} (ha : 0 < a) :
    (∃ f, IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|)) f η) ↔
      ∃ y > 0, η = 2 / (a * (1 + y ^ 2)) ∧
        (y * Real.sin (a * y / 2) = Real.cos (a * y / 2) ∨
          Real.sin (a * y / 2) + y * Real.cos (a * y / 2) = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hf_cont, ⟨x₀, hx₀_mem, hx₀_ne⟩, heig⟩ := (isKernelEigenpair_iff _ _ _).mp hf
    let T := mkKac1Transform a f
    have hH_eq : ∀ x ∈ Icc (0 : ℝ) 1, T.H x = η * f x := fun x hx ↦ by
      rw [mkKac1Transform_H_eq hf_cont hx, heig x hx]
    obtain ⟨hy_pos, hη_eq, hG_trig⟩ := kac_ode_setup ha hf_cont hx₀_mem hx₀_ne hH_eq
      (fun x _ ↦ mkKac1Transform_H_deriv hf_cont x)
      (fun x hx ↦ mkKac1Transform_G_deriv hf_cont hx)
      (Or.inl (by dsimp only [T]; rw [mkKac1Transform_bc0]; ring_nf; rfl))
      (by rw [mkKac1Transform_bc1]; nlinarith [sq_nonneg (T.H 1)])
    let y : ℝ := Real.sqrt (-(a ^ 2 - 2 * a / η)) / a
    have hsol := ode_trig_sol (u := T.H) (v := T.G) (mul_pos ha hy_pos)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      (fun x _ ↦ mkKac1Transform_H_deriv hf_cont x) hG_trig
    let A := T.H (1 / 2); let B := T.G (1 / 2) / (a * y)
    have h0 := hsol 0 ⟨by norm_num, by norm_num⟩
    have h1 := hsol 1 ⟨by norm_num, by norm_num⟩
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      by_contra hboth; push Not at hboth
      have hx0_sol := (hsol x₀ hx₀_mem).1; dsimp only [A, B, y] at hboth
      rw [hboth.1, hboth.2, zero_mul, zero_mul, add_zero] at hx0_sol
      have hη0 : η ≠ 0 := by rw [hη_eq]; positivity
      have := hH_eq x₀ hx₀_mem; rw [hx0_sol] at this
      exact hx₀_ne ((mul_eq_zero.mp this.symm).resolve_left hη0)
    rw [show a * y * ((0 : ℝ) - 1 / 2) = -(a * y / 2) by ring, Real.cos_neg, Real.sin_neg] at h0
    rw [show a * y * ((1 : ℝ) - 1 / 2) = a * y / 2 by ring] at h1
    have heq_bc0 : T.G 0 - a * T.H 0 = 0 := sub_eq_zero.mpr mkKac1Transform_bc0
    have heq_bc1 : T.G 1 + a * T.H 1 = 0 := by linarith [mkKac1Transform_bc1 (a := a) (f := f)]
    rw [h0.1, h0.2] at heq_bc0; rw [h1.1, h1.2] at heq_bc1
    have hF1 : A * (y * Real.sin (a * y / 2) - Real.cos (a * y / 2)) +
        B * (Real.sin (a * y / 2) + y * Real.cos (a * y / 2)) = 0 :=
      (mul_eq_zero.mp (by linarith : a * (A * (y * Real.sin (a * y / 2) - Real.cos (a * y / 2)) +
        B * (Real.sin (a * y / 2) + y * Real.cos (a * y / 2))) = 0)).resolve_left ha.ne'
    have hF2 : -A * (y * Real.sin (a * y / 2) - Real.cos (a * y / 2)) +
        B * (Real.sin (a * y / 2) + y * Real.cos (a * y / 2)) = 0 :=
      (mul_eq_zero.mp (by linarith : a * (-A * (y * Real.sin (a * y / 2) - Real.cos (a * y / 2)) +
        B * (Real.sin (a * y / 2) + y * Real.cos (a * y / 2))) = 0)).resolve_left ha.ne'
    refine ⟨y, hy_pos, hη_eq, hAB_ne.elim
      (fun hA ↦ Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hA)))
      (fun hB ↦ Or.inr ((mul_eq_zero.mp (by linarith)).resolve_left hB))⟩
  · rintro ⟨y, hy_pos, rfl, heven | hodd⟩
    exacts [⟨_, kac1_even_eigenpair ha heven⟩, ⟨_, kac1_odd_eigenpair ha hy_pos hodd⟩]

/-- Ground-state eigenpair `(cos (a * kacRoot1 a * (x - 1/2)), 2 * a * kacEigenvalue1 a)` of the
unnormalized stationary OU kernel `exp (-a * |y - x|)` for `a > 0`. -/
theorem propKac1_groundState_eigenpair {a : ℝ} (ha : 0 < a) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|))
      (fun x ↦ Real.cos (a * kacRoot1 a * (x - 1 / 2))) (2 * a * kacEigenvalue1 a) := by
  rw [show 2 * a * kacEigenvalue1 a = 2 / (a * (1 + kacRoot1 a ^ 2)) by
    rw [kacEigenvalue1_def]; field_simp]
  exact kac1_even_eigenpair ha (kacRoot1_spec ha).2

/-- Maximality `η ≤ 2 * a * kacEigenvalue1 a` of the ground-state eigenvalue among all
eigenpairs of `exp (-a * |y - x|)` for `a > 0`. -/
theorem propKac1_largest_eigenvalue {a : ℝ} {f : ℝ → ℝ} {η : ℝ} (ha : 0 < a)
    (hf : IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|)) f η) :
    η ≤ 2 * a * kacEigenvalue1 a := by
  obtain ⟨y, hy_pos, rfl, hbr⟩ := (propKac1_eigenpair_iff ha).mp ⟨f, hf⟩
  have hsq : kacRoot1 a ^ 2 ≤ y ^ 2 :=
    sq_le_sq' (by linarith [(kacRoot1_spec ha).1.1]) (kacRoot1_le_of_branch ha hy_pos hbr)
  rw [kacEigenvalue1_def, show 2 * a * (1 / (a ^ 2 * (1 + kacRoot1 a ^ 2))) =
    2 / (a * (1 + kacRoot1 a ^ 2)) by field_simp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- Positive ground-state eigenpair `(cos (a * kacRoot1 a * (x - 1/2)), kacEigenvalue1 a)` of the
normalized stationary OU kernel `ouKernel1 a` for `a > 0`. -/
theorem ouKernel1_groundState_eigenpair {a : ℝ} (ha : 0 < a) :
    IsKernelEigenpair (ouKernel1 a)
      (fun x ↦ Real.cos (a * kacRoot1 a * (x - 1 / 2))) (kacEigenvalue1 a) := by
  rw [show ouKernel1 a = fun y x ↦ (1 / (2 * a)) * Real.exp (-a * |y - x|) from
      funext fun y ↦ funext fun x ↦ ouKernel1_apply a y x,
    show kacEigenvalue1 a = (1 / (2 * a)) * (2 * a * kacEigenvalue1 a) by field_simp]
  exact (isKernelEigenpair_const_mul (by positivity)).mpr (propKac1_groundState_eigenpair ha)

/-- Maximality `lam ≤ kacEigenvalue1 a` of the ground-state eigenvalue among all eigenpairs of
`ouKernel1 a` for `a > 0`. -/
theorem ouKernel1_largest_eigenvalue {a : ℝ} {f : ℝ → ℝ} {lam : ℝ} (ha : 0 < a)
    (hf : IsKernelEigenpair (ouKernel1 a) f lam) : lam ≤ kacEigenvalue1 a := by
  rw [show ouKernel1 a = fun y x ↦ (1 / (2 * a)) * Real.exp (-a * |y - x|) from
      funext fun y ↦ funext fun x ↦ ouKernel1_apply a y x,
    show lam = (1 / (2 * a)) * (2 * a * lam) by field_simp] at hf
  have hle := propKac1_largest_eigenvalue ha ((isKernelEigenpair_const_mul (by positivity)).mp hf)
  nlinarith

private lemma kac2_eigenpair {a y : ℝ} (ha : 0 < a) (hy_pos : 0 < y)
    (hroot : Real.sin (a * y) + y * Real.cos (a * y) = 0) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|) - Real.exp (-a * (y + x)))
      (fun x ↦ Real.sin (a * y * x)) (2 / (a * (1 + y ^ 2))) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin (a * y * x)
  let f' : ℝ → ℝ := fun t ↦ (a * y) * Real.cos (a * y * t)
  have hf1_ne : f 1 ≠ 0 := fun hsin0 ↦ by
    dsimp only [f] at hsin0; rw [mul_one] at hsin0
    have hcos0 : Real.cos (a * y) = 0 :=
      (mul_eq_zero.mp (by linarith : y * Real.cos (a * y) = 0)).resolve_left hy_pos.ne'
    have hid := Real.sin_sq_add_cos_sq (a * y); rw [hsin0, hcos0] at hid; norm_num at hid
  refine (isKernelEigenpair_iff _ _ _).mpr ⟨by fun_prop, ⟨1, ⟨zero_le_one, le_rfl⟩, hf1_ne⟩,
    fun x hx ↦ ?_⟩
  let H₂ : ℝ → ℝ :=
    fun t ↦ (mkKac1Transform a f).H t - (mkKac1Transform a f).C0 * Real.exp (-a * t)
  let G₂ : ℝ → ℝ :=
    fun t ↦ (mkKac1Transform a f).G t + a * (mkKac1Transform a f).C0 * Real.exp (-a * t)
  have hT := kac_bvp_solve (f := f) (f' := f') y ha
    (fun t _ ↦ mkKac2_H_deriv (by fun_prop) t) (fun t ht ↦ mkKac2_G_deriv (by fun_prop) ht)
    (fun t ↦ (((hasDerivAt_id t).const_mul (a * y)).sin).congr_deriv
      (by dsimp only [f', id]; ring))
    (fun t ↦ ((((hasDerivAt_id t).const_mul (a * y)).cos).const_mul (a * y)).congr_deriv
      (by dsimp only [f, id]; ring))
    (by
      change 0 ≤ (H₂ 0 - 2 / (a * (1 + y ^ 2)) * f 0) * (G₂ 0 - 2 / (a * (1 + y ^ 2)) * f' 0)
      rw [show H₂ 0 = 0 by simpa [H₂] using mkKac1Transform_H0_sub_C0 (a := a) (f := f),
        show f 0 = 0 by simp [f]]; norm_num)
    (by
      have hG1 : G₂ 1 = -a * H₂ 1 := by simp only [G₂, H₂, mkKac1Transform_bc1]; ring
      have hf1 : f' 1 = -a * f 1 := by
        dsimp only [f, f']; rw [mul_one]; linear_combination a * hroot
      change (H₂ 1 - 2 / (a * (1 + y ^ 2)) * f 1) * (G₂ 1 - 2 / (a * (1 + y ^ 2)) * f' 1) ≤ 0
      rw [hG1, hf1]; linarith [mul_nonneg ha.le (sq_nonneg (H₂ 1 - 2 / (a * (1 + y ^ 2)) * f 1))])
    x hx
  rw [← hT, mkKac2_H_eq (by fun_prop) hx]

/-- Spectral characterization for `exp (-a * |y - x|) - exp (-a * (y + x))`: eigenpairs exist
iff `η = 2 / (a * (1 + y ^ 2))` for some `y > 0` satisfying
`sin (a * y) + y * cos (a * y) = 0`. -/
theorem propKac2_eigenpair_iff {a η : ℝ} (ha : 0 < a) :
    (∃ f, IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|) - Real.exp (-a * (y + x))) f η) ↔
      ∃ y > 0, η = 2 / (a * (1 + y ^ 2)) ∧ Real.sin (a * y) + y * Real.cos (a * y) = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hf_cont, ⟨x₀, hx₀_mem, hx₀_ne⟩, heig⟩ := (isKernelEigenpair_iff _ _ _).mp hf
    let H₂ : ℝ → ℝ :=
      fun x ↦ (mkKac1Transform a f).H x - (mkKac1Transform a f).C0 * Real.exp (-a * x)
    let G₂ : ℝ → ℝ :=
      fun x ↦ (mkKac1Transform a f).G x + a * (mkKac1Transform a f).C0 * Real.exp (-a * x)
    have hH2_eq : ∀ x ∈ Icc (0 : ℝ) 1, H₂ x = η * f x := fun x hx ↦ by
      simp only [H₂]; rw [mkKac2_H_eq hf_cont hx, heig x hx]
    have hbc0 : H₂ 0 = 0 := by simpa [H₂] using mkKac1Transform_H0_sub_C0 (a := a) (f := f)
    have hbc1 : G₂ 1 = -a * H₂ 1 := by simp only [G₂, H₂, mkKac1Transform_bc1]; ring
    obtain ⟨hy_pos, hη_eq, hG2_trig⟩ := kac_ode_setup (H := H₂) (G := G₂) ha hf_cont
      hx₀_mem hx₀_ne hH2_eq (fun x _ ↦ mkKac2_H_deriv hf_cont x)
      (fun x hx ↦ mkKac2_G_deriv hf_cont hx) (Or.inr hbc0)
      (by rw [hbc1]; nlinarith [sq_nonneg (H₂ 1)])
    let y : ℝ := Real.sqrt (-(a ^ 2 - 2 * a / η)) / a
    have hsol := ode_trig_sol (u := H₂) (v := G₂) (mul_pos ha hy_pos)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (fun x _ ↦ mkKac2_H_deriv hf_cont x) hG2_trig
    let B := G₂ 0 / (a * y)
    have hB_ne : B ≠ 0 := fun hB0 ↦ by
      have hx0_sol := (hsol x₀ hx₀_mem).1; dsimp only [B, y] at hB0
      rw [hbc0, hB0, zero_mul, zero_mul, add_zero] at hx0_sol
      have hη0 : η ≠ 0 := by rw [hη_eq]; positivity
      have := hH2_eq x₀ hx₀_mem; rw [hx0_sol] at this
      exact hx₀_ne ((mul_eq_zero.mp this.symm).resolve_left hη0)
    have h1 := hsol 1 ⟨zero_le_one, le_rfl⟩
    rw [hbc0, zero_mul, zero_add, sub_zero, mul_one] at h1
    have hmul : a * B * (Real.sin (a * y) + y * Real.cos (a * y)) = 0 := by
      dsimp only [B, y]; linear_combination hbc1 - h1.2 - a * h1.1
    exact ⟨y, hy_pos, hη_eq, (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha.ne' hB_ne)⟩
  · rintro ⟨y, hy_pos, rfl, hroot⟩; exact ⟨_, kac2_eigenpair ha hy_pos hroot⟩

/-- Ground-state eigenpair `(sin (a * kacRoot2 a * x), 2 * a * kacEigenvalue2 a)` of the
unnormalized zero-initialized OU kernel `exp (-a * |y - x|) - exp (-a * (y + x))` for
`a > 0`. -/
theorem propKac2_groundState_eigenpair {a : ℝ} (ha : 0 < a) :
    IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|) - Real.exp (-a * (y + x)))
      (fun x ↦ Real.sin (a * kacRoot2 a * x)) (2 * a * kacEigenvalue2 a) := by
  have hy_pos : 0 < kacRoot2 a := lt_trans (by positivity) (kacRoot2_spec ha).1.1
  rw [show 2 * a * kacEigenvalue2 a = 2 / (a * (1 + kacRoot2 a ^ 2)) by
    rw [kacEigenvalue2_def]; field_simp]
  exact kac2_eigenpair ha hy_pos (kacRoot2_spec ha).2

/-- Maximality `η ≤ 2 * a * kacEigenvalue2 a` of the ground-state eigenvalue among all
eigenpairs of `exp (-a * |y - x|) - exp (-a * (y + x))` for `a > 0`. -/
theorem propKac2_largest_eigenvalue {a : ℝ} {f : ℝ → ℝ} {η : ℝ} (ha : 0 < a)
    (hf : IsKernelEigenpair (fun y x ↦ Real.exp (-a * |y - x|) - Real.exp (-a * (y + x))) f η) :
    η ≤ 2 * a * kacEigenvalue2 a := by
  obtain ⟨y, hy_pos, rfl, hroot⟩ := (propKac2_eigenpair_iff ha).mp ⟨f, hf⟩
  have hsq : kacRoot2 a ^ 2 ≤ y ^ 2 :=
    sq_le_sq' (by linarith [lt_trans (by positivity) (kacRoot2_spec ha).1.1])
      (kacRoot2_le_of_root ha hy_pos hroot)
  rw [kacEigenvalue2_def, show 2 * a * (1 / (a ^ 2 * (1 + kacRoot2 a ^ 2))) =
    2 / (a * (1 + kacRoot2 a ^ 2)) by field_simp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- Positive ground-state eigenpair `(sin (a * kacRoot2 a * x), kacEigenvalue2 a)` of the
normalized zero-initialized OU kernel `ouKernel2 a` for `a > 0`. -/
theorem ouKernel2_groundState_eigenpair {a : ℝ} (ha : 0 < a) :
    IsKernelEigenpair (ouKernel2 a)
      (fun x ↦ Real.sin (a * kacRoot2 a * x)) (kacEigenvalue2 a) := by
  rw [show ouKernel2 a = fun y x ↦ (1 / (2 * a)) * (Real.exp (-a * |y - x|) -
      Real.exp (-a * (y + x))) from funext fun y ↦ funext fun x ↦ ouKernel2_apply a y x,
    show kacEigenvalue2 a = (1 / (2 * a)) * (2 * a * kacEigenvalue2 a) by field_simp]
  exact (isKernelEigenpair_const_mul (by positivity)).mpr (propKac2_groundState_eigenpair ha)

/-- Maximality `lam ≤ kacEigenvalue2 a` of the ground-state eigenvalue among all eigenpairs of
`ouKernel2 a` for `a > 0`. -/
theorem ouKernel2_largest_eigenvalue {a : ℝ} {f : ℝ → ℝ} {lam : ℝ} (ha : 0 < a)
    (hf : IsKernelEigenpair (ouKernel2 a) f lam) : lam ≤ kacEigenvalue2 a := by
  rw [show ouKernel2 a = fun y x ↦ (1 / (2 * a)) * (Real.exp (-a * |y - x|) -
      Real.exp (-a * (y + x))) from funext fun y ↦ funext fun x ↦ ouKernel2_apply a y x,
    show lam = (1 / (2 * a)) * (2 * a * lam) by field_simp] at hf
  have hle := propKac2_largest_eigenvalue ha ((isKernelEigenpair_const_mul (by positivity)).mp hf)
  nlinarith

end Eigenpairs

section SchurBounds

private lemma schur_kernel_quad_le {K : ℝ → ℝ → ℝ} {φ₀ : ℝ → ℝ} {lam0 C : ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_symm : ∀ y z, K y z = K z y)
    (hK_nonneg : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ K y z)
    (hφ₀_cont : ContinuousOn φ₀ (Icc 0 1)) (hφ₀_pos : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < φ₀ y)
    (hφ₀_eig : ∀ y ∈ Ioc (0 : ℝ) 1, (∫ z in (0 : ℝ)..1, K y z * φ₀ z) = lam0 * φ₀ y)
    (hC_nonneg : 0 ≤ C) (hK_ratio : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1, K y z / φ₀ y ≤ C)
    {φ : ℝ → ℝ} (hφ1 : IntegrableOn φ (Ioc 0 1) volume)
    (hφ2 : IntegrableOn (fun x ↦ φ x ^ 2) (Ioc 0 1) volume) :
    |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, φ y * φ z * K y z| ≤
      lam0 * ∫ y in (0 : ℝ)..1, φ y ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hφ2_fst : Integrable (fun p : ℝ × ℝ ↦ φ p.1 ^ 2) (μ.prod μ) := hφ2.comp_fst μ
  obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hK_cont.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₀_cont
  have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 :=
    have h1 := ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) 1)
    (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
  let F : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * φ p.2 * K p.1 p.2
  have hF_int : Integrable F (μ.prod μ) := by
    refine ⟨(hφ1.aestronglyMeasurable.comp_fst.mul hφ1.aestronglyMeasurable.comp_snd).mul
      hK_cont.aestronglyMeasurable,
      ((hφ2_fst.add (hφ2.comp_snd μ)).const_mul (max MK 0)).hasFiniteIntegral.mono' ?_⟩
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    have h2ab : |φ p.1 * φ p.2| ≤ φ p.1 ^ 2 + φ p.2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|φ p.1| - |φ p.2|), sq_abs (φ p.1), sq_abs (φ p.2),
        mul_nonneg (abs_nonneg (φ p.1)) (abs_nonneg (φ p.2))]
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max MK 0)]
    exact mul_le_mul h2ab ((hMK p ⟨Ioc_subset_Icc_self hp1, Ioc_subset_Icc_self hp2⟩).trans
      (le_max_left _ _)) (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ φ p.1 ^ 2 * ((K p.1 p.2 / φ₀ p.1) * φ₀ p.2)
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ G₁ p.swap
  have hker_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (K p.1 p.2 / φ₀ p.1) * φ₀ p.2)
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :=
    ((hK_cont.continuousOn.mono (subset_univ (Ioc 0 1 ×ˢ Ioc 0 1))).div
      (hφ₀_cont.comp continuous_fst.continuousOn fun _ hp ↦ Ioc_subset_Icc_self hp.1)
      fun p hp ↦ (hφ₀_pos p.1 hp.1).ne').mul
      (hφ₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ Ioc_subset_Icc_self hp.2)
  have hker_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (K p.1 p.2 / φ₀ p.1) * φ₀ p.2)
      (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact hker_cont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hG₁_int : Integrable G₁ (μ.prod μ) := by
    refine ⟨hφ2.aestronglyMeasurable.comp_fst.mul hker_meas,
      (hφ2_fst.const_mul (C * max M₀ 0)).hasFiniteIntegral.mono' ?_⟩
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    have hφ₀_2 : 0 ≤ φ₀ p.2 := (hφ₀_pos p.2 hp2).le
    have hφ₀_bd : φ₀ p.2 ≤ max M₀ 0 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hφ₀_2] using
        (hM₀ p.2 (Ioc_subset_Icc_self hp2)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg (div_nonneg (hK_nonneg p.1 hp1 p.2 hp2) (hφ₀_pos p.1 hp1).le) hφ₀_2)),
      mul_comm (C * max M₀ 0)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hK_ratio p.1 hp1 p.2 hp2) hφ₀_bd hφ₀_2 hC_nonneg) (sq_nonneg _)
  have hG₂_int : Integrable G₂ (μ.prod μ) := hG₁_int.swap
  have hF_le : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), |F p| ≤ (1 / 2 : ℝ) * (G₁ p + G₂ p) := by
    filter_upwards [hmem] with p ⟨hp1, hp2⟩
    have h1 := hφ₀_pos p.1 hp1; have h2 := hφ₀_pos p.2 hp2; have hK := hK_nonneg p.1 hp1 p.2 hp2
    have hdiv : |φ p.1 * φ p.2| ≤
        (1 / 2 : ℝ) * (φ p.1 ^ 2 * (φ₀ p.2 / φ₀ p.1) + φ p.2 ^ 2 * (φ₀ p.1 / φ₀ p.2)) := by
      have hschur : 2 * |φ p.1| * |φ p.2| * (φ₀ p.1 * φ₀ p.2) ≤
          φ p.1 ^ 2 * φ₀ p.2 ^ 2 + φ p.2 ^ 2 * φ₀ p.1 ^ 2 := by
        nlinarith [sq_nonneg (|φ p.1| * φ₀ p.2 - |φ p.2| * φ₀ p.1),
          sq_abs (φ p.1), sq_abs (φ p.2)]
      have h1' := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (φ₀ p.1 * φ₀ p.2))).mpr
        hschur
      rw [abs_mul]; convert h1' using 1 <;> field_simp
    rw [show F p = φ p.1 * φ p.2 * K p.1 p.2 from rfl, abs_mul, abs_of_nonneg hK,
      show G₂ p = φ p.2 ^ 2 * ((K p.1 p.2 / φ₀ p.2) * φ₀ p.1) by simp [G₂, G₁, hK_symm p.2 p.1]]
    exact (mul_le_mul_of_nonneg_right hdiv hK).trans_eq (by simp only [G₁]; ring)
  have hG₁_eval : ∫ p, G₁ p ∂(μ.prod μ) = lam0 * ∫ y in (0 : ℝ)..1, φ y ^ 2 := by
    rw [integral_prod G₁ hG₁_int, show (∫ y, (∫ z, G₁ (y, z) ∂μ) ∂μ) = ∫ y, lam0 * φ y ^ 2 ∂μ by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [show ∫ z, G₁ (y, z) ∂μ = (φ y ^ 2 / φ₀ y) * ∫ z, K y z * φ₀ z ∂μ by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [G₁]; ring),
          ← intervalIntegral.integral_of_le zero_le_one, hφ₀_eig y hy]
        have hne : φ₀ y ≠ 0 := (hφ₀_pos y hy).ne'; field_simp,
      integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  have hG2_eq : ∫ p, G₂ p ∂(μ.prod μ) = ∫ p, G₁ p ∂(μ.prod μ) := by
    rw [integral_prod G₂ hG₂_int]; exact (integral_prod_symm G₁ hG₁_int).symm
  rw [show (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, φ y * φ z * K y z) = ∫ p, F p ∂(μ.prod μ) by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact (integral_prod F hF_int).symm]
  exact ((by simpa [← Real.norm_eq_abs] using norm_integral_le_integral_norm F :
    |∫ p, F p ∂(μ.prod μ)| ≤ ∫ p, |F p| ∂(μ.prod μ)).trans
    (integral_mono_ae hF_int.abs ((hG₁_int.add hG₂_int).const_mul _) hF_le)).trans_eq (by
      rw [integral_const_mul]; change 1 / 2 * ∫ p, G₁ p + G₂ p ∂(μ.prod μ) = _
      rw [integral_add hG₁_int hG₂_int, hG2_eq, ← hG₁_eval]; ring)

/-- Schur quadratic-form bound for the stationary OU kernel `ouKernel1 a`. -/
theorem ouKernel1_quad_le {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ1 : IntegrableOn φ (Ioc 0 1) volume)
    (hφ2 : IntegrableOn (fun x ↦ φ x ^ 2) (Ioc 0 1) volume) :
    |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, φ y * φ z * ouKernel1 a y z| ≤
      kacEigenvalue1 a * ∫ y in (0 : ℝ)..1, φ y ^ 2 := by
  let φ₀ : ℝ → ℝ := fun x ↦ Real.cos (a * kacRoot1 a * (x - 1 / 2))
  have hlt_pi : a * kacRoot1 a < Real.pi := (lt_div_iff₀' ha).mp (kacRoot1_spec ha).1.2
  have hpos : 0 < a * kacRoot1 a := mul_pos ha (kacRoot1_spec ha).1.1
  have hφ₀_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < φ₀ x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have hcos_half : 0 < Real.cos (a * kacRoot1 a / 2) := by
    convert hφ₀_pos 1 ⟨zero_le_one, le_rfl⟩ using 2; ring
  have hC : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1,
      ouKernel1 a y z / φ₀ y ≤ (1 / (2 * a)) / Real.cos (a * kacRoot1 a / 2) := fun y hy z _ ↦ by
    have hK_le : ouKernel1 a y z ≤ 1 / (2 * a) := by
      rw [ouKernel1_apply]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
    have hφ₀_lb : Real.cos (a * kacRoot1 a / 2) ≤ φ₀ y := by
      have habs : |a * kacRoot1 a * (y - 1 / 2)| ≤ a * kacRoot1 a / 2 :=
        abs_le.mpr ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
      change Real.cos (a * kacRoot1 a / 2) ≤ Real.cos (a * kacRoot1 a * (y - 1 / 2))
      rw [← Real.cos_abs (a * kacRoot1 a * (y - 1 / 2))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith)⟩ ⟨by positivity, by linarith⟩ habs
    exact (div_le_div_of_nonneg_right hK_le (hφ₀_pos y (Ioc_subset_Icc_self hy)).le).trans
      (div_le_div_of_nonneg_left (by positivity) hcos_half hφ₀_lb)
  have heig := ((isKernelEigenpair_iff _ _ _).mp (ouKernel1_groundState_eigenpair ha)).2.2
  refine schur_kernel_quad_le (continuous_ouKernel1 a) (ouKernel1_symm a)
    (fun y _ z _ ↦ ouKernel1_nonneg ha y z) (by fun_prop)
    (fun y hy ↦ hφ₀_pos y (Ioc_subset_Icc_self hy)) (fun y hy ↦ by
      rw [← heig y (Ioc_subset_Icc_self hy)]
      exact intervalIntegral.integral_congr fun z _ ↦ by rw [ouKernel1_symm])
    (by positivity) hC hφ1 hφ2

/-- Schur quadratic-form bound for the zero-initialized OU kernel `ouKernel2 a`. -/
theorem ouKernel2_quad_le {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ}
    (hφ1 : IntegrableOn φ (Ioc 0 1) volume)
    (hφ2 : IntegrableOn (fun x ↦ φ x ^ 2) (Ioc 0 1) volume) :
    |∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, φ y * φ z * ouKernel2 a y z| ≤
      kacEigenvalue2 a * ∫ y in (0 : ℝ)..1, φ y ^ 2 := by
  let ω := a * kacRoot2 a
  let φ₀ : ℝ → ℝ := fun x ↦ Real.sin (ω * x)
  have hω_gt : Real.pi / 2 < ω := by
    have := (div_lt_iff₀' (by positivity : 0 < 2 * a)).mp (kacRoot2_spec ha).1.1
    simp only [ω]; linarith
  have hω_lt : ω < Real.pi := (lt_div_iff₀' ha).mp (kacRoot2_spec ha).1.2
  have hω_pos : 0 < ω := lt_trans (by positivity) hω_gt
  have hsin_ω : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω_pos hω_lt
  have hφ₀_pos : ∀ y ∈ Ioc (0 : ℝ) 1, 0 < φ₀ y := fun y hy ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos hy.1) (by nlinarith [hy.2])
  let C : ℝ := max (Real.pi / (2 * ω)) (1 / Real.sin ω)
  have hC : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1, ouKernel2 a y z / φ₀ y ≤ C :=
    fun y hy z hz ↦ by
      have hK_le_y : ouKernel2 a y z ≤ y := by
        rw [ouKernel2_apply]
        have hident : |y - z| + 2 * min y z = y + z := by
          rcases le_total y z with h | h <;>
            [rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h];
             rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]] <;> ring
        have hdiff_le : Real.exp (-a * |y - z|) - Real.exp (-a * (y + z)) ≤ 2 * a * y := by
          rw [show Real.exp (-a * |y - z|) - Real.exp (-a * (y + z)) =
              Real.exp (-a * |y - z|) * (1 - Real.exp (-2 * a * min y z)) by
            rw [mul_sub, mul_one, ← Real.exp_add, ← hident]; ring_nf]
          have hexp_le1 : Real.exp (-a * |y - z|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
          have h1e : 1 - Real.exp (-2 * a * min y z) ≤ 2 * a * min y z := by
            linarith [Real.add_one_le_exp (-2 * a * min y z)]
          exact (mul_le_mul hexp_le1 h1e (sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (by nlinarith [le_min hy.1.le hz.1.le]))) zero_le_one).trans
            (by nlinarith [min_le_left y z])
        exact (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq (by field_simp)
      have hy_div_le : y / φ₀ y ≤ C := by
        by_cases hle : ω * y ≤ Real.pi / 2
        · have hsin_lb := Real.mul_le_sin (mul_nonneg hω_pos.le hy.1.le) hle
          refine le_trans ?_ (le_max_left _ _)
          rw [div_le_div_iff₀ (hφ₀_pos y hy) (by positivity)]
          have : y * (2 * ω) = Real.pi * ((2 / Real.pi) * (ω * y)) := by field_simp
          linarith [mul_le_mul_of_nonneg_left hsin_lb Real.pi_pos.le]
        · push Not at hle
          have hsin_lb : Real.sin ω ≤ Real.sin (ω * y) := by
            rw [← Real.sin_pi_sub ω, ← Real.sin_pi_sub (ω * y)]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) (by linarith) (by nlinarith [hy.2])
          exact (div_le_div_of_nonneg_right hy.2 (hφ₀_pos y hy).le).trans
            ((div_le_div_of_nonneg_left zero_le_one hsin_ω hsin_lb).trans (le_max_right _ _))
      exact (div_le_div_of_nonneg_right hK_le_y (hφ₀_pos y hy).le).trans hy_div_le
  have heig := ((isKernelEigenpair_iff _ _ _).mp (ouKernel2_groundState_eigenpair ha)).2.2
  refine schur_kernel_quad_le (continuous_ouKernel2 a) (ouKernel2_symm a)
    (fun y hy z hz ↦ ouKernel2_nonneg ha hy.1.le hz.1.le) (by fun_prop) hφ₀_pos
    (fun y hy ↦ by
      rw [← heig y (Ioc_subset_Icc_self hy)]
      exact intervalIntegral.integral_congr fun z _ ↦ by rw [ouKernel2_symm])
    (le_max_of_le_right (by positivity)) hC hφ1 hφ2

/-- Kernel average inequality `ouMeanKernel1 a ≤ kacEigenvalue1 a` for `a > 0`. -/
theorem ouMeanKernel1_le_kacEigenvalue1 {a : ℝ} (ha : 0 < a) :
    ouMeanKernel1 a ≤ kacEigenvalue1 a := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hq := ouKernel1_quad_le ha h1 (by simp)
  simpa only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, ← ouMeanKernel1_def, abs_of_pos (ouMeanKernel1_pos ha)] using hq

/-- Kernel average inequality `ouMeanKernel2 a ≤ kacEigenvalue2 a` for `a > 0`. -/
theorem ouMeanKernel2_le_kacEigenvalue2 {a : ℝ} (ha : 0 < a) :
    ouMeanKernel2 a ≤ kacEigenvalue2 a := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioc])
  have hq := ouKernel2_quad_le ha h1 (by simp)
  simpa only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, ← ouMeanKernel2_def, abs_of_pos (ouMeanKernel2_pos ha)] using hq

end SchurBounds

end Papers.arxiv_2106_11874
