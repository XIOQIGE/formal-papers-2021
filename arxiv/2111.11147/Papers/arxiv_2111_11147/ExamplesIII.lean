module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "Loxodromes on
   Twisted Surfaces in Lorentz-Minkowski 3-Space", arXiv:2111.11147,
   https://arxiv.org/abs/2111.11147. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11147.TypeThree
public import PaperLib.Analysis.SpecialFunctions.Arcosh

import Papers.arxiv_2111_11147.ExamplesII
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Visualizations and Examples for Type-III Twisted Surfaces (`arXiv:2111.11147`, §4, Examples 6–7)

Formalizes Section 4, Examples 6–7 (`(39)`–`(40)`) of Kazan–Altın on explicit loxodromes on
Type-III twisted surfaces in Lorentz-Minkowski 3-space $E_1^3$, verifying their parametrizations,
causal characters, `IsLoxodromeAt` differential equations, exact parameter ranges with numerical
bounds, and exact arc lengths with numerical approximations.

## Main declarations

- **Example 6 (`(39)`):** `ex6Surface`, `ex6Surface_eq`, `ex6_causal`, `ex6Y`, `ex6Loxodrome`,
  `ex6_isLoxodrome`, `ex6_range`, `ex6_range_approx`, `ex6_arcLength`, `ex6_arcLength_approx`.
- **Example 7 (`(40)`):** `ex7Surface`, `ex7Surface_eq`, `ex7_causal`, `ex7Y`, `ex7Loxodrome`,
  `ex7_isLoxodrome`, `ex7_range`, `ex7_range_approx`, `ex7_arcLength`, `ex7_arcLength_approx`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Section 4, Example 6 / eq. `(39)` (lines 894–906) and Example 7 / eq. `(40)` (lines 908–920).

## Formalization Notes

None in Examples 6–7.
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

private lemma lt_exp_of_approx8 {x a : ℝ} (hx : |x| ≤ 1)
    (ha : a < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
      x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 - |x| ^ 8 / 35840) :
    a < Real.exp x := by
  linarith [(abs_sub_le_iff.mp (exp_approx8 hx)).2]

private lemma exp_lt_of_approx8 {x b : ℝ} (hx : |x| ≤ 1)
    (hb : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
      x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 + |x| ^ 8 / 35840 < b) :
    Real.exp x < b := by
  linarith [(abs_sub_le_iff.mp (exp_approx8 hx)).1]

/-! ### 1. Example 6: Spacelike Type-III Twisted Surface with `a = 0, b = 1` -/

section Example6

/-- Type-III twisted surface parametrization with profile `(0, y, 0)` and parameters
`a = 0`, `b = 1`. -/
def ex6Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeIIISurface (fun _ ↦ 0) id 0 1 p

/-- Definitional equality for `ex6Surface`. -/
lemma ex6Surface_def : ex6Surface = typeIIISurface (fun _ ↦ 0) id 0 1 := by
  funext p; rw [ex6Surface]

/-- Pointwise evaluation of `ex6Surface`. -/
@[simp]
lemma ex6Surface_apply (p : Fin 2 → ℝ) :
    ex6Surface p = typeIIISurface (fun _ ↦ 0) id 0 1 p := by
  rw [ex6Surface]

/-- Explicit coordinate formula for `ex6Surface`. -/
theorem ex6Surface_eq (x y : ℝ) :
    ex6Surface ![x, y] =
      ![-y * Real.cosh x * Real.sin x, y * Real.cos x, -y * Real.sin x * Real.sinh x] := by
  simp only [ex6Surface_apply, typeIIISurface_apply, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, zero_mul, one_mul, zero_sub]
  ext i
  fin_cases i
  · simp; ring
  · simp
  · simp

private lemma ex6_g11 (x y : ℝ) : g11 ex6Surface x y = y ^ 2 * Real.cos x ^ 2 := by
  rw [ex6Surface_def, typeIII_g11, typeIIIS_apply]
  have hcos2 : Real.cos (2 * 1 * x) = 2 * Real.cos x ^ 2 - 1 := by
    rw [show 2 * 1 * x = 2 * x by ring, Real.cos_two_mul]
  rw [hcos2]
  simp only [id_eq, mul_zero, zero_mul, add_zero, sub_zero, zero_pow two_ne_zero]
  ring

private lemma ex6_g12 (x y : ℝ) : g12 ex6Surface x y = 0 := by
  rw [ex6Surface_def, typeIII_g12 (a := 0) (b := 1) (x := x)
    (hasDerivAt_const y 0) (hasDerivAt_id y)]
  ring

private lemma ex6_g22 (x y : ℝ) : g22 ex6Surface x y = 1 := by
  rw [ex6Surface_def, typeIII_g22 (a := 0) (b := 1) (x := x)
    (hasDerivAt_const y 0) (hasDerivAt_id y)]
  norm_num

private lemma cos_pos_of_mem_Icc_pi_div_three {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi / 3) (Real.pi / 3)) : 0 < Real.cos x := by
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith [hx.1, hx.2]

/-- For `x ∈ (-π/3, π/3)` and `y ≠ 0`, `ex6Surface` is spacelike and its meridian is
spacelike. -/
theorem ex6_causal {x y : ℝ} (hx : x ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) (hy : y ≠ 0) :
    IsSpacelikeSurfaceAt ex6Surface x y ∧ IsSpacelikeMeridianAt ex6Surface x y := by
  have hcos : 0 < Real.cos x := cos_pos_of_mem_Icc_pi_div_three (Set.Ioo_subset_Icc_self hx)
  have hg11_pos : 0 < g11 ex6Surface x y := by
    rw [ex6_g11]; exact mul_pos (sq_pos_of_ne_zero hy) (sq_pos_of_pos hcos)
  have hdet_pos : 0 < surfaceDet ex6Surface x y := by
    rw [surfaceDet_def, ex6_g12, ex6_g22]; linarith
  exact ⟨(isSpacelikeSurfaceAt_iff _ _ _).mpr ⟨hg11_pos, hdet_pos⟩,
    (isSpacelikeMeridianAt_iff _ _ _).mpr hg11_pos⟩

/-- Loxodrome parameter curve `y(x) = exp (sin x)` on `ex6Surface`. -/
def ex6Y (x : ℝ) : ℝ :=
  Real.exp (Real.sin x)

/-- Definitional equality for `ex6Y`. -/
lemma ex6Y_def : ex6Y = fun x ↦ Real.exp (Real.sin x) := by
  funext x; rw [ex6Y]

/-- Pointwise evaluation of `ex6Y`. -/
@[simp]
lemma ex6Y_apply (x : ℝ) : ex6Y x = Real.exp (Real.sin x) := by
  rw [ex6Y]

/-- Loxodrome space curve `x ↦ ex6Surface ![x, ex6Y x]` in `E_1^3`. -/
def ex6Loxodrome (x : ℝ) : Fin 3 → ℝ :=
  ex6Surface ![x, ex6Y x]

/-- Definitional equality for `ex6Loxodrome`. -/
lemma ex6Loxodrome_def : ex6Loxodrome = fun x ↦ ex6Surface ![x, ex6Y x] := by
  funext x; rw [ex6Loxodrome]

/-- Pointwise evaluation of `ex6Loxodrome`. -/
@[simp]
lemma ex6Loxodrome_apply (x : ℝ) : ex6Loxodrome x = ex6Surface ![x, ex6Y x] := by
  rw [ex6Loxodrome]

private lemma ex6_hasDerivAt_y (x : ℝ) : HasDerivAt ex6Y (ex6Y x * Real.cos x) x := by
  simpa [ex6Y_def] using (Real.hasDerivAt_sin x).exp

/-- For `x ∈ (-π/3, π/3)`, `ex6Loxodrome` is a spacelike loxodrome with spacelike meridian on
the spacelike surface `ex6Surface` at Euclidean angle `π / 4`. -/
theorem ex6_isLoxodrome {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi / 3) (Real.pi / 3)) :
    IsLoxodromeAt ex6Surface ex6Y x 1 1 1 (Real.pi / 4) := by
  have hΩ : DifferentiableAt ℝ ex6Surface ![x, ex6Y x] := by
    rw [ex6Surface_def]
    exact typeIIISurface_differentiableAt (differentiableAt_const _) differentiableAt_id
  have hy := ex6_hasDerivAt_y x
  have hg12 : g12 ex6Surface x (ex6Y x) = 0 := ex6_g12 x (ex6Y x)
  have hcos_x : 0 < Real.cos x := cos_pos_of_mem_Icc_pi_div_three (Set.Ioo_subset_Icc_self hx)
  have hg11_pos : 0 < g11 ex6Surface x (ex6Y x) := by
    rw [ex6_g11]; exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (sq_pos_of_pos hcos_x)
  have hdet : 0 < (1 : ℝ) * surfaceDet ex6Surface x (ex6Y x) := by
    rw [surfaceDet_def, ex6_g12, ex6_g22]; linarith
  have hmer : 0 < (1 : ℝ) * g11 ex6Surface x (ex6Y x) := by linarith
  have hcos4 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin4_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA_den : (1 : ℝ) * 1 - 1 * loxodromeA 1 1 1 (Real.pi / 4) ^ 2 ≠ 0 := by
    rw [loxodromeA_one, hsin4_sq]; norm_num
  refine isLoxodromeAt_of_g12_zero (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy hg12 hdet hmer
    (fun _ ↦ ⟨rfl, rfl, hcos4⟩) (by norm_num) hA_den ?_
  rw [ex6_g11, ex6_g22, loxodromeA_one, hsin4_sq]
  ring

/-- Exact range of `ex6Y` on `Set.Ioo (-π / 3) (π / 3)`. -/
theorem ex6_range :
    ex6Y '' Set.Ioo (-Real.pi / 3) (Real.pi / 3) =
      Set.Ioo (Real.exp (-(Real.sqrt 3 / 2))) (Real.exp (Real.sqrt 3 / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : -Real.pi / 3 < Real.pi / 3 := by linarith
  have hsub : Set.Icc (-Real.pi / 3) (Real.pi / 3) ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht; constructor <;> linarith [ht.1, ht.2]
  have hcont : Continuous ex6Y := Real.continuous_exp.comp Real.continuous_sin
  have hmono : StrictMonoOn ex6Y (Set.Icc (-Real.pi / 3) (Real.pi / 3)) := fun a ha b hb hlt ↦
    Real.exp_strictMono (Real.strictMonoOn_sin (hsub ha) (hsub hb) hlt)
  have himg := image_Ioo_of_continuousOn_strictMonoOn hab hcont.continuousOn hmono
  have hleft : ex6Y (-Real.pi / 3) = Real.exp (-(Real.sqrt 3 / 2)) := by
    rw [ex6Y_apply, show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
  have hright : ex6Y (Real.pi / 3) = Real.exp (Real.sqrt 3 / 2) := by
    rw [ex6Y_apply, Real.sin_pi_div_three]
  rwa [hleft, hright] at himg

private lemma ex6_exp_sqrt3_div_2_bounds :
    Real.exp (Real.sqrt 3 / 2) ∈ Set.Ioo (2.3774 : ℝ) 2.3775 := by
  have hsq3_lo : 1.7320508 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq3_hi : Real.sqrt 3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlo : 2.3774 < Real.exp 0.8660254 := lt_exp_of_approx8 (by norm_num) (by norm_num)
  have hhi : Real.exp 0.86602545 < 2.3775 := exp_lt_of_approx8 (by norm_num) (by norm_num)
  exact ⟨lt_trans hlo (Real.exp_strictMono (by linarith)),
    lt_trans (Real.exp_strictMono (by linarith)) hhi⟩

/-- Numerical bounds on the endpoints of the range of `ex6Y` on `(-π / 3, π / 3)`. -/
theorem ex6_range_approx :
    Real.exp (-(Real.sqrt 3 / 2)) ∈ Set.Ioo (0.420 : ℝ) 0.421 ∧
      Real.exp (Real.sqrt 3 / 2) ∈ Set.Ioo (2.377 : ℝ) 2.378 := by
  obtain ⟨hlo, hhi⟩ := ex6_exp_sqrt3_div_2_bounds
  rw [Real.exp_neg]
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  · rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith

/-- Exact arc length of `ex6Loxodrome` on `[-π / 3, π / 3]`. -/
theorem ex6_arcLength :
    arcLength ex6Loxodrome (-Real.pi / 3) (Real.pi / 3) =
      Real.sqrt 2 * (Real.exp (Real.sqrt 3 / 2) - Real.exp (-(Real.sqrt 3 / 2))) := by
  rw [arcLength_def]
  have hnorm : ∀ τ ∈ Set.uIcc (-Real.pi / 3) (Real.pi / 3),
      minkowski3Norm (deriv ex6Loxodrome τ) = Real.sqrt 2 * (ex6Y τ * Real.cos τ) := by
    intro τ hτ
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hfun : (fun t ↦ ex6Loxodrome t) =
        fun t ↦ typeIIISurface (fun _ ↦ 0) id 0 1 ![t, ex6Y t] := by
      ext t; simp [ex6Loxodrome_apply, ex6Surface_apply]
    have hΩ : DifferentiableAt ℝ (typeIIISurface (fun _ ↦ 0) id 0 1) ![τ, ex6Y τ] :=
      typeIIISurface_differentiableAt (differentiableAt_const _) differentiableAt_id
    have hy := ex6_hasDerivAt_y τ
    rw [show deriv ex6Loxodrome τ =
        deriv (fun t ↦ typeIIISurface (fun _ ↦ 0) id 0 1 ![t, ex6Y t]) τ by congr 1]
    rw [minkowski3Norm_deriv_surface_curve hΩ hy, ← ex6Surface_def, ex6_g11, ex6_g12, ex6_g22]
    have hid : ex6Y τ ^ 2 * Real.cos τ ^ 2 + 2 * 0 * (ex6Y τ * Real.cos τ) +
        1 * (ex6Y τ * Real.cos τ) ^ 2 = 2 * (ex6Y τ * Real.cos τ) ^ 2 := by ring
    have hcos_pos : 0 < Real.cos τ := cos_pos_of_mem_Icc_pi_div_three hτ
    have hprod_nn : 0 ≤ ex6Y τ * Real.cos τ := mul_nonneg (Real.exp_pos _).le hcos_pos.le
    rw [hid, abs_of_nonneg (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hprod_nn]
  rw [intervalIntegral.integral_congr hnorm]
  have hF : ∀ τ ∈ Set.uIcc (-Real.pi / 3) (Real.pi / 3),
      HasDerivAt (fun t ↦ Real.sqrt 2 * ex6Y t) (Real.sqrt 2 * (ex6Y τ * Real.cos τ)) τ :=
    fun τ _ ↦ (ex6_hasDerivAt_y τ).const_mul (Real.sqrt 2)
  have hint : IntervalIntegrable (fun τ ↦ Real.sqrt 2 * (ex6Y τ * Real.cos τ))
      MeasureTheory.volume (-Real.pi / 3) (Real.pi / 3) :=
    (continuous_const.mul
      ((Real.continuous_exp.comp Real.continuous_sin).mul Real.continuous_cos)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  rw [ex6Y_apply, ex6Y_apply, show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg,
    Real.sin_pi_div_three]
  ring

/-- Numerical approximation for the arc length of `ex6Loxodrome` on `[-π / 3, π / 3]`. -/
theorem ex6_arcLength_approx :
    arcLength ex6Loxodrome (-Real.pi / 3) (Real.pi / 3) ∈ Set.Ioo (2.766 : ℝ) 2.769 := by
  rw [ex6_arcLength]
  obtain ⟨hlo, hhi⟩ := ex6_exp_sqrt3_div_2_bounds
  have hsq2_lo : 1.4142 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq2_hi : Real.sqrt 2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hneg_lo : 0.42060 < Real.exp (-(Real.sqrt 3 / 2)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hneg_hi : Real.exp (-(Real.sqrt 3 / 2)) < 0.42064 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  rw [Set.mem_Ioo]
  constructor <;> nlinarith

end Example6

/-! ### 2. Example 7: Timelike Type-III Twisted Surface with `a = 1, b = 0` -/

section Example7

/-- Type-III twisted surface parametrization with profile `(cosh y, 1, 0)` and parameters
`a = 1`, `b = 0`. -/
def ex7Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeIIISurface Real.cosh (fun _ ↦ 1) 1 0 p

/-- Definitional equality for `ex7Surface`. -/
lemma ex7Surface_def : ex7Surface = typeIIISurface Real.cosh (fun _ ↦ 1) 1 0 := by
  funext p; rw [ex7Surface]

/-- Pointwise evaluation of `ex7Surface`. -/
@[simp]
lemma ex7Surface_apply (p : Fin 2 → ℝ) :
    ex7Surface p = typeIIISurface Real.cosh (fun _ ↦ 1) 1 0 p := by
  rw [ex7Surface]

/-- Explicit coordinate formula for `ex7Surface`. -/
theorem ex7Surface_eq (x y : ℝ) :
    ex7Surface ![x, y] =
      ![(1 + Real.cosh y) * Real.cosh x, 1, (1 + Real.cosh y) * Real.sinh x] := by
  simp only [ex7Surface_apply, typeIIISurface_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add]

/-- For `y ≠ 0`, `ex7Surface` is timelike and its meridian is timelike. -/
theorem ex7_causal {x y : ℝ} (hy : y ≠ 0) :
    IsTimelikeSurfaceAt ex7Surface x y ∧ IsTimelikeMeridianAt ex7Surface x y := by
  rw [ex7Surface_def]
  have ha : 1 + Real.cosh y ≠ 0 := by linarith [Real.one_le_cosh y]
  have hfg : Real.sinh y ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    have hsh : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy
    positivity
  exact ⟨(typeIII_timelike_b_zero (Real.hasDerivAt_cosh y) (hasDerivAt_const y 1) ha hfg).1,
    (typeIII_meridian_timelike_b_zero ha).1⟩

/-- Loxodrome parameter curve `y(x) = -2 arcosh (exp (-(x / 2) coth θ))` on `ex7Surface`. -/
def ex7Y (θ x : ℝ) : ℝ :=
  -2 * Real.arcosh (Real.exp (-(x / 2) * (Real.cosh θ / Real.sinh θ)))

/-- Definitional equality for `ex7Y`. -/
lemma ex7Y_def :
    ex7Y = fun θ x ↦ -2 * Real.arcosh (Real.exp (-(x / 2) * (Real.cosh θ / Real.sinh θ))) := by
  funext θ x; rw [ex7Y]

/-- Pointwise evaluation of `ex7Y`. -/
@[simp]
lemma ex7Y_apply (θ x : ℝ) :
    ex7Y θ x = -2 * Real.arcosh (Real.exp (-(x / 2) * (Real.cosh θ / Real.sinh θ))) := by
  rw [ex7Y]

/-- Loxodrome space curve `x ↦ ex7Surface ![x, ex7Y θ x]` in `E_1^3`. -/
def ex7Loxodrome (θ x : ℝ) : Fin 3 → ℝ :=
  ex7Surface ![x, ex7Y θ x]

/-- Definitional equality for `ex7Loxodrome`. -/
lemma ex7Loxodrome_def : ex7Loxodrome = fun θ x ↦ ex7Surface ![x, ex7Y θ x] := by
  funext θ x; rw [ex7Loxodrome]

/-- Pointwise evaluation of `ex7Loxodrome`. -/
@[simp]
lemma ex7Loxodrome_apply (θ x : ℝ) : ex7Loxodrome θ x = ex7Surface ![x, ex7Y θ x] := by
  rw [ex7Loxodrome]

private lemma ex7_arg_gt_one {x : ℝ} (hx : x < 0) :
    1 < Real.exp (-(x / 2) * (Real.cosh 1 / Real.sinh 1)) := by
  rw [Real.one_lt_exp_iff]
  have hcoth : 0 < Real.cosh 1 / Real.sinh 1 :=
    div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos)
  nlinarith

private lemma ex7_y_neg {x : ℝ} (hx : x < 0) : ex7Y 1 x < 0 := by
  rw [ex7Y_apply]
  linarith [Real.arcosh_pos (ex7_arg_gt_one hx)]

private lemma ex7_one_add_cosh {x : ℝ} (hx : x < 0) :
    1 + Real.cosh (ex7Y 1 x) = 2 * Real.exp (-x * (Real.cosh 1 / Real.sinh 1)) := by
  set c := Real.cosh 1 / Real.sinh 1
  set u := Real.exp (-(x / 2) * c)
  have hu1 : 1 ≤ u := (ex7_arg_gt_one hx).le
  have hy2 : ex7Y 1 x = 2 * (-Real.arcosh u) := by rw [ex7Y_apply]; ring
  rw [hy2, Real.cosh_two_mul, Real.cosh_neg, Real.sinh_neg, Real.cosh_arcosh hu1,
    Real.sinh_arcosh hu1, neg_sq, Real.sq_sqrt (by nlinarith)]
  have hu_sq : u ^ 2 = Real.exp (-x * c) := by
    dsimp only [u]; rw [sq, ← Real.exp_add]; congr 1; ring
  linarith

private lemma ex7_hasDerivAt_y {x : ℝ} (hx : x < 0) :
    HasDerivAt (ex7Y 1)
      (-((1 + Real.cosh (ex7Y 1 x)) / Real.sinh (ex7Y 1 x)) * (Real.cosh 1 / Real.sinh 1)) x := by
  set c := Real.cosh 1 / Real.sinh 1
  set u := fun t : ℝ ↦ Real.exp (-(t / 2) * c)
  have hu1 : 1 < u x := ex7_arg_gt_one hx
  have hu_deriv : HasDerivAt u (u x * (-(1 / 2) * c)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t / 2) * c) (-(1 / 2) * c) x := by
      simpa [neg_div] using ((hasDerivAt_id' x).div_const 2).neg.mul_const c
    simpa [u] using hlin.exp
  have har_deriv := hu_deriv.arcosh hu1
  have hcomp : HasDerivAt (ex7Y 1)
      (-2 * ((Real.sqrt (u x ^ 2 - 1))⁻¹ * (u x * (-(1 / 2) * c)))) x := by
    simpa [ex7Y_def, u, c] using har_deriv.const_mul (-2)
  refine hcomp.congr_deriv ?_
  have hsq_pos : 0 < Real.sqrt (u x ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hu1])
  have hcosh_h : Real.cosh (ex7Y 1 x / 2) = u x := by
    rw [ex7Y_apply, show -2 * Real.arcosh (u x) / 2 = -Real.arcosh (u x) by ring,
      Real.cosh_neg, Real.cosh_arcosh hu1.le]
  have hsinh_h : Real.sinh (ex7Y 1 x / 2) = -Real.sqrt (u x ^ 2 - 1) := by
    rw [ex7Y_apply, show -2 * Real.arcosh (u x) / 2 = -Real.arcosh (u x) by ring,
      Real.sinh_neg, Real.sinh_arcosh hu1.le]
  have h1c : 1 + Real.cosh (ex7Y 1 x) = 2 * u x ^ 2 := by
    rw [show ex7Y 1 x = 2 * (ex7Y 1 x / 2) by ring, Real.cosh_two_mul, hcosh_h, hsinh_h,
      neg_sq, Real.sq_sqrt (by nlinarith [hu1])]
    ring
  have hs : Real.sinh (ex7Y 1 x) = -2 * Real.sqrt (u x ^ 2 - 1) * u x := by
    rw [show ex7Y 1 x = 2 * (ex7Y 1 x / 2) by ring, Real.sinh_two_mul, hsinh_h, hcosh_h]
    ring
  rw [h1c, hs]
  have hu_pos : u x ≠ 0 := (zero_lt_one.trans hu1).ne'
  field_simp [hsq_pos.ne', hu_pos]

/-- For `x ∈ (-1.01, -0.1)`, `ex7Loxodrome 1` is a spacelike loxodrome with timelike meridian
on the timelike surface `ex7Surface` at Lorentzian angle `1`. -/
theorem ex7_isLoxodrome {x : ℝ} (hx : x ∈ Set.Ioo (-1.01 : ℝ) (-0.1)) :
    IsLoxodromeAt ex7Surface (ex7Y 1) x (-1) 1 (-1) 1 := by
  have hx_neg : x < 0 := lt_trans hx.2 (by norm_num)
  have hΩ : DifferentiableAt ℝ ex7Surface ![x, ex7Y 1 x] := by
    rw [ex7Surface_def]
    exact typeIIISurface_differentiableAt Real.differentiable_cosh.differentiableAt
      (differentiableAt_const _)
  have hy := ex7_hasDerivAt_y hx_neg
  have hg12 : g12 ex7Surface x (ex7Y 1 x) = 0 := by
    rw [ex7Surface_def]; exact typeIII_g12_b_zero _ _ _ _ _
  have hsh_y : Real.sinh (ex7Y 1 x) ≠ 0 := Real.sinh_ne_zero.mpr (ex7_y_neg hx_neg).ne
  have ha : 1 + Real.cosh (ex7Y 1 x) ≠ 0 := by linarith [Real.one_le_cosh (ex7Y 1 x)]
  have hdet : 0 < (-1 : ℝ) * surfaceDet ex7Surface x (ex7Y 1 x) := by
    rw [ex7Surface_def, typeIII_surfaceDet_b_zero (Real.hasDerivAt_cosh (ex7Y 1 x))
      (hasDerivAt_const (ex7Y 1 x) 1)]
    nlinarith [sq_pos_of_ne_zero ha, sq_pos_of_ne_zero hsh_y]
  have hmer : 0 < (-1 : ℝ) * g11 ex7Surface x (ex7Y 1 x) := by
    rw [ex7Surface_def, typeIII_g11_b_zero]
    linarith [sq_pos_of_ne_zero ha]
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hA_den : (1 : ℝ) * (-1) - (-1) * loxodromeA (-1) 1 (-1) 1 ^ 2 ≠ 0 := by
    rw [loxodromeA_neg_one_neg (by norm_num)]
    have hch : (1 : ℝ) * (-1) - (-1) * Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq 1]
    rw [hch]; exact pow_ne_zero 2 hsh1
  refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hΩ hy hg12 hdet hmer
    (by norm_num) (fun _ _ ↦ (Real.sinh_pos_iff.mpr one_pos).le) hA_den ?_
  rw [ex7Surface_def, typeIII_g11_b_zero,
    typeIII_g22 (a := 1) (b := 0) (x := x) (Real.hasDerivAt_cosh (ex7Y 1 x))
      (hasDerivAt_const (ex7Y 1 x) 1),
    loxodromeA_neg_one_neg (by norm_num)]
  have hch : (1 : ℝ) * (-1) - (-1) * Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  rw [hch]
  field_simp [hsh_y, hsh1]
  ring

/-- Exact range of `ex7Y 1` on `Set.Ioo (-1.01) (-0.1)`. -/
theorem ex7_range :
    (ex7Y 1) '' Set.Ioo (-1.01 : ℝ) (-0.1) = Set.Ioo (ex7Y 1 (-1.01)) (ex7Y 1 (-0.1)) := by
  have hcont : ContinuousOn (ex7Y 1) (Set.Icc (-1.01 : ℝ) (-0.1)) := fun x hx ↦
    (ex7_hasDerivAt_y (lt_of_le_of_lt hx.2 (by norm_num))).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (ex7Y 1) (Set.Icc (-1.01 : ℝ) (-0.1)) := by
    intro a ha b hb hab
    have hcoth : 0 < Real.cosh 1 / Real.sinh 1 :=
      div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr one_pos)
    have hua : 1 ≤ Real.exp (-(a / 2) * (Real.cosh 1 / Real.sinh 1)) :=
      (ex7_arg_gt_one (lt_of_le_of_lt ha.2 (by norm_num))).le
    have hub : 1 ≤ Real.exp (-(b / 2) * (Real.cosh 1 / Real.sinh 1)) :=
      (ex7_arg_gt_one (lt_of_le_of_lt hb.2 (by norm_num))).le
    have hlt_u : Real.exp (-(b / 2) * (Real.cosh 1 / Real.sinh 1)) <
        Real.exp (-(a / 2) * (Real.cosh 1 / Real.sinh 1)) :=
      Real.exp_strictMono (by nlinarith)
    have har_lt := Real.strictMonoOn_arcosh_Ici hub hua hlt_u
    rw [ex7Y_apply, ex7Y_apply]
    linarith
  exact image_Ioo_of_continuousOn_strictMonoOn (by norm_num) hcont hmono

private lemma ex7_coth1_bounds : Real.cosh 1 / Real.sinh 1 ∈ Set.Ioo (1.313035 : ℝ) 1.313036 := by
  have hch_lo : 1.54308063 < Real.cosh 1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have hch_hi : Real.cosh 1 < 1.54308064 := by
    rw [Real.cosh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9]
  have hsh_lo : 1.17520119 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hsh_hi : Real.sinh 1 < 1.17520120 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  rw [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsh_pos]; linarith
  · rw [div_lt_iff₀ hsh_pos]; linarith

/-- Numerical bounds on the endpoints of the range of `ex7Y 1` on `(-1.01, -0.1)`. -/
theorem ex7_range_approx :
    ex7Y 1 (-1.01) ∈ Set.Ioo (-2.566 : ℝ) (-2.562) ∧
      ex7Y 1 (-0.1) ∈ Set.Ioo (-0.734 : ℝ) (-0.731) := by
  obtain ⟨hcoth_lo, hcoth_hi⟩ := ex7_coth1_bounds
  have ha_lo : 1.9407 < Real.exp (-(-1.01 / 2) * (Real.cosh 1 / Real.sinh 1)) :=
    lt_trans (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.6630826) (a := 1.9407))
      (Real.exp_strictMono (by linarith))
  have ha_hi : Real.exp (-(-1.01 / 2) * (Real.cosh 1 / Real.sinh 1)) < 1.9408 :=
    lt_trans (Real.exp_strictMono (by linarith))
      (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.6630832) (b := 1.9408))
  have hb_lo : 1.06785 < Real.exp (-(-0.1 / 2) * (Real.cosh 1 / Real.sinh 1)) :=
    lt_trans (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.06565175) (a := 1.06785))
      (Real.exp_strictMono (by linarith))
  have hb_hi : Real.exp (-(-0.1 / 2) * (Real.cosh 1 / Real.sinh 1)) < 1.06786 :=
    lt_trans (Real.exp_strictMono (by linarith))
      (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.06565180) (b := 1.06786))
  have hcosh_1283 : 1.942 < Real.cosh 1.283 := by
    have ha := exp_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.283)
      (a := 1.32710))
    have hb := exp_neg_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := -0.283)
      (a := 0.75351))
    rw [show (1 : ℝ) + 0.283 = 1.283 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.283 = -1.283 by norm_num] at hb
    rw [Real.cosh_eq]; linarith
  have hcosh_1281 : Real.cosh 1.281 < 1.9391 := by
    have ha := exp_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.281)
      (b := 1.32446))
    have hb := exp_neg_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := -0.281)
      (b := 0.75503))
    rw [show (1 : ℝ) + 0.281 = 1.281 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.281 = -1.281 by norm_num] at hb
    rw [Real.cosh_eq]; linarith
  have hcosh_0367 : 1.0680 < Real.cosh 0.367 := by
    have h1 := lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.367) (a := 1.44339)
    have h2 := lt_exp_of_approx8 (by norm_num) (by norm_num) (x := -0.367) (a := 0.69280)
    rw [Real.cosh_eq]; linarith
  have hcosh_03655 : Real.cosh 0.3655 < 1.0676 := by
    have h1 := exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.3655) (b := 1.44124)
    have h2 := exp_lt_of_approx8 (by norm_num) (by norm_num) (x := -0.3655) (b := 0.69385)
    rw [Real.cosh_eq]; linarith
  have har_a : Real.cosh (Real.arcosh (Real.exp (-(-1.01 / 2) * (Real.cosh 1 / Real.sinh 1)))) =
      Real.exp (-(-1.01 / 2) * (Real.cosh 1 / Real.sinh 1)) :=
    Real.cosh_arcosh (ex7_arg_gt_one (by norm_num)).le
  have har_b : Real.cosh (Real.arcosh (Real.exp (-(-0.1 / 2) * (Real.cosh 1 / Real.sinh 1)))) =
      Real.exp (-(-0.1 / 2) * (Real.cosh 1 / Real.sinh 1)) :=
    Real.cosh_arcosh (ex7_arg_gt_one (by norm_num)).le
  have hnn_a : 0 ≤ Real.arcosh (Real.exp (-(-1.01 / 2) * (Real.cosh 1 / Real.sinh 1))) :=
    Real.arcosh_nonneg (ex7_arg_gt_one (by norm_num)).le
  have hnn_b : 0 ≤ Real.arcosh (Real.exp (-(-0.1 / 2) * (Real.cosh 1 / Real.sinh 1))) :=
    Real.arcosh_nonneg (ex7_arg_gt_one (by norm_num)).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hlt := (Real.strictMonoOn_cosh_Ici.lt_iff_lt hnn_a (by norm_num : (0 : ℝ) ≤ 1.283)).mp
      (by rw [har_a]; linarith)
    rw [ex7Y_apply]; linarith
  · have hlt := (Real.strictMonoOn_cosh_Ici.lt_iff_lt (by norm_num : (0 : ℝ) ≤ 1.281) hnn_a).mp
      (by rw [har_a]; linarith)
    rw [ex7Y_apply]; linarith
  · have hlt := (Real.strictMonoOn_cosh_Ici.lt_iff_lt hnn_b (by norm_num : (0 : ℝ) ≤ 0.367)).mp
      (by rw [har_b]; linarith)
    rw [ex7Y_apply]; linarith
  · have hlt := (Real.strictMonoOn_cosh_Ici.lt_iff_lt (by norm_num : (0 : ℝ) ≤ 0.3655) hnn_b).mp
      (by rw [har_b]; linarith)
    rw [ex7Y_apply]; linarith

/-- Exact arc length of `ex7Loxodrome 1` on `[-1.01, -0.1]`. -/
theorem ex7_arcLength :
    arcLength (ex7Loxodrome 1) (-1.01) (-0.1) =
      (2 / Real.cosh 1) *
        (Real.exp (1.01 * (Real.cosh 1 / Real.sinh 1)) -
          Real.exp (0.1 * (Real.cosh 1 / Real.sinh 1))) := by
  rw [arcLength_def]
  have hnorm : ∀ τ ∈ Set.uIcc (-1.01 : ℝ) (-0.1),
      minkowski3Norm (deriv (ex7Loxodrome 1) τ) =
        2 * Real.exp (-τ * (Real.cosh 1 / Real.sinh 1)) / Real.sinh 1 := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num)] at hτ
    have hτ_neg : τ < 0 := lt_of_le_of_lt hτ.2 (by norm_num)
    have hfun : (fun t ↦ ex7Loxodrome 1 t) =
        fun t ↦ typeIIISurface Real.cosh (fun _ ↦ 1) 1 0 ![t, ex7Y 1 t] := by
      ext t; simp [ex7Loxodrome_apply, ex7Surface_apply]
    have hΩ : DifferentiableAt ℝ (typeIIISurface Real.cosh (fun _ ↦ 1) 1 0) ![τ, ex7Y 1 τ] :=
      typeIIISurface_differentiableAt Real.differentiable_cosh.differentiableAt
        (differentiableAt_const _)
    have hy := ex7_hasDerivAt_y hτ_neg
    rw [show deriv (ex7Loxodrome 1) τ =
        deriv (fun t ↦ typeIIISurface Real.cosh (fun _ ↦ 1) 1 0 ![t, ex7Y 1 t]) τ by congr 1]
    rw [minkowski3Norm_deriv_surface_curve hΩ hy, ← ex7Surface_def]
    have hg11 : g11 ex7Surface τ (ex7Y 1 τ) = -(1 + Real.cosh (ex7Y 1 τ)) ^ 2 := by
      rw [ex7Surface_def, typeIII_g11_b_zero]
    have hg12 : g12 ex7Surface τ (ex7Y 1 τ) = 0 := by
      rw [ex7Surface_def, typeIII_g12_b_zero]
    have hg22 : g22 ex7Surface τ (ex7Y 1 τ) = Real.sinh (ex7Y 1 τ) ^ 2 := by
      rw [ex7Surface_def, typeIII_g22 (a := 1) (b := 0) (x := τ)
        (Real.hasDerivAt_cosh (ex7Y 1 τ)) (hasDerivAt_const (ex7Y 1 τ) 1)]
      ring
    rw [hg11, hg12, hg22]
    have hsh_y : Real.sinh (ex7Y 1 τ) ≠ 0 := Real.sinh_ne_zero.mpr (ex7_y_neg hτ_neg).ne
    have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    have hcot : (Real.cosh 1 / Real.sinh 1) ^ 2 - 1 = 1 / Real.sinh 1 ^ 2 := by
      field_simp [hsh1_pos.ne']
      linarith [Real.cosh_sq_sub_sinh_sq 1]
    have hid : -(1 + Real.cosh (ex7Y 1 τ)) ^ 2 +
        2 * 0 * (-((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh (ex7Y 1 τ)) *
          (Real.cosh 1 / Real.sinh 1)) +
        Real.sinh (ex7Y 1 τ) ^ 2 *
          (-((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh (ex7Y 1 τ)) *
            (Real.cosh 1 / Real.sinh 1)) ^ 2 =
        ((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh 1) ^ 2 := by
      calc -(1 + Real.cosh (ex7Y 1 τ)) ^ 2 +
            2 * 0 * (-((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh (ex7Y 1 τ)) *
              (Real.cosh 1 / Real.sinh 1)) +
            Real.sinh (ex7Y 1 τ) ^ 2 *
              (-((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh (ex7Y 1 τ)) *
                (Real.cosh 1 / Real.sinh 1)) ^ 2
          = (1 + Real.cosh (ex7Y 1 τ)) ^ 2 * ((Real.cosh 1 / Real.sinh 1) ^ 2 - 1) := by
              field_simp [hsh_y]
              ring
        _ = (1 + Real.cosh (ex7Y 1 τ)) ^ 2 * (1 / Real.sinh 1 ^ 2) := by rw [hcot]
        _ = ((1 + Real.cosh (ex7Y 1 τ)) / Real.sinh 1) ^ 2 := by ring
    rw [hid, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (by linarith [Real.one_le_cosh (ex7Y 1 τ)]) hsh1_pos.le),
      ex7_one_add_cosh hτ_neg]
  rw [intervalIntegral.integral_congr hnorm]
  set c := Real.cosh 1 / Real.sinh 1
  have hsh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hcosh1_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hF : ∀ τ ∈ Set.uIcc (-1.01 : ℝ) (-0.1),
      HasDerivAt (fun t ↦ -2 * Real.exp (-t * c) / Real.cosh 1)
        (2 * Real.exp (-τ * c) / Real.sinh 1) τ := by
    intro τ _
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) τ := by
      simpa using (hasDerivAt_id' τ).neg.mul_const c
    convert ((hlin.exp).const_mul (-2)).div_const (Real.cosh 1) using 1
    dsimp only [c]
    field_simp [hsh1_pos.ne', hcosh1_pos.ne']
  have hint : IntervalIntegrable (fun τ ↦ 2 * Real.exp (-τ * c) / Real.sinh 1)
      MeasureTheory.volume (-1.01) (-0.1) :=
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).div_const
      _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [neg_neg]
  ring

/-- Numerical approximation for the arc length of `ex7Loxodrome 1` on `[-1.01, -0.1]`. -/
theorem ex7_arcLength_approx :
    arcLength (ex7Loxodrome 1) (-1.01) (-0.1) ∈ Set.Ioo (3.402 : ℝ) 3.406 := by
  rw [ex7_arcLength]
  obtain ⟨hcoth_lo, hcoth_hi⟩ := ex7_coth1_bounds
  have hch_lo : 1.5430806 < Real.cosh 1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have hch_hi : Real.cosh 1 < 1.5430807 := by
    rw [Real.cosh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_lt_d9]
  have ha_lo : 3.7665 < Real.exp (1.01 * (Real.cosh 1 / Real.sinh 1)) := by
    have h1 := exp_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.326165)
      (a := 1.38564))
    have h2 : (3.7665 : ℝ) < Real.exp (1 + 0.326165) := by linarith
    exact h2.trans (Real.exp_strictMono (by linarith))
  have ha_hi : Real.exp (1.01 * (Real.cosh 1 / Real.sinh 1)) < 3.7667 := by
    have h1 := exp_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.326167)
      (b := 1.38565))
    have h2 : Real.exp (1 + 0.326167) < 3.7667 := by linarith
    exact (Real.exp_strictMono (by linarith)).trans h2
  have hb_lo : 1.1403 < Real.exp (0.1 * (Real.cosh 1 / Real.sinh 1)) :=
    lt_trans (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.1313035) (a := 1.1403))
      (Real.exp_strictMono (by linarith))
  have hb_hi : Real.exp (0.1 * (Real.cosh 1 / Real.sinh 1)) < 1.1404 :=
    lt_trans (Real.exp_strictMono (by linarith))
      (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.1313036) (b := 1.1404))
  have hdiff_lo : 2.6261 <
      Real.exp (1.01 * (Real.cosh 1 / Real.sinh 1)) -
        Real.exp (0.1 * (Real.cosh 1 / Real.sinh 1)) := by linarith
  have hdiff_hi :
      Real.exp (1.01 * (Real.cosh 1 / Real.sinh 1)) -
        Real.exp (0.1 * (Real.cosh 1 / Real.sinh 1)) < 2.6264 := by linarith
  have h2ch_lo : 1.29610 < 2 / Real.cosh 1 := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h2ch_hi : 2 / Real.cosh 1 < 1.29611 := by rw [div_lt_iff₀ (by linarith)]; linarith
  rw [Set.mem_Ioo]
  constructor <;> nlinarith

end Example7

end Papers.arxiv_2111_11147
