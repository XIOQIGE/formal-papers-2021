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

public import Papers.arxiv_2111_11147.TypeOne
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Visualizations and Examples for Type-I Twisted Surfaces (`arXiv:2111.11147`, §4, Examples 1–3)

Formalizes Examples 1–3 (`(32)`–`(36)`) of Kazan–Altın in Lorentz-Minkowski 3-space $E_1^3$,
verifying the surface parametrizations, causal types of the surfaces and meridians, loxodrome ODEs
and `IsLoxodromeAt` conditions, coordinate ranges, exact arc lengths, and certified numerical
approximations.

## Main declarations

- **Example 1 (`(32)`, `(34)`, `(35)`):** `ex1Surface`, `ex1Surface_eq`, `ex1_causal`, `ex1Y`,
  `ex1Loxodrome`, `ex1Loxodrome_eq`, `ex1_hasDerivAt_y`, `ex1_isLoxodrome`, `ex1_range`,
  `ex1_arcLength`, `ex1_arcLength_approx`, `ex1_arcLength_near`.
- **Example 2 (`(33)`):** `ex2Surface`, `ex2Surface_eq`, `ex2_causal`, `ex2Y`, `ex2Loxodrome`,
  `ex2Loxodrome_eq`, `ex2_hasDerivAt_y`, `ex2_isLoxodrome`, `ex2_range`, `ex2Y_neg_two_bounds`,
  `ex2Y_two_bounds`, `ex2_arcLength`, `ex2_arcLength_approx`.
- **Example 3 (`(36)`):** `ex3Surface`, `ex3Surface_eq`, `ex3_causal`, `ex3Y`, `ex3Loxodrome`,
  `ex3Loxodrome_eq`, `ex3_hasDerivAt_y`, `ex3_isLoxodrome`, `ex3_range`, `ex3Y_neg_pi_bounds`,
  `ex3Y_pi_bounds`, `ex3_arcLength`, `ex3_arcLength_approx`.

## Source correspondence

- Source file in `arXiv:2111.11147`:
  `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex` — Section 4, Example 1
  (`\label{ex1}`, `(32)`, `(34)`, `(35)`, lines 788–812), Example 2 (`(33)`, lines 825–836),
  and Example 3 (`(36)`, lines 838–849).

## Source notes and minor prose errata

- In Example 2 (line 833) and Example 3 (line 846), the text computes from `(8)` that the
  loxodrome is timelike (lines 831 and 844), which is verified here (`¬ IsSpacelikeVec`), while a
  prose typo on lines 833 and 846 refers to the arc length of "the spacelike loxodrome"; the
  reported numerical arc lengths (`0.00341117` and `0.000570512`) are the exact timelike arc
  lengths.
- In Example 3 (lines 845–846), `(-3.14159, 3.14159)` is a 6-digit decimal rounding of the exact
  range `(-π * coth 10, π * coth 10) ≈ (-3.14159267, 3.14159267)`.
-/

public section

noncomputable section

open Matrix PseudoEuclidean TauCeti.Manifold

namespace Papers.arxiv_2111_11147

/-! ### 1. Auxiliary Numerical Bounds for `exp`, `sinh`, and `cosh` -/

section NumericalHelpers

private lemma exp_ten_bounds :
    (22026.465 : ℝ) < Real.exp 10 ∧ Real.exp 10 < 22026.466 := by
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by simp [← Real.exp_nat_mul]
  rw [h10]
  have hlo : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hhi : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  constructor <;> linarith [show (22026.465 : ℝ) < (2.7182818283 : ℝ) ^ 10 by norm_num,
    show (2.7182818286 : ℝ) ^ 10 < (22026.466 : ℝ) by norm_num]

private lemma exp_neg_ten_bounds :
    (0 : ℝ) < Real.exp (-10) ∧ Real.exp (-10) < 0.001 := by
  have hneg : Real.exp (-10) = Real.exp (-1) ^ 10 := by
    simpa using Real.exp_nat_mul (-1) 10
  rw [hneg]
  have hlt : Real.exp (-1) < (0.5 : ℝ) := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hhi : Real.exp (-1) ^ 10 < (0.5 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ hlt (Real.exp_pos (-1)).le (by norm_num)
  exact ⟨pow_pos (Real.exp_pos (-1)) 10, lt_trans hhi (by norm_num)⟩

private lemma sinh_ten_bounds :
    (11013.232 : ℝ) < Real.sinh 10 ∧ Real.sinh 10 < 11013.233 := by
  rw [Real.sinh_eq]
  obtain ⟨he_lo, he_hi⟩ := exp_ten_bounds
  obtain ⟨hn_lo, hn_hi⟩ := exp_neg_ten_bounds
  constructor <;> linarith

private lemma cosh_ten_bounds :
    (11013.232 : ℝ) < Real.cosh 10 ∧ Real.cosh 10 < 11013.234 := by
  rw [Real.cosh_eq]
  obtain ⟨he_lo, he_hi⟩ := exp_ten_bounds
  obtain ⟨hn_lo, hn_hi⟩ := exp_neg_ten_bounds
  constructor <;> linarith

private lemma coth_ten_bounds :
    (1 : ℝ) < Real.cosh 10 / Real.sinh 10 ∧ Real.cosh 10 / Real.sinh 10 < 1.0000001 := by
  obtain ⟨hsh_lo, _⟩ := sinh_ten_bounds
  obtain ⟨hn_lo, hn_hi⟩ := exp_neg_ten_bounds
  have hsh_pos : 0 < Real.sinh 10 := by linarith
  have hsub : Real.cosh 10 - Real.sinh 10 = Real.exp (-10) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hdiv : Real.cosh 10 / Real.sinh 10 = 1 + Real.exp (-10) / Real.sinh 10 := by
    field_simp [hsh_pos.ne']
    linarith [hsub]
  rw [hdiv]
  refine ⟨by linarith [div_pos hn_lo hsh_pos], ?_⟩
  have hfrac : Real.exp (-10) / Real.sinh 10 < 0.001 / 11013.232 := by
    calc Real.exp (-10) / Real.sinh 10
        < 0.001 / Real.sinh 10 := div_lt_div_of_pos_right hn_hi hsh_pos
      _ < 0.001 / 11013.232 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hsh_lo
  linarith [show (0.001 : ℝ) / 11013.232 < 0.0000001 by norm_num]

private lemma sinh_two_bounds :
    (3.62686040 : ℝ) < Real.sinh 2 ∧ Real.sinh 2 < 3.62686041 := by
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by simp [← Real.exp_nat_mul]
  have hn2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by simpa using Real.exp_nat_mul (-1) 2
  rw [Real.sinh_eq, he2, hn2]
  have h1lo : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have h1hi : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have h2lo : (0.36787944116 : ℝ) ^ 2 < Real.exp (-1) ^ 2 :=
    pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by norm_num)
  have h2hi : Real.exp (-1) ^ 2 < (0.3678794412 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos (-1)).le (by norm_num)
  have hsq1 : (7.38905609 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
  have hsq2 : (2.7182818286 : ℝ) ^ 2 < 7.38905610 := by norm_num
  have hsq3 : (0.13533528 : ℝ) < (0.36787944116 : ℝ) ^ 2 := by norm_num
  have hsq4 : (0.3678794412 : ℝ) ^ 2 < 0.13533529 := by norm_num
  constructor <;> linarith

end NumericalHelpers

/-! ### 2. Example 1 (`\label{ex1}`, Eqs. `(32)`, `(34)`, `(35)`) -/

section Example1

/-- Parametrization `(32)` of the timelike Type-I twisted surface in Example 1:
`a = 1`, `b = 0`, `α(y) = (cosh y, 0, sinh y)`. -/
def ex1Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeISurface Real.cosh Real.sinh 1 0 p

lemma ex1Surface_def :
    ex1Surface = fun p ↦
      ![(1 + Real.cosh (p 1)) * Real.cos (p 0),
        (1 + Real.cosh (p 1)) * Real.sin (p 0),
        Real.sinh (p 1)] := by
  funext p
  simp [ex1Surface]

@[simp]
lemma ex1Surface_apply (p : Fin 2 → ℝ) :
    ex1Surface p =
      ![(1 + Real.cosh (p 1)) * Real.cos (p 0),
        (1 + Real.cosh (p 1)) * Real.sin (p 0),
        Real.sinh (p 1)] := by
  simp [ex1Surface]

/-- **Equation `(32)`:** coordinate expression `Ω(x, y)` for Example 1. -/
theorem ex1Surface_eq (x y : ℝ) :
    ex1Surface ![x, y] =
      ![(1 + Real.cosh y) * Real.cos x, (1 + Real.cosh y) * Real.sin x, Real.sinh y] := by
  simp

private lemma ex1_g11 (x y : ℝ) :
    g11 ex1Surface x y = (1 + Real.cosh y) ^ 2 := by
  rw [show ex1Surface = typeISurface Real.cosh Real.sinh 1 0 from rfl, typeI_g11_b_zero]

private lemma ex1_g12 (x y : ℝ) : g12 ex1Surface x y = 0 := by
  rw [show ex1Surface = typeISurface Real.cosh Real.sinh 1 0 from rfl, typeI_g12_b_zero]

private lemma ex1_g22 (x y : ℝ) : g22 ex1Surface x y = -1 := by
  rw [show ex1Surface = typeISurface Real.cosh Real.sinh 1 0 from rfl,
    typeI_g22 (Real.hasDerivAt_cosh y) (Real.hasDerivAt_sinh y)]
  linarith [Real.cosh_sq_sub_sinh_sq y]

private lemma ex1_surfaceDet (x y : ℝ) :
    surfaceDet ex1Surface x y = -(1 + Real.cosh y) ^ 2 := by
  rw [show ex1Surface = typeISurface Real.cosh Real.sinh 1 0 from rfl,
    typeI_surfaceDet_b_zero (Real.hasDerivAt_cosh y) (Real.hasDerivAt_sinh y)]
  linear_combination -(1 + Real.cosh y) ^ 2 * Real.cosh_sq_sub_sinh_sq y

/-- Causal character of Example 1: `ex1Surface` is everywhere timelike (never spacelike) with
spacelike meridians. -/
theorem ex1_causal (x y : ℝ) :
    IsTimelikeSurfaceAt ex1Surface x y ∧ ¬ IsSpacelikeSurfaceAt ex1Surface x y ∧
      IsSpacelikeMeridianAt ex1Surface x y := by
  have ha : (1 : ℝ) + Real.cosh y ≠ 0 := by linarith [Real.one_le_cosh y]
  have hfg : Real.sinh y ^ 2 < Real.cosh y ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq y]
  have htim := typeI_timelike_b_zero (a := 1) (x := x)
    (Real.hasDerivAt_cosh y) (Real.hasDerivAt_sinh y) ha hfg
  have hmer := typeI_meridian_spacelike_b_zero (g := Real.sinh) (a := 1) (x := x) ha
  exact ⟨htim.1, htim.2, hmer.1⟩

/-- Loxodrome height function `y(x) = -2 artanh(x tanh θ)` solving `(34)` in Example 1. -/
def ex1Y (θ x : ℝ) : ℝ := -2 * Real.artanh (x * Real.tanh θ)

lemma ex1Y_def : ex1Y = fun θ x ↦ -2 * Real.artanh (x * Real.tanh θ) := by
  funext θ x
  rw [ex1Y]

@[simp]
lemma ex1Y_apply (θ x : ℝ) : ex1Y θ x = -2 * Real.artanh (x * Real.tanh θ) := by
  rw [ex1Y]

/-- Loxodrome parametrization `(35)` on the surface `(32)` of Example 1. -/
def ex1Loxodrome (θ x : ℝ) : Fin 3 → ℝ := ex1Surface ![x, ex1Y θ x]

lemma ex1Loxodrome_def :
    ex1Loxodrome = fun θ x ↦
      ![(1 + Real.cosh (-2 * Real.artanh (x * Real.tanh θ))) * Real.cos x,
        (1 + Real.cosh (-2 * Real.artanh (x * Real.tanh θ))) * Real.sin x,
        Real.sinh (-2 * Real.artanh (x * Real.tanh θ))] := by
  funext θ x
  simp [ex1Loxodrome]

/-- **Equation `(35)`:** explicit coordinate formula for the Example 1 loxodrome. -/
@[simp]
theorem ex1Loxodrome_eq (θ x : ℝ) :
    ex1Loxodrome θ x =
      ![(1 + Real.cosh (-2 * Real.artanh (x * Real.tanh θ))) * Real.cos x,
        (1 + Real.cosh (-2 * Real.artanh (x * Real.tanh θ))) * Real.sin x,
        Real.sinh (-2 * Real.artanh (x * Real.tanh θ))] := by
  simp [ex1Loxodrome]

private lemma one_add_cosh_ex1Y {θ x : ℝ} (hx : |x * Real.tanh θ| < 1) :
    1 + Real.cosh (ex1Y θ x) = 2 / (1 - (x * Real.tanh θ) ^ 2) := by
  set u := x * Real.tanh θ
  have hu : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hch_neg : Real.cosh (ex1Y θ x) = Real.cosh (2 * Real.artanh u) := by
    rw [ex1Y_apply, show -2 * Real.artanh u = -(2 * Real.artanh u) by ring, Real.cosh_neg]
  have hch2 : 1 + Real.cosh (2 * Real.artanh u) = 2 * Real.cosh (Real.artanh u) ^ 2 := by
    rw [Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (Real.artanh u)]
  rw [hch_neg, hch2, Real.cosh_artanh hu, div_pow, one_pow, Real.sq_sqrt h1u.le]
  ring

/-- Derivative of `ex1Y θ`, verifying the separated loxodrome ODE `(34)`:
`y' / -(1 + cosh y) = tanh θ`. -/
theorem ex1_hasDerivAt_y {θ x : ℝ} (hx : |x * Real.tanh θ| < 1) :
    HasDerivAt (ex1Y θ) (-(1 + Real.cosh (ex1Y θ x)) * Real.tanh θ) x := by
  have hu : x * Real.tanh θ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have hlin : HasDerivAt (fun t : ℝ ↦ t * Real.tanh θ) (Real.tanh θ) x := by
    simpa using (hasDerivAt_id' x).mul_const (Real.tanh θ)
  have hraw : HasDerivAt (ex1Y θ)
      (-2 * ((1 - (x * Real.tanh θ) ^ 2)⁻¹ * Real.tanh θ)) x := by
    rw [ex1Y_def]
    convert (hlin.artanh hu).const_mul (-2) using 1
  convert hraw using 1
  rw [one_add_cosh_ex1Y hx]
  ring

/-- For `θ = 1` and `x ∈ (-1, 1)`, `ex1Y 1` satisfies `IsLoxodromeAt` on `ex1Surface` with
causal signature `(p, q, r) = (-1, 1, 1)` and Lorentzian angle `1`. -/
theorem ex1_isLoxodrome {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    IsLoxodromeAt ex1Surface (ex1Y 1) x (-1) 1 1 1 := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hu : |x * Real.tanh 1| < 1 := by
    rw [abs_mul]
    calc |x| * |Real.tanh 1| ≤ 1 * |Real.tanh 1| := by gcongr
      _ < 1 := by simpa using Real.abs_tanh_lt_one 1
  have hΩ : DifferentiableAt ℝ ex1Surface ![x, ex1Y 1 x] :=
    typeISurface_differentiableAt Real.differentiableAt_cosh Real.differentiableAt_sinh
  have hy := ex1_hasDerivAt_y hu
  have hc1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  have ha_pos : 0 < 1 + Real.cosh (ex1Y 1 x) := by linarith [Real.one_le_cosh (ex1Y 1 x)]
  have hA : loxodromeA (-1) 1 1 1 = Real.sinh 1 := loxodromeA_neg_one_pos (by norm_num) 1
  have hrad : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 1 ^ 2 = Real.cosh 1 ^ 2 := by
    rw [hA]
    linear_combination -Real.cosh_sq_sub_sinh_sq 1
  refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
    (ex1_g12 x (ex1Y 1 x)) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · rw [ex1_surfaceDet]
    nlinarith
  · rw [ex1_g11]
    nlinarith
  · rw [hrad]
    exact pow_ne_zero 2 hc1.ne'
  · rw [ex1_g11, ex1_g22, hrad, hA, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc1.ne']

/-- Height range in Example 1: for `θ = 1`, `ex1Y 1` maps `(-1, 1)` onto `(-2, 2)`. -/
theorem ex1_range : (ex1Y 1) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-2 : ℝ) 2 := by
  have htanh_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have htanh_lt : Real.tanh 1 < 1 := Real.tanh_lt_one 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmul : -Real.tanh 1 < x * Real.tanh 1 ∧ x * Real.tanh 1 < Real.tanh 1 :=
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have hneg : Real.tanh (-1) = -Real.tanh 1 := Real.tanh_neg 1
    have hm1 : Real.tanh (-1) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hp1 : Real.tanh 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hmem : x * Real.tanh 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlo : Real.artanh (Real.tanh (-1)) < Real.artanh (x * Real.tanh 1) :=
      (Real.artanh_lt_artanh_iff hm1 hmem).mpr (by linarith)
    have hhi : Real.artanh (x * Real.tanh 1) < Real.artanh (Real.tanh 1) :=
      (Real.artanh_lt_artanh_iff hmem hp1).mpr hmul.2
    rw [Real.artanh_tanh] at hlo hhi
    rw [ex1Y_apply]
    exact ⟨by linarith, by linarith⟩
  · intro hy
    refine ⟨Real.tanh (-y / 2) / Real.tanh 1, ?_, ?_⟩
    · have hlo : Real.tanh (-1) < Real.tanh (-y / 2) :=
        Real.tanh_strictMono (by linarith [hy.2])
      have hhi : Real.tanh (-y / 2) < Real.tanh 1 :=
        Real.tanh_strictMono (by linarith [hy.1])
      rw [Real.tanh_neg] at hlo
      rw [Set.mem_Ioo, lt_div_iff₀ htanh_pos, div_lt_iff₀ htanh_pos]
      exact ⟨by linarith, by linarith⟩
    · rw [ex1Y_apply, div_mul_cancel₀ _ htanh_pos.ne', Real.artanh_tanh]
      ring

/-- Exact arc length of the Example 1 loxodrome (`(35)`) for `θ = 1` on `[-1, 1]`. -/
theorem ex1_arcLength : arcLength (ex1Loxodrome 1) (-1) 1 = 4 / Real.sinh 1 := by
  have hc1 : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have h1th : 1 - Real.tanh 1 ^ 2 = 1 / Real.cosh 1 ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc1.ne']
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  let f : ℝ → ℝ := fun τ ↦ 2 / (Real.cosh 1 * (1 - (τ * Real.tanh 1) ^ 2))
  let F : ℝ → ℝ := fun τ ↦ 2 * Real.artanh (τ * Real.tanh 1) / Real.sinh 1
  have hmem_Ioo : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |τ * Real.tanh 1| < 1 := by
    intro τ hτ
    rw [abs_mul]
    calc |τ| * |Real.tanh 1| ≤ 1 * |Real.tanh 1| := by gcongr; exact abs_le.mpr hτ
      _ < 1 := by simpa using Real.abs_tanh_lt_one 1
  have hintegrand : Set.EqOn (fun τ ↦ minkowski3Norm (deriv (ex1Loxodrome 1) τ))
      f (Set.uIcc (-1 : ℝ) 1) := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num)] at hτ
    have hu := hmem_Ioo τ hτ
    have hΩ : DifferentiableAt ℝ ex1Surface ![τ, ex1Y 1 τ] :=
      typeISurface_differentiableAt Real.differentiableAt_cosh Real.differentiableAt_sinh
    have hy := ex1_hasDerivAt_y hu
    have hnorm := minkowski3Norm_deriv_surface_curve hΩ hy
    have hcurve : (fun t ↦ ex1Surface ![t, ex1Y 1 t]) = ex1Loxodrome 1 := rfl
    rw [hcurve, ex1_g11, ex1_g12, ex1_g22] at hnorm
    have hid : (1 + Real.cosh (ex1Y 1 τ)) ^ 2 + 2 * 0 * (-(1 + Real.cosh (ex1Y 1 τ)) *
        Real.tanh 1) + (-1) * (-(1 + Real.cosh (ex1Y 1 τ)) * Real.tanh 1) ^ 2 =
        ((1 + Real.cosh (ex1Y 1 τ)) / Real.cosh 1) ^ 2 := by
      calc (1 + Real.cosh (ex1Y 1 τ)) ^ 2 + 2 * 0 * (-(1 + Real.cosh (ex1Y 1 τ)) *
              Real.tanh 1) + (-1) * (-(1 + Real.cosh (ex1Y 1 τ)) * Real.tanh 1) ^ 2
          = (1 + Real.cosh (ex1Y 1 τ)) ^ 2 * (1 - Real.tanh 1 ^ 2) := by ring
        _ = (1 + Real.cosh (ex1Y 1 τ)) ^ 2 * (1 / Real.cosh 1 ^ 2) := by rw [h1th]
        _ = ((1 + Real.cosh (ex1Y 1 τ)) / Real.cosh 1) ^ 2 := by ring
    have hnn : 0 ≤ (1 + Real.cosh (ex1Y 1 τ)) / Real.cosh 1 := by
      have : 0 ≤ 1 + Real.cosh (ex1Y 1 τ) := by linarith [Real.one_le_cosh (ex1Y 1 τ)]
      exact div_nonneg this hc1.le
    dsimp only
    rw [hnorm, hid, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnn]
    dsimp only [f]
    have h1u : 1 - (τ * Real.tanh 1) ^ 2 ≠ 0 := by
      have hu' := abs_lt.mp hu
      nlinarith [hu'.1, hu'.2]
    rw [one_add_cosh_ex1Y hu]
    field_simp [hc1.ne', h1u]
  have hderiv : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f τ) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num)] at hτ
    have hu := abs_lt.mp (hmem_Ioo τ hτ)
    have h1u : 1 - (τ * Real.tanh 1) ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * Real.tanh 1) (Real.tanh 1) τ := by
      simpa using (hasDerivAt_id' τ).mul_const (Real.tanh 1)
    have hF : HasDerivAt F (2 * ((1 - (τ * Real.tanh 1) ^ 2)⁻¹ * Real.tanh 1) / Real.sinh 1) τ :=
      ((hlin.artanh hu).const_mul 2).div_const (Real.sinh 1)
    convert hF using 1
    dsimp only [f]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc1.ne', hs1.ne', h1u]
  have hcont : ContinuousOn f (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_const.mul (continuousOn_const.sub
        ((continuousOn_id.mul continuousOn_const).pow 2))
    · intro τ hτ
      have hu := abs_lt.mp (hmem_Ioo τ hτ)
      have h1u : 0 < 1 - (τ * Real.tanh 1) ^ 2 := by nlinarith [hu.1, hu.2]
      exact (mul_pos hc1 h1u).ne'
  rw [arcLength_def, intervalIntegral.integral_congr hintegrand,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hF1 : F 1 = 2 / Real.sinh 1 := by
    dsimp only [F]
    rw [one_mul, Real.artanh_tanh, mul_one]
  have hFm1 : F (-1) = -2 / Real.sinh 1 := by
    dsimp only [F]
    rw [neg_one_mul, Real.artanh_neg_eq_neg_artanh, Real.artanh_tanh]
    ring
  rw [hF1, hFm1]
  ring

/-- Certified numerical enclosure for the arc length of Example 1 (paper reports `3.40367`). -/
theorem ex1_arcLength_approx :
    arcLength (ex1Loxodrome 1) (-1) 1 ∈ Set.Ioo (3.403 : ℝ) 3.404 := by
  rw [ex1_arcLength, Real.sinh_eq]
  have hlo : (2.3504023871 : ℝ) < Real.exp 1 - Real.exp (-1) := by
    linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hhi : Real.exp 1 - Real.exp (-1) < 2.3504023875 := by
    linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hden_pos : 0 < Real.exp 1 - Real.exp (-1) := by linarith
  have heq : 4 / ((Real.exp 1 - Real.exp (-1)) / 2) = 8 / (Real.exp 1 - Real.exp (-1)) := by
    field_simp [hden_pos.ne']
    ring
  rw [heq, Set.mem_Ioo, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
  exact ⟨by linarith, by linarith⟩

/-- Tighter numerical accuracy check `|arcLength - 3.40367| < 0.0001` for Example 1. -/
theorem ex1_arcLength_near :
    |arcLength (ex1Loxodrome 1) (-1) 1 - 3.40367| < 0.0001 := by
  rw [ex1_arcLength, Real.sinh_eq]
  have hlo : (2.3504023871 : ℝ) < Real.exp 1 - Real.exp (-1) := by
    linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hhi : Real.exp 1 - Real.exp (-1) < 2.3504023875 := by
    linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hden_pos : 0 < Real.exp 1 - Real.exp (-1) := by linarith
  have heq : 4 / ((Real.exp 1 - Real.exp (-1)) / 2) = 8 / (Real.exp 1 - Real.exp (-1)) := by
    field_simp [hden_pos.ne']
    ring
  rw [heq]
  have h1 : (3.403672 : ℝ) < 8 / (Real.exp 1 - Real.exp (-1)) := by
    rw [lt_div_iff₀ hden_pos]; linarith
  have h2 : 8 / (Real.exp 1 - Real.exp (-1)) < 3.403673 := by
    rw [div_lt_iff₀ hden_pos]; linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Example1

/-! ### 3. Example 2 (Eq. `(33)`) -/

section Example2

/-- Parametrization `(33)` of the timelike Type-I twisted surface in Example 2:
`a = 0`, `b = 1`, `α(y) = (0, 0, y)`. -/
def ex2Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeISurface (fun _ ↦ 0) id 0 1 p

lemma ex2Surface_def :
    ex2Surface = fun p ↦
      ![p 1 * Real.cos (p 0) * Real.sinh (p 0),
        p 1 * Real.sin (p 0) * Real.sinh (p 0),
        p 1 * Real.cosh (p 0)] := by
  funext p
  simp only [ex2Surface, typeISurface_apply, one_mul, id_eq]
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
lemma ex2Surface_apply (p : Fin 2 → ℝ) :
    ex2Surface p =
      ![p 1 * Real.cos (p 0) * Real.sinh (p 0),
        p 1 * Real.sin (p 0) * Real.sinh (p 0),
        p 1 * Real.cosh (p 0)] := by
  rw [ex2Surface_def]

/-- **Equation `(33)`:** coordinate expression `Ω(x, y)` for Example 2. -/
theorem ex2Surface_eq (x y : ℝ) :
    ex2Surface ![x, y] =
      ![y * Real.cos x * Real.sinh x, y * Real.sin x * Real.sinh x, y * Real.cosh x] := by
  simp

private lemma ex2_g11 (x y : ℝ) :
    g11 ex2Surface x y = (y * Real.cosh x) ^ 2 := by
  rw [show ex2Surface = typeISurface (fun _ ↦ 0) id 0 1 from rfl, typeI_g11, typeIS_apply]
  have hch2 : Real.cosh (2 * 1 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 := by
    rw [show 2 * 1 * x = 2 * x by ring, Real.cosh_two_mul]
  have hch := Real.cosh_sq_sub_sinh_sq x
  rw [hch2]
  simp only [id_eq]
  linear_combination -(y ^ 2 * hch) / 2

private lemma ex2_g12 (x y : ℝ) : g12 ex2Surface x y = 0 := by
  rw [show ex2Surface = typeISurface (fun _ ↦ 0) id 0 1 from rfl,
    typeI_g12 (hasDerivAt_const y 0) (hasDerivAt_id y)]
  simp

private lemma ex2_g22 (x y : ℝ) : g22 ex2Surface x y = -1 := by
  rw [show ex2Surface = typeISurface (fun _ ↦ 0) id 0 1 from rfl,
    typeI_g22 (hasDerivAt_const y 0) (hasDerivAt_id y)]
  norm_num

private lemma ex2_surfaceDet (x y : ℝ) :
    surfaceDet ex2Surface x y = -(y * Real.cosh x) ^ 2 := by
  rw [surfaceDet_def, ex2_g11, ex2_g12, ex2_g22]
  ring

/-- Causal character of Example 2: whenever `y ≠ 0`, `ex2Surface` is timelike and its meridians
are spacelike. -/
theorem ex2_causal (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    IsTimelikeSurfaceAt ex2Surface x y ∧ IsSpacelikeMeridianAt ex2Surface x y := by
  have hprod : y * Real.cosh x ≠ 0 := mul_ne_zero hy (Real.cosh_pos x).ne'
  have hdet : surfaceDet ex2Surface x y < 0 := by
    rw [ex2_surfaceDet]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hprod)
  have hg11 : 0 < g11 ex2Surface x y := by
    rw [ex2_g11]
    exact sq_pos_of_ne_zero hprod
  rw [isSpacelikeMeridianAt_iff]
  exact ⟨isTimelikeSurfaceAt_of_surfaceDet_neg hdet, hg11⟩

/-- Loxodrome height function `y(x) = exp((coth θ) * sinh x)` solving `(8)` in Example 2. -/
def ex2Y (θ x : ℝ) : ℝ := Real.exp ((Real.cosh θ / Real.sinh θ) * Real.sinh x)

lemma ex2Y_def :
    ex2Y = fun θ x ↦ Real.exp ((Real.cosh θ / Real.sinh θ) * Real.sinh x) := by
  funext θ x
  rw [ex2Y]

@[simp]
lemma ex2Y_apply (θ x : ℝ) :
    ex2Y θ x = Real.exp ((Real.cosh θ / Real.sinh θ) * Real.sinh x) := by
  rw [ex2Y]

/-- Loxodrome curve on the surface `(33)` of Example 2. -/
def ex2Loxodrome (θ x : ℝ) : Fin 3 → ℝ := ex2Surface ![x, ex2Y θ x]

lemma ex2Loxodrome_def :
    ex2Loxodrome = fun θ x ↦ ex2Surface ![x, ex2Y θ x] := by
  funext θ x
  rw [ex2Loxodrome]

/-- Coordinate expression for the Example 2 loxodrome. -/
theorem ex2Loxodrome_eq (θ x : ℝ) :
    ex2Loxodrome θ x =
      ![ex2Y θ x * Real.cos x * Real.sinh x,
        ex2Y θ x * Real.sin x * Real.sinh x,
        ex2Y θ x * Real.cosh x] := by
  simp [ex2Loxodrome]

/-- Derivative of `ex2Y θ` when `Real.sinh θ ≠ 0`. -/
theorem ex2_hasDerivAt_y {θ x : ℝ} (hθ : Real.sinh θ ≠ 0) :
    HasDerivAt (ex2Y θ) (ex2Y θ x * (Real.cosh θ / Real.sinh θ) * Real.cosh x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (Real.cosh θ / Real.sinh θ) * Real.sinh t)
      ((Real.cosh θ / Real.sinh θ) * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (Real.cosh θ / Real.sinh θ)
  rw [ex2Y_def]
  convert harg.exp using 1
  field_simp [hθ]

/-- For `θ = 10` and `x ∈ (-2, 2)`, `ex2Y 10` is a timelike loxodrome (`q = -1`) with spacelike
meridian (`r = 1`) on the timelike surface `ex2Surface` (`p = -1`). In particular,
`¬ IsSpacelikeVec minkowski3Bilin (deriv (ex2Loxodrome 10) x)`, confirming line 831 against the
line 833 prose typo. -/
theorem ex2_isLoxodrome {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    IsLoxodromeAt ex2Surface (ex2Y 10) x (-1) (-1) 1 10 ∧
      ¬ IsSpacelikeVec minkowski3Bilin (deriv (ex2Loxodrome 10) x) := by
  have hs10 : 0 < Real.sinh 10 := Real.sinh_pos_iff.mpr (by norm_num)
  have hc_pos : 0 < Real.cosh 10 / Real.sinh 10 := div_pos (Real.cosh_pos 10) hs10
  have hy_pos : 0 < ex2Y 10 x := by
    rw [ex2Y_apply]
    have hlt : (Real.cosh 10 / Real.sinh 10) * Real.sinh (-2) <
        (Real.cosh 10 / Real.sinh 10) * Real.sinh x :=
      mul_lt_mul_of_pos_left (Real.sinh_strictMono hx.1) hc_pos
    exact lt_trans (Real.exp_pos _) (Real.exp_strictMono hlt)
  have hΩ : DifferentiableAt ℝ ex2Surface ![x, ex2Y 10 x] :=
    typeISurface_differentiableAt (differentiableAt_const 0) differentiableAt_id
  have hy := ex2_hasDerivAt_y (x := x) hs10.ne'
  have hA : loxodromeA (-1) (-1) 1 10 = Real.cosh 10 := loxodromeA_neg_one_neg (by norm_num) 10
  have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 10 ^ 2 = Real.sinh 10 ^ 2 := by
    rw [hA]
    linear_combination Real.cosh_sq_sub_sinh_sq 10
  have hprod : ex2Y 10 x * Real.cosh x ≠ 0 :=
    mul_ne_zero hy_pos.ne' (Real.cosh_pos x).ne'
  have hlox : IsLoxodromeAt ex2Surface (ex2Y 10) x (-1) (-1) 1 10 := by
    refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hΩ hy
      (ex2_g12 x (ex2Y 10 x)) ?_ ?_ (by norm_num) (fun _ _ ↦ hs10.le) ?_ ?_
    · rw [ex2_surfaceDet]
      nlinarith [sq_pos_of_ne_zero hprod]
    · rw [ex2_g11]
      nlinarith [sq_pos_of_ne_zero hprod]
    · rw [hrad]
      exact pow_ne_zero 2 hs10.ne'
    · rw [ex2_g11, ex2_g22, hrad, hA]
      field_simp [hs10.ne']
  refine ⟨hlox, ?_⟩
  have hcur_neg :
      minkowski3Inner (deriv (ex2Loxodrome 10) x) (deriv (ex2Loxodrome 10) x) < 0 := by
    have hq := ((isLoxodromeAt_iff _ _ _ _ _ _ _).mp hlox).2.2.1
    change 0 < (-1 : ℝ) * minkowski3Inner (deriv (ex2Loxodrome 10) x)
      (deriv (ex2Loxodrome 10) x) at hq
    linarith
  rw [isSpacelikeVec_minkowski3_iff]
  exact not_lt.mpr hcur_neg.le

/-- Height range in Example 2: `ex2Y 10` maps `(-2, 2)` onto `(ex2Y 10 (-2), ex2Y 10 2)`. -/
theorem ex2_range :
    (ex2Y 10) '' Set.Ioo (-2 : ℝ) 2 = Set.Ioo (ex2Y 10 (-2)) (ex2Y 10 2) := by
  have hc_pos : 0 < Real.cosh 10 / Real.sinh 10 :=
    div_pos (Real.cosh_pos 10) (Real.sinh_pos_iff.mpr (by norm_num))
  have hmono : StrictMono (ex2Y 10) := by
    intro a b hab
    exact Real.exp_strictMono (mul_lt_mul_of_pos_left (Real.sinh_strictMono hab) hc_pos)
  have hcont : Continuous (ex2Y 10) := by
    rw [ex2Y_def]
    exact Real.continuous_exp.comp (Real.continuous_sinh.const_mul _)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono hx.1, hmono hx.2⟩
  · intro hy
    exact intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ 2) hcont.continuousOn hy

/-- Certified upper-endpoint bound for `ex2Y 10` at `x = 2` (paper reports `37.5946`). -/
theorem ex2Y_two_bounds : ex2Y 10 2 ∈ Set.Ioo (37.58 : ℝ) 37.61 := by
  obtain ⟨hcoth_lo, hcoth_hi⟩ := coth_ten_bounds
  obtain ⟨hsh_lo, hsh_hi⟩ := sinh_two_bounds
  set u := (Real.cosh 10 / Real.sinh 10) * Real.sinh 2
  have hu_lo : (3.62686040 : ℝ) < u := by
    calc (3.62686040 : ℝ) = 1 * 3.62686040 := by norm_num
      _ < (Real.cosh 10 / Real.sinh 10) * Real.sinh 2 :=
        mul_lt_mul' hcoth_lo.le hsh_lo (by norm_num) (by linarith)
  have hu_hi : u < 3.626861 := by
    calc (Real.cosh 10 / Real.sinh 10) * Real.sinh 2
        < 1.0000001 * 3.62686041 := mul_lt_mul' hcoth_hi.le hsh_hi (by linarith) (by norm_num)
      _ < 3.626861 := by norm_num
  set v := 4 - u
  have hv_lo : (0.3731 : ℝ) ≤ v := by linarith
  have hv_hi : v ≤ 0.3732 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hsum_lo : (∑ i ∈ Finset.range 6, (0.3731 : ℝ) ^ i / i.factorial) ≤ Real.exp v := by
    calc (∑ i ∈ Finset.range 6, (0.3731 : ℝ) ^ i / i.factorial)
        ≤ ∑ i ∈ Finset.range 6, v ^ i / i.factorial := by gcongr
      _ ≤ Real.exp v := Real.sum_le_exp_of_nonneg hv0 6
  have hsum_hi : Real.exp v ≤
      (∑ i ∈ Finset.range 6, (0.3732 : ℝ) ^ i / i.factorial) +
        (0.3732 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) := by
    calc Real.exp v
        ≤ (∑ i ∈ Finset.range 6, v ^ i / i.factorial) +
            v ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) := Real.exp_bound' hv0 hv1 (by norm_num)
      _ ≤ (∑ i ∈ Finset.range 6, (0.3732 : ℝ) ^ i / i.factorial) +
            (0.3732 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) := by gcongr
  have hv_exp_lo : (1.45222 : ℝ) < Real.exp v := by
    have hnum : (1.45222 : ℝ) < ∑ i ∈ Finset.range 6, (0.3731 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le hnum hsum_lo
  have hv_exp_hi : Real.exp v < 1.45238 := by
    have hnum : (∑ i ∈ Finset.range 6, (0.3732 : ℝ) ^ i / i.factorial) +
        (0.3732 : ℝ) ^ 6 * (6 + 1) / (Nat.factorial 6 * 6) < 1.45238 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt hsum_hi hnum
  have he4_eq : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he4_lo : (54.598150 : ℝ) < Real.exp 4 := by
    rw [he4_eq]
    have hpow : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    linarith [show (54.598150 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
  have he4_hi : Real.exp 4 < 54.598151 := by
    rw [he4_eq]
    have hpow : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 4 < (54.598151 : ℝ) by norm_num]
  have hexp_eq : ex2Y 10 2 = Real.exp 4 / Real.exp v := by
    rw [ex2Y_apply, show (Real.cosh 10 / Real.sinh 10) * Real.sinh 2 = 4 - v by dsimp [v]; ring,
      Real.exp_sub]
  have hv_pos : 0 < Real.exp v := Real.exp_pos v
  rw [hexp_eq, Set.mem_Ioo, lt_div_iff₀ hv_pos, div_lt_iff₀ hv_pos]
  exact ⟨by linarith, by linarith⟩

/-- Certified lower-endpoint bound for `ex2Y 10` at `x = -2` (paper reports `0.0265996`). -/
theorem ex2Y_neg_two_bounds : ex2Y 10 (-2) ∈ Set.Ioo (0.0265 : ℝ) 0.0267 := by
  have hinv : ex2Y 10 (-2) = (ex2Y 10 2)⁻¹ := by
    rw [ex2Y_apply, ex2Y_apply, Real.sinh_neg, mul_neg, Real.exp_neg]
  obtain ⟨hlo, hhi⟩ := ex2Y_two_bounds
  rw [hinv, Set.mem_Ioo]
  have hpos : 0 < ex2Y 10 2 := by linarith
  refine ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (inv_lt_inv₀ (by norm_num) hpos |>.mpr hhi).le
  · exact lt_of_le_of_lt (inv_lt_inv₀ hpos (by norm_num) |>.mpr hlo).le (by norm_num)

/-- Exact arc length of the Example 2 loxodrome for `θ = 10` on `[-2, 2]`. -/
theorem ex2_arcLength :
    arcLength (ex2Loxodrome 10) (-2) 2 = (ex2Y 10 2 - ex2Y 10 (-2)) / Real.cosh 10 := by
  have hs10 : 0 < Real.sinh 10 := Real.sinh_pos_iff.mpr (by norm_num)
  have hc10 : 0 < Real.cosh 10 := Real.cosh_pos 10
  have hcot : 1 - (Real.cosh 10 / Real.sinh 10) ^ 2 = -(1 / Real.sinh 10) ^ 2 := by
    field_simp [hs10.ne']
    linarith [Real.cosh_sq_sub_sinh_sq 10]
  let f : ℝ → ℝ := fun τ ↦ ex2Y 10 τ * Real.cosh τ / Real.sinh 10
  let F : ℝ → ℝ := fun τ ↦ ex2Y 10 τ / Real.cosh 10
  have hintegrand : Set.EqOn (fun τ ↦ minkowski3Norm (deriv (ex2Loxodrome 10) τ))
      f (Set.uIcc (-2 : ℝ) 2) := by
    intro τ _
    have hΩ : DifferentiableAt ℝ ex2Surface ![τ, ex2Y 10 τ] :=
      typeISurface_differentiableAt (differentiableAt_const 0) differentiableAt_id
    have hy := ex2_hasDerivAt_y (x := τ) hs10.ne'
    have hnorm := minkowski3Norm_deriv_surface_curve hΩ hy
    have hcurve : (fun t ↦ ex2Surface ![t, ex2Y 10 t]) = ex2Loxodrome 10 := by
      funext t; rw [ex2Loxodrome]
    rw [hcurve, ex2_g11, ex2_g12, ex2_g22] at hnorm
    have hid : (ex2Y 10 τ * Real.cosh τ) ^ 2 +
        2 * 0 * (ex2Y 10 τ * (Real.cosh 10 / Real.sinh 10) * Real.cosh τ) +
        (-1) * (ex2Y 10 τ * (Real.cosh 10 / Real.sinh 10) * Real.cosh τ) ^ 2 =
        -(ex2Y 10 τ * Real.cosh τ / Real.sinh 10) ^ 2 := by
      calc (ex2Y 10 τ * Real.cosh τ) ^ 2 +
              2 * 0 * (ex2Y 10 τ * (Real.cosh 10 / Real.sinh 10) * Real.cosh τ) +
              (-1) * (ex2Y 10 τ * (Real.cosh 10 / Real.sinh 10) * Real.cosh τ) ^ 2
          = (ex2Y 10 τ * Real.cosh τ) ^ 2 * (1 - (Real.cosh 10 / Real.sinh 10) ^ 2) := by ring
        _ = (ex2Y 10 τ * Real.cosh τ) ^ 2 * (-(1 / Real.sinh 10) ^ 2) := by rw [hcot]
        _ = -(ex2Y 10 τ * Real.cosh τ / Real.sinh 10) ^ 2 := by ring
    have hnn : 0 ≤ ex2Y 10 τ * Real.cosh τ / Real.sinh 10 := by
      rw [ex2Y_apply]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos τ).le) hs10.le
    dsimp only
    rw [hnorm, hid, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnn]
  have hderiv : ∀ τ ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt F (f τ) τ := by
    intro τ _
    have hF := (ex2_hasDerivAt_y (x := τ) hs10.ne').div_const (Real.cosh 10)
    convert hF using 1
    dsimp only [f]
    field_simp [hc10.ne', hs10.ne']
  have hcont : Continuous f := by
    dsimp only [f]
    rw [ex2Y_def]
    exact ((Real.continuous_exp.comp (Real.continuous_sinh.const_mul _)).mul
      Real.continuous_cosh).div_const _
  rw [arcLength_def, intervalIntegral.integral_congr hintegrand,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-2) 2)]
  dsimp only [F]
  ring

/-- Certified numerical enclosure for the arc length of Example 2 (paper reports `0.00341117`). -/
theorem ex2_arcLength_approx :
    arcLength (ex2Loxodrome 10) (-2) 2 ∈ Set.Ioo (0.00340 : ℝ) 0.00342 := by
  rw [ex2_arcLength]
  obtain ⟨hy2_lo, hy2_hi⟩ := ex2Y_two_bounds
  obtain ⟨hym_lo, hym_hi⟩ := ex2Y_neg_two_bounds
  obtain ⟨hc_lo, hc_hi⟩ := cosh_ten_bounds
  have hc_pos : 0 < Real.cosh 10 := Real.cosh_pos 10
  rw [Set.mem_Ioo, lt_div_iff₀ hc_pos, div_lt_iff₀ hc_pos]
  exact ⟨by linarith, by linarith⟩

end Example2

/-! ### 4. Example 3 (Eq. `(36)`) -/

section Example3

/-- Parametrization `(36)` of the timelike Type-I circular cylinder in Example 3:
`a = 1`, `b = 0`, `α(y) = (0, 0, y)`. -/
def ex3Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeISurface (fun _ ↦ 0) id 1 0 p

lemma ex3Surface_def :
    ex3Surface = fun p ↦ ![Real.cos (p 0), Real.sin (p 0), p 1] := by
  funext p
  simp [ex3Surface]

@[simp]
lemma ex3Surface_apply (p : Fin 2 → ℝ) :
    ex3Surface p = ![Real.cos (p 0), Real.sin (p 0), p 1] := by
  simp [ex3Surface]

/-- **Equation `(36)`:** coordinate expression `Ω(x, y)` for Example 3. -/
theorem ex3Surface_eq (x y : ℝ) :
    ex3Surface ![x, y] = ![Real.cos x, Real.sin x, y] := by
  simp

private lemma ex3_g11 (x y : ℝ) : g11 ex3Surface x y = 1 := by
  rw [show ex3Surface = typeISurface (fun _ ↦ 0) id 1 0 from rfl, typeI_g11_b_zero]
  norm_num

private lemma ex3_g12 (x y : ℝ) : g12 ex3Surface x y = 0 := by
  rw [show ex3Surface = typeISurface (fun _ ↦ 0) id 1 0 from rfl, typeI_g12_b_zero]

private lemma ex3_g22 (x y : ℝ) : g22 ex3Surface x y = -1 := by
  rw [show ex3Surface = typeISurface (fun _ ↦ 0) id 1 0 from rfl,
    typeI_g22 (hasDerivAt_const y 0) (hasDerivAt_id y)]
  norm_num

private lemma ex3_surfaceDet (x y : ℝ) : surfaceDet ex3Surface x y = -1 := by
  rw [surfaceDet_def, ex3_g11, ex3_g12, ex3_g22]
  norm_num

/-- Causal character of Example 3: `ex3Surface` is everywhere timelike with spacelike
meridians. -/
theorem ex3_causal (x y : ℝ) :
    IsTimelikeSurfaceAt ex3Surface x y ∧ IsSpacelikeMeridianAt ex3Surface x y := by
  have ha : (1 : ℝ) + 0 ≠ 0 := by norm_num
  have hfg : (0 : ℝ) ^ 2 < 1 ^ 2 := by norm_num
  have htim := typeI_timelike_b_zero (f := fun _ ↦ 0) (g := id) (a := 1) (x := x)
    (hasDerivAt_const y 0) (hasDerivAt_id y) ha hfg
  have hmer := typeI_meridian_spacelike_b_zero (f := fun _ ↦ 0) (g := id) (a := 1) (x := x)
    (y₀ := y) ha
  exact ⟨htim.1, hmer.1⟩

/-- Loxodrome height function `y(x) = x * (coth θ)` solving `(8)` in Example 3. -/
def ex3Y (θ x : ℝ) : ℝ := x * (Real.cosh θ / Real.sinh θ)

lemma ex3Y_def : ex3Y = fun θ x ↦ x * (Real.cosh θ / Real.sinh θ) := by
  funext θ x
  rw [ex3Y]

@[simp]
lemma ex3Y_apply (θ x : ℝ) : ex3Y θ x = x * (Real.cosh θ / Real.sinh θ) := by
  rw [ex3Y]

/-- Loxodrome curve on the cylinder `(36)` of Example 3. -/
def ex3Loxodrome (θ x : ℝ) : Fin 3 → ℝ := ex3Surface ![x, ex3Y θ x]

lemma ex3Loxodrome_def : ex3Loxodrome = fun θ x ↦ ex3Surface ![x, ex3Y θ x] := by
  funext θ x
  rw [ex3Loxodrome]

/-- Coordinate expression for the Example 3 loxodrome. -/
theorem ex3Loxodrome_eq (θ x : ℝ) :
    ex3Loxodrome θ x = ![Real.cos x, Real.sin x, x * (Real.cosh θ / Real.sinh θ)] := by
  simp [ex3Loxodrome]

/-- Derivative of `ex3Y θ`. -/
theorem ex3_hasDerivAt_y {θ x : ℝ} :
    HasDerivAt (ex3Y θ) (Real.cosh θ / Real.sinh θ) x := by
  rw [ex3Y_def]
  simpa using (hasDerivAt_id' x).mul_const (Real.cosh θ / Real.sinh θ)

/-- For `θ = 10` and all `x : ℝ`, `ex3Y 10` is a timelike loxodrome (`q = -1`) with spacelike
meridian (`r = 1`) on the timelike surface `ex3Surface` (`p = -1`). In particular,
`¬ IsSpacelikeVec minkowski3Bilin (deriv (ex3Loxodrome 10) x)`, confirming line 844 against the
line 846 prose typo. -/
theorem ex3_isLoxodrome (x : ℝ) :
    IsLoxodromeAt ex3Surface (ex3Y 10) x (-1) (-1) 1 10 ∧
      ¬ IsSpacelikeVec minkowski3Bilin (deriv (ex3Loxodrome 10) x) := by
  have hs10 : 0 < Real.sinh 10 := Real.sinh_pos_iff.mpr (by norm_num)
  have hΩ : DifferentiableAt ℝ ex3Surface ![x, ex3Y 10 x] :=
    typeISurface_differentiableAt (differentiableAt_const 0) differentiableAt_id
  have hy := ex3_hasDerivAt_y (θ := 10) (x := x)
  have hA : loxodromeA (-1) (-1) 1 10 = Real.cosh 10 := loxodromeA_neg_one_neg (by norm_num) 10
  have hrad : (-1 : ℝ) * 1 - (-1) * loxodromeA (-1) (-1) 1 10 ^ 2 = Real.sinh 10 ^ 2 := by
    rw [hA]
    linear_combination Real.cosh_sq_sub_sinh_sq 10
  have hlox : IsLoxodromeAt ex3Surface (ex3Y 10) x (-1) (-1) 1 10 := by
    refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hΩ hy
      (ex3_g12 x (ex3Y 10 x)) ?_ ?_ (by norm_num) (fun _ _ ↦ hs10.le) ?_ ?_
    · rw [ex3_surfaceDet]; norm_num
    · rw [ex3_g11]; norm_num
    · rw [hrad]; exact pow_ne_zero 2 hs10.ne'
    · rw [ex3_g11, ex3_g22, hrad, hA]
      field_simp [hs10.ne']
  refine ⟨hlox, ?_⟩
  have hcur_neg :
      minkowski3Inner (deriv (ex3Loxodrome 10) x) (deriv (ex3Loxodrome 10) x) < 0 := by
    have hq := ((isLoxodromeAt_iff _ _ _ _ _ _ _).mp hlox).2.2.1
    change 0 < (-1 : ℝ) * minkowski3Inner (deriv (ex3Loxodrome 10) x)
      (deriv (ex3Loxodrome 10) x) at hq
    linarith
  rw [isSpacelikeVec_minkowski3_iff]
  exact not_lt.mpr hcur_neg.le

/-- Height range in Example 3: `ex3Y 10` maps `(-π, π)` onto `(ex3Y 10 (-π), ex3Y 10 π)`. -/
theorem ex3_range :
    (ex3Y 10) '' Set.Ioo (-Real.pi) Real.pi = Set.Ioo (ex3Y 10 (-Real.pi)) (ex3Y 10 Real.pi) := by
  have hc_pos : 0 < Real.cosh 10 / Real.sinh 10 :=
    div_pos (Real.cosh_pos 10) (Real.sinh_pos_iff.mpr (by norm_num))
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mul_lt_mul_of_pos_right hx.1 hc_pos, mul_lt_mul_of_pos_right hx.2 hc_pos⟩
  · intro hy
    refine ⟨y / (Real.cosh 10 / Real.sinh 10), ?_, ?_⟩
    · rw [Set.mem_Ioo, lt_div_iff₀ hc_pos, div_lt_iff₀ hc_pos]
      exact ⟨hy.1, hy.2⟩
    · rw [ex3Y_apply, div_mul_cancel₀ _ hc_pos.ne']

/-- Certified numerical bounds for `ex3Y 10 Real.pi`. -/
theorem ex3Y_pi_bounds : ex3Y 10 Real.pi ∈ Set.Ioo (3.141 : ℝ) 3.142 := by
  rw [ex3Y_apply]
  obtain ⟨hcoth_lo, hcoth_hi⟩ := coth_ten_bounds
  have hlo : (3.141 : ℝ) < Real.pi * (Real.cosh 10 / Real.sinh 10) := by
    calc (3.141 : ℝ) < 3.141592 * 1 := by norm_num
      _ < Real.pi * (Real.cosh 10 / Real.sinh 10) :=
        mul_lt_mul Real.pi_gt_d6 hcoth_lo.le (by norm_num) (by linarith [Real.pi_gt_d6])
  have hhi : Real.pi * (Real.cosh 10 / Real.sinh 10) < 3.142 := by
    calc Real.pi * (Real.cosh 10 / Real.sinh 10)
        < 3.141593 * 1.0000001 :=
          mul_lt_mul Real.pi_lt_d6 hcoth_hi.le (by linarith) (by norm_num)
      _ < 3.142 := by norm_num
  exact ⟨hlo, hhi⟩

/-- Certified numerical bounds for `ex3Y 10 (-Real.pi)`. -/
theorem ex3Y_neg_pi_bounds : ex3Y 10 (-Real.pi) ∈ Set.Ioo (-3.142 : ℝ) (-3.141) := by
  have hneg : ex3Y 10 (-Real.pi) = -ex3Y 10 Real.pi := by
    rw [ex3Y_apply, ex3Y_apply, neg_mul]
  obtain ⟨hlo, hhi⟩ := ex3Y_pi_bounds
  rw [hneg, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Exact arc length of the Example 3 loxodrome for `θ = 10` on `[-π, π]`. -/
theorem ex3_arcLength :
    arcLength (ex3Loxodrome 10) (-Real.pi) Real.pi = 2 * Real.pi / Real.sinh 10 := by
  have hs10 : 0 < Real.sinh 10 := Real.sinh_pos_iff.mpr (by norm_num)
  have hcongr : Set.EqOn (fun τ ↦ minkowski3Norm (deriv (ex3Loxodrome 10) τ))
      (fun _ ↦ (1 : ℝ) / Real.sinh 10) (Set.uIcc (-Real.pi) Real.pi) := by
    intro τ _
    have hΩ : DifferentiableAt ℝ ex3Surface ![τ, ex3Y 10 τ] :=
      typeISurface_differentiableAt (differentiableAt_const 0) differentiableAt_id
    have hy := ex3_hasDerivAt_y (θ := 10) (x := τ)
    have hnorm := minkowski3Norm_deriv_surface_curve hΩ hy
    have hcurve : (fun t ↦ ex3Surface ![t, ex3Y 10 t]) = ex3Loxodrome 10 := by
      funext t; rw [ex3Loxodrome]
    rw [hcurve, ex3_g11, ex3_g12, ex3_g22] at hnorm
    have hid : 1 + 2 * 0 * (Real.cosh 10 / Real.sinh 10) +
        (-1) * (Real.cosh 10 / Real.sinh 10) ^ 2 = -(1 / Real.sinh 10) ^ 2 := by
      have hch := Real.cosh_sq_sub_sinh_sq 10
      field_simp [hs10.ne']
      linarith
    have hnn : 0 ≤ (1 : ℝ) / Real.sinh 10 := div_nonneg zero_le_one hs10.le
    dsimp only
    rw [hnorm, hid, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hnn]
  rw [arcLength_def, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- Certified numerical enclosure for the arc length of Example 3
(paper reports `0.000570512`). -/
theorem ex3_arcLength_approx :
    arcLength (ex3Loxodrome 10) (-Real.pi) Real.pi ∈ Set.Ioo (0.000570 : ℝ) 0.000571 := by
  rw [ex3_arcLength]
  obtain ⟨hs_lo, hs_hi⟩ := sinh_ten_bounds
  have hs_pos : 0 < Real.sinh 10 := Real.sinh_pos_iff.mpr (by norm_num)
  rw [Set.mem_Ioo, lt_div_iff₀ hs_pos, div_lt_iff₀ hs_pos]
  exact ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

end Example3

end Papers.arxiv_2111_11147
