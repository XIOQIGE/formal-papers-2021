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

public import Papers.arxiv_2111_11147.TypeTwo
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Visualizations and Examples for Type-II Twisted Surfaces (`arXiv:2111.11147`, §4, Examples 4–5)

Formalizes Section 4, Examples 4–5 (`(37)`–`(38)`) of Kazan–Altın on explicit loxodromes on
Type-II twisted surfaces in Lorentz-Minkowski 3-space $E_1^3$, verifying their parametrizations,
causal characters, `IsLoxodromeAt` differential equations, exact parameter ranges with numerical
bounds, exact arc lengths with numerical approximations, and a counterexample refuting the printed
negative lower range endpoint in Example 5.

## Main declarations

- **Example 4 (`(37)`):** `ex4Surface`, `ex4Surface_eq`, `ex4_causal`, `ex4Y`, `ex4Loxodrome`,
  `ex4_hasDerivAt_y`, `ex4_isLoxodrome`, `ex4_range`, `ex4_range_approx`, `ex4_arcLength`,
  `ex4_arcLength_approx`.
- **Example 5 (`(38)`):** `ex5Surface`, `ex5Surface_eq`, `ex5_g11`, `ex5_g12`, `ex5_g22`,
  `ex5_causal`, `ex5Y`, `ex5Loxodrome`, `ex5_pos`, `ex5_hasDerivAt_y`, `ex5_isLoxodrome`,
  `ex5_range`, `ex5_range_approx`, `ex5_range_erratum`, `ex5_arcLength`, `ex5_arcLength_approx`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Section 4, Example 4 / eq. `(37)` (lines 859–871) and Example 5 / eq. `(38)` (lines 873–884).

## Formalization Notes (documented and corrected here)

- In Example 5 (line 880), the lower endpoint of the range of `y` on `(-0.2, 0.2)` is printed as
  `-0.139407`; since `ex5Y` is an exponential (`ex5_pos : ∀ θ x, 0 < ex5Y θ x`), the true lower
  endpoint is `+0.139407... ∈ (0.135, 0.145)` (`ex5_range_erratum`).
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

/-! ### Numerical and Topological Helpers -/

/-- Image of an open interval `(a, b)` under a function that is continuous and strictly monotone
on `[a, b]`. -/
lemma image_Ioo_of_continuousOn_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b)) :
    f '' Set.Ioo a b = Set.Ioo (f a) (f b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hmono ⟨le_rfl, hab.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1,
      hmono (Set.Ioo_subset_Icc_self hx) ⟨hab.le, le_rfl⟩ hx.2⟩
  · intro hy
    exact intermediate_value_Ioo hab.le hcont hy

/-- Degree-7 Taylor polynomial remainder bound for `Real.exp x` on `|x| ≤ 1`. -/
lemma exp_approx8 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
      x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040)| ≤ |x| ^ 8 / 35840 := by
  have h := Real.exp_bound hx (n := 8) (by positivity)
  have hsum : ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
        x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    ring
  have hconst : ((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℝ) * ((8 : ℕ) : ℝ)) = 1 / 35840 := by
    norm_num [Nat.factorial]
  rw [hsum] at h
  linarith [show |x| ^ 8 * (↑(Nat.succ 8) / (↑(Nat.factorial 8) * ↑(8 : ℕ))) = |x| ^ 8 / 35840 by
    rw [hconst]; ring]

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

/-- Lower bound on `Real.exp (1 + r)` from a lower bound on `Real.exp r`. -/
lemma exp_one_add_gt {r a : ℝ} (ha : a < Real.exp r) :
    2.7182818283 * a < Real.exp (1 + r) := by
  rw [Real.exp_add]
  have h1 : 2.7182818283 * a < 2.7182818283 * Real.exp r := by linarith
  have h2 : 2.7182818283 * Real.exp r < Real.exp 1 * Real.exp r :=
    mul_lt_mul_of_pos_right Real.exp_one_gt_d9 (Real.exp_pos r)
  exact h1.trans h2

/-- Upper bound on `Real.exp (1 + r)` from an upper bound on `Real.exp r`. -/
lemma exp_one_add_lt {r b : ℝ} (hb : Real.exp r < b) :
    Real.exp (1 + r) < 2.7182818286 * b := by
  rw [Real.exp_add]
  have h1 : Real.exp 1 * Real.exp r < 2.7182818286 * Real.exp r :=
    mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (Real.exp_pos r)
  have h2 : 2.7182818286 * Real.exp r < 2.7182818286 * b := by linarith
  exact h1.trans h2

/-- Lower bound on `Real.exp (-1 + r)` from a lower bound on `Real.exp r`. -/
lemma exp_neg_one_add_gt {r a : ℝ} (ha : a < Real.exp r) :
    0.36787944116 * a < Real.exp (-1 + r) := by
  rw [Real.exp_add]
  have h1 : 0.36787944116 * a < 0.36787944116 * Real.exp r := by linarith
  have h2 : 0.36787944116 * Real.exp r < Real.exp (-1) * Real.exp r :=
    mul_lt_mul_of_pos_right Real.exp_neg_one_gt_d9 (Real.exp_pos r)
  exact h1.trans h2

/-- Upper bound on `Real.exp (-1 + r)` from an upper bound on `Real.exp r`. -/
lemma exp_neg_one_add_lt {r b : ℝ} (hb : Real.exp r < b) :
    Real.exp (-1 + r) < 0.3678794412 * b := by
  rw [Real.exp_add]
  have h1 : Real.exp (-1) * Real.exp r < 0.3678794412 * Real.exp r :=
    mul_lt_mul_of_pos_right Real.exp_neg_one_lt_d9 (Real.exp_pos r)
  have h2 : 0.3678794412 * Real.exp r < 0.3678794412 * b := by linarith
  exact h1.trans h2

private lemma exp_two_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]

private lemma exp_neg_two_eq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
  rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add, sq]

/-! ### 1. Example 4: Timelike Type-II Twisted Surface with `b = 0` -/

section Example4

/-- Type-II twisted surface parametrization with profile `(0, 0, sinh y)` and parameters
`a = 1`, `b = 0`. -/
def ex4Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeIISurface (fun _ ↦ 0) Real.sinh 1 0 p

/-- Definitional equality for `ex4Surface`. -/
lemma ex4Surface_def : ex4Surface = typeIISurface (fun _ ↦ 0) Real.sinh 1 0 := by
  funext p; rw [ex4Surface]

/-- Pointwise evaluation of `ex4Surface`. -/
@[simp]
lemma ex4Surface_apply (p : Fin 2 → ℝ) :
    ex4Surface p = typeIISurface (fun _ ↦ 0) Real.sinh 1 0 p := by
  rw [ex4Surface]

/-- Explicit coordinate formula for `ex4Surface`. -/
theorem ex4Surface_eq (x y : ℝ) :
    ex4Surface ![x, y] =
      ![0, (1 + Real.sinh y) * Real.sinh x, (1 + Real.sinh y) * Real.cosh x] := by
  simp only [ex4Surface_apply, typeIISurface_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, Real.sinh_zero, Real.cosh_zero, add_zero, mul_zero, mul_one]

/-- Away from the pinch locus `1 + sinh y = 0`, `ex4Surface` is timelike and its meridian is
spacelike. -/
theorem ex4_causal {x y : ℝ} (hy : 1 + Real.sinh y ≠ 0) :
    IsTimelikeSurfaceAt ex4Surface x y ∧ IsSpacelikeMeridianAt ex4Surface x y := by
  rw [ex4Surface_def]
  have hfg : (0 : ℝ) ^ 2 < Real.cosh y ^ 2 := by
    simpa using sq_pos_of_pos (Real.cosh_pos y)
  exact ⟨(typeII_timelike_b_zero (hasDerivAt_const y 0) (Real.hasDerivAt_sinh y) hy hfg).1,
    (typeII_meridian_spacelike_b_zero hy).1⟩

/-- Loxodrome parameter curve `y(x) = arsinh (exp (x * tanh θ) - 1)` on `ex4Surface`. -/
def ex4Y (θ x : ℝ) : ℝ :=
  Real.arsinh (Real.exp (x * Real.tanh θ) - 1)

/-- Definitional equality for `ex4Y`. -/
lemma ex4Y_def : ex4Y = fun θ x ↦ Real.arsinh (Real.exp (x * Real.tanh θ) - 1) := by
  funext θ x; rw [ex4Y]

/-- Pointwise evaluation of `ex4Y`. -/
@[simp]
lemma ex4Y_apply (θ x : ℝ) : ex4Y θ x = Real.arsinh (Real.exp (x * Real.tanh θ) - 1) := by
  rw [ex4Y]

/-- Loxodrome space curve `x ↦ ex4Surface ![x, ex4Y θ x]` in `E_1^3`. -/
def ex4Loxodrome (θ x : ℝ) : Fin 3 → ℝ :=
  ex4Surface ![x, ex4Y θ x]

/-- Definitional equality for `ex4Loxodrome`. -/
lemma ex4Loxodrome_def : ex4Loxodrome = fun θ x ↦ ex4Surface ![x, ex4Y θ x] := by
  funext θ x; rw [ex4Loxodrome]

/-- Pointwise evaluation of `ex4Loxodrome`. -/
@[simp]
lemma ex4Loxodrome_apply (θ x : ℝ) : ex4Loxodrome θ x = ex4Surface ![x, ex4Y θ x] := by
  rw [ex4Loxodrome]

private lemma ex4_one_add_sinh (θ x : ℝ) :
    1 + Real.sinh (ex4Y θ x) = Real.exp (x * Real.tanh θ) := by
  rw [ex4Y_apply, Real.sinh_arsinh]
  ring

/-- Derivative of `ex4Y θ` at `x`: `y'(x) = (1 + sinh y(x)) / cosh y(x) * tanh θ`. -/
theorem ex4_hasDerivAt_y (θ x : ℝ) :
    HasDerivAt (ex4Y θ) ((1 + Real.sinh (ex4Y θ x)) / Real.cosh (ex4Y θ x) * Real.tanh θ) x := by
  have hx : HasDerivAt (fun t ↦ t * Real.tanh θ) (Real.tanh θ) x := by
    simpa using (hasDerivAt_id' x).mul_const (Real.tanh θ)
  have hu : HasDerivAt (fun t ↦ Real.exp (t * Real.tanh θ) - 1)
      (Real.exp (x * Real.tanh θ) * Real.tanh θ) x := by
    simpa using (hx.exp).sub_const 1
  have hcomp : HasDerivAt (ex4Y θ)
      ((Real.sqrt (1 + (Real.exp (x * Real.tanh θ) - 1) ^ 2))⁻¹ *
        (Real.exp (x * Real.tanh θ) * Real.tanh θ)) x := by
    simpa [ex4Y_def] using hu.arsinh
  refine hcomp.congr_deriv ?_
  have hcosh : Real.cosh (ex4Y θ x) = Real.sqrt (1 + (Real.exp (x * Real.tanh θ) - 1) ^ 2) := by
    rw [ex4Y_apply, Real.cosh_arsinh]
  rw [← hcosh, ex4_one_add_sinh]
  ring

/-- The curve `ex4Loxodrome 5` is a spacelike loxodrome with spacelike meridian on the timelike
surface `ex4Surface` at Lorentzian angle `5`. -/
theorem ex4_isLoxodrome (x : ℝ) :
    IsLoxodromeAt ex4Surface (ex4Y 5) x (-1) 1 1 5 := by
  rw [ex4Surface_def]
  have hΩ : DifferentiableAt ℝ (typeIISurface (fun _ ↦ 0) Real.sinh 1 0) ![x, ex4Y 5 x] :=
    typeIISurface_differentiableAt (differentiableAt_const _) (Real.differentiable_sinh _)
  have hy := ex4_hasDerivAt_y 5 x
  have hg12 : g12 (typeIISurface (fun _ ↦ 0) Real.sinh 1 0) x (ex4Y 5 x) = 0 :=
    typeII_g12_b_zero _ _ _ _ _
  have h1s : 1 + Real.sinh (ex4Y 5 x) ≠ 0 := by
    rw [ex4_one_add_sinh]; exact (Real.exp_pos _).ne'
  have hcosh_y : 0 < Real.cosh (ex4Y 5 x) := Real.cosh_pos _
  have hcosh_5 : 0 < Real.cosh 5 := Real.cosh_pos _
  have hdet : 0 < (-1 : ℝ) * surfaceDet (typeIISurface (fun _ ↦ 0) Real.sinh 1 0) x (ex4Y 5 x) := by
    rw [typeII_surfaceDet_b_zero (hasDerivAt_const (ex4Y 5 x) 0) (Real.hasDerivAt_sinh (ex4Y 5 x))]
    nlinarith [sq_pos_of_ne_zero h1s, sq_pos_of_pos hcosh_y]
  have hmer : 0 < (1 : ℝ) * g11 (typeIISurface (fun _ ↦ 0) Real.sinh 1 0) x (ex4Y 5 x) := by
    rw [typeII_g11_b_zero]; simpa using sq_pos_of_ne_zero h1s
  have hA_den : (1 : ℝ) * 1 - (-1) * loxodromeA (-1) 1 1 5 ^ 2 ≠ 0 := by
    rw [loxodromeA_neg_one_pos (by norm_num)]
    have hch : (1 : ℝ) * 1 - (-1) * Real.sinh 5 ^ 2 = Real.cosh 5 ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq 5]
    rw [hch]; exact pow_ne_zero 2 hcosh_5.ne'
  refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy hg12 hdet hmer
    (by norm_num) (by norm_num) hA_den ?_
  rw [typeII_g11_b_zero, typeII_g22 (a := 1) (b := 0) (x := x)
    (hasDerivAt_const (ex4Y 5 x) 0) (Real.hasDerivAt_sinh (ex4Y 5 x)),
    loxodromeA_neg_one_pos (by norm_num)]
  have hch5 : (1 : ℝ) * 1 - (-1) * Real.sinh 5 ^ 2 = Real.cosh 5 ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq 5]
  rw [hch5, Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_y.ne', hcosh_5.ne']
  ring

private lemma ex4_tanh5_bounds : Real.tanh 5 ∈ Set.Ioo (0.9999 : ℝ) 1 := by
  have hexp1 : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp10 : 20000 < Real.exp 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ hexp1 (by norm_num) (by positivity))
  have hexp5 : 0 < Real.exp 5 := Real.exp_pos 5
  have htanh_eq : Real.tanh 5 = 1 - 2 / (Real.exp 10 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      show (10 : ℝ) = 5 + 5 by norm_num, Real.exp_add]
    field_simp [hexp5.ne']; ring
  rw [Set.mem_Ioo, htanh_eq]
  refine ⟨?_, ?_⟩
  · have hdiv : 2 / (Real.exp 10 + 1) < 2 / (20000 + 1) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith
  · linarith [div_pos (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.exp_pos 10] : (0 : ℝ) < Real.exp 10 + 1)]

private lemma ex4_exp_tanh5_bounds :
    Real.exp (Real.tanh 5) ∈ Set.Ioo (2.718 : ℝ) 2.718282 ∧
      Real.exp (-Real.tanh 5) ∈ Set.Ioo (0.367879 : ℝ) 0.36792 := by
  obtain ⟨hth_lo, hth_hi⟩ := ex4_tanh5_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : Real.exp 0.9999 < Real.exp (Real.tanh 5) := Real.exp_strictMono hth_lo
    have h2 : Real.exp 0.9999 = Real.exp 1 * Real.exp (-0.0001) := by
      rw [← Real.exp_add]; norm_num
    have h3 : 0.9999 < Real.exp (-0.0001) := by
      linarith [Real.add_one_lt_exp (x := -0.0001) (by norm_num)]
    nlinarith [Real.exp_one_gt_d9]
  · exact lt_trans (Real.exp_strictMono hth_hi) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  · exact lt_trans (lt_trans (by norm_num) Real.exp_neg_one_gt_d9)
      (Real.exp_strictMono (by linarith))
  · have h1 : Real.exp (-Real.tanh 5) < Real.exp (-0.9999) := Real.exp_strictMono (by linarith)
    have h2 : Real.exp (-0.9999) = Real.exp (-1) * Real.exp 0.0001 := by
      rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 0.0001 < 1.00011 :=
      lt_trans (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)) (by norm_num)
    nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1)]

/-- Exact range of `ex4Y 5` on `Set.Ioo (-1) 1`. -/
theorem ex4_range : (ex4Y 5) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (ex4Y 5 (-1)) (ex4Y 5 1) := by
  have hth : 0 < Real.tanh 5 := lt_trans (by norm_num) ex4_tanh5_bounds.1
  have hcont : Continuous (ex4Y 5) :=
    Real.continuous_arsinh.comp
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const)
  have hmono : StrictMono (ex4Y 5) := fun a b hab ↦
    Real.arsinh_strictMono (sub_lt_sub_right
      (Real.exp_strictMono (mul_lt_mul_of_pos_right hab hth)) 1)
  exact image_Ioo_of_continuousOn_strictMonoOn (by norm_num)
    hcont.continuousOn (hmono.strictMonoOn _)

/-- Numerical bounds on the endpoints of the range of `ex4Y 5` on `(-1, 1)`. -/
theorem ex4_range_approx :
    ex4Y 5 (-1) ∈ Set.Ioo (-0.597 : ℝ) (-0.595) ∧
      ex4Y 5 1 ∈ Set.Ioo (1.309 : ℝ) 1.311 := by
  obtain ⟨⟨ht1_lo, ht1_hi⟩, ⟨htn1_lo, htn1_hi⟩⟩ := ex4_exp_tanh5_bounds
  have hsinh_m597 : Real.sinh (-0.597) < -0.633 := by
    have h1 : 1.8166 < Real.exp 0.597 := lt_exp_of_approx8 (by norm_num) (by norm_num)
    have h2 : Real.exp (-0.597) < 0.5505 := exp_lt_of_approx8 (by norm_num) (by norm_num)
    rw [Real.sinh_neg, Real.sinh_eq]; linarith
  have hsinh_m595 : -0.631 < Real.sinh (-0.595) := by
    have h1 : Real.exp 0.595 < 1.8132 := exp_lt_of_approx8 (by norm_num) (by norm_num)
    have h2 : 0.5515 < Real.exp (-0.595) := lt_exp_of_approx8 (by norm_num) (by norm_num)
    rw [Real.sinh_neg, Real.sinh_eq]; linarith
  have hsinh_1309 : Real.sinh 1.309 < 1.7165 := by
    have ha := exp_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.309)
      (b := 1.3621))
    have hb := exp_neg_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := -0.309)
      (a := 0.7341))
    rw [show (1 : ℝ) + 0.309 = 1.309 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.309 = -1.309 by norm_num] at hb
    rw [Real.sinh_eq]; linarith
  have hsinh_1311 : 1.720 < Real.sinh 1.311 := by
    have ha := exp_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.311)
      (a := 1.3647))
    have hb := exp_neg_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := -0.311)
      (b := 0.7328))
    rw [show (1 : ℝ) + 0.311 = 1.311 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.311 = -1.311 by norm_num] at hb
    rw [Real.sinh_eq]; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    rw [← Real.sinh_lt_sinh, ex4Y_apply, Real.sinh_arsinh] <;>
    [rw [neg_one_mul]; rw [neg_one_mul]; rw [one_mul]; rw [one_mul]] <;>
    linarith

/-- Exact arc length of `ex4Loxodrome 5` on `[-1, 1]`. -/
theorem ex4_arcLength :
    arcLength (ex4Loxodrome 5) (-1) 1 =
      (Real.exp (Real.tanh 5) - Real.exp (-Real.tanh 5)) / (Real.tanh 5 * Real.cosh 5) := by
  rw [arcLength_def]
  have hnorm : ∀ τ : ℝ,
      minkowski3Norm (deriv (ex4Loxodrome 5) τ) = Real.exp (τ * Real.tanh 5) / Real.cosh 5 := by
    intro τ
    have hfun : (fun t ↦ ex4Loxodrome 5 t) =
        fun t ↦ typeIISurface (fun _ ↦ 0) Real.sinh 1 0 ![t, ex4Y 5 t] := by
      ext t; simp [ex4Loxodrome_apply, ex4Surface_apply]
    have hΩ : DifferentiableAt ℝ (typeIISurface (fun _ ↦ 0) Real.sinh 1 0) ![τ, ex4Y 5 τ] :=
      typeIISurface_differentiableAt (differentiableAt_const _) (Real.differentiable_sinh _)
    have hy := ex4_hasDerivAt_y 5 τ
    rw [show deriv (ex4Loxodrome 5) τ =
        deriv (fun t ↦ typeIISurface (fun _ ↦ 0) Real.sinh 1 0 ![t, ex4Y 5 t]) τ by congr 1]
    rw [minkowski3Norm_deriv_surface_curve hΩ hy, typeII_g11_b_zero, typeII_g12_b_zero,
      typeII_g22 (a := 1) (b := 0) (x := τ)
        (hasDerivAt_const (ex4Y 5 τ) 0) (Real.hasDerivAt_sinh (ex4Y 5 τ))]
    have hcosh_y : Real.cosh (ex4Y 5 τ) ≠ 0 := (Real.cosh_pos _).ne'
    have hcosh_5 : Real.cosh 5 ≠ 0 := (Real.cosh_pos _).ne'
    have h1th : 1 - Real.tanh 5 ^ 2 = 1 / Real.cosh 5 ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_5]
      linarith [Real.cosh_sq_sub_sinh_sq 5]
    have hsq_id : (1 + Real.sinh (ex4Y 5 τ)) ^ 2 +
        2 * 0 * ((1 + Real.sinh (ex4Y 5 τ)) / Real.cosh (ex4Y 5 τ) * Real.tanh 5) +
        (0 ^ 2 - Real.cosh (ex4Y 5 τ) ^ 2) *
          ((1 + Real.sinh (ex4Y 5 τ)) / Real.cosh (ex4Y 5 τ) * Real.tanh 5) ^ 2 =
        (Real.exp (τ * Real.tanh 5) / Real.cosh 5) ^ 2 := by
      calc (1 + Real.sinh (ex4Y 5 τ)) ^ 2 +
            2 * 0 * ((1 + Real.sinh (ex4Y 5 τ)) / Real.cosh (ex4Y 5 τ) * Real.tanh 5) +
            (0 ^ 2 - Real.cosh (ex4Y 5 τ) ^ 2) *
              ((1 + Real.sinh (ex4Y 5 τ)) / Real.cosh (ex4Y 5 τ) * Real.tanh 5) ^ 2
          = (1 + Real.sinh (ex4Y 5 τ)) ^ 2 * (1 - Real.tanh 5 ^ 2) := by
              field_simp [hcosh_y]
              ring
        _ = (1 + Real.sinh (ex4Y 5 τ)) ^ 2 * (1 / Real.cosh 5 ^ 2) := by rw [h1th]
        _ = (Real.exp (τ * Real.tanh 5) / Real.cosh 5) ^ 2 := by
              rw [ex4_one_add_sinh]
              ring
    rw [hsq_id, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (div_nonneg (Real.exp_pos _).le (Real.cosh_pos 5).le)]
  have hcongr : Set.EqOn (fun τ ↦ minkowski3Norm (deriv (ex4Loxodrome 5) τ))
      (fun τ ↦ Real.exp (τ * Real.tanh 5) / Real.cosh 5) (Set.uIcc (-1) 1) :=
    fun τ _ ↦ hnorm τ
  rw [intervalIntegral.integral_congr hcongr]
  have hth_ne : Real.tanh 5 ≠ 0 := (lt_trans (by norm_num) ex4_tanh5_bounds.1).ne'
  have hcosh_ne : Real.cosh 5 ≠ 0 := (Real.cosh_pos 5).ne'
  have hF : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp (t * Real.tanh 5) / (Real.tanh 5 * Real.cosh 5))
        (Real.exp (τ * Real.tanh 5) / Real.cosh 5) τ := by
    intro τ _
    have hx : HasDerivAt (fun t ↦ t * Real.tanh 5) (Real.tanh 5) τ := by
      simpa using (hasDerivAt_id' τ).mul_const (Real.tanh 5)
    convert (hx.exp).div_const (Real.tanh 5 * Real.cosh 5) using 1
    field_simp [hth_ne, hcosh_ne]
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (τ * Real.tanh 5) / Real.cosh 5)
      MeasureTheory.volume (-1) 1 :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const _).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring_nf

/-- Numerical approximation for the arc length of `ex4Loxodrome 5` on `[-1, 1]`. -/
theorem ex4_arcLength_approx :
    arcLength (ex4Loxodrome 5) (-1) 1 ∈ Set.Ioo (0.0316 : ℝ) 0.0318 := by
  rw [ex4_arcLength]
  obtain ⟨⟨ht1_lo, ht1_hi⟩, ⟨htn1_lo, htn1_hi⟩⟩ := ex4_exp_tanh5_bounds
  have hden_eq : Real.tanh 5 * Real.cosh 5 = Real.sinh 5 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos 5).ne']
  have hexp5_eq : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hexpn5_eq : Real.exp (-5) = Real.exp (-1) ^ 5 := by
    rw [show (-5 : ℝ) = (5 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
  have h5_lo : 148.413 < Real.exp 5 := by
    rw [hexp5_eq]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by positivity))
  have h5_hi : Real.exp 5 < 148.414 := by
    rw [hexp5_eq]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by positivity))
      (by norm_num)
  have hn5_lo : 0.0067 < Real.exp (-5) := by
    rw [hexpn5_eq]
    exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by positivity))
  have hn5_hi : Real.exp (-5) < 0.0068 := by
    rw [hexpn5_eq]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos (-1)).le (by positivity))
      (by norm_num)
  have hsh5_lo : 74.203 < Real.sinh 5 := by rw [Real.sinh_eq]; linarith
  have hsh5_hi : Real.sinh 5 < 74.204 := by rw [Real.sinh_eq]; linarith
  rw [hden_eq, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end Example4

/-! ### 2. Example 5: Timelike Type-II Twisted Surface with `b = 10` -/

section Example5

/-- Type-II twisted surface parametrization with profile `(y, 0, 0)` and parameters
`a = 0`, `b = 10`. -/
def ex5Surface (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  typeIISurface id (fun _ ↦ 0) 0 10 p

/-- Definitional equality for `ex5Surface`. -/
lemma ex5Surface_def : ex5Surface = typeIISurface id (fun _ ↦ 0) 0 10 := by
  funext p; rw [ex5Surface]

/-- Pointwise evaluation of `ex5Surface`. -/
@[simp]
lemma ex5Surface_apply (p : Fin 2 → ℝ) :
    ex5Surface p = typeIISurface id (fun _ ↦ 0) 0 10 p := by
  rw [ex5Surface]

/-- Explicit coordinate formula for `ex5Surface`. -/
theorem ex5Surface_eq (x y : ℝ) :
    ex5Surface ![x, y] =
      ![y * Real.cosh (10 * x), y * Real.sinh x * Real.sinh (10 * x),
        y * Real.cosh x * Real.sinh (10 * x)] := by
  simp only [ex5Surface_apply, typeIISurface_apply, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, add_zero, zero_add]
  ext i
  fin_cases i <;> simp <;> ring

/-- First fundamental form coefficient `g₁₁(x, y) = (sinh(10x)² - 100) y²` on `ex5Surface`. -/
theorem ex5_g11 (x y : ℝ) : g11 ex5Surface x y = (Real.sinh (10 * x) ^ 2 - 100) * y ^ 2 := by
  rw [ex5Surface_def, typeII_g11, typeIIS_apply]
  have hcosh2 : Real.cosh (2 * 10 * x) = 2 * Real.sinh (10 * x) ^ 2 + 1 := by
    rw [show 2 * 10 * x = 2 * (10 * x) by ring, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (10 * x)]
  rw [hcosh2]
  simp only [id_eq, mul_zero, zero_mul, add_zero]
  ring

/-- First fundamental form coefficient `g₁₂(x, y) = 0` on `ex5Surface`. -/
theorem ex5_g12 (x y : ℝ) : g12 ex5Surface x y = 0 := by
  rw [ex5Surface_def, typeII_g12 (a := 0) (b := 10) (x := x)
    (hasDerivAt_id y) (hasDerivAt_const y 0)]
  ring

/-- First fundamental form coefficient `g₂₂(x, y) = 1` on `ex5Surface`. -/
theorem ex5_g22 (x y : ℝ) : g22 ex5Surface x y = 1 := by
  rw [ex5Surface_def, typeII_g22 (a := 0) (b := 10) (x := x)
    (hasDerivAt_id y) (hasDerivAt_const y 0)]
  norm_num

private lemma sinh_10x_sq_lt_100 {x : ℝ} (hx : x ∈ Set.Icc (-0.2 : ℝ) 0.2) :
    Real.sinh (10 * x) ^ 2 < 100 := by
  have hexp2 : Real.exp 2 < 9 := by
    rw [exp_two_eq]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by positivity))
      (by norm_num)
  have hsinh2 : Real.sinh 2 < 10 := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-2)]
  have hbd : |Real.sinh (10 * x)| ≤ Real.sinh 2 := by
    rw [Real.abs_sinh]
    refine Real.sinh_strictMono.monotone (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hsq : Real.sinh (10 * x) ^ 2 ≤ Real.sinh 2 ^ 2 := by
    rw [← sq_abs (Real.sinh (10 * x))]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  nlinarith [Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 2)]

/-- For `x ∈ (-0.2, 0.2)` and `y ≠ 0`, `ex5Surface` is timelike and its meridian is timelike
(not spacelike). -/
theorem ex5_causal {x y : ℝ} (hx : x ∈ Set.Ioo (-0.2 : ℝ) 0.2) (hy : y ≠ 0) :
    IsTimelikeSurfaceAt ex5Surface x y ∧ IsTimelikeMeridianAt ex5Surface x y ∧
      ¬ IsSpacelikeMeridianAt ex5Surface x y := by
  have hsq : Real.sinh (10 * x) ^ 2 < 100 := sinh_10x_sq_lt_100 (Set.Ioo_subset_Icc_self hx)
  have hg11_neg : g11 ex5Surface x y < 0 := by
    rw [ex5_g11]; nlinarith [sq_pos_of_ne_zero hy]
  have hdet_neg : surfaceDet ex5Surface x y < 0 := by
    rw [surfaceDet_def, ex5_g12, ex5_g22]; linarith
  refine ⟨isTimelikeSurfaceAt_of_surfaceDet_neg hdet_neg,
    (isTimelikeMeridianAt_iff _ _ _).mpr hg11_neg, ?_⟩
  rw [isSpacelikeMeridianAt_iff]
  exact not_lt.mpr hg11_neg.le

private def ex5Integrand (θ t : ℝ) : ℝ :=
  Real.sqrt (100 - Real.sinh (10 * t) ^ 2) * Real.tanh θ

private lemma continuous_ex5Integrand (θ : ℝ) : Continuous (ex5Integrand θ) := by
  unfold ex5Integrand
  refine Continuous.mul (Continuous.sqrt ?_) continuous_const
  exact continuous_const.sub
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)

/-- Loxodrome parameter curve `y(x) = exp (∫ t in 0..x, √(100 - sinh(10t)²) tanh θ)` on
`ex5Surface`. -/
def ex5Y (θ x : ℝ) : ℝ :=
  Real.exp (∫ t in (0 : ℝ)..x, Real.sqrt (100 - Real.sinh (10 * t) ^ 2) * Real.tanh θ)

/-- Definitional equality for `ex5Y`. -/
lemma ex5Y_def :
    ex5Y = fun θ x ↦
      Real.exp (∫ t in (0 : ℝ)..x, Real.sqrt (100 - Real.sinh (10 * t) ^ 2) * Real.tanh θ) := by
  funext θ x; rw [ex5Y]

/-- Pointwise evaluation of `ex5Y`. -/
@[simp]
lemma ex5Y_apply (θ x : ℝ) :
    ex5Y θ x =
      Real.exp (∫ t in (0 : ℝ)..x, Real.sqrt (100 - Real.sinh (10 * t) ^ 2) * Real.tanh θ) := by
  rw [ex5Y]

/-- Loxodrome space curve `x ↦ ex5Surface ![x, ex5Y θ x]` in `E_1^3`. -/
def ex5Loxodrome (θ x : ℝ) : Fin 3 → ℝ :=
  ex5Surface ![x, ex5Y θ x]

/-- Definitional equality for `ex5Loxodrome`. -/
lemma ex5Loxodrome_def : ex5Loxodrome = fun θ x ↦ ex5Surface ![x, ex5Y θ x] := by
  funext θ x; rw [ex5Loxodrome]

/-- Pointwise evaluation of `ex5Loxodrome`. -/
@[simp]
lemma ex5Loxodrome_apply (θ x : ℝ) : ex5Loxodrome θ x = ex5Surface ![x, ex5Y θ x] := by
  rw [ex5Loxodrome]

/-- `ex5Y θ x` is strictly positive everywhere (correcting the printed negative sign typo
for the lower endpoint). -/
theorem ex5_pos : ∀ θ x : ℝ, 0 < ex5Y θ x :=
  fun _ _ ↦ Real.exp_pos _

/-- Derivative of `ex5Y θ` at `x`: `y'(x) = y(x) √(100 - sinh(10x)²) tanh θ`. -/
theorem ex5_hasDerivAt_y (θ x : ℝ) :
    HasDerivAt (ex5Y θ) (ex5Y θ x * Real.sqrt (100 - Real.sinh (10 * x) ^ 2) * Real.tanh θ) x := by
  have hint : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, ex5Integrand θ t) (ex5Integrand θ x) x :=
    ((continuous_ex5Integrand θ).integral_hasStrictDerivAt 0 x).hasDerivAt
  simpa [ex5Y_def, ex5Integrand, mul_assoc] using hint.exp

/-- For `x ∈ (-0.2, 0.2)`, `ex5Loxodrome 10` is a timelike loxodrome with timelike meridian on
the timelike surface `ex5Surface` at Lorentzian angle `10`. -/
theorem ex5_isLoxodrome {x : ℝ} (hx : x ∈ Set.Ioo (-0.2 : ℝ) 0.2) :
    IsLoxodromeAt ex5Surface (ex5Y 10) x (-1) (-1) (-1) 10 := by
  have hΩ : DifferentiableAt ℝ ex5Surface ![x, ex5Y 10 x] := by
    rw [ex5Surface_def]
    exact typeIISurface_differentiableAt differentiableAt_id (differentiableAt_const _)
  have hy := ex5_hasDerivAt_y 10 x
  have hg12 : g12 ex5Surface x (ex5Y 10 x) = 0 := ex5_g12 x (ex5Y 10 x)
  have hsq : Real.sinh (10 * x) ^ 2 < 100 := sinh_10x_sq_lt_100 (Set.Ioo_subset_Icc_self hx)
  have hg11_neg : g11 ex5Surface x (ex5Y 10 x) < 0 := by
    rw [ex5_g11]; nlinarith [sq_pos_of_pos (ex5_pos 10 x)]
  have hdet : 0 < (-1 : ℝ) * surfaceDet ex5Surface x (ex5Y 10 x) := by
    rw [surfaceDet_def, ex5_g12, ex5_g22]; linarith
  have hmer : 0 < (-1 : ℝ) * g11 ex5Surface x (ex5Y 10 x) := by linarith
  have hcosh10 : 0 < Real.cosh 10 := Real.cosh_pos 10
  have hA_den : (-1 : ℝ) * (-1) - (-1) * loxodromeA (-1) (-1) (-1) 10 ^ 2 ≠ 0 := by
    rw [loxodromeA_neg_one_pos (by norm_num)]
    have hch : (-1 : ℝ) * (-1) - (-1) * Real.sinh 10 ^ 2 = Real.cosh 10 ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq 10]
    rw [hch]; exact pow_ne_zero 2 hcosh10.ne'
  refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hΩ hy hg12 hdet hmer
    (by norm_num) (by norm_num) hA_den ?_
  rw [ex5_g11, ex5_g22, loxodromeA_neg_one_pos (by norm_num)]
  have hch : (-1 : ℝ) * (-1) - (-1) * Real.sinh 10 ^ 2 = Real.cosh 10 ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq 10]
  have hrad : Real.sqrt (100 - Real.sinh (10 * x) ^ 2) ^ 2 = 100 - Real.sinh (10 * x) ^ 2 :=
    Real.sq_sqrt (by linarith)
  rw [hch, Real.tanh_eq_sinh_div_cosh]
  calc (-1 : ℝ) * (-1) * 1 *
        (ex5Y 10 x * Real.sqrt (100 - Real.sinh (10 * x) ^ 2) *
          (Real.sinh 10 / Real.cosh 10)) ^ 2 * Real.cosh 10 ^ 2
      = ex5Y 10 x ^ 2 * Real.sqrt (100 - Real.sinh (10 * x) ^ 2) ^ 2 * Real.sinh 10 ^ 2 := by
          field_simp [hcosh10.ne']
    _ = ex5Y 10 x ^ 2 * (100 - Real.sinh (10 * x) ^ 2) * Real.sinh 10 ^ 2 := by rw [hrad]
    _ = (-1) * ((Real.sinh (10 * x) ^ 2 - 100) * ex5Y 10 x ^ 2) * Real.sinh 10 ^ 2 := by ring

private lemma ex5_tanh10_bounds : Real.tanh 10 ∈ Set.Ioo (0.999998 : ℝ) 1 := by
  have hexp20 : 1000000 < Real.exp 20 := by
    rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by positivity))
  have hexp10 : 0 < Real.exp 10 := Real.exp_pos 10
  have htanh_eq : Real.tanh 10 = 1 - 2 / (Real.exp 20 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      show (20 : ℝ) = 10 + 10 by norm_num, Real.exp_add]
    field_simp [hexp10.ne']; ring
  rw [Set.mem_Ioo, htanh_eq]
  refine ⟨?_, ?_⟩
  · have hdiv : 2 / (Real.exp 20 + 1) < 2 / (1000000 + 1) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith
  · linarith [div_pos (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.exp_pos 20] : (0 : ℝ) < Real.exp 20 + 1)]

private lemma ex5Y_neg (θ x : ℝ) : ex5Y θ (-x) = (ex5Y θ x)⁻¹ := by
  rw [ex5Y_apply, ex5Y_apply, ← Real.exp_neg]
  congr 1
  have hsym : (∫ t in (0 : ℝ)..(-x), ex5Integrand θ t) =
      ∫ t in (0 : ℝ)..x, -(ex5Integrand θ (-t)) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_symm]
  have heven : (fun t ↦ -(ex5Integrand θ (-t))) = fun t ↦ -ex5Integrand θ t := by
    ext t; simp [ex5Integrand, Real.sinh_neg]
  change (∫ t in (0 : ℝ)..(-x), ex5Integrand θ t) = -(∫ t in (0 : ℝ)..x, ex5Integrand θ t)
  rw [hsym, heven, intervalIntegral.integral_neg]

/-- Exact range of `ex5Y 10` on `Set.Ioo (-0.2) 0.2`. -/
theorem ex5_range :
    (ex5Y 10) '' Set.Ioo (-0.2 : ℝ) 0.2 = Set.Ioo (ex5Y 10 (-0.2)) (ex5Y 10 0.2) := by
  have hth : 0 < Real.tanh 10 := lt_trans (by norm_num) ex5_tanh10_bounds.1
  have hcont : Continuous (ex5Y 10) :=
    continuous_iff_continuousAt.mpr fun x ↦ (ex5_hasDerivAt_y 10 x).continuousAt
  have hmono : StrictMonoOn (ex5Y 10) (Set.Icc (-0.2 : ℝ) 0.2) := by
    intro a ha b hb hab
    rw [ex5Y_apply, ex5Y_apply, Real.exp_lt_exp]
    have hsub :
        (∫ t in (0 : ℝ)..b, ex5Integrand 10 t) - (∫ t in (0 : ℝ)..a, ex5Integrand 10 t) =
          ∫ t in a..b, ex5Integrand 10 t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_ex5Integrand 10).intervalIntegrable 0 a)
        ((continuous_ex5Integrand 10).intervalIntegrable a b)]
      ring
    have hpos : 0 < ∫ t in a..b, ex5Integrand 10 t := by
      refine intervalIntegral.integral_pos hab (continuous_ex5Integrand 10).continuousOn ?_
        ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
      · intro t _; exact mul_nonneg (Real.sqrt_nonneg _) hth.le
      · have hsq := sinh_10x_sq_lt_100 ha
        exact mul_pos (Real.sqrt_pos.mpr (by linarith)) hth
    change (∫ t in (0 : ℝ)..a, ex5Integrand 10 t) < ∫ t in (0 : ℝ)..b, ex5Integrand 10 t
    linarith
  exact image_Ioo_of_continuousOn_strictMonoOn (by norm_num) hcont.continuousOn hmono

private lemma integral_panel_bounds {f : ℝ → ℝ} (hf : Continuous f)
    (hanti : AntitoneOn f (Set.Icc 0 0.2)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0.2) :
    (b - a) * f b ≤ (∫ t in a..b, f t) ∧ (∫ t in a..b, f t) ≤ (b - a) * f a := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b
  constructor
  · calc (b - a) * f b = ∫ _ in a..b, f b := by simp [smul_eq_mul]
      _ ≤ ∫ t in a..b, f t :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht ↦
          hanti ⟨ha.trans ht.1, ht.2.trans hb⟩ ⟨ha.trans hab, hb⟩ ht.2
  · calc ∫ t in a..b, f t ≤ ∫ _ in a..b, f a :=
        intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht ↦
          hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans ht.1, ht.2.trans hb⟩ ht.1
      _ = (b - a) * f a := by simp [smul_eq_mul]

private lemma ex5_panel_pts_lo :
    9.98641 * 0.999998 < ex5Integrand 10 0.05 ∧
    9.93070 * 0.999998 < ex5Integrand 10 0.1 ∧
    9.77067 * 0.999998 < ex5Integrand 10 0.15 ∧
    9.31911 * 0.999998 < ex5Integrand 10 0.2 := by
  have hth := ex5_tanh10_bounds.1
  have hsh05_hi : Real.sinh 0.5 < 0.52110 := by
    have h1 := exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.5) (b := 1.64873)
    have h2 := lt_exp_of_approx8 (by norm_num) (by norm_num) (x := -0.5) (a := 0.60653)
    rw [Real.sinh_eq]; linarith
  have hsh1_hi : Real.sinh 1 < 1.17521 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_neg_one_gt_d9]
  have hsh15_hi : Real.sinh 1.5 < 2.12930 := by
    have ha := exp_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := 0.5)
      (b := 1.64873))
    have hb := exp_neg_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := -0.5)
      (a := 0.60653))
    rw [show (1 : ℝ) + 0.5 = 1.5 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.5 = -1.5 by norm_num] at hb
    rw [Real.sinh_eq]; linarith
  have hsh2_hi : Real.sinh 2 < 3.62687 := by
    rw [Real.sinh_eq, exp_two_eq, exp_neg_two_eq]
    have hpa : Real.exp 1 ^ 2 < 7.389057 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hpb : 0.135335 < Real.exp (-1) ^ 2 := by
      nlinarith [Real.exp_neg_one_gt_d9]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex5Integrand, show (10 : ℝ) * 0.05 = 0.5 by norm_num]
    have hsq : (9.98641 : ℝ) < Real.sqrt (100 - Real.sinh 0.5 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by
        nlinarith [hsh05_hi, Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 0.5)])
    nlinarith
  · rw [ex5Integrand, show (10 : ℝ) * 0.1 = 1 by norm_num]
    have hsq : (9.93070 : ℝ) < Real.sqrt (100 - Real.sinh 1 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [hsh1_hi, Real.sinh_pos_iff.mpr one_pos])
    nlinarith
  · rw [ex5Integrand, show (10 : ℝ) * 0.15 = 1.5 by norm_num]
    have hsq : (9.77067 : ℝ) < Real.sqrt (100 - Real.sinh 1.5 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by
        nlinarith [hsh15_hi, Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1.5)])
    nlinarith
  · rw [ex5Integrand, show (10 : ℝ) * 0.2 = 2 by norm_num]
    have hsq : (9.31911 : ℝ) < Real.sqrt (100 - Real.sinh 2 ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [hsh2_hi, Real.sinh_pos_iff.mpr zero_lt_two])
    nlinarith

private lemma ex5_panel_pts_hi :
    ex5Integrand 10 0 < 10 ∧
    ex5Integrand 10 0.05 < 9.98642 ∧
    ex5Integrand 10 0.1 < 9.93071 ∧
    ex5Integrand 10 0.15 < 9.77069 := by
  have hth := ex5_tanh10_bounds.2
  have hsh05_lo : 0.52109 < Real.sinh 0.5 := by
    have h1 := lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.5) (a := 1.64872)
    have h2 := exp_lt_of_approx8 (by norm_num) (by norm_num) (x := -0.5) (b := 0.60654)
    rw [Real.sinh_eq]; linarith
  have hsh1_lo : 1.17520 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_d9]
  have hsh15_lo : 2.12927 < Real.sinh 1.5 := by
    have ha := exp_one_add_gt (lt_exp_of_approx8 (by norm_num) (by norm_num) (x := 0.5)
      (a := 1.64872))
    have hb := exp_neg_one_add_lt (exp_lt_of_approx8 (by norm_num) (by norm_num) (x := -0.5)
      (b := 0.60654))
    rw [show (1 : ℝ) + 0.5 = 1.5 by norm_num] at ha
    rw [show (-1 : ℝ) + -0.5 = -1.5 by norm_num] at hb
    rw [Real.sinh_eq]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex5Integrand, mul_zero, Real.sinh_zero, zero_pow two_ne_zero, sub_zero,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · rw [ex5Integrand, show (10 : ℝ) * 0.05 = 0.5 by norm_num]
    have hsq : Real.sqrt (100 - Real.sinh 0.5 ^ 2) < 9.98642 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hsh05_lo])
    nlinarith [Real.sqrt_nonneg (100 - Real.sinh 0.5 ^ 2)]
  · rw [ex5Integrand, show (10 : ℝ) * 0.1 = 1 by norm_num]
    have hsq : Real.sqrt (100 - Real.sinh 1 ^ 2) < 9.93071 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hsh1_lo])
    nlinarith [Real.sqrt_nonneg (100 - Real.sinh 1 ^ 2)]
  · rw [ex5Integrand, show (10 : ℝ) * 0.15 = 1.5 by norm_num]
    have hsq : Real.sqrt (100 - Real.sinh 1.5 ^ 2) < 9.77069 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hsh15_lo])
    nlinarith [Real.sqrt_nonneg (100 - Real.sinh 1.5 ^ 2)]

private lemma ex5_integral_bounds :
    (∫ t in (0 : ℝ)..0.2, ex5Integrand 10 t) ∈ Set.Ioo (1.950 : ℝ) 1.9845 := by
  have hth_nn : 0 ≤ Real.tanh 10 := (lt_trans (by norm_num) ex5_tanh10_bounds.1).le
  have hcont := continuous_ex5Integrand 10
  have hanti : AntitoneOn (ex5Integrand 10) (Set.Icc 0 0.2) := by
    intro s hs t _ hst
    unfold ex5Integrand
    have hsh_le : Real.sinh (10 * s) ≤ Real.sinh (10 * t) :=
      Real.sinh_strictMono.monotone (by linarith)
    have hsh_nn : 0 ≤ Real.sinh (10 * s) := Real.sinh_nonneg_iff.mpr (by linarith [hs.1])
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hsh_nn hsh_le 2])) hth_nn
  obtain ⟨hf05_lo, hf10_lo, hf15_lo, hf20_lo⟩ := ex5_panel_pts_lo
  obtain ⟨hf0_hi, hf05_hi, hf10_hi, hf15_hi⟩ := ex5_panel_pts_hi
  obtain ⟨hp1_lo, hp1_hi⟩ :=
    integral_panel_bounds hcont hanti (by norm_num) (by norm_num) (by norm_num) (a := 0) (b := 0.05)
  obtain ⟨hp2_lo, hp2_hi⟩ :=
    integral_panel_bounds hcont hanti (by norm_num) (by norm_num) (by norm_num)
      (a := 0.05) (b := 0.1)
  obtain ⟨hp3_lo, hp3_hi⟩ :=
    integral_panel_bounds hcont hanti (by norm_num) (by norm_num) (by norm_num)
      (a := 0.1) (b := 0.15)
  obtain ⟨hp4_lo, hp4_hi⟩ :=
    integral_panel_bounds hcont hanti (by norm_num) (by norm_num) (by norm_num)
      (a := 0.15) (b := 0.2)
  have hsplit : (∫ t in (0 : ℝ)..0.2, ex5Integrand 10 t) =
      (∫ t in (0 : ℝ)..0.05, ex5Integrand 10 t) +
      (∫ t in (0.05 : ℝ)..0.1, ex5Integrand 10 t) +
      (∫ t in (0.1 : ℝ)..0.15, ex5Integrand 10 t) +
      (∫ t in (0.15 : ℝ)..0.2, ex5Integrand 10 t) := by
    have h12 := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 0.05) (hcont.intervalIntegrable 0.05 0.1)).symm
    have h123 := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 0.1) (hcont.intervalIntegrable 0.1 0.15)).symm
    have h1234 := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 0.15) (hcont.intervalIntegrable 0.15 0.2)).symm
    linarith
  rw [Set.mem_Ioo, hsplit]
  constructor <;> linarith

private lemma ex5_endpoint_tight_bounds :
    ex5Y 10 0.2 ∈ Set.Ioo (7.01 : ℝ) 7.28 ∧
      ex5Y 10 (-0.2) ∈ Set.Ioo (0.137 : ℝ) 0.143 := by
  obtain ⟨hI_lo, hI_hi⟩ := ex5_integral_bounds
  have hexp2_lo : 7.38905 < Real.exp 2 := by
    rw [exp_two_eq]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by positivity))
  have hexp2_hi : Real.exp 2 < 7.38906 := by
    rw [exp_two_eq]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by positivity))
      (by norm_num)
  have hpos_lo : 7.01 < ex5Y 10 0.2 := by
    change 7.01 < Real.exp (∫ t in (0 : ℝ)..0.2, ex5Integrand 10 t)
    have h1 := Real.exp_strictMono hI_lo
    have h2 : Real.exp 1.950 = Real.exp 2 * Real.exp (-0.05) := by rw [← Real.exp_add]; norm_num
    have h3 : 0.95 < Real.exp (-0.05) := by
      linarith [Real.add_one_lt_exp (x := -0.05) (by norm_num)]
    nlinarith
  have hpos_hi : ex5Y 10 0.2 < 7.28 := by
    change Real.exp (∫ t in (0 : ℝ)..0.2, ex5Integrand 10 t) < 7.28
    have h1 := Real.exp_strictMono hI_hi
    have h2 : Real.exp 1.9845 = Real.exp 2 / Real.exp 0.0155 := by rw [← Real.exp_sub]; norm_num
    have h3 : 1.0155 < Real.exp 0.0155 := by
      linarith [Real.add_one_lt_exp (x := 0.0155) (by norm_num)]
    have h4 : Real.exp 1.9845 < 7.28 := by
      rw [h2, div_lt_iff₀ (Real.exp_pos _)]
      nlinarith
    linarith
  have hneg_lo : 0.137 < ex5Y 10 (-0.2) := by
    rw [ex5Y_neg, lt_inv_comm₀ (by norm_num) (ex5_pos 10 0.2)]; linarith
  have hneg_hi : ex5Y 10 (-0.2) < 0.143 := by
    rw [ex5Y_neg, inv_lt_comm₀ (ex5_pos 10 0.2) (by norm_num)]; linarith
  exact ⟨⟨hpos_lo, hpos_hi⟩, ⟨hneg_lo, hneg_hi⟩⟩

/-- Numerical bounds on the endpoints of the range of `ex5Y 10` on `(-0.2, 0.2)`. -/
theorem ex5_range_approx :
    ex5Y 10 (-0.2) ∈ Set.Ioo (0.135 : ℝ) 0.145 ∧
      ex5Y 10 0.2 ∈ Set.Ioo (7.00 : ℝ) 7.30 := by
  obtain ⟨⟨hp1, hp2⟩, ⟨hn1, hn2⟩⟩ := ex5_endpoint_tight_bounds
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Counterexample refuting the printed negative lower endpoint `-0.139407` in Example 5
(line 880): every value in `(ex5Y 10) '' Set.Ioo (-0.2) 0.2` satisfies `0.135 < y`, whereas
`0 ∈ Set.Ioo (-0.139407) 7.17324`, so the printed interval cannot equal the true image range. -/
theorem ex5_range_erratum :
    (0 : ℝ) ∈ Set.Ioo (-0.139407 : ℝ) 7.17324 ∧
      (0 : ℝ) ∉ (ex5Y 10) '' Set.Ioo (-0.2 : ℝ) 0.2 ∧
      (∀ y ∈ (ex5Y 10) '' Set.Ioo (-0.2 : ℝ) 0.2, (0.135 : ℝ) < y) ∧
      (ex5Y 10) '' Set.Ioo (-0.2 : ℝ) 0.2 ≠ Set.Ioo (-0.139407 : ℝ) 7.17324 := by
  obtain ⟨⟨hlo, _⟩, _⟩ := ex5_range_approx
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    exact absurd hx (ex5_pos 10 x).ne'
  · intro y hy
    rw [ex5_range, Set.mem_Ioo] at hy
    linarith
  · intro heq
    have h0 : (0 : ℝ) ∈ (ex5Y 10) '' Set.Ioo (-0.2 : ℝ) 0.2 := by
      rw [heq]; norm_num
    rcases h0 with ⟨x, _, hx⟩
    exact absurd hx (ex5_pos 10 x).ne'

/-- Exact arc length of `ex5Loxodrome 10` on `[-0.2, 0.2]`. -/
theorem ex5_arcLength :
    arcLength (ex5Loxodrome 10) (-0.2) 0.2 = (ex5Y 10 0.2 - ex5Y 10 (-0.2)) / Real.sinh 10 := by
  rw [arcLength_def]
  have hnorm : ∀ τ ∈ Set.uIcc (-0.2 : ℝ) 0.2,
      minkowski3Norm (deriv (ex5Loxodrome 10) τ) =
        ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) / Real.cosh 10 := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num)] at hτ
    have hfun : (fun t ↦ ex5Loxodrome 10 t) =
        fun t ↦ typeIISurface id (fun _ ↦ 0) 0 10 ![t, ex5Y 10 t] := by
      ext t; simp [ex5Loxodrome_apply, ex5Surface_apply]
    have hΩ : DifferentiableAt ℝ (typeIISurface id (fun _ ↦ 0) 0 10) ![τ, ex5Y 10 τ] :=
      typeIISurface_differentiableAt differentiableAt_id (differentiableAt_const _)
    have hy := ex5_hasDerivAt_y 10 τ
    rw [show deriv (ex5Loxodrome 10) τ =
        deriv (fun t ↦ typeIISurface id (fun _ ↦ 0) 0 10 ![t, ex5Y 10 t]) τ by congr 1]
    rw [minkowski3Norm_deriv_surface_curve hΩ hy, ← ex5Surface_def, ex5_g11, ex5_g12, ex5_g22]
    have hcosh10 : Real.cosh 10 ≠ 0 := (Real.cosh_pos 10).ne'
    have h1th : 1 - Real.tanh 10 ^ 2 = 1 / Real.cosh 10 ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh10]
      linarith [Real.cosh_sq_sub_sinh_sq 10]
    have hsq_rad : Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) ^ 2 = 100 - Real.sinh (10 * τ) ^ 2 :=
      Real.sq_sqrt (by linarith [sinh_10x_sq_lt_100 hτ])
    have hid : (Real.sinh (10 * τ) ^ 2 - 100) * ex5Y 10 τ ^ 2 +
        2 * 0 * (ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) * Real.tanh 10) +
        1 * (ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) * Real.tanh 10) ^ 2 =
        -((ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) / Real.cosh 10) ^ 2) := by
      calc (Real.sinh (10 * τ) ^ 2 - 100) * ex5Y 10 τ ^ 2 +
            2 * 0 * (ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) * Real.tanh 10) +
            1 * (ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) * Real.tanh 10) ^ 2
          = -(ex5Y 10 τ ^ 2 * (100 - Real.sinh (10 * τ) ^ 2) * (1 - Real.tanh 10 ^ 2)) := by
              rw [mul_zero, zero_mul, add_zero, one_mul, mul_pow, mul_pow, hsq_rad]
              ring
        _ = -(ex5Y 10 τ ^ 2 * (100 - Real.sinh (10 * τ) ^ 2) * (1 / Real.cosh 10 ^ 2)) := by
              rw [h1th]
        _ = -((ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) / Real.cosh 10) ^ 2) := by
              rw [div_pow, mul_pow, hsq_rad]
              ring
    rw [hid, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq]
    exact div_nonneg (mul_nonneg (ex5_pos 10 τ).le (Real.sqrt_nonneg _)) (Real.cosh_pos 10).le
  rw [intervalIntegral.integral_congr hnorm]
  have hsh10 : Real.sinh 10 ≠ 0 := Real.sinh_ne_zero.mpr (by norm_num)
  have hcosh10 : Real.cosh 10 ≠ 0 := (Real.cosh_pos 10).ne'
  have hF : ∀ τ ∈ Set.uIcc (-0.2 : ℝ) 0.2,
      HasDerivAt (fun t ↦ ex5Y 10 t / Real.sinh 10)
        (ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) / Real.cosh 10) τ := by
    intro τ _
    convert (ex5_hasDerivAt_y 10 τ).div_const (Real.sinh 10) using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hsh10, hcosh10]
  have hint : IntervalIntegrable
      (fun τ ↦ ex5Y 10 τ * Real.sqrt (100 - Real.sinh (10 * τ) ^ 2) / Real.cosh 10)
      MeasureTheory.volume (-0.2) 0.2 :=
    (((continuous_iff_continuousAt.mpr fun τ ↦ (ex5_hasDerivAt_y 10 τ).continuousAt).mul
      (Continuous.sqrt (continuous_const.sub
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)))).div_const
      _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- Numerical approximation for the arc length of `ex5Loxodrome 10` on `[-0.2, 0.2]`. -/
theorem ex5_arcLength_approx :
    arcLength (ex5Loxodrome 10) (-0.2) 0.2 ∈ Set.Ioo (0.00062 : ℝ) 0.00065 := by
  rw [ex5_arcLength]
  obtain ⟨⟨hp1, hp2⟩, ⟨hn1, hn2⟩⟩ := ex5_endpoint_tight_bounds
  have hexp10_lo : 22026.465 < Real.exp 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by positivity))
  have hexp10_hi : Real.exp 10 < 22026.47 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by positivity))
      (by norm_num)
  have hexpn10_pos : 0 < Real.exp (-10) := Real.exp_pos (-10)
  have hexpn10_hi : Real.exp (-10) < 0.0001 := by
    rw [show (-10 : ℝ) = (10 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos (-1)).le (by positivity))
      (by norm_num)
  have hsh10_lo : 11013.23 < Real.sinh 10 := by rw [Real.sinh_eq]; linarith
  have hsh10_hi : Real.sinh 10 < 11013.24 := by rw [Real.sinh_eq]; linarith
  rw [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end Example5

end Papers.arxiv_2111_11147
