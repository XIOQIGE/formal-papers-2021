module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Chaskalovic, Hessam Jamshidipour, "A
   New First Order Taylor-like Theorem With An Optimized Reduced Remainder", arXiv:2112.14162,
   https://arxiv.org/abs/2112.14162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Papers.arxiv_2112_14162.TaylorLikeFormula

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Interpolation Error Estimates via the Two-Point Taylor-Like Formula

Formalization of Section 3.1 of Chaskalovic and Jamshidipour
(`arXiv:2112.14162`):

1. **Two-point Taylor-like formula ($n = 1$)** (`twoPointTaylorRemainder`,
   `two_point_taylor_expansion`, `abs_two_point_taylor_remainder_le_of_Icc`,
   `\eqref{Taylor_2pts}`–`\eqref{inegalites_epsilon2}`).
2. **$P_1$-Lagrange interpolation and classical error estimates** (`p1LagrangeInterpolant`,
   `p1InterpolationError`, `p1LagrangeInterpolant_eq_nodalReconstruct`,
   `abs_p1InterpolationError_le_cauchy_rolle`, `p1LagrangeInterpolant_eq_classical_taylor`,
   `classical_p1_interpolation_error_le`, Lemma `\label{error_interpolation_classique_Thm}`,
   `\eqref{P1_Interpolate}`–`\eqref{error_P1_m_M}`).
3. **Improved quadratic interpolant $\Pi^*_{[a,b]}(f)$ and halved error constant**
   (`improvedP1Interpolant`, `improvedP1InterpolationError`,
   `improvedP1Interpolant_eq_two_point_taylor`, `improved_p1_interpolation_error_le`,
   Lemma `\label{New_error_interpolation_Thm}`,
   `\eqref{error_P1_m_M_New}`–`\eqref{corrected_polynomial}`).
4. **Consequences (1)–(3)**: max-modulus bound (`\eqref{Max2}`), mesh-size gain ratio $1 / \sqrt{2}$
   (`\eqref{Perf_Interpol_New}`), periodic $C^2$ specialization (`\eqref{Error_P1_2pts_V3}`), and
   $P_2$-Lagrange interpolation comparison (`p2LagrangeInterpolant`, `p2_interpolation_error_le`,
   `\eqref{Error_P2}`).
5. **Intended-domain witnesses**: concrete verification on periodic $f(x) = \sin(2\pi x)$ and
   non-periodic $f(x) = e^x$ over $[0, 1]$.

## Main declarations

- `Papers.arxiv_2112_14162.twoPointTaylorRemainder`
- `Papers.arxiv_2112_14162.two_point_taylor_expansion`
- `Papers.arxiv_2112_14162.abs_two_point_taylor_remainder_le_of_Icc`
- `Papers.arxiv_2112_14162.p1LagrangeInterpolant`
- `Papers.arxiv_2112_14162.p1InterpolationError`
- `Papers.arxiv_2112_14162.p1LagrangeInterpolant_eq_nodalReconstruct`
- `Papers.arxiv_2112_14162.abs_p1InterpolationError_le_cauchy_rolle`
- `Papers.arxiv_2112_14162.classical_p1_interpolation_error_le`
- `Papers.arxiv_2112_14162.improvedP1Interpolant`
- `Papers.arxiv_2112_14162.improvedP1InterpolationError`
- `Papers.arxiv_2112_14162.improved_p1_interpolation_error_le`
- `Papers.arxiv_2112_14162.improved_p1_interpolation_error_le_max_abs`
- `Papers.arxiv_2112_14162.mesh_size_ratio_improved_p1`
- `Papers.arxiv_2112_14162.periodic_p1_interpolation_error_le`
- `Papers.arxiv_2112_14162.p2LagrangeInterpolant`
- `Papers.arxiv_2112_14162.p2_interpolation_error_le`

## Source correspondence

- `main.tex` (`arXiv:2112.14162`, Section 3.1
  `\label{Interpolation_Error}`):
  - Equations `\eqref{Taylor_2pts}`–`\eqref{inegalites_epsilon2}`:
    `twoPointTaylorRemainder`, `two_point_taylor_expansion`,
    `abs_two_point_taylor_remainder_le_of_Icc`.
  - Equations `\eqref{P1_Interpolate}`, `\eqref{error_interpolation_litterature}`, `\eqref{Max}`,
    `\eqref{error_interpolation_litterature_V2}`:
    `p1LagrangeInterpolant`, `p1InterpolationError`, `p1LagrangeInterpolant_eq_nodalReconstruct`,
    `mul_sub_le_sq_div_four`, `abs_p1InterpolationError_le_cauchy_rolle`.
  - Lemma (`\label{error_interpolation_classique_Thm}`, `\eqref{error_P1_m_M}`):
    `p1LagrangeInterpolant_eq_classical_taylor`, `classical_p1_interpolation_error_le`.
  - Lemma (`\label{New_error_interpolation_Thm}`, `\eqref{error_P1_m_M_New}`,
    `\eqref{corrected_polynomial}`):
    `improvedP1Interpolant`, `improvedP1InterpolationError`,
    `improvedP1Interpolant_eq_two_point_taylor`, `improved_p1_interpolation_error_le`.
  - Consequences (1)–(3) (`\eqref{Max2}`, `\eqref{Perf_Interpol_New}`, `\eqref{Error_P1_2pts_V3}`,
    `\eqref{Error_P2}`):
    `improved_p1_interpolation_error_le_max_abs`, `mesh_size_ratio_improved_p1`,
    `improvedP1Interpolant_eq_of_deriv_eq`, `periodic_p1_interpolation_error_le`,
    `p2LagrangeInterpolant`, `p2_interpolation_error_le`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2112_14162

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Two-Point First-Order Taylor-Like Formula (`n = 1`) -/

section TwoPointTaylor

/-- The two-point first-order Taylor-like normalized remainder `ε_{a,2}(b)` (`n = 1`,
`\eqref{Taylor_2pts}`), equal to `(f b - f a) / (b - a) - (f' a + f' b) / 2` for `b ≠ a` and
`0` at `b = a`. -/
def twoPointTaylorRemainder (f f' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  optimalTaylorRemainder f f' 1 a b

/-- Definitional unfolding of `twoPointTaylorRemainder`. -/
theorem twoPointTaylorRemainder_def (f f' : ℝ → ℝ) (a b : ℝ) :
    twoPointTaylorRemainder f f' a b = optimalTaylorRemainder f f' 1 a b := rfl

@[simp, grind =]
theorem twoPointTaylorRemainder_self (f f' : ℝ → ℝ) (a : ℝ) :
    twoPointTaylorRemainder f f' a a = 0 := by
  simp [twoPointTaylorRemainder_def]

/-- Evaluation of `twoPointTaylorRemainder` at distinct points `b ≠ a`. -/
theorem twoPointTaylorRemainder_of_ne (f f' : ℝ → ℝ) {a b : ℝ} (hba : b ≠ a) :
    twoPointTaylorRemainder f f' a b = (f b - f a) / (b - a) - (f' a + f' b) / 2 := by
  rw [twoPointTaylorRemainder_def, optimalTaylorRemainder_def,
    weightedTaylorRemainder_of_ne _ _ _ _ hba, Finset.sum_range_succ, Finset.sum_range_one]
  have hw0 : PaperLib.Quadrature.compositeTrapezoidalWeight 1 0 = 1 / 2 := by
    simp [PaperLib.Quadrature.compositeTrapezoidalWeight_def]
  have hw1 : PaperLib.Quadrature.compositeTrapezoidalWeight 1 1 = 1 / 2 := by
    simp
  rw [hw0, hw1]; simp; ring

/-- Symmetry of `twoPointTaylorRemainder`: `ε_{a,2}(b) = ε_{b,2}(a)`. -/
theorem twoPointTaylorRemainder_symm (f f' : ℝ → ℝ) (a b : ℝ) :
    twoPointTaylorRemainder f f' a b = twoPointTaylorRemainder f f' b a := by
  by_cases hba : b = a
  · subst hba; simp
  · rw [twoPointTaylorRemainder_of_ne f f' hba, twoPointTaylorRemainder_of_ne f f' (Ne.symm hba)]
    have h1 : (f b - f a) / (b - a) = (f a - f b) / (a - b) := by
      rw [← neg_sub (f a) (f b), ← neg_sub a b, neg_div_neg_eq]
    rw [h1]; ring

/-- **Two-point Taylor-like expansion** (`\eqref{Taylor_2pts}`): for all `a, b : ℝ`,
`f b = f a + (b - a) * ((f' a + f' b) / 2) + (b - a) * twoPointTaylorRemainder f f' a b`. -/
theorem two_point_taylor_expansion (f f' : ℝ → ℝ) (a b : ℝ) :
    f b = f a + (b - a) * ((f' a + f' b) / 2) +
      (b - a) * twoPointTaylorRemainder f f' a b := by
  by_cases hba : b = a
  · subst hba; simp
  · have hsub : b - a ≠ 0 := sub_ne_zero.mpr hba
    rw [twoPointTaylorRemainder_of_ne f f' hba]
    field_simp
    ring

/-- **Symmetric interval remainder bound for `twoPointTaylorRemainder`**
(`\eqref{inegalites_epsilon2}`): for any `x, y ∈ Icc a b`,
`|twoPointTaylorRemainder f f' x y| ≤ |y - x| / 8 * (M₂ - m₂)`. -/
theorem abs_two_point_taylor_remainder_le_of_Icc {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |twoPointTaylorRemainder f f' x y| ≤ |y - x| / 8 * (M₂ - m₂) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have h1 := abs_optimal_taylor_remainder_le hxy.le (by norm_num : 0 < 1)
      (hcont.mono hsub) (hcont'.mono hsub)
      (fun z hz ↦ hf z (Ioo_subset_Ioo hx.1 hy.2 hz))
      (fun z hz ↦ hf' z (Ioo_subset_Ioo hx.1 hy.2 hz))
      (fun z hz ↦ hbound z (Ioo_subset_Ioo hx.1 hy.2 hz))
    rw [abs_of_pos (sub_pos.mpr hxy)]
    simpa [twoPointTaylorRemainder_def] using h1
  · simp
  · have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    have h1 := abs_optimal_taylor_remainder_le hyx.le (by norm_num : 0 < 1)
      (hcont.mono hsub) (hcont'.mono hsub)
      (fun z hz ↦ hf z (Ioo_subset_Ioo hy.1 hx.2 hz))
      (fun z hz ↦ hf' z (Ioo_subset_Ioo hy.1 hx.2 hz))
      (fun z hz ↦ hbound z (Ioo_subset_Ioo hy.1 hx.2 hz))
    rw [← twoPointTaylorRemainder_symm, abs_sub_comm, abs_of_pos (sub_pos.mpr hyx)]
    simpa [twoPointTaylorRemainder_def] using h1

end TwoPointTaylor

/-! ### 2. $P_1$-Lagrange Interpolation and Classical Error Estimates -/

section ClassicalP1Interpolation

/-- The $P_1$-Lagrange interpolation polynomial on `[a, b]` (`\eqref{P1_Interpolate}`):
`Π_{[a,b]}(f)(x) = (x - b) / (a - b) * f a + (x - a) / (b - a) * f b`. -/
def p1LagrangeInterpolant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (x - b) / (a - b) * f a + (x - a) / (b - a) * f b

/-- Definitional unfolding of `p1LagrangeInterpolant`. -/
theorem p1LagrangeInterpolant_def (f : ℝ → ℝ) (a b x : ℝ) :
    p1LagrangeInterpolant f a b x = (x - b) / (a - b) * f a + (x - a) / (b - a) * f b := rfl

/-- Endpoint interpolation at `x = a` (`a ≠ b`). -/
@[simp]
theorem p1LagrangeInterpolant_left (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    p1LagrangeInterpolant f a b a = f a := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  rw [p1LagrangeInterpolant_def]; field_simp; ring

/-- Endpoint interpolation at `x = b` (`a ≠ b`). -/
@[simp]
theorem p1LagrangeInterpolant_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    p1LagrangeInterpolant f a b b = f b := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [p1LagrangeInterpolant_def]; field_simp; ring

/-- Bridge to canonical `Lagrange.nodalReconstruct` on `![a, b]` (`a ≠ b`). -/
theorem p1LagrangeInterpolant_eq_nodalReconstruct (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    p1LagrangeInterpolant f a b x =
      Lagrange.nodalReconstruct (![a, b] : Fin 2 → ℝ) (![f a, f b] : Fin 2 → ℝ) x := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [p1LagrangeInterpolant_def, Lagrange.nodalReconstruct_apply, Fin.sum_univ_two,
    Lagrange.basis, Lagrange.basis]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [he0, he1]
  simp only [Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  field_simp

/-- The $P_1$-Lagrange interpolation error `e(x) = Π_{[a,b]}(f)(x) - f x`. -/
def p1InterpolationError (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  p1LagrangeInterpolant f a b x - f x

/-- Definitional unfolding of `p1InterpolationError`. -/
theorem p1InterpolationError_def (f : ℝ → ℝ) (a b x : ℝ) :
    p1InterpolationError f a b x = p1LagrangeInterpolant f a b x - f x := rfl

/-- Sharp bound `(x - a) * (b - x) ≤ (b - a) ^ 2 / 4` (`\eqref{Max}`). -/
theorem mul_sub_le_sq_div_four (a b x : ℝ) :
    (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
  nlinarith [sq_nonneg (x - (a + b) / 2)]

/-- **Cauchy–Rolle $P_1$-Lagrange interpolation error bound**
(`\eqref{error_interpolation_litterature}` and `\eqref{error_interpolation_litterature_V2}`):
for `a < b`, `f ∈ C^2([a, b])` with `|f''| ≤ M₂`, and `x ∈ [a, b]`,
`|p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 8 * M₂` (and `≤ (b - a) ^ 2 / 2 * M₂`). -/
theorem abs_p1InterpolationError_le_cauchy_rolle {f : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hM : ∀ s ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) s| ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 8 * M₂ ∧
      |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 2 * M₂ := by
  let ξ : Fin 2 → ℝ := ![a, b]
  have hξ : Function.Injective ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab.ne
    · exact absurd hij hab.ne'
    · rfl
  have hξ_mem : ∀ j, ξ j ∈ Icc a b := fun j ↦ by
    fin_cases j
    · exact left_mem_Icc.mpr hab.le
    · exact right_mem_Icc.mpr hab.le
  have hv : (fun j : Fin 2 ↦ f (ξ j)) = ![f a, f b] := by
    ext j; fin_cases j <;> rfl
  have hcr := Lagrange.norm_sub_nodalReconstruct_le (M := 1) (E := ℝ) hab hξ hξ_mem hf hM hx
  rw [hv, ← p1LagrangeInterpolant_eq_nodalReconstruct f hab.ne x, Real.norm_eq_abs,
    abs_sub_comm, ← p1InterpolationError_def] at hcr
  simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, Fin.prod_univ_two, ξ,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcr
  rw [abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hx.1),
    abs_of_nonneg (sub_nonneg.mpr hx.2)] at hcr
  have hM₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hb1 : |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 8 * M₂ := by
    calc |p1InterpolationError f a b x|
        ≤ M₂ / 2 * ((x - a) * (b - x)) := hcr
      _ ≤ M₂ / 2 * ((b - a) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (mul_sub_le_sq_div_four a b x) (by positivity)
      _ = (b - a) ^ 2 / 8 * M₂ := by ring
  exact ⟨hb1, hb1.trans (by nlinarith [sq_nonneg (b - a)])⟩

/-- **Representation of `p1LagrangeInterpolant` via classical first-order Taylor remainders**
(`\eqref{Error_P1_Taylor_V0}`): for `a ≠ b`,
`p1LagrangeInterpolant f a b x = f x + ((x - a) * (b - x)) / (b - a) *`
`(classicalTaylorRemainder f f' x b - classicalTaylorRemainder f f' x a)`. -/
theorem p1LagrangeInterpolant_eq_classical_taylor (f f' : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    p1LagrangeInterpolant f a b x =
      f x + ((x - a) * (b - x)) / (b - a) *
        (classicalTaylorRemainder f f' x b - classicalTaylorRemainder f f' x a) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfa := classical_first_order_taylor_expansion f f' x a
  have hfb := classical_first_order_taylor_expansion f f' x b
  rw [p1LagrangeInterpolant_def, hfa, hfb]
  field_simp
  ring

private theorem classical_taylor_remainder_bounds_ge {f f' f'' : ℝ → ℝ} {a x m₂ M₂ : ℝ}
    (hax : a ≤ x) (hcont : ContinuousOn f (Icc a x)) (hcont' : ContinuousOn f' (Icc a x))
    (hf : ∀ z ∈ Ioo a x, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a x, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a x, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    (x - a) / 2 * m₂ ≤ -classicalTaylorRemainder f f' x a ∧
      -classicalTaylorRemainder f f' x a ≤ (x - a) / 2 * M₂ := by
  rcases hax.eq_or_lt with rfl | hlt
  · simp
  · have hb := classical_taylor_remainder_bounds (f := fun t ↦ f (-t))
      (f' := fun t ↦ -f' (-t)) (f'' := fun t ↦ f'' (-t))
      (neg_le_neg hlt.le)
      (hcont.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      ((hcont'.comp continuous_neg.continuousOn
        fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg)
      (fun t ht ↦ ((hf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
        (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t ht ↦ (((hf' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
        (hasDerivAt_neg t)).neg).congr_deriv (by ring))
      (fun t ht ↦ hbound (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hrem : classicalTaylorRemainder (fun t ↦ f (-t)) (fun t ↦ -f' (-t)) (-x) (-a) =
        -classicalTaylorRemainder f f' x a := by
      rw [classicalTaylorRemainder_of_ne _ _ (neg_injective.ne hlt.ne),
        classicalTaylorRemainder_of_ne _ _ hlt.ne]
      simp only [neg_neg]
      have hdiv : (f a - f x) / (-a - -x) = -((f a - f x) / (a - x)) := by
        have : -a - -x = -(a - x) := by ring
        rw [this, div_neg]
      rw [hdiv]; ring
    rw [hrem] at hb
    convert hb using 2 <;> ring

/-- **Classical $P_1$-Lagrange interpolation error bound via first-order Taylor**
(Lemma `\label{error_interpolation_classique_Thm}`, `\eqref{error_P1_m_M}`):
for `a < b`, `x ∈ [a, b]`, and `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 8 * max |m₂| |M₂|`. -/
theorem classical_p1_interpolation_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 8 * max |m₂| |M₂| := by
  let M : ℝ := max |m₂| |M₂|
  have hM₀ : 0 ≤ M := le_max_of_le_left (abs_nonneg m₂)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hsub1 : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  have hsub2 : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have hb1 := classical_taylor_remainder_bounds_ge hx.1 (hcont.mono hsub1) (hcont'.mono hsub1)
    (fun z hz ↦ hf z (Ioo_subset_Ioo_right hx.2 hz))
    (fun z hz ↦ hf' z (Ioo_subset_Ioo_right hx.2 hz))
    (fun z hz ↦ hbound z (Ioo_subset_Ioo_right hx.2 hz))
  have hb2 := classical_taylor_remainder_bounds hx.2 (hcont.mono hsub2) (hcont'.mono hsub2)
    (fun z hz ↦ hf z (Ioo_subset_Ioo_left hx.1 hz))
    (fun z hz ↦ hf' z (Ioo_subset_Ioo_left hx.1 hz))
    (fun z hz ↦ hbound z (Ioo_subset_Ioo_left hx.1 hz))
  have hm_le : -M ≤ m₂ := by
    have := neg_abs_le m₂; have := le_max_left |m₂| |M₂|; dsimp [M]; linarith
  have hM_ge : M₂ ≤ M := (le_abs_self M₂).trans (le_max_right |m₂| |M₂|)
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have ha_abs : |classicalTaylorRemainder f f' x a| ≤ (x - a) / 2 * M := by
    rw [← abs_neg]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [hb1.1, hm_le, hM_ge, hM₀]
    · nlinarith [hb1.2, hm_le, hM_ge, hM₀]
  have hb_abs : |classicalTaylorRemainder f f' x b| ≤ (b - x) / 2 * M := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [hb2.1, hm_le, hM_ge, hM₀]
    · nlinarith [hb2.2, hm_le, hM_ge, hM₀]
  have hdiff : |classicalTaylorRemainder f f' x b - classicalTaylorRemainder f f' x a| ≤
      (b - a) / 2 * M := by
    calc |classicalTaylorRemainder f f' x b - classicalTaylorRemainder f f' x a|
        ≤ |classicalTaylorRemainder f f' x b| + |classicalTaylorRemainder f f' x a| :=
          abs_sub _ _
      _ ≤ (b - x) / 2 * M + (x - a) / 2 * M := add_le_add hb_abs ha_abs
      _ = (b - a) / 2 * M := by ring
  rw [p1InterpolationError_def, p1LagrangeInterpolant_eq_classical_taylor f f' hab.ne x,
    add_sub_cancel_left, abs_mul, abs_div, abs_of_pos hba_pos,
    abs_of_nonneg (mul_nonneg hxa hbx)]
  calc ((x - a) * (b - x)) / (b - a) *
        |classicalTaylorRemainder f f' x b - classicalTaylorRemainder f f' x a|
      ≤ ((x - a) * (b - x)) / (b - a) * ((b - a) / 2 * M) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg (mul_nonneg hxa hbx) hba_pos.le)
    _ = ((x - a) * (b - x)) / 2 * M := by field_simp
    _ ≤ ((b - a) ^ 2 / 4) / 2 * M :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_sub_le_sq_div_four a b x) (by norm_num)) hM₀
    _ = (b - a) ^ 2 / 8 * M := by ring

end ClassicalP1Interpolation

/-! ### 3. Improved Quadratic Interpolant and Halved Error Constant -/

section ImprovedInterpolation

/-- The improved quadratic interpolant $\Pi^*_{[a,b]}(f)$ (`\eqref{corrected_polynomial}`):
`Π^*_{[a,b]}(f)(x) = Π_{[a,b]}(f)(x) - ((f' b - f' a) / (2 * (b - a))) * (b - x) * (x - a)`. -/
def improvedP1Interpolant (f f' : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  p1LagrangeInterpolant f a b x - ((f' b - f' a) / (2 * (b - a))) * (b - x) * (x - a)

/-- Definitional unfolding of `improvedP1Interpolant`. -/
theorem improvedP1Interpolant_def (f f' : ℝ → ℝ) (a b x : ℝ) :
    improvedP1Interpolant f f' a b x =
      p1LagrangeInterpolant f a b x -
        ((f' b - f' a) / (2 * (b - a))) * (b - x) * (x - a) := rfl

/-- Endpoint interpolation of `improvedP1Interpolant` at `x = a` (`a ≠ b`). -/
@[simp]
theorem improvedP1Interpolant_left (f f' : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    improvedP1Interpolant f f' a b a = f a := by
  simp [improvedP1Interpolant_def, p1LagrangeInterpolant_left f hab]

/-- Endpoint interpolation of `improvedP1Interpolant` at `x = b` (`a ≠ b`). -/
@[simp]
theorem improvedP1Interpolant_right (f f' : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    improvedP1Interpolant f f' a b b = f b := by
  simp [improvedP1Interpolant_def, p1LagrangeInterpolant_right f hab]

/-- The improved interpolant error `e^*(x) = Π^*_{[a,b]}(f)(x) - f x`. -/
def improvedP1InterpolationError (f f' : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  improvedP1Interpolant f f' a b x - f x

/-- Definitional unfolding of `improvedP1InterpolationError`. -/
theorem improvedP1InterpolationError_def (f f' : ℝ → ℝ) (a b x : ℝ) :
    improvedP1InterpolationError f f' a b x = improvedP1Interpolant f f' a b x - f x := rfl

/-- **Representation of `improvedP1Interpolant` via two-point Taylor remainders**
(`\eqref{Error_P1_V00_1}`): for `a ≠ b`,
`improvedP1Interpolant f f' a b x = f x + ((b - x) * (x - a)) / (b - a) *`
`(twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a)`. -/
theorem improvedP1Interpolant_eq_two_point_taylor (f f' : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    improvedP1Interpolant f f' a b x =
      f x + ((b - x) * (x - a)) / (b - a) *
        (twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hfa := two_point_taylor_expansion f f' x a
  have hfb := two_point_taylor_expansion f f' x b
  rw [improvedP1Interpolant_def, p1LagrangeInterpolant_def, hfa, hfb]
  field_simp
  ring

/-- **Improved $P_1$-interpolation error bound** (Lemma `\label{New_error_interpolation_Thm}`,
`\eqref{error_P1_m_M_New}`): for `a < b`, `x ∈ [a, b]`, and `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|improvedP1InterpolationError f f' a b x| ≤ ((b - x) * (x - a)) / 8 * (M₂ - m₂)` and
`|improvedP1InterpolationError f f' a b x| ≤ (b - a) ^ 2 / 32 * (M₂ - m₂)`. -/
theorem improved_p1_interpolation_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |improvedP1InterpolationError f f' a b x| ≤ ((b - x) * (x - a)) / 8 * (M₂ - m₂) ∧
      |improvedP1InterpolationError f f' a b x| ≤ (b - a) ^ 2 / 32 * (M₂ - m₂) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have ha_rem := abs_two_point_taylor_remainder_le_of_Icc hcont hcont' hf hf' hbound hx ha_mem
  have hb_rem := abs_two_point_taylor_remainder_le_of_Icc hcont hcont' hf hf' hbound hx hb_mem
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1), neg_sub] at ha_rem
  rw [abs_of_nonneg hbx] at hb_rem
  have hdiff : |twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a| ≤
      (b - a) / 8 * (M₂ - m₂) := by
    calc |twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a|
        ≤ |twoPointTaylorRemainder f f' x b| + |twoPointTaylorRemainder f f' x a| :=
          abs_sub _ _
      _ ≤ (b - x) / 8 * (M₂ - m₂) + (x - a) / 8 * (M₂ - m₂) := add_le_add hb_rem ha_rem
      _ = (b - a) / 8 * (M₂ - m₂) := by ring
  have hmM : 0 ≤ M₂ - m₂ := by
    obtain ⟨h1, h2⟩ := hbound ((a + b) / 2) ⟨by linarith, by linarith⟩
    linarith
  rw [improvedP1InterpolationError_def,
    improvedP1Interpolant_eq_two_point_taylor f f' hab.ne x, add_sub_cancel_left,
    abs_mul, abs_div, abs_of_pos hba_pos, abs_of_nonneg (mul_nonneg hbx hxa)]
  have hb1 : ((b - x) * (x - a)) / (b - a) *
        |twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a| ≤
      ((b - x) * (x - a)) / 8 * (M₂ - m₂) := by
    calc ((b - x) * (x - a)) / (b - a) *
          |twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a|
        ≤ ((b - x) * (x - a)) / (b - a) * ((b - a) / 8 * (M₂ - m₂)) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (mul_nonneg hbx hxa) hba_pos.le)
      _ = ((b - x) * (x - a)) / 8 * (M₂ - m₂) := by field_simp
  refine ⟨hb1, hb1.trans ?_⟩
  have hquad : (b - x) * (x - a) ≤ (b - a) ^ 2 / 4 := by
    linarith [mul_sub_le_sq_div_four a b x]
  calc ((b - x) * (x - a)) / 8 * (M₂ - m₂)
      ≤ ((b - a) ^ 2 / 4) / 8 * (M₂ - m₂) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hquad (by norm_num)) hmM
    _ = (b - a) ^ 2 / 32 * (M₂ - m₂) := by ring

end ImprovedInterpolation

/-! ### 4. Consequences (1)–(3): Max-Modulus, Mesh Gain, Periodic Case, and $P_2$ Comparison -/

section Consequences

/-- **Max-modulus corollary for the improved interpolant** (Consequence 1, `\eqref{Max2}`):
`|improvedP1InterpolationError f f' a b x| ≤ (b - a) ^ 2 / 16 * max |m₂| |M₂|`. -/
theorem improved_p1_interpolation_error_le_max_abs {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |improvedP1InterpolationError f f' a b x| ≤ (b - a) ^ 2 / 16 * max |m₂| |M₂| := by
  have h1 := (improved_p1_interpolation_error_le hab hcont hcont' hf hf' hbound hx).2
  have hosc : M₂ - m₂ ≤ 2 * max |m₂| |M₂| := by
    linarith [neg_abs_le m₂, le_abs_self M₂, le_max_left |m₂| |M₂|, le_max_right |m₂| |M₂|]
  calc |improvedP1InterpolationError f f' a b x|
      ≤ (b - a) ^ 2 / 32 * (M₂ - m₂) := h1
    _ ≤ (b - a) ^ 2 / 32 * (2 * max |m₂| |M₂|) :=
        mul_le_mul_of_nonneg_left hosc (by positivity)
    _ = (b - a) ^ 2 / 16 * max |m₂| |M₂| := by ring

/-- **Mesh-size gain ratio** (Consequence 1, `\eqref{Perf_Interpol_New}`): if `M > 0`, `h > 0`,
`h_star > 0` satisfy `M / 8 * h ^ 2 = M / 16 * h_star ^ 2`, then `h / h_star = 1 / Real.sqrt 2`. -/
theorem mesh_size_ratio_improved_p1 {M h h_star : ℝ} (hM : 0 < M) (hh : 0 < h)
    (hhs : 0 < h_star) (heq : M / 8 * h ^ 2 = M / 16 * h_star ^ 2) :
    h / h_star = 1 / Real.sqrt 2 := by
  have hsq : h_star ^ 2 = 2 * h ^ 2 := by
    apply mul_left_cancel₀ hM.ne'
    linarith
  have hrel : h_star = Real.sqrt 2 * h := by
    have hpos : 0 < Real.sqrt 2 * h := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hh
    have hsq_eq : h_star ^ 2 = (Real.sqrt 2 * h) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
    nlinarith
  rw [hrel]; field_simp

/-- When `f' a = f' b`, `improvedP1Interpolant` reduces identically to `p1LagrangeInterpolant`. -/
theorem improvedP1Interpolant_eq_of_deriv_eq {f f' : ℝ → ℝ} {a b : ℝ} (hf'eq : f' a = f' b)
    (x : ℝ) :
    improvedP1Interpolant f f' a b x = p1LagrangeInterpolant f a b x := by
  rw [improvedP1Interpolant_def, hf'eq, sub_self, zero_div, zero_mul, zero_mul, sub_zero]

/-- **Periodic $P_1$-Lagrange interpolation error bound**
(Consequence 2, `\eqref{Error_P1_2pts_V3}`): for `a < b` and `(b - a)`-periodic `f`
differentiable on `[a, b]` with `m₂ ≤ f'' ≤ M₂` on `(a, b)`, the standard $P_1$-Lagrange
interpolation error satisfies
`|p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 32 * (M₂ - m₂)` and
`|p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 16 * max |m₂| |M₂|`. -/
theorem periodic_p1_interpolation_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ} (hab : a < b)
    (hper : Function.Periodic f (b - a))
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z) (hcont' : ContinuousOn f' (Icc a b))
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 32 * (M₂ - m₂) ∧
      |p1InterpolationError f a b x| ≤ (b - a) ^ 2 / 16 * max |m₂| |M₂| := by
  have hfb' : HasDerivAt f (f' a) b :=
    (((by simpa only [sub_sub_cancel] using hf a (left_mem_Icc.mpr hab.le) :
        HasDerivAt f (f' a) (b - (b - a))).comp b
      ((hasDerivAt_id b).sub_const (b - a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        have hz := hper (z - (b - a)); rw [sub_add_cancel] at hz
        simpa only [Function.comp_apply, id_eq] using hz)).congr_deriv (mul_one _)
  have hf'eq : f' a = f' b := hfb'.unique (hf b (right_mem_Icc.mpr hab.le))
  have hcont : ContinuousOn f (Icc a b) := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have h1 := (improved_p1_interpolation_error_le hab hcont hcont'
    (fun z hz ↦ hf z (Ioo_subset_Icc_self hz)) hf' hbound hx).2
  have h2 := improved_p1_interpolation_error_le_max_abs hab hcont hcont'
    (fun z hz ↦ hf z (Ioo_subset_Icc_self hz)) hf' hbound hx
  rw [improvedP1InterpolationError_def, improvedP1Interpolant_eq_of_deriv_eq hf'eq,
    ← p1InterpolationError_def] at h1 h2
  exact ⟨h1, h2⟩

/-- The $P_2$-Lagrange interpolation polynomial on `[a, b]` with nodes `a`, `(a + b) / 2`, `b`,
defined via canonical `Lagrange.nodalReconstruct`. -/
def p2LagrangeInterpolant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  Lagrange.nodalReconstruct (![a, (a + b) / 2, b] : Fin 3 → ℝ)
    (![f a, f ((a + b) / 2), f b] : Fin 3 → ℝ) x

/-- Definitional unfolding of `p2LagrangeInterpolant`. -/
theorem p2LagrangeInterpolant_def (f : ℝ → ℝ) (a b x : ℝ) :
    p2LagrangeInterpolant f a b x =
      Lagrange.nodalReconstruct (![a, (a + b) / 2, b] : Fin 3 → ℝ)
        (![f a, f ((a + b) / 2), f b] : Fin 3 → ℝ) x := rfl

/-- **$P_2$-Lagrange interpolation error bound for $C^3([a, b])$ functions**
(Consequence 3, `\eqref{Error_P2}`): for `a < b`, `f ∈ C^3([a, b])` with `|f'''| ≤ M₃`, and
`x ∈ [a, b]`, `|f x - p2LagrangeInterpolant f a b x| ≤ (b - a) ^ 3 / 24 * M₃`. -/
theorem p2_interpolation_error_le {f : ℝ → ℝ} {a b M₃ : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hM : ∀ s ∈ Icc a b, |iteratedDerivWithin 3 f (Icc a b) s| ≤ M₃)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x - p2LagrangeInterpolant f a b x| ≤ (b - a) ^ 3 / 24 * M₃ := by
  let ξ : Fin 3 → ℝ := ![a, (a + b) / 2, b]
  have hξ : Function.Injective ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ξ] at hij ⊢ <;> linarith
  have hξ_mem : ∀ j, ξ j ∈ Icc a b := fun j ↦ by
    fin_cases j
    · exact left_mem_Icc.mpr hab.le
    · change (a + b) / 2 ∈ Icc a b; exact ⟨by linarith, by linarith⟩
    · exact right_mem_Icc.mpr hab.le
  have hv : (fun j : Fin 3 ↦ f (ξ j)) = ![f a, f ((a + b) / 2), f b] := by
    ext j; fin_cases j <;> rfl
  have hcr := Lagrange.norm_sub_nodalReconstruct_le (M := 2) (E := ℝ) hab hξ hξ_mem hf hM hx
  rw [hv, ← p2LagrangeInterpolant_def, Real.norm_eq_abs, Fin.prod_univ_three] at hcr
  have hξ0 : ξ 0 = a := rfl
  have hξ1 : ξ 1 = (a + b) / 2 := rfl
  have hξ2 : ξ 2 = b := rfl
  rw [hξ0, hξ1, hξ2, abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hx.1),
    abs_of_nonneg (sub_nonneg.mpr hx.2), mul_assoc] at hcr
  simp only [Nat.reduceAdd, Nat.factorial, Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hcr
  have hM₀ : 0 ≤ M₃ := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hmid : |x - (a + b) / 2| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hprod : (x - a) * (|x - (a + b) / 2| * (b - x)) ≤ (b - a) ^ 3 / 4 := by
    have h1 : |x - (a + b) / 2| * (b - x) ≤ (b - a) * (b - x) :=
      mul_le_mul_of_nonneg_right hmid (sub_nonneg.mpr hx.2)
    have h2 : (x - a) * (|x - (a + b) / 2| * (b - x)) ≤ (x - a) * ((b - a) * (b - x)) :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx.1)
    have h3 : (x - a) * ((b - a) * (b - x)) = (b - a) * ((x - a) * (b - x)) := by ring
    calc (x - a) * (|x - (a + b) / 2| * (b - x))
        ≤ (b - a) * ((x - a) * (b - x)) := h2.trans_eq h3
      _ ≤ (b - a) * ((b - a) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (mul_sub_le_sq_div_four a b x) (sub_nonneg.mpr hab.le)
      _ = (b - a) ^ 3 / 4 := by ring
  calc |f x - p2LagrangeInterpolant f a b x|
      ≤ M₃ / (3 * (2 * (1 * 1))) * ((x - a) * (|x - (a + b) / 2| * (b - x))) := hcr
    _ ≤ M₃ / (3 * (2 * (1 * 1))) * ((b - a) ^ 3 / 4) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (b - a) ^ 3 / 24 * M₃ := by ring

end Consequences

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Concrete periodic intended-domain witness for `periodic_p1_interpolation_error_le`:
for `f(x) = sin (2π x)` on `[0, 1]`, `|p1InterpolationError f 0 1 x| ≤ π ^ 2 / 4`. -/
theorem witness_sin_periodic_p1_error {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |p1InterpolationError (fun t ↦ Real.sin (2 * Real.pi * t)) 0 1 x| ≤ Real.pi ^ 2 / 4 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * t)
  let f' : ℝ → ℝ := fun t ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t)
  let f'' : ℝ → ℝ := fun t ↦ -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * t))
  have hper : Function.Periodic f (1 - 0) := fun t ↦ by
    simp only [f, sub_zero, mul_add, mul_one, Real.sin_add_two_pi]
  have hf : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
    exact ((Real.hasDerivAt_sin (2 * Real.pi * z)).comp z h1).congr_deriv (by ring)
  have hf' : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * Real.pi)
    exact (((Real.hasDerivAt_cos (2 * Real.pi * z)).comp z h1).const_mul (2 * Real.pi)).congr_deriv
      (by ring)
  have hcont' : ContinuousOn f' (Icc (0 : ℝ) 1) :=
    (by dsimp only [f']; fun_prop : Continuous f').continuousOn
  have hbound : ∀ z ∈ Ioo (0 : ℝ) 1, -(4 * Real.pi ^ 2) ≤ f'' z ∧ f'' z ≤ 4 * Real.pi ^ 2 :=
    fun z _ ↦ by
      change -(4 * Real.pi ^ 2) ≤ -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * z)) ∧
        -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * z)) ≤ 4 * Real.pi ^ 2
      have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      constructor <;>
        nlinarith [Real.neg_one_le_sin (2 * Real.pi * z), Real.sin_le_one (2 * Real.pi * z)]
  have h := (periodic_p1_interpolation_error_le (by norm_num : (0 : ℝ) < 1)
    hper hf hcont' hf' hbound hx).1
  calc |p1InterpolationError f 0 1 x|
      ≤ (1 - 0) ^ 2 / 32 * (4 * Real.pi ^ 2 - -(4 * Real.pi ^ 2)) := h
    _ = Real.pi ^ 2 / 4 := by ring

end Witnesses

end Papers.arxiv_2112_14162
