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

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.CorrectedTrapezoid
public import Papers.arxiv_2112_14162.InterpolationError

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Quadrature Error Estimates via the Two-Point Taylor-Like Formula

Formalization of Section 3.2 of Chaskalovic and Jamshidipour
(`arXiv:2112.14162`), including erratum counterexamples and sharp repairs for Eq. (39)
(`\eqref{Erreur_Trapeze_Standard}`) and Lemma `\eqref{Erreur_Trapeze_C2}`:

1. **Trapezoidal quadrature error $E(f)$ and $P_1$-interpolant integral**
   (`integral_p1LagrangeInterpolant_eq_trapezoidalRule`, `trapezoidalQuadratureError`,
   `\eqref{Trapeze}`, `\eqref{integrale_P1_V0}`, `\eqref{erreur_quadrature}`).
2. **$C^1$ trapezoidal bound and Eq. (39) erratum repair**
   (`c1_trapezoidal_quadrature_error_le`, `erratum_eq39_counterexample`,
   `standard_c2_trapezoidal_quadrature_error_le`, `\eqref{Erreur_Trapeze_Standard}`,
   `\eqref{Erreur_Trapeze_C1}`).
3. **Bubble integrals, classical $C^2$ trapezoidal erratum counterexample, and sharp repair**
   (`integral_bubble_linear`, `integral_bubble_left_sq`, `integral_bubble_right_sq`,
   `trapezoidalQuadratureError_eq_classical_taylor`,
   `erratum_classical_c2_trapezoid_counterexample`,
   `classical_c2_trapezoidal_quadrature_error_bounds`,
   `classical_c2_trapezoidal_quadrature_error_le`,
   `\eqref{Erreur_Trapeze_C2}`–`\eqref{Error_Quad_Taylor_Final}`).
4. **Corrected trapezoidal quadrature error bound with halved constant $1 / 48$**
   (`correctedTrapezoidal_quadrature_error_eq_two_point_taylor`,
   `new_corrected_trapezoidal_quadrature_error_le`, Lemma `\label{New_Quadrature_Error_Thm}`,
   `\eqref{New Erreur_Trapeze_C2}`–`\eqref{Erreur_Trapeze_C2_V0}`).
5. **Remarks 1–2**: Cheng–Sun sharp constant $1 / (36\sqrt{3})$
   (`cheng_sun_sharp_corrected_trapezoidal_le`) and $(b - a)$-periodic specialization
   (`periodic_c2_trapezoidal_quadrature_error_le`).
6. **Intended-domain witness**: concrete verification on $f(x) = e^x$ over $[0, 1]$.

## Main declarations

- `Papers.arxiv_2112_14162.integral_p1LagrangeInterpolant_eq_trapezoidalRule`
- `Papers.arxiv_2112_14162.trapezoidalQuadratureError`
- `Papers.arxiv_2112_14162.c1_trapezoidal_quadrature_error_le`
- `Papers.arxiv_2112_14162.erratum_eq39_counterexample`
- `Papers.arxiv_2112_14162.erratum_classical_c2_trapezoid_counterexample`
- `Papers.arxiv_2112_14162.standard_c2_trapezoidal_quadrature_error_le`
- `Papers.arxiv_2112_14162.classical_c2_trapezoidal_quadrature_error_bounds`
- `Papers.arxiv_2112_14162.classical_c2_trapezoidal_quadrature_error_le`
- `Papers.arxiv_2112_14162.correctedTrapezoidal_quadrature_error_eq_two_point_taylor`
- `Papers.arxiv_2112_14162.new_corrected_trapezoidal_quadrature_error_le`
- `Papers.arxiv_2112_14162.cheng_sun_sharp_corrected_trapezoidal_le`
- `Papers.arxiv_2112_14162.periodic_c2_trapezoidal_quadrature_error_le`

## Source correspondence

- `main.tex` (`arXiv:2112.14162`, Section 3.2
  `\label{Quadrature_Error}`):
  - Equations `\eqref{Trapeze}`, `\eqref{integrale_P1_V0}`, `\eqref{erreur_quadrature}`:
    `integral_p1LagrangeInterpolant_eq_trapezoidalRule`, `trapezoidalQuadratureError`,
    `trapezoidalQuadratureError_eq_integral_sub`.
  - Equation `\eqref{Erreur_Trapeze_C1}`: `c1_trapezoidal_quadrature_error_le`.
  - Equation `\eqref{Erreur_Trapeze_Standard}` (erratum & repair):
    `erratum_eq39_counterexample`, `standard_c2_trapezoidal_quadrature_error_le`.
  - Lemma (`\eqref{Erreur_Trapeze_C2}`, `\eqref{Erreur_Trapeze_C2_V01}`, `\eqref{Mino_Ef}`,
    `\eqref{Majo_Ef}`, `\eqref{Integral_I_and_J}`–`\eqref{Error_Quad_Taylor_Final}`, erratum &
    repair): `integral_bubble_left_sq`, `integral_bubble_right_sq`,
    `trapezoidalQuadratureError_eq_classical_taylor`,
    `erratum_classical_c2_trapezoid_counterexample`,
    `classical_c2_trapezoidal_quadrature_error_bounds`,
    `classical_c2_trapezoidal_quadrature_error_le`.
  - Lemma (`\label{New_Quadrature_Error_Thm}`, `\eqref{New Erreur_Trapeze_C2}`,
    `\eqref{Erreur_Trapeze_C2_V0}`):
    `integral_bubble_linear`, `correctedTrapezoidal_quadrature_error_eq_two_point_taylor`,
    `new_corrected_trapezoidal_quadrature_error_le`.
  - Remarks 1–2: `cheng_sun_sharp_corrected_trapezoidal_le`,
    `periodic_c2_trapezoidal_quadrature_error_le`.

## Formalization Notes

1. In `main.tex` (`arXiv:2112.14162`, Section 3.2, Eq.
   `\eqref{Erreur_Trapeze_Standard}`), the classical $C^2$ trapezoid bound is printed with
   prefactor `(b - a)^2 / 12` instead of `(b - a)^3 / 12` (`erratum_eq39_counterexample`,
   repaired by `standard_c2_trapezoidal_quadrature_error_le`).
2. In `main.tex` (`arXiv:2112.14162`, Section 3.2, Lemma and Eqs.
   `\eqref{Erreur_Trapeze_C2}`, `\eqref{Mino_Ef}`, `\eqref{Majo_Ef}`,
   `\eqref{Error_Quad_Taylor_Final}`), omitting the sign of `a - x = -(x - a)` in
   `ε_{x,1}(a)` yields `|E(f)| ≤ (b - a)^3 / 24 * (M₂ - m₂)`, which fails for `f(x) = x^2`
   on `[0, 1]` (`erratum_classical_c2_trapezoid_counterexample`, repaired by
   `classical_c2_trapezoidal_quadrature_error_bounds` and
   `classical_c2_trapezoidal_quadrature_error_le`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2112_14162

open MeasureTheory Set
open scoped Topology Interval

private theorem integral_mono_on_Ioo_aux {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Ioo a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  refine intervalIntegral.integral_mono_ae_restrict hab.le hf hg ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_of_forall_mem measurableSet_Ioo h

private theorem classical_taylor_remainder_bounds_ge_aux {f f' f'' : ℝ → ℝ} {a x m₂ M₂ : ℝ}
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

/-! ### 1. Trapezoidal Quadrature Error and $P_1$-Interpolant Integral -/

section TrapezoidalDefinition

private theorem continuous_p1LagrangeInterpolant (f : ℝ → ℝ) (a b : ℝ) :
    Continuous (p1LagrangeInterpolant f a b) := by
  have heq : p1LagrangeInterpolant f a b =
      fun x ↦ (x - b) / (a - b) * f a + (x - a) / (b - a) * f b :=
    funext fun x ↦ p1LagrangeInterpolant_def f a b x
  rw [heq]; fun_prop

/-- **Integral of the $P_1$-Lagrange interpolant** (`\eqref{integrale_P1_V0}`): for `a ≠ b`,
`∫ x in a..b, p1LagrangeInterpolant f a b x = intervalIntegral.trapezoidalRule f a b`. -/
theorem integral_p1LagrangeInterpolant_eq_trapezoidalRule (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    ∫ x in a..b, p1LagrangeInterpolant f a b x = intervalIntegral.trapezoidalRule f a b := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let F : ℝ → ℝ := fun x ↦
    ((x - b) ^ 2 / (2 * (a - b))) * f a + ((x - a) ^ 2 / (2 * (b - a))) * f b
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (p1LagrangeInterpolant f a b x) x := fun x _ ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ ((t - b) ^ 2 / (2 * (a - b))) * f a)
        ((x - b) / (a - b) * f a) x := by
      convert ((((hasDerivAt_id' x).sub_const b).pow 2).div_const (2 * (a - b))).mul_const (f a)
        using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      field_simp
    have hb : HasDerivAt (fun t : ℝ ↦ ((t - a) ^ 2 / (2 * (b - a))) * f b)
        ((x - a) / (b - a) * f b) x := by
      convert ((((hasDerivAt_id' x).sub_const a).pow 2).div_const (2 * (b - a))).mul_const (f b)
        using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      field_simp
    exact ha.add hb
  have hint : IntervalIntegrable (p1LagrangeInterpolant f a b) volume a b :=
    (continuous_p1LagrangeInterpolant f a b).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    intervalIntegral.trapezoidalRule_def]
  dsimp [F]
  field_simp
  ring

/-- The trapezoidal quadrature error `E(f) = ∫ x in a..b, f x - trapezoidalRule f a b`
(`\eqref{erreur_quadrature}`). -/
def trapezoidalQuadratureError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b

/-- Definitional unfolding of `trapezoidalQuadratureError`. -/
theorem trapezoidalQuadratureError_def (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalQuadratureError f a b =
      (∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b := rfl

/-- Representation of `trapezoidalQuadratureError` as the integral of `f - Π_{[a,b]}(f)`
(`a ≠ b`, `f` integrable on `a..b`). -/
theorem trapezoidalQuadratureError_eq_integral_sub {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : IntervalIntegrable f volume a b) :
    trapezoidalQuadratureError f a b = ∫ x in a..b, (f x - p1LagrangeInterpolant f a b x) := by
  have hp1_int : IntervalIntegrable (p1LagrangeInterpolant f a b) volume a b :=
    (continuous_p1LagrangeInterpolant f a b).intervalIntegrable a b
  rw [trapezoidalQuadratureError_def, ← integral_p1LagrangeInterpolant_eq_trapezoidalRule f hab,
    ← intervalIntegral.integral_sub hf hp1_int]

end TrapezoidalDefinition

/-! ### 2. $C^1$ Trapezoidal Bound and Eq. (39) Erratum Repair -/

section C1AndErratum

/-- **$C^1$ trapezoidal quadrature error bound** (`\eqref{Erreur_Trapeze_C1}`, Barnett–Dragomir):
for `a ≤ b`, `f` continuous on `[a, b]` with `m₁ ≤ f' ≤ M₁` on `(a, b)`,
`|trapezoidalQuadratureError f a b| ≤ (b - a) ^ 2 / 8 * (M₁ - m₁)`. -/
theorem c1_trapezoidal_quadrature_error_le {f f' : ℝ → ℝ} {a b m₁ M₁ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, m₁ ≤ f' x ∧ f' x ≤ M₁) :
    |trapezoidalQuadratureError f a b| ≤ (b - a) ^ 2 / 8 * (M₁ - m₁) := by
  rw [trapezoidalQuadratureError_def]
  exact PaperLib.Quadrature.abs_integral_sub_trapezoidalRule_le_oscillation hab hcont hf hbound

/-- **Counterexample to the printed exponent in Eq. (39) (`\eqref{Erreur_Trapeze_Standard}`)**:
for `f(x) = x ^ 2` on `[0, 2]`, `f''(x) = 2` everywhere, and
`|trapezoidalQuadratureError f 0 2| = 4 / 3`, strictly exceeding the printed
`(2 - 0) ^ 2 / 12 * 2 = 2 / 3` while matching the repaired `(2 - 0) ^ 3 / 12 * 2 = 4 / 3`. -/
theorem erratum_eq39_counterexample :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x) ∧
      (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x) ∧
      |trapezoidalQuadratureError (fun t : ℝ ↦ t ^ 2) 0 2| = 4 / 3 ∧
      ((2 : ℝ) - 0) ^ 2 / 12 * 2 < |trapezoidalQuadratureError (fun t : ℝ ↦ t ^ 2) 0 2| ∧
      |trapezoidalQuadratureError (fun t : ℝ ↦ t ^ 2) 0 2| = ((2 : ℝ) - 0) ^ 3 / 12 * 2 := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_pow 2 x using 1; ring
  · simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  · rw [trapezoidalQuadratureError_def, integral_pow, intervalIntegral.trapezoidalRule_def]
    norm_num
  · rw [trapezoidalQuadratureError_def, integral_pow, intervalIntegral.trapezoidalRule_def]
    norm_num
  · rw [trapezoidalQuadratureError_def, integral_pow, intervalIntegral.trapezoidalRule_def]
    norm_num

end C1AndErratum

/-! ### 3. Bubble Integrals and Classical $C^2$ Trapezoidal Bound -/

section ClassicalC2Quadrature

/-- **Quadratic bubble integral** (Section 3.2, line 848):
`∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6`. -/
theorem integral_bubble_linear (a b : ℝ) :
    ∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun x ↦ (b - a) * (x - a) ^ 2 / 2 - (x - a) ^ 3 / 3
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F ((b - x) * (x - a)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (b - a) * (t - a) ^ 2 / 2) ((b - a) * (x - a)) x := by
      convert ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (b - a)).div_const 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 3 / 3) ((x - a) ^ 2) x := by
      convert (((hasDerivAt_id' x).sub_const a).pow 3).div_const 3 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (b - x) * (x - a)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- **Cubic bubble integral $I$** (`\eqref{Integral_I_and_J}` and `\eqref{Integral_I_V1}`):
`∫ x in a..b, (b - x) * (x - a) ^ 2 = (b - a) ^ 4 / 12`. -/
theorem integral_bubble_left_sq (a b : ℝ) :
    ∫ x in a..b, (b - x) * (x - a) ^ 2 = (b - a) ^ 4 / 12 := by
  let F : ℝ → ℝ := fun x ↦ (b - a) * (x - a) ^ 3 / 3 - (x - a) ^ 4 / 4
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F ((b - x) * (x - a) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (b - a) * (t - a) ^ 3 / 3) ((b - a) * (x - a) ^ 2) x := by
      convert ((((hasDerivAt_id' x).sub_const a).pow 3).const_mul (b - a)).div_const 3 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 4 / 4) ((x - a) ^ 3) x := by
      convert (((hasDerivAt_id' x).sub_const a).pow 4).div_const 4 using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (b - x) * (x - a) ^ 2) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- **Cubic bubble integral $J$** (`\eqref{Integral_I_and_J}` and `\eqref{Integral_J_V1}`):
`∫ x in a..b, (x - a) * (b - x) ^ 2 = (b - a) ^ 4 / 12`. -/
theorem integral_bubble_right_sq (a b : ℝ) :
    ∫ x in a..b, (x - a) * (b - x) ^ 2 = (b - a) ^ 4 / 12 := by
  have hsymm := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ (b - x) * (x - a) ^ 2) (a + b) (a := a) (b := b)
  simp only [add_sub_cancel_left, add_sub_cancel_right] at hsymm
  rw [← integral_bubble_left_sq a b, ← hsymm]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- **Representation of `trapezoidalQuadratureError` via classical first-order Taylor remainders**
(`\eqref{Erreur_Trapeze_C2_V01}`): for `a < b` and `f` continuous on `[a, b]`,
`trapezoidalQuadratureError f a b = ∫ x in a..b, ((x - a) * (b - x)) / (b - a) *`
`(classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b)`. -/
theorem trapezoidalQuadratureError_eq_classical_taylor {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) :
    trapezoidalQuadratureError f a b =
      ∫ x in a..b, ((x - a) * (b - x)) / (b - a) *
        (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b) := by
  rw [trapezoidalQuadratureError_eq_integral_sub hab.ne (hcont.intervalIntegrable_of_Icc hab.le)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [p1LagrangeInterpolant_eq_classical_taylor f f' hab.ne x]
  ring

/-- **Counterexample to the oscillation bound `(b - a)^3 / 24 * (M₂ - m₂)` in Lemma
`\eqref{Erreur_Trapeze_C2}`**: for `f(x) = x ^ 2` on `[0, 1]`, `f''(x) = 2` everywhere so
`m₂ = M₂ = 2` and `(1 - 0)^3 / 24 * (2 - 2) = 0`, whereas
`|trapezoidalQuadratureError f 0 1| = 1 / 6 > 0`. -/
theorem erratum_classical_c2_trapezoid_counterexample :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x) ∧
      (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x) ∧
      |trapezoidalQuadratureError (fun t : ℝ ↦ t ^ 2) 0 1| = 1 / 6 ∧
      ((1 : ℝ) - 0) ^ 3 / 24 * (2 - 2) <
        |trapezoidalQuadratureError (fun t : ℝ ↦ t ^ 2) 0 1| := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · convert hasDerivAt_pow 2 x using 1; ring
  · simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  · rw [trapezoidalQuadratureError_def, integral_pow, intervalIntegral.trapezoidalRule_def]
    norm_num
  · rw [trapezoidalQuadratureError_def, integral_pow, intervalIntegral.trapezoidalRule_def]
    norm_num

/-- **Repaired two-sided classical $C^2$ trapezoidal quadrature error bounds** (repairing
`\eqref{Mino_Ef}` and `\eqref{Majo_Ef}` via `\eqref{Erreur_Trapeze_C2_V01}` and the bubble
integrals `I = J = (b - a) ^ 4 / 12`): for `a < b` and `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`-(b - a) ^ 3 / 12 * M₂ ≤ trapezoidalQuadratureError f a b` and
`trapezoidalQuadratureError f a b ≤ -(b - a) ^ 3 / 12 * m₂`. -/
theorem classical_c2_trapezoidal_quadrature_error_bounds {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    -(b - a) ^ 3 / 12 * M₂ ≤ trapezoidalQuadratureError f a b ∧
      trapezoidalQuadratureError f a b ≤ -(b - a) ^ 3 / 12 * m₂ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hp1_int : IntervalIntegrable (p1LagrangeInterpolant f a b) volume a b :=
    (continuous_p1LagrangeInterpolant f a b).intervalIntegrable a b
  have hdiff_int : IntervalIntegrable
      (fun x : ℝ ↦ ((x - a) * (b - x)) / (b - a) *
        (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b)) volume a b := by
    refine (hf_int.sub hp1_int).congr fun x _ ↦ ?_
    rw [p1LagrangeInterpolant_eq_classical_taylor f f' hab.ne x]
    ring
  have hlo_int : IntervalIntegrable
      (fun x : ℝ ↦ -(M₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2))
      volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦
      -(M₂ / (2 * (b - a))) *
        ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2)).intervalIntegrable a b
  have hhi_int : IntervalIntegrable
      (fun x : ℝ ↦ -(m₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2))
      volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦
      -(m₂ / (2 * (b - a))) *
        ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2)).intervalIntegrable a b
  have hpoint : ∀ x ∈ Ioo a b,
      -(M₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) ≤
        ((x - a) * (b - x)) / (b - a) *
          (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b) ∧
      ((x - a) * (b - x)) / (b - a) *
          (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b) ≤
        -(m₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) := by
    intro x hx
    have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hsub1 : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx_icc.2
    have hsub2 : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx_icc.1
    have hb1 := classical_taylor_remainder_bounds_ge_aux hx_icc.1 (hcont.mono hsub1)
      (hcont'.mono hsub1)
      (fun z hz ↦ hf z (Ioo_subset_Ioo_right hx_icc.2 hz))
      (fun z hz ↦ hf' z (Ioo_subset_Ioo_right hx_icc.2 hz))
      (fun z hz ↦ hbound z (Ioo_subset_Ioo_right hx_icc.2 hz))
    have hb2 := classical_taylor_remainder_bounds hx_icc.2 (hcont.mono hsub2) (hcont'.mono hsub2)
      (fun z hz ↦ hf z (Ioo_subset_Ioo_left hx_icc.1 hz))
      (fun z hz ↦ hf' z (Ioo_subset_Ioo_left hx_icc.1 hz))
      (fun z hz ↦ hbound z (Ioo_subset_Ioo_left hx_icc.1 hz))
    have hkern_nn : 0 ≤ ((x - a) * (b - x)) / (b - a) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hx_icc.1) (sub_nonneg.mpr hx_icc.2)) hba_pos.le
    refine ⟨?_, ?_⟩
    · calc -(M₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2)
          = ((x - a) * (b - x)) / (b - a) * (-((x - a) / 2 * M₂) - (b - x) / 2 * M₂) := by
              field_simp; ring
        _ ≤ ((x - a) * (b - x)) / (b - a) *
              (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b) :=
            mul_le_mul_of_nonneg_left (by linarith [hb1.2, hb2.2]) hkern_nn
    · calc ((x - a) * (b - x)) / (b - a) *
              (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b)
          ≤ ((x - a) * (b - x)) / (b - a) * (-((x - a) / 2 * m₂) - (b - x) / 2 * m₂) :=
            mul_le_mul_of_nonneg_left (by linarith [hb1.1, hb2.1]) hkern_nn
        _ = -(m₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) := by
            field_simp; ring
  have hlo_eval :
      ∫ x in a..b, -(M₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) =
        -(b - a) ^ 3 / 12 * M₂ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a) ^ 2).intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * (b - x) ^ 2).intervalIntegrable a b),
      integral_bubble_left_sq, integral_bubble_right_sq]
    field_simp
    ring
  have hhi_eval :
      ∫ x in a..b, -(m₂ / (2 * (b - a))) * ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) =
        -(b - a) ^ 3 / 12 * m₂ := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a) ^ 2).intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) * (b - x) ^ 2).intervalIntegrable a b),
      integral_bubble_left_sq, integral_bubble_right_sq]
    field_simp
    ring
  rw [trapezoidalQuadratureError_eq_classical_taylor f' hab hcont]
  refine ⟨?_, ?_⟩
  · calc -(b - a) ^ 3 / 12 * M₂
        = ∫ x in a..b, -(M₂ / (2 * (b - a))) *
            ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) := hlo_eval.symm
      _ ≤ ∫ x in a..b, ((x - a) * (b - x)) / (b - a) *
            (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b) :=
          integral_mono_on_Ioo_aux hab hlo_int hdiff_int fun x hx ↦ (hpoint x hx).1
  · calc ∫ x in a..b, ((x - a) * (b - x)) / (b - a) *
            (classicalTaylorRemainder f f' x a - classicalTaylorRemainder f f' x b)
        ≤ ∫ x in a..b, -(m₂ / (2 * (b - a))) *
            ((b - x) * (x - a) ^ 2 + (x - a) * (b - x) ^ 2) :=
          integral_mono_on_Ioo_aux hab hdiff_int hhi_int fun x hx ↦ (hpoint x hx).2
      _ = -(b - a) ^ 3 / 12 * m₂ := hhi_eval

/-- **Repaired classical $C^2$ trapezoidal quadrature error bound** (repairing Lemma
`\eqref{Erreur_Trapeze_C2}`): for `a ≤ b` and `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 12 * max |m₂| |M₂|`. -/
theorem classical_c2_trapezoidal_quadrature_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    |trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 12 * max |m₂| |M₂| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [trapezoidalQuadratureError_def]
  · obtain ⟨hlo, hhi⟩ :=
      classical_c2_trapezoidal_quadrature_error_bounds hlt hcont hcont' hf hf' hbound
    let M : ℝ := max |m₂| |M₂|
    have hm_le : -M ≤ m₂ := by
      have := neg_abs_le m₂; have := le_max_left |m₂| |M₂|; dsimp [M]; linarith
    have hM_ge : M₂ ≤ M := (le_abs_self M₂).trans (le_max_right |m₂| |M₂|)
    have hba3 : 0 ≤ (b - a) ^ 3 / 12 := by positivity
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

/-- **Repaired standard $C^2$ trapezoid inequality** (`\eqref{Erreur_Trapeze_Standard}` with
repaired cubic scaling `(b - a) ^ 3 / 12`): if `|f'' x| ≤ M₂` on `(a, b)`, then
`|trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 12 * M₂`. -/
theorem standard_c2_trapezoidal_quadrature_error_le {f f' f'' : ℝ → ℝ} {a b M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, |f'' z| ≤ M₂) :
    |trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 12 * M₂ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [trapezoidalQuadratureError_def]
  · have hM₀ : 0 ≤ M₂ := (abs_nonneg _).trans (hbound ((a + b) / 2) ⟨by linarith, by linarith⟩)
    have h1 := classical_c2_trapezoidal_quadrature_error_le hlt.le hcont hcont' hf hf'
      (fun z hz ↦ abs_le.mp (hbound z hz))
    have hmax : max |-M₂| |M₂| = M₂ := by simp [abs_of_nonneg hM₀]
    rwa [hmax] at h1

end ClassicalC2Quadrature

/-! ### 4. Corrected Trapezoidal Quadrature Error Bound (`1 / 48`) and Remarks -/

section CorrectedTrapezoidSection

/-- **Exact two-point Taylor identity for the corrected trapezoidal quadrature error**
(`\eqref{Erreur_Trapeze_C2_V0}`): for `a < b` and `f` continuous on `[a, b]`,
`(∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b + (b - a) ^ 2 * (f' b - f' a) / 12 =`
`(1 / (b - a)) * ∫ x in a..b, (b - x) * (x - a) *`
`(twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)`. -/
theorem correctedTrapezoidal_quadrature_error_eq_two_point_taylor {f : ℝ → ℝ} (f' : ℝ → ℝ)
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b +
        (b - a) ^ 2 * (f' b - f' a) / 12 =
      (1 / (b - a)) * ∫ x in a..b, (b - x) * (x - a) *
        (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b) := by
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
  have hp1_int : IntervalIntegrable (p1LagrangeInterpolant f a b) volume a b :=
    (continuous_p1LagrangeInterpolant f a b).intervalIntegrable a b
  have hbub_int : IntervalIntegrable
      (fun x : ℝ ↦ ((f' b - f' a) / (2 * (b - a))) * ((b - x) * (x - a))) volume a b :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a)).const_mul _).intervalIntegrable a b
  have hpt : ∀ x : ℝ,
      (1 / (b - a)) * ((b - x) * (x - a) *
        (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)) =
      (f x - p1LagrangeInterpolant f a b x) +
        ((f' b - f' a) / (2 * (b - a))) * ((b - x) * (x - a)) := by
    intro x
    have h := improvedP1Interpolant_eq_two_point_taylor f f' hab.ne x
    rw [improvedP1Interpolant_def, mul_assoc ((f' b - f' a) / (2 * (b - a)))] at h
    calc (1 / (b - a)) * ((b - x) * (x - a) *
          (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b))
        = -(((b - x) * (x - a)) / (b - a) *
            (twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a)) := by
            field_simp; ring
      _ = (f x - p1LagrangeInterpolant f a b x) +
            ((f' b - f' a) / (2 * (b - a))) * ((b - x) * (x - a)) := by linarith
  have hrew : (1 / (b - a)) * ∫ x in a..b, (b - x) * (x - a) *
      (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b) =
      ∫ x in a..b, (1 / (b - a)) * ((b - x) * (x - a) *
        (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)) := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hrew, intervalIntegral.integral_congr fun x _ ↦ hpt x,
    intervalIntegral.integral_add (hf_int.sub hp1_int) hbub_int,
    ← trapezoidalQuadratureError_eq_integral_sub hab.ne hf_int, trapezoidalQuadratureError_def,
    intervalIntegral.integral_const_mul, integral_bubble_linear]
  field_simp
  ring

/-- **New corrected trapezoidal quadrature error bound**
(Lemma `\label{New_Quadrature_Error_Thm}`, `\eqref{New Erreur_Trapeze_C2}`):
for `a ≤ b`, `f, f'` continuous on `[a, b]` and differentiable on `(a, b)` with
`m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|(∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b + (b - a) ^ 2 * (f' b - f' a) / 12| ≤`
`(b - a) ^ 3 / 48 * (M₂ - m₂)`. -/
theorem new_corrected_trapezoidal_quadrature_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    |(∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b +
        (b - a) ^ 2 * (f' b - f' a) / 12| ≤
      (b - a) ^ 3 / 48 * (M₂ - m₂) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hmM : 0 ≤ M₂ - m₂ := by
      obtain ⟨h1, h2⟩ := hbound ((a + b) / 2) ⟨by linarith, by linarith⟩
      linarith
    have hf_int : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hlt.le
    have hp1_int : IntervalIntegrable (p1LagrangeInterpolant f a b) volume a b :=
      (continuous_p1LagrangeInterpolant f a b).intervalIntegrable a b
    have hbub_int : IntervalIntegrable
        (fun x : ℝ ↦ ((f' b - f' a) / (2 * (b - a))) * ((b - x) * (x - a))) volume a b :=
      ((by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a)).const_mul _).intervalIntegrable a b
    have hkern_int : IntervalIntegrable
        (fun x : ℝ ↦ (b - x) * (x - a) *
          (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)) volume a b := by
      refine ((hf_int.sub hp1_int).add hbub_int).const_mul (b - a) |>.congr fun x _ ↦ ?_
      have h := improvedP1Interpolant_eq_two_point_taylor f f' hlt.ne x
      rw [improvedP1Interpolant_def, mul_assoc ((f' b - f' a) / (2 * (b - a)))] at h
      have hsub : f x - p1LagrangeInterpolant f a b x +
          (f' b - f' a) / (2 * (b - a)) * ((b - x) * (x - a)) =
          -(((b - x) * (x - a)) / (b - a) *
            (twoPointTaylorRemainder f f' x b - twoPointTaylorRemainder f f' x a)) := by linarith
      rw [hsub]
      field_simp
      ring
    have hbound_int : IntervalIntegrable
        (fun x : ℝ ↦ (b - x) * (x - a) * ((b - a) / 8 * (M₂ - m₂))) volume a b :=
      ((by fun_prop : Continuous fun x : ℝ ↦ (b - x) * (x - a)).mul_const _).intervalIntegrable a b
    rw [correctedTrapezoidal_quadrature_error_eq_two_point_taylor f' hlt hcont, abs_mul,
      abs_of_pos (one_div_pos.mpr hba_pos)]
    have habs_int :
        |∫ x in a..b, (b - x) * (x - a) *
          (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)| ≤
        ∫ x in a..b, (b - x) * (x - a) * ((b - a) / 8 * (M₂ - m₂)) := by
      calc |∫ x in a..b, (b - x) * (x - a) *
            (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)|
          ≤ ∫ x in a..b, |(b - x) * (x - a) *
              (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)| :=
            intervalIntegral.abs_integral_le_integral_abs hlt.le
        _ ≤ ∫ x in a..b, (b - x) * (x - a) * ((b - a) / 8 * (M₂ - m₂)) := by
            refine integral_mono_on_Ioo_aux hlt hkern_int.abs hbound_int fun x hx ↦ ?_
            have hx_icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
            have ha_rem := abs_two_point_taylor_remainder_le_of_Icc hcont hcont' hf hf' hbound
              hx_icc (left_mem_Icc.mpr hlt.le)
            have hb_rem := abs_two_point_taylor_remainder_le_of_Icc hcont hcont' hf hf' hbound
              hx_icc (right_mem_Icc.mpr hlt.le)
            rw [abs_of_nonpos (sub_nonpos.mpr hx_icc.1), neg_sub] at ha_rem
            rw [abs_of_nonneg (sub_nonneg.mpr hx_icc.2)] at hb_rem
            have hdiff : |twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b| ≤
                (b - a) / 8 * (M₂ - m₂) := by
              calc |twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b|
                  ≤ |twoPointTaylorRemainder f f' x a| + |twoPointTaylorRemainder f f' x b| :=
                    abs_sub _ _
                _ ≤ (x - a) / 8 * (M₂ - m₂) + (b - x) / 8 * (M₂ - m₂) := add_le_add ha_rem hb_rem
                _ = (b - a) / 8 * (M₂ - m₂) := by ring
            rw [abs_mul, abs_of_nonneg
              (mul_nonneg (sub_nonneg.mpr hx_icc.2) (sub_nonneg.mpr hx_icc.1))]
            exact mul_le_mul_of_nonneg_left hdiff
              (mul_nonneg (sub_nonneg.mpr hx_icc.2) (sub_nonneg.mpr hx_icc.1))
    rw [intervalIntegral.integral_mul_const, integral_bubble_linear] at habs_int
    calc (1 / (b - a)) * |∫ x in a..b, (b - x) * (x - a) *
          (twoPointTaylorRemainder f f' x a - twoPointTaylorRemainder f f' x b)|
        ≤ (1 / (b - a)) * ((b - a) ^ 3 / 6 * ((b - a) / 8 * (M₂ - m₂))) :=
          mul_le_mul_of_nonneg_left habs_int (one_div_nonneg.mpr hba_pos.le)
      _ = (b - a) ^ 3 / 48 * (M₂ - m₂) := by field_simp; ring

/-- **Remark 1 (Cheng–Sun sharp constant `1 / (36 * √3) < 1 / 48`)**
(Section 3.2, Remark 1, citing Cheng and Sun `\cite{Xiao}`): the corrected trapezoidal rule
satisfies the sharp oscillation bound with constant `1 / (36 * Real.sqrt 3) < 1 / 48`. -/
theorem cheng_sun_sharp_corrected_trapezoidal_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b)) (hcont' : ContinuousOn f' (Icc a b))
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    |(∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b +
        (b - a) ^ 2 * (f' b - f' a) / 12| ≤
      (b - a) ^ 3 / (36 * Real.sqrt 3) * (M₂ - m₂) ∧
      (1 : ℝ) / (36 * Real.sqrt 3) < 1 / 48 := by
  have hcs := PaperLib.Quadrature.abs_integral_sub_correctedTrapezoidal_le_chengSun hab hcont
    hcont' hf hf' hbound
  rw [PaperLib.Quadrature.correctedTrapezoidal_def] at hcs
  have heq : (∫ x in a..b, f x) - intervalIntegral.trapezoidalRule f a b +
      (b - a) ^ 2 * (f' b - f' a) / 12 =
      (∫ x in a..b, f x) - (intervalIntegral.trapezoidalRule f a b -
        (b - a) ^ 2 / 12 * (f' b - f' a)) := by ring
  rw [heq]
  exact ⟨hcs, PaperLib.Quadrature.chengSun_const_lt_forty_eighth⟩

/-- **Remark 2 (Periodic trapezoidal quadrature bound with constant `1 / 48`)**
(Section 3.2, Remark 2, line 873): for `a < b` and `(b - a)`-periodic `f` differentiable on
`[a, b]` with `m₂ ≤ f'' ≤ M₂` on `(a, b)`,
`|trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 48 * (M₂ - m₂)`. -/
theorem periodic_c2_trapezoidal_quadrature_error_le {f f' f'' : ℝ → ℝ} {a b m₂ M₂ : ℝ}
    (hab : a < b) (hper : Function.Periodic f (b - a))
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z) (hcont' : ContinuousOn f' (Icc a b))
    (hf' : ∀ z ∈ Ioo a b, HasDerivAt f' (f'' z) z)
    (hbound : ∀ z ∈ Ioo a b, m₂ ≤ f'' z ∧ f'' z ≤ M₂) :
    |trapezoidalQuadratureError f a b| ≤ (b - a) ^ 3 / 48 * (M₂ - m₂) := by
  have hfb' : HasDerivAt f (f' a) b :=
    (((by simpa only [sub_sub_cancel] using hf a (left_mem_Icc.mpr hab.le) :
        HasDerivAt f (f' a) (b - (b - a))).comp b
      ((hasDerivAt_id b).sub_const (b - a))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        have hz := hper (z - (b - a)); rw [sub_add_cancel] at hz
        simpa only [Function.comp_apply, id_eq] using hz)).congr_deriv (mul_one _)
  have hf'eq : f' a = f' b := hfb'.unique (hf b (right_mem_Icc.mpr hab.le))
  have h1 := new_corrected_trapezoidal_quadrature_error_le hab.le
    (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt) hcont'
    (fun z hz ↦ hf z (Ioo_subset_Icc_self hz)) hf' hbound
  rw [hf'eq, sub_self, mul_zero, zero_div, add_zero, ← trapezoidalQuadratureError_def] at h1
  exact h1

end CorrectedTrapezoidSection

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section Witnesses

/-- Concrete intended-domain witness for `new_corrected_trapezoidal_quadrature_error_le`:
for `f(x) = exp x` on `[0, 1]`,
`|(∫ x in 0..1, Real.exp x) - intervalIntegral.trapezoidalRule Real.exp 0 1 +`
`(1 - 0) ^ 2 * (Real.exp 1 - Real.exp 0) / 12| ≤ (1 - 0) ^ 3 / 48 * (Real.exp 1 - Real.exp 0)`. -/
theorem witness_exp_corrected_trapezoidal_error :
    |(∫ x in (0 : ℝ)..1, Real.exp x) - intervalIntegral.trapezoidalRule Real.exp 0 1 +
        (1 - 0) ^ 2 * (Real.exp 1 - Real.exp 0) / 12| ≤
      (1 - 0) ^ 3 / 48 * (Real.exp 1 - Real.exp 0) :=
  new_corrected_trapezoidal_quadrature_error_le zero_le_one
    Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn
    (fun z _ ↦ Real.hasDerivAt_exp z) (fun z _ ↦ Real.hasDerivAt_exp z)
    (fun _ hz ↦ ⟨Real.exp_le_exp.mpr hz.1.le, Real.exp_le_exp.mpr hz.2.le⟩)

end Witnesses

end Papers.arxiv_2112_14162
