module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Degree Six Inequality
   on Convex Quadrilaterals", arXiv:2112.11765, https://arxiv.org/abs/2112.11765. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11765.Setup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multiplicity-One and Multiplicity-Two Simplifications (`arXiv:2112.11765`, Sections 2–3)

Decomposes $(E_{12} + E_{23} + E_{34} + E_{41}) - (E_{13} + E_{24})$ into its 24 multiplicity-one
terms (partitioned into the $X$-terms, $Y$-terms, and $W$-terms) and its 6 multiplicity-two terms
(partitioned into $P_1$ and $P_2$), and proves Lemma 1 and Lemma 2 of `arXiv:2112.11765`.

## Main declarations

* `xTerms`, `yTerms`, `wTerms`, `quadSixSum_eq_multOne_add_multTwo`: partition of the
  multiplicity-one terms into $X$-, $Y$-, and $W$-classes.
* `lemma_one_xTerms`, `lemma_one_yTerms`, `lemma_one_wTerms`, `lemma_one`: factorized
  trigonometric forms of the $X$-, $Y$-, and $W$-terms (`arXiv:2112.11765`, Lemma 1).
* `multTwoTerms`, `partP1`, `partP2`, `partP1_eq`, `cos_add_cos_add_cos_of_sum_eq_pi`,
  `partP2_eq`, `lemma_two`, `quadSixSum_factorization`: trigonometric simplification of the
  multiplicity-two terms and complete factorization of `quadSixSum` (`arXiv:2112.11765`,
  Identity (3) and Lemma 2).

## Source correspondence

* `main.tex` (`arXiv:2112.11765`):
  - Section 2 (lines 153--241): `xTerms`, `yTerms`, `wTerms`, `lemma_one_xTerms`,
    `lemma_one_yTerms`, `lemma_one_wTerms`, `lemma_one` (Lemma 1).
  - Section 3 (lines 245--364): `multTwoTerms`, `partP1`, `partP2`, `partP1_eq`,
    `cos_add_cos_add_cos_of_sum_eq_pi` (Identity `(3)`), `partP2_eq`, `lemma_two` (Lemma 2),
    `quadSixSum_factorization`.

## Formalization Notes

None.
-/

@[expose] public section

open Module
open scoped Real

namespace Papers.arxiv_2112_11765

/-! ### Trigonometric Identities -/

section TrigIdentities

private lemma sin_add_sin_sub_sin_sub_sin_of_add_eq {a b c d s t : ℝ}
    (hab : a + b = s) (hcd : c + d = s) (hac : a - c = t) :
    Real.sin a + Real.sin b - Real.sin c - Real.sin d =
      4 * Real.sin (s / 2) * Real.sin (t / 2) * Real.sin ((d - a) / 2) := by
  have hb : b = 2 * (s / 2) - 2 * (a / 2) := by linarith
  have hc : c = 2 * (a / 2) - 2 * (t / 2) := by linarith
  have hd : d = 2 * (s / 2) - 2 * (a / 2) + 2 * (t / 2) := by linarith
  have hda : (d - a) / 2 = (s / 2 - a / 2) + (t / 2 - a / 2) := by linarith
  have ha_sin : Real.sin a = Real.sin (2 * (a / 2)) := by ring_nf
  rw [hda, hb, hc, hd, ha_sin]
  simp only [Real.sin_add, Real.sin_sub, Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  simp only [Real.sin_sq]
  ring

private lemma sin_sum_three_sub_sin_total {u₁ u₂ u₃ : ℝ} :
    Real.sin (2 * u₁) + Real.sin (2 * u₂) + Real.sin (2 * u₃) -
      Real.sin (2 * (u₁ + u₂ + u₃)) =
      4 * Real.sin (u₁ + u₃) * Real.sin (u₁ + u₂) * Real.sin (u₂ + u₃) := by
  have hsplit : 2 * (u₁ + u₂ + u₃) = (2 * u₁ + 2 * u₂) + 2 * u₃ := by ring
  rw [hsplit]
  simp only [Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- Identity (3) (`main.tex:340`): for $\alpha + \beta + \gamma = \pi$,
$\cos \alpha + \cos \beta + \cos \gamma = 1 + 4 \sin(\alpha/2) \sin(\beta/2) \sin(\gamma/2)$. -/
theorem cos_add_cos_add_cos_of_sum_eq_pi {α β γ : ℝ} (h : α + β + γ = π) :
    Real.cos α + Real.cos β + Real.cos γ =
      1 + 4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin (γ / 2) := by
  have hγ : γ = π - (2 * (α / 2) + 2 * (β / 2)) := by linarith
  have hγ2 : γ / 2 = π / 2 - (α / 2 + β / 2) := by linarith
  have hα_cos : Real.cos α = Real.cos (2 * (α / 2)) := by ring_nf
  have hβ_cos : Real.cos β = Real.cos (2 * (β / 2)) := by ring_nf
  rw [hγ2, hγ, Real.cos_pi_sub, Real.sin_pi_div_two_sub, hα_cos, hβ_cos]
  simp only [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  simp only [Real.sin_sq]
  ring

end TrigIdentities

/-! ### Section 2: The Multiplicity-One Terms (`main.tex:153-241`) -/

section MultiplicityOne

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- The $X$-terms: the 8 multiplicity-one terms of `(2)` without an $a$ or $d$ factor
(`main.tex:177`). -/
noncomputable def xTerms (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideF poly * (sideE poly + sideB poly) * area123 o poly * area124 o poly +
    sideC poly * (sideB poly + sideE poly) * area134 o poly * area234 o poly -
    sideE poly * (sideC poly + sideF poly) * area123 o poly * area134 o poly -
    sideB poly * (sideC poly + sideF poly) * area124 o poly * area234 o poly

theorem xTerms_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    xTerms o poly =
      sideF poly * (sideE poly + sideB poly) * area123 o poly * area124 o poly +
        sideC poly * (sideB poly + sideE poly) * area134 o poly * area234 o poly -
        sideE poly * (sideC poly + sideF poly) * area123 o poly * area134 o poly -
        sideB poly * (sideC poly + sideF poly) * area124 o poly * area234 o poly := rfl

/-- The $Y$-terms: the 8 multiplicity-one terms of `(2)` without a $c$ or $f$ factor. -/
noncomputable def yTerms (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideD poly * (sideB poly + sideE poly) * area123 o poly * area234 o poly +
    sideA poly * (sideE poly + sideB poly) * area124 o poly * area134 o poly -
    sideE poly * (sideA poly + sideD poly) * area123 o poly * area134 o poly -
    sideB poly * (sideD poly + sideA poly) * area124 o poly * area234 o poly

theorem yTerms_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    yTerms o poly =
      sideD poly * (sideB poly + sideE poly) * area123 o poly * area234 o poly +
        sideA poly * (sideE poly + sideB poly) * area124 o poly * area134 o poly -
        sideE poly * (sideA poly + sideD poly) * area123 o poly * area134 o poly -
        sideB poly * (sideD poly + sideA poly) * area124 o poly * area234 o poly := rfl

/-- The $W$-terms: the 8 multiplicity-one terms of `(2)` without a $b$ or $e$ factor. -/
noncomputable def wTerms (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideF poly * (sideD poly + sideA poly) * area123 o poly * area124 o poly +
    sideD poly * (sideC poly + sideF poly) * area123 o poly * area234 o poly +
    sideC poly * (sideD poly + sideA poly) * area134 o poly * area234 o poly +
    sideA poly * (sideC poly + sideF poly) * area124 o poly * area134 o poly

theorem wTerms_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    wTerms o poly =
      sideF poly * (sideD poly + sideA poly) * area123 o poly * area124 o poly +
        sideD poly * (sideC poly + sideF poly) * area123 o poly * area234 o poly +
        sideC poly * (sideD poly + sideA poly) * area134 o poly * area234 o poly +
        sideA poly * (sideC poly + sideF poly) * area124 o poly * area134 o poly := rfl

/-- The 6 multiplicity-two terms of `(2)` (`main.tex:252-255`). -/
noncomputable def multTwoTerms (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  -2 * sideA poly * sideD poly * area123 o poly * area234 o poly -
    2 * sideA poly * sideD poly * area124 o poly * area134 o poly -
    2 * sideC poly * sideF poly * area124 o poly * area123 o poly -
    2 * sideC poly * sideF poly * area134 o poly * area234 o poly +
    2 * sideB poly * sideE poly * area123 o poly * area134 o poly +
    2 * sideB poly * sideE poly * area124 o poly * area234 o poly

theorem multTwoTerms_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    multTwoTerms o poly =
      -2 * sideA poly * sideD poly * area123 o poly * area234 o poly -
        2 * sideA poly * sideD poly * area124 o poly * area134 o poly -
        2 * sideC poly * sideF poly * area124 o poly * area123 o poly -
        2 * sideC poly * sideF poly * area134 o poly * area234 o poly +
        2 * sideB poly * sideE poly * area123 o poly * area134 o poly +
        2 * sideB poly * sideE poly * area124 o poly * area234 o poly := rfl

/-- Partition of $(E_{12} + E_{23} + E_{34} + E_{41}) - (E_{13} + E_{24})$ into
multiplicity-one ($X + Y + W$) and multiplicity-two terms (`main.tex:160-166`). -/
theorem quadSixSum_eq_multOne_add_multTwo (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    quadSixSum o poly =
      (xTerms o poly + yTerms o poly + wTerms o poly) + multTwoTerms o poly := by
  rw [quadSixSum_def, exprE12_def, exprE23_def, exprE34_def, exprE41_def,
    exprE13_def, exprE24_def, xTerms_def, yTerms_def, wTerms_def, multTwoTerms_def]
  ring

/-- Lemma 1, Part 1 (`main.tex:221, 231`): factorization of the $X$-terms. -/
theorem lemma_one_xTerms {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    xTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
        Real.sin (angleY poly / 2) *
        Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) := by
  have hgroup : xTerms o poly =
      (sideB poly * sideC poly * area234 o poly + sideC poly * sideE poly * area134 o poly -
        sideB poly * sideF poly * area124 o poly - sideE poly * sideF poly * area123 o poly) *
      (area134 o poly - area124 o poly) := by
    have harea : area234 o poly = area123 o poly + area134 o poly - area124 o poly := by
      linarith [area134_sub_area124_eq_area234_sub_area123 o poly]
    rw [xTerms_def, harea]
    ring
  have hareas :
      sideB poly * sideC poly * area234 o poly + sideC poly * sideE poly * area134 o poly -
        sideB poly * sideF poly * area124 o poly - sideE poly * sideF poly * area123 o poly =
      2⁻¹ * (sideB poly * sideC poly * sideE poly * sideF poly) *
        (Real.sin (angleBeta4 poly) + Real.sin (angleAlpha3 poly) -
          Real.sin (angleBeta2 poly) - Real.sin (angleAlpha1 poly)) := by
    have hb4 := two_mul_area234_beta4 hconv
    have ha3 := two_mul_area134_alpha3 hconv
    have hb2 := two_mul_area124_beta2 hconv
    have ha1 := two_mul_area123_alpha1 hconv
    calc
      sideB poly * sideC poly * area234 o poly + sideC poly * sideE poly * area134 o poly -
          sideB poly * sideF poly * area124 o poly - sideE poly * sideF poly * area123 o poly =
        2⁻¹ * (sideB poly * sideC poly * (2 * area234 o poly) +
          sideC poly * sideE poly * (2 * area134 o poly) -
          sideB poly * sideF poly * (2 * area124 o poly) -
          sideE poly * sideF poly * (2 * area123 o poly)) := by ring
      _ = 2⁻¹ * (sideB poly * sideC poly * sideE poly * sideF poly) *
          (Real.sin (angleBeta4 poly) + Real.sin (angleAlpha3 poly) -
            Real.sin (angleBeta2 poly) - Real.sin (angleAlpha1 poly)) := by
          rw [hb4, ha3, hb2, ha1]; ring
  have htrig :
      Real.sin (angleBeta4 poly) + Real.sin (angleAlpha3 poly) -
        Real.sin (angleBeta2 poly) - Real.sin (angleAlpha1 poly) =
      4 * Real.sin (angleWPrime poly / 2) * Real.sin (angleY poly / 2) *
        Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) :=
    sin_add_sin_sub_sin_sub_sin_of_add_eq
      (by linarith [angleAlpha3_add_angleBeta4 hconv])
      (by linarith [angleAlpha1_add_angleBeta2 hconv])
      (by linarith [angleBeta2_sub_angleBeta4 hconv])
  rw [hgroup, hareas, htrig, area134_sub_area124 hconv]
  ring

/-- Lemma 1, Part 2 (`main.tex:235`): factorization of the $Y$-terms. -/
theorem lemma_one_yTerms {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    yTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
        Real.sin (angleX poly / 2) *
        Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) := by
  have hgroup : yTerms o poly =
      (sideD poly * sideB poly * area234 o poly + sideD poly * sideE poly * area123 o poly -
        sideA poly * sideB poly * area124 o poly - sideA poly * sideE poly * area134 o poly) *
      (area234 o poly - area134 o poly) := by
    have harea : area234 o poly = area123 o poly + area134 o poly - area124 o poly := by
      linarith [area134_sub_area124_eq_area234_sub_area123 o poly]
    rw [yTerms_def, harea]
    ring
  have hareas :
      sideD poly * sideB poly * area234 o poly + sideD poly * sideE poly * area123 o poly -
        sideA poly * sideB poly * area124 o poly - sideA poly * sideE poly * area134 o poly =
      2⁻¹ * (sideA poly * sideB poly * sideD poly * sideE poly) *
        (Real.sin (angleAlpha2 poly) + Real.sin (angleAlpha4 poly) -
          Real.sin (angleBeta3 poly) - Real.sin (angleBeta1 poly)) := by
    have ha2 := two_mul_area234_alpha2 hconv
    have ha4 := two_mul_area123_alpha4 hconv
    have hb3 := two_mul_area124_beta3 hconv
    have hb1 := two_mul_area134_beta1 hconv
    calc
      sideD poly * sideB poly * area234 o poly + sideD poly * sideE poly * area123 o poly -
          sideA poly * sideB poly * area124 o poly - sideA poly * sideE poly * area134 o poly =
        2⁻¹ * (sideD poly * sideB poly * (2 * area234 o poly) +
          sideD poly * sideE poly * (2 * area123 o poly) -
          sideA poly * sideB poly * (2 * area124 o poly) -
          sideA poly * sideE poly * (2 * area134 o poly)) := by ring
      _ = 2⁻¹ * (sideA poly * sideB poly * sideD poly * sideE poly) *
          (Real.sin (angleAlpha2 poly) + Real.sin (angleAlpha4 poly) -
            Real.sin (angleBeta3 poly) - Real.sin (angleBeta1 poly)) := by
          rw [ha2, ha4, hb3, hb1]; ring
  have htrig :
      Real.sin (angleAlpha2 poly) + Real.sin (angleAlpha4 poly) -
        Real.sin (angleBeta3 poly) - Real.sin (angleBeta1 poly) =
      4 * Real.sin (angleW poly / 2) * Real.sin (angleX poly / 2) *
        Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) :=
    sin_add_sin_sub_sin_sub_sin_of_add_eq
      (angleAlpha2_add_angleAlpha4 hconv)
      (by linarith [angleBeta1_add_angleBeta3 hconv])
      (angleAlpha2_sub_angleBeta3 hconv)
  rw [hgroup, hareas, htrig, area234_sub_area134 hconv]
  ring

/-- Lemma 1, Part 3 (`main.tex:239`): factorization of the $W$-terms. -/
theorem lemma_one_wTerms {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    wTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
        Real.cos (angleY poly / 2) *
        Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) := by
  have hgroup : wTerms o poly =
      (sideF poly * sideA poly * area124 o poly + sideF poly * sideD poly * area123 o poly +
        sideD poly * sideC poly * area234 o poly + sideC poly * sideA poly * area134 o poly) *
      (area123 o poly + area134 o poly) := by
    have hcons : area124 o poly + area234 o poly = area123 o poly + area134 o poly := by
      rw [area124_add_area234, area123_add_area134]
    rw [wTerms_def]
    calc
      sideF poly * (sideD poly + sideA poly) * area123 o poly * area124 o poly +
          sideD poly * (sideC poly + sideF poly) * area123 o poly * area234 o poly +
          sideC poly * (sideD poly + sideA poly) * area134 o poly * area234 o poly +
          sideA poly * (sideC poly + sideF poly) * area124 o poly * area134 o poly =
        (sideF poly * sideA poly * area124 o poly + sideD poly * sideC poly * area234 o poly) *
            (area123 o poly + area134 o poly) +
          (sideF poly * sideD poly * area123 o poly + sideC poly * sideA poly * area134 o poly) *
            (area124 o poly + area234 o poly) := by ring
      _ = (sideF poly * sideA poly * area124 o poly + sideF poly * sideD poly * area123 o poly +
            sideD poly * sideC poly * area234 o poly + sideC poly * sideA poly * area134 o poly) *
          (area123 o poly + area134 o poly) := by rw [hcons]; ring
  have hareas :
      sideF poly * sideA poly * area124 o poly + sideF poly * sideD poly * area123 o poly +
        sideD poly * sideC poly * area234 o poly + sideC poly * sideA poly * area134 o poly =
      2⁻¹ * (sideA poly * sideC poly * sideD poly * sideF poly) *
        (Real.sin (angleGamma1 poly) + Real.sin (angleGamma2 poly) +
          Real.sin (angleGamma3 poly) + Real.sin (angleGamma4 poly)) := by
    have hg1 := two_mul_area124_gamma1 hconv
    have hg2 := two_mul_area123_gamma2 hconv
    have hg3 := two_mul_area234_gamma3 hconv
    have hg4 := two_mul_area134_gamma4 hconv
    calc
      sideF poly * sideA poly * area124 o poly + sideF poly * sideD poly * area123 o poly +
          sideD poly * sideC poly * area234 o poly + sideC poly * sideA poly * area134 o poly =
        2⁻¹ * (sideF poly * sideA poly * (2 * area124 o poly) +
          sideF poly * sideD poly * (2 * area123 o poly) +
          sideD poly * sideC poly * (2 * area234 o poly) +
          sideC poly * sideA poly * (2 * area134 o poly)) := by ring
      _ = 2⁻¹ * (sideA poly * sideC poly * sideD poly * sideF poly) *
          (Real.sin (angleGamma1 poly) + Real.sin (angleGamma2 poly) +
            Real.sin (angleGamma3 poly) + Real.sin (angleGamma4 poly)) := by
          rw [hg1, hg2, hg3, hg4]; ring
  have htrig :
      Real.sin (angleGamma1 poly) + Real.sin (angleGamma2 poly) +
        Real.sin (angleGamma3 poly) + Real.sin (angleGamma4 poly) =
      4 * Real.cos (angleX poly / 2) * Real.cos (angleY poly / 2) *
        Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) := by
    have hsum := sum_angleGamma_eq_two_pi hconv
    set u₁ : ℝ := angleGamma1 poly / 2
    set u₂ : ℝ := angleGamma2 poly / 2
    set u₃ : ℝ := angleGamma3 poly / 2
    have hg4 : angleGamma4 poly = 2 * π - 2 * (u₁ + u₂ + u₃) := by
      dsimp [u₁, u₂, u₃]; linarith
    have hx : angleX poly / 2 = (u₁ + u₂) - π / 2 := by
      dsimp [u₁, u₂]; rw [angleX_def]; linarith
    have hy : angleY poly / 2 = π / 2 - (u₂ + u₃) := by
      dsimp [u₂, u₃]; rw [angleY_def]; linarith
    have h13 : (angleGamma1 poly + angleGamma3 poly) / 2 = u₁ + u₃ := by
      dsimp [u₁, u₃]; ring
    have hg1 : angleGamma1 poly = 2 * u₁ := by dsimp [u₁]; ring
    have hg2 : angleGamma2 poly = 2 * u₂ := by dsimp [u₂]; ring
    have hg3 : angleGamma3 poly = 2 * u₃ := by dsimp [u₃]; ring
    rw [h13, hg1, hg2, hg3, hg4, Real.sin_two_pi_sub, hx, hy,
      Real.cos_sub_pi_div_two, Real.cos_pi_div_two_sub, ← sub_eq_add_neg,
      sin_sum_three_sub_sin_total]
    ring
  rw [hgroup, hareas, htrig, area123_add_area134_eq_sin_angleW hconv]
  ring

/-- Lemma 1 (`main.tex:229-241`): total simplified form of all multiplicity-one terms. -/
theorem lemma_one {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    xTerms o poly + yTerms o poly + wTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        (Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
            Real.sin (angleY poly / 2) *
            Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) +
          Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
            Real.sin (angleX poly / 2) *
            Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) +
          Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
            Real.cos (angleY poly / 2) *
            Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2)) := by
  rw [lemma_one_xTerms hconv, lemma_one_yTerms hconv, lemma_one_wTerms hconv]
  ring

end MultiplicityOne

/-! ### Section 3: The Multiplicity-Two Terms (`main.tex:245-364`) -/

section MultiplicityTwo

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- First linearized angular part $P_1$ of the multiplicity-two terms (`main.tex:278-280`). -/
noncomputable def partP1 (poly : Polygon P 4) : ℝ :=
  4⁻¹ * (Real.cos (angleAlpha1 poly + angleBeta4 poly) +
    Real.cos (angleAlpha3 poly + angleBeta2 poly) +
    Real.cos (angleAlpha4 poly + angleBeta3 poly) +
    Real.cos (angleAlpha2 poly + angleBeta1 poly) +
    Real.cos (angleGamma1 poly - angleGamma3 poly) +
    Real.cos (angleGamma2 poly - angleGamma4 poly))

/-- Second linearized angular part $P_2$ of the multiplicity-two terms (`main.tex:288-290`). -/
noncomputable def partP2 (poly : Polygon P 4) : ℝ :=
  4⁻¹ * (-Real.cos (angleAlpha1 poly - angleBeta4 poly) -
    Real.cos (angleAlpha3 poly - angleBeta2 poly) -
    Real.cos (angleAlpha4 poly - angleBeta3 poly) -
    Real.cos (angleAlpha2 poly - angleBeta1 poly) -
    Real.cos (angleGamma1 poly + angleGamma3 poly) -
    Real.cos (angleGamma2 poly + angleGamma4 poly))

omit [Fact (finrank ℝ E = 2)] in
theorem partP1_def (poly : Polygon P 4) :
    partP1 poly =
      4⁻¹ * (Real.cos (angleAlpha1 poly + angleBeta4 poly) +
        Real.cos (angleAlpha3 poly + angleBeta2 poly) +
        Real.cos (angleAlpha4 poly + angleBeta3 poly) +
        Real.cos (angleAlpha2 poly + angleBeta1 poly) +
        Real.cos (angleGamma1 poly - angleGamma3 poly) +
        Real.cos (angleGamma2 poly - angleGamma4 poly)) := rfl

omit [Fact (finrank ℝ E = 2)] in
theorem partP2_def (poly : Polygon P 4) :
    partP2 poly =
      4⁻¹ * (-Real.cos (angleAlpha1 poly - angleBeta4 poly) -
        Real.cos (angleAlpha3 poly - angleBeta2 poly) -
        Real.cos (angleAlpha4 poly - angleBeta3 poly) -
        Real.cos (angleAlpha2 poly - angleBeta1 poly) -
        Real.cos (angleGamma1 poly + angleGamma3 poly) -
        Real.cos (angleGamma2 poly + angleGamma4 poly)) := rfl

/-- Product-to-sum decomposition of the multiplicity-two terms into $P_1 + P_2$
(`main.tex:263-290`). -/
theorem multTwoTerms_eq_partP1_add_partP2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    multTwoTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        (partP1 poly + partP2 poly) := by
  have ha1b4 : 4 * (area123 o poly * area234 o poly) =
      sideB poly * sideC poly * sideE poly * sideF poly *
        (Real.sin (angleAlpha1 poly) * Real.sin (angleBeta4 poly)) := by
    calc 4 * (area123 o poly * area234 o poly) =
        (2 * area123 o poly) * (2 * area234 o poly) := by ring
      _ = _ := by rw [two_mul_area123_alpha1 hconv, two_mul_area234_beta4 hconv]; ring
  have ha3b2 : 4 * (area124 o poly * area134 o poly) =
      sideB poly * sideC poly * sideE poly * sideF poly *
        (Real.sin (angleAlpha3 poly) * Real.sin (angleBeta2 poly)) := by
    calc 4 * (area124 o poly * area134 o poly) =
        (2 * area124 o poly) * (2 * area134 o poly) := by ring
      _ = _ := by rw [two_mul_area124_beta2 hconv, two_mul_area134_alpha3 hconv]; ring
  have ha4b3 : 4 * (area124 o poly * area123 o poly) =
      sideA poly * sideB poly * sideD poly * sideE poly *
        (Real.sin (angleAlpha4 poly) * Real.sin (angleBeta3 poly)) := by
    calc 4 * (area124 o poly * area123 o poly) =
        (2 * area124 o poly) * (2 * area123 o poly) := by ring
      _ = _ := by rw [two_mul_area124_beta3 hconv, two_mul_area123_alpha4 hconv]; ring
  have ha2b1 : 4 * (area134 o poly * area234 o poly) =
      sideA poly * sideB poly * sideD poly * sideE poly *
        (Real.sin (angleAlpha2 poly) * Real.sin (angleBeta1 poly)) := by
    calc 4 * (area134 o poly * area234 o poly) =
        (2 * area134 o poly) * (2 * area234 o poly) := by ring
      _ = _ := by rw [two_mul_area134_beta1 hconv, two_mul_area234_alpha2 hconv]; ring
  have hg2g4 : 4 * (area123 o poly * area134 o poly) =
      sideA poly * sideC poly * sideD poly * sideF poly *
        (Real.sin (angleGamma2 poly) * Real.sin (angleGamma4 poly)) := by
    calc 4 * (area123 o poly * area134 o poly) =
        (2 * area123 o poly) * (2 * area134 o poly) := by ring
      _ = _ := by rw [two_mul_area123_gamma2 hconv, two_mul_area134_gamma4 hconv]; ring
  have hg1g3 : 4 * (area124 o poly * area234 o poly) =
      sideA poly * sideC poly * sideD poly * sideF poly *
        (Real.sin (angleGamma1 poly) * Real.sin (angleGamma3 poly)) := by
    calc 4 * (area124 o poly * area234 o poly) =
        (2 * area124 o poly) * (2 * area234 o poly) := by ring
      _ = _ := by rw [two_mul_area124_gamma1 hconv, two_mul_area234_gamma3 hconv]; ring
  have hstep1 : multTwoTerms o poly =
      2⁻¹ * (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        (-Real.sin (angleAlpha1 poly) * Real.sin (angleBeta4 poly) -
          Real.sin (angleAlpha3 poly) * Real.sin (angleBeta2 poly) -
          Real.sin (angleAlpha4 poly) * Real.sin (angleBeta3 poly) -
          Real.sin (angleAlpha2 poly) * Real.sin (angleBeta1 poly) +
          Real.sin (angleGamma1 poly) * Real.sin (angleGamma3 poly) +
          Real.sin (angleGamma2 poly) * Real.sin (angleGamma4 poly)) := by
    rw [multTwoTerms_def]
    calc
      -2 * sideA poly * sideD poly * area123 o poly * area234 o poly -
          2 * sideA poly * sideD poly * area124 o poly * area134 o poly -
          2 * sideC poly * sideF poly * area124 o poly * area123 o poly -
          2 * sideC poly * sideF poly * area134 o poly * area234 o poly +
          2 * sideB poly * sideE poly * area123 o poly * area134 o poly +
          2 * sideB poly * sideE poly * area124 o poly * area234 o poly =
        2⁻¹ * (-sideA poly * sideD poly * (4 * (area123 o poly * area234 o poly)) -
          sideA poly * sideD poly * (4 * (area124 o poly * area134 o poly)) -
          sideC poly * sideF poly * (4 * (area124 o poly * area123 o poly)) -
          sideC poly * sideF poly * (4 * (area134 o poly * area234 o poly)) +
          sideB poly * sideE poly * (4 * (area123 o poly * area134 o poly)) +
          sideB poly * sideE poly * (4 * (area124 o poly * area234 o poly))) := by ring
      _ = _ := by rw [ha1b4, ha3b2, ha4b3, ha2b1, hg2g4, hg1g3]; ring
  rw [hstep1, partP1_def, partP2_def]
  simp only [Real.cos_add, Real.cos_sub]
  ring

/-- Simplified half-angle form of $P_1$ (`main.tex:329`). -/
theorem partP1_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    partP1 poly =
      2⁻¹ - 2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
          Real.cos (angleY poly / 2) ^ 2 -
        2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos (angleWPrime poly / 2) ^ 2 *
          Real.sin (angleY poly / 2) ^ 2 := by
  rw [partP1_def, angleAlpha1_add_angleBeta4 hconv, angleAlpha3_add_angleBeta2 hconv,
    angleAlpha4_add_angleBeta3 hconv, angleAlpha2_add_angleBeta1 hconv,
    angleGamma1_sub_angleGamma3 hconv, angleGamma2_sub_angleGamma4 poly]
  have hwprime : angleWPrime poly = π - 2 * (angleW poly / 2) := by
    rw [angleWPrime_def]; ring
  have hwprime2 : angleWPrime poly / 2 = π / 2 - angleW poly / 2 := by
    rw [angleWPrime_def]; ring
  rw [hwprime2, hwprime, Real.cos_pi_div_two_sub]
  simp only [Real.cos_add, Real.cos_sub, Real.sin_pi_sub, Real.cos_pi, Real.sin_pi]
  have hx_sin : Real.sin (angleX poly) = Real.sin (2 * (angleX poly / 2)) := by ring_nf
  have hx_cos : Real.cos (angleX poly) = Real.cos (2 * (angleX poly / 2)) := by ring_nf
  have hy_sin : Real.sin (angleY poly) = Real.sin (2 * (angleY poly / 2)) := by ring_nf
  have hy_cos : Real.cos (angleY poly) = Real.cos (2 * (angleY poly / 2)) := by ring_nf
  have hw_cos : Real.cos (angleW poly) = Real.cos (2 * (angleW poly / 2)) := by ring_nf
  rw [hx_sin, hx_cos, hy_sin, hy_cos, hw_cos]
  simp only [Real.sin_two_mul, Real.cos_two_mul]
  ring_nf
  simp only [Real.sin_sq]
  ring

/-- Simplified half-angle form of $P_2$ (`main.tex:349`). -/
theorem partP2_eq {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    partP2 poly =
      -2⁻¹ - 2 * Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) *
        Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) *
        Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) := by
  have h1 : angleAlpha3 poly - angleBeta2 poly = angleAlpha1 poly - angleBeta4 poly :=
    angleAlpha3_sub_angleBeta2 hconv
  have h2 : angleAlpha4 poly - angleBeta3 poly = angleBeta1 poly - angleAlpha2 poly :=
    angleAlpha4_sub_angleBeta3 hconv
  have h3 : angleGamma2 poly + angleGamma4 poly =
      2 * π - (angleGamma1 poly + angleGamma3 poly) := by
    linarith [sum_angleGamma_eq_two_pi hconv]
  have hp2_red : partP2 poly =
      -2⁻¹ * (Real.cos (angleBeta4 poly - angleAlpha1 poly) +
        Real.cos (angleAlpha2 poly - angleBeta1 poly) +
        Real.cos (angleGamma3 poly + angleGamma1 poly)) := by
    rw [partP2_def, h1, h2, h3, Real.cos_two_pi_sub,
      show angleAlpha1 poly - angleBeta4 poly = -(angleBeta4 poly - angleAlpha1 poly) by ring,
      show angleBeta1 poly - angleAlpha2 poly = -(angleAlpha2 poly - angleBeta1 poly) by ring,
      Real.cos_neg, Real.cos_neg, add_comm (angleGamma1 poly) (angleGamma3 poly)]
    ring
  rw [hp2_red, cos_add_cos_add_cos_of_sum_eq_pi (angle_sum_eq_pi_for_P2 hconv),
    show (angleBeta4 poly - angleAlpha1 poly) / 2 =
      -((angleAlpha1 poly - angleBeta4 poly) / 2) by ring,
    show (angleAlpha2 poly - angleBeta1 poly) / 2 =
      -((angleBeta1 poly - angleAlpha2 poly) / 2) by ring,
    Real.sin_neg, Real.sin_neg, add_comm (angleGamma3 poly) (angleGamma1 poly)]
  ring

/-- Lemma 2 (`main.tex:358-363`): total simplified form of all multiplicity-two terms. -/
theorem lemma_two {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    multTwoTerms o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        (-2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
            Real.cos (angleY poly / 2) ^ 2 -
          2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos (angleWPrime poly / 2) ^ 2 *
            Real.sin (angleY poly / 2) ^ 2 -
          2 * Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) *
            Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) *
            Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2)) := by
  rw [multTwoTerms_eq_partP1_add_partP2 hconv, partP1_eq hconv, partP2_eq hconv]
  ring

/-- Combined trigonometric factorization of $(E_{12} + E_{23} + E_{34} + E_{41}) -
(E_{13} + E_{24})$ obtained by adding Lemma 1 and Lemma 2. -/
theorem quadSixSum_factorization {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    quadSixSum o poly =
      (sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly) *
        ((Real.sin (angleX poly) * Real.sin (angleWPrime poly / 2) *
            Real.sin (angleY poly / 2) *
            Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) +
          Real.sin (angleY poly) * Real.sin (angleW poly / 2) *
            Real.sin (angleX poly / 2) *
            Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) +
          Real.sin (angleW poly) * Real.cos (angleX poly / 2) *
            Real.cos (angleY poly / 2) *
            Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2) -
          2 * Real.sin (angleX poly / 2) ^ 2 * Real.cos (angleW poly / 2) ^ 2 *
            Real.cos (angleY poly / 2) ^ 2 -
          2 * Real.cos (angleX poly / 2) ^ 2 * Real.cos (angleWPrime poly / 2) ^ 2 *
            Real.sin (angleY poly / 2) ^ 2) -
        2 * Real.sin ((angleAlpha1 poly - angleBeta4 poly) / 2) *
          Real.sin ((angleBeta1 poly - angleAlpha2 poly) / 2) *
          Real.sin ((angleGamma1 poly + angleGamma3 poly) / 2)) := by
  rw [quadSixSum_eq_multOne_add_multTwo, lemma_one hconv, lemma_two hconv]
  ring

end MultiplicityTwo

end Papers.arxiv_2112_11765
