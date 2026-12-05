module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro J. Freitas, "The Golden Angle is not
   Constructible", arXiv:2101.10818 (v1), https://arxiv.org/abs/2101.10818. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10818.Basic
public import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Theorem

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Transcendence of the Sine and Cosine of the Golden Angle

This module formalizes the transcendence argument of Pedro J. Freitas,
*The Golden Angle is not Constructible* (`arXiv:2101.10818v1`):

* **Algebraicity and transcendence of `sin x`, `cos x`, and `exp (i x)`** (`golden.tex`, Lemma,
  L50–57): `isAlgebraic_sin_iff_isAlgebraic_cos`, `transcendental_sin_iff_transcendental_cos`,
  `isAlgebraic_exp_I_mul_iff`, and `transcendental_exp_I_mul_iff`.
* **Gelfond–Schneider theorem** (`golden.tex`, Theorem, L61–62): `gelfond_schneider`, obtained
  directly from `TauCeti.transcendental_cpow`.
* **Transcendence of `sin β` and `cos β` for the golden angle** (`golden.tex`, Proposition,
  L68–75): `transcendental_exp_I_mul_goldenArcAlpha`, `transcendental_cos_goldenAngle`, and
  `transcendental_sin_goldenAngle`.

## Main declarations

* `Papers.arxiv_2101_10818.isAlgebraic_of_sq`: closure of `IsAlgebraic ℚ` under square roots.
* `Papers.arxiv_2101_10818.isAlgebraic_sin_iff_isAlgebraic_cos`,
  `Papers.arxiv_2101_10818.transcendental_sin_iff_transcendental_cos`: `sin x` and `cos x` are
  either both algebraic or both transcendental over `ℚ`.
* `Papers.arxiv_2101_10818.isAlgebraic_exp_I_mul_iff`,
  `Papers.arxiv_2101_10818.transcendental_exp_I_mul_iff`: `exp (x * I)` is transcendental over
  `ℚ` if and only if `cos x` or `sin x` is transcendental over `ℚ`.
* `Papers.arxiv_2101_10818.gelfond_schneider`: the Gelfond–Schneider theorem on `ℂ`.
* `Papers.arxiv_2101_10818.transcendental_cos_goldenAngle`,
  `Papers.arxiv_2101_10818.transcendental_sin_goldenAngle`: transcendence of the cosine and sine
  of the golden angle `β = (1 - 1 / φ) * 2π`.

## Source correspondence

* `golden.tex` (Lemma, L50–57):
  `isAlgebraic_sin_iff_isAlgebraic_cos`, `transcendental_sin_iff_transcendental_cos`,
  `isAlgebraic_exp_I_mul_iff`, `transcendental_exp_I_mul_iff`.
* `golden.tex` (Theorem [Gelfond-Schneider], L61–62):
  `gelfond_schneider`.
* `golden.tex` (Proposition, L68–75):
  `transcendental_exp_I_mul_goldenArcAlpha`, `transcendental_cos_goldenArcAlpha`,
  `transcendental_sin_goldenArcAlpha`, `transcendental_cos_goldenAngle`,
  `transcendental_sin_goldenAngle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_10818

open Polynomial Complex

/-! ### Field operations and square-root closure on algebraic numbers -/

section AlgebraicFieldOps

/-- Sum of two algebraic elements over `ℚ` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_add {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x + y) :=
  ((isAlgebraic_iff_isIntegral.mp hx).add (isAlgebraic_iff_isIntegral.mp hy)).isAlgebraic

/-- Difference of two algebraic elements over `ℚ` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_sub {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x - y) :=
  ((isAlgebraic_iff_isIntegral.mp hx).sub (isAlgebraic_iff_isIntegral.mp hy)).isAlgebraic

/-- Product of two algebraic elements over `ℚ` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_mul {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x * y) :=
  ((isAlgebraic_iff_isIntegral.mp hx).mul (isAlgebraic_iff_isIntegral.mp hy)).isAlgebraic

/-- Negation of an algebraic element over `ℚ` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_neg {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (-x) :=
  (isAlgebraic_iff_isIntegral.mp hx).neg.isAlgebraic

/-- Natural power of an algebraic element over `ℚ` is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_pow {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (hx : IsAlgebraic ℚ x) (n : ℕ) : IsAlgebraic ℚ (x ^ n) :=
  ((isAlgebraic_iff_isIntegral.mp hx).pow n).isAlgebraic

/-- Inverse of an algebraic element in a `ℚ`-algebra field is algebraic over `ℚ`. -/
theorem isAlgebraic_rat_inv {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0
    simpa using isAlgebraic_zero
  · obtain ⟨p, hp0, hpeval⟩ := hx
    let : Invertible x := invertibleOfNonzero hx0
    refine ⟨p.reverse, Polynomial.reverse_eq_zero.not.mpr hp0, ?_⟩
    rw [aeval_def, ← invOf_eq_inv, Polynomial.eval₂_reverse_eq_zero_iff]
    exact hpeval

/-- If `x ^ 2` is algebraic over `ℚ` in a `ℚ`-algebra `A`, then `x` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_sq {A : Type*} [CommRing A] [Algebra ℚ A] {x : A}
    (h : IsAlgebraic ℚ (x ^ 2)) : IsAlgebraic ℚ x := by
  obtain ⟨p, hp_monic, hp_eval⟩ := isAlgebraic_iff_isIntegral.mp h
  refine IsIntegral.isAlgebraic ⟨p.comp (X ^ 2), ?_, ?_⟩
  · exact hp_monic.comp (monic_X_pow 2) (by simp)
  · rw [← aeval_def, aeval_comp, map_pow, aeval_X, aeval_def, hp_eval]

/-- `IsAlgebraic ℚ Complex.I`. -/
lemma isAlgebraic_rat_I : IsAlgebraic ℚ Complex.I :=
  isAlgebraic_of_sq (by rw [Complex.I_sq]; exact isAlgebraic_rat_neg isAlgebraic_one)

/-- `IsAlgebraic ℚ Real.goldenRatio`. -/
theorem isAlgebraic_rat_goldenRatio : IsAlgebraic ℚ Real.goldenRatio := by
  have h5 : IsAlgebraic ℚ (Real.sqrt 5) :=
    isAlgebraic_of_sq (by rw [Real.sq_sqrt (by norm_num)]; exact isAlgebraic_natCast 5)
  have hnum : IsAlgebraic ℚ ((1 : ℝ) + Real.sqrt 5) := isAlgebraic_rat_add isAlgebraic_one h5
  rw [Real.goldenRatio, div_eq_mul_inv]
  exact isAlgebraic_rat_mul hnum (isAlgebraic_rat_inv (isAlgebraic_natCast 2))

end AlgebraicFieldOps

/-! ### Algebraicity and transcendence of `sin x`, `cos x`, and `exp (i x)` -/

section TrigAlgebraic

/-- If `sin x` is algebraic over `ℚ`, then `cos x` is algebraic over `ℚ` (`golden.tex`, L53). -/
theorem isAlgebraic_cos_of_isAlgebraic_sin {x : ℝ} (h : IsAlgebraic ℚ (Real.sin x)) :
    IsAlgebraic ℚ (Real.cos x) := by
  refine isAlgebraic_of_sq ?_
  rw [Real.cos_sq']
  exact isAlgebraic_rat_sub isAlgebraic_one (isAlgebraic_rat_pow h 2)

/-- If `cos x` is algebraic over `ℚ`, then `sin x` is algebraic over `ℚ` (`golden.tex`, L53). -/
theorem isAlgebraic_sin_of_isAlgebraic_cos {x : ℝ} (h : IsAlgebraic ℚ (Real.cos x)) :
    IsAlgebraic ℚ (Real.sin x) := by
  refine isAlgebraic_of_sq ?_
  rw [Real.sin_sq]
  exact isAlgebraic_rat_sub isAlgebraic_one (isAlgebraic_rat_pow h 2)

/-- Given `x ∈ ℝ`, `sin x` and `cos x` are either both algebraic or both transcendental over `ℚ`
(`golden.tex`, Lemma, L50). -/
theorem isAlgebraic_sin_iff_isAlgebraic_cos {x : ℝ} :
    IsAlgebraic ℚ (Real.sin x) ↔ IsAlgebraic ℚ (Real.cos x) :=
  ⟨isAlgebraic_cos_of_isAlgebraic_sin, isAlgebraic_sin_of_isAlgebraic_cos⟩

/-- Transcendental form of `isAlgebraic_sin_iff_isAlgebraic_cos` (`golden.tex`, Lemma, L50). -/
theorem transcendental_sin_iff_transcendental_cos {x : ℝ} :
    Transcendental ℚ (Real.sin x) ↔ Transcendental ℚ (Real.cos x) :=
  not_congr isAlgebraic_sin_iff_isAlgebraic_cos

/-- Given `x ∈ ℝ`, `exp (x * I)` is algebraic over `ℚ` if and only if both `cos x` and `sin x`
are algebraic over `ℚ` (`golden.tex`, Lemma, L52–56). -/
theorem isAlgebraic_exp_I_mul_iff {x : ℝ} :
    IsAlgebraic ℚ (Complex.exp ((x : ℂ) * Complex.I)) ↔
      IsAlgebraic ℚ (Real.cos x) ∧ IsAlgebraic ℚ (Real.sin x) := by
  have heuler : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · intro hz
    have hstar : IsAlgebraic ℚ (starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I))) :=
      hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    have hstar_eq : starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      rw [heuler, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar_eq] at hstar
    rw [heuler] at hz
    have hcosC : IsAlgebraic ℚ ((Real.cos x : ℂ)) := by
      have hsum : ((Real.cos x : ℂ)) =
          (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) +
            ((Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I)) * ((2 : ℂ)⁻¹) := by
        ring
      rw [hsum]
      exact isAlgebraic_rat_mul (isAlgebraic_rat_add hz hstar)
        (isAlgebraic_rat_inv (isAlgebraic_natCast 2))
    have hsinC : IsAlgebraic ℚ ((Real.sin x : ℂ)) := by
      have hdiff : ((Real.sin x : ℂ)) =
          (((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) -
            ((Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I)) *
              ((2 : ℂ) * Complex.I)⁻¹ := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]
        ring
      rw [hdiff]
      exact isAlgebraic_rat_mul (isAlgebraic_rat_sub hz hstar)
        (isAlgebraic_rat_inv (isAlgebraic_rat_mul (isAlgebraic_natCast 2) isAlgebraic_rat_I))
    exact ⟨(isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp hcosC,
      (isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp hsinC⟩
  · rintro ⟨hcos, hsin⟩
    rw [heuler]
    exact isAlgebraic_rat_add hcos.algebraMap
      (isAlgebraic_rat_mul hsin.algebraMap isAlgebraic_rat_I)

/-- Given `x ∈ ℝ`, `exp (x * I)` is transcendental over `ℚ` if and only if either `cos x` or
`sin x` is transcendental over `ℚ` (`golden.tex`, Lemma, L52). -/
theorem transcendental_exp_I_mul_iff {x : ℝ} :
    Transcendental ℚ (Complex.exp ((x : ℂ) * Complex.I)) ↔
      Transcendental ℚ (Real.cos x) ∨ Transcendental ℚ (Real.sin x) := by
  rw [Transcendental, Transcendental, Transcendental, isAlgebraic_exp_I_mul_iff, not_and_or]

end TrigAlgebraic

/-! ### Gelfond–Schneider and transcendence of the golden angle -/

section GoldenAngleTranscendence

/-- **Gelfond–Schneider theorem** (`golden.tex`, Theorem, L61–62): for algebraic numbers
`a, b ∈ ℂ` with `a ∉ {0, 1}` and `b ∉ ℚ`, the principal power `a ^ b` is transcendental. -/
theorem gelfond_schneider {a b : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hb : IsAlgebraic ℚ b) (hbq : ∀ q : ℚ, b ≠ q) : Transcendental ℚ (a ^ b) :=
  TauCeti.transcendental_cpow ha ha0 ha1 hb hbq

/-- The complex exponential `z = exp(2π i / φ) = exp(α i)` is transcendental over `ℚ`
(`golden.tex`, Proposition proof, L71–74). -/
theorem transcendental_exp_I_mul_goldenArcAlpha :
    Transcendental ℚ (Complex.exp ((goldenArcAlpha : ℂ) * Complex.I)) := by
  intro hz
  set l : ℂ := (goldenArcAlpha : ℂ) * Complex.I
  have hl : l ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr goldenArcAlpha_pos.ne') Complex.I_ne_zero
  set φC : ℂ := (Real.goldenRatio : ℂ)
  have hφC : IsAlgebraic ℚ φC := isAlgebraic_rat_goldenRatio.algebraMap
  have hφC_irr : ∀ q : ℚ, φC ≠ q := by
    intro q hq
    apply Real.goldenRatio_irrational ⟨q, ?_⟩
    exact Complex.ofReal_injective (by simpa [φC] using hq.symm)
  have htrans := TauCeti.transcendental_exp_mul hl hz hφC hφC_irr
  have hprod : φC * l = 2 * (Real.pi : ℂ) * Complex.I := by
    have hphi_ne : (Real.goldenRatio : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
    have hmul_inv : (Real.goldenRatio : ℂ) * (1 / (Real.goldenRatio : ℂ)) = 1 :=
      mul_one_div_cancel hphi_ne
    calc φC * l
      _ = ((Real.goldenRatio : ℂ) * (1 / (Real.goldenRatio : ℂ))) *
            (2 * (Real.pi : ℂ) * Complex.I) := by
          simp only [φC, l, goldenArcAlpha_def, Complex.ofReal_mul, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
      _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [hmul_inv, one_mul]
  rw [hprod, Complex.exp_two_pi_mul_I] at htrans
  exact htrans isAlgebraic_one

/-- `cos α` is transcendental over `ℚ` for `α = 2π / φ` (`golden.tex`, L71). -/
theorem transcendental_cos_goldenArcAlpha : Transcendental ℚ (Real.cos goldenArcAlpha) := by
  have h := transcendental_exp_I_mul_iff.mp transcendental_exp_I_mul_goldenArcAlpha
  rcases h with hcos | hsin
  · exact hcos
  · exact transcendental_sin_iff_transcendental_cos.mp hsin

/-- `sin α` is transcendental over `ℚ` for `α = 2π / φ` (`golden.tex`, L71). -/
theorem transcendental_sin_goldenArcAlpha : Transcendental ℚ (Real.sin goldenArcAlpha) :=
  transcendental_sin_iff_transcendental_cos.mpr transcendental_cos_goldenArcAlpha

/-- The cosine of the golden angle `β = (1 - 1 / φ) * 2π` is transcendental over `ℚ`
(`golden.tex`, Proposition, L68–75). -/
theorem transcendental_cos_goldenAngle : Transcendental ℚ (Real.cos goldenAngle) := by
  rw [cos_goldenAngle_eq]
  exact transcendental_cos_goldenArcAlpha

/-- The sine of the golden angle `β = (1 - 1 / φ) * 2π` is transcendental over `ℚ`
(`golden.tex`, Proposition, L68–75). -/
theorem transcendental_sin_goldenAngle : Transcendental ℚ (Real.sin goldenAngle) := by
  rw [sin_goldenAngle_eq]
  intro halg
  exact transcendental_sin_goldenArcAlpha (by simpa using isAlgebraic_rat_neg halg)

end GoldenAngleTranscendence

end Papers.arxiv_2101_10818
