module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326v1, https://arxiv.org/abs/2106.05326v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier, Hilbert, and Plemelj-Sokhotsky Operators for Wiener-Hopf Equations

This module formalizes Sections 2.1 and 2.3 of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326v1`), under standard
Lean axioms.

## Main declarations
- `fourierFwd`, `fourierInv`: forward and inverse Fourier transforms in the angular-frequency
  physics/finance convention, bridged to Mathlib's `𝓕` and `𝓕⁻`, with Fourier inversion
  `fourierInv_fourierFwd`.
- `projPos`, `projNeg`, `projAbove`, `projBelow`, `heaviside`: half-axis indicator projections
  and parameterized Heaviside step function.
- `fourierPos`, `fourierNeg`, `fourierAbove`, `fourierBelow`, `laplaceTransform`: half-range
  Fourier transforms and unilateral Laplace transform relation.
- `fourierFwd_shift`, `fourierFwd_mul_exp`, `fourierFwd_convolution`: translation, modulation,
  and convolution theorems.
- `realSign`, `iHilbertFourier`, `plemeljPos`, `plemeljNeg`, `shiftedPlemeljPos`,
  `shiftedPlemeljNeg`: Fourier-space Hilbert multiplier, Plemelj-Sokhotsky projection operators,
  involution/eigenfunction identities, shifted identities, and asymptotic limits as `a → ±∞`.

## Source correspondence
- Section 2.1 (`sec:Four_trans`): Eqs. `(2.1)`--`(2.10)` (`fourierFwd`, `fourierInv`, `projPos`,
  `projNeg`, `fourierPos`, `fourierNeg`, `laplaceTransform`, `heaviside`, and decomposition
  identities).
- Section 2.3: Eqs. `(2.17)`--`(2.44)` (`fourierFwd_convolution`, `iHilbertFourier`,
  `plemeljPos`, `plemeljNeg`, `shiftedPlemeljPos`, `shiftedPlemeljNeg`, eigenfunction and
  idempotence relations, and limits as `a → -∞` and `a → +∞`).

## Formalization notes
No mathematical discrepancies in Sections 2.1 and 2.3. Note that `iHilbertFourier` is defined
directly via the Fourier-space multiplier Eq. `(2.24)` rather than the Cauchy principal value
integral Eq. `(2.17)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped FourierTransform Topology Convolution

namespace Papers.arxiv_2106_05326

/-! ### Forward and Inverse Fourier Transforms -/

/-- Forward Fourier transform in the angular-frequency physics/finance convention:
`𝓕[f](ξ) = ∫ x, f(x) exp(i ξ x) dx`. -/
noncomputable def fourierFwd (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding lemma for `fourierFwd`. -/
theorem fourierFwd_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierFwd f ξ = ∫ x : ℝ, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Pointwise evaluation of `fourierFwd`. -/
@[simp, grind =]
theorem fourierFwd_apply (f : ℝ → ℂ) (ξ : ℝ) :
    fourierFwd f ξ = ∫ x : ℝ, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Inverse Fourier transform in the angular-frequency physics/finance convention:
`𝓕⁻¹[g](x) = (1 / (2π)) ∫ ξ, g(ξ) exp(-i x ξ) dξ`. -/
noncomputable def fourierInv (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ ξ : ℝ, g ξ * Complex.exp (-Complex.I * x * ξ)

/-- Definitional unfolding lemma for `fourierInv`. -/
theorem fourierInv_def (g : ℝ → ℂ) (x : ℝ) :
    fourierInv g x = (1 / (2 * Real.pi)) * ∫ ξ : ℝ, g ξ * Complex.exp (-Complex.I * x * ξ) := rfl

/-- Pointwise evaluation of `fourierInv`. -/
@[simp, grind =]
theorem fourierInv_apply (g : ℝ → ℂ) (x : ℝ) :
    fourierInv g x = (1 / (2 * Real.pi)) * ∫ ξ : ℝ, g ξ * Complex.exp (-Complex.I * x * ξ) := rfl

/-- Bridge expressing `fourierFwd` in terms of Mathlib's `𝓕` (`Real.fourierIntegral`). -/
theorem fourierFwd_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    fourierFwd f ξ = 𝓕 f (-ξ / (2 * Real.pi)) := by
  rw [fourierFwd_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hpi]

/-- Bridge expressing Mathlib's `𝓕` in terms of `fourierFwd`. -/
theorem fourier_eq_fourierFwd (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = fourierFwd f (-2 * Real.pi * w) := by
  rw [fourierFwd_eq_fourier]
  have hw : -(-2 * Real.pi * w) / (2 * Real.pi) = w := by field_simp [Real.pi_ne_zero]
  rw [hw]

/-- Bridge expressing `fourierInv` in terms of Mathlib's `𝓕⁻`. -/
theorem fourierInv_eq_fourierInv (g : ℝ → ℂ) (x : ℝ) :
    fourierInv g x = (1 / (2 * Real.pi)) * 𝓕⁻ g (-x / (2 * Real.pi)) := by
  rw [fourierInv_def, Real.fourierInv_eq']; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Real.inner_apply]; push_cast; field_simp [hpi]

/-- Fourier inversion formula in the angular-frequency convention at points of continuity. -/
theorem fourierInv_fourierFwd {f : ℝ → ℂ} (hf : Integrable f) (h𝓕f : Integrable (𝓕 f))
    {x : ℝ} (hx : ContinuousAt f x) : fourierInv (fourierFwd f) x = f x := by
  have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let h : ℝ → ℂ := fun w ↦ Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) • 𝓕 f w
  have h_eq : ∀ ξ : ℝ,
      fourierFwd f ξ * Complex.exp (-Complex.I * x * ξ) = h (-(2 * Real.pi)⁻¹ * ξ) := by
    intro ξ
    rw [fourierFwd_eq_fourier]
    change 𝓕 f (-ξ / (2 * Real.pi)) * Complex.exp (-Complex.I * ↑x * ↑ξ) =
      Complex.exp (↑(2 * Real.pi * inner ℝ (-(2 * Real.pi)⁻¹ * ξ) x) * Complex.I) *
        𝓕 f (-(2 * Real.pi)⁻¹ * ξ)
    rw [mul_comm]
    congr 1
    · congr 1; rw [Real.inner_apply]; push_cast; field_simp [h2piC]
    · have harg : -ξ / (2 * Real.pi) = -(2 * Real.pi)⁻¹ * ξ := by
        rw [div_eq_mul_inv]; ring
      rw [harg]
  have hint : ∫ ξ : ℝ, fourierFwd f ξ * Complex.exp (-Complex.I * x * ξ) =
      (2 * Real.pi : ℂ) * 𝓕⁻ (𝓕 f) x := by
    simp_rw [h_eq]
    rw [Measure.integral_comp_mul_left h (-(2 * Real.pi)⁻¹)]
    have habs : |(-(2 * Real.pi)⁻¹)⁻¹| = 2 * Real.pi := by
      rw [neg_inv, inv_inv, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    rw [habs, Complex.real_smul, Real.fourierInv_eq']
    congr 1; push_cast; rfl
  rw [fourierInv_def, hint, ← mul_assoc, one_div_mul_cancel h2piC, one_mul]
  exact hf.fourierInv_fourier_eq h𝓕f hx

/-- Global Fourier inversion formula for continuous integrable functions with integrable `𝓕 f`. -/
theorem fourierInv_fourierFwd_eq {f : ℝ → ℂ} (hcont : Continuous f) (hf : Integrable f)
    (h𝓕f : Integrable (𝓕 f)) : fourierInv (fourierFwd f) = f := by
  ext x; exact fourierInv_fourierFwd hf h𝓕f hcont.continuousAt

/-! ### Half-Axis Projections and Heaviside Step Function -/

/-- Projection onto the non-negative half-axis `[0, +∞)`. -/
noncomputable def projPos (f : ℝ → ℂ) : ℝ → ℂ := (Set.Ici (0 : ℝ)).indicator f

/-- Definitional unfolding lemma for `projPos`. -/
theorem projPos_def (f : ℝ → ℂ) : projPos f = (Set.Ici (0 : ℝ)).indicator f := rfl

/-- Pointwise evaluation of `projPos`. -/
@[simp, grind =]
theorem projPos_apply (f : ℝ → ℂ) (x : ℝ) : projPos f x = (Set.Ici (0 : ℝ)).indicator f x := rfl

/-- Projection onto the strictly negative half-axis `(-∞, 0)`. -/
noncomputable def projNeg (f : ℝ → ℂ) : ℝ → ℂ := (Set.Iio (0 : ℝ)).indicator f

/-- Definitional unfolding lemma for `projNeg`. -/
theorem projNeg_def (f : ℝ → ℂ) : projNeg f = (Set.Iio (0 : ℝ)).indicator f := rfl

/-- Pointwise evaluation of `projNeg`. -/
@[simp, grind =]
theorem projNeg_apply (f : ℝ → ℂ) (x : ℝ) : projNeg f x = (Set.Iio (0 : ℝ)).indicator f x := rfl

/-- Pointwise decomposition `f₊(x) + f₋(x) = f(x)` on all of `ℝ`. -/
theorem projPos_add_projNeg (f : ℝ → ℂ) (x : ℝ) : projPos f x + projNeg f x = f x := by
  simp only [projPos_apply, projNeg_apply, Set.indicator]
  split_ifs with h1 h2 h2
  · exact absurd h2 (not_lt.mpr h1)
  · exact add_zero (f x)
  · exact zero_add (f x)
  · exact absurd (lt_or_ge x 0) (not_or.mpr ⟨h2, h1⟩)

/-- Idempotence of `projPos`. -/
@[simp]
theorem projPos_idempotent (f : ℝ → ℂ) : projPos (projPos f) = projPos f := by
  ext x; simp [projPos_def, Set.indicator_indicator]

/-- Idempotence of `projNeg`. -/
@[simp]
theorem projNeg_idempotent (f : ℝ → ℂ) : projNeg (projNeg f) = projNeg f := by
  ext x; simp [projNeg_def, Set.indicator_indicator]

/-- Projection onto the open upper half-axis `(a, +∞)`. -/
noncomputable def projAbove (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := (Set.Ioi a).indicator f

/-- Definitional unfolding lemma for `projAbove`. -/
theorem projAbove_def (a : ℝ) (f : ℝ → ℂ) : projAbove a f = (Set.Ioi a).indicator f := rfl

/-- Pointwise evaluation of `projAbove`. -/
@[simp, grind =]
theorem projAbove_apply (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    projAbove a f x = (Set.Ioi a).indicator f x := rfl

/-- Projection onto the closed lower half-axis `(-∞, a]`. -/
noncomputable def projBelow (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := (Set.Iic a).indicator f

/-- Definitional unfolding lemma for `projBelow`. -/
theorem projBelow_def (a : ℝ) (f : ℝ → ℂ) : projBelow a f = (Set.Iic a).indicator f := rfl

/-- Pointwise evaluation of `projBelow`. -/
@[simp, grind =]
theorem projBelow_apply (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    projBelow a f x = (Set.Iic a).indicator f x := rfl

/-- Pointwise decomposition `projAbove a f x + projBelow a f x = f x` on all of `ℝ`. -/
theorem projAbove_add_projBelow (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    projAbove a f x + projBelow a f x = f x := by
  simp only [projAbove_apply, projBelow_apply, Set.indicator]
  split_ifs with h1 h2 h2
  · exact absurd h2 (not_le.mpr h1)
  · exact add_zero (f x)
  · exact zero_add (f x)
  · exact absurd (le_or_gt x a) (not_or.mpr ⟨h2, h1⟩)

/-- Heaviside step function `Θ(x)` parameterized by its value `c` at `x = 0`. -/
noncomputable def heaviside (c : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then 1 else if x < 0 then 0 else c

/-- Definitional unfolding lemma for `heaviside`. -/
theorem heaviside_def (c : ℂ) (x : ℝ) :
    heaviside c x = if 0 < x then 1 else if x < 0 then 0 else c := rfl

/-- Pointwise evaluation of `heaviside`. -/
@[simp, grind =]
theorem heaviside_apply (c : ℂ) (x : ℝ) :
    heaviside c x = if 0 < x then 1 else if x < 0 then 0 else c := rfl

/-- `heaviside c x = 1` for `0 < x`. -/
theorem heaviside_pos (c : ℂ) {x : ℝ} (hx : 0 < x) : heaviside c x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `heaviside c x = 0` for `x < 0`. -/
theorem heaviside_neg (c : ℂ) {x : ℝ} (hx : x < 0) : heaviside c x = 0 := by
  rw [heaviside_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `heaviside c 0 = c`. -/
theorem heaviside_zero (c : ℂ) : heaviside c 0 = c := by simp

/-! ### Half-Range Fourier Transforms and Laplace Transform -/

/-- Positive half-range Fourier transform `𝓕[f₊](ξ) = ∫_{0}^{∞} f(x) exp(i ξ x) dx`. -/
noncomputable def fourierPos (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding lemma for `fourierPos`. -/
theorem fourierPos_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPos f ξ = ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Pointwise evaluation of `fourierPos`. -/
@[simp, grind =]
theorem fourierPos_apply (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPos f ξ = ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Negative half-range Fourier transform `𝓕[f₋](ξ) = ∫_{-∞}^{0} f(x) exp(i ξ x) dx`. -/
noncomputable def fourierNeg (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in Set.Iic (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding lemma for `fourierNeg`. -/
theorem fourierNeg_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierNeg f ξ = ∫ x in Set.Iic (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Pointwise evaluation of `fourierNeg`. -/
@[simp, grind =]
theorem fourierNeg_apply (f : ℝ → ℂ) (ξ : ℝ) :
    fourierNeg f ξ = ∫ x in Set.Iic (0 : ℝ), f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Upper shifted half-range Fourier transform on `(a, +∞)`. -/
noncomputable def fourierAbove (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in Set.Ioi a, f x * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding lemma for `fourierAbove`. -/
theorem fourierAbove_def (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierAbove a f ξ = ∫ x in Set.Ioi a, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Pointwise evaluation of `fourierAbove`. -/
@[simp, grind =]
theorem fourierAbove_apply (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierAbove a f ξ = ∫ x in Set.Ioi a, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Lower shifted half-range Fourier transform on `(-∞, a]`. -/
noncomputable def fourierBelow (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x in Set.Iic a, f x * Complex.exp (Complex.I * ξ * x)

/-- Definitional unfolding lemma for `fourierBelow`. -/
theorem fourierBelow_def (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierBelow a f ξ = ∫ x in Set.Iic a, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Pointwise evaluation of `fourierBelow`. -/
@[simp, grind =]
theorem fourierBelow_apply (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierBelow a f ξ = ∫ x in Set.Iic a, f x * Complex.exp (Complex.I * ξ * x) := rfl

/-- Unilateral Laplace transform `𝓛[f](s) = ∫_{0}^{∞} f(x) exp(-s x) dx`. -/
noncomputable def laplaceTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-s * x)

/-- Definitional unfolding lemma for `laplaceTransform`. -/
theorem laplaceTransform_def (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform f s = ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-s * x) := rfl

/-- Pointwise evaluation of `laplaceTransform`. -/
@[simp, grind =]
theorem laplaceTransform_apply (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform f s = ∫ x in Set.Ioi (0 : ℝ), f x * Complex.exp (-s * x) := rfl

/-- `fourierPos f ξ` equals the full Fourier transform of `projPos f`. -/
theorem fourierPos_eq_fourierFwd_projPos (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPos f ξ = fourierFwd (projPos f) ξ := by
  rw [fourierPos_def, fourierFwd_def, projPos_def]
  have hind : (fun x : ℝ ↦ (Set.Ici (0 : ℝ)).indicator f x * Complex.exp (Complex.I * ξ * x)) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
    ext x; exact (Set.indicator_mul_const (Set.Ici (0 : ℝ)) f _ x).symm
  rw [hind, integral_indicator measurableSet_Ici]
  exact setIntegral_congr_set Ioi_ae_eq_Ici

/-- `fourierNeg f ξ` equals the full Fourier transform of `projNeg f`. -/
theorem fourierNeg_eq_fourierFwd_projNeg (f : ℝ → ℂ) (ξ : ℝ) :
    fourierNeg f ξ = fourierFwd (projNeg f) ξ := by
  rw [fourierNeg_def, fourierFwd_def, projNeg_def]
  have hind : (fun x : ℝ ↦ (Set.Iio (0 : ℝ)).indicator f x * Complex.exp (Complex.I * ξ * x)) =
      (Set.Iio (0 : ℝ)).indicator (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
    ext x; exact (Set.indicator_mul_const (Set.Iio (0 : ℝ)) f _ x).symm
  rw [hind, integral_indicator measurableSet_Iio]
  exact setIntegral_congr_set Iio_ae_eq_Iic.symm

/-- `fourierAbove a f ξ` equals `fourierFwd (projAbove a f) ξ`. -/
theorem fourierAbove_eq_fourierFwd_projAbove (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierAbove a f ξ = fourierFwd (projAbove a f) ξ := by
  rw [fourierAbove_def, fourierFwd_def, projAbove_def]
  have hind : (fun x : ℝ ↦ (Set.Ioi a).indicator f x * Complex.exp (Complex.I * ξ * x)) =
      (Set.Ioi a).indicator (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
    ext x; exact (Set.indicator_mul_const (Set.Ioi a) f _ x).symm
  rw [hind, integral_indicator measurableSet_Ioi]

/-- `fourierBelow a f ξ` equals `fourierFwd (projBelow a f) ξ`. -/
theorem fourierBelow_eq_fourierFwd_projBelow (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierBelow a f ξ = fourierFwd (projBelow a f) ξ := by
  rw [fourierBelow_def, fourierFwd_def, projBelow_def]
  have hind : (fun x : ℝ ↦ (Set.Iic a).indicator f x * Complex.exp (Complex.I * ξ * x)) =
      (Set.Iic a).indicator (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
    ext x; exact (Set.indicator_mul_const (Set.Iic a) f _ x).symm
  rw [hind, integral_indicator measurableSet_Iic]

private lemma integrable_mul_cexp {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
  have hconv := (Real.fourierIntegral_convergent_iff (μ := volume) (-ξ / (2 * Real.pi))).2 hf
  refine hconv.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Real.inner_apply]; push_cast; field_simp [hpi]

/-- Additive Plemelj-Sokhotsky relation: `𝓕[f₊](ξ) + 𝓕[f₋](ξ) = 𝓕[f](ξ)`. -/
theorem fourierPos_add_fourierNeg {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    fourierPos f ξ + fourierNeg f ξ = fourierFwd f ξ := by
  have hint := integrable_mul_cexp hf ξ
  rw [fourierPos_def, fourierNeg_def, fourierFwd_def, add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]

/-- Shifted additive decomposition `fourierAbove a f ξ + fourierBelow a f ξ = fourierFwd f ξ`. -/
theorem fourierAbove_add_fourierBelow (a : ℝ) {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    fourierAbove a f ξ + fourierBelow a f ξ = fourierFwd f ξ := by
  have hint := integrable_mul_cexp hf ξ
  rw [fourierAbove_def, fourierBelow_def, fourierFwd_def, add_comm,
    ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]

/-- Positive half-range Fourier transform as a Laplace transform evaluated at `s = -i ξ`. -/
theorem fourierPos_eq_laplaceTransform (f : ℝ → ℂ) (ξ : ℝ) :
    fourierPos f ξ = laplaceTransform f (-Complex.I * ξ) := by
  rw [fourierPos_def, laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
  congr 2; ring

/-! ### Shift, Modulation, and Convolution Theorems -/

/-- Shift theorem: `𝓕[x ↦ f(x + a)](ξ) = 𝓕[f](ξ) exp(-i a ξ)`. -/
theorem fourierFwd_shift (f : ℝ → ℂ) (a ξ : ℝ) :
    fourierFwd (fun x ↦ f (x + a)) ξ = fourierFwd f ξ * Complex.exp (-Complex.I * a * ξ) := by
  rw [fourierFwd_def, fourierFwd_def, ← integral_mul_const]
  let φ : ℝ → ℂ := fun u ↦ f u * Complex.exp (Complex.I * ξ * u) * Complex.exp (-Complex.I * a * ξ)
  have hsub : (∫ u : ℝ, φ u) = ∫ x : ℝ, φ (x + a) := (integral_add_right_eq_self φ a).symm
  change (∫ x : ℝ, f (x + a) * Complex.exp (Complex.I * ↑ξ * ↑x)) = ∫ u : ℝ, φ u
  rw [hsub]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [φ]
  rw [mul_assoc (f (x + a)), ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Modulation theorem: `𝓕[x ↦ f(x) exp(-i a x)](ξ) = 𝓕[f](ξ - a)`. -/
theorem fourierFwd_mul_exp (f : ℝ → ℂ) (a ξ : ℝ) :
    fourierFwd (fun x ↦ f x * Complex.exp (-Complex.I * a * x)) ξ = fourierFwd f (ξ - a) := by
  rw [fourierFwd_def, fourierFwd_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Convolution theorem: `𝓕[f * g](ξ) = 𝓕[f](ξ) 𝓕[g](ξ)` for integrable functions. -/
theorem fourierFwd_convolution {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    fourierFwd (MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) ξ =
      fourierFwd f ξ * fourierFwd g ξ := by
  rw [fourierFwd_eq_fourier, fourierFwd_eq_fourier, fourierFwd_eq_fourier]
  exact Real.fourier_mul_convolution_eq hf hg (-ξ / (2 * Real.pi))

/-! ### Hilbert Multiplier and Plemelj-Sokhotsky Operators -/

/-- Real signum function `sgn(x) ∈ {-1, 0, 1}`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding lemma for `realSign`. -/
theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- Pointwise evaluation of `realSign`. -/
@[simp, grind =]
theorem realSign_apply (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- `realSign x = 1` for `0 < x`. -/
theorem realSign_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `realSign x = -1` for `x < 0`. -/
theorem realSign_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  rw [realSign_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `realSign 0 = 0`. -/
theorem realSign_zero : realSign 0 = 0 := by simp

/-- Relationship between `realSign` and the symmetric Heaviside function `heaviside (1 / 2)`. -/
theorem realSign_eq_two_mul_heaviside_half_sub_one (x : ℝ) :
    (realSign x : ℂ) = 2 * heaviside (1 / 2) x - 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSign_neg hx, heaviside_neg _ hx]; norm_num
  · rw [realSign_zero, heaviside_zero]; norm_num
  · rw [realSign_pos hx, heaviside_pos _ hx]; norm_num

/-- Fourier-space Hilbert multiplier operator `i ℋ[g](ξ) = 𝓕[x ↦ sgn(x) 𝓕⁻¹[g](x)](ξ)`. -/
noncomputable def iHilbertFourier (g : ℝ → ℂ) : ℝ → ℂ :=
  fun ξ ↦ fourierFwd (fun x ↦ (realSign x : ℂ) * fourierInv g x) ξ

/-- Definitional unfolding lemma for `iHilbertFourier`. -/
theorem iHilbertFourier_def (g : ℝ → ℂ) (ξ : ℝ) :
    iHilbertFourier g ξ = fourierFwd (fun x ↦ (realSign x : ℂ) * fourierInv g x) ξ := rfl

/-- Pointwise evaluation of `iHilbertFourier`. -/
@[simp, grind =]
theorem iHilbertFourier_apply (g : ℝ → ℂ) (ξ : ℝ) :
    iHilbertFourier g ξ = fourierFwd (fun x ↦ (realSign x : ℂ) * fourierInv g x) ξ := rfl

/-- Positive Plemelj-Sokhotsky operator `P₊(g)(ξ) = (1 / 2) (g(ξ) + i ℋ[g](ξ))`. -/
noncomputable def plemeljPos (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (g ξ + iH g ξ)

/-- Definitional unfolding lemma for `plemeljPos`. -/
theorem plemeljPos_def (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljPos iH g ξ = (1 / 2 : ℂ) * (g ξ + iH g ξ) := rfl

/-- Pointwise evaluation of `plemeljPos`. -/
@[simp, grind =]
theorem plemeljPos_apply (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljPos iH g ξ = (1 / 2 : ℂ) * (g ξ + iH g ξ) := rfl

/-- Negative Plemelj-Sokhotsky operator `P₋(g)(ξ) = (1 / 2) (g(ξ) - i ℋ[g](ξ))`. -/
noncomputable def plemeljNeg (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (g ξ - iH g ξ)

/-- Definitional unfolding lemma for `plemeljNeg`. -/
theorem plemeljNeg_def (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljNeg iH g ξ = (1 / 2 : ℂ) * (g ξ - iH g ξ) := rfl

/-- Pointwise evaluation of `plemeljNeg`. -/
@[simp, grind =]
theorem plemeljNeg_apply (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljNeg iH g ξ = (1 / 2 : ℂ) * (g ξ - iH g ξ) := rfl

/-- Shifted positive Plemelj-Sokhotsky operator around split point `a`. -/
noncomputable def shiftedPlemeljPos (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    (g ξ + Complex.exp (Complex.I * a * ξ) * iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ)

/-- Definitional unfolding lemma for `shiftedPlemeljPos`. -/
theorem shiftedPlemeljPos_def (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    shiftedPlemeljPos a iH g ξ = (1 / 2 : ℂ) *
      (g ξ + Complex.exp (Complex.I * a * ξ) *
        iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ) := rfl

/-- Pointwise evaluation of `shiftedPlemeljPos`. -/
@[simp, grind =]
theorem shiftedPlemeljPos_apply (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    shiftedPlemeljPos a iH g ξ = (1 / 2 : ℂ) *
      (g ξ + Complex.exp (Complex.I * a * ξ) *
        iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ) := rfl

/-- Shifted negative Plemelj-Sokhotsky operator around split point `a`. -/
noncomputable def shiftedPlemeljNeg (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    (g ξ - Complex.exp (Complex.I * a * ξ) * iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ)

/-- Definitional unfolding lemma for `shiftedPlemeljNeg`. -/
theorem shiftedPlemeljNeg_def (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    shiftedPlemeljNeg a iH g ξ = (1 / 2 : ℂ) *
      (g ξ - Complex.exp (Complex.I * a * ξ) *
        iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ) := rfl

/-- Pointwise evaluation of `shiftedPlemeljNeg`. -/
@[simp, grind =]
theorem shiftedPlemeljNeg_apply (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    shiftedPlemeljNeg a iH g ξ = (1 / 2 : ℂ) *
      (g ξ - Complex.exp (Complex.I * a * ξ) *
        iH (fun η ↦ g η * Complex.exp (-Complex.I * a * η)) ξ) := rfl

/-- Unconditional sum identity `plemeljPos iH g ξ + plemeljNeg iH g ξ = g ξ`. -/
theorem plemeljPos_add_plemeljNeg (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljPos iH g ξ + plemeljNeg iH g ξ = g ξ := by
  simp only [plemeljPos_apply, plemeljNeg_apply]; ring

/-- Unconditional shifted sum identity `shiftedPlemeljPos + shiftedPlemeljNeg = g`. -/
theorem shiftedPlemeljPos_add_shiftedPlemeljNeg
    (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    shiftedPlemeljPos a iH g ξ + shiftedPlemeljNeg a iH g ξ = g ξ := by
  simp only [shiftedPlemeljPos_apply, shiftedPlemeljNeg_apply]; ring

/-- Unconditional difference identity `plemeljPos iH g ξ - plemeljNeg iH g ξ = iH g ξ`. -/
theorem plemeljPos_sub_plemeljNeg (iH : (ℝ → ℂ) → (ℝ → ℂ)) (g : ℝ → ℂ) (ξ : ℝ) :
    plemeljPos iH g ξ - plemeljNeg iH g ξ = iH g ξ := by
  simp only [plemeljPos_apply, plemeljNeg_apply]; ring

/-- Eigenfunction relation `iH (plemeljPos iH g) = plemeljPos iH g` for linear involutive `iH`. -/
theorem iH_plemeljPos {iH : (ℝ → ℂ) → (ℝ → ℂ)}
    (hadd : ∀ u v, iH (u + v) = iH u + iH v) (hsmul : ∀ (c : ℂ) u, iH (c • u) = c • iH u)
    {g : ℝ → ℂ} (hinv : iH (iH g) = g) :
    iH (plemeljPos iH g) = plemeljPos iH g := by
  have hfun : plemeljPos iH g = (1 / 2 : ℂ) • (g + iH g) := by ext ξ; simp [plemeljPos_apply]
  rw [hfun, hsmul, hadd, hinv, add_comm]

/-- Eigenfunction relation `iH (plemeljNeg iH g) = -plemeljNeg iH g` for linear involutive `iH`. -/
theorem iH_plemeljNeg {iH : (ℝ → ℂ) → (ℝ → ℂ)}
    (hadd : ∀ u v, iH (u + v) = iH u + iH v) (hsmul : ∀ (c : ℂ) u, iH (c • u) = c • iH u)
    {g : ℝ → ℂ} (hinv : iH (iH g) = g) :
    iH (plemeljNeg iH g) = -plemeljNeg iH g := by
  have hsub : ∀ u v, iH (u - v) = iH u - iH v := fun u v ↦ by
    rw [sub_eq_add_neg, hadd, ← neg_one_smul ℂ v, hsmul, neg_one_smul, ← sub_eq_add_neg]
  have hfun : plemeljNeg iH g = (1 / 2 : ℂ) • (g - iH g) := by ext ξ; simp [plemeljNeg_apply]
  rw [hfun, hsmul, hsub, hinv]
  ext ξ; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Idempotence of `plemeljPos iH` when `iH` is linear and involutive on `g`. -/
theorem plemeljPos_idempotent {iH : (ℝ → ℂ) → (ℝ → ℂ)}
    (hadd : ∀ u v, iH (u + v) = iH u + iH v) (hsmul : ∀ (c : ℂ) u, iH (c • u) = c • iH u)
    {g : ℝ → ℂ} (hinv : iH (iH g) = g) :
    plemeljPos iH (plemeljPos iH g) = plemeljPos iH g := by
  ext ξ; simp only [plemeljPos_apply]; rw [iH_plemeljPos hadd hsmul hinv, plemeljPos_apply]; ring

/-- Idempotence of `plemeljNeg iH` when `iH` is linear and involutive on `g`. -/
theorem plemeljNeg_idempotent {iH : (ℝ → ℂ) → (ℝ → ℂ)}
    (hadd : ∀ u v, iH (u + v) = iH u + iH v) (hsmul : ∀ (c : ℂ) u, iH (c • u) = c • iH u)
    {g : ℝ → ℂ} (hinv : iH (iH g) = g) :
    plemeljNeg iH (plemeljNeg iH g) = plemeljNeg iH g := by
  ext ξ; simp only [plemeljNeg_apply]
  rw [iH_plemeljNeg hadd hsmul hinv, Pi.neg_apply, plemeljNeg_apply]; ring

/-- Subtractive Plemelj-Sokhotsky identity:
`i ℋ[𝓕[f]](ξ) = 𝓕[f₊](ξ) - 𝓕[f₋](ξ)` when `𝓕⁻¹[𝓕[f]] = f`. -/
theorem iHilbertFourier_fourierFwd {f : ℝ → ℂ} (hf : Integrable f)
    (hinv : fourierInv (fourierFwd f) = f) (ξ : ℝ) :
    iHilbertFourier (fourierFwd f) ξ = fourierPos f ξ - fourierNeg f ξ := by
  rw [iHilbertFourier_apply, hinv, fourierPos_eq_fourierFwd_projPos,
    fourierNeg_eq_fourierFwd_projNeg, fourierFwd_def, fourierFwd_def, fourierFwd_def]
  have h1 : Integrable (fun x : ℝ ↦ projPos f x * Complex.exp (Complex.I * ξ * x)) :=
    integrable_mul_cexp (hf.indicator measurableSet_Ici) ξ
  have h2 : Integrable (fun x : ℝ ↦ projNeg f x * Complex.exp (Complex.I * ξ * x)) :=
    integrable_mul_cexp (hf.indicator measurableSet_Iio) ξ
  rw [← integral_sub h1 h2]; refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]; have hset : {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} := by ext x; simp
    rw [hset]; exact measure_singleton (0 : ℝ)
  filter_upwards [hne] with x hx
  change ↑(realSign x) * f x * Complex.exp (Complex.I * ↑ξ * ↑x) =
    projPos f x * Complex.exp (Complex.I * ↑ξ * ↑x) -
      projNeg f x * Complex.exp (Complex.I * ↑ξ * ↑x)
  rw [projPos_apply, projNeg_apply]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [realSign_neg hlt, Set.indicator_of_notMem (s := Set.Ici 0) (not_le.mpr hlt),
      Set.indicator_of_mem (s := Set.Iio 0) hlt]; push_cast; ring
  · rw [realSign_pos hgt, Set.indicator_of_mem (s := Set.Ici 0) hgt.le,
      Set.indicator_of_notMem (s := Set.Iio 0) (not_lt.mpr hgt.le)]; push_cast; ring

/-- Plemelj-Sokhotsky positive projection recovers `fourierPos f`:
`(1 / 2) (𝓕[f](ξ) + i ℋ[𝓕[f]](ξ)) = 𝓕[f₊](ξ)`. -/
theorem plemeljPos_iHilbertFourier_fourierFwd {f : ℝ → ℂ} (hf : Integrable f)
    (hinv : fourierInv (fourierFwd f) = f) (ξ : ℝ) :
    plemeljPos iHilbertFourier (fourierFwd f) ξ = fourierPos f ξ := by
  rw [plemeljPos_apply, iHilbertFourier_fourierFwd hf hinv ξ, ← fourierPos_add_fourierNeg hf ξ]
  ring

/-- Plemelj-Sokhotsky negative projection recovers `fourierNeg f`:
`(1 / 2) (𝓕[f](ξ) - i ℋ[𝓕[f]](ξ)) = 𝓕[f₋](ξ)`. -/
theorem plemeljNeg_iHilbertFourier_fourierFwd {f : ℝ → ℂ} (hf : Integrable f)
    (hinv : fourierInv (fourierFwd f) = f) (ξ : ℝ) :
    plemeljNeg iHilbertFourier (fourierFwd f) ξ = fourierNeg f ξ := by
  rw [plemeljNeg_apply, iHilbertFourier_fourierFwd hf hinv ξ, ← fourierPos_add_fourierNeg hf ξ]
  ring

/-! ### Shifted Identities and Asymptotic Limits as `a → ±∞` -/

/-- Shifted Hilbert multiplier identity:
`exp(i a ξ) i ℋ[η ↦ 𝓕[f](η) exp(-i a η)](ξ) = 𝓕[x ↦ sgn(x - a) f(x)](ξ)`. -/
theorem shifted_iHilbertFourier_fourierFwd (f : ℝ → ℂ) (a ξ : ℝ)
    (hinv : fourierInv (fun η ↦ fourierFwd f η * Complex.exp (-Complex.I * a * η)) =
      fun x ↦ f (x + a)) :
    Complex.exp (Complex.I * a * ξ) *
        iHilbertFourier (fun η ↦ fourierFwd f η * Complex.exp (-Complex.I * a * η)) ξ =
      fourierFwd (fun x ↦ (realSign (x - a) : ℂ) * f x) ξ := by
  rw [iHilbertFourier_apply, hinv, fourierFwd_def, fourierFwd_def, ← integral_const_mul]
  let ψ : ℝ → ℂ := fun u ↦ (realSign (u - a) : ℂ) * f u * Complex.exp (Complex.I * ξ * u)
  have hshift : (∫ u : ℝ, ψ u) = ∫ x : ℝ, ψ (x + a) := (integral_add_right_eq_self ψ a).symm
  change (∫ x : ℝ, Complex.exp (Complex.I * ↑a * ↑ξ) *
      (↑(realSign x) * f (x + a) * Complex.exp (Complex.I * ↑ξ * ↑x))) = ∫ u : ℝ, ψ u
  rw [hshift]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [ψ]; rw [add_sub_cancel_right]
  have hexp : Complex.exp (Complex.I * ↑a * ↑ξ) * Complex.exp (Complex.I * ↑ξ * ↑x) =
      Complex.exp (Complex.I * ↑ξ * ↑(x + a)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (Complex.I * ↑a * ↑ξ) *
        (↑(realSign x) * f (x + a) * Complex.exp (Complex.I * ↑ξ * ↑x))
    _ = ↑(realSign x) * f (x + a) *
        (Complex.exp (Complex.I * ↑a * ↑ξ) * Complex.exp (Complex.I * ↑ξ * ↑x)) := by ring
    _ = ↑(realSign x) * f (x + a) * Complex.exp (Complex.I * ↑ξ * ↑(x + a)) := by rw [hexp]

/-- Equivalence between `fourierFwd (fun x ↦ sgn(x - a) f(x))` and the indicator-difference
representation `𝓕[x ↦ (1_{(a, ∞)}(x) - 1_{(-∞, a]}(x)) f(x)](ξ)`. -/
theorem fourierFwd_realSign_sub_eq_indicator_sub (f : ℝ → ℂ) (a ξ : ℝ) :
    fourierFwd (fun x ↦ (realSign (x - a) : ℂ) * f x) ξ =
      fourierFwd (fun x ↦
        ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
          (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x) ξ := by
  rw [fourierFwd_def, fourierFwd_def]; refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ a := by
    rw [ae_iff]; have hset : {x : ℝ | ¬x ≠ a} = {a} := by ext x; simp
    rw [hset]; exact measure_singleton a
  filter_upwards [hne] with x hx
  change ↑(realSign (x - a)) * f x * Complex.exp (Complex.I * ↑ξ * ↑x) =
    ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
      (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x * Complex.exp (Complex.I * ↑ξ * ↑x)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [realSign_neg (sub_neg.mpr hlt),
      Set.indicator_of_notMem (s := Set.Ioi a) (not_lt.mpr hlt.le),
      Set.indicator_of_mem (s := Set.Iic a) hlt.le]; push_cast; ring
  · rw [realSign_pos (sub_pos.mpr hgt), Set.indicator_of_mem (s := Set.Ioi a) hgt,
      Set.indicator_of_notMem (s := Set.Iic a) (not_le.mpr hgt)]; push_cast; ring

/-- Indicator-difference Fourier integral equals `fourierAbove a f ξ - fourierBelow a f ξ`. -/
theorem fourierFwd_indicator_sub_eq_sub (a : ℝ) {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    fourierFwd (fun x ↦
      ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
        (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x) ξ =
      fourierAbove a f ξ - fourierBelow a f ξ := by
  rw [fourierFwd_def, fourierAbove_eq_fourierFwd_projAbove,
    fourierBelow_eq_fourierFwd_projBelow, fourierFwd_def, fourierFwd_def]
  have h1 : Integrable (fun x : ℝ ↦ projAbove a f x * Complex.exp (Complex.I * ξ * x)) :=
    integrable_mul_cexp (hf.indicator measurableSet_Ioi) ξ
  have h2 : Integrable (fun x : ℝ ↦ projBelow a f x * Complex.exp (Complex.I * ξ * x)) :=
    integrable_mul_cexp (hf.indicator measurableSet_Iic) ξ
  rw [← integral_sub h1 h2]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  by_cases hxa : a < x
  · rw [Set.indicator_of_mem (s := Set.Ioi a) hxa,
      Set.indicator_of_notMem (s := Set.Iic a) (not_le.mpr hxa), projAbove_apply, projBelow_apply,
      Set.indicator_of_mem (s := Set.Ioi a) hxa,
      Set.indicator_of_notMem (s := Set.Iic a) (not_le.mpr hxa)]; ring
  · have hle : x ≤ a := not_lt.mp hxa
    rw [Set.indicator_of_notMem (s := Set.Ioi a) hxa, Set.indicator_of_mem (s := Set.Iic a) hle,
      projAbove_apply, projBelow_apply, Set.indicator_of_notMem (s := Set.Ioi a) hxa,
      Set.indicator_of_mem (s := Set.Iic a) hle]; ring

private lemma norm_indicator_Ioi_sub_Iic_le_one (a x : ℝ) :
    ‖(Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
      (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hxa : a < x
  · rw [Set.indicator_of_mem (s := Set.Ioi a) hxa,
      Set.indicator_of_notMem (s := Set.Iic a) (not_le.mpr hxa), sub_zero, norm_one]
  · rw [Set.indicator_of_notMem (s := Set.Ioi a) hxa,
      Set.indicator_of_mem (s := Set.Iic a) (not_lt.mp hxa), zero_sub, norm_neg, norm_one]

private lemma norm_cexp_I_mul_mul (ξ x : ℝ) : ‖Complex.exp (Complex.I * ξ * x)‖ = 1 := by
  have h : Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma aestronglyMeasurable_indicator_sub_mul_cexp
    (a : ℝ) {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦
      ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
        (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x *
        Complex.exp (Complex.I * ξ * x)) volume := by
  have hmeas : Measurable (fun x : ℝ ↦
      (Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x - (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) :=
    (measurable_const.indicator measurableSet_Ioi).sub
      (measurable_const.indicator measurableSet_Iic)
  exact (hmeas.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * ξ * x)).aestronglyMeasurable

/-- Asymptotic limit as `a → -∞`: the indicator-difference transform converges to `𝓕[f](ξ)`. -/
theorem tendsto_fourierFwd_indicator_sub_atBot {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦
      fourierFwd (fun x ↦
        ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
          (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x) ξ)
      atBot (𝓝 (fourierFwd f ξ)) := by
  simp_rw [fourierFwd_def]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
      (Filter.Eventually.of_forall fun a ↦ aestronglyMeasurable_indicator_sub_mul_cexp a hf ξ)
      ?_ hf.norm ?_
  · refine Filter.Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_I_mul_mul, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_indicator_Ioi_sub_Iic_le_one a x)
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_atBot x] with a (ha : a < x)
    rw [Set.indicator_of_mem (s := Set.Ioi a) ha,
      Set.indicator_of_notMem (s := Set.Iic a) (not_le.mpr ha), sub_zero, one_mul]

/-- Asymptotic limit as `a → +∞`: the indicator-difference transform converges to `-𝓕[f](ξ)`. -/
theorem tendsto_fourierFwd_indicator_sub_atTop {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦
      fourierFwd (fun x ↦
        ((Set.Ioi a).indicator (fun _ ↦ (1 : ℂ)) x -
          (Set.Iic a).indicator (fun _ ↦ (1 : ℂ)) x) * f x) ξ)
      atTop (𝓝 (-fourierFwd f ξ)) := by
  simp_rw [fourierFwd_def]; rw [← integral_neg]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
      (Filter.Eventually.of_forall fun a ↦ aestronglyMeasurable_indicator_sub_mul_cexp a hf ξ)
      ?_ hf.norm ?_
  · refine Filter.Eventually.of_forall fun a ↦ ae_of_all _ fun x ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_I_mul_mul, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_indicator_Ioi_sub_Iic_le_one a x)
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop x] with a (ha : x ≤ a)
    rw [Set.indicator_of_notMem (s := Set.Ioi a) (not_lt.mpr ha),
      Set.indicator_of_mem (s := Set.Iic a) ha]; ring

/-- Limit `lim_{a → -∞} fourierAbove a f ξ = fourierFwd f ξ`. -/
theorem tendsto_fourierAbove_atBot {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦ fourierAbove a f ξ) atBot (𝓝 (fourierFwd f ξ)) := by
  have hlim := ((tendsto_const_nhds (x := fourierFwd f ξ)).add
    (tendsto_fourierFwd_indicator_sub_atBot hf ξ)).const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * (fourierFwd f ξ + fourierFwd f ξ) = fourierFwd f ξ := by ring
  rw [hval] at hlim; refine hlim.congr fun a ↦ ?_
  rw [fourierFwd_indicator_sub_eq_sub a hf ξ, ← fourierAbove_add_fourierBelow a hf ξ]; ring

/-- Limit `lim_{a → +∞} fourierAbove a f ξ = 0`. -/
theorem tendsto_fourierAbove_atTop {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦ fourierAbove a f ξ) atTop (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := fourierFwd f ξ)).add
    (tendsto_fourierFwd_indicator_sub_atTop hf ξ)).const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * (fourierFwd f ξ + -fourierFwd f ξ) = 0 := by ring
  rw [hval] at hlim; refine hlim.congr fun a ↦ ?_
  rw [fourierFwd_indicator_sub_eq_sub a hf ξ, ← fourierAbove_add_fourierBelow a hf ξ]; ring

/-- Limit `lim_{a → -∞} fourierBelow a f ξ = 0`. -/
theorem tendsto_fourierBelow_atBot {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦ fourierBelow a f ξ) atBot (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := fourierFwd f ξ)).sub
    (tendsto_fourierFwd_indicator_sub_atBot hf ξ)).const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * (fourierFwd f ξ - fourierFwd f ξ) = 0 := by ring
  rw [hval] at hlim; refine hlim.congr fun a ↦ ?_
  rw [fourierFwd_indicator_sub_eq_sub a hf ξ, ← fourierAbove_add_fourierBelow a hf ξ]; ring

/-- Limit `lim_{a → +∞} fourierBelow a f ξ = fourierFwd f ξ`. -/
theorem tendsto_fourierBelow_atTop {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Tendsto (fun a : ℝ ↦ fourierBelow a f ξ) atTop (𝓝 (fourierFwd f ξ)) := by
  have hlim := ((tendsto_const_nhds (x := fourierFwd f ξ)).sub
    (tendsto_fourierFwd_indicator_sub_atTop hf ξ)).const_mul (1 / 2 : ℂ)
  have hval : (1 / 2 : ℂ) * (fourierFwd f ξ - -fourierFwd f ξ) = fourierFwd f ξ := by ring
  rw [hval] at hlim; refine hlim.congr fun a ↦ ?_
  rw [fourierFwd_indicator_sub_eq_sub a hf ξ, ← fourierAbove_add_fourierBelow a hf ξ]; ring

end Papers.arxiv_2106_05326
