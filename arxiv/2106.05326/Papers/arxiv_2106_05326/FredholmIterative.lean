module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Germano, Carolyn E Phelan, Daniele
   Marazzina, Gianluca Fusai, "Solution of Wiener-Hopf and Fredholm integral equations by fast
   Hilbert and Fourier transforms", arXiv:2106.05326, https://arxiv.org/abs/2106.05326. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05326.FourierHilbert
public import Mathlib.Analysis.Convolution
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Finite-Interval Fredholm Convolution Equations and Alternating Wiener-Hopf Iteration

This module formalizes Sections 4.1 and 4.2 of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326`), under standard
Lean axioms.

## Main declarations
- `IsFredholmConvEq`, `extendInterval`, `extendKernel`, `fredholmAuxLeft`, `fredholmAuxRight`:
  finite-interval Fredholm convolution equation on `[a, b]`, zero-extensions `f₀`, `g₀`, `k₀`,
  and left/right auxiliary tail functions `f₁ = f₋` and `f₂ = f₊`.
- `fredholmAuxLeft_eq_zero_of_ge`, `fredholmAuxLeft_eq_zero_of_lt`,
  `fredholmAuxRight_eq_zero_of_le`, `fredholmAuxRight_eq_zero_of_gt`: compact-support localization
  of `f₋` to `[2a - b, a)` and of `f₊` and `k₀ * f₀` to `(b, 2b - a]`.
- `IsFredholmExt`, `fredholm_to_ext`, `ext_to_fredholm`, `fredholmExt_to_fourier`: equivalence
  between the finite-interval Fredholm equation and the whole-line extended equation, and
  passage to Fourier space `(l - 𝓕[k₀](ξ)) 𝓕[f₀](ξ) + 𝓕[f₋](ξ) + 𝓕[f₊](ξ) = 𝓕[g₀](ξ)`.
- `fredholmStep1C`, `fredholmStep1F0`, `fredholmStep1FMinus`, `fredholmStep2C`,
  `fredholmStep2F0`, `fredholmStep2FPlus`, `fredholmIterStep`, `fredholmIterSeq`,
  `fredholmIterSeqAlt`: alternating Plemelj-Sokhotsky half-steps with respect to `a` and `b`
  and fixed-point iteration on `(f̂₋, f̂₊)`.
- `fredholmStep1_residual`, `fredholmStep2_residual`, `fredholmIter_fixedPoint_solves`,
  `fredholmIter_contraction_converges`: step-wise residuals, coincidence of both `f̂₀`
  reconstructions at fixed points, and geometric convergence under contraction.

## Source correspondence
- Section 4.1 (`sec:FE`): Eqs. `(4.1)`--`(4.5)` (`fredholmAuxLeft`, `fredholmAuxRight`, support
  localization, `IsFredholmExt`, `fredholm_to_ext`, `ext_to_fredholm`, `fredholmExt_to_fourier`).
- Section 4.2 (`sec:iterative`): Eqs. `(4.6)`--`(4.13)` (`fredholmStep1C`, `fredholmStep1F0`,
  `fredholmStep1FMinus`, `fredholmStep2C`, `fredholmStep2F0`, `fredholmStep2FPlus`,
  `fredholmIterStep`, `fredholmIterSeq`, `fredholmIterSeqAlt`, `fredholmStep1_residual`,
  `fredholmStep2_residual`, `fredholmIter_fixedPoint_solves`, `fredholmIter_contraction_converges`).

## Formalization Notes
No mathematical errata in Sections 4.1 and 4.2.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped FourierTransform Topology Convolution

namespace Papers.arxiv_2106_05326

/-! ### Section 4.1: Finite-Interval Fredholm Convolution Equation and Zero-Extensions -/

/-- Finite-interval Fredholm convolution equation of the second kind on `[a, b]`:
`λ f(x) - ∫_a^b k(x - y) f(y) dy = g(x)` for all `x ∈ [a, b]`. -/
def IsFredholmConvEq (l : ℂ) (k g : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x ∈ Set.Icc a b, l * f x - ∫ y in a..b, k (x - y) * f y = g x

/-- Definitional unfolding lemma for `IsFredholmConvEq`. -/
theorem isFredholmConvEq_def (l : ℂ) (k g : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℂ) :
    IsFredholmConvEq l k g a b f ↔
      ∀ x ∈ Set.Icc a b, l * f x - ∫ y in a..b, k (x - y) * f y = g x := Iff.rfl

/-- Characterization lemma for `IsFredholmConvEq`. -/
@[simp, grind =]
theorem isFredholmConvEq_iff (l : ℂ) (k g : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℂ) :
    IsFredholmConvEq l k g a b f ↔
      ∀ x ∈ Set.Icc a b, l * f x - ∫ y in a..b, k (x - y) * f y = g x := Iff.rfl

/-- Zero-extension `f₀` (or `g₀`) of a function on `[a, b]` to `ℝ`. -/
noncomputable def extendInterval (a b : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := (Set.Icc a b).indicator f

/-- Definitional unfolding lemma for `extendInterval`. -/
theorem extendInterval_def (a b : ℝ) (f : ℝ → ℂ) :
    extendInterval a b f = (Set.Icc a b).indicator f := rfl

/-- Pointwise evaluation of `extendInterval`. -/
@[simp, grind =]
theorem extendInterval_apply (a b : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    extendInterval a b f x = (Set.Icc a b).indicator f x := rfl

/-- Zero-extension `k₀` of a convolution kernel on `[a - b, b - a]` to `ℝ`. -/
noncomputable def extendKernel (a b : ℝ) (k : ℝ → ℂ) : ℝ → ℂ :=
  (Set.Icc (a - b) (b - a)).indicator k

/-- Definitional unfolding lemma for `extendKernel`. -/
theorem extendKernel_def (a b : ℝ) (k : ℝ → ℂ) :
    extendKernel a b k = (Set.Icc (a - b) (b - a)).indicator k := rfl

/-- Pointwise evaluation of `extendKernel`. -/
@[simp, grind =]
theorem extendKernel_apply (a b : ℝ) (k : ℝ → ℂ) (x : ℝ) :
    extendKernel a b k x = (Set.Icc (a - b) (b - a)).indicator k x := rfl

/-- Left auxiliary tail function `f₁(x) = f₋(x)` supported on `(-∞, a)` (`eq:F1_def`). -/
noncomputable def fredholmAuxLeft (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < a then ∫ y in a..b, k (x - y) * f y else 0

/-- Definitional unfolding lemma for `fredholmAuxLeft`. -/
theorem fredholmAuxLeft_def (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) :
    fredholmAuxLeft a b k f x = if x < a then ∫ y in a..b, k (x - y) * f y else 0 := rfl

/-- Pointwise evaluation of `fredholmAuxLeft`. -/
@[simp, grind =]
theorem fredholmAuxLeft_apply (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) :
    fredholmAuxLeft a b k f x = if x < a then ∫ y in a..b, k (x - y) * f y else 0 := rfl

/-- For `x < a`, `fredholmAuxLeft a b k f x` equals `∫ y in a..b, k (x - y) * f y`. -/
theorem fredholmAuxLeft_of_lt (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : x < a) :
    fredholmAuxLeft a b k f x = ∫ y in a..b, k (x - y) * f y :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- For `a ≤ x`, `fredholmAuxLeft a b k f x = 0`. -/
theorem fredholmAuxLeft_eq_zero_of_ge (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : a ≤ x) :
    fredholmAuxLeft a b k f x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Right auxiliary tail function `f₂(x) = f₊(x)` supported on `(b, +∞)` (`eq:F2_def`). -/
noncomputable def fredholmAuxRight (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if b < x then ∫ y in a..b, k (x - y) * f y else 0

/-- Definitional unfolding lemma for `fredholmAuxRight`. -/
theorem fredholmAuxRight_def (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) :
    fredholmAuxRight a b k f x = if b < x then ∫ y in a..b, k (x - y) * f y else 0 := rfl

/-- Pointwise evaluation of `fredholmAuxRight`. -/
@[simp, grind =]
theorem fredholmAuxRight_apply (a b : ℝ) (k f : ℝ → ℂ) (x : ℝ) :
    fredholmAuxRight a b k f x = if b < x then ∫ y in a..b, k (x - y) * f y else 0 := rfl

/-- For `b < x`, `fredholmAuxRight a b k f x` equals `∫ y in a..b, k (x - y) * f y`. -/
theorem fredholmAuxRight_of_gt (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : b < x) :
    fredholmAuxRight a b k f x = ∫ y in a..b, k (x - y) * f y :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- For `x ≤ b`, `fredholmAuxRight a b k f x = 0`. -/
theorem fredholmAuxRight_eq_zero_of_le (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : x ≤ b) :
    fredholmAuxRight a b k f x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

private lemma intervalIntegral_extendKernel_eq_zero_of_outside (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ}
    (hout : ∀ y ∈ Set.uIcc a b, x - y ∉ Set.Icc (a - b) (b - a)) :
    ∫ y in a..b, extendKernel a b k (x - y) * f y = 0 := by
  have hcongr : EqOn (fun y : ℝ ↦ extendKernel a b k (x - y) * f y) (fun _ ↦ 0) (Set.uIcc a b) :=
    fun y hy ↦ by simp [Set.indicator_of_notMem (hout y hy)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma sub_notMem_Icc_of_lt {a b x y : ℝ} (hx : x < 2 * a - b) (hy : y ∈ Set.uIcc a b) :
    x - y ∉ Set.Icc (a - b) (b - a) := by
  intro ⟨hlo, hhi⟩
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hy; linarith [hy.1]
  · rw [Set.uIcc_of_ge hba] at hy; linarith [hy.1, hy.2]

private lemma sub_notMem_Icc_of_gt {a b x y : ℝ} (hx : 2 * b - a < x) (hy : y ∈ Set.uIcc a b) :
    x - y ∉ Set.Icc (a - b) (b - a) := by
  intro ⟨hlo, hhi⟩
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hy; linarith [hy.2]
  · rw [Set.uIcc_of_ge hba] at hy; linarith [hy.1, hy.2]

/-- Compact-support localization on the left: for `x < 2a - b`, `fredholmAuxLeft` with
zero-extended kernel `extendKernel a b k` vanishes. -/
theorem fredholmAuxLeft_eq_zero_of_lt (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : x < 2 * a - b) :
    fredholmAuxLeft a b (extendKernel a b k) f x = 0 := by
  rw [fredholmAuxLeft_def]
  split_ifs with hxa
  · exact intervalIntegral_extendKernel_eq_zero_of_outside a b k f fun _ hy ↦
      sub_notMem_Icc_of_lt hx hy
  · rfl

/-- Compact-support localization on the right: for `2b - a < x`, `fredholmAuxRight` with
zero-extended kernel `extendKernel a b k` vanishes. -/
theorem fredholmAuxRight_eq_zero_of_gt (a b : ℝ) (k f : ℝ → ℂ) {x : ℝ} (hx : 2 * b - a < x) :
    fredholmAuxRight a b (extendKernel a b k) f x = 0 := by
  rw [fredholmAuxRight_def]
  split_ifs with hbx
  · exact intervalIntegral_extendKernel_eq_zero_of_outside a b k f fun _ hy ↦
      sub_notMem_Icc_of_gt hx hy
  · rfl

/-- For `a ≤ b`, the whole-line convolution `k₀ * f₀` with `f₀ = extendInterval a b f` reduces
to the finite-interval integral `∫ y in a..b, k₀ (x - y) * f y` for every `x : ℝ`. -/
theorem convolution_extendInterval_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (k₀ f : ℝ → ℂ) (x : ℝ) :
    MeasureTheory.convolution k₀ (extendInterval a b f) (ContinuousLinearMap.mul ℂ ℂ) volume x =
      ∫ y in a..b, k₀ (x - y) * f y := by
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hsub : (∫ t : ℝ, k₀ t * extendInterval a b f (x - t)) =
      ∫ y : ℝ, k₀ (x - y) * extendInterval a b f y := by
    have h := integral_sub_left_eq_self
      (fun y : ℝ ↦ k₀ (x - y) * extendInterval a b f y) volume (x' := x)
    simpa [sub_sub_cancel] using h
  rw [hsub]
  have hind : (fun y : ℝ ↦ k₀ (x - y) * extendInterval a b f y) =
      (Set.Icc a b).indicator (fun y : ℝ ↦ k₀ (x - y) * f y) := by
    ext y; by_cases hy : y ∈ Set.Icc a b
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [hind, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioc_ae_eq_Icc]

/-- For `a ≤ b` and `x ∈ [a, b]`, the extended convolution `(k₀ * f₀)(x)` coincides with the
finite-interval integral `∫ y in a..b, k (x - y) * f y`. -/
theorem convolution_extendKernel_extendInterval_eq_integral {a b : ℝ} (hab : a ≤ b)
    (k f : ℝ → ℂ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    MeasureTheory.convolution (extendKernel a b k) (extendInterval a b f)
        (ContinuousLinearMap.mul ℂ ℂ) volume x =
      ∫ y in a..b, k (x - y) * f y := by
  rw [convolution_extendInterval_eq_intervalIntegral hab]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hab] at hy
  have hmem : x - y ∈ Set.Icc (a - b) (b - a) :=
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  simp [Set.indicator_of_mem hmem]

private lemma convolution_extendKernel_eq_zero_of_outside (a b : ℝ) (k f : ℝ → ℂ)
    {x : ℝ} (hx : x < 2 * a - b ∨ 2 * b - a < x) :
    MeasureTheory.convolution (extendKernel a b k) (extendInterval a b f)
        (ContinuousLinearMap.mul ℂ ℂ) volume x = 0 := by
  rw [MeasureTheory.convolution_def]
  have hzero : (fun t : ℝ ↦ (ContinuousLinearMap.mul ℂ ℂ) (extendKernel a b k t)
      (extendInterval a b f (x - t))) = fun _ ↦ 0 := by
    ext t; simp only [ContinuousLinearMap.mul_apply', extendKernel_apply, extendInterval_apply]
    by_cases h1 : t ∈ Set.Icc (a - b) (b - a)
    · have h2 : x - t ∉ Set.Icc a b := fun h2 ↦ by
        rcases hx with hx | hx <;> linarith [h1.1, h1.2, h2.1, h2.2]
      simp [Set.indicator_of_notMem h2]
    · simp [Set.indicator_of_notMem h1]
  rw [hzero, integral_zero]

/-- For `x < 2a - b`, the extended convolution `(k₀ * f₀)(x)` vanishes. -/
theorem convolution_extendKernel_extendInterval_eq_zero_of_lt (a b : ℝ) (k f : ℝ → ℂ)
    {x : ℝ} (hx : x < 2 * a - b) :
    MeasureTheory.convolution (extendKernel a b k) (extendInterval a b f)
        (ContinuousLinearMap.mul ℂ ℂ) volume x = 0 :=
  convolution_extendKernel_eq_zero_of_outside a b k f (Or.inl hx)

/-- For `2b - a < x`, the extended convolution `(k₀ * f₀)(x)` vanishes. -/
theorem convolution_extendKernel_extendInterval_eq_zero_of_gt (a b : ℝ) (k f : ℝ → ℂ)
    {x : ℝ} (hx : 2 * b - a < x) :
    MeasureTheory.convolution (extendKernel a b k) (extendInterval a b f)
        (ContinuousLinearMap.mul ℂ ℂ) volume x = 0 :=
  convolution_extendKernel_eq_zero_of_outside a b k f (Or.inr hx)

/-- For `a ≤ b`, `fredholmAuxLeft a b k₀ (extendInterval a b f)` equals the `(-∞, a)` indicator
of the whole-line convolution `k₀ * extendInterval a b f`. -/
theorem fredholmAuxLeft_eq_indicator_convolution {a b : ℝ} (hab : a ≤ b) (k₀ f : ℝ → ℂ) :
    fredholmAuxLeft a b k₀ (extendInterval a b f) =
      (Set.Iio a).indicator
        (MeasureTheory.convolution k₀ (extendInterval a b f)
          (ContinuousLinearMap.mul ℂ ℂ) volume) := by
  ext x; by_cases hxa : x < a
  · rw [fredholmAuxLeft_of_lt _ _ _ _ hxa, Set.indicator_of_mem hxa,
      convolution_extendInterval_eq_intervalIntegral hab]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab] at hy; simp [Set.indicator_of_mem hy]
  · rw [fredholmAuxLeft_eq_zero_of_ge _ _ _ _ (not_lt.mp hxa), Set.indicator_of_notMem hxa]

/-- For `a ≤ b`, `fredholmAuxRight a b k₀ (extendInterval a b f)` equals the `(b, +∞)` indicator
of the whole-line convolution `k₀ * extendInterval a b f`. -/
theorem fredholmAuxRight_eq_indicator_convolution {a b : ℝ} (hab : a ≤ b) (k₀ f : ℝ → ℂ) :
    fredholmAuxRight a b k₀ (extendInterval a b f) =
      (Set.Ioi b).indicator
        (MeasureTheory.convolution k₀ (extendInterval a b f)
          (ContinuousLinearMap.mul ℂ ℂ) volume) := by
  ext x; by_cases hbx : b < x
  · rw [fredholmAuxRight_of_gt _ _ _ _ hbx, Set.indicator_of_mem hbx,
      convolution_extendInterval_eq_intervalIntegral hab]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab] at hy; simp [Set.indicator_of_mem hy]
  · rw [fredholmAuxRight_eq_zero_of_le _ _ _ _ (not_lt.mp hbx), Set.indicator_of_notMem hbx]

/-- Whole-line extended Fredholm equation (`eq:F_extended`, Eq. `4.3`):
`λ f₀(x) - (k₀ * f₀)(x) + f₋(x) + f₊(x) = g₀(x)` for all `x ∈ ℝ`. -/
def IsFredholmExt (l : ℂ) (k₀ g₀ f₀ f_minus f_plus : ℝ → ℂ) : Prop :=
  ∀ x : ℝ,
    l * f₀ x -
      MeasureTheory.convolution k₀ f₀ (ContinuousLinearMap.mul ℂ ℂ) volume x +
      f_minus x + f_plus x = g₀ x

/-- Definitional unfolding lemma for `IsFredholmExt`. -/
theorem isFredholmExt_def (l : ℂ) (k₀ g₀ f₀ f_minus f_plus : ℝ → ℂ) :
    IsFredholmExt l k₀ g₀ f₀ f_minus f_plus ↔
      ∀ x : ℝ,
        l * f₀ x -
          MeasureTheory.convolution k₀ f₀ (ContinuousLinearMap.mul ℂ ℂ) volume x +
          f_minus x + f_plus x = g₀ x := Iff.rfl

/-- Characterization lemma for `IsFredholmExt`. -/
@[simp, grind =]
theorem isFredholmExt_iff (l : ℂ) (k₀ g₀ f₀ f_minus f_plus : ℝ → ℂ) :
    IsFredholmExt l k₀ g₀ f₀ f_minus f_plus ↔
      ∀ x : ℝ,
        l * f₀ x -
          MeasureTheory.convolution k₀ f₀ (ContinuousLinearMap.mul ℂ ℂ) volume x +
          f_minus x + f_plus x = g₀ x := Iff.rfl

/-- Equivalence from the finite-interval Fredholm equation (`eq:WHF`) to the whole-line extended
equation (`eq:F_extended`) for `a ≤ b`. -/
theorem fredholm_to_ext {l : ℂ} {k g f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (heq : IsFredholmConvEq l k g a b f) :
    IsFredholmExt l (extendKernel a b k) (extendInterval a b g) (extendInterval a b f)
      (fredholmAuxLeft a b (extendKernel a b k) (extendInterval a b f))
      (fredholmAuxRight a b (extendKernel a b k) (extendInterval a b f)) := by
  intro x
  by_cases hxa : x < a
  · have hnot : x ∉ Set.Icc a b := fun h ↦ not_lt.mpr h.1 hxa
    rw [fredholmAuxLeft_eq_indicator_convolution hab,
      fredholmAuxRight_eq_indicator_convolution hab]
    simp only [extendInterval_apply, Set.indicator_of_notMem hnot, mul_zero, zero_sub]
    rw [Set.indicator_of_mem hxa, Set.indicator_of_notMem (not_lt.mpr (le_trans hxa.le hab))]
    ring
  · by_cases hbx : b < x
    · have hnot : x ∉ Set.Icc a b := fun h ↦ not_lt.mpr h.2 hbx
      rw [fredholmAuxLeft_eq_indicator_convolution hab,
        fredholmAuxRight_eq_indicator_convolution hab]
      simp only [extendInterval_apply, Set.indicator_of_notMem hnot, mul_zero, zero_sub]
      rw [Set.indicator_of_notMem (not_lt.mpr (le_trans hab hbx.le)), Set.indicator_of_mem hbx]
      ring
    · have hxmem : x ∈ Set.Icc a b := ⟨not_lt.mp hxa, not_lt.mp hbx⟩
      rw [fredholmAuxLeft_eq_zero_of_ge _ _ _ _ hxmem.1,
        fredholmAuxRight_eq_zero_of_le _ _ _ _ hxmem.2,
        convolution_extendKernel_extendInterval_eq_integral hab k f hxmem]
      simp only [extendInterval_apply, Set.indicator_of_mem hxmem, add_zero]
      exact heq x hxmem

/-- Converse restriction from the whole-line extended equation (`eq:F_extended`) back to the
finite-interval Fredholm equation on `[a, b]` when `f₋` and `f₊` vanish on `[a, b]`. -/
theorem ext_to_fredholm {l : ℂ} {k g f f_minus f_plus : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hext : IsFredholmExt l (extendKernel a b k) (extendInterval a b g) (extendInterval a b f)
      f_minus f_plus)
    (hminus : ∀ x ∈ Set.Icc a b, f_minus x = 0)
    (hplus : ∀ x ∈ Set.Icc a b, f_plus x = 0) :
    IsFredholmConvEq l k g a b f := by
  intro x hx
  have h := hext x
  rw [convolution_extendKernel_extendInterval_eq_integral hab k f hx] at h
  simpa [Set.indicator_of_mem hx, hminus x hx, hplus x hx] using h

private lemma integrable_mul_cexp_local {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
  have hconv := (Real.fourierIntegral_convergent_iff (μ := volume) (-ξ / (2 * Real.pi))).2 hf
  refine hconv.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Real.inner_apply]; push_cast; field_simp [hpi]

/-- Fourier transformation of the whole-line extended Fredholm equation (`eq:F_FT`, Eq. `4.5`):
`(λ - 𝓕[k₀](ξ)) 𝓕[f₀](ξ) + 𝓕[f₋](ξ) + 𝓕[f₊](ξ) = 𝓕[g₀](ξ)`. -/
theorem fredholmExt_to_fourier {l : ℂ} {k₀ g₀ f₀ f_minus f_plus : ℝ → ℂ}
    (hk₀ : Integrable k₀) (hf₀ : Integrable f₀)
    (hf_minus : Integrable f_minus) (hf_plus : Integrable f_plus)
    (hext : IsFredholmExt l k₀ g₀ f₀ f_minus f_plus) (ξ : ℝ) :
    (l - fourierFwd k₀ ξ) * fourierFwd f₀ ξ + fourierFwd f_minus ξ + fourierFwd f_plus ξ =
      fourierFwd g₀ ξ := by
  let conv := MeasureTheory.convolution k₀ f₀ (ContinuousLinearMap.mul ℂ ℂ) volume
  have hconv_int : Integrable conv := hk₀.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf₀
  have h1 : Integrable (fun x : ℝ ↦ (l * f₀ x - conv x) * Complex.exp (Complex.I * ξ * x)) :=
    integrable_mul_cexp_local ((hf₀.const_mul l).sub hconv_int) ξ
  have hfm := integrable_mul_cexp_local hf_minus ξ
  have hfp := integrable_mul_cexp_local hf_plus ξ
  have hl := integrable_mul_cexp_local (hf₀.const_mul l) ξ
  have hc := integrable_mul_cexp_local hconv_int ξ
  have h12 : Integrable (fun x : ℝ ↦
      (l * f₀ x - conv x) * Complex.exp (Complex.I * ξ * x) +
        f_minus x * Complex.exp (Complex.I * ξ * x)) := h1.add hfm
  have hcmul := integral_const_mul (μ := volume) l
    (fun x : ℝ ↦ f₀ x * Complex.exp (Complex.I * ξ * x))
  simp_rw [← mul_assoc] at hcmul
  have hg_eq : fourierFwd g₀ ξ =
      fourierFwd (fun x : ℝ ↦ l * f₀ x - conv x) ξ +
        fourierFwd f_minus ξ + fourierFwd f_plus ξ := by
    rw [fourierFwd_def, fourierFwd_def, fourierFwd_def, fourierFwd_def,
      ← integral_add h1 hfm, ← integral_add h12 hfp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← hext x]; ring
  have hsub_eq : fourierFwd (fun x : ℝ ↦ l * f₀ x - conv x) ξ =
      l * fourierFwd f₀ ξ - fourierFwd conv ξ := by
    rw [fourierFwd_def, fourierFwd_def, fourierFwd_def, ← hcmul, ← integral_sub hl hc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; ring
  rw [hg_eq, hsub_eq, fourierFwd_convolution hk₀ hf₀ ξ]; ring

/-! ### Section 4.2: Alternating Wiener-Hopf Iterative Solution -/

/-- Auxiliary function `ĉ₁(ξ) = l̂₋(ξ)⁻¹ (ĝ₀(ξ) - f̂₊(ξ))` in the first half-step (Eq. `4.8`). -/
noncomputable def fredholmStep1C (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_minus ξ)⁻¹ * (g_hat ξ - f_plus ξ)

/-- Definitional unfolding lemma for `fredholmStep1C`. -/
theorem fredholmStep1C_def (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1C l_minus g_hat f_plus ξ = (l_minus ξ)⁻¹ * (g_hat ξ - f_plus ξ) := rfl

/-- Pointwise evaluation of `fredholmStep1C`. -/
@[simp, grind =]
theorem fredholmStep1C_apply (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1C l_minus g_hat f_plus ξ = (l_minus ξ)⁻¹ * (g_hat ξ - f_plus ξ) := rfl

/-- First-half-step approximation `f̂₀(ξ) = l̂₊(ξ)⁻¹ P_{a,+}(ĉ₁)(ξ)` (Eq. `4.9`). -/
noncomputable def fredholmStep1F0 (l_plus : ℝ → ℂ) (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_plus ξ)⁻¹ * P_a_pos (fredholmStep1C l_minus g_hat f_plus) ξ

/-- Definitional unfolding lemma for `fredholmStep1F0`. -/
theorem fredholmStep1F0_def (l_plus : ℝ → ℂ) (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ =
      (l_plus ξ)⁻¹ * P_a_pos (fredholmStep1C l_minus g_hat f_plus) ξ := rfl

/-- Pointwise evaluation of `fredholmStep1F0`. -/
@[simp, grind =]
theorem fredholmStep1F0_apply (l_plus : ℝ → ℂ) (P_a_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (l_minus g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ =
      (l_plus ξ)⁻¹ * P_a_pos (fredholmStep1C l_minus g_hat f_plus) ξ := rfl

/-- First-half-step update `f̂₋(ξ) = l̂₋(ξ) P_{a,-}(ĉ₁)(ξ)` (Eq. `4.10`). -/
noncomputable def fredholmStep1FMinus (l_minus : ℝ → ℂ) (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  l_minus ξ * P_a_neg (fredholmStep1C l_minus g_hat f_plus) ξ

/-- Definitional unfolding lemma for `fredholmStep1FMinus`. -/
theorem fredholmStep1FMinus_def (l_minus : ℝ → ℂ) (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1FMinus l_minus P_a_neg g_hat f_plus ξ =
      l_minus ξ * P_a_neg (fredholmStep1C l_minus g_hat f_plus) ξ := rfl

/-- Pointwise evaluation of `fredholmStep1FMinus`. -/
@[simp, grind =]
theorem fredholmStep1FMinus_apply (l_minus : ℝ → ℂ) (P_a_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_plus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep1FMinus l_minus P_a_neg g_hat f_plus ξ =
      l_minus ξ * P_a_neg (fredholmStep1C l_minus g_hat f_plus) ξ := rfl

/-- Auxiliary function `ĉ₂(ξ) = l̂₊(ξ)⁻¹ (ĝ₀(ξ) - f̂₋(ξ))` in the second half-step
(Eq. `4.11`). -/
noncomputable def fredholmStep2C (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_plus ξ)⁻¹ * (g_hat ξ - f_minus ξ)

/-- Definitional unfolding lemma for `fredholmStep2C`. -/
theorem fredholmStep2C_def (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2C l_plus g_hat f_minus ξ = (l_plus ξ)⁻¹ * (g_hat ξ - f_minus ξ) := rfl

/-- Pointwise evaluation of `fredholmStep2C`. -/
@[simp, grind =]
theorem fredholmStep2C_apply (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2C l_plus g_hat f_minus ξ = (l_plus ξ)⁻¹ * (g_hat ξ - f_minus ξ) := rfl

/-- Second-half-step approximation `f̂₀(ξ) = l̂₋(ξ)⁻¹ P_{b,-}(ĉ₂)(ξ)` (Eq. `4.12`). -/
noncomputable def fredholmStep2F0 (l_minus : ℝ → ℂ) (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_minus ξ)⁻¹ * P_b_neg (fredholmStep2C l_plus g_hat f_minus) ξ

/-- Definitional unfolding lemma for `fredholmStep2F0`. -/
theorem fredholmStep2F0_def (l_minus : ℝ → ℂ) (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ξ =
      (l_minus ξ)⁻¹ * P_b_neg (fredholmStep2C l_plus g_hat f_minus) ξ := rfl

/-- Pointwise evaluation of `fredholmStep2F0`. -/
@[simp, grind =]
theorem fredholmStep2F0_apply (l_minus : ℝ → ℂ) (P_b_neg : (ℝ → ℂ) → (ℝ → ℂ))
    (l_plus g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ξ =
      (l_minus ξ)⁻¹ * P_b_neg (fredholmStep2C l_plus g_hat f_minus) ξ := rfl

/-- Second-half-step update `f̂₊(ξ) = l̂₊(ξ) P_{b,+}(ĉ₂)(ξ)` (Eq. `4.13`). -/
noncomputable def fredholmStep2FPlus (l_plus : ℝ → ℂ) (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  l_plus ξ * P_b_pos (fredholmStep2C l_plus g_hat f_minus) ξ

/-- Definitional unfolding lemma for `fredholmStep2FPlus`. -/
theorem fredholmStep2FPlus_def (l_plus : ℝ → ℂ) (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2FPlus l_plus P_b_pos g_hat f_minus ξ =
      l_plus ξ * P_b_pos (fredholmStep2C l_plus g_hat f_minus) ξ := rfl

/-- Pointwise evaluation of `fredholmStep2FPlus`. -/
@[simp, grind =]
theorem fredholmStep2FPlus_apply (l_plus : ℝ → ℂ) (P_b_pos : (ℝ → ℂ) → (ℝ → ℂ))
    (g_hat f_minus : ℝ → ℂ) (ξ : ℝ) :
    fredholmStep2FPlus l_plus P_b_pos g_hat f_minus ξ =
      l_plus ξ * P_b_pos (fredholmStep2C l_plus g_hat f_minus) ξ := rfl

/-- Full alternating Wiener-Hopf iteration step on `(f̂₋, f̂₊)`: first update `f̂₋` from `f̂₊` via
Eq. `(4.10)`, then update `f̂₊` from the new `f̂₋` via Eq. `(4.13)`. -/
noncomputable def fredholmIterStep (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  let f_minus' := fredholmStep1FMinus l_minus P_a_neg g_hat p.2
  (f_minus', fredholmStep2FPlus l_plus P_b_pos g_hat f_minus')

/-- Definitional unfolding lemma for `fredholmIterStep`. -/
theorem fredholmIterStep_def (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat p =
      (fredholmStep1FMinus l_minus P_a_neg g_hat p.2,
        fredholmStep2FPlus l_plus P_b_pos g_hat
          (fredholmStep1FMinus l_minus P_a_neg g_hat p.2)) := rfl

/-- Pointwise evaluation of `fredholmIterStep`. -/
@[simp, grind =]
theorem fredholmIterStep_apply (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat p =
      (fredholmStep1FMinus l_minus P_a_neg g_hat p.2,
        fredholmStep2FPlus l_plus P_b_pos g_hat
          (fredholmStep1FMinus l_minus P_a_neg g_hat p.2)) := rfl

/-- Sequence of alternating Wiener-Hopf iterates starting from `f̂₊ = 0`. -/
noncomputable def fredholmIterSeq (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) × (ℝ → ℂ) :=
  (fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat)^[n] (0, 0)

/-- Zero-th iterate of `fredholmIterSeq`. -/
@[simp, grind =]
theorem fredholmIterSeq_zero (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) :
    fredholmIterSeq l_minus l_plus P_a_neg P_b_pos g_hat 0 = (0, 0) := rfl

/-- Step recurrence for `fredholmIterSeq`. -/
@[simp, grind =]
theorem fredholmIterSeq_succ (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) :
    fredholmIterSeq l_minus l_plus P_a_neg P_b_pos g_hat (n + 1) =
      fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat
        (fredholmIterSeq l_minus l_plus P_a_neg P_b_pos g_hat n) :=
  Function.iterate_succ_apply' _ n (0, 0)

/-- Side-product sequence of `f̂₀` approximations produced at each step of `fredholmIterSeq`. -/
noncomputable def fredholmIterF0Seq (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fredholmStep2F0 l_minus P_b_neg l_plus g_hat
    (fredholmIterSeq l_minus l_plus P_a_neg P_b_pos g_hat n).1

/-- Definitional unfolding lemma for `fredholmIterF0Seq`. -/
theorem fredholmIterF0Seq_def (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) :
    fredholmIterF0Seq l_minus l_plus P_a_neg P_b_neg P_b_pos g_hat n =
      fredholmStep2F0 l_minus P_b_neg l_plus g_hat
        (fredholmIterSeq l_minus l_plus P_a_neg P_b_pos g_hat n).1 := rfl

/-- Symmetric alternating iteration step: first update `f̂₊` from `f̂₋`, then `f̂₋` from `f̂₊`. -/
noncomputable def fredholmIterStepAlt (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  let f_plus' := fredholmStep2FPlus l_plus P_b_pos g_hat p.1
  (fredholmStep1FMinus l_minus P_a_neg g_hat f_plus', f_plus')

/-- Definitional unfolding lemma for `fredholmIterStepAlt`. -/
theorem fredholmIterStepAlt_def (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    fredholmIterStepAlt l_minus l_plus P_a_neg P_b_pos g_hat p =
      (fredholmStep1FMinus l_minus P_a_neg g_hat
          (fredholmStep2FPlus l_plus P_b_pos g_hat p.1),
        fredholmStep2FPlus l_plus P_b_pos g_hat p.1) := rfl

/-- Pointwise evaluation of `fredholmIterStepAlt`. -/
@[simp, grind =]
theorem fredholmIterStepAlt_apply (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    fredholmIterStepAlt l_minus l_plus P_a_neg P_b_pos g_hat p =
      (fredholmStep1FMinus l_minus P_a_neg g_hat
          (fredholmStep2FPlus l_plus P_b_pos g_hat p.1),
        fredholmStep2FPlus l_plus P_b_pos g_hat p.1) := rfl

/-- Symmetric sequence of alternating Wiener-Hopf iterates starting from `f̂₋ = 0`. -/
noncomputable def fredholmIterSeqAlt (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) × (ℝ → ℂ) :=
  (fredholmIterStepAlt l_minus l_plus P_a_neg P_b_pos g_hat)^[n] (0, 0)

/-- Zero-th iterate of `fredholmIterSeqAlt`. -/
@[simp, grind =]
theorem fredholmIterSeqAlt_zero (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) :
    fredholmIterSeqAlt l_minus l_plus P_a_neg P_b_pos g_hat 0 = (0, 0) := rfl

/-- Step recurrence for `fredholmIterSeqAlt`. -/
@[simp, grind =]
theorem fredholmIterSeqAlt_succ (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ) (n : ℕ) :
    fredholmIterSeqAlt l_minus l_plus P_a_neg P_b_pos g_hat (n + 1) =
      fredholmIterStepAlt l_minus l_plus P_a_neg P_b_pos g_hat
        (fredholmIterSeqAlt l_minus l_plus P_a_neg P_b_pos g_hat n) :=
  Function.iterate_succ_apply' _ n (0, 0)

/-- `fredholmIterStep` and `fredholmIterStepAlt` share the exact same fixed points. -/
theorem fredholmIterStep_isFixedPt_iff_alt (l_minus l_plus : ℝ → ℂ)
    (P_a_neg P_b_pos : (ℝ → ℂ) → (ℝ → ℂ)) (g_hat : ℝ → ℂ)
    (p : (ℝ → ℂ) × (ℝ → ℂ)) :
    Function.IsFixedPt (fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat) p ↔
      Function.IsFixedPt (fredholmIterStepAlt l_minus l_plus P_a_neg P_b_pos g_hat) p := by
  rcases p with ⟨fm, fp⟩
  simp only [Function.IsFixedPt, fredholmIterStep_apply, fredholmIterStepAlt_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1] at h2; refine ⟨?_, h2⟩; rw [h2]; exact h1
  · rintro ⟨h1, h2⟩; rw [h2] at h1; refine ⟨h1, ?_⟩; rw [h1]; exact h2

/-- Exact residual identity after half-step 1: given `f̂₊`, the half-step outputs `f̂₀` and `f̂₋`
satisfy `l̂(ξ) f̂₀(ξ) + f̂₋(ξ) + f̂₊(ξ) = ĝ₀(ξ)` identically. -/
theorem fredholmStep1_residual {l_hat l_minus l_plus : ℝ → ℂ}
    {P_a_pos P_a_neg : (ℝ → ℂ) → (ℝ → ℂ)} {g_hat f_plus : ℝ → ℂ} {ξ : ℝ}
    (hl : l_hat ξ = l_minus ξ * l_plus ξ) (hlm : l_minus ξ ≠ 0) (hlp : l_plus ξ ≠ 0)
    (hPa : P_a_pos (fredholmStep1C l_minus g_hat f_plus) ξ +
      P_a_neg (fredholmStep1C l_minus g_hat f_plus) ξ =
        fredholmStep1C l_minus g_hat f_plus ξ) :
    l_hat ξ * fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ +
      fredholmStep1FMinus l_minus P_a_neg g_hat f_plus ξ + f_plus ξ = g_hat ξ := by
  have h1 : l_plus ξ * (l_plus ξ)⁻¹ = 1 := mul_inv_cancel₀ hlp
  have h2 : l_minus ξ * (l_minus ξ)⁻¹ = 1 := mul_inv_cancel₀ hlm
  rw [hl]
  simp only [fredholmStep1F0_apply, fredholmStep1FMinus_apply, fredholmStep1C_apply] at hPa ⊢
  linear_combination l_minus ξ * P_a_pos (fredholmStep1C l_minus g_hat f_plus) ξ * h1 +
    l_minus ξ * hPa + (g_hat ξ - f_plus ξ) * h2

/-- Exact residual identity after half-step 2: given `f̂₋`, the half-step outputs `f̂₀` and `f̂₊`
satisfy `l̂(ξ) f̂₀(ξ) + f̂₋(ξ) + f̂₊(ξ) = ĝ₀(ξ)` identically. -/
theorem fredholmStep2_residual {l_hat l_minus l_plus : ℝ → ℂ}
    {P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)} {g_hat f_minus : ℝ → ℂ} {ξ : ℝ}
    (hl : l_hat ξ = l_minus ξ * l_plus ξ) (hlm : l_minus ξ ≠ 0) (hlp : l_plus ξ ≠ 0)
    (hPb : P_b_pos (fredholmStep2C l_plus g_hat f_minus) ξ +
      P_b_neg (fredholmStep2C l_plus g_hat f_minus) ξ =
        fredholmStep2C l_plus g_hat f_minus ξ) :
    l_hat ξ * fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ξ +
      f_minus ξ + fredholmStep2FPlus l_plus P_b_pos g_hat f_minus ξ = g_hat ξ := by
  have h1 : l_minus ξ * (l_minus ξ)⁻¹ = 1 := mul_inv_cancel₀ hlm
  have h2 : l_plus ξ * (l_plus ξ)⁻¹ = 1 := mul_inv_cancel₀ hlp
  rw [hl]
  simp only [fredholmStep2F0_apply, fredholmStep2FPlus_apply, fredholmStep2C_apply] at hPb ⊢
  linear_combination l_plus ξ * P_b_neg (fredholmStep2C l_plus g_hat f_minus) ξ * h1 +
    l_plus ξ * hPb + (g_hat ξ - f_minus ξ) * h2

/-- Half-step 1 residual specialized to `shiftedPlemeljPos a iH` and `shiftedPlemeljNeg a iH`. -/
theorem fredholmStep1_residual_plemelj (a : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ))
    {l_hat l_minus l_plus g_hat f_plus : ℝ → ℂ} {ξ : ℝ}
    (hl : l_hat ξ = l_minus ξ * l_plus ξ) (hlm : l_minus ξ ≠ 0) (hlp : l_plus ξ ≠ 0) :
    l_hat ξ * fredholmStep1F0 l_plus (shiftedPlemeljPos a iH) l_minus g_hat f_plus ξ +
      fredholmStep1FMinus l_minus (shiftedPlemeljNeg a iH) g_hat f_plus ξ + f_plus ξ = g_hat ξ :=
  fredholmStep1_residual hl hlm hlp (shiftedPlemeljPos_add_shiftedPlemeljNeg a iH _ ξ)

/-- Half-step 2 residual specialized to `shiftedPlemeljPos b iH` and `shiftedPlemeljNeg b iH`. -/
theorem fredholmStep2_residual_plemelj (b : ℝ) (iH : (ℝ → ℂ) → (ℝ → ℂ))
    {l_hat l_minus l_plus g_hat f_minus : ℝ → ℂ} {ξ : ℝ}
    (hl : l_hat ξ = l_minus ξ * l_plus ξ) (hlm : l_minus ξ ≠ 0) (hlp : l_plus ξ ≠ 0) :
    l_hat ξ * fredholmStep2F0 l_minus (shiftedPlemeljNeg b iH) l_plus g_hat f_minus ξ +
      f_minus ξ + fredholmStep2FPlus l_plus (shiftedPlemeljPos b iH) g_hat f_minus ξ = g_hat ξ :=
  fredholmStep2_residual hl hlm hlp (shiftedPlemeljPos_add_shiftedPlemeljNeg b iH _ ξ)

/-- At any fixed point `(f_minus, f_plus)` of `fredholmIterStep`, the two reconstructions
`fredholmStep1F0` and `fredholmStep2F0` of `f̂₀` coincide and solve Eq. `(4.5)` (`eq:F_FT`). -/
theorem fredholmIter_fixedPoint_solves {l_hat l_minus l_plus : ℝ → ℂ}
    {P_a_pos P_a_neg P_b_pos P_b_neg : (ℝ → ℂ) → (ℝ → ℂ)} {g_hat : ℝ → ℂ}
    {f_minus f_plus : ℝ → ℂ}
    (hfix : Function.IsFixedPt (fredholmIterStep l_minus l_plus P_a_neg P_b_pos g_hat)
      (f_minus, f_plus))
    (hl : ∀ ξ, l_hat ξ = l_minus ξ * l_plus ξ)
    (hlm : ∀ ξ, l_minus ξ ≠ 0) (hlp : ∀ ξ, l_plus ξ ≠ 0)
    (hPa : ∀ h ξ, P_a_pos h ξ + P_a_neg h ξ = h ξ)
    (hPb : ∀ h ξ, P_b_pos h ξ + P_b_neg h ξ = h ξ) :
    fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus =
      fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ∧
    ∀ ξ : ℝ,
      l_hat ξ * fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ +
        f_minus ξ + f_plus ξ = g_hat ξ := by
  simp only [Function.IsFixedPt, fredholmIterStep_apply, Prod.mk.injEq] at hfix
  rcases hfix with ⟨hfm, hfp⟩
  rw [hfm] at hfp
  have hsol1 : ∀ ξ : ℝ,
      l_hat ξ * fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ +
        f_minus ξ + f_plus ξ = g_hat ξ := fun ξ ↦ by
    have hr := fredholmStep1_residual (hl ξ) (hlm ξ) (hlp ξ)
      (hPa (fredholmStep1C l_minus g_hat f_plus) ξ)
    rwa [hfm] at hr
  have hsol2 : ∀ ξ : ℝ,
      l_hat ξ * fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ξ +
        f_minus ξ + f_plus ξ = g_hat ξ := fun ξ ↦ by
    have hr := fredholmStep2_residual (hl ξ) (hlm ξ) (hlp ξ)
      (hPb (fredholmStep2C l_plus g_hat f_minus) ξ)
    rwa [hfp] at hr
  refine ⟨?_, hsol1⟩
  ext ξ
  have hl_ne : l_hat ξ ≠ 0 := by rw [hl ξ]; exact mul_ne_zero (hlm ξ) (hlp ξ)
  have hdiff : l_hat ξ *
      (fredholmStep1F0 l_plus P_a_pos l_minus g_hat f_plus ξ -
        fredholmStep2F0 l_minus P_b_neg l_plus g_hat f_minus ξ) = 0 := by
    linear_combination hsol1 ξ - hsol2 ξ
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hl_ne)

/-- Banach fixed-point and geometric convergence rate for any contractive realization `T : E → E`
of the alternating Wiener-Hopf iteration operator on a complete metric space `E`. -/
theorem fredholmIter_contraction_converges {E : Type*} [MetricSpace E] [CompleteSpace E]
    {K : NNReal} {T : E → E} (hT : ContractingWith K T) (x₀ : E) :
    let _ : Nonempty E := ⟨x₀⟩
    Function.IsFixedPt T (ContractingWith.fixedPoint T hT) ∧
      (∀ n : ℕ, dist (T^[n] x₀) (ContractingWith.fixedPoint T hT) ≤
        (K : ℝ) ^ n * dist x₀ (ContractingWith.fixedPoint T hT)) ∧
      (∀ n : ℕ, dist (T^[n] x₀) (ContractingWith.fixedPoint T hT) ≤
        dist x₀ (T x₀) * (K : ℝ) ^ n / (1 - (K : ℝ))) := by
  let _ : Nonempty E := ⟨x₀⟩
  have hfix : Function.IsFixedPt T (ContractingWith.fixedPoint T hT) :=
    ContractingWith.fixedPoint_isFixedPt hT
  refine ⟨hfix, fun n ↦ ?_, fun n ↦ ContractingWith.apriori_dist_iterate_fixedPoint_le hT x₀ n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Function.iterate_succ_apply', ← hfix.eq]
    calc dist (T (T^[n] x₀)) (T (ContractingWith.fixedPoint T hT))
      _ ≤ (K : ℝ) * dist (T^[n] x₀) (ContractingWith.fixedPoint T hT) := hT.2.dist_le_mul _ _
      _ ≤ (K : ℝ) * ((K : ℝ) ^ n * dist x₀ (ContractingWith.fixedPoint T hT)) :=
          mul_le_mul_of_nonneg_left ih K.coe_nonneg
      _ = (K : ℝ) ^ (n + 1) * dist x₀ (ContractingWith.fixedPoint T hT) := by ring

end Papers.arxiv_2106_05326
