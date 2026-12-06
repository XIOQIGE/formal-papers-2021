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

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2106_05326.FourierHilbert

/-!
# Classical Wiener-Hopf Integral Equations and Multiplicative Factorization

This module formalizes Sections 1 and 3 of Guido Germano, Carolyn E. Phelan,
Daniele Marazzina, and Gianluca Fusai, *"Solution of Wiener-Hopf and Fredholm integral
equations by fast Hilbert and Fourier transforms"* (`arXiv:2106.05326`), under standard
Lean axioms.

## Main declarations
- `IsConvIntegralEq`: linear convolution integral equation on a domain `S : Set ℝ`, with
  second-kind rescaling (`isConvIntegralEq_iff_one`) and horizontal translation invariance
  (`isConvIntegralEq_shift_iff`, specialized to upper and lower half-lines).
- `IsWienerHopfRight`, `IsWienerHopfLeft`: classical Wiener-Hopf equations on `[0, +∞)`
  and `(-∞, 0]`.
- `whRightAux`, `whLeftAux`, `IsWienerHopfRightExt`, `IsWienerHopfLeftExt`: half-axis auxiliary
  extensions and whole-line extended Wiener-Hopf equations, with equivalences `whRight_to_ext`,
  `ext_to_whRight`, `whLeft_to_ext`, and `ext_to_whLeft`.
- `whSymbol`, `whRightExt_to_fourier`, `whLeftExt_to_fourier`: Fourier symbol `l - 𝓕[k](ξ)` and
  Fourier-space extended Wiener-Hopf equations.
- `IsWienerHopfFactorization`, `whRightQuotient`, `whRightFourierSol`, `whRightFourierAux`,
  `whRightPhysicalSol`, `whRight_fourier_solve`, `whRight_fourier_unique`,
  `whRight_physical_solve`: multiplicative Wiener-Hopf factorization, algebraic separation of
  `+` and `-` components, uniqueness under direct-sum decomposition, and Fourier inversion.
- `whLeftQuotient`, `whLeftFourierSol`, `whLeftFourierAux`, `whLeftPhysicalSol`,
  `whLeft_fourier_solve`, `whLeft_fourier_unique`, `whLeft_physical_solve`: symmetric solver
  for `(-∞, 0]`.

## Source correspondence
- Section 1: Eq. `(1)` (`IsConvIntegralEq`, `isConvIntegralEq_iff_one`).
- Section 3 (`sec:CWHE`): Eqs. `(3.1)`--`(3.14)` (`isConvIntegralEq_shift_iff`,
  `IsWienerHopfRight`, `IsWienerHopfLeft`, `whRightAux`, `whLeftAux`, `IsWienerHopfRightExt`,
  `IsWienerHopfLeftExt`, `whRight_to_ext`, `ext_to_whRight`, `whSymbol`,
  `whRightExt_to_fourier`, `IsWienerHopfFactorization`, `whRight_fourier_solve`,
  `whRight_fourier_unique`, `whRight_physical_solve`, and the left half-line analogues).

## Formalization Notes
No mathematical errata in Sections 1 and 3.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped FourierTransform Topology Convolution

namespace Papers.arxiv_2106_05326

/-! ### General Convolution Integral Equation on a Domain `S` -/

/-- Linear convolution integral equation on a domain `S : Set ℝ`:
`l * f(x) - ∫_{y ∈ S} k(x - y) * f(y) dy = g(x)` for all `x ∈ S`. -/
def IsConvIntegralEq (l : ℂ) (k g : ℝ → ℂ) (S : Set ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ x ∈ S, l * f x - ∫ y in S, k (x - y) * f y = g x

/-- Definitional unfolding lemma for `IsConvIntegralEq`. -/
theorem isConvIntegralEq_def (l : ℂ) (k g : ℝ → ℂ) (S : Set ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g S f ↔ ∀ x ∈ S, l * f x - ∫ y in S, k (x - y) * f y = g x :=
  Iff.rfl

/-- Pointwise characterization of `IsConvIntegralEq`. -/
@[simp, grind =]
theorem isConvIntegralEq_iff (l : ℂ) (k g : ℝ → ℂ) (S : Set ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g S f ↔ ∀ x ∈ S, l * f x - ∫ y in S, k (x - y) * f y = g x :=
  Iff.rfl

/-- Second-kind rescaling: for `l ≠ 0`, dividing `k` and `g` by `l` reduces `IsConvIntegralEq`
to the normalized equation with parameter `1`. -/
theorem isConvIntegralEq_iff_one {l : ℂ} (hl : l ≠ 0) (k g : ℝ → ℂ) (S : Set ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g S f ↔
      IsConvIntegralEq 1 (fun x ↦ l⁻¹ * k x) (fun x ↦ l⁻¹ * g x) S f := by
  simp only [isConvIntegralEq_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hint : (∫ y in S, (l⁻¹ * k (x - y)) * f y) = l⁻¹ * ∫ y in S, k (x - y) * f y := by
    simp_rw [mul_assoc]; exact integral_const_mul l⁻¹ _
  have hmul : l⁻¹ * (l * f x - ∫ y in S, k (x - y) * f y) =
      f x - l⁻¹ * ∫ y in S, k (x - y) * f y := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  rw [hint, one_mul, ← hmul]
  exact (mul_right_inj' (inv_ne_zero hl)).symm

private lemma setIntegral_shift_sub (k f : ℝ → ℂ) (S : Set ℝ) (u a : ℝ) :
    (∫ v in (fun w : ℝ ↦ w + a) ⁻¹' S, k (u - v) * f (v + a)) =
      ∫ y in S, k ((u + a) - y) * f y := by
  have harg : (fun v : ℝ ↦ k (u - v) * f (v + a)) =
      fun v : ℝ ↦ k ((u + a) - (v + a)) * f (v + a) := by
    ext v; rw [add_sub_add_right_eq_sub]
  rw [harg]
  exact (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding (fun y : ℝ ↦ k ((u + a) - y) * f y) S

/-- Horizontal translation invariance of `IsConvIntegralEq` under `x ↦ x - a`. -/
theorem isConvIntegralEq_shift_iff (l : ℂ) (k g : ℝ → ℂ) (S : Set ℝ) (a : ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g S f ↔
      IsConvIntegralEq l k (fun u ↦ g (u + a)) ((fun u ↦ u + a) ⁻¹' S) (fun u ↦ f (u + a)) := by
  simp only [isConvIntegralEq_iff, Set.mem_preimage]
  refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [setIntegral_shift_sub]; exact h (u + a) hu
  · have hstep := h (x - a) (by rwa [sub_add_cancel])
    rwa [setIntegral_shift_sub, sub_add_cancel] at hstep

/-- Shifting `[a, +∞)` to `[0, +∞)`. -/
theorem isConvIntegralEq_Ici_iff (l : ℂ) (k g : ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g (Set.Ici a) f ↔
      IsConvIntegralEq l k (fun u ↦ g (u + a)) (Set.Ici 0) (fun u ↦ f (u + a)) := by
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Set.Ici a = Set.Ici 0 := by ext u; simp
  rw [isConvIntegralEq_shift_iff l k g (Set.Ici a) a f, hpre]

/-- Shifting `(a, +∞)` to `(0, +∞)`. -/
theorem isConvIntegralEq_Ioi_iff (l : ℂ) (k g : ℝ → ℂ) (a : ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g (Set.Ioi a) f ↔
      IsConvIntegralEq l k (fun u ↦ g (u + a)) (Set.Ioi 0) (fun u ↦ f (u + a)) := by
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext u; simp
  rw [isConvIntegralEq_shift_iff l k g (Set.Ioi a) a f, hpre]

/-- Shifting `(-∞, b]` to `(-∞, 0]`. -/
theorem isConvIntegralEq_Iic_iff (l : ℂ) (k g : ℝ → ℂ) (b : ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g (Set.Iic b) f ↔
      IsConvIntegralEq l k (fun u ↦ g (u + b)) (Set.Iic 0) (fun u ↦ f (u + b)) := by
  have hpre : (fun u : ℝ ↦ u + b) ⁻¹' Set.Iic b = Set.Iic 0 := by ext u; simp
  rw [isConvIntegralEq_shift_iff l k g (Set.Iic b) b f, hpre]

/-- Shifting `(-∞, b)` to `(-∞, 0)`. -/
theorem isConvIntegralEq_Iio_iff (l : ℂ) (k g : ℝ → ℂ) (b : ℝ) (f : ℝ → ℂ) :
    IsConvIntegralEq l k g (Set.Iio b) f ↔
      IsConvIntegralEq l k (fun u ↦ g (u + b)) (Set.Iio 0) (fun u ↦ f (u + b)) := by
  have hpre : (fun u : ℝ ↦ u + b) ⁻¹' Set.Iio b = Set.Iio 0 := by ext u; simp
  rw [isConvIntegralEq_shift_iff l k g (Set.Iio b) b f, hpre]

/-! ### Classical Wiener-Hopf Equations and Whole-Line Extensions -/

/-- Classical right Wiener-Hopf integral equation on `[0, +∞)`. -/
def IsWienerHopfRight (l : ℂ) (k g f : ℝ → ℂ) : Prop :=
  IsConvIntegralEq l k g (Set.Ici 0) f

/-- Definitional unfolding lemma for `IsWienerHopfRight`. -/
theorem isWienerHopfRight_def (l : ℂ) (k g f : ℝ → ℂ) :
    IsWienerHopfRight l k g f ↔ IsConvIntegralEq l k g (Set.Ici 0) f := Iff.rfl

/-- Pointwise characterization of `IsWienerHopfRight`. -/
@[simp, grind =]
theorem isWienerHopfRight_iff (l : ℂ) (k g f : ℝ → ℂ) :
    IsWienerHopfRight l k g f ↔
      ∀ x ∈ Set.Ici (0 : ℝ), l * f x - ∫ y in Set.Ici (0 : ℝ), k (x - y) * f y = g x :=
  Iff.rfl

/-- Classical left Wiener-Hopf integral equation on `(-∞, 0]`. -/
def IsWienerHopfLeft (l : ℂ) (k g f : ℝ → ℂ) : Prop :=
  IsConvIntegralEq l k g (Set.Iic 0) f

/-- Definitional unfolding lemma for `IsWienerHopfLeft`. -/
theorem isWienerHopfLeft_def (l : ℂ) (k g f : ℝ → ℂ) :
    IsWienerHopfLeft l k g f ↔ IsConvIntegralEq l k g (Set.Iic 0) f := Iff.rfl

/-- Pointwise characterization of `IsWienerHopfLeft`. -/
@[simp, grind =]
theorem isWienerHopfLeft_iff (l : ℂ) (k g f : ℝ → ℂ) :
    IsWienerHopfLeft l k g f ↔
      ∀ x ∈ Set.Iic (0 : ℝ), l * f x - ∫ y in Set.Iic (0 : ℝ), k (x - y) * f y = g x :=
  Iff.rfl

/-- Auxiliary negative-half-axis function `f₋(x)` for the right Wiener-Hopf equation:
`∫ y, k(x - y) * f₊(y) dy` for `x < 0` and `0` for `x ≥ 0`. -/
noncomputable def whRightAux (k f_pos : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < 0 then ∫ y : ℝ, k (x - y) * f_pos y else 0

/-- Definitional unfolding lemma for `whRightAux`. -/
theorem whRightAux_def (k f_pos : ℝ → ℂ) (x : ℝ) :
    whRightAux k f_pos x = if x < 0 then ∫ y : ℝ, k (x - y) * f_pos y else 0 := rfl

/-- Pointwise evaluation of `whRightAux`. -/
@[simp, grind =]
theorem whRightAux_apply (k f_pos : ℝ → ℂ) (x : ℝ) :
    whRightAux k f_pos x = if x < 0 then ∫ y : ℝ, k (x - y) * f_pos y else 0 := rfl

/-- Auxiliary positive-half-axis function `f₊(x)` for the left Wiener-Hopf equation:
`∫ y, k(x - y) * f₋(y) dy` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def whLeftAux (k f_neg : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ∫ y : ℝ, k (x - y) * f_neg y else 0

/-- Definitional unfolding lemma for `whLeftAux`. -/
theorem whLeftAux_def (k f_neg : ℝ → ℂ) (x : ℝ) :
    whLeftAux k f_neg x = if 0 < x then ∫ y : ℝ, k (x - y) * f_neg y else 0 := rfl

/-- Pointwise evaluation of `whLeftAux`. -/
@[simp, grind =]
theorem whLeftAux_apply (k f_neg : ℝ → ℂ) (x : ℝ) :
    whLeftAux k f_neg x = if 0 < x then ∫ y : ℝ, k (x - y) * f_neg y else 0 := rfl

/-- Whole-line extended right Wiener-Hopf equation:
`l * f₊(x) - (k * f₊)(x) + f₋(x) = g₊(x)` for all `x ∈ ℝ`. -/
def IsWienerHopfRightExt (l : ℂ) (k g_pos f_pos f_neg : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, l * f_pos x -
    MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
    f_neg x = g_pos x

/-- Definitional unfolding lemma for `IsWienerHopfRightExt`. -/
theorem isWienerHopfRightExt_def (l : ℂ) (k g_pos f_pos f_neg : ℝ → ℂ) :
    IsWienerHopfRightExt l k g_pos f_pos f_neg ↔
      ∀ x : ℝ, l * f_pos x -
        MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
        f_neg x = g_pos x := Iff.rfl

/-- Pointwise characterization of `IsWienerHopfRightExt`. -/
@[simp, grind =]
theorem isWienerHopfRightExt_iff (l : ℂ) (k g_pos f_pos f_neg : ℝ → ℂ) :
    IsWienerHopfRightExt l k g_pos f_pos f_neg ↔
      ∀ x : ℝ, l * f_pos x -
        MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
        f_neg x = g_pos x := Iff.rfl

/-- Whole-line extended left Wiener-Hopf equation:
`l * f₋(x) - (k * f₋)(x) + f₊(x) = g₋(x)` for all `x ∈ ℝ`. -/
def IsWienerHopfLeftExt (l : ℂ) (k g_neg f_neg f_pos : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, l * f_neg x -
    MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
    f_pos x = g_neg x

/-- Definitional unfolding lemma for `IsWienerHopfLeftExt`. -/
theorem isWienerHopfLeftExt_def (l : ℂ) (k g_neg f_neg f_pos : ℝ → ℂ) :
    IsWienerHopfLeftExt l k g_neg f_neg f_pos ↔
      ∀ x : ℝ, l * f_neg x -
        MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
        f_pos x = g_neg x := Iff.rfl

/-- Pointwise characterization of `IsWienerHopfLeftExt`. -/
@[simp, grind =]
theorem isWienerHopfLeftExt_iff (l : ℂ) (k g_neg f_neg f_pos : ℝ → ℂ) :
    IsWienerHopfLeftExt l k g_neg f_neg f_pos ↔
      ∀ x : ℝ, l * f_neg x -
        MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x +
        f_pos x = g_neg x := Iff.rfl

private lemma convolution_mul_eq_integral (k f : ℝ → ℂ) (x : ℝ) :
    MeasureTheory.convolution k f (ContinuousLinearMap.mul ℂ ℂ) MeasureTheory.volume x =
      ∫ y : ℝ, k (x - y) * f y := by
  rw [MeasureTheory.convolution_def]
  have hneg := integral_neg_eq_self (fun t : ℝ ↦ k t * f (x - t)) volume
  have hadd :=
    integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ k (-y) * f (x - (-y))) (-x)
  refine (hadd.trans hneg).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have h1 : -(y + -x) = x - y := by ring
  rw [h1, sub_sub_cancel]

private lemma integral_mul_eq_setIntegral_Ici {f : ℝ → ℂ} (hf : Set.EqOn f 0 (Set.Iio 0))
    (k : ℝ → ℂ) (x : ℝ) :
    (∫ y : ℝ, k (x - y) * f y) = ∫ y in Set.Ici (0 : ℝ), k (x - y) * f y := by
  have hind : (fun y : ℝ ↦ k (x - y) * f y) =
      (Set.Ici (0 : ℝ)).indicator (fun y : ℝ ↦ k (x - y) * f y) := by
    ext y
    by_cases hy : y ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hf (not_le.mp hy), Pi.zero_apply, mul_zero]
  conv_lhs => rw [hind]
  rw [integral_indicator measurableSet_Ici]

private lemma integral_mul_eq_setIntegral_Iic {f : ℝ → ℂ} (hf : Set.EqOn f 0 (Set.Ioi 0))
    (k : ℝ → ℂ) (x : ℝ) :
    (∫ y : ℝ, k (x - y) * f y) = ∫ y in Set.Iic (0 : ℝ), k (x - y) * f y := by
  have hind : (fun y : ℝ ↦ k (x - y) * f y) =
      (Set.Iic (0 : ℝ)).indicator (fun y : ℝ ↦ k (x - y) * f y) := by
    ext y
    by_cases hy : y ∈ Set.Iic (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hf (not_le.mp hy), Pi.zero_apply, mul_zero]
  conv_lhs => rw [hind]
  rw [integral_indicator measurableSet_Iic]

/-- Restriction from the whole-line extended right Wiener-Hopf equation to `[0, +∞)`:
if `f₊` and `g₊` vanish on `(-∞, 0)` and `f₋` vanishes on `[0, +∞)`, then `f₊` solves the
classical right Wiener-Hopf equation and `f₋ = whRightAux k f₊`. -/
theorem ext_to_whRight {l : ℂ} {k g_pos f_pos f_neg : ℝ → ℂ}
    (hf_pos : Set.EqOn f_pos 0 (Set.Iio 0))
    (hg_pos : Set.EqOn g_pos 0 (Set.Iio 0))
    (hf_neg : Set.EqOn f_neg 0 (Set.Ici 0))
    (hext : IsWienerHopfRightExt l k g_pos f_pos f_neg) :
    IsWienerHopfRight l k g_pos f_pos ∧ f_neg = whRightAux k f_pos := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hstep := hext x
    rwa [convolution_mul_eq_integral, integral_mul_eq_setIntegral_Ici hf_pos, hf_neg hx,
      Pi.zero_apply, add_zero] at hstep
  · ext x
    by_cases hx : x < 0
    · have hstep := hext x
      rw [convolution_mul_eq_integral, hf_pos hx, hg_pos hx, Pi.zero_apply, mul_zero,
        zero_sub] at hstep
      rw [whRightAux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      exact (neg_add_eq_zero.mp hstep).symm
    · have hx0 : x ∈ Set.Ici (0 : ℝ) := not_lt.mp hx
      rw [hf_neg hx0, Pi.zero_apply, whRightAux_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Extension of a solution `f` of the classical right Wiener-Hopf equation on `[0, +∞)` to the
whole real axis via `f₊ = projPos f`, `g₊ = projPos g`, and `f₋ = whRightAux k f₊`. -/
theorem whRight_to_ext {l : ℂ} {k g f : ℝ → ℂ} (hwh : IsWienerHopfRight l k g f) :
    IsWienerHopfRightExt l k (projPos g) (projPos f) (whRightAux k (projPos f)) := by
  have hf_zero : Set.EqOn (projPos f) 0 (Set.Iio 0) :=
    fun _ hx ↦ Set.indicator_of_notMem (not_le.mpr hx) f
  intro x
  rw [convolution_mul_eq_integral, whRightAux_apply]
  by_cases hx : 0 ≤ x
  · have hx_mem : x ∈ Set.Ici (0 : ℝ) := hx
    have hint : (∫ y : ℝ, k (x - y) * projPos f y) = ∫ y in Set.Ici (0 : ℝ), k (x - y) * f y := by
      rw [integral_mul_eq_setIntegral_Ici hf_zero]
      exact setIntegral_congr_fun measurableSet_Ici fun y hy ↦ by
        rw [projPos_apply, Set.indicator_of_mem hy]
    rw [projPos_apply, Set.indicator_of_mem hx_mem, projPos_apply, Set.indicator_of_mem hx_mem,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), hint, add_zero]
    exact hwh x hx_mem
  · have hx_lt : x < 0 := not_le.mp hx
    rw [projPos_apply, Set.indicator_of_notMem hx, projPos_apply, Set.indicator_of_notMem hx,
      ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h, mul_zero, zero_sub, neg_add_cancel]

/-- Restriction from the whole-line extended left Wiener-Hopf equation to `(-∞, 0]`:
if `f₋` and `g₋` vanish on `(0, +∞)` and `f₊` vanishes on `(-∞, 0]`, then `f₋` solves the
classical left Wiener-Hopf equation and `f₊ = whLeftAux k f₋`. -/
theorem ext_to_whLeft {l : ℂ} {k g_neg f_neg f_pos : ℝ → ℂ}
    (hf_neg : Set.EqOn f_neg 0 (Set.Ioi 0))
    (hg_neg : Set.EqOn g_neg 0 (Set.Ioi 0))
    (hf_pos : Set.EqOn f_pos 0 (Set.Iic 0))
    (hext : IsWienerHopfLeftExt l k g_neg f_neg f_pos) :
    IsWienerHopfLeft l k g_neg f_neg ∧ f_pos = whLeftAux k f_neg := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hstep := hext x
    rwa [convolution_mul_eq_integral, integral_mul_eq_setIntegral_Iic hf_neg, hf_pos hx,
      Pi.zero_apply, add_zero] at hstep
  · ext x
    by_cases hx : 0 < x
    · have hstep := hext x
      rw [convolution_mul_eq_integral, hf_neg hx, hg_neg hx, Pi.zero_apply, mul_zero,
        zero_sub] at hstep
      rw [whLeftAux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      exact (neg_add_eq_zero.mp hstep).symm
    · have hx0 : x ∈ Set.Iic (0 : ℝ) := not_lt.mp hx
      rw [hf_pos hx0, Pi.zero_apply, whLeftAux_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Extension of a solution `f` of the classical left Wiener-Hopf equation on `(-∞, 0]` to the
whole real axis via `f₋ = projBelow 0 f`, `g₋ = projBelow 0 g`, and `f₊ = whLeftAux k f₋`. -/
theorem whLeft_to_ext {l : ℂ} {k g f : ℝ → ℂ} (hwh : IsWienerHopfLeft l k g f) :
    IsWienerHopfLeftExt l k (projBelow 0 g) (projBelow 0 f) (whLeftAux k (projBelow 0 f)) := by
  have hf_zero : Set.EqOn (projBelow 0 f) 0 (Set.Ioi 0) :=
    fun _ hx ↦ Set.indicator_of_notMem (not_le.mpr hx) f
  intro x
  rw [convolution_mul_eq_integral, whLeftAux_apply]
  by_cases hx : x ≤ 0
  · have hx_mem : x ∈ Set.Iic (0 : ℝ) := hx
    have hint : (∫ y : ℝ, k (x - y) * projBelow 0 f y) =
        ∫ y in Set.Iic (0 : ℝ), k (x - y) * f y := by
      rw [integral_mul_eq_setIntegral_Iic hf_zero]
      exact setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        rw [projBelow_apply, Set.indicator_of_mem hy]
    rw [projBelow_apply, Set.indicator_of_mem hx_mem, projBelow_apply,
      Set.indicator_of_mem hx_mem, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx),
      hint, add_zero]
    exact hwh x hx_mem
  · have hx_gt : 0 < x := not_le.mp hx
    rw [projBelow_apply, Set.indicator_of_notMem hx, projBelow_apply, Set.indicator_of_notMem hx,
      ite_eq_left_iff.mpr fun h ↦ absurd hx_gt h, mul_zero, zero_sub, neg_add_cancel]

/-! ### Fourier-Space Wiener-Hopf Symbol and Equation -/

/-- Wiener-Hopf symbol in Fourier space: `l̂(ξ) = l - 𝓕[k](ξ)`. -/
noncomputable def whSymbol (l : ℂ) (k : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  l - fourierFwd k ξ

/-- Definitional unfolding lemma for `whSymbol`. -/
theorem whSymbol_def (l : ℂ) (k : ℝ → ℂ) (ξ : ℝ) :
    whSymbol l k ξ = l - fourierFwd k ξ := rfl

/-- Pointwise evaluation of `whSymbol`. -/
@[simp, grind =]
theorem whSymbol_apply (l : ℂ) (k : ℝ → ℂ) (ξ : ℝ) :
    whSymbol l k ξ = l - fourierFwd k ξ := rfl

private lemma integrable_mul_cexp_aux {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ f x * Complex.exp (Complex.I * ξ * x)) := by
  have hconv := (Real.fourierIntegral_convergent_iff (μ := volume) (-ξ / (2 * Real.pi))).2 hf
  refine hconv.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]; congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Real.inner_apply]; push_cast; field_simp [hpi]

/-- Scalar multiplication linearity of `fourierFwd`. -/
theorem fourierFwd_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierFwd (fun x ↦ c * f x) ξ = c * fourierFwd f ξ := by
  rw [fourierFwd_def, fourierFwd_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Additivity of `fourierFwd` for integrable functions. -/
theorem fourierFwd_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    fourierFwd (fun x ↦ f x + g x) ξ = fourierFwd f ξ + fourierFwd g ξ := by
  rw [fourierFwd_def, fourierFwd_def, fourierFwd_def,
    ← integral_add (integrable_mul_cexp_aux hf ξ) (integrable_mul_cexp_aux hg ξ)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Subtractivity of `fourierFwd` for integrable functions. -/
theorem fourierFwd_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    fourierFwd (fun x ↦ f x - g x) ξ = fourierFwd f ξ - fourierFwd g ξ := by
  rw [fourierFwd_def, fourierFwd_def, fourierFwd_def,
    ← integral_sub (integrable_mul_cexp_aux hf ξ) (integrable_mul_cexp_aux hg ξ)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Fourier-space right Wiener-Hopf equation:
`whSymbol l k ξ * 𝓕[f₊](ξ) + 𝓕[f₋](ξ) = 𝓕[g₊](ξ)`. -/
theorem whRightExt_to_fourier {l : ℂ} {k g_pos f_pos f_neg : ℝ → ℂ}
    (hk : Integrable k) (hf_pos : Integrable f_pos) (hf_neg : Integrable f_neg)
    (hext : IsWienerHopfRightExt l k g_pos f_pos f_neg) (ξ : ℝ) :
    whSymbol l k ξ * fourierFwd f_pos ξ + fourierFwd f_neg ξ = fourierFwd g_pos ξ := by
  have hconv : Integrable
      (MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) volume) :=
    hk.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hf_pos
  have hsub : Integrable (fun x ↦ l * f_pos x -
      MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) volume x) :=
    (hf_pos.const_mul l).sub hconv
  have hfun : g_pos = fun x ↦ (l * f_pos x -
      MeasureTheory.convolution k f_pos (ContinuousLinearMap.mul ℂ ℂ) volume x) + f_neg x := by
    ext x; exact (hext x).symm
  rw [hfun, fourierFwd_add hsub hf_neg ξ, fourierFwd_sub (hf_pos.const_mul l) hconv ξ,
    fourierFwd_const_mul, fourierFwd_convolution hk hf_pos ξ, whSymbol_apply]
  ring

/-- Fourier-space left Wiener-Hopf equation:
`whSymbol l k ξ * 𝓕[f₋](ξ) + 𝓕[f₊](ξ) = 𝓕[g₋](ξ)`. -/
theorem whLeftExt_to_fourier {l : ℂ} {k g_neg f_neg f_pos : ℝ → ℂ}
    (hk : Integrable k) (hf_neg : Integrable f_neg) (hf_pos : Integrable f_pos)
    (hext : IsWienerHopfLeftExt l k g_neg f_neg f_pos) (ξ : ℝ) :
    whSymbol l k ξ * fourierFwd f_neg ξ + fourierFwd f_pos ξ = fourierFwd g_neg ξ := by
  have hconv : Integrable
      (MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) volume) :=
    hk.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hf_neg
  have hsub : Integrable (fun x ↦ l * f_neg x -
      MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) volume x) :=
    (hf_neg.const_mul l).sub hconv
  have hfun : g_neg = fun x ↦ (l * f_neg x -
      MeasureTheory.convolution k f_neg (ContinuousLinearMap.mul ℂ ℂ) volume x) + f_pos x := by
    ext x; exact (hext x).symm
  rw [hfun, fourierFwd_add hsub hf_pos ξ, fourierFwd_sub (hf_neg.const_mul l) hconv ξ,
    fourierFwd_const_mul, fourierFwd_convolution hk hf_neg ξ, whSymbol_apply]
  ring

/-! ### Multiplicative Wiener-Hopf Factorization and Exact Solution -/

/-- Multiplicative Wiener-Hopf factorization `l̂(ξ) = l̂₋(ξ) * l̂₊(ξ)` with nonvanishing factors
on `ℝ`. -/
def IsWienerHopfFactorization (l : ℂ) (k l_minus l_plus : ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ, whSymbol l k ξ = l_minus ξ * l_plus ξ ∧ l_minus ξ ≠ 0 ∧ l_plus ξ ≠ 0

/-- Definitional unfolding lemma for `IsWienerHopfFactorization`. -/
theorem isWienerHopfFactorization_def (l : ℂ) (k l_minus l_plus : ℝ → ℂ) :
    IsWienerHopfFactorization l k l_minus l_plus ↔
      ∀ ξ : ℝ, whSymbol l k ξ = l_minus ξ * l_plus ξ ∧ l_minus ξ ≠ 0 ∧ l_plus ξ ≠ 0 := Iff.rfl

/-- Pointwise characterization of `IsWienerHopfFactorization`. -/
@[simp, grind =]
theorem isWienerHopfFactorization_iff (l : ℂ) (k l_minus l_plus : ℝ → ℂ) :
    IsWienerHopfFactorization l k l_minus l_plus ↔
      ∀ ξ : ℝ, whSymbol l k ξ = l_minus ξ * l_plus ξ ∧ l_minus ξ ≠ 0 ∧ l_plus ξ ≠ 0 := Iff.rfl

/-- Right-equation Fourier quotient `ĉ(ξ) = l̂₋(ξ)⁻¹ * ĝ₊(ξ)`. -/
noncomputable def whRightQuotient (l_minus g_hat : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_minus ξ)⁻¹ * g_hat ξ

/-- Definitional unfolding lemma for `whRightQuotient`. -/
theorem whRightQuotient_def (l_minus g_hat : ℝ → ℂ) (ξ : ℝ) :
    whRightQuotient l_minus g_hat ξ = (l_minus ξ)⁻¹ * g_hat ξ := rfl

/-- Pointwise evaluation of `whRightQuotient`. -/
@[simp, grind =]
theorem whRightQuotient_apply (l_minus g_hat : ℝ → ℂ) (ξ : ℝ) :
    whRightQuotient l_minus g_hat ξ = (l_minus ξ)⁻¹ * g_hat ξ := rfl

/-- Right-equation Fourier solution `f̂₊(ξ) = l̂₊(ξ)⁻¹ * ĉ₊(ξ)`. -/
noncomputable def whRightFourierSol (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_plus ξ)⁻¹ * c_plus ξ

/-- Definitional unfolding lemma for `whRightFourierSol`. -/
theorem whRightFourierSol_def (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) :
    whRightFourierSol l_plus c_plus ξ = (l_plus ξ)⁻¹ * c_plus ξ := rfl

/-- Pointwise evaluation of `whRightFourierSol`. -/
@[simp, grind =]
theorem whRightFourierSol_apply (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) :
    whRightFourierSol l_plus c_plus ξ = (l_plus ξ)⁻¹ * c_plus ξ := rfl

/-- Right-equation Fourier auxiliary component `f̂₋(ξ) = l̂₋(ξ) * ĉ₋(ξ)`. -/
def whRightFourierAux (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  l_minus ξ * c_minus ξ

/-- Definitional unfolding lemma for `whRightFourierAux`. -/
theorem whRightFourierAux_def (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) :
    whRightFourierAux l_minus c_minus ξ = l_minus ξ * c_minus ξ := rfl

/-- Pointwise evaluation of `whRightFourierAux`. -/
@[simp, grind =]
theorem whRightFourierAux_apply (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) :
    whRightFourierAux l_minus c_minus ξ = l_minus ξ * c_minus ξ := rfl

/-- Right-equation physical-space solution `f₊(x) = 𝓕⁻¹[l̂₊⁻¹ * ĉ₊](x)`. -/
noncomputable def whRightPhysicalSol (l_plus c_plus : ℝ → ℂ) : ℝ → ℂ :=
  fourierInv (whRightFourierSol l_plus c_plus)

/-- Definitional unfolding lemma for `whRightPhysicalSol`. -/
theorem whRightPhysicalSol_def (l_plus c_plus : ℝ → ℂ) :
    whRightPhysicalSol l_plus c_plus = fourierInv (whRightFourierSol l_plus c_plus) := rfl

/-- Pointwise evaluation of `whRightPhysicalSol`. -/
@[simp, grind =]
theorem whRightPhysicalSol_apply (l_plus c_plus : ℝ → ℂ) (x : ℝ) :
    whRightPhysicalSol l_plus c_plus x = fourierInv (whRightFourierSol l_plus c_plus) x := rfl

/-- Exact algebraic solution of the right Wiener-Hopf equation in Fourier space from a
multiplicative factorization `l̂ = l̂₋ * l̂₊` and additive decomposition `l̂₋⁻¹ * ĝ = ĉ₊ + ĉ₋`. -/
theorem whRight_fourier_solve {l : ℂ} {k l_minus l_plus g_hat c_plus c_minus : ℝ → ℂ}
    (hfac : IsWienerHopfFactorization l k l_minus l_plus) {ξ : ℝ}
    (hsplit : whRightQuotient l_minus g_hat ξ = c_plus ξ + c_minus ξ) :
    whSymbol l k ξ * whRightFourierSol l_plus c_plus ξ +
      whRightFourierAux l_minus c_minus ξ = g_hat ξ := by
  obtain ⟨hsym, hlm, hlp⟩ := hfac ξ
  rw [whRightQuotient_apply] at hsplit
  have hg : g_hat ξ = l_minus ξ * (c_plus ξ + c_minus ξ) := by
    rw [← hsplit, ← mul_assoc, mul_inv_cancel₀ hlm, one_mul]
  rw [hsym, whRightFourierSol_apply, whRightFourierAux_apply, hg]
  calc l_minus ξ * l_plus ξ * ((l_plus ξ)⁻¹ * c_plus ξ) + l_minus ξ * c_minus ξ
    _ = l_minus ξ * (l_plus ξ * (l_plus ξ)⁻¹) * c_plus ξ + l_minus ξ * c_minus ξ := by ring
    _ = l_minus ξ * (c_plus ξ + c_minus ξ) := by rw [mul_inv_cancel₀ hlp]; ring

/-- Uniqueness of the separated `+` and `-` Fourier components in the right Wiener-Hopf
factorization solver when `V_pos ∩ V_neg = {0}`. -/
theorem whRight_fourier_unique {l : ℂ}
    {k l_minus l_plus g_hat c_plus c_minus f_hat_pos f_hat_neg : ℝ → ℂ}
    {V_pos V_neg : AddSubgroup (ℝ → ℂ)}
    (hdisj : (V_pos : Set (ℝ → ℂ)) ∩ (V_neg : Set (ℝ → ℂ)) = {0})
    (hfac : IsWienerHopfFactorization l k l_minus l_plus)
    (hsplit : ∀ ξ : ℝ, whRightQuotient l_minus g_hat ξ = c_plus ξ + c_minus ξ)
    (hf_pos : l_plus * f_hat_pos ∈ V_pos) (hf_neg : l_minus⁻¹ * f_hat_neg ∈ V_neg)
    (hc_pos : c_plus ∈ V_pos) (hc_neg : c_minus ∈ V_neg)
    (heq : ∀ ξ : ℝ, whSymbol l k ξ * f_hat_pos ξ + f_hat_neg ξ = g_hat ξ) :
    f_hat_pos = whRightFourierSol l_plus c_plus ∧
      f_hat_neg = whRightFourierAux l_minus c_minus := by
  have hdiff_eq : l_plus * f_hat_pos - c_plus = c_minus - l_minus⁻¹ * f_hat_neg := by
    ext ξ
    obtain ⟨hsym, hlm, _⟩ := hfac ξ
    have h1 := heq ξ; rw [hsym] at h1
    have h2 : (l_minus ξ)⁻¹ * (l_minus ξ * l_plus ξ * f_hat_pos ξ + f_hat_neg ξ) =
        c_plus ξ + c_minus ξ := by rw [h1]; exact hsplit ξ
    have h3 : l_plus ξ * f_hat_pos ξ + (l_minus ξ)⁻¹ * f_hat_neg ξ = c_plus ξ + c_minus ξ := by
      rw [← h2, mul_add]
      congr 1
      calc l_plus ξ * f_hat_pos ξ
        _ = ((l_minus ξ)⁻¹ * l_minus ξ) * l_plus ξ * f_hat_pos ξ := by
          rw [inv_mul_cancel₀ hlm, one_mul]
        _ = (l_minus ξ)⁻¹ * (l_minus ξ * l_plus ξ * f_hat_pos ξ) := by ring
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (c_minus ξ)]; exact h3)
  have hmem : l_plus * f_hat_pos - c_plus ∈
      (V_pos : Set (ℝ → ℂ)) ∩ (V_neg : Set (ℝ → ℂ)) :=
    ⟨V_pos.sub_mem hf_pos hc_pos, by rw [hdiff_eq]; exact V_neg.sub_mem hc_neg hf_neg⟩
  rw [hdisj, Set.mem_singleton_iff] at hmem
  have hzero_neg : c_minus - l_minus⁻¹ * f_hat_neg = 0 := by rwa [← hdiff_eq]
  refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
  · obtain ⟨_, _, hlp⟩ := hfac ξ
    have hpt : l_plus ξ * f_hat_pos ξ = c_plus ξ := sub_eq_zero.mp (congr_fun hmem ξ)
    rw [whRightFourierSol_apply, ← hpt, ← mul_assoc, inv_mul_cancel₀ hlp, one_mul]
  · obtain ⟨_, hlm, _⟩ := hfac ξ
    have hpt : (l_minus ξ)⁻¹ * f_hat_neg ξ = c_minus ξ :=
      (sub_eq_zero.mp (congr_fun hzero_neg ξ)).symm
    rw [whRightFourierAux_apply, ← hpt, ← mul_assoc, mul_inv_cancel₀ hlm, one_mul]

/-- Global forward-after-inverse Fourier transform identity `𝓕[𝓕⁻¹[g]] = g` in the
angular-frequency convention. -/
theorem fourierFwd_fourierInv_eq {g : ℝ → ℂ} (hcont : Continuous g) (hg : Integrable g)
    (h𝓕g : Integrable (𝓕 g)) : fourierFwd (fourierInv g) = g := by
  let g_rev : ℝ → ℂ := fun η ↦ g (-η)
  have hinv_eq : ∀ x : ℝ, fourierInv g x = (1 / (2 * Real.pi)) * fourierFwd g_rev x := by
    intro x; rw [fourierInv_def, fourierFwd_def]; congr 1
    have hneg := integral_neg_eq_self (fun η : ℝ ↦ g (-η) * Complex.exp (Complex.I * x * η)) volume
    refine Eq.trans ?_ hneg
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [neg_neg]; congr 2; push_cast; ring)
  have h𝓕_rev : ∀ w : ℝ, 𝓕 g_rev w = 𝓕 g (-w) := by
    intro w
    conv_lhs => rw [Real.fourier_real_eq_integral_exp_smul]
    conv_rhs => rw [Real.fourier_real_eq_integral_exp_smul]
    have hneg := integral_neg_eq_self
      (fun η : ℝ ↦ Complex.exp (↑(-2 * Real.pi * η * -w) * Complex.I) • g η) volume
    refine Eq.trans ?_ hneg
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [g_rev]; congr 4; ring)
  have hinv_rev : fourierInv (fourierFwd g_rev) = g_rev :=
    fourierInv_fourierFwd_eq (hcont.comp continuous_neg) hg.comp_neg
      (by have h : 𝓕 g_rev = fun w ↦ 𝓕 g (-w) := funext h𝓕_rev; rw [h]; exact h𝓕g.comp_neg)
  ext ξ; rw [fourierFwd_def]; simp_rw [hinv_eq]
  have hint : (∫ x : ℝ, (1 / (2 * Real.pi)) * fourierFwd g_rev x *
      Complex.exp (Complex.I * ξ * x)) = fourierInv (fourierFwd g_rev) (-ξ) := by
    rw [fourierInv_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only; rw [mul_assoc]; congr 1; congr 1; congr 1; push_cast; ring)
  rw [hint, hinv_rev]; exact congr_arg g (neg_neg ξ)

/-- Physical-space solution `whRightPhysicalSol l_plus c_plus` recovers `whRightFourierSol`
under the forward Fourier transform when Fourier inversion applies. -/
theorem whRight_physical_solve {l_plus c_plus : ℝ → ℂ}
    (hcont : Continuous (whRightFourierSol l_plus c_plus))
    (hint : Integrable (whRightFourierSol l_plus c_plus))
    (h𝓕 : Integrable (𝓕 (whRightFourierSol l_plus c_plus))) :
    fourierFwd (whRightPhysicalSol l_plus c_plus) = whRightFourierSol l_plus c_plus :=
  fourierFwd_fourierInv_eq hcont hint h𝓕

/-! ### Symmetric Left Half-Line Factorization Solver (`(-∞, 0]`) -/

/-- Left-equation Fourier quotient `ĉ(ξ) = l̂₊(ξ)⁻¹ * ĝ₋(ξ)`. -/
noncomputable def whLeftQuotient (l_plus g_hat : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_plus ξ)⁻¹ * g_hat ξ

/-- Definitional unfolding lemma for `whLeftQuotient`. -/
theorem whLeftQuotient_def (l_plus g_hat : ℝ → ℂ) (ξ : ℝ) :
    whLeftQuotient l_plus g_hat ξ = (l_plus ξ)⁻¹ * g_hat ξ := rfl

/-- Pointwise evaluation of `whLeftQuotient`. -/
@[simp, grind =]
theorem whLeftQuotient_apply (l_plus g_hat : ℝ → ℂ) (ξ : ℝ) :
    whLeftQuotient l_plus g_hat ξ = (l_plus ξ)⁻¹ * g_hat ξ := rfl

/-- Left-equation Fourier solution `f̂₋(ξ) = l̂₋(ξ)⁻¹ * ĉ₋(ξ)`. -/
noncomputable def whLeftFourierSol (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (l_minus ξ)⁻¹ * c_minus ξ

/-- Definitional unfolding lemma for `whLeftFourierSol`. -/
theorem whLeftFourierSol_def (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) :
    whLeftFourierSol l_minus c_minus ξ = (l_minus ξ)⁻¹ * c_minus ξ := rfl

/-- Pointwise evaluation of `whLeftFourierSol`. -/
@[simp, grind =]
theorem whLeftFourierSol_apply (l_minus c_minus : ℝ → ℂ) (ξ : ℝ) :
    whLeftFourierSol l_minus c_minus ξ = (l_minus ξ)⁻¹ * c_minus ξ := rfl

/-- Left-equation Fourier auxiliary component `f̂₊(ξ) = l̂₊(ξ) * ĉ₊(ξ)`. -/
def whLeftFourierAux (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  l_plus ξ * c_plus ξ

/-- Definitional unfolding lemma for `whLeftFourierAux`. -/
theorem whLeftFourierAux_def (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) :
    whLeftFourierAux l_plus c_plus ξ = l_plus ξ * c_plus ξ := rfl

/-- Pointwise evaluation of `whLeftFourierAux`. -/
@[simp, grind =]
theorem whLeftFourierAux_apply (l_plus c_plus : ℝ → ℂ) (ξ : ℝ) :
    whLeftFourierAux l_plus c_plus ξ = l_plus ξ * c_plus ξ := rfl

/-- Left-equation physical-space solution `f₋(x) = 𝓕⁻¹[l̂₋⁻¹ * ĉ₋](x)`. -/
noncomputable def whLeftPhysicalSol (l_minus c_minus : ℝ → ℂ) : ℝ → ℂ :=
  fourierInv (whLeftFourierSol l_minus c_minus)

/-- Definitional unfolding lemma for `whLeftPhysicalSol`. -/
theorem whLeftPhysicalSol_def (l_minus c_minus : ℝ → ℂ) :
    whLeftPhysicalSol l_minus c_minus = fourierInv (whLeftFourierSol l_minus c_minus) := rfl

/-- Pointwise evaluation of `whLeftPhysicalSol`. -/
@[simp, grind =]
theorem whLeftPhysicalSol_apply (l_minus c_minus : ℝ → ℂ) (x : ℝ) :
    whLeftPhysicalSol l_minus c_minus x = fourierInv (whLeftFourierSol l_minus c_minus) x := rfl

/-- Exact algebraic solution of the left Wiener-Hopf equation in Fourier space from a
multiplicative factorization `l̂ = l̂₋ * l̂₊` and additive decomposition `l̂₊⁻¹ * ĝ = ĉ₊ + ĉ₋`. -/
theorem whLeft_fourier_solve {l : ℂ} {k l_minus l_plus g_hat c_plus c_minus : ℝ → ℂ}
    (hfac : IsWienerHopfFactorization l k l_minus l_plus) {ξ : ℝ}
    (hsplit : whLeftQuotient l_plus g_hat ξ = c_plus ξ + c_minus ξ) :
    whSymbol l k ξ * whLeftFourierSol l_minus c_minus ξ +
      whLeftFourierAux l_plus c_plus ξ = g_hat ξ := by
  obtain ⟨hsym, hlm, hlp⟩ := hfac ξ
  rw [whLeftQuotient_apply] at hsplit
  have hg : g_hat ξ = l_plus ξ * (c_plus ξ + c_minus ξ) := by
    rw [← hsplit, ← mul_assoc, mul_inv_cancel₀ hlp, one_mul]
  rw [hsym, whLeftFourierSol_apply, whLeftFourierAux_apply, hg]
  calc l_minus ξ * l_plus ξ * ((l_minus ξ)⁻¹ * c_minus ξ) + l_plus ξ * c_plus ξ
    _ = l_plus ξ * (l_minus ξ * (l_minus ξ)⁻¹) * c_minus ξ + l_plus ξ * c_plus ξ := by ring
    _ = l_plus ξ * (c_plus ξ + c_minus ξ) := by rw [mul_inv_cancel₀ hlm]; ring

/-- Uniqueness of the separated `+` and `-` Fourier components in the left Wiener-Hopf
factorization solver when `V_pos ∩ V_neg = {0}`. -/
theorem whLeft_fourier_unique {l : ℂ}
    {k l_minus l_plus g_hat c_plus c_minus f_hat_neg f_hat_pos : ℝ → ℂ}
    {V_pos V_neg : AddSubgroup (ℝ → ℂ)}
    (hdisj : (V_pos : Set (ℝ → ℂ)) ∩ (V_neg : Set (ℝ → ℂ)) = {0})
    (hfac : IsWienerHopfFactorization l k l_minus l_plus)
    (hsplit : ∀ ξ : ℝ, whLeftQuotient l_plus g_hat ξ = c_plus ξ + c_minus ξ)
    (hf_pos : l_plus⁻¹ * f_hat_pos ∈ V_pos) (hf_neg : l_minus * f_hat_neg ∈ V_neg)
    (hc_pos : c_plus ∈ V_pos) (hc_neg : c_minus ∈ V_neg)
    (heq : ∀ ξ : ℝ, whSymbol l k ξ * f_hat_neg ξ + f_hat_pos ξ = g_hat ξ) :
    f_hat_neg = whLeftFourierSol l_minus c_minus ∧
      f_hat_pos = whLeftFourierAux l_plus c_plus := by
  have hdiff_eq : l_minus * f_hat_neg - c_minus = c_plus - l_plus⁻¹ * f_hat_pos := by
    ext ξ
    obtain ⟨hsym, _, hlp⟩ := hfac ξ
    have h1 := heq ξ; rw [hsym] at h1
    have h2 : (l_plus ξ)⁻¹ * (l_minus ξ * l_plus ξ * f_hat_neg ξ + f_hat_pos ξ) =
        c_plus ξ + c_minus ξ := by rw [h1]; exact hsplit ξ
    have h3 : l_minus ξ * f_hat_neg ξ + (l_plus ξ)⁻¹ * f_hat_pos ξ = c_plus ξ + c_minus ξ := by
      rw [← h2, mul_add]
      congr 1
      calc l_minus ξ * f_hat_neg ξ
        _ = ((l_plus ξ)⁻¹ * l_plus ξ) * l_minus ξ * f_hat_neg ξ := by
          rw [inv_mul_cancel₀ hlp, one_mul]
        _ = (l_plus ξ)⁻¹ * (l_minus ξ * l_plus ξ * f_hat_neg ξ) := by ring
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.inv_apply]
    exact sub_eq_sub_iff_add_eq_add.mpr h3
  have hmem : l_minus * f_hat_neg - c_minus ∈
      (V_pos : Set (ℝ → ℂ)) ∩ (V_neg : Set (ℝ → ℂ)) :=
    ⟨by rw [hdiff_eq]; exact V_pos.sub_mem hc_pos hf_pos, V_neg.sub_mem hf_neg hc_neg⟩
  rw [hdisj, Set.mem_singleton_iff] at hmem
  have hzero_pos : c_plus - l_plus⁻¹ * f_hat_pos = 0 := by rwa [← hdiff_eq]
  refine ⟨funext fun ξ ↦ ?_, funext fun ξ ↦ ?_⟩
  · obtain ⟨_, hlm, _⟩ := hfac ξ
    have hpt : l_minus ξ * f_hat_neg ξ = c_minus ξ := sub_eq_zero.mp (congr_fun hmem ξ)
    rw [whLeftFourierSol_apply, ← hpt, ← mul_assoc, inv_mul_cancel₀ hlm, one_mul]
  · obtain ⟨_, _, hlp⟩ := hfac ξ
    have hpt : (l_plus ξ)⁻¹ * f_hat_pos ξ = c_plus ξ :=
      (sub_eq_zero.mp (congr_fun hzero_pos ξ)).symm
    rw [whLeftFourierAux_apply, ← hpt, ← mul_assoc, mul_inv_cancel₀ hlp, one_mul]

/-- Physical-space solution `whLeftPhysicalSol l_minus c_minus` recovers `whLeftFourierSol`
under the forward Fourier transform when Fourier inversion applies. -/
theorem whLeft_physical_solve {l_minus c_minus : ℝ → ℂ}
    (hcont : Continuous (whLeftFourierSol l_minus c_minus))
    (hint : Integrable (whLeftFourierSol l_minus c_minus))
    (h𝓕 : Integrable (𝓕 (whLeftFourierSol l_minus c_minus))) :
    fourierFwd (whLeftPhysicalSol l_minus c_minus) = whLeftFourierSol l_minus c_minus :=
  fourierFwd_fourierInv_eq hcont hint h𝓕

end Papers.arxiv_2106_05326
