module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13171.BMO
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# EJZ Type II Fourier-Domain Kernel and FFT Convolution Identity

This module formalizes the Esedoglu--Jacobs--Zhang (EJZ) Type II Fourier-domain kernel construction
in Section 3.2 and the FFT convolution identity of Siddharth Gavhale and Karel Svadlenka,
*Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`):

- **EJZ Type II Fourier-domain kernel**:
  Smooth cutoff `IsEJZCutoff ζ` (`ζ ≥ 0`, `ContDiff ℝ ⊤ ζ`, even, `ζ(x) = 0` for `|x| ≤ 1`,
  `ζ(x) = x^2` for `|x| ≥ 2`) with an explicit `C^∞` smooth cutoff `ejzSmoothCutoff` built from
  `Real.smoothTransition`, moments `ejzFourierS0`, `ejzFourierS2` (strictly positive), Fourier
  symbol `ejzFourierSymbol ζ α β ξ = (1/2) exp(-ζ(α(ξ))) + (1/2) exp(-ζ(β(ξ)))` (strictly
  positive, `≤ 1`, `= 1` at `0`), the exact discriminant solvability threshold
  `8 s₀ s₂ μ(n) ≤ c² γ(n)` (`ejzFourierAlphaPaper`, `ejzFourierBetaPaper`), Vieta identities
  `α + β = 2 π q / (s₂ c)` and `α β = π² r / (s₂ c)²`, exact 1D Fourier-slice surface tension
  `ejzFourier_surfaceTension_slice_eq`, and exact Fourier-slice hyperplane mobility
  `ejzFourier_mobility_slice_eq`.
- **FFT convolution identity**:
  `fourier_bmoDiffuse_eq`: `𝓕 (fun x ↦ (bmoDiffuse d K δt P x : ℂ)) ξ =
  fourierKernel (kernelRescale d K δt) ξ * 𝓕 (fun x ↦ (P.indicator 1 x : ℂ)) ξ`.

## Main declarations

- `Papers.«arxiv-2105.13171».IsEJZCutoff`, `ejzSmoothCutoff`,
  `ejzFourierS0`, `ejzFourierS2`, `ejzFourierS0_pos`, `ejzFourierS2_pos`,
  `ejzFourierSymbol`, `ejzFourierAlphaPaper`, `ejzFourierBetaPaper`,
  `ejzFourierSymbol_pos`, `ejzFourierAlphaPaper_add_betaPaper`,
  `ejzFourierAlphaPaper_mul_betaPaper`, `ejzFourier_surfaceTension_slice_eq`,
  `ejzFourier_mobility_slice_eq`.
- `Papers.«arxiv-2105.13171».fourier_bmoDiffuse_eq`.

## Source correspondence

- Section 3.2 (EJZ Type II Fourier-domain kernel and FFT convolution formula) of `arXiv:2105.13171`.

## Formalization notes

- Factor-of-2 hyperplane mobility normalization convention in EJZ Type II (`\eqref{ab2}`)
  documented in `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology FourierTransform
open scoped Convolution Real InnerProductSpace ContDiff

namespace Papers.arxiv_2105_13171

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### 1. EJZ Type II Fourier-Domain Kernel -/

/-- Smooth radial cutoff predicate `IsEJZCutoff ζ` for the EJZ Type II Fourier-domain kernel:
`ζ : ℝ → ℝ` is `C^∞`, nonnegative, even, `ζ(x) = 0` for `|x| ≤ 1`, and `ζ(x) = x²` for
`|x| ≥ 2`. -/
structure IsEJZCutoff (ζ : ℝ → ℝ) : Prop where
  /-- Smoothness `ζ ∈ C^∞(ℝ)`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) ζ
  /-- Nonnegativity `ζ(x) ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ ζ x
  /-- Even symmetry `ζ(-x) = ζ(x)`. -/
  even : ∀ x, ζ (-x) = ζ x
  /-- Vanishing inside the unit interval: `|x| ≤ 1 → ζ(x) = 0`. -/
  zero_inner : ∀ x, |x| ≤ 1 → ζ x = 0
  /-- Quadratic growth outside `[-2, 2]`: `2 ≤ |x| → ζ(x) = x ^ 2`. -/
  sq_outer : ∀ x, 2 ≤ |x| → ζ x = x ^ 2

/-- Explicit `C^∞` cutoff function `ζ(x) = Real.smoothTransition (x² - 1) * x²` satisfying
`IsEJZCutoff`. -/
noncomputable def ejzSmoothCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (x ^ 2 - 1) * x ^ 2

/-- Proof that `ejzSmoothCutoff` satisfies `IsEJZCutoff`. -/
theorem isEJZCutoff_ejzSmoothCutoff : IsEJZCutoff ejzSmoothCutoff where
  smooth := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)
  nonneg x := mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg x)
  even x := by simp [ejzSmoothCutoff]
  zero_inner x hx := by
    have hle : x ^ 2 - 1 ≤ 0 := by nlinarith [sq_abs x, abs_nonneg x]
    simp [ejzSmoothCutoff, Real.smoothTransition.zero_of_nonpos hle]
  sq_outer x hx := by
    have hge : 1 ≤ x ^ 2 - 1 := by nlinarith [sq_abs x, abs_nonneg x]
    simp [ejzSmoothCutoff, Real.smoothTransition.one_of_one_le hge]

/-- Integrability of `exp (-ζ(x))` on `ℝ` for any `IsEJZCutoff ζ`. -/
theorem IsEJZCutoff.integrable_exp_neg {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ) :
    Integrable (fun x : ℝ ↦ Real.exp (-ζ x)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-ζ x)) :=
    hζ.smooth.continuous.neg.rexp
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (4 : ℝ) * Real.exp (-x ^ 2)) :=
    ((integrable_exp_neg_mul_sq (b := 1) (by norm_num)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hx : 2 ≤ |x|
  · rw [hζ.sq_outer x hx]
    have h1 : (1 : ℝ) ≤ Real.exp 4 := by
      rw [Real.one_le_exp_iff]; norm_num
    calc Real.exp (-x ^ 2) = 1 * Real.exp (-x ^ 2) := (one_mul _).symm
      _ ≤ Real.exp 4 * Real.exp (-x ^ 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · push Not at hx
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
    have hle : -ζ x ≤ 4 - x ^ 2 := by linarith [hζ.nonneg x]
    calc Real.exp (-ζ x) ≤ Real.exp (4 - x ^ 2) := Real.exp_le_exp.mpr hle
      _ = Real.exp 4 * Real.exp (-x ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]

/-- Integrability of `(1 - exp (-ζ(x))) / x²` on `ℝ` for any `IsEJZCutoff ζ`. -/
theorem IsEJZCutoff.integrable_one_sub_exp_div_sq {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ) :
    Integrable (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) :=
    ((continuous_const.sub hζ.smooth.continuous.neg.rexp).measurable.div
      ((continuous_pow 2).measurable)).aestronglyMeasurable
  have h1 : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) (Set.Icc (-1) 1) := by
    refine IntegrableOn.congr_fun integrableOn_zero (fun x hx ↦ ?_) measurableSet_Icc
    have habs : |x| ≤ 1 := abs_le.mpr hx
    simp [hζ.zero_inner x habs]
  have h2 : IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) (Set.Icc (-1) 1)ᶜ := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) (Set.Icc (-1 : ℝ) 1)ᶜ := by
      have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
      have hi2 : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) (Set.Ioi 1) := by
        refine hi1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
        have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        change x ^ (-2 : ℝ) = 1 / x ^ 2
        rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
      have hi_neg : IntegrableOn (fun x : ℝ ↦ (1 : ℝ) / x ^ 2) (Set.Iio (-1)) := by
        have hcomp := (Measure.measurePreserving_neg
          (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding |>.2 hi2
        rw [show Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) by ext x; simp] at hcomp
        refine hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
      have hc : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        constructor
        · intro h
          by_cases hx1 : x < -1
          · exact Or.inl hx1
          · push Not at hx1
            right
            by_contra hx2
            push Not at hx2
            exact h ⟨hx1, hx2⟩
        · rintro (hx1 | hx2) ⟨h1', h2'⟩
          · linarith
          · linarith
      rw [hc]
      exact hi_neg.union hi2
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x _
    have h0 : 0 ≤ 1 - Real.exp (-ζ x) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hζ.nonneg x))]
    have h1' : 1 - Real.exp (-ζ x) ≤ 1 := by linarith [Real.exp_pos (-ζ x)]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg x)]
    exact div_le_div_of_nonneg_right h1' (sq_nonneg x)
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact h1.union h2

/-- EJZ Type II constant `s₀ = (4 π)⁻¹ ∫_ℝ exp (-ζ(ξ)) dξ`. -/
noncomputable def ejzFourierS0 (ζ : ℝ → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ ξ : ℝ, Real.exp (-ζ ξ)

/-- EJZ Type II constant `s₂ = (4 π)⁻¹ ∫_ℝ (1 - exp (-ζ(ξ))) / ξ² dξ`. -/
noncomputable def ejzFourierS2 (ζ : ℝ → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ ξ : ℝ, (1 - Real.exp (-ζ ξ)) / ξ ^ 2

/-- Strict positivity `0 < s₀` for any `IsEJZCutoff ζ`. -/
theorem ejzFourierS0_pos {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ) : 0 < ejzFourierS0 ζ := by
  rw [ejzFourierS0]
  refine mul_pos (by positivity) ?_
  have h1 : ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-ζ x) = 2 := by
    have heq : Set.EqOn (fun x : ℝ ↦ Real.exp (-ζ x)) (fun _ ↦ (1 : ℝ)) (Set.Icc (-1) 1) := by
      intro x hx
      dsimp only
      rw [hζ.zero_inner x (abs_le.mpr hx), neg_zero, Real.exp_zero]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hint_eq : ∫ ξ : ℝ, Real.exp (-ζ ξ) = ∫ ξ in Set.univ, Real.exp (-ζ ξ) :=
    setIntegral_univ.symm
  have hge : 2 ≤ ∫ ξ : ℝ, Real.exp (-ζ ξ) := by
    rw [hint_eq]
    calc (2 : ℝ) = ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-ζ x) := h1.symm
      _ ≤ ∫ x in Set.univ, Real.exp (-ζ x) :=
        setIntegral_mono_set hζ.integrable_exp_neg.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
  linarith

/-- Strict positivity `0 < s₂` for any `IsEJZCutoff ζ`. -/
theorem ejzFourierS2_pos {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ) : 0 < ejzFourierS2 ζ := by
  rw [ejzFourierS2]
  refine mul_pos (by positivity) ?_
  have hnonneg : ∀ x : ℝ, 0 ≤ (1 - Real.exp (-ζ x)) / x ^ 2 := fun x ↦
    div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hζ.nonneg x))])
      (sq_nonneg x)
  have hsub : ∫ x in Set.Icc (2 : ℝ) 3, (1 - Real.exp (-ζ x)) / x ^ 2 ≤
      ∫ x : ℝ, (1 - Real.exp (-ζ x)) / x ^ 2 := by
    have hle := setIntegral_mono_set (s := Set.Icc (2 : ℝ) 3) (t := Set.univ)
      hζ.integrable_one_sub_exp_div_sq.integrableOn
      (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    rwa [setIntegral_univ] at hle
  have hpos_sub : 0 < ∫ x in Set.Icc (2 : ℝ) 3, (1 - Real.exp (-ζ x)) / x ^ 2 := by
    have hlow : ∀ x ∈ Set.Icc (2 : ℝ) 3,
        (1 - Real.exp (-4)) / 9 ≤ (1 - Real.exp (-ζ x)) / x ^ 2 := by
      intro x hx
      have hx2 : 2 ≤ |x| := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
      rw [hζ.sq_outer x hx2]
      have hxsq_ge : (4 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
      have hxsq_le : x ^ 2 ≤ 9 := by
        have h3 : x ≤ 3 := hx.2
        have h0 : 0 ≤ x := by linarith [hx.1]
        nlinarith
      have hexp : Real.exp (-x ^ 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have hnum : 1 - Real.exp (-4) ≤ 1 - Real.exp (-x ^ 2) := by linarith
      have hnum_pos : 0 ≤ 1 - Real.exp (-x ^ 2) := by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))]
      calc (1 - Real.exp (-4)) / 9 ≤ (1 - Real.exp (-x ^ 2)) / 9 :=
            div_le_div_of_nonneg_right hnum (by norm_num)
        _ ≤ (1 - Real.exp (-x ^ 2)) / x ^ 2 :=
            div_le_div_of_nonneg_left hnum_pos (by positivity) hxsq_le
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 - Real.exp (-4)) / 9) (Set.Icc 2 3) :=
      integrableOn_const (hs := by simp)
    have hle := setIntegral_mono_on hconst_int
      (hζ.integrable_one_sub_exp_div_sq.integrableOn) measurableSet_Icc hlow
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hle
    norm_num at hle
    have hstrict : 0 < (1 - Real.exp (-4)) / 9 := by
      have hexp : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    linarith
  linarith

/-- EJZ Type II Fourier symbol:
`K̂(ξ) = (1/2) exp (-ζ(α(ξ))) + (1/2) exp (-ζ(β(ξ)))`. -/
noncomputable def ejzFourierSymbol {d : ℕ} (ζ : ℝ → ℝ) (α β : Euc[d] → ℝ) (ξ : Euc[d]) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-ζ (α ξ)) + (1 / 2 : ℝ) * Real.exp (-ζ (β ξ))

/-- Definitional unfolding of `ejzFourierSymbol`. -/
theorem ejzFourierSymbol_def {d : ℕ} (ζ : ℝ → ℝ) (α β : Euc[d] → ℝ) (ξ : Euc[d]) :
    ejzFourierSymbol ζ α β ξ =
      (1 / 2 : ℝ) * Real.exp (-ζ (α ξ)) + (1 / 2 : ℝ) * Real.exp (-ζ (β ξ)) := rfl

/-- Strict positivity of `ejzFourierSymbol`. -/
theorem ejzFourierSymbol_pos {d : ℕ} (ζ : ℝ → ℝ) (α β : Euc[d] → ℝ) (ξ : Euc[d]) :
    0 < ejzFourierSymbol ζ α β ξ := by
  rw [ejzFourierSymbol_def]
  positivity

/-- Upper bound `ejzFourierSymbol ζ α β ξ ≤ 1` when `ζ ≥ 0`. -/
theorem ejzFourierSymbol_le_one {d : ℕ} {ζ : ℝ → ℝ} (hζ : ∀ x, 0 ≤ ζ x)
    (α β : Euc[d] → ℝ) (ξ : Euc[d]) :
    ejzFourierSymbol ζ α β ξ ≤ 1 := by
  rw [ejzFourierSymbol_def]
  have h1 : Real.exp (-ζ (α ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hζ _))
  have h2 : Real.exp (-ζ (β ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hζ _))
  linarith

/-- Normalization at `0`: if `α 0 = 0`, `β 0 = 0`, and `ζ 0 = 0`, then `K̂(0) = 1`. -/
theorem ejzFourierSymbol_zero {d : ℕ} {ζ : ℝ → ℝ} (hζ0 : ζ 0 = 0)
    {α β : Euc[d] → ℝ} (hα0 : α 0 = 0) (hβ0 : β 0 = 0) :
    ejzFourierSymbol ζ α β 0 = 1 := by
  simp [ejzFourierSymbol_def, hα0, hβ0, hζ0]
  norm_num

/-- Quadratic coefficient `q(n) = c γ(n)` for the EJZ Type II symbol. -/
noncomputable def ejzFourierQ {d : ℕ} (γ : Euc[d] → ℝ) (c : ℝ) (n : Euc[d]) : ℝ :=
  c * γ n

/-- Quadratic coefficient `r(n) = 8 s₀ s₂ μ(n) γ(n)` for the EJZ Type II symbol. -/
noncomputable def ejzFourierR {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (n : Euc[d]) : ℝ :=
  8 * ejzFourierS0 ζ * ejzFourierS2 ζ * μ n * γ n

/-- EJZ Type II coefficient `α(n) = (π / (s₂ c)) * (q(n) + √(q(n)² - r(n)))`. -/
noncomputable def ejzFourierAlphaPaper {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (c : ℝ)
    (n : Euc[d]) : ℝ :=
  (Real.pi / (ejzFourierS2 ζ * c)) *
    (ejzFourierQ γ c n + Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n))

/-- EJZ Type II coefficient `β(n) = (π / (s₂ c)) * (q(n) - √(q(n)² - r(n)))`. -/
noncomputable def ejzFourierBetaPaper {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (c : ℝ)
    (n : Euc[d]) : ℝ :=
  (Real.pi / (ejzFourierS2 ζ * c)) *
    (ejzFourierQ γ c n - Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n))

/-- Exact solvability equivalence for the EJZ Type II discriminant when `0 < γ(n)`:
`q(n)² - r(n) ≥ 0 ↔ 8 s₀ s₂ μ(n) ≤ c² γ(n)`. -/
theorem ejzFourier_discriminant_nonneg_iff {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (c : ℝ)
    {n : Euc[d]} (hγ : 0 < γ n) :
    0 ≤ ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n ↔
      8 * ejzFourierS0 ζ * ejzFourierS2 ζ * μ n ≤ c ^ 2 * γ n := by
  rw [ejzFourierQ, ejzFourierR]
  have hfac : (c * γ n) ^ 2 - 8 * ejzFourierS0 ζ * ejzFourierS2 ζ * μ n * γ n =
      γ n * (c ^ 2 * γ n - 8 * ejzFourierS0 ζ * ejzFourierS2 ζ * μ n) := by ring
  rw [hfac, mul_nonneg_iff_of_pos_left hγ]
  constructor <;> intro h <;> linarith

/-- Sum identity `α(n) + β(n) = 2 π γ(n) / s₂` when `c ≠ 0`. -/
theorem ejzFourierAlphaPaper_add_betaPaper {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (c : ℝ)
    (n : Euc[d]) (hc : c ≠ 0) :
    ejzFourierAlphaPaper ζ γ μ c n + ejzFourierBetaPaper ζ γ μ c n =
      2 * Real.pi * γ n / ejzFourierS2 ζ := by
  rw [ejzFourierAlphaPaper, ejzFourierBetaPaper, ejzFourierQ]
  field_simp [hc]
  ring

/-- Product identity `α(n) * β(n) = π² r(n) / (s₂ c)²` when `0 ≤ q(n)² - r(n)`. -/
theorem ejzFourierAlphaPaper_mul_betaPaper {d : ℕ} (ζ : ℝ → ℝ) (γ μ : Euc[d] → ℝ) (c : ℝ)
    {n : Euc[d]} (hdisc : 0 ≤ ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n) :
    ejzFourierAlphaPaper ζ γ μ c n * ejzFourierBetaPaper ζ γ μ c n =
      Real.pi ^ 2 * ejzFourierR ζ γ μ n / (ejzFourierS2 ζ * c) ^ 2 := by
  rw [ejzFourierAlphaPaper, ejzFourierBetaPaper]
  have hdiff : (ejzFourierQ γ c n + Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n)) *
      (ejzFourierQ γ c n - Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n)) =
      ejzFourierR ζ γ μ n := by
    have hsq := Real.sq_sqrt hdisc
    nlinarith
  calc (Real.pi / (ejzFourierS2 ζ * c)) *
        (ejzFourierQ γ c n + Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n)) *
      ((Real.pi / (ejzFourierS2 ζ * c)) *
        (ejzFourierQ γ c n - Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n)))
      = (Real.pi / (ejzFourierS2 ζ * c)) ^ 2 *
          ((ejzFourierQ γ c n + Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n)) *
           (ejzFourierQ γ c n - Real.sqrt (ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n))) := by
        ring
    _ = (Real.pi / (ejzFourierS2 ζ * c)) ^ 2 * ejzFourierR ζ γ μ n := by rw [hdiff]
    _ = _ := by ring

/-- Exact 1D Fourier-slice surface tension formula for the EJZ Type II symbol:
`(4 π²)⁻¹ ∫_ℝ (1 - K̂(t n)) / t² dt = (s₂ / (2 π)) * (α(n) + β(n)) = γ(n)`. -/
theorem ejzFourier_surfaceTension_slice_eq {d : ℕ} {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ)
    (γ μ : Euc[d] → ℝ) {c : ℝ} (hc : c ≠ 0) {n : Euc[d]}
    (hα_pos : 0 ≤ ejzFourierAlphaPaper ζ γ μ c n)
    (hβ_pos : 0 ≤ ejzFourierBetaPaper ζ γ μ c n) :
    (4 * Real.pi ^ 2)⁻¹ * ∫ t : ℝ,
        (1 - ((1 / 2 : ℝ) * Real.exp (-ζ (t * ejzFourierAlphaPaper ζ γ μ c n)) +
          (1 / 2 : ℝ) * Real.exp (-ζ (t * ejzFourierBetaPaper ζ γ μ c n)))) / t ^ 2 =
      γ n := by
  let a := ejzFourierAlphaPaper ζ γ μ c n
  let b := ejzFourierBetaPaper ζ γ μ c n
  have hint_scale : ∀ r : ℝ, 0 ≤ r →
      ∫ t : ℝ, (1 - Real.exp (-ζ (t * r))) / t ^ 2 =
        r * ∫ x : ℝ, (1 - Real.exp (-ζ x)) / x ^ 2 := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [hζ.zero_inner 0 (by simp)]
    · have hsc := Measure.integral_comp_mul_right (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) r
      rw [abs_inv, abs_of_pos hr_pos, smul_eq_mul] at hsc
      have heq : (fun t : ℝ ↦ (1 - Real.exp (-ζ (t * r))) / t ^ 2) =
          fun t : ℝ ↦ r ^ 2 * ((1 - Real.exp (-ζ (t * r))) / (t * r) ^ 2) := by
        ext t
        by_cases ht : t = 0
        · simp [ht]
        · field_simp [ht, hr_pos.ne']
      rw [heq, integral_const_mul, hsc, ← mul_assoc, sq, mul_assoc r r r⁻¹,
        mul_inv_cancel₀ hr_pos.ne', mul_one]
  have hsplit : (fun t : ℝ ↦ (1 - ((1 / 2 : ℝ) * Real.exp (-ζ (t * a)) +
        (1 / 2 : ℝ) * Real.exp (-ζ (t * b)))) / t ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 - Real.exp (-ζ (t * a))) / t ^ 2) +
        (1 / 2 : ℝ) * ((1 - Real.exp (-ζ (t * b))) / t ^ 2) := by
    ext t; ring
  have hint_part : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun t : ℝ ↦ (1 - Real.exp (-ζ (t * r))) / t ^ 2) := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [hζ.zero_inner 0 (by simp)]
    · have hsc_int : Integrable (fun t : ℝ ↦ (1 - Real.exp (-ζ (t * r))) / (t * r) ^ 2) := by
        have h := (MeasureTheory.integrable_comp_smul_iff (volume : Measure ℝ)
          (fun x : ℝ ↦ (1 - Real.exp (-ζ x)) / x ^ 2) hr_pos.ne').mpr
          hζ.integrable_one_sub_exp_div_sq
        simpa [smul_eq_mul, mul_comm] using h
      refine (hsc_int.const_mul (r ^ 2)).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht, hr_pos.ne']
  rw [hsplit, integral_add ((hint_part a hα_pos).const_mul _) ((hint_part b hβ_pos).const_mul _),
    integral_const_mul, integral_const_mul, hint_scale a hα_pos, hint_scale b hβ_pos]
  have hs2 : ∫ x : ℝ, (1 - Real.exp (-ζ x)) / x ^ 2 = 4 * Real.pi * ejzFourierS2 ζ := by
    rw [ejzFourierS2]
    field_simp [Real.pi_ne_zero]
  rw [← mul_add, ← add_mul, hs2]
  have hsum : a + b = 2 * Real.pi * γ n / ejzFourierS2 ζ :=
    ejzFourierAlphaPaper_add_betaPaper ζ γ μ c n hc
  have hs2_pos : ejzFourierS2 ζ ≠ 0 := (ejzFourierS2_pos hζ).ne'
  rw [hsum]
  field_simp [Real.pi_ne_zero, hs2_pos]

/-- Exact 1D Fourier-slice hyperplane integral and scaled mobility for the EJZ Type II symbol:
`(∫_ℝ K̂(t n) dt)⁻¹ = 2 μ(n) / c²` whenever `0 < γ(n)`, `0 < μ(n)`, and `0 ≤ q(n)² - r(n)`. -/
theorem ejzFourier_mobility_slice_eq {d : ℕ} {ζ : ℝ → ℝ} (hζ : IsEJZCutoff ζ)
    (γ μ : Euc[d] → ℝ) {c : ℝ} (hc : c ≠ 0) {n : Euc[d]}
    (hγ : 0 < γ n) (hμ : 0 < μ n)
    (hdisc : 0 ≤ ejzFourierQ γ c n ^ 2 - ejzFourierR ζ γ μ n) :
    (∫ t : ℝ, (1 / 2 : ℝ) * Real.exp (-ζ (t * ejzFourierAlphaPaper ζ γ μ c n)) +
        (1 / 2 : ℝ) * Real.exp (-ζ (t * ejzFourierBetaPaper ζ γ μ c n)))⁻¹ =
      2 * μ n / c ^ 2 := by
  let a := ejzFourierAlphaPaper ζ γ μ c n
  let b := ejzFourierBetaPaper ζ γ μ c n
  have hs0_pos : 0 < ejzFourierS0 ζ := ejzFourierS0_pos hζ
  have hs2_pos : 0 < ejzFourierS2 ζ := ejzFourierS2_pos hζ
  have hr_pos : 0 < ejzFourierR ζ γ μ n := by
    rw [ejzFourierR]; positivity
  have hprod : a * b = Real.pi ^ 2 * ejzFourierR ζ γ μ n / (ejzFourierS2 ζ * c) ^ 2 :=
    ejzFourierAlphaPaper_mul_betaPaper ζ γ μ c hdisc
  have hsum : a + b = 2 * Real.pi * γ n / ejzFourierS2 ζ :=
    ejzFourierAlphaPaper_add_betaPaper ζ γ μ c n hc
  have hab_pos : 0 < a * b := by rw [hprod]; positivity
  have hab_sum_pos : 0 < a + b := by rw [hsum]; positivity
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    have hb_nonpos : b ≤ 0 := by
      have : a + b > 0 := hab_sum_pos
      nlinarith
    have hab_le : a * b ≤ 0 := by nlinarith
    linarith
  have hb_pos : 0 < b := by
    by_contra hle
    push Not at hle
    have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha_pos.le hle
    linarith
  have hint_scale : ∀ r : ℝ, 0 < r →
      ∫ t : ℝ, Real.exp (-ζ (t * r)) = r⁻¹ * ∫ x : ℝ, Real.exp (-ζ x) := fun r hr ↦ by
    have hsc := Measure.integral_comp_mul_right (fun x : ℝ ↦ Real.exp (-ζ x)) r
    rwa [abs_inv, abs_of_pos hr, smul_eq_mul] at hsc
  have hint_a : Integrable (fun t : ℝ ↦ Real.exp (-ζ (t * a))) := by
    have h := (MeasureTheory.integrable_comp_smul_iff (volume : Measure ℝ)
      (fun x : ℝ ↦ Real.exp (-ζ x)) ha_pos.ne').mpr hζ.integrable_exp_neg
    simpa [smul_eq_mul, mul_comm a] using h
  have hint_b : Integrable (fun t : ℝ ↦ Real.exp (-ζ (t * b))) := by
    have h := (MeasureTheory.integrable_comp_smul_iff (volume : Measure ℝ)
      (fun x : ℝ ↦ Real.exp (-ζ x)) hb_pos.ne').mpr hζ.integrable_exp_neg
    simpa [smul_eq_mul, mul_comm b] using h
  rw [integral_add (hint_a.const_mul _) (hint_b.const_mul _), integral_const_mul,
    integral_const_mul, hint_scale a ha_pos, hint_scale b hb_pos]
  have hs0_eq : ∫ x : ℝ, Real.exp (-ζ x) = 4 * Real.pi * ejzFourierS0 ζ := by
    rw [ejzFourierS0]
    field_simp [Real.pi_ne_zero]
  rw [hs0_eq]
  have hval : (1 / 2 : ℝ) * (a⁻¹ * (4 * Real.pi * ejzFourierS0 ζ)) +
      (1 / 2 : ℝ) * (b⁻¹ * (4 * Real.pi * ejzFourierS0 ζ)) = c ^ 2 / (2 * μ n) := by
    have hinv_sum : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    calc (1 / 2 : ℝ) * (a⁻¹ * (4 * Real.pi * ejzFourierS0 ζ)) +
          (1 / 2 : ℝ) * (b⁻¹ * (4 * Real.pi * ejzFourierS0 ζ))
        = (a⁻¹ + b⁻¹) * (2 * Real.pi * ejzFourierS0 ζ) := by ring
      _ = ((a + b) / (a * b)) * (2 * Real.pi * ejzFourierS0 ζ) := by rw [hinv_sum]
      _ = ((2 * Real.pi * γ n / ejzFourierS2 ζ) /
            (Real.pi ^ 2 * ejzFourierR ζ γ μ n / (ejzFourierS2 ζ * c) ^ 2)) *
            (2 * Real.pi * ejzFourierS0 ζ) := by rw [hsum, hprod]
      _ = c ^ 2 / (2 * μ n) := by
            rw [ejzFourierR]
            field_simp [Real.pi_ne_zero, hs0_pos.ne', hs2_pos.ne', hγ.ne', hμ.ne', hc]
            ring
  rw [hval, inv_div]

/-! ### 2. FFT Convolution Identity -/

/-- **FFT Convolution Identity**:
For any integrable kernel `K : ℝ^d → ℝ`, positive time step `δt > 0`, and measurable set `P ⊆ ℝ^d`
with finite Lebesgue measure, the Fourier transform of the diffused function
`U^k = K_{δt} ⋆ 1_P` equals the pointwise product of the Fourier transforms:
`𝓕 (fun x ↦ (bmoDiffuse d K δt P x : ℂ)) ξ =
  fourierKernel (kernelRescale d K δt) ξ * 𝓕 (fun x ↦ (P.indicator (1 : Euc[d] → ℝ) x : ℂ)) ξ`. -/
theorem fourier_bmoDiffuse_eq {d : ℕ} {K : Euc[d] → ℝ} (hK : Integrable K)
    {δt : ℝ} (hδt : 0 < δt) {P : Set (Euc[d])} (hPm : MeasurableSet P)
    (hPfin : volume P < ⊤) (ξ : Euc[d]) :
    𝓕 (fun x : Euc[d] ↦ (bmoDiffuse d K δt P x : ℂ)) ξ =
      fourierKernel (kernelRescale d K δt) ξ *
        𝓕 (fun x : Euc[d] ↦ ((P.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) ξ := by
  have hKδt : Integrable (kernelRescale d K δt) := integrable_kernelRescale hK hδt
  have hP_int : Integrable (P.indicator (fun _ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff hPm]
    exact integrableOn_const (hs := hPfin.ne)
  have hKδt_c : Integrable (fun x : Euc[d] ↦ (kernelRescale d K δt x : ℂ)) := hKδt.ofReal
  have hP_c : Integrable (fun x : Euc[d] ↦ ((P.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) :=
    hP_int.ofReal
  have hconv : (fun x : Euc[d] ↦ (bmoDiffuse d K δt P x : ℂ)) =
      (fun x : Euc[d] ↦ (kernelRescale d K δt x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : Euc[d] ↦ ((P.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ)) := by
    ext x
    rw [bmoDiffuse_def, convolution_def]
    have hmul : (fun t ↦ (kernelRescale d K δt t : ℂ) *
        ((P.indicator (fun _ ↦ (1 : ℝ)) (x - t) : ℝ) : ℂ)) =
        fun t ↦ ((kernelRescale d K δt t * P.indicator (fun _ ↦ (1 : ℝ)) (x - t) : ℝ) : ℂ) := by
      ext t; rw [Complex.ofReal_mul]
    simp only [ContinuousLinearMap.mul_apply']
    rw [hmul]
    exact (integral_ofReal (f := fun t ↦ kernelRescale d K δt t *
      P.indicator (fun _ ↦ (1 : ℝ)) (x - t))).symm
  rw [hconv, Real.fourier_mul_convolution_eq hKδt_c hP_c ξ]
  rfl

end Papers.arxiv_2105_13171
