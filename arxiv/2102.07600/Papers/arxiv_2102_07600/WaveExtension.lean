module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.HalfLineExtension
public import Papers.arxiv_2102_07600.ShockData
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global d'Alembert Wave Extension `barChi`

The global d'Alembert extension `barChi` on `ℝ × ℝ` constructed from half-line initial data
`(χ₀, χ₁)` on `[σ₀, ∞)` using `TauCeti.PDE.dAlembert`, together with first and second partial
derivatives, wave equation identity, asymptotic tension limit, and uniform local tension bounds
in `(η, N₁)`.

## Main declarations

- `Papers.«arxiv-2102.07600».barChi`: global d'Alembert wave extension on `ℝ × ℝ`.
- `Papers.«arxiv-2102.07600».contDiff_barChi`,
  `Papers.«arxiv-2102.07600».barChi_at_zero`,
  `Papers.«arxiv-2102.07600».barChi_eq_on_charDomain`: `C^2` regularity and explicit integral
  representation on the characteristic domain `charDomain σ₀ (Ici 0)`.
- `Papers.«arxiv-2102.07600».fderiv_barChi_one_zero`,
  `Papers.«arxiv-2102.07600».fderiv_barChi_zero_one`,
  `Papers.«arxiv-2102.07600».fderiv_fderiv_barChi_one_zero_one_zero`,
  `Papers.«arxiv-2102.07600».fderiv_fderiv_barChi_one_zero_zero_one`,
  `Papers.«arxiv-2102.07600».barChi_wave_fderiv`: first and second partial derivatives and wave
  equation for `barChi`.
- `Papers.«arxiv-2102.07600».barChi_partialS_tendsto`,
  `Papers.«arxiv-2102.07600».barChi_partialS_bounds_near_zero`,
  `Papers.«arxiv-2102.07600».barChi_partialS_bounds_near_time`: asymptotic tension limit and
  uniform strict `(η, N₁)` bounds near `t = 0` and around `T < p.finalTime`.

## Source correspondence

- Global d'Alembert extension and derivative formulas:
  `LongMotionSLStrings2.tex`, Section 3.2 (proof of Theorem
  `\label{p:wellposedness}` and Proposition `\label{p:cont_criterion}`) and Section 4.2
  (`\label{eq:dalembertbar}`).

## Formalization Notes

None.
-/

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2102_07600

public section

/-- Global `d'Alembert` wave extension `barChi(s, t)` on `ℝ × ℝ` constructed from half-line
initial data `(χ₀, χ₁)` on `[σ₀, ∞)`. -/
noncomputable def barChi (χ₀ χ₁ : ℝ → ℝ) (σ₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  TauCeti.PDE.dAlembert (extendHalfLineC2 χ₀ σ₀) (extendHalfLineC1 χ₁ σ₀) q.2 q.1

/-- Unfolding lemma for `barChi`. -/
theorem barChi_def (χ₀ χ₁ : ℝ → ℝ) (σ₀ : ℝ) (q : ℝ × ℝ) :
    barChi χ₀ χ₁ σ₀ q =
      TauCeti.PDE.dAlembert (extendHalfLineC2 χ₀ σ₀) (extendHalfLineC1 χ₁ σ₀) q.2 q.1 := (rfl)

/-- If `χ₀` is `C^2` on `[σ₀, ∞)` and `χ₁` is `C^1` on `[σ₀, ∞)`, then `barChi χ₀ χ₁ σ₀` is
`C^2` on all of `ℝ × ℝ`. -/
theorem contDiff_barChi {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) :
    ContDiff ℝ 2 (barChi χ₀ χ₁ σ₀) := by
  have hd : ContDiff ℝ 2
      (Function.uncurry
        (TauCeti.PDE.dAlembert (extendHalfLineC2 χ₀ σ₀) (extendHalfLineC1 χ₁ σ₀))) :=
    TauCeti.PDE.contDiff_dAlembert (contDiff_extendHalfLineC2 hχ₀) (contDiff_extendHalfLineC1 hχ₁)
  have hswap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.2, q.1)) := contDiff_snd.prodMk contDiff_fst
  have heq : barChi χ₀ χ₁ σ₀ =
      (Function.uncurry
        (TauCeti.PDE.dAlembert (extendHalfLineC2 χ₀ σ₀) (extendHalfLineC1 χ₁ σ₀))) ∘
      (fun q : ℝ × ℝ ↦ (q.2, q.1)) := by
    ext q
    exact barChi_def χ₀ χ₁ σ₀ q
  rw [heq]
  exact hd.comp hswap

@[simp]
theorem barChi_at_zero (χ₀ χ₁ : ℝ → ℝ) {σ₀ s : ℝ} (hs : σ₀ ≤ s) :
    barChi χ₀ χ₁ σ₀ (s, 0) = χ₀ s := by
  rw [barChi_def, TauCeti.PDE.dAlembert_time_zero, extendHalfLineC2_of_ge χ₀ hs]

/-- Explicit `d'Alembert` integral formula for `barChi` on `charDomain σ₀ (Set.Ici 0)` (in fact,
whenever `σ₀ ≤ s - t` and `0 ≤ t`). -/
theorem barChi_eq_on_charDomain (χ₀ χ₁ : ℝ → ℝ) {σ₀ s t : ℝ} (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    barChi χ₀ χ₁ σ₀ (s, t) =
      (1 / 2 : ℝ) * (χ₀ (s + t) + χ₀ (s - t)) +
        (1 / 2 : ℝ) * ∫ y in (s - t)..(s + t), χ₁ y := by
  rw [barChi_def, TauCeti.PDE.dAlembert_def]
  have hst_plus : σ₀ ≤ s + t := by linarith
  rw [extendHalfLineC2_of_ge χ₀ hst_plus, extendHalfLineC2_of_ge χ₀ hst]
  have hcongr : Set.EqOn (extendHalfLineC1 χ₁ σ₀) χ₁ (Set.uIcc (s - t) (s + t)) := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact extendHalfLineC1_of_ge χ₁ (le_trans hst hy.1)
  rw [intervalIntegral.integral_congr hcongr]
  simp only [smul_eq_mul]
  norm_num

/-- Global `HasFDerivAt` spatial and temporal partial derivative values of `barChi`. -/
private theorem barChi_slice_derivs {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) (s t : ℝ) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) + extendHalfLineC1 χ₁ σ₀ (s + t)) +
        (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s - t) -
          extendHalfLineC1 χ₁ σ₀ (s - t)) ∧
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) + extendHalfLineC1 χ₁ σ₀ (s + t)) -
        (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s - t) -
          extendHalfLineC1 χ₁ σ₀ (s - t)) := by
  set f := extendHalfLineC2 χ₀ σ₀
  set g := extendHalfLineC1 χ₁ σ₀
  have hf_diff : Differentiable ℝ f := (contDiff_extendHalfLineC2 hχ₀).differentiable two_ne_zero
  have hg_cont : Continuous g := (contDiff_extendHalfLineC1 hχ₁).continuous
  have hbar_diff : Differentiable ℝ (barChi χ₀ χ₁ σ₀) :=
    (contDiff_barChi hχ₀ hχ₁).differentiable two_ne_zero
  have hline_s : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hline_t : HasDerivAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hs_fd : HasDerivAt (fun x ↦ barChi χ₀ χ₁ σ₀ (x, t))
      (fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)) s := by
    simpa [Function.comp_def] using (hbar_diff (s, t)).hasFDerivAt.comp_hasDerivAt s hline_s
  have ht_fd : HasDerivAt (fun τ ↦ barChi χ₀ χ₁ σ₀ (s, τ))
      (fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)) t := by
    simpa [Function.comp_def] using (hbar_diff (s, t)).hasFDerivAt.comp_hasDerivAt t hline_t
  have hslice_s : (fun x ↦ barChi χ₀ χ₁ σ₀ (x, t)) = TauCeti.PDE.dAlembert f g t := by
    ext x
    exact barChi_def χ₀ χ₁ σ₀ (x, t)
  have hslice_t : (fun τ ↦ barChi χ₀ χ₁ σ₀ (s, τ)) = fun τ ↦ TauCeti.PDE.dAlembert f g τ s := by
    ext τ
    exact barChi_def χ₀ χ₁ σ₀ (s, τ)
  rw [hslice_s] at hs_fd
  rw [hslice_t] at ht_fd
  have hs_da := TauCeti.PDE.hasDerivAt_dAlembert_space hf_diff hg_cont t s
  have ht_da := TauCeti.PDE.hasDerivAt_dAlembert_time hf_diff hg_cont t s
  have h1 := hs_fd.unique hs_da
  have h2 := ht_fd.unique ht_da
  simp only [smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Explicit spatial derivative of `barChi` on `ℝ × ℝ` in terms of the half-line extensions. -/
theorem fderiv_barChi_one_zero_global {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) (s t : ℝ) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) + extendHalfLineC1 χ₁ σ₀ (s + t)) +
        (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s - t) -
          extendHalfLineC1 χ₁ σ₀ (s - t)) :=
  (barChi_slice_derivs hχ₀ hχ₁ s t).1

/-- Explicit temporal derivative of `barChi` on `ℝ × ℝ` in terms of the half-line extensions. -/
theorem fderiv_barChi_zero_one_global {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) (s t : ℝ) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) + extendHalfLineC1 χ₁ σ₀ (s + t)) -
        (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s - t) -
          extendHalfLineC1 χ₁ σ₀ (s - t)) :=
  (barChi_slice_derivs hχ₀ hχ₁ s t).2

/-- Explicit spatial partial derivative `∂_s barChi(s, t)` on `charDomain σ₀ (Ici 0)`. -/
theorem fderiv_barChi_one_zero {χ₀ χ₁ : ℝ → ℝ} {σ₀ s t : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (s + t) + χ₁ (s + t)) +
        (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (s - t) - χ₁ (s - t)) := by
  have hplus : σ₀ ≤ s + t := by linarith only [ht, hst]
  rw [fderiv_barChi_one_zero_global hχ₀ hχ₁ s t,
    deriv_extendHalfLineC2_of_ge hχ₀ hplus, deriv_extendHalfLineC2_of_ge hχ₀ hst,
    extendHalfLineC1_of_ge χ₁ hplus, extendHalfLineC1_of_ge χ₁ hst]

/-- Explicit temporal partial derivative `∂_t barChi(s, t)` on `charDomain σ₀ (Ici 0)`. -/
theorem fderiv_barChi_zero_one {χ₀ χ₁ : ℝ → ℝ} {σ₀ s t : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (s + t) + χ₁ (s + t)) -
        (1 / 2 : ℝ) * (derivWithin χ₀ (Set.Ici σ₀) (s - t) - χ₁ (s - t)) := by
  have hplus : σ₀ ≤ s + t := by linarith only [ht, hst]
  rw [fderiv_barChi_zero_one_global hχ₀ hχ₁ s t,
    deriv_extendHalfLineC2_of_ge hχ₀ hplus, deriv_extendHalfLineC2_of_ge hχ₀ hst,
    extendHalfLineC1_of_ge χ₁ hplus, extendHalfLineC1_of_ge χ₁ hst]

@[simp]
theorem fderiv_barChi_zero_one_at_zero {χ₀ χ₁ : ℝ → ℝ} {σ₀ s : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hs : σ₀ ≤ s) :
    fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, 0) (0, 1) = χ₁ s := by
  rw [fderiv_barChi_zero_one hχ₀ hχ₁ le_rfl (by simpa using hs)]
  simp only [add_zero, sub_zero]
  ring

private theorem barChi_second_partials_global {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) (s t : ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s + t) +
        deriv (extendHalfLineC1 χ₁ σ₀) (s + t)) +
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s - t) -
        deriv (extendHalfLineC1 χ₁ σ₀) (s - t)) ∧
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s + t) +
        deriv (extendHalfLineC1 χ₁ σ₀) (s + t)) -
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s - t) -
        deriv (extendHalfLineC1 χ₁ σ₀) (s - t)) ∧
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s + t) +
        deriv (extendHalfLineC1 χ₁ σ₀) (s + t)) +
      (1 / 2 : ℝ) * (deriv (deriv (extendHalfLineC2 χ₀ σ₀)) (s - t) -
        deriv (extendHalfLineC1 χ₁ σ₀) (s - t)) := by
  set f' := deriv (extendHalfLineC2 χ₀ σ₀)
  set g := extendHalfLineC1 χ₁ σ₀
  have hf'_c1 : ContDiff ℝ 1 f' := by
    have heq : f' = extendHalfLineC1 (derivWithin χ₀ (Set.Ici σ₀)) σ₀ :=
      funext (deriv_extendHalfLineC2 hχ₀)
    rw [heq]
    exact contDiff_extendHalfLineC1 (contDiffOn_derivWithin_Ici_of_two hχ₀)
  have hf'_diff : Differentiable ℝ f' := hf'_c1.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := (contDiff_extendHalfLineC1 hχ₁).differentiable one_ne_zero
  have hbar2 : ContDiff ℝ 2 (barChi χ₀ χ₁ σ₀) := contDiff_barChi hχ₀ hχ₁
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  have h10_diff : Differentiable ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  have h01_diff : Differentiable ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  have hplus_s : HasDerivAt (fun x ↦ f' (x + t) + g (x + t))
      (deriv f' (s + t) + deriv g (s + t)) s :=
    ((hf'_diff (s + t)).hasDerivAt.comp_add_const s t).fun_add
      ((hg_diff (s + t)).hasDerivAt.comp_add_const s t)
  have hminus_s : HasDerivAt (fun x ↦ f' (x - t) - g (x - t))
      (deriv f' (s - t) - deriv g (s - t)) s :=
    ((hf'_diff (s - t)).hasDerivAt.comp_sub_const s t).fun_sub
      ((hg_diff (s - t)).hasDerivAt.comp_sub_const s t)
  have hplus_t : HasDerivAt (fun τ ↦ f' (s + τ) + g (s + τ))
      (deriv f' (s + t) + deriv g (s + t)) t :=
    ((hf'_diff (s + t)).hasDerivAt.comp_const_add s t).fun_add
      ((hg_diff (s + t)).hasDerivAt.comp_const_add s t)
  have hminus_t : HasDerivAt (fun τ ↦ f' (s - τ) - g (s - τ))
      (-(deriv f' (s - t) - deriv g (s - t))) t := by
    have h := ((hf'_diff (s - t)).hasDerivAt.comp_const_sub s t).fun_sub
      ((hg_diff (s - t)).hasDerivAt.comp_const_sub s t)
    convert h using 1
    ring
  have hline_s : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hline_t : HasDerivAt (fun τ : ℝ ↦ (s, τ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hs_10 : HasDerivAt (fun x ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (x, t) (1, 0))
      (fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0)) s := by
    simpa [Function.comp_def] using (h10_diff (s, t)).hasFDerivAt.comp_hasDerivAt s hline_s
  have ht_10 : HasDerivAt (fun τ ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, τ) (1, 0))
      (fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1)) t := by
    simpa [Function.comp_def] using (h10_diff (s, t)).hasFDerivAt.comp_hasDerivAt t hline_t
  have ht_01 : HasDerivAt (fun τ ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, τ) (0, 1))
      (fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) (s, t) (0, 1)) t := by
    simpa [Function.comp_def] using (h01_diff (s, t)).hasFDerivAt.comp_hasDerivAt t hline_t
  have hss : HasDerivAt (fun x ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (x, t) (1, 0))
      ((1 / 2 : ℝ) * (deriv f' (s + t) + deriv g (s + t)) +
        (1 / 2 : ℝ) * (deriv f' (s - t) - deriv g (s - t))) s := by
    refine ((hplus_s.const_mul (1 / 2 : ℝ)).fun_add
      (hminus_s.const_mul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ fderiv_barChi_one_zero_global hχ₀ hχ₁ x t)
  have hst : HasDerivAt (fun τ ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, τ) (1, 0))
      ((1 / 2 : ℝ) * (deriv f' (s + t) + deriv g (s + t)) -
        (1 / 2 : ℝ) * (deriv f' (s - t) - deriv g (s - t))) t := by
    have hlin := (hplus_t.const_mul (1 / 2 : ℝ)).fun_add (hminus_t.const_mul (1 / 2 : ℝ))
    refine (hlin.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ fderiv_barChi_one_zero_global hχ₀ hχ₁ s τ)
  have htt : HasDerivAt (fun τ ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, τ) (0, 1))
      ((1 / 2 : ℝ) * (deriv f' (s + t) + deriv g (s + t)) +
        (1 / 2 : ℝ) * (deriv f' (s - t) - deriv g (s - t))) t := by
    have hlin := (hplus_t.const_mul (1 / 2 : ℝ)).fun_sub (hminus_t.const_mul (1 / 2 : ℝ))
    refine (hlin.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ fderiv_barChi_zero_one_global hχ₀ hχ₁ s τ)
  exact ⟨hs_10.unique hss, ht_10.unique hst, ht_01.unique htt⟩

/-- Global wave equation `∂_{tt} barChi = ∂_{ss} barChi` on `ℝ × ℝ`. -/
theorem barChi_wave_fderiv {χ₀ χ₁ : ℝ → ℝ} {σ₀ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) (s t : ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) (s, t) (0, 1) =
      fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) := by
  have h := barChi_second_partials_global hχ₀ hχ₁ s t
  rw [h.2.2, h.1]

/-- Second spatial derivative `∂_{ss} barChi(s, t)` on `charDomain σ₀ (Ici 0)`. -/
theorem fderiv_fderiv_barChi_one_zero_one_zero {χ₀ χ₁ : ℝ → ℝ} {σ₀ s t : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s + t) +
        derivWithin χ₁ (Set.Ici σ₀) (s + t)) +
      (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s - t) -
        derivWithin χ₁ (Set.Ici σ₀) (s - t)) := by
  have hplus : σ₀ ≤ s + t := by linarith only [ht, hst]
  rw [(barChi_second_partials_global hχ₀ hχ₁ s t).1,
    deriv_deriv_extendHalfLineC2_of_ge hχ₀ hplus, deriv_deriv_extendHalfLineC2_of_ge hχ₀ hst,
    deriv_extendHalfLineC1_of_ge hχ₁ hplus, deriv_extendHalfLineC1_of_ge hχ₁ hst]

/-- Mixed partial derivative `∂_t ∂_s barChi(s, t)` on `charDomain σ₀ (Ici 0)`. -/
theorem fderiv_fderiv_barChi_one_zero_zero_one {χ₀ χ₁ : ℝ → ℝ} {σ₀ s t : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (ht : 0 ≤ t) (hst : σ₀ ≤ s - t) :
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) =
      (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s + t) +
        derivWithin χ₁ (Set.Ici σ₀) (s + t)) -
      (1 / 2 : ℝ) * (derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) (s - t) -
        derivWithin χ₁ (Set.Ici σ₀) (s - t)) := by
  have hplus : σ₀ ≤ s + t := by linarith only [ht, hst]
  rw [(barChi_second_partials_global hχ₀ hχ₁ s t).2.1,
    deriv_deriv_extendHalfLineC2_of_ge hχ₀ hplus, deriv_deriv_extendHalfLineC2_of_ge hχ₀ hst,
    deriv_extendHalfLineC1_of_ge hχ₁ hplus, deriv_extendHalfLineC1_of_ge hχ₁ hst]

/-- Mixed partial derivative `∂_s ∂_t barChi(s, t)` equals `∂_t ∂_s barChi(s, t)` everywhere. -/
theorem fderiv_fderiv_barChi_zero_one_one_zero {χ₀ χ₁ : ℝ → ℝ} {σ₀ s t : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀)) :
    fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) (s, t) (1, 0) =
      fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) := by
  have hbar2 : ContDiff ℝ 2 (barChi χ₀ χ₁ σ₀) := contDiff_barChi hχ₀ hχ₁
  have hsymm : IsSymmSndFDerivAt ℝ (barChi χ₀ χ₁ σ₀) (s, t) :=
    hbar2.contDiffAt.isSymmSndFDerivAt (by simp)
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ (barChi χ₀ χ₁ σ₀)) (s, t) :=
    hfd_c1.differentiable one_ne_zero (s, t)
  have h01 : fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1)) (s, t) (1, 0) =
      fderiv ℝ (fderiv ℝ (barChi χ₀ χ₁ σ₀)) (s, t) (1, 0) (0, 1) := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (s, t)
      hfd_at.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) hc.fderiv
  have h10 : fderiv ℝ (fun q ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0)) (s, t) (0, 1) =
      fderiv ℝ (fderiv ℝ (barChi χ₀ χ₁ σ₀)) (s, t) (0, 1) (1, 0) := by
    have hc := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (s, t)
      hfd_at.hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) hc.fderiv
  rw [h01, h10, hsymm.eq (1, 0) (0, 1)]

/-- Asymptotic tension condition `lim_{s → ∞} ∂_s barChi(s, t) = ζ t + τ` for every `t : ℝ`. -/
theorem barChi_partialS_tendsto {χ₀ χ₁ : ℝ → ℝ} {σ₀ τ ζ : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hτ : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds τ))
    (hζ : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds ζ)) (t : ℝ) :
    Filter.Tendsto (fun s ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0))
      Filter.atTop (nhds (ζ * t + τ)) := by
  have hg_c1 : ContDiff ℝ 1 (extendHalfLineC1 χ₁ σ₀) := contDiff_extendHalfLineC1 hχ₁
  have hf'_lim : Filter.Tendsto (deriv (extendHalfLineC2 χ₀ σ₀)) Filter.atTop (nhds τ) := by
    refine hτ.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
    exact (deriv_extendHalfLineC2_of_ge hχ₀ hs).symm
  have hg'_lim : Filter.Tendsto (deriv (extendHalfLineC1 χ₁ σ₀)) Filter.atTop (nhds ζ) := by
    refine hζ.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
    exact (deriv_extendHalfLineC1_of_ge hχ₁ hs).symm
  have h1 : Filter.Tendsto (fun s ↦ deriv (extendHalfLineC2 χ₀ σ₀) (s + t))
      Filter.atTop (nhds τ) :=
    hf'_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h2 : Filter.Tendsto (fun s ↦ deriv (extendHalfLineC2 χ₀ σ₀) (s - t))
      Filter.atTop (nhds τ) :=
    hf'_lim.comp (by simpa [sub_eq_add_neg] using tendsto_id.atTop_add tendsto_const_nhds)
  have h3 : Filter.Tendsto (fun s ↦ extendHalfLineC1 χ₁ σ₀ (s + t) - extendHalfLineC1 χ₁ σ₀ (s - t))
      Filter.atTop (nhds (2 * ζ * t)) := by
    have hftc : ∀ s : ℝ,
        extendHalfLineC1 χ₁ σ₀ (s + t) - extendHalfLineC1 χ₁ σ₀ (s - t) - 2 * ζ * t =
          ∫ y in (s - t)..(s + t), (deriv (extendHalfLineC1 χ₁ σ₀) y - ζ) := by
      intro s
      have hcd : Continuous (deriv (extendHalfLineC1 χ₁ σ₀)) := hg_c1.continuous_deriv le_rfl
      have h_int : extendHalfLineC1 χ₁ σ₀ (s + t) - extendHalfLineC1 χ₁ σ₀ (s - t) =
          ∫ y in (s - t)..(s + t), deriv (extendHalfLineC1 χ₁ σ₀) y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hg_c1.differentiable one_ne_zero y).hasDerivAt)
          (hcd.intervalIntegrable (s - t) (s + t))).symm
      rw [h_int, intervalIntegral.integral_sub (hcd.intervalIntegrable (s - t) (s + t))
        intervalIntegrable_const]
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (2 * (|t| + 1)) := by positivity
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hg'_lim (ε / (2 * (|t| + 1))) hε'
    refine ⟨R + |t|, fun s hs ↦ ?_⟩
    rw [Real.dist_eq, hftc s]
    have hbound : ∀ y ∈ Set.uIoc (s - t) (s + t),
        ‖deriv (extendHalfLineC1 χ₁ σ₀) y - ζ‖ ≤ ε / (2 * (|t| + 1)) := by
      intro y hy
      have hy_u := Set.uIoc_subset_uIcc hy
      have hy_ge : R ≤ y := by
        rcases le_total (s - t) (s + t) with hle | hle
        · rw [Set.uIcc_of_le hle] at hy_u
          have : t ≤ |t| := le_abs_self t
          linarith [hy_u.1]
        · rw [Set.uIcc_of_ge hle] at hy_u
          have : -t ≤ |t| := neg_le_abs t
          linarith [hy_u.1]
      exact (Real.dist_eq _ _ ▸ (hR y hy_ge)).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, show s + t - (s - t) = 2 * t by ring, abs_mul, abs_two] at hnorm
    have hne : |t| + 1 ≠ 0 := by positivity
    calc |∫ y in (s - t)..(s + t), (deriv (extendHalfLineC1 χ₁ σ₀) y - ζ)|
        ≤ (ε / (2 * (|t| + 1))) * (2 * |t|) := hnorm
      _ < (ε / (2 * (|t| + 1))) * (2 * (|t| + 1)) := by
          apply mul_lt_mul_of_pos_left _ hε'
          linarith [abs_nonneg t]
      _ = ε := by field_simp [hne]
  have hcomb : Filter.Tendsto (fun s ↦
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) +
        deriv (extendHalfLineC2 χ₀ σ₀) (s - t)) +
      (1 / 2 : ℝ) * (extendHalfLineC1 χ₁ σ₀ (s + t) - extendHalfLineC1 χ₁ σ₀ (s - t)))
      Filter.atTop (nhds ((1 / 2 : ℝ) * (τ + τ) + (1 / 2 : ℝ) * (2 * ζ * t))) :=
    ((h1.add h2).const_mul (1 / 2 : ℝ)).add (h3.const_mul (1 / 2 : ℝ))
  have hlim_eq : (1 / 2 : ℝ) * (τ + τ) + (1 / 2 : ℝ) * (2 * ζ * t) = ζ * t + τ := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards with s
  rw [fderiv_barChi_one_zero_global hχ₀ hχ₁ s t]
  ring

/-- Uniform local tension bounds `η < ∂_s barChi(s, t) < N₁` on `[σ₀ - δ, ∞) × [-T₀, T₀]` for
classical shock front initial data. -/
theorem barChi_partialS_bounds_near_zero {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) :
    ∃ δ > 0, ∃ T₀ > 0, ∀ q ∈ Set.Ici (σ₀ - δ) ×ˢ Set.Icc (-T₀) T₀,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0) < p.N₁ := by
  have hχ₀_bounds : ∀ s ∈ Set.Ici σ₀,
      p.η < derivWithin χ₀ (Set.Ici σ₀) s ∧ derivWithin χ₀ (Set.Ici σ₀) s < p.N₁ := by
    intro s hs
    simpa [hdata.hN₀_eq s hs] using hdata.hN₀_bounds s hs
  obtain ⟨δ₀, hδ₀_pos, m, M, hm, hM, hC2⟩ :=
    exists_extendHalfLineC2_deriv_bounds p.hη_lt_τ p.hτ_lt_N₁ hdata.hχ₀_smooth hχ₀_bounds
      hdata.hχ₀'_lim
  obtain ⟨B₁, _, hB₁⟩ :=
    exists_extendHalfLineC1_deriv_bound hdata.hχ₁_smooth hdata.hχ₁'_lim hδ₀_pos.le
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀_pos
  set slack : ℝ := min (m - p.η) (p.N₁ - M)
  have hslack : 0 < slack := lt_min (sub_pos.mpr hm) (sub_pos.mpr hM)
  set T₀ : ℝ := min δ (slack / (2 * (B₁ + 1)))
  have hT₀ : 0 < T₀ := lt_min hδ (div_pos hslack (by positivity))
  have hT₀_le_δ : T₀ ≤ δ := min_le_left _ _
  refine ⟨δ, hδ, T₀, hT₀, fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_⟩
  dsimp only at hs ht
  rw [Set.mem_Ici] at hs
  have hst_ge : σ₀ - δ₀ ≤ s - t := by
    have : σ₀ - δ₀ / 2 ≤ s := hs
    linarith [ht.1, ht.2, hT₀_le_δ, show (δ : ℝ) = δ₀ / 2 from rfl]
  have hst_plus : σ₀ - δ₀ ≤ s + t := by
    have : σ₀ - δ₀ / 2 ≤ s := hs
    linarith [ht.1, ht.2, hT₀_le_δ, show (δ : ℝ) = δ₀ / 2 from rfl]
  have hm_plus := hC2 (s + t) hst_plus
  have hm_minus := hC2 (s - t) hst_ge
  have hg_c1 : ContDiff ℝ 1 (extendHalfLineC1 χ₁ σ₀) := contDiff_extendHalfLineC1 hdata.hχ₁_smooth
  have hg_diff_eq : extendHalfLineC1 χ₁ σ₀ (s + t) - extendHalfLineC1 χ₁ σ₀ (s - t) =
      ∫ y in (s - t)..(s + t), deriv (extendHalfLineC1 χ₁ σ₀) y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hg_c1.differentiable one_ne_zero y).hasDerivAt)
      ((hg_c1.continuous_deriv le_rfl).intervalIntegrable (s - t) (s + t))).symm
  have hint_bound : |∫ y in (s - t)..(s + t), deriv (extendHalfLineC1 χ₁ σ₀) y| ≤
      B₁ * (2 * |t|) := by
    have hpt : ∀ y ∈ Set.uIoc (s - t) (s + t), ‖deriv (extendHalfLineC1 χ₁ σ₀) y‖ ≤ B₁ := by
      intro y hy
      have hy_u := Set.uIoc_subset_uIcc hy
      have hy_ge : σ₀ - δ₀ ≤ y := by
        rcases le_total (s - t) (s + t) with hle | hle
        · rw [Set.uIcc_of_le hle] at hy_u
          exact le_trans hst_ge hy_u.1
        · rw [Set.uIcc_of_ge hle] at hy_u
          exact le_trans hst_plus hy_u.1
      simpa [Real.norm_eq_abs] using hB₁ y hy_ge
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, show s + t - (s - t) = 2 * t by ring, abs_mul, abs_two] at h
    exact h
  have ht_abs : |t| ≤ T₀ := abs_le.mpr ht
  have hB_t : B₁ * |t| < slack := by
    have h1 : B₁ * |t| ≤ (B₁ + 1) * T₀ := by nlinarith
    have h2 : (B₁ + 1) * T₀ ≤ (B₁ + 1) * (slack / (2 * (B₁ + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hne : B₁ + 1 ≠ 0 := by positivity
    have h3 : (B₁ + 1) * (slack / (2 * (B₁ + 1))) = slack / 2 := by field_simp [hne]
    linarith
  have hfd_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) =
      (1 / 2 : ℝ) * (deriv (extendHalfLineC2 χ₀ σ₀) (s + t) +
        deriv (extendHalfLineC2 χ₀ σ₀) (s - t)) +
      (1 / 2 : ℝ) * ∫ y in (s - t)..(s + t), deriv (extendHalfLineC1 χ₁ σ₀) y := by
    rw [fderiv_barChi_one_zero_global hdata.hχ₀_smooth hdata.hχ₁_smooth s t, ← hg_diff_eq]
    ring
  rw [hfd_eq]
  have hhalf_int : |(1 / 2 : ℝ) * ∫ y in (s - t)..(s + t), deriv (extendHalfLineC1 χ₁ σ₀) y| ≤
      B₁ * |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hbounds_int := abs_le.mp hhalf_int
  constructor
  · linarith [hm_plus.1, hm_minus.1, min_le_left (m - p.η) (p.N₁ - M)]
  · linarith [hm_plus.2, hm_minus.2, min_le_right (m - p.η) (p.N₁ - M)]

/-- Uniform local tension bounds `η < ∂_s barChi(s, t) < N₁` around an arbitrary nonnegative time
`T < p.finalTime` when `∂_s barChi(·, T)` lies in `(η, N₁)` on `[σ_T, ∞)`. -/
theorem barChi_partialS_bounds_near_time {p : StringParams} {χ₀ χ₁ : ℝ → ℝ} {σ₀ σ_T T : ℝ}
    (hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀)) (hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀))
    (hχ₀'_lim : Filter.Tendsto (derivWithin χ₀ (Set.Ici σ₀)) Filter.atTop (nhds p.τ))
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hT_nonneg : 0 ≤ T) (hT_lt : (T : WithTop ℝ) < p.finalTime)
    (hbounds_T : ∀ s ∈ Set.Ici σ_T,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) < p.N₁) :
    ∃ δ > 0, ∃ ε > 0, ∀ q ∈ Set.Ici (σ_T - δ) ×ˢ Set.Icc (T - ε) (T + ε),
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0) < p.N₁ := by
  have hlim_T := barChi_partialS_tendsto hχ₀ hχ₁ hχ₀'_lim hχ₁'_lim T
  have hτ_T := p.sub_ζ_mul_add_τ_pos hT_nonneg hT_lt
  set u : ℝ → ℝ := fun s ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0)
  have hu_cont : Continuous u := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
      (contDiff_barChi hχ₀ hχ₁).fderiv_right (m := 1) one_add_one_eq_two.le
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      hfd.continuous).comp (continuous_id.prodMk continuous_const)
  have hσ_T_nhds : u ⁻¹' Set.Ioo p.η p.N₁ ∈ 𝓝 σ_T :=
    hu_cont.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (hbounds_T σ_T Set.self_mem_Ici).1 (hbounds_T σ_T Set.self_mem_Ici).2)
  rcases Metric.mem_nhds_iff.mp hσ_T_nhds with ⟨δ, hδ_pos, hδ_ball⟩
  set gap : ℝ := min (p.N₁ - (p.ζ * T + p.τ)) (p.ζ * T + p.τ - p.η) / 2
  have hgap : 0 < gap := half_pos (lt_min (sub_pos.mpr hτ_T.1) (sub_pos.mpr hτ_T.2))
  have hev : ∀ᶠ s in Filter.atTop, |u s - (p.ζ * T + p.τ)| < gap :=
    hlim_T.eventually (Metric.ball_mem_nhds (p.ζ * T + p.τ) hgap)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max (σ_T + 1) R₀
  have hcomp : IsCompact (Set.Icc (σ_T - δ / 2) R) := isCompact_Icc
  have hne : (Set.Icc (σ_T - δ / 2) R).Nonempty :=
    ⟨σ_T - δ / 2, le_rfl, by linarith [le_max_left (σ_T + 1) R₀]⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hcomp.exists_isMinOn hne hu_cont.continuousOn
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := hcomp.exists_isMaxOn hne hu_cont.continuousOn
  have hu_range : ∀ s ∈ Set.Icc (σ_T - δ / 2) R, p.η < u s ∧ u s < p.N₁ := by
    intro s hs
    rcases le_or_gt σ_T s with hs_ge | hs_lt
    · exact hbounds_T s hs_ge
    · have hdist : dist s σ_T < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith [hs.1]
      exact hδ_ball hdist
  set m : ℝ := min (u s_min) (p.ζ * T + p.τ - gap)
  set M : ℝ := max (u s_max) (p.ζ * T + p.τ + gap)
  have hm_gt : p.η < m := lt_min (hu_range s_min hs_min_mem).1
    (by dsimp only [gap]; linarith [min_le_right (p.N₁ - (p.ζ * T + p.τ)) (p.ζ * T + p.τ - p.η)])
  have hM_lt : M < p.N₁ := max_lt (hu_range s_max hs_max_mem).2
    (by dsimp only [gap]; linarith [min_le_left (p.N₁ - (p.ζ * T + p.τ)) (p.ζ * T + p.τ - p.η)])
  have hu_slice : ∀ s ∈ Set.Ici (σ_T - δ / 2), m ≤ u s ∧ u s ≤ M := by
    intro s hs
    rcases le_or_gt s R with hs_le | hs_gt
    · exact ⟨le_trans (min_le_left _ _) (isMinOn_iff.mp hs_min s ⟨hs, hs_le⟩),
        le_trans (isMaxOn_iff.mp hs_max s ⟨hs, hs_le⟩) (le_max_left _ _)⟩
    · have hlt_gap := abs_lt.mp (hR₀ s (le_trans (le_max_right _ _) hs_gt.le))
      exact ⟨le_trans (min_le_right _ _) (by linarith),
        le_trans (by linarith) (le_max_right _ _)⟩
  set slack : ℝ := min (m - p.η) (p.N₁ - M)
  have hslack : 0 < slack := lt_min (sub_pos.mpr hm_gt) (sub_pos.mpr hM_lt)
  set A_left : ℝ := σ_T - δ / 2 - |T| - 1
  have hB₁_ex : ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ y ∈ Set.Ici A_left,
      |deriv (extendHalfLineC1 χ₁ σ₀) y| ≤ B₁ := by
    have hδL : 0 ≤ max (σ₀ - A_left) 0 := le_max_right _ _
    obtain ⟨B₁, hB₁_nn, hB₁_bd⟩ :=
      exists_extendHalfLineC1_deriv_bound hχ₁ hχ₁'_lim hδL
    refine ⟨B₁, hB₁_nn, fun y hy ↦ hB₁_bd y ?_⟩
    rw [Set.mem_Ici] at hy ⊢
    linarith [le_max_left (σ₀ - A_left) 0]
  obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := hB₁_ex
  set f' := deriv (extendHalfLineC2 χ₀ σ₀)
  have hf'_cont : Continuous f' := (contDiff_extendHalfLineC2 hχ₀).continuous_deriv (by norm_num)
  have hf'_lim : Filter.Tendsto f' Filter.atTop (nhds p.τ) := by
    refine hχ₀'_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
    exact (deriv_extendHalfLineC2_of_ge hχ₀ hs).symm
  have hf'_ev : ∀ᶠ y in Filter.atTop, |f' y - p.τ| < slack / 8 :=
    hf'_lim.eventually (Metric.ball_mem_nhds p.τ (by positivity))
  rw [Filter.eventually_atTop] at hf'_ev
  obtain ⟨R₁, hR₁⟩ := hf'_ev
  set R_uc : ℝ := max (A_left + 1) (R₁ + 1)
  have hf'_uc : UniformContinuousOn f' (Set.Icc A_left R_uc) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf'_cont.continuousOn
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp hf'_uc (slack / 4) (by positivity)
  set ε : ℝ := min (min (ε₁ / 2) 1) (slack / (4 * (B₁ + 1)))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (half_pos hε₁_pos) one_pos) (div_pos hslack (by positivity))
  have hf'_diff_bound : ∀ y₁ y₂ : ℝ, A_left ≤ y₁ → A_left ≤ y₂ → |y₁ - y₂| ≤ ε →
      |f' y₁ - f' y₂| ≤ slack / 4 := by
    intro y₁ y₂ hy₁ hy₂ hdist
    rcases le_or_gt (max y₁ y₂) R_uc with hle | hgt
    · have hy₁_mem : y₁ ∈ Set.Icc A_left R_uc := ⟨hy₁, le_trans (le_max_left _ _) hle⟩
      have hy₂_mem : y₂ ∈ Set.Icc A_left R_uc := ⟨hy₂, le_trans (le_max_right _ _) hle⟩
      have hlt_ε₁ : dist y₁ y₂ < ε₁ := by
        rw [Real.dist_eq]
        have hε_le : ε ≤ ε₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact (Real.dist_eq _ _ ▸ hε₁ y₁ hy₁_mem y₂ hy₂_mem hlt_ε₁).le
    · have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hmax_sub : max y₁ y₂ - min y₁ y₂ = |y₁ - y₂| := by
        rcases le_total y₁ y₂ with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
      have hmin_ge : R₁ ≤ min y₁ y₂ := by
        have hR : R₁ + 1 ≤ R_uc := le_max_right _ _
        linarith
      have h1 : |f' y₁ - p.τ| < slack / 8 := hR₁ y₁ (le_trans hmin_ge (min_le_left _ _))
      have h2 : |f' y₂ - p.τ| < slack / 8 := hR₁ y₂ (le_trans hmin_ge (min_le_right _ _))
      have htri : |f' y₁ - f' y₂| ≤ |f' y₁ - p.τ| + |f' y₂ - p.τ| := by
        rw [abs_sub_comm p.τ (f' y₂) |>.symm]
        exact abs_sub_le (f' y₁) p.τ (f' y₂)
      linarith
  refine ⟨δ / 2, half_pos hδ_pos, ε, hε_pos, fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_⟩
  dsimp only at hs ht
  rw [Set.mem_Ici] at hs
  have hus := hu_slice s hs
  have ht_sub : |t - T| ≤ ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hε_le1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hT_abs1 : -T ≤ |T| := neg_le_abs T
  have hT_abs2 : T ≤ |T| := le_abs_self T
  have hst_A : A_left ≤ s + t := by dsimp only [A_left]; linarith [ht.1]
  have hsT_A : A_left ≤ s + T := by dsimp only [A_left]; linarith
  have hsmt_A : A_left ≤ s - t := by dsimp only [A_left]; linarith [ht.2]
  have hsmT_A : A_left ≤ s - T := by dsimp only [A_left]; linarith
  have hd_plus : |f' (s + t) - f' (s + T)| ≤ slack / 4 :=
    hf'_diff_bound (s + t) (s + T) hst_A hsT_A (by simpa [add_sub_add_left_eq_sub] using ht_sub)
  have hd_minus : |f' (s - t) - f' (s - T)| ≤ slack / 4 :=
    hf'_diff_bound (s - t) (s - T) hsmt_A hsmT_A (by
      rw [show (s - t) - (s - T) = -(t - T) by ring, abs_neg]
      exact ht_sub)
  set g := extendHalfLineC1 χ₁ σ₀
  have hg_c1 : ContDiff ℝ 1 g := contDiff_extendHalfLineC1 hχ₁
  have hg_diff_eq : ∀ x y : ℝ, g x - g y = ∫ z in y..x, deriv g z := fun x y ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hg_c1.differentiable one_ne_zero z).hasDerivAt)
      ((hg_c1.continuous_deriv le_rfl).intervalIntegrable y x)).symm
  have hint_bound : ∀ x y : ℝ, A_left ≤ x → A_left ≤ y → |x - y| ≤ ε →
      |g x - g y| ≤ B₁ * ε := by
    intro x y hx hy hxy
    rw [hg_diff_eq x y]
    have hpt : ∀ z ∈ Set.uIoc y x, ‖deriv g z‖ ≤ B₁ := by
      intro z hz
      have hzu := Set.uIoc_subset_uIcc hz
      have hz_ge : A_left ≤ z := by
        rcases le_total y x with hle | hle
        · rw [Set.uIcc_of_le hle] at hzu
          exact le_trans hy hzu.1
        · rw [Set.uIcc_of_ge hle] at hzu
          exact le_trans hx hzu.1
      simpa [Real.norm_eq_abs] using hB₁ z hz_ge
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hn
    exact le_trans hn (mul_le_mul_of_nonneg_left hxy hB₁_nonneg)
  have hg_plus : |g (s + t) - g (s + T)| ≤ B₁ * ε :=
    hint_bound (s + t) (s + T) hst_A hsT_A (by simpa [add_sub_add_left_eq_sub] using ht_sub)
  have hg_minus : |g (s - t) - g (s - T)| ≤ B₁ * ε :=
    hint_bound (s - t) (s - T) hsmt_A hsmT_A (by
      rw [show (s - t) - (s - T) = -(t - T) by ring, abs_neg]
      exact ht_sub)
  have hBε : B₁ * ε ≤ slack / 4 := by
    have h1 : B₁ * ε ≤ (B₁ + 1) * ε := by nlinarith
    have h2 : (B₁ + 1) * ε ≤ (B₁ + 1) * (slack / (4 * (B₁ + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hne : B₁ + 1 ≠ 0 := by positivity
    have h3 : (B₁ + 1) * (slack / (4 * (B₁ + 1))) = slack / 4 := by field_simp [hne]
    linarith
  have hdiff_eq : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - u s =
      (1 / 2 : ℝ) * ((f' (s + t) - f' (s + T)) + (f' (s - t) - f' (s - T)) +
        ((g (s + t) - g (s + T)) - (g (s - t) - g (s - T)))) := by
    dsimp only [u]
    rw [fderiv_barChi_one_zero_global hχ₀ hχ₁ s t, fderiv_barChi_one_zero_global hχ₀ hχ₁ s T]
    ring
  have habs_diff : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - u s| ≤ (3 / 4 : ℝ) * slack := by
    have htri1 := abs_add_le ((f' (s + t) - f' (s + T)) + (f' (s - t) - f' (s - T)))
      ((g (s + t) - g (s + T)) - (g (s - t) - g (s - T)))
    have htri2 := abs_add_le (f' (s + t) - f' (s + T)) (f' (s - t) - f' (s - T))
    have htri3 := abs_sub_le (g (s + t) - g (s + T)) (0 : ℝ) (g (s - t) - g (s - T))
    simp only [sub_zero, zero_sub, abs_neg] at htri3
    have hsum_le : |f' (s + t) - f' (s + T) + (f' (s - t) - f' (s - T)) +
        (g (s + t) - g (s + T) - (g (s - t) - g (s - T)))| ≤ (1 : ℝ) * slack := by linarith
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hbd := abs_le.mp habs_diff
  constructor
  · linarith [hus.1, min_le_left (m - p.η) (p.N₁ - M)]
  · linarith [hus.2, min_le_right (m - p.η) (p.N₁ - M)]

end

end Papers.arxiv_2102_07600
