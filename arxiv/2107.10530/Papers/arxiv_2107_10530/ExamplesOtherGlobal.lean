module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.ExamplesPlateaus
public import Papers.arxiv_2107_10530.Equivalence

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Non-Regular Reaction Wavefront Examples With and Without Plateaus

This module completes Section 6 of Diego Berti, Andrea Corli, and Luisa Malaguti,
*Diffusion-convection reaction equations with sign-changing diffusivity and bistable reaction
term* (`arXiv:2107.10530v1`), verified under standard Lean axioms:

1. **Global pasted plateau wavefront (``, L1851–1853)**: pastes the half-line
   constructions of `ExamplesPlateaus.lean` across `0 < α < γ < 1` with `σ ∈ (0, 1)` to produce a
   sign-changing bistable system violating `(2.1)` (`¬ IsSublinearAtGamma`) whose wavefront at
   speed `c = 0` has zero derivative at `γ` and admits non-trivial constant plateaus at level `γ`
   via `stretchProfile`.
2. **Non-regular `g` without plateaus (``, L1855–1873)**: formalizes both the
   explicit `α = 0` half-line semi-wavefront `φ(ξ) = 1 - e^ξ / 2` on `(-∞, log 2)` with
   `D^± g(γ) = +∞` (`\eqref{D-g}`) and `φ'(ξ_γ) < 0`, and the global pasted `0 < α < γ < 1`
   sign-changing bistable system whose wavefront at speed `c = 0` satisfies `φ'(ξ_γ) < 0`
   (forbidding non-trivial plateau stretchings at `γ`).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Quadratic sign-changing diffusivity (`D'(α) = 0`)**: `exQuadDegD`,
  `exQuadDegD_hasDerivAt`, `exQuadDegD_deriv_alpha`, `exQuadDegD_isSignChangingDiffusivity`.
* **Global plateau wavefront (``, L1851–1853)**: `exOtherGlobalTau`,
  `exOtherGlobalLam`, `exOtherGlobalg`, `exOtherGlobalh`, `exOtherGlobalf`, `exOtherGlobalz`,
  `exOtherGlobal_isSignChangingBistableSystem`, `exOtherGlobal_not_isSublinearAtGamma`,
  `exOtherGlobal_isIntegrableSteepAtGamma`, `exOtherGlobal_isFirstOrderRedSolPrime`,
  `exOtherGlobal_exists_plateau_wavefront`.
* **Half-line non-plateau semi-wavefront (``, L1861–1870)**: `exOther2NegD`,
  `exOther2Negg`, `exOther2Negz`, `exOther2Negh`, `exOther2Negf`, `exOther2NegPhi`,
  `exOther2Neg_dini_eq_top_and_not_sublinear`, `exOther2Neg_z_solves_ode`,
  `exOther2Neg_isSemiWavefrontFromOne`.
* **Global non-plateau wavefront (``, L1871–1873)**: `exOther2GlobalTau`,
  `exOther2GlobalLam`, `exOther2Globalg`, `exOther2Globalh`, `exOther2Globalf`, `exOther2Globalz`,
  `exOther2Global_isSignChangingBistableSystem`, `exOther2Global_not_isSublinearAtGamma`,
  `exOther2Global_isFirstOrderRedSol`, `exOther2Global_exists_no_plateau_wavefront`.

## Source correspondence (`BCM3_21_07_21.tex`, `arXiv:2107.10530v1`)

* Section 6 (``, L1851–1853): `exOtherGlobal*`.
* Section 6 (``, ``, L1855–1873): `exOther2Neg*`, `exOther2Global*`.

## Formalization Notes

None for Section 6 here (see `Papers/arxiv_2107_10530/Appendix.lean` and
`README.md#formalization-notes` for the threshold analysis of `exOther2Global*` in Remark A.1).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Shared Quadratic-Degeneracy Diffusivity and Non-Sublinearity Helpers -/

section SharedHelpers

private lemma tendsto_rpow_neg_nhdsGT' {q : ℝ} (hq : q < 0) :
    Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) atTop := by
  have hy : 0 < -q := neg_pos.mpr hq
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-q)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((Real.continuousAt_rpow_const 0 (-q) (Or.inr hy.le)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [Real.zero_rpow hy.ne']))
      (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ Real.rpow_pos_of_pos hx _)
  refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_neg hx.le, neg_neg]

private lemma abs_signedRpow_eq {σ x : ℝ} (hσ : 0 < σ) :
    |signedRpow σ x| = |x| ^ σ := by
  rw [signedRpow_eq_ite hσ]
  rcases le_or_gt x 0 with hx | hx
  · simp only [hx, ↓reduceIte, abs_neg, abs_of_nonpos hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx) _)]
  · simp only [not_le.mpr hx, ↓reduceIte, abs_of_pos hx,
      abs_of_nonneg (Real.rpow_nonneg hx.le _)]

private lemma signedRpow_neg_of_neg {σ x : ℝ} (hx : x < 0) :
    signedRpow σ x < 0 := by
  rw [signedRpow_apply]
  exact mul_neg_of_neg_of_pos hx (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _)

private lemma signedRpow_pos_of_pos {σ x : ℝ} (hx : 0 < x) :
    0 < signedRpow σ x := by
  rw [signedRpow_apply]
  exact mul_pos hx (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _)

private lemma abs_rpow_div_eq_signedRpow_div' {σ x : ℝ} (hx : x ≠ 0) :
    |x| ^ ((σ + 1) / 2) / x = signedRpow σ x / |x| ^ ((σ + 1) / 2) := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hp : |x| ^ ((σ + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hax _).ne'
  rw [div_eq_div_iff hx hp]
  calc |x| ^ ((σ + 1) / 2) * |x| ^ ((σ + 1) / 2)
      = |x| ^ ((σ + 1) / 2 + (σ + 1) / 2) := (Real.rpow_add hax _ _).symm
    _ = |x| ^ ((σ - 1) + 2) := by congr 1; ring
    _ = |x| ^ (σ - 1) * |x| ^ (2 : ℝ) := Real.rpow_add hax _ _
    _ = |x| ^ (σ - 1) * x ^ 2 := by rw [Real.rpow_two, sq_abs]
    _ = signedRpow σ x * x := by rw [signedRpow_apply]; ring

private lemma slope_atTop_and_not_sublinear {g : ℝ → ℝ} {γ c σ δ₀ : ℝ}
    (hc : 0 < c) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hδ₀ : 0 < δ₀) (hgγ : g γ = 0)
    (hneg : ∀ φ ∈ Ioo (γ - δ₀) γ, g φ ≤ -c * (γ - φ) ^ σ)
    (hpos : ∀ φ ∈ Ioo γ (γ + δ₀), c * (φ - γ) ^ σ ≤ g φ) :
    Tendsto (slope g γ) (𝓝[>] γ) atTop ∧
      Tendsto (slope g γ) (𝓝[<] γ) atTop ∧
      Real.upperRightDini g γ = ⊤ ∧
      ¬ IsSublinearAtGamma g γ := by
  have hq : σ - 1 < 0 := by linarith [hσ.2]
  have hR : Tendsto (slope g γ) (𝓝[>] γ) atTop := by
    have hsub : Tendsto (fun φ : ℝ ↦ φ - γ) (𝓝[>] γ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.sub continuous_const).tendsto γ).mono_left nhdsWithin_le_nhds
          |>.trans_eq (congrArg nhds (sub_self γ)))
        (eventually_of_mem self_mem_nhdsWithin fun φ (hφ : γ < φ) ↦ sub_pos.mpr hφ)
    have hpow := (tendsto_rpow_neg_nhdsGT' hq).comp hsub
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right γ hδ₀),
      hpow.eventually (eventually_gt_atTop (max M 0 / c))] with φ hφ hgt
    have hd : 0 < φ - γ := sub_pos.mpr hφ.1
    rw [slope_def_field, hgγ, sub_zero]
    have h1 : c * (φ - γ) ^ (σ - 1) ≤ g φ / (φ - γ) := by
      rw [le_div_iff₀ hd, mul_assoc, ← Real.rpow_add_one hd.ne',
        show σ - 1 + 1 = σ by ring]
      exact hpos φ hφ
    have h2 : max M 0 < c * (φ - γ) ^ (σ - 1) := by
      dsimp only [Function.comp_apply] at hgt
      linarith [(div_lt_iff₀ hc).mp hgt]
    linarith [le_max_left M 0]
  have hL : Tendsto (slope g γ) (𝓝[<] γ) atTop := by
    have hsub : Tendsto (fun φ : ℝ ↦ γ - φ) (𝓝[<] γ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto γ).mono_left nhdsWithin_le_nhds
          |>.trans_eq (congrArg nhds (sub_self γ)))
        (eventually_of_mem self_mem_nhdsWithin fun φ (hφ : φ < γ) ↦ sub_pos.mpr hφ)
    have hpow := (tendsto_rpow_neg_nhdsGT' hq).comp hsub
    refine tendsto_atTop.mpr fun M ↦ ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self γ hδ₀),
      hpow.eventually (eventually_gt_atTop (max M 0 / c))] with φ hφ hgt
    have hd : 0 < γ - φ := sub_pos.mpr hφ.2
    rw [slope_def_field, hgγ, sub_zero, show φ - γ = -(γ - φ) by ring, div_neg]
    have h1 : c * (γ - φ) ^ (σ - 1) ≤ -(g φ / (γ - φ)) := by
      rw [← neg_div, le_div_iff₀ hd, mul_assoc, ← Real.rpow_add_one hd.ne',
        show σ - 1 + 1 = σ by ring]
      linarith [hneg φ hφ]
    have h2 : max M 0 < c * (γ - φ) ^ (σ - 1) := by
      dsimp only [Function.comp_apply] at hgt
      linarith [(div_lt_iff₀ hc).mp hgt]
    linarith [le_max_left M 0]
  have hdini : Real.upperRightDini g γ = ⊤ := by
    rw [Real.upperRightDini_def]; exact (EReal.tendsto_coe_atTop.comp hR).limsup_eq
  refine ⟨hR, hL, hdini, ?_⟩
  rintro ⟨L, _, δ, hδ_pos, hside⟩
  rcases hside with hleft | hright
  · obtain ⟨φ, hφ_sl, hφ_oo⟩ := ((hL.eventually (eventually_gt_atTop L)).and
      (Ioo_mem_nhdsLT (sub_lt_self γ hδ_pos))).exists
    have hbd := hleft φ ⟨hφ_oo.1, hφ_oo.2.le⟩
    have hd : 0 < γ - φ := sub_pos.mpr hφ_oo.2
    rw [abs_of_neg (sub_neg.mpr hφ_oo.2), neg_sub] at hbd
    rw [slope_def_field, hgγ, sub_zero, show φ - γ = -(γ - φ) by ring, div_neg,
      lt_neg, div_lt_iff₀ hd] at hφ_sl
    linarith [neg_le_abs (g φ)]
  · obtain ⟨φ, hφ_sl, hφ_oo⟩ := ((hR.eventually (eventually_gt_atTop L)).and
      (Ioo_mem_nhdsGT (lt_add_of_pos_right γ hδ_pos))).exists
    have hbd := hright φ ⟨hφ_oo.1.le, hφ_oo.2⟩
    have hd : 0 < φ - γ := sub_pos.mpr hφ_oo.1
    rw [abs_of_pos hd] at hbd
    rw [slope_def_field, hgγ, sub_zero, lt_div_iff₀ hd] at hφ_sl
    linarith [le_abs_self (g φ)]

/-- Smooth quadratic sign-changing diffusivity `(φ - α)²` on `[0, α]` and `-(φ - α)²` on `(α, 1]`,
matching the quadratic degeneracy `D'(α) = 0` of Examples 6.2–6.3 (``,
``). -/
def exQuadDegD (α φ : ℝ) : ℝ :=
  if φ ≤ α then (φ - α) ^ 2 else -(φ - α) ^ 2

theorem exQuadDegD_def (α : ℝ) :
    exQuadDegD α = fun φ ↦ if φ ≤ α then (φ - α) ^ 2 else -(φ - α) ^ 2 := by rfl

@[simp, grind =]
theorem exQuadDegD_apply (α φ : ℝ) :
    exQuadDegD α φ = if φ ≤ α then (φ - α) ^ 2 else -(φ - α) ^ 2 := by rfl

/-- Everywhere derivative `-2 |φ - α|` of `exQuadDegD α`. -/
theorem exQuadDegD_hasDerivAt (α φ : ℝ) :
    HasDerivAt (exQuadDegD α) (-2 * |φ - α|) φ := by
  rw [exQuadDegD_def]
  have hd := hasDerivAt_if_le (a := α)
    (f₁ := fun t ↦ (t - α) ^ 2) (f₂ := fun t ↦ -(t - α) ^ 2)
    (f₁' := fun t ↦ 2 * (t - α)) (f₂' := fun t ↦ -2 * (t - α))
    (fun t ↦ (((hasDerivAt_id' t).sub_const α).pow 2).congr_deriv (by ring))
    (fun t ↦ ((((hasDerivAt_id' t).sub_const α).pow 2).neg).congr_deriv (by ring))
    (by simp) (by simp) φ
  refine hd.congr_deriv ?_
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]

/-- Quadratic vanishing `deriv (exQuadDegD α) α = 0` at the degeneracy point `α`. -/
@[simp]
theorem exQuadDegD_deriv_alpha (α : ℝ) :
    deriv (exQuadDegD α) α = 0 := by
  simpa using (exQuadDegD_hasDerivAt α α).deriv

/-- `exQuadDegD α` satisfies standing assumption `(D)` for every `α ∈ (0, 1)`. -/
theorem exQuadDegD_isSignChangingDiffusivity {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingDiffusivity (exQuadDegD α) α := by
  have hc1 : ContDiff ℝ 1 (exQuadDegD α) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (exQuadDegD_hasDerivAt α x).differentiableAt, by
      have heq : deriv (exQuadDegD α) = fun x ↦ -2 * |x - α| :=
        funext fun x ↦ (exQuadDegD_hasDerivAt α x).deriv
      rw [heq]
      exact continuous_const.mul (continuous_id.sub continuous_const).abs⟩
  refine isSignChangingDiffusivity_iff.mpr ⟨hα, hc1.contDiffOn, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · simp only [exQuadDegD_apply, hφ.2.le, ↓reduceIte]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hφ.2.ne)
  · simp only [exQuadDegD_apply, not_le.mpr hφ.1, ↓reduceIte, Left.neg_neg_iff]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hφ.1.ne')

end SharedHelpers

/-! ### 2. Global Pasted Plateau Wavefront (``, L1851–1853) -/

section GlobalPlateauExample

/-- Matching constant `τ = ((σ + 1) / 2) (γ - α)^σ (1 - α)² / α` for Example 6.2 (`L1851`). -/
def exOtherGlobalTau (σ α γ : ℝ) : ℝ :=
  ((σ + 1) / 2) * (γ - α) ^ σ * (1 - α) ^ 2 / α

@[simp, grind =]
theorem exOtherGlobalTau_apply (σ α γ : ℝ) :
    exOtherGlobalTau σ α γ = ((σ + 1) / 2) * (γ - α) ^ σ * (1 - α) ^ 2 / α := by rfl

/-- Matching constant `λ = (1 - α) (γ - α)^((σ + 1)/2) / α` for Example 6.2 (`L1851`). -/
def exOtherGlobalLam (σ α γ : ℝ) : ℝ :=
  (1 - α) * (γ - α) ^ ((σ + 1) / 2) / α

@[simp, grind =]
theorem exOtherGlobalLam_apply (σ α γ : ℝ) :
    exOtherGlobalLam σ α γ = (1 - α) * (γ - α) ^ ((σ + 1) / 2) / α := by rfl

/-- Global bistable reaction `g` on `[0, 1]` pasting `-τ φ` on `[0, α]` with
`((σ + 1)/2) (φ - γ) |φ - γ|^(σ - 1) (1 - φ)²` on `(α, 1]` (``, L1851). -/
def exOtherGlobalg (σ α γ φ : ℝ) : ℝ :=
  if φ ≤ α then -exOtherGlobalTau σ α γ * φ
  else ((σ + 1) / 2) * signedRpow σ (φ - γ) * (1 - φ) ^ 2

theorem exOtherGlobalg_def (σ α γ : ℝ) :
    exOtherGlobalg σ α γ = fun φ ↦
      if φ ≤ α then -exOtherGlobalTau σ α γ * φ
      else ((σ + 1) / 2) * signedRpow σ (φ - γ) * (1 - φ) ^ 2 := by rfl

@[simp, grind =]
theorem exOtherGlobalg_apply (σ α γ φ : ℝ) :
    exOtherGlobalg σ α γ φ =
      if φ ≤ α then -exOtherGlobalTau σ α γ * φ
      else ((σ + 1) / 2) * signedRpow σ (φ - γ) * (1 - φ) ^ 2 := by rfl

/-- Global continuous convection derivative `h` on `[0, 1]` for Example 6.2 (``). -/
def exOtherGlobalh (σ α γ φ : ℝ) : ℝ :=
  if φ ≤ α then
    exOtherGlobalLam σ α γ * (2 * φ - α) -
      exOtherGlobalTau σ α γ * (φ - α) / exOtherGlobalLam σ α γ
  else (1 + α - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2)

theorem exOtherGlobalh_def (σ α γ : ℝ) :
    exOtherGlobalh σ α γ = fun φ ↦
      if φ ≤ α then
        exOtherGlobalLam σ α γ * (2 * φ - α) -
          exOtherGlobalTau σ α γ * (φ - α) / exOtherGlobalLam σ α γ
      else (1 + α - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2) := by rfl

@[simp, grind =]
theorem exOtherGlobalh_apply (σ α γ φ : ℝ) :
    exOtherGlobalh σ α γ φ =
      if φ ≤ α then
        exOtherGlobalLam σ α γ * (2 * φ - α) -
          exOtherGlobalTau σ α γ * (φ - α) / exOtherGlobalLam σ α γ
      else (1 + α - 2 * φ) * |φ - γ| ^ ((σ + 1) / 2) := by rfl

/-- Global convection flux primitive `f(φ) = ∫₀^φ exOtherGlobalh σ α γ s ds`. -/
def exOtherGlobalf (σ α γ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, exOtherGlobalh σ α γ s

theorem exOtherGlobalf_def (σ α γ : ℝ) :
    exOtherGlobalf σ α γ = fun φ ↦ ∫ s in (0 : ℝ)..φ, exOtherGlobalh σ α γ s := by rfl

@[simp, grind =]
theorem exOtherGlobalf_apply (σ α γ φ : ℝ) :
    exOtherGlobalf σ α γ φ = ∫ s in (0 : ℝ)..φ, exOtherGlobalh σ α γ s := by rfl

/-- Global reduced flux profile `z` vanishing at `0, α, γ, 1` for Example 6.2 (``). -/
def exOtherGlobalz (σ α γ φ : ℝ) : ℝ :=
  if φ ≤ α then exOtherGlobalLam σ α γ * φ * (φ - α)
  else (φ - α) * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ)

theorem exOtherGlobalz_def (σ α γ : ℝ) :
    exOtherGlobalz σ α γ = fun φ ↦
      if φ ≤ α then exOtherGlobalLam σ α γ * φ * (φ - α)
      else (φ - α) * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ) := by rfl

@[simp, grind =]
theorem exOtherGlobalz_apply (σ α γ φ : ℝ) :
    exOtherGlobalz σ α γ φ =
      if φ ≤ α then exOtherGlobalLam σ α γ * φ * (φ - α)
      else (φ - α) * |φ - γ| ^ ((σ + 1) / 2) * (1 - φ) := by rfl

private lemma exOtherGlobalh_continuous {σ α γ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hαγ : α < γ) :
    Continuous (exOtherGlobalh σ α γ) := by
  rw [exOtherGlobalh_def]
  refine Continuous.if_le
    ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
    ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by linarith)))
    continuous_id continuous_const fun φ hφ ↦ ?_
  subst hφ
  rw [sub_self, mul_zero, zero_div, sub_zero, show 2 * φ - φ = φ by ring,
    show 1 + φ - 2 * φ = 1 - φ by ring, abs_of_neg (sub_neg.mpr hαγ), neg_sub,
    exOtherGlobalLam_apply]
  field_simp [hα.ne']

private lemma exOtherGlobalg_continuous {σ α γ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hαγ : α < γ) :
    Continuous (exOtherGlobalg σ α γ) := by
  rw [exOtherGlobalg_def]
  refine Continuous.if_le (continuous_const.mul continuous_id)
    ((continuous_const.mul ((signedRpow_continuous hσ).comp
      (continuous_id.sub continuous_const))).mul ((continuous_const.sub continuous_id).pow 2))
    continuous_id continuous_const fun φ hφ ↦ ?_
  subst hφ
  rw [signedRpow_eq_ite hσ, ite_eq_left (sub_nonpos.mpr hαγ.le), neg_sub, exOtherGlobalTau_apply]
  field_simp [hα.ne']

/-- Standing system assumptions `(f)`, `(D)`, `(g)` hold for the global Example 6.2 system
(`0 < α < γ < 1`, `σ ∈ (0, 1)`). -/
theorem exOtherGlobal_isSignChangingBistableSystem {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsSignChangingBistableSystem (exOtherGlobalf σ α γ) (exQuadDegD α)
      (exOtherGlobalg σ α γ) α γ := by
  have hh_c : ContinuousOn (exOtherGlobalh σ α γ) (Icc 0 1) :=
    (exOtherGlobalh_continuous hσ.1 hα.1 hαγ).continuousOn
  have hg_c : ContinuousOn (exOtherGlobalg σ α γ) (Icc 0 1) :=
    (exOtherGlobalg_continuous hσ.1 hα.1 hαγ).continuousOn
  have htau_pos : 0 < exOtherGlobalTau σ α γ := by
    rw [exOtherGlobalTau_apply]
    exact div_pos (mul_pos (mul_pos (by linarith [hσ.1])
      (Real.rpow_pos_of_pos (sub_pos.mpr hαγ) _)) (sq_pos_of_pos (sub_pos.mpr hα.2))) hα.1
  refine ⟨exOtherGlobalf_def σ α γ ▸ (isConvectionFlux_of_integral hh_c).1,
    exQuadDegD_isSignChangingDiffusivity hα,
    isBistableReaction_iff.mpr ⟨hγ, hg_c, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
      by simp [exOtherGlobalg_apply, hα.1.le],
      by simp [exOtherGlobalg_apply, not_le.mpr hαγ, signedRpow_apply],
      by simp [exOtherGlobalg_apply, not_le.mpr hα.2]⟩⟩
  · simp only [exOtherGlobalg_apply]
    split_ifs with hle
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr htau_pos) hφ.1
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith [hσ.1]) (signedRpow_neg_of_neg (sub_neg.mpr hφ.2)))
        (sq_pos_of_pos (sub_pos.mpr (hφ.2.trans hγ.2)))
  · simp only [exOtherGlobalg_apply, not_le.mpr (hαγ.trans hφ.1), ↓reduceIte]
    exact mul_pos (mul_pos (by linarith [hσ.1]) (signedRpow_pos_of_pos (sub_pos.mpr hφ.1)))
      (sq_pos_of_pos (sub_pos.mpr hφ.2))

/-- Sublinearity `(2.1)` fails at `γ` (`D^± g(γ) = +∞`) for `exOtherGlobalg σ α γ`. -/
theorem exOtherGlobal_not_isSublinearAtGamma {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    Tendsto (slope (exOtherGlobalg σ α γ) γ) (𝓝[>] γ) atTop ∧
      Tendsto (slope (exOtherGlobalg σ α γ) γ) (𝓝[<] γ) atTop ∧
      Real.upperRightDini (exOtherGlobalg σ α γ) γ = ⊤ ∧
      ¬ IsSublinearAtGamma (exOtherGlobalg σ α γ) γ := by
  let δ₀ := min ((γ - α) / 2) ((1 - γ) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr hαγ)) (half_pos (sub_pos.mpr hγ.2))
  let c := ((σ + 1) / 2) * ((1 - γ) / 2) ^ 2
  have hc : 0 < c := mul_pos (by linarith [hσ.1]) (sq_pos_of_pos (half_pos (sub_pos.mpr hγ.2)))
  refine slope_atTop_and_not_sublinear hc hσ hδ₀
    (by simp [exOtherGlobalg_apply, not_le.mpr hαγ, signedRpow_apply])
    (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · have hgtα : α < φ := by
      have : δ₀ ≤ (γ - α) / 2 := min_le_left _ _; linarith [hφ.1]
    have h1φ : (1 - γ) / 2 ≤ 1 - φ := by linarith [hφ.2, hγ.2]
    have hsq : ((1 - γ) / 2) ^ 2 ≤ (1 - φ) ^ 2 :=
      pow_le_pow_left₀ (half_pos (sub_pos.mpr hγ.2)).le h1φ 2
    simp only [exOtherGlobalg_apply, not_le.mpr hgtα, ↓reduceIte,
      signedRpow_eq_ite hσ.1, ite_eq_left (sub_nonpos.mpr hφ.2.le), neg_sub]
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by linarith [hσ.1] : 0 ≤ (σ + 1) / 2)
        (Real.rpow_nonneg (sub_pos.mpr hφ.2).le σ))
    dsimp [c]; linarith
  · have hgtα : α < φ := hαγ.trans hφ.1
    have h1φ : (1 - γ) / 2 ≤ 1 - φ := by
      have : δ₀ ≤ (1 - γ) / 2 := min_le_right _ _; linarith [hφ.2]
    have hsq : ((1 - γ) / 2) ^ 2 ≤ (1 - φ) ^ 2 :=
      pow_le_pow_left₀ (half_pos (sub_pos.mpr hγ.2)).le h1φ 2
    simp only [exOtherGlobalg_apply, not_le.mpr hgtα, ↓reduceIte,
      signedRpow_eq_ite hσ.1, ite_eq_right (not_le.mpr (sub_pos.mpr hφ.1))]
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (by linarith [hσ.1] : 0 ≤ (σ + 1) / 2)
        (Real.rpow_nonneg (sub_pos.mpr hφ.1).le σ))
    dsimp [c]; linarith

/-- Reaction steepness `(2.2)` holds at `γ` with exponent `σ ∈ (0, 1)` for `exOtherGlobalg`. -/
theorem exOtherGlobal_isIntegrableSteepAtGamma {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsIntegrableSteepAtGamma (exOtherGlobalg σ α γ) γ := by
  let δ := min ((γ - α) / 2) ((1 - γ) / 2)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hαγ)) (half_pos (sub_pos.mpr hγ.2))
  let L := ((σ + 1) / 2) * ((1 - γ) / 2) ^ 2
  have hL : 0 < L := mul_pos (by linarith [hσ.1]) (sq_pos_of_pos (half_pos (sub_pos.mpr hγ.2)))
  refine ⟨L, hL, σ, hσ, δ, hδ, fun φ hφ ↦ ?_⟩
  have hgtα : α < φ := by
    have : δ ≤ (γ - α) / 2 := min_le_left _ _; linarith [hφ.1]
  have h1φ : (1 - γ) / 2 ≤ 1 - φ := by
    have : δ ≤ (1 - γ) / 2 := min_le_right _ _; linarith [hφ.2]
  have hsq : ((1 - γ) / 2) ^ 2 ≤ (1 - φ) ^ 2 :=
    pow_le_pow_left₀ (half_pos (sub_pos.mpr hγ.2)).le h1φ 2
  rw [exOtherGlobalg_apply, ite_eq_right (not_le.mpr hgtα), abs_mul, abs_mul,
    abs_of_pos (by linarith [hσ.1] : 0 < (σ + 1) / 2), abs_signedRpow_eq hσ.1,
    abs_of_nonneg (sq_nonneg (1 - φ)),
    show (σ + 1) / 2 * |φ - γ| ^ σ * (1 - φ) ^ 2 =
      ((σ + 1) / 2 * (1 - φ) ^ 2) * |φ - γ| ^ σ by ring]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) σ)
  exact mul_le_mul_of_nonneg_left hsq (by linarith [hσ.1])

/-- `exOtherGlobalz σ α γ` solves the weakened first-order reduction `(3.7)` at speed `c = 0` with
`exOtherGlobalz σ α γ γ = 0`. -/
theorem exOtherGlobal_isFirstOrderRedSolPrime {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsFirstOrderRedSolPrime (exOtherGlobalf σ α γ) (exQuadDegD α) (exOtherGlobalg σ α γ)
      α γ 0 (exOtherGlobalz σ α γ) ∧ exOtherGlobalz σ α γ γ = 0 := by
  have hlam_pos : 0 < exOtherGlobalLam σ α γ := by
    rw [exOtherGlobalLam_apply]
    exact div_pos (mul_pos (sub_pos.mpr hα.2) (Real.rpow_pos_of_pos (sub_pos.mpr hαγ) _)) hα.1
  have hz_cont : Continuous (exOtherGlobalz σ α γ) := by
    rw [exOtherGlobalz_def]
    refine Continuous.if_le
      ((continuous_const.mul continuous_id).mul (continuous_id.sub continuous_const))
      (((continuous_id.sub continuous_const).mul
        ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr (by linarith [hσ.1]))).mul (continuous_const.sub continuous_id))
      continuous_id continuous_const fun φ hφ ↦ by subst hφ; simp
  have hdw := (isConvectionFlux_of_integral
    (exOtherGlobalh_continuous hσ.1 hα.1 hαγ).continuousOn).2
  have hzγ : exOtherGlobalz σ α γ γ = 0 := by
    simp [exOtherGlobalz_apply, not_le.mpr hαγ, Real.zero_rpow (by linarith [hσ.1] :
      (σ + 1) / 2 ≠ 0)]
  refine ⟨isFirstOrderRedSolPrime_iff.mpr ⟨hz_cont.continuousOn, fun φ hφ ↦ ?_,
    fun φ hφ ↦ ?_, by simp [exOtherGlobalz_apply, hα.1.le],
    by simp [exOtherGlobalz_apply], by simp [exOtherGlobalz_apply, not_le.mpr hα.2],
    fun φ hφ ↦ ?_⟩, hzγ⟩
  · simp only [exOtherGlobalz_apply, hφ.2.le, ↓reduceIte]
    exact mul_neg_of_pos_of_neg (mul_pos hlam_pos hφ.1) (sub_neg.mpr hφ.2)
  · rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [exOtherGlobalz_apply, not_le.mpr h1, ↓reduceIte]
      exact mul_pos (mul_pos (sub_pos.mpr h1)
        (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h2.ne)) _))
        (sub_pos.mpr (h2.trans hγ.2))
    · simp only [exOtherGlobalz_apply, not_le.mpr (hαγ.trans h1), ↓reduceIte]
      exact mul_pos (mul_pos (sub_pos.mpr (hαγ.trans h1))
        (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr h1.ne')) _)) (sub_pos.mpr h2)
  · obtain ⟨h01, hnot⟩ := hφ
    have hneα : φ ≠ α := fun h ↦ hnot (Or.inl h)
    have hneγ : φ ≠ γ := fun h ↦ hnot (Or.inr h)
    rw [exOtherGlobalf_def, hdw φ (Ioo_subset_Icc_self h01), sub_zero]
    rcases lt_or_gt_of_ne hneα with hltα | hgtα
    · have hev : exOtherGlobalz σ α γ =ᶠ[𝓝 φ]
          fun t ↦ exOtherGlobalLam σ α γ * t * (t - α) :=
        eventually_of_mem (Iio_mem_nhds hltα) fun t (ht : t < α) ↦ by
          simp [exOtherGlobalz_apply, ht.le]
      have hd : HasDerivAt (fun t ↦ exOtherGlobalLam σ α γ * t * (t - α))
          (exOtherGlobalLam σ α γ * (2 * φ - α)) φ :=
        ((((hasDerivAt_id' φ).const_mul (exOtherGlobalLam σ α γ)).mul
          ((hasDerivAt_id' φ).sub_const α)).congr_deriv (by ring))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [exOtherGlobalh_apply, exQuadDegD_apply, exOtherGlobalg_apply,
        exOtherGlobalz_apply, hltα.le, ↓reduceIte]
      have h1 : φ ≠ 0 := h01.1.ne'
      have h2 : φ - α ≠ 0 := (sub_neg.mpr hltα).ne
      field_simp [h1, h2, hlam_pos.ne']; ring
    · have hev : exOtherGlobalz σ α γ =ᶠ[𝓝 φ]
          fun t ↦ ((t - α) * (1 - t)) * |t - γ| ^ ((σ + 1) / 2) :=
        eventually_of_mem (Ioi_mem_nhds hgtα) fun t (ht : α < t) ↦ by
          simp only [exOtherGlobalz_apply, not_le.mpr ht, ↓reduceIte]; ring
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t - α) * (1 - t)) (1 + α - 2 * φ) φ :=
        (((hasDerivAt_id' φ).sub_const α).mul ((hasDerivAt_id' φ).const_sub 1)).congr_deriv
          (by ring)
      have hne_sub : φ - γ ≠ 0 := sub_ne_zero.mpr hneγ
      have hd2 : HasDerivAt (fun t : ℝ ↦ |t - γ| ^ ((σ + 1) / 2))
          (((σ + 1) / 2) * |φ - γ| ^ ((σ + 1) / 2) / (φ - γ)) φ :=
        (HasDerivAt.comp (h := fun t : ℝ ↦ t - γ) φ (abs_rpow_hasDerivAt hne_sub)
          ((hasDerivAt_id' φ).sub_const γ)).congr_deriv (by ring)
      refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [show ((σ + 1) / 2) * |φ - γ| ^ ((σ + 1) / 2) / (φ - γ) =
          ((σ + 1) / 2) * (|φ - γ| ^ ((σ + 1) / 2) / (φ - γ)) from mul_div_assoc _ _ _,
        abs_rpow_div_eq_signedRpow_div' hne_sub]
      simp only [exOtherGlobalh_apply, exQuadDegD_apply, exOtherGlobalg_apply,
        exOtherGlobalz_apply, not_le.mpr hgtα, ↓reduceIte]
      have h1 : φ - α ≠ 0 := (sub_pos.mpr hgtα).ne'
      have h2 : 1 - φ ≠ 0 := (sub_pos.mpr h01.2).ne'
      have h3 : |φ - γ| ^ ((σ + 1) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (abs_pos.mpr hne_sub) _).ne'
      field_simp [h1, h2, h3]; ring

/-- **Global plateau wavefront (``, L1851–1853)**: for every `0 < α < γ < 1` and
`σ ∈ (0, 1)`, the system `(exOtherGlobalf, exQuadDegD, exOtherGlobalg)` violates `(2.1)` yet admits
a wavefront `φ` at speed `c = 0` with zero slope at `γ`, and every stretching
`stretchProfile φ γ ξ_γ δ₁ δ₂` (`δ₁, δ₂ ≥ 0`) is a global wavefront with constant plateau `γ` on
`[ξ_γ - δ₁, ξ_γ + δ₂]`. -/
theorem exOtherGlobal_exists_plateau_wavefront {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsSignChangingBistableSystem (exOtherGlobalf σ α γ) (exQuadDegD α)
      (exOtherGlobalg σ α γ) α γ ∧
    ¬ IsSublinearAtGamma (exOtherGlobalg σ α γ) γ ∧
    ∃ φ : ℝ → ℝ, ∃ ξ_γ : ℝ,
      IsWavefront (exOtherGlobalf σ α γ) (exQuadDegD α) (exOtherGlobalg σ α γ) 0 φ ∧
      φ ξ_γ = γ ∧
      IsZeroSlopeAtGamma γ φ ∧
      ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0,
        IsWavefront (exOtherGlobalf σ α γ) (exQuadDegD α) (exOtherGlobalg σ α γ) 0
          (stretchProfile φ γ ξ_γ δ₁ δ₂) ∧
        ∀ ξ ∈ Icc (ξ_γ - δ₁) (ξ_γ + δ₂), stretchProfile φ γ ξ_γ δ₁ δ₂ ξ = γ := by
  have hs := exOtherGlobal_isSignChangingBistableSystem hσ hα hγ hαγ
  have hnsub := (exOtherGlobal_not_isSublinearAtGamma hσ hγ hαγ).2.2.2
  have hsteep := exOtherGlobal_isIntegrableSteepAtGamma hσ hγ hαγ
  obtain ⟨hz, hzγ⟩ := exOtherGlobal_isFirstOrderRedSolPrime hσ hα hγ hαγ
  obtain ⟨φ, hwf, hflux, ⟨ξ_γ, hξ_γ⟩, hd0⟩ :=
    wavefront_of_firstOrderRedSolPrime_zero hs hαγ hsteep hz hzγ
  have hzero : IsZeroSlopeAtGamma γ φ := isZeroSlopeAtGamma_iff.mpr fun ξ hξ ↦ (hd0 ξ hξ).deriv
  have hflux_all : ∀ ξ : ℝ,
      exOtherGlobalz σ α γ (φ ξ) = exQuadDegD α (φ ξ) * deriv φ ξ := fun ξ ↦ by
    by_cases hD : exQuadDegD α (φ ξ) ≠ 0
    · exact hflux ξ hD
    · push Not at hD; rw [hD, zero_mul]
      have hm := hwf.range_subset_Icc ξ
      rcases lt_trichotomy (φ ξ) α with hlt | heq | hgt
      · rcases eq_or_lt_of_le hm.1 with h0 | hp
        · rw [← h0, hz.2.2.2.1]
        · exact absurd hD (hs.diffusivity.pos_left ⟨hp, hlt⟩).ne'
      · rw [heq, hz.2.2.2.2.1]
      · rcases eq_or_lt_of_le hm.2 with h1 | hlt1
        · rw [h1, hz.2.2.2.2.2.1]
        · exact absurd hD (hs.diffusivity.neg_right ⟨hgt, hlt1⟩).ne
  refine ⟨hs, hnsub, φ, ξ_γ, hwf, hξ_γ, hzero, fun δ₁ hδ₁ δ₂ hδ₂ ↦ ⟨?_,
    fun ξ hξ ↦ stretchProfile_of_mem_Icc hξ.1 hξ.2⟩⟩
  exact isWavefront_stretchProfile hs hwf hξ_γ
    (hz.1.comp_continuous hwf.continuous hwf.range_subset_Icc)
    (Eventually.of_forall hflux_all) (by rw [Function.comp_apply, hξ_γ, hzγ]) hδ₁ hδ₂

end GlobalPlateauExample

/-! ### 3. Non-Regular `g` Without Plateaus (``, L1855–1873) -/

section NonPlateauExample

/-- Linear negative diffusivity `D(φ) = -φ` on `[0, 1]` (``, L1861). -/
def exOther2NegD (φ : ℝ) : ℝ := -φ

theorem exOther2NegD_def : exOther2NegD = fun φ ↦ -φ := by rfl

@[simp, grind =]
theorem exOther2NegD_apply (φ : ℝ) : exOther2NegD φ = -φ := by rfl

/-- Non-Lipschitz reaction `g(φ) = |φ - γ|^(σ - 1) (φ - γ) (1 - φ)` (``, L1861). -/
def exOther2Negg (σ γ φ : ℝ) : ℝ :=
  signedRpow σ (φ - γ) * (1 - φ)

theorem exOther2Negg_def (σ γ : ℝ) :
    exOther2Negg σ γ = fun φ ↦ signedRpow σ (φ - γ) * (1 - φ) := by rfl

@[simp, grind =]
theorem exOther2Negg_apply (σ γ φ : ℝ) :
    exOther2Negg σ γ φ = signedRpow σ (φ - γ) * (1 - φ) := by rfl

/-- Quadratic flux `z(φ) = φ (1 - φ)` (``, L1863). -/
def exOther2Negz (φ : ℝ) : ℝ := φ * (1 - φ)

theorem exOther2Negz_def : exOther2Negz = fun φ ↦ φ * (1 - φ) := by rfl

@[simp, grind =]
theorem exOther2Negz_apply (φ : ℝ) : exOther2Negz φ = φ * (1 - φ) := by rfl

/-- Convection derivative `h(φ) = 1 - 2φ - |φ - γ|^(σ - 1) (φ - γ)` (``, L1863). -/
def exOther2Negh (σ γ φ : ℝ) : ℝ :=
  1 - 2 * φ - signedRpow σ (φ - γ)

theorem exOther2Negh_def (σ γ : ℝ) :
    exOther2Negh σ γ = fun φ ↦ 1 - 2 * φ - signedRpow σ (φ - γ) := by rfl

@[simp, grind =]
theorem exOther2Negh_apply (σ γ φ : ℝ) :
    exOther2Negh σ γ φ = 1 - 2 * φ - signedRpow σ (φ - γ) := by rfl

/-- Convection flux primitive `f(φ) = ∫₀^φ exOther2Negh σ γ s ds`. -/
def exOther2Negf (σ γ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, exOther2Negh σ γ s

theorem exOther2Negf_def (σ γ : ℝ) :
    exOther2Negf σ γ = fun φ ↦ ∫ s in (0 : ℝ)..φ, exOther2Negh σ γ s := by rfl

@[simp, grind =]
theorem exOther2Negf_apply (σ γ φ : ℝ) :
    exOther2Negf σ γ φ = ∫ s in (0 : ℝ)..φ, exOther2Negh σ γ s := by rfl

/-- Explicit semi-wavefront profile `φ(ξ) = 1 - e^ξ / 2` on `(-∞, log 2)` (``,
L1868–1870). -/
def exOther2NegPhi (ξ : ℝ) : ℝ :=
  1 - Real.exp ξ / 2

theorem exOther2NegPhi_def : exOther2NegPhi = fun ξ ↦ 1 - Real.exp ξ / 2 := by rfl

@[simp, grind =]
theorem exOther2NegPhi_apply (ξ : ℝ) : exOther2NegPhi ξ = 1 - Real.exp ξ / 2 := by rfl

/-- Infinite one-sided derivatives `D^± g(γ) = +∞` (`\eqref{D-g}`, L1860) and failure of `(2.1)`
for `exOther2Negg σ γ`. -/
theorem exOther2Neg_dini_eq_top_and_not_sublinear {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (slope (exOther2Negg σ γ) γ) (𝓝[>] γ) atTop ∧
      Tendsto (slope (exOther2Negg σ γ) γ) (𝓝[<] γ) atTop ∧
      Real.upperRightDini (exOther2Negg σ γ) γ = ⊤ ∧
      ¬ IsSublinearAtGamma (exOther2Negg σ γ) γ := by
  have hδ : 0 < (1 - γ) / 2 := half_pos (sub_pos.mpr hγ.2)
  refine slope_atTop_and_not_sublinear hδ hσ hδ
    (by simp [exOther2Negg_apply, signedRpow_apply]) (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · have h1φ : (1 - γ) / 2 ≤ 1 - φ := by linarith [hφ.2, hγ.2]
    rw [exOther2Negg_apply, signedRpow_eq_ite hσ.1, ite_eq_left (sub_nonpos.mpr hφ.2.le), neg_sub]
    have hm := mul_le_mul_of_nonneg_left h1φ (Real.rpow_nonneg (sub_pos.mpr hφ.2).le σ)
    linarith
  · have h1φ : (1 - γ) / 2 ≤ 1 - φ := by linarith [hφ.2]
    rw [exOther2Negg_apply, signedRpow_eq_ite hσ.1,
      ite_eq_right (not_le.mpr (sub_pos.mpr hφ.1))]
    have hm := mul_le_mul_of_nonneg_left h1φ (Real.rpow_nonneg (sub_pos.mpr hφ.1).le σ)
    linarith

/-- On `(0, 1)`, `exOther2Negz` is positive and solves `z' = h - D g / z` (``,
L1863–1864). -/
theorem exOther2Neg_z_solves_ode (σ γ : ℝ) :
    ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < exOther2Negz φ ∧
      HasDerivAt exOther2Negz
        (exOther2Negh σ γ φ - exOther2NegD φ * exOther2Negg σ γ φ / exOther2Negz φ) φ := by
  intro φ hφ
  refine ⟨mul_pos hφ.1 (sub_pos.mpr hφ.2), ?_⟩
  have hd : HasDerivAt exOther2Negz (1 - 2 * φ) φ := by
    rw [exOther2Negz_def]
    exact ((hasDerivAt_id' φ).mul ((hasDerivAt_id' φ).const_sub 1)).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  simp only [exOther2Negh_apply, exOther2NegD_apply, exOther2Negg_apply, exOther2Negz_apply]
  have h1 : φ ≠ 0 := hφ.1.ne'
  have h2 : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  field_simp [h1, h2]; ring

/-- Explicit strict semi-wavefront `exOther2NegPhi` on `(-∞, log 2)` at speed `c = 0` with
`exOther2NegPhi 0 = 1 / 2` and strictly negative derivative `-(1 - γ) < 0` at its `γ`-crossing
`log (2 (1 - γ))` (``, L1865–1870). -/
theorem exOther2Neg_isSemiWavefrontFromOne {σ γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    let ξ_γ := Real.log (2 * (1 - γ))
    IsSemiWavefrontFromOne (exOther2Negf σ γ) exOther2NegD (exOther2Negg σ γ)
      (Real.log 2) 0 exOther2NegPhi ∧
    StrictAntiOn exOther2NegPhi (Iio (Real.log 2)) ∧
    exOther2NegPhi 0 = 1 / 2 ∧
    Tendsto exOther2NegPhi (𝓝[<] (Real.log 2)) (𝓝 0) ∧
    ξ_γ < Real.log 2 ∧
    exOther2NegPhi ξ_γ = γ ∧
    deriv exOther2NegPhi ξ_γ = -(1 - γ) ∧
    deriv exOther2NegPhi ξ_γ < 0 := by
  intro ξ_γ
  have hh_c : Continuous (exOther2Negh σ γ) := by
    rw [exOther2Negh_def]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
      ((signedRpow_continuous hσ.1).comp (continuous_id.sub continuous_const))
  obtain ⟨hf_flux_raw, hf_dw⟩ := isConvectionFlux_of_integral hh_c.continuousOn
  have hf_flux : IsConvectionFlux (exOther2Negf σ γ) := by rwa [exOther2Negf_def]
  have hD_c : Continuous exOther2NegD := by rw [exOther2NegD_def]; exact continuous_id.neg
  have hg_c : Continuous (exOther2Negg σ γ) := by
    rw [exOther2Negg_def]
    exact ((signedRpow_continuous hσ.1).comp (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)
  have hz_c : Continuous exOther2Negz := by
    rw [exOther2Negz_def]; exact continuous_id.mul (continuous_const.sub continuous_id)
  have hφ_d : ∀ ξ : ℝ, HasDerivAt exOther2NegPhi (-Real.exp ξ / 2) ξ := fun ξ ↦ by
    rw [exOther2NegPhi_def]
    exact (((Real.hasDerivAt_exp ξ).div_const 2).const_sub 1).congr_deriv (by ring)
  have hφ_oo : ∀ ξ ∈ Iio (Real.log 2), exOther2NegPhi ξ ∈ Ioo (0 : ℝ) 1 := fun ξ hξ ↦ by
    have hexp_lt : Real.exp ξ < 2 :=
      (Real.exp_lt_exp.mpr hξ).trans_eq (Real.exp_log zero_lt_two)
    rw [exOther2NegPhi_apply]
    exact ⟨by linarith, by linarith [Real.exp_pos ξ]⟩
  have hcls : IsClassicalTWOn (exOther2Negf σ γ) exOther2NegD (exOther2Negg σ γ)
      (Iio (Real.log 2)) 0 exOther2NegPhi :=
    isClassicalTWOn_of_z_branch hf_flux hD_c.continuousOn hg_c.continuousOn hz_c.continuousOn
      isOpen_Iio hφ_oo
      (fun ξ hξ ↦ neg_ne_zero.mpr (hφ_oo ξ hξ).1.ne')
      (fun ξ hξ ↦ (exOther2Neg_z_solves_ode σ γ _ (hφ_oo ξ hξ)).1.ne')
      (fun ξ hξ ↦ (hφ_d ξ).congr_deriv (by
        rw [exOther2Negz_apply, exOther2NegD_apply, div_neg,
          mul_div_cancel_left₀ _ (hφ_oo ξ hξ).1.ne', exOther2NegPhi_apply]
        ring))
      (fun u hu _ ↦ by
        rw [exOther2Negf_def, hf_dw u (Ioo_subset_Icc_self hu), sub_zero]
        exact (exOther2Neg_z_solves_ode σ γ u hu).2)
  have hsanti : StrictAnti exOther2NegPhi := strictAnti_of_deriv_neg fun ξ ↦ by
    rw [(hφ_d ξ).deriv]; linarith [Real.exp_pos ξ]
  have hbot : Tendsto exOther2NegPhi atBot (𝓝 1) := by
    rw [exOther2NegPhi_def]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.div_const 2)
  have hφ_c : Continuous exOther2NegPhi := by
    rw [exOther2NegPhi_def]; exact continuous_const.sub (Real.continuous_exp.div_const 2)
  have hlim0 : Tendsto exOther2NegPhi (𝓝[<] (Real.log 2)) (𝓝 0) := by
    have hval : exOther2NegPhi (Real.log 2) = 0 := by
      rw [exOther2NegPhi_apply, Real.exp_log zero_lt_two]; ring
    exact hval ▸ (hφ_c.tendsto (Real.log 2)).mono_left nhdsWithin_le_nhds
  have hpos_arg : 0 < 2 * (1 - γ) := by linarith [hγ.2]
  have hξ_lt : ξ_γ < Real.log 2 :=
    Real.log_lt_log hpos_arg (by linarith [hγ.1])
  have hφ_ξ : exOther2NegPhi ξ_γ = γ := by
    dsimp [ξ_γ]; rw [exOther2NegPhi_apply, Real.exp_log hpos_arg]; ring
  have hd_ξ : deriv exOther2NegPhi ξ_γ = -(1 - γ) := by
    rw [(hφ_d ξ_γ).deriv]; dsimp [ξ_γ]; rw [Real.exp_log hpos_arg]; ring
  have hnonconst : ∃ a ∈ Iio (Real.log 2), ∃ b ∈ Iio (Real.log 2),
      exOther2NegPhi a ≠ exOther2NegPhi b :=
    ⟨ξ_γ - 1, mem_Iio.mpr (by linarith [hξ_lt]), ξ_γ, hξ_lt,
      (hsanti (by linarith : ξ_γ - 1 < ξ_γ)).ne'⟩
  exact ⟨⟨hcls.1, Or.inl (hsanti.antitone.antitoneOn _), hnonconst, hbot⟩,
    hsanti.strictAntiOn _, by rw [exOther2NegPhi_apply, Real.exp_zero]; norm_num,
    hlim0, hξ_lt, hφ_ξ, hd_ξ, by rw [hd_ξ]; linarith [hγ.2]⟩

/-- Matching constant `τ = (γ - α)^σ (1 - α) / α` for the global Example 6.3 (`L1871`). -/
def exOther2GlobalTau (σ α γ : ℝ) : ℝ :=
  (γ - α) ^ σ * (1 - α) / α

@[simp, grind =]
theorem exOther2GlobalTau_apply (σ α γ : ℝ) :
    exOther2GlobalTau σ α γ = (γ - α) ^ σ * (1 - α) / α := by rfl

/-- Matching constant `λ = (1 - α) / α` for the global Example 6.3 (`L1871`). -/
def exOther2GlobalLam (α : ℝ) : ℝ :=
  (1 - α) / α

@[simp, grind =]
theorem exOther2GlobalLam_apply (α : ℝ) :
    exOther2GlobalLam α = (1 - α) / α := by rfl

/-- Global bistable reaction `g` on `[0, 1]` for Example 6.3 (``, L1871). -/
def exOther2Globalg (σ α γ φ : ℝ) : ℝ :=
  if φ ≤ α then -exOther2GlobalTau σ α γ * φ
  else signedRpow σ (φ - γ) * (1 - φ)

theorem exOther2Globalg_def (σ α γ : ℝ) :
    exOther2Globalg σ α γ = fun φ ↦
      if φ ≤ α then -exOther2GlobalTau σ α γ * φ else signedRpow σ (φ - γ) * (1 - φ) := by rfl

@[simp, grind =]
theorem exOther2Globalg_apply (σ α γ φ : ℝ) :
    exOther2Globalg σ α γ φ =
      if φ ≤ α then -exOther2GlobalTau σ α γ * φ else signedRpow σ (φ - γ) * (1 - φ) := by rfl

/-- Global continuous convection derivative `h` on `[0, 1]` for Example 6.3 (``,
L1871). -/
def exOther2Globalh (σ α γ φ : ℝ) : ℝ :=
  if φ ≤ α then
    exOther2GlobalLam α * (2 * φ - α) - exOther2GlobalTau σ α γ * (φ - α) / exOther2GlobalLam α
  else (1 + α - 2 * φ) - (φ - α) * signedRpow σ (φ - γ)

theorem exOther2Globalh_def (σ α γ : ℝ) :
    exOther2Globalh σ α γ = fun φ ↦
      if φ ≤ α then
        exOther2GlobalLam α * (2 * φ - α) -
          exOther2GlobalTau σ α γ * (φ - α) / exOther2GlobalLam α
      else (1 + α - 2 * φ) - (φ - α) * signedRpow σ (φ - γ) := by rfl

@[simp, grind =]
theorem exOther2Globalh_apply (σ α γ φ : ℝ) :
    exOther2Globalh σ α γ φ =
      if φ ≤ α then
        exOther2GlobalLam α * (2 * φ - α) -
          exOther2GlobalTau σ α γ * (φ - α) / exOther2GlobalLam α
      else (1 + α - 2 * φ) - (φ - α) * signedRpow σ (φ - γ) := by rfl

/-- Global convection flux primitive `f(φ) = ∫₀^φ exOther2Globalh σ α γ s ds`. -/
def exOther2Globalf (σ α γ φ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..φ, exOther2Globalh σ α γ s

theorem exOther2Globalf_def (σ α γ : ℝ) :
    exOther2Globalf σ α γ = fun φ ↦ ∫ s in (0 : ℝ)..φ, exOther2Globalh σ α γ s := by rfl

@[simp, grind =]
theorem exOther2Globalf_apply (σ α γ φ : ℝ) :
    exOther2Globalf σ α γ φ = ∫ s in (0 : ℝ)..φ, exOther2Globalh σ α γ s := by rfl

/-- Global reduced flux profile `z` on `[0, 1]` with `z(γ) = (γ - α)(1 - γ) > 0` for Example 6.3
(``, L1871). -/
def exOther2Globalz (α φ : ℝ) : ℝ :=
  if φ ≤ α then exOther2GlobalLam α * φ * (φ - α) else (φ - α) * (1 - φ)

theorem exOther2Globalz_def (α : ℝ) :
    exOther2Globalz α = fun φ ↦
      if φ ≤ α then exOther2GlobalLam α * φ * (φ - α) else (φ - α) * (1 - φ) := by rfl

@[simp, grind =]
theorem exOther2Globalz_apply (α φ : ℝ) :
    exOther2Globalz α φ =
      if φ ≤ α then exOther2GlobalLam α * φ * (φ - α) else (φ - α) * (1 - φ) := by rfl

private lemma exOther2Globalh_continuous {σ α γ : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    Continuous (exOther2Globalh σ α γ) := by
  rw [exOther2Globalh_def]
  refine Continuous.if_le
    ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))
    ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      ((continuous_id.sub continuous_const).mul
        ((signedRpow_continuous hσ).comp (continuous_id.sub continuous_const))))
    continuous_id continuous_const fun φ hφ ↦ ?_
  subst hφ
  rw [sub_self, mul_zero, zero_div, sub_zero, zero_mul, sub_zero,
    show 2 * φ - φ = φ by ring, show 1 + φ - 2 * φ = 1 - φ by ring, exOther2GlobalLam_apply]
  field_simp [hα.ne']

private lemma exOther2Globalg_continuous {σ α γ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hαγ : α < γ) :
    Continuous (exOther2Globalg σ α γ) := by
  rw [exOther2Globalg_def]
  refine Continuous.if_le (continuous_const.mul continuous_id)
    (((signedRpow_continuous hσ).comp (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id))
    continuous_id continuous_const fun φ hφ ↦ ?_
  subst hφ
  rw [signedRpow_eq_ite hσ, ite_eq_left (sub_nonpos.mpr hαγ.le), neg_sub, exOther2GlobalTau_apply]
  field_simp [hα.ne']

/-- Standing system assumptions `(f)`, `(D)`, `(g)` hold for the global Example 6.3 system
(`0 < α < γ < 1`, `σ ∈ (0, 1)`). -/
theorem exOther2Global_isSignChangingBistableSystem {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsSignChangingBistableSystem (exOther2Globalf σ α γ) (exQuadDegD α)
      (exOther2Globalg σ α γ) α γ := by
  have hh_c : ContinuousOn (exOther2Globalh σ α γ) (Icc 0 1) :=
    (exOther2Globalh_continuous (γ := γ) hσ.1 hα.1).continuousOn
  have hg_c : ContinuousOn (exOther2Globalg σ α γ) (Icc 0 1) :=
    (exOther2Globalg_continuous hσ.1 hα.1 hαγ).continuousOn
  have htau_pos : 0 < exOther2GlobalTau σ α γ := by
    rw [exOther2GlobalTau_apply]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hαγ) _) (sub_pos.mpr hα.2)) hα.1
  refine ⟨exOther2Globalf_def σ α γ ▸ (isConvectionFlux_of_integral hh_c).1,
    exQuadDegD_isSignChangingDiffusivity hα,
    isBistableReaction_iff.mpr ⟨hγ, hg_c, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
      by simp [exOther2Globalg_apply, hα.1.le],
      by simp [exOther2Globalg_apply, not_le.mpr hαγ, signedRpow_apply],
      by simp [exOther2Globalg_apply, not_le.mpr hα.2]⟩⟩
  · simp only [exOther2Globalg_apply]
    split_ifs with hle
    · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr htau_pos) hφ.1
    · exact mul_neg_of_neg_of_pos (signedRpow_neg_of_neg (sub_neg.mpr hφ.2))
        (sub_pos.mpr (hφ.2.trans hγ.2))
  · simp only [exOther2Globalg_apply, not_le.mpr (hαγ.trans hφ.1), ↓reduceIte]
    exact mul_pos (signedRpow_pos_of_pos (sub_pos.mpr hφ.1)) (sub_pos.mpr hφ.2)

/-- Infinite one-sided derivatives `D^± g(γ) = +∞` and failure of `(2.1)` for
`exOther2Globalg σ α γ`. -/
theorem exOther2Global_not_isSublinearAtGamma {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    Tendsto (slope (exOther2Globalg σ α γ) γ) (𝓝[>] γ) atTop ∧
      Tendsto (slope (exOther2Globalg σ α γ) γ) (𝓝[<] γ) atTop ∧
      Real.upperRightDini (exOther2Globalg σ α γ) γ = ⊤ ∧
      ¬ IsSublinearAtGamma (exOther2Globalg σ α γ) γ := by
  let δ₀ := min ((γ - α) / 2) ((1 - γ) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr hαγ)) (half_pos (sub_pos.mpr hγ.2))
  have hc : 0 < (1 - γ) / 2 := half_pos (sub_pos.mpr hγ.2)
  refine slope_atTop_and_not_sublinear hc hσ hδ₀
    (by simp [exOther2Globalg_apply, not_le.mpr hαγ, signedRpow_apply])
    (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
  · have hgtα : α < φ := by
      have : δ₀ ≤ (γ - α) / 2 := min_le_left _ _; linarith [hφ.1]
    have h1φ : (1 - γ) / 2 ≤ 1 - φ := by linarith [hφ.2, hγ.2]
    simp only [exOther2Globalg_apply, not_le.mpr hgtα, ↓reduceIte,
      signedRpow_eq_ite hσ.1, ite_eq_left (sub_nonpos.mpr hφ.2.le), neg_sub]
    have hm := mul_le_mul_of_nonneg_left h1φ (Real.rpow_nonneg (sub_pos.mpr hφ.2).le σ)
    linarith
  · have hgtα : α < φ := hαγ.trans hφ.1
    have h1φ : (1 - γ) / 2 ≤ 1 - φ := by
      have : δ₀ ≤ (1 - γ) / 2 := min_le_right _ _; linarith [hφ.2]
    simp only [exOther2Globalg_apply, not_le.mpr hgtα, ↓reduceIte,
      signedRpow_eq_ite hσ.1, ite_eq_right (not_le.mpr (sub_pos.mpr hφ.1))]
    have hm := mul_le_mul_of_nonneg_left h1φ (Real.rpow_nonneg (sub_pos.mpr hφ.1).le σ)
    linarith

/-- `exOther2Globalz α` solves the full first-order reduction `(3.6)` at speed `c = 0` with
`exOther2Globalz α γ = (γ - α)(1 - γ) > 0`. -/
theorem exOther2Global_isFirstOrderRedSol {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (_hγ : γ ∈ Ioo (0 : ℝ) 1) (_hαγ : α < γ) :
    IsFirstOrderRedSol (exOther2Globalf σ α γ) (exQuadDegD α) (exOther2Globalg σ α γ)
      α 0 (exOther2Globalz α) := by
  have hlam_pos : 0 < exOther2GlobalLam α := div_pos (sub_pos.mpr hα.2) hα.1
  have hz_cont : Continuous (exOther2Globalz α) := by
    rw [exOther2Globalz_def]
    exact Continuous.if_le
      ((continuous_const.mul continuous_id).mul (continuous_id.sub continuous_const))
      ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
      continuous_id continuous_const fun φ hφ ↦ by subst hφ; simp
  have hdw := (isConvectionFlux_of_integral
    (exOther2Globalh_continuous (γ := γ) hσ.1 hα.1).continuousOn).2
  refine isFirstOrderRedSol_iff.mpr ⟨hz_cont.continuousOn, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_,
    by simp [exOther2Globalz_apply, hα.1.le], by simp [exOther2Globalz_apply],
    by simp [exOther2Globalz_apply, not_le.mpr hα.2], fun φ hφ ↦ ?_⟩
  · simp only [exOther2Globalz_apply, hφ.2.le, ↓reduceIte]
    exact mul_neg_of_pos_of_neg (mul_pos hlam_pos hφ.1) (sub_neg.mpr hφ.2)
  · simp only [exOther2Globalz_apply, not_le.mpr hφ.1, ↓reduceIte]
    exact mul_pos (sub_pos.mpr hφ.1) (sub_pos.mpr hφ.2)
  · obtain ⟨h01, hneα⟩ := hφ
    rw [exOther2Globalf_def, hdw φ (Ioo_subset_Icc_self h01), sub_zero]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hneα) with hltα | hgtα
    · have hev : exOther2Globalz α =ᶠ[𝓝 φ]
          fun t ↦ exOther2GlobalLam α * t * (t - α) :=
        eventually_of_mem (Iio_mem_nhds hltα) fun t (ht : t < α) ↦ by
          simp [exOther2Globalz_apply, ht.le]
      have hd : HasDerivAt (fun t ↦ exOther2GlobalLam α * t * (t - α))
          (exOther2GlobalLam α * (2 * φ - α)) φ :=
        ((((hasDerivAt_id' φ).const_mul (exOther2GlobalLam α)).mul
          ((hasDerivAt_id' φ).sub_const α)).congr_deriv (by ring))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [exOther2Globalh_apply, exQuadDegD_apply, exOther2Globalg_apply,
        exOther2Globalz_apply, hltα.le, ↓reduceIte]
      have h1 : φ ≠ 0 := h01.1.ne'
      have h2 : φ - α ≠ 0 := (sub_neg.mpr hltα).ne
      field_simp [h1, h2, hlam_pos.ne']; ring
    · have hev : exOther2Globalz α =ᶠ[𝓝 φ] fun t ↦ (t - α) * (1 - t) :=
        eventually_of_mem (Ioi_mem_nhds hgtα) fun t (ht : α < t) ↦ by
          simp [exOther2Globalz_apply, not_le.mpr ht]
      have hd : HasDerivAt (fun t ↦ (t - α) * (1 - t)) (1 + α - 2 * φ) φ :=
        (((hasDerivAt_id' φ).sub_const α).mul ((hasDerivAt_id' φ).const_sub 1)).congr_deriv
          (by ring)
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [exOther2Globalh_apply, exQuadDegD_apply, exOther2Globalg_apply,
        exOther2Globalz_apply, not_le.mpr hgtα, ↓reduceIte]
      have h1 : φ - α ≠ 0 := (sub_pos.mpr hgtα).ne'
      have h2 : 1 - φ ≠ 0 := (sub_pos.mpr h01.2).ne'
      field_simp [h1, h2]; ring

/-- **Global non-plateau wavefront (``, L1871–1873)**: for every `0 < α < γ < 1` and
`σ ∈ (0, 1)`, the system `(exOther2Globalf, exQuadDegD, exOther2Globalg)` violates `(2.1)` and
admits a global wavefront `φ` at speed `c = 0` that crosses `γ` at a unique point `ξ_γ` with
`deriv φ ξ_γ < 0`, forbidding every non-trivial plateau stretching `stretchProfile φ γ ξ_γ δ₁ δ₂`
(`0 ≤ δ₁`, `0 ≤ δ₂`, `0 < δ₁ + δ₂`). -/
theorem exOther2Global_exists_no_plateau_wavefront {σ α γ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hαγ : α < γ) :
    IsSignChangingBistableSystem (exOther2Globalf σ α γ) (exQuadDegD α)
      (exOther2Globalg σ α γ) α γ ∧
    ¬ IsSublinearAtGamma (exOther2Globalg σ α γ) γ ∧
    ∃ φ : ℝ → ℝ,
      IsWavefront (exOther2Globalf σ α γ) (exQuadDegD α) (exOther2Globalg σ α γ) 0 φ ∧
      (∀ ξ : ℝ, exQuadDegD α (φ ξ) ≠ 0 →
        exOther2Globalz α (φ ξ) = exQuadDegD α (φ ξ) * deriv φ ξ) ∧
      (∃! ξ_γ : ℝ, φ ξ_γ = γ) ∧
      ∀ ξ_γ : ℝ, φ ξ_γ = γ →
        deriv φ ξ_γ < 0 ∧
        ∀ δ₁ ≥ 0, ∀ δ₂ ≥ 0, 0 < δ₁ + δ₂ →
          ¬ IsWavefront (exOther2Globalf σ α γ) (exQuadDegD α) (exOther2Globalg σ α γ) 0
            (stretchProfile φ γ ξ_γ δ₁ δ₂) := by
  have hs := exOther2Global_isSignChangingBistableSystem hσ hα hγ hαγ
  have hnsub := (exOther2Global_not_isSublinearAtGamma hσ hγ hαγ).2.2.2
  have hz := exOther2Global_isFirstOrderRedSol hσ hα hγ hαγ
  obtain ⟨φ, hwf, hflux⟩ := wavefront_of_firstOrderRedSol_ne hs hαγ.ne hz
  have hzγ_pos : 0 < exOther2Globalz α γ := by
    simp only [exOther2Globalz_apply, not_le.mpr hαγ, ↓reduceIte]
    exact mul_pos (sub_pos.mpr hαγ) (sub_pos.mpr hγ.2)
  obtain ⟨hexu, hsl⟩ :=
    existsUnique_eq_gamma_and_deriv_eq_div_neg_of_redSol_pos hs hαγ hwf hflux hzγ_pos
  refine ⟨hs, hnsub, φ, hwf, hflux, hexu, fun ξ_γ hξ_γ ↦ ⟨(hsl ξ_γ hξ_γ).2, ?_⟩⟩
  intro δ₁ hδ₁ δ₂ hδ₂ hpos hwf_s
  let ψ := stretchProfile φ γ ξ_γ δ₁ δ₂
  obtain ⟨w, _, hw_flux, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hwf_s
  let m := ((ξ_γ - δ₁) + (ξ_γ + δ₂)) / 2
  have hm : m ∈ Ioo (ξ_γ - δ₁) (ξ_γ + δ₂) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hev_m : ψ =ᶠ[𝓝 m] fun _ ↦ γ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun t ht ↦
      stretchProfile_of_mem_Icc ht.1.le ht.2.le
  have hψ_m : ψ m = γ := stretchProfile_of_mem_Icc hm.1.le hm.2.le
  have hd_m : deriv ψ m = 0 := by rw [hev_m.deriv_eq, deriv_const]
  have hw0 : w γ = 0 :=
    (redSol_apply_gamma_eq_zero_iff_exists_deriv_eq_zero hs hαγ hwf_s hw_flux).mpr ⟨m, hψ_m, hd_m⟩
  have hψ_left : ψ (ξ_γ - δ₁) = γ := stretchProfile_of_mem_Icc le_rfl (by linarith)
  have hd_ψ0 : HasDerivAt ψ 0 (ξ_γ - δ₁) := by
    simpa [hw0, zero_div] using wavefront_hasDerivAt_at_gamma_of_lt hs hαγ hwf_s hw_flux hψ_left
  have hd_φ := ((hsl ξ_γ hξ_γ).1).comp_of_eq (ξ_γ - δ₁)
    ((hasDerivAt_id' (ξ_γ - δ₁)).add_const δ₁) (sub_add_cancel ξ_γ δ₁).symm
  simp only [mul_one] at hd_φ
  have hsl_0 : Tendsto (slope ψ (ξ_γ - δ₁)) (𝓝[<] (ξ_γ - δ₁)) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_ψ0).mono_left
      (nhdsWithin_mono _ fun _ h ↦ (mem_Iio.mp h).ne)
  have hsl_neg : Tendsto (slope ψ (ξ_γ - δ₁)) (𝓝[<] (ξ_γ - δ₁))
      (𝓝 (exOther2Globalz α γ / exQuadDegD α γ)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_φ).mono_left
      (nhdsWithin_mono _ fun _ h ↦ (mem_Iio.mp h).ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < ξ_γ - δ₁)
    rw [slope_def_field, slope_def_field]
    dsimp only [Function.comp_apply]
    rw [sub_add_cancel, hξ_γ, hψ_left, show ψ ξ = φ (ξ + δ₁) from stretchProfile_of_lt hξ]
  have heq0 := tendsto_nhds_unique hsl_neg hsl_0
  rw [← (hsl ξ_γ hξ_γ).1.deriv] at heq0
  exact (hsl ξ_γ hξ_γ).2.ne heq0

end NonPlateauExample

end Papers.arxiv_2107_10530

end
