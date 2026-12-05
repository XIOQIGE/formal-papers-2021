/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WolffDenjoy
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Classical Julia Theory and the Julia–Wolff–Carathéodory Theorem

This module develops the classical boundary dilation theory for holomorphic self-maps of the open
unit disc `Metric.ball (0 : ℂ) 1`, including horocycle geometry, the boundary dilation coefficient
`boundaryDilation`, the liminf characterization, lower-bound and rotation rigidity, extended
nontangential limits into `OnePoint ℂ`, Julia's lemma with equality rigidity, radial limit formulas,
and the full Julia–Wolff–Carathéodory theorem.

## Main declarations

- **Horocycles**: `horocycleRegion_eq_euclidean_ball`.
- **Boundary dilation coefficient**: `boundaryDilationPair`, `boundaryDilation`,
  `boundaryDilationVal`, congruence and positivity lemmas, `coe_boundaryDilationVal_of_lt_top`,
  `mapsTo_horocycleRegion_of_boundaryDilationPair_eq`, `eq_of_boundaryDilationPair_lt_top`,
  `boundaryDilation_eq_lowerDilationLim`, `boundaryDilation_eq_liminf`.
- **Lower bound and rotation rigidity**: `dilation_lower_bound_pos`, `le_dilation_quotient`,
  `le_boundaryDilation`, `boundaryDilation_pos`, `le_boundaryDilationVal`,
  `boundaryDilationVal_pos`, `dilation_quotient_eq_at_one_iff_forall`,
  `dilation_quotient_eq_iff_rotation`, `forall_dilation_quotient_eq_iff_rotation`.
- **Stolz regions and extended nontangential limits**: `stolzRegion_eq_empty_of_le_one`,
  `stolzRegion_nonempty_of_one_lt`, `HasExtendedNontangentialLimit`,
  `hasExtendedNontangentialLimit_coe_iff`, `hasExtendedNontangentialLimit_infty_iff_norm_atTop`,
  `nontangentialVal`, `nontangentialVal_eq_of_hasNontangentialLimit`, `nontangentialVal_congr`,
  `hasNontangentialLimit_nontangentialVal`.
- **Julia's lemma and equality rigidity**: `existsUnique_boundaryDilationPair_lt_top`,
  `eq_nontangentialVal_of_boundaryDilationPair_lt_top`, `julia_lemma_existsUnique`,
  `julia_ineq_nontangentialVal`, `julia_horocycle_mapsTo`, `boundaryDilation_lt_top_of_bijOn`,
  `boundaryDilationVal_of_unitDiscStandardAutomorphism`, `julia_eq_forall_of_bijOn`,
  `julia_eq_at_one_iff_forall`, `julia_eq_iff_bijOn`.
- **Radial limits**: `tendsto_radial_dilation_eq_boundaryDilation`,
  `tendsto_radial_sq_dilation_eq_boundaryDilation`,
  `tendsto_radial_dilation_eq_boundaryDilationVal`,
  `tendsto_radial_sq_dilation_eq_boundaryDilationVal`.
- **Julia–Wolff–Carathéodory theorem**: `julia_wolff_caratheodory_of_lt_top`,
  `julia_wolff_caratheodory_of_eq_top`,
  `julia_wolff_caratheodory_of_hasNontangentialLimit_div`.

## Source correspondence

Corresponds to the classical Julia theory preliminaries of Marco Abate,
*Multipoint Julia theorems* (`main.tex`):
- `\label{def:I.2.1.horo}`, `\label{eq:I.2.1.horo}`: `horocycleRegion_eq_euclidean_ball`.
- `\label{def:I.2.bdc}`, `\label{eq:I.2.unouno}`, `\label{eq:I.2.ora}`:
  `boundaryDilationPair`, `boundaryDilation`, `boundaryDilationVal`.
- `\label{rem:I.2.bdc}`: `mapsTo_horocycleRegion_of_boundaryDilationPair_eq`,
  `eq_of_boundaryDilationPair_lt_top`.
- `\label{th:I.2.sei}`: `boundaryDilation_eq_lowerDilationLim`, `boundaryDilation_eq_liminf`.
- `\label{th:I.2.quattro}`, `\label{eq:I.2.bassob}`, `\label{eq:I.2.basso}`:
  `le_dilation_quotient`, `le_boundaryDilation`, `dilation_quotient_eq_at_one_iff_forall`,
  `dilation_quotient_eq_iff_rotation`.
- `\label{def:I.2.Stolz}`, `\label{def:I.2.ntlimit}`: `stolzRegion_eq_empty_of_le_one`,
  `stolzRegion_nonempty_of_one_lt`, `HasExtendedNontangentialLimit`, `nontangentialVal`.
- `\label{th:0.cinque}`, `\label{eq:0.J}`, `\label{th:I.2.cinque}`, `\label{eq:I.2.nove}`,
  `\label{eq:I.2.anche}`: `existsUnique_boundaryDilationPair_lt_top`, `julia_lemma_existsUnique`,
  `julia_ineq_nontangentialVal`, `julia_horocycle_mapsTo`, `boundaryDilation_lt_top_of_bijOn`,
  `julia_eq_at_one_iff_forall`, `julia_eq_iff_bijOn`.
- `\label{th:1.bdc2}`: `tendsto_radial_dilation_eq_boundaryDilation`,
  `tendsto_radial_sq_dilation_eq_boundaryDilation`.
- `\label{th:I.2.dieci}`, `\label{eq:I.2.JC}`, `\label{eq:I.2.JCdue}`:
  `julia_wolff_caratheodory_of_lt_top`, `julia_wolff_caratheodory_of_eq_top`,
  `julia_wolff_caratheodory_of_hasNontangentialLimit_div`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set Topology
open scoped ComplexConjugate OnePoint

/-! ### Section 1: Horocycles -/

section Horocycles

/-- On the open unit disc, `Complex.horocycleRegion σ R` (`R > 0`, `σ ∈ sphere 0 1`) equals
the open Euclidean ball tangent internally to the unit circle at `σ` of radius `R / (R + 1)`. -/
theorem horocycleRegion_eq_euclidean_ball {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    {R : ℝ} (hR : 0 < R) :
    Complex.horocycleRegion σ R =
      ball (((1 - R / (R + 1) : ℝ) : ℂ) * σ) (R / (R + 1)) := by
  have hr0 : 0 < R / (R + 1) := div_pos hR (by linarith)
  have hr1 : R / (R + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hreq : (R / (R + 1)) / (1 - R / (R + 1)) = R := by
    field_simp [(by linarith : R + 1 ≠ 0)]
    ring
  conv_lhs => rw [← hreq]
  exact (Complex.ball_tangent_eq_horocycleRegion (mem_sphere_zero_iff_norm.mp hσ) hr0 hr1).symm

end Horocycles

/-! ### Section 2: Boundary Dilation Coefficient -/

section BoundaryDilation

private lemma sub_ne_zero_of_sphere_of_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : σ - z ≠ 0 := by
  intro h
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hσ1 : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  rw [sub_eq_zero.mp h] at hσ1
  linarith

private lemma horocycleRatio_pos_of_sphere_of_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) :=
  div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))

/-- Pairwise boundary dilation coefficient of `f : ℂ → ℂ` from `σ` to `τ`, defined as the
supremum over `z ∈ ball 0 1` of `(‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2)) / (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))`
in `EReal`. -/
noncomputable def boundaryDilationPair (f : ℂ → ℂ) (σ τ : ℂ) : EReal :=
  sSup ((fun z : ℂ ↦
    (((‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2)) / (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) : ℝ) : EReal)) ''
      ball (0 : ℂ) 1)

/-- Defining formula for `boundaryDilationPair`. -/
theorem boundaryDilationPair_def (f : ℂ → ℂ) (σ τ : ℂ) :
    boundaryDilationPair f σ τ =
      sSup ((fun z : ℂ ↦
        (((‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2)) /
          (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) : ℝ) : EReal)) ''
          ball (0 : ℂ) 1) := by
  rfl

/-- Boundary dilation coefficient of `f : ℂ → ℂ` at `σ`, defined as the infimum of
`boundaryDilationPair f σ τ` as `τ` ranges over `sphere 0 1`. -/
noncomputable def boundaryDilation (f : ℂ → ℂ) (σ : ℂ) : EReal :=
  sInf ((fun τ : ℂ ↦ boundaryDilationPair f σ τ) '' sphere (0 : ℂ) 1)

/-- Defining formula for `boundaryDilation`. -/
theorem boundaryDilation_def (f : ℂ → ℂ) (σ : ℂ) :
    boundaryDilation f σ =
      sInf ((fun τ : ℂ ↦ boundaryDilationPair f σ τ) '' sphere (0 : ℂ) 1) := by
  rfl

/-- Real value `(boundaryDilation f σ).toReal` of the boundary dilation coefficient. -/
noncomputable def boundaryDilationVal (f : ℂ → ℂ) (σ : ℂ) : ℝ :=
  (boundaryDilation f σ).toReal

/-- Defining formula for `boundaryDilationVal`. -/
theorem boundaryDilationVal_def (f : ℂ → ℂ) (σ : ℂ) :
    boundaryDilationVal f σ = (boundaryDilation f σ).toReal := by
  rfl

/-- `boundaryDilationPair f σ τ` depends only on the restriction of `f` to `ball 0 1`. -/
theorem boundaryDilationPair_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    (σ τ : ℂ) : boundaryDilationPair f σ τ = boundaryDilationPair g σ τ := by
  rw [boundaryDilationPair_def, boundaryDilationPair_def]
  congr 1; ext x; simp only [mem_image]
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, by rw [hfg hz]⟩

/-- `boundaryDilation f σ` depends only on the restriction of `f` to `ball 0 1`. -/
theorem boundaryDilation_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) (σ : ℂ) :
    boundaryDilation f σ = boundaryDilation g σ := by
  rw [boundaryDilation_def, boundaryDilation_def]
  congr 1; ext x; simp only [mem_image]
  constructor <;> rintro ⟨τ, hτ, rfl⟩ <;> refine ⟨τ, hτ, ?_⟩
  · exact (boundaryDilationPair_congr hfg σ τ).symm
  · exact boundaryDilationPair_congr hfg σ τ

/-- `boundaryDilationVal f σ` depends only on the restriction of `f` to `ball 0 1`. -/
theorem boundaryDilationVal_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) (σ : ℂ) :
    boundaryDilationVal f σ = boundaryDilationVal g σ := by
  rw [boundaryDilationVal_def, boundaryDilationVal_def, boundaryDilation_congr hfg σ]

/-- For `σ ∈ sphere 0 1`, `boundaryDilationPair f σ τ ≤ (β : EReal)` holds if and only if
the horocyclic inequality with constant `β` holds on `ball 0 1`. -/
theorem boundaryDilationPair_le_coe_iff {f : ℂ → ℂ} {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    {β : ℝ} :
    boundaryDilationPair f σ τ ≤ (β : EReal) ↔
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤ β * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  rw [boundaryDilationPair_def, sSup_le_iff]
  constructor
  · intro h z hz
    exact (div_le_iff₀ (horocycleRatio_pos_of_sphere_of_ball hσ hz)).mp
      (EReal.coe_le_coe_iff.mp (h _ ⟨z, hz, rfl⟩))
  · rintro h _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr
      ((div_le_iff₀ (horocycleRatio_pos_of_sphere_of_ball hσ hz)).mpr (h z hz))

/-- The pairwise boundary dilation coefficient of a self-map of `ball 0 1` is nonnegative. -/
theorem boundaryDilationPair_nonneg {f : ℂ → ℂ} (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (σ τ : ℂ) : (0 : EReal) ≤ boundaryDilationPair f σ τ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0 : 0 < 1 - ‖f 0‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps h0))
  have hquot : 0 ≤ (‖τ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) /
      (‖σ - (0 : ℂ)‖ ^ 2 / (1 - ‖(0 : ℂ)‖ ^ 2)) :=
    div_nonneg (div_nonneg (sq_nonneg _) hf0.le) (div_nonneg (sq_nonneg _) (by norm_num))
  rw [boundaryDilationPair_def]
  exact le_trans (EReal.coe_le_coe_iff.mpr hquot) (le_sSup ⟨0, h0, rfl⟩)

/-- For a self-map `f` of `ball 0 1` and boundary points `σ, τ ∈ sphere 0 1`,
`boundaryDilationPair f σ τ` is strictly positive. -/
theorem boundaryDilationPair_pos {f : ℂ → ℂ} (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) :
    (0 : EReal) < boundaryDilationPair f σ τ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf0 : 0 < 1 - ‖f 0‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps h0))
  have hpos : 0 < (‖τ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) /
      (‖σ - (0 : ℂ)‖ ^ 2 / (1 - ‖(0 : ℂ)‖ ^ 2)) :=
    div_pos (div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps h0))) 2)
      hf0) (horocycleRatio_pos_of_sphere_of_ball hσ h0)
  rw [boundaryDilationPair_def]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hpos) (le_sSup ⟨0, h0, rfl⟩)

/-- The boundary dilation coefficient of a self-map of `ball 0 1` is nonnegative. -/
theorem boundaryDilation_nonneg {f : ℂ → ℂ} (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (σ : ℂ) : (0 : EReal) ≤ boundaryDilation f σ := by
  rw [boundaryDilation_def]
  exact le_sInf fun _ ⟨τ, _, heq⟩ ↦ heq ▸ boundaryDilationPair_nonneg hmaps σ τ

/-- The real-valued boundary dilation coefficient of a self-map of `ball 0 1` is nonnegative. -/
theorem boundaryDilationVal_nonneg {f : ℂ → ℂ} (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (σ : ℂ) : 0 ≤ boundaryDilationVal f σ := by
  rw [boundaryDilationVal_def]
  exact EReal.toReal_nonneg (boundaryDilation_nonneg hmaps σ)

/-- When `0 ≤ boundaryDilation f σ < ⊤`, coercing `boundaryDilationVal f σ` back to `EReal`
recovers `boundaryDilation f σ`. -/
theorem coe_boundaryDilationVal_of_lt_top {f : ℂ → ℂ} {σ : ℂ}
    (hnn : (0 : EReal) ≤ boundaryDilation f σ) (hfin : boundaryDilation f σ < ⊤) :
    (boundaryDilationVal f σ : EReal) = boundaryDilation f σ := by
  rw [boundaryDilationVal_def]
  exact EReal.coe_toReal hfin.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hnn))

/-- For a self-map `f` of `ball 0 1` with `boundaryDilation f σ < ⊤`,
`(boundaryDilationVal f σ : EReal) = boundaryDilation f σ`. -/
theorem coe_boundaryDilationVal_of_mapsTo {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {σ : ℂ}
    (hfin : boundaryDilation f σ < ⊤) :
    (boundaryDilationVal f σ : EReal) = boundaryDilation f σ :=
  coe_boundaryDilationVal_of_lt_top (boundaryDilation_nonneg hmaps σ) hfin

/-- If `boundaryDilationPair f σ τ ≤ β` for `σ, τ ∈ sphere 0 1`, then `f` maps
`Complex.horocycleRegion σ R` into `Complex.horocycleRegion τ (β * R)` for every `R > 0`. -/
theorem mapsTo_horocycleRegion_of_boundaryDilationPair_le {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) {β : ℝ}
    (hβ : boundaryDilationPair f σ τ ≤ (β : EReal)) :
    ∀ R > 0, MapsTo f (Complex.horocycleRegion σ R) (Complex.horocycleRegion τ (β * R)) := by
  have hβ_pos : 0 < β :=
    EReal.coe_lt_coe_iff.mp ((boundaryDilationPair_pos hmaps hσ hτ).trans_le hβ)
  have hineq := (boundaryDilationPair_le_coe_iff hσ).mp hβ
  intro R _ z hz
  rw [Complex.mem_horocycleRegion_iff] at hz ⊢
  exact ⟨hmaps hz.1, (hineq z hz.1).trans_lt (mul_lt_mul_of_pos_left hz.2 hβ_pos)⟩

/-- If `boundaryDilationPair f σ τ = β` for `σ, τ ∈ sphere 0 1`, then `f` maps
`Complex.horocycleRegion σ R` into `Complex.horocycleRegion τ (β * R)` for every `R > 0`. -/
theorem mapsTo_horocycleRegion_of_boundaryDilationPair_eq {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) {β : ℝ}
    (hβ : boundaryDilationPair f σ τ = (β : EReal)) :
    ∀ R > 0, MapsTo f (Complex.horocycleRegion σ R) (Complex.horocycleRegion τ (β * R)) :=
  mapsTo_horocycleRegion_of_boundaryDilationPair_le hmaps hσ hτ hβ.le

private lemma norm_sub_lt_two_mul_of_mem_horocycleRegion {τ w : ℂ}
    (hτ : τ ∈ sphere (0 : ℂ) 1) {S : ℝ} (hw : w ∈ Complex.horocycleRegion τ S) :
    ‖τ - w‖ < 2 * S := by
  rw [Complex.mem_horocycleRegion_iff] at hw
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw.1)
  have hdist_pos : 0 < ‖τ - w‖ := norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ hw.1)
  have hle_diff : 1 - ‖w‖ ≤ ‖τ - w‖ := by
    simpa [mem_sphere_zero_iff_norm.mp hτ] using norm_sub_norm_le τ w
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 2 * ‖τ - w‖ := by nlinarith [mem_ball_zero_iff.mp hw.1]
  have hS_pos : 0 < S := lt_of_le_of_lt (div_nonneg (sq_nonneg _) h1w_pos.le) hw.2
  have hmul := (div_lt_iff₀ h1w_pos).mp hw.2
  nlinarith

/-- For a self-map `f` of `ball 0 1` and `σ ∈ sphere 0 1`, there is at most one point
`τ ∈ sphere 0 1` with `boundaryDilationPair f σ τ < ⊤`. -/
theorem eq_of_boundaryDilationPair_lt_top {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ₁ τ₂ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hτ₁ : τ₁ ∈ sphere (0 : ℂ) 1) (hτ₂ : τ₂ ∈ sphere (0 : ℂ) 1)
    (h₁ : boundaryDilationPair f σ τ₁ < ⊤) (h₂ : boundaryDilationPair f σ τ₂ < ⊤) :
    τ₁ = τ₂ := by
  by_contra hne
  let β₁ : ℝ := (boundaryDilationPair f σ τ₁).toReal
  let β₂ : ℝ := (boundaryDilationPair f σ τ₂).toReal
  have hβ₁_eq : boundaryDilationPair f σ τ₁ = (β₁ : EReal) :=
    (EReal.coe_toReal h₁.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (boundaryDilationPair_nonneg hmaps σ τ₁)))).symm
  have hβ₂_eq : boundaryDilationPair f σ τ₂ = (β₂ : EReal) :=
    (EReal.coe_toReal h₂.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (boundaryDilationPair_nonneg hmaps σ τ₂)))).symm
  let β : ℝ := max β₁ β₂
  have hβ₁_pos : 0 < β₁ := EReal.coe_lt_coe_iff.mp (hβ₁_eq ▸ boundaryDilationPair_pos hmaps hσ hτ₁)
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁_pos (le_max_left _ _)
  let R : ℝ := ‖τ₁ - τ₂‖ / (4 * β)
  have hR_pos : 0 < R := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)
  let z : ℂ := ((1 - R / (R + 1) : ℝ) : ℂ) * σ
  have hz_horo : z ∈ Complex.horocycleRegion σ R := by
    rw [horocycleRegion_eq_euclidean_ball hσ hR_pos]
    exact mem_ball_self (div_pos hR_pos (by linarith))
  have hfz₁ := mapsTo_horocycleRegion_of_boundaryDilationPair_le hmaps hσ hτ₁ (β := β)
    (hβ₁_eq ▸ EReal.coe_le_coe_iff.mpr (le_max_left β₁ β₂)) R hR_pos hz_horo
  have hfz₂ := mapsTo_horocycleRegion_of_boundaryDilationPair_le hmaps hσ hτ₂ (β := β)
    (hβ₂_eq ▸ EReal.coe_le_coe_iff.mpr (le_max_right β₁ β₂)) R hR_pos hz_horo
  have h1 := norm_sub_lt_two_mul_of_mem_horocycleRegion hτ₁ hfz₁
  have h2 := norm_sub_lt_two_mul_of_mem_horocycleRegion hτ₂ hfz₂
  have htri : ‖τ₁ - τ₂‖ ≤ ‖τ₁ - f z‖ + ‖τ₂ - f z‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_le (τ₁ - f z) (τ₂ - f z)
  have h4βR : 4 * β * R = ‖τ₁ - τ₂‖ := by dsimp only [R]; field_simp [hβ_pos.ne']
  linarith

end BoundaryDilation

/-! ### Section 3: Liminf Characterization of `boundaryDilation` -/

section LiminfCharacterization

private lemma norm_ofReal_mul_sphere {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖(r : ℂ) * σ‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mem_sphere_zero_iff_norm.mp hσ, mul_one]

private lemma norm_sub_ofReal_mul_sphere {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr1 : r ≤ 1) :
    ‖σ - (r : ℂ) * σ‖ = 1 - r := by
  rw [show σ - (r : ℂ) * σ = ((1 - r : ℝ) : ℂ) * σ by push_cast; ring]
  exact norm_ofReal_mul_sphere hσ (sub_nonneg.mpr hr1)

private lemma radial_mem_ball {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : (r : ℂ) * σ ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_ofReal_mul_sphere hσ hr0]

private lemma tendsto_radial_within_ball {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * σ) (𝓝[<] (1 : ℝ)) (𝓝[ball (0 : ℂ) 1] σ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((continuous_ofReal.tendsto 1).mul_const σ).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact radial_mem_ball hσ hr.1.le hr.2

private lemma radial_dilation_le_of_julia {f : ℂ → ℂ} {σ τ : ℂ} {β r : ℝ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : ‖τ‖ = 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hf_norm : ‖f ((r : ℂ) * σ)‖ < 1)
    (hj : ‖τ - f ((r : ℂ) * σ)‖ ^ 2 / (1 - ‖f ((r : ℂ) * σ)‖ ^ 2) ≤
      β * (‖σ - (r : ℂ) * σ‖ ^ 2 / (1 - ‖(r : ℂ) * σ‖ ^ 2))) :
    (1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) ≤
      β * ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1fr : 0 < 1 - ‖f ((r : ℂ) * σ)‖ := sub_pos.mpr hf_norm
  have h1pr : 0 < 1 + r := by linarith
  have hmul := (div_le_iff₀ (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hf_norm)).mp hj
  rw [norm_sub_ofReal_mul_sphere hσ hr1.le, norm_ofReal_mul_sphere hσ hr0.le,
    show (1 - r) ^ 2 / (1 - r ^ 2) = (1 - r) / (1 + r) by
      have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
      rw [this]; field_simp [h1r.ne', h1pr.ne']] at hmul
  have hle_diff : (1 - ‖f ((r : ℂ) * σ)‖) ^ 2 ≤ ‖τ - f ((r : ℂ) * σ)‖ ^ 2 := by
    have h1 : 1 - ‖f ((r : ℂ) * σ)‖ ≤ ‖τ - f ((r : ℂ) * σ)‖ := by
      simpa [hτ] using norm_sub_norm_le τ (f ((r : ℂ) * σ))
    exact pow_le_pow_left₀ h1fr.le h1 2
  have hsq : (1 - ‖f ((r : ℂ) * σ)‖) * (1 - ‖f ((r : ℂ) * σ)‖) ≤
      (β * ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) * (1 - r)) *
        (1 - ‖f ((r : ℂ) * σ)‖) := by
    have hfac : 1 - ‖f ((r : ℂ) * σ)‖ ^ 2 =
        (1 - ‖f ((r : ℂ) * σ)‖) * (1 + ‖f ((r : ℂ) * σ)‖) := by ring
    calc (1 - ‖f ((r : ℂ) * σ)‖) * (1 - ‖f ((r : ℂ) * σ)‖)
        = (1 - ‖f ((r : ℂ) * σ)‖) ^ 2 := by ring
      _ ≤ β * ((1 - r) / (1 + r)) * (1 - ‖f ((r : ℂ) * σ)‖ ^ 2) := hle_diff.trans hmul
      _ = (β * ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) * (1 - r)) *
            (1 - ‖f ((r : ℂ) * σ)‖) := by rw [hfac]; ring
  exact (div_le_iff₀ h1r).mpr (le_of_mul_le_mul_right hsq h1fr)

private lemma tendsto_radial_norm_one_of_julia {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1) {β : ℝ}
    (hβ_nn : 0 ≤ β)
    (hj : ∀ z ∈ ball (0 : ℂ) 1,
      ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤ β * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) :
    Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * σ)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hlim_zero : Tendsto (fun r : ℝ ↦ β * ((1 - r) / (1 + r))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ β * ((1 - r) / (1 + r))) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_sq : Tendsto (fun r : ℝ ↦ ‖τ - f ((r : ℂ) * σ)‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hz := radial_mem_ball hσ hr.1.le hr.2
    have h1fr := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
    have hmul := (div_le_iff₀ h1fr).mp (hj ((r : ℂ) * σ) hz)
    rw [norm_sub_ofReal_mul_sphere hσ hr.2.le, norm_ofReal_mul_sphere hσ hr.1.le,
      show (1 - r) ^ 2 / (1 - r ^ 2) = (1 - r) / (1 + r) by
        have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
        rw [this]; field_simp [(sub_pos.mpr hr.2).ne', (by linarith [hr.1] : 1 + r ≠ 0)]] at hmul
    have hnn_rhs : 0 ≤ β * ((1 - r) / (1 + r)) :=
      mul_nonneg hβ_nn (div_nonneg (sub_pos.mpr hr.2).le (by linarith [hr.1]))
    exact hmul.trans (mul_le_of_le_one_right hnn_rhs (by linarith [sq_nonneg ‖f ((r : ℂ) * σ)‖]))
  have hfz : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * σ)) (𝓝[<] (1 : ℝ)) (𝓝 τ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using hnorm_sq.sqrt.congr fun r ↦ Real.sqrt_sq (norm_nonneg _)
  simpa [mem_sphere_zero_iff_norm.mp hτ] using hfz.norm

private lemma tendsto_one_add_norm_radial_div_one_add {f : ℂ → ℂ} {σ : ℂ}
    (hfnorm : Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * σ)‖) (𝓝[<] 1) (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ (1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ) + r) (𝓝[<] 1) (𝓝 2) := by
    simpa [Pi.add_def, one_add_one_eq_two] using
      (((continuous_const.add continuous_id : Continuous (fun r : ℝ ↦ (1 : ℝ) + r)).tendsto
        1).mono_left nhdsWithin_le_nhds)
  have hnum : Tendsto (fun r : ℝ ↦ (1 : ℝ) + ‖f ((r : ℂ) * σ)‖) (𝓝[<] 1) (𝓝 2) := by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hfnorm
  have hdiv := hnum.div h1 (by norm_num)
  rw [div_self (by norm_num)] at hdiv
  exact hdiv.congr fun _ ↦ rfl

/-- For a holomorphic self-map `f` of `ball 0 1` and `σ ∈ sphere 0 1`, `boundaryDilation f σ`
equals `Complex.lowerDilationLim f σ`. -/
theorem boundaryDilation_eq_lowerDilationLim {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation f σ = Complex.lowerDilationLim f σ := by
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  apply le_antisymm
  · by_cases htop : Complex.lowerDilationLim f σ = ⊤
    · rw [htop]; exact le_top
    · have hbot : Complex.lowerDilationLim f σ ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe 0)
        (Complex.pos_lowerDilationLim_of_mapsTo_ball hf hmaps hσ_norm))
      let δ : ℝ := (Complex.lowerDilationLim f σ).toReal
      have hδ : Complex.lowerDilationLim f σ = (δ : EReal) := (EReal.coe_toReal htop hbot).symm
      obtain ⟨_, τ, hτ, hj⟩ := Complex.julia_lemma hf hmaps hσ_norm hδ
      rw [boundaryDilation_def, hδ]
      exact (sInf_le (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hτ))).trans
        ((boundaryDilationPair_le_coe_iff hσ).mpr hj)
  · rw [boundaryDilation_def]
    refine le_sInf ?_
    rintro _ ⟨τ, hτ, rfl⟩
    by_cases htop : boundaryDilationPair f σ τ = ⊤
    · dsimp only; rw [htop]; exact le_top
    · let β : ℝ := (boundaryDilationPair f σ τ).toReal
      have hβ : boundaryDilationPair f σ τ = (β : EReal) :=
        (EReal.coe_toReal htop (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (boundaryDilationPair_nonneg hmaps σ τ)))).symm
      have hβ_nn : 0 ≤ β := EReal.coe_nonneg.mp (hβ ▸ boundaryDilationPair_nonneg hmaps σ τ)
      have hj := (boundaryDilationPair_le_coe_iff hσ).mp hβ.le
      have hupper := (tendsto_one_add_norm_radial_div_one_add
        (tendsto_radial_norm_one_of_julia hmaps hσ hτ hβ_nn hj)).const_mul β
      rw [mul_one] at hupper
      have hle_ev : ∀ᶠ r : ℝ in 𝓝[<] 1,
          (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) : ℝ) : EReal) ≤
            ((β * ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hz := radial_mem_ball hσ hr.1.le hr.2
        exact EReal.coe_le_coe_iff.mpr (radial_dilation_le_of_julia hσ
          (mem_sphere_zero_iff_norm.mp hτ) hr.1 hr.2 (mem_ball_zero_iff.mp (hmaps hz))
          (hj ((r : ℂ) * σ) hz))
      have hlim_le : Complex.lowerDilationLim f σ ≤
          liminf (fun r : ℝ ↦ (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) : ℝ) : EReal))
            (𝓝[<] (1 : ℝ)) := by
        rw [Complex.lowerDilationLim_def]
        have hstep1 :
            liminf (fun z ↦ (((1 - ‖f z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[ball (0 : ℂ) 1] σ) ≤
              liminf (fun r : ℝ ↦
                (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - ‖(r : ℂ) * σ‖) : ℝ) : EReal))
                (𝓝[<] (1 : ℝ)) :=
          liminf_le_liminf_of_le (tendsto_radial_within_ball hσ)
        have hstep2 :
            liminf (fun r : ℝ ↦
                (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - ‖(r : ℂ) * σ‖) : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) ≤
              liminf (fun r : ℝ ↦ (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) : ℝ) : EReal))
                (𝓝[<] (1 : ℝ)) := by
          refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          rw [norm_ofReal_mul_sphere hσ hr.1.le]
        exact hstep1.trans hstep2
      refine hlim_le.trans ((liminf_le_liminf hle_ev).trans (le_of_eq ?_))
      dsimp only
      rw [hβ]
      exact (continuous_coe_real_ereal.tendsto β |>.comp hupper).liminf_eq

/-- Liminf characterization of the boundary dilation coefficient at `σ ∈ sphere 0 1`. -/
theorem boundaryDilation_eq_liminf {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation f σ =
      liminf (fun z ↦ (((1 - ‖f z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[ball (0 : ℂ) 1] σ) := by
  rw [boundaryDilation_eq_lowerDilationLim hf hmaps hσ, Complex.lowerDilationLim_def]

end LiminfCharacterization

/-! ### Section 4: Lower Bound and Rotation Rigidity -/

section LowerBound

/-- For any self-map `f` of `ball 0 1`, `(1 - ‖f 0‖) / (1 + ‖f 0‖) > 0`. -/
theorem dilation_lower_bound_pos {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    0 < (1 - ‖f 0‖) / (1 + ‖f 0‖) := by
  have hf0 : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  exact div_pos (sub_pos.mpr hf0) (by linarith [norm_nonneg (f 0)])

private lemma schwarz_zero_step {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) ≤ (1 - ‖f z‖) / (1 - ‖z‖) := by
  have hbd := Complex.norm_le_div_of_mapsTo_ball hf hmaps hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hden2 : 0 < 1 + ‖z‖ * ‖f 0‖ := by positivity
  have hrew : 1 - (‖z‖ + ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) =
      (1 - ‖f 0‖) * (1 - ‖z‖) / (1 + ‖z‖ * ‖f 0‖) := by
    field_simp [hden2.ne']; ring
  rw [le_div_iff₀ h1z, div_mul_eq_mul_div]
  linarith

/-- Pointwise lower bound on the radial dilation quotient for holomorphic self-maps of
`ball 0 1`. -/
theorem le_dilation_quotient {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ (1 - ‖f z‖) / (1 - ‖z‖) := by
  have hf0_lt : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hstep1 : (1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ (1 - ‖f 0‖) / (1 + ‖z‖ * ‖f 0‖) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hf0_lt.le) (by positivity)
      (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg (f 0)])
  exact hstep1.trans (schwarz_zero_step hf hmaps hz)

/-- Lower bound for `boundaryDilation f σ` in terms of `‖f 0‖`. -/
theorem le_boundaryDilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (((1 - ‖f 0‖) / (1 + ‖f 0‖) : ℝ) : EReal) ≤ boundaryDilation f σ := by
  rw [boundaryDilation_eq_lowerDilationLim hf hmaps hσ]
  exact Complex.le_lowerDilationLim_of_mapsTo_ball hf hmaps (mem_sphere_zero_iff_norm.mp hσ)

/-- Positivity of `boundaryDilation f σ` for holomorphic self-maps of `ball 0 1`. -/
theorem boundaryDilation_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (0 : EReal) < boundaryDilation f σ := by
  rw [boundaryDilation_eq_lowerDilationLim hf hmaps hσ]
  exact Complex.pos_lowerDilationLim_of_mapsTo_ball hf hmaps (mem_sphere_zero_iff_norm.mp hσ)

/-- Real lower bound on `boundaryDilationVal f σ` when `boundaryDilation f σ < ⊤`. -/
theorem le_boundaryDilationVal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    (1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ boundaryDilationVal f σ := by
  rw [← EReal.coe_le_coe_iff, coe_boundaryDilationVal_of_mapsTo hmaps hfin]
  exact le_boundaryDilation hf hmaps hσ

/-- Strict positivity of `boundaryDilationVal f σ` when `boundaryDilation f σ < ⊤`. -/
theorem boundaryDilationVal_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    0 < boundaryDilationVal f σ :=
  lt_of_lt_of_le (dilation_lower_bound_pos hmaps) (le_boundaryDilationVal hf hmaps hσ hfin)

/-- A holomorphic self-map `f` of `ball 0 1` attains `(1 - ‖f z₀‖) / (1 - ‖z₀‖) =
(1 - ‖f 0‖) / (1 + ‖f 0‖)` at some `z₀ ≠ 0` iff `f` is a rotation `z ↦ exp (θ * I) * z`. -/
theorem dilation_quotient_eq_iff_rotation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, z₀ ≠ 0 ∧
        (1 - ‖f z₀‖) / (1 - ‖z₀‖) = (1 - ‖f 0‖) / (1 + ‖f 0‖)) ↔
      ∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (θ * Complex.I) * z := by
  constructor
  · rintro ⟨z₀, hz₀, hz₀_ne, heq⟩
    have h1z : 0 < 1 - ‖z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz₀)
    have hf0_lt : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have hstep := schwarz_zero_step hf hmaps hz₀
    rw [heq] at hstep
    have hfrac : (1 - ‖f 0‖) * (1 + ‖f 0‖) ≤ (1 - ‖f 0‖) * (1 + ‖z₀‖ * ‖f 0‖) :=
      (div_le_div_iff₀ (by positivity) (by linarith [norm_nonneg (f 0)])).mp hstep
    have hf0_zero : ‖f 0‖ = 0 := by
      have h1 : 1 + ‖f 0‖ ≤ 1 + ‖z₀‖ * ‖f 0‖ := by nlinarith [sub_pos.mpr hf0_lt]
      have hle0 : (1 - ‖z₀‖) * ‖f 0‖ ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hle0 h1z) (norm_nonneg _)
    have hf0 : f 0 = 0 := norm_eq_zero.mp hf0_zero
    rw [hf0_zero, sub_zero, add_zero, div_one, div_eq_one_iff_eq h1z.ne'] at heq
    have hnorm_fz₀ : ‖f z₀‖ = ‖z₀‖ := by linarith
    have hdslope : ‖dslope f 0 z₀‖ = 1 / 1 := by
      rw [div_one, dslope_of_ne _ hz₀_ne, slope_def_module, hf0, sub_zero, norm_smul, norm_inv,
        sub_zero, hnorm_fz₀, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]
    have hmaps_cl : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
      rw [hf0]; exact hmaps.mono_right ball_subset_closedBall
    obtain ⟨C, hC, haff⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
      hf hmaps_cl ⟨z₀, hz₀, hdslope⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff C).mp (by simpa using hC)
    exact ⟨θ, fun z hz ↦ by simpa [hf0, mul_comm] using haff hz⟩
  · rintro ⟨θ, hθ⟩
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    refine ⟨1 / 2, hhalf, by norm_num, ?_⟩
    have h0 : f 0 = 0 := by simpa using hθ 0 (mem_ball_self one_pos)
    have hnorm : ‖f (1 / 2)‖ = ‖(1 / 2 : ℂ)‖ := by
      rw [hθ (1 / 2) hhalf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h0, hnorm, norm_zero, sub_zero, add_zero, div_one, div_self]
    norm_num

/-- Equality in the dilation quotient lower bound holds everywhere on `ball 0 1` if and only if
`f` is a rotation `z ↦ exp (θ * I) * z`. -/
theorem forall_dilation_quotient_eq_iff_rotation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (∀ z ∈ ball (0 : ℂ) 1, (1 - ‖f z‖) / (1 - ‖z‖) = (1 - ‖f 0‖) / (1 + ‖f 0‖)) ↔
      ∃ θ : ℝ, ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (θ * Complex.I) * z := by
  constructor
  · intro h
    exact (dilation_quotient_eq_iff_rotation hf hmaps).mp
      ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by norm_num,
        h (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)⟩
  · rintro ⟨θ, hθ⟩ z hz
    have h0 : f 0 = 0 := by simpa using hθ 0 (mem_ball_self one_pos)
    have hnorm : ‖f z‖ = ‖z‖ := by
      rw [hθ z hz, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h0, norm_zero, sub_zero, add_zero, div_one, hnorm,
      div_self (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne']

/-- Equality in the dilation quotient lower bound holds at one nonzero point of `ball 0 1` if and
only if it holds at every point of `ball 0 1`. -/
theorem dilation_quotient_eq_at_one_iff_forall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, z₀ ≠ 0 ∧
        (1 - ‖f z₀‖) / (1 - ‖z₀‖) = (1 - ‖f 0‖) / (1 + ‖f 0‖)) ↔
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖f z‖) / (1 - ‖z‖) = (1 - ‖f 0‖) / (1 + ‖f 0‖) :=
  (dilation_quotient_eq_iff_rotation hf hmaps).trans
    (forall_dilation_quotient_eq_iff_rotation hf hmaps).symm

end LowerBound

/-! ### Section 5: Stolz Regions, Extended Nontangential Limits, and Canonical Boundary Values -/

section ExtendedNontangential

/-- For `τ ∈ sphere 0 1` and `M ≤ 1`, the Stolz region `Complex.stolzRegion τ M` is empty. -/
theorem stolzRegion_eq_empty_of_le_one {τ : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1)
    {M : ℝ} (hM : M ≤ 1) : Complex.stolzRegion τ M = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  rw [Complex.mem_stolzRegion_iff] at hz
  have h1z : 0 ≤ 1 - ‖z‖ := (sub_pos.mpr (mem_ball_zero_iff.mp hz.1)).le
  have hle : 1 - ‖z‖ ≤ ‖τ - z‖ := by
    simpa [mem_sphere_zero_iff_norm.mp hτ] using norm_sub_norm_le τ z
  nlinarith [hz.2]

/-- For `τ ∈ sphere 0 1` and `M > 1`, the Stolz region `Complex.stolzRegion τ M` is nonempty. -/
theorem stolzRegion_nonempty_of_one_lt {τ : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1)
    {M : ℝ} (hM : 1 < M) : (Complex.stolzRegion τ M).Nonempty := by
  refine ⟨0, ?_⟩
  rw [Complex.mem_stolzRegion_iff]
  exact ⟨mem_ball_self one_pos, by simpa [mem_sphere_zero_iff_norm.mp hτ] using hM⟩

/-- A map `f : ℂ → OnePoint ℂ` has extended nontangential limit `c ∈ OnePoint ℂ` at `σ` if
`f z → c` as `z → σ` inside every Stolz region `Complex.stolzRegion σ M` (`M > 1`). -/
def HasExtendedNontangentialLimit (f : ℂ → OnePoint ℂ) (σ : ℂ) (c : OnePoint ℂ) : Prop :=
  ∀ M > 1, Tendsto f (𝓝[Complex.stolzRegion σ M] σ) (𝓝 c)

/-- Defining formula for `HasExtendedNontangentialLimit`. -/
theorem hasExtendedNontangentialLimit_def (f : ℂ → OnePoint ℂ) (σ : ℂ) (c : OnePoint ℂ) :
    HasExtendedNontangentialLimit f σ c ↔
      ∀ M > 1, Tendsto f (𝓝[Complex.stolzRegion σ M] σ) (𝓝 c) := by
  rfl

/-- Characterization of `HasExtendedNontangentialLimit`. -/
@[simp, grind =]
theorem hasExtendedNontangentialLimit_iff {f : ℂ → OnePoint ℂ} {σ : ℂ} {c : OnePoint ℂ} :
    HasExtendedNontangentialLimit f σ c ↔
      ∀ M > 1, Tendsto f (𝓝[Complex.stolzRegion σ M] σ) (𝓝 c) := by
  rfl

/-- For finite limits `L : ℂ`, `HasExtendedNontangentialLimit` into `OnePoint ℂ` agrees with
`Complex.HasNontangentialLimit`. -/
theorem hasExtendedNontangentialLimit_coe_iff {f : ℂ → ℂ} {σ L : ℂ} :
    HasExtendedNontangentialLimit (fun z ↦ (f z : OnePoint ℂ)) σ (L : OnePoint ℂ) ↔
      Complex.HasNontangentialLimit f σ L := by
  simp only [hasExtendedNontangentialLimit_def, Complex.hasNontangentialLimit_def]
  constructor <;> intro h M hM
  · exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.mpr (h M hM)
  · exact (OnePoint.continuous_coe.continuousAt.tendsto.comp (h M hM)).congr fun _ ↦ rfl

/-- For infinite limits `∞ : OnePoint ℂ`, `HasExtendedNontangentialLimit` characterizes
divergence in norm `‖f z‖ → +∞` along every Stolz region `Complex.stolzRegion σ M` (`M > 1`). -/
theorem hasExtendedNontangentialLimit_infty_iff_norm_atTop {f : ℂ → ℂ} {σ : ℂ} :
    HasExtendedNontangentialLimit (fun z ↦ (f z : OnePoint ℂ)) σ ∞ ↔
      ∀ M > 1, Tendsto (fun z ↦ ‖f z‖) (𝓝[Complex.stolzRegion σ M] σ) atTop := by
  simp only [hasExtendedNontangentialLimit_def, tendsto_norm_atTop_iff_cobounded]
  have hcomap : comap ((↑) : ℂ → OnePoint ℂ) (𝓝 ∞) = Bornology.cobounded ℂ := by
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
      Metric.cobounded_eq_cocompact]
  constructor <;> intro h M hM
  · rw [← hcomap, tendsto_comap_iff]; exact h M hM
  · have := h M hM; rwa [← hcomap, tendsto_comap_iff] at this

/-- Canonical choice of the nontangential limit of `f` at `σ`, returning `0` when no finite
nontangential limit exists. -/
noncomputable def nontangentialVal (f : ℂ → ℂ) (σ : ℂ) : ℂ :=
  @dite ℂ (∃ L : ℂ, Complex.HasNontangentialLimit f σ L)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Defining formula for `nontangentialVal`. -/
theorem nontangentialVal_def (f : ℂ → ℂ) (σ : ℂ) :
    nontangentialVal f σ =
      @dite ℂ (∃ L : ℂ, Complex.HasNontangentialLimit f σ L)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  rfl

/-- If `f` has a nontangential limit `L` at `σ ∈ sphere 0 1`, then `nontangentialVal f σ = L`. -/
theorem nontangentialVal_eq_of_hasNontangentialLimit {f : ℂ → ℂ} {σ L : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hlim : Complex.HasNontangentialLimit f σ L) :
    nontangentialVal f σ = L := by
  rw [nontangentialVal_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).unique (mem_sphere_zero_iff_norm.mp hσ) hlim
  · exact absurd ⟨L, hlim⟩ hex

/-- `nontangentialVal f σ` depends only on the restriction of `f` to `ball 0 1`. -/
theorem nontangentialVal_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1)) (σ : ℂ) :
    nontangentialVal f σ = nontangentialVal g σ := by
  have heq : (fun L : ℂ ↦ Complex.HasNontangentialLimit f σ L) =
      (fun L : ℂ ↦ Complex.HasNontangentialLimit g σ L) := by
    funext L
    apply propext
    simp only [Complex.hasNontangentialLimit_def]
    constructor <;> intro h M hM
    · exact (h M hM).congr' (eventually_nhdsWithin_of_forall fun z hz ↦
        hfg (Complex.stolzRegion_subset_ball σ M hz))
    · exact (h M hM).congr' (eventually_nhdsWithin_of_forall fun z hz ↦
        (hfg (Complex.stolzRegion_subset_ball σ M hz)).symm)
  exact congrArg (fun P : ℂ → Prop ↦
    @dite ℂ (∃ L : ℂ, P L) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0))
    heq

/-- When `boundaryDilation f σ < ⊤` for a holomorphic self-map `f` of `ball 0 1` at
`σ ∈ sphere 0 1`, `nontangentialVal f σ` lies on `sphere 0 1`, is the nontangential limit of `f`
at `σ`, and achieves `boundaryDilationPair f σ (nontangentialVal f σ) = boundaryDilation f σ`. -/
theorem hasNontangentialLimit_nontangentialVal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    nontangentialVal f σ ∈ sphere (0 : ℂ) 1 ∧
      Complex.HasNontangentialLimit f σ (nontangentialVal f σ) ∧
      boundaryDilationPair f σ (nontangentialVal f σ) = boundaryDilation f σ := by
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hlim_eq : Complex.lowerDilationLim f σ = (boundaryDilationVal f σ : EReal) := by
    rw [← boundaryDilation_eq_lowerDilationLim hf hmaps hσ,
      coe_boundaryDilationVal_of_mapsTo hmaps hfin]
  obtain ⟨_, τ, hτ_norm, hφ_lim, hang, _, _⟩ :=
    Complex.julia_caratheodory_eq hf hmaps hσ_norm hlim_eq
  have hval : nontangentialVal f σ = τ := nontangentialVal_eq_of_hasNontangentialLimit hσ hφ_lim
  have hj := Complex.julia_lemma_of_hasAngularDerivAt hf hmaps hang
  have hnorm_c : ‖starRingEnd ℂ σ * τ * (boundaryDilationVal f σ : ℂ)‖ =
      boundaryDilationVal f σ := by
    simp [hσ_norm, hτ_norm, Real.norm_of_nonneg (boundaryDilationVal_nonneg hmaps σ)]
  rw [hnorm_c] at hj
  have hpair_le : boundaryDilationPair f σ τ ≤ boundaryDilation f σ := by
    rw [← coe_boundaryDilationVal_of_mapsTo hmaps hfin]
    exact (boundaryDilationPair_le_coe_iff hσ).mpr hj
  have hτ_sph : τ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hτ_norm
  have hle_pair : boundaryDilation f σ ≤ boundaryDilationPair f σ τ := by
    rw [boundaryDilation_def]
    exact sInf_le (mem_image_of_mem _ hτ_sph)
  rw [hval]
  exact ⟨hτ_sph, hφ_lim, le_antisymm hpair_le hle_pair⟩

end ExtendedNontangential

/-! ### Section 6: Classical Julia Lemma and Equality Rigidity -/

section JuliaLemma

/-- For a holomorphic self-map `f` of `ball 0 1` and `σ ∈ sphere 0 1` with
`boundaryDilation f σ < ⊤`, there exists a unique `τ ∈ sphere 0 1` with
`boundaryDilationPair f σ τ < ⊤`. -/
theorem existsUnique_boundaryDilationPair_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    ∃! τ ∈ sphere (0 : ℂ) 1, boundaryDilationPair f σ τ < ⊤ := by
  obtain ⟨hτ, _, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  refine ⟨nontangentialVal f σ, ⟨hτ, heq ▸ hfin⟩, fun τ' ⟨hτ', hfin'⟩ ↦ ?_⟩
  exact eq_of_boundaryDilationPair_lt_top hmaps hσ hτ' hτ hfin' (heq ▸ hfin)

/-- Any `τ ∈ sphere 0 1` with `boundaryDilationPair f σ τ < ⊤` equals `nontangentialVal f σ`. -/
theorem eq_nontangentialVal_of_boundaryDilationPair_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hpair : boundaryDilationPair f σ τ < ⊤) :
    τ = nontangentialVal f σ := by
  have hfin : boundaryDilation f σ < ⊤ := by
    rw [boundaryDilation_def]
    exact (sInf_le (mem_image_of_mem _ hτ)).trans_lt hpair
  obtain ⟨hτ₀, _, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  exact eq_of_boundaryDilationPair_lt_top hmaps hσ hτ hτ₀ hpair (heq ▸ hfin)

/-- Classical Julia lemma: when `boundaryDilation f σ < ⊤` at `σ ∈ sphere 0 1`, there exists
a unique `τ ∈ sphere 0 1` satisfying Julia's horocyclic inequality with constant
`boundaryDilationVal f σ`. -/
theorem julia_lemma_existsUnique {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    ∃! τ ∈ sphere (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤
        boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨hτ, _, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  have hle : boundaryDilationPair f σ (nontangentialVal f σ) ≤
      (boundaryDilationVal f σ : EReal) := by
    rw [heq, coe_boundaryDilationVal_of_mapsTo hmaps hfin]
  refine ⟨nontangentialVal f σ, ⟨hτ, (boundaryDilationPair_le_coe_iff hσ).mp hle⟩, ?_⟩
  rintro τ' ⟨hτ', hj'⟩
  have hpair' : boundaryDilationPair f σ τ' < ⊤ :=
    ((boundaryDilationPair_le_coe_iff hσ).mpr hj').trans_lt
      (EReal.coe_lt_top (boundaryDilationVal f σ))
  exact eq_nontangentialVal_of_boundaryDilationPair_lt_top hf hmaps hσ hτ' hpair'

/-- Julia's horocyclic inequality stated at `τ = nontangentialVal f σ`. -/
theorem julia_ineq_nontangentialVal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) ≤
        boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨_, _, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  refine (boundaryDilationPair_le_coe_iff hσ).mp ?_
  rw [heq, coe_boundaryDilationVal_of_mapsTo hmaps hfin]

/-- Horocycle mapping property in Julia's lemma, stated at `τ = nontangentialVal f σ`. -/
theorem julia_horocycle_mapsTo {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    ∀ R > 0, MapsTo f (Complex.horocycleRegion σ R)
      (Complex.horocycleRegion (nontangentialVal f σ) (boundaryDilationVal f σ * R)) := by
  obtain ⟨hτ, _, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  refine mapsTo_horocycleRegion_of_boundaryDilationPair_le hmaps hσ hτ ?_
  rw [heq, coe_boundaryDilationVal_of_mapsTo hmaps hfin]

private lemma re_add_div_sub_eq_horocycle {u z : ℂ} (hu : ‖u‖ = 1) :
    ((u + z) / (u - z)).re = (1 - ‖z‖ ^ 2) / ‖u - z‖ ^ 2 := by
  rw [div_re, Complex.normSq_eq_norm_sq, ← add_div]; congr 1
  have hu2 := Complex.normSq_apply u; rw [Complex.normSq_eq_norm_sq, hu] at hu2
  have hz2 := Complex.normSq_apply z; rw [Complex.normSq_eq_norm_sq] at hz2
  simp only [add_re, add_im, sub_re, sub_im]; nlinarith

private lemma re_add_div_sub_pos {u z : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((u + z) / (u - z)).re := by
  rw [re_add_div_sub_eq_horocycle (mem_sphere_zero_iff_norm.mp hu)]
  exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hu hz)) 2)

private lemma cayley_injOn_ball {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    InjOn (fun z : ℂ ↦ (u + z) / (u - z)) (ball (0 : ℂ) 1) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
  intro z₁ hz₁ z₂ hz₂ h
  rw [div_eq_div_iff (sub_ne_zero_of_sphere_of_ball hu hz₁)
    (sub_ne_zero_of_sphere_of_ball hu hz₂)] at h
  have h2 : 2 * u * (z₁ - z₂) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hu0))

private lemma cayley_inv_mem_ball {σ ζ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hζ : 0 < ζ.re) :
    ζ + 1 ≠ 0 ∧ σ * ((ζ - 1) / (ζ + 1)) ∈ ball (0 : ℂ) 1 := by
  have hζ1 : ζ + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp only [add_re, one_re, zero_re] at this; linarith
  have hnorm_lt : ‖ζ - 1‖ < ‖ζ + 1‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, add_re, add_im, sub_zero,
      add_zero]
    nlinarith
  refine ⟨hζ1, ?_⟩
  rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hσ, one_mul, norm_div,
    div_lt_one (norm_pos_iff.mpr hζ1)]
  exact hnorm_lt

private lemma julia_eq_at_one_implies_forall_and_bijOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤)
    (hex : ∃ z₀ ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal f σ - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) =
        boundaryDilationVal f σ * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) :
    (∀ z ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
        boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ∧
      BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  set τ : ℂ := nontangentialVal f σ
  set δ : ℝ := boundaryDilationVal f σ
  have hδ_pos : 0 < δ := boundaryDilationVal_pos hf hmaps hσ hfin
  have hj := julia_ineq_nontangentialVal hf hmaps hσ hfin
  obtain ⟨z₀, hz₀, heq₀⟩ := hex
  let F : ℂ → ℂ := fun z ↦ (τ + f z) / (τ - f z) - ((δ⁻¹ : ℝ) : ℂ) * ((σ + z) / (σ - z))
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (((differentiableOn_const _).add hf).div ((differentiableOn_const _).sub hf)
      fun z hz ↦ sub_ne_zero_of_sphere_of_ball hτ (hmaps hz)).sub
      ((differentiableOn_const _).mul (((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id)
        fun z hz ↦ sub_ne_zero_of_sphere_of_ball hσ hz))
  have hF_re_eq : ∀ z ∈ ball (0 : ℂ) 1,
      (F z).re = (1 - ‖f z‖ ^ 2) / ‖τ - f z‖ ^ 2 - δ⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2) := by
    intro z _
    simp only [F, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      re_add_div_sub_eq_horocycle (mem_sphere_zero_iff_norm.mp hτ),
      re_add_div_sub_eq_horocycle (mem_sphere_zero_iff_norm.mp hσ)]
  have hF_re_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (F z).re := fun z hz ↦ by
    rw [hF_re_eq z hz, sub_nonneg]
    have hinv := (inv_le_inv₀ (mul_pos hδ_pos (horocycleRatio_pos_of_sphere_of_ball hσ hz))
      (horocycleRatio_pos_of_sphere_of_ball hτ (hmaps hz))).mpr (hj z hz)
    simpa [inv_div, mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv
  have hF_re_z0 : (F z₀).re = 0 := by
    rw [hF_re_eq z₀ hz₀]
    have hmul := congrArg Inv.inv heq₀
    simp only [inv_div, mul_inv] at hmul
    linarith [hmul]
  have hG_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hF_diff.neg.cexp hz₀ fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Pi.neg_apply, Complex.norm_exp, neg_re,
        hF_re_z0, neg_zero, Real.exp_zero, Real.exp_le_one_iff, neg_nonpos]
      exact hF_re_nn z hz
  have hF_re_zero : ∀ z ∈ ball (0 : ℂ) 1, (F z).re = 0 := fun z hz ↦ by
    have h := hG_eq hz
    simp only [Function.comp_apply, Function.const_apply, Pi.neg_apply, Complex.norm_exp, neg_re,
      hF_re_z0, neg_zero, Real.exp_zero] at h
    linarith [Real.exp_injective (h.trans Real.exp_zero.symm)]
  have hforall_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) = δ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := fun z hz ↦ by
    have hz_re := hF_re_zero z hz
    rw [hF_re_eq z hz, sub_eq_zero] at hz_re
    have hinv := congrArg Inv.inv hz_re
    simp only [inv_div, mul_inv, inv_inv] at hinv
    linarith [hinv]
  refine ⟨hforall_eq, ?_⟩
  obtain ⟨c, hc⟩ := (hF_diff.analyticOnNhd isOpen_ball).eq_const_of_re_eq_const (c₀ := 0)
    hF_re_zero isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
  have hc_re : c.re = 0 := by
    rw [← hc 0 (mem_ball_self one_pos), hF_re_zero 0 (mem_ball_self one_pos)]
  let b : ℝ := c.im
  have hc_eq : c = (b : ℂ) * I := Complex.ext (by simp [hc_re]) (by simp [b])
  have hF_eq : ∀ z ∈ ball (0 : ℂ) 1,
      (τ + f z) / (τ - f z) = ((δ⁻¹ : ℝ) : ℂ) * ((σ + z) / (σ - z)) + (b : ℂ) * I := fun z hz ↦ by
    have hz_c := hc z hz; dsimp only [F] at hz_c; rw [hc_eq] at hz_c; linear_combination hz_c
  let g : ℂ → ℂ := fun w ↦
    let ζ : ℂ := (δ : ℂ) * ((τ + w) / (τ - w) - (b : ℂ) * I)
    σ * ((ζ - 1) / (ζ + 1))
  have hζ_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < ((δ : ℂ) * ((τ + w) / (τ - w) - (b : ℂ) * I)).re := by
    intro w hw
    simp only [mul_re, ofReal_re, ofReal_im, sub_re, I_re, I_im]
    nlinarith [re_add_div_sub_pos hτ hw]
  have hσ0 : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hσ]; norm_num)
  have hδne : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ_pos.ne'
  have hgf : LeftInvOn g f (ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only [g]
    have hζ_eq : (δ : ℂ) * ((τ + f z) / (τ - f z) - (b : ℂ) * I) = (σ + z) / (σ - z) := by
      rw [hF_eq z hz]; simp only [Complex.ofReal_inv]; field_simp [hδne]; ring
    rw [hζ_eq]
    have hsz : σ - z ≠ 0 := sub_ne_zero_of_sphere_of_ball hσ hz
    have hadd_ne : (σ + z) / (σ - z) + 1 ≠ 0 := by
      rw [div_add_one hsz, div_ne_zero_iff]
      exact ⟨by ring_nf; exact mul_ne_zero hσ0 (by norm_num), hsz⟩
    field_simp [hsz, hadd_ne, hσ0]; ring
  have hfg : RightInvOn g f (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hζ1 := (cayley_inv_mem_ball hσ (hζ_re w hw)).1
    have hgw_mem : g w ∈ ball (0 : ℂ) 1 := (cayley_inv_mem_ball hσ (hζ_re w hw)).2
    have hσ_gw : (σ + g w) / (σ - g w) = (δ : ℂ) * ((τ + w) / (τ - w) - (b : ℂ) * I) := by
      dsimp only [g]
      set ζ : ℂ := (δ : ℂ) * ((τ + w) / (τ - w) - (b : ℂ) * I)
      have hden_ne : σ - σ * ((ζ - 1) / (ζ + 1)) ≠ 0 := by
        rw [show σ - σ * ((ζ - 1) / (ζ + 1)) = 2 * σ / (ζ + 1) by field_simp [hζ1]; ring]
        exact div_ne_zero (mul_ne_zero (by norm_num) hσ0) hζ1
      field_simp [hζ1, hden_ne, hσ0]; ring
    have hτ_eq : (τ + f (g w)) / (τ - f (g w)) = (τ + w) / (τ - w) := by
      rw [hF_eq (g w) hgw_mem, hσ_gw]; simp only [Complex.ofReal_inv]; field_simp [hδne]; ring
    exact cayley_injOn_ball hτ (hmaps hgw_mem) hw hτ_eq
  exact InvOn.bijOn ⟨hgf, hfg⟩ hmaps fun w hw ↦ (cayley_inv_mem_ball hσ (hζ_re w hw)).2

/-- Closed-form boundary dilation formula and pointwise Julia equality for every standard disc
automorphism `z ↦ u * (z - a) / (1 - conj a * z)`. -/
theorem boundaryDilationVal_of_unitDiscStandardAutomorphism {f : ℂ → ℂ}
    (u : Circle) (a : Complex.UnitDisc)
    (hf_eq : ∀ z ∈ ball (0 : ℂ) 1,
      f z = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation f σ =
      (((1 - ‖(a : ℂ)‖ ^ 2) / ‖1 - starRingEnd ℂ (a : ℂ) * σ‖ ^ 2 : ℝ) : EReal) ∧
      boundaryDilation f σ < ⊤ ∧
      nontangentialVal f σ =
        (u : ℂ) * ((σ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * σ)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  let g : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
  have hg_diff := TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, ← TauCeti.pseudoHyperbolicExpr_def]
    exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.mp hz) a.norm_lt_one
  have hden_σ : 1 - starRingEnd ℂ (a : ℂ) * σ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_sphere_zero_iff_norm.mp hσ).le a.norm_lt_one
  let τ : ℂ := (u : ℂ) * ((σ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * σ))
  have hτ_sph : τ ∈ sphere (0 : ℂ) 1 := by
    have hdiff_sq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub σ (a : ℂ)
    rw [mem_sphere_zero_iff_norm.mp hσ, one_pow, sub_self, zero_mul, sub_eq_zero] at hdiff_sq
    rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul, norm_div,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdiff_sq.symm,
      div_self (norm_ne_zero_iff.mpr hden_σ)]
  let β : ℝ := (1 - ‖(a : ℂ)‖ ^ 2) / ‖1 - starRingEnd ℂ (a : ℂ) * σ‖ ^ 2
  have hratio_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ‖τ - g z‖ ^ 2 / (1 - ‖g z‖ ^ 2) = β * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := fun z hz ↦ by
    have hden_z : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hz).le a.norm_lt_one
    set D : ℝ := ‖1 - starRingEnd ℂ (a : ℂ) * z‖ ^ 2
    have hD_ne : D ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden_z)
    have h1 : 1 - ‖g z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖(a : ℂ)‖ ^ 2) / D := by
      have hgz_norm : ‖g z‖ ^ 2 = ‖z - (a : ℂ)‖ ^ 2 / D := by
        dsimp only [g, D]; rw [norm_mul, Circle.norm_coe, one_mul, norm_div, div_pow]
      rw [hgz_norm, one_sub_div hD_ne, TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
    have h2 : ‖τ - g z‖ ^ 2 =
        (1 - ‖(a : ℂ)‖ ^ 2) ^ 2 * ‖σ - z‖ ^ 2 / (‖1 - starRingEnd ℂ (a : ℂ) * σ‖ ^ 2 * D) := by
      have hsub : τ - g z = (u : ℂ) * (((1 - starRingEnd ℂ (a : ℂ) * (a : ℂ)) * (σ - z)) /
          ((1 - starRingEnd ℂ (a : ℂ) * σ) * (1 - starRingEnd ℂ (a : ℂ) * z))) := by
        dsimp only [τ, g]
        rw [← mul_sub, TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula _ hden_σ hden_z]
      have hconj_a : 1 - starRingEnd ℂ (a : ℂ) * (a : ℂ) = ((1 - ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; ring
      rw [hsub, hconj_a, norm_mul, Circle.norm_coe, one_mul, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one).le,
        norm_mul, div_pow, mul_pow, mul_pow]
    have ha_ne := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one).ne'
    have hz_ne := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne'
    have hdσ_ne : ‖1 - starRingEnd ℂ (a : ℂ) * σ‖ ≠ 0 := norm_ne_zero_iff.mpr hden_σ
    rw [h1, h2]; dsimp only [β]; field_simp [ha_ne, hz_ne, hdσ_ne, hD_ne]
  have hpair_le : boundaryDilationPair g σ τ ≤ (β : EReal) :=
    (boundaryDilationPair_le_coe_iff hσ).mpr fun z hz ↦ (hratio_eq z hz).le
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpair_ge : (β : EReal) ≤ boundaryDilationPair g σ τ := by
    rw [boundaryDilationPair_def]
    refine le_trans (le_of_eq ?_) (le_sSup ⟨0, h0, rfl⟩)
    dsimp only
    rw [hratio_eq 0 h0, mul_div_cancel_right₀ _ (horocycleRatio_pos_of_sphere_of_ball hσ h0).ne']
  have hpair_eq : boundaryDilationPair g σ τ = (β : EReal) := le_antisymm hpair_le hpair_ge
  have hfin_g : boundaryDilation g σ < ⊤ := by
    rw [boundaryDilation_def]
    exact (sInf_le (mem_image_of_mem _ hτ_sph)).trans_lt (hpair_eq ▸ EReal.coe_lt_top β)
  have hτ_val : τ = nontangentialVal g σ :=
    eq_nontangentialVal_of_boundaryDilationPair_lt_top hg_diff hg_maps hσ hτ_sph
      (hpair_eq ▸ EReal.coe_lt_top β)
  have hbd_g : boundaryDilation g σ = (β : EReal) := by
    obtain ⟨_, _, hbd_pair⟩ := hasNontangentialLimit_nontangentialVal hg_diff hg_maps hσ hfin_g
    rw [← hbd_pair, ← hτ_val, hpair_eq]
  have hbd_f : boundaryDilation f σ = (β : EReal) :=
    (boundaryDilation_congr (fun z hz ↦ hf_eq z hz) σ).trans hbd_g
  have hval_f : nontangentialVal f σ = τ :=
    (nontangentialVal_congr (fun z hz ↦ hf_eq z hz) σ).trans hτ_val.symm
  have hval_real : boundaryDilationVal f σ = β := by
    rw [boundaryDilationVal_def, hbd_f, EReal.toReal_coe]
  refine ⟨hbd_f, hbd_f ▸ EReal.coe_lt_top β, hval_f, fun z hz ↦ ?_⟩
  rw [hval_f, hval_real, hf_eq z hz]
  exact hratio_eq z hz

private lemma exists_unitDiscStandardAutomorphism_of_bijOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbij : BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ (u : Circle) (a : Complex.UnitDisc), ∀ z ∈ ball (0 : ℂ) 1,
      f z = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := by
  let g := Function.invFunOn f (ball (0 : ℂ) 1)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    simpa [hbij.image_eq] using hf.invFunOn isOpen_ball hbij.injOn
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hw ↦
    Function.invFunOn_mem (hbij.surjOn hw)
  obtain ⟨u, a, -, hfa⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    hf hg_diff hbij.mapsTo hg_maps (fun _ hz ↦ hbij.injOn.leftInvOn_invFunOn hz)
    (fun _ hw ↦ Function.invFunOn_eq (hbij.surjOn hw))
  refine ⟨u, a, fun z hz ↦ ?_⟩
  have := hfa (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
  simpa [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using this

/-- Every holomorphic bijection `f` of `ball 0 1` onto itself has finite boundary dilation at
every point `σ ∈ sphere 0 1`. -/
theorem boundaryDilation_lt_top_of_bijOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbij : BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation f σ < ⊤ := by
  obtain ⟨u, a, hf_eq⟩ := exists_unitDiscStandardAutomorphism_of_bijOn hf hbij
  exact (boundaryDilationVal_of_unitDiscStandardAutomorphism u a hf_eq hσ).2.1

/-- Every holomorphic bijection of `ball 0 1` onto itself satisfies Julia equality everywhere on
`ball 0 1` at every boundary point `σ ∈ sphere 0 1`. -/
theorem julia_eq_forall_of_bijOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbij : BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
        boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  obtain ⟨u, a, hf_eq⟩ := exists_unitDiscStandardAutomorphism_of_bijOn hf hbij
  exact (boundaryDilationVal_of_unitDiscStandardAutomorphism u a hf_eq hσ).2.2.2

/-- Equality in Julia's inequality holds at one point of `ball 0 1` if and only if it holds at
every point of `ball 0 1`. -/
theorem julia_eq_at_one_iff_forall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    (∃ z₀ ∈ ball (0 : ℂ) 1,
        ‖nontangentialVal f σ - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) :=
  ⟨fun h ↦ (julia_eq_at_one_implies_forall_and_bijOn hf hmaps hσ hfin h).1,
    fun h ↦ ⟨0, mem_ball_self one_pos, h 0 (mem_ball_self one_pos)⟩⟩

/-- Equality in Julia's inequality holds everywhere on `ball 0 1` if and only if `f` is a
holomorphic bijection of `ball 0 1` onto itself. -/
theorem julia_eq_iff_bijOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    (∀ z ∈ ball (0 : ℂ) 1,
        ‖nontangentialVal f σ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ↔
      BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨fun h ↦ (julia_eq_at_one_implies_forall_and_bijOn hf hmaps hσ hfin
      ⟨0, mem_ball_self one_pos, h 0 (mem_ball_self one_pos)⟩).2,
    fun hbij ↦ julia_eq_forall_of_bijOn hf hbij hσ⟩

/-- Pairwise formulation of `julia_eq_at_one_iff_forall` for any `τ ∈ sphere 0 1` with
`boundaryDilationPair f σ τ < ⊤`. -/
theorem julia_eq_at_one_iff_forall_of_pair {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hpair : boundaryDilationPair f σ τ < ⊤) :
    (∃ z₀ ∈ ball (0 : ℂ) 1,
        ‖τ - f z₀‖ ^ 2 / (1 - ‖f z₀‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      ∀ z ∈ ball (0 : ℂ) 1,
        ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hfin : boundaryDilation f σ < ⊤ := by
    rw [boundaryDilation_def]; exact (sInf_le (mem_image_of_mem _ hτ)).trans_lt hpair
  rw [eq_nontangentialVal_of_boundaryDilationPair_lt_top hf hmaps hσ hτ hpair]
  exact julia_eq_at_one_iff_forall hf hmaps hσ hfin

/-- Pairwise formulation of `julia_eq_iff_bijOn` for any `τ ∈ sphere 0 1` with
`boundaryDilationPair f σ τ < ⊤`. -/
theorem julia_eq_iff_bijOn_of_pair {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hpair : boundaryDilationPair f σ τ < ⊤) :
    (∀ z ∈ ball (0 : ℂ) 1,
        ‖τ - f z‖ ^ 2 / (1 - ‖f z‖ ^ 2) =
          boundaryDilationVal f σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ↔
      BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hfin : boundaryDilation f σ < ⊤ := by
    rw [boundaryDilation_def]; exact (sInf_le (mem_image_of_mem _ hτ)).trans_lt hpair
  rw [eq_nontangentialVal_of_boundaryDilationPair_lt_top hf hmaps hσ hτ hpair]
  exact julia_eq_iff_bijOn hf hmaps hσ hfin

end JuliaLemma

/-! ### Section 7: Radial Limit Formulas for the Boundary Dilation Coefficient -/

section RadialLimits

private lemma eventually_lt_radial_dilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {a : ℝ}
    (ha : (a : EReal) < boundaryDilation f σ) :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), a < (1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) := by
  rw [boundaryDilation_eq_liminf hf hmaps hσ] at ha
  have hev := Filter.eventually_lt_of_lt_liminf ha
  filter_upwards [(tendsto_radial_within_ball hσ).eventually hev,
    Ioo_mem_nhdsLT zero_lt_one] with r hr hIoo
  rw [norm_ofReal_mul_sphere hσ hIoo.1.le] at hr
  exact EReal.coe_lt_coe_iff.mp hr

/-- Along `r ↦ r * σ` (`r → 1⁻`), `(1 - ‖f (r * σ)‖) / (1 - r)` converges in `ℝ` to
`boundaryDilationVal f σ` whenever `boundaryDilation f σ < ⊤`. -/
theorem tendsto_radial_dilation_eq_boundaryDilationVal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    Tendsto (fun r : ℝ ↦ (1 - ‖f ((r : ℂ) * σ)‖) / (1 - r)) (𝓝[<] 1)
      (𝓝 (boundaryDilationVal f σ)) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  have hj := julia_ineq_nontangentialVal hf hmaps hσ hfin
  have hfnorm := tendsto_radial_norm_one_of_julia hmaps hσ hτ
    (boundaryDilationVal_nonneg hmaps σ) hj
  have hupper :=
    (tendsto_one_add_norm_radial_div_one_add hfnorm).const_mul (boundaryDilationVal f σ)
  rw [mul_one] at hupper
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlower_ev : ∀ᶠ r : ℝ in 𝓝[<] 1,
      boundaryDilationVal f σ - ε < (1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) := by
    refine eventually_lt_radial_dilation hf hmaps hσ ?_
    rw [← coe_boundaryDilationVal_of_mapsTo hmaps hfin, EReal.coe_lt_coe_iff]
    linarith
  have hupper_bd : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) ≤
        boundaryDilationVal f σ * ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hz := radial_mem_ball hσ hr.1.le hr.2
    exact radial_dilation_le_of_julia hσ (mem_sphere_zero_iff_norm.mp hτ) hr.1 hr.2
      (mem_ball_zero_iff.mp (hmaps hz)) (hj ((r : ℂ) * σ) hz)
  filter_upwards [hlower_ev, hupper_bd, Metric.tendsto_nhds.mp hupper ε hε] with r hlow hbd hup
  rw [Real.dist_eq, abs_sub_lt_iff] at hup ⊢
  constructor <;> linarith

/-- Radial limit formula in `EReal` for `(1 - ‖f (r * σ)‖) / (1 - r)` as `r → 1⁻`. -/
theorem tendsto_radial_dilation_eq_boundaryDilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ (((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r) : ℝ) : EReal))
      (𝓝[<] 1) (𝓝 (boundaryDilation f σ)) := by
  by_cases hfin : boundaryDilation f σ < ⊤
  · rw [← coe_boundaryDilationVal_of_mapsTo hmaps hfin]
    exact (continuous_coe_real_ereal.tendsto (boundaryDilationVal f σ)).comp
      (tendsto_radial_dilation_eq_boundaryDilationVal hf hmaps hσ hfin)
  · have htop : boundaryDilation f σ = ⊤ := le_top.lt_or_eq.resolve_left hfin
    rw [htop, EReal.tendsto_nhds_top_iff_real]
    intro a
    filter_upwards [eventually_lt_radial_dilation hf hmaps hσ
      (htop ▸ EReal.coe_lt_top a)] with r hr
    exact EReal.coe_lt_coe_iff.mpr hr

/-- Along `r ↦ r * σ` (`r → 1⁻`), `(1 - ‖f (r * σ)‖ ^ 2) / (1 - r ^ 2)` converges in `ℝ` to
`boundaryDilationVal f σ` whenever `boundaryDilation f σ < ⊤`. -/
theorem tendsto_radial_sq_dilation_eq_boundaryDilationVal {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hfin : boundaryDilation f σ < ⊤) :
    Tendsto (fun r : ℝ ↦ (1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2)) (𝓝[<] 1)
      (𝓝 (boundaryDilationVal f σ)) := by
  obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  have hfnorm := tendsto_radial_norm_one_of_julia hmaps hσ hτ (boundaryDilationVal_nonneg hmaps σ)
    (julia_ineq_nontangentialVal hf hmaps hσ hfin)
  have hprod := (tendsto_one_add_norm_radial_div_one_add hfnorm).mul
    (tendsto_radial_dilation_eq_boundaryDilationVal hf hmaps hσ hfin)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [show 1 - ‖f ((r : ℂ) * σ)‖ ^ 2 = (1 + ‖f ((r : ℂ) * σ)‖) * (1 - ‖f ((r : ℂ) * σ)‖) by ring,
    show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
  field_simp [(sub_pos.mpr hr.2).ne', (by linarith [hr.1] : 1 + r ≠ 0)]

/-- Radial limit formula in `EReal` for `(1 - ‖f (r * σ)‖ ^ 2) / (1 - r ^ 2)` as `r → 1⁻`. -/
theorem tendsto_radial_sq_dilation_eq_boundaryDilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ (((1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2) : ℝ) : EReal))
      (𝓝[<] 1) (𝓝 (boundaryDilation f σ)) := by
  by_cases hfin : boundaryDilation f σ < ⊤
  · rw [← coe_boundaryDilationVal_of_mapsTo hmaps hfin]
    exact (continuous_coe_real_ereal.tendsto (boundaryDilationVal f σ)).comp
      (tendsto_radial_sq_dilation_eq_boundaryDilationVal hf hmaps hσ hfin)
  · have htop : boundaryDilation f σ = ⊤ := le_top.lt_or_eq.resolve_left hfin
    rw [htop, EReal.tendsto_nhds_top_iff_real]
    intro a
    filter_upwards [eventually_lt_radial_dilation hf hmaps hσ
        (htop ▸ EReal.coe_lt_top (2 * max a 0)), Ioo_mem_nhdsLT zero_lt_one] with r hr hIoo
    have hz := radial_mem_ball hσ hIoo.1.le hIoo.2
    have h1r : 0 < 1 - r := sub_pos.mpr hIoo.2
    have h1pr : 0 < 1 + r := by linarith [hIoo.1]
    have h1fr_nn : 0 ≤ 1 - ‖f ((r : ℂ) * σ)‖ :=
      (sub_pos.mpr (mem_ball_zero_iff.mp (hmaps hz))).le
    have hratio : 1 / 2 ≤ (1 + ‖f ((r : ℂ) * σ)‖) / (1 + r) := by
      rw [le_div_iff₀ h1pr]; linarith [norm_nonneg (f ((r : ℂ) * σ)), hIoo.2]
    have heq : (1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2) =
        ((1 + ‖f ((r : ℂ) * σ)‖) / (1 + r)) * ((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r)) := by
      rw [show 1 - ‖f ((r : ℂ) * σ)‖ ^ 2 =
            (1 + ‖f ((r : ℂ) * σ)‖) * (1 - ‖f ((r : ℂ) * σ)‖) by ring,
        show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
      field_simp [h1r.ne', h1pr.ne']
    have hge_half : (1 / 2 : ℝ) * ((1 - ‖f ((r : ℂ) * σ)‖) / (1 - r)) ≤
        (1 - ‖f ((r : ℂ) * σ)‖ ^ 2) / (1 - r ^ 2) :=
      heq ▸ mul_le_mul_of_nonneg_right hratio (div_nonneg h1fr_nn h1r.le)
    exact EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left a 0])

end RadialLimits

/-! ### Section 8: Julia–Wolff–Carathéodory Theorem -/

section JuliaWolffCaratheodory

/-- **Julia–Wolff–Carathéodory Theorem (finite case)**: if `boundaryDilationPair f σ τ < ⊤` for
`σ, τ ∈ sphere 0 1`, then `boundaryDilation f σ = boundaryDilationPair f σ τ < ⊤`,
`f` has nontangential limit `τ` at `σ`, and both `(τ - f z) / (σ - z)` and `deriv f z` have
nontangential limit `τ * starRingEnd ℂ σ * boundaryDilationVal f σ` at `σ`. -/
theorem julia_wolff_caratheodory_of_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hpair : boundaryDilationPair f σ τ < ⊤) :
    boundaryDilation f σ = boundaryDilationPair f σ τ ∧
      boundaryDilation f σ < ⊤ ∧
      Complex.HasNontangentialLimit (fun z ↦ (τ - f z) / (σ - z)) σ
        (τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ)) ∧
      Complex.HasNontangentialLimit f σ τ ∧
      Complex.HasNontangentialLimit (deriv f) σ
        (τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ)) := by
  have hfin : boundaryDilation f σ < ⊤ := by
    rw [boundaryDilation_def]; exact (sInf_le (mem_image_of_mem _ hτ)).trans_lt hpair
  obtain ⟨_, hφ_lim, hbd_pair⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
  have hτ_eq : τ = nontangentialVal f σ :=
    eq_nontangentialVal_of_boundaryDilationPair_lt_top hf hmaps hσ hτ hpair
  have hbd_eq : boundaryDilation f σ = boundaryDilationPair f σ τ := by rw [hτ_eq, hbd_pair]
  have hσ_norm : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  have hlim_eq : Complex.lowerDilationLim f σ = (boundaryDilationVal f σ : EReal) := by
    rw [← boundaryDilation_eq_lowerDilationLim hf hmaps hσ,
      coe_boundaryDilationVal_of_mapsTo hmaps hfin]
  obtain ⟨_, η, _, hη_lim, hang, hderiv_lim, _⟩ :=
    Complex.julia_caratheodory_eq hf hmaps hσ_norm hlim_eq
  have hη_eq : η = τ := hη_lim.unique hσ_norm (hτ_eq ▸ hφ_lim)
  rw [hη_eq] at hang hderiv_lim
  have hmul_comm : starRingEnd ℂ σ * τ * (boundaryDilationVal f σ : ℂ) =
      τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ) := by ring
  rw [hmul_comm] at hang hderiv_lim
  exact ⟨hbd_eq, hfin, (Complex.hasAngularDerivAt_iff.mp hang).2.2, hτ_eq ▸ hφ_lim, hderiv_lim⟩

/-- **Julia–Wolff–Carathéodory Theorem (infinite case)**: if `boundaryDilationPair f σ τ = ⊤`
for `σ, τ ∈ sphere 0 1`, then `(τ - f z) / (σ - z)` has extended nontangential limit `∞` in
`OnePoint ℂ` at `σ`. -/
theorem julia_wolff_caratheodory_of_eq_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hpair : boundaryDilationPair f σ τ = ⊤) :
    HasExtendedNontangentialLimit (fun z ↦ (((τ - f z) / (σ - z) : ℂ) : OnePoint ℂ)) σ ∞ := by
  rw [hasExtendedNontangentialLimit_infty_iff_norm_atTop]
  intro M hM
  by_cases hfin : boundaryDilation f σ < ⊤
  · obtain ⟨_, hφ_lim, heq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hfin
    have hne : τ ≠ nontangentialVal f σ := fun h ↦ hfin.ne (by rwa [h, heq] at hpair)
    have hdiff_lim : Tendsto (fun z ↦ ‖τ - f z‖) (𝓝[Complex.stolzRegion σ M] σ)
        (𝓝 ‖τ - nontangentialVal f σ‖) :=
      (tendsto_const_nhds.sub (Complex.hasNontangentialLimit_iff.mp hφ_lim M hM)).norm
    have hden_lim : Tendsto (fun z ↦ ‖σ - z‖) (𝓝[Complex.stolzRegion σ M] σ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun z : ℂ ↦ σ - z) := continuous_const.sub continuous_id
        simpa using ((hcont.tendsto σ).mono_left nhdsWithin_le_nhds).norm
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ
          (Complex.stolzRegion_subset_ball σ M hz))
    exact (hdiff_lim.pos_mul_atTop (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      (tendsto_inv_nhdsGT_zero.comp hden_lim)).congr fun z ↦ by
        dsimp only [Function.comp_apply]; rw [norm_div, div_eq_mul_inv]
  · have htop : Complex.lowerDilationLim f σ = ⊤ := by
      rw [← boundaryDilation_eq_lowerDilationLim hf hmaps hσ]
      exact le_top.lt_or_eq.resolve_left hfin
    rw [Complex.lowerDilationLim_def] at htop
    rw [Filter.tendsto_atTop]
    intro C
    have hev : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] σ, M * C < (1 - ‖f z‖) / (1 - ‖z‖) := by
      have hlt : ((M * C : ℝ) : EReal) <
          liminf (fun z ↦ (((1 - ‖f z‖) / (1 - ‖z‖) : ℝ) : EReal)) (𝓝[ball (0 : ℂ) 1] σ) :=
        htop ▸ EReal.coe_lt_top (M * C)
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with z hz
      exact EReal.coe_lt_coe_iff.mp hz
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ (Complex.stolzRegion_subset_ball σ M)),
      self_mem_nhdsWithin] with z hz_gt hz_stolz
    rw [Complex.mem_stolzRegion_iff] at hz_stolz
    have hsz_pos : 0 < ‖σ - z‖ := norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz_stolz.1)
    have h1fz_le : 1 - ‖f z‖ ≤ ‖τ - f z‖ := by
      simpa [mem_sphere_zero_iff_norm.mp hτ] using norm_sub_norm_le τ (f z)
    have h1 : C < ((1 - ‖f z‖) / (1 - ‖z‖)) / M := by
      rw [lt_div_iff₀ (lt_trans zero_lt_one hM), mul_comm]; exact hz_gt
    have h2 : ((1 - ‖f z‖) / (1 - ‖z‖)) / M ≤ ‖(τ - f z) / (σ - z)‖ := by
      rw [norm_div, div_div, mul_comm (1 - ‖z‖) M]
      exact div_le_div₀ (norm_nonneg (τ - f z)) h1fz_le hsz_pos hz_stolz.2.le
    exact (h1.trans_le h2).le

/-- **Julia–Wolff–Carathéodory Theorem (converse from finite angular difference quotient)**:
if `(τ - f z) / (σ - z)` has a finite nontangential limit `L : ℂ` at `σ ∈ sphere 0 1` for
`τ ∈ sphere 0 1`, then `boundaryDilationPair f σ τ < ⊤`,
`boundaryDilation f σ = boundaryDilationPair f σ τ`,
`L = τ * starRingEnd ℂ σ * boundaryDilationVal f σ`, `f` has nontangential limit `τ` at `σ`, and
`deriv f` has nontangential limit `L` at `σ`. -/
theorem julia_wolff_caratheodory_of_hasNontangentialLimit_div {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ τ L : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hdiv : Complex.HasNontangentialLimit (fun z ↦ (τ - f z) / (σ - z)) σ L) :
    boundaryDilationPair f σ τ < ⊤ ∧
      boundaryDilation f σ = boundaryDilationPair f σ τ ∧
      L = τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ) ∧
      Complex.HasNontangentialLimit f σ τ ∧
      Complex.HasNontangentialLimit (deriv f) σ L := by
  have hang : Complex.HasAngularDerivAt f σ τ L :=
    Complex.hasAngularDerivAt_iff.mpr
      ⟨mem_sphere_zero_iff_norm.mp hσ, mem_sphere_zero_iff_norm.mp hτ, hdiv⟩
  obtain ⟨_, hlow_eq, hL_eq, hderiv_lim⟩ := hang.eq_mul_lowerDilationLim hf hmaps
  have hbd_eq_norm : boundaryDilation f σ = (‖L‖ : EReal) := by
    rw [boundaryDilation_eq_lowerDilationLim hf hmaps hσ, hlow_eq]
  have hval_eq : boundaryDilationVal f σ = ‖L‖ := by
    rw [boundaryDilationVal_def, hbd_eq_norm, EReal.toReal_coe]
  have hpair_le : boundaryDilationPair f σ τ ≤ (‖L‖ : EReal) :=
    (boundaryDilationPair_le_coe_iff hσ).mpr
      (Complex.julia_lemma_of_hasAngularDerivAt hf hmaps hang)
  have hle_pair : boundaryDilation f σ ≤ boundaryDilationPair f σ τ := by
    rw [boundaryDilation_def]; exact sInf_le (mem_image_of_mem _ hτ)
  have hL_comm : L = τ * starRingEnd ℂ σ * (boundaryDilationVal f σ : ℂ) := by
    rw [hval_eq]
    conv_lhs => rw [hL_eq]
    ring
  exact ⟨hpair_le.trans_lt (EReal.coe_lt_top ‖L‖),
    le_antisymm hle_pair (hbd_eq_norm ▸ hpair_le), hL_comm,
    hang.hasNontangentialLimit, hderiv_lim⟩

end JuliaWolffCaratheodory

end Papers.arxiv_2101_03559
