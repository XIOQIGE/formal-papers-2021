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

public import Papers.arxiv_2101_03559.BlaschkeFactorization
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Papers.arxiv_2101_03559.BlaschkePolynomial
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Hyperbolic Difference Quotients and Multipoint Schwarz–Pick Theorems

Formalizes the classical Schwarz–Pick contraction and rigidity characterizations, the hyperbolic
derivative and hyperbolic difference quotient, Blaschke degree reduction, iterated hyperbolic
difference quotients, and the 3-point and multipoint Schwarz–Pick theorems under standard Lean
axioms.

## Main declarations

* `hyperbolicDist_map_le`,
  `exists_hyperbolicDist_map_eq_iff_isDiscAut`,
  `forall_hyperbolicDist_map_eq_iff_isDiscAut`,
  `hyperbolicDist_map_lt_of_not_isDiscAut`:
  classical Schwarz–Pick contraction, rigidity, and strict contraction.
* `hypDeriv`, `hypDiffQuot`,
  `blaschkeFactor_mul_hypDiffQuot`, `analyticOnNhd_hypDiffQuot`,
  `differentiableOn_hypDiffQuot`, `norm_hypDiffQuot_le_one`,
  `exists_norm_hypDiffQuot_eq_one_iff_isDiscAut`,
  `forall_norm_hypDiffQuot_eq_one_iff_isDiscAut`,
  `norm_hypDiffQuot_lt_one_of_not_isDiscAut`,
  `mapsTo_hypDiffQuot_ball`,
  `hypDiffQuot_blaschkeProduct_singleton`,
  `one_sub_norm_hypDiffQuot_sq`:
  hyperbolic derivative, hyperbolic difference quotient, holomorphy, bounds, and rigidity.
* `isBlaschkeOfDegree_iff_forall_hypDiffQuot`,
  `isBlaschkeOfDegree_iff_exists_hypDiffQuot`:
  Blaschke degree reduction under hyperbolic difference quotients.
* `iterHypDiffQuot`, `iterHypDiffQuotTuple`,
  `not_isBlaschkeOfDegree_zero_of_mapsTo_ball`,
  `differentiableOn_iterHypDiffQuot`, `mapsTo_iterHypDiffQuot_ball`,
  `not_isBlaschkeOfDegree_iterHypDiffQuot`,
  `not_isDiscAut_iterHypDiffQuot`,
  `isBlaschkeOfDegree_iterHypDiffQuot_iff`:
  iterated hyperbolic difference quotients, self-map invariance, and degree shift.
* `three_point_schwarz_pick`,
  `three_point_schwarz_pick_eq_exists_iff`,
  `three_point_schwarz_pick_eq_forall_iff`,
  `multipoint_schwarz_pick`,
  `multipoint_schwarz_pick_eq_exists_iff`,
  `multipoint_schwarz_pick_eq_forall_iff`:
  Beardon–Minda 3-point and Baribeau–Rivard–Wegert multipoint Schwarz–Pick theorems.

## Source correspondence

Corresponds to Sections 1, 2.2, 3, and 4 of Marco Abate, *Multipoint Julia theorems*
(`arXiv:2101.03559`):
* `\label{eq:0.SP}`: `hyperbolicDist_map_le`, `exists_hyperbolicDist_map_eq_iff_isDiscAut`,
  `forall_hyperbolicDist_map_eq_iff_isDiscAut`, `hyperbolicDist_map_lt_of_not_isDiscAut`.
* Section 2.2 & `\label{eq:I.2.BB}`: `hypDeriv`, `hypDiffQuot`, `blaschkeFactor_mul_hypDiffQuot`,
  `analyticOnNhd_hypDiffQuot`, `norm_hypDiffQuot_le_one`,
  `exists_norm_hypDiffQuot_eq_one_iff_isDiscAut`, `forall_norm_hypDiffQuot_eq_one_iff_isDiscAut`,
  `hypDiffQuot_blaschkeProduct_singleton`, `one_sub_norm_hypDiffQuot_sq`.
* `\label{th:1.Blhdq}`: `isBlaschkeOfDegree_iff_forall_hypDiffQuot`,
  `isBlaschkeOfDegree_iff_exists_hypDiffQuot`.
* `\label{def:2.mhdq}`: `iterHypDiffQuot`, `iterHypDiffQuotTuple`.
* `\label{th:0.tpSP}`: `three_point_schwarz_pick`, `three_point_schwarz_pick_eq_exists_iff`,
  `three_point_schwarz_pick_eq_forall_iff`.
* `\label{th:0.mpSP}`: `multipoint_schwarz_pick`, `multipoint_schwarz_pick_eq_exists_iff`,
  `multipoint_schwarz_pick_eq_forall_iff`.

## Formalization notes

* Section 2.2 (`arXiv:2101.03559`, line 391): for `γ z = e^{iθ} (z - a) / (1 - conj a * z)`,
  the text prints `γ^*(z, w) = e^{iθ} (1 - conj a * w) / (1 - a * conj w)`, inverting
  `(1 - a * conj w) / (1 - conj a * w)`. The true formula is proved in
  `hypDiffQuot_blaschkeProduct_singleton` and the printed ratio is refuted in
  `hypDiffQuot_blaschkeProduct_singleton_counterexample`.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

private lemma half_mem_ball : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; norm_num

private lemma eqOn_ball_of_eqOn_ball_sdiff_singleton {g₁ g₂ : ℂ → ℂ} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hg₁ : ContinuousOn g₁ (ball (0 : ℂ) 1))
    (hg₂ : ContinuousOn g₂ (ball (0 : ℂ) 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, z ≠ w → g₁ z = g₂ z) :
    EqOn g₁ g₂ (ball (0 : ℂ) 1) := by
  intro z hz
  by_cases hzw : z = w
  · subst hzw
    have hev : g₁ =ᶠ[𝓝[≠] z] g₂ := by
      filter_upwards [inter_mem_nhdsWithin {z}ᶜ (isOpen_ball.mem_nhds hz)] with x ⟨hxne, hxball⟩
      exact heq x hxball hxne
    exact tendsto_nhds_unique ((hg₁.continuousAt (isOpen_ball.mem_nhds hz)).mono_left
      nhdsWithin_le_nhds) (((hg₂.continuousAt (isOpen_ball.mem_nhds hz)).mono_left
      nhdsWithin_le_nhds).congr' hev.symm)
  · exact heq z hz hzw

/-! ### Section 1: Classical Schwarz–Pick Contraction and Rigidity -/

section ClassicalSchwarzPick

private lemma hyperbolicDist_map_eq_of_isDiscAut {f : ℂ → ℂ} (hf : IsDiscAut f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w := by
  obtain ⟨u, a, ha, hfa⟩ := isDiscAut_iff_exists_blaschkeProduct.mp hf
  rw [hfa hz, hfa hw]
  have h := TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv u
    (Complex.UnitDisc.mk a (mem_ball_zero_iff.mp ha))
    (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
  rwa [Complex.coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct,
    Complex.coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct] at h

/-- **Classical Schwarz–Pick lemma**: every holomorphic self-map of `Metric.ball (0 : ℂ) 1` does
not increase `TauCeti.hyperbolicDist`. -/
theorem hyperbolicDist_map_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (f z) (f w) ≤ TauCeti.hyperbolicDist z w :=
  TauCeti.hyperbolicDist_map_le hf hmaps hz hw

/-- **Schwarz–Pick rigidity (existential form)**: a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` preserves `TauCeti.hyperbolicDist` at some pair of distinct points iff
it is a disc automorphism. -/
theorem exists_hyperbolicDist_map_eq_iff_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w₀ ∈ ball (0 : ℂ) 1, z₀ ≠ w₀ ∧
      TauCeti.hyperbolicDist (f z₀) (f w₀) = TauCeti.hyperbolicDist z₀ w₀) ↔ IsDiscAut f := by
  constructor
  · rintro ⟨z₀, hz₀, w₀, hw₀, hne, heq⟩
    have hpeq := (TauCeti.pseudoHyperbolicExpr_eq_iff_hyperbolicDist_eq
      (hmaps hz₀) (hmaps hw₀) hz₀ hw₀).mpr heq
    exact isDiscAut_iff.mpr
      ⟨hf, TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hf hmaps hz₀ hw₀ hne hpeq⟩
  · intro haut
    exact ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, by norm_num,
      hyperbolicDist_map_eq_of_isDiscAut haut (mem_ball_self one_pos) half_mem_ball⟩

/-- **Schwarz–Pick rigidity (universal form)**: a holomorphic self-map of `Metric.ball (0 : ℂ) 1`
preserves `TauCeti.hyperbolicDist` everywhere iff it is a disc automorphism. -/
theorem forall_hyperbolicDist_map_eq_iff_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w) ↔ IsDiscAut f :=
  ⟨fun hall ↦ (exists_hyperbolicDist_map_eq_iff_isDiscAut hf hmaps).mp
      ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, by norm_num,
        hall 0 (mem_ball_self one_pos) (1 / 2) half_mem_ball⟩,
    fun haut _ hz _ hw ↦ hyperbolicDist_map_eq_of_isDiscAut haut hz hw⟩

/-- **Strict Schwarz–Pick contraction**: a non-automorphism holomorphic self-map of
`Metric.ball (0 : ℂ) 1` strictly decreases `TauCeti.hyperbolicDist` on distinct points. -/
theorem hyperbolicDist_map_lt_of_not_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotAut : ¬ IsDiscAut f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hne : z ≠ w) :
    TauCeti.hyperbolicDist (f z) (f w) < TauCeti.hyperbolicDist z w :=
  lt_of_le_of_ne (hyperbolicDist_map_le hf hmaps hz hw) fun heq ↦
    hnotAut ((exists_hyperbolicDist_map_eq_iff_isDiscAut hf hmaps).mp ⟨z, hz, w, hw, hne, heq⟩)

end ClassicalSchwarzPick

/-! ### Section 2: Hyperbolic Derivative and Hyperbolic Difference Quotient -/

section HypDiffQuot

/-- The **hyperbolic derivative** `f^h(z) = f'(z) * (1 - |z|^2) / (1 - |f(z)|^2)`. -/
noncomputable def hypDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z * (((1 - ‖z‖ ^ 2) / (1 - ‖f z‖ ^ 2) : ℝ) : ℂ)

/-- Defining formula for `hypDeriv`. -/
theorem hypDeriv_def (f : ℂ → ℂ) (z : ℂ) :
    hypDeriv f z = deriv f z * (((1 - ‖z‖ ^ 2) / (1 - ‖f z‖ ^ 2) : ℝ) : ℂ) := by rfl

/-- `hypDeriv` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hypDeriv_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : hypDeriv f z = hypDeriv g z := by
  have hev : f =ᶠ[𝓝 z] g := Eventually.mono (isOpen_ball.mem_nhds hz) hfg
  rw [hypDeriv_def, hypDeriv_def, hev.deriv_eq, hfg hz]

/-- Modulus of `hypDeriv` when `z` and `f z` lie in `Metric.ball (0 : ℂ) 1`. -/
theorem norm_hypDeriv_eq (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : f z ∈ ball (0 : ℂ) 1) :
    ‖hypDeriv f z‖ = ‖deriv f z‖ * ((1 - ‖z‖ ^ 2) / (1 - ‖f z‖ ^ 2)) := by
  have hz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hfz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hfz)
  rw [hypDeriv_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hz_pos.le hfz_pos.le)]

/-- For a holomorphic self-map of `Metric.ball (0 : ℂ) 1`, `‖hypDeriv f z‖ ≤ 1`. -/
theorem norm_hypDeriv_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖hypDeriv f z‖ ≤ 1 := by
  have hz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hfz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz))
  have hsp :=
    (div_le_div_iff₀ hfz_pos hz_pos).mp (TauCeti.norm_deriv_div_one_sub_norm_sq_le hf hmaps hz)
  rw [norm_hypDeriv_eq f hz (hmaps hz), mul_div_assoc', div_le_one hfz_pos]
  linarith

/-- The **hyperbolic difference quotient** `f^*(z, w)` of `f : ℂ → ℂ`, equal to
`((f z - f w) / (1 - conj (f w) * f z)) / ((z - w) / (1 - conj w * z))` for `z ≠ w` and to
`hypDeriv f z` for `z = w`. -/
noncomputable def hypDiffQuot (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  if z = w then hypDeriv f z
  else ((f z - f w) / (1 - starRingEnd ℂ (f w) * f z)) / ((z - w) / (1 - starRingEnd ℂ w * z))

/-- Defining formula for `hypDiffQuot`. -/
theorem hypDiffQuot_def (f : ℂ → ℂ) (z w : ℂ) :
    hypDiffQuot f z w = if z = w then hypDeriv f z else
      ((f z - f w) / (1 - starRingEnd ℂ (f w) * f z)) / ((z - w) / (1 - starRingEnd ℂ w * z)) :=
  by rfl

/-- On the diagonal `z = w`, `hypDiffQuot` equals `hypDeriv`. -/
@[simp, grind =]
theorem hypDiffQuot_self (f : ℂ → ℂ) (z : ℂ) : hypDiffQuot f z z = hypDeriv f z := by
  simp [hypDiffQuot_def]

/-- Off the diagonal `z ≠ w`, `hypDiffQuot` is the quotient of Möbius
differences. -/
theorem hypDiffQuot_of_ne (f : ℂ → ℂ) {z w : ℂ} (hne : z ≠ w) :
    hypDiffQuot f z w = ((f z - f w) / (1 - starRingEnd ℂ (f w) * f z)) /
      ((z - w) / (1 - starRingEnd ℂ w * z)) := by simp [hypDiffQuot_def, hne]

private lemma hypDiffQuot_eq_blaschkeFactor_div (f : ℂ → ℂ) {z w : ℂ} (hne : z ≠ w) :
    hypDiffQuot f z w = Complex.blaschkeFactor (f w) (f z) / Complex.blaschkeFactor w z := by
  rw [hypDiffQuot_of_ne f hne, Complex.blaschkeFactor_def, Complex.blaschkeFactor_def]

/-- `hypDiffQuot` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hypDiffQuot_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    hypDiffQuot f z w = hypDiffQuot g z w := by
  by_cases hzw : z = w
  · subst hzw; rw [hypDiffQuot_self, hypDiffQuot_self, hypDeriv_congr hfg hz]
  · rw [hypDiffQuot_of_ne f hzw, hypDiffQuot_of_ne g hzw, hfg hz, hfg hw]

/-- Fundamental factorization identity `b_w(z) * f^*(z, w) = b_{f(w)}(f(z))` on
`Metric.ball (0 : ℂ) 1`. -/
theorem blaschkeFactor_mul_hypDiffQuot (f : ℂ → ℂ)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.blaschkeFactor w z * hypDiffQuot f z w = Complex.blaschkeFactor (f w) (f z) := by
  by_cases hzw : z = w
  · subst hzw; rw [Complex.blaschkeFactor_self, zero_mul, Complex.blaschkeFactor_self]
  · have hfac : Complex.blaschkeFactor w z ≠ 0 := by
      rw [Complex.blaschkeFactor_def]
      exact div_ne_zero (sub_ne_zero.mpr hzw) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw)
    rw [hypDiffQuot_eq_blaschkeFactor_div f hzw, mul_div_cancel₀ _ hfac]

/-- For every `w ∈ Metric.ball (0 : ℂ) 1`, `z ↦ hypDiffQuot f z w` is analytic on neighborhoods
on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hypDiffQuot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    AnalyticOnNhd ℂ (fun z ↦ hypDiffQuot f z w) (ball (0 : ℂ) 1) := by
  let G : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ w * z) * Complex.blaschkeFactor (f w) (f z)
  have hbf_diff : DifferentiableOn ℂ (Complex.blaschkeFactor (f w)) (ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hw))).congr fun η _ ↦ (Complex.blaschkeFactor_def (f w) η).symm
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).mul
      (hbf_diff.comp hf hmaps)
  have hdslope_an : AnalyticOnNhd ℂ (dslope G w) (ball (0 : ℂ) 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr hG_diff).analyticOnNhd
      isOpen_ball
  have hGw : G w = 0 := by simp [G, Complex.blaschkeFactor_self]
  have heq : EqOn (dslope G w) (fun z ↦ hypDiffQuot f z w) (ball (0 : ℂ) 1) := by
    intro z hz; dsimp only
    by_cases hzw : z = w
    · subst hzw; rw [dslope_same, hypDiffQuot_self]
      have h1 : HasDerivAt (fun x : ℂ ↦ 1 - starRingEnd ℂ z * x) (-(starRingEnd ℂ z)) z := by
        simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ z)).const_sub 1
      have hden_fz : (1 : ℂ) - starRingEnd ℂ (f z) * f z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hmaps hz) (hmaps hz)
      have hbf_at : HasDerivAt (Complex.blaschkeFactor (f z))
          ((1 - starRingEnd ℂ (f z) * f z) / (1 - starRingEnd ℂ (f z) * f z) ^ 2) (f z) :=
        (TauCeti.hasDerivAt_unitDiscMoebiusFormula (f z) (f z) hden_fz).congr_of_eventuallyEq
          (Eventually.of_forall fun η ↦ Complex.blaschkeFactor_def (f z) η)
      have hf_at := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hG_at := h1.mul (hbf_at.comp z hf_at)
      rw [show deriv G z = deriv ((fun x ↦ 1 - starRingEnd ℂ z * x) *
          (Complex.blaschkeFactor (f z) ∘ f)) z from rfl, hG_at.deriv,
        Function.comp_apply, Complex.blaschkeFactor_self, mul_zero, zero_add]
      have hsq : (1 - starRingEnd ℂ (f z) * f z) / (1 - starRingEnd ℂ (f z) * f z) ^ 2 =
          1 / (1 - starRingEnd ℂ (f z) * f z) := by rw [sq, ← div_div, div_self hden_fz]
      have hcz : (1 : ℂ) - starRingEnd ℂ z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      have hcfz : (1 : ℂ) - starRingEnd ℂ (f z) * f z = ((1 - ‖f z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      rw [hsq, hcz, hcfz, hypDeriv_def]; push_cast; ring
    · rw [dslope_of_ne _ hzw, slope_def_field, hGw, sub_zero,
        hypDiffQuot_eq_blaschkeFactor_div f hzw, Complex.blaschkeFactor_def w z]
      dsimp only [G]; rw [div_div_eq_mul_div, mul_comm (1 - starRingEnd ℂ w * z)]
  exact fun z hz ↦ (hdslope_an z hz).congr (Eventually.mono (isOpen_ball.mem_nhds hz) heq)

/-- For every `w ∈ Metric.ball (0 : ℂ) 1`, `z ↦ hypDiffQuot f z w` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hypDiffQuot {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ hypDiffQuot f z w) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_hypDiffQuot hf hmaps hw).differentiableOn

/-- **Explicit hyperbolic difference quotient for a disc automorphism**: for
`γ z = u * (z - a) / (1 - conj a * z)` with `u : Circle` and `a ∈ Metric.ball (0 : ℂ) 1`,
`hypDiffQuot γ z w = u * (1 - a * conj w) / (1 - conj a * w)` on `Metric.ball (0 : ℂ) 1`. -/
theorem hypDiffQuot_blaschkeProduct_singleton (u : Circle) {a z w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    hypDiffQuot (Complex.blaschkeProduct u {a}) z w =
      (u : ℂ) * (1 - a * starRingEnd ℂ w) / (1 - starRingEnd ℂ a * w) := by
  have hγ_aut := isDiscAut_blaschkeProduct_singleton u ha
  have hcont₁ :=
    (differentiableOn_hypDiffQuot hγ_aut.differentiableOn hγ_aut.mapsTo hw).continuousOn
  refine eqOn_ball_of_eqOn_ball_sdiff_singleton hw hcont₁ continuousOn_const (fun x hx hxw ↦ ?_) hz
  rw [hypDiffQuot_of_ne _ hxw, Complex.blaschkeProduct_singleton, Complex.blaschkeProduct_singleton,
    Complex.blaschkeFactor_def, Complex.blaschkeFactor_def]
  have h1ax := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hx ha
  have h1aw := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha
  have h1acw : 1 - a * starRingEnd ℂ w ≠ 0 := by
    have hconj : 1 - a * starRingEnd ℂ w = starRingEnd ℂ (1 - starRingEnd ℂ a * w) := by simp
    exact hconj ▸ (map_ne_zero (starRingEnd ℂ)).mpr h1aw
  have h1wx := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hx hw
  have h1aa := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
  have hu_conj : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]; norm_num
  have hsub : (u : ℂ) * ((x - a) / (1 - starRingEnd ℂ a * x)) -
      (u : ℂ) * ((w - a) / (1 - starRingEnd ℂ a * w)) =
      (u : ℂ) * (1 - starRingEnd ℂ a * a) * (x - w) /
        ((1 - starRingEnd ℂ a * x) * (1 - starRingEnd ℂ a * w)) := by
    rw [← mul_sub, TauCeti.unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula a h1ax h1aw]; ring
  have hden_γ : 1 - starRingEnd ℂ ((u : ℂ) * ((w - a) / (1 - starRingEnd ℂ a * w))) *
      ((u : ℂ) * ((x - a) / (1 - starRingEnd ℂ a * x))) =
      (1 - starRingEnd ℂ a * a) * (1 - starRingEnd ℂ w * x) /
        ((1 - a * starRingEnd ℂ w) * (1 - starRingEnd ℂ a * x)) := by
    simp only [map_mul, map_div₀, map_sub, map_one, starRingEnd_self_apply]
    rw [mul_mul_mul_comm, hu_conj, one_mul, div_mul_div_comm,
      one_sub_div (mul_ne_zero h1acw h1ax)]
    congr 1; ring
  have h1xw : 1 - x * starRingEnd ℂ w ≠ 0 := by simpa [mul_comm] using h1wx
  rw [hsub, hden_γ]
  field_simp [h1ax, h1aw, h1acw, h1wx, h1xw, h1aa, sub_ne_zero.mpr hxw]

/-- Sharp counterexample refuting the printed sign-swapped ratio in Section 2.2 (`line 391`) of
`arXiv:2101.03559`: at `u = 1`, `a = I / 2`, and `z = w = 1 / 2`, the true value differs
from `(1 - conj a * w) / (1 - a * conj w)`. -/
theorem hypDiffQuot_blaschkeProduct_singleton_counterexample :
    (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧ (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
      hypDiffQuot (Complex.blaschkeProduct 1 {Complex.I / 2}) (1 / 2) (1 / 2) ≠
        (1 : ℂ) * (1 - starRingEnd ℂ (Complex.I / 2) * (1 / 2)) /
          (1 - (Complex.I / 2) * starRingEnd ℂ (1 / 2)) := by
  have ha : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
  refine ⟨half_mem_ball, ha, ?_⟩
  rw [hypDiffQuot_blaschkeProduct_singleton 1 ha half_mem_ball half_mem_ball,
    show starRingEnd ℂ (Complex.I / 2) = -Complex.I / 2 by rw [map_div₀, Complex.conj_I, map_ofNat],
    show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat]]
  intro heq
  have him := congrArg Complex.im heq
  norm_num [Complex.div_im, Complex.normSq] at him

/-- For any holomorphic self-map of `Metric.ball (0 : ℂ) 1`, `‖hypDiffQuot f z w‖ ≤ 1`. -/
theorem norm_hypDiffQuot_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖hypDiffQuot f z w‖ ≤ 1 := by
  by_cases hzw : z = w
  · subst hzw; rw [hypDiffQuot_self]; exact norm_hypDeriv_le_one hf hmaps hz
  · rw [hypDiffQuot_eq_blaschkeFactor_div f hzw, norm_div,
      Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr,
      Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr]
    have hpos : 0 < TauCeti.pseudoHyperbolicExpr z w :=
      lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg z w) fun h0 ↦
        hzw ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz hw).mp h0.symm)
    exact (div_le_one hpos).mpr (TauCeti.pseudoHyperbolicExpr_map_le hf hmaps hz hw)

private lemma norm_hypDiffQuot_eq_one_of_isDiscAut {f : ℂ → ℂ} (hf : IsDiscAut f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖hypDiffQuot f z w‖ = 1 := by
  obtain ⟨u, a, ha, hfa⟩ := isDiscAut_iff_exists_blaschkeProduct.mp hf
  rw [hypDiffQuot_congr hfa hz hw, hypDiffQuot_blaschkeProduct_singleton u ha hz hw,
    norm_div, norm_mul, Circle.norm_coe, one_mul]
  have hconj : 1 - starRingEnd ℂ a * w = starRingEnd ℂ (1 - a * starRingEnd ℂ w) := by simp
  have hne : 1 - a * starRingEnd ℂ w ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mp (hconj ▸ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw ha)
  rw [hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` satisfies `‖hypDiffQuot f z₀ w₀‖ = 1` at
some pair `(z₀, w₀)` iff `f` is a disc automorphism. -/
theorem exists_norm_hypDiffQuot_eq_one_iff_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w₀ ∈ ball (0 : ℂ) 1, ‖hypDiffQuot f z₀ w₀‖ = 1) ↔
      IsDiscAut f := by
  constructor
  · rintro ⟨z₀, hz₀, w₀, hw₀, heq⟩
    have hmax : IsMaxOn (norm ∘ fun z ↦ hypDiffQuot f z w₀) (ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
      change ‖hypDiffQuot f z w₀‖ ≤ ‖hypDiffQuot f z₀ w₀‖
      rw [heq]; exact norm_hypDiffQuot_le_one hf hmaps hz hw₀
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      (differentiableOn_hypDiffQuot hf hmaps hw₀) hz₀ hmax
    have hex_ne : ∃ z₁ ∈ ball (0 : ℂ) 1, z₁ ≠ w₀ := by
      by_cases hw0 : w₀ = 0
      · exact ⟨1 / 2, half_mem_ball, by rw [hw0]; norm_num⟩
      · exact ⟨0, mem_ball_self one_pos, Ne.symm hw0⟩
    obtain ⟨z₁, hz₁, hne⟩ := hex_ne
    have hz₁_eq := hconst hz₁
    dsimp only [Function.const_apply] at hz₁_eq
    have hnorm1 : ‖hypDiffQuot f z₁ w₀‖ = 1 := by rw [hz₁_eq, heq]
    rw [hypDiffQuot_eq_blaschkeFactor_div f hne, norm_div,
      Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr,
      Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr] at hnorm1
    have hpos : 0 < TauCeti.pseudoHyperbolicExpr z₁ w₀ :=
      lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg z₁ w₀) fun h0 ↦
        hne ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz₁ hw₀).mp h0.symm)
    exact isDiscAut_iff.mpr ⟨hf, TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq
      hf hmaps hz₁ hw₀ hne ((div_eq_one_iff_eq hpos.ne').mp hnorm1)⟩
  · intro haut
    exact ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos,
      norm_hypDiffQuot_eq_one_of_isDiscAut haut (mem_ball_self one_pos) (mem_ball_self one_pos)⟩

/-- A holomorphic self-map of `Metric.ball (0 : ℂ) 1` satisfies `‖hypDiffQuot f z w‖ = 1`
everywhere iff `f` is a disc automorphism. -/
theorem forall_norm_hypDiffQuot_eq_one_iff_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ‖hypDiffQuot f z w‖ = 1) ↔ IsDiscAut f :=
  ⟨fun hall ↦ (exists_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mp
      ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos,
        hall 0 (mem_ball_self one_pos) 0 (mem_ball_self one_pos)⟩,
    fun haut _ hz _ hw ↦ norm_hypDiffQuot_eq_one_of_isDiscAut haut hz hw⟩

/-- If `f` is a holomorphic self-map of `Metric.ball (0 : ℂ) 1` that is not a disc automorphism,
then `‖hypDiffQuot f z w‖ < 1` for all `z, w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_hypDiffQuot_lt_one_of_not_isDiscAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotAut : ¬ IsDiscAut f)
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖hypDiffQuot f z w‖ < 1 :=
  lt_of_le_of_ne (norm_hypDiffQuot_le_one hf hmaps hz hw) fun heq ↦
    hnotAut ((exists_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mp ⟨z, hz, w, hw, heq⟩)

/-- For a non-automorphism holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` and
`w ∈ Metric.ball (0 : ℂ) 1`, `z ↦ hypDiffQuot f z w` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_hypDiffQuot_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1)) (hnotAut : ¬ IsDiscAut f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (fun z ↦ hypDiffQuot f z w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut hz hw)

/-- Algebraic norm-square defect identity for `hypDiffQuot` off the diagonal. -/
theorem one_sub_norm_hypDiffQuot_sq {f : ℂ → ℂ} (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hne : z ≠ w) :
    1 - ‖hypDiffQuot f z w‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (((1 - ‖f w‖ ^ 2) / ‖1 - starRingEnd ℂ (f w) * f z‖ ^ 2) *
        ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)) - (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2) /
        ‖Complex.blaschkeFactor w z‖ ^ 2 := by
  have h1z := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne'
  have hden_zw := (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp hw)).ne'
  have hden_f := (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp (hmaps hz)).le (mem_ball_zero_iff.mp (hmaps hw))).ne'
  have hbf_ne : ‖Complex.blaschkeFactor w z‖ ≠ 0 := by
    rw [Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr]
    exact fun h0 ↦ hne ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz hw).mp h0)
  have hdef : ∀ a b : ℂ, ‖1 - starRingEnd ℂ b * a‖ ≠ 0 →
      1 - ‖Complex.blaschkeFactor b a‖ ^ 2 =
        (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - starRingEnd ℂ b * a‖ ^ 2 := fun a b hden ↦ by
    rw [Complex.blaschkeFactor_def, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden),
      TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  rw [hypDiffQuot_eq_blaschkeFactor_div f hne, norm_div, div_pow,
    one_sub_div (pow_ne_zero 2 hbf_ne),
    show ‖Complex.blaschkeFactor w z‖ ^ 2 - ‖Complex.blaschkeFactor (f w) (f z)‖ ^ 2 =
      (1 - ‖Complex.blaschkeFactor (f w) (f z)‖ ^ 2) -
        (1 - ‖Complex.blaschkeFactor w z‖ ^ 2) by ring,
    hdef z w hden_zw, hdef (f z) (f w) hden_f]
  congr 1; field_simp [h1z]

end HypDiffQuot

/-! ### Section 3: Blaschke Degree Reduction -/

section BlaschkeReduction

private lemma isBlaschkeOfDegree_of_hypDiffQuot {f : ℂ → ℂ} {d : ℕ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hd : 1 ≤ d)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1)
    (hB : IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z w₀) (d - 1)) : IsBlaschkeOfDegree f d := by
  have hw₀_deg : IsBlaschkeOfDegree (Complex.blaschkeFactor w₀) 1 :=
    isBlaschkeOfDegree_one_iff_isDiscAut.mpr (isDiscAut_blaschkeFactor hw₀)
  have hmul : IsBlaschkeOfDegree (fun z ↦ Complex.blaschkeFactor w₀ z * hypDiffQuot f z w₀) d := by
    simpa [show 1 + (d - 1) = d by omega] using hw₀_deg.mul hB
  have hcomp_B : IsBlaschkeOfDegree (Complex.blaschkeFactor (f w₀) ∘ f) d :=
    hmul.congr fun z hz ↦ blaschkeFactor_mul_hypDiffQuot f hz hw₀
  have hneg_fw₀ : -f w₀ ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hmaps hw₀
  refine ((isDiscAut_blaschkeFactor hneg_fw₀).comp_isBlaschkeOfDegree hcomp_B hd).congr ?_
  intro z hz; dsimp only [Function.comp_apply]
  rw [Complex.blaschkeFactor_def, Complex.blaschkeFactor_def]
  exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp (hmaps hw₀)) (hmaps hz)

private lemma isBlaschkeOfDegree_hypDiffQuot_of_isBlaschkeOfDegree {f : ℂ → ℂ} {d : ℕ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hd : 1 ≤ d) (hfB : IsBlaschkeOfDegree f d) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z w) (d - 1) := by
  have hcomp := (isDiscAut_blaschkeFactor (hmaps hw)).comp_isBlaschkeOfDegree hfB hd
  obtain ⟨u, A, hA, hcard, hgeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hcomp
  have hwA : w ∈ A := by
    rw [← Complex.blaschkeProduct_eq_zero_iff u hA hw, ← hgeq hw, Function.comp_apply,
      Complex.blaschkeFactor_self]
  obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hwA
  have hA' := (Complex.isUnitDiscBlaschkeZeros_cons.mp hA).2
  have hcard' : A'.card = d - 1 := by rw [Multiset.card_cons] at hcard; omega
  have hB' : IsBlaschkeOfDegree (Complex.blaschkeProduct u A') (d - 1) :=
    hcard' ▸ isBlaschkeOfDegree_blaschkeProduct u hA'
  refine hB'.congr (eqOn_ball_of_eqOn_ball_sdiff_singleton hw
    (Complex.differentiableOn_blaschkeProduct_ball u hA').continuousOn
    (differentiableOn_hypDiffQuot hf hmaps hw).continuousOn fun z hz hzw ↦ ?_)
  have hfac : Complex.blaschkeFactor w z ≠ 0 := by
    rw [Complex.blaschkeFactor_def]
    exact div_ne_zero (sub_ne_zero.mpr hzw) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw)
  refine mul_left_cancel₀ hfac ?_
  rw [← Complex.blaschkeProduct_cons, ← hgeq hz, Function.comp_apply,
    blaschkeFactor_mul_hypDiffQuot f hz hw]

/-- A holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` is a finite Blaschke product of degree
`d ≥ 1` iff `z ↦ hypDiffQuot f z w` is a finite Blaschke product of degree `d - 1` for every
`w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isBlaschkeOfDegree_iff_forall_hypDiffQuot {f : ℂ → ℂ} {d : ℕ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) (hd : 1 ≤ d) :
    IsBlaschkeOfDegree f d ↔
      ∀ w ∈ ball (0 : ℂ) 1, IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z w) (d - 1) :=
  ⟨fun hfB _ hw ↦ isBlaschkeOfDegree_hypDiffQuot_of_isBlaschkeOfDegree hf hmaps hd hfB hw,
    fun hall ↦ isBlaschkeOfDegree_of_hypDiffQuot hmaps hd (mem_ball_self one_pos)
      (hall 0 (mem_ball_self one_pos))⟩

/-- A holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` is a finite Blaschke product of degree
`d ≥ 1` iff `z ↦ hypDiffQuot f z w₀` is a finite Blaschke product of degree `d - 1` for some
`w₀ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isBlaschkeOfDegree_iff_exists_hypDiffQuot {f : ℂ → ℂ} {d : ℕ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) (hd : 1 ≤ d) :
    IsBlaschkeOfDegree f d ↔
      ∃ w₀ ∈ ball (0 : ℂ) 1, IsBlaschkeOfDegree (fun z ↦ hypDiffQuot f z w₀) (d - 1) :=
  ⟨fun hfB ↦ ⟨0, mem_ball_self one_pos,
      isBlaschkeOfDegree_hypDiffQuot_of_isBlaschkeOfDegree hf hmaps hd hfB (mem_ball_self one_pos)⟩,
    fun ⟨_, hw₀, hB⟩ ↦ isBlaschkeOfDegree_of_hypDiffQuot hmaps hd hw₀ hB⟩

end BlaschkeReduction

/-! ### Section 4: Iterated Hyperbolic Difference Quotients -/

section IterHypDiffQuot

/-- The **iterated hyperbolic difference quotient** of `f : ℂ → ℂ` along a list of basepoints
`[w_k, ..., w_1]`, applying `hypDiffQuot · · w_1` first and `hypDiffQuot · · w_k` last. -/
noncomputable def iterHypDiffQuot (f : ℂ → ℂ) : List ℂ → ℂ → ℂ
  | [] => f
  | w :: ws => fun z ↦ hypDiffQuot (iterHypDiffQuot f ws) z w

/-- Base case of `iterHypDiffQuot` on the empty list. -/
@[simp, grind =]
theorem iterHypDiffQuot_nil (f : ℂ → ℂ) : iterHypDiffQuot f [] = f := by rfl

/-- Recursive step of `iterHypDiffQuot` on `w :: ws`. -/
@[simp, grind =]
theorem iterHypDiffQuot_cons (f : ℂ → ℂ) (w : ℂ) (ws : List ℂ) :
    iterHypDiffQuot f (w :: ws) = fun z ↦ hypDiffQuot (iterHypDiffQuot f ws) z w := by rfl

/-- Singleton case of `iterHypDiffQuot`. -/
theorem iterHypDiffQuot_singleton (f : ℂ → ℂ) (w : ℂ) :
    iterHypDiffQuot f [w] = fun z ↦ hypDiffQuot f z w := by simp

/-- Concatenation law for `iterHypDiffQuot`. -/
theorem iterHypDiffQuot_append (f : ℂ → ℂ) (ws₁ ws₂ : List ℂ) :
    iterHypDiffQuot f (ws₁ ++ ws₂) = iterHypDiffQuot (iterHypDiffQuot f ws₂) ws₁ := by
  induction ws₁ with
  | nil => rfl
  | cons w ws₁ ih => simp [ih]

/-- `iterHypDiffQuot` depends only on `EqOn f g (Metric.ball (0 : ℂ) 1)` when all
basepoints lie in `Metric.ball (0 : ℂ) 1`. -/
theorem iterHypDiffQuot_congr {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    {ws : List ℂ} (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) :
    EqOn (iterHypDiffQuot f ws) (iterHypDiffQuot g ws) (ball (0 : ℂ) 1) := by
  induction ws with
  | nil => exact hfg
  | cons w ws ih =>
    intro z hz; rw [iterHypDiffQuot_cons, iterHypDiffQuot_cons]
    exact hypDiffQuot_congr (ih fun u hu ↦ hws u (by simp [hu])) hz (hws w (by simp))

/-- Tuple-indexed **iterated hyperbolic difference quotient** `Δ_{w_{k-1}, ..., w_0} f` for
`w : Fin k → ℂ`. -/
noncomputable def iterHypDiffQuotTuple {k : ℕ} (f : ℂ → ℂ) (w : Fin k → ℂ) : ℂ → ℂ :=
  iterHypDiffQuot f ((List.finRange k).reverse.map w)

/-- Defining formula for `iterHypDiffQuotTuple`. -/
theorem iterHypDiffQuotTuple_def {k : ℕ} (f : ℂ → ℂ) (w : Fin k → ℂ) :
    iterHypDiffQuotTuple f w = iterHypDiffQuot f ((List.finRange k).reverse.map w) := by rfl

/-- Zero-length case of `iterHypDiffQuotTuple`. -/
@[simp, grind =]
theorem iterHypDiffQuotTuple_zero (f : ℂ → ℂ) (w : Fin 0 → ℂ) :
    iterHypDiffQuotTuple f w = f := by
  rw [iterHypDiffQuotTuple_def, List.finRange_zero, List.reverse_nil, List.map_nil,
    iterHypDiffQuot_nil]

private lemma reverse_finRange_succ (k : ℕ) :
    (List.finRange (k + 1)).reverse =
      Fin.last k :: (List.finRange k).reverse.map Fin.castSucc := by
  apply List.ext_getElem; · simp
  · intro i hi₁ _; simp only [List.length_reverse, List.length_finRange] at hi₁
    rw [List.getElem_reverse]; simp only [List.getElem_finRange, List.length_finRange]
    cases i with
    | zero => ext; simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_reverse,
        List.getElem_finRange, List.length_finRange]
      ext; simp; omega

/-- Peeling the last basepoint `w (Fin.last k)` from `iterHypDiffQuotTuple`. -/
theorem iterHypDiffQuotTuple_succ_castSucc {k : ℕ} (f : ℂ → ℂ) (w : Fin (k + 1) → ℂ) (z : ℂ) :
    iterHypDiffQuotTuple f w z =
      hypDiffQuot (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) z (w (Fin.last k)) := by
  rw [iterHypDiffQuotTuple_def, reverse_finRange_succ, List.map_cons, List.map_map,
    iterHypDiffQuot_cons]; rfl

/-- Peeling the first basepoint `w 0` from `iterHypDiffQuotTuple`. -/
theorem iterHypDiffQuotTuple_succ_tail {k : ℕ} (f : ℂ → ℂ) (w : Fin (k + 1) → ℂ) :
    iterHypDiffQuotTuple f w =
      iterHypDiffQuotTuple (fun z ↦ hypDiffQuot f z (w 0)) (Fin.tail w) := by
  rw [iterHypDiffQuotTuple_def, List.finRange_succ, List.reverse_cons, List.map_append,
    List.map_singleton, ← List.map_reverse, List.map_map, iterHypDiffQuot_append,
    iterHypDiffQuot_singleton]; rfl

/-- Constant-tuple specialization of `iterHypDiffQuotTuple`. -/
theorem iterHypDiffQuotTuple_const (k : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) :
    iterHypDiffQuotTuple f (fun _ : Fin k ↦ z₀) = iterHypDiffQuot f (List.replicate k z₀) := by
  rw [iterHypDiffQuotTuple_def, List.map_const', List.length_reverse, List.length_finRange]

/-- `iterHypDiffQuotTuple` depends only on `EqOn f g (Metric.ball (0 : ℂ) 1)`
when all basepoints lie in `Metric.ball (0 : ℂ) 1`. -/
theorem iterHypDiffQuotTuple_congr {k : ℕ} {f g : ℂ → ℂ} (hfg : EqOn f g (ball (0 : ℂ) 1))
    {w : Fin k → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    EqOn (iterHypDiffQuotTuple f w) (iterHypDiffQuotTuple g w) (ball (0 : ℂ) 1) :=
  iterHypDiffQuot_congr hfg fun _ hx ↦ by
    rw [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hw i

/-- A self-map of `Metric.ball (0 : ℂ) 1` cannot be a Blaschke product of degree `0`. -/
theorem not_isBlaschkeOfDegree_zero_of_mapsTo_ball {f : ℂ → ℂ}
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) : ¬ IsBlaschkeOfDegree f 0 := fun hf0 ↦
  by linarith [(isBlaschkeOfDegree_pos_iff_mapsTo_ball hf0).mp hmaps]

private lemma iterHypDiffQuot_props {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) :
    ∀ ws : List ℂ, (∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) → ws.length ≤ k →
      DifferentiableOn ℂ (iterHypDiffQuot f ws) (ball (0 : ℂ) 1) ∧
        MapsTo (iterHypDiffQuot f ws) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
        ∀ d ≤ k - ws.length, ¬ IsBlaschkeOfDegree (iterHypDiffQuot f ws) d
  | [], _, _ => ⟨hf, hmaps, fun d hd ↦ hnotB d (by simpa using hd)⟩
  | w :: ws, hws, hlen => by
    have hw : w ∈ ball (0 : ℂ) 1 := hws w (by simp)
    have hws' : ∀ u ∈ ws, u ∈ ball (0 : ℂ) 1 := fun u hu ↦ hws u (by simp [hu])
    have hlen' : ws.length ≤ k := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hdiff', hmaps', hnotB'⟩ := iterHypDiffQuot_props hf hmaps hnotB ws hws' hlen'
    have hnotAut' : ¬ IsDiscAut (iterHypDiffQuot f ws) := by
      rw [← isBlaschkeOfDegree_one_iff_isDiscAut]
      exact hnotB' 1 (by simp only [List.length_cons] at hlen; omega)
    have hmaps_new := mapsTo_hypDiffQuot_ball hdiff' hmaps' hnotAut' hw
    refine ⟨differentiableOn_hypDiffQuot hdiff' hmaps' hw, hmaps_new, fun d hd ↦ ?_⟩
    cases d with
    | zero => exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps_new
    | succ d' =>
      intro hBd; rw [iterHypDiffQuot_cons] at hBd
      exact hnotB' (d' + 2) (by simp only [List.length_cons] at hlen hd; omega)
        ((isBlaschkeOfDegree_iff_exists_hypDiffQuot hdiff' hmaps' (by omega : 1 ≤ d' + 2)).mpr
          ⟨w, hw, hBd⟩)

/-- `iterHypDiffQuot f ws` is complex differentiable on `Metric.ball (0 : ℂ) 1` when `f` has no
Blaschke degree `≤ k` and `ws.length ≤ k`. -/
theorem differentiableOn_iterHypDiffQuot {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {ws : List ℂ}
    (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) (hlen : ws.length ≤ k) :
    DifferentiableOn ℂ (iterHypDiffQuot f ws) (ball (0 : ℂ) 1) :=
  (iterHypDiffQuot_props hf hmaps hnotB ws hws hlen).1

/-- `iterHypDiffQuot f ws` maps `Metric.ball (0 : ℂ) 1` into itself when `f` has no Blaschke
degree `≤ k` and `ws.length ≤ k`. -/
theorem mapsTo_iterHypDiffQuot_ball {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {ws : List ℂ}
    (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) (hlen : ws.length ≤ k) :
    MapsTo (iterHypDiffQuot f ws) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  (iterHypDiffQuot_props hf hmaps hnotB ws hws hlen).2.1

/-- `iterHypDiffQuot f ws` is not a Blaschke product of degree `≤ k - ws.length` when `f` has no
Blaschke degree `≤ k` and `ws.length ≤ k`. -/
theorem not_isBlaschkeOfDegree_iterHypDiffQuot {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {ws : List ℂ}
    (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) (hlen : ws.length ≤ k) :
    ∀ d ≤ k - ws.length, ¬ IsBlaschkeOfDegree (iterHypDiffQuot f ws) d :=
  (iterHypDiffQuot_props hf hmaps hnotB ws hws hlen).2.2

/-- `iterHypDiffQuot f ws` is not a disc automorphism when `f` has no Blaschke degree `≤ k` and
`ws.length < k`. -/
theorem not_isDiscAut_iterHypDiffQuot {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {ws : List ℂ}
    (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) (hlen : ws.length < k) :
    ¬ IsDiscAut (iterHypDiffQuot f ws) := by
  rw [← isBlaschkeOfDegree_one_iff_isDiscAut]
  exact not_isBlaschkeOfDegree_iterHypDiffQuot hf hmaps hnotB hws hlen.le 1 (by omega)

/-- Degree shift for `iterHypDiffQuot`: under `hnotB` and `ws.length ≤ k`,
`iterHypDiffQuot f ws` is a Blaschke product of degree `d` iff `f` has degree `d + ws.length`. -/
theorem isBlaschkeOfDegree_iterHypDiffQuot_iff {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {ws : List ℂ}
    (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1) (hlen : ws.length ≤ k) (d : ℕ) :
    IsBlaschkeOfDegree (iterHypDiffQuot f ws) d ↔ IsBlaschkeOfDegree f (d + ws.length) := by
  induction ws generalizing d with
  | nil => simp
  | cons w ws ih =>
    have hw : w ∈ ball (0 : ℂ) 1 := hws w (by simp)
    have hws' : ∀ u ∈ ws, u ∈ ball (0 : ℂ) 1 := fun u hu ↦ hws u (by simp [hu])
    have hlen' : ws.length ≤ k := by simp only [List.length_cons] at hlen; omega
    have hdiff' := differentiableOn_iterHypDiffQuot hf hmaps hnotB hws' hlen'
    have hmaps' := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hws' hlen'
    rw [iterHypDiffQuot_cons]
    refine ⟨fun hBd ↦ ?_, fun hBf ↦ ?_⟩
    · simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using (ih hws' hlen' (d + 1)).mp
        ((isBlaschkeOfDegree_iff_exists_hypDiffQuot hdiff' hmaps' (by omega : 1 ≤ d + 1)).mpr
          ⟨w, hw, hBd⟩)
    · exact (isBlaschkeOfDegree_iff_forall_hypDiffQuot hdiff' hmaps' (by omega : 1 ≤ d + 1)).mp
        ((ih hws' hlen' (d + 1)).mpr
          (by simpa [List.length_cons, add_assoc, add_comm, add_left_comm] using hBf)) w hw

private lemma mem_map_reverse_finRange {m : ℕ} {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    ∀ u ∈ (List.finRange m).reverse.map w, u ∈ ball (0 : ℂ) 1 := fun _ hu ↦ by
  rw [List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu; exact hw i

/-- Tuple version of `differentiableOn_iterHypDiffQuot`. -/
theorem differentiableOn_iterHypDiffQuotTuple {k m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) (hm : m ≤ k) :
    DifferentiableOn ℂ (iterHypDiffQuotTuple f w) (ball (0 : ℂ) 1) :=
  differentiableOn_iterHypDiffQuot hf hmaps hnotB (mem_map_reverse_finRange hw) (by simpa using hm)

/-- Tuple version of `mapsTo_iterHypDiffQuot_ball`. -/
theorem mapsTo_iterHypDiffQuotTuple_ball {k m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) (hm : m ≤ k) :
    MapsTo (iterHypDiffQuotTuple f w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  mapsTo_iterHypDiffQuot_ball hf hmaps hnotB (mem_map_reverse_finRange hw) (by simpa using hm)

/-- Tuple version of `not_isBlaschkeOfDegree_iterHypDiffQuot`. -/
theorem not_isBlaschkeOfDegree_iterHypDiffQuotTuple {k m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) (hm : m ≤ k) :
    ∀ d ≤ k - m, ¬ IsBlaschkeOfDegree (iterHypDiffQuotTuple f w) d := by
  simpa [iterHypDiffQuotTuple_def] using
    not_isBlaschkeOfDegree_iterHypDiffQuot hf hmaps hnotB (mem_map_reverse_finRange hw)
      (by simpa using hm)

/-- Tuple version of `not_isDiscAut_iterHypDiffQuot`. -/
theorem not_isDiscAut_iterHypDiffQuotTuple {k m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) (hm : m < k) :
    ¬ IsDiscAut (iterHypDiffQuotTuple f w) :=
  not_isDiscAut_iterHypDiffQuot hf hmaps hnotB (mem_map_reverse_finRange hw) (by simpa using hm)

/-- Degree shift for `iterHypDiffQuotTuple`. -/
theorem isBlaschkeOfDegree_iterHypDiffQuotTuple_iff {k m : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {w : Fin m → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) (hm : m ≤ k) (d : ℕ) :
    IsBlaschkeOfDegree (iterHypDiffQuotTuple f w) d ↔ IsBlaschkeOfDegree f (d + m) := by
  simpa [iterHypDiffQuotTuple_def] using
    isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB (mem_map_reverse_finRange hw)
      (by simpa using hm) d

end IterHypDiffQuot

/-! ### Section 5: Three-Point and Multipoint Schwarz–Pick Theorems -/

section MultipointSchwarzPick

private lemma hyperbolicDist_hypDiffQuot_eq_of_isBlaschkeOfDegree_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf2 : IsBlaschkeOfDegree f 2)
    {z w v : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (hypDiffQuot f z v) (hypDiffQuot f w v) =
      TauCeti.hyperbolicDist z w := by
  have hB1 := (isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mp hf2 v hv
  rw [isBlaschkeOfDegree_one_iff_isDiscAut] at hB1
  exact (forall_hyperbolicDist_map_eq_iff_isDiscAut hB1.differentiableOn hB1.mapsTo).mpr
    hB1 z hz w hw

private lemma hyperbolicDist_iterHypDiffQuotTuple_eq_of_isBlaschkeOfDegree {k : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) (hfB : IsBlaschkeOfDegree f (k + 1))
    {w : Fin k → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    {z v : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (iterHypDiffQuotTuple f w z) (iterHypDiffQuotTuple f w v) =
      TauCeti.hyperbolicDist z v := by
  have hB1 : IsBlaschkeOfDegree (iterHypDiffQuotTuple f w) 1 := by
    rw [isBlaschkeOfDegree_iterHypDiffQuotTuple_iff hf hmaps hnotB hw le_rfl 1]
    simpa [add_comm] using hfB
  rw [isBlaschkeOfDegree_one_iff_isDiscAut] at hB1
  exact (forall_hyperbolicDist_map_eq_iff_isDiscAut hB1.differentiableOn hB1.mapsTo).mpr
    hB1 z hz v hv

/-- **3-point Schwarz–Pick inequality**: for a non-automorphism holomorphic self-map `f` of
`Metric.ball (0 : ℂ) 1`, `z ↦ hypDiffQuot f z v` contracts `TauCeti.hyperbolicDist`. -/
theorem three_point_schwarz_pick {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f)
    {z w v : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (hypDiffQuot f z v) (hypDiffQuot f w v) ≤ TauCeti.hyperbolicDist z w :=
  hyperbolicDist_map_le (differentiableOn_hypDiffQuot hf hmaps hv)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hv) hz hw

/-- **3-point Schwarz–Pick rigidity (existential form)**: for a non-automorphism holomorphic
self-map `f` of `Metric.ball (0 : ℂ) 1`, equality holds at some `z₀ ≠ w₀` and `v₀` iff `f` is a
Blaschke product of degree `2`. -/
theorem three_point_schwarz_pick_eq_exists_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w₀ ∈ ball (0 : ℂ) 1, ∃ v₀ ∈ ball (0 : ℂ) 1, z₀ ≠ w₀ ∧
      TauCeti.hyperbolicDist (hypDiffQuot f z₀ v₀) (hypDiffQuot f w₀ v₀) =
        TauCeti.hyperbolicDist z₀ w₀) ↔ IsBlaschkeOfDegree f 2 := by
  constructor
  · rintro ⟨z₀, hz₀, w₀, hw₀, v₀, hv₀, hne, heq⟩
    have haut : IsDiscAut (fun z ↦ hypDiffQuot f z v₀) :=
      (exists_hyperbolicDist_map_eq_iff_isDiscAut (differentiableOn_hypDiffQuot hf hmaps hv₀)
        (mapsTo_hypDiffQuot_ball hf hmaps hnotAut hv₀)).mp ⟨z₀, hz₀, w₀, hw₀, hne, heq⟩
    rw [← isBlaschkeOfDegree_one_iff_isDiscAut] at haut
    exact (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mpr
      ⟨v₀, hv₀, haut⟩
  · intro hf2
    exact ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, 0, mem_ball_self one_pos, by norm_num,
      hyperbolicDist_hypDiffQuot_eq_of_isBlaschkeOfDegree_two hf hmaps hf2
        (mem_ball_self one_pos) half_mem_ball (mem_ball_self one_pos)⟩

/-- **3-point Schwarz–Pick rigidity (universal form)**: for a non-automorphism holomorphic self-map
`f` of `Metric.ball (0 : ℂ) 1`, equality holds everywhere iff `f` is a Blaschke product of
degree `2`. -/
theorem three_point_schwarz_pick_eq_forall_iff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotAut : ¬ IsDiscAut f) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
      TauCeti.hyperbolicDist (hypDiffQuot f z v) (hypDiffQuot f w v) =
        TauCeti.hyperbolicDist z w) ↔ IsBlaschkeOfDegree f 2 :=
  ⟨fun hall ↦ (three_point_schwarz_pick_eq_exists_iff hf hmaps hnotAut).mp
      ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, 0, mem_ball_self one_pos, by norm_num,
        hall 0 (mem_ball_self one_pos) (1 / 2) half_mem_ball 0 (mem_ball_self one_pos)⟩,
    fun hf2 _ hz _ hw _ hv ↦
      hyperbolicDist_hypDiffQuot_eq_of_isBlaschkeOfDegree_two hf hmaps hf2 hz hw hv⟩

/-- **Multipoint Schwarz–Pick inequality**: given `1 ≤ k`, if `f` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` not of Blaschke degree `≤ k`, then `iterHypDiffQuotTuple f w` contracts
`TauCeti.hyperbolicDist`. -/
theorem multipoint_schwarz_pick {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {w : Fin k → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    {z v : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (iterHypDiffQuotTuple f w z) (iterHypDiffQuotTuple f w v) ≤
      TauCeti.hyperbolicDist z v := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ m =>
    exact hyperbolicDist_map_le (differentiableOn_iterHypDiffQuotTuple hf hmaps hnotB hw le_rfl)
      (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw le_rfl) hz hv

/-- **Multipoint Schwarz–Pick rigidity (existential form)**: given `1 ≤ k` and `f` not of
Blaschke degree `≤ k`, equality holds at some `z₀ ≠ v₀` and `w` iff `f` is a Blaschke product of
degree `k + 1`. -/
theorem multipoint_schwarz_pick_eq_exists_iff {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ v₀ ∈ ball (0 : ℂ) 1, ∃ w : Fin k → ℂ,
      (∀ i, w i ∈ ball (0 : ℂ) 1) ∧ z₀ ≠ v₀ ∧
        TauCeti.hyperbolicDist (iterHypDiffQuotTuple f w z₀) (iterHypDiffQuotTuple f w v₀) =
          TauCeti.hyperbolicDist z₀ v₀) ↔ IsBlaschkeOfDegree f (k + 1) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ m =>
    constructor
    · rintro ⟨z₀, hz₀, v₀, hv₀, w, hw, hne, heq⟩
      have haut : IsDiscAut (iterHypDiffQuotTuple f w) :=
        (exists_hyperbolicDist_map_eq_iff_isDiscAut
          (differentiableOn_iterHypDiffQuotTuple hf hmaps hnotB hw le_rfl)
          (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw le_rfl)).mp
          ⟨z₀, hz₀, v₀, hv₀, hne, heq⟩
      rw [← isBlaschkeOfDegree_one_iff_isDiscAut,
        isBlaschkeOfDegree_iterHypDiffQuotTuple_iff hf hmaps hnotB hw le_rfl 1] at haut
      simpa [add_comm] using haut
    · intro hfB
      exact ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, fun _ ↦ 0,
        fun _ ↦ mem_ball_self one_pos, by norm_num,
        hyperbolicDist_iterHypDiffQuotTuple_eq_of_isBlaschkeOfDegree hf hmaps hnotB hfB
          (fun _ ↦ mem_ball_self one_pos) (mem_ball_self one_pos) half_mem_ball⟩

/-- **Multipoint Schwarz–Pick rigidity (universal form)**: given `1 ≤ k` and `f` not of
Blaschke degree `≤ k`, equality holds everywhere iff `f` is a Blaschke product of degree
`k + 1`. -/
theorem multipoint_schwarz_pick_eq_forall_iff {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, ∀ w : Fin k → ℂ,
      (∀ i, w i ∈ ball (0 : ℂ) 1) →
        TauCeti.hyperbolicDist (iterHypDiffQuotTuple f w z) (iterHypDiffQuotTuple f w v) =
          TauCeti.hyperbolicDist z v) ↔ IsBlaschkeOfDegree f (k + 1) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ m =>
    exact ⟨fun hall ↦ (multipoint_schwarz_pick_eq_exists_iff (Nat.succ_pos m) hf hmaps hnotB).mp
        ⟨0, mem_ball_self one_pos, 1 / 2, half_mem_ball, fun _ ↦ 0,
          fun _ ↦ mem_ball_self one_pos, by norm_num,
          hall 0 (mem_ball_self one_pos) (1 / 2) half_mem_ball (fun _ ↦ 0)
            (fun _ ↦ mem_ball_self one_pos)⟩,
      fun hfB _ hz _ hv _ hw ↦
        hyperbolicDist_iterHypDiffQuotTuple_eq_of_isBlaschkeOfDegree hf hmaps hnotB hfB hw hz hv⟩

end MultipointSchwarzPick

end Papers.arxiv_2101_03559
