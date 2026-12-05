/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, "Convex envelopes for ray-concave functions", arXiv:2105.03532 (v1),
   https://arxiv.org/abs/2105.03532, DOI: https://doi.org/10.1007/s11590-022-01852-2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03532.BoxExamples

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Function.Topology

/-!
# Reliability, Rational, and Cobb–Douglas Examples (Examples 4–6)

Formalizations of Examples 4–6 of
`ConvexEnvelopesReliability_arxiv.tex` (`arXiv:2105.03532v1`),
building on `Papers.arxiv_2105_03532.BoxExamples`:

* **Example 4 (Reliability concave envelope, lines 953–998)**: `probRel`,
  `probRelConcaveEnvelope`, `probTriUpper`, `probTriLower`, `example_prob_concaveEnvelope`,
  `example_prob_concaveEnvelope_triUpper`, `example_prob_concaveEnvelope_triLower`.
* **Example 5 (Repaired rational example on `x > 0`, lines 1000–1013)**: `ratPolytopePos`,
  `example_rational_isRayConcaveOn`, `example_rational_convexEnvelope`.
* **Example 6 (Three-dimensional Cobb–Douglas concavity, lines 1026–1033)**: `cobbDouglas3`,
  `box3`, `example_cobbDouglas3_concaveOn_posBox`, `example_cobbDouglas3_concaveOn_box`.

## Main declarations

* `Papers.arxiv_2105_03532.probRel`, `Papers.arxiv_2105_03532.probRelConcaveEnvelope`,
  `Papers.arxiv_2105_03532.probTriUpper`, `Papers.arxiv_2105_03532.probTriLower`,
  `Papers.arxiv_2105_03532.example_prob_concaveEnvelope`,
  `Papers.arxiv_2105_03532.example_prob_concaveEnvelope_triUpper`,
  `Papers.arxiv_2105_03532.example_prob_concaveEnvelope_triLower`
* `Papers.arxiv_2105_03532.ratPolytopePos`,
  `Papers.arxiv_2105_03532.example_rational_isRayConcaveOn`,
  `Papers.arxiv_2105_03532.example_rational_convexEnvelope`
* `Papers.arxiv_2105_03532.cobbDouglas3`, `Papers.arxiv_2105_03532.box3`,
  `Papers.arxiv_2105_03532.example_cobbDouglas3_concaveOn_posBox`,
  `Papers.arxiv_2105_03532.example_cobbDouglas3_concaveOn_box`

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`), compiled text strictly before `\end{document}` at line 1080:
* Section 4, Example 4 (`\eqref{eq:probfunction2D}`, lines 953–998): `example_prob_concaveEnvelope`,
  `example_prob_concaveEnvelope_triUpper`, `example_prob_concaveEnvelope_triLower`.
* Section 4, Example 5 (lines 1000–1013): `example_rational_isRayConcaveOn`,
  `example_rational_convexEnvelope`.
* Section 4, Example 6 (lines 1026–1033): `example_cobbDouglas3_concaveOn_posBox` (via
  Corollary 1 on positive boxes `0 < l i < u i` where `cobbDouglas3` is `C¹`) and
  `example_cobbDouglas3_concaveOn_box` (extending to `0 ≤ l i`, including `0 ≤ l i ≤ u i`, by
  continuity).

## Formalization notes

* Example 4 uses `ContinuousOn` on `P` and `ContDiffOn ℝ 1` on `P \ {0}` in
  `isConvexEnvelopeOn_raySecant`, accounting for `example_prob_not_differentiable_at_zero`.
* Example 5 restricts `ratPolytope` to `ratPolytopePos = {p ∈ ratPolytope | 0 < p.1}` because
  `ratFn (ε, y) → +∞` as `ε → 0⁺` for `y ∈ [1, 2]` and `y ^ 2 / x` admits no convex extension to
  `x = 0` (`example_rational_boundary_singularity_and_counterexample`).
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

section Helpers

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private lemma convexOn_inv_Ioi_local : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxpos : 0 < x := hx
  have hypos : 0 < y := hy
  have hden : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hypos
    · nlinarith [mul_pos ha_pos hxpos]
  change (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹
  rw [← sub_nonneg]
  have hid : a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹ =
      a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by
    calc
      a * x⁻¹ + b * y⁻¹ - (a * x + b * y)⁻¹
          = (a * b * (x - y) ^ 2 + x * y * ((a + b) ^ 2 - 1)) / (x * y * (a * x + b * y)) := by
            field_simp [hxpos.ne', hypos.ne', hden.ne']; ring
      _ = a * b * (x - y) ^ 2 / (x * y * (a * x + b * y)) := by rw [hab]; ring
  rw [hid]
  positivity

private lemma isPolytope_of_halfspace_bounded3 {r : ℕ} (l : Fin r → StrongDual ℝ E3)
    (c : Fin r → ℝ) {P : Set E3} (hP : P = {x | ∀ i, l i x ≤ c i})
    (hne : P.Nonempty) (hbdd : Bornology.IsBounded P) : Convex.IsPolytope P := by
  have hclosed : IsClosed P := by
    rw [hP, show {x : E3 | ∀ i, l i x ≤ c i} = ⋂ i, {x : E3 | l i x ≤ c i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le (l i).continuous continuous_const
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ?_).2
  refine Convex.isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcomp, r, l, c, ?_⟩
  rw [hP]; ext x; simp

private lemma mem_interior_of_ball3 {S : Set E3} {z : E3} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball z r ⊆ S) : z ∈ interior S :=
  interior_mono hball (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hr)

end Helpers

/-! ### 1. Example 4: Concave Envelope of the Two-Component Reliability Function -/

section Example4

/-- Two-component reliability reduction function `f(x, y) = x * y / (x + y - x * y)`. -/
@[expose]
noncomputable def probRel (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -probRelNeg p

theorem probRel_def (p : EuclideanSpace ℝ (Fin 2)) :
    probRel p = (p 0 * p 1) / (p 0 + p 1 - p 0 * p 1) := by
  simp [probRel, probRelNeg_def, neg_div]

/-- Closed-form concave envelope of `probRel` on `probBox ux uy = [0, ux] × [0, uy]`. -/
@[expose]
noncomputable def probRelConcaveEnvelope (ux uy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if uy * p 0 ≤ ux * p 1 then (p 0 * p 1) / (p 0 + p 1 - p 0 * uy)
  else (p 0 * p 1) / (p 0 + p 1 - ux * p 1)

theorem probRelConcaveEnvelope_def (ux uy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    probRelConcaveEnvelope ux uy p =
      if uy * p 0 ≤ ux * p 1 then (p 0 * p 1) / (p 0 + p 1 - p 0 * uy)
      else (p 0 * p 1) / (p 0 + p 1 - ux * p 1) := rfl

/-- Upper triangular subpolytope `{(x, y) ∈ [0, ux] × [0, uy] | uy * x ≤ ux * y}`. -/
@[expose]
def probTriUpper (ux uy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ probBox ux uy | uy * p 0 ≤ ux * p 1}

theorem probTriUpper_def (ux uy : ℝ) :
    probTriUpper ux uy = {p ∈ probBox ux uy | uy * p 0 ≤ ux * p 1} := rfl

@[simp]
theorem mem_probTriUpper_iff {ux uy : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ probTriUpper ux uy ↔ p ∈ probBox ux uy ∧ uy * p 0 ≤ ux * p 1 := Iff.rfl

/-- Lower triangular subpolytope `{(x, y) ∈ [0, ux] × [0, uy] | ux * y ≤ uy * x}`. -/
@[expose]
def probTriLower (ux uy : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ probBox ux uy | ux * p 1 ≤ uy * p 0}

theorem probTriLower_def (ux uy : ℝ) :
    probTriLower ux uy = {p ∈ probBox ux uy | ux * p 1 ≤ uy * p 0} := rfl

@[simp]
theorem mem_probTriLower_iff {ux uy : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ probTriLower ux uy ↔ p ∈ probBox ux uy ∧ ux * p 1 ≤ uy * p 0 := Iff.rfl

private lemma probRelNeg_den_pos {ux uy : ℝ} (hux1 : ux ≤ 1) (huy1 : uy ≤ 1)
    {p : E2} (hp : p ∈ probBox ux uy) (hp0 : p ≠ 0) :
    0 < p 0 + p 1 - p 0 * p 1 := by
  have h1 : p 0 ≤ 1 := hp.1.2.trans hux1
  have h2 : p 1 ≤ 1 := hp.2.2.trans huy1
  have hid : p 0 + p 1 - p 0 * p 1 = p 0 * (1 - p 1) + p 1 := by ring
  by_cases hp1 : p 1 = 0
  · have hp0_pos : 0 < p 0 := lt_of_le_of_ne hp.1.1 fun h ↦
      hp0 (by ext i; fin_cases i <;> simp [h.symm, hp1])
    rw [hid, hp1, sub_zero, mul_one, add_zero]
    exact hp0_pos
  · have hp1_pos : 0 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hp1)
    rw [hid]
    nlinarith [hp.1.1]

private lemma probRelNeg_abs_le_norm {ux uy : ℝ} (hux1 : ux ≤ 1) (huy1 : uy ≤ 1)
    {p : E2} (hp : p ∈ probBox ux uy) : |probRelNeg p| ≤ ‖p‖ := by
  by_cases hp0 : p = 0
  · subst hp0; simp [probRelNeg_def]
  · have hd : 0 < p 0 + p 1 - p 0 * p 1 := probRelNeg_den_pos hux1 huy1 hp hp0
    have hnum_nn : 0 ≤ p 0 * p 1 := mul_nonneg hp.1.1 hp.2.1
    rw [probRelNeg_def, abs_div, abs_neg, abs_of_nonneg hnum_nn, abs_of_pos hd]
    have hle0 : p 0 * p 1 / (p 0 + p 1 - p 0 * p 1) ≤ p 0 := by
      rcases eq_or_lt_of_le hp.2.1 with hp1_0 | hp1_pos
      · simp [← hp1_0, hp.1.1]
      · rw [div_le_iff₀ hd]
        have h2 : p 1 ≤ 1 := hp.2.2.trans huy1
        have hsq : 0 ≤ p 0 * (p 0 * (1 - p 1)) :=
          mul_nonneg hp.1.1 (mul_nonneg hp.1.1 (sub_nonneg.mpr h2))
        linarith
    have hnorm0 : p 0 ≤ ‖p‖ :=
      (le_abs_self (p 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0)
    exact hle0.trans hnorm0

private lemma continuousOn_probRelNeg {ux uy : ℝ} (hux1 : ux ≤ 1) (huy1 : uy ≤ 1) :
    ContinuousOn probRelNeg (probBox ux uy) := by
  intro p hp
  by_cases hp0 : p = 0
  · subst hp0
    rw [ContinuousWithinAt, probRelNeg_def]
    simp only [PiLp.zero_apply, mul_zero, neg_zero, add_zero, sub_zero, div_zero]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    rw [dist_zero_right] at hdist
    exact (probRelNeg_abs_le_norm hux1 huy1 hx).trans_lt hdist
  · have hd : p 0 + p 1 - p 0 * p 1 ≠ 0 := (probRelNeg_den_pos hux1 huy1 hp hp0).ne'
    have hca : ContinuousAt probRelNeg p := by
      have hfn : probRelNeg = fun q : E2 ↦ -(q 0 * q 1) / (q 0 + q 1 - q 0 * q 1) :=
        funext probRelNeg_def
      rw [hfn]
      fun_prop (disch := exact hd)
    exact hca.continuousWithinAt

private lemma contDiffOn_probRelNeg_sdiff_zero {ux uy : ℝ} (hux1 : ux ≤ 1) (huy1 : uy ≤ 1) :
    ContDiffOn ℝ 1 probRelNeg (probBox ux uy \ {0}) := by
  let U : Set E2 := {p | p 0 + p 1 - p 0 * p 1 ≠ 0}
  have hPU : probBox ux uy \ {0} ⊆ U := fun p hp ↦ (probRelNeg_den_pos hux1 huy1 hp.1 hp.2).ne'
  have hcd : ContDiffOn ℝ 1 probRelNeg U := by
    have heq : probRelNeg = fun p : E2 ↦ -(EuclideanSpace.proj 0 p * EuclideanSpace.proj 1 p) /
        (EuclideanSpace.proj 0 p + EuclideanSpace.proj 1 p -
          EuclideanSpace.proj 0 p * EuclideanSpace.proj 1 p) := funext probRelNeg_def
    rw [heq]
    have hp0 : ContDiffOn ℝ 1 (fun p : E2 ↦ EuclideanSpace.proj 0 p) U :=
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E2).contDiff.contDiffOn
    have hp1 : ContDiffOn ℝ 1 (fun p : E2 ↦ EuclideanSpace.proj 1 p) U :=
      (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ E2).contDiff.contDiffOn
    exact (hp0.mul hp1).neg.div ((hp0.add hp1).sub (hp0.mul hp1)) fun p hp ↦ hp
  exact hcd.mono hPU

private lemma convexOn_neg_mul_inv_slice {S : Set E2} (hS : Convex ℝ S) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) {coord : E2 →ₗ[ℝ] ℝ}
    (hcoord_nn : ∀ x ∈ S, 0 ≤ coord x)
    (hid : Set.EqOn probRelNeg (fun x ↦ -(u * coord x) / (u + (1 - u) * coord x)) S) :
    ConvexOn ℝ S probRelNeg := by
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · refine ⟨hS, fun x hx y hy s t hs ht hst ↦ ?_⟩
    rw [hid (hS hx hy hs ht hst), hid hx, hid hy]
    simp only [sub_self, zero_mul, add_zero, one_mul, div_one, map_add, map_smul, smul_eq_mul]
    linarith
  · have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
    have hden : ∀ x ∈ S, 0 < u + (1 - u) * coord x := fun x hx ↦ by
      nlinarith [hcoord_nn x hx]
    have hrew : Set.EqOn probRelNeg
        (fun x ↦ -(u / (1 - u)) + (u ^ 2 / (1 - u)) * (u + (1 - u) * coord x)⁻¹) S :=
      fun x hx ↦ by
        have hd1 : u + (1 - u) * coord x ≠ 0 := (hden x hx).ne'
        have h1u' : 1 - u ≠ 0 := h1u.ne'
        rw [hid hx]
        dsimp only
        rw [div_eq_iff hd1]
        calc
          -(u * coord x) = -(u / (1 - u)) * (u + (1 - u) * coord x) + u ^ 2 / (1 - u) := by
            field_simp [h1u']; ring
          _ = -(u / (1 - u)) * (u + (1 - u) * coord x) +
              (u ^ 2 / (1 - u)) * ((u + (1 - u) * coord x)⁻¹ * (u + (1 - u) * coord x)) := by
            rw [inv_mul_cancel₀ hd1, mul_one]
          _ = (-(u / (1 - u)) + u ^ 2 / (1 - u) * (u + (1 - u) * coord x)⁻¹) *
              (u + (1 - u) * coord x) := by ring
    refine ⟨hS, fun x hx y hy s t hs ht hst ↦ ?_⟩
    rw [hrew (hS hx hy hs ht hst), hrew hx, hrew hy]
    have hinv := convexOn_inv_Ioi_local.2 (hden x hx) (hden y hy) hs ht hst
    simp only [smul_eq_mul, map_add, map_smul] at hinv ⊢
    have hcomb : u + (1 - u) * (s * coord x + t * coord y) =
        s * (u + (1 - u) * coord x) + t * (u + (1 - u) * coord y) := by
      calc
        u + (1 - u) * (s * coord x + t * coord y)
            = (s + t) * u + (1 - u) * (s * coord x + t * coord y) := by rw [hst, one_mul]
        _ = s * (u + (1 - u) * coord x) + t * (u + (1 - u) * coord y) := by ring
    rw [hcomb]
    have hcoef : 0 ≤ u ^ 2 / (1 - u) := div_nonneg (sq_nonneg u) h1u.le
    have hmul := mul_le_mul_of_nonneg_left hinv hcoef
    have hc : -(u / (1 - u)) = s * -(u / (1 - u)) + t * -(u / (1 - u)) := by
      rw [← add_mul, hst, one_mul]
    linarith

private lemma probRelNeg_raySecant_eq {ux uy : ℝ}
    (hux0 : 0 < ux) (hux1 : ux ≤ 1) (huy0 : 0 < uy) (huy1 : uy ≤ 1) :
    Set.EqOn (raySecant (probBox ux uy) probRelNeg)
      (fun p ↦ -probRelConcaveEnvelope ux uy p) (probBox ux uy) := by
  let P : Set E2 := {p | 0 ≤ p 0 ∧ p 0 ≤ ux ∧ 0 ≤ p 1 ∧ p 1 ≤ uy}
  have hP_eq : probBox ux uy = P := by ext x; simp [probBox_def, P, mem_Icc]; tauto
  have hf0 : probRelNeg 0 = 0 := by simp [probRelNeg_def]
  intro p hpP
  by_cases hp0 : p = 0
  · subst hp0; simp [raySecant_zero, hf0, probRelConcaveEnvelope_def]
  · have hp' : p ∈ P := hP_eq ▸ hpP
    dsimp only
    rw [hP_eq, raySecant_box2_e2 hux0 huy0 probRelNeg hf0 hp' hp0, probRelConcaveEnvelope_def]
    split_ifs with hle
    · have hp1_pos : 0 < p 1 := by
        by_contra h1
        have hp1_0 : p 1 = 0 := le_antisymm (not_lt.mp h1) hp'.2.2.1
        have hp0_0 : p 0 = 0 := by nlinarith [hp'.1]
        exact hp0 (by ext i; fin_cases i <;> assumption)
      have hden_pos : 0 < p 0 + p 1 - p 0 * uy := by
        have h1 : p 0 * (1 - uy) ≥ 0 := mul_nonneg hp'.1 (sub_nonneg.mpr huy1)
        linarith
      have hden2 : uy * p 0 / p 1 + uy - uy * p 0 / p 1 * uy ≠ 0 := by
        have : uy * p 0 / p 1 + uy - uy * p 0 / p 1 * uy =
            uy * (p 0 + p 1 - p 0 * uy) / p 1 := by field_simp [hp1_pos.ne']
        rw [this]
        exact div_ne_zero (mul_pos huy0 hden_pos).ne' hp1_pos.ne'
      rw [probRelNeg_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [huy0.ne', hp1_pos.ne', hden_pos.ne', hden2]
    · push Not at hle
      have hp0_pos : 0 < p 0 := by nlinarith [hp'.2.2.1]
      have hden_pos : 0 < p 0 + p 1 - ux * p 1 := by
        have h1 : p 1 * (1 - ux) ≥ 0 := mul_nonneg hp'.2.2.1 (sub_nonneg.mpr hux1)
        linarith
      have hden2 : ux + ux * p 1 / p 0 - ux * (ux * p 1 / p 0) ≠ 0 := by
        have : ux + ux * p 1 / p 0 - ux * (ux * p 1 / p 0) =
            ux * (p 0 + p 1 - ux * p 1) / p 0 := by field_simp [hp0_pos.ne']
        rw [this]
        exact div_ne_zero (mul_pos hux0 hden_pos).ne' hp0_pos.ne'
      rw [probRelNeg_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hux0.ne', hp0_pos.ne', hden_pos.ne', hden2]

/-- **Example 4 (box)**: `probRelConcaveEnvelope ux uy` is the concave envelope of
`probRel (x, y) = (x * y) / (x + y - x * y)` on `probBox ux uy = [0, ux] × [0, uy]`
for `0 < ux ≤ 1` and `0 < uy ≤ 1`. -/
theorem example_prob_concaveEnvelope {ux uy : ℝ}
    (hux0 : 0 < ux) (hux1 : ux ≤ 1) (huy0 : 0 < uy) (huy1 : uy ≤ 1) :
    Convex.IsConcaveEnvelopeOn (probBox ux uy) probRel (probRelConcaveEnvelope ux uy) := by
  let P : Set E2 := {p | 0 ≤ p 0 ∧ p 0 ≤ ux ∧ 0 ≤ p 1 ∧ p 1 ≤ uy}
  have hP_eq : probBox ux uy = P := by
    ext x; simp [probBox_def, P, mem_Icc]; tauto
  have hP_poly : Convex.IsPolytope (probBox ux uy) := hP_eq ▸ isPolytope_box2_e2 hux0 huy0
  have hP_int : (interior (probBox ux uy)).Nonempty := hP_eq ▸ interior_box2_e2 hux0 huy0
  have h0P : (0 : E2) ∈ probBox ux uy := by simp [hux0.le, huy0.le]
  have hf_cont := continuousOn_probRelNeg hux1 huy1
  have hf_diff := contDiffOn_probRelNeg_sdiff_zero hux1 huy1
  have hf_ray := example_prob_isRayConcaveOn hux1 huy1
  have hf_facet : ∀ F, Convex.IsFacet (probBox ux uy) F → ConvexOn ℝ F probRelNeg := by
    let l : Fin 4 → StrongDual ℝ E2 := ![
      -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
      -EuclideanSpace.proj 1, EuclideanSpace.proj 1]
    let c : Fin 4 → ℝ := ![0, ux, 0, uy]
    have hPl : probBox ux uy = {x | ∀ i, l i x ≤ c i} := by
      ext x
      constructor
      · intro hx i; fin_cases i <;> simp [l, c, hx.1.1, hx.1.2, hx.2.1, hx.2.2]
      · intro hx
        exact ⟨⟨by simpa [l, c] using hx 0, by simpa [l, c] using hx 1⟩,
          ⟨by simpa [l, c] using hx 2, by simpa [l, c] using hx 3⟩⟩
    refine convexOn_of_tight_hyperplanes l c hPl hP_poly.convex fun i ↦ ?_
    have hconv_s : Convex ℝ {x ∈ probBox ux uy | l i x = c i} :=
      hP_poly.convex.inter ((convex_singleton (c i)).linear_preimage (l i).toLinearMap)
    fin_cases i
    · have h0 : Set.EqOn probRelNeg (fun _ ↦ 0) {x ∈ probBox ux uy | l 0 x = c 0} :=
        fun x hx ↦ by
          have hx0 : x 0 = 0 := by simpa [l, c] using hx.2
          simp [probRelNeg_def, hx0]
      exact (convexOn_const (0 : ℝ) hconv_s).congr fun x hx ↦ (h0 hx).symm
    · refine convexOn_neg_mul_inv_slice hconv_s hux0 hux1
        (coord := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
        (fun x hx ↦ hx.1.2.1) fun x hx ↦ ?_
      have hx0 : x 0 = ux := by simpa [l, c] using hx.2
      change probRelNeg x = -(ux * x 1) / (ux + (1 - ux) * x 1)
      rw [probRelNeg_def, hx0]
      ring_nf
    · have h0 : Set.EqOn probRelNeg (fun _ ↦ 0) {x ∈ probBox ux uy | l 2 x = c 2} :=
        fun x hx ↦ by
          have hx1 : x 1 = 0 := by simpa [l, c] using hx.2
          simp [probRelNeg_def, hx1]
      exact (convexOn_const (0 : ℝ) hconv_s).congr fun x hx ↦ (h0 hx).symm
    · refine convexOn_neg_mul_inv_slice hconv_s huy0 huy1
        (coord := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
        (fun x hx ↦ hx.1.1.1) fun x hx ↦ ?_
      have hx1 : x 1 = uy := by simpa [l, c] using hx.2
      change probRelNeg x = -(uy * x 0) / (uy + (1 - uy) * x 0)
      rw [probRelNeg_def, hx1]
      ring_nf
  have hf0 : probRelNeg 0 = 0 := by simp [probRelNeg_def]
  have hghom : IsPositivelyHomogeneousOn (probBox ux uy) (raySecant (probBox ux uy) probRelNeg) :=
    (isPositivelyHomogeneousOn_raySecant_iff_map_zero hP_poly.isCompact h0P probRelNeg).mpr hf0
  have henv := isConvexEnvelopeOn_raySecant hP_poly hP_int
    (Or.inl (by norm_num [finrank_euclideanSpace_fin])) hf_cont hf_diff hf_ray hf_facet hghom
  have henv_neg : Convex.IsConvexEnvelopeOn (probBox ux uy) (-probRel)
      (-probRelConcaveEnvelope ux uy) := by
    have heq_f : -probRel = probRelNeg := by ext p; simp [probRel]
    rw [heq_f]
    exact henv.congr (Set.eqOn_refl _ _) (probRelNeg_raySecant_eq hux0 hux1 huy0 huy1)
  exact Convex.isConvexEnvelopeOn_neg_iff.mp henv_neg

private lemma rayExit_probBox_mem_tri {ux uy : ℝ}
    (hux0 : 0 < ux) (hux1 : ux ≤ 1) (huy0 : 0 < uy) (huy1 : uy ≤ 1)
    {S : Set E2} (hS_sub : S ⊆ probBox ux uy)
    (hS_scale : ∀ v ∈ S, ∀ α : ℝ, 0 ≤ α → α • v ∈ probBox ux uy → α • v ∈ S)
    (h0S : (0 : E2) ∈ S) {gTri : E2 → ℝ}
    (hg_eq : Set.EqOn gTri (probRelConcaveEnvelope ux uy) S)
    (hg_conc : ConcaveOn ℝ S gTri)
    (henv : Convex.IsConcaveEnvelopeOn (probBox ux uy) probRel (probRelConcaveEnvelope ux uy)) :
    Convex.IsConcaveEnvelopeOn S probRel gTri := by
  let P : Set E2 := {p | 0 ≤ p 0 ∧ p 0 ≤ ux ∧ 0 ≤ p 1 ∧ p 1 ≤ uy}
  have hP_eq : probBox ux uy = P := by ext x; simp [probBox_def, P, mem_Icc]; tauto
  have hP_poly : Convex.IsPolytope (probBox ux uy) := by
    rw [hP_eq]; exact isPolytope_box2_e2 hux0 huy0
  refine ⟨⟨hg_conc, fun v hvS ↦ by
    rw [hg_eq hvS]
    exact henv.1.2 v (hS_sub hvS)⟩, fun h hh v hvS ↦ ?_⟩
  rw [hg_eq hvS]
  by_cases hv : v = 0
  · subst hv
    have h0_eq : probRelConcaveEnvelope ux uy 0 = probRel 0 := by
      simp [probRelConcaveEnvelope_def, probRel_def]
    rw [h0_eq]
    exact hh.2 0 h0S
  · have hvP := hS_sub hvS
    have hwm := rayWeight_mem_Icc hP_poly.isCompact hvP hv
    have hcomb := rayWeight_comb hP_poly.isCompact hvP hv
    have hent0 : rayEntry (probBox ux uy) v = 0 := rayEntry_eq_zero_of_zero_mem
      (by simp [hux0.le, huy0.le]) v
    have hex_P := rayExit_mem hP_poly.isCompact hvP hv
    have hex_sc := rayExitScalar_pos hP_poly.isCompact hvP hv
    have hex_S : rayExit (probBox ux uy) v ∈ S :=
      hS_scale v hvS _ hex_sc.le (by simpa [rayExit_def] using hex_P)
    have hineq := hh.1.2 h0S hex_S hwm.1 (sub_nonneg.mpr hwm.2) (add_sub_cancel _ _)
    have hcomb0 : rayWeight (probBox ux uy) v • (0 : E2) +
        (1 - rayWeight (probBox ux uy) v) • rayExit (probBox ux uy) v = v := by
      simpa [hent0] using hcomb
    rw [hcomb0] at hineq
    simp only [smul_eq_mul] at hineq
    have hmaj : rayWeight (probBox ux uy) v * h 0 +
        (1 - rayWeight (probBox ux uy) v) * h (rayExit (probBox ux uy) v) ≥
        rayWeight (probBox ux uy) v * probRel 0 +
        (1 - rayWeight (probBox ux uy) v) * probRel (rayExit (probBox ux uy) v) :=
      add_le_add (mul_le_mul_of_nonneg_left (hh.2 0 h0S) hwm.1)
        (mul_le_mul_of_nonneg_left (hh.2 _ hex_S) (sub_nonneg.mpr hwm.2))
    have hbox_eq : probRelConcaveEnvelope ux uy v =
        rayWeight (probBox ux uy) v * probRel 0 +
        (1 - rayWeight (probBox ux uy) v) * probRel (rayExit (probBox ux uy) v) := by
      have hsec := probRelNeg_raySecant_eq hux0 hux1 huy0 huy1 hvP
      rw [raySecant_of_ne_zero hv, hent0] at hsec
      have h0_neg : probRelNeg 0 = 0 := by simp [probRelNeg_def]
      have h0_pos : probRel 0 = 0 := by simp [probRel_def]
      rw [h0_neg, mul_zero, zero_add] at hsec
      rw [h0_pos, mul_zero, zero_add]
      have heq_neg := neg_eq_iff_eq_neg.mp hsec.symm
      rw [heq_neg]
      simp [probRel]
    linarith [hineq, hmaj, hbox_eq]

/-- **Example 4 (upper triangle)**: concave envelope of `probRel` on
`probTriUpper ux uy = {(x, y) ∈ [0, ux] × [0, uy] | uy * x ≤ ux * y}`. -/
theorem example_prob_concaveEnvelope_triUpper {ux uy : ℝ}
    (hux0 : 0 < ux) (hux1 : ux ≤ 1) (huy0 : 0 < uy) (huy1 : uy ≤ 1) :
    Convex.IsConcaveEnvelopeOn (probTriUpper ux uy) probRel
      (fun p ↦ (p 0 * p 1) / (p 0 + p 1 - p 0 * uy)) := by
  have henv := example_prob_concaveEnvelope hux0 hux1 huy0 huy1
  have hS_conv : Convex ℝ (probTriUpper ux uy) := by
    refine fun x hx y hy a b ha hb hab ↦ ⟨convex_probBox ux uy hx.1 hy.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  have heq : Set.EqOn (fun p : E2 ↦ (p 0 * p 1) / (p 0 + p 1 - p 0 * uy))
      (probRelConcaveEnvelope ux uy) (probTriUpper ux uy) := fun p hp ↦ by
    rw [probRelConcaveEnvelope_def]
    split_ifs with hle
    · rfl
    · exact absurd hp.2 hle
  have hconc : ConcaveOn ℝ (probTriUpper ux uy)
      (fun p : E2 ↦ (p 0 * p 1) / (p 0 + p 1 - p 0 * uy)) :=
    (henv.1.1.subset (fun _ (hx : _ ∈ probTriUpper ux uy) ↦ hx.1) hS_conv).congr
      fun _ h ↦ (heq h).symm
  have h0S : (0 : E2) ∈ probTriUpper ux uy := ⟨by simp [hux0.le, huy0.le], by simp⟩
  refine rayExit_probBox_mem_tri hux0 hux1 huy0 huy1
    (fun _ (hx : _ ∈ probTriUpper ux uy) ↦ hx.1) ?_ h0S heq hconc henv
  intro v hv α hα hαP
  refine ⟨hαP, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul]
  nlinarith [hv.2]

/-- **Example 4 (lower triangle)**: concave envelope of `probRel` on
`probTriLower ux uy = {(x, y) ∈ [0, ux] × [0, uy] | ux * y ≤ uy * x}`. -/
theorem example_prob_concaveEnvelope_triLower {ux uy : ℝ}
    (hux0 : 0 < ux) (hux1 : ux ≤ 1) (huy0 : 0 < uy) (huy1 : uy ≤ 1) :
    Convex.IsConcaveEnvelopeOn (probTriLower ux uy) probRel
      (fun p ↦ (p 0 * p 1) / (p 0 + p 1 - ux * p 1)) := by
  have henv := example_prob_concaveEnvelope hux0 hux1 huy0 huy1
  have hS_conv : Convex ℝ (probTriLower ux uy) := by
    refine fun x hx y hy a b ha hb hab ↦ ⟨convex_probBox ux uy hx.1 hy.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  have heq : Set.EqOn (fun p : E2 ↦ (p 0 * p 1) / (p 0 + p 1 - ux * p 1))
      (probRelConcaveEnvelope ux uy) (probTriLower ux uy) := fun p hp ↦ by
    rw [probRelConcaveEnvelope_def]
    split_ifs with hle
    · have heq' : uy * p 0 = ux * p 1 := le_antisymm hle hp.2
      dsimp only
      rw [← heq', mul_comm uy (p 0)]
    · rfl
  have hconc : ConcaveOn ℝ (probTriLower ux uy)
      (fun p : E2 ↦ (p 0 * p 1) / (p 0 + p 1 - ux * p 1)) :=
    (henv.1.1.subset (fun _ (hx : _ ∈ probTriLower ux uy) ↦ hx.1) hS_conv).congr
      fun _ h ↦ (heq h).symm
  have h0S : (0 : E2) ∈ probTriLower ux uy := ⟨by simp [hux0.le, huy0.le], by simp⟩
  refine rayExit_probBox_mem_tri hux0 hux1 huy0 huy1
    (fun _ (hx : _ ∈ probTriLower ux uy) ↦ hx.1) ?_ h0S heq hconc henv
  intro v hv α hα hαP
  refine ⟨hαP, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul]
  nlinarith [hv.2]

end Example4

/-! ### 2. Example 5: Repaired Rational Example on `x > 0` -/

section Example5

/-- Positive-`x` locus `ratPolytopePos = {p ∈ ratPolytope | 0 < p.1}` of the Section 4 rational
example. -/
@[expose]
def ratPolytopePos : Set (ℝ × ℝ) := {p ∈ ratPolytope | 0 < p.1}

theorem ratPolytopePos_def : ratPolytopePos = {p ∈ ratPolytope | 0 < p.1} := rfl

@[simp]
theorem mem_ratPolytopePos_iff {p : ℝ × ℝ} :
    p ∈ ratPolytopePos ↔ p ∈ ratPolytope ∧ 0 < p.1 := Iff.rfl

private lemma convex_ratPolytopePos : Convex ℝ ratPolytopePos := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hpR, hp0⟩ := hp
  obtain ⟨hqR, hq0⟩ := hq
  rw [ratPolytope_def] at hpR hqR
  refine ⟨?_, ?_⟩
  · rw [ratPolytope_def]
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨by nlinarith [hpR.1, hqR.1], by nlinarith [hpR.2.1, hqR.2.1], ?_, ?_⟩
    · have : a * (p.1 + p.2) + b * (q.1 + q.2) ≥ a * 1 + b * 1 := by
        nlinarith [hpR.2.2.1, hqR.2.2.1]
      linarith
    · have : a * (p.1 + p.2) + b * (q.1 + q.2) ≤ a * 2 + b * 2 := by
        nlinarith [hpR.2.2.2, hqR.2.2.2]
      linarith
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hq0
    · nlinarith [mul_pos ha_pos hp0, mul_nonneg hb hq0.le]

private lemma ratFn_eq_persp_add {p : ℝ × ℝ} (hx : 0 < p.1) (hxy : 0 < p.1 + p.2) :
    ratFn p = p.2 ^ 2 / p.1 +
      p.1 ^ 2 * p.2 * (p.1 + p.2 - 1) * (2 - p.1 - p.2) / (p.1 + p.2) ^ 2 := by
  rw [ratFn_def]
  field_simp [hx.ne', hxy.ne']
  ring

/-- **Example 5 (ray-concavity)**: `ratFn` is ray-concave on `ratPolytopePos`. -/
theorem example_rational_isRayConcaveOn : IsRayConcaveOn ratPolytopePos ratFn := by
  rw [isRayConcaveOn_def]
  intro v hv
  obtain ⟨hvR, hvx⟩ := hv
  rw [ratPolytope_def] at hvR
  have hv2_nn : 0 ≤ v.2 := hvR.2.1
  have hconv_seg : Convex ℝ (raySet v ∩ ratPolytopePos) := by
    refine Convex.inter ?_ convex_ratPolytopePos
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ a b ha hb _
    exact ⟨a * α + b * β, by positivity, by rw [add_smul, smul_smul, smul_smul]⟩
  let s : ℝ := v.1 + v.2
  have hs_pos : 0 < s := by dsimp [s]; linarith [hvR.2.2.1]
  let c : ℝ := v.1 ^ 2 * v.2 / s ^ 3
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  let I : Set ℝ := {u : ℝ | 1 ≤ u}
  have hcubic : ConcaveOn ℝ I (fun u : ℝ ↦ -(u ^ 3) + 3 * u ^ 2 - 2 * u) := by
    refine ⟨convex_Ici 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [← sub_nonneg]
    have hid : (-(a * u₁ + b * u₂) ^ 3 + 3 * (a * u₁ + b * u₂) ^ 2 - 2 * (a * u₁ + b * u₂)) -
        (a * (-(u₁ ^ 3) + 3 * u₁ ^ 2 - 2 * u₁) + b * (-(u₂ ^ 3) + 3 * u₂ ^ 2 - 2 * u₂)) =
        a * b * (u₁ - u₂) ^ 2 * ((a + 1) * (u₁ - 1) + (b + 1) * (u₂ - 1)) := by
      have ha1 : a = 1 - b := by linarith
      subst ha1
      ring
    rw [hid]
    have h1 : 0 ≤ u₁ - 1 := sub_nonneg.mpr hu₁
    have h2 : 0 ≤ u₂ - 1 := sub_nonneg.mpr hu₂
    positivity
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hmaps : MapsTo L (raySet v ∩ ratPolytopePos) I := fun w hw ↦ by
    obtain ⟨hwR, _⟩ := hw.2
    exact (ratPolytope_def ▸ hwR).2.2.1
  have hconc_cube := (hcubic.comp_linearMap L).subset hmaps hconv_seg
  have hconc_scaled : ConcaveOn ℝ (raySet v ∩ ratPolytopePos)
      (fun w ↦ c * (-(L w ^ 3) + 3 * L w ^ 2 - 2 * L w)) := by
    refine ⟨hconv_seg, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hineq := hconc_cube.2 hx hy ha hb hab
    simp only [Function.comp_def, smul_eq_mul] at hineq ⊢
    have hmul := mul_le_mul_of_nonneg_left hineq hc_nn
    linarith
  let linTerm : (ℝ × ℝ) →ₗ[ℝ] ℝ := (v.2 ^ 2 / (v.1 * s)) • L
  have hconc_all := (LinearMap.concaveOn linTerm hconv_seg).add hconc_scaled
  refine hconc_all.congr fun w hw ↦ ?_
  obtain ⟨α, hα0, rfl⟩ := hw.1
  obtain ⟨hwR, hwx⟩ := hw.2
  rw [ratPolytope_def] at hwR
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα0 with rfl | h
    · simp at hwx
    · exact h
  have hLw : L (α • v) = α * s := by simp [L, s, smul_eq_mul]
  have hlin_val : linTerm (α • v) = α * (v.2 ^ 2 / v.1) := by
    simp only [linTerm, LinearMap.smul_apply, smul_eq_mul, hLw]
    field_simp [hs_pos.ne']
  dsimp only [Pi.add_apply]
  rw [hlin_val, hLw, ratFn_eq_persp_add hwx (by linarith [hwR.2.2.1])]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  dsimp [c, s]
  field_simp [hvx.ne', hα_pos.ne', hs_pos.ne']
  ring

/-- **Example 5 (convex envelope)**: `fun (x, y) ↦ y ^ 2 / x` is the convex envelope of `ratFn`
on `ratPolytopePos = {p ∈ ratPolytope | 0 < p.1}`. -/
theorem example_rational_convexEnvelope :
    Convex.IsConvexEnvelopeOn ratPolytopePos ratFn (fun p ↦ p.2 ^ 2 / p.1) := by
  refine ⟨⟨⟨convex_ratPolytopePos, fun p hp q hq a b ha hb hab ↦ ?_⟩, fun p hp ↦ ?_⟩,
    fun h hh p hp ↦ ?_⟩
  · have hp0 : 0 < p.1 := hp.2
    have hq0 : 0 < q.1 := hq.2
    have hden : 0 < a * p.1 + b * q.1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hq0
      · nlinarith [mul_pos ha_pos hp0]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [← sub_nonneg]
    have hid : a * (p.2 ^ 2 / p.1) + b * (q.2 ^ 2 / q.1) -
        (a * p.2 + b * q.2) ^ 2 / (a * p.1 + b * q.1) =
        a * b * (q.1 * p.2 - p.1 * q.2) ^ 2 / (p.1 * q.1 * (a * p.1 + b * q.1)) := by
      have ha1 : a = 1 - b := by linarith
      subst ha1
      field_simp [hp0.ne', hq0.ne', hden.ne']
      ring
    rw [hid]
    positivity
  · obtain ⟨hpR, hpx⟩ := hp
    rw [ratPolytope_def] at hpR
    rw [ratFn_eq_persp_add hpx (by linarith [hpR.2.2.1])]
    have hdiff : 0 ≤ p.1 ^ 2 * p.2 * (p.1 + p.2 - 1) * (2 - p.1 - p.2) / (p.1 + p.2) ^ 2 := by
      have h1 : 0 ≤ p.1 + p.2 - 1 := by linarith [hpR.2.2.1]
      have h2 : 0 ≤ 2 - p.1 - p.2 := by linarith [hpR.2.2.2]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg p.1) hpR.2.1) h1) h2)
        (sq_nonneg _)
    linarith
  · obtain ⟨hpR, hpx⟩ := hp
    rw [ratPolytope_def] at hpR
    let s : ℝ := p.1 + p.2
    have hs_pos : 0 < s := by dsimp [s]; linarith [hpR.2.2.1]
    have h2s_pos : 0 < 2 * s⁻¹ := mul_pos two_pos (inv_pos.mpr hs_pos)
    let vMinus : ℝ × ℝ := s⁻¹ • p
    let vPlus : ℝ × ℝ := (2 * s⁻¹) • p
    have hvMinus_mem : vMinus ∈ ratPolytopePos := by
      refine ⟨⟨by
        simp only [vMinus, Prod.smul_fst, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hs_pos.le) hpR.1, by
        simp only [vMinus, Prod.smul_snd, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hs_pos.le) hpR.2.1,
        ?_, ?_⟩, ?_⟩
      · simp only [vMinus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← mul_add, inv_mul_cancel₀ hs_pos.ne']
      · simp only [vMinus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← mul_add, inv_mul_cancel₀ hs_pos.ne']; norm_num
      · simp only [vMinus, Prod.smul_fst, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hs_pos) hpx
    have hvPlus_mem : vPlus ∈ ratPolytopePos := by
      refine ⟨⟨by
        simp only [vPlus, Prod.smul_fst, smul_eq_mul]
        exact mul_nonneg h2s_pos.le hpR.1, by
        simp only [vPlus, Prod.smul_snd, smul_eq_mul]
        exact mul_nonneg h2s_pos.le hpR.2.1,
        ?_, ?_⟩, ?_⟩
      · simp only [vPlus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← mul_add, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]; norm_num
      · simp only [vPlus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← mul_add, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
      · simp only [vPlus, Prod.smul_fst, smul_eq_mul]
        exact mul_pos h2s_pos hpx
    have hcomb : (2 - s) • vMinus + (s - 1) • vPlus = p := by
      dsimp only [vMinus, vPlus]
      rw [smul_smul, smul_smul, ← add_smul]
      have hsc : (2 - s) * s⁻¹ + (s - 1) * (2 * s⁻¹) = 1 := by
        field_simp [hs_pos.ne']; ring
      rw [hsc, one_smul]
    have h2s : 0 ≤ 2 - s := by dsimp [s]; linarith [hpR.2.2.2]
    have hs1 : 0 ≤ s - 1 := by dsimp [s]; linarith [hpR.2.2.1]
    have hsum : (2 - s) + (s - 1) = 1 := by ring
    have hineq := hh.1.2 hvMinus_mem hvPlus_mem h2s hs1 hsum
    rw [hcomb] at hineq
    have hfm : ratFn vMinus = vMinus.2 ^ 2 / vMinus.1 := by
      rw [ratFn_eq_persp_add hvMinus_mem.2 (by
        dsimp [vMinus]; rw [← mul_add, inv_mul_cancel₀ hs_pos.ne']; norm_num)]
      have hsum1 : vMinus.1 + vMinus.2 - 1 = 0 := by
        simp only [vMinus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [← mul_add, inv_mul_cancel₀ hs_pos.ne', sub_self]
      rw [hsum1]; simp
    have hfp : ratFn vPlus = vPlus.2 ^ 2 / vPlus.1 := by
      rw [ratFn_eq_persp_add hvPlus_mem.2 (by
        dsimp [vPlus]
        rw [← mul_add, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]; norm_num)]
      have hsum2 : 2 - vPlus.1 - vPlus.2 = 0 := by
        simp only [vPlus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have : 2 * s⁻¹ * p.1 + 2 * s⁻¹ * p.2 = 2 := by
          rw [← mul_add, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
        linarith
      rw [hsum2]; simp
    have hm_val : vMinus.2 ^ 2 / vMinus.1 = (p.2 ^ 2 / p.1) / s := by
      dsimp [vMinus]; field_simp [hpx.ne', hs_pos.ne']
    have hp_val : vPlus.2 ^ 2 / vPlus.1 = 2 * (p.2 ^ 2 / p.1) / s := by
      dsimp [vPlus]; field_simp [hpx.ne', hs_pos.ne']
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_left ((hh.2 vMinus hvMinus_mem).trans_eq hfm) h2s)
      (mul_le_mul_of_nonneg_left ((hh.2 vPlus hvPlus_mem).trans_eq hfp) hs1)
    have hlin : (2 - s) * (vMinus.2 ^ 2 / vMinus.1) + (s - 1) * (vPlus.2 ^ 2 / vPlus.1) =
        p.2 ^ 2 / p.1 := by
      rw [hm_val, hp_val]
      field_simp [hs_pos.ne']
      ring
    simp only [smul_eq_mul] at hineq
    linarith [hineq, hbound, hlin]

end Example5

/-! ### 3. Example 6: Three-Dimensional Cobb–Douglas Concavity -/

section Example6

/-- Three-dimensional Cobb–Douglas production function
`f(x₁, x₂, x₃) = A * x₁ ^ α₁ * x₂ ^ α₂ * x₃ ^ α₃` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def cobbDouglas3 (A α₁ α₂ α₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A * (x 0) ^ α₁ * (x 1) ^ α₂ * (x 2) ^ α₃

theorem cobbDouglas3_def (A α₁ α₂ α₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cobbDouglas3 A α₁ α₂ α₃ x = A * (x 0) ^ α₁ * (x 1) ^ α₂ * (x 2) ^ α₃ := rfl

/-- Axis-aligned 3D box `[l 0, u 0] × [l 1, u 1] × [l 2, u 2]` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
def box3 (l u : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, l i ≤ x i ∧ x i ≤ u i}

theorem box3_def (l u : Fin 3 → ℝ) :
    box3 l u = {x | ∀ i : Fin 3, l i ≤ x i ∧ x i ≤ u i} := rfl

@[simp]
theorem mem_box3_iff {l u : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ box3 l u ↔ ∀ i : Fin 3, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

private lemma convex_box3 (l u : Fin 3 → ℝ) : Convex ℝ (box3 l u) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hl : a * l i + b * l i = l i := by rw [← add_mul, hab, one_mul]
  have hu : a * u i + b * u i = u i := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

private lemma cobbDouglas2_ineq {α β x₁ y₁ x₂ y₂ a b : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (x₁ ^ α * y₁ ^ β) + b * (x₂ ^ α * y₂ ^ β) ≤
      (a * x₁ + b * x₂) ^ α * (a * y₁ + b * y₂) ^ β := by
  set z : ℝ := a * x₁ + b * x₂
  set w : ℝ := a * y₁ + b * y₂
  have hz_nn : 0 ≤ z := by positivity
  have hw_nn : 0 ≤ w := by positivity
  rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
  · have hax₁ : a * x₁ = 0 := by nlinarith
    have hbx₂ : b * x₂ = 0 := by nlinarith
    have h1 : a * (x₁ ^ α * y₁ ^ β) = 0 := by
      rcases mul_eq_zero.mp hax₁ with rfl | rfl
      · simp
      · simp [Real.zero_rpow hα.ne']
    have h2 : b * (x₂ ^ α * y₂ ^ β) = 0 := by
      rcases mul_eq_zero.mp hbx₂ with rfl | rfl
      · simp
      · simp [Real.zero_rpow hα.ne']
    rw [h1, h2, add_zero]
    positivity
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · have hay₁ : a * y₁ = 0 := by nlinarith
    have hby₂ : b * y₂ = 0 := by nlinarith
    have h1 : a * (x₁ ^ α * y₁ ^ β) = 0 := by
      rcases mul_eq_zero.mp hay₁ with rfl | rfl
      · simp
      · simp [Real.zero_rpow hβ.ne']
    have h2 : b * (x₂ ^ α * y₂ ^ β) = 0 := by
      rcases mul_eq_zero.mp hby₂ with rfl | rfl
      · simp
      · simp [Real.zero_rpow hβ.ne']
    rw [h1, h2, add_zero]
    positivity
  let γ : ℝ := 1 - α - β
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith
  have hsum : α + β + γ = 1 := by dsimp [γ]; ring
  have hg1 := Real.geom_mean_le_arith_mean3_weighted hα.le hβ.le hγ
    (div_nonneg hx₁ hz_pos.le) (div_nonneg hy₁ hw_pos.le) zero_le_one hsum
  have hg2 := Real.geom_mean_le_arith_mean3_weighted hα.le hβ.le hγ
    (div_nonneg hx₂ hz_pos.le) (div_nonneg hy₂ hw_pos.le) zero_le_one hsum
  rw [Real.one_rpow, mul_one, mul_one] at hg1 hg2
  have hcomb : a * ((x₁ / z) ^ α * (y₁ / w) ^ β) + b * ((x₂ / z) ^ α * (y₂ / w) ^ β) ≤ 1 := by
    have hmul := add_le_add (mul_le_mul_of_nonneg_left hg1 ha) (mul_le_mul_of_nonneg_left hg2 hb)
    have hrhs : a * (α * (x₁ / z) + β * (y₁ / w) + γ) +
        b * (α * (x₂ / z) + β * (y₂ / w) + γ) = 1 := by
      calc
        a * (α * (x₁ / z) + β * (y₁ / w) + γ) + b * (α * (x₂ / z) + β * (y₂ / w) + γ)
            = α * ((a * x₁ + b * x₂) / z) + β * ((a * y₁ + b * y₂) / w) + (a + b) * γ := by ring
        _ = α * 1 + β * 1 + 1 * γ := by
            change α * (z / z) + β * (w / w) + (a + b) * γ = _
            rw [div_self hz_pos.ne', div_self hw_pos.ne', hab]
        _ = 1 := by linarith
    linarith
  have hm := mul_le_mul_of_nonneg_right hcomb (mul_nonneg (Real.rpow_nonneg hz_pos.le α)
    (Real.rpow_nonneg hw_pos.le β))
  rw [one_mul] at hm
  have hrw1 : (x₁ / z) ^ α * (y₁ / w) ^ β * (z ^ α * w ^ β) = x₁ ^ α * y₁ ^ β := by
    rw [Real.div_rpow hx₁ hz_pos.le, Real.div_rpow hy₁ hw_pos.le]
    have hzα : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz_pos α).ne'
    have hwβ : w ^ β ≠ 0 := (Real.rpow_pos_of_pos hw_pos β).ne'
    field_simp [hzα, hwβ]
  have hrw2 : (x₂ / z) ^ α * (y₂ / w) ^ β * (z ^ α * w ^ β) = x₂ ^ α * y₂ ^ β := by
    rw [Real.div_rpow hx₂ hz_pos.le, Real.div_rpow hy₂ hw_pos.le]
    have hzα : z ^ α ≠ 0 := (Real.rpow_pos_of_pos hz_pos α).ne'
    have hwβ : w ^ β ≠ 0 := (Real.rpow_pos_of_pos hw_pos β).ne'
    field_simp [hzα, hwβ]
  calc
    a * (x₁ ^ α * y₁ ^ β) + b * (x₂ ^ α * y₂ ^ β)
        = a * ((x₁ / z) ^ α * (y₁ / w) ^ β * (z ^ α * w ^ β)) +
            b * ((x₂ / z) ^ α * (y₂ / w) ^ β * (z ^ α * w ^ β)) := by rw [hrw1, hrw2]
    _ = (a * ((x₁ / z) ^ α * (y₁ / w) ^ β) + b * ((x₂ / z) ^ α * (y₂ / w) ^ β)) *
          (z ^ α * w ^ β) := by ring
    _ ≤ z ^ α * w ^ β := hm

private lemma isPolytope_box3 {l u : Fin 3 → ℝ} (hlu : ∀ i, l i < u i) :
    Convex.IsPolytope (box3 l u) := by
  let ls : Fin 6 → StrongDual ℝ E3 := ![
    -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
    -EuclideanSpace.proj 1, EuclideanSpace.proj 1,
    -EuclideanSpace.proj 2, EuclideanSpace.proj 2]
  let cs : Fin 6 → ℝ := ![-l 0, u 0, -l 1, u 1, -l 2, u 2]
  let R : ℝ := max (max |l 0| |u 0|) (max (max |l 1| |u 1|) (max |l 2| |u 2|))
  have hbdd : Bornology.IsBounded (box3 l u) := by
    refine Metric.isBounded_iff_subset_closedBall (c := (0 : E3)).mpr ⟨3 * R + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbd : ∀ i : Fin 3, |x i| ≤ R := fun i ↦ by
      have hi := hx i
      have hab : |x i| ≤ max |l i| |u i| := abs_le.mpr
        ⟨by linarith [neg_abs_le (l i), le_max_left |l i| |u i|],
         by linarith [le_abs_self (u i), le_max_right |l i| |u i|]⟩
      fin_cases i
      · exact hab.trans (le_max_left _ _)
      · exact hab.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact hab.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0sq : (x 0) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp (hbd 0)]
    have h1sq : (x 1) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp (hbd 1)]
    have h2sq : (x 2) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp (hbd 2)]
    have hR : 0 ≤ R := le_trans (abs_nonneg (l 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hle : ‖x‖ ^ 2 ≤ (3 * R + 1) ^ 2 := by nlinarith
    nlinarith [norm_nonneg x]
  refine isPolytope_of_halfspace_bounded3 ls cs ?_
    ⟨WithLp.toLp 2 ![l 0, l 1, l 2], fun i ↦ by fin_cases i <;> simp [(hlu _).le]⟩ hbdd
  ext x
  constructor
  · intro hx i; fin_cases i <;>
      simp [ls, cs, (hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2, (hx 2).1, (hx 2).2]
  · intro hx i; fin_cases i
    · exact ⟨by simpa [ls, cs] using hx 0, by simpa [ls, cs] using hx 1⟩
    · exact ⟨by simpa [ls, cs] using hx 2, by simpa [ls, cs] using hx 3⟩
    · exact ⟨by simpa [ls, cs] using hx 4, by simpa [ls, cs] using hx 5⟩

private lemma interior_box3 {l u : Fin 3 → ℝ} (hlu : ∀ i, l i < u i) :
    (interior (box3 l u)).Nonempty := by
  let z : E3 := WithLp.toLp 2 ![(l 0 + u 0) / 2, (l 1 + u 1) / 2, (l 2 + u 2) / 2]
  let r : ℝ := min ((u 0 - l 0) / 2) (min ((u 1 - l 1) / 2) ((u 2 - l 2) / 2))
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr (hlu 0)))
    (lt_min (half_pos (sub_pos.mpr (hlu 1))) (half_pos (sub_pos.mpr (hlu 2))))
  refine ⟨z, mem_interior_of_ball3 hr fun x hx i ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hi : |x i - z i| < r := lt_of_le_of_lt (PiLp.norm_apply_le (x - z) i) hx
  obtain ⟨hil, hiu⟩ := abs_lt.mp hi
  fin_cases i <;> dsimp [z] at hil hiu ⊢
  · have : r ≤ (u 0 - l 0) / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  · have : r ≤ (u 1 - l 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith, by linarith⟩
  · have : r ≤ (u 2 - l 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

private lemma concaveOn_cobbDouglas3_fix0 {A α₁ α₂ α₃ c : ℝ} {S : Set E3}
    (hA : 0 ≤ A) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα₂₃ : α₂ + α₃ < 1) (hc : 0 ≤ c)
    (hS_conv : Convex ℝ S) (hS_nn : ∀ x ∈ S, ∀ j, 0 ≤ x j) (hfix : ∀ x ∈ S, x 0 = c) :
    ConcaveOn ℝ S (cobbDouglas3 A α₁ α₂ α₃) := by
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a * x 0 + b * y 0 = c := by rw [hfix x hx, hfix y hy, ← add_mul, hab, one_mul]
  simp only [cobbDouglas3_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [hcomb, hfix x hx, hfix y hy]
  have hineq := cobbDouglas2_ineq hα₂ hα₃ hα₂₃ (hS_nn x hx 1) (hS_nn x hx 2)
    (hS_nn y hy 1) (hS_nn y hy 2) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg hA (Real.rpow_nonneg hc α₁))
  linarith

private lemma concaveOn_cobbDouglas3_fix1 {A α₁ α₂ α₃ c : ℝ} {S : Set E3}
    (hA : 0 ≤ A) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₁₃ : α₁ + α₃ < 1) (hc : 0 ≤ c)
    (hS_conv : Convex ℝ S) (hS_nn : ∀ x ∈ S, ∀ j, 0 ≤ x j) (hfix : ∀ x ∈ S, x 1 = c) :
    ConcaveOn ℝ S (cobbDouglas3 A α₁ α₂ α₃) := by
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a * x 1 + b * y 1 = c := by rw [hfix x hx, hfix y hy, ← add_mul, hab, one_mul]
  simp only [cobbDouglas3_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [hcomb, hfix x hx, hfix y hy]
  have hineq := cobbDouglas2_ineq hα₁ hα₃ hα₁₃ (hS_nn x hx 0) (hS_nn x hx 2)
    (hS_nn y hy 0) (hS_nn y hy 2) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg hA (Real.rpow_nonneg hc α₂))
  linarith

private lemma concaveOn_cobbDouglas3_fix2 {A α₁ α₂ α₃ c : ℝ} {S : Set E3}
    (hA : 0 ≤ A) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₁₂ : α₁ + α₂ < 1) (hc : 0 ≤ c)
    (hS_conv : Convex ℝ S) (hS_nn : ∀ x ∈ S, ∀ j, 0 ≤ x j) (hfix : ∀ x ∈ S, x 2 = c) :
    ConcaveOn ℝ S (cobbDouglas3 A α₁ α₂ α₃) := by
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : a * x 2 + b * y 2 = c := by rw [hfix x hx, hfix y hy, ← add_mul, hab, one_mul]
  simp only [cobbDouglas3_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [hcomb, hfix x hx, hfix y hy]
  have hineq := cobbDouglas2_ineq hα₁ hα₂ hα₁₂ (hS_nn x hx 0) (hS_nn x hx 1)
    (hS_nn y hy 0) (hS_nn y hy 1) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hineq (mul_nonneg hA (Real.rpow_nonneg hc α₃))
  linarith

/-- **Example 6 (positive box via Corollary 1)**: on any positive box
`box3 l u ⊆ ℝ³_+` (`0 < l i < u i`), the 3-dimensional Cobb–Douglas function `cobbDouglas3` with
`0 ≤ A`, `0 < α₁, α₂, α₃`, and `α₁ + α₂ + α₃ = 1` is concave. -/
theorem example_cobbDouglas3_concaveOn_posBox {A α₁ α₂ α₃ : ℝ} {l u : Fin 3 → ℝ}
    (hA : 0 ≤ A) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hsum : α₁ + α₂ + α₃ = 1)
    (hl : ∀ i, 0 < l i) (hlu : ∀ i, l i < u i) :
    ConcaveOn ℝ (box3 l u) (cobbDouglas3 A α₁ α₂ α₃) := by
  have hP_poly := isPolytope_box3 hlu
  have hP_int := interior_box3 hlu
  have hf_diff : ContDiffOn ℝ 1 (cobbDouglas3 A α₁ α₂ α₃) (box3 l u) := fun x hx ↦ by
    have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le (hl i) (hx i).1
    have hc0 : ContDiffAt ℝ 1 (fun y : E3 ↦ (y 0) ^ α₁) x :=
      (Real.contDiffAt_rpow_const_of_ne (hx_pos 0).ne').comp x
        (EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3).contDiff.contDiffAt
    have hc1 : ContDiffAt ℝ 1 (fun y : E3 ↦ (y 1) ^ α₂) x :=
      (Real.contDiffAt_rpow_const_of_ne (hx_pos 1).ne').comp x
        (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3).contDiff.contDiffAt
    have hc2 : ContDiffAt ℝ 1 (fun y : E3 ↦ (y 2) ^ α₃) x :=
      (Real.contDiffAt_rpow_const_of_ne (hx_pos 2).ne').comp x
        (EuclideanSpace.proj (2 : Fin 3) : StrongDual ℝ E3).contDiff.contDiffAt
    exact (((contDiffAt_const.mul hc0).mul hc1).mul hc2).contDiffWithinAt
  have hf_hom : IsPositivelyHomogeneousOn (box3 l u) (cobbDouglas3 A α₁ α₂ α₃) := by
    intro v hv t ht _
    have hv0 : 0 ≤ v 0 := (hl 0).le.trans (hv 0).1
    have hv1 : 0 ≤ v 1 := (hl 1).le.trans (hv 1).1
    have hv2 : 0 ≤ v 2 := (hl 2).le.trans (hv 2).1
    simp only [cobbDouglas3_def, PiLp.smul_apply, smul_eq_mul,
      Real.mul_rpow ht.le hv0, Real.mul_rpow ht.le hv1, Real.mul_rpow ht.le hv2]
    calc
      A * (t ^ α₁ * v 0 ^ α₁) * (t ^ α₂ * v 1 ^ α₂) * (t ^ α₃ * v 2 ^ α₃)
          = (t ^ α₁ * t ^ α₂ * t ^ α₃) * (A * v 0 ^ α₁ * v 1 ^ α₂ * v 2 ^ α₃) := by ring
      _ = t ^ (α₁ + α₂ + α₃) * (A * v 0 ^ α₁ * v 1 ^ α₂ * v 2 ^ α₃) := by
          rw [Real.rpow_add ht, Real.rpow_add ht]
      _ = t * (A * v 0 ^ α₁ * v 1 ^ α₂ * v 2 ^ α₃) := by rw [hsum, Real.rpow_one]
  have hf_facet : ∀ F, Convex.IsFacet (box3 l u) F →
      ConcaveOn ℝ F (cobbDouglas3 A α₁ α₂ α₃) := by
    let ls : Fin 6 → StrongDual ℝ E3 := ![
      -EuclideanSpace.proj 0, EuclideanSpace.proj 0,
      -EuclideanSpace.proj 1, EuclideanSpace.proj 1,
      -EuclideanSpace.proj 2, EuclideanSpace.proj 2]
    let cs : Fin 6 → ℝ := ![-l 0, u 0, -l 1, u 1, -l 2, u 2]
    have hPl : box3 l u = {x | ∀ i, ls i x ≤ cs i} := by
      ext x
      constructor
      · intro hx i; fin_cases i <;>
          simp [ls, cs, (hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2, (hx 2).1, (hx 2).2]
      · intro hx i; fin_cases i
        · exact ⟨by simpa [ls, cs] using hx 0, by simpa [ls, cs] using hx 1⟩
        · exact ⟨by simpa [ls, cs] using hx 2, by simpa [ls, cs] using hx 3⟩
        · exact ⟨by simpa [ls, cs] using hx 4, by simpa [ls, cs] using hx 5⟩
    refine concaveOn_of_tight_hyperplanes ls cs hPl hP_poly.convex fun i ↦ ?_
    have hconv_s : Convex ℝ {x ∈ box3 l u | ls i x = cs i} :=
      hP_poly.convex.inter ((convex_singleton (cs i)).linear_preimage (ls i).toLinearMap)
    have hnn : ∀ x ∈ {x ∈ box3 l u | ls i x = cs i}, ∀ j, 0 ≤ x j :=
      fun x hx j ↦ (hl j).le.trans (hx.1 j).1
    fin_cases i
    · exact concaveOn_cobbDouglas3_fix0 hA hα₂ hα₃ (by linarith) (hl 0).le hconv_s hnn
        fun x hx ↦ by simpa [ls, cs] using hx.2
    · exact concaveOn_cobbDouglas3_fix0 hA hα₂ hα₃ (by linarith) ((hl 0).le.trans (hlu 0).le)
        hconv_s hnn fun x hx ↦ by simpa [ls, cs] using hx.2
    · exact concaveOn_cobbDouglas3_fix1 hA hα₁ hα₃ (by linarith) (hl 1).le hconv_s hnn
        fun x hx ↦ by simpa [ls, cs] using hx.2
    · exact concaveOn_cobbDouglas3_fix1 hA hα₁ hα₃ (by linarith) ((hl 1).le.trans (hlu 1).le)
        hconv_s hnn fun x hx ↦ by simpa [ls, cs] using hx.2
    · exact concaveOn_cobbDouglas3_fix2 hA hα₁ hα₂ (by linarith) (hl 2).le hconv_s hnn
        fun x hx ↦ by simpa [ls, cs] using hx.2
    · exact concaveOn_cobbDouglas3_fix2 hA hα₁ hα₂ (by linarith) ((hl 2).le.trans (hlu 2).le)
        hconv_s hnn fun x hx ↦ by simpa [ls, cs] using hx.2
  exact concaveOn_of_isPositivelyHomogeneousOn hP_poly hP_int hf_diff hf_facet hf_hom

/-- **Example 6 (arbitrary nonnegative box)**: by continuity extension from
`example_cobbDouglas3_concaveOn_posBox`, `cobbDouglas3` is concave on every box `box3 l u ⊆ ℝ³_+`
(`0 ≤ l i`, arbitrary `u`, with `0 ≤ A`, `0 < α₁, α₂, α₃`, and `α₁ + α₂ + α₃ = 1`). -/
theorem example_cobbDouglas3_concaveOn_box {A α₁ α₂ α₃ : ℝ} {l u : Fin 3 → ℝ}
    (hA : 0 ≤ A) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hsum : α₁ + α₂ + α₃ = 1)
    (hl : ∀ i, 0 ≤ l i) :
    ConcaveOn ℝ (box3 l u) (cobbDouglas3 A α₁ α₂ α₃) := by
  let posOrth : Set E3 := {x | ∀ i, 0 < x i}
  let nnOrth : Set E3 := {x | ∀ i, 0 ≤ x i}
  have hconc_pos : ConcaveOn ℝ posOrth (cobbDouglas3 A α₁ α₂ α₃) := by
    refine ⟨fun x hx y hy a b ha hb hab i ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hy i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
    · let l' : Fin 3 → ℝ := fun i ↦ min (x i) (y i) / 2
      let u' : Fin 3 → ℝ := fun i ↦ max (x i) (y i) + 1
      have hl' : ∀ i, 0 < l' i := fun i ↦ half_pos (lt_min (hx i) (hy i))
      have hlu' : ∀ i, l' i < u' i := fun i ↦ by
        have h1 : l' i ≤ x i := (half_le_self (lt_min (hx i) (hy i)).le).trans (min_le_left _ _)
        have h2 : x i < u' i := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
        exact h1.trans_lt h2
      have hxB : x ∈ box3 l' u' := fun i ↦
        ⟨(half_le_self (lt_min (hx i) (hy i)).le).trans (min_le_left _ _),
         (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
      have hyB : y ∈ box3 l' u' := fun i ↦
        ⟨(half_le_self (lt_min (hx i) (hy i)).le).trans (min_le_right _ _),
         (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
      exact (example_cobbDouglas3_concaveOn_posBox hA hα₁ hα₂ hα₃ hsum hl' hlu').2 hxB hyB ha hb hab
  have hnn_closed : IsClosed nnOrth := by
    rw [show nnOrth = ⋂ i : Fin 3, {x : E3 | (0 : ℝ) ≤ x i} by ext; simp [nnOrth]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  have hcl : closure posOrth = nnOrth := by
    refine Subset.antisymm (hnn_closed.closure_subset_iff.mpr fun x hx i ↦ (hx i).le)
      fun x hx ↦ ?_
    let seq : ℕ → E3 := fun k ↦ x + ((k : ℝ) + 1)⁻¹ • WithLp.toLp 2 ![1, 1, 1]
    have hseq_mem : ∀ k : ℕ, seq k ∈ posOrth := fun k i ↦ by
      have hinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have h1 : (![1, 1, 1] : Fin 3 → ℝ) i = 1 := by fin_cases i <;> rfl
      simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1, mul_one]
      linarith [hx i]
    have htend : Tendsto seq atTop (𝓝 x) := by
      have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using
        tendsto_const_nhds.add (hinv_lim.smul_const (WithLp.toLp 2 ![1, 1, 1] : E3))
    exact mem_closure_of_tendsto htend (Eventually.of_forall hseq_mem)
  have hcont : ContinuousOn (fun x ↦ -cobbDouglas3 A α₁ α₂ α₃ x) (closure posOrth) := by
    rw [hcl]
    have hcont_all : Continuous (fun x : E3 ↦ -cobbDouglas3 A α₁ α₂ α₃ x) := by
      refine Continuous.neg ?_
      have hc0 : Continuous (fun x : E3 ↦ (x 0) ^ α₁) :=
        (EuclideanSpace.proj (0 : Fin 3)).continuous.rpow continuous_const fun _ ↦ Or.inr hα₁
      have hc1 : Continuous (fun x : E3 ↦ (x 1) ^ α₂) :=
        (EuclideanSpace.proj (1 : Fin 3)).continuous.rpow continuous_const fun _ ↦ Or.inr hα₂
      have hc2 : Continuous (fun x : E3 ↦ (x 2) ^ α₃) :=
        (EuclideanSpace.proj (2 : Fin 3)).continuous.rpow continuous_const fun _ ↦ Or.inr hα₃
      exact ((continuous_const.mul hc0).mul hc1).mul hc2
    exact hcont_all.continuousOn
  have hconc_nn : ConcaveOn ℝ nnOrth (cobbDouglas3 A α₁ α₂ α₃) := by
    rw [← hcl]
    exact neg_convexOn_iff.mp ((neg_convexOn_iff.mpr hconc_pos).closure_of_continuousOn hcont)
  exact hconc_nn.subset (fun x hx i ↦ (hl i).trans (hx i).1) (convex_box3 l u)

end Example6

end Papers.arxiv_2105_03532
