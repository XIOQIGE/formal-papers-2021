module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norihiro Someyama, "Bulging Triangles:
   Generalization of Reuleaux Triangles", arXiv:2108.07725 (v1),
   https://arxiv.org/abs/2108.07725. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07725.Basic
public import Papers.arxiv_2108_07725.Convexity
public import Papers.arxiv_2108_07725.Properties
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bulging Triangles: Triangle Inequality, Pythagorean Inequality, and Circumcircle

This module formalizes Section 2.3 of Norihiro Someyama, *Bulging Triangles: Generalization of
Reuleaux Triangles* (`arXiv:2108.07725v1`), establishing the round-edge triangle inequality for
non-obtuse bulging triangles, the sharp right-angled Pythagorean inequality (together with the
auxiliary quadratic analysis and an explicit `30°-60°-90°` counterexample refuting the paper's
reversed signs), the trigonometric proof of the right-angled triangle inequality, and the
circumcircle theorem for right-angled bulging triangles, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07725.cos_mul_pi_div_two_le_edgeScale`: analytic lower bound
  `\cos \theta \cdot (\pi / 2) \le \mathrm{edgeScale}(\theta)` on `[\pi / 4, \pi / 2)`.
* `Papers.arxiv_2108_07725.thm_BTtriineq`, `Papers.arxiv_2108_07725.thm_BTtriineq_all`:
  Theorem 2.1 (``), strict round-edge triangle inequalities for every
  non-obtuse bulging triangle.
* `Papers.arxiv_2108_07725.tPythPoly`, `Papers.arxiv_2108_07725.tPythPoly_sign`,
  `Papers.arxiv_2108_07725.arctan_gt_pi_mul_div_of_one_lt`,
  `Papers.arxiv_2108_07725.right_pythagorean_ineq`,
  `Papers.arxiv_2108_07725.right_pythagorean_eq_iff`,
  `Papers.arxiv_2108_07725.right_pythagorean_strict_of_ne`,
  `Papers.arxiv_2108_07725.counterexample_thm_tPyth`: Theorem 2.2 (``),
  auxiliary quadratic sign analysis, sharp right-angled Pythagorean inequality
  `|\widetilde{BC}|^2 + |\widetilde{CA}|^2 \le |\widetilde{AB}|^2` with equality if and only if
  the triangle is isosceles right-angled, and an explicit `30°-60°-90°` counterexample refuting
  the reversed inequality signs stated in Theorem 2.2 of the paper.
* `Papers.arxiv_2108_07725.div_sin_strictMonoOn`,
  `Papers.arxiv_2108_07725.div_sin_lt_pi_div_two`, `Papers.arxiv_2108_07725.rem_tPtT`:
  Remark 2.2 (``).
* `Papers.arxiv_2108_07725.thm_RBTcirc`,
  `Papers.arxiv_2108_07725.rem_RBTcirc_triangle_ineq_essence`: Theorem 2.3
  (``) and Remark 2.3, circumcircle inscription of every right-angled bulging
  triangle in the circle with diameter `\overline{AB}` and its equivalence to the Euclidean
  triangle inequality.

## Source correspondence

* Theorem 2.1 (``, `_arXiv__Bulging_Triangle.tex`, lines 427–490):
  `cos_mul_pi_div_two_le_edgeScale`, `thm_BTtriineq`, `thm_BTtriineq_all`.
* Theorem 2.2 (``, lines 494–608): `tPythPoly`, `tPythPoly_sign`,
  `IsRightAtC.tPythPoly_eq_of_sideBC_le_sideCA`, `arctan_gt_pi_mul_div_of_one_lt`,
  `right_pythagorean_ineq`, `right_pythagorean_eq_iff`, `right_pythagorean_strict_of_ne`,
  `counterexample_thm_tPyth`.
* Remark 2.2 (``, lines 610–645): `div_sin_strictMonoOn`,
  `div_sin_lt_pi_div_two`, `rem_tPtT`.
* Theorem 2.3 (``, lines 652–723) and Remark 2.3 (lines 725–733):
  `IsRightAtC.dist_midpoint_abCenter_eq_of_sideBC_le_sideCA`, `thm_RBTcirc`,
  `rem_RBTcirc_triangle_ineq_essence`.

## Formalization Notes

* In Theorem 2.2 (``, lines 500–501), the paper correctly derives the sign of
  `F(t) = ((|\widetilde{BC}|^2 + |\widetilde{CA}|^2) - |\widetilde{AB}|^2) / (a^2 + b^2)` but
  reverses the two inequality directions in the theorem statement (`|\widetilde{AB}|^2 \ge ...`
  on `[\pi/4, \theta_0]` and `|\widetilde{AB}|^2 < ...` on `(\theta_0, \pi/2)`), and treats
  `[\pi/4, \theta_0]` as non-empty when `a < b` although `\theta_0 < \arctan(b/a)` always holds
  for `a < b`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_07725

open Affine AffineSubspace EuclideanGeometry
open scoped Real RealInnerProductSpace

variable {V : Type*} {P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-! ### Symmetry permutations of triangles -/

private noncomputable def swapABTriangle (t : Triangle ℝ P) : Triangle ℝ P where
  points := ![t.points 1, t.points 0, t.points 2]
  independent := by
    have hperm : (![t.points 1, t.points 0, t.points 2] : Fin 3 → P) =
        t.points ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    rw [hperm]
    exact t.independent.comp_embedding (Equiv.swap 0 1).toEmbedding

private lemma swapABTriangle_sideAB (t : Triangle ℝ P) :
    sideAB (swapABTriangle t) = sideAB t := by
  rw [sideAB_def, sideAB_def]
  exact dist_comm _ _

private lemma swapABTriangle_sideBC (t : Triangle ℝ P) :
    sideBC (swapABTriangle t) = sideCA t := by
  rw [sideBC_def, sideCA_def]
  exact dist_comm _ _

private lemma swapABTriangle_sideCA (t : Triangle ℝ P) :
    sideCA (swapABTriangle t) = sideBC t := by
  rw [sideCA_def, sideBC_def]
  exact dist_comm _ _

private lemma swapABTriangle_angleA (t : Triangle ℝ P) :
    angleA (swapABTriangle t) = angleB t := by
  rw [angleA_def, angleB_def]
  rfl

private lemma swapABTriangle_angleB (t : Triangle ℝ P) :
    angleB (swapABTriangle t) = angleA t := by
  rw [angleB_def, angleA_def]
  rfl

private lemma swapABTriangle_angleC (t : Triangle ℝ P) :
    angleC (swapABTriangle t) = angleC t := by
  rw [angleC_def, angleC_def]
  exact angle_comm _ _ _

private lemma swapABTriangle_isNonObtuse {t : Triangle ℝ P} (h : IsNonObtuse t) :
    IsNonObtuse (swapABTriangle t) := by
  rw [isNonObtuse_def, swapABTriangle_angleA, swapABTriangle_angleB, swapABTriangle_angleC]
  exact ⟨h.2.1, h.1, h.2.2⟩

private lemma swapABTriangle_isRightAtC {t : Triangle ℝ P} (h : IsRightAtC t) :
    IsRightAtC (swapABTriangle t) := by
  rw [isRightAtC_def, swapABTriangle_angleC]
  exact h

private lemma swapABTriangle_abEdgeLength (t : Triangle ℝ P) :
    abEdgeLength (swapABTriangle t) = abEdgeLength t := by
  rw [abEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
    swapABTriangle_sideAB, swapABTriangle_angleA, swapABTriangle_angleB, min_comm]

private lemma swapABTriangle_bcEdgeLength (t : Triangle ℝ P) :
    bcEdgeLength (swapABTriangle t) = caEdgeLength t := by
  rw [bcEdgeLength_eq_mul_edgeScale_min, caEdgeLength_eq_mul_edgeScale_min,
    swapABTriangle_sideBC, swapABTriangle_angleB, swapABTriangle_angleC, min_comm]

private lemma swapABTriangle_caEdgeLength (t : Triangle ℝ P) :
    caEdgeLength (swapABTriangle t) = bcEdgeLength t := by
  rw [caEdgeLength_eq_mul_edgeScale_min, bcEdgeLength_eq_mul_edgeScale_min,
    swapABTriangle_sideCA, swapABTriangle_angleC, swapABTriangle_angleA, min_comm]

private noncomputable def cycleTriangle (t : Triangle ℝ P) : Triangle ℝ P where
  points := ![t.points 1, t.points 2, t.points 0]
  independent := by
    let σ : Fin 3 ≃ Fin 3 :=
      { toFun := ![1, 2, 0]
        invFun := ![2, 0, 1]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have hperm : (![t.points 1, t.points 2, t.points 0] : Fin 3 → P) = t.points ∘ σ := by
      ext i; fin_cases i <;> rfl
    rw [hperm]
    exact t.independent.comp_embedding σ.toEmbedding

private lemma cycleTriangle_angleA (t : Triangle ℝ P) :
    angleA (cycleTriangle t) = angleB t := by
  rw [angleA_def, angleB_def]
  exact angle_comm _ _ _

private lemma cycleTriangle_angleB (t : Triangle ℝ P) :
    angleB (cycleTriangle t) = angleC t := by
  rw [angleB_def, angleC_def]; rfl

private lemma cycleTriangle_angleC (t : Triangle ℝ P) :
    angleC (cycleTriangle t) = angleA t := by
  rw [angleC_def, angleA_def]
  exact angle_comm _ _ _

private lemma cycleTriangle_isNonObtuse {t : Triangle ℝ P} (h : IsNonObtuse t) :
    IsNonObtuse (cycleTriangle t) := by
  rw [isNonObtuse_def, cycleTriangle_angleA, cycleTriangle_angleB, cycleTriangle_angleC]
  exact ⟨h.2.1, h.2.2, h.1⟩

private lemma cycleTriangle_abEdgeLength (t : Triangle ℝ P) :
    abEdgeLength (cycleTriangle t) = bcEdgeLength t := by
  rw [abEdgeLength_eq_mul_edgeScale_min, bcEdgeLength_eq_mul_edgeScale_min,
    sideAB_def, sideBC_def, cycleTriangle_angleA, cycleTriangle_angleB]
  rfl

private lemma cycleTriangle_bcEdgeLength (t : Triangle ℝ P) :
    bcEdgeLength (cycleTriangle t) = caEdgeLength t := by
  rw [bcEdgeLength_eq_mul_edgeScale_min, caEdgeLength_eq_mul_edgeScale_min,
    sideBC_def, sideCA_def, cycleTriangle_angleB, cycleTriangle_angleC]
  rfl

private lemma cycleTriangle_caEdgeLength (t : Triangle ℝ P) :
    caEdgeLength (cycleTriangle t) = abEdgeLength t := by
  rw [caEdgeLength_eq_mul_edgeScale_min, abEdgeLength_eq_mul_edgeScale_min,
    sideCA_def, sideAB_def, cycleTriangle_angleC, cycleTriangle_angleA]
  rfl

/-! ### Theorem 2.1 (``): Triangle inequality for bulging triangles -/

/-- Analytic lower bound `\cos \theta \cdot (\pi / 2) \le \mathrm{edgeScale}(\theta)` for
`\theta \in [\pi / 4, \pi / 2)`. -/
theorem cos_mul_pi_div_two_le_edgeScale {θ : ℝ} (hθ : θ ∈ Set.Ico (π / 4) (π / 2)) :
    Real.cos θ * (π / 2) ≤ edgeScale θ := by
  rcases Set.mem_Ico.mp hθ with ⟨hθ1, hθ2⟩
  let g : ℝ → ℝ := fun x ↦ π * Real.sin x ^ 2 - 2 * x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (2 * π * Real.sin x * Real.cos x - 2) x := by
    intro x
    have hsin2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2)
        (Real.cos x * Real.sin x + Real.sin x * Real.cos x) x := by
      simpa only [sq] using (Real.hasDerivAt_sin x).fun_mul (Real.hasDerivAt_sin x)
    have h1 := hsin2.const_mul π
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert h1.sub h2 using 1
    ring
  have hderiv_eq : deriv g = fun x ↦ 2 * π * Real.sin x * Real.cos x - 2 :=
    funext fun x ↦ (hg_deriv x).deriv
  have hg_deriv2 : ∀ x : ℝ, deriv^[2] g x = 2 * π * (Real.cos x ^ 2 - Real.sin x ^ 2) := by
    intro x
    change deriv (deriv g) x = _
    rw [hderiv_eq]
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * π * Real.sin x * Real.cos x - 2)
        (2 * π * Real.cos x * Real.cos x + 2 * π * Real.sin x * (-Real.sin x)) x := by
      have hm := ((Real.hasDerivAt_sin x).const_mul (2 * π)).mul (Real.hasDerivAt_cos x)
      exact hm.sub_const 2
    convert hd.deriv using 1
    ring
  have hconc : StrictConcaveOn ℝ (Set.Icc (π / 4) (π / 2)) g := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc (π / 4) (π / 2)) (by fun_prop) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [hg_deriv2 x]
    have hsin_gt : Real.cos x < Real.sin x := by
      have hsub : π / 2 - x < x := by linarith [hx.1]
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.2]) hx.2.le hsub
      rwa [Real.sin_pi_div_two_sub] at hlt
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hsq : Real.cos x ^ 2 < Real.sin x ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  have hga : g (π / 4) = 0 := by
    dsimp [g]
    rw [Real.sin_pi_div_four]
    have hsq : (√2 / 2) ^ 2 = 1 / 2 := by
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith [show (√2 / 2) ^ 2 = √2 ^ 2 / 4 by ring]
    rw [hsq]
    ring
  have hgb : g (π / 2) = 0 := by
    dsimp [g]
    rw [Real.sin_pi_div_two]
    ring
  have hg_nonneg : 0 ≤ g θ := by
    rcases eq_or_lt_of_le hθ1 with rfl | hgt
    · rw [hga]
    · set a : ℝ := (π / 2 - θ) / (π / 4)
      set b : ℝ := (θ - π / 4) / (π / 4)
      have hpi4 : 0 < π / 4 := by linarith [Real.pi_pos]
      have ha : 0 < a := div_pos (by linarith) hpi4
      have hb : 0 < b := div_pos (by linarith) hpi4
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [hpi4.ne']; ring
      have hpt : a • (π / 4) + b • (π / 2) = θ := by
        rw [smul_eq_mul, smul_eq_mul]; dsimp [a, b]; field_simp [hpi4.ne']; ring
      have hstrict := hconc.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos]) ha hb hab
      rw [hpt, hga, hgb, smul_zero, smul_zero, add_zero] at hstrict
      exact hstrict.le
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ1, Real.pi_pos], hθ2⟩
  rw [edgeScale_apply, le_div_iff₀ (by positivity)]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  dsimp [g] at hg_nonneg
  nlinarith [Real.pi_pos]

private lemma thm_BTtriineq_of_angleA_le_angleB {t : Triangle ℝ P} (h : IsNonObtuse t)
    (hAB : angleA t ≤ angleB t) :
    abEdgeLength t < bcEdgeLength t + caEdgeLength t := by
  rcases h with ⟨_, hB_le, hC_le⟩
  have hA_pos : 0 < angleA t := angleA_pos t
  have hB_pos : 0 < angleB t := angleB_pos t
  have hC_pos : 0 < angleC t := angleC_pos t
  have hsum := angleA_add_angleB_add_angleC t
  have hA_lt : angleA t < π / 2 := by linarith
  rcases le_total (angleB t) (angleC t) with hBC | hCB
  · have hAC : angleA t ≤ angleC t := hAB.trans hBC
    have hB_lt : angleB t < π / 2 := by linarith
    rw [abEdgeLength_eq_mul_edgeScale_min, bcEdgeLength_eq_mul_edgeScale_min,
      caEdgeLength_eq_mul_edgeScale_min, min_eq_left hAB, min_eq_left hBC, min_eq_right hAC]
    have hcosA_lt : Real.cos (angleA t) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hA_pos
    have hproj := side_projection_ab t
    have hdiff : sideAB t - sideCA t < sideBC t * Real.cos (angleB t) := by
      nlinarith [sideCA_pos t]
    have hscaleA_pos : 0 < edgeScale (angleA t) := edgeScale_pos hA_pos.le hA_lt
    have hscaleA_lt : edgeScale (angleA t) < π / 2 := edgeScale_lt_pi_div_two hA_pos hA_lt
    have hcosB_pos : 0 < Real.cos (angleB t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hB_lt⟩
    have hB_ge : π / 4 ≤ angleB t := by linarith
    have hboundB : Real.cos (angleB t) * (π / 2) ≤ edgeScale (angleB t) :=
      cos_mul_pi_div_two_le_edgeScale ⟨hB_ge, hB_lt⟩
    have hbc_pos : 0 < sideBC t := sideBC_pos t
    have hstep1 : (sideAB t - sideCA t) * edgeScale (angleA t) <
        sideBC t * Real.cos (angleB t) * edgeScale (angleA t) :=
      mul_lt_mul_of_pos_right hdiff hscaleA_pos
    have hstep2 : sideBC t * Real.cos (angleB t) * edgeScale (angleA t) <
        sideBC t * (Real.cos (angleB t) * (π / 2)) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_left hscaleA_lt (mul_pos hbc_pos hcosB_pos)
    have hstep3 : sideBC t * (Real.cos (angleB t) * (π / 2)) ≤
        sideBC t * edgeScale (angleB t) :=
      mul_le_mul_of_nonneg_left hboundB hbc_pos.le
    linarith
  · rcases le_total (angleC t) (angleA t) with hCA | hAC
    · rw [abEdgeLength_eq_mul_edgeScale_min, bcEdgeLength_eq_mul_edgeScale_min,
        caEdgeLength_eq_mul_edgeScale_min, min_eq_left hAB, min_eq_right hCB, min_eq_left hCA]
      have hscaleA_pos : 0 < edgeScale (angleA t) := edgeScale_pos hA_pos.le hA_lt
      have hscale_le : edgeScale (angleA t) ≤ edgeScale (angleC t) := by
        rcases eq_or_lt_of_le hCA with heq | hlt
        · rw [heq]
        · exact (edgeScale_lt_edgeScale hC_pos.le hlt hA_lt).le
      have htri := triangle_ineq_sideAB t
      calc
        sideAB t * edgeScale (angleA t) < (sideBC t + sideCA t) * edgeScale (angleA t) :=
          mul_lt_mul_of_pos_right htri hscaleA_pos
        _ ≤ (sideBC t + sideCA t) * edgeScale (angleC t) :=
          mul_le_mul_of_nonneg_left hscale_le (by linarith [sideBC_pos t, sideCA_pos t])
        _ = sideBC t * edgeScale (angleC t) + sideCA t * edgeScale (angleC t) := by ring
    · rw [abEdgeLength_eq_mul_edgeScale_min, bcEdgeLength_eq_mul_edgeScale_min,
        caEdgeLength_eq_mul_edgeScale_min, min_eq_left hAB, min_eq_right hCB, min_eq_right hAC]
      have hside_le : sideAB t ≤ sideCA t :=
        (angleC_le_angleB_iff_sideAB_le_sideCA t).mp hCB
      have hscaleA_pos : 0 < edgeScale (angleA t) := edgeScale_pos hA_pos.le hA_lt
      have hscaleC_pos : 0 < edgeScale (angleC t) :=
        edgeScale_pos hC_pos.le (by linarith)
      have hbc_pos : 0 < sideBC t := sideBC_pos t
      nlinarith

/-- Theorem 2.1 (``): for any non-obtuse bulging triangle, the round-edge
arc length `|\widetilde{AB}|` is strictly less than `|\widetilde{BC}| + |\widetilde{CA}|`. -/
theorem thm_BTtriineq {t : Triangle ℝ P} (h : IsNonObtuse t) :
    abEdgeLength t < bcEdgeLength t + caEdgeLength t := by
  rcases le_total (angleA t) (angleB t) with hAB | hBA
  · exact thm_BTtriineq_of_angleA_le_angleB h hAB
  · have h1 := thm_BTtriineq_of_angleA_le_angleB (swapABTriangle_isNonObtuse h)
      (by rwa [swapABTriangle_angleA, swapABTriangle_angleB])
    rw [swapABTriangle_abEdgeLength, swapABTriangle_bcEdgeLength,
      swapABTriangle_caEdgeLength] at h1
    linarith

/-- Theorem 2.1 (``), full cyclic form: all three strict round-edge
triangle inequalities hold simultaneously for any non-obtuse bulging triangle. -/
theorem thm_BTtriineq_all {t : Triangle ℝ P} (h : IsNonObtuse t) :
    abEdgeLength t < bcEdgeLength t + caEdgeLength t ∧
      bcEdgeLength t < caEdgeLength t + abEdgeLength t ∧
      caEdgeLength t < abEdgeLength t + bcEdgeLength t := by
  refine ⟨thm_BTtriineq h, ?_, ?_⟩
  · have h1 := thm_BTtriineq (cycleTriangle_isNonObtuse h)
    rwa [cycleTriangle_abEdgeLength, cycleTriangle_bcEdgeLength,
      cycleTriangle_caEdgeLength] at h1
  · have h2 := thm_BTtriineq (cycleTriangle_isNonObtuse (cycleTriangle_isNonObtuse h))
    rw [cycleTriangle_abEdgeLength, cycleTriangle_bcEdgeLength, cycleTriangle_caEdgeLength,
      cycleTriangle_bcEdgeLength, cycleTriangle_caEdgeLength, cycleTriangle_abEdgeLength] at h2
    exact h2

/-! ### Theorem 2.2 (``): Right-angled Pythagorean inequality -/

/-- Auxiliary quadratic polynomial `F(\theta) = \frac{b^2 - a^2}{b^2}\theta^2 - \pi\theta +
\frac{\pi^2}{4}` appearing in the proof of Theorem 2.2. -/
noncomputable def tPythPoly (a b θ : ℝ) : ℝ :=
  (b ^ 2 - a ^ 2) / b ^ 2 * θ ^ 2 - π * θ + π ^ 2 / 4

theorem tPythPoly_def :
    tPythPoly = fun a b θ ↦ (b ^ 2 - a ^ 2) / b ^ 2 * θ ^ 2 - π * θ + π ^ 2 / 4 := by
  rfl

@[simp]
theorem tPythPoly_apply (a b θ : ℝ) :
    tPythPoly a b θ = (b ^ 2 - a ^ 2) / b ^ 2 * θ ^ 2 - π * θ + π ^ 2 / 4 := by
  rfl

theorem tPythPoly_factor {a b θ : ℝ} (hb : b ≠ 0) :
    tPythPoly a b θ = ((b - a) / b * θ - π / 2) * ((a + b) / b * θ - π / 2) := by
  rw [tPythPoly_apply]
  field_simp [hb]
  ring

/-- Sign analysis of the auxiliary quadratic `tPythPoly a b` on `[\pi / 4, \pi / 2)` with root
`\theta_0 = \pi b / (2(a + b))`. -/
theorem tPythPoly_sign {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let θ₀ := π * b / (2 * (a + b))
    (∀ θ ∈ Set.Ico (π / 4) θ₀, 0 < tPythPoly a b θ) ∧
      tPythPoly a b θ₀ = 0 ∧
      (∀ θ ∈ Set.Ioo θ₀ (π / 2), tPythPoly a b θ < 0) := by
  intro θ₀
  have hb : 0 < b := by linarith
  have hab_pos : 0 < a + b := by linarith
  have hfac1_neg : ∀ θ < π / 2, (b - a) / b * θ - π / 2 < 0 := by
    intro θ hθ
    have hnonneg : 0 ≤ (b - a) / b := div_nonneg (by linarith) hb.le
    rcases le_or_gt θ 0 with hle | hgt
    · have hnp : (b - a) / b * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnonneg hle
      linarith [Real.pi_pos]
    · have hratio : (b - a) / b < 1 := by rw [div_lt_one hb]; linarith
      have hmul : (b - a) / b * θ < 1 * (π / 2) :=
        mul_lt_mul'' hratio hθ hnonneg (by linarith [Real.pi_pos])
      linarith
  have hfac2_zero : (a + b) / b * θ₀ - π / 2 = 0 := by
    dsimp [θ₀]
    field_simp [hb.ne', hab_pos.ne']
    ring
  have hθ₀_lt : θ₀ < π / 2 := by
    dsimp [θ₀]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    rw [tPythPoly_factor hb.ne']
    have h1 := hfac1_neg θ (lt_trans hθ.2 hθ₀_lt)
    have h2 : (a + b) / b * θ - π / 2 < 0 := by
      have hmul := mul_lt_mul_of_pos_left hθ.2 (div_pos hab_pos hb)
      linarith
    exact mul_pos_of_neg_of_neg h1 h2
  · rw [tPythPoly_factor hb.ne', hfac2_zero, mul_zero]
  · intro θ hθ
    rw [tPythPoly_factor hb.ne']
    have h1 := hfac1_neg θ hθ.2
    have h2 : 0 < (a + b) / b * θ - π / 2 := by
      have hmul := mul_lt_mul_of_pos_left hθ.1 (div_pos hab_pos hb)
      linarith
    exact mul_neg_of_neg_of_pos h1 h2

/-- Exact relation between `tPythPoly` and the round-edge Pythagorean difference for a
right-angled triangle with `|\overline{BC}| \le |\overline{CA}|`. -/
theorem IsRightAtC.tPythPoly_eq_of_sideBC_le_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideBC t ≤ sideCA t) :
    ((bcEdgeLength t ^ 2 + caEdgeLength t ^ 2) - abEdgeLength t ^ 2) /
        (sideBC t ^ 2 + sideCA t ^ 2) =
      tPythPoly (sideBC t) (sideCA t) (angleB t) := by
  have hb : sideCA t ≠ 0 := (sideCA_pos t).ne'
  have hsum2 : sideBC t ^ 2 + sideCA t ^ 2 ≠ 0 := by positivity [sideBC_pos t, sideCA_pos t]
  have hA : angleA t = π / 2 - angleB t := by linarith [h.angleA_add_angleB]
  rw [h.bcEdgeLength_eq, h.caEdgeLength_eq, h.abEdgeLength_eq_of_sideBC_le_sideCA hle,
    ← h.angleB_eq_arctan, hA, tPythPoly_apply]
  have hpyth := h.pythagorean
  have hnum : (sideAB t * (π / 2 - angleB t)) ^ 2 + (sideAB t * angleB t) ^ 2 -
      ((sideBC t ^ 2 + sideCA t ^ 2) / sideCA t * angleB t) ^ 2 =
      (sideBC t ^ 2 + sideCA t ^ 2) *
        ((sideCA t ^ 2 - sideBC t ^ 2) / sideCA t ^ 2 * angleB t ^ 2 -
          π * angleB t + π ^ 2 / 4) := by
    calc
      (sideAB t * (π / 2 - angleB t)) ^ 2 + (sideAB t * angleB t) ^ 2 -
          ((sideBC t ^ 2 + sideCA t ^ 2) / sideCA t * angleB t) ^ 2
        = sideAB t ^ 2 * ((π / 2 - angleB t) ^ 2 + angleB t ^ 2) -
            (sideBC t ^ 2 + sideCA t ^ 2) *
              ((sideBC t ^ 2 + sideCA t ^ 2) / sideCA t ^ 2 * angleB t ^ 2) := by
          field_simp [hb]
      _ = (sideBC t ^ 2 + sideCA t ^ 2) * ((π / 2 - angleB t) ^ 2 + angleB t ^ 2) -
            (sideBC t ^ 2 + sideCA t ^ 2) *
              ((sideBC t ^ 2 + sideCA t ^ 2) / sideCA t ^ 2 * angleB t ^ 2) := by
          rw [hpyth]
      _ = (sideBC t ^ 2 + sideCA t ^ 2) *
            ((sideCA t ^ 2 - sideBC t ^ 2) / sideCA t ^ 2 * angleB t ^ 2 -
              π * angleB t + π ^ 2 / 4) := by
          field_simp [hb]; ring
  rw [hnum, mul_div_cancel_left₀ _ hsum2]

/-- Analytic bound `\pi u / (2(1 + u)) < \arctan u` for all `u > 1`, showing that for every
right-angled triangle with `a < b`, the acute angle `\theta = \arctan(b/a)` strictly exceeds
`\theta_0 = \pi b / (2(a + b))`. -/
theorem arctan_gt_pi_mul_div_of_one_lt {u : ℝ} (hu : 1 < u) :
    π * u / (2 * (1 + u)) < Real.arctan u := by
  let h : ℝ → ℝ := fun x ↦ π * x - 2 * (1 + x) * Real.arctan x
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h (π - 2 * Real.arctan x - 2 * (1 + x) * (1 / (1 + x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ π * x) π x := by
      simpa using (hasDerivAt_id x).const_mul π
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x) * Real.arctan x)
        (2 * Real.arctan x + 2 * (1 + x) * (1 / (1 + x ^ 2))) x :=
      hlin.mul (Real.hasDerivAt_arctan x)
    convert h1.sub h2 using 1
    ring
  have hanti : StrictAntiOn h (Set.Ici (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ)) (by fun_prop) ?_
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hh_deriv x).deriv]
    have hx_pos : 0 < x := by linarith
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hatan_inv : Real.arctan x⁻¹ = π / 2 - Real.arctan x := by
      have := Real.arctan_inv_of_pos hx_pos
      linarith
    have hatan_lt : Real.arctan x⁻¹ < x⁻¹ := by
      have hderiv_id : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z - Real.arctan z)
          (1 - 1 / (1 + y ^ 2)) y := fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      have hmono : StrictMonoOn (fun z : ℝ ↦ z - Real.arctan z) (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun y hy ↦ ?_
        rw [interior_Ici, Set.mem_Ioi] at hy
        rw [(hderiv_id y).deriv]
        have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
        have hlt1 : 1 / (1 + y ^ 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have h0 : (0 : ℝ) - Real.arctan 0 < x⁻¹ - Real.arctan x⁻¹ :=
        hmono le_rfl hinv_pos.le hinv_pos
      rw [Real.arctan_zero, sub_zero] at h0
      linarith
    have hrat : x⁻¹ < (1 + x) * (1 / (1 + x ^ 2)) := by
      rw [inv_eq_one_div, mul_one_div, div_lt_div_iff₀ hx_pos (by positivity)]
      nlinarith
    linarith
  have hlt : h u < h 1 := hanti le_rfl hu.le hu
  have hh1 : h 1 = 0 := by
    dsimp [h]
    rw [Real.arctan_one]
    ring
  rw [hh1] at hlt
  dsimp [h] at hlt
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- For every right-angled triangle at `C` with `|\overline{BC}| < |\overline{CA}|`, the angle
`\angle ABC` strictly exceeds `\theta_0 = \pi |\overline{CA}| / (2(|\overline{BC}| +
|\overline{CA}|))`. -/
theorem IsRightAtC.thetaZero_lt_angleB_of_sideBC_lt_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hlt : sideBC t < sideCA t) :
    π * sideCA t / (2 * (sideBC t + sideCA t)) < angleB t := by
  have ha : 0 < sideBC t := sideBC_pos t
  have hu : 1 < sideCA t / sideBC t := (one_lt_div ha).mpr hlt
  have hatan := arctan_gt_pi_mul_div_of_one_lt hu
  rw [← h.angleB_eq_arctan] at hatan
  have heq : π * (sideCA t / sideBC t) / (2 * (1 + sideCA t / sideBC t)) =
      π * sideCA t / (2 * (sideBC t + sideCA t)) := by
    have hab : sideBC t + sideCA t ≠ 0 := by positivity [sideBC_pos t, sideCA_pos t]
    field_simp [ha.ne', hab]
  rwa [heq] at hatan

/-- Theorem 2.2 (``), strict case `|\overline{BC}| < |\overline{CA}|`:
`|\widetilde{BC}|^2 + |\widetilde{CA}|^2 < |\widetilde{AB}|^2`. -/
theorem right_pythagorean_strict_of_sideBC_lt_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hlt : sideBC t < sideCA t) :
    bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 < abEdgeLength t ^ 2 := by
  have hθ₀ := h.thetaZero_lt_angleB_of_sideBC_lt_sideCA hlt
  have hsign := (tPythPoly_sign (sideBC_pos t) hlt).2.2 (angleB t) ⟨hθ₀, h.angleB_lt_pi_div_two⟩
  have heq := h.tPythPoly_eq_of_sideBC_le_sideCA hlt.le
  have hden : 0 < sideBC t ^ 2 + sideCA t ^ 2 := by positivity [sideBC_pos t, sideCA_pos t]
  rw [← heq] at hsign
  have hnum : (bcEdgeLength t ^ 2 + caEdgeLength t ^ 2) - abEdgeLength t ^ 2 < 0 :=
    ((div_neg_iff.mp hsign).resolve_left (fun h0 ↦ by linarith [h0.2])).1
  linarith

/-- Theorem 2.2 (``), strict non-isosceles case: for any right-angled bulging
triangle with `|\overline{BC}| \ne |\overline{CA}|`, one has strictly
`|\widetilde{BC}|^2 + |\widetilde{CA}|^2 < |\widetilde{AB}|^2`. -/
theorem right_pythagorean_strict_of_ne {t : Triangle ℝ P} (h : IsRightAtC t)
    (hne : sideBC t ≠ sideCA t) :
    bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 < abEdgeLength t ^ 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact right_pythagorean_strict_of_sideBC_lt_sideCA h hlt
  · have hswap := right_pythagorean_strict_of_sideBC_lt_sideCA (swapABTriangle_isRightAtC h)
      (by rwa [swapABTriangle_sideBC, swapABTriangle_sideCA])
    rw [swapABTriangle_abEdgeLength, swapABTriangle_bcEdgeLength,
      swapABTriangle_caEdgeLength] at hswap
    linarith

/-- Theorem 2.2 (``), equality case: for an isosceles right-angled bulging
triangle at `C`, `|\widetilde{BC}|^2 + |\widetilde{CA}|^2 = |\widetilde{AB}|^2`. -/
theorem right_pythagorean_eq_of_isIsoscelesRightAtC {t : Triangle ℝ P}
    (h : IsIsoscelesRightAtC t) :
    bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 = abEdgeLength t ^ 2 := by
  have heq := h.1.tPythPoly_eq_of_sideBC_le_sideCA h.2.le
  rw [h.2, tPythPoly_apply] at heq
  have hzero : (sideCA t ^ 2 - sideCA t ^ 2) / sideCA t ^ 2 * angleB t ^ 2 -
      π * angleB t + π ^ 2 / 4 = 0 := by
    have hB : angleB t = π / 4 := by
      have hang := (angleB_eq_angleA_iff_sideCA_eq_sideBC t).mpr h.2.symm
      linarith [h.1.angleA_add_angleB]
    rw [hB]; ring
  rw [hzero, div_eq_zero_iff] at heq
  rcases heq with hnum | hden
  · linarith
  · have hpos : 0 < sideCA t ^ 2 + sideCA t ^ 2 := by positivity [sideCA_pos t]
    linarith

/-- Theorem 2.2 (``, repaired inequality): for every right-angled bulging
triangle at `C`, `|\widetilde{BC}|^2 + |\widetilde{CA}|^2 \le |\widetilde{AB}|^2`. -/
theorem right_pythagorean_ineq {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 ≤ abEdgeLength t ^ 2 := by
  by_cases heq : sideBC t = sideCA t
  · exact (right_pythagorean_eq_of_isIsoscelesRightAtC ⟨h, heq⟩).le
  · exact (right_pythagorean_strict_of_ne h heq).le

/-- Theorem 2.2 (``, equality characterization): for a right-angled bulging
triangle at `C`, `|\widetilde{BC}|^2 + |\widetilde{CA}|^2 = |\widetilde{AB}|^2` holds if and
only if `\triangle ABC` is isosceles right-angled at `C`. -/
theorem right_pythagorean_eq_iff {t : Triangle ℝ P} (h : IsRightAtC t) :
    bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 = abEdgeLength t ^ 2 ↔ IsIsoscelesRightAtC t := by
  constructor
  · intro heq
    refine ⟨h, ?_⟩
    by_contra hne
    linarith [right_pythagorean_strict_of_ne h hne]
  · exact right_pythagorean_eq_of_isIsoscelesRightAtC

/-! ### Concrete `30°-60°-90°` counterexample refuting the reversed signs in Theorem 2.2 -/

/-- The `30°-60°-90°` right triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
`A = (1, \sqrt{3})`, `B = (0, 0)`, and `C = (1, 0)`. -/
noncomputable def rightTriangle306090 : Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![!₂[(1 : ℝ), √3], !₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (1 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let i0 : { x : Fin 3 // x ≠ 1 } := ⟨0, by decide⟩
    let i2 : { x : Fin 3 // x ≠ 1 } := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 1 }) = {i0, i2} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun v ↦ v 0) hg
    have h1 := congrArg (fun v ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, vsub_eq_sub,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, i0, i2] at h0 h1
    have h3 : √3 ≠ 0 := by positivity
    have hg0 : g i0 = 0 := mul_right_cancel₀ h3 (by linarith)
    have hg2 : g i2 = 0 := by linarith
    intro i
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact hg0
    · exact False.elim (hi rfl)
    · exact hg2

theorem rightTriangle306090_def :
    rightTriangle306090.points = ![!₂[(1 : ℝ), √3], !₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]] := by
  rfl

@[simp]
theorem rightTriangle306090_points_zero :
    rightTriangle306090.points 0 = !₂[(1 : ℝ), √3] := by
  rfl

@[simp]
theorem rightTriangle306090_points_one :
    rightTriangle306090.points 1 = !₂[(0 : ℝ), 0] := by
  rfl

@[simp]
theorem rightTriangle306090_points_two :
    rightTriangle306090.points 2 = !₂[(1 : ℝ), 0] := by
  rfl

private lemma rightTriangle306090_sideBC : sideBC rightTriangle306090 = 1 := by
  rw [sideBC_def, rightTriangle306090_points_one, rightTriangle306090_points_two,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp

private lemma rightTriangle306090_sideCA : sideCA rightTriangle306090 = √3 := by
  rw [sideCA_def, rightTriangle306090_points_two, rightTriangle306090_points_zero,
    EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp

private lemma rightTriangle306090_isRightAtC : IsRightAtC rightTriangle306090 := by
  rw [isRightAtC_def, angleC_def, rightTriangle306090_points_one, rightTriangle306090_points_two,
    rightTriangle306090_points_zero]
  have hlaw := law_cos (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), √3])
  have hd01 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp
  have hd21 : dist (!₂[(1 : ℝ), √3]) (!₂[(1 : ℝ), 0]) = √3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp
  have hd02 : dist (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), √3]) = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_zero_left, Real.norm_eq_abs, sq_abs]
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show (1 : ℝ) ^ 2 + √3 ^ 2 = 2 ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
  rw [hd01, hd21, hd02] at hlaw
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos (∠ (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), √3])) = 0 := by
    have h3 : 0 < √3 := by positivity
    nlinarith
  have hnonneg := angle_nonneg (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), √3])
  have hle_pi := angle_le_pi (!₂[(0 : ℝ), 0]) (!₂[(1 : ℝ), 0]) (!₂[(1 : ℝ), √3])
  rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) * π < (2 * (k : ℝ) + 1) * π := by
      have : -π < (2 * (k : ℝ) + 1) * π / 2 := by linarith [Real.pi_pos]
      linarith
    have h1' : (-1 : ℝ) < 2 * (k : ℝ) + 1 := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have h2 : (2 * (k : ℝ) + 1) * π < 3 * π := by
      have : (2 * (k : ℝ) + 1) * π / 2 < 3 * π / 2 := by linarith [Real.pi_pos]
      linarith
    have h2' : 2 * (k : ℝ) + 1 < 3 := lt_of_mul_lt_mul_right h2 Real.pi_pos.le
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
    omega
  rw [hk, hk0]
  simp

private lemma rightTriangle306090_angleB : angleB rightTriangle306090 = π / 3 := by
  have h := rightTriangle306090_isRightAtC
  rw [h.angleB_eq_arctan, rightTriangle306090_sideCA, rightTriangle306090_sideBC, div_one]
  exact Real.arctan_sqrt_three

/-- Concrete counterexample refuting the reversed inequality signs in Theorem 2.2
(``): for the `30°-60°-90°` right triangle `rightTriangle306090`, we have
`|\overline{BC}| \le |\overline{CA}|` (`1 \le \sqrt{3}`) and `\angle ABC = \pi / 3 \in
(\theta_0, \pi / 2)`, yet `|\widetilde{BC}|^2 + |\widetilde{CA}|^2 = 5\pi^2 / 9 < 16\pi^2 / 27 =
|\widetilde{AB}|^2`, contradicting the paper's claim `|\widetilde{AB}|^2 < |\widetilde{BC}|^2 +
|\widetilde{CA}|^2`. -/
theorem counterexample_thm_tPyth :
    ∃ (t : Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsRightAtC t ∧
      sideBC t ≤ sideCA t ∧
      π * sideCA t / (2 * (sideBC t + sideCA t)) < angleB t ∧
      angleB t < π / 2 ∧
      bcEdgeLength t ^ 2 + caEdgeLength t ^ 2 < abEdgeLength t ^ 2 := by
  have h1_lt_sqrt3 : (1 : ℝ) < √3 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) < 3 by norm_num)
    rwa [Real.sqrt_one] at h
  refine ⟨rightTriangle306090, rightTriangle306090_isRightAtC, ?_, ?_, ?_, ?_⟩
  · rw [rightTriangle306090_sideBC, rightTriangle306090_sideCA]
    exact h1_lt_sqrt3.le
  · exact rightTriangle306090_isRightAtC.thetaZero_lt_angleB_of_sideBC_lt_sideCA (by
      rw [rightTriangle306090_sideBC, rightTriangle306090_sideCA]
      exact h1_lt_sqrt3)
  · rw [rightTriangle306090_angleB]
    linarith [Real.pi_pos]
  · exact right_pythagorean_strict_of_sideBC_lt_sideCA rightTriangle306090_isRightAtC (by
      rw [rightTriangle306090_sideBC, rightTriangle306090_sideCA]
      exact h1_lt_sqrt3)

/-! ### Remark 2.2 (``): Trigonometric triangle inequality for right triangles -/

private lemma sin_sub_mul_cos_pos {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π / 2) :
    0 < Real.sin x - x * Real.cos x := by
  let φ : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (t * Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
        (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : StrictMonoOn φ (Set.Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) (by fun_prop) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hφ_deriv t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
  have hlt := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0.le, hxpi⟩ hx0
  have h0 : φ 0 = 0 := by dsimp [φ]; simp
  rwa [h0] at hlt

/-- Remark 2.2 (``): the function `x \mapsto x / \sin x` is strictly monotone
increasing on `(0, \pi / 2]`. -/
theorem div_sin_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x / Real.sin x) (Set.Ioc 0 (π / 2)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x / Real.sin x) (Set.Ioc 0 (π / 2)) := by
    refine ContinuousOn.div continuousOn_id Real.continuous_sin.continuousOn ?_
    intro x hx
    exact (Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (π / 2)) hcont ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hsin_ne : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ t / Real.sin t)
      ((1 * Real.sin x - x * Real.cos x) / Real.sin x ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_sin x) hsin_ne
  rw [hd.deriv]
  have hnum := sin_sub_mul_cos_pos hx.1 hx.2.le
  have hden : 0 < Real.sin x ^ 2 := sq_pos_of_ne_zero hsin_ne
  exact div_pos (by linarith) hden

/-- Remark 2.2 (``): `x / \sin x < \pi / 2` for every `x \in (0, \pi / 2)`. -/
theorem div_sin_lt_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    x / Real.sin x < π / 2 := by
  have hlt := div_sin_strictMonoOn ⟨hx.1, hx.2.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hx.2
  dsimp only at hlt
  rwa [Real.sin_pi_div_two, div_one] at hlt

private lemma rem_tPtT_of_sideBC_le_sideCA {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideBC t ≤ sideCA t) :
    abEdgeLength t < bcEdgeLength t + caEdgeLength t := by
  have hsum_bc_ca : bcEdgeLength t + caEdgeLength t = sideAB t * (π / 2) := by
    rw [h.bcEdgeLength_eq, h.caEdgeLength_eq]
    linear_combination sideAB t * h.angleA_add_angleB
  rw [hsum_bc_ca, h.abEdgeLength_eq_of_sideBC_le_sideCA hle, ← h.angleB_eq_arctan]
  have hsinB : Real.sin (angleB t) = sideCA t / sideAB t := h.sin_angleB
  have hca_ne : sideCA t ≠ 0 := (sideCA_pos t).ne'
  have hab_ne : sideAB t ≠ 0 := (sideAB_pos t).ne'
  have hab_eq : (sideBC t ^ 2 + sideCA t ^ 2) / sideCA t * angleB t =
      sideAB t * (angleB t / Real.sin (angleB t)) := by
    rw [← h.pythagorean, hsinB]
    field_simp [hca_ne, hab_ne]
  rw [hab_eq]
  exact mul_lt_mul_of_pos_left
    (div_sin_lt_pi_div_two ⟨angleB_pos t, h.angleB_lt_pi_div_two⟩) (sideAB_pos t)

/-- Remark 2.2 (``): direct trigonometric proof of the round-edge triangle
inequality `|\widetilde{AB}| < |\widetilde{BC}| + |\widetilde{CA}|` for right-angled bulging
triangles via the strict monotonicity of `x / \sin x`. -/
theorem rem_tPtT {t : Triangle ℝ P} (h : IsRightAtC t) :
    abEdgeLength t < bcEdgeLength t + caEdgeLength t := by
  rcases le_total (sideBC t) (sideCA t) with hle | hge
  · exact rem_tPtT_of_sideBC_le_sideCA h hle
  · have h1 := rem_tPtT_of_sideBC_le_sideCA (swapABTriangle_isRightAtC h)
      (by rwa [swapABTriangle_sideBC, swapABTriangle_sideCA])
    rw [swapABTriangle_abEdgeLength, swapABTriangle_bcEdgeLength,
      swapABTriangle_caEdgeLength] at h1
    linarith

/-! ### Theorem 2.3 (``) and Remark 2.3: Circumcircle theorem -/

private lemma IsRightAtC.dist_midpoint_abCenter_sq {t : Triangle ℝ P} (_h : IsRightAtC t) :
    dist (midpoint ℝ (t.points 0) (t.points 1)) (abCenter t) ^ 2 =
      abRadius t ^ 2 - (sideAB t / 2) ^ 2 := by
  have hR0 : dist (abCenter t) (t.points 0) = abRadius t := rfl
  have hR1 : dist (abCenter t) (t.points 1) = abRadius t :=
    (dist_abCenter_eq t).symm.trans hR0
  have hap := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (abCenter t) (t.points 0) (t.points 1)
  rw [hR0, hR1, ← sideAB_def, dist_comm (abCenter t) (midpoint ℝ (t.points 0) (t.points 1))] at hap
  linarith

/-- Exact distance `\overline{MP} = a \sqrt{a^2 + b^2} / (2b)` between the hypotenuse midpoint `M`
and the `AB`-center `P` in a right-angled triangle at `C` with `|\overline{BC}| \le
|\overline{CA}|`. -/
theorem IsRightAtC.dist_midpoint_abCenter_eq_of_sideBC_le_sideCA {t : Triangle ℝ P}
    (h : IsRightAtC t) (hle : sideBC t ≤ sideCA t) :
    dist (midpoint ℝ (t.points 0) (t.points 1)) (abCenter t) =
      sideBC t * sideAB t / (2 * sideCA t) := by
  have hsq0 := h.dist_midpoint_abCenter_sq
  rw [h.abRadius_eq_of_sideBC_le_sideCA hle] at hsq0
  have hca_ne : sideCA t ≠ 0 := (sideCA_pos t).ne'
  have hpyth : sideBC t ^ 2 + sideCA t ^ 2 = sideAB t ^ 2 := h.pythagorean.symm
  have h1 : ((sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideCA t)) ^ 2 -
      (sideAB t / 2) ^ 2 = (sideBC t * sideAB t / (2 * sideCA t)) ^ 2 := by
    rw [hpyth]
    field_simp [hca_ne]
    linear_combination -sideAB t ^ 2 * hpyth
  rw [h1] at hsq0
  exact (sq_eq_sq₀ dist_nonneg (by positivity [sideBC_pos t, sideAB_pos t, sideCA_pos t])).mp hsq0

/-- Exact distance `\overline{MP} = b \sqrt{a^2 + b^2} / (2a)` when `|\overline{CA}| \le
|\overline{BC}|`. -/
theorem IsRightAtC.dist_midpoint_abCenter_eq_of_sideCA_le_sideBC {t : Triangle ℝ P}
    (h : IsRightAtC t) (hle : sideCA t ≤ sideBC t) :
    dist (midpoint ℝ (t.points 0) (t.points 1)) (abCenter t) =
      sideCA t * sideAB t / (2 * sideBC t) := by
  have hsq0 := h.dist_midpoint_abCenter_sq
  rw [h.abRadius_eq_of_sideCA_le_sideBC hle] at hsq0
  have hbc_ne : sideBC t ≠ 0 := (sideBC_pos t).ne'
  have hpyth : sideBC t ^ 2 + sideCA t ^ 2 = sideAB t ^ 2 := h.pythagorean.symm
  have h1 : ((sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideBC t)) ^ 2 -
      (sideAB t / 2) ^ 2 = (sideCA t * sideAB t / (2 * sideBC t)) ^ 2 := by
    rw [hpyth]
    field_simp [hbc_ne]
    linear_combination -sideAB t ^ 2 * hpyth
  rw [h1] at hsq0
  exact (sq_eq_sq₀ dist_nonneg (by positivity [sideBC_pos t, sideAB_pos t, sideCA_pos t])).mp hsq0

private lemma IsRightAtC.abRadius_lt_dist_midpoint_add_half_sideAB {t : Triangle ℝ P}
    (h : IsRightAtC t) :
    abRadius t < sideAB t / 2 + dist (midpoint ℝ (t.points 0) (t.points 1)) (abCenter t) := by
  rcases le_total (sideBC t) (sideCA t) with hle | hge
  · rw [h.abRadius_eq_of_sideBC_le_sideCA hle, h.dist_midpoint_abCenter_eq_of_sideBC_le_sideCA hle]
    have hca : sideCA t ≠ 0 := (sideCA_pos t).ne'
    have hpyth := h.pythagorean
    have hdiff : sideAB t / 2 + sideBC t * sideAB t / (2 * sideCA t) -
        (sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideCA t) =
        sideAB t / (2 * sideCA t) * (sideBC t + sideCA t - sideAB t) := by
      rw [← hpyth]
      field_simp [hca]
      ring
    have htri := triangle_ineq_sideAB t
    have hpos : 0 < sideAB t / (2 * sideCA t) * (sideBC t + sideCA t - sideAB t) :=
      mul_pos (div_pos (sideAB_pos t) (by positivity [sideCA_pos t])) (by linarith)
    linarith
  · rw [h.abRadius_eq_of_sideCA_le_sideBC hge, h.dist_midpoint_abCenter_eq_of_sideCA_le_sideBC hge]
    have hbc : sideBC t ≠ 0 := (sideBC_pos t).ne'
    have hpyth := h.pythagorean
    have hdiff : sideAB t / 2 + sideCA t * sideAB t / (2 * sideBC t) -
        (sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideBC t) =
        sideAB t / (2 * sideBC t) * (sideBC t + sideCA t - sideAB t) := by
      rw [← hpyth]
      field_simp [hbc]
    have htri := triangle_ineq_sideAB t
    have hpos : 0 < sideAB t / (2 * sideBC t) * (sideBC t + sideCA t - sideAB t) :=
      mul_pos (div_pos (sideAB_pos t) (by positivity [sideBC_pos t])) (by linarith)
    linarith

private lemma IsRightAtC.midpoint_ne_abCenter {t : Triangle ℝ P} (h : IsRightAtC t) :
    midpoint ℝ (t.points 0) (t.points 1) ≠ abCenter t := by
  intro heq
  have hlt := h.abRadius_lt_dist_midpoint_add_half_sideAB
  have hsq0 := h.dist_midpoint_abCenter_sq
  rw [heq, dist_self, add_zero] at hlt
  rw [heq, dist_self] at hsq0
  have hrad : sideAB t / 2 ≤ abRadius t := by
    have hsq : (sideAB t / 2) ^ 2 ≤ abRadius t ^ 2 := by linarith
    exact (sq_le_sq₀ (by linarith [sideAB_pos t]) dist_nonneg).mp hsq
  linarith

private lemma IsRightAtC.exists_perpBisector_sphere_witness {t : Triangle ℝ P} (h : IsRightAtC t) :
    ∃ X ∈ perpBisector (t.points 0) (t.points 1),
      X ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
      Wbtw ℝ (abCenter t) (midpoint ℝ (t.points 0) (t.points 1)) X ∧
      abRadius t < dist X (abCenter t) := by
  have hM_perp0 : midpoint ℝ (t.points 0) (t.points 1) ∈
      perpBisector (t.points 0) (t.points 1) :=
    midpoint_mem_perpBisector (t.points 0) (t.points 1)
  have hP_perp0 : abCenter t ∈ perpBisector (t.points 0) (t.points 1) :=
    sideCenter_mem_perpBisector (not_collinear_vertices t)
  have hne0 := h.midpoint_ne_abCenter
  have hbound0 := h.abRadius_lt_dist_midpoint_add_half_sideAB
  have hr_pos : 0 < sideAB t / 2 := half_pos (sideAB_pos t)
  generalize sideAB t / 2 = r at hr_pos hbound0 ⊢
  generalize abRadius t = R at hbound0 ⊢
  generalize midpoint ℝ (t.points 0) (t.points 1) = M at hM_perp0 hne0 hbound0 ⊢
  generalize abCenter t = P₀ at hP_perp0 hne0 hbound0 ⊢
  set v : V := M -ᵥ P₀
  have hv_ne : v ≠ 0 := vsub_ne_zero.mpr hne0
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set X : P := (r / ‖v‖) • v +ᵥ M
  have hXP : X -ᵥ P₀ = (1 + r / ‖v‖) • v := by
    rw [← vsub_add_vsub_cancel X M P₀, vadd_vsub]
    change (r / ‖v‖) • v + v = (1 + r / ‖v‖) • v
    module
  have hw : Wbtw ℝ P₀ M X := by
    set s : ℝ := ‖v‖ / (‖v‖ + r)
    refine ⟨s, ⟨div_nonneg hv_norm.le (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply]
    symm
    rw [eq_vadd_iff_vsub_eq, hXP, smul_smul]
    have hcoeff : s * (1 + r / ‖v‖) = 1 := by
      dsimp [s]
      field_simp [hv_norm.ne', (by linarith : ‖v‖ + r ≠ 0)]
    rw [hcoeff, one_smul]
  refine ⟨X, ?_, ?_, hw, ?_⟩
  · have hM_eq : dist M (t.points 0) = dist M (t.points 1) :=
      mem_perpBisector_iff_dist_eq.mp hM_perp0
    have hP_eq : dist P₀ (t.points 0) = dist P₀ (t.points 1) :=
      mem_perpBisector_iff_dist_eq.mp hP_perp0
    have hsq_id : ∀ Y : P, dist Y (t.points 0) ^ 2 - dist Y (t.points 1) ^ 2 =
        2 * ⟪Y -ᵥ t.points 1, t.points 1 -ᵥ t.points 0⟫ + dist (t.points 0) (t.points 1) ^ 2 := by
      intro Y
      rw [dist_eq_norm_vsub V Y (t.points 0), dist_eq_norm_vsub V Y (t.points 1),
        dist_eq_norm_vsub V (t.points 0) (t.points 1),
        ← vsub_add_vsub_cancel Y (t.points 1) (t.points 0), norm_add_sq_real,
        ← neg_vsub_eq_vsub_rev (t.points 1) (t.points 0), norm_neg]
      ring
    have hM_id := hsq_id M
    have hP_id := hsq_id P₀
    rw [hM_eq, sub_self] at hM_id
    rw [hP_eq, sub_self] at hP_id
    have hv_orth0 : ⟪v, t.points 1 -ᵥ t.points 0⟫ = 0 := by
      have hsub : v = (M -ᵥ t.points 1) - (P₀ -ᵥ t.points 1) :=
        (vsub_sub_vsub_cancel_right M P₀ (t.points 1)).symm
      rw [hsub, inner_sub_left]
      linarith
    have hv_orth1 : ⟪v, t.points 0 -ᵥ t.points 1⟫ = 0 := by
      have hneg : t.points 0 -ᵥ t.points 1 = -(t.points 1 -ᵥ t.points 0) :=
        (neg_vsub_eq_vsub_rev (t.points 1) (t.points 0)).symm
      rw [hneg, inner_neg_right, hv_orth0, neg_zero]
    rw [mem_perpBisector_iff_inner_eq_inner] at hM_perp0 ⊢
    have hX0 : X -ᵥ t.points 0 = (r / ‖v‖) • v + (M -ᵥ t.points 0) := by
      rw [← vsub_add_vsub_cancel X M (t.points 0), vadd_vsub]
    have hX1 : X -ᵥ t.points 1 = (r / ‖v‖) • v + (M -ᵥ t.points 1) := by
      rw [← vsub_add_vsub_cancel X M (t.points 1), vadd_vsub]
    rw [hX0, hX1, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      hv_orth0, hv_orth1]
    simp only [starRingEnd_apply, star_trivial, mul_zero, zero_add]
    exact hM_perp0
  · rw [Metric.mem_sphere, dist_eq_norm_vsub V, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr_pos.le hv_norm.le), div_mul_cancel₀ _ hv_norm.ne']
  · have hpos1 : 0 ≤ 1 + r / ‖v‖ := by positivity
    have hdist : dist X P₀ = r + dist M P₀ := by
      rw [dist_eq_norm_vsub V X P₀, hXP, norm_smul, Real.norm_of_nonneg hpos1, add_mul, one_mul,
        div_mul_cancel₀ _ hv_norm.ne', dist_eq_norm_vsub V M P₀, add_comm]
    rw [hdist]
    exact hbound0

/-- Theorem 2.3 (``): every right-angled bulging triangle `\triangle_{R} BCA`
is inscribed in the circle `C` centered at the hypotenuse midpoint `M` of radius `|\overline{AM}|
= |\overline{AB}| / 2`:
1. All three vertices `A, B, C` lie on `C`;
2. The entire bulging triangle region lies inside the closed disk bounded by `C`;
3. The antipodal intersection `X` of the perpendicular bisector `\ell_{AB}` with `C` beyond `M`
   satisfies `r_{AB} = |\overline{AP}| < |\overline{XP}|`. -/
theorem thm_RBTcirc {t : Triangle ℝ P} (h : IsRightAtC t) :
    t.points 0 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
      t.points 1 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
      t.points 2 ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
      bulgingTriangleRegion t ⊆
        Metric.closedBall (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
      ∃ X ∈ perpBisector (t.points 0) (t.points 1),
        X ∈ Metric.sphere (midpoint ℝ (t.points 0) (t.points 1)) (sideAB t / 2) ∧
        Wbtw ℝ (abCenter t) (midpoint ℝ (t.points 0) (t.points 1)) X ∧
        abRadius t < dist X (abCenter t) :=
  ⟨h.vertices_mem_sphere.1, h.vertices_mem_sphere.2.1, h.vertices_mem_sphere.2.2,
    h.bulgingTriangleRegion_subset_closedBall, h.exists_perpBisector_sphere_witness⟩

/-- Remark 2.3: for a right-angled triangle at `C` with `|\overline{BC}| \le |\overline{CA}|`,
the circumcircle center-distance inequality `r_{AB} < |\overline{AM}| + |\overline{MP}|` is
equivalent to the Euclidean triangle inequality `|\overline{AB}| < |\overline{BC}| +
|\overline{CA}|`. -/
theorem rem_RBTcirc_triangle_ineq_essence {t : Triangle ℝ P} (h : IsRightAtC t)
    (hle : sideBC t ≤ sideCA t) :
    (abRadius t < sideAB t / 2 + dist (midpoint ℝ (t.points 0) (t.points 1)) (abCenter t) ↔
      sideAB t < sideBC t + sideCA t) ∧
    (sideAB t < sideBC t + sideCA t ↔
      sideBC t ^ 2 + sideCA t ^ 2 < (sideBC t + sideCA t) ^ 2) := by
  have hca : 0 < sideCA t := sideCA_pos t
  have hab : 0 < sideAB t := sideAB_pos t
  refine ⟨?_, ?_⟩
  · rw [h.abRadius_eq_of_sideBC_le_sideCA hle, h.dist_midpoint_abCenter_eq_of_sideBC_le_sideCA hle]
    have hpyth := h.pythagorean
    have hdiff : sideAB t / 2 + sideBC t * sideAB t / (2 * sideCA t) -
        (sideBC t ^ 2 + sideCA t ^ 2) / (2 * sideCA t) =
        sideAB t / (2 * sideCA t) * (sideBC t + sideCA t - sideAB t) := by
      rw [← hpyth]
      field_simp [hca.ne']
      ring
    have hfac : 0 < sideAB t / (2 * sideCA t) := div_pos hab (by positivity)
    constructor
    · intro hlt
      have hpos : 0 < sideAB t / (2 * sideCA t) * (sideBC t + sideCA t - sideAB t) := by
        linarith
      have hsub : 0 < sideBC t + sideCA t - sideAB t :=
        (mul_pos_iff_of_pos_left hfac).mp hpos
      linarith
    · intro htri
      have hpos : 0 < sideAB t / (2 * sideCA t) * (sideBC t + sideCA t - sideAB t) :=
        mul_pos hfac (by linarith)
      linarith
  · rw [← h.pythagorean]
    have hsum : 0 ≤ sideBC t + sideCA t := by linarith [sideBC_pos t]
    exact (sq_lt_sq₀ hab.le hsum).symm

end Papers.arxiv_2108_07725
