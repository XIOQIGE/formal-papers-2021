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

public import Papers.arxiv_2105_03532.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Formalization Notes and Counterexamples (`arXiv:2105.03532v1`)

Explicit counterexamples documenting four statement discrepancies in Javiera Barrera,
Eduardo Moreno, and Gonzalo Muñoz, *Convex envelopes for ray-concave functions*
(`ConvexEnvelopesReliability_arxiv.tex`, `arXiv:2105.03532v1`):

1. **One-dimensional counterexample (`theorem_main_dim_one_counterexample`)**:
   In dimension `n = 1`, for `P = [-1, 1] ⊆ ℝ¹` and `f x = -(x 0) ^ 2`, all stated hypotheses
   of Theorem 1 (`\label{thm:main}`, lines 187–195) and the standing nonempty-interior assumption
   (line 156) hold, and `raySecant P f` is convex on every region `B ∈ fullDimRegions P`
   (the hypothesis of Lemma 3, lines 655–662, which in the manuscript restricts `P ⊂ ℝ^n_+`
   but is invoked for general `P` in Theorem 1's proof at line 787), yet `raySecant P f v = -|v 0|`
   is not convex on `P`, differs from `Convex.convexEnvelopeOf P f` at `0` (`0 ≠ -1`), and is not
   the convex envelope of `f` on `P`.
2. **Denominator sign discrepancy in the Locatelli example
   (`example_locatelli_printed_formula_counterexample`)**:
   In Section 4 (lines 882–912), substituting `(x - 1, y)` into `\hat{f}_{\mathrm{vex}}(x, y)`
   gives denominator `2 * (x + y - 1)`, whereas line 908 prints `2 * (x + y + 1)`. The printed
   formula evaluates to `3 / 5` at `(2, 2)` and `1 / 3` at `(1, 1)`, whereas
   `Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) = 1`, so the printed formula is
   not the convex envelope on `locatelliPolytope`.
3. **Nondifferentiability at the origin in the reliability example
   (`example_prob_not_differentiable_at_zero`)**:
   In Example 1 (`\label{ex:probability_function}`, lines 100–102) and Section 4
   (`\eqref{eq:probfunction2D}`, lines 953–998), `probRelNeg (x, y) = -(x * y) / (x + y - x * y)`
   has directional slope `0` along `(t, 0)` and `-1 / 2` along `(t, t)` as `t → 0⁺`, so it is
   neither differentiable at `0` nor differentiable within `[0, 1]²` at `0`.
4. **Boundary singularity in the rational example
   (`example_rational_boundary_singularity_and_counterexample`)**:
   In Section 4 (lines 1000–1013), line 1005 states that `lim_{ε → 0} f(ε, y)` is linear,
   whereas for every `y ∈ [1, 2]` the printed rational function `ratFn (ε, y)` diverges to `+∞` as
   `ε → 0⁺`. Furthermore, `y ^ 2 / x` is not the convex envelope on `ratPolytope` for any
   real-valued boundary assignment `c(y)` on `x = 0`, and in fact no real-valued extension of
   `y ^ 2 / x` to `x = 0` is convex on `ratPolytope` (`not_convexOn_ratEnvelope_extension`).

## Main declarations

* `Papers.arxiv_2105_03532.theorem_main_dim_one_counterexample`
* `Papers.arxiv_2105_03532.locatelliPolytope`, `Papers.arxiv_2105_03532.locatelliFn`,
  `Papers.arxiv_2105_03532.locatelliPrintedFormula`,
  `Papers.arxiv_2105_03532.example_locatelli_printed_formula_counterexample`
* `Papers.arxiv_2105_03532.probRelNeg`,
  `Papers.arxiv_2105_03532.example_prob_not_differentiable_at_zero`
* `Papers.arxiv_2105_03532.ratPolytope`, `Papers.arxiv_2105_03532.ratFn`,
  `Papers.arxiv_2105_03532.not_convexOn_ratEnvelope_extension`,
  `Papers.arxiv_2105_03532.example_rational_boundary_singularity_and_counterexample`

## Source correspondence

Corresponds to `ConvexEnvelopesReliability_arxiv.tex`
(`arXiv:2105.03532v1`), compiled text strictly before `\end{document}` at line 1080:
* Line 156, Theorem 1 (`\label{thm:main}`, lines 187–195; proof invocation at line 787), and
  extension beyond `ℝ^n_+` of Lemma 3 (lines 655–662): `theorem_main_dim_one_counterexample`.
* Section 4, Locatelli example (lines 882–912):
  `example_locatelli_printed_formula_counterexample`.
* Section 1 (`\label{ex:probability_function}`, lines 100–102) and Section 4
  (`\eqref{eq:probfunction2D}`, lines 953–998): `example_prob_not_differentiable_at_zero`.
* Section 4, rational example (lines 1000–1013):
  `example_rational_boundary_singularity_and_counterexample`.

## Formalization notes

All four items formalize statement discrepancies in `arXiv:2105.03532v1` on standard Euclidean
spaces `EuclideanSpace ℝ (Fin n)` and `ℝ × ℝ`.
-/

public section

namespace Papers.arxiv_2105_03532

open Set Filter Topology

/-! ### 1. One-Dimensional Counterexample to Theorem 1 and Lemma 3 -/

section DimOneCounterexample

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private noncomputable def e1Vec : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private def dimOnePolytope : Set E1 := {x | x 0 ∈ Icc (-1 : ℝ) 1}

private def dimOneNegSq (x : E1) : ℝ := -(x 0) ^ 2

private lemma e1Vec_zero : e1Vec 0 = 1 := by simp [e1Vec]

private lemma neg_e1Vec_zero : (-e1Vec) 0 = -1 := by simp [e1Vec]

private lemma mem_dimOnePolytope_iff {x : E1} :
    x ∈ dimOnePolytope ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

private lemma dimOnePolytope_eq_segment :
    dimOnePolytope = segment ℝ (-e1Vec) e1Vec := by
  ext x
  rw [mem_dimOnePolytope_iff, segment_eq_image]
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨(x 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    simp [e1Vec]
    ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, e1Vec_zero]
    constructor <;> nlinarith

private lemma isPolytope_dimOnePolytope : Convex.IsPolytope dimOnePolytope := by
  rw [dimOnePolytope_eq_segment]
  exact Convex.isPolytope_segment (-e1Vec) e1Vec

private lemma zero_mem_dimOnePolytope : (0 : E1) ∈ dimOnePolytope := by
  rw [mem_dimOnePolytope_iff]
  norm_num

private lemma ball_zero_one_subset_dimOnePolytope :
    Metric.ball (0 : E1) 1 ⊆ dimOnePolytope := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
  rw [mem_dimOnePolytope_iff]
  exact abs_le.mp (hcoord.trans hx.le)

private lemma zero_mem_interior_dimOnePolytope : (0 : E1) ∈ interior dimOnePolytope :=
  interior_mono ball_zero_one_subset_dimOnePolytope
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)

private lemma contDiff_dimOneNegSq : ContDiff ℝ 1 dimOneNegSq := by
  have hfun : dimOneNegSq = fun x : E1 ↦ -(EuclideanSpace.proj (0 : Fin 1) x) ^ 2 := by
    ext x; rfl
  rw [hfun]
  exact ((EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ E1).contDiff.pow 2).neg

private lemma concaveOn_univ_dimOneNegSq : ConcaveOn ℝ Set.univ dimOneNegSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dimOneNegSq, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hdiff : -(a * x 0 + b * y 0) ^ 2 - (a * (-(x 0) ^ 2) + b * (-(y 0) ^ 2)) =
      a * b * (x 0 - y 0) ^ 2 := by
    have h1 : a = 1 - b := by linarith
    have h2 : b = 1 - a := by linarith
    calc
      -(a * x 0 + b * y 0) ^ 2 - (a * (-(x 0) ^ 2) + b * (-(y 0) ^ 2))
          = a * (1 - a) * (x 0) ^ 2 + b * (1 - b) * (y 0) ^ 2 - 2 * a * b * x 0 * y 0 := by
            ring
      _ = a * b * (x 0) ^ 2 + b * a * (y 0) ^ 2 - 2 * a * b * x 0 * y 0 := by
            rw [← h2, ← h1]
      _ = a * b * (x 0 - y 0) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
  linarith

private lemma isRayConcaveOn_dimOneNegSq : IsRayConcaveOn dimOnePolytope dimOneNegSq := by
  rw [isRayConcaveOn_iff_concaveOn_segment isPolytope_dimOnePolytope.isCompact
    isPolytope_dimOnePolytope.convex]
  intro v _ _
  exact concaveOn_univ_dimOneNegSq.subset (Set.subset_univ _)
    (convex_segment (rayEntry dimOnePolytope v) (rayExit dimOnePolytope v))

private lemma affineDim_dimOnePolytope : Convex.affineDim dimOnePolytope = 1 := by
  have hsub : Metric.closedBall (0 : E1) 1 ⊆ dimOnePolytope := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
    rw [mem_dimOnePolytope_iff]
    exact abs_le.mp (hcoord.trans hx)
  have hle1 : 1 ≤ Convex.affineDim dimOnePolytope := by
    have hball : Convex.affineDim (Metric.closedBall (0 : E1) 1) = 1 :=
      (Convex.affineDim_closedBall_eq_finrank (0 : E1) zero_lt_one).trans (by simp)
    linarith [Convex.affineDim_mono hsub]
  have hle2 : Convex.affineDim dimOnePolytope ≤ 1 := by
    rw [Convex.affineDim_def]
    simpa using Submodule.finrank_le (vectorSpan ℝ dimOnePolytope)
  omega

private lemma facet_subsingleton_dimOne {F : Set E1}
    (hF : Convex.IsFacet dimOnePolytope F) : F.Subsingleton := by
  have hF' := Convex.isFacet_iff.mp hF
  have hdimF : Convex.affineDim F = 0 := by
    have hP := affineDim_dimOnePolytope
    omega
  exact Convex.affineDim_eq_zero_iff_subsingleton.mp hdimF

private lemma convexOn_facet_dimOneNegSq :
    ∀ F, Convex.IsFacet dimOnePolytope F → ConvexOn ℝ F dimOneNegSq := by
  intro F hF
  have hsub : F.Subsingleton := facet_subsingleton_dimOne hF
  refine ⟨hsub.convex, fun x hx y hy a b _ _ hab ↦ ?_⟩
  rw [hsub hx hy, ← add_smul, hab, one_smul]
  simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]

private lemma rayScalarSet_dimOne_eq {v : E1} (hv : v ≠ 0) :
    rayScalarSet dimOnePolytope v = Icc 0 |v 0|⁻¹ := by
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have habs_pos : 0 < |v 0| := abs_pos.mpr hv0
  ext α
  rw [mem_rayScalarSet_iff, mem_Icc, mem_dimOnePolytope_iff]
  refine and_congr_right fun hα ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← abs_le, abs_mul, abs_of_nonneg hα, ← le_div_iff₀ habs_pos, one_div]

private lemma rayExit_dimOne_coord_sq {v : E1} (hv : v ≠ 0) :
    ((rayExit dimOnePolytope v) 0) ^ 2 = 1 ∧ |(rayExit dimOnePolytope v) 0| = 1 := by
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have hα_eq : rayExitScalar dimOnePolytope v = |v 0|⁻¹ := by
    rw [rayExitScalar_def, rayScalarSet_dimOne_eq hv]
    exact csSup_Icc (inv_nonneg.mpr (abs_nonneg _))
  rw [rayExit_def, hα_eq, PiLp.smul_apply, smul_eq_mul]
  have habs : |(|v 0|⁻¹ * v 0)| = 1 := by
    rw [abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hv0)]
  have hsq : (|v 0|⁻¹ * v 0) ^ 2 = 1 := by
    rw [← sq_abs, habs, one_pow]
  exact ⟨hsq, habs⟩

private lemma raySecant_dimOne_eq {v : E1} (hvP : v ∈ dimOnePolytope) :
    raySecant dimOnePolytope dimOneNegSq v = -|v 0| := by
  by_cases hv : v = 0
  · subst hv
    rw [raySecant_zero]
    simp [dimOneNegSq]
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i
      exact h0
    have habs_pos : 0 < |v 0| := abs_pos.mpr hv0
    have hent_sc : rayEntryScalar dimOnePolytope v = 0 :=
      rayEntryScalar_eq_zero_of_zero_mem zero_mem_dimOnePolytope v
    have hent : rayEntry dimOnePolytope v = 0 :=
      rayEntry_eq_zero_of_zero_mem zero_mem_dimOnePolytope v
    have hex_sc : rayExitScalar dimOnePolytope v = |v 0|⁻¹ := by
      rw [rayExitScalar_def, rayScalarSet_dimOne_eq hv]
      exact csSup_Icc (inv_nonneg.mpr (abs_nonneg _))
    have hex_ne : rayExitScalar dimOnePolytope v ≠ rayEntryScalar dimOnePolytope v := by
      rw [hex_sc, hent_sc]
      exact inv_ne_zero (abs_ne_zero.mpr hv0)
    have hwt : rayWeight dimOnePolytope v = 1 - |v 0| := by
      rw [rayWeight_def]
      split_ifs with heq
      · exact absurd heq hex_ne
      · rw [hex_sc, hent_sc, sub_zero]
        field_simp [abs_ne_zero.mpr hv0]
    have hfx : dimOneNegSq (rayExit dimOnePolytope v) = -1 := by
      rw [dimOneNegSq, (rayExit_dimOne_coord_sq hv).1]
    have hfe : dimOneNegSq (rayEntry dimOnePolytope v) = 0 := by
      rw [hent, dimOneNegSq]
      simp
    rw [raySecant_of_ne_zero hv, hwt, hfe, hfx]
    ring

private lemma isPositivelyHomogeneousOn_raySecant_dimOne :
    IsPositivelyHomogeneousOn dimOnePolytope (raySecant dimOnePolytope dimOneNegSq) := by
  rw [isPositivelyHomogeneousOn_def]
  intro v hvP t ht htv
  rw [raySecant_dimOne_eq htv, raySecant_dimOne_eq hvP]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  ring

private lemma convexOn_fullDimRegions_raySecant_dimOne :
    ∀ B ∈ fullDimRegions dimOnePolytope, ConvexOn ℝ B (raySecant dimOnePolytope dimOneNegSq) := by
  intro B hB
  rw [fullDimRegions_of_zero_mem zero_mem_dimOnePolytope] at hB
  obtain ⟨F, hF, rfl, hBint⟩ := hB
  have hFne : F.Nonempty := (Convex.isFacet_iff.mp hF).2.1
  have hFsub : F.Subsingleton := facet_subsingleton_dimOne hF
  obtain ⟨p, hpF⟩ := hFne
  have hFeq : F = {p} := Subset.antisymm (fun q hq ↦ mem_singleton_iff.mpr (hFsub hq hpF))
    (singleton_subset_iff.mpr hpF)
  have hex_ne0 : ∃ v ∈ regionOrigin dimOnePolytope F, v ≠ 0 := by
    obtain ⟨x, hxint⟩ := hBint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxint
    obtain ⟨r, hr, hball⟩ := hxint
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨(r / 2) • e1Vec, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have he1 : ‖e1Vec‖ = 1 := by simp [e1Vec]
        rw [he1, mul_one]
        linarith
      · refine smul_ne_zero (by positivity) fun h ↦ ?_
        have h0 := congrArg (fun z : E1 ↦ z 0) h
        simp [e1Vec] at h0
    · exact ⟨x, interior_subset (mem_interior_iff_mem_nhds.mpr
        (Metric.mem_nhds_iff.mpr ⟨r, hr, hball⟩)), hx0⟩
  obtain ⟨v₀, hv₀B, hv₀_ne⟩ := hex_ne0
  rw [mem_regionOrigin_iff] at hv₀B
  have hp_eq : rayExit dimOnePolytope v₀ = p := by
    rcases hv₀B.2 with rfl | ⟨_, hv₀F⟩
    · exact absurd rfl hv₀_ne
    · rw [hFeq, mem_singleton_iff] at hv₀F
      exact hv₀F
  have hp_abs : |p 0| = 1 := by
    rw [← hp_eq]
    exact (rayExit_dimOne_coord_sq hv₀_ne).2
  rcases abs_eq zero_le_one |>.mp hp_abs with hp1 | hp1
  · have hBeq : regionOrigin dimOnePolytope F = {w : E1 | w 0 ∈ Icc (0 : ℝ) 1} := by
      ext w
      rw [mem_regionOrigin_iff, mem_dimOnePolytope_iff]
      change (-1 ≤ w 0 ∧ w 0 ≤ 1) ∧ (w = 0 ∨ w ≠ 0 ∧ rayExit dimOnePolytope w ∈ F) ↔
        0 ≤ w 0 ∧ w 0 ≤ 1
      constructor
      · rintro ⟨⟨hw1, hw2⟩, rfl | ⟨hwne, hwex⟩⟩
        · norm_num
        · rw [hFeq, mem_singleton_iff] at hwex
          have hsc : rayExitScalar dimOnePolytope w = |w 0|⁻¹ := by
            rw [rayExitScalar_def, rayScalarSet_dimOne_eq hwne]
            exact csSup_Icc (inv_nonneg.mpr (abs_nonneg _))
          have hcoord := congrArg (fun z : E1 ↦ z 0) hwex
          rw [rayExit_def, hsc, hp1, PiLp.smul_apply, smul_eq_mul] at hcoord
          have hw0 : 0 < w 0 := by
            by_contra hle
            push Not at hle
            have hwne0 : w 0 ≠ 0 := fun h0 ↦ hwne (by ext i; fin_cases i; exact h0)
            have hwlt : w 0 < 0 := lt_of_le_of_ne hle hwne0
            rw [abs_of_neg hwlt, inv_neg, neg_mul, inv_mul_cancel₀ hwlt.ne] at hcoord
            norm_num at hcoord
          exact ⟨hw0.le, hw2⟩
      · rintro ⟨hw0, hw1⟩
        refine ⟨⟨by linarith, hw1⟩, ?_⟩
        by_cases hw : w = 0
        · exact Or.inl hw
        · refine Or.inr ⟨hw, ?_⟩
          have hwpos : 0 < w 0 :=
            lt_of_le_of_ne hw0 fun h ↦ hw (by ext i; fin_cases i; exact h.symm)
          have hsc : rayExitScalar dimOnePolytope w = (w 0)⁻¹ := by
            rw [rayExitScalar_def, rayScalarSet_dimOne_eq hw, abs_of_pos hwpos]
            exact csSup_Icc (inv_nonneg.mpr hwpos.le)
          rw [hFeq, mem_singleton_iff]
          ext i
          fin_cases i
          change (rayExit dimOnePolytope w) 0 = p 0
          rw [rayExit_def, hsc, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwpos.ne', hp1]
    rw [hBeq]
    have hconvB : Convex ℝ {w : E1 | w 0 ∈ Icc (0 : ℝ) 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    refine ⟨hconvB, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxP : x ∈ dimOnePolytope := ⟨by linarith [hx.1], hx.2⟩
    have hyP : y ∈ dimOnePolytope := ⟨by linarith [hy.1], hy.2⟩
    have hxyB : a • x + b • y ∈ {w : E1 | w 0 ∈ Icc (0 : ℝ) 1} := hconvB hx hy ha hb hab
    have hxyP : a • x + b • y ∈ dimOnePolytope := ⟨by linarith [hxyB.1], hxyB.2⟩
    rw [raySecant_dimOne_eq hxyP, raySecant_dimOne_eq hxP, raySecant_dimOne_eq hyP,
      abs_of_nonneg hxyB.1, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · have hBeq : regionOrigin dimOnePolytope F = {w : E1 | w 0 ∈ Icc (-1 : ℝ) 0} := by
      ext w
      rw [mem_regionOrigin_iff, mem_dimOnePolytope_iff]
      change (-1 ≤ w 0 ∧ w 0 ≤ 1) ∧ (w = 0 ∨ w ≠ 0 ∧ rayExit dimOnePolytope w ∈ F) ↔
        -1 ≤ w 0 ∧ w 0 ≤ 0
      constructor
      · rintro ⟨⟨hw1, hw2⟩, rfl | ⟨hwne, hwex⟩⟩
        · norm_num
        · rw [hFeq, mem_singleton_iff] at hwex
          have hsc : rayExitScalar dimOnePolytope w = |w 0|⁻¹ := by
            rw [rayExitScalar_def, rayScalarSet_dimOne_eq hwne]
            exact csSup_Icc (inv_nonneg.mpr (abs_nonneg _))
          have hcoord := congrArg (fun z : E1 ↦ z 0) hwex
          rw [rayExit_def, hsc, hp1, PiLp.smul_apply, smul_eq_mul] at hcoord
          have hw0 : w 0 < 0 := by
            by_contra hge
            push Not at hge
            have hwne0 : w 0 ≠ 0 := fun h0 ↦ hwne (by ext i; fin_cases i; exact h0)
            have hwgt : 0 < w 0 := lt_of_le_of_ne hge hwne0.symm
            rw [abs_of_pos hwgt, inv_mul_cancel₀ hwgt.ne'] at hcoord
            norm_num at hcoord
          exact ⟨hw1, hw0.le⟩
      · rintro ⟨hw1, hw0⟩
        refine ⟨⟨hw1, by linarith⟩, ?_⟩
        by_cases hw : w = 0
        · exact Or.inl hw
        · refine Or.inr ⟨hw, ?_⟩
          have hwneg : w 0 < 0 := lt_of_le_of_ne hw0 fun h ↦ hw (by ext i; fin_cases i; exact h)
          have hsc : rayExitScalar dimOnePolytope w = (-w 0)⁻¹ := by
            rw [rayExitScalar_def, rayScalarSet_dimOne_eq hw, abs_of_neg hwneg]
            exact csSup_Icc (inv_nonneg.mpr (by linarith))
          rw [hFeq, mem_singleton_iff]
          ext i
          fin_cases i
          change (rayExit dimOnePolytope w) 0 = p 0
          rw [rayExit_def, hsc, PiLp.smul_apply, smul_eq_mul, inv_neg, neg_mul,
            inv_mul_cancel₀ hwneg.ne, hp1]
    rw [hBeq]
    have hconvB : Convex ℝ {w : E1 | w 0 ∈ Icc (-1 : ℝ) 0} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    refine ⟨hconvB, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxP : x ∈ dimOnePolytope := ⟨hx.1, by linarith [hx.2]⟩
    have hyP : y ∈ dimOnePolytope := ⟨hy.1, by linarith [hy.2]⟩
    have hxyB : a • x + b • y ∈ {w : E1 | w 0 ∈ Icc (-1 : ℝ) 0} := hconvB hx hy ha hb hab
    have hxyP : a • x + b • y ∈ dimOnePolytope := ⟨hxyB.1, by linarith [hxyB.2]⟩
    rw [raySecant_dimOne_eq hxyP, raySecant_dimOne_eq hxP, raySecant_dimOne_eq hyP,
      abs_of_nonpos hxyB.2, abs_of_nonpos hx.2, abs_of_nonpos hy.2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

private lemma not_convexOn_raySecant_dimOne :
    ¬ ConvexOn ℝ dimOnePolytope (raySecant dimOnePolytope dimOneNegSq) := by
  intro hconv
  have hm : -e1Vec ∈ dimOnePolytope := by rw [mem_dimOnePolytope_iff, neg_e1Vec_zero]; norm_num
  have hp : e1Vec ∈ dimOnePolytope := by rw [mem_dimOnePolytope_iff, e1Vec_zero]; norm_num
  have hineq := hconv.2 hm hp (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-e1Vec) + (1 / 2 : ℝ) • e1Vec = 0 := by
    rw [smul_neg, neg_add_cancel]
  rw [hmid, raySecant_dimOne_eq zero_mem_dimOnePolytope, raySecant_dimOne_eq hm,
    raySecant_dimOne_eq hp, neg_e1Vec_zero, e1Vec_zero] at hineq
  norm_num at hineq

private lemma convexEnvelopeOf_dimOne_zero :
    Convex.convexEnvelopeOf dimOnePolytope dimOneNegSq 0 = -1 := by
  have hmin : Convex.IsConvexMinorantOf dimOnePolytope dimOneNegSq (fun _ ↦ (-1 : ℝ)) := by
    refine Convex.IsConvexMinorantOf.const fun x hx ↦ ?_
    rw [mem_dimOnePolytope_iff] at hx
    have hsq : (x 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [dimOneNegSq]
    linarith
  have hbdd : BddBelow (dimOneNegSq '' dimOnePolytope) :=
    ⟨-1, by rintro _ ⟨x, hx, rfl⟩; exact hmin.2 x hx⟩
  have hge : -1 ≤ Convex.convexEnvelopeOf dimOnePolytope dimOneNegSq 0 :=
    Convex.le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ _ zero_mem_dimOnePolytope)
  have hm : -e1Vec ∈ dimOnePolytope := by rw [mem_dimOnePolytope_iff, neg_e1Vec_zero]; norm_num
  have hp : e1Vec ∈ dimOnePolytope := by rw [mem_dimOnePolytope_iff, e1Vec_zero]; norm_num
  have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ) • (![-e1Vec, e1Vec] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [smul_neg]
  have hle := Convex.convexEnvelopeOf_le_sum_of_convexComb hbdd (s := Finset.univ)
    (w := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (p := ![-e1Vec, e1Vec])
    (fun _ _ ↦ by norm_num) (by simp) (fun i _ ↦ by fin_cases i <;> assumption)
  rw [hcomb, Fin.sum_univ_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dimOneNegSq, neg_e1Vec_zero,
    e1Vec_zero] at hle
  norm_num at hle
  exact le_antisymm hle hge

/-- **Dimension-one counterexample to Theorem 1 (`\label{thm:main}`)**:
for `P = [-1, 1] ⊆ EuclideanSpace ℝ (Fin 1)` and `f x = -(x 0) ^ 2`, all stated hypotheses of
Theorem 1, the standing nonempty-interior assumption, and regionwise convexity of `raySecant P f`
on every `B ∈ fullDimRegions P` hold (refuting Theorem 1 and any extension of Lemma 3 beyond
`ℝ^n_+`), yet `raySecant P f` is not convex on `P`, takes value
`0 ≠ -1 = Convex.convexEnvelopeOf P f 0` at `0`, and is not the convex envelope of `f` on `P`. -/
theorem theorem_main_dim_one_counterexample :
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    Convex.IsPolytope P ∧
      (interior P).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior P ∧
      ContDiff ℝ 1 f ∧
      IsRayConcaveOn P f ∧
      (∀ F, Convex.IsFacet P F → ConvexOn ℝ F f) ∧
      IsPositivelyHomogeneousOn P (raySecant P f) ∧
      (∀ B ∈ fullDimRegions P, ConvexOn ℝ B (raySecant P f)) ∧
      ¬ ConvexOn ℝ P (raySecant P f) ∧
      raySecant P f 0 = 0 ∧
      Convex.convexEnvelopeOf P f 0 = -1 ∧
      raySecant P f 0 ≠ Convex.convexEnvelopeOf P f 0 ∧
      ¬ Convex.IsConvexEnvelopeOn P f (raySecant P f) := by
  intro P f
  change Convex.IsPolytope dimOnePolytope ∧
    (interior dimOnePolytope).Nonempty ∧
    (0 : E1) ∈ interior dimOnePolytope ∧
    ContDiff ℝ 1 dimOneNegSq ∧
    IsRayConcaveOn dimOnePolytope dimOneNegSq ∧
    (∀ F, Convex.IsFacet dimOnePolytope F → ConvexOn ℝ F dimOneNegSq) ∧
    IsPositivelyHomogeneousOn dimOnePolytope (raySecant dimOnePolytope dimOneNegSq) ∧
    (∀ B ∈ fullDimRegions dimOnePolytope, ConvexOn ℝ B (raySecant dimOnePolytope dimOneNegSq)) ∧
    ¬ ConvexOn ℝ dimOnePolytope (raySecant dimOnePolytope dimOneNegSq) ∧
    raySecant dimOnePolytope dimOneNegSq 0 = 0 ∧
    Convex.convexEnvelopeOf dimOnePolytope dimOneNegSq 0 = -1 ∧
    raySecant dimOnePolytope dimOneNegSq 0 ≠
      Convex.convexEnvelopeOf dimOnePolytope dimOneNegSq 0 ∧
    ¬ Convex.IsConvexEnvelopeOn dimOnePolytope dimOneNegSq (raySecant dimOnePolytope dimOneNegSq)
  have hsec0 : raySecant dimOnePolytope dimOneNegSq 0 = 0 := by
    rw [raySecant_zero]; simp [dimOneNegSq]
  have henv0 : Convex.convexEnvelopeOf dimOnePolytope dimOneNegSq 0 = -1 :=
    convexEnvelopeOf_dimOne_zero
  refine ⟨isPolytope_dimOnePolytope, ⟨0, zero_mem_interior_dimOnePolytope⟩,
    zero_mem_interior_dimOnePolytope, contDiff_dimOneNegSq, isRayConcaveOn_dimOneNegSq,
    convexOn_facet_dimOneNegSq, isPositivelyHomogeneousOn_raySecant_dimOne,
    convexOn_fullDimRegions_raySecant_dimOne, not_convexOn_raySecant_dimOne, hsec0, henv0,
    by rw [hsec0, henv0]; norm_num, fun h ↦ not_convexOn_raySecant_dimOne h.convexOn⟩

end DimOneCounterexample

/-! ### 2. Denominator Sign Discrepancy in the Locatelli Example -/

section LocatelliCounterexample

/-- Polytope `P = {(x, y) ∈ ℝ² | -x + 2y ≤ 2, 1 ≤ x ≤ 2, 0 ≤ y ≤ 2}` from Section 4
(lines 882–912) of `arXiv:2105.03532v1`. -/
@[expose] def locatelliPolytope : Set (ℝ × ℝ) :=
  {p | -p.1 + 2 * p.2 ≤ 2 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2}

/-- Definitional expansion of `Papers.arxiv_2105_03532.locatelliPolytope`. -/
theorem locatelliPolytope_def :
    locatelliPolytope =
      {p | -p.1 + 2 * p.2 ≤ 2 ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2} := rfl

/-- Objective function `f(x, y) = y / x` from the Section 4 Locatelli example. -/
@[expose] noncomputable def locatelliFn (p : ℝ × ℝ) : ℝ := p.2 / p.1

/-- Definitional expansion of `Papers.arxiv_2105_03532.locatelliFn`. -/
theorem locatelliFn_def (p : ℝ × ℝ) : locatelliFn p = p.2 / p.1 := rfl

/-- Printed candidate envelope formula from line 908 of `arXiv:2105.03532v1`, which writes
`2 * (x + y + 1)` rather than `2 * (x + y - 1)` in the denominator of the first branch. -/
@[expose] noncomputable def locatelliPrintedFormula (p : ℝ × ℝ) : ℝ :=
  if 2 * (p.1 - 1) ≤ p.2 then p.2 * (1 - p.1 + 2 * p.2) / (2 * (p.1 + p.2 + 1))
  else (1 / 2) * p.2

/-- Definitional expansion of `Papers.arxiv_2105_03532.locatelliPrintedFormula`. -/
theorem locatelliPrintedFormula_def (p : ℝ × ℝ) :
    locatelliPrintedFormula p =
      if 2 * (p.1 - 1) ≤ p.2 then p.2 * (1 - p.1 + 2 * p.2) / (2 * (p.1 + p.2 + 1))
      else (1 / 2) * p.2 := rfl

/-- Counterexample showing the printed formula on line 908 of `arXiv:2105.03532v1` is not the
convex envelope of `locatelliFn` on `locatelliPolytope`: `(2, 2)` and `(1, 1)` lie in
`locatelliPolytope`, the printed formula evaluates to `3 / 5` and `1 / 3` respectively, whereas
`Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) = 1`. -/
theorem example_locatelli_printed_formula_counterexample :
    ((2 : ℝ), (2 : ℝ)) ∈ locatelliPolytope ∧
      ((1 : ℝ), (1 : ℝ)) ∈ locatelliPolytope ∧
      locatelliPrintedFormula (2, 2) = 3 / 5 ∧
      locatelliPrintedFormula (1, 1) = 1 / 3 ∧
      Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) = 1 ∧
      ¬ Convex.IsConvexEnvelopeOn locatelliPolytope locatelliFn locatelliPrintedFormula := by
  have h22 : ((2 : ℝ), (2 : ℝ)) ∈ locatelliPolytope := by
    rw [locatelliPolytope_def]
    simp only [mem_ofPred_eq]
    norm_num
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ locatelliPolytope := by
    rw [locatelliPolytope_def]
    simp only [mem_ofPred_eq]
    norm_num
  have hp22 : locatelliPrintedFormula (2, 2) = 3 / 5 := by
    rw [locatelliPrintedFormula_def]
    norm_num
  have hp11 : locatelliPrintedFormula (1, 1) = 1 / 3 := by
    rw [locatelliPrintedFormula_def]
    norm_num
  have hconv : Convex ℝ locatelliPolytope := by
    intro p hp q hq a b ha hb hab
    rw [locatelliPolytope_def] at hp hq ⊢
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  let h : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2
  have hmin : Convex.IsConvexMinorantOf locatelliPolytope locatelliFn h := by
    refine ⟨⟨convex_convexHull ℝ _, fun x _ y _ a b _ _ _ ↦ ?_⟩, fun p hp ↦ ?_⟩
    · dsimp only [h]
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      exact le_of_eq (by ring)
    · rw [locatelliPolytope_def] at hp
      rw [locatelliFn_def]
      have hx_pos : 0 < p.1 := by linarith [hp.2.1]
      dsimp only [h]
      rw [le_div_iff₀ hx_pos]
      nlinarith [hp.2.2.1, hp.2.2.2.1]
  have hbdd : BddBelow (locatelliFn '' locatelliPolytope) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [locatelliPolytope_def] at hp
    rw [locatelliFn_def]
    exact div_nonneg hp.2.2.2.1 (by linarith [hp.2.1])
  have henv22 : Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) = 1 := by
    have hge : 1 ≤ Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) := by
      have h1 := Convex.le_convexEnvelopeOf_of_mem hmin (subset_convexHull ℝ _ h22)
      dsimp only [h] at h1
      linarith
    have hle : Convex.convexEnvelopeOf locatelliPolytope locatelliFn (2, 2) ≤ 1 := by
      have h2 := Convex.convexEnvelopeOf_le_of_mem hbdd h22
      rw [locatelliFn_def] at h2
      linarith
    exact le_antisymm hle hge
  refine ⟨h22, h11, hp22, hp11, henv22, fun hce ↦ ?_⟩
  have hmin_on : Convex.IsConvexMinorantOn locatelliPolytope locatelliFn h :=
    (Convex.isConvexMinorantOf_of_convex hconv).mp hmin
  have hle := hce.le_of_isConvexMinorantOn hmin_on h22
  dsimp only [h] at hle
  linarith

end LocatelliCounterexample

/-! ### 3. Nondifferentiability at the Origin in the Reliability Example -/

section ProbCounterexample

/-- Negated two-component reliability reduction function
`f̂(x, y) = -(x * y) / (x + y - x * y)` from Section 1 (`\label{ex:probability_function}`) and
Section 4 (`\eqref{eq:probfunction2D}`) of `arXiv:2105.03532v1`. -/
@[expose] noncomputable def probRelNeg (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(p 0 * p 1) / (p 0 + p 1 - p 0 * p 1)

/-- Definitional expansion of `Papers.arxiv_2105_03532.probRelNeg`. -/
theorem probRelNeg_def (p : EuclideanSpace ℝ (Fin 2)) :
    probRelNeg p = -(p 0 * p 1) / (p 0 + p 1 - p 0 * p 1) := rfl

private lemma tendsto_probRelNeg_slope {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : HasFDerivWithinAt probRelNeg L S 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ S) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * probRelNeg (t • v)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (L v)) := by
  have hg : HasDerivWithinAt (fun t : ℝ ↦ t • v) v (Icc (0 : ℝ) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ probRelNeg (t • v)) (L v) (Icc (0 : ℝ) 1) 0 :=
    hL.comp_hasDerivWithinAt_of_eq 0 hg (fun t ht ↦ hmaps t ht) (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hcomp
  have hmono : 𝓝[Ioo (0 : ℝ) 1] 0 ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 :=
    nhdsWithin_mono 0 fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
  refine (hcomp.mono_left hmono).congr' ?_
  refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
  have h0 : probRelNeg ((0 : ℝ) • v) = 0 := by simp [probRelNeg_def]
  simp only [slope_def_field, sub_zero, h0]
  ring

/-- The negated reliability function `probRelNeg` is neither differentiable at `0` nor
differentiable within `[0, 1]²` at `0`, because its directional slope along `(t, 0)` is `0` while
along `(t, t)` it tends to `-1 / 2`. -/
theorem example_prob_not_differentiable_at_zero :
    ¬ DifferentiableAt ℝ probRelNeg 0 ∧
      ¬ DifferentiableWithinAt ℝ probRelNeg
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1} 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1}
  have hnot : ¬ DifferentiableWithinAt ℝ probRelNeg S 0 := by
    intro hdiff
    have hL := hdiff.hasFDerivWithinAt
    let L := fderivWithin ℝ probRelNeg S 0
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hmaps₀ : ∀ t ∈ Icc (0 : ℝ) 1, t • u₀ ∈ S := fun t ht ↦ by
      refine ⟨?_, ?_⟩ <;> simp [u₀, ht.1, ht.2]
    have hmaps₁ : ∀ t ∈ Icc (0 : ℝ) 1, t • u₁ ∈ S := fun t ht ↦ by
      refine ⟨?_, ?_⟩ <;> simp [u₁, ht.1, ht.2]
    have hmaps_diag : ∀ t ∈ Icc (0 : ℝ) 1, t • (u₀ + u₁) ∈ S := fun t ht ↦ by
      refine ⟨?_, ?_⟩ <;> simp [u₀, u₁, ht.1, ht.2]
    have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hslope₀ : Tendsto (fun t : ℝ ↦ t⁻¹ * probRelNeg (t • u₀)) (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      simp [probRelNeg_def, u₀]
    have hslope₁ : Tendsto (fun t : ℝ ↦ t⁻¹ * probRelNeg (t • u₁)) (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
      simp [probRelNeg_def, u₁]
    have hL₀ : L u₀ = 0 := tendsto_nhds_unique (tendsto_probRelNeg_slope hL hmaps₀) hslope₀
    have hL₁ : L u₁ = 0 := tendsto_nhds_unique (tendsto_probRelNeg_slope hL hmaps₁) hslope₁
    have hLdiag0 : L (u₀ + u₁) = 0 := by rw [map_add, hL₀, hL₁, add_zero]
    have hslope_diag : Tendsto (fun t : ℝ ↦ t⁻¹ * probRelNeg (t • (u₀ + u₁)))
        (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (-1 / 2)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (-1 : ℝ) / (2 - t)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      have hlim : Tendsto (fun t : ℝ ↦ (-1 : ℝ) / (2 - t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (-1 / 2)) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht.1
      have h2t : 2 - t ≠ 0 := by linarith [ht.2]
      have hu00 : u₀ 0 = 1 := by simp [u₀]
      have hu01 : u₀ 1 = 0 := by simp [u₀]
      have hu10 : u₁ 0 = 0 := by simp [u₁]
      have hu11 : u₁ 1 = 1 := by simp [u₁]
      dsimp only
      rw [probRelNeg_def]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu00, hu01, hu10, hu11]
      rw [show t * (1 + 0) + t * (0 + 1) - t * (1 + 0) * (t * (0 + 1)) = t * (2 - t) by ring]
      field_simp [ht_pos.ne', h2t]
      ring
    have hLdiag1 : L (u₀ + u₁) = -1 / 2 :=
      tendsto_nhds_unique (tendsto_probRelNeg_slope hL hmaps_diag) hslope_diag
    linarith
  exact ⟨fun h ↦ hnot h.differentiableWithinAt, hnot⟩

end ProbCounterexample

/-! ### 4. Boundary Singularity in the Section 4 Rational Example -/

section RationalCounterexample

/-- Polytope `P = {(x, y) ∈ ℝ² | 0 ≤ x, 0 ≤ y, 1 ≤ x + y ≤ 2}` from Section 4 (lines 1000–1013)
of `arXiv:2105.03532v1`. -/
@[expose] def ratPolytope : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2}

/-- Definitional expansion of `Papers.arxiv_2105_03532.ratPolytope`. -/
theorem ratPolytope_def :
    ratPolytope = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 2} := rfl

/-- Printed rational function `f(x, y)` from Section 4 (line 1002) of `arXiv:2105.03532v1`. -/
@[expose] noncomputable def ratFn (p : ℝ × ℝ) : ℝ :=
  -(p.2 * (p.1 ^ 3 * p.2 ^ 2 + 2 * p.1 ^ 4 * p.2 - 3 * p.1 ^ 3 * p.2 - p.1 ^ 2 * p.2 +
    p.1 ^ 5 - 3 * p.1 ^ 4 + 2 * p.1 ^ 3 - 2 * p.1 * p.2 ^ 2 - p.2 ^ 3)) /
    (p.1 * (p.1 + p.2) ^ 2)

/-- Definitional expansion of `Papers.arxiv_2105_03532.ratFn`. -/
theorem ratFn_def (p : ℝ × ℝ) :
    ratFn p =
      -(p.2 * (p.1 ^ 3 * p.2 ^ 2 + 2 * p.1 ^ 4 * p.2 - 3 * p.1 ^ 3 * p.2 - p.1 ^ 2 * p.2 +
        p.1 ^ 5 - 3 * p.1 ^ 4 + 2 * p.1 ^ 3 - 2 * p.1 * p.2 ^ 2 - p.2 ^ 3)) /
        (p.1 * (p.1 + p.2) ^ 2) := rfl

/-- No real-valued extension of `(x, y) ↦ y ^ 2 / x` to the boundary `x = 0` is convex on
`ratPolytope`. -/
theorem not_convexOn_ratEnvelope_extension (d : ℝ → ℝ) :
    ¬ ConvexOn ℝ ratPolytope (fun p ↦ if p.1 = 0 then d p.2 else p.2 ^ 2 / p.1) := by
  intro hconv
  let M : ℝ := max (d 1) 1
  let t : ℝ := (2 * (|M| + 1))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  have ht_le_half : t ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    exact inv_anti₀ zero_lt_two (by linarith [abs_nonneg M])
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ ratPolytope := by
    rw [ratPolytope_def]; simp only [mem_ofPred_eq]; norm_num
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ ratPolytope := by
    rw [ratPolytope_def]; simp only [mem_ofPred_eq]; norm_num
  have hineq := hconv.2 h01 h11 (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
  have hcomb : (1 - t) • ((0 : ℝ), (1 : ℝ)) + t • ((1 : ℝ), (1 : ℝ)) = (t, 1) := by
    ext <;> simp
  rw [hcomb] at hineq
  simp only [ht_pos.ne', ↓reduceIte, smul_eq_mul, one_pow, one_ne_zero] at hineq
  have hinv_t : 1 / t = 2 * (|M| + 1) := by
    dsimp [t]
    rw [one_div, inv_inv]
  have hrhs : (1 - t) * d 1 + t * (1 / 1) ≤ |M| := by
    have hd1 : d 1 ≤ M := le_max_left _ _
    have h1M : (1 : ℝ) ≤ M := le_max_right _ _
    have hM_abs : M ≤ |M| := le_abs_self M
    nlinarith
  linarith [abs_nonneg M]

/-- Boundary singularity and counterexample for the Section 4 rational example (lines 1000–1013)
of `arXiv:2105.03532v1`: for every `y ∈ [1, 2]`, `ratFn (ε, y) → +∞` as `ε → 0⁺` (contrary to
the stated linearity of `lim_{ε → 0} f(ε, y)` on line 1005), and `y ^ 2 / x` is not the convex
envelope on `ratPolytope` for any real-valued boundary extension `c(y)` at `x = 0`. -/
theorem example_rational_boundary_singularity_and_counterexample :
    (∀ y ∈ Icc (1 : ℝ) 2,
      Tendsto (fun ε : ℝ ↦ ratFn (ε, y)) (𝓝[>] 0) atTop) ∧
      (∀ c : ℝ → ℝ,
        ¬ Convex.IsConvexEnvelopeOn ratPolytope
          (fun p ↦ if p.1 = 0 then c p.2 else ratFn p)
          (fun p ↦ p.2 ^ 2 / p.1)) := by
  constructor
  · intro y hy
    have hy1 : 1 ≤ y := hy.1
    have hy_pos : 0 < y := by linarith
    have hy_sq_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
    have h1 : Tendsto (fun ε : ℝ ↦ y ^ 2 / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hy_sq_pos)
    have h2 : Tendsto
        (fun ε : ℝ ↦ ε ^ 2 * y * (ε + y - 1) * (2 - ε - y) / (ε + y) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ ε ^ 2 * y * (ε + y - 1) * (2 - ε - y) / (ε + y) ^ 2) 0 := by
        refine ContinuousAt.div ?_ ?_ (by positivity)
        · fun_prop
        · fun_prop
      have hval : (0 : ℝ) ^ 2 * y * (0 + y - 1) * (2 - 0 - y) / (0 + y) ^ 2 = 0 := by ring
      simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsum := h1.atTop_add h2
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hε_pos : 0 < ε := hε
    have hεy_pos : 0 < ε + y := by linarith
    dsimp only
    rw [ratFn_def]
    field_simp [hε_pos.ne', hεy_pos.ne']
    ring
  · intro c hce
    have hconv : ConvexOn ℝ ratPolytope (fun p : ℝ × ℝ ↦ p.2 ^ 2 / p.1) := hce.convexOn
    have heq : (fun p : ℝ × ℝ ↦ p.2 ^ 2 / p.1) =
        (fun p : ℝ × ℝ ↦ if p.1 = 0 then (0 : ℝ) else p.2 ^ 2 / p.1) := by
      ext p
      split_ifs with hp
      · simp [hp]
      · rfl
    rw [heq] at hconv
    exact not_convexOn_ratEnvelope_extension (fun _ ↦ 0) hconv

end RationalCounterexample

end Papers.arxiv_2105_03532
