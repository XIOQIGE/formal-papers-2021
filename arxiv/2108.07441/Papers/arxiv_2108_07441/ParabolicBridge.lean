module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2108_07441.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Parabola

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Convex.Between
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Parabolic Model Bridge and Hyperbolic Convexity

This module bridges hyperbolic straight-line drawings in `UpperHalfPlane` (`ℍ`) to Euclidean
straight-line drawings in `ℂ` via TauCeti's parabolic homeomorphism `UpperHalfPlane.parabolaMap`,
and establishes fundamental hyperbolic convexity and orthogonal-projection lemmas:

* `parabolaMap_image_geodesicSegment`, `parabolaMap_image_openGeodesicSegment`,
  `parabolaMap_image_triangle`, and `isHyperbolicPlanarDrawing_iff_parabola`.
* Explicit bi-Lipschitz distortion bounds on `closedBall I 1`
  (`dist_parabolaMap_le_of_mem_closedBall_I`, `dist_le_mul_dist_parabolaMap_of_mem_closedBall_I`).
* Orthogonal projection onto geodesics (`exists_foot_geodesicLine`), convexity of hyperbolic metric
  balls and tubular neighborhoods of geodesics, and the segment distance bound
  `infDist_geodesicSegment_le_of_mem`.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set SimpleGraph UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Parabolic Coordinates Bridge (`parabolaMap`) -/

/-- `parabolaMap` is injective on `ℍ`. -/
theorem parabolaMap_injective : Function.Injective parabolaMap :=
  isOpenEmbedding_parabolaMap.injective

/-- For any two distinct points `z ≠ w` in `ℍ`, `parabolaMap` sends the hyperbolic geodesic line
through `z` and `w` into the Euclidean affine line through `parabolaMap z` and `parabolaMap w`. -/
theorem parabolaMap_mem_affineSpan_of_mem_range_geodesicLine {z w u : ℍ} (hzw : z ≠ w)
    (hu : u ∈ Set.range (geodesicLine (geodesicBetween z w))) :
    ∃ t : ℝ, parabolaMap u = (1 - t) • parabolaMap z + t • parabolaMap w := by
  by_cases hre : z.re = w.re
  · have hgeod : ∀ x ∈ Set.range (geodesicLine (geodesicBetween z w)), x.re = z.re := by
      intro x hx
      rcases lt_or_gt_of_ne (fun him ↦ hzw (UpperHalfPlane.ext_re_im hre him)) with hlt | hgt
      · rw [geodesicBetween_eq_toPoint_of_re_eq hre hlt] at hx
        rcases hx with ⟨s, rfl⟩
        exact re_geodesicLine_toPoint z s
      · rw [range_geodesicLine_geodesicBetween_swap,
          geodesicBetween_eq_toPoint_of_re_eq hre.symm hgt] at hx
        rcases hx with ⟨s, rfl⟩
        exact (re_geodesicLine_toPoint w s).trans hre.symm
    have hure : u.re = z.re := hgeod u hu
    have hnorm : Complex.normSq (w : ℂ) ≠ Complex.normSq (z : ℂ) := by
      intro heq
      apply hzw
      apply UpperHalfPlane.ext_re_im hre
      have hsq : w.im ^ 2 = z.im ^ 2 := by
        simp only [Complex.normSq_apply, coe_re, coe_im, hre] at heq
        nlinarith
      nlinarith [z.im_pos, w.im_pos]
    refine ⟨(Complex.normSq (u : ℂ) - Complex.normSq (z : ℂ)) /
        (Complex.normSq (w : ℂ) - Complex.normSq (z : ℂ)), ?_⟩
    apply Complex.ext
    · simp only [parabolaMap_re, Complex.add_re, Complex.smul_re, smul_eq_mul, hre, hure]
      ring
    · simp only [parabolaMap_im, Complex.add_im, Complex.smul_im, smul_eq_mul]
      have hne : Complex.normSq (w : ℂ) - Complex.normSq (z : ℂ) ≠ 0 := sub_ne_zero.mpr hnorm
      field_simp [hne]
      ring
  · set c := circleCenter z w
    have hzu : Complex.normSq ((u : ℂ) - c) = Complex.normSq ((z : ℂ) - c) :=
      (mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre u).mp hu
    have hzwc : Complex.normSq ((w : ℂ) - c) = Complex.normSq ((z : ℂ) - c) :=
      (mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre w).mp
        (mem_range_geodesicLine_geodesicBetween_right z w)
    refine ⟨(u.re - z.re) / (w.re - z.re), ?_⟩
    have hne : w.re - z.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
    apply Complex.ext
    · simp only [parabolaMap_re, Complex.add_re, Complex.smul_re, smul_eq_mul]
      field_simp [hne]
      ring
    · simp only [parabolaMap_im, Complex.add_im, Complex.smul_im, smul_eq_mul]
      have hz_eq : Complex.normSq (u : ℂ) - Complex.normSq (z : ℂ) = 2 * c * (u.re - z.re) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, coe_re, coe_im] at hzu ⊢
        linarith
      have hw_eq : Complex.normSq (w : ℂ) - Complex.normSq (z : ℂ) = 2 * c * (w.re - z.re) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, coe_re, coe_im] at hzwc ⊢
        linarith
      field_simp [hne]
      linear_combination (w.re - z.re) * hz_eq - (u.re - z.re) * hw_eq

/-- Conversely, every Euclidean convex combination of `parabolaMap z` and `parabolaMap w` comes
from a point on the hyperbolic geodesic segment `geodesicSegment z w`. -/
theorem parabolaMap_image_geodesicSegment (z w : ℍ) :
    parabolaMap '' geodesicSegment z w = segment ℝ (parabolaMap z) (parabolaMap w) := by
  rcases eq_or_ne z w with rfl | hzw
  · simp [geodesicSegment_self, segment_same]
  have hpne : parabolaMap w - parabolaMap z ≠ 0 :=
    sub_ne_zero.mpr (parabolaMap_injective.ne hzw.symm)
  let dir : ℂ := parabolaMap w - parabolaMap z
  let coord : ℍ → ℝ := fun u ↦
    ((parabolaMap u - parabolaMap z).re * dir.re +
      (parabolaMap u - parabolaMap z).im * dir.im) / Complex.normSq dir
  have hcoord_line : ∀ u t, parabolaMap u = (1 - t) • parabolaMap z + t • parabolaMap w →
      coord u = t := by
    intro u t ht
    have hdiff : parabolaMap u - parabolaMap z = t • dir := by
      rw [ht]; simp only [dir]; module
    have hns : Complex.normSq dir ≠ 0 := (Complex.normSq_pos.mpr hpne).ne'
    simp only [coord, hdiff, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [show t * dir.re * dir.re + t * dir.im * dir.im = t * Complex.normSq dir by
      rw [Complex.normSq_apply]; ring]
    exact mul_div_cancel_right₀ t hns
  have hcoord_z : coord z = 0 := hcoord_line z 0 (by simp)
  have hcoord_w : coord w = 1 := hcoord_line w 1 (by simp)
  let f : ℝ → ℝ := fun s ↦ coord (geodesicLine (geodesicBetween z w) s)
  have hf_cont : Continuous f := by
    have hp : Continuous parabolaMap := isOpenEmbedding_parabolaMap.continuous
    have hc : Continuous coord := by
      unfold coord
      fun_prop
    exact hc.comp (isometry_geodesicLine _).continuous
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    obtain ⟨t₁, ht₁⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hzw ⟨s₁, rfl⟩
    obtain ⟨t₂, ht₂⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hzw ⟨s₂, rfl⟩
    have h1 : f s₁ = t₁ := hcoord_line _ t₁ ht₁
    have h2 : f s₂ = t₂ := hcoord_line _ t₂ ht₂
    have ht : t₁ = t₂ := by linarith
    exact geodesicLine_injective _ (parabolaMap_injective (ht₁.trans (ht ▸ ht₂.symm)))
  have hf0 : f 0 = 0 := by simp [f, geodesicLine_geodesicBetween_zero, hcoord_z]
  have hfd : f (dist z w) = 1 := by simp [f, geodesicLine_geodesicBetween_dist, hcoord_w]
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_geodesicSegment_iff] at hu
    rcases hu with ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hzw ⟨s, rfl⟩
    have hft : f s = t := hcoord_line _ t ht
    have h0t : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun heq ↦ by
        rw [← heq, hf0] at hft; linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (f s) (f (dist z w)) := ⟨by linarith, by linarith⟩
      obtain ⟨s', hs', hfs'⟩ := intermediate_value_Icc hs.2 hf_cont.continuousOn h0mem
      have hs'0 : s' = 0 := hf_inj (hfs'.trans hf0.symm)
      linarith [hs'.1]
    have ht1 : t ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsd : s < dist z w := lt_of_le_of_ne hs.2 fun heq ↦ by
        rw [heq, hfd] at hft; linarith
      have h1mem : (1 : ℝ) ∈ Set.Icc (f 0) (f s) := ⟨by linarith, by linarith⟩
      obtain ⟨s', hs', hfs'⟩ := intermediate_value_Icc hs.1 hf_cont.continuousOn h1mem
      have hs'd : s' = dist z w := hf_inj (hfs'.trans hfd.symm)
      linarith [hs'.2]
    exact ⟨1 - t, t, sub_nonneg.mpr ht1, h0t, sub_add_cancel 1 t, ht.symm⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hba : a = 1 - b := by linarith
    subst hba
    have hb1 : b ≤ 1 := by linarith
    have hmem : b ∈ Set.Icc (f 0) (f (dist z w)) := by rw [hf0, hfd]; exact ⟨hb, hb1⟩
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc dist_nonneg hf_cont.continuousOn hmem
    refine ⟨geodesicLine (geodesicBetween z w) s, (mem_geodesicSegment_iff z w _).mpr ⟨s, hs, rfl⟩,
      ?_⟩
    obtain ⟨t, ht⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hzw ⟨s, rfl⟩
    have hft : f s = t := hcoord_line _ t ht
    have htb : t = b := hft.symm.trans hfs
    rw [ht, htb]

/-- For distinct complex points `a ≠ b`, `openSegment ℝ a b = segment ℝ a b \ {a, b}`. -/
private theorem openSegment_eq_sdiff_pair {a b : ℂ} (hab : a ≠ b) :
    openSegment ℝ a b = segment ℝ a b \ {a, b} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    refine ⟨⟨r, s, hr.le, hs.le, hrs, rfl⟩, ?_, ?_⟩
    · intro h
      have h1 : s • (b - a) = 0 := by
        have : s • (b - a) = (r • a + s • b) - a := by
          have hr' : r = 1 - s := by linarith
          subst hr'; module
        rw [this, h, sub_self]
      rcases smul_eq_zero.mp h1 with h0 | hba
      · linarith
      · exact hab (sub_eq_zero.mp hba).symm
    · intro h
      have h1 : r • (a - b) = 0 := by
        have : r • (a - b) = (r • a + s • b) - b := by
          have hs' : s = 1 - r := by linarith
          subst hs'; module
        rw [this, h, sub_self]
      rcases smul_eq_zero.mp h1 with h0 | hab'
      · linarith
      · exact hab (sub_eq_zero.mp hab')
  · rintro ⟨⟨r, s, hr, hs, hrs, rfl⟩, hxa, hxb⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hxb (by
      have hs1 : s = 1 := by linarith
      rw [← h0, hs1]; simp)
    have hs_pos : 0 < s := lt_of_le_of_ne hs fun h0 ↦ hxa (by
      have hr1 : r = 1 := by linarith
      rw [← h0, hr1]; simp)
    exact ⟨r, s, hr_pos, hs_pos, hrs, rfl⟩

/-- `parabolaMap` sends open hyperbolic geodesic segments bijectively onto Euclidean open
segments. -/
theorem parabolaMap_image_openGeodesicSegment {z w : ℍ} (hzw : z ≠ w) :
    parabolaMap '' openGeodesicSegment z w = openSegment ℝ (parabolaMap z) (parabolaMap w) := by
  have hpne : parabolaMap z ≠ parabolaMap w := parabolaMap_injective.ne hzw
  rw [openGeodesicSegment_eq, Set.image_sdiff parabolaMap_injective,
    parabolaMap_image_geodesicSegment, Set.image_pair, openSegment_eq_sdiff_pair hpne]

/-- Equivalence between straight-line planar hyperbolic drawings in `ℍ` and Euclidean
straight-line `SimpleGraph.IsPlanarDrawing` in `ℂ` via `parabolaMap`. -/
theorem isHyperbolicPlanarDrawing_iff_parabola {V : Type*} {G : SimpleGraph V} {f : V → ℍ} :
    IsHyperbolicPlanarDrawing G f ↔
      G.IsPlanarDrawing (parabolaMap ∘ f)
        (fun u v _ ↦ _root_.Path.segment (parabolaMap (f u)) (parabolaMap (f v))) := by
  have hseg_Ioo : ∀ (a b : ℂ), a ≠ b →
      (_root_.Path.segment a b) '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ a b := by
    intro a b hab
    ext x
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨1 - (t : ℝ), (t : ℝ), ?_, ?_, sub_add_cancel _ _, ?_⟩
      · exact sub_pos.mpr (Subtype.coe_lt_coe.mpr ht1)
      · exact Subtype.coe_lt_coe.mpr ht0
      · simp [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm]
    · rintro ⟨r, s, hr, hs, hrs, rfl⟩
      have hs0 : (0 : ℝ) < s := hs
      have hs1 : s < 1 := by linarith
      refine ⟨⟨s, hs0.le, hs1.le⟩, ⟨Subtype.mk_lt_mk.mpr hs0, Subtype.mk_lt_mk.mpr hs1⟩, ?_⟩
      have hr' : r = 1 - s := by linarith
      subst hr'
      simp [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm]
  have hseg_range : ∀ (a b : ℂ), range (_root_.Path.segment a b) = segment ℝ a b := by
    intro a b
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, by
        simp [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm]⟩
    · rintro ⟨r, s, hr, hs, hrs, rfl⟩
      have hr' : r = 1 - s := by linarith
      subst hr'
      exact ⟨⟨s, hs, by linarith⟩, by
        simp [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm]⟩
  have hseg_inj : ∀ (a b : ℂ), a ≠ b → Function.Injective (_root_.Path.segment a b) := by
    intro a b hab t₁ t₂ hEq
    apply Subtype.ext
    have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • (b - a) = 0 := by
      have h1 : (1 - (t₁ : ℝ)) • a + (t₁ : ℝ) • b = (1 - (t₂ : ℝ)) • a + (t₂ : ℝ) • b := by
        simpa [_root_.Path.segment, AffineMap.lineMap_apply_module, add_comm] using hEq
      have h2 : ((t₁ : ℝ) - (t₂ : ℝ)) • (b - a) =
          ((1 - (t₁ : ℝ)) • a + (t₁ : ℝ) • b) - ((1 - (t₂ : ℝ)) • a + (t₂ : ℝ) • b) := by
        module
      rw [h2, h1, sub_self]
    rcases smul_eq_zero.mp hdiff with h0 | hba
    · linarith
    · exact absurd (sub_eq_zero.mp hba).symm hab
  rw [SimpleGraph.isPlanarDrawing_iff]
  constructor
  · intro hf
    have hinj : Function.Injective (parabolaMap ∘ f) := parabolaMap_injective.comp hf.injective
    refine ⟨hinj, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      exact hseg_inj _ _ (hinj.ne huv.ne)
    · intro u v _
      rw [hseg_range, hseg_range, segment_symm]
    · intro u v huv w hmem
      have hIoo : (_root_.Path.segment (parabolaMap (f u)) (parabolaMap (f v))) ''
          Set.Ioo (0 : unitInterval) 1 = openSegment ℝ (parabolaMap (f u)) (parabolaMap (f v)) :=
        hseg_Ioo _ _ (hinj.ne huv.ne)
      change (parabolaMap (f w)) ∈ (_root_.Path.segment (parabolaMap (f u)) (parabolaMap (f v))) ''
        Set.Ioo (0 : unitInterval) 1 at hmem
      rw [hIoo] at hmem
      have hsub := openSegment_subset_segment ℝ (parabolaMap (f u)) (parabolaMap (f v)) hmem
      rw [← parabolaMap_image_geodesicSegment] at hsub
      rcases hsub with ⟨x, hx, hpx⟩
      have hfx : x = f w := parabolaMap_injective hpx
      subst hfx
      by_cases hwu : w = u
      · subst hwu
        rw [← parabolaMap_image_openGeodesicSegment (hf.injective.ne huv.ne)] at hmem
        rcases hmem with ⟨y, hy, hpy⟩
        have hyu : y = f w := parabolaMap_injective hpy
        exact (mem_openGeodesicSegment_iff.mp hy).2.1 hyu
      · by_cases hwv : w = v
        · subst hwv
          rw [← parabolaMap_image_openGeodesicSegment (hf.injective.ne huv.ne)] at hmem
          rcases hmem with ⟨y, hy, hpy⟩
          have hyv : y = f w := parabolaMap_injective hpy
          exact (mem_openGeodesicSegment_iff.mp hy).2.2 hyv
        · exact hf.vertex_notMem_edge huv w hwu hwv hx
    · intro u v u' v' huv huv' hne
      have hp1 : parabolaMap (f u) ≠ parabolaMap (f v) := hinj.ne huv.ne
      have hp2 : parabolaMap (f u') ≠ parabolaMap (f v') := hinj.ne huv'.ne
      change Disjoint
        ((_root_.Path.segment (parabolaMap (f u)) (parabolaMap (f v))) ''
          Set.Ioo (0 : unitInterval) 1)
        ((_root_.Path.segment (parabolaMap (f u')) (parabolaMap (f v'))) ''
          Set.Ioo (0 : unitInterval) 1)
      rw [hseg_Ioo _ _ hp1, hseg_Ioo _ _ hp2,
        ← parabolaMap_image_openGeodesicSegment (hf.injective.ne huv.ne),
        ← parabolaMap_image_openGeodesicSegment (hf.injective.ne huv'.ne)]
      exact Set.disjoint_image_of_injective parabolaMap_injective
        (hf.disjoint_openEdges huv huv' hne)
  · rintro ⟨hinj, _, _, hvnot, hdisj⟩
    have hfinj : Function.Injective f := fun a b hab ↦ hinj (congrArg parabolaMap hab)
    refine ⟨hfinj, ?_, ?_⟩
    · intro u v huv w hwu hwv hmem
      have hp1 : parabolaMap (f u) ≠ parabolaMap (f v) := hinj.ne huv.ne
      have hmem' : parabolaMap (f w) ∈ segment ℝ (parabolaMap (f u)) (parabolaMap (f v)) := by
        rw [← parabolaMap_image_geodesicSegment]
        exact ⟨f w, hmem, rfl⟩
      have hopen : parabolaMap (f w) ∈ openSegment ℝ (parabolaMap (f u)) (parabolaMap (f v)) := by
        rw [openSegment_eq_sdiff_pair hp1]
        refine ⟨hmem', ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hinj.ne hwu, hinj.ne hwv⟩
      rw [← hseg_Ioo _ _ hp1] at hopen
      exact hvnot huv w hopen
    · intro u v u' v' huv huv' hne
      have hp1 : parabolaMap (f u) ≠ parabolaMap (f v) := hinj.ne huv.ne
      have hp2 : parabolaMap (f u') ≠ parabolaMap (f v') := hinj.ne huv'.ne
      have hd := hdisj huv huv' hne
      change Disjoint
        ((_root_.Path.segment (parabolaMap (f u)) (parabolaMap (f v))) ''
          Set.Ioo (0 : unitInterval) 1)
        ((_root_.Path.segment (parabolaMap (f u')) (parabolaMap (f v'))) ''
          Set.Ioo (0 : unitInterval) 1) at hd
      rw [hseg_Ioo _ _ hp1, hseg_Ioo _ _ hp2,
        ← parabolaMap_image_openGeodesicSegment (hfinj.ne huv.ne),
        ← parabolaMap_image_openGeodesicSegment (hfinj.ne huv'.ne)] at hd
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
        Set.disjoint_left.mp hd ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩

/-- `parabolaMap` sends a non-collinear hyperbolic triangle onto the Euclidean triangle
`convexHull ℝ {parabolaMap A, parabolaMap B, parabolaMap C}`. -/
theorem parabolaMap_image_triangle {A B C : ℍ} (hnc : NonCollinearH A B C) :
    parabolaMap '' triangle A B C =
      convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) := by
  have hconv : Convex ℝ (parabolaMap '' triangle A B C) := by
    have hsub : ∀ p ∈ triangle A B C, ∀ q ∈ triangle A B C,
        segment ℝ (parabolaMap p) (parabolaMap q) ⊆ parabolaMap '' triangle A B C := by
      intro p hp q hq
      rw [← parabolaMap_image_geodesicSegment]
      exact Set.image_mono (geodesicSegment_subset_triangle hp hq)
    rw [convex_iff_segment_subset]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact hsub p hp q hq
  apply Set.Subset.antisymm
  · -- Every point of `triangle A B C` is a convex combination of `A, B, C` in parabolic coords
    -- Because `parabolaMap '' triangle A B C` is bounded by the 3 Euclidean lines of the triangle
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    -- Use 2D barycentric coordinates in `ℂ`
    set pA := parabolaMap A
    set pB := parabolaMap B
    set pC := parabolaMap C
    set det := (pB.re - pA.re) * (pC.im - pA.im) - (pB.im - pA.im) * (pC.re - pA.re)
    have hdet_ne : det ≠ 0 := by
      intro h0
      have hcoll : ∃ t : ℝ, pC = (1 - t) • pA + t • pB := by
        by_cases hre : pB.re = pA.re
        · have him : pB.im ≠ pA.im := by
            intro him
            exact hnc.ne_ab (parabolaMap_injective (Complex.ext hre.symm him.symm))
          have hCre : pC.re = pA.re := by
            have : (pB.im - pA.im) * (pC.re - pA.re) = 0 := by
              simp only [det, hre, sub_self, zero_mul, zero_sub, neg_eq_zero] at h0
              exact h0
            rcases mul_eq_zero.mp this with h1 | h2
            · exact absurd (sub_eq_zero.mp h1) him
            · exact sub_eq_zero.mp h2
          refine ⟨(pC.im - pA.im) / (pB.im - pA.im), Complex.ext ?_ ?_⟩
          · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hre, hCre]; ring
          · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
            field_simp [sub_ne_zero.mpr him]; ring
        · refine ⟨(pC.re - pA.re) / (pB.re - pA.re), Complex.ext ?_ ?_⟩
          · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
            field_simp [sub_ne_zero.mpr hre]; ring
          · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
            field_simp [sub_ne_zero.mpr hre]; linarith [h0]
      rcases hcoll with ⟨t, ht⟩
      have hsf := sideForm_eq_of_parabolaMap_eq (geodesicBetween A B) (sub_add_cancel 1 t) ht
      have hsA : sideForm (geodesicBetween A B) A = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_left A B)
      have hsB : sideForm (geodesicBetween A B) B = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_right A B)
      rw [hsA, hsB, mul_zero, mul_zero, add_zero] at hsf
      exact hnc.notMem_range ((mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mpr hsf)
    -- Compute barycentric coordinates `(wA, wB, wC)` of `parabolaMap z`
    let pZ := parabolaMap z
    let wB := ((pZ.re - pA.re) * (pC.im - pA.im) - (pZ.im - pA.im) * (pC.re - pA.re)) / det
    let wC := ((pB.re - pA.re) * (pZ.im - pA.im) - (pB.im - pA.im) * (pZ.re - pA.re)) / det
    let wA := 1 - wB - wC
    have hlin : pZ = wA • pA + wB • pB + wC • pC := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, wA, wB, wC]
        field_simp [hdet_ne]; simp only [det]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, wA, wB, wC]
        field_simp [hdet_ne]; simp only [det]; ring
    have hsum : wA + wB + wC = 1 := by simp only [wA]; ring
    -- Relate each barycentric weight to `sideForm` of the opposite edge
    have hside_ratio : ∀ (X Y W : ℍ) (wW : ℝ),
        NonCollinearH X Y W →
        z ∈ closedSide X Y W →
        sideForm (geodesicBetween X Y) z = wW * sideForm (geodesicBetween X Y) W →
        0 ≤ wW := by
      intro X Y W wW hnc' hzside hsf
      have hW0 : sideForm (geodesicBetween X Y) W ≠ 0 := fun h0 ↦
        hnc'.notMem_range ((mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mpr h0)
      rw [mem_closedSide_iff] at hzside
      rcases hzside with ⟨hW, hzR⟩ | ⟨hW, hzL⟩
      · have hWpos : 0 < sideForm (geodesicBetween X Y) W :=
          (mem_rightHalfPlane_iff_sideForm_pos _ _).mp hW
        have hzpos : 0 ≤ sideForm (geodesicBetween X Y) z := by
          rw [closure_rightHalfPlane] at hzR
          rcases hzR with h | h
          · exact ((mem_rightHalfPlane_iff_sideForm_pos _ _).mp h).le
          · exact ((mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp h).ge
        nlinarith [hsf]
      · have hWneg : sideForm (geodesicBetween X Y) W < 0 := by
          rcases lt_or_gt_of_ne hW0 with h | h
          · exact h
          · exact absurd ((mem_rightHalfPlane_iff_sideForm_pos _ _).mpr h) hW
        have hzneg : sideForm (geodesicBetween X Y) z ≤ 0 :=
          (mem_closure_leftHalfPlane_iff_sideForm_nonpos _ _).mp hzL
        nlinarith [hsf]
    -- Affine linearity of `sideForm` on `wA • pA + wB • pB + wC • pC`
    have hsf_aff : ∀ g : PSL(2, ℝ),
        sideForm g z = wA * sideForm g A + wB * sideForm g B + wC * sideForm g C := by
      intro g
      induction g using Quotient.inductionOn' with | h M =>
      have hre := congrArg Complex.re hlin
      have him := congrArg Complex.im hlin
      simp only [pZ, pA, pB, pC, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, parabolaMap_re, parabolaMap_im] at hre him
      simp only [sideForm_mk, coe_re]
      rw [him, hre]
      linear_combination (M 0 0 * M 0 1) * hsum
    have hwC : 0 ≤ wC := by
      refine hside_ratio A B C wC hnc (mem_triangle_iff.mp hz).1 ?_
      rw [hsf_aff (geodesicBetween A B),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_left A B),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_right A B)]
      ring
    have hwA : 0 ≤ wA := by
      refine hside_ratio B C A wA hnc.rotate (mem_triangle_iff.mp hz).2.1 ?_
      rw [hsf_aff (geodesicBetween B C),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_left B C),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_right B C)]
      ring
    have hwB : 0 ≤ wB := by
      refine hside_ratio C A B wB hnc.rotate.rotate (mem_triangle_iff.mp hz).2.2 ?_
      rw [hsf_aff (geodesicBetween C A),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_left C A),
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_right C A)]
      ring
    -- Write `pZ` as a convex combination in `convexHull ℝ {pA, pB, pC}`
    have hA_mem : pA ∈ convexHull ℝ ({pA, pB, pC} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hB_mem : pB ∈ convexHull ℝ ({pA, pB, pC} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hC_mem : pC ∈ convexHull ℝ ({pA, pB, pC} : Set ℂ) :=
      subset_convexHull ℝ _ (by simp)
    have hcv := convex_convexHull ℝ ({pA, pB, pC} : Set ℂ)
    by_cases h1 : wA + wB = 0
    · have hwA0 : wA = 0 := by linarith
      have hwB0 : wB = 0 := by linarith
      have hwC1 : wC = 1 := by linarith
      have hzc : parabolaMap z = pC := by
        change pZ = pC; rw [hlin, hwA0, hwB0, hwC1]; simp
      rw [hzc]; exact hC_mem
    · have hpos : 0 < wA + wB := lt_of_le_of_ne (add_nonneg hwA hwB) (Ne.symm h1)
      have hAB_mem : (wA / (wA + wB)) • pA + (wB / (wA + wB)) • pB ∈
          convexHull ℝ ({pA, pB, pC} : Set ℂ) :=
        hcv hA_mem hB_mem (div_nonneg hwA hpos.le) (div_nonneg hwB hpos.le)
          (by rw [← add_div, div_self h1])
      have hcomb := hcv hAB_mem hC_mem hpos.le hwC hsum
      have heq : (wA + wB) • ((wA / (wA + wB)) • pA + (wB / (wA + wB)) • pB) + wC • pC =
          parabolaMap z := by
        change _ = pZ
        rw [hlin, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1]
      rwa [heq] at hcomb
  · refine convexHull_min ?_ hconv
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨A, left_mem_triangle A B C, rfl⟩
    · exact ⟨B, triangle_rotate A B C ▸ left_mem_triangle B C A, rfl⟩
    · refine ⟨C, ?_, rfl⟩
      rw [← triangle_rotate A B C, ← triangle_rotate B C A]
      exact left_mem_triangle C A B

/-- Explicit upper Lipschitz bound for `parabolaMap` on `closedBall I 1` (used in Theorem 2
Case 2). -/
theorem dist_parabolaMap_le_of_mem_closedBall_I {z w : ℍ}
    (hz : z ∈ Metric.closedBall UpperHalfPlane.I 1)
    (hw : w ∈ Metric.closedBall UpperHalfPlane.I 1) :
    dist (parabolaMap z) (parabolaMap w) ≤ 100 * dist z w := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hz_im_le : z.im ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.im_le_im_mul_exp_dist z UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    exact h1.trans (Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hz))
  have hw_im_le : w.im ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.im_le_im_mul_exp_dist w UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    exact h1.trans (Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hw))
  have hze : |z.re| ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.dist_coe_le z UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    have h2 : |z.re| ≤ dist (z : ℂ) UpperHalfPlane.I := by
      have := Complex.abs_re_le_norm ((z : ℂ) - UpperHalfPlane.I)
      simpa [Complex.dist_eq, UpperHalfPlane.coe_I] using this
    have h3 : Real.exp (dist z UpperHalfPlane.I) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hz)
    linarith
  have hwe : |w.re| ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.dist_coe_le w UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    have h2 : |w.re| ≤ dist (w : ℂ) UpperHalfPlane.I := by
      have := Complex.abs_re_le_norm ((w : ℂ) - UpperHalfPlane.I)
      simpa [Complex.dist_eq, UpperHalfPlane.coe_I] using this
    have h3 : Real.exp (dist w UpperHalfPlane.I) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hw)
    linarith
  have hzw_le : dist z w ≤ 2 := by
    calc dist z w ≤ dist z UpperHalfPlane.I + dist UpperHalfPlane.I w := dist_triangle _ _ _
    _ = dist z UpperHalfPlane.I + dist w UpperHalfPlane.I := by rw [dist_comm UpperHalfPlane.I]
    _ ≤ 1 + 1 := add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hw)
    _ = 2 := by norm_num
  have hcoe : dist (z : ℂ) w ≤ 7.5 * dist z w := by
    have hsinh := UpperHalfPlane.sinh_half_dist z w
    have hsqrt_pos : 0 < Real.sqrt (z.im * w.im) :=
      Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos)
    have hcoe_eq : dist (z : ℂ) w = 2 * Real.sqrt (z.im * w.im) * Real.sinh (dist z w / 2) := by
      rw [hsinh]; field_simp [hsqrt_pos.ne']
    have ht0 : 0 ≤ dist z w / 2 := by positivity
    have ht1 : dist z w / 2 ≤ 1 := by linarith
    have hsinh_le : Real.sinh (dist z w / 2) ≤ (dist z w / 2) * Real.exp 1 := by
      have hsub : Real.sinh (dist z w / 2) ≤ (dist z w / 2) * Real.exp (dist z w / 2) := by
        rw [Real.sinh_eq]
        have h_up : Real.exp (dist z w / 2) - 1 ≤ (dist z w / 2) * Real.exp (dist z w / 2) := by
          have := Real.add_one_le_exp (-(dist z w / 2))
          have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos (dist z w / 2)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
          linarith
        have h_lo : 1 - Real.exp (-(dist z w / 2)) ≤ dist z w / 2 := by
          linarith [Real.add_one_le_exp (-(dist z w / 2))]
        have h_exp1 : 1 ≤ Real.exp (dist z w / 2) := Real.one_le_exp ht0
        nlinarith
      exact hsub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1) ht0)
    have hsqrt_le : Real.sqrt (z.im * w.im) ≤ Real.exp 1 := by
      rw [Real.sqrt_le_left (Real.exp_pos 1).le]
      nlinarith [z.im_pos, w.im_pos, hz_im_le, hw_im_le]
    rw [hcoe_eq]
    have h0 : 0 ≤ Real.sinh (dist z w / 2) := Real.sinh_nonneg_iff.mpr ht0
    have hmul : Real.sqrt (z.im * w.im) * Real.sinh (dist z w / 2) ≤
        Real.exp 1 * ((dist z w / 2) * Real.exp 1) :=
      mul_le_mul hsqrt_le hsinh_le h0 (Real.exp_pos 1).le
    nlinarith [hmul, he1, dist_nonneg (x := z) (y := w), Real.exp_pos 1]
  -- Bound `dist (parabolaMap z) (parabolaMap w)` via `|z.re - w.re| + ||z|² - |w|²|`
  have hnorm_z : ‖(z : ℂ)‖ ≤ 6 := by
    have h1 : ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := by
      simpa [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos z.im_pos] at h1
    linarith
  have hnorm_w : ‖(w : ℂ)‖ ≤ 6 := by
    have h1 : ‖(w : ℂ)‖ ≤ |w.re| + |w.im| := by
      simpa [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos w.im_pos] at h1
    linarith
  have htri : dist (parabolaMap z) (parabolaMap w) ≤
      |z.re - w.re| + |Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)| := by
    rw [Complex.dist_eq]
    simpa [parabolaMap_re, parabolaMap_im] using
      Complex.norm_le_abs_re_add_abs_im (parabolaMap z - parabolaMap w)
  have hre_le : |z.re - w.re| ≤ dist (z : ℂ) w := by
    simpa [Complex.dist_eq, UpperHalfPlane.coe_re] using Complex.abs_re_le_norm ((z : ℂ) - w)
  have hns_le : |Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)| ≤ 12 * dist (z : ℂ) w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have habs : |‖(z : ℂ)‖ - ‖(w : ℂ)‖| ≤ dist (z : ℂ) w := by
      rw [Complex.dist_eq]
      exact abs_norm_sub_norm_le _ _
    exact mul_le_mul (by linarith) habs (abs_nonneg _) (by positivity)
  linarith [dist_nonneg (x := z) (y := w)]

/-- Explicit lower Lipschitz bound for `parabolaMap` on `closedBall I 1` (used in Theorem 2
Case 2). -/
theorem dist_le_mul_dist_parabolaMap_of_mem_closedBall_I {z w : ℍ}
    (hz : z ∈ Metric.closedBall UpperHalfPlane.I 1)
    (hw : w ∈ Metric.closedBall UpperHalfPlane.I 1) :
    dist z w ≤ 100 * dist (parabolaMap z) (parabolaMap w) := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hz_im_ge : Real.exp (-1) ≤ z.im := by
    have h1 := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I z
    rw [UpperHalfPlane.I_im, _root_.dist_comm] at h1
    have h2 : Real.exp (dist z UpperHalfPlane.I) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hz)
    rw [Real.exp_neg, inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) h2).trans h1
  have hw_im_ge : Real.exp (-1) ≤ w.im := by
    have h1 := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I w
    rw [UpperHalfPlane.I_im, _root_.dist_comm] at h1
    have h2 : Real.exp (dist w UpperHalfPlane.I) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hw)
    rw [Real.exp_neg, inv_eq_one_div]
    exact (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) h2).trans h1
  have hze : |z.re| ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.dist_coe_le z UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    have h2 : |z.re| ≤ dist (z : ℂ) UpperHalfPlane.I := by
      simpa [Complex.dist_eq, UpperHalfPlane.coe_I] using
        Complex.abs_re_le_norm ((z : ℂ) - UpperHalfPlane.I)
    linarith [Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hz)]
  have hwe : |w.re| ≤ Real.exp 1 := by
    have h1 := UpperHalfPlane.dist_coe_le w UpperHalfPlane.I
    rw [UpperHalfPlane.I_im, one_mul] at h1
    have h2 : |w.re| ≤ dist (w : ℂ) UpperHalfPlane.I := by
      simpa [Complex.dist_eq, UpperHalfPlane.coe_I] using
        Complex.abs_re_le_norm ((w : ℂ) - UpperHalfPlane.I)
    linarith [Real.exp_le_exp.mpr (Metric.mem_closedBall.mp hw)]
  have hdp_re : |z.re - w.re| ≤ dist (parabolaMap z) (parabolaMap w) := by
    simpa [Complex.dist_eq, parabolaMap_re] using
      Complex.abs_re_le_norm (parabolaMap z - parabolaMap w)
  have hdp_im : |Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)| ≤
      dist (parabolaMap z) (parabolaMap w) := by
    simpa [Complex.dist_eq, parabolaMap_im] using
      Complex.abs_im_le_norm (parabolaMap z - parabolaMap w)
  -- `|z.im² - w.im²| ≤ |normSq z - normSq w| + |z.re² - w.re²| ≤ 7 * d_p`
  have him_sq : |z.im ^ 2 - w.im ^ 2| ≤ 7 * dist (parabolaMap z) (parabolaMap w) := by
    have hdiff : z.im ^ 2 - w.im ^ 2 =
        (Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)) - (z.re ^ 2 - w.re ^ 2) := by
      simp only [Complex.normSq_apply, coe_re, coe_im]; ring
    have hre_sq : |z.re ^ 2 - w.re ^ 2| ≤ 6 * dist (parabolaMap z) (parabolaMap w) := by
      rw [sq_sub_sq, abs_mul]
      have hsum : |z.re + w.re| ≤ 6 := by
        calc |z.re + w.re| ≤ |z.re| + |w.re| := abs_add_le _ _
        _ ≤ Real.exp 1 + Real.exp 1 := add_le_add hze hwe
        _ ≤ 6 := by linarith
      nlinarith [hsum, hdp_re, abs_nonneg (z.re - w.re)]
    rw [hdiff]
    calc |(Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)) - (z.re ^ 2 - w.re ^ 2)|
        ≤ |Complex.normSq (z : ℂ) - Complex.normSq (w : ℂ)| + |z.re ^ 2 - w.re ^ 2| :=
          abs_sub _ _
      _ ≤ 7 * dist (parabolaMap z) (parabolaMap w) := by linarith
  have him_add : 2 * Real.exp (-1) ≤ z.im + w.im := by linarith
  have him_le : |z.im - w.im| ≤ 10 * dist (parabolaMap z) (parabolaMap w) := by
    have hfac : |z.im ^ 2 - w.im ^ 2| = (z.im + w.im) * |z.im - w.im| := by
      rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos z.im_pos w.im_pos)]
    have heinv : 0.7 ≤ 2 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    nlinarith [him_sq, hfac, him_add, heinv, abs_nonneg (z.im - w.im)]
  have hcoe : dist (z : ℂ) w ≤ 11 * dist (parabolaMap z) (parabolaMap w) := by
    rw [Complex.dist_eq]
    have h1 := Complex.norm_le_abs_re_add_abs_im ((z : ℂ) - w)
    simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im] at h1
    linarith
  have hdist : dist z w ≤ dist (z : ℂ) w / Real.sqrt (z.im * w.im) :=
    UpperHalfPlane.dist_le_dist_coe_div_sqrt z w
  have hsqrt : Real.exp (-1) ≤ Real.sqrt (z.im * w.im) := by
    rw [Real.le_sqrt (Real.exp_pos _).le (mul_pos z.im_pos w.im_pos).le, sq]
    exact mul_le_mul hz_im_ge hw_im_ge (Real.exp_pos _).le z.im_pos.le
  have hdiv : dist (z : ℂ) w / Real.sqrt (z.im * w.im) ≤ Real.exp 1 * dist (z : ℂ) w := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos))]
    have : 1 ≤ Real.exp 1 * Real.sqrt (z.im * w.im) := by
      have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [hsqrt, Real.exp_pos 1]
    nlinarith [dist_nonneg (x := (z : ℂ)) (y := (w : ℂ))]
  nlinarith [hdist, hdiv, hcoe, he1, dist_nonneg (x := (z : ℂ)) (y := (w : ℂ)),
    dist_nonneg (x := parabolaMap z) (y := parabolaMap w)]

/-! ### 2. Hyperbolic Convexity, Orthogonal Projections, and Segment Distances -/

/-- Strict monotonicity of `Real.cosh` on `[0, ∞)`. -/
theorem cosh_strictMonoOn_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_strictMono hab
  have h2 : 1 < Real.exp a * Real.exp b := by
    rw [← Real.exp_add]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have h3 : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have h4 : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
  rw [h3, h4]
  have hae : 0 < Real.exp a := Real.exp_pos a
  have hbe : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [hae.ne', hbe.ne']; ring
  have hpos : 0 < (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) := by
    rw [hdiff]; exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hae hbe)
  linarith

/-- Monotonicity of `Real.cosh` on `[0, ∞)`. -/
theorem cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (cosh_strictMonoOn_nonneg ha hlt).le

/-- Distance from a point `z : ℍ` to the vertical imaginary axis `geodesicLine 1` is achieved at
`mk ⟨0, ‖(z : ℂ)‖⟩ _` and satisfies `sinh (dist z (mk ⟨0, ‖z‖⟩ _)) = |z.re| / z.im`. -/
theorem dist_geodesicLine_one_ge_of_abs_re (z : ℍ) (t : ℝ) :
    Real.cosh (dist z (UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z)))) ≤
      Real.cosh (dist z (geodesicLine 1 t)) := by
  have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (ne_zero z)
  have hns : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
  simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_zero]
  have hre : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [← hns, Complex.normSq_apply, coe_re, coe_im]; ring
  have h1 : (z.re ^ 2 + z.im ^ 2 + ‖(z : ℂ)‖ ^ 2) / (2 * z.im * ‖(z : ℂ)‖) = ‖(z : ℂ)‖ / z.im := by
    rw [hre]; field_simp [z.im_pos.ne', hnorm_pos.ne']; ring
  rw [h1, hre]
  rw [div_le_div_iff₀ z.im_pos (by positivity)]
  have hsq : 0 ≤ (‖(z : ℂ)‖ - Real.exp t) ^ 2 := sq_nonneg _
  nlinarith [z.im_pos, Real.exp_pos t]

/-- Explicit `cosh` distance from `z : ℍ` to its foot `i ‖z‖` on the imaginary axis. -/
theorem cosh_dist_foot_one (z : ℍ) :
    Real.cosh (dist z (UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z)))) =
      ‖(z : ℂ)‖ / z.im := by
  have hnorm_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (ne_zero z)
  rw [UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_zero]
  have hre : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im]; ring
  rw [hre]; field_simp [z.im_pos.ne', hnorm_pos.ne']; ring

/-- Explicit `sinh` distance from `z : ℍ` to its foot `i ‖z‖` on the imaginary axis. -/
theorem sinh_dist_foot_one (z : ℍ) :
    Real.sinh (dist z (UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z)))) =
      |z.re| / z.im := by
  set f := UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z))
  have hcosh := cosh_dist_foot_one z
  have hre : z.re ^ 2 + z.im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im]; ring
  have hsq : Real.sinh (dist z f) ^ 2 = (|z.re| / z.im) ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (dist z f)
    rw [hcosh] at h1
    have h2 : (‖(z : ℂ)‖ / z.im) ^ 2 - 1 = (|z.re| / z.im) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
      field_simp [z.im_pos.ne']
      linarith
    linarith
  have hs0 : 0 ≤ Real.sinh (dist z f) := Real.sinh_nonneg_iff.mpr dist_nonneg
  have hr0 : 0 ≤ |z.re| / z.im := div_nonneg (abs_nonneg _) z.im_pos.le
  nlinarith [sq_eq_sq₀ hs0 hr0 |>.mp hsq]

/-- Exact `infDist` from `z : ℍ` to the imaginary axis `Set.range (geodesicLine 1)`. -/
theorem infDist_range_geodesicLine_one (z : ℍ) :
    Metric.infDist z (Set.range (geodesicLine 1)) =
      dist z (UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z))) := by
  set f := UpperHalfPlane.mk ⟨0, ‖(z : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero z))
  have hf_mem : f ∈ Set.range (geodesicLine 1) := by
    refine ⟨Real.log ‖(z : ℂ)‖, ?_⟩
    apply UpperHalfPlane.coe_injective
    exact coe_geodesicLine_one_log (norm_pos_iff.mpr (ne_zero z))
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem hf_mem
  · rw [Metric.le_infDist ⟨f, hf_mem⟩]
    rintro _ ⟨t, rfl⟩
    have hle := dist_geodesicLine_one_ge_of_abs_re z t
    by_contra hlt
    push Not at hlt
    have : Real.cosh (dist z (geodesicLine 1 t)) < Real.cosh (dist z f) :=
      cosh_strictMonoOn_nonneg dist_nonneg hlt
    linarith

/-- Every point `z : ℍ` has a unique closest point (orthogonal foot) on any geodesic line
`geodesicLine g`, and if `z` is off the line then the angle at the foot is `π / 2`. -/
theorem exists_foot_geodesicLine (g : PSL(2, ℝ)) (z : ℍ) :
    ∃ t₀ : ℝ,
      Metric.infDist z (Set.range (geodesicLine g)) = dist z (geodesicLine g t₀) ∧
      (∀ t : ℝ, dist z (geodesicLine g t₀) ≤ dist z (geodesicLine g t)) ∧
      (z ∉ Set.range (geodesicLine g) → ∀ t : ℝ, t ≠ t₀ →
        UpperHalfPlane.interiorAngle (geodesicLine g t₀) z (geodesicLine g t) = π / 2) := by
  set w : ℍ := g⁻¹ • z
  set t₀ : ℝ := Real.log ‖(w : ℂ)‖
  have hw_pos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr (ne_zero w)
  have hf_eq : geodesicLine 1 t₀ = UpperHalfPlane.mk ⟨0, ‖(w : ℂ)‖⟩ hw_pos :=
    UpperHalfPlane.coe_injective (coe_geodesicLine_one_log hw_pos)
  have hgt : geodesicLine g t₀ = g • geodesicLine 1 t₀ := by
    rw [smul_geodesicLine, mul_one]
  refine ⟨t₀, ?_, ?_, ?_⟩
  · have hrange : Set.range (geodesicLine g) = g • Set.range (geodesicLine 1) := by
      rw [smul_range_geodesicLine, mul_one]
    have hzw : z = g • w := (smul_inv_smul g z).symm
    rw [hzw, hrange, infDist_smul_set, infDist_range_geodesicLine_one, hgt,
      (isometry_smul ℍ g).dist_eq, hf_eq]
  · intro t
    have hzw : z = g • w := (smul_inv_smul g z).symm
    have hgt' : geodesicLine g t = g • geodesicLine 1 t := by rw [smul_geodesicLine, mul_one]
    rw [hzw, hgt, hgt', (isometry_smul ℍ g).dist_eq, (isometry_smul ℍ g).dist_eq, hf_eq]
    have hle := dist_geodesicLine_one_ge_of_abs_re w t
    by_contra hlt
    push Not at hlt
    exact (cosh_strictMonoOn_nonneg dist_nonneg hlt).not_ge hle
  · intro hz t ht
    set h : PSL(2, ℝ) := (g * ↑(Matrix.SpecialLinearGroup.dilation t₀))⁻¹
    have h1 : (↑(Matrix.SpecialLinearGroup.dilation t₀) : PSL(2, ℝ))⁻¹ =
        ↑(Matrix.SpecialLinearGroup.dilation (-t₀)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    have hne_zt : geodesicLine g t₀ ≠ z := fun heq ↦ hz ⟨t₀, heq⟩
    have hne_tt : geodesicLine g t₀ ≠ geodesicLine g t :=
      fun heq ↦ ht (geodesicLine_injective g heq).symm
    rw [← interiorAngle_smul h hne_zt hne_tt]
    have hg : h * g = ↑(Matrix.SpecialLinearGroup.dilation (-t₀)) := by
      simp only [h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, h1]
    have h0 : h • geodesicLine g t₀ = UpperHalfPlane.I := by
      rw [smul_geodesicLine, hg,
        ← one_mul (↑(Matrix.SpecialLinearGroup.dilation (-t₀)) : PSL(2, ℝ)),
        geodesicLine_mul_dilation, neg_add_cancel, geodesicLine_zero, one_smul]
    have ht' : h • geodesicLine g t = geodesicLine 1 (t - t₀) := by
      rw [smul_geodesicLine, hg,
        ← one_mul (↑(Matrix.SpecialLinearGroup.dilation (-t₀)) : PSL(2, ℝ)),
        geodesicLine_mul_dilation]
      ring_nf
    have hzw_eq : h • z = (↑(Matrix.SpecialLinearGroup.dilation (-t₀)) : PSL(2, ℝ)) • w := by
      simp only [h, w, mul_inv_rev, h1, mul_smul]
    have hhz_norm : Complex.normSq ((h • z : ℍ) : ℂ) = 1 := by
      rw [hzw_eq, UpperHalfPlane.pslMk_smul]
      have hdil : ((Matrix.SpecialLinearGroup.dilation (-t₀) • w : ℍ) : ℂ) =
          Real.exp (-t₀) * (w : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
        have hmul : (Real.exp (-t₀ / 2) : ℂ) / (Real.exp (-(-t₀) / 2) : ℂ) = Real.exp (-t₀) := by
          norm_cast
          rw [← Real.exp_sub]
          congr 1; ring
        have hneg : -(-t₀ / 2) = -(-t₀) / 2 := by ring
        rw [hneg, div_eq_mul_inv, mul_comm _ (w : ℂ), mul_assoc, ← div_eq_mul_inv, hmul, mul_comm]
      rw [hdil, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Real.exp_neg,
        show Real.exp t₀ = ‖(w : ℂ)‖ from Real.exp_log hw_pos]
      field_simp [hw_pos.ne']
    have hhz_re_ne : (h • z).re ≠ 0 := by
      intro hre0
      apply hz
      have hmem : h • z ∈ Set.range (geodesicLine 1) :=
        (mem_range_geodesicLine_iff 1 (h • z)).mpr (by simpa using hre0)
      rcases hmem with ⟨s, hs⟩
      refine ⟨t₀ + s, ?_⟩
      have hhg : g = h⁻¹ * (↑(Matrix.SpecialLinearGroup.dilation (-t₀)) : PSL(2, ℝ)) := by
        simp only [h, inv_inv, mul_assoc, ← h1, mul_inv_cancel, mul_one]
      have hs' : z = h⁻¹ • geodesicLine 1 s := by
        rw [hs, inv_smul_smul]
      rw [hs', hhg, geodesicLine_mul_dilation, smul_geodesicLine, mul_one]
      ring_nf
    rw [h0, ht']
    set u : ℍ := h • z
    have hcc0 : circleCenter UpperHalfPlane.I u = 0 := by
      rw [circleCenter_def, hhz_norm, UpperHalfPlane.coe_I, Complex.normSq_I, sub_self, zero_div]
    have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    have hre_u : UpperHalfPlane.I.re ≠ u.re := by simpa [UpperHalfPlane.I_re] using hhz_re_ne.symm
    obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hre_u
    rw [UpperHalfPlane.I_re, sub_zero] at hμ
    rw [hcc0] at hv
    have hv_u : velocity (geodesicBetween UpperHalfPlane.I u) 0 = (μ : ℝ) * (-1 : ℂ) := by
      rw [hv, UpperHalfPlane.coe_I]; simp
    have hne_d : UpperHalfPlane.I ≠ geodesicLine 1 (t - t₀) := fun heq ↦
      hsub_ne (geodesicLine_injective 1 (by simpa [geodesicLine_zero] using heq.symm))
    have hgb_d : velocity (geodesicBetween UpperHalfPlane.I (geodesicLine 1 (t - t₀))) 0 =
        if 0 < t - t₀ then (1 : ℝ) * Complex.I else (1 : ℝ) * (-Complex.I) := by
      rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
      · simp only [hneg.not_gt, ↓reduceIte]
        have hgb : geodesicBetween UpperHalfPlane.I (geodesicLine 1 (t - t₀)) = TauCeti.pslS := by
          symm
          refine eq_geodesicBetween_of_geodesicLine_eq hne_d ?_ ?_
          · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS, neg_zero, geodesicLine_zero,
              one_smul]
          · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS,
              show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero],
              dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hneg, neg_neg]
        rw [hgb, ← one_mul TauCeti.pslS, velocity_mul_pslS, velocity_one]
        simp
      · simp only [hpos, ↓reduceIte]
        rw [geodesicBetween_I_geodesicLine_one hpos, velocity_one]
        simp
    rcases lt_or_gt_of_ne hsub_ne with hneg | hpos <;>
      rcases lt_or_gt_of_ne hhz_re_ne with hre_neg | hre_pos
    · have hμ_pos : 0 < μ := by nlinarith
      rw [interiorAngle_eq_angle_of_velocity_eq hμ_pos one_pos hv_u
        (by simpa [hneg.not_gt] using hgb_d)]
      rw [InnerProductGeometry.angle_neg_neg, Complex.angle_one_left Complex.I_ne_zero]
      simp [Complex.arg_I, abs_of_pos Real.pi_div_two_pos]
    · have hμ_neg : 0 < -μ := by nlinarith
      have hv_u' : velocity (geodesicBetween UpperHalfPlane.I u) 0 = (-μ : ℝ) * (1 : ℂ) := by
        rw [hv_u]; push_cast; ring
      rw [interiorAngle_eq_angle_of_velocity_eq hμ_neg one_pos hv_u'
        (by simpa [hneg.not_gt] using hgb_d)]
      rw [Complex.angle_one_left (neg_ne_zero.mpr Complex.I_ne_zero)]
      simp [Complex.arg_neg_I, abs_of_pos Real.pi_div_two_pos]
    · have hμ_pos : 0 < μ := by nlinarith
      rw [interiorAngle_eq_angle_of_velocity_eq hμ_pos one_pos hv_u
        (by simpa [hpos] using hgb_d)]
      rw [InnerProductGeometry.angle_neg_left, Complex.angle_one_left Complex.I_ne_zero]
      simp [Complex.arg_I, abs_of_pos Real.pi_div_two_pos]; ring
    · have hμ_neg : 0 < -μ := by nlinarith
      have hv_u' : velocity (geodesicBetween UpperHalfPlane.I u) 0 = (-μ : ℝ) * (1 : ℂ) := by
        rw [hv_u]; push_cast; ring
      rw [interiorAngle_eq_angle_of_velocity_eq hμ_neg one_pos hv_u'
        (by simpa [hpos] using hgb_d)]
      rw [Complex.angle_one_left Complex.I_ne_zero]
      simp [Complex.arg_I, abs_of_pos Real.pi_div_two_pos]

/-- Closed metric balls in `ℍ` are hyperbolically convex: every geodesic segment between two
points of `closedBall c r` stays inside `closedBall c r`. -/
theorem geodesicSegment_subset_closedBall {c z w : ℍ} {r : ℝ}
    (hz : z ∈ Metric.closedBall c r) (hw : w ∈ Metric.closedBall c r) :
    geodesicSegment z w ⊆ Metric.closedBall c r := by
  -- Apply `g := (geodesicBetween z w)⁻¹` so `z ↦ I`, `w ↦ geodesicLine 1 d`
  set g : PSL(2, ℝ) := (geodesicBetween z w)⁻¹
  have hconv_one : ∀ (c' : ℍ) {s t u : ℝ}, s ≤ u → u ≤ t →
      dist (geodesicLine 1 s) c' ≤ r → dist (geodesicLine 1 t) c' ≤ r →
      dist (geodesicLine 1 u) c' ≤ r := by
    intro c' s t u hsu hut hs ht
    have hcosh_le : ∀ x : ℝ,
        Real.cosh (dist (geodesicLine 1 x) c') =
          (c'.re ^ 2 + c'.im ^ 2) / (2 * c'.im) * Real.exp (-x) +
          (1 / (2 * c'.im)) * Real.exp x := by
      intro x
      rw [UpperHalfPlane.cosh_dist']
      simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, zero_sub,
        neg_sq, Real.exp_neg]
      have hx : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hc : c'.im ≠ 0 := c'.im_pos.ne'
      field_simp [hx, hc]
      ring
    have hcv : ConvexOn ℝ Set.univ (fun x ↦ Real.cosh (dist (geodesicLine 1 x) c')) := by
      have heq : (fun x ↦ Real.cosh (dist (geodesicLine 1 x) c')) =
          (fun x ↦ (c'.re ^ 2 + c'.im ^ 2) / (2 * c'.im) * Real.exp (-x) +
            (1 / (2 * c'.im)) * Real.exp x) := funext hcosh_le
      rw [heq]
      have hc1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-x)) :=
        (convexOn_exp.comp_affineMap (AffineMap.id ℝ ℝ |> fun f ↦ -f))
      have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦
          ((c'.re ^ 2 + c'.im ^ 2) / (2 * c'.im)) * Real.exp (-x)) :=
        hc1.smul (by positivity [c'.im_pos])
      have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / (2 * c'.im)) * Real.exp x) :=
        convexOn_exp.smul (by positivity [c'.im_pos])
      exact h1.add h2
    have hcr : Real.cosh (dist (geodesicLine 1 u) c') ≤ Real.cosh r := by
      rcases eq_or_lt_of_le (hsu.trans hut) with heq | hst
      · have : u = s := by linarith
        subst this
        exact cosh_le_cosh_of_nonneg dist_nonneg hs
      · set θ : ℝ := (u - s) / (t - s)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsu) (sub_pos.mpr hst).le
        have hθ1 : 0 ≤ 1 - θ := by
          rw [sub_nonneg, div_le_one (sub_pos.mpr hst)]; linarith
        have hcomb : (1 - θ) • s + θ • t = u := by
          simp only [smul_eq_mul, θ]; field_simp [(sub_pos.mpr hst).ne']; ring
        have hineq := hcv.2 (Set.mem_univ s) (Set.mem_univ t) hθ1 hθ0 (by ring)
        rw [hcomb] at hineq
        have hs' : Real.cosh (dist (geodesicLine 1 s) c') ≤ Real.cosh r :=
          cosh_le_cosh_of_nonneg dist_nonneg hs
        have ht' : Real.cosh (dist (geodesicLine 1 t) c') ≤ Real.cosh r :=
          cosh_le_cosh_of_nonneg dist_nonneg ht
        simp only [smul_eq_mul] at hineq
        nlinarith
    by_contra hgt
    push Not at hgt
    have hr0 : 0 ≤ r := dist_nonneg.trans hs
    exact (cosh_strictMonoOn_nonneg hr0 hgt).not_ge hcr
  intro u hu
  rw [mem_geodesicSegment_iff] at hu
  rcases hu with ⟨t, ⟨ht0, htd⟩, rfl⟩
  rw [Metric.mem_closedBall] at hz hw ⊢
  have h1 : dist (geodesicLine 1 0) (g • c) ≤ r := by
    rw [← (isometry_smul ℍ (geodesicBetween z w)).dist_eq, smul_geodesicLine, mul_one,
      geodesicLine_geodesicBetween_zero, smul_inv_smul]
    exact hz
  have h2 : dist (geodesicLine 1 (dist z w)) (g • c) ≤ r := by
    rw [← (isometry_smul ℍ (geodesicBetween z w)).dist_eq, smul_geodesicLine, mul_one,
      geodesicLine_geodesicBetween_dist, smul_inv_smul]
    exact hw
  have h3 := hconv_one (g • c) ht0 htd h1 h2
  rw [← (isometry_smul ℍ (geodesicBetween z w)).dist_eq, smul_geodesicLine, mul_one,
    smul_inv_smul] at h3
  exact h3

/-- Every point of a non-collinear hyperbolic triangle lies in `closedBall c r` whenever all three
vertices do. -/
theorem triangle_subset_closedBall {A B C c : ℍ} {r : ℝ} (hnc : NonCollinearH A B C)
    (hA : A ∈ Metric.closedBall c r) (hB : B ∈ Metric.closedBall c r)
    (hC : C ∈ Metric.closedBall c r) :
    triangle A B C ⊆ Metric.closedBall c r := by
  intro z hz
  have hpz : parabolaMap z ∈
      convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) := by
    rw [← parabolaMap_image_triangle hnc]; exact ⟨z, hz, rfl⟩
  -- Express `parabolaMap z = wA • pA + wB • pB + wC • pC` with `wA, wB, wC ≥ 0, wA + wB + wC = 1`
  have hcv : Convex ℝ (parabolaMap '' Metric.closedBall c r) := by
    rw [convex_iff_segment_subset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← parabolaMap_image_geodesicSegment]
    exact Set.image_mono (geodesicSegment_subset_closedBall hx hy)
  have hsub : convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) ⊆
      parabolaMap '' Metric.closedBall c r := by
    refine convexHull_min ?_ hcv
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
    · exact ⟨C, hC, rfl⟩
  rcases hsub hpz with ⟨z', hz', heq⟩
  rwa [← parabolaMap_injective heq]

/-- The closed `r`-neighborhood of any hyperbolic geodesic line is hyperbolically convex. -/
theorem infDist_geodesicLine_le_of_mem_geodesicSegment (g : PSL(2, ℝ)) {z w u : ℍ} {r : ℝ}
    (hr : 0 ≤ r)
    (hz : Metric.infDist z (Set.range (geodesicLine g)) ≤ r)
    (hw : Metric.infDist w (Set.range (geodesicLine g)) ≤ r)
    (hu : u ∈ geodesicSegment z w) :
    Metric.infDist u (Set.range (geodesicLine g)) ≤ r := by
  -- Reduce to `g = 1` by applying `g⁻¹`!
  suffices h1 : ∀ {a b x : ℍ},
      Metric.infDist a (Set.range (geodesicLine 1)) ≤ r →
      Metric.infDist b (Set.range (geodesicLine 1)) ≤ r →
      x ∈ geodesicSegment a b →
      Metric.infDist x (Set.range (geodesicLine 1)) ≤ r by
    have hrange : Set.range (geodesicLine 1) = g⁻¹ • Set.range (geodesicLine g) := by
      rw [smul_range_geodesicLine, inv_mul_cancel]
    have hza : Metric.infDist (g⁻¹ • z) (Set.range (geodesicLine 1)) ≤ r := by
      rwa [hrange, infDist_smul_set]
    have hwb : Metric.infDist (g⁻¹ • w) (Set.range (geodesicLine 1)) ≤ r := by
      rwa [hrange, infDist_smul_set]
    have hux : g⁻¹ • u ∈ geodesicSegment (g⁻¹ • z) (g⁻¹ • w) := by
      rw [← smul_geodesicSegment]; exact Set.smul_mem_smul_set hu
    have hres := h1 hza hwb hux
    rwa [hrange, infDist_smul_set] at hres
  intro a b x ha hb hx
  have hiff : ∀ y : ℍ, Metric.infDist y (Set.range (geodesicLine 1)) ≤ r ↔
      |y.re| ≤ Real.sinh r * y.im := by
    intro y
    rw [infDist_range_geodesicLine_one]
    constructor
    · intro hle
      have hsh :
          Real.sinh (dist y (UpperHalfPlane.mk ⟨0, ‖(y : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero y)))) ≤
            Real.sinh r := Real.sinh_le_sinh.mpr hle
      rw [sinh_dist_foot_one] at hsh
      exact (div_le_iff₀ y.im_pos).mp hsh
    · intro hle
      have hsh :
          Real.sinh (dist y (UpperHalfPlane.mk ⟨0, ‖(y : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero y)))) ≤
            Real.sinh r := by
        rw [sinh_dist_foot_one]; exact (div_le_iff₀ y.im_pos).mpr hle
      exact Real.sinh_le_sinh.mp hsh
  rw [hiff] at ha hb ⊢
  set α := Real.sinh r
  have hα : 0 ≤ α := Real.sinh_nonneg_iff.mpr hr
  -- Note `|y.re| ≤ α * y.im ↔ y.re ^ 2 ≤ α ^ 2 * y.im ^ 2` (since `y.im > 0, α ≥ 0`)
  have hsq_iff : ∀ y : ℍ, |y.re| ≤ α * y.im ↔ y.re ^ 2 ≤ α ^ 2 * y.im ^ 2 := by
    intro y
    constructor
    · intro h
      have hsq : |y.re| ^ 2 ≤ (α * y.im) ^ 2 := by nlinarith [abs_nonneg y.re]
      rw [sq_abs, mul_pow] at hsq
      exact hsq
    · intro h
      have h' : |y.re| ^ 2 ≤ (α * y.im) ^ 2 := by simpa [sq_abs, mul_pow] using h
      exact le_of_sq_le_sq h' (mul_nonneg hα y.im_pos.le)
  rw [hsq_iff] at ha hb ⊢
  -- Express `parabolaMap x = (1 - t) • parabolaMap a + t • parabolaMap b` with `t ∈ [0, 1]`!
  have hseg : parabolaMap x ∈ segment ℝ (parabolaMap a) (parabolaMap b) := by
    rw [← parabolaMap_image_geodesicSegment]; exact ⟨x, hx, rfl⟩
  rcases hseg with ⟨s, t, hs, ht, hst, hlin⟩
  have hre_lin : x.re = s * a.re + t * b.re := by
    have := congrArg Complex.re hlin
    simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this.symm
  have hns_lin : x.re ^ 2 + x.im ^ 2 = s * (a.re ^ 2 + a.im ^ 2) + t * (b.re ^ 2 + b.im ^ 2) := by
    have := congrArg Complex.im hlin
    simp only [parabolaMap_im, Complex.add_im, Complex.smul_im, smul_eq_mul,
      Complex.normSq_apply, coe_re, coe_im] at this
    nlinarith [this]
  -- Look at `(1 + α²) * x.re² - α² * (x.re² + x.im²)`: convex in `x.re`, linear in `normSq`.
  have hconv_sq : x.re ^ 2 ≤ s * a.re ^ 2 + t * b.re ^ 2 := by
    rw [hre_lin]
    have : 0 ≤ s * t * (a.re - b.re) ^ 2 := by positivity
    nlinarith [hst]
  have ha' : (1 + α ^ 2) * a.re ^ 2 ≤ α ^ 2 * (a.re ^ 2 + a.im ^ 2) := by linarith
  have hb' : (1 + α ^ 2) * b.re ^ 2 ≤ α ^ 2 * (b.re ^ 2 + b.im ^ 2) := by linarith
  have h1 : (1 + α ^ 2) * x.re ^ 2 ≤ α ^ 2 * (x.re ^ 2 + x.im ^ 2) := by
    calc (1 + α ^ 2) * x.re ^ 2
        ≤ (1 + α ^ 2) * (s * a.re ^ 2 + t * b.re ^ 2) := by
          exact mul_le_mul_of_nonneg_left hconv_sq (by positivity)
      _ = s * ((1 + α ^ 2) * a.re ^ 2) + t * ((1 + α ^ 2) * b.re ^ 2) := by ring
      _ ≤ s * (α ^ 2 * (a.re ^ 2 + a.im ^ 2)) + t * (α ^ 2 * (b.re ^ 2 + b.im ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)
      _ = α ^ 2 * (x.re ^ 2 + x.im ^ 2) := by rw [hns_lin]; ring
  linarith

/-- **Segment-distance monotonicity in `ℍ`**: for any `a, d, x ∈ ℍ` and any point `p` on
`geodesicSegment a x`, the distance from `p` to `geodesicSegment a d` is at most `dist x d`.
(Used in the quadrilateral diagonal lemma for Theorems 4–5 and the bold covering lemma for
Theorem 7.) -/
theorem infDist_geodesicSegment_le_of_mem {a d x p : ℍ} (hp : p ∈ geodesicSegment a x) :
    Metric.infDist p (geodesicSegment a d) ≤ dist x d := by
  rcases eq_or_ne a d with rfl | had
  · -- `geodesicSegment a a = {a}`; `dist p a ≤ dist x a` since `p ∈ geodesicSegment a x`
    rw [geodesicSegment_self, Metric.infDist_singleton]
    rw [mem_geodesicSegment_iff] at hp
    rcases hp with ⟨t, ⟨ht0, htd⟩, rfl⟩
    have h0 : a = geodesicLine (geodesicBetween a x) 0 :=
      (geodesicLine_geodesicBetween_zero a x).symm
    calc dist (geodesicLine (geodesicBetween a x) t) a
        = dist (geodesicLine (geodesicBetween a x) t) (geodesicLine (geodesicBetween a x) 0) :=
          congrArg (Dist.dist _) h0
      _ = t := by rw [dist_geodesicLine, sub_zero, abs_of_nonneg ht0]
      _ ≤ dist a x := htd
      _ = dist x a := _root_.dist_comm a x
  -- Move `a ↦ I` and `d ↦ geodesicLine 1 ℓ` (`ℓ = dist a d > 0`) via `(geodesicBetween a d)⁻¹`.
  set g : PSL(2, ℝ) := (geodesicBetween a d)⁻¹
  set ℓ : ℝ := dist a d
  have hℓ : 0 < ℓ := dist_pos.mpr had
  suffices hnorm : ∀ {x' p' : ℍ}, p' ∈ geodesicSegment UpperHalfPlane.I x' →
      Metric.infDist p' (geodesicSegment UpperHalfPlane.I (geodesicLine 1 ℓ)) ≤
        dist x' (geodesicLine 1 ℓ) by
    have hga : g • a = UpperHalfPlane.I := inv_geodesicBetween_smul_left a d
    have hgd : g • d = geodesicLine 1 ℓ := inv_geodesicBetween_smul_right a d
    have hgp : g • p ∈ geodesicSegment UpperHalfPlane.I (g • x) := by
      rw [← hga, ← smul_geodesicSegment]; exact Set.smul_mem_smul_set hp
    have hres := hnorm hgp
    rw [← hga, ← hgd, ← smul_geodesicSegment, infDist_smul_set,
      (isometry_smul ℍ g).dist_eq] at hres
    exact hres
  intro x' p' hp'
  set D : ℍ := geodesicLine 1 ℓ
  set r : ℝ := dist x' D
  have hr : 0 ≤ r := dist_nonneg
  -- Step 1: `infDist p' (range (geodesicLine 1)) ≤ r` by convexity of the `r`-neighborhood.
  have hline : Metric.infDist p' (Set.range (geodesicLine 1)) ≤ r := by
    refine infDist_geodesicLine_le_of_mem_geodesicSegment 1 hr ?_ ?_ hp'
    · rw [Metric.infDist_zero_of_mem (⟨0, by simp [geodesicLine_zero]⟩ :
        UpperHalfPlane.I ∈ Set.range (geodesicLine 1))]
      exact hr
    · exact Metric.infDist_le_dist_of_mem ⟨ℓ, rfl⟩
  -- Step 2: Check `‖(p' : ℂ)‖` relative to `1` and `exp ℓ`!
  have hseg_p : parabolaMap p' ∈ segment ℝ (parabolaMap UpperHalfPlane.I) (parabolaMap x') := by
    rw [← parabolaMap_image_geodesicSegment]; exact ⟨p', hp', rfl⟩
  rcases hseg_p with ⟨s, t, hs, ht, hst, hlin⟩
  have hnorm_p_eq : Complex.normSq (p' : ℂ) = s * 1 + t * Complex.normSq (x' : ℂ) := by
    have := congrArg Complex.im hlin
    simpa [parabolaMap_im, UpperHalfPlane.coe_I, Complex.normSq_I] using this.symm
  have hnorm_p_sq : ‖(p' : ℂ)‖ ^ 2 = s + t * ‖(x' : ℂ)‖ ^ 2 := by
    simpa [Complex.normSq_eq_norm_sq] using hnorm_p_eq
  -- Case split on `‖(p' : ℂ)‖` vs `1` and `Real.exp ℓ`:
  by_cases h1 : 1 ≤ ‖(p' : ℂ)‖
  · by_cases h2 : ‖(p' : ℂ)‖ ≤ Real.exp ℓ
    · -- Foot `f = mk ⟨0, ‖p'‖⟩` lies right on `geodesicSegment I D`!
      set f := UpperHalfPlane.mk ⟨0, ‖(p' : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero p'))
      have hf_mem : f ∈ geodesicSegment UpperHalfPlane.I D := by
        rw [mem_geodesicSegment_iff]
        refine ⟨Real.log ‖(p' : ℂ)‖, ?_, ?_⟩
        · have hdistID : dist UpperHalfPlane.I D = ℓ := by
            rw [show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero]]
            simp [D, dist_geodesicLine, abs_of_pos hℓ]
          rw [hdistID]
          exact ⟨Real.log_nonneg h1,
            (Real.log_le_iff_le_exp (norm_pos_iff.mpr (ne_zero p'))).mpr h2⟩
        · rw [geodesicBetween_I_geodesicLine_one hℓ]
          exact UpperHalfPlane.coe_injective
            (coe_geodesicLine_one_log (norm_pos_iff.mpr (ne_zero p')))
      calc Metric.infDist p' (geodesicSegment UpperHalfPlane.I D)
          ≤ dist p' f := Metric.infDist_le_dist_of_mem hf_mem
        _ = Metric.infDist p' (Set.range (geodesicLine 1)) :=
            (infDist_range_geodesicLine_one p').symm
        _ ≤ r := hline
    · -- `Real.exp ℓ < ‖p'‖`, so `Real.exp ℓ < ‖x'‖` as well!
      push Not at h2
      have hx_gt : Real.exp ℓ < ‖(x' : ℂ)‖ := by
        have h1lt : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
        have hsq_lt : Real.exp ℓ ^ 2 < ‖(p' : ℂ)‖ ^ 2 := by nlinarith [Real.exp_pos ℓ]
        have hst_lt : Real.exp ℓ ^ 2 < s + t * ‖(x' : ℂ)‖ ^ 2 := by linarith [hnorm_p_sq]
        have hsq_x : Real.exp ℓ ^ 2 < ‖(x' : ℂ)‖ ^ 2 := by
          by_contra hle; push Not at hle
          have h1sq : (1 : ℝ) < Real.exp ℓ ^ 2 := by nlinarith
          have hs_le : s ≤ s * Real.exp ℓ ^ 2 := by nlinarith
          have ht_le : t * ‖(x' : ℂ)‖ ^ 2 ≤ t * Real.exp ℓ ^ 2 :=
            mul_le_mul_of_nonneg_left hle ht
          nlinarith
        nlinarith [norm_nonneg (x' : ℂ), Real.exp_pos ℓ]
      have hq_t : ∃ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) + u * ‖(x' : ℂ)‖ ^ 2 = Real.exp ℓ ^ 2 := by
        have hden : 0 < ‖(x' : ℂ)‖ ^ 2 - 1 := by
          have : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
          nlinarith [Real.exp_pos ℓ]
        refine ⟨(Real.exp ℓ ^ 2 - 1) / (‖(x' : ℂ)‖ ^ 2 - 1), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (by nlinarith [Real.one_lt_exp_iff.mpr hℓ]) hden.le
        · rw [div_le_one hden]; nlinarith [Real.exp_pos ℓ]
        · field_simp [hden.ne']; ring
      rcases hq_t with ⟨u, ⟨hu0, hu1⟩, hu_eq⟩
      have hq_seg : (1 - u) • parabolaMap UpperHalfPlane.I + u • parabolaMap x' ∈
          parabolaMap '' geodesicSegment UpperHalfPlane.I x' := by
        rw [parabolaMap_image_geodesicSegment]
        exact ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel 1 u, rfl⟩
      rcases hq_seg with ⟨q, hq_mem, hq_eq⟩
      have hq_norm : ‖(q : ℂ)‖ = Real.exp ℓ := by
        have him := congrArg Complex.im hq_eq
        simp only [parabolaMap_im, Complex.add_im, Complex.smul_im, smul_eq_mul,
          UpperHalfPlane.coe_I, mul_one, Complex.normSq_eq_norm_sq,
          Complex.norm_I, one_pow] at him
        have hsq : ‖(q : ℂ)‖ ^ 2 = Real.exp ℓ ^ 2 := by linarith
        nlinarith [norm_nonneg (q : ℂ), Real.exp_pos ℓ]
      have hq_ball : q ∈ Metric.closedBall D r := by
        rw [Metric.mem_closedBall, _root_.dist_comm]
        have hql : Metric.infDist q (Set.range (geodesicLine 1)) ≤ r :=
          infDist_geodesicLine_le_of_mem_geodesicSegment 1 hr
            (by rw [Metric.infDist_zero_of_mem (⟨0, by simp [geodesicLine_zero]⟩ :
              UpperHalfPlane.I ∈ Set.range (geodesicLine 1))]; exact hr)
            (Metric.infDist_le_dist_of_mem ⟨ℓ, rfl⟩) hq_mem
        rw [infDist_range_geodesicLine_one] at hql
        have hD_eq : UpperHalfPlane.mk ⟨0, ‖(q : ℂ)‖⟩ (norm_pos_iff.mpr (ne_zero q)) = D := by
          apply UpperHalfPlane.coe_injective
          simp [D, geodesicLine_one_apply, hq_norm]
        rwa [hD_eq, _root_.dist_comm] at hql
      have hp_in_qx : p' ∈ geodesicSegment q x' := by
        have ht_ge : u ≤ t := by
          have hden : 0 < ‖(x' : ℂ)‖ ^ 2 - 1 := by
            have : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
            nlinarith [Real.exp_pos ℓ]
          have : (1 - u) + u * ‖(x' : ℂ)‖ ^ 2 < (1 - t) + t * ‖(x' : ℂ)‖ ^ 2 := by
            have hs' : s = 1 - t := by linarith
            rw [hu_eq, ← hs', ← hnorm_p_sq]
            nlinarith [Real.exp_pos ℓ]
          nlinarith
        have hu_lt1 : u < 1 := by
          by_contra hge; push Not at hge
          have hu1' : u = 1 := le_antisymm hu1 hge
          rw [hu1'] at hu_eq
          nlinarith [Real.exp_pos ℓ]
        set lam : ℝ := (t - u) / (1 - u)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht_ge) (sub_pos.mpr hu_lt1).le
        have hlam1 : lam ≤ 1 := by
          rw [div_le_one (sub_pos.mpr hu_lt1)]; linarith
        have hcomb : (1 - lam) • parabolaMap q + lam • parabolaMap x' = parabolaMap p' := by
          rw [hq_eq, ← hlin]
          have hs' : s = 1 - t := by linarith
          subst hs'
          have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu_lt1).ne'
          have hc1 : (1 - lam) * (1 - u) = 1 - t := by simp only [lam]; field_simp [h1u]; ring
          have hc2 : (1 - lam) * u + lam = t := by simp only [lam]; field_simp [h1u]; ring
          calc (1 - lam) • ((1 - u) • parabolaMap UpperHalfPlane.I + u • parabolaMap x') +
                lam • parabolaMap x'
              = ((1 - lam) * (1 - u)) • parabolaMap UpperHalfPlane.I +
                ((1 - lam) * u + lam) • parabolaMap x' := by module
            _ = (1 - t) • parabolaMap UpperHalfPlane.I + t • parabolaMap x' := by rw [hc1, hc2]
        have hmem : parabolaMap p' ∈ parabolaMap '' geodesicSegment q x' := by
          rw [parabolaMap_image_geodesicSegment]
          exact ⟨1 - lam, lam, sub_nonneg.mpr hlam1, hlam0, sub_add_cancel 1 lam, hcomb⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        rwa [← parabolaMap_injective hyEq]
      have hp_ball : p' ∈ Metric.closedBall D r :=
        geodesicSegment_subset_closedBall hq_ball (Metric.mem_closedBall.mpr le_rfl) hp_in_qx
      exact (Metric.infDist_le_dist_of_mem (right_mem_geodesicSegment _ _)).trans
        (Metric.mem_closedBall.mp hp_ball)
  · push Not at h1
    have hx_lt : ‖(x' : ℂ)‖ < 1 := by
      have hsq : ‖(p' : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (p' : ℂ)]
      have : s + t * ‖(x' : ℂ)‖ ^ 2 < 1 := by linarith [hnorm_p_sq]
      by_contra hge; push Not at hge
      have hsq_ge : 1 ≤ ‖(x' : ℂ)‖ ^ 2 := by nlinarith
      nlinarith [hs, ht, hst]
    have hx_ball : x' ∈ Metric.closedBall UpperHalfPlane.I r := by
      rw [Metric.mem_closedBall]
      have hle : Real.cosh (dist x' UpperHalfPlane.I) ≤ Real.cosh (dist x' D) := by
        rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
        simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, D, geodesicLine_one_apply,
          UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_zero]
        have hre : x'.re ^ 2 + x'.im ^ 2 = ‖(x' : ℂ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im]; ring
        rw [hre]
        rw [div_le_div_iff₀ (by positivity [x'.im_pos]) (by positivity [x'.im_pos, Real.exp_pos ℓ])]
        have h1lt : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
        have hsq : ‖(x' : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x' : ℂ)]
        have hdiff_pos : 0 < 2 * x'.im * (Real.exp ℓ - 1) * (Real.exp ℓ - ‖(x' : ℂ)‖ ^ 2) :=
          mul_pos (mul_pos (mul_pos two_pos x'.im_pos) (sub_pos.mpr h1lt))
            (sub_pos.mpr (hsq.trans h1lt))
        linarith
      by_contra hgt; push Not at hgt
      exact (cosh_strictMonoOn_nonneg dist_nonneg hgt).not_ge hle
    have hp_ball : p' ∈ Metric.closedBall UpperHalfPlane.I r :=
      geodesicSegment_subset_closedBall (Metric.mem_closedBall.mpr (by simp [hr])) hx_ball hp'
    exact (Metric.infDist_le_dist_of_mem (left_mem_geodesicSegment _ _)).trans
      (Metric.mem_closedBall.mp hp_ball)


end Papers.arxiv_2108_07441
