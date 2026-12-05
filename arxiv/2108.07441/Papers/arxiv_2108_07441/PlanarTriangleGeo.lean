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

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph
public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import Papers.arxiv_2108_07441.HyperbolicTrig

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected
import Papers.arxiv_2108_07441.HyperbolicIncircle
import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion

/-!
# Open Euclidean Triangles, Quadrilateral Resolution, and Maximal Planar Primitives

This module provides open Euclidean triangle geometry under `parabolaMap`, the hyperbolic area
additivity bound for pairwise disjoint triangles, the quadrilateral small-area vertex-edge
resolution lemma (`quad_small_area_ve_res`), edge-addition contradictions for maximal planar
straight-line drawings, and outer convex-hull avoiding paths.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Open Euclidean Triangles, Parabolic Collinearity, and Hyperbolic Area -/

/-- The open Euclidean triangle spanned by `a, b, c : ℂ` (strictly positive barycentric
coordinates). -/
def openTriangle (a b c : ℂ) : Set ℂ :=
  {z : ℂ | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
    z = (1 - s - t) • a + s • b + t • c}

/-- Membership characterization for `openTriangle`. -/
theorem mem_openTriangle_iff {a b c z : ℂ} :
    z ∈ openTriangle a b c ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ z = (1 - s - t) • a + s • b + t • c :=
  Iff.rfl

/-- Three points in `ℍ` are hyperbolically non-collinear iff their `parabolaMap` images have
nonzero 2D cross product. -/
theorem nonCollinearH_iff_cross2D_ne_zero {A B C : ℍ} :
    NonCollinearH A B C ↔
      SimpleGraph.cross2D (parabolaMap B - parabolaMap A) (parabolaMap C - parabolaMap A) ≠ 0 := by
  constructor
  · intro hnc h0
    have hAB_ne : parabolaMap B - parabolaMap A ≠ 0 :=
      sub_ne_zero.mpr (parabolaMap_injective.ne hnc.ne_ab.symm)
    obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hAB_ne).mp h0
    have hC_re : C.re = (1 - t) * A.re + t * B.re := by
      have h := congrArg Complex.re ht
      simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, parabolaMap_re] at h
      linarith
    have hC_ns : Complex.normSq (C : ℂ) =
        (1 - t) * Complex.normSq (A : ℂ) + t * Complex.normSq (B : ℂ) := by
      have h := congrArg Complex.im ht
      simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, parabolaMap_im] at h
      linarith
    apply hnc.notMem_range
    by_cases hre : A.re = B.re
    · have hCre : C.re = A.re := by rw [hC_re, hre]; ring
      rcases lt_or_gt_of_ne (fun him ↦ hnc.ne_ab (UpperHalfPlane.ext_re_im hre him)) with hlt | hgt
      · rw [geodesicBetween_eq_toPoint_of_re_eq hre hlt]
        refine ⟨Real.log (C.im / A.im), ?_⟩
        apply UpperHalfPlane.ext_re_im
        · rw [re_geodesicLine_toPoint, hCre]
        · rw [im_geodesicLine_toPoint, Real.exp_log (div_pos C.im_pos A.im_pos),
            mul_div_cancel₀ _ A.im_pos.ne']
      · rw [range_geodesicLine_geodesicBetween_swap,
          geodesicBetween_eq_toPoint_of_re_eq hre.symm hgt]
        refine ⟨Real.log (C.im / B.im), ?_⟩
        apply UpperHalfPlane.ext_re_im
        · rw [re_geodesicLine_toPoint, hCre, hre]
        · rw [im_geodesicLine_toPoint, Real.exp_log (div_pos C.im_pos B.im_pos),
            mul_div_cancel₀ _ B.im_pos.ne']
    · rw [mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre C]
      set c := circleCenter A B
      have hABc : Complex.normSq ((B : ℂ) - c) = Complex.normSq ((A : ℂ) - c) :=
        (mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre B).mp
          (mem_range_geodesicLine_geodesicBetween_right A B)
      have hAB_eq : Complex.normSq (B : ℂ) - Complex.normSq (A : ℂ) = 2 * c * (B.re - A.re) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
          Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hABc ⊢
        linarith
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have hnsA : A.re * A.re + A.im * A.im = Complex.normSq (A : ℂ) := by
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have hnsC : C.re * C.re + C.im * C.im = Complex.normSq (C : ℂ) := by
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      linear_combination hnsC - hnsA + hC_ns + t * hAB_eq - 2 * c * hC_re
  · intro hcr
    have hAB : A ≠ B := fun h ↦ hcr (by simp [h, SimpleGraph.cross2D_zero_left])
    refine nonCollinearH_mk hAB fun hmem ↦ hcr ?_
    obtain ⟨t, ht⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hAB hmem
    have hdiff : parabolaMap C - parabolaMap A = t • (parabolaMap B - parabolaMap A) := by
      rw [ht]; module
    rw [hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]

/-- Explicit cross-product barycentric characterization of `openTriangle a b c` when
`cross2D (b - a) (c - a) ≠ 0`. -/
theorem mem_openTriangle_iff_cross2D {a b c z : ℂ}
    (hcr : SimpleGraph.cross2D (b - a) (c - a) ≠ 0) :
    z ∈ openTriangle a b c ↔
      0 < SimpleGraph.cross2D (z - a) (c - a) / SimpleGraph.cross2D (b - a) (c - a) ∧
      0 < SimpleGraph.cross2D (b - a) (z - a) / SimpleGraph.cross2D (b - a) (c - a) ∧
      SimpleGraph.cross2D (z - a) (c - a) / SimpleGraph.cross2D (b - a) (c - a) +
        SimpleGraph.cross2D (b - a) (z - a) / SimpleGraph.cross2D (b - a) (c - a) < 1 := by
  set D := SimpleGraph.cross2D (b - a) (c - a)
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have hdiff : (1 - s - t) • a + s • b + t • c - a = s • (b - a) + t • (c - a) := by module
    rw [hdiff, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
      SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero, add_zero,
      mul_div_cancel_right₀ s hcr,
      SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
      SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add,
      mul_div_cancel_right₀ t hcr]
    exact ⟨hs, ht, hst⟩
  · rintro ⟨hs, ht, hst⟩
    refine ⟨SimpleGraph.cross2D (z - a) (c - a) / D, SimpleGraph.cross2D (b - a) (z - a) / D,
      hs, ht, hst, ?_⟩
    have hcomb := SimpleGraph.cross2D_linear_comb (w := z - a) hcr
    calc z = a + (z - a) := by abel
      _ = a + ((SimpleGraph.cross2D (z - a) (c - a) / D) • (b - a) +
            (SimpleGraph.cross2D (b - a) (z - a) / D) • (c - a)) := by rw [← hcomb]
      _ = (1 - SimpleGraph.cross2D (z - a) (c - a) / D -
            SimpleGraph.cross2D (b - a) (z - a) / D) • a +
          (SimpleGraph.cross2D (z - a) (c - a) / D) • b +
          (SimpleGraph.cross2D (b - a) (z - a) / D) • c := by module

/-- When `cross2D (b - a) (c - a) ≠ 0`, `openTriangle a b c` is open in `ℂ`. -/
theorem isOpen_openTriangle {a b c : ℂ} (hcr : SimpleGraph.cross2D (b - a) (c - a) ≠ 0) :
    IsOpen (openTriangle a b c) := by
  have heq : openTriangle a b c =
      {z : ℂ | 0 < SimpleGraph.cross2D (z - a) (c - a) / SimpleGraph.cross2D (b - a) (c - a)} ∩
      ({z : ℂ | 0 < SimpleGraph.cross2D (b - a) (z - a) / SimpleGraph.cross2D (b - a) (c - a)} ∩
       {z : ℂ | SimpleGraph.cross2D (z - a) (c - a) / SimpleGraph.cross2D (b - a) (c - a) +
         SimpleGraph.cross2D (b - a) (z - a) / SimpleGraph.cross2D (b - a) (c - a) < 1}) := by
    ext z; exact mem_openTriangle_iff_cross2D hcr
  rw [heq]
  have hc1 : Continuous (fun z : ℂ ↦
      SimpleGraph.cross2D (z - a) (c - a) / SimpleGraph.cross2D (b - a) (c - a)) :=
    (SimpleGraph.continuous_cross2D.comp ((continuous_id.sub continuous_const).prodMk
      continuous_const)).div_const _
  have hc2 : Continuous (fun z : ℂ ↦
      SimpleGraph.cross2D (b - a) (z - a) / SimpleGraph.cross2D (b - a) (c - a)) :=
    (SimpleGraph.continuous_cross2D.comp (continuous_const.prodMk
      (continuous_id.sub continuous_const))).div_const _
  exact (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt (hc1.add hc2) continuous_const))

/-- `openTriangle a b c` is convex (hence connected) and nonempty. -/
theorem convex_openTriangle (a b c : ℂ) : Convex ℝ (openTriangle a b c) := by
  rintro x ⟨sx, tx, hsx, htx, hstx, rfl⟩ y ⟨sy, ty, hsy, hty, hsty, rfl⟩ u v hu hv huv
  have hpos_uv : 0 < u ∨ 0 < v := by
    rcases lt_or_eq_of_le hu with h | h
    · exact Or.inl h
    · right; linarith
  refine ⟨u * sx + v * sy, u * tx + v * ty, ?_, ?_, ?_, ?_⟩
  · rcases hpos_uv with h | h <;> nlinarith
  · rcases hpos_uv with h | h <;> nlinarith
  · rcases hpos_uv with h | h <;> nlinarith
  · have h1 : 1 - (u * sx + v * sy) - (u * tx + v * ty) =
        u * (1 - sx - tx) + v * (1 - sy - ty) := by linear_combination -huv
    rw [h1]; module

theorem isConnected_openTriangle (a b c : ℂ) : IsConnected (openTriangle a b c) := by
  refine ⟨⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c,
    ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩,
    (convex_openTriangle a b c).isPreconnected⟩

theorem openTriangle_subset_convexHull (a b c : ℂ) :
    openTriangle a b c ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_convexHull_triple_iff]
  exact ⟨1 - s - t, s, t, by linarith, hs.le, ht.le, by ring, rfl⟩

/-- Every point of `convexHull ℝ {a, b, c} \ openTriangle a b c` lies on one of the three sides. -/
theorem convexHull_sdiff_openTriangle_subset (a b c : ℂ) :
    convexHull ℝ ({a, b, c} : Set ℂ) \ openTriangle a b c ⊆
      segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  rintro z ⟨hz_cv, hz_not⟩
  obtain ⟨r, s, t, hr, hs, ht, hrst, rfl⟩ := (mem_convexHull_triple_iff a b c z).mp hz_cv
  by_cases hs0 : s = 0
  · right
    refine ⟨t, r, ht, hr, by linarith, ?_⟩
    rw [hs0, zero_smul, add_zero]; module
  · by_cases ht0 : t = 0
    · left; left
      refine ⟨r, s, hr, hs, by linarith, ?_⟩
      rw [ht0, zero_smul, add_zero]
    · by_cases hr0 : r = 0
      · left; right
        refine ⟨s, t, hs, ht, by linarith, ?_⟩
        rw [hr0, zero_smul, zero_add]
      · exfalso; apply hz_not
        refine ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht (Ne.symm ht0),
          by linarith [lt_of_le_of_ne hr (Ne.symm hr0)], ?_⟩
        have : 1 - s - t = r := by linarith
        rw [this]

/-- The frontier of `openTriangle a b c` lies in the union of its three boundary segments. -/
theorem frontier_openTriangle_subset {a b c : ℂ} (hcr : SimpleGraph.cross2D (b - a) (c - a) ≠ 0) :
    frontier (openTriangle a b c) ⊆ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  have hcl : closure (openTriangle a b c) ⊆ convexHull ℝ ({a, b, c} : Set ℂ) :=
    closure_minimal (openTriangle_subset_convexHull a b c)
      ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hint : interior (openTriangle a b c) = openTriangle a b c :=
    (isOpen_openTriangle hcr).interior_eq
  intro z hz
  rw [frontier, hint] at hz
  exact convexHull_sdiff_openTriangle_subset a b c ⟨hcl hz.1, hz.2⟩

/-- Hyperbolic volume of a triangle equals the volume of its parabolic open interior (since the
three geodesic boundary segments have measure zero). -/
theorem volume_triangle_eq_openTriangle {A B C : ℍ} (hnc : NonCollinearH A B C) :
    volume (triangle A B C) =
      volume (parabolaMap ⁻¹' openTriangle (parabolaMap A) (parabolaMap B) (parabolaMap C)) := by
  set U : Set ℍ := parabolaMap ⁻¹' openTriangle (parabolaMap A) (parabolaMap B) (parabolaMap C)
  have hsub : U ⊆ triangle A B C := by
    intro z hz
    have h1 : parabolaMap z ∈ parabolaMap '' triangle A B C := by
      rw [parabolaMap_image_triangle hnc]
      exact openTriangle_subset_convexHull _ _ _ hz
    rcases h1 with ⟨z', hz', heq⟩
    rwa [← parabolaMap_injective heq]
  have hsdiff : triangle A B C \ U ⊆
      Set.range (geodesicLine (geodesicBetween A B)) ∪
      Set.range (geodesicLine (geodesicBetween B C)) ∪
      Set.range (geodesicLine (geodesicBetween C A)) := by
    rintro z ⟨hz_tri, hz_notU⟩
    have hz_cv : parabolaMap z ∈
        convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) := by
      rw [← parabolaMap_image_triangle hnc]; exact ⟨z, hz_tri, rfl⟩
    have hbd := convexHull_sdiff_openTriangle_subset (parabolaMap A) (parabolaMap B) (parabolaMap C)
      ⟨hz_cv, hz_notU⟩
    have hseg : ∀ {X Y : ℍ}, parabolaMap z ∈ segment ℝ (parabolaMap X) (parabolaMap Y) →
        z ∈ Set.range (geodesicLine (geodesicBetween X Y)) := fun {X Y} hmem ↦ by
      rw [← parabolaMap_image_geodesicSegment] at hmem
      rcases hmem with ⟨z', hz', heq⟩
      rw [← parabolaMap_injective heq]
      exact geodesicSegment_subset_range_geodesicLine X Y hz'
    rcases hbd with (h1 | h2) | h3
    · exact Or.inl (Or.inl (hseg h1))
    · exact Or.inl (Or.inr (hseg h2))
    · exact Or.inr (hseg h3)
  have hzero : volume (triangle A B C \ U) = 0 := by
    apply measure_mono_null hsdiff
    exact measure_union_null
      (measure_union_null (volume_range_geodesicLine _) (volume_range_geodesicLine _))
      (volume_range_geodesicLine _)
  have hunion : triangle A B C = U ∪ (triangle A B C \ U) := (Set.union_sdiff_cancel hsub).symm
  have hle1 : volume (triangle A B C) ≤ volume U := by
    calc volume (triangle A B C) = volume (U ∪ (triangle A B C \ U)) := congrArg volume hunion
      _ ≤ volume U + volume (triangle A B C \ U) := measure_union_le _ _
      _ = volume U := by rw [hzero, add_zero]
  exact le_antisymm hle1 (measure_mono hsub)

/-- If `m` non-collinear hyperbolic triangles have pairwise disjoint `openTriangle` interiors all
contained in an outer hyperbolic triangle `triangle A₀ B₀ C₀`, then the sum of their areas is at
most `(volume (triangle A₀ B₀ C₀)).toReal` (hence `< π`). -/
theorem sum_volume_triangles_le_of_pairwise_disjoint {m : ℕ}
    {A₀ B₀ C₀ : ℍ} (hnc₀ : NonCollinearH A₀ B₀ C₀)
    {T : Fin m → ℍ × ℍ × ℍ}
    (hnc : ∀ i, NonCollinearH (T i).1 (T i).2.1 (T i).2.2)
    (hsub : ∀ i, openTriangle (parabolaMap (T i).1) (parabolaMap (T i).2.1)
      (parabolaMap (T i).2.2) ⊆
      convexHull ℝ ({parabolaMap A₀, parabolaMap B₀, parabolaMap C₀} : Set ℂ))
    (hdisj : ∀ i j : Fin m, i ≠ j →
      Disjoint
        (openTriangle (parabolaMap (T i).1) (parabolaMap (T i).2.1) (parabolaMap (T i).2.2))
        (openTriangle (parabolaMap (T j).1) (parabolaMap (T j).2.1) (parabolaMap (T j).2.2))) :
    ∑ i : Fin m, (volume (triangle (T i).1 (T i).2.1 (T i).2.2)).toReal ≤
      (volume (triangle A₀ B₀ C₀)).toReal := by
  let U : Fin m → Set ℍ := fun i ↦
    parabolaMap ⁻¹' openTriangle (parabolaMap (T i).1) (parabolaMap (T i).2.1)
      (parabolaMap (T i).2.2)
  have hmeas : ∀ i, MeasurableSet (U i) := fun i ↦
    ((isOpen_openTriangle (nonCollinearH_iff_cross2D_ne_zero.mp (hnc i))).preimage
      isOpenEmbedding_parabolaMap.continuous).measurableSet
  have hdisjU : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint U :=
    fun i _ j _ hij ↦ (hdisj i j hij).preimage parabolaMap
  have hU_sub : ⋃ i ∈ (Finset.univ : Finset (Fin m)), U i ⊆ triangle A₀ B₀ C₀ := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hz
    rcases hz with ⟨i, hi⟩
    have h1 : parabolaMap z ∈ parabolaMap '' triangle A₀ B₀ C₀ := by
      rw [parabolaMap_image_triangle hnc₀]; exact hsub i hi
    rcases h1 with ⟨z', hz', heq⟩
    rwa [← parabolaMap_injective heq]
  have hsum_enn : ∑ i : Fin m, volume (triangle (T i).1 (T i).2.1 (T i).2.2) ≤
      volume (triangle A₀ B₀ C₀) := by
    calc ∑ i : Fin m, volume (triangle (T i).1 (T i).2.1 (T i).2.2)
        = ∑ i : Fin m, volume (U i) :=
          Finset.sum_congr rfl fun i _ ↦ volume_triangle_eq_openTriangle (hnc i)
      _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin m)), U i) :=
          (measure_biUnion_finset hdisjU fun i _ ↦ hmeas i).symm
      _ ≤ volume (triangle A₀ B₀ C₀) := measure_mono hU_sub
  have hfin_i : ∀ i : Fin m, volume (triangle (T i).1 (T i).2.1 (T i).2.2) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lemma_max_triangle_area (hnc i))
  have hfin₀ : volume (triangle A₀ B₀ C₀) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lemma_max_triangle_area hnc₀)
  rw [← ENNReal.toReal_sum fun i _ ↦ hfin_i i]
  exact ENNReal.toReal_mono hfin₀ hsum_enn

/-! ### 2. Quadrilateral Small-Area Vertex-Edge Resolution Lemma -/

/-- **Quadrilateral diagonal lemma** (used in Theorems 4 and 5): if a hyperbolic quadrilateral
`A B C D` is subdivided by diagonal `A C` into two non-collinear triangles `△ A B C` and
`△ A C D`, each of area `≤ ε` (`0 < ε < 1 / 32`), then at least one of the 4 vertices lies within
distance `2 * Real.sqrt (32 * ε)` of one of the non-incident quadrilateral sides
(`BC`, `AB`, `CD`, or `DA`). -/
theorem quad_small_area_ve_res {A B C D : ℍ} {ε : ℝ}
    (hnc₁ : NonCollinearH A B C) (hnc₂ : NonCollinearH A C D)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 32)
    (harea₁ : (volume (triangle A B C)).toReal ≤ ε)
    (harea₂ : (volume (triangle A C D)).toReal ≤ ε) :
    Metric.infDist A (geodesicSegment B C) ≤ 2 * Real.sqrt (32 * ε) ∨
    Metric.infDist C (geodesicSegment A B) ≤ 2 * Real.sqrt (32 * ε) ∨
    Metric.infDist A (geodesicSegment C D) ≤ 2 * Real.sqrt (32 * ε) ∨
    Metric.infDist C (geodesicSegment D A) ≤ 2 * Real.sqrt (32 * ε) ∨
    Metric.infDist B (geodesicSegment D A) ≤ 2 * Real.sqrt (32 * ε) ∨
    Metric.infDist B (geodesicSegment C D) ≤ 2 * Real.sqrt (32 * ε) := by
  set h := Real.sqrt (32 * ε)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hheight_le : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
      (volume (triangle X Y Z)).toReal ≤ ε → triangleHeight X Y Z ≤ h := fun {X Y Z} hnc ha ↦ by
    have hlem := lemma_height_to_area hnc
    have hlt1 : min 1 (triangleHeight X Y Z ^ 2) < 1 := by linarith
    have hsq_le : triangleHeight X Y Z ^ 2 ≤ 32 * ε := by
      have heq : min 1 (triangleHeight X Y Z ^ 2) = triangleHeight X Y Z ^ 2 := by
        rcases le_total 1 (triangleHeight X Y Z ^ 2) with h1 | h2
        · rw [min_eq_left h1] at hlt1; linarith
        · exact min_eq_right h2
      rw [heq] at hlem; linarith
    exact (Real.le_sqrt (triangleHeight_nonneg X Y Z) (by positivity)).mpr hsq_le
  have hh1 := hheight_le hnc₁ harea₁
  have hh2 := hheight_le hnc₂ harea₂
  rcases triangleHeight_le_iff.mp hh1 with hA1 | hB1 | hC1
  · left; linarith
  swap
  · right; left; linarith
  have hB_AC : Metric.infDist B (geodesicSegment A C) ≤ h := by
    rwa [geodesicSegment_comm] at hB1
  rcases triangleHeight_le_iff.mp hh2 with hA2 | hC2 | hD2
  · right; right; left; linarith
  · right; right; right; left; linarith
  have hD_AC : Metric.infDist D (geodesicSegment A C) ≤ h := hD2
  -- Both `B` and `D` lie within `h` of the diagonal `geodesicSegment A C`!
  have hcomp : IsCompact (geodesicSegment A C) := by
    have h1 : IsCompact (parabolaMap '' geodesicSegment A C) := by
      rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
      exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
    exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
  obtain ⟨P, hP_seg, hBP_eq⟩ := hcomp.exists_infDist_eq_dist ⟨A, left_mem_geodesicSegment A C⟩ B
  obtain ⟨Q, hQ_seg, hDQ_eq⟩ := hcomp.exists_infDist_eq_dist ⟨A, left_mem_geodesicSegment A C⟩ D
  have hBP : dist B P ≤ h := hBP_eq ▸ hB_AC
  have hDQ : dist D Q ≤ h := hDQ_eq ▸ hD_AC
  -- On `geodesicSegment A C`, either `P ∈ geodesicSegment A Q` or `P ∈ geodesicSegment Q C`!
  rw [mem_geodesicSegment_iff] at hP_seg hQ_seg
  rcases hP_seg with ⟨sP, ⟨hsP0, hsPd⟩, rfl⟩
  rcases hQ_seg with ⟨sQ, ⟨hsQ0, hsQd⟩, rfl⟩
  set g := geodesicBetween A C
  rcases le_total sP sQ with hle | hge
  · right; right; right; right; left
    -- `P ∈ geodesicSegment A Q`: `infDist P (seg D A) ≤ dist Q D ≤ h`, so `infDist B (seg D A) ≤
    -- 2h`!
    have hP_AQ : geodesicLine g sP ∈ geodesicSegment A (geodesicLine g sQ) := by
      rcases eq_or_lt_of_le hsQ0 with rfl | hsQ_pos
      · have hsP_eq : sP = 0 := le_antisymm hle hsP0
        rw [hsP_eq, geodesicLine_geodesicBetween_zero]
        exact left_mem_geodesicSegment A A
      · have hgb : geodesicBetween A (geodesicLine g sQ) = g := by
          have h1 := geodesicBetween_geodesicLine_of_lt g hsQ_pos
          rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
            QuotientGroup.mk_one, mul_one] at h1
          exact h1
        have hd : dist A (geodesicLine g sQ) = sQ := by
          conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero A C]
          rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hsQ_pos]
        refine (mem_geodesicSegment_iff _ _ _).mpr ⟨sP, ⟨hsP0, by rwa [hd]⟩, ?_⟩
        rw [hgb]
    have hP_DA : Metric.infDist (geodesicLine g sP) (geodesicSegment D A) ≤ h := by
      rw [geodesicSegment_comm]
      exact (infDist_geodesicSegment_le_of_mem hP_AQ).trans (by rw [dist_comm]; exact hDQ)
    have htri : Metric.infDist B (geodesicSegment D A) ≤
        Metric.infDist (geodesicLine g sP) (geodesicSegment D A) + dist B (geodesicLine g sP) :=
      Metric.infDist_le_infDist_add_dist
    linarith
  · right; right; right; right; right
    -- `P ∈ geodesicSegment Q C`: `infDist P (seg C D) ≤ dist Q D ≤ h`, so `infDist B (seg C D) ≤
    -- 2h`!
    have hP_CQ : geodesicLine g sP ∈ geodesicSegment C (geodesicLine g sQ) := by
      rw [geodesicSegment_comm]
      rcases eq_or_lt_of_le hsQd with rfl | hsQ_lt
      · have hsP_eq : sP = dist A C := le_antisymm hsPd hge
        rw [hsP_eq, geodesicLine_geodesicBetween_dist]
        exact left_mem_geodesicSegment C C
      · have hgb : geodesicBetween (geodesicLine g sQ) C =
            g * ↑(Matrix.SpecialLinearGroup.dilation sQ) := by
          have h1 := geodesicBetween_geodesicLine_of_lt g hsQ_lt
          rwa [geodesicLine_geodesicBetween_dist] at h1
        have hd : dist (geodesicLine g sQ) C = dist A C - sQ := by
          conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist A C]
          rw [dist_geodesicLine, abs_of_neg (by linarith), neg_sub]
        refine (mem_geodesicSegment_iff _ _ _).mpr ⟨sP - sQ, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hgb, geodesicLine_mul_dilation, add_sub_cancel]
    have hP_CD : Metric.infDist (geodesicLine g sP) (geodesicSegment C D) ≤ h :=
      (infDist_geodesicSegment_le_of_mem hP_CQ).trans (by rw [dist_comm]; exact hDQ)
    have htri : Metric.infDist B (geodesicSegment C D) ≤
        Metric.infDist (geodesicLine g sP) (geodesicSegment C D) + dist B (geodesicLine g sP) :=
      Metric.infDist_le_infDist_add_dist
    linarith

/-! ### 3. Edge-Addition Contradictions for Maximal Planar Straight-Line Drawings -/

/-- Adding any simple path in `ℂ` connecting two non-adjacent vertices `u ≠ v` whose open interior
is disjoint from `planarDrawingSet G ν (Path.segment)` contradicts `G.IsMaximalPlanarGraph`. -/
theorem add_path_contradicts_maximal {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (γnew : _root_.Path (ν u) (ν v)) (hγ_inj : Function.Injective γnew)
    (hγ_disj : Disjoint (γnew '' Set.Ioo (0 : unitInterval) 1)
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))) :
    False := by
  classical
  set G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : G ≤ G' := le_sup_left
  have hlt : G < G' := by
    refine lt_of_le_of_ne hle fun heq ↦ hnadj ?_
    have hadj' : G'.Adj u v := Or.inr ⟨Set.mem_singleton _, huv⟩
    rwa [← heq] at hadj'
  have hplan' : G'.IsTopologicallyPlanar := by
    let γ' : ∀ ⦃a b : V⦄, G'.Adj a b → _root_.Path (ν a) (ν b) := fun a b hab ↦
      if h : G.Adj a b then _root_.Path.segment (ν a) (ν b)
      else if h1 : a = u ∧ b = v then h1.1 ▸ h1.2 ▸ γnew
      else
        have h2 : a = v ∧ b = u := by
          rcases hab with hG | ⟨hmem, _⟩
          · exact absurd hG h
          · exact (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem)).resolve_left h1
        h2.1 ▸ h2.2 ▸ γnew.symm
    have hG'_draw : G'.IsPlanarDrawing ν γ' := by
      have hD_iff := SimpleGraph.isPlanarDrawing_iff.mp hE
      rw [SimpleGraph.isPlanarDrawing_iff]
      -- Helper to unpack `γ' hab` into either old segment, `γnew`, or `γnew.symm`:
      have hunpack : ∀ ⦃a b : V⦄ (hab : G'.Adj a b),
          (G.Adj a b ∧ γ' hab '' Set.Ioo (0 : unitInterval) 1 = openSegment ℝ (ν a) (ν b) ∧
            Set.range (γ' hab) = segment ℝ (ν a) (ν b) ∧ Function.Injective (γ' hab)) ∨
          (s(a, b) = s(u, v) ∧ ¬ G.Adj a b ∧
            γ' hab '' Set.Ioo (0 : unitInterval) 1 = γnew '' Set.Ioo (0 : unitInterval) 1 ∧
            Set.range (γ' hab) = Set.range γnew ∧ Function.Injective (γ' hab)) := by
        intro a b hab
        by_cases hG : G.Adj a b
        · left
          have hγeq : γ' hab = _root_.Path.segment (ν a) (ν b) := by
            simp only [γ', dite_eq_left_iff]; intro h; exact absurd hG h
          rw [hγeq]
          refine ⟨hG, SimpleGraph.segment_image_Ioo_eq_openSegment (ν a) (ν b), ?_, hD_iff.2.1 hG⟩
          exact (_root_.Path.range_segment (ν a) (ν b))
        · right
          have hms : s(a, b) = s(u, v) := by
            rcases hab with hG' | ⟨hm, _⟩
            · exact absurd hG' hG
            · exact Set.mem_singleton_iff.mp hm
          refine ⟨hms, hG, ?_⟩
          rcases Sym2.eq_iff.mp hms.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hγeq : γ' hab = γnew := by
              simp only [γ', hG, ↓reduceDIte, and_self]
            rw [hγeq]; exact ⟨rfl, rfl, hγ_inj⟩
          · have hneq : ¬ (v = u ∧ u = v) := fun ⟨h1, _⟩ ↦ huv h1.symm
            have hγeq : γ' hab = γnew.symm := by
              simp only [γ', hG, hneq, ↓reduceDIte]
            rw [hγeq]
            refine ⟨?_, ?_, ?_⟩
            · ext z; simp only [Set.mem_image, _root_.Path.symm_apply]
              constructor
              · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
                refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
                · change 0 < 1 - (t : ℝ); exact sub_pos.mpr ht1
                · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < t from ht0]
              · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
                refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, by simp⟩
                · change 0 < 1 - (t : ℝ); exact sub_pos.mpr ht1
                · change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < t from ht0]
            · ext z; simp only [Set.mem_range, _root_.Path.symm_apply]
              exact ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ht⟩,
                fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, by simpa using ht⟩⟩
            · intro t₁ t₂ heq
              have h := congrArg unitInterval.symm (hγ_inj heq)
              simpa using h
      refine ⟨hD_iff.1, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        rcases hunpack hab with ⟨_, _, _, hi⟩ | ⟨_, _, _, _, hi⟩ <;> exact hi
      · intro a b hab
        rcases hunpack hab with ⟨hG, _, hr, _⟩ | ⟨hs, _, _, hr, _⟩
        · rcases hunpack hab.symm with ⟨_, _, hr', _⟩ | ⟨_, hnot, _, _, _⟩
          · rw [hr, hr', segment_symm]
          · exact absurd hG.symm hnot
        · rcases hunpack hab.symm with ⟨hG', _, _, _⟩ | ⟨_, _, _, hr', _⟩
          · exact absurd hG'.symm (by
              intro h; rcases hunpack hab with ⟨_, _, _, _⟩ | ⟨_, hnot, _, _, _⟩
              · exact absurd h (by contradiction)
              · exact hnot h)
          · rw [hr, hr']
      · intro a b hab w
        rcases hunpack hab with ⟨hG, hi, _, _⟩ | ⟨_, _, hi, _, _⟩
        · rw [hi, ← SimpleGraph.segment_image_Ioo_eq_openSegment]
          exact hD_iff.2.2.2.1 hG w
        · rw [hi]
          intro hmem
          exact Set.disjoint_left.mp hγ_disj hmem
            (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩))
      · intro a b c d hab hcd hne
        rcases hunpack hab with ⟨hG1, hi1, _, _⟩ | ⟨hs1, _, hi1, _, _⟩ <;>
        rcases hunpack hcd with ⟨hG2, hi2, _, _⟩ | ⟨hs2, _, hi2, _, _⟩
        · rw [hi1, hi2, ← SimpleGraph.segment_image_Ioo_eq_openSegment,
            ← SimpleGraph.segment_image_Ioo_eq_openSegment]
          exact hD_iff.2.2.2.2 hG1 hG2 hne
        · rw [hi1, hi2]
          refine Disjoint.symm (hγ_disj.mono_right ?_)
          intro z hz
          rw [SimpleGraph.mem_planarDrawingSet_iff]
          right
          refine ⟨a, b, hG1, ?_⟩
          rw [_root_.Path.range_segment]
          exact openSegment_subset_segment ℝ (ν a) (ν b) hz
        · rw [hi1, hi2]
          refine hγ_disj.mono_right ?_
          intro z hz
          rw [SimpleGraph.mem_planarDrawingSet_iff]
          right
          refine ⟨c, d, hG2, ?_⟩
          rw [_root_.Path.range_segment]
          exact openSegment_subset_segment ℝ (ν c) (ν d) hz
        · exact absurd (hs1.trans hs2.symm) hne
    exact hG'_draw.isTopologicallyPlanar
  have hbound := hplan'.euler_edge_bounds.1 (SimpleGraph.isMaximalPlanarGraph_iff.mp hmax).1
  exact hmax.not_lt_of_ncard_edgeSet_add_six_le hbound hlt

/-- Specialized form for adding a straight-line segment `{u, v}` to a maximal planar straight-line
drawing. -/
theorem add_straight_edge_contradicts_maximal {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hno_v : ∀ w : V, ν w ∉ openSegment ℝ (ν u) (ν v))
    (hno_e : ∀ a b : V, G.Adj a b →
      Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν a) (ν b))) :
    False := by
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  have hν_ne : ν u ≠ ν v := hν_inj.ne huv
  have hseg_inj : Function.Injective (_root_.Path.segment (ν u) (ν v)) := by
    intro t₁ t₂ heq
    simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at heq
    have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • (ν v - ν u) = 0 := by
      have h0 : (1 - (t₁ : ℝ)) • ν u + (t₁ : ℝ) • ν v -
          ((1 - (t₂ : ℝ)) • ν u + (t₂ : ℝ) • ν v) = 0 := sub_eq_zero.mpr heq
      calc ((t₁ : ℝ) - (t₂ : ℝ)) • (ν v - ν u)
          = (1 - (t₁ : ℝ)) • ν u + (t₁ : ℝ) • ν v -
              ((1 - (t₂ : ℝ)) • ν u + (t₂ : ℝ) • ν v) := by module
        _ = 0 := h0
    have ht : (t₁ : ℝ) = (t₂ : ℝ) := by
      rcases smul_eq_zero.mp hdiff with h | h
      · linarith
      · exact absurd (sub_eq_zero.mp h).symm hν_ne
    exact Subtype.ext ht
  refine add_path_contradicts_maximal hmax hE huv hnadj (_root_.Path.segment (ν u) (ν v))
    hseg_inj ?_
  rw [SimpleGraph.segment_image_Ioo_eq_openSegment, Set.disjoint_left]
  intro z hz hmem
  rw [SimpleGraph.mem_planarDrawingSet_iff] at hmem
  rcases hmem with ⟨w, rfl⟩ | ⟨a, b, hab, hz_ab⟩
  · exact hno_v w hz
  · rw [_root_.Path.range_segment] at hz_ab
    by_cases hza : z = ν a
    · exact hno_v a (hza ▸ hz)
    · by_cases hzb : z = ν b
      · exact hno_v b (hzb ▸ hz)
      · have hz_open : z ∈ openSegment ℝ (ν a) (ν b) := by
          rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
          refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hzb ?_,
            lt_of_le_of_ne hs fun h0 ↦ hza ?_, hrs, rfl⟩
          · rw [← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
          · rw [← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
        exact Set.disjoint_left.mp (hno_e a b hab) hz hz_open

/-! ### 4. Outer Triangle of a Maximal Planar Straight-Line Drawing -/

/-- If `K = convexHull ℝ S` is compact and `o ∈ interior K`, `z ∈ frontier K`, then the open outer
ray `{o + t • (z - o) | 1 < t}` is disjoint from `K`. -/
theorem outer_ray_disjoint_convex {K : Set ℂ} (hcv : Convex ℝ K)
    {o z : ℂ} (ho : o ∈ interior K) (hz : z ∈ frontier K) {t : ℝ} (ht : 1 < t) :
    o + t • (z - o) ∉ K := by
  intro hmem
  have hz_int : z ∈ interior K := by
    have hcomb : z = (1 - 1 / t) • o + (1 / t) • (o + t • (z - o)) := by
      have ht0 : t ≠ 0 := by linarith
      have h1 : (1 / t) * t = 1 := one_div_mul_cancel ht0
      calc z = o + (1 : ℝ) • (z - o) := by simp
        _ = o + ((1 / t) * t) • (z - o) := by rw [h1]
        _ = (1 - 1 / t) • o + (1 / t) • (o + t • (z - o)) := by
            rw [smul_add, smul_smul]; module
    -- Convex combination of `o ∈ interior K` (with weight `1 - 1/t > 0`) and a point in `K` lies
    -- in `interior K`!
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(1 - 1 / t) * δ, mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr ht)) hδ_pos, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set w : ℂ := o + ((1 - 1 / t)⁻¹ : ℝ) • (y - z)
    have hw_mem : w ∈ K := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hpos1 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (by linarith)).mpr ht)
      simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos1]
      rw [inv_mul_lt_iff₀ hpos1]; linarith
    have hy_eq : y = (1 - 1 / t) • w + (1 / t) • (o + t • (z - o)) := by
      have hne : 1 - 1 / t ≠ 0 := (sub_pos.mpr ((div_lt_one (by linarith)).mpr ht)).ne'
      calc y = z + (y - z) := by abel
        _ = (1 - 1 / t) • o + (1 / t) • (o + t • (z - o)) +
              ((1 - 1 / t) * (1 - 1 / t)⁻¹) • (y - z) := by
            rw [mul_inv_cancel₀ hne, one_smul, ← hcomb]
        _ = (1 - 1 / t) • w + (1 / t) • (o + t • (z - o)) := by
            dsimp only [w]; rw [smul_add, smul_smul]; module
    rw [hy_eq]
    exact hcv hw_mem hmem (sub_nonneg.mpr ((div_le_one (by linarith)).mpr ht.le))
      (by positivity) (by ring)
  exact hz.2 hz_int

/-- Given a compact convex set `K ⊆ ℂ`, an interior point `o ∈ interior K`, and two distinct
boundary points `z₁, z₂ ∈ frontier K`, there exists an injective continuous path from `z₁` to `z₂`
whose open interior `γ '' Ioo 0 1` is disjoint from `K`. -/
theorem exists_outer_path_avoiding_convex {K : Set ℂ}
    (hcv : Convex ℝ K) (hcomp : IsCompact K)
    {o z₁ z₂ : ℂ} (ho : o ∈ interior K) (hz₁ : z₁ ∈ frontier K) (hz₂ : z₂ ∈ frontier K)
    (hne : z₁ ≠ z₂) :
    ∃ γ : _root_.Path z₁ z₂, Function.Injective γ ∧
      Disjoint (γ '' Set.Ioo (0 : unitInterval) 1) K := by
  have hz₁_ne : z₁ ≠ o := fun h ↦ hz₁.2 (h ▸ ho)
  have hz₂_ne : z₂ ≠ o := fun h ↦ hz₂.2 (h ▸ ho)
  have hr1_pos : 0 < ‖z₁ - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne)
  have hr2_pos : 0 < ‖z₂ - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₂_ne)
  -- Distinct boundary points lie on distinct rays from `o` (`arg (z₁ - o) ≠ arg (z₂ - o)`)!
  have harg_ne : (z₁ - o).arg ≠ (z₂ - o).arg := by
    intro harg
    have hunit : (‖z₁ - o‖⁻¹ : ℝ) • (z₁ - o) = (‖z₂ - o‖⁻¹ : ℝ) • (z₂ - o) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (z₁ - o)
      have h2 := Complex.norm_mul_exp_arg_mul_I (z₂ - o)
      have h1' : Complex.exp (((z₁ - o).arg : ℂ) * Complex.I) =
          (‖z₁ - o‖⁻¹ : ℝ) • (z₁ - o) := by
        rw [Complex.real_smul]
        conv_rhs => arg 2; rw [← h1]
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr1_pos.ne',
          Complex.ofReal_one, one_mul]
      have h2' : Complex.exp (((z₂ - o).arg : ℂ) * Complex.I) =
          (‖z₂ - o‖⁻¹ : ℝ) • (z₂ - o) := by
        rw [Complex.real_smul]
        conv_rhs => arg 2; rw [← h2]
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr2_pos.ne',
          Complex.ofReal_one, one_mul]
      rw [← h1', ← h2', harg]
    rcases lt_trichotomy ‖z₁ - o‖ ‖z₂ - o‖ with hlt | heq | hgt
    · have hz2_eq : z₂ = o + (‖z₂ - o‖ / ‖z₁ - o‖) • (z₁ - o) := by
        have h := congrArg (fun w : ℂ ↦ (‖z₂ - o‖ : ℝ) • w) hunit
        simp only [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul] at h
        rw [← div_eq_mul_inv] at h
        calc z₂ = o + (z₂ - o) := by abel
          _ = o + (‖z₂ - o‖ / ‖z₁ - o‖) • (z₁ - o) := by rw [h]
      exact outer_ray_disjoint_convex hcv ho hz₁ ((one_lt_div hr1_pos).mpr hlt)
        (hz2_eq ▸ hcomp.isClosed.closure_eq ▸ hz₂.1)
    · apply hne
      have h := congrArg (fun w : ℂ ↦ (‖z₁ - o‖ : ℝ) • w) hunit
      rw [smul_smul, smul_smul, heq, mul_inv_cancel₀ hr2_pos.ne', one_smul, one_smul] at h
      linear_combination h
    · have hz1_eq : z₁ = o + (‖z₁ - o‖ / ‖z₂ - o‖) • (z₂ - o) := by
        have h := congrArg (fun w : ℂ ↦ (‖z₁ - o‖ : ℝ) • w) hunit
        simp only [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul] at h
        rw [← div_eq_mul_inv] at h
        calc z₁ = o + (z₁ - o) := by abel
          _ = o + (‖z₁ - o‖ / ‖z₂ - o‖) • (z₂ - o) := by rw [← h]
      exact outer_ray_disjoint_convex hcv ho hz₂ ((one_lt_div hr2_pos).mpr hgt)
        (hz1_eq ▸ hcomp.isClosed.closure_eq ▸ hz₁.1)
  -- Pick outer radius `R` strictly exceeding `‖x - o‖` for all `x ∈ K`!
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall o
  set R : ℝ := max R₀ (max ‖z₁ - o‖ ‖z₂ - o‖) + 1
  have hR_gt_K : ∀ x ∈ K, ‖x - o‖ < R := fun x hx ↦ by
    have h1 : ‖x - o‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hx
    have h2 : R₀ ≤ max R₀ (max ‖z₁ - o‖ ‖z₂ - o‖) := le_max_left _ _
    dsimp only [R]; linarith
  have hR_gt1 : ‖z₁ - o‖ < R := by
    have : ‖z₁ - o‖ ≤ max R₀ (max ‖z₁ - o‖ ‖z₂ - o‖) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [R]; linarith
  have hR_gt2 : ‖z₂ - o‖ < R := by
    have : ‖z₂ - o‖ ≤ max R₀ (max ‖z₁ - o‖ ‖z₂ - o‖) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp only [R]; linarith
  have hR_pos : 0 < R := hr1_pos.trans hR_gt1
  set α₁ := (z₁ - o).arg
  set α₂ := (z₂ - o).arg
  set p₁ : ℂ := o + (R : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)
  set p₂ : ℂ := o + (R : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)
  have hz1_polar : z₁ - o = (‖z₁ - o‖ : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (z₁ - o)).symm
  have hz2_polar : z₂ - o = (‖z₂ - o‖ : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (z₂ - o)).symm
  -- Build the 3 simple paths: `γ₁` (`z₁ → p₁`), `γ₂` (circular arc `p₁ → p₂`), `γ₃` (`p₂ → z₂`)!
  let γ₁ : _root_.Path z₁ p₁ := _root_.Path.segment z₁ p₁
  let γ₂ : _root_.Path p₁ p₂ :=
    { toFun := fun t ↦ o + (R : ℂ) * Complex.exp (((α₁ + (t : ℝ) * (α₂ - α₁) : ℝ) : ℂ) * Complex.I)
      continuous_toFun := by fun_prop
      source' := by simp [p₁]
      target' := by simp [p₂] }
  let γ₃ : _root_.Path p₂ z₂ := _root_.Path.segment p₂ z₂
  let γ : _root_.Path z₁ z₂ := (γ₁.trans γ₂).trans γ₃
  have hγ1_diff : ∀ t : unitInterval, γ₁ t - o =
      ((((1 - (t : ℝ)) * ‖z₁ - o‖ + (t : ℝ) * R : ℝ) : ℂ)) *
        Complex.exp ((α₁ : ℂ) * Complex.I) := fun t ↦ by
    simp only [γ₁, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, p₁]
    calc (1 - (t : ℝ)) • z₁ + (t : ℝ) • (o + (R : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)) - o
        = (1 - (t : ℝ)) • (z₁ - o) +
            (t : ℝ) • ((R : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)) := by module
      _ = ((((1 - (t : ℝ)) * ‖z₁ - o‖ + (t : ℝ) * R : ℝ) : ℂ)) *
            Complex.exp ((α₁ : ℂ) * Complex.I) := by
          conv_lhs => rw [hz1_polar]
          rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hγ3_diff : ∀ t : unitInterval, γ₃ t - o =
      ((((1 - (t : ℝ)) * R + (t : ℝ) * ‖z₂ - o‖ : ℝ) : ℂ)) *
        Complex.exp ((α₂ : ℂ) * Complex.I) := fun t ↦ by
    simp only [γ₃, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, p₂]
    calc (1 - (t : ℝ)) • (o + (R : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) + (t : ℝ) • z₂ - o
        = (1 - (t : ℝ)) • ((R : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) +
            (t : ℝ) • (z₂ - o) := by module
      _ = ((((1 - (t : ℝ)) * R + (t : ℝ) * ‖z₂ - o‖ : ℝ) : ℂ)) *
            Complex.exp ((α₂ : ℂ) * Complex.I) := by
          conv_lhs => rw [hz2_polar]
          rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hγ1_norm : ∀ t : unitInterval, ‖γ₁ t - o‖ = (1 - (t : ℝ)) * ‖z₁ - o‖ + (t : ℝ) * R :=
    fun t ↦ by
      rw [hγ1_diff t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by nlinarith [t.2.1, t.2.2, hr1_pos, hR_pos])]
  have hγ3_norm : ∀ t : unitInterval, ‖γ₃ t - o‖ = (1 - (t : ℝ)) * R + (t : ℝ) * ‖z₂ - o‖ :=
    fun t ↦ by
      rw [hγ3_diff t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by nlinarith [t.2.1, t.2.2, hr2_pos, hR_pos])]
  have hγ2_norm : ∀ t : unitInterval, ‖γ₂ t - o‖ = R := fun t ↦ by
    simp only [γ₂, Path.coe_mk_mk, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hα_lt : |α₂ - α₁| < 2 * π := by
    have h1 := Complex.neg_pi_lt_arg (z₁ - o)
    have h2 := Complex.arg_le_pi (z₁ - o)
    have h3 := Complex.neg_pi_lt_arg (z₂ - o)
    have h4 := Complex.arg_le_pi (z₂ - o)
    rw [abs_lt]; constructor <;> linarith
  have hγ2_inj : Function.Injective γ₂ := by
    intro t₁ t₂ heq
    simp only [γ₂, Path.coe_mk_mk, add_right_inj] at heq
    have hexp : Complex.exp (((α₁ + (t₁ : ℝ) * (α₂ - α₁) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((α₁ + (t₂ : ℝ) * (α₂ - α₁) : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne') heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have hre_k : (α₁ + (t₁ : ℝ) * (α₂ - α₁)) = (α₁ + (t₂ : ℝ) * (α₂ - α₁)) + k * (2 * π) := by
      have h := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero,
        sub_zero] at h
      linarith
    have hdiff_lt : |((t₁ : ℝ) - (t₂ : ℝ)) * (α₂ - α₁)| < 2 * π := by
      rw [abs_mul]
      have ht_le : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2],
        by linarith [t₁.2.2, t₂.2.1]⟩
      nlinarith [abs_nonneg (α₂ - α₁), Real.pi_pos]
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ) * (2 * π)| < 2 * π := by
        have : (k : ℝ) * (2 * π) = ((t₁ : ℝ) - (t₂ : ℝ)) * (α₂ - α₁) := by linarith
        rwa [this]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
      have h2 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have h3 : |k| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.mp h3
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hre_k
    have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by
      have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) * (α₂ - α₁) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h | h
      · linarith
      · exact absurd (sub_eq_zero.mp h).symm harg_ne
    exact Subtype.ext ht_eq
  have hγ1_inj : Function.Injective γ₁ := fun t₁ t₂ heq ↦ by
    have h := congrArg (fun z : ℂ ↦ ‖z - o‖) heq
    rw [hγ1_norm, hγ1_norm] at h
    exact Subtype.ext (by nlinarith [hR_gt1])
  have hγ3_inj : Function.Injective γ₃ := fun t₁ t₂ heq ↦ by
    have h := congrArg (fun z : ℂ ↦ ‖z - o‖) heq
    rw [hγ3_norm, hγ3_norm] at h
    exact Subtype.ext (by nlinarith [hR_gt2])
  -- Check disjointness of the 3 pieces (only shared endpoints `p₁` and `p₂`)!
  have h12_inter : ∀ t₁ t₂ : unitInterval, γ₁ t₁ = γ₂ t₂ → t₁ = 1 ∧ t₂ = 0 := by
    intro t₁ t₂ heq
    have hn := congrArg (fun z : ℂ ↦ ‖z - o‖) heq
    rw [hγ1_norm, hγ2_norm] at hn
    have ht1 : t₁ = 1 := Subtype.ext (by change (t₁ : ℝ) = 1; nlinarith [t₁.2.2, hR_gt1])
    subst ht1
    have h0 : γ₂ t₂ = γ₂ 0 := by rw [← heq]; simp [γ₁, γ₂, p₁]
    exact ⟨rfl, hγ2_inj h0⟩
  have h23_inter : ∀ t₂ t₃ : unitInterval, γ₂ t₂ = γ₃ t₃ → t₂ = 1 ∧ t₃ = 0 := by
    intro t₂ t₃ heq
    have hn := congrArg (fun z : ℂ ↦ ‖z - o‖) heq
    rw [hγ2_norm, hγ3_norm] at hn
    have ht3 : t₃ = 0 := Subtype.ext (by change (t₃ : ℝ) = 0; nlinarith [t₃.2.1, hR_gt2])
    subst ht3
    have h1 : γ₂ t₂ = γ₂ 1 := by rw [heq]; simp [γ₃, γ₂, p₂]
    exact ⟨hγ2_inj h1, rfl⟩
  have h13_disj : ∀ t₁ t₃ : unitInterval, γ₁ t₁ ≠ γ₃ t₃ := by
    intro t₁ t₃ heq
    have hpos1 : 0 < ((1 - (t₁ : ℝ)) * ‖z₁ - o‖ + (t₁ : ℝ) * R) / ‖z₁ - o‖ :=
      div_pos (by nlinarith [t₁.2.1, t₁.2.2, hr1_pos, hR_pos]) hr1_pos
    have hpos3 : 0 < ((1 - (t₃ : ℝ)) * R + (t₃ : ℝ) * ‖z₂ - o‖) / ‖z₂ - o‖ :=
      div_pos (by nlinarith [t₃.2.1, t₃.2.2, hr2_pos, hR_pos]) hr2_pos
    have h1 : γ₁ t₁ - o = ((((1 - (t₁ : ℝ)) * ‖z₁ - o‖ + (t₁ : ℝ) * R) / ‖z₁ - o‖ : ℝ) : ℂ) *
        (z₁ - o) := by
      rw [hγ1_diff t₁]
      conv_rhs => arg 2; rw [hz1_polar]
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr1_pos.ne']
    have h3 : γ₃ t₃ - o = ((((1 - (t₃ : ℝ)) * R + (t₃ : ℝ) * ‖z₂ - o‖) / ‖z₂ - o‖ : ℝ) : ℂ) *
        (z₂ - o) := by
      rw [hγ3_diff t₃]
      conv_rhs => arg 2; rw [hz2_polar]
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr2_pos.ne']
    have harg1 : (γ₁ t₁ - o).arg = α₁ := by rw [h1, Complex.arg_real_mul _ hpos1]
    have harg3 : (γ₃ t₃ - o).arg = α₂ := by rw [h3, Complex.arg_real_mul _ hpos3]
    exact harg_ne (by rw [← harg1, heq, harg3])
  -- Prove injectivity of `γ = (γ₁.trans γ₂).trans γ₃` via `Path.trans_apply`!
  have h12_inj : Function.Injective (γ₁.trans γ₂) := by
    intro s₁ s₂ heq
    rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at heq
    split_ifs at heq with hs1 hs2 hs2
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (hγ1_inj heq); dsimp at h; linarith)
    · obtain ⟨h1, h2⟩ := h12_inter _ _ heq
      have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
      dsimp at h1' h2'; exact Subtype.ext (by linarith)
    · obtain ⟨h1, h2⟩ := h12_inter _ _ heq.symm
      have h1' := congrArg Subtype.val h1; have h2' := congrArg Subtype.val h2
      dsimp at h1' h2'; exact Subtype.ext (by linarith)
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (hγ2_inj heq); dsimp at h; linarith)
  have hγ_inj : Function.Injective γ := by
    intro s₁ s₂ heq
    change ((γ₁.trans γ₂).trans γ₃) s₁ = ((γ₁.trans γ₂).trans γ₃) s₂ at heq
    rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at heq
    split_ifs at heq with hs1 hs2 hs2
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (h12_inj heq); dsimp at h; linarith)
    · rw [_root_.Path.trans_apply] at heq
      split_ifs at heq with ha
      · exact absurd heq (h13_disj _ _)
      · obtain ⟨h2, h3⟩ := h23_inter _ _ heq
        have h2' := congrArg Subtype.val h2; have h3' := congrArg Subtype.val h3
        dsimp at h2' h3'; exact Subtype.ext (by linarith)
    · rw [_root_.Path.trans_apply] at heq
      split_ifs at heq with ha
      · exact absurd heq.symm (h13_disj _ _)
      · obtain ⟨h2, h3⟩ := h23_inter _ _ heq.symm
        have h2' := congrArg Subtype.val h2; have h3' := congrArg Subtype.val h3
        dsimp at h2' h3'; exact Subtype.ext (by linarith)
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (hγ3_inj heq); dsimp at h; linarith)
  -- Check `γ '' Ioo 0 1` is disjoint from `K`:
  refine ⟨γ, hγ_inj, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ hxK
  have h1_out : ∀ s : unitInterval, 0 < (s : ℝ) → γ₁ s ∉ K := fun s hs ↦ by
    have hratio : 1 < ((1 - (s : ℝ)) * ‖z₁ - o‖ + (s : ℝ) * R) / ‖z₁ - o‖ := by
      rw [one_lt_div hr1_pos]; nlinarith
    have heq : γ₁ s = o + ((((1 - (s : ℝ)) * ‖z₁ - o‖ + (s : ℝ) * R) / ‖z₁ - o‖)) • (z₁ - o) := by
      calc γ₁ s = o + (γ₁ s - o) := by abel
        _ = o + ((((1 - (s : ℝ)) * ‖z₁ - o‖ + (s : ℝ) * R) / ‖z₁ - o‖)) • (z₁ - o) := by
            rw [hγ1_diff s, Complex.real_smul]
            conv_rhs => arg 2; arg 2; rw [hz1_polar]
            rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr1_pos.ne']
    rw [heq]; exact outer_ray_disjoint_convex hcv ho hz₁ hratio
  have h3_out : ∀ s : unitInterval, (s : ℝ) < 1 → γ₃ s ∉ K := fun s hs ↦ by
    have hratio : 1 < ((1 - (s : ℝ)) * R + (s : ℝ) * ‖z₂ - o‖) / ‖z₂ - o‖ := by
      rw [one_lt_div hr2_pos]; nlinarith
    have heq : γ₃ s = o + ((((1 - (s : ℝ)) * R + (s : ℝ) * ‖z₂ - o‖) / ‖z₂ - o‖)) • (z₂ - o) := by
      calc γ₃ s = o + (γ₃ s - o) := by abel
        _ = o + ((((1 - (s : ℝ)) * R + (s : ℝ) * ‖z₂ - o‖) / ‖z₂ - o‖)) • (z₂ - o) := by
            rw [hγ3_diff s, Complex.real_smul]
            conv_rhs => arg 2; arg 2; rw [hz2_polar]
            rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr2_pos.ne']
    rw [heq]; exact outer_ray_disjoint_convex hcv ho hz₂ hratio
  change ((γ₁.trans γ₂).trans γ₃) t ∈ K at hxK
  rw [_root_.Path.trans_apply] at hxK
  split_ifs at hxK with h1
  · rw [_root_.Path.trans_apply] at hxK
    split_ifs at hxK with h2
    · exact h1_out _ (by change (0 : ℝ) < 2 * (2 * (t : ℝ)); linarith [show (0 : ℝ) < t from ht0])
        hxK
    · have := hR_gt_K _ hxK; rw [hγ2_norm] at this; linarith
  · exact h3_out _ (by change 2 * (t : ℝ) - 1 < 1; linarith [show (t : ℝ) < 1 from ht1]) hxK

/-- In a maximal planar straight-line drawing (`n ≥ 3`), the vertices cannot all be collinear. -/
theorem exists_noncollinear_of_maximal_planar {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) :
    ∃ a b c : V, SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hcard : 3 ≤ Fintype.card V := by
    have := (SimpleGraph.isMaximalPlanarGraph_iff.mp hmax).1
    rwa [Nat.card_eq_fintype_card] at this
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  by_contra hcol; push Not at hcol
  -- Pick `v₀ ≠ v₁`; every `ν w` lies on the line `ν v₀ + t • (ν v₁ - ν v₀)`!
  obtain ⟨v₀, v₁, hv01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  set dir : ℂ := ν v₁ - ν v₀
  have hdir_ne : dir ≠ 0 := sub_ne_zero.mpr (hν_inj.ne hv01.symm)
  let coord : V → ℝ := fun w ↦
    ((ν w - ν v₀).re * dir.re + (ν w - ν v₀).im * dir.im) / Complex.normSq dir
  have hline : ∀ w : V, ν w = ν v₀ + (coord w) • dir := fun w ↦ by
    obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hdir_ne).mp (hcol v₀ v₁ w)
    have ht_eq : coord w = t := by
      simp only [coord, ht, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      rw [show t * dir.re * dir.re + t * dir.im * dir.im = t * Complex.normSq dir by
        rw [Complex.normSq_apply]; ring]
      exact mul_div_cancel_right₀ t (Complex.normSq_pos.mpr hdir_ne).ne'
    rw [ht_eq]; calc ν w = ν v₀ + (ν w - ν v₀) := by abel
      _ = ν v₀ + t • dir := by rw [ht]
  have hcoord_inj : Function.Injective coord := fun w₁ w₂ h ↦
    hν_inj (by rw [hline w₁, hline w₂, h])
  obtain ⟨u, -, hu_min⟩ := Finset.univ.exists_min_image coord
    (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  obtain ⟨v, -, hv_max⟩ := Finset.univ.exists_max_image coord
    (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have huv : u ≠ v := fun h ↦ by
    have hlt : 1 < Fintype.card V := by omega
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hlt u
    have h1 := hu_min w (Finset.mem_univ w)
    have h2 := hv_max w (Finset.mem_univ w)
    rw [← h] at h2
    exact hw (hcoord_inj (le_antisymm h2 h1))
  obtain ⟨m, hm_ne⟩ : ∃ m : V, m ≠ u ∧ m ≠ v := by
    have hcard_er : 0 < ((Finset.univ.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard_er
    exact ⟨m, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm), Finset.ne_of_mem_erase hm⟩
  have hm_lt : coord u < coord m ∧ coord m < coord v :=
    ⟨lt_of_le_of_ne (hu_min m (Finset.mem_univ m)) (hcoord_inj.ne hm_ne.1.symm),
     lt_of_le_of_ne (hv_max m (Finset.mem_univ m)) (hcoord_inj.ne hm_ne.2)⟩
  have hnadj : ¬ G.Adj u v := fun hadj ↦ by
    have hm_open : ν m ∈ openSegment ℝ (ν u) (ν v) := by
      set t := (coord m - coord u) / (coord v - coord u)
      have hden : 0 < coord v - coord u := by linarith
      refine ⟨1 - t, t, sub_pos.mpr ((div_lt_one hden).mpr (by linarith)),
        div_pos (by linarith) hden, by ring, ?_⟩
      rw [hline u, hline v, hline m]
      have hlin : (1 - t) * coord u + t * coord v = coord m := by
        dsimp only [t]; field_simp [hden.ne']; ring
      calc (1 - t) • (ν v₀ + coord u • dir) + t • (ν v₀ + coord v • dir)
          = (1 - t + t) • ν v₀ + ((1 - t) * coord u + t * coord v) • dir := by module
        _ = ν v₀ + coord m • dir := by rw [hlin]; simp
    have := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hadj m
    rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at this
    exact this hm_open
  -- Route a 2-segment path `ν u → q → ν v` with `q = ν u + Complex.I * dir` (strictly off the
  -- line!)
  set q : ℂ := ν u + Complex.I * dir
  have hcr_q : ∀ w : V, SimpleGraph.cross2D dir (ν w - ν v₀) = 0 := fun w ↦ by
    rw [hline w, add_sub_cancel_left, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self,
      mul_zero]
  have hcr_D : ∀ z ∈ SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)),
      SimpleGraph.cross2D dir (z - ν v₀) = 0 := by
    intro z hz
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨w, rfl⟩ | ⟨a, b, _, hz_ab⟩
    · exact hcr_q w
    · rw [_root_.Path.range_segment] at hz_ab
      rcases hz_ab with ⟨r, s, _, _, hrs, rfl⟩
      have hdiff : r • ν a + s • ν b - ν v₀ = r • (ν a - ν v₀) + s • (ν b - ν v₀) := by
        calc r • ν a + s • ν b - ν v₀ = r • ν a + s • ν b - (r + s) • ν v₀ := by rw [hrs, one_smul]
          _ = r • (ν a - ν v₀) + s • (ν b - ν v₀) := by module
      rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, hcr_q a, hcr_q b, mul_zero, mul_zero, add_zero]
  have hcr_pos : 0 < SimpleGraph.cross2D dir (q - ν v₀) := by
    have hdiff : q - ν v₀ = (ν u - ν v₀) + Complex.I * dir := by dsimp only [q]; abel
    rw [hdiff, SimpleGraph.cross2D_add_right, hcr_q u, zero_add,
      SimpleGraph.cross2D_I_mul_right]
    exact Complex.normSq_pos.mpr hdir_ne
  let γ := (_root_.Path.segment (ν u) q).trans (_root_.Path.segment q (ν v))
  have hγ_inj : Function.Injective γ := by
    have hcr_uvq : SimpleGraph.cross2D (ν v - ν u) (q - ν u) ≠ 0 := by
      have h1 : ν v - ν u = (coord v - coord u) • dir := by rw [hline v, hline u]; module
      have h2 : q - ν u = Complex.I * dir := by dsimp only [q]; abel
      rw [h1, h2, SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_I_mul_right]
      exact mul_ne_zero (by linarith) (Complex.normSq_pos.mpr hdir_ne).ne'
    have hseg_inj : ∀ {x y : ℂ}, x ≠ y → Function.Injective (_root_.Path.segment x y) :=
      fun {x y} hxy t₁ t₂ heq ↦ by
        simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at heq
        have h : ((t₁ : ℝ) - (t₂ : ℝ)) • (y - x) = 0 := by
          have h0 : (1 - (t₁ : ℝ)) • x + (t₁ : ℝ) • y -
              ((1 - (t₂ : ℝ)) • x + (t₂ : ℝ) • y) = 0 := sub_eq_zero.mpr heq
          calc ((t₁ : ℝ) - (t₂ : ℝ)) • (y - x)
              = (1 - (t₁ : ℝ)) • x + (t₁ : ℝ) • y -
                  ((1 - (t₂ : ℝ)) • x + (t₂ : ℝ) • y) := by module
            _ = 0 := h0
        exact Subtype.ext (by
          rcases smul_eq_zero.mp h with h0 | h0
          · linarith
          · exact absurd (sub_eq_zero.mp h0).symm hxy)
    have hne_uq : ν u ≠ q := fun h ↦ hcr_uvq (by rw [← h, sub_self, SimpleGraph.cross2D_zero_right])
    have hne_qv : q ≠ ν v := fun h ↦ hcr_uvq (by
      rw [h, SimpleGraph.cross2D_self])
    intro s₁ s₂ heq
    rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at heq
    split_ifs at heq with hs1 hs2 hs2
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (hseg_inj hne_uq heq); dsimp at h; linarith)
    · -- `seg (ν u) q` meets `seg q (ν v)` ONLY at `q`!
      simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at heq
      have hcr1 := congrArg (fun z ↦ SimpleGraph.cross2D (q - ν u) (z - ν u)) heq
      have hL : SimpleGraph.cross2D (q - ν u)
          ((1 - (2 * (s₁ : ℝ))) • ν u + (2 * (s₁ : ℝ)) • q - ν u) = 0 := by
        have h : (1 - 2 * (s₁ : ℝ)) • ν u + (2 * (s₁ : ℝ)) • q - ν u =
            (2 * (s₁ : ℝ)) • (q - ν u) := by module
        rw [h, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
      have hR : SimpleGraph.cross2D (q - ν u)
          ((1 - (2 * (s₂ : ℝ) - 1)) • q + (2 * (s₂ : ℝ) - 1) • ν v - ν u) =
          -(2 * (s₂ : ℝ) - 1) * SimpleGraph.cross2D (ν v - ν u) (q - ν u) := by
        have h : (1 - (2 * (s₂ : ℝ) - 1)) • q + (2 * (s₂ : ℝ) - 1) • ν v - ν u =
            (1 - (2 * (s₂ : ℝ) - 1)) • (q - ν u) + (2 * (s₂ : ℝ) - 1) • (ν v - ν u) := by module
        rw [h, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_self, mul_zero, zero_add, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_skew (q - ν u)]
        ring
      have hs2_half : 2 * (s₂ : ℝ) - 1 = 0 := by
        have h0 : -(2 * (s₂ : ℝ) - 1) * SimpleGraph.cross2D (ν v - ν u) (q - ν u) = 0 := by
          linarith [hcr1, hL, hR]
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd h hcr_uvq
      have hs1_half : 2 * (s₁ : ℝ) = 1 := by
        have hq_eq : (1 - 2 * (s₁ : ℝ)) • ν u + (2 * (s₁ : ℝ)) • q = q := by
          simpa [hs2_half] using heq
        have h : (1 - 2 * (s₁ : ℝ)) • (ν u - q) = 0 := by
          have h0 : (1 - 2 * (s₁ : ℝ)) • ν u + (2 * (s₁ : ℝ)) • q - q = 0 := sub_eq_zero.mpr hq_eq
          calc (1 - 2 * (s₁ : ℝ)) • (ν u - q)
              = (1 - 2 * (s₁ : ℝ)) • ν u + (2 * (s₁ : ℝ)) • q - q := by module
            _ = 0 := h0
        rcases smul_eq_zero.mp h with h0 | h0
        · linarith
        · exact absurd (sub_eq_zero.mp h0) hne_uq
      exact Subtype.ext (by linarith)
    · simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at heq
      have hcr1 := congrArg (fun z ↦ SimpleGraph.cross2D (q - ν u) (z - ν u)) heq
      have hR : SimpleGraph.cross2D (q - ν u)
          ((1 - (2 * (s₂ : ℝ))) • ν u + (2 * (s₂ : ℝ)) • q - ν u) = 0 := by
        have h : (1 - 2 * (s₂ : ℝ)) • ν u + (2 * (s₂ : ℝ)) • q - ν u =
            (2 * (s₂ : ℝ)) • (q - ν u) := by module
        rw [h, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
      have hL : SimpleGraph.cross2D (q - ν u)
          ((1 - (2 * (s₁ : ℝ) - 1)) • q + (2 * (s₁ : ℝ) - 1) • ν v - ν u) =
          -(2 * (s₁ : ℝ) - 1) * SimpleGraph.cross2D (ν v - ν u) (q - ν u) := by
        have h : (1 - (2 * (s₁ : ℝ) - 1)) • q + (2 * (s₁ : ℝ) - 1) • ν v - ν u =
            (1 - (2 * (s₁ : ℝ) - 1)) • (q - ν u) + (2 * (s₁ : ℝ) - 1) • (ν v - ν u) := by module
        rw [h, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_self, mul_zero, zero_add, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_skew (q - ν u)]
        ring
      have hs1_half : 2 * (s₁ : ℝ) - 1 = 0 := by
        have h0 : -(2 * (s₁ : ℝ) - 1) * SimpleGraph.cross2D (ν v - ν u) (q - ν u) = 0 := by
          linarith [hcr1, hL, hR]
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd h hcr_uvq
      have hs2_half : 2 * (s₂ : ℝ) = 1 := by
        have hq_eq : (1 - 2 * (s₂ : ℝ)) • ν u + (2 * (s₂ : ℝ)) • q = q := by
          simpa [hs1_half] using heq.symm
        have h : (1 - 2 * (s₂ : ℝ)) • (ν u - q) = 0 := by
          have h0 : (1 - 2 * (s₂ : ℝ)) • ν u + (2 * (s₂ : ℝ)) • q - q = 0 := sub_eq_zero.mpr hq_eq
          calc (1 - 2 * (s₂ : ℝ)) • (ν u - q)
              = (1 - 2 * (s₂ : ℝ)) • ν u + (2 * (s₂ : ℝ)) • q - q := by module
            _ = 0 := h0
        rcases smul_eq_zero.mp h with h0 | h0
        · linarith
        · exact absurd (sub_eq_zero.mp h0) hne_uq
      exact Subtype.ext (by linarith)
    · exact Subtype.ext (by
        have h := congrArg Subtype.val (hseg_inj hne_qv heq); dsimp at h; linarith)
  refine add_path_contradicts_maximal hmax hE huv hnadj γ hγ_inj (Set.disjoint_left.mpr ?_)
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ hzD
  have hzero := hcr_D _ hzD
  rw [_root_.Path.trans_apply] at hzero
  split_ifs at hzero with h1
  · simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at hzero
    have hdiff : (1 - 2 * (t : ℝ)) • ν u + (2 * (t : ℝ)) • q - ν v₀ =
        (1 - 2 * (t : ℝ)) • (ν u - ν v₀) + (2 * (t : ℝ)) • (q - ν v₀) := by module
    rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
      SimpleGraph.cross2D_smul_right, hcr_q u, mul_zero, zero_add] at hzero
    have : 0 < 2 * (t : ℝ) := by linarith [show (0 : ℝ) < t from ht0]
    nlinarith
  · simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at hzero
    have hdiff : (1 - (2 * (t : ℝ) - 1)) • q + (2 * (t : ℝ) - 1) • ν v - ν v₀ =
        (1 - (2 * (t : ℝ) - 1)) • (q - ν v₀) + (2 * (t : ℝ) - 1) • (ν v - ν v₀) := by module
    rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
      SimpleGraph.cross2D_smul_right, hcr_q v, mul_zero, add_zero] at hzero
    have : 0 < 1 - (2 * (t : ℝ) - 1) := by linarith [show (t : ℝ) < 1 from ht1]
    nlinarith


end Papers.arxiv_2108_07441
