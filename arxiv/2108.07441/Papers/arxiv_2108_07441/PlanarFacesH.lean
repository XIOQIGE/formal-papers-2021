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

public import Papers.arxiv_2108_07441.PlanarFaceCorner

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.PathConnected
import Papers.arxiv_2108_07441.HyperbolicIncircle

/-!
# Bounded Triangular Faces of Maximal Planar Hyperbolic Drawings

This module proves that every bounded face of a maximal planar straight-line drawing is an open
triangle of `G` (`bounded_face_eq_openTriangle`), and combines Euler's formula with the outer
triangle theorem to obtain `2n - 5` pairwise interior-disjoint bounded triangular faces inside
the outer triangle (`exists_disjoint_face_triangles_of_maximal_planar`).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

private abbrev baryS1 (p₀ p₁ p₂ z : ℂ) : ℝ :=
  SimpleGraph.cross2D (z - p₀) (p₂ - p₀) / SimpleGraph.cross2D (p₁ - p₀) (p₂ - p₀)

private abbrev baryS2 (p₀ p₁ p₂ z : ℂ) : ℝ :=
  SimpleGraph.cross2D (p₁ - p₀) (z - p₀) / SimpleGraph.cross2D (p₁ - p₀) (p₂ - p₀)

private theorem corner_barycentric_props {p₀ p₁ p₂ : ℂ}
    (hcr : 0 < SimpleGraph.cross2D (p₁ - p₀) (p₂ - p₀))
    (s₁ s₂ : ℂ → ℝ)
    (hs1 : s₁ = baryS1 p₀ p₁ p₂) (hs2 : s₂ = baryS2 p₀ p₁ p₂) :
    s₁ p₀ = 0 ∧ s₂ p₀ = 0 ∧ s₁ p₁ = 1 ∧ s₂ p₁ = 0 ∧ s₁ p₂ = 0 ∧ s₂ p₂ = 1 ∧
      (∀ z : ℂ, z - p₀ = s₁ z • (p₁ - p₀) + s₂ z • (p₂ - p₀)) ∧
      (∀ (z₁ z₂ : ℂ) (r t : ℝ), r + t = 1 →
        s₁ (r • z₁ + t • z₂) = r * s₁ z₁ + t * s₁ z₂ ∧
        s₂ (r • z₁ + t • z₂) = r * s₂ z₁ + t * s₂ z₂) := by
  subst hs1; subst hs2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [baryS1]; rw [sub_self, SimpleGraph.cross2D_zero_left, zero_div]
  · dsimp only [baryS2]; rw [sub_self, SimpleGraph.cross2D_zero_right, zero_div]
  · dsimp only [baryS1]; exact div_self hcr.ne'
  · dsimp only [baryS2]; rw [SimpleGraph.cross2D_self, zero_div]
  · dsimp only [baryS1]; rw [SimpleGraph.cross2D_self, zero_div]
  · dsimp only [baryS2]; exact div_self hcr.ne'
  · exact fun z ↦ SimpleGraph.cross2D_linear_comb hcr.ne'
  · intro z₁ z₂ r t hrt
    have hd : r • z₁ + t • z₂ - p₀ = r • (z₁ - p₀) + t • (z₂ - p₀) := by
      calc r • z₁ + t • z₂ - p₀ = r • z₁ + t • z₂ - (r + t) • p₀ := by rw [hrt, one_smul]
        _ = r • (z₁ - p₀) + t • (z₂ - p₀) := by module
    constructor
    · dsimp only [baryS1]
      rw [hd, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
        SimpleGraph.cross2D_smul_left, add_div, mul_div_assoc, mul_div_assoc]
    · dsimp only [baryS2]
      rw [hd, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, add_div, mul_div_assoc, mul_div_assoc]

private theorem corner_segment_exit {V : Type*}
    {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    {v w₁ w₂ : V} (hw1_adj : G.Adj v w₁) (hw2_adj : G.Adj v w₂)
    (hcr_12 : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v))
    (hno_wedge : ∀ w : V, G.Adj v w →
      ¬ (0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w - ν v) ∧
         0 < SimpleGraph.cross2D (ν w - ν v) (ν w₂ - ν v)))
    {a b : V} {z : ℂ} {M : ℝ} (hab : G.Adj a b) (hM1 : M ≤ 1)
    (hz_ab : z ∈ openSegment ℝ (ν a) (ν b))
    (hs1z : 0 < SimpleGraph.cross2D (z - ν v) (ν w₂ - ν v) /
      SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v))
    (hs2z : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (z - ν v) /
      SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v))
    (hsumz : SimpleGraph.cross2D (z - ν v) (ν w₂ - ν v) /
      SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) +
      SimpleGraph.cross2D (ν w₁ - ν v) (z - ν v) /
      SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) < M) :
    ∃ x : V, x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧
      0 < SimpleGraph.cross2D (ν x - ν v) (ν w₂ - ν v) /
        SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) ∧
      0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν x - ν v) /
        SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) ∧
      SimpleGraph.cross2D (ν x - ν v) (ν w₂ - ν v) /
        SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) +
        SimpleGraph.cross2D (ν w₁ - ν v) (ν x - ν v) /
        SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) < M := by
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  set Δ : ℝ := SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v)
  let s₁ := baryS1 (ν v) (ν w₁) (ν w₂); let s₂ := baryS2 (ν v) (ν w₁) (ν w₂)
  obtain ⟨hs1_v, hs2_v, hs1_w1, hs2_w1, hs1_w2, hs2_w2, hcomb_bary, hs_aff⟩ :=
    corner_barycentric_props hcr_12 s₁ s₂ rfl rfl
  have hD_iff := SimpleGraph.isPlanarDrawing_iff.mp hE
  -- First rule out `a = v` or `b = v` (impossible because `v` has no neighbor in the open
  -- wedge!):
  have hav : a ≠ v := by
    rintro rfl
    rcases hz_ab with ⟨r, s, _, hs, hrs, rfl⟩
    have hdiff : r • ν a + s • ν b - ν a = s • (ν b - ν a) := by
      calc r • ν a + s • ν b - ν a = r • ν a + s • ν b - (r + s) • ν a := by rw [hrs, one_smul]
        _ = s • (ν b - ν a) := by module
    have h1 : 0 < SimpleGraph.cross2D (ν w₁ - ν a) (ν b - ν a) := by
      have heq : SimpleGraph.cross2D (ν w₁ - ν a) (r • ν a + s • ν b - ν a) / Δ =
          s * SimpleGraph.cross2D (ν w₁ - ν a) (ν b - ν a) / Δ := by
        rw [hdiff, SimpleGraph.cross2D_smul_right]
      rw [heq, div_pos_iff_of_pos_right hcr_12] at hs2z
      exact pos_of_mul_pos_right hs2z hs.le
    have h2 : 0 < SimpleGraph.cross2D (ν b - ν a) (ν w₂ - ν a) := by
      have heq : SimpleGraph.cross2D (r • ν a + s • ν b - ν a) (ν w₂ - ν a) / Δ =
          s * SimpleGraph.cross2D (ν b - ν a) (ν w₂ - ν a) / Δ := by
        rw [hdiff, SimpleGraph.cross2D_smul_left]
      rw [heq, div_pos_iff_of_pos_right hcr_12] at hs1z
      exact pos_of_mul_pos_right hs1z hs.le
    exact hno_wedge b hab ⟨h1, h2⟩
  have hbv : b ≠ v := by
    rintro rfl
    rcases hz_ab with ⟨r, s, hr, _, hrs, rfl⟩
    have hdiff : r • ν a + s • ν b - ν b = r • (ν a - ν b) := by
      calc r • ν a + s • ν b - ν b = r • ν a + s • ν b - (r + s) • ν b := by rw [hrs, one_smul]
        _ = r • (ν a - ν b) := by module
    have h1 : 0 < SimpleGraph.cross2D (ν w₁ - ν b) (ν a - ν b) := by
      have heq : SimpleGraph.cross2D (ν w₁ - ν b) (r • ν a + s • ν b - ν b) / Δ =
          r * SimpleGraph.cross2D (ν w₁ - ν b) (ν a - ν b) / Δ := by
        rw [hdiff, SimpleGraph.cross2D_smul_right]
      rw [heq, div_pos_iff_of_pos_right hcr_12] at hs2z
      exact pos_of_mul_pos_right hs2z hr.le
    have h2 : 0 < SimpleGraph.cross2D (ν a - ν b) (ν w₂ - ν b) := by
      have heq : SimpleGraph.cross2D (r • ν a + s • ν b - ν b) (ν w₂ - ν b) / Δ =
          r * SimpleGraph.cross2D (ν a - ν b) (ν w₂ - ν b) / Δ := by
        rw [hdiff, SimpleGraph.cross2D_smul_left]
      rw [heq, div_pos_iff_of_pos_right hcr_12] at hs1z
      exact pos_of_mul_pos_right hs1z hr.le
    exact hno_wedge a hab.symm ⟨h1, h2⟩
  -- Since `z ∈ openSegment (ν a) (ν b)` and `s₁ + s₂` is affine, one endpoint has `s₁ + s₂ < M`!
  have hend : (s₁ (ν a) + s₂ (ν a) < M) ∨ (s₁ (ν b) + s₂ (ν b) < M) := by
    rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
    obtain ⟨h1, h2⟩ := hs_aff (ν a) (ν b) r s hrs
    by_contra hnot; push Not at hnot
    have : M ≤ r * (s₁ (ν a) + s₂ (ν a)) + s * (s₁ (ν b) + s₂ (ν b)) := by nlinarith
    linarith
  -- Helper: if endpoint `x` (`∈ {a, b}`) has `s₁ (ν x) + s₂ (ν x) < M` and `G.Adj x y` with
  -- `z ∈ openSegment (ν x) (ν y)` (`x ≠ v, y ≠ v`), then `0 < s₁ (ν x)` and `0 < s₂ (ν x)`!
  have hstay : ∀ {x y : V}, G.Adj x y → x ≠ v → y ≠ v → z ∈ openSegment ℝ (ν x) (ν y) →
      s₁ (ν x) + s₂ (ν x) < M →
      x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧ 0 < s₁ (ν x) ∧ 0 < s₂ (ν x) ∧ s₁ (ν x) + s₂ (ν x) < M := by
    intro x y hxy hxv hyv hz_xy hsumx
    have hpos_both : 0 < s₁ (ν x) ∧ 0 < s₂ (ν x) := by
      by_contra hnot
      -- Explicit first exit `t* ∈ (0, 1]` along `u(t) = (1 - t) • z + t • ν x` where
      -- `s₁(u(t*)) = 0` or `s₂(u(t*)) = 0`!
      have hex_t : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
          0 ≤ s₁ ((1 - t) • z + t • ν x) ∧ 0 ≤ s₂ ((1 - t) • z + t • ν x) ∧
          (s₁ ((1 - t) • z + t • ν x) = 0 ∨ s₂ ((1 - t) • z + t • ν x) = 0) := by
        rcases not_and_or.mp hnot with h1 | h2
        · push Not at h1
          set t₁ := s₁ z / (s₁ z - s₁ (ν x))
          have ht1_pos : 0 < t₁ := div_pos hs1z (by linarith)
          have ht1_le1 : t₁ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hs1_t1 : s₁ ((1 - t₁) • z + t₁ • ν x) = 0 := by
            rw [(hs_aff z (ν x) (1 - t₁) t₁ (by ring)).1]
            dsimp only [t₁]; field_simp [(show s₁ z - s₁ (ν x) ≠ 0 by linarith)]; ring
          by_cases hs2_nn : 0 ≤ s₂ ((1 - t₁) • z + t₁ • ν x)
          · exact ⟨t₁, ht1_pos, ht1_le1, hs1_t1.ge, hs2_nn, Or.inl hs1_t1⟩
          · push Not at hs2_nn
            have h2_le : s₂ (ν x) < 0 := by
              rw [(hs_aff z (ν x) (1 - t₁) t₁ (by ring)).2] at hs2_nn; nlinarith
            set t₂ := s₂ z / (s₂ z - s₂ (ν x))
            have ht2_pos : 0 < t₂ := div_pos hs2z (by linarith)
            have ht2_lt : t₂ < t₁ := by
              rw [(hs_aff z (ν x) (1 - t₁) t₁ (by ring)).2] at hs2_nn
              dsimp only [t₂]; rw [div_lt_iff₀ (by linarith)]; linarith
            have hs2_t2 : s₂ ((1 - t₂) • z + t₂ • ν x) = 0 := by
              rw [(hs_aff z (ν x) (1 - t₂) t₂ (by ring)).2]
              dsimp only [t₂]; field_simp [(show s₂ z - s₂ (ν x) ≠ 0 by linarith)]; ring
            have hs1_t2 : 0 ≤ s₁ ((1 - t₂) • z + t₂ • ν x) := by
              rw [(hs_aff z (ν x) (1 - t₂) t₂ (by ring)).1]
              have hle' : t₂ * (s₁ z - s₁ (ν x)) ≤ s₁ z := by
                have hmul := mul_le_mul_of_nonneg_right ht2_lt.le (show 0 ≤
                  s₁ z - s₁ (ν x) by linarith)
                dsimp only [t₁] at hmul
                rwa [div_mul_cancel₀ _ (show s₁ z - s₁ (ν x) ≠ 0 by linarith)] at hmul
              linarith
            exact ⟨t₂, ht2_pos, ht2_lt.le.trans ht1_le1, hs1_t2, hs2_t2.ge, Or.inr hs2_t2⟩
        · push Not at h2
          set t₂ := s₂ z / (s₂ z - s₂ (ν x))
          have ht2_pos : 0 < t₂ := div_pos hs2z (by linarith)
          have ht2_le1 : t₂ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hs2_t2 : s₂ ((1 - t₂) • z + t₂ • ν x) = 0 := by
            rw [(hs_aff z (ν x) (1 - t₂) t₂ (by ring)).2]
            dsimp only [t₂]; field_simp [(show s₂ z - s₂ (ν x) ≠ 0 by linarith)]; ring
          by_cases hs1_nn : 0 ≤ s₁ ((1 - t₂) • z + t₂ • ν x)
          · exact ⟨t₂, ht2_pos, ht2_le1, hs1_nn, hs2_t2.ge, Or.inr hs2_t2⟩
          · push Not at hs1_nn
            have h1_le : s₁ (ν x) < 0 := by
              rw [(hs_aff z (ν x) (1 - t₂) t₂ (by ring)).1] at hs1_nn; nlinarith
            set t₁ := s₁ z / (s₁ z - s₁ (ν x))
            have ht1_pos : 0 < t₁ := div_pos hs1z (by linarith)
            have ht1_lt : t₁ < t₂ := by
              rw [(hs_aff z (ν x) (1 - t₂) t₂ (by ring)).1] at hs1_nn
              dsimp only [t₁]; rw [div_lt_iff₀ (by linarith)]; linarith
            have hs1_t1 : s₁ ((1 - t₁) • z + t₁ • ν x) = 0 := by
              rw [(hs_aff z (ν x) (1 - t₁) t₁ (by ring)).1]
              dsimp only [t₁]; field_simp [(show s₁ z - s₁ (ν x) ≠ 0 by linarith)]; ring
            have hs2_t1 : 0 ≤ s₂ ((1 - t₁) • z + t₁ • ν x) := by
              rw [(hs_aff z (ν x) (1 - t₁) t₁ (by ring)).2]
              have hle' : t₁ * (s₂ z - s₂ (ν x)) ≤ s₂ z := by
                have hmul := mul_le_mul_of_nonneg_right ht1_lt.le (show 0 ≤
                  s₂ z - s₂ (ν x) by linarith)
                dsimp only [t₂] at hmul
                rwa [div_mul_cancel₀ _ (show s₂ z - s₂ (ν x) ≠ 0 by linarith)] at hmul
              linarith
            exact ⟨t₁, ht1_pos, ht1_lt.le.trans ht2_le1, hs1_t1.ge, hs2_t1, Or.inl hs1_t1⟩
      rcases hex_t with ⟨t, ht_pos, ht_le1, hs1u, hs2u, hzero⟩
      set u_pt : ℂ := (1 - t) • z + t • ν x
      have hsum_u : s₁ u_pt + s₂ u_pt < 1 := by
        obtain ⟨h1, h2⟩ := hs_aff z (ν x) (1 - t) t (by ring)
        nlinarith
      -- Notice `u_pt ∈ segment (ν x) (ν y)` (and if `t < 1`, `u_pt ∈ openSegment (ν x) (ν y)`!)
      have hu_on_xy : (t = 1 ∧ u_pt = ν x) ∨ u_pt ∈ openSegment ℝ (ν x) (ν y) := by
        rcases eq_or_lt_of_le ht_le1 with rfl | ht_lt1
        · left; exact ⟨rfl, by simp [u_pt]⟩
        · right
          rcases hz_xy with ⟨r, s, hr, hs, hrs, rfl⟩
          refine ⟨(1 - t) * r + t, (1 - t) * s, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          dsimp only [u_pt]; module
      -- Case check on which boundary ray of `△(v, w₁, w₂)` `u_pt` hits!
      have hhit_side : ∀ {w : V}, G.Adj v w →
          (∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ u_pt = (1 - c) • ν v + c • ν w) → False := by
        rintro w hvw ⟨c, hc0, hc1, hu_eq⟩
        rcases eq_or_lt_of_le hc0 with rfl | hc_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hu_eq
          rcases hu_on_xy with ⟨_, hxv'⟩ | hu_open
          · exact hxv (hν_inj (hxv'.symm.trans hu_eq))
          · have h := hD_iff.2.2.2.1 hxy v
            rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hu_eq ▸ hu_open)
        · have hu_open_vw : u_pt ∈ openSegment ℝ (ν v) (ν w) :=
            ⟨1 - c, c, sub_pos.mpr hc1, hc_pos, by ring, hu_eq.symm⟩
          rcases hu_on_xy with ⟨_, hux⟩ | hu_open_xy
          · have h := hD_iff.2.2.2.1 hvw x
            rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h (hux ▸ hu_open_vw)
          · have hsym : s(x, y) ≠ s(v, w) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hxv rfl
              · exact hyv rfl
            have h := hD_iff.2.2.2.2 hxy hvw hsym
            rw [SimpleGraph.segment_image_Ioo_eq_openSegment,
              SimpleGraph.segment_image_Ioo_eq_openSegment] at h
            exact Set.disjoint_left.mp h hu_open_xy hu_open_vw
      rcases hzero with hs1_0 | hs2_0
      · refine hhit_side hw2_adj ⟨s₂ u_pt, hs2u, by linarith, ?_⟩
        have h := hcomb_bary u_pt
        rw [hs1_0, zero_smul, zero_add] at h
        calc u_pt = ν v + (u_pt - ν v) := by abel
          _ = ν v + s₂ u_pt • (ν w₂ - ν v) := by rw [h]
          _ = (1 - s₂ u_pt) • ν v + s₂ u_pt • ν w₂ := by module
      · refine hhit_side hw1_adj ⟨s₁ u_pt, hs1u, by linarith, ?_⟩
        have h := hcomb_bary u_pt
        rw [hs2_0, zero_smul, add_zero] at h
        calc u_pt = ν v + (u_pt - ν v) := by abel
          _ = ν v + s₁ u_pt • (ν w₁ - ν v) := by rw [h]
          _ = (1 - s₁ u_pt) • ν v + s₁ u_pt • ν w₁ := by module
    have hxw1 : x ≠ w₁ := fun h ↦ by rw [h, hs2_w1] at hpos_both; linarith [hpos_both.2]
    have hxw2 : x ≠ w₂ := fun h ↦ by rw [h, hs1_w2] at hpos_both; linarith [hpos_both.1]
    exact ⟨hxv, hxw1, hxw2, hpos_both.1, hpos_both.2, hsumx⟩
  rcases hend with ha | hb
  · exact ⟨a, hstay hab hav hbv hz_ab ha⟩
  · exact ⟨b, hstay hab.symm hbv hav (openSegment_symm ℝ (ν a) (ν b) ▸ hz_ab) hb⟩

private theorem corner_triangle_empty_verts {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    {v w₁ w₂ : V} (hw1_adj : G.Adj v w₁) (hw2_adj : G.Adj v w₂)
    (hcr_12 : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v))
    (hno_wedge : ∀ w : V, G.Adj v w →
      ¬ (0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w - ν v) ∧
         0 < SimpleGraph.cross2D (ν w - ν v) (ν w₂ - ν v))) :
    ∀ x : V, x ≠ v → x ≠ w₁ → x ≠ w₂ → ν x ∉ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  let s₁ := baryS1 (ν v) (ν w₁) (ν w₂); let s₂ := baryS2 (ν v) (ν w₁) (ν w₂)
  obtain ⟨hs1_v, hs2_v, hs1_w1, hs2_w1, hs1_w2, hs2_w2, hcomb_bary, hs_aff⟩ :=
    corner_barycentric_props hcr_12 s₁ s₂ rfl rfl
  have hexit : ∀ {a b : V} {z : ℂ} {M : ℝ}, G.Adj a b → M ≤ 1 →
      z ∈ openSegment ℝ (ν a) (ν b) →
      0 < s₁ z → 0 < s₂ z → s₁ z + s₂ z < M →
      ∃ x : V, x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧
        0 < s₁ (ν x) ∧ 0 < s₂ (ν x) ∧ s₁ (ν x) + s₂ (ν x) < M :=
    fun hab hM1 hz hs1 hs2 hsum ↦
      corner_segment_exit hE hw1_adj hw2_adj hcr_12 hno_wedge hab hM1 hz hs1 hs2 hsum
  set Tverts : Finset V := Finset.univ.filter (fun x ↦
    x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧ ν x ∈ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ))
  have hT_empty : Tverts = ∅ := by
    by_contra hne
    have hne' : Tverts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨x, hx_T, hx_min⟩ := Tverts.exists_min_image (fun y ↦ s₁ (ν y) + s₂ (ν y)) hne'
    have ⟨hxv, hxw1, hxw2, hx_cv⟩ := (Finset.mem_filter.mp hx_T).2
    -- Show `0 < s₁ (ν x)`, `0 < s₂ (ν x)`, `s₁ (ν x) + s₂ (ν x) ≤ 1`!
    have hx_bary : 0 < s₁ (ν x) ∧ 0 < s₂ (ν x) ∧ s₁ (ν x) + s₂ (ν x) ≤ 1 := by
      obtain ⟨r, a, b, hr, ha, hb, hrab, heq⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hx_cv
      have hd : ν x - ν v = a • (ν w₁ - ν v) + b • (ν w₂ - ν v) := by
        calc ν x - ν v = r • ν v + a • ν w₁ + b • ν w₂ - (r + a + b) • ν v := by
              rw [← heq, hrab, one_smul]
          _ = a • (ν w₁ - ν v) + b • (ν w₂ - ν v) := by module
      have hs1_eq : s₁ (ν x) = a := by
        dsimp only [s₁, baryS1]
        rw [hd, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
          SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero, add_zero,
          mul_div_cancel_right₀ a hcr_12.ne']
      have hs2_eq : s₂ (ν x) = b := by
        dsimp only [s₂, baryS2]
        rw [hd, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add,
          mul_div_cancel_right₀ b hcr_12.ne']
      have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ by
        rw [← ha0, zero_smul, add_zero] at heq
        have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ hxv (hν_inj (by
          rw [← heq, ← hb0, zero_smul, add_zero, show r = 1 by linarith, one_smul]))
        have hr_pos : 0 < r := lt_of_le_of_ne hr fun hr0 ↦ hxw2 (hν_inj (by
          rw [← heq, ← hr0, zero_smul, zero_add, show b = 1 by linarith, one_smul]))
        have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hw2_adj x
        rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h
        exact h ⟨r, b, hr_pos, hb_pos, by linarith, heq⟩
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
        rw [← hb0, zero_smul, add_zero] at heq
        have hr_pos : 0 < r := lt_of_le_of_ne hr fun hr0 ↦ hxw1 (hν_inj (by
          rw [← heq, ← hr0, zero_smul, zero_add, show a = 1 by linarith, one_smul]))
        have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hw1_adj x
        rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h
        exact h ⟨r, a, hr_pos, ha_pos, by linarith, heq⟩
      exact ⟨hs1_eq ▸ ha_pos, hs2_eq ▸ hb_pos, by linarith⟩
    have hnadj_vx : ¬ G.Adj v x := fun hadj ↦
      hno_wedge x hadj ⟨by
        have h := hx_bary.2.1; dsimp only [s₂] at h
        exact (div_pos_iff_of_pos_right hcr_12).mp h,
        by
        have h := hx_bary.1; dsimp only [s₁] at h
        exact (div_pos_iff_of_pos_right hcr_12).mp h⟩
    refine add_straight_edge_contradicts_maximal hmax hE hxv.symm hnadj_vx ?_ ?_
    · intro y hy
      rcases hy with ⟨r, t, hr, ht, hrt, heq⟩
      have hs1_y : s₁ (ν y) = t * s₁ (ν x) := by
        have h := (hs_aff (ν v) (ν x) r t hrt).1
        rw [heq, hs1_v, mul_zero, zero_add] at h; exact h
      have hs2_y : s₂ (ν y) = t * s₂ (ν x) := by
        have h := (hs_aff (ν v) (ν x) r t hrt).2
        rw [heq, hs2_v, mul_zero, zero_add] at h; exact h
      have hy_sum_lt : s₁ (ν y) + s₂ (ν y) < s₁ (ν x) + s₂ (ν x) := by
        rw [hs1_y, hs2_y]; nlinarith [hx_bary.1, hx_bary.2.1]
      have hy_T : y ∈ Tverts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_, ?_, ?_, ?_⟩
        · intro h; rw [h, hs1_v] at hs1_y; nlinarith [hx_bary.1]
        · intro h; rw [h, hs2_w1] at hs2_y; nlinarith [hx_bary.2.1]
        · intro h; rw [h, hs1_w2] at hs1_y; nlinarith [hx_bary.1]
        · rw [mem_convexHull_triple_iff]
          exact ⟨1 - s₁ (ν y) - s₂ (ν y), s₁ (ν y), s₂ (ν y), by linarith [hx_bary.2.2],
            by nlinarith [hx_bary.1], by nlinarith [hx_bary.2.1], by ring, by
            have := hcomb_bary (ν y)
            calc (1 - s₁ (ν y) - s₂ (ν y)) • ν v + s₁ (ν y) • ν w₁ + s₂ (ν y) • ν w₂
                = ν v + (s₁ (ν y) • (ν w₁ - ν v) + s₂ (ν y) • (ν w₂ - ν v)) := by module
              _ = ν v + (ν y - ν v) := by rw [← this]
              _ = ν y := by abel⟩
      linarith [hx_min y hy_T]
    · intro a b hab
      rw [Set.disjoint_left]
      rintro z hz_vx hz_ab
      rcases hz_vx with ⟨r, t, hr, ht, hrt, rfl⟩
      have hs1_z : s₁ (r • ν v + t • ν x) = t * s₁ (ν x) := by
        have h := (hs_aff (ν v) (ν x) r t hrt).1
        rw [hs1_v, mul_zero, zero_add] at h; exact h
      have hs2_z : s₂ (r • ν v + t • ν x) = t * s₂ (ν x) := by
        have h := (hs_aff (ν v) (ν x) r t hrt).2
        rw [hs2_v, mul_zero, zero_add] at h; exact h
      obtain ⟨y, hyv, hyw1, hyw2, hs1y, hs2y, hsumy⟩ := hexit hab hx_bary.2.2 hz_ab
        (hs1_z ▸ mul_pos ht hx_bary.1) (hs2_z ▸ mul_pos ht hx_bary.2.1)
        (by rw [hs1_z, hs2_z]; nlinarith [hx_bary.1, hx_bary.2.1])
      have hy_T : y ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, hyw1, hyw2, by
        rw [mem_convexHull_triple_iff]
        exact ⟨1 - s₁ (ν y) - s₂ (ν y), s₁ (ν y), s₂ (ν y), by linarith [hx_bary.2.2],
          hs1y.le, hs2y.le, by ring, by
          have := hcomb_bary (ν y)
          calc (1 - s₁ (ν y) - s₂ (ν y)) • ν v + s₁ (ν y) • ν w₁ + s₂ (ν y) • ν w₂
              = ν v + (s₁ (ν y) • (ν w₁ - ν v) + s₂ (ν y) • (ν w₂ - ν v)) := by module
            _ = ν v + (ν y - ν v) := by rw [← this]
            _ = ν y := by abel⟩⟩
      linarith [hx_min y hy_T]
  -- **Case 1**: NO vertex lies in `Tverts` -> NO edge meets `openTriangle (ν v) (ν w₁) (ν w₂)`,
  intro x hxv hxw1 hxw2 hx_cv
  have hx_T : x ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hxw1, hxw2, hx_cv⟩
  rw [hT_empty] at hx_T; exact Finset.notMem_empty x hx_T

private theorem corner_flanking_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    {v w₁ w₂ : V}
    (hcr_12 : 0 < SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v))
    (hT_none : ∀ x : V, x ≠ v → x ≠ w₁ → x ≠ w₂ →
      ν x ∉ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ))
    (hno_tri_edge : ∀ (a b : V), G.Adj a b →
      Disjoint (openSegment ℝ (ν a) (ν b)) (openTriangle (ν v) (ν w₁) (ν w₂))) :
    G.Adj w₁ w₂ := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  let s₁ := baryS1 (ν v) (ν w₁) (ν w₂); let s₂ := baryS2 (ν v) (ν w₁) (ν w₂)
  obtain ⟨hs1_v, hs2_v, hs1_w1, hs2_w1, hs1_w2, hs2_w2, hcomb_bary, hs_aff⟩ :=
    corner_barycentric_props hcr_12 s₁ s₂ rfl rfl
  set Tverts : Finset V := Finset.univ.filter (fun x ↦
    x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧ ν x ∈ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ))
  have hT_empty : Tverts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hx).2
    exact hT_none x h1 h2 h3 h4
  have hw1w2_ne : w₁ ≠ w₂ :=
    fun h ↦ hcr_12.ne' (by rw [h, SimpleGraph.cross2D_self])
  by_contra hnadj
  refine add_straight_edge_contradicts_maximal hmax hE hw1w2_ne hnadj ?_ ?_
  · intro y hy
    have hy_cv : ν y ∈ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ) :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (openSegment_subset_segment ℝ _ _ hy)
    have hyv : y ≠ v := fun h ↦ by
      rcases hy with ⟨r, s, hr, hs, hrs, heq⟩
      rw [h] at heq
      have hcr0 : SimpleGraph.cross2D (ν w₁ - ν v) (ν w₂ - ν v) = 0 := by
        have hd : ν w₂ - ν v = (-(r / s)) • (ν w₁ - ν v) := by
          have h1 : r • (ν w₁ - ν v) + s • (ν w₂ - ν v) = 0 := by
            calc r • (ν w₁ - ν v) + s • (ν w₂ - ν v)
                = r • ν w₁ + s • ν w₂ - (r + s) • ν v := by module
              _ = ν v - ν v := by rw [heq, hrs, one_smul]
              _ = 0 := sub_self _
          have h2 : s • (ν w₂ - ν v) = (-r) • (ν w₁ - ν v) := by
            calc s • (ν w₂ - ν v) =
              (r • (ν w₁ - ν v) + s • (ν w₂ - ν v)) + (-r) • (ν w₁ - ν v) := by module
              _ = (-r) • (ν w₁ - ν v) := by rw [h1, zero_add]
          have h3 := congrArg (fun z : ℂ ↦ s⁻¹ • z) h2
          simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h3
          rw [h3]; congr 1; ring
        rw [hd, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
      linarith
    have hyw1 : y ≠ w₁ := fun h ↦ by
      rcases hy with ⟨r, s, _, hs, hrs, heq⟩
      have : s • (ν w₂ - ν w₁) = 0 := by
        rw [h] at heq
        calc s • (ν w₂ - ν w₁) = r • ν w₁ + s • ν w₂ - (r + s) • ν w₁ := by module
          _ = ν w₁ - ν w₁ := by rw [heq, hrs, one_smul]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hw1w2_ne (hν_inj (sub_eq_zero.mp h0).symm)
    have hyw2 : y ≠ w₂ := fun h ↦ by
      rcases hy with ⟨r, s, hr, _, hrs, heq⟩
      have : r • (ν w₁ - ν w₂) = 0 := by
        rw [h] at heq
        calc r • (ν w₁ - ν w₂) = r • ν w₁ + s • ν w₂ - (r + s) • ν w₂ := by module
          _ = ν w₂ - ν w₂ := by rw [heq, hrs, one_smul]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith
      · exact hw1w2_ne (hν_inj (sub_eq_zero.mp h0))
    have hy_T : y ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, hyw1, hyw2, hy_cv⟩
    rw [hT_empty] at hy_T; exact Finset.notMem_empty y hy_T
  · intro a b hab
    rw [Set.disjoint_left]
    rintro z hz_12 hz_ab
    have hs1z : 0 < s₁ z ∧ 0 < s₂ z ∧ s₁ z + s₂ z = 1 := by
      rcases hz_12 with ⟨r, s, hr, hs, hrs, rfl⟩
      have h1 : s₁ (r • ν w₁ + s • ν w₂) = r := by
        have := (hs_aff (ν w₁) (ν w₂) r s hrs).1
        rw [hs1_w1, hs1_w2, mul_one, mul_zero, add_zero] at this; exact this
      have h2 : s₂ (r • ν w₁ + s • ν w₂) = s := by
        have := (hs_aff (ν w₁) (ν w₂) r s hrs).2
        rw [hs2_w1, hs2_w2, mul_zero, mul_one, zero_add] at this; exact this
      exact ⟨by rw [h1]; exact hr, by rw [h2]; exact hs, by rw [h1, h2]; exact hrs⟩
    -- If `s₁ (ν a) + s₂ (ν a) < 1` or `s₁ (ν b) + s₂ (ν b) < 1`, then a point on
    -- `openSegment z (ν a)` (or `openSegment z (ν b)`) close to `z` lies in `openTriangle`!
    have hnot_lt1 : ∀ {x y : V}, G.Adj x y → z ∈ openSegment ℝ (ν x) (ν y) →
        ¬ (s₁ (ν x) + s₂ (ν x) < 1) := by
      intro x y hxy hz_xy hlt1
      -- Pick tiny `δ > 0` so `(1 - δ) • z + δ • ν x` still has `s₁ > 0` and `s₂ > 0`!
      set δ : ℝ := min (1 / 2) (min (s₁ z / (2 * (|s₁ (ν x) - s₁ z| + 1)))
        (s₂ z / (2 * (|s₂ (ν x) - s₂ z| + 1))))
      have hδ_pos : 0 < δ := lt_min (by norm_num)
        (lt_min (div_pos hs1z.1 (by positivity)) (div_pos hs1z.2.1 (by positivity)))
      have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      set pt : ℂ := (1 - δ) • z + δ • ν x
      have hpt_ab : pt ∈ openSegment ℝ (ν x) (ν y) := by
        rcases hz_xy with ⟨r, s, hr, hs, hrs, rfl⟩
        refine ⟨(1 - δ) * r + δ, (1 - δ) * s, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        dsimp only [pt]; module
      have hpt_tri : pt ∈ openTriangle (ν v) (ν w₁) (ν w₂) := by
        rw [mem_openTriangle_iff_cross2D hcr_12.ne']
        obtain ⟨h1, h2⟩ := hs_aff z (ν x) (1 - δ) δ (by ring)
        have hd1 : δ * |s₁ (ν x) - s₁ z| ≤ s₁ z / 2 := by
          have hle1 : δ ≤ s₁ z / (2 * (|s₁ (ν x) - s₁ z| + 1)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hmul := mul_le_mul_of_nonneg_right hle1 (abs_nonneg (s₁ (ν x) - s₁ z))
          have hfrac : s₁ z / (2 * (|s₁ (ν x) - s₁ z| + 1)) * |s₁ (ν x) - s₁ z| ≤ s₁ z / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hs1z.1, abs_nonneg (s₁ (ν x) - s₁ z)]
          exact hmul.trans hfrac
        have hd2 : δ * |s₂ (ν x) - s₂ z| ≤ s₂ z / 2 := by
          have hle2 : δ ≤ s₂ z / (2 * (|s₂ (ν x) - s₂ z| + 1)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hmul := mul_le_mul_of_nonneg_right hle2 (abs_nonneg (s₂ (ν x) - s₂ z))
          have hfrac : s₂ z / (2 * (|s₂ (ν x) - s₂ z| + 1)) * |s₂ (ν x) - s₂ z| ≤ s₂ z / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hs1z.2.1, abs_nonneg (s₂ (ν x) - s₂ z)]
          exact hmul.trans hfrac
        have h1' : s₁ pt = s₁ z + δ * (s₁ (ν x) - s₁ z) := by rw [h1]; ring
        have h2' : s₂ pt = s₂ z + δ * (s₂ (ν x) - s₂ z) := by rw [h2]; ring
        have hlo1 : -(δ * |s₁ (ν x) - s₁ z|) ≤ δ * (s₁ (ν x) - s₁ z) := by
          have := neg_abs_le (s₁ (ν x) - s₁ z); nlinarith
        have hlo2 : -(δ * |s₂ (ν x) - s₂ z|) ≤ δ * (s₂ (ν x) - s₂ z) := by
          have := neg_abs_le (s₂ (ν x) - s₂ z); nlinarith
        exact ⟨by linarith [hs1z.1], by linarith [hs1z.2.1], by nlinarith [hs1z.2.2]⟩
      exact Set.disjoint_left.mp (hno_tri_edge x y hxy) hpt_ab hpt_tri
    have ha_ge1 : 1 ≤ s₁ (ν a) + s₂ (ν a) := not_lt.mp (hnot_lt1 hab hz_ab)
    have hb_ge1 : 1 ≤ s₁ (ν b) + s₂ (ν b) :=
      not_lt.mp (hnot_lt1 hab.symm (openSegment_symm ℝ (ν a) (ν b) ▸ hz_ab))
    -- Therefore `s₁ + s₂ = 1` at BOTH `ν a` and `ν b`, so `a, b, w₁, w₂` all lie on the 1D line
    -- `s₁ + s₂ = 1`, parameterized by `s₂` (`s₂(w₁) = 0, s₂(w₂) = 1`)!
    have hab_eq1 : s₁ (ν a) + s₂ (ν a) = 1 ∧ s₁ (ν b) + s₂ (ν b) = 1 := by
      rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
      obtain ⟨h1, h2⟩ := hs_aff (ν a) (ν b) r s hrs
      exact ⟨by nlinarith [hs1z.2.2], by nlinarith [hs1z.2.2]⟩
    -- On the 1D line `s₁ + s₂ = 1`, `s₂` is injective (since `s₁ = 1 - s₂`) and `s₂(z) ∈ (0, 1)`
    -- lies strictly between `s₂(ν a)` and `s₂(ν b)`!
    have hline_eq : ∀ w : V, s₁ (ν w) + s₂ (ν w) = 1 →
        ν w = (1 - s₂ (ν w)) • ν w₁ + s₂ (ν w) • ν w₂ := fun w hw1 ↦ by
      have h := hcomb_bary (ν w)
      have hs1w : s₁ (ν w) = 1 - s₂ (ν w) := by linarith
      rw [hs1w] at h
      calc ν w = ν v + (ν w - ν v) := by abel
        _ = ν v + ((1 - s₂ (ν w)) • (ν w₁ - ν v) + s₂ (ν w) • (ν w₂ - ν v)) := by rw [h]
        _ = (1 - s₂ (ν w)) • ν w₁ + s₂ (ν w) • ν w₂ := by module
    have hno_inner : ∀ w : V, s₁ (ν w) + s₂ (ν w) = 1 → ¬ (0 < s₂ (ν w) ∧ s₂ (ν w) < 1) := by
      rintro w hw1 ⟨h0, h1⟩
      have hw_T : w ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        fun h ↦ by rw [h, hs1_v, hs2_v] at hw1; linarith,
        fun h ↦ by rw [h, hs2_w1] at h0; linarith,
        fun h ↦ by rw [h, hs2_w2] at h1; linarith,
        by rw [mem_convexHull_triple_iff]
           exact ⟨0, 1 - s₂ (ν w), s₂ (ν w), le_rfl, by linarith, h0.le, by ring, by
             rw [zero_smul, zero_add]; exact (hline_eq w hw1).symm⟩⟩
      rw [hT_empty] at hw_T; exact Finset.notMem_empty w hw_T
    -- So `s₂ (ν a) ∉ (0, 1)` and `s₂ (ν b) ∉ (0, 1)`, while `s₂ z ∈ (0, 1)` is a strict convex
    -- combination of `s₂ (ν a)` and `s₂ (ν b)`! Hence one is `≤ 0` and the other is `≥ 1`!
    have ha_out := hno_inner a hab_eq1.1
    have hb_out := hno_inner b hab_eq1.2
    have hab_sep : (s₂ (ν a) ≤ 0 ∧ 1 ≤ s₂ (ν b)) ∨ (s₂ (ν b) ≤ 0 ∧ 1 ≤ s₂ (ν a)) := by
      rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
      have hz2 := (hs_aff (ν a) (ν b) r s hrs).2
      rcases le_or_gt (s₂ (ν a)) 0 with ha0 | ha0
      · left; refine ⟨ha0, ?_⟩
        by_contra hlt; push Not at hlt
        have hb_le0 : s₂ (ν b) ≤ 0 := by
          by_contra hpos; push Not at hpos; exact hb_out ⟨hpos, hlt⟩
        nlinarith [hs1z.2.1]
      · right
        have ha_ge1' : 1 ≤ s₂ (ν a) := by by_contra hlt; push Not at hlt; exact ha_out ⟨ha0, hlt⟩
        refine ⟨?_, ha_ge1'⟩
        by_contra hgt; push Not at hgt
        have hb_ge1' : 1 ≤ s₂ (ν b) := by by_contra hlt; push Not at hlt; exact hb_out ⟨hgt, hlt⟩
        nlinarith [hs1z.1, hs1z.2.2]
    have hcontra_1d : ∀ {x y : V}, G.Adj x y → s₁ (ν x) + s₂ (ν x) = 1 →
        s₁ (ν y) + s₂ (ν y) = 1 → s₂ (ν x) ≤ 0 → 1 ≤ s₂ (ν y) → False := by
      intro x y hxy hx1 hy1 hx0 hy1'
      by_cases hx_eq0 : s₂ (ν x) = 0
      · have hx_w1 : x = w₁ := hν_inj (by rw [hline_eq x hx1, hx_eq0]; simp)
        by_cases hy_eq1 : s₂ (ν y) = 1
        · have hy_w2 : y = w₂ := hν_inj (by rw [hline_eq y hy1, hy_eq1]; simp)
          exact hnadj (hx_w1 ▸ hy_w2 ▸ hxy)
        · have hy_gt1 : 1 < s₂ (ν y) := lt_of_le_of_ne hy1' (Ne.symm hy_eq1)
          have hw2_open : ν w₂ ∈ openSegment ℝ (ν x) (ν y) := by
            set t := 1 / s₂ (ν y)
            refine ⟨1 - t, t, sub_pos.mpr ((div_lt_one (by linarith)).mpr hy_gt1),
              by positivity, by ring, ?_⟩
            rw [hline_eq x hx1, hline_eq y hy1, hx_eq0]
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            have h1 : (1 - t) + t * (1 - s₂ (ν y)) = 0 := by
              dsimp only [t]; field_simp [(show s₂ (ν y) ≠ 0 by linarith)]; ring
            have h2 : t * s₂ (ν y) = 1 := one_div_mul_cancel (by linarith)
            calc (1 - t) • ν w₁ + t • ((1 - s₂ (ν y)) • ν w₁ + s₂ (ν y) • ν w₂)
                = ((1 - t) + t * (1 - s₂ (ν y))) • ν w₁ + (t * s₂ (ν y)) • ν w₂ := by module
              _ = ν w₂ := by rw [h1, h2]; simp
          have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hxy w₂
          rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hw2_open
      · have hx_lt0 : s₂ (ν x) < 0 := lt_of_le_of_ne hx0 hx_eq0
        have hw1_open : ν w₁ ∈ openSegment ℝ (ν x) (ν y) := by
          set t := (-s₂ (ν x)) / (s₂ (ν y) - s₂ (ν x))
          have hden : 0 < s₂ (ν y) - s₂ (ν x) := by linarith
          refine ⟨1 - t, t, sub_pos.mpr ((div_lt_one hden).mpr (by linarith)),
            div_pos (by linarith) hden, by ring, ?_⟩
          rw [hline_eq x hx1, hline_eq y hy1]
          have h1 : (1 - t) * s₂ (ν x) + t * s₂ (ν y) = 0 := by
            dsimp only [t]; field_simp [hden.ne']; ring
          have h2 : (1 - t) * (1 - s₂ (ν x)) + t * (1 - s₂ (ν y)) = 1 := by linarith
          calc (1 - t) • ((1 - s₂ (ν x)) • ν w₁ + s₂ (ν x) • ν w₂) +
                t • ((1 - s₂ (ν y)) • ν w₁ + s₂ (ν y) • ν w₂)
              = ((1 - t) * (1 - s₂ (ν x)) + t * (1 - s₂ (ν y))) • ν w₁ +
                ((1 - t) * s₂ (ν x) + t * s₂ (ν y)) • ν w₂ := by module
            _ = ν w₁ := by rw [h1, h2]; simp
        have h := (SimpleGraph.isPlanarDrawing_iff.mp hE).2.2.2.1 hxy w₁
        rw [SimpleGraph.segment_image_Ioo_eq_openSegment] at h; exact h hw1_open
    rcases hab_sep with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩
    · exact hcontra_1d hab hab_eq1.1 hab_eq1.2 ha0 hb1
    · exact hcontra_1d hab.symm hab_eq1.2 hab_eq1.1 hb0 ha1

/-- **Every bounded face of a maximal planar straight-line drawing is a triangle of `G`**. -/
theorem bounded_face_eq_openTriangle {V : Type*} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {u : ℂ}
    (hmax : G.IsMaximalPlanarGraph)
    (hE : G.IsPlanarDrawing ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))
    (hu_norm : ‖u‖ = 1) (hu_inj : Function.Injective (fun w : V ↦ (u * ν w).re))
    {f : ConnectedComponents ↥(SimpleGraph.planarDrawingSet G ν
      (fun a b _ ↦ _root_.Path.segment (ν a) (ν b)))ᶜ}
    (hbdd : Bornology.IsBounded (SimpleGraph.faceSet
      (SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))) f)) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 ∧
      SimpleGraph.faceSet (SimpleGraph.planarDrawingSet G ν
        (fun x y _ ↦ _root_.Path.segment (ν x) (ν y))) f =
        openTriangle (ν a) (ν b) (ν c) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let D := SimpleGraph.planarDrawingSet G ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
  let U := SimpleGraph.faceSet D f
  have hD_closed : IsClosed D := (SimpleGraph.isCompact_planarDrawingSet (G := G)).isClosed
  have hU_open : IsOpen U := SimpleGraph.isOpen_faceSet hD_closed f
  have hν_inj := (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  have hcl_comp : IsCompact (closure U) := hbdd.isCompact_closure
  have hcl_ne : (closure U).Nonempty := (SimpleGraph.nonempty_faceSet f).mono subset_closure
  have hcont_L : Continuous (fun z : ℂ ↦ (u * z).re) := by fun_prop
  obtain ⟨q₀, hq₀_cl, hq₀_min⟩ := hcl_comp.exists_isMinOn hcl_ne hcont_L.continuousOn
  obtain ⟨v, hv_eq⟩ := face_min_is_vertex hE hu_norm hu_inj hq₀_cl (fun z hz ↦ hq₀_min hz)
  rw [hv_eq] at hq₀_cl hq₀_min
  obtain ⟨w₁, w₂, hw1_adj, hw2_adj, hcr_12, hno_wedge, hinter_ne⟩ :=
    face_flanking_neighbors hE hu_norm hu_inj hq₀_cl (fun z hz ↦ hq₀_min hz)
  -- Define barycentric coordinates `(s₁(z), s₂(z))` relative to `(ν v, ν w₁, ν w₂)`!
  let s₁ := baryS1 (ν v) (ν w₁) (ν w₂); let s₂ := baryS2 (ν v) (ν w₁) (ν w₂)
  obtain ⟨hs1_v, hs2_v, hs1_w1, hs2_w1, hs1_w2, hs2_w2, hcomb_bary, hs_aff⟩ :=
    corner_barycentric_props hcr_12 s₁ s₂ rfl rfl
  -- Core segment-exit lemma: if `G.Adj a b` has `z ∈ openSegment (ν a) (ν b)` with `s₁ z > 0`,
  -- `s₂ z > 0`, and `s₁ z + s₂ z < M` (for `M ≤ 1`), then AT LEAST ONE of `a, b` lies in
  -- `{x ∉ {v, w₁, w₂} | 0 < s₁ (ν x) ∧ 0 < s₂ (ν x) ∧ s₁ (ν x) + s₂ (ν x) < M}`!
  have hexit : ∀ {a b : V} {z : ℂ} {M : ℝ}, G.Adj a b → M ≤ 1 →
      z ∈ openSegment ℝ (ν a) (ν b) →
      0 < s₁ z → 0 < s₂ z → s₁ z + s₂ z < M →
      ∃ x : V, x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧
        0 < s₁ (ν x) ∧ 0 < s₂ (ν x) ∧ s₁ (ν x) + s₂ (ν x) < M :=
    fun hab hM1 hz hs1 hs2 hsum ↦
      corner_segment_exit hE hw1_adj hw2_adj hcr_12 hno_wedge hab hM1 hz hs1 hs2 hsum
  have hT_none : ∀ x : V, x ≠ v → x ≠ w₁ → x ≠ w₂ →
      ν x ∉ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ) :=
    corner_triangle_empty_verts hmax hE hw1_adj hw2_adj hcr_12 hno_wedge
  set Tverts : Finset V := Finset.univ.filter (fun x ↦
    x ≠ v ∧ x ≠ w₁ ∧ x ≠ w₂ ∧ ν x ∈ convexHull ℝ ({ν v, ν w₁, ν w₂} : Set ℂ))
  have hT_empty : Tverts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hx).2
    exact hT_none x h1 h2 h3 h4
  have hno_tri_edge : ∀ (a b : V), G.Adj a b →
      Disjoint (openSegment ℝ (ν a) (ν b)) (openTriangle (ν v) (ν w₁) (ν w₂)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hz_ab hz_tri
    have ⟨hs1z, hs2z, hsumz⟩ := (mem_openTriangle_iff_cross2D hcr_12.ne').mp hz_tri
    obtain ⟨y, hyv, hyw1, hyw2, hs1y, hs2y, hsumy⟩ := hexit hab le_rfl hz_ab hs1z hs2z hsumz
    have hy_T : y ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, hyw1, hyw2, by
      rw [mem_convexHull_triple_iff]
      exact ⟨1 - s₁ (ν y) - s₂ (ν y), s₁ (ν y), s₂ (ν y), by linarith, hs1y.le, hs2y.le, by ring,
        by
        have := hcomb_bary (ν y)
        calc (1 - s₁ (ν y) - s₂ (ν y)) • ν v + s₁ (ν y) • ν w₁ + s₂ (ν y) • ν w₂
            = ν v + (s₁ (ν y) • (ν w₁ - ν v) + s₂ (ν y) • (ν w₂ - ν v)) := by module
          _ = ν v + (ν y - ν v) := by rw [← this]
          _ = ν y := by abel⟩⟩
    rw [hT_empty] at hy_T; exact Finset.notMem_empty y hy_T
  have hw1w2_ne : w₁ ≠ w₂ :=
    fun h ↦ hcr_12.ne' (by rw [h, SimpleGraph.cross2D_self])
  have hw1w2_adj : G.Adj w₁ w₂ :=
    corner_flanking_adj hmax hE hcr_12 hT_none hno_tri_edge
  have htri_disj_D : openTriangle (ν v) (ν w₁) (ν w₂) ⊆ Dᶜ := by
    intro z hz_tri hzD
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hzD
    rcases hzD with ⟨y, rfl⟩ | ⟨a, b, hab, hz_ab⟩
    · have ⟨hs1y, hs2y, _⟩ := (mem_openTriangle_iff_cross2D hcr_12.ne').mp hz_tri
      have hy_T : y ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν v) at hs1y; rw [hs1_v] at hs1y; linarith,
        fun h ↦ by rw [h] at hs2y; change 0 < s₂ (ν w₁) at hs2y; rw [hs2_w1] at hs2y; linarith,
        fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν w₂) at hs1y; rw [hs1_w2] at hs1y; linarith,
        openTriangle_subset_convexHull _ _ _ hz_tri⟩
      rw [hT_empty] at hy_T; exact Finset.notMem_empty y hy_T
    · by_cases hza : z = ν a
      · have ⟨hs1y, hs2y, _⟩ := (mem_openTriangle_iff_cross2D hcr_12.ne').mp (hza ▸ hz_tri)
        have ha_T : a ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν v) at hs1y; rw [hs1_v] at hs1y; linarith,
          fun h ↦ by rw [h] at hs2y; change 0 < s₂ (ν w₁) at hs2y; rw [hs2_w1] at hs2y; linarith,
          fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν w₂) at hs1y; rw [hs1_w2] at hs1y; linarith,
          openTriangle_subset_convexHull _ _ _ (hza ▸ hz_tri)⟩
        rw [hT_empty] at ha_T; exact Finset.notMem_empty a ha_T
      · by_cases hzb : z = ν b
        · have ⟨hs1y, hs2y, _⟩ := (mem_openTriangle_iff_cross2D hcr_12.ne').mp (hzb ▸ hz_tri)
          have hb_T : b ∈ Tverts := Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν v) at hs1y; rw [hs1_v] at hs1y; linarith,
            fun h ↦ by rw [h] at hs2y; change 0 < s₂ (ν w₁) at hs2y; rw [hs2_w1] at hs2y; linarith,
            fun h ↦ by rw [h] at hs1y; change 0 < s₁ (ν w₂) at hs1y; rw [hs1_w2] at hs1y; linarith,
            openTriangle_subset_convexHull _ _ _ (hzb ▸ hz_tri)⟩
          rw [hT_empty] at hb_T; exact Finset.notMem_empty b hb_T
        · have hz_open : z ∈ openSegment ℝ (ν a) (ν b) := by
            rw [_root_.Path.range_segment] at hz_ab
            rcases hz_ab with ⟨r, s, hr, hs, hrs, rfl⟩
            refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hzb (by
              rw [← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]),
              lt_of_le_of_ne hs fun h0 ↦ hza (by
                rw [← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]), hrs, rfl⟩
          exact Set.disjoint_left.mp (hno_tri_edge a b hab) hz_open hz_tri
  have hfr_sub_D : frontier (openTriangle (ν v) (ν w₁) (ν w₂)) ⊆ D := by
    refine (frontier_openTriangle_subset hcr_12.ne').trans ?_
    rintro z ((h1 | h2) | h3) <;> rw [SimpleGraph.mem_planarDrawingSet_iff]
    · exact Or.inr ⟨v, w₁, hw1_adj, _root_.Path.range_segment (ν v) (ν w₁) ▸ h1⟩
    · exact Or.inr ⟨w₁, w₂, hw1w2_adj, _root_.Path.range_segment (ν w₁) (ν w₂) ▸ h2⟩
    · exact Or.inr ⟨w₂, v, hw2_adj.symm, _root_.Path.range_segment (ν w₂) (ν v) ▸ h3⟩
  refine ⟨v, w₁, w₂, hw1_adj, hw1w2_adj, hw2_adj.symm, hcr_12.ne', ?_⟩
  rcases hinter_ne with ⟨z₀, hz₀_tri, hz₀_U⟩
  obtain ⟨x₀, _, _, hU_eq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
  have htri_sub_U : openTriangle (ν v) (ν w₁) (ν w₂) ⊆ U := by
    dsimp only [U]
    rw [hU_eq] at hz₀_U ⊢
    rw [connectedComponentIn_eq hz₀_U]
    exact (isConnected_openTriangle (ν v) (ν w₁) (ν w₂)).isPreconnected.subset_connectedComponentIn
      hz₀_tri htri_disj_D
  have hU_sub_tri : U ⊆ openTriangle (ν v) (ν w₁) (ν w₂) := by
    -- `U` is connected, meets `openTriangle`, and is disjoint from `frontier (openTriangle) ⊆ D`!
    have hU_conn : IsPreconnected U := by
      dsimp only [U]; rw [hU_eq]; exact isPreconnected_connectedComponentIn
    have hdisj_fr : Disjoint U (frontier (openTriangle (ν v) (ν w₁) (ν w₂))) :=
      Set.disjoint_left.mpr fun z hzU hzfr ↦ SimpleGraph.faceSet_subset_compl f hzU (hfr_sub_D hzfr)
    have hsub_union : U ⊆ openTriangle (ν v) (ν w₁) (ν w₂) ∪
        (closure (openTriangle (ν v) (ν w₁) (ν w₂)))ᶜ := by
      intro z hzU
      by_cases hcl : z ∈ closure (openTriangle (ν v) (ν w₁) (ν w₂))
      · left
        by_contra hnot
        exact Set.disjoint_left.mp hdisj_fr hzU ⟨hcl, by
          rwa [(isOpen_openTriangle hcr_12.ne').interior_eq]⟩
      · exact Or.inr hcl
    rcases hU_conn.subset_or_subset (isOpen_openTriangle hcr_12.ne') isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (subset_closure h1)) hsub_union with h1 | h2
    · exact h1
    · exact absurd (subset_closure hz₀_tri) (h2 hz₀_U)
  exact Set.Subset.antisymm hU_sub_tri htri_sub_U

/-- **Main face decomposition theorem for maximal planar straight-line drawings** (used for
Lemma 2, Theorem 1, and Theorem 3): for every finite maximal planar graph `G` (`n ≥ 3`) and
hyperbolic planar straight-line drawing `p : V → ℍ`, there exist an outer triangular face
`(a₀, b₀, c₀)` enclosing all vertices AND `2 * n - 5` pairwise interior-disjoint bounded triangular
faces of `G` contained in `triangle (p a₀) (p b₀) (p c₀)`. -/
theorem exists_disjoint_face_triangles_of_maximal_planar {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → ℍ}
    (hmax : G.IsMaximalPlanarGraph) (hD : IsHyperbolicPlanarDrawing G p) :
    ∃ (a₀ b₀ c₀ : V) (F : Fin (2 * Fintype.card V - 5) → V × V × V),
      G.Adj a₀ b₀ ∧ G.Adj b₀ c₀ ∧ G.Adj c₀ a₀ ∧
      NonCollinearH (p a₀) (p b₀) (p c₀) ∧
      (∀ v : V, p v ∈ triangle (p a₀) (p b₀) (p c₀)) ∧
      (∀ i, G.Adj (F i).1 (F i).2.1 ∧ G.Adj (F i).2.1 (F i).2.2 ∧ G.Adj (F i).2.2 (F i).1 ∧
        NonCollinearH (p (F i).1) (p (F i).2.1) (p (F i).2.2)) ∧
      (∀ i, openTriangle (parabolaMap (p (F i).1)) (parabolaMap (p (F i).2.1))
          (parabolaMap (p (F i).2.2)) ⊆
        convexHull ℝ ({parabolaMap (p a₀), parabolaMap (p b₀), parabolaMap (p c₀)} : Set ℂ)) ∧
      (∀ i j, i ≠ j →
        Disjoint
          (openTriangle (parabolaMap (p (F i).1)) (parabolaMap (p (F i).2.1))
            (parabolaMap (p (F i).2.2)))
          (openTriangle (parabolaMap (p (F j).1)) (parabolaMap (p (F j).2.1))
            (parabolaMap (p (F j).2.2)))) := by
  classical
  have hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
  let ν : V → ℂ := parabolaMap ∘ p
  let D := SimpleGraph.planarDrawingSet G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hcr₀, hencl₀⟩ :=
    exists_outer_triangle_of_maximal_planar_eucl hmax hE
  have hnc₀ : NonCollinearH (p a₀) (p b₀) (p c₀) := nonCollinearH_iff_cross2D_ne_zero.mpr hcr₀
  set K : Set ℂ := convexHull ℝ ({ν a₀, ν b₀, ν c₀} : Set ℂ)
  have hK_comp : IsCompact K := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hD_sub_K : D ⊆ K := by
    intro z hz
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨w, rfl⟩ | ⟨u, v, _, hz_uv⟩
    · exact hencl₀ w
    · rw [_root_.Path.range_segment] at hz_uv
      exact (convex_convexHull ℝ _).segment_subset (hencl₀ u) (hencl₀ v) hz_uv
  -- `Kᶜ` is contained in a single unbounded face `f_inf`:
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hball_sub_Kc : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := fun z hz hK ↦ by
    have h1 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hK
    have h2 : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    dsimp only [R] at h2; linarith [le_max_left R₀ 0]
  have hz_inf_Kc : ((R + 1 : ℝ) : ℂ) ∈ Kᶜ := hball_sub_Kc (by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1), not_le]; linarith)
  have hz_inf_Dc : ((R + 1 : ℝ) : ℂ) ∈ Dᶜ := fun h ↦ hz_inf_Kc (hD_sub_K h)
  let f_inf : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨((R + 1 : ℝ) : ℂ), hz_inf_Dc⟩
  have hKc_sub_f_inf : Kᶜ ⊆ SimpleGraph.faceSet D f_inf := by
    set o : ℂ := (1 / 3 : ℝ) • ν a₀ + (1 / 3 : ℝ) • ν b₀ + (1 / 3 : ℝ) • ν c₀
    have ho_K : o ∈ K := openTriangle_subset_convexHull _ _ _
      (mem_openTriangle_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by dsimp only [o]; module⟩)
    have houter_joined : ∀ z₁ ∈ (Metric.closedBall (0 : ℂ) R)ᶜ,
        ∀ z₂ ∈ (Metric.closedBall (0 : ℂ) R)ᶜ, JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      set M : ℝ := max ‖z₁‖ ‖z₂‖ + 1
      have hM_gt : R < M := by
        have h1 : R < ‖z₁‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
        dsimp only [M]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
      have hz1_pos : 0 < ‖z₁‖ :=
        lt_trans hR_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁)
      have hz2_pos : 0 < ‖z₂‖ :=
        lt_trans hR_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂)
      set w₁ : ℂ := (M / ‖z₁‖) • z₁
      set w₂ : ℂ := (M / ‖z₂‖) • z₂
      have hJ1 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ z₁ w₁ := by
        refine ⟨_root_.Path.segment z₁ w₁, fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        have heq : (1 - (t : ℝ)) • z₁ + (t : ℝ) • w₁ =
          ((1 - (t : ℝ)) + (t : ℝ) * (M / ‖z₁‖)) • z₁ := by
          dsimp only [w₁]; rw [smul_smul]; module
        rw [heq, norm_smul, Real.norm_eq_abs]
        have hge1 : 1 ≤ (1 - (t : ℝ)) + (t : ℝ) * (M / ‖z₁‖) := by
          have h1 : 1 ≤ M / ‖z₁‖ :=
            (one_le_div hz1_pos).mpr (by dsimp only [M]; linarith [le_max_left ‖z₁‖ ‖z₂‖])
          nlinarith [t.2.1, t.2.2]
        rw [abs_of_pos (by linarith)]
        have hgtR : R < ‖z₁‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
        nlinarith
      have hJ2 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ w₁ w₂ := by
        refine ⟨{ toFun := fun t ↦ (M : ℂ) * Complex.exp
                    (((z₁.arg + (t : ℝ) * (z₂.arg - z₁.arg) : ℝ) : ℂ) * Complex.I)
                  continuous_toFun := by fun_prop
                  source' := by
                    simp only [Set.Icc.coe_zero, zero_mul, add_zero]
                    dsimp only [w₁]; rw [Complex.real_smul]
                    conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z₁]
                    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hz1_pos.ne']
                  target' := by
                    simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
                    dsimp only [w₂]; rw [Complex.real_smul]
                    conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z₂]
                    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hz2_pos.ne'] },
                      fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          Path.coe_mk_mk,
          norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hR_pos.trans hM_gt)]
        exact hM_gt
      have hJ3 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ w₂ z₂ := by
        refine (JoinedIn.symm ?_)
        refine ⟨_root_.Path.segment z₂ w₂, fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        have heq : (1 - (t : ℝ)) • z₂ + (t : ℝ) • w₂ =
          ((1 - (t : ℝ)) + (t : ℝ) * (M / ‖z₂‖)) • z₂ := by
          dsimp only [w₂]; rw [smul_smul]; module
        rw [heq, norm_smul, Real.norm_eq_abs]
        have hge1 : 1 ≤ (1 - (t : ℝ)) + (t : ℝ) * (M / ‖z₂‖) := by
          have h1 : 1 ≤ M / ‖z₂‖ :=
            (one_le_div hz2_pos).mpr (by dsimp only [M]; linarith [le_max_right ‖z₁‖ ‖z₂‖])
          nlinarith [t.2.1, t.2.2]
        rw [abs_of_pos (by linarith)]
        have hgtR : R < ‖z₂‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
        nlinarith
      exact (hJ1.trans hJ2).trans hJ3
    have hKc_pre : IsPreconnected Kᶜ := by
      suffices hpc : IsPathConnected Kᶜ from hpc.isConnected.isPreconnected
      refine ⟨((R + 1 : ℝ) : ℂ), hz_inf_Kc, fun z₂ hz₂ ↦ ?_⟩
      have hjoin_outer : ∀ z ∈ Kᶜ, ∃ w ∈ (Metric.closedBall (0 : ℂ) R)ᶜ, JoinedIn Kᶜ z w := by
        intro z hz
        have hzo : z ≠ o := fun h ↦ hz (h ▸ ho_K)
        have hnorm_pos : 0 < ‖z - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzo)
        set T : ℝ := max 1 ((R + ‖o‖ + 1) / ‖z - o‖)
        have hT_ge1 : 1 ≤ T := le_max_left _ _
        set w : ℂ := o + T • (z - o)
        have hw_out : w ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
          have h1 : ‖w - o‖ = T * ‖z - o‖ := by
            dsimp only [w]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith)]
          have h2 : R + ‖o‖ + 1 ≤ T * ‖z - o‖ := by
            have := le_max_right (1 : ℝ) ((R + ‖o‖ + 1) / ‖z - o‖)
            have hmul := mul_le_mul_of_nonneg_right this hnorm_pos.le
            rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
          have htri := norm_sub_le w o
          linarith
        refine ⟨w, hw_out, _root_.Path.segment z w, fun t ↦ ?_⟩
        simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        set lam : ℝ := (1 - (t : ℝ)) + (t : ℝ) * T
        have hlam_ge1 : 1 ≤ lam := by dsimp only [lam]; nlinarith [t.2.1, t.2.2]
        have hpt : (1 - (t : ℝ)) • z + (t : ℝ) • w = o + lam • (z - o) := by
          dsimp only [w, lam]; rw [smul_add, smul_smul]; module
        rw [hpt]
        intro hmemK
        have hz_eq : z = (1 - 1 / lam) • o + (1 / lam) • (o + lam • (z - o)) := by
          have hne : lam ≠ 0 := by linarith
          calc z = o + (1 : ℝ) • (z - o) := by simp
            _ = o + ((1 / lam) * lam) • (z - o) := by rw [one_div_mul_cancel hne]
            _ = _ := by rw [smul_add, smul_smul]; module
        exact hz (hz_eq ▸ (convex_convexHull ℝ _) ho_K hmemK
          (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hlam_ge1)) (by positivity) (by ring))
      obtain ⟨w₂, hw2_out, hJ2⟩ := hjoin_outer z₂ hz₂
      have hz_inf_ball : ((R + 1 : ℝ) : ℂ) ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1), not_le]; linarith
      exact ((houter_joined _ hz_inf_ball w₂ hw2_out).mono hball_sub_Kc).trans hJ2.symm
    have hKc_sub_Dc : Kᶜ ⊆ Dᶜ := Set.compl_subset_compl.mpr hD_sub_K
    rw [SimpleGraph.faceSet_mk hz_inf_Dc]
    exact hKc_pre.subset_connectedComponentIn hz_inf_Kc hKc_sub_Dc
  -- Every face `f ≠ f_inf` satisfies `faceSet D f ⊆ K`, hence is bounded!
  have hface_sub_K : ∀ f : ConnectedComponents ↥Dᶜ, f ≠ f_inf → SimpleGraph.faceSet D f ⊆ K := by
    intro f hne z hz
    by_contra hnotK
    have hz_f_inf : z ∈ SimpleGraph.faceSet D f_inf := hKc_sub_f_inf hnotK
    obtain ⟨x₁, hx₁, hf1, hU1⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
    obtain ⟨x₂, hx₂, hf2, hU2⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f_inf
    rw [hU1] at hz; rw [hU2] at hz_f_inf
    have heq_set : SimpleGraph.faceSet D f = SimpleGraph.faceSet D f_inf := by
      rw [hU1, hU2, connectedComponentIn_eq hz, connectedComponentIn_eq hz_f_inf]
    exact hne (SimpleGraph.faceSet_injective heq_set)
  -- Count bounded faces via Euler's formula: `Nat.card (ConnectedComponents ↥Dᶜ) ≥ 2 * n - 4`!
  have : Finite (ConnectedComponents ↥Dᶜ) := hE.finite_connectedComponents_compl
  let : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
  have heuler := hE.euler_formula
  have hmax_iff := SimpleGraph.isMaximalPlanarGraph_iff.mp hmax
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcc_ge1 : 1 ≤ Nat.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
      (fun c ↦ c.ind (fun v ↦ ⟨v, rfl⟩))
    exact Nat.card_pos
  have hF_ge : 2 * Fintype.card V - 4 ≤ Fintype.card (ConnectedComponents ↥Dᶜ) := by
    have hcardF : Nat.card (ConnectedComponents ↥Dᶜ) = Fintype.card (ConnectedComponents ↥Dᶜ) :=
      Nat.card_eq_fintype_card
    change Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) = _ at heuler
    rw [hcardV, hcardF] at heuler
    omega
  set BoundedFaces : Finset (ConnectedComponents ↥Dᶜ) := Finset.univ.erase f_inf
  have hBF_card : 2 * Fintype.card V - 5 ≤ BoundedFaces.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ f_inf), Finset.card_univ]; omega
  obtain ⟨BFsub, hBF_sub, hBF_eq⟩ := Finset.exists_subset_card_eq hBF_card
  let eBF : Fin (2 * Fintype.card V - 5) ≃ {f // f ∈ BFsub} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBF_eq])).symm
  -- Choose a generic direction `u` once and classify every bounded face as an `openTriangle`!
  obtain ⟨u, hu_norm, hu_inj⟩ := exists_generic_proj_dir (SimpleGraph.isPlanarDrawing_iff.mp hE).1
  have htri_of : ∀ i : Fin (2 * Fintype.card V - 5),
      ∃ t : V × V × V, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1 ∧
        SimpleGraph.cross2D (ν t.2.1 - ν t.1) (ν t.2.2 - ν t.1) ≠ 0 ∧
        SimpleGraph.faceSet D (eBF i).1 = openTriangle (ν t.1) (ν t.2.1) (ν t.2.2) := fun i ↦ by
    have hne_inf : (eBF i).1 ≠ f_inf := Finset.ne_of_mem_erase (hBF_sub (eBF i).2)
    have hbdd : Bornology.IsBounded (SimpleGraph.faceSet D (eBF i).1) :=
      hK_comp.isBounded.subset (hface_sub_K _ hne_inf)
    obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ :=
      bounded_face_eq_openTriangle hmax hE hu_norm hu_inj hbdd
    exact ⟨(a, b, c), h1, h2, h3, h4, h5⟩
  let F : Fin (2 * Fintype.card V - 5) → V × V × V := fun i ↦ Classical.choose (htri_of i)
  have hF_spec : ∀ i, G.Adj (F i).1 (F i).2.1 ∧ G.Adj (F i).2.1 (F i).2.2 ∧
    G.Adj (F i).2.2 (F i).1 ∧
      SimpleGraph.cross2D (ν (F i).2.1 - ν (F i).1) (ν (F i).2.2 - ν (F i).1) ≠ 0 ∧
      SimpleGraph.faceSet D (eBF i).1 = openTriangle (ν (F i).1) (ν (F i).2.1) (ν (F i).2.2) :=
    fun i ↦ Classical.choose_spec (htri_of i)
  refine ⟨a₀, b₀, c₀, F, hab₀, hbc₀, hca₀, hnc₀, fun v ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · have hv : parabolaMap (p v) ∈ parabolaMap '' triangle (p a₀) (p b₀) (p c₀) := by
      rw [parabolaMap_image_triangle hnc₀]; exact hencl₀ v
    rcases hv with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
  · obtain ⟨h1, h2, h3, h4, _⟩ := hF_spec i
    exact ⟨h1, h2, h3, nonCollinearH_iff_cross2D_ne_zero.mpr h4⟩
  · change openTriangle (ν (F i).1) (ν (F i).2.1) (ν (F i).2.2) ⊆ K
    rw [← (hF_spec i).2.2.2.2]
    exact hface_sub_K (eBF i).1 (Finset.ne_of_mem_erase (hBF_sub (eBF i).2))
  · change Disjoint (openTriangle (ν (F i).1) (ν (F i).2.1) (ν (F i).2.2))
      (openTriangle (ν (F j).1) (ν (F j).2.1) (ν (F j).2.2))
    rw [← (hF_spec i).2.2.2.2, ← (hF_spec j).2.2.2.2, Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨x₁, _, _, hU1⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn (eBF i).1
    obtain ⟨x₂, _, _, hU2⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn (eBF j).1
    rw [hU1] at hzi; rw [hU2] at hzj
    have heq_set : SimpleGraph.faceSet D (eBF i).1 = SimpleGraph.faceSet D (eBF j).1 := by
      rw [hU1, hU2, connectedComponentIn_eq hzi, connectedComponentIn_eq hzj]
    exact hij (eBF.injective (Subtype.ext (SimpleGraph.faceSet_injective heq_set)))


end Papers.arxiv_2108_07441
