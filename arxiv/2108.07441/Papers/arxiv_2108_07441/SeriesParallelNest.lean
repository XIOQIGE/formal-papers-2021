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

public import Papers.arxiv_2108_07441.Defs
public import Papers.arxiv_2108_07441.PlanarTriangleGeo

import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.NestedTrianglesPlanar

/-!
# Same-Side Triangle Nesting and Enclosed Branches for Series-Parallel Graphs

Provides the Euclidean half-plane triangle nesting lemma `same_side_triangle_nest`, non-collinearity
of embedded triangles `triangle_cross2D_ne_zero`, and the enclosed-branch decomposition
`spTriangleChainAux_enclosed_branch` for Theorem 4 (`thm:serpar`).
-/

open Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 3. Same-Side Triangle Nesting Lemma -/

/-- Pure Euclidean nesting lemma: if `p, q : ℂ` have `0 < p.im`, `0 < q.im`, `p ≠ q`, and the
segments `0-p, 1-p, 0-q, 1-q` avoid crossings and endpoints, then either `p ∈ openTriangle 0 1 q`
or `q ∈ openTriangle 0 1 p`. -/
private lemma same_halfplane_triangle_nest {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im)
    (hpq : p ≠ q)
    (hp_not_0q : p ∉ openSegment ℝ (0 : ℂ) q) (hq_not_0p : q ∉ openSegment ℝ (0 : ℂ) p)
    (hp_not_1q : p ∉ openSegment ℝ (1 : ℂ) q) (hq_not_1p : q ∉ openSegment ℝ (1 : ℂ) p)
    (h0p_1q : Disjoint (openSegment ℝ (0 : ℂ) p) (openSegment ℝ (1 : ℂ) q))
    (h0q_1p : Disjoint (openSegment ℝ (0 : ℂ) q) (openSegment ℝ (1 : ℂ) p)) :
    p ∈ openTriangle (0 : ℂ) 1 q ∨ q ∈ openTriangle (0 : ℂ) 1 p := by
  set s₁ : ℝ := p.re * q.im - p.im * q.re
  set s₂ : ℝ := (p.re - 1) * q.im - p.im * (q.re - 1)
  have hs1_ne : s₁ ≠ 0 := by
    intro h0
    rcases lt_trichotomy p.im q.im with hlt | heq | hgt
    · apply hp_not_0q
      refine ⟨1 - p.im / q.im, p.im / q.im, sub_pos.mpr ((div_lt_one hq).mpr hlt),
        div_pos hp hq, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.zero_re, smul_eq_mul, mul_zero,
          zero_add]
        have : p.re * q.im = p.im * q.re := by linarith
        field_simp [hq.ne']; linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, smul_eq_mul, mul_zero,
          zero_add]
        field_simp [hq.ne']
    · apply hpq; apply Complex.ext
      · have h1 : p.re * q.im = q.im * q.re := by
          dsimp only [s₁] at h0; rw [heq] at h0; linarith
        exact mul_right_cancel₀ hq.ne' (by linarith)
      · exact heq
    · apply hq_not_0p
      refine ⟨1 - q.im / p.im, q.im / p.im, sub_pos.mpr ((div_lt_one hp).mpr hgt),
        div_pos hq hp, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.zero_re, smul_eq_mul, mul_zero,
          zero_add]
        have : p.re * q.im = p.im * q.re := by linarith
        field_simp [hp.ne']; linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, smul_eq_mul, mul_zero,
          zero_add]
        field_simp [hp.ne']
  have hs2_ne : s₂ ≠ 0 := by
    intro h0
    rcases lt_trichotomy p.im q.im with hlt | heq | hgt
    · apply hp_not_1q
      refine ⟨1 - p.im / q.im, p.im / q.im, sub_pos.mpr ((div_lt_one hq).mpr hlt),
        div_pos hp hq, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        have : (p.re - 1) * q.im = p.im * (q.re - 1) := by linarith
        field_simp [hq.ne']; linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
        field_simp [hq.ne']
    · apply hpq; apply Complex.ext
      · have h1 : (p.re - 1) * q.im = q.im * (q.re - 1) := by
          dsimp only [s₂] at h0; rw [heq] at h0; linarith
        have : p.re - 1 = q.re - 1 := mul_right_cancel₀ hq.ne' (by linarith)
        linarith
      · exact heq
    · apply hq_not_1p
      refine ⟨1 - q.im / p.im, q.im / p.im, sub_pos.mpr ((div_lt_one hp).mpr hgt),
        div_pos hq hp, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        have : (p.re - 1) * q.im = p.im * (q.re - 1) := by linarith
        field_simp [hp.ne']; linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
        field_simp [hp.ne']
  rcases lt_or_gt_of_ne hs1_ne with hs1_neg | hs1_pos <;>
  rcases lt_or_gt_of_ne hs2_ne with hs2_neg | hs2_pos
  · -- `s₁ < 0, s₂ < 0`: `openSegment 0 q` meets `openSegment 1 p`!
    exfalso
    set D := q.im - s₁
    have hD_pos : 0 < D := by linarith
    have hDp : p.im < D := by dsimp only [D, s₁, s₂] at hs2_neg ⊢; linarith
    have hDq : q.im < D := by linarith
    set α : ℝ := p.im / D
    set β : ℝ := q.im / D
    have hα0 : 0 < α := div_pos hp hD_pos
    have hα1 : α < 1 := (div_lt_one hD_pos).mpr hDp
    have hβ0 : 0 < β := div_pos hq hD_pos
    have hβ1 : β < 1 := (div_lt_one hD_pos).mpr hDq
    have hmem1 : α • q ∈ openSegment ℝ (0 : ℂ) q :=
      ⟨1 - α, α, sub_pos.mpr hα1, hα0, by ring, by simp⟩
    have hmem2 : α • q ∈ openSegment ℝ (1 : ℂ) p := by
      refine ⟨1 - β, β, sub_pos.mpr hβ1, hβ0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        have hD_ne : D ≠ 0 := hD_pos.ne'
        have hrel : (1 - β) + β * p.re - α * q.re = 0 := by
          dsimp only [α, β]
          rw [show (1 - q.im / D) + q.im / D * p.re - p.im / D * q.re =
            (D - q.im + (p.re * q.im - p.im * q.re)) / D by field_simp; ring]
          dsimp only [D, s₁]; ring
        linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
        dsimp only [α, β]; ring
    exact Set.disjoint_left.mp h0q_1p hmem1 hmem2
  · -- `s₁ < 0, s₂ > 0`: `q ∈ openTriangle 0 1 p`!
    right
    rw [mem_openTriangle_iff]
    refine ⟨-s₁ / p.im, q.im / p.im, div_pos (neg_pos.mpr hs1_neg) hp, div_pos hq hp, ?_, ?_⟩
    · rw [← add_div, div_lt_one hp]; dsimp only [s₁, s₂] at hs2_pos ⊢; linarith
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.zero_re, Complex.one_re, smul_eq_mul,
          mul_zero, zero_add, mul_one]
        dsimp only [s₁]; field_simp [hp.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, Complex.one_im, smul_eq_mul,
          mul_zero, zero_add]
        field_simp [hp.ne']
  · -- `s₁ > 0, s₂ < 0`: `p ∈ openTriangle 0 1 q`!
    left
    rw [mem_openTriangle_iff]
    refine ⟨s₁ / q.im, p.im / q.im, div_pos hs1_pos hq, div_pos hp hq, ?_, ?_⟩
    · rw [← add_div, div_lt_one hq]; dsimp only [s₁, s₂] at hs2_neg ⊢; linarith
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.zero_re, Complex.one_re, smul_eq_mul,
          mul_zero, zero_add, mul_one]
        dsimp only [s₁]; field_simp [hq.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, Complex.one_im, smul_eq_mul,
          mul_zero, zero_add]
        field_simp [hq.ne']
  · -- `s₁ > 0, s₂ > 0`: `openSegment 0 p` meets `openSegment 1 q`!
    exfalso
    set D := p.im + s₁
    have hD_pos : 0 < D := by linarith
    have hDp : p.im < D := by linarith
    have hDq : q.im < D := by dsimp only [D, s₁, s₂] at hs2_pos ⊢; linarith
    set α : ℝ := q.im / D
    set β : ℝ := p.im / D
    have hα0 : 0 < α := div_pos hq hD_pos
    have hα1 : α < 1 := (div_lt_one hD_pos).mpr hDq
    have hβ0 : 0 < β := div_pos hp hD_pos
    have hβ1 : β < 1 := (div_lt_one hD_pos).mpr hDp
    have hmem1 : α • p ∈ openSegment ℝ (0 : ℂ) p :=
      ⟨1 - α, α, sub_pos.mpr hα1, hα0, by ring, by simp⟩
    have hmem2 : α • p ∈ openSegment ℝ (1 : ℂ) q := by
      refine ⟨1 - β, β, sub_pos.mpr hβ1, hβ0, by ring, ?_⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
        have hD_ne : D ≠ 0 := hD_pos.ne'
        have hrel : (1 - β) + β * q.re - α * p.re = 0 := by
          dsimp only [α, β]
          rw [show (1 - p.im / D) + p.im / D * q.re - q.im / D * p.re =
            (D - p.im - (p.re * q.im - p.im * q.re)) / D by field_simp; ring]
          dsimp only [D, s₁]; ring
        linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
        dsimp only [α, β]; ring
    exact Set.disjoint_left.mp h0p_1q hmem1 hmem2

/-- In any straight-line planar drawing of `G`, if two distinct vertices `x, y` are both adjacent to
both endpoints of an edge `(s, t)` and lie on the same open side of the line through `ν s` and
`ν t`, then one of the two triangles `(s, t, x)` or `(s, t,
  y)` strictly encloses the other's apex. -/
theorem same_side_triangle_nest {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {s t x y : V} (hst : G.Adj s t) (hsx : G.Adj s x) (htx : G.Adj t x)
    (hsy : G.Adj s y) (hty : G.Adj t y) (hxy : x ≠ y)
    (hsame : 0 < SimpleGraph.cross2D (ν t - ν s) (ν x - ν s) *
      SimpleGraph.cross2D (ν t - ν s) (ν y - ν s)) :
    ν x ∈ openTriangle (ν s) (ν t) (ν y) ∨ ν y ∈ openTriangle (ν s) (ν t) (ν x) := by
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  set d : ℂ := ν t - ν s
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hiff.1.ne hst.ne.symm)
  have hd_ns : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  let φ : ℂ → ℂ := fun z ↦ (z - ν s) / d
  have hφ_im : ∀ z : ℂ, (φ z).im = SimpleGraph.cross2D d (z - ν s) / Complex.normSq d := by
    intro z
    simp only [φ, Complex.div_im, Complex.normSq_apply, SimpleGraph.cross2D_def]
    ring
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    dsimp only [φ] at h
    have h1 := (div_left_inj₀ hd_ne).mp h
    exact sub_left_inj.mp h1
  have hφ_affine : ∀ (a b c : ℝ) (z₁ z₂ z₃ : ℂ), a + b + c = 1 →
      φ (a • z₁ + b • z₂ + c • z₃) = a • φ z₁ + b • φ z₂ + c • φ z₃ := by
    intro a b c z₁ z₂ z₃ hsum
    simp only [φ, Complex.real_smul]
    have h1 : (a : ℂ) * z₁ + (b : ℂ) * z₂ + (c : ℂ) * z₃ - ν s =
        (a : ℂ) * (z₁ - ν s) + (b : ℂ) * (z₂ - ν s) + (c : ℂ) * (z₃ - ν s) := by
      have hc : (a : ℂ) + (b : ℂ) + (c : ℂ) = 1 := by exact_mod_cast hsum
      calc (a : ℂ) * z₁ + (b : ℂ) * z₂ + (c : ℂ) * z₃ - ν s
          = (a : ℂ) * z₁ + (b : ℂ) * z₂ + (c : ℂ) * z₃ - ((a : ℂ) + (b : ℂ) + (c : ℂ)) * ν s := by
            rw [hc, one_mul]
        _ = (a : ℂ) * (z₁ - ν s) + (b : ℂ) * (z₂ - ν s) + (c : ℂ) * (z₃ - ν s) := by ring
    rw [h1]; ring
  have hφ_openSeg : ∀ {a b z : ℂ}, z ∈ openSegment ℝ a b ↔ φ z ∈ openSegment ℝ (φ a) (φ b) := by
    intro a b z
    constructor
    · rintro ⟨r, u, hr, hu, hru, rfl⟩
      refine ⟨r, u, hr, hu, hru, ?_⟩
      have := hφ_affine r u 0 a b 0 (by linarith)
      simpa using this.symm
    · rintro ⟨r, u, hr, hu, hru, h⟩
      refine ⟨r, u, hr, hu, hru, hφ_inj ?_⟩
      have haff := hφ_affine r u 0 a b 0 (by linarith)
      simp only [zero_smul, add_zero] at haff
      exact haff.trans h
  have hφ_s : φ (ν s) = 0 := by simp [φ]
  have hφ_t : φ (ν t) = 1 := by simp [φ, d, div_self hd_ne]
  have hno_v : ∀ {a b w : V}, G.Adj a b → φ (ν w) ∉ openSegment ℝ (φ (ν a)) (φ (ν b)) := by
    intro a b w hab hmem
    rw [← hφ_openSeg, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
    exact hiff.2.2.2.1 hab w hmem
  have hdisj_e : ∀ {a b c d' : V}, G.Adj a b → G.Adj c d' → s(a, b) ≠ s(c, d') →
      Disjoint (openSegment ℝ (φ (ν a)) (φ (ν b))) (openSegment ℝ (φ (ν c)) (φ (ν d'))) := by
    intro a b c d' hab hcd hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨w, rfl⟩ : ∃ w : ℂ, φ w = z :=
      ⟨ν s + z * d, by dsimp only [φ]; rw [add_sub_cancel_left, mul_div_cancel_right₀ z hd_ne]⟩
    rw [← hφ_openSeg, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz1 hz2
    exact Set.disjoint_left.mp (hiff.2.2.2.2 hab hcd hne) hz1 hz2
  have hsx_ty : s(s, x) ≠ s(t, y) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hst.ne h1
    · exact htx.ne.symm h2
  have hsy_tx : s(s, y) ≠ s(t, x) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hst.ne h1
    · exact hty.ne.symm h2
  have hmem_ot_back : ∀ {a b : ℂ}, φ a ∈ openTriangle (0 : ℂ) 1 (φ b) →
      a ∈ openTriangle (ν s) (ν t) b := by
    intro a b hmem
    rw [mem_openTriangle_iff] at hmem ⊢
    rcases hmem with ⟨r, u, hr, hu, hru, h⟩
    refine ⟨r, u, hr, hu, hru, hφ_inj ?_⟩
    rw [hφ_affine (1 - r - u) r u (ν s) (ν t) b (by ring), hφ_s, hφ_t]
    exact h
  have hprod_pos : 0 < (φ (ν x)).im * (φ (ν y)).im := by
    rw [hφ_im, hφ_im, div_mul_div_comm]
    exact div_pos hsame (mul_pos hd_ns hd_ns)
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_pos.ne') with hneg | hpos
  · -- Both imaginary parts `< 0`: apply complex conjugation `starRingEnd ℂ`!
    have hy_neg : (φ (ν y)).im < 0 := by nlinarith
    let conj := starRingEnd ℂ
    have hconj_openSeg : ∀ {a b z : ℂ},
        conj z ∈ openSegment ℝ (conj a) (conj b) ↔ z ∈ openSegment ℝ a b := by
      intro a b z
      constructor
      · rintro ⟨r, u, hr, hu, hru, h⟩
        refine ⟨r, u, hr, hu, hru, ?_⟩
        have := congrArg conj h
        simpa [conj, map_add, Complex.real_smul, map_mul] using this
      · rintro ⟨r, u, hr, hu, hru, rfl⟩
        exact ⟨r, u, hr, hu, hru, by simp [conj, map_add, Complex.real_smul, map_mul]⟩
    have hres := same_halfplane_triangle_nest
      (p := conj (φ (ν x))) (q := conj (φ (ν y)))
      (by simp [conj]; linarith) (by simp [conj]; linarith)
      (fun h ↦ hxy (hiff.1 (hφ_inj (by have := congrArg conj h; simpa [conj] using this))))
      (by rw [← map_zero conj, hconj_openSeg, ← hφ_s]; exact hno_v hsy)
      (by rw [← map_zero conj, hconj_openSeg, ← hφ_s]; exact hno_v hsx)
      (by rw [← map_one conj, hconj_openSeg, ← hφ_t]; exact hno_v hty)
      (by rw [← map_one conj, hconj_openSeg, ← hφ_t]; exact hno_v htx)
      (Set.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [← map_zero conj] at h1; rw [← map_one conj] at h2
        have h1' : conj z ∈ openSegment ℝ (φ (ν s)) (φ (ν x)) := by
          rw [hφ_s, ← hconj_openSeg]; simpa [conj] using h1
        have h2' : conj z ∈ openSegment ℝ (φ (ν t)) (φ (ν y)) := by
          rw [hφ_t, ← hconj_openSeg]; simpa [conj] using h2
        exact Set.disjoint_left.mp (hdisj_e hsx hty hsx_ty) h1' h2')
      (Set.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [← map_zero conj] at h1; rw [← map_one conj] at h2
        have h1' : conj z ∈ openSegment ℝ (φ (ν s)) (φ (ν y)) := by
          rw [hφ_s, ← hconj_openSeg]; simpa [conj] using h1
        have h2' : conj z ∈ openSegment ℝ (φ (ν t)) (φ (ν x)) := by
          rw [hφ_t, ← hconj_openSeg]; simpa [conj] using h2
        exact Set.disjoint_left.mp (hdisj_e hsy htx hsy_tx) h1' h2')
    rcases hres with h | h
    · left; apply hmem_ot_back
      rw [mem_openTriangle_iff] at h ⊢
      rcases h with ⟨r, u, hr, hu, hru, heq⟩
      refine ⟨r, u, hr, hu, hru, ?_⟩
      have := congrArg conj heq
      simpa [conj, map_add, Complex.real_smul, map_mul] using this
    · right; apply hmem_ot_back
      rw [mem_openTriangle_iff] at h ⊢
      rcases h with ⟨r, u, hr, hu, hru, heq⟩
      refine ⟨r, u, hr, hu, hru, ?_⟩
      have := congrArg conj heq
      simpa [conj, map_add, Complex.real_smul, map_mul] using this
  · have hy_pos : 0 < (φ (ν y)).im := by nlinarith
    have hres := same_halfplane_triangle_nest hpos hy_pos
      (hφ_inj.ne (hiff.1.ne hxy))
      (by rw [← hφ_s]; exact hno_v hsy)
      (by rw [← hφ_s]; exact hno_v hsx)
      (by rw [← hφ_t]; exact hno_v hty)
      (by rw [← hφ_t]; exact hno_v htx)
      (by rw [← hφ_s, ← hφ_t]; exact hdisj_e hsx hty hsx_ty)
      (by rw [← hφ_s, ← hφ_t]; exact hdisj_e hsy htx hsy_tx)
    rcases hres with h | h
    · exact Or.inl (hmem_ot_back h)
    · exact Or.inr (hmem_ot_back h)

/-- Helper: in any straight-line planar drawing of `G`, any triangle `(a, b, c)` has nonzero
`cross2D`. -/
theorem triangle_cross2D_ne_zero {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    SimpleGraph.cross2D (ν b - ν a) (ν c - ν a) ≠ 0 := by
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  intro h0
  have hba_ne : ν b - ν a ≠ 0 := sub_ne_zero.mpr (hiff.1.ne hab.ne.symm)
  obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul hba_ne).mp h0
  have hc_eq : ν c = (1 - t) • ν a + t • ν b := by
    calc ν c = ν a + (ν c - ν a) := by abel
      _ = ν a + t • (ν b - ν a) := by rw [ht]
      _ = (1 - t) • ν a + t • ν b := by module
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · -- `t < 0`: `ν a ∈ openSegment (ν c) (ν b)`!
    have hmem : ν a ∈ openSegment ℝ (ν c) (ν b) := by
      refine ⟨1 / (1 - t), -t / (1 - t), div_pos one_pos (by linarith),
        div_pos (by linarith) (by linarith), ?_, ?_⟩
      · field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
      · rw [hc_eq, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        have h1 : (1 / (1 - t)) * (1 - t) = 1 := by field_simp [show (1 - t : ℝ) ≠ 0 by linarith]
        have h2 : (1 / (1 - t)) * t + -t / (1 - t) = 0 := by
          field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
        rw [h1, h2, one_smul, zero_smul, add_zero]
    rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
    exact hiff.2.2.2.1 hbc.symm a hmem
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at hc_eq; exact hca.ne (hiff.1 hc_eq)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hmem : ν c ∈ openSegment ℝ (ν a) (ν b) :=
      ⟨1 - t, t, by linarith, ht0, by ring, hc_eq.symm⟩
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
      exact hiff.2.2.2.1 hab c hmem
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hc_eq
      exact hbc.ne.symm (hiff.1 hc_eq)
    · -- `t > 1`: `ν b ∈ openSegment (ν a) (ν c)`!
      have hmem : ν b ∈ openSegment ℝ (ν a) (ν c) := by
        refine ⟨1 - 1 / t, 1 / t, sub_pos.mpr ((div_lt_one ht0).mpr ht1), by positivity, by ring,
          ?_⟩
        rw [hc_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have h1 : 1 - 1 / t + (1 / t) * (1 - t) = 0 := by field_simp [ht0.ne']; ring
        have h2 : (1 / t) * t = 1 := by field_simp [ht0.ne']
        rw [h1, h2, zero_smul, zero_add, one_smul]
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
      exact hiff.2.2.2.1 hca.symm b hmem

/-- Helper: if an edge `(u, v)` of a straight-line planar drawing avoids a triangle `(a, b, c)`
(neither `u` nor `v` is in `{a, b, c}`), then `ν u` and `ν v` lie on the same side of the triangle
boundary `∂(a, b, c)` (both in `openTriangle`, or both in `jordanOutside`). -/
private lemma adj_same_side_of_triangle {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {a b c u v : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (huv : G.Adj u v)
    (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c) (hv : v ≠ a ∧ v ≠ b ∧ v ≠ c) :
    (ν u ∈ openTriangle (ν a) (ν b) (ν c) → ν v ∈ openTriangle (ν a) (ν b) (ν c)) ∧
    (ν u ∈ TauCeti.jordanOutside (segment ℝ (ν a) (ν b) ∪ segment ℝ (ν b) (ν c) ∪
      segment ℝ (ν c) (ν a)) →
     ν v ∈ TauCeti.jordanOutside (segment ℝ (ν a) (ν b) ∪ segment ℝ (ν b) (ν c) ∪
      segment ℝ (ν c) (ν a))) := by
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  have hcr := triangle_cross2D_ne_zero hE hab hbc hca
  set K := segment ℝ (ν a) (ν b) ∪ segment ℝ (ν b) (ν c) ∪ segment ℝ (ν c) (ν a)
  have hJ : TauCeti.IsJordanCurve K := by
    have h := hE.isJordanCurve_triangle hab hbc hca
    simpa only [K, _root_.Path.range_segment] using h
  obtain ⟨hJin, _⟩ := jordanInside_and_filledHull_triangle hcr hJ
  have hdisj_seg : ∀ {x y : V}, G.Adj x y → (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      Disjoint (segment ℝ (ν u) (ν v)) (segment ℝ (ν x) (ν y)) := by
    intro x y hxy hx hy
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hz_ne_u : z ≠ ν u := by
      rintro rfl
      have hne_ux : u ≠ x := by rcases hx with rfl | rfl | rfl <;> tauto
      have hne_uy : u ≠ y := by rcases hy with rfl | rfl | rfl <;> tauto
      have hopen : ν u ∈ openSegment ℝ (ν x) (ν y) := by
        rcases hz2 with ⟨r, s, hr, hs, hrs, heq⟩
        refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hne_uy (hiff.1 ?_),
          lt_of_le_of_ne hs fun h0 ↦ hne_ux (hiff.1 ?_), hrs, heq⟩
        · rw [← heq, ← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
        · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
      exact hiff.2.2.2.1 hxy u hopen
    have hz_ne_v : z ≠ ν v := by
      rintro rfl
      have hne_vx : v ≠ x := by rcases hx with rfl | rfl | rfl <;> tauto
      have hne_vy : v ≠ y := by rcases hy with rfl | rfl | rfl <;> tauto
      have hopen : ν v ∈ openSegment ℝ (ν x) (ν y) := by
        rcases hz2 with ⟨r, s, hr, hs, hrs, heq⟩
        refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hne_vy (hiff.1 ?_),
          lt_of_le_of_ne hs fun h0 ↦ hne_vx (hiff.1 ?_), hrs, heq⟩
        · rw [← heq, ← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
        · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
      rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
      exact hiff.2.2.2.1 hxy v hopen
    have hz_open1 : z ∈ openSegment ℝ (ν u) (ν v) := by
      rcases hz1 with ⟨r, s, hr, hs, hrs, heq⟩
      refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hz_ne_v ?_,
        lt_of_le_of_ne hs fun h0 ↦ hz_ne_u ?_, hrs, heq⟩
      · rw [← heq, ← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
      · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
    by_cases hzx : z = ν x
    · rw [hzx, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz_open1
      exact hiff.2.2.2.1 huv x hz_open1
    · by_cases hzy : z = ν y
      · rw [hzy, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz_open1
        exact hiff.2.2.2.1 huv y hz_open1
      · have hz_open2 : z ∈ openSegment ℝ (ν x) (ν y) := by
          rcases hz2 with ⟨r, s, hr, hs, hrs, heq⟩
          refine ⟨r, s, lt_of_le_of_ne hr fun h0 ↦ hzy ?_,
            lt_of_le_of_ne hs fun h0 ↦ hzx ?_, hrs, heq⟩
          · rw [← heq, ← h0, zero_smul, zero_add, show s = 1 by linarith, one_smul]
          · rw [← heq, ← h0, zero_smul, add_zero, show r = 1 by linarith, one_smul]
        have hne_e : s(u, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rcases hx with rfl | rfl | rfl <;> tauto
          · rcases hy with rfl | rfl | rfl <;> tauto
        rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz_open1 hz_open2
        exact Set.disjoint_left.mp (hiff.2.2.2.2 huv hxy hne_e) hz_open1 hz_open2
  have hdisjK : Disjoint (segment ℝ (ν u) (ν v)) K :=
    (hdisj_seg hab (Or.inl rfl) (Or.inr (Or.inl rfl))).union_right
      (hdisj_seg hbc (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))) |>.union_right
      (hdisj_seg hca (Or.inr (Or.inr rfl)) (Or.inl rfl))
  have hpre : IsPreconnected (segment ℝ (ν u) (ν v)) := (convex_segment (ν u) (ν v)).isPreconnected
  rcases hJ.subset_jordanInside_or_jordanOutside hpre hdisjK with hin | hout
  · constructor
    · intro _; rw [← hJin]; exact hin (right_mem_segment ℝ _ _)
    · intro hu_out
      exact absurd (hin (left_mem_segment ℝ _ _))
        ((TauCeti.disjoint_jordanInside_jordanOutside K).notMem_of_mem_right hu_out)
  · constructor
    · intro hu_in
      rw [← hJin] at hu_in
      exact absurd hu_in ((TauCeti.disjoint_jordanInside_jordanOutside K).notMem_of_mem_right
        (hout (left_mem_segment ℝ _ _)))
    · intro _; exact hout (right_mem_segment ℝ _ _)

/-! ### 4. Theorem 4 for `boundedBandwidthSPGraph n` -/

/-- If `A, B, C` are non-collinear, `z ∈ {A, B}`, `u, v ∈ openTriangle A B C`, and either
`w ∈ openTriangle A B C` or (`w = B` and `z = A`), then `z ∉ convexHull ℝ {u, v, w}`. -/
private lemma corner_notMem_convexHull_of_openTriangle {A B C u v w z : ℂ}
    (hcr : SimpleGraph.cross2D (B - A) (C - A) ≠ 0)
    (hz : z = A ∨ z = B)
    (hu : u ∈ openTriangle A B C) (hv : v ∈ openTriangle A B C)
    (hw : w ∈ openTriangle A B C ∨ (w = B ∧ z = A)) :
    z ∉ convexHull ℝ ({u, v, w} : Set ℂ) := by
  intro hmem
  rw [mem_convexHull_triple_iff] at hmem
  rcases hmem with ⟨α, β, γ, hα, hβ, hγ, hsum, hcomb⟩
  set C₀ := SimpleGraph.cross2D (B - A) (C - A)
  let f : ℂ → ℝ := fun x ↦ C₀ * SimpleGraph.cross2D (B - A) (x - A)
  have hf_ot : ∀ {x : ℂ}, x ∈ openTriangle A B C → 0 < f x := by
    intro x hx; rw [mem_openTriangle_iff] at hx
    rcases hx with ⟨r, s, _, hs, _, rfl⟩
    have hlin : (1 - r - s) • A + r • B + s • C - A = r • (B - A) + s • (C - A) := by module
    dsimp only [f]; rw [hlin]
    have hcr_eq : SimpleGraph.cross2D (B - A) (r • (B - A) + s • (C - A)) = s * C₀ := by
      simp only [C₀, SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]; ring
    rw [hcr_eq]; nlinarith [sq_pos_of_ne_zero hcr]
  have hf_A : f A = 0 := by simp [f, SimpleGraph.cross2D_def]
  have hf_B : f B = 0 := by simp only [f, SimpleGraph.cross2D_def]; ring
  have hf_z : f z = 0 := hz.elim (fun h ↦ h ▸ hf_A) (fun h ↦ h ▸ hf_B)
  have hlin0 : α • u + β • v + γ • w - A = α • (u - A) + β • (v - A) + γ • (w - A) := by
    calc α • u + β • v + γ • w - A = α • u + β • v + γ • w - (α + β + γ) • A := by
            rw [hsum, one_smul]
      _ = α • (u - A) + β • (v - A) + γ • (w - A) := by module
  have hf_comb : f z = α * f u + β * f v + γ * f w := by
    dsimp only [f]; rw [← hcomb, hlin0]
    simp only [SimpleGraph.cross2D_def, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]; ring
  have hfu := hf_ot hu; have hfv := hf_ot hv
  rw [hf_z] at hf_comb
  rcases hw with hw_ot | ⟨rfl, rfl⟩
  · have hfw := hf_ot hw_ot
    have hm_pos : 0 < min (f u) (min (f v) (f w)) := lt_min hfu (lt_min hfv hfw)
    have h1 : min (f u) (min (f v) (f w)) ≤ f u := min_le_left _ _
    have h2 : min (f u) (min (f v) (f w)) ≤ f v := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : min (f u) (min (f v) (f w)) ≤ f w := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  · rw [hf_B, mul_zero, add_zero] at hf_comb
    have hα0 : α = 0 := by nlinarith
    have hβ0 : β = 0 := by nlinarith
    have hγ1 : γ = 1 := by linarith
    rw [hα0, hβ0, hγ1, zero_smul, zero_smul, zero_add, zero_add, one_smul] at hcomb
    dsimp only [C₀] at hcr
    rw [hcomb, sub_self] at hcr
    exact hcr (by simp [SimpleGraph.cross2D_def])

/-- Disjointness of two distinct interior chain triangles in the enclosed branch of
`spTriangleChainAux k r`. -/
private lemma spChain_triangles_disjoint {k r : ℕ} (hk : 1 ≤ k) {p : Fin (2 + 6 * k + r) → ℍ}
    (hE : (spTriangleChainAux k r).IsPlanarDrawing (parabolaMap ∘ p)
      (fun u v _ ↦ _root_.Path.segment (parabolaMap (p u)) (parabolaMap (p v))))
    (bOut bIn : Fin 3)
    (hsa : (spTriangleChainAux k r).Adj ⟨0, by omega⟩ ⟨2 + 2 * k * bIn.val, by
      have := bIn.isLt; nlinarith⟩)
    (hcrOut : SimpleGraph.cross2D
      (parabolaMap (p ⟨1, by omega⟩) - parabolaMap (p ⟨0, by omega⟩))
      (parabolaMap (p ⟨2 + 2 * k * bOut.val, by have := bOut.isLt; nlinarith⟩) -
        parabolaMap (p ⟨0, by omega⟩)) ≠ 0)
    (huw : ∀ j : Fin k, (spTriangleChainAux k r).Adj
      ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := bIn.isLt; have := j.isLt; nlinarith⟩
      ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := bIn.isLt; have := j.isLt; nlinarith⟩)
    (hwn : ∀ j : Fin k, (spTriangleChainAux k r).Adj
      ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := bIn.isLt; have := j.isLt; nlinarith⟩
      (if h : j.val + 1 < k then
        ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by have := bIn.isLt; nlinarith⟩
      else ⟨1, by omega⟩))
    (hun : ∀ j : Fin k, (spTriangleChainAux k r).Adj
      ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := bIn.isLt; have := j.isLt; nlinarith⟩
      (if h : j.val + 1 < k then
        ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by have := bIn.isLt; nlinarith⟩
      else ⟨1, by omega⟩))
    (hu_ot : ∀ j : Fin k,
      parabolaMap (p ⟨2 + 2 * k * bIn.val + 2 * j.val, by
        have := bIn.isLt; have := j.isLt; nlinarith⟩) ∈
      openTriangle (parabolaMap (p ⟨0, by omega⟩)) (parabolaMap (p ⟨1, by omega⟩))
        (parabolaMap (p ⟨2 + 2 * k * bOut.val, by have := bOut.isLt; nlinarith⟩)))
    (hw_ot : ∀ j : Fin k,
      parabolaMap (p ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by
        have := bIn.isLt; have := j.isLt; nlinarith⟩) ∈
      openTriangle (parabolaMap (p ⟨0, by omega⟩)) (parabolaMap (p ⟨1, by omega⟩))
        (parabolaMap (p ⟨2 + 2 * k * bOut.val, by have := bOut.isLt; nlinarith⟩)))
    {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    let uIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := bIn.isLt; have := j.isLt; nlinarith⟩
    let wIn (j : Fin k) : Fin (2 + 6 * k + r) :=
      ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := bIn.isLt; have := j.isLt; nlinarith⟩
    let uNext (j : Fin k) : Fin (2 + 6 * k + r) :=
      if h : j.val + 1 < k then
        ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by have := bIn.isLt; nlinarith⟩
      else ⟨1, by omega⟩
    Disjoint
      (openTriangle (parabolaMap (p (uIn j₁))) (parabolaMap (p (wIn j₁)))
        (parabolaMap (p (uNext j₁))))
      (openTriangle (parabolaMap (p (uIn j₂))) (parabolaMap (p (wIn j₂)))
        (parabolaMap (p (uNext j₂)))) := by
  intro uIn wIn uNext
  let ν : Fin (2 + 6 * k + r) → ℂ := fun v ↦ parabolaMap (p v)
  let s : Fin (2 + 6 * k + r) := ⟨0, by omega⟩
  let t : Fin (2 + 6 * k + r) := ⟨1, by omega⟩
  let aOut : Fin (2 + 6 * k + r) := ⟨2 + 2 * k * bOut.val, by have := bOut.isLt; nlinarith⟩
  let triCurve (j : Fin k) : Set ℂ :=
    segment ℝ (ν (uIn j)) (ν (wIn j)) ∪ segment ℝ (ν (wIn j)) (ν (uNext j)) ∪
    segment ℝ (ν (uNext j)) (ν (uIn j))
  have htri_J : ∀ j : Fin k, TauCeti.IsJordanCurve (triCurve j) ∧
      TauCeti.jordanInside (triCurve j) = openTriangle (ν (uIn j)) (ν (wIn j)) (ν (uNext j)) ∧
      TauCeti.filledHull (triCurve j) = convexHull ℝ {ν (uIn j), ν (wIn j), ν (uNext j)} := by
    intro j
    have hcr := triangle_cross2D_ne_zero hE (huw j) (hwn j) (hun j).symm
    have hJ : TauCeti.IsJordanCurve (triCurve j) := by
      have h := hE.isJordanCurve_triangle (huw j) (hwn j) (hun j).symm
      simpa only [triCurve, _root_.Path.range_segment] using h
    obtain ⟨hJin, hJfh⟩ := jordanInside_and_filledHull_triangle hcr hJ
    exact ⟨hJ, hJin, hJfh⟩
  have hs_out : ∀ j : Fin k, ν s ∈ TauCeti.jordanOutside (triCurve j) := fun j ↦ by
    rw [TauCeti.mem_jordanOutside_iff, (htri_J j).2.2]
    refine corner_notMem_convexHull_of_openTriangle hcrOut (Or.inl rfl) (hu_ot j) (hw_ot j) ?_
    by_cases hlt : j.val + 1 < k
    · left; have heq : uNext j = uIn ⟨j.val + 1, hlt⟩ := by
        ext; dsimp only [uNext, uIn]; simp only [hlt, ↓reduceDIte]
      rw [heq]; exact hu_ot ⟨j.val + 1, hlt⟩
    · right; refine ⟨?_, rfl⟩
      have heq : uNext j = t := by dsimp only [uNext, t]; simp only [hlt, ↓reduceDIte]
      rw [heq]
  have ht_out : ∀ j : Fin k, j.val + 1 < k → ν t ∈ TauCeti.jordanOutside (triCurve j) := by
    intro j hlt
    rw [TauCeti.mem_jordanOutside_iff, (htri_J j).2.2]
    have heq : uNext j = uIn ⟨j.val + 1, hlt⟩ := by
      ext; dsimp only [uNext, uIn]; simp only [hlt, ↓reduceDIte]
    exact corner_notMem_convexHull_of_openTriangle hcrOut (Or.inr rfl) (hu_ot j) (hw_ot j)
      (Or.inl (by rw [heq]; exact hu_ot ⟨j.val + 1, hlt⟩))
  -- Generic walk-outside lemma: for any `jRef` and any vertex `x` of `Δ_{jOther}` (`jOther ≠ jRef`)
  -- avoiding `{uIn jRef, wIn jRef, uNext jRef}`, we have `ν x ∈ jordanOutside (triCurve jRef)`!
  have hwalk_out : ∀ (jRef jOther : Fin k), jOther ≠ jRef →
      ∀ x : Fin (2 + 6 * k + r),
        (x = uIn jOther ∨ x = wIn jOther ∨ x = uNext jOther) →
        x ≠ uIn jRef ∧ x ≠ wIn jRef ∧ x ≠ uNext jRef →
        ν x ∈ TauCeti.jordanOutside (triCurve jRef) := by
    intro jRef jOther hne' x hx hav
    have hne_val : jOther.val ≠ jRef.val := Fin.val_ne_of_ne hne'
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · -- `jOther < jRef`: walk from `s → uIn 0 → ... → uIn jOther`!
      have hs_av : s ≠ uIn jRef ∧ s ≠ wIn jRef ∧ s ≠ uNext jRef := by
        refine ⟨?_, ?_, ?_⟩ <;> (
          intro h; have hv := congrArg Fin.val h
          dsimp only [s, uIn, wIn, uNext] at hv; try simp only [apply_dite Fin.val] at hv
          try split_ifs at hv) <;> omega
      have hu_av : ∀ m : Fin k, m.val < jRef.val →
          uIn m ≠ uIn jRef ∧ uIn m ≠ wIn jRef ∧ uIn m ≠ uNext jRef := fun m hm ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> (
          intro h; have hv := congrArg Fin.val h
          dsimp only [uIn, wIn, uNext] at hv; try simp only [apply_dite Fin.val] at hv
          try split_ifs at hv) <;> omega
      have hu_o : ∀ m : ℕ, ∀ (hm : m < k), m < jRef.val →
          ν (uIn ⟨m, hm⟩) ∈ TauCeti.jordanOutside (triCurve jRef) := by
        intro m
        induction m with
        | zero =>
          intro hm hlt0
          have hadj : (spTriangleChainAux k r).Adj s (uIn ⟨0, hm⟩) := by
            have : uIn ⟨0, hm⟩ = ⟨2 + 2 * k * bIn.val, by have := bIn.isLt; nlinarith⟩ := by
              ext; simp [uIn]
            rw [this]; exact hsa
          exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm hadj
            hs_av (hu_av ⟨0, hm⟩ hlt0)).2 (hs_out jRef)
        | succ m ih =>
          intro hm hltm
          have hprev := ih (by omega) (by omega)
          have hadj : (spTriangleChainAux k r).Adj (uIn ⟨m, by omega⟩) (uIn ⟨m + 1, hm⟩) := by
            have h1 : (spTriangleChainAux k r).Adj (uIn ⟨m, by omega⟩) (uNext ⟨m, by omega⟩) :=
              hun ⟨m, by omega⟩
            have h2 : uNext ⟨m, by omega⟩ = uIn ⟨m + 1, hm⟩ := by ext; simp [uNext, uIn, hm]
            rwa [h2] at h1
          exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm hadj
            (hu_av ⟨m, by omega⟩ (by dsimp; omega)) (hu_av ⟨m + 1, hm⟩ hltm)).2 hprev
      rcases hx with rfl | rfl | rfl
      · exact hu_o jOther.val jOther.isLt hlt
      · exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm (huw jOther)
          (hu_av jOther hlt) hav).2 (hu_o jOther.val jOther.isLt hlt)
      · have hlt' : jOther.val + 1 < k := by omega
        have heq : uNext jOther = uIn ⟨jOther.val + 1, hlt'⟩ := by
          ext; dsimp only [uNext, uIn]; simp only [hlt', ↓reduceDIte]
        have hlt2 : jOther.val + 1 < jRef.val := by
          by_contra hge
          have heq' : jOther.val + 1 = jRef.val := by omega
          apply hav.1; rw [heq]; ext; simp [uIn, heq']
        rw [heq]; exact hu_o (jOther.val + 1) hlt' hlt2
    · -- `jRef < jOther`: walk backward from `t` to `uNext m` (`jRef < m`)!
      have hltRef : jRef.val + 1 < k := by omega
      have ht_av : t ≠ uIn jRef ∧ t ≠ wIn jRef ∧ t ≠ uNext jRef := by
        refine ⟨?_, ?_, ?_⟩ <;> (
          intro h; have hv := congrArg Fin.val h
          dsimp only [t, uIn, wIn, uNext] at hv; try simp only [apply_dite Fin.val] at hv
          try simp only [hltRef, ↓reduceDIte] at hv) <;> omega
      have hu_av_gt : ∀ m : Fin k, jRef.val + 1 < m.val →
          uIn m ≠ uIn jRef ∧ uIn m ≠ wIn jRef ∧ uIn m ≠ uNext jRef := fun m hm ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> (
          intro h; have hv := congrArg Fin.val h
          dsimp only [uIn, wIn, uNext] at hv; try simp only [apply_dite Fin.val] at hv
          try simp only [hltRef, ↓reduceDIte] at hv) <;> omega
      have hunext_o : ∀ m : ℕ, ∀ (hm : m < k), jRef.val < m →
          ν (uNext ⟨m, hm⟩) ∈ TauCeti.jordanOutside (triCurve jRef) := by
        intro m hm hgt'
        have hdec : ∀ d : ℕ, ∀ (hd : k - 1 - d < k), jRef.val < k - 1 - d →
            ν (uNext ⟨k - 1 - d, hd⟩) ∈ TauCeti.jordanOutside (triCurve jRef) := by
          intro d
          induction d with
          | zero =>
            intro hd _
            have heq : uNext ⟨k - 1 - 0, hd⟩ = t := by
              dsimp only [uNext, t]
              simp only [show ¬ ((⟨k - 1 - 0, hd⟩ : Fin k).val + 1 < k) by dsimp; omega,
                ↓reduceDIte]
            rw [heq]; exact ht_out jRef hltRef
          | succ d ih =>
            intro hd hgt''
            have hnext_eq : uNext ⟨k - 1 - (d + 1), hd⟩ = uIn ⟨k - 1 - d, by omega⟩ := by
              ext; dsimp only [uNext, uIn]; simp only [apply_dite Fin.val]
              split_ifs <;> omega
            rw [hnext_eq]
            have hprev := ih (by omega) (by omega)
            have h_av_prev : uNext ⟨k - 1 - d, by omega⟩ ≠ uIn jRef ∧
                uNext ⟨k - 1 - d, by omega⟩ ≠ wIn jRef ∧
                uNext ⟨k - 1 - d, by omega⟩ ≠ uNext jRef := by
              by_cases hlt' : k - 1 - d + 1 < k
              · have heq' : uNext ⟨k - 1 - d, by omega⟩ = uIn ⟨k - 1 - d + 1, hlt'⟩ := by
                  ext; dsimp only [uNext, uIn]; simp only [hlt', ↓reduceDIte]
                rw [heq']; exact hu_av_gt ⟨k - 1 - d + 1, hlt'⟩ (by dsimp; omega)
              · have heq' : uNext ⟨k - 1 - d, by omega⟩ = t := by
                  dsimp only [uNext, t]
                  simp only [show ¬ ((⟨k - 1 - d, by omega⟩ : Fin k).val + 1 < k) by
                    dsimp; omega, ↓reduceDIte]
                rw [heq']; exact ht_av
            exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm
              (hun ⟨k - 1 - d, by omega⟩).symm h_av_prev
              (hu_av_gt ⟨k - 1 - d, by omega⟩ (by dsimp; omega))).2 hprev
        have h1 := hdec (k - 1 - m) (by omega) (by omega)
        have hfin : (⟨k - 1 - (k - 1 - m), by omega⟩ : Fin k) = ⟨m, hm⟩ := by ext; dsimp; omega
        rwa [hfin] at h1
      have hnext_av : uNext jOther ≠ uIn jRef ∧ uNext jOther ≠ wIn jRef ∧
          uNext jOther ≠ uNext jRef := by
        by_cases hlt' : jOther.val + 1 < k
        · have heq' : uNext jOther = uIn ⟨jOther.val + 1, hlt'⟩ := by
            ext; dsimp only [uNext, uIn]; simp only [hlt', ↓reduceDIte]
          rw [heq']; exact hu_av_gt ⟨jOther.val + 1, hlt'⟩ (by dsimp; omega)
        · have heq' : uNext jOther = t := by
            dsimp only [uNext, t]; simp only [hlt', ↓reduceDIte]
          rw [heq']; exact ht_av
      rcases hx with rfl | rfl | rfl
      · exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm (hun jOther).symm
          hnext_av hav).2 (hunext_o jOther.val jOther.isLt hgt)
      · exact (adj_same_side_of_triangle hE (huw jRef) (hwn jRef) (hun jRef).symm (hwn jOther).symm
          hnext_av hav).2 (hunext_o jOther.val jOther.isLt hgt)
      · exact hunext_o jOther.val jOther.isLt hgt
  -- Apply `hwalk_out` to get `ν (wIn j₂) ∈ jordanOutside (triCurve j₁)`!
  have hw2_av1 : wIn j₂ ≠ uIn j₁ ∧ wIn j₂ ≠ wIn j₁ ∧ wIn j₂ ≠ uNext j₁ := by
    have hne_v : j₂.val ≠ j₁.val := Fin.val_ne_of_ne hne.symm
    refine ⟨?_, ?_, ?_⟩ <;> (
      intro h; have hv := congrArg Fin.val h
      dsimp only [uIn, wIn, uNext] at hv; try simp only [apply_dite Fin.val] at hv
      try split_ifs at hv) <;> omega
  have hw2_out : ν (wIn j₂) ∈ TauCeti.jordanOutside (triCurve j₁) :=
    hwalk_out j₁ j₂ hne.symm (wIn j₂) (Or.inr (Or.inl rfl)) hw2_av1
  -- Show `openTriangle Δ_{j₂}` is disjoint from `triCurve j₁`!
  have hJ1 := (htri_J j₁).1; have hJin1 := (htri_J j₁).2.1
  have hJ2 := (htri_J j₂).1; have hJin2 := (htri_J j₂).2.1; have hJfh2 := (htri_J j₂).2.2
  have hv_not_ot2 : ∀ x : Fin (2 + 6 * k + r),
      (x = uIn j₁ ∨ x = wIn j₁ ∨ x = uNext j₁) →
        ν x ∉ openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂)) := by
    intro x hx
    rw [← hJin2]
    by_cases hmem2 : x = uIn j₂ ∨ x = wIn j₂ ∨ x = uNext j₂
    · have hK2 : ν x ∈ triCurve j₂ := by
        rcases hmem2 with rfl | rfl | rfl
        · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        · exact Or.inr (left_mem_segment ℝ _ _)
      exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_right hK2
    · push Not at hmem2
      exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right
        (hwalk_out j₂ j₁ hne x hx hmem2)
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  have hEdgeDisj : ∀ {a b : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj a b →
      s(a, b) ≠ s(uIn j₂, wIn j₂) → s(a, b) ≠ s(wIn j₂, uNext j₂) →
      s(a, b) ≠ s(uNext j₂, uIn j₂) →
      Disjoint (openSegment ℝ (ν a) (ν b)) (triCurve j₂) := by
    intro a b hab h1 h2 h3
    have hseg : ∀ {x y : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj x y →
        s(a, b) ≠ s(x, y) → Disjoint (openSegment ℝ (ν a) (ν b)) (segment ℝ (ν x) (ν y)) := by
      intro x y hxy hne_e
      rw [Set.disjoint_left]
      intro z hz1 hz2
      by_cases hzx : z = ν x
      · rw [hzx, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz1
        exact hiff.2.2.2.1 hab x hz1
      · by_cases hzy : z = ν y
        · rw [hzy, ← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz1
          exact hiff.2.2.2.1 hab y hz1
        · have hz2' : z ∈ openSegment ℝ (ν x) (ν y) := by
            rcases hz2 with ⟨r, u, hr, hu, hru, heq⟩
            refine ⟨r, u, lt_of_le_of_ne hr fun h0 ↦ hzy ?_,
              lt_of_le_of_ne hu fun h0 ↦ hzx ?_, hru, heq⟩
            · exact heq.symm.trans (by rw [← h0, zero_smul, zero_add, show u = 1 by linarith,
                one_smul])
            · exact heq.symm.trans (by rw [← h0, zero_smul, add_zero, show r = 1 by linarith,
                one_smul])
          rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hz1 hz2'
          exact Set.disjoint_left.mp (hiff.2.2.2.2 hab hxy hne_e) hz1 hz2'
    exact ((hseg (huw j₂) h1).union_right (hseg (hwn j₂) h2)).union_right
      (hseg (hun j₂).symm h3)
  have hcl_fh2 : IsClosed (TauCeti.filledHull (triCurve j₂)) := by
    rw [hJfh2]
    exact ((((Set.finite_singleton _).insert _).insert _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hseg_disj_ot2 : ∀ {a b : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj a b →
      (a = uIn j₁ ∨ a = wIn j₁ ∨ a = uNext j₁) → (b = uIn j₁ ∨ b = wIn j₁ ∨ b = uNext j₁) →
      s(a, b) ≠ s(uIn j₂, wIn j₂) → s(a, b) ≠ s(wIn j₂, uNext j₂) →
      s(a, b) ≠ s(uNext j₂, uIn j₂) →
      Disjoint (openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂)))
        (segment ℝ (ν a) (ν b)) := by
    intro a b hab ha hb h1 h2 h3
    rw [Set.disjoint_left]
    intro z hz_ot hz_seg
    by_cases hza : z = ν a
    · exact hv_not_ot2 a ha (hza ▸ hz_ot)
    · by_cases hzb : z = ν b
      · exact hv_not_ot2 b hb (hzb ▸ hz_ot)
      · have hz_open : z ∈ openSegment ℝ (ν a) (ν b) := by
          rcases hz_seg with ⟨r, u, hr, hu, hru, heq⟩
          refine ⟨r, u, lt_of_le_of_ne hr fun h0 ↦ hzb ?_,
            lt_of_le_of_ne hu fun h0 ↦ hza ?_, hru, heq⟩
          · exact heq.symm.trans (by rw [← h0, zero_smul, zero_add, show u = 1 by linarith,
              one_smul])
          · exact heq.symm.trans (by rw [← h0, zero_smul, add_zero, show r = 1 by linarith,
              one_smul])
        have hdisjK2 := hEdgeDisj hab h1 h2 h3
        have hpre : IsPreconnected (openSegment ℝ (ν a) (ν b)) := by
          rw [← SimpleGraph.segment_image_Ioo_eq_openSegment]
          exact isPreconnected_Ioo.image _
            (_root_.Path.segment (ν a) (ν b)).continuous.continuousOn
        rcases hJ2.subset_jordanInside_or_jordanOutside hpre hdisjK2 with hin | hout
        · have hend_mem : ∀ w : Fin (2 + 6 * k + r),
              (w = uIn j₁ ∨ w = wIn j₁ ∨ w = uNext j₁) →
              ν w ∈ closure (openSegment ℝ (ν a) (ν b)) →
              w = uIn j₂ ∨ w = wIn j₂ ∨ w = uNext j₂ := by
            intro w hw_tri hw_cl
            have hmem_fh : ν w ∈ TauCeti.filledHull (triCurve j₂) :=
              hcl_fh2.closure_subset_iff.mpr
                (hin.trans (TauCeti.jordanInside_subset_filledHull _)) hw_cl
            have hnot_in : ν w ∉ TauCeti.jordanInside (triCurve j₂) := by
              rw [hJin2]; exact hv_not_ot2 w hw_tri
            have hmem_K2 : ν w ∈ triCurve j₂ := by
              by_contra hnotK2
              exact hnot_in (TauCeti.mem_jordanInside_iff.mpr ⟨hmem_fh, hnotK2⟩)
            have hon_seg : ∀ {x y : Fin (2 + 6 * k + r)}, (spTriangleChainAux k r).Adj x y →
                ν w ∈ segment ℝ (ν x) (ν y) → w = x ∨ w = y := by
              intro x y hxy hseg
              by_cases hwx : w = x
              · exact Or.inl hwx
              · by_cases hwy : w = y
                · exact Or.inr hwy
                · exfalso
                  have hopen : ν w ∈ openSegment ℝ (ν x) (ν y) := by
                    rcases hseg with ⟨r, u, hr, hu, hru, heq⟩
                    refine ⟨r, u, lt_of_le_of_ne hr fun h0 ↦ hwy (hiff.1 ?_),
                      lt_of_le_of_ne hu fun h0 ↦ hwx (hiff.1 ?_), hru, heq⟩
                    · exact heq.symm.trans (by rw [← h0, zero_smul, zero_add,
                        show u = 1 by linarith, one_smul]; rfl)
                    · exact heq.symm.trans (by rw [← h0, zero_smul, add_zero,
                        show r = 1 by linarith, one_smul]; rfl)
                  rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hopen
                  exact hiff.2.2.2.1 hxy w hopen
            rcases hmem_K2 with (hs1 | hs2) | hs3
            · rcases hon_seg (huw j₂) hs1 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
            · rcases hon_seg (hwn j₂) hs2 with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · rcases hon_seg (hun j₂).symm hs3 with h | h
              · exact Or.inr (Or.inr h)
              · exact Or.inl h
          have ha2 := hend_mem a ha (by rw [closure_openSegment]; exact left_mem_segment ℝ _ _)
          have hb2 := hend_mem b hb (by rw [closure_openSegment]; exact right_mem_segment ℝ _ _)
          rcases ha2 with rfl | rfl | rfl <;> rcases hb2 with rfl | rfl | rfl
          · exact hab.ne rfl
          · exact h1 rfl
          · exact h3 Sym2.eq_swap
          · exact h1 Sym2.eq_swap
          · exact hab.ne rfl
          · exact h2 rfl
          · exact h3 rfl
          · exact h2 Sym2.eq_swap
          · exact hab.ne rfl
        · rw [← hJin2] at hz_ot
          exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right
            (hout hz_open) hz_ot
  have hne_val : j₁.val ≠ j₂.val := Fin.val_ne_of_ne hne
  have hne_edge : ∀ (a b c d : Fin (2 + 6 * k + r)),
      (a.val ≠ c.val ∨ b.val ≠ d.val) → (a.val ≠ d.val ∨ b.val ≠ c.val) →
        s(a, b) ≠ s(c, d) := by
    intro a b c d h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have hdisj_ot2_K1 : Disjoint (openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂)))
      (triCurve j₁) := by
    refine ((hseg_disj_ot2 (huw j₁) (Or.inl rfl) (Or.inr (Or.inl rfl)) ?_ ?_ ?_).union_right
      (hseg_disj_ot2 (hwn j₁) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ?_ ?_ ?_)).union_right
      (hseg_disj_ot2 (hun j₁).symm (Or.inr (Or.inr rfl)) (Or.inl rfl) ?_ ?_ ?_) <;> (
        apply hne_edge
        all_goals (
          dsimp only [uIn, wIn, uNext]
          try simp only [apply_dite Fin.val]
          try split_ifs) <;> omega)
  have hpre2 := (convex_openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂))).isPreconnected
  rcases hJ1.subset_jordanInside_or_jordanOutside hpre2 hdisj_ot2_K1 with hin | hout
  · exfalso
    have hw_cl : ν (wIn j₂) ∈ closure (openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂))) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set M : ℝ := ‖ν (uIn j₂) - ν (wIn j₂)‖ + ‖ν (uNext j₂) - ν (wIn j₂)‖ + 1
      set δ : ℝ := min (1 / 4) (ε / (2 * M))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
      have hδ_M : δ * M ≤ ε / 2 := by
        have : δ ≤ ε / (2 * M) := min_le_right _ _
        have hM_pos : 0 < M := by positivity
        calc δ * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right this hM_pos.le
          _ = ε / 2 := by field_simp [hM_pos.ne']
      refine ⟨(1 - (1 - 2 * δ) - δ) • ν (uIn j₂) + (1 - 2 * δ) • ν (wIn j₂) + δ • ν (uNext j₂),
        mem_openTriangle_iff.mpr ⟨1 - 2 * δ, δ, by linarith, hδ_pos, by linarith, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : ν (wIn j₂) - ((1 - (1 - 2 * δ) - δ) • ν (uIn j₂) + (1 - 2 * δ) • ν (wIn j₂) +
          δ • ν (uNext j₂)) =
          (-δ) • (ν (uIn j₂) - ν (wIn j₂)) + (-δ) • (ν (uNext j₂) - ν (wIn j₂)) := by module
      rw [hdiff]
      calc ‖(-δ) • (ν (uIn j₂) - ν (wIn j₂)) + (-δ) • (ν (uNext j₂) - ν (wIn j₂))‖
          ≤ ‖(-δ) • (ν (uIn j₂) - ν (wIn j₂))‖ + ‖(-δ) • (ν (uNext j₂) - ν (wIn j₂))‖ :=
            norm_add_le _ _
        _ = δ * ‖ν (uIn j₂) - ν (wIn j₂)‖ + δ * ‖ν (uNext j₂) - ν (wIn j₂)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        _ ≤ δ * M := by dsimp [M]; nlinarith
        _ ≤ ε / 2 := hδ_M
        _ < ε := half_lt_self hε
    obtain ⟨z, hz_out, hz_ot⟩ :=
      (_root_.mem_closure_iff.mp hw_cl) _ hJ1.isOpen_jordanOutside hw2_out
    exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_right hz_out (hin hz_ot)
  · rw [← hJin1]
    exact (TauCeti.disjoint_jordanInside_jordanOutside _).mono_right hout

/-- Structural lemma for `spTriangleChainAux k r` (`1 ≤ k`): in every hyperbolic planar drawing `p`,
there exist two distinct branches `bOut ≠ bIn` such that the triangle `T_out = (0, 1, a_{bOut})`
strictly encloses all `2 * k` vertices of branch `bIn`, and the `k` consecutive triangles of branch
`bIn` have pairwise disjoint open Euclidean interiors inside `convexHull T_out`. -/
theorem spTriangleChainAux_enclosed_branch {k r : ℕ} (hk : 1 ≤ k)
    {p : Fin (2 + 6 * k + r) → ℍ}
    (hD : IsHyperbolicPlanarDrawing (spTriangleChainAux k r) p) :
    ∃ (bOut bIn : Fin 3), bOut ≠ bIn ∧
      let s : Fin (2 + 6 * k + r) := ⟨0, by omega⟩
      let t : Fin (2 + 6 * k + r) := ⟨1, by omega⟩
      let aOut : Fin (2 + 6 * k + r) := ⟨2 + 2 * k * bOut.val, by have := bOut.isLt; nlinarith⟩
      let uIn (j : Fin k) : Fin (2 + 6 * k + r) :=
        ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := bIn.isLt; have := j.isLt; nlinarith⟩
      let wIn (j : Fin k) : Fin (2 + 6 * k + r) :=
        ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := bIn.isLt; have := j.isLt; nlinarith⟩
      let uNext (j : Fin k) : Fin (2 + 6 * k + r) :=
        if h : j.val + 1 < k then
          ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by have := bIn.isLt; nlinarith⟩
        else t
      NonCollinearH (p s) (p t) (p aOut) ∧
      (∀ j : Fin k, p (uIn j) ∈ triangle (p s) (p t) (p aOut) ∧
        p (wIn j) ∈ triangle (p s) (p t) (p aOut)) ∧
      (∀ j : Fin k, NonCollinearH (p (uIn j)) (p (wIn j)) (p (uNext j))) ∧
      (∀ j : Fin k, openTriangle (parabolaMap (p (uIn j))) (parabolaMap (p (wIn j)))
          (parabolaMap (p (uNext j))) ⊆
          convexHull ℝ ({parabolaMap (p s), parabolaMap (p t), parabolaMap (p aOut)} : Set ℂ)) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        Disjoint
          (openTriangle (parabolaMap (p (uIn j₁))) (parabolaMap (p (wIn j₁)))
            (parabolaMap (p (uNext j₁))))
          (openTriangle (parabolaMap (p (uIn j₂))) (parabolaMap (p (wIn j₂)))
            (parabolaMap (p (uNext j₂))))) := by
  have hE := isHyperbolicPlanarDrawing_iff_parabola.mp hD
  set ν : Fin (2 + 6 * k + r) → ℂ := fun v ↦ parabolaMap (p v)
  let s : Fin (2 + 6 * k + r) := ⟨0, by omega⟩
  let t : Fin (2 + 6 * k + r) := ⟨1, by omega⟩
  let aBr (b : Fin 3) : Fin (2 + 6 * k + r) := ⟨2 + 2 * k * b.val, by have := b.isLt; nlinarith⟩
  have hst : (spTriangleChainAux k r).Adj s t := by
    rw [spTriangleChainAux_adj]
    exact ⟨by intro h; have h1 := congrArg Fin.val h; dsimp [s, t] at h1; omega,
      Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have hsa : ∀ b : Fin 3, (spTriangleChainAux k r).Adj s (aBr b) := fun b ↦ by
    rw [spTriangleChainAux_adj]
    exact ⟨by intro h; have := congrArg Fin.val h; dsimp [s, aBr] at this; omega,
      Or.inl (Or.inr (Or.inl ⟨b, Or.inl ⟨rfl, rfl⟩⟩))⟩
  have hta : ∀ b : Fin 3, (spTriangleChainAux k r).Adj t (aBr b) := fun b ↦ by
    rw [spTriangleChainAux_adj]
    exact ⟨by intro h; have := congrArg Fin.val h; dsimp [t, aBr] at this; omega,
      Or.inl (Or.inr (Or.inl ⟨b, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
  -- Every `aBr b` has nonzero `cross2D` with `s - t`, so by pigeonhole two share a sign!
  have hcr : ∀ b : Fin 3, SimpleGraph.cross2D (ν t - ν s) (ν (aBr b) - ν s) ≠ 0 :=
    fun b ↦ triangle_cross2D_ne_zero hE hst (hta b) (hsa b).symm
  have hex_pair : ∃ b₁ b₂ : Fin 3, b₁ ≠ b₂ ∧
      0 < SimpleGraph.cross2D (ν t - ν s) (ν (aBr b₁) - ν s) *
        SimpleGraph.cross2D (ν t - ν s) (ν (aBr b₂) - ν s) := by
    rcases lt_or_gt_of_ne (hcr 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hcr 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hcr 2) with h2 | h2
    · exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg h0 h1⟩
    · exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg h0 h1⟩
    · exact ⟨0, 2, by decide, mul_pos_of_neg_of_neg h0 h2⟩
    · exact ⟨1, 2, by decide, mul_pos h1 h2⟩
    · exact ⟨1, 2, by decide, mul_pos_of_neg_of_neg h1 h2⟩
    · exact ⟨0, 2, by decide, mul_pos h0 h2⟩
    · exact ⟨0, 1, by decide, mul_pos h0 h1⟩
    · exact ⟨0, 1, by decide, mul_pos h0 h1⟩
  obtain ⟨b₁, b₂, hb12, hsame⟩ := hex_pair
  have ha12_ne : aBr b₁ ≠ aBr b₂ := by
    intro h; have h1 := congrArg Fin.val h; dsimp [aBr] at h1
    apply hb12; ext; nlinarith
  have hnest := same_side_triangle_nest hE hst (hsa b₁) (hta b₁) (hsa b₂) (hta b₂) ha12_ne hsame
  have hex_out_in : ∃ bOut bIn : Fin 3, bOut ≠ bIn ∧
      ν (aBr bIn) ∈ openTriangle (ν s) (ν t) (ν (aBr bOut)) := by
    rcases hnest with h | h
    · exact ⟨b₂, b₁, hb12.symm, h⟩
    · exact ⟨b₁, b₂, hb12, h⟩
  obtain ⟨bOut, bIn, hne_b, haIn_ot⟩ := hex_out_in
  refine ⟨bOut, bIn, hne_b, ?_⟩
  let aOut : Fin (2 + 6 * k + r) := aBr bOut
  let uIn (j : Fin k) : Fin (2 + 6 * k + r) :=
    ⟨2 + 2 * k * bIn.val + 2 * j.val, by have := bIn.isLt; have := j.isLt; nlinarith⟩
  let wIn (j : Fin k) : Fin (2 + 6 * k + r) :=
    ⟨2 + 2 * k * bIn.val + 2 * j.val + 1, by have := bIn.isLt; have := j.isLt; nlinarith⟩
  let uNext (j : Fin k) : Fin (2 + 6 * k + r) :=
    if h : j.val + 1 < k then
      ⟨2 + 2 * k * bIn.val + 2 * (j.val + 1), by have := bIn.isLt; nlinarith⟩
    else t
  have hnc_out : NonCollinearH (p s) (p t) (p aOut) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr (hcr bOut)
  -- Adjacency helpers along branch `bIn`:
  have huw : ∀ j : Fin k, (spTriangleChainAux k r).Adj (uIn j) (wIn j) := fun j ↦ by
    rw [spTriangleChainAux_adj]
    refine ⟨by intro h; have h1 := congrArg Fin.val h; dsimp [uIn, wIn] at h1; omega,
      Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩)⟩))⟩
  have hwn : ∀ j : Fin k, (spTriangleChainAux k r).Adj (wIn j) (uNext j) := fun j ↦ by
    rw [spTriangleChainAux_adj]
    refine ⟨by
        intro h; have h1 := congrArg Fin.val h
        dsimp only [wIn, uNext, t] at h1
        simp only [apply_dite Fin.val] at h1
        split_ifs at h1 <;> omega,
      Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩)⟩))⟩
    dsimp only [uNext, t]; simp only [apply_dite Fin.val]; split_ifs <;> rfl
  have hun : ∀ j : Fin k, (spTriangleChainAux k r).Adj (uIn j) (uNext j) := fun j ↦ by
    rw [spTriangleChainAux_adj]
    refine ⟨by
        intro h; have h1 := congrArg Fin.val h
        dsimp only [uIn, uNext, t] at h1
        simp only [apply_dite Fin.val] at h1
        split_ifs at h1 <;> omega,
      Or.inl (Or.inr (Or.inl ⟨bIn, Or.inr (Or.inr ⟨j, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩)⟩))⟩
    dsimp only [uNext, t]; simp only [apply_dite Fin.val]; split_ifs <;> rfl
  have hu_avoid : ∀ j : Fin k, uIn j ≠ s ∧ uIn j ≠ t ∧ uIn j ≠ aOut := fun j ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; have h1 := congrArg Fin.val h; dsimp [uIn, s, t, aOut, aBr] at h1)
    · omega
    · omega
    · have hb : bIn.val ≠ bOut.val := fun heq ↦ hne_b (Fin.ext heq.symm)
      have hj := j.isLt
      rcases lt_or_gt_of_ne hb with hlt | hgt <;> nlinarith
  have hw_avoid : ∀ j : Fin k, wIn j ≠ s ∧ wIn j ≠ t ∧ wIn j ≠ aOut := fun j ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
      (intro h; have h1 := congrArg Fin.val h; dsimp [wIn, s, t, aOut, aBr] at h1)
    · omega
    · omega
    · have hb : bIn.val ≠ bOut.val := fun heq ↦ hne_b (Fin.ext heq.symm)
      have hj := j.isLt
      rcases lt_or_gt_of_ne hb with hlt | hgt <;> nlinarith
  -- By induction on `j`, every `uIn j` and `wIn j` lies in `openTriangle (ν s) (ν t) (ν aOut)`!
  have hu_ot : ∀ j : Fin k, ν (uIn j) ∈ openTriangle (ν s) (ν t) (ν aOut) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      have : uIn ⟨0, hj⟩ = aBr bIn := by ext; simp [uIn, aBr]
      rw [this]; exact haIn_ot
    | succ j ih =>
      have hprev := ih (by omega)
      have hadj : (spTriangleChainAux k r).Adj (uIn ⟨j, by omega⟩) (uIn ⟨j + 1, hj⟩) := by
        have h1 := hun ⟨j, by omega⟩
        have h2 : uNext ⟨j, by omega⟩ = uIn ⟨j + 1, hj⟩ := by ext; simp [uNext, uIn, hj]
        rwa [h2] at h1
      exact (adj_same_side_of_triangle hE hst (hta bOut) (hsa bOut).symm hadj
        (hu_avoid ⟨j, by omega⟩) (hu_avoid ⟨j + 1, hj⟩)).1 hprev
  have hw_ot : ∀ j : Fin k, ν (wIn j) ∈ openTriangle (ν s) (ν t) (ν aOut) := fun j ↦
    (adj_same_side_of_triangle hE hst (hta bOut) (hsa bOut).symm (huw j)
      (hu_avoid j) (hw_avoid j)).1 (hu_ot j)
  have hmem_tri : ∀ j : Fin k,
      p (uIn j) ∈ triangle (p s) (p t) (p aOut) ∧ p (wIn j) ∈ triangle (p s) (p t) (p aOut) := by
    intro j
    constructor
    · have h1 : parabolaMap (p (uIn j)) ∈ parabolaMap '' triangle (p s) (p t) (p aOut) := by
        rw [parabolaMap_image_triangle hnc_out]
        exact openTriangle_subset_convexHull _ _ _ (hu_ot j)
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
    · have h1 : parabolaMap (p (wIn j)) ∈ parabolaMap '' triangle (p s) (p t) (p aOut) := by
        rw [parabolaMap_image_triangle hnc_out]
        exact openTriangle_subset_convexHull _ _ _ (hw_ot j)
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
  have hnc_j : ∀ j : Fin k, NonCollinearH (p (uIn j)) (p (wIn j)) (p (uNext j)) := fun j ↦
    nonCollinearH_iff_cross2D_ne_zero.mpr (triangle_cross2D_ne_zero hE (huw j) (hwn j) (hun j).symm)
  have hsub_j : ∀ j : Fin k, openTriangle (ν (uIn j)) (ν (wIn j)) (ν (uNext j)) ⊆
      convexHull ℝ ({ν s, ν t, ν aOut} : Set ℂ) := by
    intro j
    have h1 : ν (uIn j) ∈ convexHull ℝ ({ν s, ν t, ν aOut} : Set ℂ) :=
      openTriangle_subset_convexHull _ _ _ (hu_ot j)
    have h2 : ν (wIn j) ∈ convexHull ℝ ({ν s, ν t, ν aOut} : Set ℂ) :=
      openTriangle_subset_convexHull _ _ _ (hw_ot j)
    have h3 : ν (uNext j) ∈ convexHull ℝ ({ν s, ν t, ν aOut} : Set ℂ) := by
      dsimp only [uNext]
      split_ifs with hlt
      · exact openTriangle_subset_convexHull _ _ _ (hu_ot ⟨j.val + 1, hlt⟩)
      · exact subset_convexHull ℝ _ (by simp)
    refine (openTriangle_subset_convexHull _ _ _).trans (convexHull_min ?_ (convex_convexHull ℝ _))
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  -- Disjointness of `openTriangle Δ_{j₁}` and `openTriangle Δ_{j₂}` for `j₁ ≠ j₂`!
  have hdisj_j : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (openTriangle (ν (uIn j₁)) (ν (wIn j₁)) (ν (uNext j₁)))
        (openTriangle (ν (uIn j₂)) (ν (wIn j₂)) (ν (uNext j₂))) := fun j₁ j₂ hne ↦
    spChain_triangles_disjoint hk hE bOut bIn (hsa bIn) (hcr bOut) huw hwn hun hu_ot hw_ot hne
  exact ⟨hnc_out, hmem_tri, hnc_j, hsub_j, hdisj_j⟩

end

end Papers.arxiv_2108_07441
