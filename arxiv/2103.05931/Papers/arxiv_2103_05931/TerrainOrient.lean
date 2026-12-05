module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Orientation Geometry, Polar Angles, and Single-Triangle Constrained Triangulation

This module provides the planar 2D geometry and finite constrained triangulation machinery used to
refine each triangular face of a `PolyhedralTerrain` conforming to an `EmbeddedSPT`:

1. **Orientation and triangle geometry (`orient2D`, `openTri`, `closedTri`)**: exact barycentric
   decomposition, `closedTri a b c = convexHull ℝ {a, b, c}`, openness/closedness/convexity, and
   non-crossing separation lemmas.
2. **Polar angles and interior triangle angle sum (`polarAngle`, `triAngle`,
   `triAngle_sum_eq_pi`)**: `polarAngle z ∈ [0, 2π)` and CCW angle `triAngle u v ∈ (0, π)` for
   `0 < orient2D 0 u v`, proving `α + β + γ = π` for every CCW triangle.
3. **Single-triangle constrained triangulation (`exists_face_constrained_triangulation`)**: given
   a nondegenerate CCW triangle `Δ(p₀, p₁, p₂)`, a finite vertex set `V ⊆ closedTri p₀ p₁ p₂`
   containing `{p₀, p₁, p₂}`, and an admissible non-crossing planar straight-line graph `H₀` on
   `↥V`, extends `H₀` to a maximal admissible triangulation `G` on `↥V` (zero Steiner vertices)
   whose empty triangles partition `closedTri p₀ p₁ p₂` with pairwise disjoint interiors, exact
   left-side uniqueness on every interior/CCW-boundary edge, and simplicial face intersections.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931

section Orient2DAndTriangles

/-- Signed doubled area `2 · Area(a, b, c)` in `ℂ ≅ ℝ²`. Positive iff `(a, b, c)` is CCW. -/
def orient2D (a b c : ℂ) : ℝ :=
  (b - a).re * (c - a).im - (b - a).im * (c - a).re

theorem orient2D_def (a b c : ℂ) :
    orient2D a b c = (b - a).re * (c - a).im - (b - a).im * (c - a).re := by rfl

theorem orient2D_cyclic (a b c : ℂ) : orient2D a b c = orient2D b c a := by
  simp only [orient2D_def, Complex.sub_re, Complex.sub_im]; ring

theorem orient2D_swap (a b c : ℂ) : orient2D a c b = -orient2D a b c := by
  simp only [orient2D_def, Complex.sub_re, Complex.sub_im]; ring

theorem orient2D_swap_first (a b c : ℂ) : orient2D b a c = -orient2D a b c := by
  simp only [orient2D_def, Complex.sub_re, Complex.sub_im]; ring

@[simp]
theorem orient2D_self_left (a b : ℂ) : orient2D a a b = 0 := by
  simp [orient2D_def]

@[simp]
theorem orient2D_self_right (a b : ℂ) : orient2D a b b = 0 := by
  simp only [orient2D_def]; ring

@[simp]
theorem orient2D_self_outer (a b : ℂ) : orient2D a b a = 0 := by
  simp [orient2D_def]

theorem orient2D_affine_third (a b z₁ z₂ : ℂ) (s t : ℝ) (hst : s + t = 1) :
    orient2D a b (s • z₁ + t • z₂) = s * orient2D a b z₁ + t * orient2D a b z₂ := by
  have hs : s = 1 - t := by linarith
  subst hs
  simp only [orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem orient2D_sum_eq (a b c z : ℂ) :
    orient2D b c z + orient2D c a z + orient2D a b z = orient2D a b c := by
  simp only [orient2D_def, Complex.sub_re, Complex.sub_im]; ring

/-- Barycentric reconstruction of any `z : ℂ` from its signed areas relative to `a, b, c`. -/
theorem barycentric_eq (a b c z : ℂ) (hΔ : orient2D a b c ≠ 0) :
    z = (orient2D b c z / orient2D a b c) • a +
        (orient2D c a z / orient2D a b c) • b +
        (orient2D a b z / orient2D a b c) • c := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hΔ]
    simp only [orient2D_def, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hΔ]
    simp only [orient2D_def, Complex.sub_re, Complex.sub_im]
    ring

theorem continuous_orient2D_third (a b : ℂ) : Continuous (fun z : ℂ ↦ orient2D a b z) := by
  have h : (fun z : ℂ ↦ orient2D a b z) =
      fun z ↦ (b - a).re * (z.im - a.im) - (b - a).im * (z.re - a.re) := by
    ext z; simp [orient2D_def]
  rw [h]
  exact (continuous_const.mul (Complex.continuous_im.sub continuous_const)).sub
    (continuous_const.mul (Complex.continuous_re.sub continuous_const))

/-- The open CCW triangle with vertices `a, b, c`. -/
def openTri (a b c : ℂ) : Set ℂ :=
  {z : ℂ | 0 < orient2D a b z ∧ 0 < orient2D b c z ∧ 0 < orient2D c a z}

/-- The closed CCW triangle with vertices `a, b, c`. -/
def closedTri (a b c : ℂ) : Set ℂ :=
  {z : ℂ | 0 ≤ orient2D a b z ∧ 0 ≤ orient2D b c z ∧ 0 ≤ orient2D c a z}

theorem mem_openTri_iff (a b c z : ℂ) :
    z ∈ openTri a b c ↔ 0 < orient2D a b z ∧ 0 < orient2D b c z ∧ 0 < orient2D c a z := by rfl

theorem mem_closedTri_iff (a b c z : ℂ) :
    z ∈ closedTri a b c ↔ 0 ≤ orient2D a b z ∧ 0 ≤ orient2D b c z ∧ 0 ≤ orient2D c a z := by rfl

theorem openTri_cyclic (a b c : ℂ) : openTri a b c = openTri b c a := by
  ext z; simp only [mem_openTri_iff]; tauto

theorem closedTri_cyclic (a b c : ℂ) : closedTri a b c = closedTri b c a := by
  ext z; simp only [mem_closedTri_iff]; tauto

theorem openTri_subset_closedTri (a b c : ℂ) : openTri a b c ⊆ closedTri a b c :=
  fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem isOpen_openTri (a b c : ℂ) : IsOpen (openTri a b c) :=
  ((isOpen_lt continuous_const (continuous_orient2D_third a b)).inter
    (isOpen_lt continuous_const (continuous_orient2D_third b c))).inter
    (isOpen_lt continuous_const (continuous_orient2D_third c a)) |> fun h ↦ by
      convert h using 1; ext z; simp only [mem_openTri_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto

theorem isClosed_closedTri (a b c : ℂ) : IsClosed (closedTri a b c) :=
  ((isClosed_le continuous_const (continuous_orient2D_third a b)).inter
    (isClosed_le continuous_const (continuous_orient2D_third b c))).inter
    (isClosed_le continuous_const (continuous_orient2D_third c a)) |> fun h ↦ by
      convert h using 1; ext z; simp only [mem_closedTri_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto

theorem convex_openTri (a b c : ℂ) : Convex ℝ (openTri a b c) := by
  intro x hx y hy s t hs ht hst
  rcases eq_or_lt_of_le hs with rfl | hs'
  · have ht1 : t = 1 := by linarith
    subst ht1; simpa using hy
  · simp only [mem_openTri_iff] at hx hy ⊢
    rw [orient2D_affine_third _ _ _ _ s t hst, orient2D_affine_third _ _ _ _ s t hst,
      orient2D_affine_third _ _ _ _ s t hst]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem convex_closedTri (a b c : ℂ) : Convex ℝ (closedTri a b c) := by
  intro x hx y hy s t hs ht hst
  simp only [mem_closedTri_iff] at hx hy ⊢
  rw [orient2D_affine_third _ _ _ _ s t hst, orient2D_affine_third _ _ _ _ s t hst,
    orient2D_affine_third _ _ _ _ s t hst]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Centroid `(a + b + c) / 3` belongs to `openTri a b c` whenever `0 < orient2D a b c`. -/
theorem centroid_mem_openTri {a b c : ℂ} (h : 0 < orient2D a b c) :
    ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) ∈ openTri a b c := by
  rw [mem_openTri_iff]
  have h1 : orient2D a b ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3 : ℝ) * orient2D a b c := by
    simp only [orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : orient2D b c ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3 : ℝ) * orient2D a b c := by
    simp only [orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h3 : orient2D c a ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3 : ℝ) * orient2D a b c := by
    simp only [orient2D_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, h2, h3]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For a CCW nondegenerate triangle (`0 < orient2D a b c`), `closedTri a b c` equals
`convexHull ℝ {a, b, c}`. -/
theorem closedTri_eq_convexHull {a b c : ℂ} (h : 0 < orient2D a b c) :
    closedTri a b c = convexHull ℝ ({a, b, c} : Set ℂ) := by
  apply Set.Subset.antisymm
  · intro z hz
    rw [mem_closedTri_iff] at hz
    set Δ := orient2D a b c
    set w₁ := orient2D b c z / Δ
    set w₂ := orient2D c a z / Δ
    set w₃ := orient2D a b z / Δ
    have hw1 : 0 ≤ w₁ := div_nonneg hz.2.1 h.le
    have hw2 : 0 ≤ w₂ := div_nonneg hz.2.2 h.le
    have hw3 : 0 ≤ w₃ := div_nonneg hz.1 h.le
    have hsum : w₁ + w₂ + w₃ = 1 := by
      simp only [w₁, w₂, w₃]
      rw [← add_div, ← add_div, orient2D_sum_eq, div_self h.ne']
    rw [barycentric_eq a b c z h.ne']
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    by_cases h12 : w₁ + w₂ = 0
    · have hw10 : w₁ = 0 := by linarith
      have hw20 : w₂ = 0 := by linarith
      have hw31 : w₃ = 1 := by linarith
      change w₁ • a + w₂ • b + w₃ • c ∈ convexHull ℝ ({a, b, c} : Set ℂ)
      rw [hw10, hw20, hw31]
      simpa using hc
    · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm h12)
      have hab : (w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b ∈
          convexHull ℝ ({a, b, c} : Set ℂ) :=
        convex_convexHull ℝ _ ha hb (div_nonneg hw1 h12pos.le) (div_nonneg hw2 h12pos.le)
          (by rw [← add_div, div_self h12])
      have hcomb := convex_convexHull ℝ _ hab hc h12pos.le hw3 (by linarith)
      have heq : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b) + w₃ • c =
          w₁ • a + w₂ • b + w₃ • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
      rw [← heq]
      exact hcomb
  · refine convexHull_min ?_ (convex_closedTri a b c)
    intro z hz
    rcases hz with hz | hz | hz
    · rw [hz, mem_closedTri_iff]; simp [← orient2D_cyclic a b c, h.le]
    · rw [hz, mem_closedTri_iff]; simp [orient2D_cyclic c a b, h.le]
    · rw [hz, mem_closedTri_iff]; simp [h.le]

/-- `closure (openTri a b c) = closedTri a b c` whenever `0 < orient2D a b c`. -/
theorem closure_openTri {a b c : ℂ} (h : 0 < orient2D a b c) :
    closure (openTri a b c) = closedTri a b c := by
  refine Set.Subset.antisymm (closure_minimal (openTri_subset_closedTri a b c)
    (isClosed_closedTri a b c)) ?_
  intro z hz
  set g := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
  have hg : g ∈ openTri a b c := centroid_mem_openTri h
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (1 / 2) (ε / (2 * (dist g z + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 - t) • z + t • g, ?_, ?_⟩
  · rw [mem_openTri_iff] at hg ⊢
    rw [mem_closedTri_iff] at hz
    rw [orient2D_affine_third _ _ _ _ (1 - t) t (by ring),
      orient2D_affine_third _ _ _ _ (1 - t) t (by ring),
      orient2D_affine_third _ _ _ _ (1 - t) t (by ring)]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hsub : z - ((1 - t) • z + t • g) = t • (z - g) := by module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, dist_comm]
    have hle : t ≤ ε / (2 * (dist g z + 1)) := min_le_right _ _
    have hpos : 0 < dist g z + 1 := by positivity
    calc t * dist g z ≤ (ε / (2 * (dist g z + 1))) * dist g z :=
          mul_le_mul_of_nonneg_right hle dist_nonneg
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith

/-- Every point of `openSegment ℝ a b` lies in `closedTri a b c` when `0 < orient2D a b c`. -/
theorem segment_subset_closedTri {a b c : ℂ} (h : 0 < orient2D a b c) :
    segment ℝ a b ⊆ closedTri a b c := by
  have ha : a ∈ closedTri a b c := by
    rw [mem_closedTri_iff]; simp [← orient2D_cyclic a b c, h.le]
  have hb : b ∈ closedTri a b c := by
    rw [mem_closedTri_iff]; simp [orient2D_cyclic c a b, h.le]
  exact (convex_closedTri a b c).segment_subset ha hb

/-- Every non-collinear point `z` with `0 < orient2D a b z` on the closed segment `[a, c]` or
`[b, c]` has `openTri a b z ⊆ openTri a b c` when `z ∈ closedTri a b c`. -/
theorem openTri_subset_of_mem_closedTri {a b c d : ℂ} (hc : 0 < orient2D a b c)
    (hd : d ∈ closedTri a b c) (hd_pos : 0 < orient2D a b d) :
    openTri a b d ⊆ openTri a b c := by
  have hsub : closedTri a b d ⊆ closedTri a b c := by
    have ha : a ∈ closedTri a b c := by
      rw [mem_closedTri_iff]; simp [← orient2D_cyclic a b c, hc.le]
    have hb : b ∈ closedTri a b c := by
      rw [mem_closedTri_iff]; simp [orient2D_cyclic c a b, hc.le]
    rw [closedTri_eq_convexHull hd_pos]
    refine convexHull_min ?_ (convex_closedTri a b c)
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  intro z hz
  have hz_cl : z ∈ closedTri a b c := hsub (openTri_subset_closedTri a b d hz)
  -- `z` lies in the open set `openTri a b d ⊆ closedTri a b c`, hence not on `∂(closedTri a b c)`.
  rw [mem_closedTri_iff] at hz_cl
  rw [mem_openTri_iff] at hz ⊢
  refine ⟨hz.1, ?_, ?_⟩
  · refine lt_of_le_of_ne hz_cl.2.1 fun h0 ↦ ?_
    -- If `orient2D b c z = 0`, perturb `z` slightly outside `bc` while staying in `openTri a b d`.
    have hopen : IsOpen (openTri a b d) := isOpen_openTri a b d
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    have hbc_ne : b ≠ c := fun hbc ↦ by subst hbc; simp at hc
    set n : ℂ := Complex.I * (c - b)
    have hnorm_n : 0 < ‖n‖ := by
      simp [n, sub_ne_zero.mpr hbc_ne.symm]
    set z' : ℂ := z - (r / (2 * ‖n‖)) • n
    have hz'_ball : z' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub' : z' - z = -(r / (2 * ‖n‖)) • n := by simp [z']
      rw [hsub', norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have hmul : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnorm_n.ne']
      linarith
    have hz'_in : z' ∈ closedTri a b c :=
      hsub (openTri_subset_closedTri a b d (hball hz'_ball))
    have hneg : orient2D b c z' < 0 := by
      have hori : orient2D b c z' =
          orient2D b c z - (r / (2 * ‖n‖)) * ((c - b).re ^ 2 + (c - b).im ^ 2) := by
        simp only [z', n, orient2D_def, Complex.sub_re, Complex.sub_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [hori, ← h0, zero_sub]
      have hsq : 0 < (c - b).re ^ 2 + (c - b).im ^ 2 := by
        have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc_ne.symm
        have := Complex.normSq_pos.mpr hcb
        rw [Complex.normSq_apply] at this; nlinarith
      have : 0 < r / (2 * ‖n‖) := by positivity
      nlinarith
    exact not_lt_of_ge (mem_closedTri_iff _ _ _ _ |>.mp hz'_in).2.1 hneg
  · refine lt_of_le_of_ne hz_cl.2.2 fun h0 ↦ ?_
    have hopen : IsOpen (openTri a b d) := isOpen_openTri a b d
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
    have hca_ne : c ≠ a := fun hca ↦ by subst hca; simp at hc
    set n : ℂ := Complex.I * (a - c)
    have hnorm_n : 0 < ‖n‖ := by simp [n, sub_ne_zero.mpr hca_ne.symm]
    set z' : ℂ := z - (r / (2 * ‖n‖)) • n
    have hz'_ball : z' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub' : z' - z = -(r / (2 * ‖n‖)) • n := by simp [z']
      rw [hsub', norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have hmul : r / (2 * ‖n‖) * ‖n‖ = r / 2 := by field_simp [hnorm_n.ne']
      linarith
    have hz'_in : z' ∈ closedTri a b c :=
      hsub (openTri_subset_closedTri a b d (hball hz'_ball))
    have hneg : orient2D c a z' < 0 := by
      have hori : orient2D c a z' =
          orient2D c a z - (r / (2 * ‖n‖)) * ((a - c).re ^ 2 + (a - c).im ^ 2) := by
        simp only [z', n, orient2D_def, Complex.sub_re, Complex.sub_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [hori, ← h0, zero_sub]
      have hsq : 0 < (a - c).re ^ 2 + (a - c).im ^ 2 := by
        have hac : a - c ≠ 0 := sub_ne_zero.mpr hca_ne.symm
        have := Complex.normSq_pos.mpr hac
        rw [Complex.normSq_apply] at this; nlinarith
      have : 0 < r / (2 * ‖n‖) := by positivity
      nlinarith
    exact not_lt_of_ge (mem_closedTri_iff _ _ _ _ |>.mp hz'_in).2.2 hneg

/-- If a segment `[u, v]` misses `openTri a b c` (`0 < orient2D a b c`), neither endpoint lies on
`openSegment a c`, and at least one of `a, c` lies outside `[u, v]`, then
`Disjoint (openSegment ℝ a c) (segment ℝ u v)`. -/
theorem disjoint_openSegment_of_disjoint_openTri {a b c u v : ℂ}
    (hc : 0 < orient2D a b c)
    (hdisj : Disjoint (openTri a b c) (segment ℝ u v))
    (hu : u ∉ openSegment ℝ a c) (hv : v ∉ openSegment ℝ a c)
    (hac : a ∉ segment ℝ u v ∨ c ∉ segment ℝ u v) :
    Disjoint (openSegment ℝ a c) (segment ℝ u v) := by
  rw [Set.disjoint_left]
  intro x hx_ac hx_uv
  have hx_open_uv : x ∈ openSegment ℝ u v := by
    rw [segment_eq_image] at hx_uv
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx_uv
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact absurd (by simpa using hx_ac) hu
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · exact absurd (by simpa using hx_ac) hv
      · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, rfl⟩
  have h1 : orient2D c a x = 0 := by
    rw [openSegment_eq_image] at hx_ac
    obtain ⟨s, _, rfl⟩ := hx_ac
    rw [orient2D_affine_third c a a c (1 - s) s (by ring)]
    simp
  have hpos_ab : 0 < orient2D a b x := by
    rw [openSegment_eq_image] at hx_ac
    obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hx_ac
    rw [orient2D_affine_third a b a c (1 - s) s (by ring)]
    simp [mul_pos hs0 hc]
  have hpos_bc : 0 < orient2D b c x := by
    rw [openSegment_eq_image] at hx_ac
    obtain ⟨s, ⟨_, hs1⟩, rfl⟩ := hx_ac
    rw [orient2D_affine_third b c a c (1 - s) s (by ring), ← orient2D_cyclic a b c]
    simp [mul_pos (sub_pos.mpr hs1) hc]
  -- Since `x ∈ openSegment u v`, `orient2D c a u` and `orient2D c a v` cannot have opposite signs,
  -- nor can either be `> 0` (otherwise points of `(u, v)` near `x` enter `openTri a b c`).
  have hca_le : orient2D c a u ≤ 0 ∧ orient2D c a v ≤ 0 := by
    have hle_pt : ∀ w ∈ segment ℝ u v, orient2D c a w ≤ 0 := by
      intro w hw
      by_contra hgt
      have hgt' : 0 < orient2D c a w := not_le.mp hgt
      -- For small `t ∈ (0, 1)`, `(1 - t) • x + t • w ∈ segment u v ∩ openTri a b c`!
      set δ : ℝ := min (1 / 2)
        (min (orient2D a b x / (2 * (|orient2D a b w - orient2D a b x| + 1)))
          (orient2D b c x / (2 * (|orient2D b c w - orient2D b c x| + 1))))
      have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      set y := (1 - δ) • x + δ • w
      have hy_seg : y ∈ segment ℝ u v :=
        (convex_segment u v) (openSegment_subset_segment ℝ u v hx_open_uv) hw
          (sub_nonneg.mpr hδ1.le) hδ0.le (by ring)
      have hy_ca : 0 < orient2D c a y := by
        rw [orient2D_affine_third _ _ _ _ (1 - δ) δ (by ring), h1, mul_zero, zero_add]
        exact mul_pos hδ0 hgt'
      have hy_ab : 0 < orient2D a b y := by
        rw [orient2D_affine_third _ _ _ _ (1 - δ) δ (by ring)]
        have hle1 : δ ≤ orient2D a b x / (2 * (|orient2D a b w - orient2D a b x| + 1)) :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hdiff : δ * |orient2D a b w - orient2D a b x| < orient2D a b x := by
          have h1' : δ * |orient2D a b w - orient2D a b x| ≤
              (orient2D a b x / (2 * (|orient2D a b w - orient2D a b x| + 1))) *
                |orient2D a b w - orient2D a b x| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
          have h2' : (orient2D a b x / (2 * (|orient2D a b w - orient2D a b x| + 1))) *
              |orient2D a b w - orient2D a b x| < orient2D a b x := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg (orient2D a b w - orient2D a b x)]
          exact h1'.trans_lt h2'
        have habs := neg_abs_le (orient2D a b w - orient2D a b x)
        nlinarith
      have hy_bc : 0 < orient2D b c y := by
        rw [orient2D_affine_third _ _ _ _ (1 - δ) δ (by ring)]
        have hle1 : δ ≤ orient2D b c x / (2 * (|orient2D b c w - orient2D b c x| + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hdiff : δ * |orient2D b c w - orient2D b c x| < orient2D b c x := by
          have h1' : δ * |orient2D b c w - orient2D b c x| ≤
              (orient2D b c x / (2 * (|orient2D b c w - orient2D b c x| + 1))) *
                |orient2D b c w - orient2D b c x| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
          have h2' : (orient2D b c x / (2 * (|orient2D b c w - orient2D b c x| + 1))) *
              |orient2D b c w - orient2D b c x| < orient2D b c x := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg (orient2D b c w - orient2D b c x)]
          exact h1'.trans_lt h2'
        have habs := neg_abs_le (orient2D b c w - orient2D b c x)
        nlinarith
      exact Set.disjoint_left.mp hdisj ⟨hy_ab, hy_bc, hy_ca⟩ hy_seg
    exact ⟨hle_pt u (left_mem_segment ℝ u v), hle_pt v (right_mem_segment ℝ u v)⟩
  -- Since `x ∈ openSegment u v` and `orient2D c a x = 0`, both `u, v` must satisfy `orient2D c a =
  -- 0`!
  rw [openSegment_eq_image] at hx_open_uv
  obtain ⟨t, ⟨ht0, ht1⟩, hx_eq⟩ := hx_open_uv
  dsimp only at hx_eq
  have hboth0 : orient2D c a u = 0 ∧ orient2D c a v = 0 := by
    have hlin : (1 - t) * orient2D c a u + t * orient2D c a v = 0 := by
      rw [← orient2D_affine_third c a u v (1 - t) t (by ring), hx_eq, h1]
    exact ⟨by nlinarith [hca_le.1, hca_le.2], by nlinarith [hca_le.1, hca_le.2]⟩
  -- Now `a, c, u, v` are ALL collinear on line `ac`! Parametrize along `a + s • (c - a)` using
  -- linear functional `f(z) = orient2D a b z / orient2D a b c`!
  set Δ := orient2D a b c
  have hcol : ∀ w : ℂ, orient2D c a w = 0 →
    w = (1 - orient2D a b w / Δ) • a + (orient2D a b w / Δ) • c := by
    intro w hw
    have hbary := barycentric_eq a b c w hc.ne'
    have hbc_w : orient2D b c w = Δ - orient2D a b w := by
      have := orient2D_sum_eq a b c w; linarith
    rw [hw, zero_div, zero_smul, add_zero, hbc_w] at hbary
    have h1' : (Δ - orient2D a b w) / Δ = 1 - orient2D a b w / Δ := by
      rw [sub_div, div_self hc.ne']
    rwa [h1'] at hbary
  set su := orient2D a b u / Δ
  set sv := orient2D a b v / Δ
  set sx := orient2D a b x / Δ
  have hsx0 : 0 < sx := div_pos hpos_ab hc
  have hsx1 : sx < 1 := by
    have : orient2D a b x < Δ := by
      have := orient2D_sum_eq a b c x; linarith
    exact (div_lt_one hc).mpr this
  have hsu_not : ¬ (0 < su ∧ su < 1) := by
    rintro ⟨h0, h1'⟩
    exact hu (by rw [openSegment_eq_image]; exact ⟨su, ⟨h0, h1'⟩, (hcol u hboth0.1).symm⟩)
  have hsv_not : ¬ (0 < sv ∧ sv < 1) := by
    rintro ⟨h0, h1'⟩
    exact hv (by rw [openSegment_eq_image]; exact ⟨sv, ⟨h0, h1'⟩, (hcol v hboth0.2).symm⟩)
  have hsx_eq : sx = (1 - t) * su + t * sv := by
    simp only [sx, su, sv, ← hx_eq]
    rw [orient2D_affine_third a b u v (1 - t) t (by ring)]
    ring
  -- Since `sx ∈ (0, 1)` is a strict convex combination of `su, sv ∉ (0, 1)`, one of `su, sv` is `≤
  -- 0`
  -- and the other is `≥ 1`, so BOTH `0` (`a`) and `1` (`c`) lie in `[min su sv, max su sv]`, hence
  -- `a ∈ [u, v]`!
  have hseg_param : ∀ s : ℝ, (su ≤ s ∧ s ≤ sv) ∨ (sv ≤ s ∧ s ≤ su) →
      (1 - s) • a + s • c ∈ segment ℝ u v := by
    intro s hs
    have hu_eq := hcol u hboth0.1
    have hv_eq := hcol v hboth0.2
    rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · by_cases heq : su = sv
      · have hsu : s = su := le_antisymm (h2'.trans_eq heq.symm) h1'
        rw [hsu, ← hu_eq]; exact left_mem_segment ℝ u v
      · have hpos : 0 < sv - su := sub_pos.mpr (lt_of_le_of_ne (h1'.trans h2') heq)
        set μ := (s - su) / (sv - su)
        rw [segment_eq_image]
        refine ⟨μ, ⟨div_nonneg (sub_nonneg.mpr h1') hpos.le,
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hu_eq, hv_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hc1 : (1 - μ) * (1 - su) + μ * (1 - sv) = 1 - s := by
          simp only [μ]; field_simp [hpos.ne']; ring
        have hc2 : (1 - μ) * su + μ * sv = s := by
          simp only [μ]; field_simp [hpos.ne']; ring
        calc ((1 - μ) * (1 - su)) • a + ((1 - μ) * su) • c +
              ((μ * (1 - sv)) • a + (μ * sv) • c)
            = ((1 - μ) * (1 - su) + μ * (1 - sv)) • a + ((1 - μ) * su + μ * sv) • c := by
              rw [add_smul, add_smul]; abel
          _ = (1 - s) • a + s • c := by rw [hc1, hc2]
    · by_cases heq : sv = su
      · have hsv : s = sv := le_antisymm (h2'.trans_eq heq.symm) h1'
        rw [hsv, ← hv_eq]; exact right_mem_segment ℝ u v
      · have hpos : 0 < su - sv := sub_pos.mpr (lt_of_le_of_ne (h1'.trans h2') heq)
        set μ := (su - s) / (su - sv)
        rw [segment_eq_image]
        refine ⟨μ, ⟨div_nonneg (sub_nonneg.mpr h2') hpos.le,
          (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hu_eq, hv_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have hc1 : (1 - μ) * (1 - su) + μ * (1 - sv) = 1 - s := by
          simp only [μ]; field_simp [hpos.ne']; ring
        have hc2 : (1 - μ) * su + μ * sv = s := by
          simp only [μ]; field_simp [hpos.ne']; ring
        calc ((1 - μ) * (1 - su)) • a + ((1 - μ) * su) • c +
              ((μ * (1 - sv)) • a + (μ * sv) • c)
            = ((1 - μ) * (1 - su) + μ * (1 - sv)) • a + ((1 - μ) * su + μ * sv) • c := by
              rw [add_smul, add_smul]; abel
          _ = (1 - s) • a + s • c := by rw [hc1, hc2]
  have hbounds : (su ≤ 0 ∧ 1 ≤ sv) ∨ (sv ≤ 0 ∧ 1 ≤ su) := by
    by_cases hsu0 : su ≤ 0
    · left; refine ⟨hsu0, ?_⟩
      have hsv_pos : 0 < sv := by by_contra hle; push Not at hle; nlinarith
      by_contra hlt; exact hsv_not ⟨hsv_pos, not_le.mp hlt⟩
    · push Not at hsu0
      have hsu1 : 1 ≤ su := by by_contra hlt; exact hsu_not ⟨hsu0, not_le.mp hlt⟩
      right; refine ⟨?_, hsu1⟩
      have hsv_lt1 : sv < 1 := by by_contra hge; push Not at hge; nlinarith
      by_contra hgt; exact hsv_not ⟨not_le.mp hgt, hsv_lt1⟩
  rcases hac with ha | hc'
  · have ha_seg : a ∈ segment ℝ u v := by
      have : (1 - (0 : ℝ)) • a + (0 : ℝ) • c = a := by simp
      rw [← this]
      apply hseg_param 0
      rcases hbounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
      · exact Or.inr ⟨h1, by linarith⟩
    exact ha ha_seg
  · have hc_seg : c ∈ segment ℝ u v := by
      have : (1 - (1 : ℝ)) • a + (1 : ℝ) • c = c := by simp
      rw [← this]
      apply hseg_param 1
      rcases hbounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
    exact hc' hc_seg

end Orient2DAndTriangles

section PolarAngles

/-- Polar angle of `z ∈ ℂ` normalized to `[0, 2π)`. -/
noncomputable def polarAngle (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem polarAngle_mem_Ico (z : ℂ) : polarAngle z ∈ Set.Ico 0 (2 * Real.pi) := by
  have harg := Complex.arg_mem_Ioc z
  unfold polarAngle
  split_ifs with h
  · exact ⟨h, harg.2.trans_lt (by linarith [Real.pi_pos])⟩
  · push Not at h
    exact ⟨by linarith [harg.1], by linarith⟩

theorem cos_polarAngle {z : ℂ} (hz : z ≠ 0) :
    Real.cos (polarAngle z) = z.re / ‖z‖ := by
  unfold polarAngle
  split_ifs with h
  · exact Complex.cos_arg hz
  · rw [Real.cos_add_two_pi]; exact Complex.cos_arg hz

theorem sin_polarAngle (z : ℂ) :
    Real.sin (polarAngle z) = z.im / ‖z‖ := by
  unfold polarAngle
  split_ifs with h
  · exact Complex.sin_arg z
  · rw [Real.sin_add_two_pi]; exact Complex.sin_arg z

/-- `orient2D 0 u v = ‖u‖ * ‖v‖ * sin (polarAngle v - polarAngle u)`. -/
theorem orient2D_zero_eq_sin {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    orient2D 0 u v = ‖u‖ * ‖v‖ * Real.sin (polarAngle v - polarAngle u) := by
  rw [Real.sin_sub, sin_polarAngle v, cos_polarAngle hu, cos_polarAngle hv, sin_polarAngle u]
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [orient2D_def]
  simp only [sub_zero]
  field_simp [hnu, hnv]

/-- Counterclockwise angle from ray `u` to ray `v` in `(0, 2π]`. -/
noncomputable def triAngle (u v : ℂ) : ℝ :=
  if polarAngle u < polarAngle v then polarAngle v - polarAngle u
  else polarAngle v + 2 * Real.pi - polarAngle u

theorem triAngle_eq_sub_of_lt {u v : ℂ} (h : polarAngle u < polarAngle v) :
    triAngle u v = polarAngle v - polarAngle u := by
  simp [triAngle, h]

theorem triAngle_eq_add_two_pi_sub_of_le {u v : ℂ} (h : polarAngle v ≤ polarAngle u) :
    triAngle u v = polarAngle v + 2 * Real.pi - polarAngle u := by
  simp [triAngle, not_lt.mpr h]

theorem triAngle_mem_Ioc (u v : ℂ) : triAngle u v ∈ Set.Ioc 0 (2 * Real.pi) := by
  have hu := polarAngle_mem_Ico u
  have hv := polarAngle_mem_Ico v
  by_cases h : polarAngle u < polarAngle v
  · rw [triAngle_eq_sub_of_lt h]; exact ⟨by linarith, by linarith [hu.1, hv.2]⟩
  · push Not at h
    rw [triAngle_eq_add_two_pi_sub_of_le h]
    exact ⟨by linarith [hv.1, hu.2], by linarith⟩

theorem triAngle_self (u : ℂ) : triAngle u u = 2 * Real.pi := by
  rw [triAngle_eq_add_two_pi_sub_of_le le_rfl]; ring

theorem triAngle_congr_polarAngle {u₁ v₁ u₂ v₂ : ℂ}
    (hu : polarAngle u₁ = polarAngle u₂) (hv : polarAngle v₁ = polarAngle v₂) :
    triAngle u₁ v₁ = triAngle u₂ v₂ := by
  unfold triAngle; rw [hu, hv]

theorem triAngle_mem_Ioo_of_orient_pos {u v : ℂ} (h : 0 < orient2D 0 u v) :
    triAngle u v ∈ Set.Ioo 0 Real.pi := by
  have hu : u ≠ 0 := fun h0 ↦ by subst h0; simp at h
  have hv : v ≠ 0 := fun h0 ↦ by subst h0; simp at h
  have hsin : 0 < Real.sin (polarAngle v - polarAngle u) := by
    rw [orient2D_zero_eq_sin hu hv] at h
    have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    nlinarith
  have hθu := polarAngle_mem_Ico u
  have hθv := polarAngle_mem_Ico v
  have hsin_nonpos_Icc : ∀ x : ℝ, Real.pi ≤ x → x ≤ 2 * Real.pi → Real.sin x ≤ 0 := by
    intro x h1 h2
    have hsub : Real.sin (x - Real.pi) = -Real.sin x := Real.sin_sub_pi x
    have hnn : 0 ≤ Real.sin (x - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  unfold triAngle
  split_ifs with hlt
  · refine ⟨sub_pos.mpr hlt, ?_⟩
    by_contra hge
    push Not at hge
    have hle : polarAngle v - polarAngle u ≤ 2 * Real.pi := by linarith [hθu.1, hθv.2]
    have hnonpos : Real.sin (polarAngle v - polarAngle u) ≤ 0 := hsin_nonpos_Icc _ hge hle
    linarith
  · push Not at hlt
    refine ⟨by linarith [hθu.2, hθv.1], ?_⟩
    by_contra hge
    push Not at hge
    have hsin2 : Real.sin (polarAngle v + 2 * Real.pi - polarAngle u) =
        Real.sin (polarAngle v - polarAngle u) := by
      rw [show polarAngle v + 2 * Real.pi - polarAngle u =
        (polarAngle v - polarAngle u) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    have hle : polarAngle v + 2 * Real.pi - polarAngle u ≤ 2 * Real.pi := by linarith
    have hnonpos : Real.sin (polarAngle v + 2 * Real.pi - polarAngle u) ≤ 0 :=
      hsin_nonpos_Icc _ hge hle
    linarith

theorem cexp_triAngle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp ((triAngle u v : ℂ) * Complex.I) =
      (‖u‖ / ‖v‖ : ℂ) * (v / u) := by
  have hpolar : ∀ w : ℂ, w ≠ 0 →
      (‖w‖ : ℂ) * Complex.exp ((polarAngle w : ℂ) * Complex.I) = w := by
    intro w hw
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rw [cos_polarAngle hw, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, zero_add]
      rw [sin_polarAngle w, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
  have hexp_eq : Complex.exp ((triAngle u v : ℂ) * Complex.I) =
      Complex.exp ((polarAngle v : ℂ) * Complex.I) /
        Complex.exp ((polarAngle u : ℂ) * Complex.I) := by
    rw [← Complex.exp_sub]
    unfold triAngle
    split_ifs
    · congr 1; push_cast; ring
    · rw [show (((polarAngle v + 2 * Real.pi - polarAngle u : ℝ) : ℂ) * Complex.I) =
        ((polarAngle v : ℂ) * Complex.I - (polarAngle u : ℂ) * Complex.I) +
          (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hu' : Complex.exp ((polarAngle u : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
    have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    rw [eq_div_iff hnu, mul_comm]; exact hpolar u hu
  have hv' : Complex.exp ((polarAngle v : ℂ) * Complex.I) = v / (‖v‖ : ℂ) := by
    have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    rw [eq_div_iff hnv, mul_comm]; exact hpolar v hv
  rw [hu', hv']
  have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  field_simp [hu, hv, hnu, hnv]

/-- **Triangle interior angle sum**: for any CCW triangle `(a, b, c)`, the three interior angles
sum to `π`. -/
theorem triAngle_sum_eq_pi {a b c : ℂ} (h : 0 < orient2D a b c) :
    triAngle (b - a) (c - a) + triAngle (c - b) (a - b) + triAngle (a - c) (b - c) = Real.pi := by
  have h1 : 0 < orient2D 0 (b - a) (c - a) := by
    simpa [orient2D_def] using h
  have h2 : 0 < orient2D 0 (c - b) (a - b) := by
    rw [orient2D_cyclic a b c] at h; simpa [orient2D_def] using h
  have h3 : 0 < orient2D 0 (a - c) (b - c) := by
    rw [orient2D_cyclic a b c, orient2D_cyclic b c a] at h; simpa [orient2D_def] using h
  have hα := triAngle_mem_Ioo_of_orient_pos h1
  have hβ := triAngle_mem_Ioo_of_orient_pos h2
  have hγ := triAngle_mem_Ioo_of_orient_pos h3
  have hab : b - a ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp at h1
  have hca : c - a ≠ 0 := fun h0 ↦ by rw [h0] at h1; simp at h1
  have hcb : c - b ≠ 0 := fun h0 ↦ by rw [h0] at h2; simp at h2
  have hab' : a - b ≠ 0 := fun h0 ↦ by rw [h0] at h2; simp at h2
  have hac : a - c ≠ 0 := fun h0 ↦ by rw [h0] at h3; simp at h3
  have hbc : b - c ≠ 0 := fun h0 ↦ by rw [h0] at h3; simp at h3
  set S : ℝ := triAngle (b - a) (c - a) + triAngle (c - b) (a - b) + triAngle (a - c) (b - c)
  have hexp : Complex.exp ((S : ℂ) * Complex.I) = -1 := by
    have hadd : (S : ℂ) * Complex.I =
        (triAngle (b - a) (c - a) : ℂ) * Complex.I +
          (triAngle (c - b) (a - b) : ℂ) * Complex.I +
          (triAngle (a - c) (b - c) : ℂ) * Complex.I := by
      simp only [S]; push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_add, cexp_triAngle hab hca, cexp_triAngle hcb hab',
      cexp_triAngle hac hbc]
    have hn1 : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b
    have hn2 : ‖b - c‖ = ‖c - b‖ := norm_sub_rev b c
    have hn3 : ‖c - a‖ = ‖a - c‖ := norm_sub_rev c a
    rw [hn1, hn2, hn3]
    have hnu1 : (‖b - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hab)
    have hnu2 : (‖c - b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hcb)
    have hnu3 : (‖a - c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hac)
    have hprod_norm :
        ((‖b - a‖ : ℂ) / ‖a - c‖) * ((‖c - b‖ : ℂ) / ‖b - a‖) * ((‖a - c‖ : ℂ) / ‖c - b‖) = 1 := by
      field_simp [hnu1, hnu2, hnu3]
    have hprod_vec : ((c - a) / (b - a)) * ((a - b) / (c - b)) * ((b - c) / (a - c)) = -1 := by
      field_simp [hab, hcb, hac]
      ring
    calc ((‖b - a‖ : ℂ) / ‖a - c‖) * ((c - a) / (b - a)) *
          (((‖c - b‖ : ℂ) / ‖b - a‖) * ((a - b) / (c - b))) *
          (((‖a - c‖ : ℂ) / ‖c - b‖) * ((b - c) / (a - c)))
        = (((‖b - a‖ : ℂ) / ‖a - c‖) * ((‖c - b‖ : ℂ) / ‖b - a‖) * ((‖a - c‖ : ℂ) / ‖c - b‖)) *
          (((c - a) / (b - a)) * ((a - b) / (c - b)) * ((b - c) / (a - c))) := by ring
      _ = 1 * (-1) := by rw [hprod_norm, hprod_vec]
      _ = -1 := one_mul _
  have hcos : Real.cos S = -1 := by
    have hre := congrArg Complex.re hexp
    rw [Complex.exp_mul_I] at hre
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using hre
  have hS_lo : 0 < S := by linarith [hα.1, hβ.1, hγ.1]
  have hS_hi : S < 3 * Real.pi := by linarith [hα.2, hβ.2, hγ.2]
  have hcos_eq : Real.cos (S - Real.pi) = 1 := by
    rw [Real.cos_sub_pi, hcos]; ring
  rcases lt_trichotomy S Real.pi with hlt | heq | hgt
  · have hmem : Real.pi - S ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
    have hc1 : Real.cos (Real.pi - S) < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hmem.1.le, hmem.2.le⟩ hmem.1
      rwa [Real.cos_zero] at this
    rw [Real.cos_pi_sub, hcos] at hc1; linarith
  · exact heq
  · have hlt2 : S - Real.pi < 2 * Real.pi := by linarith
    have hpos2 : 0 < S - Real.pi := sub_pos.mpr hgt
    by_cases hle : S - Real.pi ≤ Real.pi
    · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hpos2.le, hle⟩ hpos2
      rw [Real.cos_zero, hcos_eq] at this; linarith
    · push Not at hle
      have hmem : 2 * Real.pi - (S - Real.pi) ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hmem.1.le, hmem.2.le⟩ hmem.1
      rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_eq] at this; linarith

end PolarAngles

section SingleTriangleConstrainedTriangulation

/-- An admissible planar straight-line graph on a finite vertex set `V ⊆ ℂ`:
no vertex lies in the open segment of any edge, and distinct edges have disjoint open segments. -/
structure IsAdmissiblePSLG {V : Finset ℂ} (G : SimpleGraph ↥V) : Prop where
  /-- No vertex of `V` lies in the open segment of any edge of `G`. -/
  no_vert_in_openEdge : ∀ u v w : ↥V, G.Adj u v → w.1 ∉ openSegment ℝ u.1 v.1
  /-- Distinct edges of `G` have disjoint open segments. -/
  edges_disjoint_open : ∀ u₁ v₁ u₂ v₂ : ↥V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSegment ℝ u₁.1 v₁.1) (openSegment ℝ u₂.1 v₂.1)

/-- Consecutive-vertex adjacency along a closed segment `[p, q]`: `u, v ∈ V` both lie on
`segment ℝ p q`, `u ≠ v`, and no vertex of `V` lies in `openSegment ℝ u v`. -/
def IsConsecOnSeg (V : Finset ℂ) (p q : ℂ) (u v : ↥V) : Prop :=
  u ≠ v ∧ u.1 ∈ segment ℝ p q ∧ v.1 ∈ segment ℝ p q ∧
    ∀ w : ↥V, w.1 ∉ openSegment ℝ u.1 v.1

theorem isConsecOnSeg_iff (V : Finset ℂ) (p q : ℂ) (u v : ↥V) :
    IsConsecOnSeg V p q u v ↔
      u ≠ v ∧ u.1 ∈ segment ℝ p q ∧ v.1 ∈ segment ℝ p q ∧
        ∀ w : ↥V, w.1 ∉ openSegment ℝ u.1 v.1 := by rfl

/-- Perimeter subdivision graph of a triangle `(p₀, p₁, p₂)` on `↥V`. -/
def perimGraph (V : Finset ℂ) (p₀ p₁ p₂ : ℂ) : SimpleGraph ↥V where
  Adj u v := IsConsecOnSeg V p₀ p₁ u v ∨ IsConsecOnSeg V p₁ p₂ u v ∨ IsConsecOnSeg V p₂ p₀ u v
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hne, h1, h2, hno⟩ | ⟨hne, h1, h2, hno⟩ | ⟨hne, h1, h2, hno⟩
    · exact Or.inl ⟨hne.symm, h2, h1, fun w hw ↦ hno w (openSegment_symm ℝ u.1 v.1 ▸ hw)⟩
    · exact Or.inr (Or.inl ⟨hne.symm, h2, h1, fun w hw ↦ hno w (openSegment_symm ℝ u.1 v.1 ▸ hw)⟩)
    · exact Or.inr (Or.inr ⟨hne.symm, h2, h1, fun w hw ↦ hno w (openSegment_symm ℝ u.1 v.1 ▸ hw)⟩)⟩
  loopless := ⟨fun u hu ↦ by rcases hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h rfl⟩

theorem perimGraph_adj (V : Finset ℂ) (p₀ p₁ p₂ : ℂ) (u v : ↥V) :
    (perimGraph V p₀ p₁ p₂).Adj u v ↔
      IsConsecOnSeg V p₀ p₁ u v ∨ IsConsecOnSeg V p₁ p₂ u v ∨
        IsConsecOnSeg V p₂ p₀ u v := by rfl

/-- Two open subsegments on the same 1D segment `[p, q]` whose endpoints lie in `V` and whose
open interiors avoid `V` are either identical or disjoint. -/
private lemma openSegment_disjoint_of_collinear_no_vert {V : Finset ℂ} {p q : ℂ} (hpq : p ≠ q)
    {u₁ v₁ u₂ v₂ : ↥V} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hu1 : u₁.1 ∈ segment ℝ p q) (hv1 : v₁.1 ∈ segment ℝ p q)
    (hu2 : u₂.1 ∈ segment ℝ p q) (hv2 : v₂.1 ∈ segment ℝ p q)
    (hno1 : ∀ w : ↥V, w.1 ∉ openSegment ℝ u₁.1 v₁.1)
    (hno2 : ∀ w : ↥V, w.1 ∉ openSegment ℝ u₂.1 v₂.1)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint (openSegment ℝ u₁.1 v₁.1) (openSegment ℝ u₂.1 v₂.1) := by
  -- Parametrize `segment ℝ p q` injectively by `t ∈ [0, 1]`.
  have hparam : ∀ z ∈ segment ℝ p q, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - t) • p + t • q = z := by
    intro z hz; rw [segment_eq_image] at hz; exact hz
  obtain ⟨t₁, _, ht1⟩ := hparam u₁.1 hu1
  obtain ⟨s₁, _, hs1⟩ := hparam v₁.1 hv1
  obtain ⟨t₂, _, ht2⟩ := hparam u₂.1 hu2
  obtain ⟨s₂, _, hs2⟩ := hparam v₂.1 hv2
  have hinj : ∀ a b : ℝ, (1 - a) • p + a • q = (1 - b) • p + b • q → a = b := by
    intro a b hab
    have hdiff : (a - b) • (q - p) = 0 := by
      have : ((1 - a) • p + a • q) - ((1 - b) • p + b • q) = (a - b) • (q - p) := by module
      rw [← this, hab, sub_self]
    rcases smul_eq_zero.mp hdiff with h0 | hqp
    · linarith
    · exact absurd (sub_eq_zero.mp hqp) hpq.symm
  have hts1 : t₁ ≠ s₁ := fun heq ↦ h1 (Subtype.ext (by rw [← ht1, ← hs1, heq]))
  have hts2 : t₂ ≠ s₂ := fun heq ↦ h2 (Subtype.ext (by rw [← ht2, ← hs2, heq]))
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have himg1 : ∀ r : ℝ, r ∈ Set.Ioo (min t₁ s₁) (max t₁ s₁) →
      (1 - r) • p + r • q ∈ openSegment ℝ u₁.1 v₁.1 := by
    intro r hr
    rw [openSegment_eq_image]
    rcases lt_or_gt_of_ne hts1 with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
      have hpos : 0 < s₁ - t₁ := sub_pos.mpr hlt
      refine ⟨(r - t₁) / (s₁ - t₁), ⟨div_pos (sub_pos.mpr hr.1) hpos,
        (div_lt_one hpos).mpr (by linarith [hr.2])⟩, ?_⟩
      rw [← ht1, ← hs1]
      have hc1 : (1 - (r - t₁) / (s₁ - t₁)) * (1 - t₁) + ((r - t₁) / (s₁ - t₁)) * (1 - s₁) =
          1 - r := by field_simp [hpos.ne']; ring
      have hc2 : (1 - (r - t₁) / (s₁ - t₁)) * t₁ + ((r - t₁) / (s₁ - t₁)) * s₁ = r := by
        field_simp [hpos.ne']; ring
      calc (1 - (r - t₁) / (s₁ - t₁)) • ((1 - t₁) • p + t₁ • q) +
            ((r - t₁) / (s₁ - t₁)) • ((1 - s₁) • p + s₁ • q)
          = ((1 - (r - t₁) / (s₁ - t₁)) * (1 - t₁) + ((r - t₁) / (s₁ - t₁)) * (1 - s₁)) • p +
            ((1 - (r - t₁) / (s₁ - t₁)) * t₁ + ((r - t₁) / (s₁ - t₁)) * s₁) • q := by module
        _ = (1 - r) • p + r • q := by rw [hc1, hc2]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hr
      have hpos : 0 < t₁ - s₁ := sub_pos.mpr hgt
      refine ⟨(t₁ - r) / (t₁ - s₁), ⟨div_pos (sub_pos.mpr hr.2) hpos,
        (div_lt_one hpos).mpr (by linarith [hr.1])⟩, ?_⟩
      rw [← ht1, ← hs1]
      have hc1 : (1 - (t₁ - r) / (t₁ - s₁)) * (1 - t₁) + ((t₁ - r) / (t₁ - s₁)) * (1 - s₁) =
          1 - r := by field_simp [hpos.ne']; ring
      have hc2 : (1 - (t₁ - r) / (t₁ - s₁)) * t₁ + ((t₁ - r) / (t₁ - s₁)) * s₁ = r := by
        field_simp [hpos.ne']; ring
      calc (1 - (t₁ - r) / (t₁ - s₁)) • ((1 - t₁) • p + t₁ • q) +
            ((t₁ - r) / (t₁ - s₁)) • ((1 - s₁) • p + s₁ • q)
          = ((1 - (t₁ - r) / (t₁ - s₁)) * (1 - t₁) + ((t₁ - r) / (t₁ - s₁)) * (1 - s₁)) • p +
            ((1 - (t₁ - r) / (t₁ - s₁)) * t₁ + ((t₁ - r) / (t₁ - s₁)) * s₁) • q := by module
        _ = (1 - r) • p + r • q := by rw [hc1, hc2]
  have himg2 : ∀ r : ℝ, r ∈ Set.Ioo (min t₂ s₂) (max t₂ s₂) →
      (1 - r) • p + r • q ∈ openSegment ℝ u₂.1 v₂.1 := by
    intro r hr
    rw [openSegment_eq_image]
    rcases lt_or_gt_of_ne hts2 with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
      have hpos : 0 < s₂ - t₂ := sub_pos.mpr hlt
      refine ⟨(r - t₂) / (s₂ - t₂), ⟨div_pos (sub_pos.mpr hr.1) hpos,
        (div_lt_one hpos).mpr (by linarith [hr.2])⟩, ?_⟩
      rw [← ht2, ← hs2]
      have hc1 : (1 - (r - t₂) / (s₂ - t₂)) * (1 - t₂) + ((r - t₂) / (s₂ - t₂)) * (1 - s₂) =
          1 - r := by field_simp [hpos.ne']; ring
      have hc2 : (1 - (r - t₂) / (s₂ - t₂)) * t₂ + ((r - t₂) / (s₂ - t₂)) * s₂ = r := by
        field_simp [hpos.ne']; ring
      calc (1 - (r - t₂) / (s₂ - t₂)) • ((1 - t₂) • p + t₂ • q) +
            ((r - t₂) / (s₂ - t₂)) • ((1 - s₂) • p + s₂ • q)
          = ((1 - (r - t₂) / (s₂ - t₂)) * (1 - t₂) + ((r - t₂) / (s₂ - t₂)) * (1 - s₂)) • p +
            ((1 - (r - t₂) / (s₂ - t₂)) * t₂ + ((r - t₂) / (s₂ - t₂)) * s₂) • q := by module
        _ = (1 - r) • p + r • q := by rw [hc1, hc2]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hr
      have hpos : 0 < t₂ - s₂ := sub_pos.mpr hgt
      refine ⟨(t₂ - r) / (t₂ - s₂), ⟨div_pos (sub_pos.mpr hr.2) hpos,
        (div_lt_one hpos).mpr (by linarith [hr.1])⟩, ?_⟩
      rw [← ht2, ← hs2]
      have hc1 : (1 - (t₂ - r) / (t₂ - s₂)) * (1 - t₂) + ((t₂ - r) / (t₂ - s₂)) * (1 - s₂) =
          1 - r := by field_simp [hpos.ne']; ring
      have hc2 : (1 - (t₂ - r) / (t₂ - s₂)) * t₂ + ((t₂ - r) / (t₂ - s₂)) * s₂ = r := by
        field_simp [hpos.ne']; ring
      calc (1 - (t₂ - r) / (t₂ - s₂)) • ((1 - t₂) • p + t₂ • q) +
            ((t₂ - r) / (t₂ - s₂)) • ((1 - s₂) • p + s₂ • q)
          = ((1 - (t₂ - r) / (t₂ - s₂)) * (1 - t₂) + ((t₂ - r) / (t₂ - s₂)) * (1 - s₂)) • p +
            ((1 - (t₂ - r) / (t₂ - s₂)) * t₂ + ((t₂ - r) / (t₂ - s₂)) * s₂) • q := by module
        _ = (1 - r) • p + r • q := by rw [hc1, hc2]
  -- Extract `r₁ ∈ (min t₁ s₁, max t₁ s₁)` and `r₂ ∈ (min t₂ s₂, max t₂ s₂)` with `r₁ = r₂`.
  rw [openSegment_eq_image] at hz1 hz2
  obtain ⟨μ₁, ⟨hμ10, hμ11⟩, hz1_eq⟩ := hz1
  obtain ⟨μ₂, ⟨hμ20, hμ21⟩, hz2_eq⟩ := hz2
  set r₁ := (1 - μ₁) * t₁ + μ₁ * s₁
  set r₂ := (1 - μ₂) * t₂ + μ₂ * s₂
  have hz1' : (1 - r₁) • p + r₁ • q = z := by
    rw [← hz1_eq, ← ht1, ← hs1]; simp only [r₁]; module
  have hz2' : (1 - r₂) • p + r₂ • q = z := by
    rw [← hz2_eq, ← ht2, ← hs2]; simp only [r₂]; module
  have hr12 : r₁ = r₂ := hinj r₁ r₂ (hz1'.trans hz2'.symm)
  have hr1_ioo : r₁ ∈ Set.Ioo (min t₁ s₁) (max t₁ s₁) := by
    rcases lt_or_gt_of_ne hts1 with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨by nlinarith, by nlinarith⟩
  have hr2_ioo : r₁ ∈ Set.Ioo (min t₂ s₂) (max t₂ s₂) := by
    rw [hr12]
    rcases lt_or_gt_of_ne hts2 with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨by nlinarith, by nlinarith⟩
  -- Neither endpoint of `(min t₂ s₂, max t₂ s₂)` can lie in `(min t₁ s₁, max t₁ s₁)`.
  have hmin_eq : min t₁ s₁ = min t₂ s₂ := by
    apply le_antisymm
    · by_contra hgt
      have hioo : min t₁ s₁ ∈ Set.Ioo (min t₂ s₂) (max t₂ s₂) :=
        ⟨not_le.mp hgt, hr1_ioo.1.trans hr2_ioo.2⟩
      rcases le_total t₁ s₁ with hle | hle
      · rw [min_eq_left hle] at hioo; exact hno2 u₁ (ht1 ▸ himg2 t₁ hioo)
      · rw [min_eq_right hle] at hioo; exact hno2 v₁ (hs1 ▸ himg2 s₁ hioo)
    · by_contra hgt
      have hioo : min t₂ s₂ ∈ Set.Ioo (min t₁ s₁) (max t₁ s₁) :=
        ⟨not_le.mp hgt, hr2_ioo.1.trans hr1_ioo.2⟩
      rcases le_total t₂ s₂ with hle | hle
      · rw [min_eq_left hle] at hioo; exact hno1 u₂ (ht2 ▸ himg1 t₂ hioo)
      · rw [min_eq_right hle] at hioo; exact hno1 v₂ (hs2 ▸ himg1 s₂ hioo)
  have hmax_eq : max t₁ s₁ = max t₂ s₂ := by
    apply le_antisymm
    · by_contra hgt
      have hioo : max t₂ s₂ ∈ Set.Ioo (min t₁ s₁) (max t₁ s₁) :=
        ⟨hr1_ioo.1.trans hr2_ioo.2, not_le.mp hgt⟩
      rcases le_total t₂ s₂ with hle | hle
      · rw [max_eq_right hle] at hioo; exact hno1 v₂ (hs2 ▸ himg1 s₂ hioo)
      · rw [max_eq_left hle] at hioo; exact hno1 u₂ (ht2 ▸ himg1 t₂ hioo)
    · by_contra hgt
      have hioo : max t₁ s₁ ∈ Set.Ioo (min t₂ s₂) (max t₂ s₂) :=
        ⟨hr2_ioo.1.trans hr1_ioo.2, not_le.mp hgt⟩
      rcases le_total t₁ s₁ with hle | hle
      · rw [max_eq_right hle] at hioo; exact hno2 v₁ (hs1 ▸ himg2 s₁ hioo)
      · rw [max_eq_left hle] at hioo; exact hno2 u₁ (ht1 ▸ himg2 t₁ hioo)
  -- Equal `(min, max)` implies `{t₁, s₁} = {t₂, s₂}`, hence `s(u₁, v₁) = s(u₂, v₂)`!
  apply hne
  rcases le_total t₁ s₁ with hle1 | hle1 <;> rcases le_total t₂ s₂ with hle2 | hle2
  · rw [min_eq_left hle1, min_eq_left hle2] at hmin_eq
    rw [max_eq_right hle1, max_eq_right hle2] at hmax_eq
    have hu : u₁ = u₂ := Subtype.ext (by rw [← ht1, ← ht2, hmin_eq])
    have hv : v₁ = v₂ := Subtype.ext (by rw [← hs1, ← hs2, hmax_eq])
    rw [hu, hv]
  · rw [min_eq_left hle1, min_eq_right hle2] at hmin_eq
    rw [max_eq_right hle1, max_eq_left hle2] at hmax_eq
    have hu : u₁ = v₂ := Subtype.ext (by rw [← ht1, ← hs2, hmin_eq])
    have hv : v₁ = u₂ := Subtype.ext (by rw [← hs1, ← ht2, hmax_eq])
    rw [hu, hv, Sym2.eq_swap]
  · rw [min_eq_right hle1, min_eq_left hle2] at hmin_eq
    rw [max_eq_left hle1, max_eq_right hle2] at hmax_eq
    have hu : u₁ = v₂ := Subtype.ext (by rw [← ht1, ← hs2, hmax_eq])
    have hv : v₁ = u₂ := Subtype.ext (by rw [← hs1, ← ht2, hmin_eq])
    rw [hu, hv, Sym2.eq_swap]
  · rw [min_eq_right hle1, min_eq_right hle2] at hmin_eq
    rw [max_eq_left hle1, max_eq_left hle2] at hmax_eq
    have hu : u₁ = u₂ := Subtype.ext (by rw [← ht1, ← ht2, hmax_eq])
    have hv : v₁ = v₂ := Subtype.ext (by rw [← hs1, ← hs2, hmin_eq])
    rw [hu, hv]

/-- If `u, v ∈ closedTri p₀ p₁ p₂` and `openSegment ℝ u v` meets side `segment ℝ p₀ p₁`, then
both `u, v ∈ segment ℝ p₀ p₁`. -/
theorem endpoints_mem_side_of_openSegment_inter {p₀ p₁ p₂ u v : ℂ}
    (hp : 0 < orient2D p₀ p₁ p₂)
    (hu : u ∈ closedTri p₀ p₁ p₂) (hv : v ∈ closedTri p₀ p₁ p₂)
    {z : ℂ} (hz_uv : z ∈ openSegment ℝ u v) (hz_side : z ∈ segment ℝ p₀ p₁) :
    u ∈ segment ℝ p₀ p₁ ∧ v ∈ segment ℝ p₀ p₁ := by
  have hz0 : orient2D p₀ p₁ z = 0 := by
    rw [segment_eq_image] at hz_side
    obtain ⟨t, _, rfl⟩ := hz_side
    rw [orient2D_affine_third p₀ p₁ p₀ p₁ (1 - t) t (by ring)]; simp
  rw [openSegment_eq_image] at hz_uv
  obtain ⟨s, ⟨hs0, hs1⟩, hz_eq⟩ := hz_uv
  dsimp only at hz_eq
  rw [mem_closedTri_iff] at hu hv
  have hlin : (1 - s) * orient2D p₀ p₁ u + s * orient2D p₀ p₁ v = 0 := by
    rw [← orient2D_affine_third p₀ p₁ u v (1 - s) s (by ring), hz_eq, hz0]
  have hu0 : orient2D p₀ p₁ u = 0 := by nlinarith [hu.1, hv.1]
  have hv0 : orient2D p₀ p₁ v = 0 := by nlinarith [hu.1, hv.1]
  have hside_of_zero : ∀ w : ℂ, w ∈ closedTri p₀ p₁ p₂ → orient2D p₀ p₁ w = 0 →
      w ∈ segment ℝ p₀ p₁ := by
    intro w hw hw0
    rw [mem_closedTri_iff] at hw
    have hbary := barycentric_eq p₀ p₁ p₂ w hp.ne'
    have hsum : orient2D p₁ p₂ w + orient2D p₂ p₀ w = orient2D p₀ p₁ p₂ := by
      have := orient2D_sum_eq p₀ p₁ p₂ w; linarith
    rw [hw0, zero_div, zero_smul, add_zero] at hbary
    rw [segment_eq_image]
    refine ⟨orient2D p₂ p₀ w / orient2D p₀ p₁ p₂,
      ⟨div_nonneg hw.2.2 hp.le, (div_le_one hp).mpr (by linarith [hw.2.1])⟩, ?_⟩
    dsimp only
    have hc1 : 1 - orient2D p₂ p₀ w / orient2D p₀ p₁ p₂ =
        orient2D p₁ p₂ w / orient2D p₀ p₁ p₂ := by field_simp [hp.ne']; linarith
    rw [hc1, ← hbary]
  exact ⟨hside_of_zero u hu hu0, hside_of_zero v hv hv0⟩

/-- Adding `perimGraph V p₀ p₁ p₂` to an admissible PSLG `H₀` on `↥V ⊆ closedTri p₀ p₁ p₂` keeps
admissibility. -/
theorem isAdmissiblePSLG_sup_perimGraph {p₀ p₁ p₂ : ℂ} (hp : 0 < orient2D p₀ p₁ p₂)
    {V : Finset ℂ} (hV_sub : ∀ v ∈ V, v ∈ closedTri p₀ p₁ p₂)
    {H₀ : SimpleGraph ↥V} (hH₀ : IsAdmissiblePSLG H₀) :
    IsAdmissiblePSLG (H₀ ⊔ perimGraph V p₀ p₁ p₂) := by
  have hp01 : p₀ ≠ p₁ := fun h ↦ by subst h; simp at hp
  have hp12 : p₁ ≠ p₂ := fun h ↦ by subst h; simp at hp
  have hp20 : p₂ ≠ p₀ := fun h ↦ by subst h; simp at hp
  have hp_cyc1 : 0 < orient2D p₁ p₂ p₀ := by rwa [← orient2D_cyclic p₀ p₁ p₂]
  have hp_cyc2 : 0 < orient2D p₂ p₀ p₁ := by
    rw [orient2D_cyclic p₀ p₁ p₂, orient2D_cyclic p₁ p₂ p₀] at hp; exact hp
  have hno : ∀ u v w : ↥V, (H₀ ⊔ perimGraph V p₀ p₁ p₂).Adj u v →
      w.1 ∉ openSegment ℝ u.1 v.1 := by
    intro u v w hadj
    rcases hadj with h | h
    · exact hH₀.no_vert_in_openEdge u v w h
    · rcases h with ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ | ⟨_, _, _, hn⟩ <;> exact hn w
  refine ⟨hno, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
  -- Helper: if edge `{u₂, v₂}` is a perimeter sub-edge on side `(q₀, q₁)`, then any edge `{u₁, v₁}`
  -- whose open segment meets `openSegment u₂ v₂` must also lie on side `(q₀, q₁)`!
  have hvs_side : ∀ {q₀ q₁ q₂ : ℂ}, 0 < orient2D q₀ q₁ q₂ →
      (∀ v ∈ V, v ∈ closedTri q₀ q₁ q₂) →
      ∀ {a₁ b₁ a₂ b₂ : ↥V}, (H₀ ⊔ perimGraph V p₀ p₁ p₂).Adj a₁ b₁ →
        IsConsecOnSeg V q₀ q₁ a₂ b₂ → s(a₁, b₁) ≠ s(a₂, b₂) →
        Disjoint (openSegment ℝ a₁.1 b₁.1) (openSegment ℝ a₂.1 b₂.1) := by
    intro q₀ q₁ q₂ hq hVq a₁ b₁ a₂ b₂ ha1 ha2 hne'
    have hq01 : q₀ ≠ q₁ := fun h ↦ by subst h; simp at hq
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hz_side : z ∈ segment ℝ q₀ q₁ :=
      (convex_segment q₀ q₁).segment_subset ha2.2.1 ha2.2.2.1 (openSegment_subset_segment ℝ _ _ hz2)
    have hends := endpoints_mem_side_of_openSegment_inter hq (hVq a₁.1 a₁.2) (hVq b₁.1 b₁.2)
      hz1 hz_side
    have hdisj := openSegment_disjoint_of_collinear_no_vert hq01
      ((H₀ ⊔ perimGraph V p₀ p₁ p₂).ne_of_adj ha1) ha2.1 hends.1 hends.2
      ha2.2.1 ha2.2.2.1 (fun w ↦ hno a₁ b₁ w ha1) ha2.2.2.2 hne'
    exact Set.disjoint_left.mp hdisj hz1 hz2
  have hV_cyc1 : ∀ v ∈ V, v ∈ closedTri p₁ p₂ p₀ := fun v hv ↦ by
    rw [← closedTri_cyclic p₀ p₁ p₂]; exact hV_sub v hv
  have hV_cyc2 : ∀ v ∈ V, v ∈ closedTri p₂ p₀ p₁ := fun v hv ↦ by
    rw [← closedTri_cyclic p₁ p₂ p₀, ← closedTri_cyclic p₀ p₁ p₂]; exact hV_sub v hv
  rcases h2 with h2H | h2P
  · rcases h1 with h1H | h1P
    · exact hH₀.edges_disjoint_open u₁ v₁ u₂ v₂ h1H h2H hne
    · rcases h1P with h1P | h1P | h1P
      · exact (hvs_side hp hV_sub (Or.inl h2H) h1P hne.symm).symm
      · exact (hvs_side hp_cyc1 hV_cyc1 (Or.inl h2H) h1P hne.symm).symm
      · exact (hvs_side hp_cyc2 hV_cyc2 (Or.inl h2H) h1P hne.symm).symm
  · rcases h2P with h2P | h2P | h2P
    · exact hvs_side hp hV_sub h1 h2P hne
    · exact hvs_side hp_cyc1 hV_cyc1 h1 h2P hne
    · exact hvs_side hp_cyc2 hV_cyc2 h1 h2P hne

/-- The boundary of `closedTri p₀ p₁ p₂` is covered by the edges of `perimGraph V p₀ p₁ p₂`
whenever `{p₀, p₁, p₂} ⊆ V`. -/
theorem side_subset_union_perimGraph {V : Finset ℂ} {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V)
    (hpq : p ≠ q) :
    segment ℝ p q ⊆ ⋃ (u : ↥V) (v : ↥V) (_ : IsConsecOnSeg V p q u v), segment ℝ u.1 v.1 := by
  classical
  intro z hz
  rw [segment_eq_image] at hz
  obtain ⟨tz, htz, rfl⟩ := hz
  -- Project `V ∩ segment p q` to their parameters `t ∈ [0, 1]`.
  let Tset : Finset ℝ :=
    (V.filter fun w ↦ w ∈ segment ℝ p q).image fun w ↦
      ((w - p).re * (q - p).re + (w - p).im * (q - p).im) /
        ((q - p).re ^ 2 + (q - p).im ^ 2)
  have hden_pos : 0 < (q - p).re ^ 2 + (q - p).im ^ 2 := by
    have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have := Complex.normSq_pos.mpr hqp
    rw [Complex.normSq_apply] at this; nlinarith
  have hparam_of_mem : ∀ w ∈ segment ℝ p q,
      let tw := ((w - p).re * (q - p).re + (w - p).im * (q - p).im) /
        ((q - p).re ^ 2 + (q - p).im ^ 2)
      tw ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - tw) • p + tw • q = w := by
    intro w hw
    rw [segment_eq_image] at hw
    obtain ⟨t, ht, hw_eq⟩ := hw
    have htw : ((w - p).re * (q - p).re + (w - p).im * (q - p).im) /
        ((q - p).re ^ 2 + (q - p).im ^ 2) = t := by
      rw [← hw_eq]
      have hsub : ((1 - t) • p + t • q) - p = t • (q - p) := by module
      rw [hsub]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      field_simp [hden_pos.ne']
    dsimp only; rw [htw]; exact ⟨ht, hw_eq⟩
  have h0T : (0 : ℝ) ∈ Tset := by
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, left_mem_segment ℝ p q⟩, ?_⟩
    simp
  have h1T : (1 : ℝ) ∈ Tset := by
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, right_mem_segment ℝ p q⟩, ?_⟩
    field_simp [hden_pos.ne']
  -- Find the largest `t₁ ∈ Tset` with `t₁ ≤ tz` and smallest `t₂ ∈ Tset` with `tz < t₂`.
  have hleft_ne : (Tset.filter (· ≤ tz)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨h0T, htz.1⟩⟩
  by_cases htz1 : tz = 1
  · subst htz1
    -- Take the largest `t₁ ∈ Tset` strictly `< 1`, paired with `1`.
    have hlt_ne : (Tset.filter (· < 1)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨h0T, zero_lt_one⟩⟩
    obtain ⟨t₁, ht1_mem, ht1_max⟩ := (Tset.filter (· < 1)).exists_max_image id hlt_ne
    have ht1_T : t₁ ∈ Tset := (Finset.mem_filter.mp ht1_mem).1
    have ht1_lt : t₁ < 1 := (Finset.mem_filter.mp ht1_mem).2
    obtain ⟨u, hu_filt, hu_t⟩ := Finset.mem_image.mp ht1_T
    have hu_V : u ∈ V := (Finset.mem_filter.mp hu_filt).1
    have hu_seg : u ∈ segment ℝ p q := (Finset.mem_filter.mp hu_filt).2
    have hu_eq : (1 - t₁) • p + t₁ • q = u := hu_t ▸ (hparam_of_mem u hu_seg).2
    refine Set.mem_iUnion.mpr ⟨⟨u, hu_V⟩, Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
      Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
    · refine ⟨fun heq ↦ ?_, hu_seg, right_mem_segment ℝ p q, fun w hw ↦ ?_⟩
      · have hval : u = q := congrArg Subtype.val heq
        have hdiff : (1 - t₁) • (p - q) = 0 := by
          have : ((1 - t₁) • p + t₁ • q) - q = (1 - t₁) • (p - q) := by module
          rw [← this, hu_eq, hval, sub_self]
        rcases smul_eq_zero.mp hdiff with h0 | h0
        · linarith
        · exact hpq (sub_eq_zero.mp h0)
      · rw [openSegment_eq_image] at hw
        obtain ⟨μ, ⟨hμ0, hμ1⟩, hw_eq⟩ := hw
        dsimp only at hw_eq
        have hw_seg : w.1 ∈ segment ℝ p q :=
          (convex_segment p q).segment_subset hu_seg (right_mem_segment ℝ p q)
            (openSegment_subset_segment ℝ _ _ (by rw [openSegment_eq_image]; exact ⟨μ, ⟨hμ0, hμ1⟩,
              hw_eq⟩))
        set tw := ((w.1 - p).re * (q - p).re + (w.1 - p).im * (q - p).im) /
          ((q - p).re ^ 2 + (q - p).im ^ 2)
        have htw_mem : tw ∈ Tset :=
          Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw_seg⟩, rfl⟩
        have htw_eq : tw = (1 - μ) * t₁ + μ * 1 := by
          have h1 := (hparam_of_mem w.1 hw_seg).2
          have h2 : (1 - ((1 - μ) * t₁ + μ * 1)) • p + ((1 - μ) * t₁ + μ * 1) • q = w.1 := by
            rw [← hw_eq, ← hu_eq]; module
          have hdiff : (tw - ((1 - μ) * t₁ + μ * 1)) • (q - p) = 0 := by
            have : ((1 - tw) • p + tw • q) - ((1 - ((1 - μ) * t₁ + μ * 1)) • p +
                ((1 - μ) * t₁ + μ * 1) • q) = (tw - ((1 - μ) * t₁ + μ * 1)) • (q - p) := by module
            rw [← this, h1, h2, sub_self]
          rcases smul_eq_zero.mp hdiff with h0 | h0
          · linarith
          · exact absurd (sub_eq_zero.mp h0) hpq.symm
        have htw_lt : tw < 1 := by nlinarith
        have hle := ht1_max tw (Finset.mem_filter.mpr ⟨htw_mem, htw_lt⟩)
        dsimp only [id] at hle
        nlinarith
    · simpa using right_mem_segment ℝ u q
  · have htz_lt1 : tz < 1 := lt_of_le_of_ne htz.2 htz1
    obtain ⟨t₁, ht1_mem, ht1_max⟩ := (Tset.filter (· ≤ tz)).exists_max_image id hleft_ne
    have hright_ne : (Tset.filter (tz < ·)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨h1T, htz_lt1⟩⟩
    obtain ⟨t₂, ht2_mem, ht2_min⟩ := (Tset.filter (tz < ·)).exists_min_image id hright_ne
    have ht1_T : t₁ ∈ Tset := (Finset.mem_filter.mp ht1_mem).1
    have ht1_le : t₁ ≤ tz := (Finset.mem_filter.mp ht1_mem).2
    have ht2_T : t₂ ∈ Tset := (Finset.mem_filter.mp ht2_mem).1
    have ht2_gt : tz < t₂ := (Finset.mem_filter.mp ht2_mem).2
    have ht12 : t₁ < t₂ := lt_of_le_of_lt ht1_le ht2_gt
    obtain ⟨u, hu_filt, hu_t⟩ := Finset.mem_image.mp ht1_T
    obtain ⟨v, hv_filt, hv_t⟩ := Finset.mem_image.mp ht2_T
    have hu_V : u ∈ V := (Finset.mem_filter.mp hu_filt).1
    have hu_seg : u ∈ segment ℝ p q := (Finset.mem_filter.mp hu_filt).2
    have hv_V : v ∈ V := (Finset.mem_filter.mp hv_filt).1
    have hv_seg : v ∈ segment ℝ p q := (Finset.mem_filter.mp hv_filt).2
    have hu_eq : (1 - t₁) • p + t₁ • q = u := hu_t ▸ (hparam_of_mem u hu_seg).2
    have hv_eq : (1 - t₂) • p + t₂ • q = v := hv_t ▸ (hparam_of_mem v hv_seg).2
    refine Set.mem_iUnion.mpr ⟨⟨u, hu_V⟩, Set.mem_iUnion.mpr ⟨⟨v, hv_V⟩,
      Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
    · refine ⟨fun heq ↦ ?_, hu_seg, hv_seg, fun w hw ↦ ?_⟩
      · have hval : u = v := congrArg Subtype.val heq
        have hdiff : (t₁ - t₂) • (q - p) = 0 := by
          have : ((1 - t₁) • p + t₁ • q) - ((1 - t₂) • p + t₂ • q) = (t₁ - t₂) • (q - p) := by
            module
          rw [← this, hu_eq, hv_eq, hval, sub_self]
        rcases smul_eq_zero.mp hdiff with h0 | h0
        · linarith
        · exact hpq.symm (sub_eq_zero.mp h0)
      · rw [openSegment_eq_image] at hw
        obtain ⟨μ, ⟨hμ0, hμ1⟩, hw_eq⟩ := hw
        dsimp only at hw_eq
        have hw_seg : w.1 ∈ segment ℝ p q :=
          (convex_segment p q).segment_subset hu_seg hv_seg
            (openSegment_subset_segment ℝ _ _ (by rw [openSegment_eq_image]; exact ⟨μ, ⟨hμ0, hμ1⟩,
              hw_eq⟩))
        set tw := ((w.1 - p).re * (q - p).re + (w.1 - p).im * (q - p).im) /
          ((q - p).re ^ 2 + (q - p).im ^ 2)
        have htw_mem : tw ∈ Tset :=
          Finset.mem_image.mpr ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw_seg⟩, rfl⟩
        have htw_eq : tw = (1 - μ) * t₁ + μ * t₂ := by
          have h1 := (hparam_of_mem w.1 hw_seg).2
          have h2 : (1 - ((1 - μ) * t₁ + μ * t₂)) • p + ((1 - μ) * t₁ + μ * t₂) • q = w.1 := by
            rw [← hw_eq, ← hu_eq, ← hv_eq]; module
          have hdiff : (tw - ((1 - μ) * t₁ + μ * t₂)) • (q - p) = 0 := by
            have : ((1 - tw) • p + tw • q) - ((1 - ((1 - μ) * t₁ + μ * t₂)) • p +
                ((1 - μ) * t₁ + μ * t₂) • q) = (tw - ((1 - μ) * t₁ + μ * t₂)) • (q - p) := by module
            rw [← this, h1, h2, sub_self]
          rcases smul_eq_zero.mp hdiff with h0 | h0
          · linarith
          · exact absurd (sub_eq_zero.mp h0) hpq.symm
        have htw_btwn : t₁ < tw ∧ tw < t₂ := ⟨by nlinarith, by nlinarith⟩
        by_cases hle : tw ≤ tz
        · have := ht1_max tw (Finset.mem_filter.mpr ⟨htw_mem,
          hle⟩); dsimp only [id] at this; linarith
        · have := ht2_min tw (Finset.mem_filter.mpr ⟨htw_mem, not_le.mp hle⟩)
          dsimp only [id] at this; linarith
    · rw [segment_eq_image]
      have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht12
      refine ⟨(tz - t₁) / (t₂ - t₁), ⟨div_nonneg (sub_nonneg.mpr ht1_le) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      dsimp only
      rw [← hu_eq, ← hv_eq]
      have hc1 : (1 - (tz - t₁) / (t₂ - t₁)) * (1 - t₁) + ((tz - t₁) / (t₂ - t₁)) * (1 - t₂) =
          1 - tz := by field_simp [hpos.ne']; ring
      have hc2 : (1 - (tz - t₁) / (t₂ - t₁)) * t₁ + ((tz - t₁) / (t₂ - t₁)) * t₂ = tz := by
        field_simp [hpos.ne']; ring
      calc (1 - (tz - t₁) / (t₂ - t₁)) • ((1 - t₁) • p + t₁ • q) +
            ((tz - t₁) / (t₂ - t₁)) • ((1 - t₂) • p + t₂ • q)
          = ((1 - (tz - t₁) / (t₂ - t₁)) * (1 - t₁) + ((tz - t₁) / (t₂ - t₁)) * (1 - t₂)) • p +
            ((1 - (tz - t₁) / (t₂ - t₁)) * t₁ + ((tz - t₁) / (t₂ - t₁)) * t₂) • q := by module
        _ = (1 - tz) • p + tz • q := by rw [hc1, hc2]

/-- An **empty CCW triangle** `(a, b, c)` in an admissible PSLG `G` on `↥V`:
`0 < orient2D a b c`, all three edges belong to `G`, and `openTri a b c` is disjoint from `V`
and from every closed edge segment of `G`. -/
structure IsEmptyTri {V : Finset ℂ} (G : SimpleGraph ↥V) (a b c : ↥V) : Prop where
  orient_pos : 0 < orient2D a.1 b.1 c.1
  adj_ab : G.Adj a b
  adj_bc : G.Adj b c
  adj_ca : G.Adj c a
  no_vert_in : ∀ v : ↥V, v.1 ∉ openTri a.1 b.1 c.1
  no_edge_in : ∀ u v : ↥V, G.Adj u v → Disjoint (openTri a.1 b.1 c.1) (segment ℝ u.1 v.1)

/-- Any point in `closedTri a b c \ openTri a b c` lies on one of the three closed sides. -/
theorem mem_sides_of_mem_closedTri_not_openTri {a b c z : ℂ} (h : 0 < orient2D a b c)
    (hz_cl : z ∈ closedTri a b c) (hz_no : z ∉ openTri a b c) :
    z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c ∨ z ∈ segment ℝ c a := by
  rw [mem_closedTri_iff] at hz_cl
  rw [mem_openTri_iff] at hz_no
  have hbary := barycentric_eq a b c z h.ne'
  have hsum := orient2D_sum_eq a b c z
  by_cases ha0 : orient2D a b z = 0
  · left
    rw [ha0, zero_div, zero_smul, add_zero] at hbary
    rw [segment_eq_image]
    refine ⟨orient2D c a z / orient2D a b c,
      ⟨div_nonneg hz_cl.2.2 h.le, (div_le_one h).mpr (by linarith [hz_cl.2.1])⟩, ?_⟩
    dsimp only
    have hc : 1 - orient2D c a z / orient2D a b c = orient2D b c z / orient2D a b c := by
      field_simp [h.ne']; linarith
    rw [hc, ← hbary]
  · by_cases hb0 : orient2D b c z = 0
    · right; left
      rw [hb0, zero_div, zero_smul, zero_add] at hbary
      rw [segment_eq_image]
      refine ⟨orient2D a b z / orient2D a b c,
        ⟨div_nonneg hz_cl.1 h.le, (div_le_one h).mpr (by linarith [hz_cl.2.2])⟩, ?_⟩
      dsimp only
      have hc : 1 - orient2D a b z / orient2D a b c = orient2D c a z / orient2D a b c := by
        field_simp [h.ne']; linarith
      rw [hc, ← hbary]
    · right; right
      have hc0 : orient2D c a z = 0 := by
        by_contra hne0
        exact hz_no ⟨lt_of_le_of_ne hz_cl.1 (Ne.symm ha0), lt_of_le_of_ne hz_cl.2.1 (Ne.symm hb0),
          lt_of_le_of_ne hz_cl.2.2 (Ne.symm hne0)⟩
      rw [hc0, zero_div, zero_smul, add_zero] at hbary
      rw [segment_eq_image]
      refine ⟨orient2D b c z / orient2D a b c,
        ⟨div_nonneg hz_cl.2.1 h.le, (div_le_one h).mpr (by linarith [hz_cl.1])⟩, ?_⟩
      dsimp only
      have hc : 1 - orient2D b c z / orient2D a b c = orient2D a b z / orient2D a b c := by
        field_simp [h.ne']; linarith
      rw [hc, add_comm, ← hbary]

end SingleTriangleConstrainedTriangulation

end Papers.arxiv_2103_05931
