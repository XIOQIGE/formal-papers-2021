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
public import Papers.arxiv_2108_07441.PolygonTriangulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2108_07441.HyperbolicDisks
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.ParabolicBridge

/-!
# Dual-Tree Capture Walks and Half-Plane Sandwiching for Grid Graphs

This module provides the Euclidean half-plane propagation, narrow-corridor four-ray angle bound,
and acyclic dual-tree boundary-walk machinery used in Theorem 5 (`GridGraphs.lean`).

## Main definitions and results

* `dot2`: standard real inner product on `ℂ`.
* `halfplane_step_in_ball`: crossing an internal triangulation diagonal propagates half-plane
  inclusion inside a ball avoiding the shared vertex.
* `halfplane_cone_bound_in_ball`: quantitative corridor bound from half-plane containment inside a
  ball.
* `segment_line_inter_ball_subset_openSegment`: any line-ball intersection of a segment whose
  endpoints lie outside the ball lies on the open segment.
* `two_rays_small_angle_of_four_narrow`: four hyperbolic rays from `I` of length `≥ c` whose
  distance-`r'` points lie in `{|re| ≤ δ}` contain a pair forming angle `≤ 8 * δ / r'`.
* `walk_to_boundary_halfplane`: an uncaptured point in a triangulated polygon reaches a boundary
  edge within `≤ (m - 2) * δ_step` hyperbolic distance while preserving half-plane containment.
-/

open Matrix.ProjectiveSpecialLinearGroup Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Real Inner Product on `ℂ` and Half-Plane Propagation in a Ball -/

/-- Standard Euclidean inner product on `ℂ ≃ ℝ²`. -/
def dot2 (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

theorem dot2_comm (a b : ℂ) : dot2 a b = dot2 b a := by
  simp only [dot2]; ring

theorem dot2_add_left (a b c : ℂ) : dot2 (a + b) c = dot2 a c + dot2 b c := by
  simp only [dot2, Complex.add_re, Complex.add_im]; ring

theorem dot2_sub_left (a b c : ℂ) : dot2 (a - b) c = dot2 a c - dot2 b c := by
  simp only [dot2, Complex.sub_re, Complex.sub_im]; ring

theorem dot2_smul_left (t : ℝ) (a b : ℂ) : dot2 (t • a) b = t * dot2 a b := by
  simp only [dot2, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

theorem dot2_self (a : ℂ) : dot2 a a = ‖a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dot2]

theorem dot2_I_mul_self (a : ℂ) : dot2 (Complex.I * a) a = 0 := by
  simp only [dot2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem dot2_I_mul_eq_cross2D (u v : ℂ) :
    dot2 v (Complex.I * u) = SimpleGraph.cross2D u v := by
  simp only [dot2, SimpleGraph.cross2D_def, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]; ring

theorem abs_dot2_le (a b : ℂ) : |dot2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : dot2 a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, dot2]
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b))

theorem dot2_ortho_decomp {n : ℂ} (hn : ‖n‖ = 1) (a b : ℂ) :
    dot2 a b = dot2 a n * dot2 b n + dot2 a (Complex.I * n) * dot2 b (Complex.I * n) := by
  have hns : n.re * n.re + n.im * n.im = 1 := by
    have := dot2_self n; rw [hn, one_pow] at this; exact this
  simp only [dot2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination -(a.re * b.re + a.im * b.im) * hns

/-- **Half-plane propagation across a triangle corner in a ball**: if `U ∉ ball O R`, `z ∈ UV ∩ B`,
`z' ∈ UW ∩ B`, and linear functionals `L_in(x) = dot2 (x - U) n_in`, `L_out(x) = dot2 (x - U) n_out`
vanish on lines `UV` and `UW` respectively with `L_in(W) < 0 < L_out(V)`, then every point `p ∈ B`
with `L_in(p) ≥ 0` satisfies `L_out(p) > 0`. -/
theorem halfplane_step_in_ball {U V W O z z' n_in n_out : ℂ} {R s_in s_out : ℝ}
    (hU_out : U ∉ Metric.ball O R)
    (hz_seg : z ∈ segment ℝ U V) (hz_ball : z ∈ Metric.ball O R)
    (hz'_seg : z' ∈ segment ℝ U W) (hz'_ball : z' ∈ Metric.ball O R)
    (hn_in : ∀ x, dot2 (x - U) n_in = s_in * SimpleGraph.cross2D (V - U) (x - U))
    (hn_out : ∀ x, dot2 (x - U) n_out = s_out * SimpleGraph.cross2D (W - U) (x - U))
    (hW_neg : dot2 (W - U) n_in < 0) (hV_pos : 0 < dot2 (V - U) n_out) :
    ∀ p ∈ Metric.ball O R, 0 ≤ dot2 (p - U) n_in → 0 < dot2 (p - U) n_out := by
  have hz_ne_U : z ≠ U := fun h ↦ hU_out (h ▸ hz_ball)
  have hz'_ne_U : z' ≠ U := fun h ↦ hU_out (h ▸ hz'_ball)
  have hW_ne_U : W ≠ U := fun h ↦ by
    rw [h, sub_self] at hW_neg
    simp [dot2] at hW_neg
  have hs_out_ne : s_out ≠ 0 := fun h ↦ by
    have := hn_out V; rw [h, zero_mul] at this; linarith
  -- Express `z - U = r • (V - U)` (`0 < r ≤ 1`) and `z' - U = r' • (W - U)` (`0 < r' ≤ 1`).
  rcases hz_seg with ⟨a, r, ha, hr, har, hz_eq⟩
  have hz_diff : z - U = r • (V - U) := by
    calc z - U = a • U + r • V - (a + r) • U := by rw [hz_eq, har, one_smul]
      _ = r • (V - U) := by module
  have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hz_ne_U (sub_eq_zero.mp (by
    rw [hz_diff, ← h0, zero_smul]))
  rcases hz'_seg with ⟨a', r', ha', hr', har', hz'_eq⟩
  have hz'_diff : z' - U = r' • (W - U) := by
    calc z' - U = a' • U + r' • W - (a' + r') • U := by rw [hz'_eq, har', one_smul]
      _ = r' • (W - U) := by module
  have hr'_pos : 0 < r' := lt_of_le_of_ne hr' fun h0 ↦ hz'_ne_U (sub_eq_zero.mp (by
    rw [hz'_diff, ← h0, zero_smul]))
  have hLin_z : dot2 (z - U) n_in = 0 := by
    rw [hn_in, hz_diff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero,
      mul_zero]
  have hLout_z : 0 < dot2 (z - U) n_out := by
    rw [hz_diff, dot2_smul_left]; exact mul_pos hr_pos hV_pos
  intro p hp_ball hp_in
  by_contra hle; push Not at hle
  set α := dot2 (z - U) n_out
  set β := dot2 (p - U) n_out
  have hden : 0 < α - β := by linarith
  set lam := α / (α - β)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  set q : ℂ := (1 - lam) • z + lam • p
  have hq_ball : q ∈ Metric.ball O R :=
    (convex_ball O R) hz_ball hp_ball (sub_nonneg.mpr hlam1) hlam0 (by ring)
  have hq_diff : q - U = (1 - lam) • (z - U) + lam • (p - U) := by dsimp only [q]; module
  have hq_in : 0 ≤ dot2 (q - U) n_in := by
    rw [hq_diff, dot2_add_left, dot2_smul_left, dot2_smul_left, hLin_z, mul_zero, zero_add]
    exact mul_nonneg hlam0 hp_in
  have hq_out : dot2 (q - U) n_out = 0 := by
    rw [hq_diff, dot2_add_left, dot2_smul_left, dot2_smul_left]
    change (1 - lam) * α + lam * β = 0
    dsimp only [lam]; field_simp [hden.ne']; ring
  have hcr_q : SimpleGraph.cross2D (W - U) (q - U) = 0 := by
    have h1 := hn_out q; rw [hq_out] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hs_out_ne
  obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul (sub_ne_zero.mpr hW_ne_U)).mp hcr_q
  have ht_le : t ≤ 0 := by
    rw [ht, dot2_smul_left] at hq_in
    nlinarith
  have hden2 : 0 < r' - t := by linarith
  have hU_comb : U = (r' / (r' - t)) • q + ((-t) / (r' - t)) • z' := by
    have hq_eq : q = U + t • (W - U) := by rw [← ht]; abel
    have hz'_eq2 : z' = U + r' • (W - U) := by rw [← hz'_diff]; abel
    rw [hq_eq, hz'_eq2, smul_add, smul_add, smul_smul, smul_smul]
    have hc1 : r' / (r' - t) + (-t) / (r' - t) = 1 := by field_simp [hden2.ne']; ring
    have hc2 : r' / (r' - t) * t + (-t) / (r' - t) * r' = 0 := by field_simp [hden2.ne']; ring
    calc U = (1 : ℝ) • U + (0 : ℝ) • (W - U) := by simp
      _ = (r' / (r' - t) + (-t) / (r' - t)) • U +
          (r' / (r' - t) * t + (-t) / (r' - t) * r') • (W - U) := by rw [hc1, hc2]
      _ = _ := by module
  have hU_ball : U ∈ Metric.ball O R := by
    rw [hU_comb]
    exact (convex_ball O R) hq_ball hz'_ball (div_nonneg hr'_pos.le hden2.le)
      (div_nonneg (by linarith) hden2.le) (by field_simp [hden2.ne']; ring)
  exact hU_out hU_ball

/-- **Quantitative half-plane corridor bound**: if `{dot2 (x - z₁) n₁ ≥ 0} ∩ ball O R` is contained
in `{dot2 (x - q₁) ν₁ ≥ 0}` with unit normals `‖n₁‖ = ‖ν₁‖ = 1` and `dist z₁ O, dist q₁ O ≤ η`
(`16 * η ≤ R`), then every `w ∈ ball O (R / 2)` with `dot2 (w - q₁) ν₁ ≥ 0` satisfies
`dot2 (w - O) n₁ ≥ -9 * η`. -/
theorem halfplane_cone_bound_in_ball {O z₁ q₁ n₁ ν₁ : ℂ} {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hηR : 16 * η ≤ R)
    (hn₁ : ‖n₁‖ = 1) (hν₁ : ‖ν₁‖ = 1)
    (hz₁ : dist z₁ O ≤ η) (hq₁ : dist q₁ O ≤ η)
    (himp : ∀ x ∈ Metric.ball O R, 0 ≤ dot2 (x - z₁) n₁ → 0 ≤ dot2 (x - q₁) ν₁) :
    ∀ w ∈ Metric.ball O (R / 2), 0 ≤ dot2 (w - q₁) ν₁ → -9 * η ≤ dot2 (w - O) n₁ := by
  have hzq : ‖z₁ - q₁‖ ≤ 2 * η := by
    rw [← dist_eq_norm]
    exact (dist_triangle z₁ O q₁).trans (by rw [dist_comm O q₁]; linarith)
  have hzq_dot : |dot2 (z₁ - q₁) ν₁| ≤ 2 * η :=
    (abs_dot2_le _ _).trans (by rw [hν₁, mul_one]; exact hzq)
  have hmem_step : ∀ u : ℂ, ‖u‖ = 1 → z₁ + (R / 2) • u ∈ Metric.ball O R := fun u hu ↦ by
    rw [Metric.mem_ball]
    have h1 : dist (z₁ + (R / 2) • u) z₁ = R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hu, mul_one]
    have h2 := dist_triangle (z₁ + (R / 2) • u) z₁ O
    linarith
  have hIn1 : ‖Complex.I * n₁‖ = 1 := by rw [norm_mul, Complex.norm_I, hn₁, mul_one]
  -- Test `x₊ = z₁ + (R/2) • (I * n₁)` and `x₋ = z₁ - (R/2) • (I * n₁)`!
  have hpos_perp : 0 ≤ dot2 (z₁ - q₁) ν₁ + (R / 2) * dot2 (Complex.I * n₁) ν₁ := by
    have hx := himp (z₁ + (R / 2) • (Complex.I * n₁)) (hmem_step _ hIn1) (by
      rw [add_sub_cancel_left, dot2_smul_left, dot2_I_mul_self, mul_zero])
    have heq : z₁ + (R / 2) • (Complex.I * n₁) - q₁ = (z₁ - q₁) + (R / 2) • (Complex.I * n₁) := by
      abel
    rwa [heq, dot2_add_left, dot2_smul_left] at hx
  have hneg_perp : 0 ≤ dot2 (z₁ - q₁) ν₁ - (R / 2) * dot2 (Complex.I * n₁) ν₁ := by
    have hneg_norm : ‖-(Complex.I * n₁)‖ = 1 := by rw [norm_neg, hIn1]
    have hx := himp (z₁ + (R / 2) • (-(Complex.I * n₁))) (hmem_step _ hneg_norm) (by
      rw [add_sub_cancel_left, dot2_smul_left]
      have : dot2 (-(Complex.I * n₁)) n₁ = -dot2 (Complex.I * n₁) n₁ := by
        simp only [dot2, Complex.neg_re, Complex.neg_im]; ring
      rw [this, dot2_I_mul_self, neg_zero, mul_zero])
    have heq : z₁ + (R / 2) • (-(Complex.I * n₁)) - q₁ =
        (z₁ - q₁) + (-(R / 2)) • (Complex.I * n₁) := by module
    rw [heq, dot2_add_left, dot2_smul_left] at hx
    linarith
  have hperp_abs : |dot2 (Complex.I * n₁) ν₁| ≤ 4 * η / R := by
    have habs : (R / 2) * |dot2 (Complex.I * n₁) ν₁| ≤ 2 * η := by
      rw [abs_le] at hzq_dot
      rcases le_total 0 (dot2 (Complex.I * n₁) ν₁) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    rw [le_div_iff₀ hR]; linarith
  -- Test `x_n = z₁ + (R/2) • n₁` to pin the sign of `dot2 n₁ ν₁`!
  have hpos_n : 0 ≤ dot2 (z₁ - q₁) ν₁ + (R / 2) * dot2 n₁ ν₁ := by
    have hx := himp (z₁ + (R / 2) • n₁) (hmem_step _ hn₁) (by
      rw [add_sub_cancel_left, dot2_smul_left, dot2_self, hn₁, one_pow, mul_one]; positivity)
    have heq : z₁ + (R / 2) • n₁ - q₁ = (z₁ - q₁) + (R / 2) • n₁ := by abel
    rwa [heq, dot2_add_left, dot2_smul_left] at hx
  have hn_nu_ge : (1 : ℝ) / 2 ≤ dot2 n₁ ν₁ := by
    have hpyth : dot2 n₁ ν₁ ^ 2 + dot2 (Complex.I * n₁) ν₁ ^ 2 = 1 := by
      have h1 := dot2_ortho_decomp hn₁ ν₁ ν₁
      rw [dot2_self, hν₁, one_pow, dot2_comm ν₁ n₁, dot2_comm ν₁ (Complex.I * n₁)] at h1
      nlinarith
    have h4 : 4 * η / R ≤ 1 / 4 := (div_le_iff₀ hR).mpr (by linarith)
    have hperp_sq : dot2 (Complex.I * n₁) ν₁ ^ 2 ≤ 1 / 16 := by
      have h1 : |dot2 (Complex.I * n₁) ν₁| ≤ 1 / 4 := hperp_abs.trans h4
      rw [← sq_abs]; nlinarith [abs_nonneg (dot2 (Complex.I * n₁) ν₁)]
    have hnsq : 3 / 4 ≤ dot2 n₁ ν₁ ^ 2 := by linarith
    have hgt_neg : -(1 : ℝ) / 2 < dot2 n₁ ν₁ := by
      rw [abs_le] at hzq_dot; nlinarith
    nlinarith
  -- Now bound `dot2 (w - O) n₁` for any `w ∈ ball O (R / 2)` with `0 ≤ dot2 (w - q₁) ν₁`!
  intro w hw_ball hw_nu
  have hwq_norm : ‖w - q₁‖ ≤ R := by
    rw [← dist_eq_norm]
    have h1 := Metric.mem_ball.mp hw_ball
    have h2 := dist_triangle w O q₁
    rw [dist_comm O q₁] at h2
    linarith
  have hwq_perp : |dot2 (w - q₁) (Complex.I * n₁)| ≤ R :=
    (abs_dot2_le _ _).trans (by rw [hIn1, mul_one]; exact hwq_norm)
  have hdecomp : dot2 (w - q₁) ν₁ =
      dot2 (w - q₁) n₁ * dot2 n₁ ν₁ +
      dot2 (w - q₁) (Complex.I * n₁) * dot2 (Complex.I * n₁) ν₁ := by
    have h1 := dot2_ortho_decomp hn₁ (w - q₁) ν₁
    rwa [dot2_comm ν₁ n₁, dot2_comm ν₁ (Complex.I * n₁)] at h1
  have hprod_le : |dot2 (w - q₁) (Complex.I * n₁) * dot2 (Complex.I * n₁) ν₁| ≤ 4 * η := by
    rw [abs_mul]
    calc |dot2 (w - q₁) (Complex.I * n₁)| * |dot2 (Complex.I * n₁) ν₁|
        ≤ R * (4 * η / R) := mul_le_mul hwq_perp hperp_abs (abs_nonneg _) hR.le
      _ = 4 * η := mul_div_cancel₀ _ hR.ne'
  have hwq_n : -8 * η ≤ dot2 (w - q₁) n₁ := by
    have h1 : -4 * η ≤ dot2 (w - q₁) n₁ * dot2 n₁ ν₁ := by
      rw [abs_le] at hprod_le; linarith
    nlinarith
  have hqO_dot : |dot2 (q₁ - O) n₁| ≤ η :=
    (abs_dot2_le _ _).trans (by rw [hn₁, mul_one, ← dist_eq_norm]; exact hq₁)
  have hsplit : dot2 (w - O) n₁ = dot2 (w - q₁) n₁ + dot2 (q₁ - O) n₁ := by
    rw [show w - O = (w - q₁) + (q₁ - O) by abel, dot2_add_left]
  rw [abs_le] at hqO_dot; linarith

/-- If a Euclidean segment `segment ℝ P Q` has both endpoints outside `ball O R` and contains a
point `q ∈ ball O R`, then every point `s ∈ ball O R` collinear with `P` and `Q` lies on
`openSegment ℝ P Q`. -/
theorem segment_line_inter_ball_subset_openSegment {P Q O q s : ℂ} {R : ℝ}
    (hP_out : P ∉ Metric.ball O R) (hQ_out : Q ∉ Metric.ball O R)
    (hq_seg : q ∈ segment ℝ P Q) (hq_ball : q ∈ Metric.ball O R)
    (hs_ball : s ∈ Metric.ball O R)
    (hcol : SimpleGraph.cross2D (Q - P) (s - P) = 0) :
    s ∈ openSegment ℝ P Q := by
  have hPQ : Q ≠ P := fun h ↦ by
    rw [h, segment_same, Set.mem_singleton_iff] at hq_seg
    exact hP_out (hq_seg ▸ hq_ball)
  obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul (sub_ne_zero.mpr hPQ)).mp hcol
  rcases hq_seg with ⟨a, t₀, ha, ht₀, hat, hq_eq⟩
  have hq_diff : q - P = t₀ • (Q - P) := by
    calc q - P = a • P + t₀ • Q - (a + t₀) • P := by rw [hq_eq, hat, one_smul]
      _ = t₀ • (Q - P) := by module
  have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀ fun h0 ↦ hP_out (by
    have : q = P := sub_eq_zero.mp (by rw [hq_diff, ← h0, zero_smul])
    rwa [← this])
  have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne (by linarith) fun h1 ↦ hQ_out (by
    have : q = Q := by rw [← hq_eq, show a = 0 by linarith, h1]; simp
    rwa [← this])
  have ht_pos : 0 < t := by
    by_contra hle; push Not at hle
    have hden : 0 < t₀ - t := by linarith
    have hP_comb : P = (t₀ / (t₀ - t)) • s + ((-t) / (t₀ - t)) • q := by
      have hs_eq : s = P + t • (Q - P) := by rw [← ht]; abel
      have hq_eq2 : q = P + t₀ • (Q - P) := by rw [← hq_diff]; abel
      rw [hs_eq, hq_eq2, smul_add, smul_add, smul_smul, smul_smul]
      have hc1 : t₀ / (t₀ - t) + (-t) / (t₀ - t) = 1 := by field_simp [hden.ne']; ring
      have hc2 : t₀ / (t₀ - t) * t + (-t) / (t₀ - t) * t₀ = 0 := by field_simp [hden.ne']; ring
      calc P = (1 : ℝ) • P + (0 : ℝ) • (Q - P) := by simp
        _ = (t₀ / (t₀ - t) + (-t) / (t₀ - t)) • P +
            (t₀ / (t₀ - t) * t + (-t) / (t₀ - t) * t₀) • (Q - P) := by rw [hc1, hc2]
        _ = _ := by module
    exact hP_out (hP_comb ▸ (convex_ball O R) hs_ball hq_ball (div_nonneg ht0_pos.le hden.le)
      (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))
  have ht_lt1 : t < 1 := by
    by_contra hge; push Not at hge
    have hden : 0 < t - t₀ := by linarith
    have hQ_comb : Q = ((t - 1) / (t - t₀)) • q + ((1 - t₀) / (t - t₀)) • s := by
      have hs_eq : s = P + t • (Q - P) := by rw [← ht]; abel
      have hq_eq2 : q = P + t₀ • (Q - P) := by rw [← hq_diff]; abel
      rw [hs_eq, hq_eq2, smul_add, smul_add, smul_smul, smul_smul]
      have hc1 : (t - 1) / (t - t₀) + (1 - t₀) / (t - t₀) = 1 := by field_simp [hden.ne']; ring
      have hc2 : (t - 1) / (t - t₀) * t₀ + (1 - t₀) / (t - t₀) * t = 1 := by
        field_simp [hden.ne']; ring
      calc Q = (1 : ℝ) • P + (1 : ℝ) • (Q - P) := by module
        _ = ((t - 1) / (t - t₀) + (1 - t₀) / (t - t₀)) • P +
            ((t - 1) / (t - t₀) * t₀ + (1 - t₀) / (t - t₀) * t) • (Q - P) := by rw [hc1, hc2]
        _ = _ := by module
    exact hQ_out (hQ_comb ▸ (convex_ball O R) hq_ball hs_ball (div_nonneg (by linarith) hden.le)
      (div_nonneg (by linarith) hden.le) (by field_simp [hden.ne']; ring))
  refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
  calc (1 - t) • P + t • Q = P + t • (Q - P) := by module
    _ = P + (s - P) := by rw [ht]
    _ = s := by abel

/-! ### 2. Narrow-Corridor Four-Ray Angle Bound -/

/-- Four hyperbolic rays from `I` whose distance-`r'` points lie in the narrow vertical strip
`{|z.re| ≤ δ}` (`100 * δ ≤ r' ≤ 1 / 1000`) contain two distinct rays forming hyperbolic interior
angle at most `8 * δ / r'`. -/
theorem two_rays_small_angle_of_four_narrow {r' δ : ℝ}
    (hr' : 0 < r') (hr'_small : r' ≤ 1 / 1000)
    (hδ : 0 < δ) (hδ_le : 100 * δ ≤ r')
    {u : Fin 4 → ℍ}
    (hstrip : ∀ i, |(geodesicLine (geodesicBetween UpperHalfPlane.I (u i)) r').re| ≤ δ) :
    ∃ i j : Fin 4, i ≠ j ∧ interiorAngle UpperHalfPlane.I (u i) (u j) ≤ 8 * δ / r' := by
  let w : Fin 4 → ℍ := fun i ↦ geodesicLine (geodesicBetween UpperHalfPlane.I (u i)) r'
  have hw_dist : ∀ i, dist UpperHalfPlane.I (w i) = r' := fun i ↦ by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I (u i)]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hr']
  -- By `cosh_dist'`, `(w i).im` satisfies `((w i).im - cosh r')^2 = sinh r'^2 - (w i).re^2`.
  have hw_quad : ∀ i, ((w i).im - Real.cosh r') ^ 2 = Real.sinh r' ^ 2 - (w i).re ^ 2 := fun i ↦ by
    have hch := UpperHalfPlane.cosh_dist' UpperHalfPlane.I (w i)
    rw [hw_dist i, UpperHalfPlane.I_re, UpperHalfPlane.I_im] at hch
    have him : 0 < (w i).im := (w i).im_pos
    have hmul : Real.cosh r' * (2 * (w i).im) = (w i).re ^ 2 + 1 + (w i).im ^ 2 := by
      field_simp [him.ne'] at hch; linarith
    have hcs := Real.cosh_sq_sub_sinh_sq r'
    nlinarith
  have hsinh_ge : r' ≤ Real.sinh r' := by
    have h1 : MonotoneOn (fun t ↦ Real.sinh t - t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro t _
      have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)
      rw [hd.deriv, sub_nonneg]; exact Real.one_le_cosh t
    have h0 := h1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr'.le hr'.le
    simp only [Real.sinh_zero, sub_self] at h0; linarith
  have hsinh_pos : 0 < Real.sinh r' := lt_of_lt_of_le hr' hsinh_ge
  -- Pigeonhole on the 4 points into 2 bins (`(w i).im ≥ cosh r'` vs `(w i).im < cosh r'`).
  have hex_pair : ∃ i j : Fin 4, i ≠ j ∧
      (Real.cosh r' ≤ (w i).im ∧ Real.cosh r' ≤ (w j).im ∨
       (w i).im ≤ Real.cosh r' ∧ (w j).im ≤ Real.cosh r') := by
    by_cases h0 : Real.cosh r' ≤ (w 0).im <;>
    by_cases h1 : Real.cosh r' ≤ (w 1).im <;>
    by_cases h2 : Real.cosh r' ≤ (w 2).im
    · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, 1, by decide, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, 2, by decide, Or.inl ⟨h0, h2⟩⟩
    · exact ⟨1, 2, by decide, Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩⟩
    · exact ⟨1, 2, by decide, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨0, 2, by decide, Or.inr ⟨le_of_not_ge h0, le_of_not_ge h2⟩⟩
    · exact ⟨0, 1, by decide, Or.inr ⟨le_of_not_ge h0, le_of_not_ge h1⟩⟩
    · exact ⟨0, 1, by decide, Or.inr ⟨le_of_not_ge h0, le_of_not_ge h1⟩⟩
  obtain ⟨i, j, hij, hsame⟩ := hex_pair
  refine ⟨i, j, hij, ?_⟩
  -- Compare `|w i .im - w j .im| ≤ δ` and `|w i .re - w j .re| ≤ 2 * δ`.
  have hre_i : |(w i).re| ≤ δ := hstrip i
  have hre_j : |(w j).re| ≤ δ := hstrip j
  have hre_diff : |(w i).re - (w j).re| ≤ 2 * δ := by
    rw [abs_le] at hre_i hre_j ⊢; constructor <;> linarith
  have hrad_ge : ∀ k : Fin 4, Real.sinh r' / 2 ≤ |(w k).im - Real.cosh r'| := fun k ↦ by
    have hk := hw_quad k
    have hre_k := hstrip k
    have hre_sq : (w k).re ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_k 2
    have hδ_lt : δ ≤ Real.sinh r' / 2 := by linarith
    have hsq : (Real.sinh r' / 2) ^ 2 ≤ |(w k).im - Real.cosh r'| ^ 2 := by
      rw [sq_abs, hk]; nlinarith
    exact le_of_sq_le_sq hsq (abs_nonneg _)
  have him_diff : |(w i).im - (w j).im| ≤ δ := by
    have hsum : Real.sinh r' ≤ |(w i).im - Real.cosh r'| + |(w j).im - Real.cosh r'| := by
      linarith [hrad_ge i, hrad_ge j]
    have hsame_abs : |(w i).im - Real.cosh r' + ((w j).im - Real.cosh r')| =
        |(w i).im - Real.cosh r'| + |(w j).im - Real.cosh r'| := by
      rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    have hprod_eq : ((w i).im - (w j).im) * ((w i).im - Real.cosh r' + ((w j).im - Real.cosh r')) =
        (w j).re ^ 2 - (w i).re ^ 2 := by
      have hiq := hw_quad i; have hjq := hw_quad j; nlinarith
    have hprod_abs : |(w i).im - (w j).im| * Real.sinh r' ≤ δ ^ 2 := by
      have h1 : |(w i).im - (w j).im| * Real.sinh r' ≤
          |(w i).im - (w j).im| * |(w i).im - Real.cosh r' + ((w j).im - Real.cosh r')| :=
        mul_le_mul_of_nonneg_left (hsame_abs ▸ hsum) (abs_nonneg _)
      rw [← abs_mul, hprod_eq] at h1
      have h2 : |(w j).re ^ 2 - (w i).re ^ 2| ≤ δ ^ 2 := by
        have hri : (w i).re ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_i 2
        have hrj : (w j).re ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_j 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w i).re, sq_nonneg (w j).re]
      exact h1.trans h2
    nlinarith [abs_nonneg ((w i).im - (w j).im)]
  have him_ge : ∀ k : Fin 4, (1 : ℝ) / 2 ≤ (w k).im := fun k ↦ by
    have h1 := UpperHalfPlane.im_div_exp_dist_le UpperHalfPlane.I (w k)
    rw [UpperHalfPlane.I_im, hw_dist k] at h1
    have he : Real.exp r' ≤ 2 := by
      have h2 : Real.exp r' ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp r' ≤ (1 - r')⁻¹ := by
        have := Real.add_one_le_exp (-r')
        rw [Real.exp_neg] at this
        have hpos : 0 < 1 - r' := by linarith
        exact (le_inv_comm₀ (Real.exp_pos r') hpos).mpr (by linarith)
      have h4 : (1 - r')⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact h3.trans h4
    exact ((div_le_div_of_nonneg_left zero_le_one (Real.exp_pos r') he).trans h1)
  have hcosh_wj : Real.cosh (dist (w i) (w j)) ≤ 1 + 10 * δ ^ 2 := by
    rw [UpperHalfPlane.cosh_dist']
    have hnum : ((w i).re - (w j).re) ^ 2 + ((w i).im - (w j).im) ^ 2 ≤ 5 * δ ^ 2 := by
      have h1 : ((w i).re - (w j).re) ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
      have h2 : ((w i).im - (w j).im) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
      nlinarith
    have hden : (1 : ℝ) / 2 ≤ 2 * (w i).im * (w j).im := by
      nlinarith [him_ge i, him_ge j]
    have hden_pos : 0 < 2 * (w i).im * (w j).im := by positivity [(w i).im_pos, (w j).im_pos]
    rw [div_le_iff₀ hden_pos]
    have hrew : ((w i).re - (w j).re) ^ 2 + (w i).im ^ 2 + (w j).im ^ 2 =
        2 * (w i).im * (w j).im + (((w i).re - (w j).re) ^ 2 + ((w i).im - (w j).im) ^ 2) := by
      ring
    rw [hrew]
    nlinarith [sq_nonneg δ]
  -- `interiorAngle I (u i) (u j) = interiorAngle I (w i) (w j)`.
  have hgb_eq : ∀ k : Fin 4, geodesicBetween UpperHalfPlane.I (w k) =
      geodesicBetween UpperHalfPlane.I (u k) := fun k ↦ by
    have h1 := geodesicBetween_geodesicLine_of_lt (geodesicBetween UpperHalfPlane.I (u k)) hr'
    rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
      QuotientGroup.mk_one, mul_one] at h1
    exact h1
  have hang_eq : interiorAngle UpperHalfPlane.I (u i) (u j) =
      interiorAngle UpperHalfPlane.I (w i) (w j) := by
    simp only [interiorAngle_def, hgb_eq]
  rw [hang_eq]
  by_cases hnc : NonCollinearH UpperHalfPlane.I (w i) (w j)
  · -- Apply hyperbolic law of cosines on `(I, w i, w j)`!
    have hlaw := cosh_dist_law_of_cosines hnc
    rw [hw_dist i, hw_dist j] at hlaw
    have hcs := Real.cosh_sq_sub_sinh_sq r'
    have h1mcos : Real.sinh r' ^ 2 * (1 - Real.cos (interiorAngle UpperHalfPlane.I (w i) (w j))) ≤
        10 * δ ^ 2 := by
      nlinarith [hlaw, hcs, hcosh_wj]
    set θ := interiorAngle UpperHalfPlane.I (w i) (w j)
    have hθ0 : 0 ≤ θ := interiorAngle_nonneg _ _ _
    have hθpi : θ ≤ π := interiorAngle_le_pi _ _ _
    have hjordan : (2 / π) * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have h1mcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin_sq : (θ / π) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have h1 : θ / π = (2 / π) * (θ / 2) := by field_simp [Real.pi_pos.ne']
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) hjordan 2
    have hbound_sq : 2 * (θ / π) ^ 2 * r' ^ 2 ≤ 10 * δ ^ 2 := by
      have hr_sq : r' ^ 2 ≤ Real.sinh r' ^ 2 := pow_le_pow_left₀ hr'.le hsinh_ge 2
      have h1 : r' ^ 2 * (2 * (θ / π) ^ 2) ≤ Real.sinh r' ^ 2 * (2 * Real.sin (θ / 2) ^ 2) :=
        mul_le_mul hr_sq (mul_le_mul_of_nonneg_left hsin_sq (by norm_num))
          (by positivity) (by positivity)
      rw [← h1mcos_eq] at h1
      linarith
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have h1 : θ ^ 2 * r' ^ 2 ≤ 5 * π ^ 2 * δ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hbound_sq (sq_nonneg π)
      have hcancel : 2 * (θ / π) ^ 2 * r' ^ 2 * π ^ 2 = 2 * (θ ^ 2 * r' ^ 2) := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hpi_sq : 5 * π ^ 2 ≤ 64 := by nlinarith [Real.pi_pos]
    have h2 : θ ^ 2 * r' ^ 2 ≤ 64 * δ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg δ))
    have h3 : (θ * r') ^ 2 ≤ (8 * δ) ^ 2 := by
      have hA : (θ * r') ^ 2 = θ ^ 2 * r' ^ 2 := by ring
      have hB : (8 * δ) ^ 2 = 64 * δ ^ 2 := by ring
      linarith
    have h4 : θ * r' ≤ 8 * δ := le_of_sq_le_sq h3 (by positivity)
    exact (le_div_iff₀ hr').mpr h4
  · -- Collinear case: either `w i = w j` (angle `0`) or `dist (w i) (w j) = 2 * r'` (impossible!).
    have hI_ne_wi : UpperHalfPlane.I ≠ w i := fun h ↦ by
      have := hw_dist i; rw [← h, dist_self] at this; linarith
    have hwj_range : w j ∈ Set.range (geodesicLine (geodesicBetween UpperHalfPlane.I (w i))) := by
      by_contra hnot; exact hnc (nonCollinearH_mk hI_ne_wi hnot)
    rcases hwj_range with ⟨t, ht⟩
    have ht_abs : |t| = r' := by
      have h1 : dist UpperHalfPlane.I (w j) = |t| := by
        rw [← ht]
        conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I (w i)]
        rw [dist_geodesicLine, zero_sub, abs_neg]
      linarith [hw_dist j]
    rcases eq_or_eq_neg_of_abs_eq ht_abs with rfl | rfl
    · have hwi_eq_wj : w i = w j := by
        rw [← ht, ← hw_dist i, geodesicLine_geodesicBetween_dist]
      rw [hwi_eq_wj, UpperHalfPlane.interiorAngle_def, geodesicAngle_self]
      positivity
    · exfalso
      have hdist2 : dist (w i) (w j) = 2 * r' := by
        rw [← ht]
        conv_lhs =>
          arg 1; rw [← geodesicLine_geodesicBetween_dist UpperHalfPlane.I (w i), hw_dist i]
        rw [dist_geodesicLine, sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      have hcosh2 : 1 + 2 * r' ^ 2 ≤ Real.cosh (2 * r') := by
        have hch2 : Real.cosh (2 * r') = 1 + 2 * Real.sinh r' ^ 2 := by
          have h1 := Real.cosh_two_mul r'
          have h2 := Real.cosh_sq_sub_sinh_sq r'
          linarith
        rw [hch2]
        have hr_sq : r' ^ 2 ≤ Real.sinh r' ^ 2 := pow_le_pow_left₀ hr'.le hsinh_ge 2
        linarith
      rw [hdist2] at hcosh_wj
      nlinarith

/-! ### 3. Triangulation Side Helpers and Acyclic Dual-Tree Boundary Walk -/

/-- Any side `s(a, b)` of a nondegenerate triangle `t` has a unique third vertex `c` such that
`{a, b, c}` equals the triangle's vertex set and `s(a, c), s(b, c)` are the other two sides. -/
theorem exists_third_vertex_of_isTriSide {m : ℕ} {P : Fin m → ℂ} {t : Fin m × Fin m × Fin m}
    (hcr : SimpleGraph.cross2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) ≠ 0)
    {a b : Fin m} (hs : IsTriSide t a b) :
    ∃ c : Fin m,
      IsTriSide t a c ∧ IsTriSide t b c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      SimpleGraph.cross2D (P b - P a) (P c - P a) ≠ 0 ∧
      ({P a, P b, P c} : Set ℂ) = {P t.1, P t.2.1, P t.2.2} ∧
      openTriangle (P a) (P b) (P c) = openTriangle (P t.1) (P t.2.1) (P t.2.2) := by
  have hcr_perm : ∀ {x y z : ℂ},
      SimpleGraph.cross2D (y - x) (z - x) ≠ 0 →
      SimpleGraph.cross2D (z - x) (y - x) ≠ 0 ∧
      SimpleGraph.cross2D (z - y) (x - y) ≠ 0 ∧
      SimpleGraph.cross2D (x - y) (z - y) ≠ 0 ∧
      SimpleGraph.cross2D (x - z) (y - z) ≠ 0 ∧
      SimpleGraph.cross2D (y - z) (x - z) ≠ 0 := fun {x y z} h ↦ by
    have h1 : SimpleGraph.cross2D (z - x) (y - x) = -SimpleGraph.cross2D (y - x) (z - x) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have h2 : SimpleGraph.cross2D (z - y) (x - y) = SimpleGraph.cross2D (y - x) (z - x) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have h3 : SimpleGraph.cross2D (x - y) (z - y) = -SimpleGraph.cross2D (y - x) (z - x) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have h4 : SimpleGraph.cross2D (x - z) (y - z) = SimpleGraph.cross2D (y - x) (z - x) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    have h5 : SimpleGraph.cross2D (y - z) (x - z) = -SimpleGraph.cross2D (y - x) (z - x) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    exact ⟨by rw [h1]; exact neg_ne_zero.mpr h, by rw [h2]; exact h,
      by rw [h3]; exact neg_ne_zero.mpr h, by rw [h4]; exact h,
      by rw [h5]; exact neg_ne_zero.mpr h⟩
  have hot_perm : ∀ (x y z : ℂ),
      openTriangle y x z = openTriangle x y z ∧ openTriangle y z x = openTriangle x y z :=
    fun x y z ↦ by
      constructor <;> (ext w; simp only [mem_openTriangle_iff]; constructor)
      · rintro ⟨r, s, hr, hs, hrs, rfl⟩
        exact ⟨1 - r - s, s, by linarith, hs, by linarith, by module⟩
      · rintro ⟨r, s, hr, hs, hrs, rfl⟩
        exact ⟨1 - r - s, s, by linarith, hs, by linarith, by module⟩
      · rintro ⟨r, s, hr, hs, hrs, rfl⟩
        exact ⟨1 - r - s, r, by linarith, hr, by linarith, by module⟩
      · rintro ⟨r, s, hr, hs, hrs, rfl⟩
        exact ⟨s, 1 - r - s, hs, by linarith, by linarith, by module⟩
  have hne12 : t.1 ≠ t.2.1 := fun h ↦ hcr (by rw [h, sub_self, SimpleGraph.cross2D_zero_left])
  have hne13 : t.1 ≠ t.2.2 := fun h ↦ hcr (by rw [h, sub_self, SimpleGraph.cross2D_zero_right])
  have hne23 : t.2.1 ≠ t.2.2 := fun h ↦ hcr (by rw [h, SimpleGraph.cross2D_self])
  have hp := hcr_perm hcr
  rcases isTriSide_iff.mp hs with h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t.2.2, isTriSide_iff.mpr (Or.inr (Or.inr Sym2.eq_swap)),
      isTriSide_iff.mpr (Or.inr (Or.inl rfl)), hne12, hne13, hne23, hcr, rfl, rfl⟩
  · exact ⟨t.2.2, isTriSide_iff.mpr (Or.inr (Or.inl rfl)),
      isTriSide_iff.mpr (Or.inr (Or.inr Sym2.eq_swap)), hne12.symm, hne23, hne13,
      hp.2.2.1, by ext w; simp [or_left_comm], (hot_perm _ _ _).1⟩
  · exact ⟨t.1, isTriSide_iff.mpr (Or.inl Sym2.eq_swap),
      isTriSide_iff.mpr (Or.inr (Or.inr rfl)), hne23, hne12.symm, hne13.symm, hp.2.1,
      by ext w; simp [or_comm, or_left_comm], (hot_perm _ _ _).2⟩
  · exact ⟨t.1, isTriSide_iff.mpr (Or.inr (Or.inr rfl)),
      isTriSide_iff.mpr (Or.inl Sym2.eq_swap), hne23.symm, hne13.symm, hne12.symm,
      hp.2.2.2.2, by ext w; simp [or_comm, or_left_comm],
      ((hot_perm _ _ _).1.trans (hot_perm _ _ _).2)⟩
  · exact ⟨t.2.1, isTriSide_iff.mpr (Or.inr (Or.inl Sym2.eq_swap)),
      isTriSide_iff.mpr (Or.inl rfl), hne13.symm, hne23.symm, hne12,
      hp.2.2.2.1, by ext w; simp [or_comm, or_left_comm],
      ((hot_perm _ _ _).2.trans (hot_perm _ _ _).2)⟩
  · exact ⟨t.2.1, isTriSide_iff.mpr (Or.inl rfl),
      isTriSide_iff.mpr (Or.inr (Or.inl Sym2.eq_swap)), hne13, hne12, hne23.symm, hp.1,
      by ext w; simp [or_comm],
      ((hot_perm _ _ _).1.trans ((hot_perm _ _ _).2.trans (hot_perm _ _ _).2))⟩

/-- Two distinct triangles with disjoint `openTriangle` interiors cannot share two distinct sides.
-/
theorem ne_side_of_ne_tri_of_shared_side {m : ℕ} {P : Fin m → ℂ}
    {tris : Fin (m - 2) → Fin m × Fin m × Fin m}
    (hcross : ∀ t, SimpleGraph.cross2D (P (tris t).2.1 - P (tris t).1)
      (P (tris t).2.2 - P (tris t).1) ≠ 0)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (openTriangle (P (tris t₁).1) (P (tris t₁).2.1) (P (tris t₁).2.2))
        (openTriangle (P (tris t₂).1) (P (tris t₂).2.1) (P (tris t₂).2.2)))
    {t₁ t₂ : Fin (m - 2)} (hne : t₁ ≠ t₂)
    {a b a' b' : Fin m}
    (h1a : IsTriSide (tris t₁) a b) (h2a : IsTriSide (tris t₂) a b)
    (h1b : IsTriSide (tris t₁) a' b') (h2b : IsTriSide (tris t₂) a' b') :
    s(a, b) = s(a', b') := by
  obtain ⟨c₁, hs1ac, hs1bc, hab, hac1, hbc1, _, _, hot1⟩ :=
    exists_third_vertex_of_isTriSide (hcross t₁) h1a
  obtain ⟨c₂, hs2ac, hs2bc, _, hac2, hbc2, _, _, hot2⟩ :=
    exists_third_vertex_of_isTriSide (hcross t₂) h2a
  by_contra hne_s
  have hmem_tri : ∀ {t : Fin m × Fin m × Fin m} {c : Fin m},
      SimpleGraph.cross2D (P t.2.1 - P t.1) (P t.2.2 - P t.1) ≠ 0 →
      IsTriSide t a b → IsTriSide t a c → IsTriSide t b c →
      a ≠ b → a ≠ c → b ≠ c → IsTriSide t a' b' →
      s(a', b') = s(a, c) ∨ s(a', b') = s(b, c) := by
    intro t c hcr h_ab h_ac _ _ _ _ h_ab'
    have ht12 : t.1 ≠ t.2.1 := fun h ↦ hcr (by rw [h, sub_self, SimpleGraph.cross2D_zero_left])
    have ht13 : t.1 ≠ t.2.2 := fun h ↦ hcr (by rw [h, sub_self, SimpleGraph.cross2D_zero_right])
    have ht23 : t.2.1 ≠ t.2.2 := fun h ↦ hcr (by rw [h, SimpleGraph.cross2D_self])
    have hverts : ∀ x, (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) → x = a ∨ x = b ∨ x = c := by
      intro x hx
      rcases isTriSide_iff.mp h_ab with h1 | h1 | h1 <;>
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases isTriSide_iff.mp h_ac with h2 | h2 | h2 <;>
        rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases hx with rfl | rfl | rfl <;> simp_all
    have ha'_mem : a' = a ∨ a' = b ∨ a' = c := by
      rcases isTriSide_iff.mp h_ab' with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hverts _ (Or.inl rfl)
      · exact hverts _ (Or.inr (Or.inl rfl))
      · exact hverts _ (Or.inr (Or.inl rfl))
      · exact hverts _ (Or.inr (Or.inr rfl))
      · exact hverts _ (Or.inr (Or.inr rfl))
      · exact hverts _ (Or.inl rfl)
    have hb'_mem : b' = a ∨ b' = b ∨ b' = c := by
      rcases isTriSide_iff.mp h_ab' with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hverts _ (Or.inr (Or.inl rfl))
      · exact hverts _ (Or.inl rfl)
      · exact hverts _ (Or.inr (Or.inr rfl))
      · exact hverts _ (Or.inr (Or.inl rfl))
      · exact hverts _ (Or.inl rfl)
      · exact hverts _ (Or.inr (Or.inr rfl))
    have ha'b' : a' ≠ b' := by
      intro heq; subst heq
      rcases isTriSide_iff.mp h_ab' with h | h | h <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ht12 (h1.symm.trans h2)
      · exact ht12 (h2.symm.trans h1)
      · exact ht23 (h1.symm.trans h2)
      · exact ht23 (h2.symm.trans h1)
      · exact ht13 (h2.symm.trans h1)
      · exact ht13 (h1.symm.trans h2)
    rcases ha'_mem with rfl | rfl | rfl <;> rcases hb'_mem with rfl | rfl | rfl
    · exact absurd rfl ha'b'
    · exact absurd rfl hne_s
    · exact Or.inl rfl
    · exact absurd Sym2.eq_swap hne_s
    · exact absurd rfl ha'b'
    · exact Or.inr rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr Sym2.eq_swap
    · exact absurd rfl ha'b'
  have hc1_eq_c2 : c₁ = c₂ := by
    have h1 := hmem_tri (hcross t₁) h1a hs1ac hs1bc hab hac1 hbc1 h1b
    have h2 := hmem_tri (hcross t₂) h2a hs2ac hs2bc hab hac2 hbc2 h2b
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have h := h1.symm.trans h2
      rcases Sym2.eq_iff.mp h with ⟨_, hc⟩ | ⟨hba, _⟩
      · exact hc
      · exact absurd hba hac2
    · have h := h1.symm.trans h2
      rcases Sym2.eq_iff.mp h with ⟨hab', _⟩ | ⟨_, hcb⟩
      · exact absurd hab' hab
      · exact absurd hcb.symm hbc1
    · have h := h1.symm.trans h2
      rcases Sym2.eq_iff.mp h with ⟨hba, _⟩ | ⟨hbc', _⟩
      · exact absurd hba.symm hab
      · exact absurd hbc' hbc2
    · have h := h1.symm.trans h2
      rcases Sym2.eq_iff.mp h with ⟨_, hc⟩ | ⟨hbc', _⟩
      · exact hc
      · exact absurd hbc' hbc2
  have hne_ot : (openTriangle (P a) (P b) (P c₁)).Nonempty :=
    ⟨(1 / 3 : ℝ) • P a + (1 / 3 : ℝ) • P b + (1 / 3 : ℝ) • P c₁,
      mem_openTriangle_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by module⟩⟩
  rcases hne_ot with ⟨w, hw⟩
  have hw1 : w ∈ openTriangle (P (tris t₁).1) (P (tris t₁).2.1) (P (tris t₁).2.2) :=
    hot1 ▸ hw
  have hw2 : w ∈ openTriangle (P (tris t₂).1) (P (tris t₂).2.1) (P (tris t₂).2.2) :=
    hot2 ▸ (hc1_eq_c2 ▸ hw)
  exact Set.disjoint_left.mp (hdisj hne) hw1 hw2

/-- Parabolic open-triangle membership is equivalent to hyperbolic triangle membership excluding
the three geodesic sides. -/
theorem mem_openTriangle_parabolaMap_iff {A B C z : ℍ} (hnc : NonCollinearH A B C) :
    parabolaMap z ∈ openTriangle (parabolaMap A) (parabolaMap B) (parabolaMap C) ↔
      z ∈ triangle A B C ∧ z ∉ geodesicSegment A B ∧ z ∉ geodesicSegment B C ∧
      z ∉ geodesicSegment C A := by
  have hcr : SimpleGraph.cross2D (parabolaMap B - parabolaMap A)
      (parabolaMap C - parabolaMap A) ≠ 0 := nonCollinearH_iff_cross2D_ne_zero.mp hnc
  constructor
  · intro hz
    have htri : z ∈ triangle A B C := by
      have h1 : parabolaMap z ∈ parabolaMap '' triangle A B C := by
        rw [parabolaMap_image_triangle hnc]; exact openTriangle_subset_convexHull _ _ _ hz
      rcases h1 with ⟨z', hz', heq⟩; rwa [← parabolaMap_injective heq]
    rcases mem_openTriangle_iff.mp hz with ⟨r, s, hr, hs, hrs, hcomb⟩
    refine ⟨htri, ?_, ?_, ?_⟩
    · intro hmem
      have hseg : parabolaMap z ∈ segment ℝ (parabolaMap A) (parabolaMap B) := by
        rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hmem, rfl⟩
      rcases hseg with ⟨u, v, _, _, huv, heq⟩
      have hdiff1 : parabolaMap z - parabolaMap A =
          r • (parabolaMap B - parabolaMap A) + s • (parabolaMap C - parabolaMap A) := by
        rw [hcomb]; module
      have hdiff2 : parabolaMap z - parabolaMap A = v • (parabolaMap B - parabolaMap A) := by
        calc parabolaMap z - parabolaMap A
            = u • parabolaMap A + v • parabolaMap B - (u + v) • parabolaMap A := by
                rw [heq, huv, one_smul]
          _ = v • (parabolaMap B - parabolaMap A) := by module
      have hcr1 := congrArg (SimpleGraph.cross2D (parabolaMap B - parabolaMap A))
        (hdiff1.symm.trans hdiff2)
      rw [SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_self, mul_zero, mul_zero, zero_add] at hcr1
      exact mul_ne_zero hs.ne' hcr hcr1
    · intro hmem
      have hseg : parabolaMap z ∈ segment ℝ (parabolaMap B) (parabolaMap C) := by
        rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hmem, rfl⟩
      rcases hseg with ⟨u, v, _, _, huv, heq⟩
      have hdiff1 : parabolaMap z - parabolaMap B =
          (1 - r - s) • (parabolaMap A - parabolaMap B) +
          s • (parabolaMap C - parabolaMap B) := by rw [hcomb]; module
      have hdiff2 : parabolaMap z - parabolaMap B = v • (parabolaMap C - parabolaMap B) := by
        calc parabolaMap z - parabolaMap B
            = u • parabolaMap B + v • parabolaMap C - (u + v) • parabolaMap B := by
                rw [heq, huv, one_smul]
          _ = v • (parabolaMap C - parabolaMap B) := by module
      have hcr1 := congrArg (SimpleGraph.cross2D (parabolaMap C - parabolaMap B))
        (hdiff1.symm.trans hdiff2)
      rw [SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_self, mul_zero, mul_zero, add_zero] at hcr1
      have hcr_bc : SimpleGraph.cross2D (parabolaMap C - parabolaMap B)
          (parabolaMap A - parabolaMap B) =
          SimpleGraph.cross2D (parabolaMap B - parabolaMap A)
            (parabolaMap C - parabolaMap A) := by
        simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
      rw [hcr_bc] at hcr1
      exact mul_ne_zero (by linarith) hcr hcr1
    · intro hmem
      have hseg : parabolaMap z ∈ segment ℝ (parabolaMap C) (parabolaMap A) := by
        rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hmem, rfl⟩
      rcases hseg with ⟨u, v, _, _, huv, heq⟩
      have hdiff1 : parabolaMap z - parabolaMap A =
          r • (parabolaMap B - parabolaMap A) + s • (parabolaMap C - parabolaMap A) := by
        rw [hcomb]; module
      have hdiff2 : parabolaMap z - parabolaMap A = u • (parabolaMap C - parabolaMap A) := by
        calc parabolaMap z - parabolaMap A
            = u • parabolaMap C + v • parabolaMap A - (u + v) • parabolaMap A := by
                rw [heq, huv, one_smul]
          _ = u • (parabolaMap C - parabolaMap A) := by module
      have hcr1 := congrArg (SimpleGraph.cross2D (parabolaMap C - parabolaMap A))
        (hdiff1.symm.trans hdiff2)
      rw [SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_self, mul_zero, mul_zero, add_zero] at hcr1
      have hcr_ca : SimpleGraph.cross2D (parabolaMap C - parabolaMap A)
          (parabolaMap B - parabolaMap A) =
          -SimpleGraph.cross2D (parabolaMap B - parabolaMap A)
            (parabolaMap C - parabolaMap A) := by
        simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
      rw [hcr_ca] at hcr1
      exact mul_ne_zero hr.ne' (neg_ne_zero.mpr hcr) hcr1
  · rintro ⟨htri, hab, hbc, hca⟩
    have hcv : parabolaMap z ∈
        convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) := by
      rw [← parabolaMap_image_triangle hnc]; exact ⟨z, htri, rfl⟩
    by_contra hnot
    have hbd := convexHull_sdiff_openTriangle_subset (parabolaMap A) (parabolaMap B) (parabolaMap C)
      ⟨hcv, hnot⟩
    have hpull : ∀ {X Y : ℍ}, parabolaMap z ∈ segment ℝ (parabolaMap X) (parabolaMap Y) →
        z ∈ geodesicSegment X Y := fun {X Y} hm ↦ by
      rw [← parabolaMap_image_geodesicSegment] at hm
      rcases hm with ⟨z', hz', heq⟩; rwa [← parabolaMap_injective heq]
    rcases hbd with (h | h) | h
    · exact hab (hpull h)
    · exact hbc (hpull h)
    · exact hca (hpull h)

/-- Disjointness of parabolic open triangles is invariant under `PSL(2, ℝ)` isometries. -/
theorem openTriangle_parabolaMap_disjoint_smul {A₁ B₁ C₁ A₂ B₂ C₂ : ℍ}
    (hnc₁ : NonCollinearH A₁ B₁ C₁) (hnc₂ : NonCollinearH A₂ B₂ C₂)
    (hdisj : Disjoint (openTriangle (parabolaMap A₁) (parabolaMap B₁) (parabolaMap C₁))
      (openTriangle (parabolaMap A₂) (parabolaMap B₂) (parabolaMap C₂)))
    (g : PSL(2, ℝ)) :
    Disjoint
      (openTriangle (parabolaMap (g • A₁)) (parabolaMap (g • B₁)) (parabolaMap (g • C₁)))
      (openTriangle (parabolaMap (g • A₂)) (parabolaMap (g • B₂)) (parabolaMap (g • C₂))) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have h1 : w ∈ parabolaMap '' triangle (g • A₁) (g • B₁) (g • C₁) := by
    rw [parabolaMap_image_triangle (hnc₁.smul g)]; exact openTriangle_subset_convexHull _ _ _ hw1
  rcases h1 with ⟨z, _, rfl⟩
  have hmem1 := (mem_openTriangle_parabolaMap_iff (hnc₁.smul g)).mp hw1
  have hmem2 := (mem_openTriangle_parabolaMap_iff (hnc₂.smul g)).mp hw2
  have hinv_tri : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
      z ∈ triangle (g • X) (g • Y) (g • Z) → g⁻¹ • z ∈ triangle X Y Z := fun hnc hz ↦ by
    rw [← smul_triangle g hnc.ne_ab hnc.ne_bc hnc.ne_ac.symm] at hz
    rcases hz with ⟨u, hu, hgu⟩
    have : g⁻¹ • z = u := by rw [← hgu, inv_smul_smul]
    rwa [this]
  have hinv_seg : ∀ {X Y : ℍ}, z ∉ geodesicSegment (g • X) (g • Y) →
      g⁻¹ • z ∉ geodesicSegment X Y := fun hnot hmem ↦ by
    apply hnot; rw [← smul_geodesicSegment]
    exact ⟨g⁻¹ • z, hmem, smul_inv_smul g z⟩
  have hp1 := (mem_openTriangle_parabolaMap_iff hnc₁).mpr
    ⟨hinv_tri hnc₁ hmem1.1, hinv_seg hmem1.2.1, hinv_seg hmem1.2.2.1, hinv_seg hmem1.2.2.2⟩
  have hp2 := (mem_openTriangle_parabolaMap_iff hnc₂).mpr
    ⟨hinv_tri hnc₂ hmem2.1, hinv_seg hmem2.2.1, hinv_seg hmem2.2.2.1, hinv_seg hmem2.2.2.2⟩
  exact Set.disjoint_left.mp hdisj hp1 hp2

/-- If two triangles with disjoint `openTriangle` interiors share a side `a-b`, their opposite
vertices `c₁` and `c₂` lie on strictly opposite sides of the line through `a` and `b`. -/
theorem opposite_side_of_disjoint_openTriangle {A B C₁ C₂ : ℂ}
    (hcr₁ : SimpleGraph.cross2D (B - A) (C₁ - A) ≠ 0)
    (hcr₂ : SimpleGraph.cross2D (B - A) (C₂ - A) ≠ 0)
    (hdisj : Disjoint (openTriangle A B C₁) (openTriangle A B C₂)) :
    SimpleGraph.cross2D (B - A) (C₁ - A) * SimpleGraph.cross2D (B - A) (C₂ - A) < 0 := by
  by_contra hge; push Not at hge
  have hpos : 0 < SimpleGraph.cross2D (B - A) (C₁ - A) * SimpleGraph.cross2D (B - A) (C₂ - A) :=
    lt_of_le_of_ne hge (mul_ne_zero hcr₁ hcr₂).symm
  -- Express `C₁ - A = α • (B - A) + β • (C₂ - A)` using Cramer's rule!
  set D := SimpleGraph.cross2D (B - A) (C₂ - A)
  set α := SimpleGraph.cross2D (C₁ - A) (C₂ - A) / D
  set β := SimpleGraph.cross2D (B - A) (C₁ - A) / D
  have hβ_pos : 0 < β := by
    dsimp only [β, D]
    rw [div_pos_iff]
    rcases lt_or_gt_of_ne hcr₂ with h2 | h2
    · exact Or.inr ⟨by nlinarith, h2⟩
    · exact Or.inl ⟨by nlinarith, h2⟩
  have hbasis : C₁ - A = α • (B - A) + β • (C₂ - A) := by
    have hD_smul : D • (C₁ - A) =
        SimpleGraph.cross2D (C₁ - A) (C₂ - A) • (B - A) +
        SimpleGraph.cross2D (B - A) (C₁ - A) • (C₂ - A) := by
      apply Complex.ext <;>
        (simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          D, SimpleGraph.cross2D_def]; ring)
    have hinv : D⁻¹ • (D • (C₁ - A)) = C₁ - A := by
      rw [smul_smul, inv_mul_cancel₀ hcr₂, one_smul]
    rw [← hinv, hD_smul, smul_add, smul_smul, smul_smul]
    simp only [α, β, div_eq_inv_mul]
  set t : ℝ := 1 / (4 * (|α| + β + 2))
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp only [t]; rw [div_lt_one (by positivity [abs_nonneg α])]; nlinarith [abs_nonneg α]
  have hta_le : t * |α| ≤ 1 / 4 := by
    dsimp only [t]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity [abs_nonneg α])]
    nlinarith [abs_nonneg α]
  have htβ_le : t * β ≤ 1 / 4 := by
    dsimp only [t]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity [abs_nonneg α])]
    nlinarith [abs_nonneg α]
  have ht_le : t ≤ 1 / 8 := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity [abs_nonneg α])]
    nlinarith [abs_nonneg α]
  set z : ℂ := (1 / 2 - t / 2) • A + (1 / 2 - t / 2) • B + t • C₁
  have hz1 : z ∈ openTriangle A B C₁ := by
    refine mem_openTriangle_iff.mpr ⟨1 / 2 - t / 2, t, by linarith, ht_pos, by linarith, ?_⟩
    dsimp only [z]; module
  have hz2 : z ∈ openTriangle A B C₂ := by
    have hα_abs : -|α| ≤ α ∧ α ≤ |α| := abs_le.mp le_rfl
    have hcoeff1_pos : 0 < 1 / 2 - t / 2 + t * α := by nlinarith
    have hcoeff2_pos : 0 < t * β := mul_pos ht_pos hβ_pos
    have hsum_lt1 : (1 / 2 - t / 2 + t * α) + t * β < 1 := by nlinarith
    refine mem_openTriangle_iff.mpr ⟨1 / 2 - t / 2 + t * α, t * β, hcoeff1_pos, hcoeff2_pos,
      hsum_lt1, ?_⟩
    have hz_diff : z - A = (1 / 2 - t / 2) • (B - A) + t • (C₁ - A) := by dsimp only [z]; module
    calc z = A + (z - A) := by abel
      _ = A + ((1 / 2 - t / 2) • (B - A) + t • (α • (B - A) + β • (C₂ - A))) := by
          rw [hz_diff, hbasis]
      _ = (1 - (1 / 2 - t / 2 + t * α) - t * β) • A +
          (1 / 2 - t / 2 + t * α) • B + (t * β) • C₂ := by module
  exact Set.disjoint_left.mp hdisj hz1 hz2

/-- Any point `z : ℍ` at hyperbolic distance `> 1` from `I` has parabolic image outside the
Euclidean ball `ball (parabolaMap I) (1 / 200)`. -/
theorem parabolaMap_notMem_ball_of_one_lt_dist {z : ℍ} (hz : 1 < dist UpperHalfPlane.I z) :
    parabolaMap z ∉ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 200) := by
  set u := geodesicLine (geodesicBetween UpperHalfPlane.I z) 1
  have hu_dist : dist UpperHalfPlane.I u = 1 := by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I z]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos zero_lt_one]
  have hu_ball : u ∈ Metric.closedBall UpperHalfPlane.I 1 := by
    rw [Metric.mem_closedBall, dist_comm, hu_dist]
  have hI_ball : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
    rw [Metric.mem_closedBall, dist_self]; norm_num
  have hlip := dist_le_mul_dist_parabolaMap_of_mem_closedBall_I hI_ball hu_ball
  rw [hu_dist] at hlip
  have hu_seg : u ∈ geodesicSegment UpperHalfPlane.I z :=
    (mem_geodesicSegment_iff _ _ _).mpr ⟨1, ⟨zero_le_one, hz.le⟩, rfl⟩
  have hp_seg : parabolaMap u ∈ segment ℝ (parabolaMap UpperHalfPlane.I) (parabolaMap z) := by
    rw [← parabolaMap_image_geodesicSegment]; exact ⟨u, hu_seg, rfl⟩
  rcases hp_seg with ⟨a, b, ha, hb, hab, heq⟩
  have hle : dist (parabolaMap UpperHalfPlane.I) (parabolaMap u) ≤
      dist (parabolaMap UpperHalfPlane.I) (parabolaMap z) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : parabolaMap UpperHalfPlane.I - parabolaMap u =
        b • (parabolaMap UpperHalfPlane.I - parabolaMap z) := by
      calc parabolaMap UpperHalfPlane.I - parabolaMap u
          = (a + b) • parabolaMap UpperHalfPlane.I -
              (a • parabolaMap UpperHalfPlane.I + b • parabolaMap z) := by rw [hab, one_smul, heq]
        _ = b • (parabolaMap UpperHalfPlane.I - parabolaMap z) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    nlinarith [norm_nonneg (parabolaMap UpperHalfPlane.I - parabolaMap z)]
  intro hmem
  rw [Metric.mem_ball, dist_comm] at hmem
  linarith

/-- **Acyclic dual-tree boundary walk with half-plane preservation**: starting at a side `s(a₀, b₀)`
of a triangle `t₀` in a triangulated polygon with acyclic dual `dual` and `z₀ ∈ geodesicSegment
(q a₀) (q b₀)` at hyperbolic distance `≤ δ_step` from `I`, if `I` is uncaptured by every triangle
within distance `1` of `I`, then following shortest triangle crossings reaches a polygon boundary
edge `s(a, b)` within distance `(m - 2) * δ_step` of `I`, whose unit normal `ν` preserves the
initial half-plane inside `ball (parabolaMap I) (1 / 200)`. -/
theorem walk_to_boundary_halfplane {m : ℕ} {q : Fin m → ℍ}
    {tris : Fin (m - 2) → Fin m × Fin m × Fin m}
    (hcross : ∀ t, SimpleGraph.cross2D (parabolaMap (q (tris t).2.1) - parabolaMap (q (tris t).1))
      (parabolaMap (q (tris t).2.2) - parabolaMap (q (tris t).1)) ≠ 0)
    (hdisj : Pairwise fun t₁ t₂ ↦
      Disjoint (openTriangle (parabolaMap (q (tris t₁).1)) (parabolaMap (q (tris t₁).2.1))
          (parabolaMap (q (tris t₁).2.2)))
        (openTriangle (parabolaMap (q (tris t₂).1)) (parabolaMap (q (tris t₂).2.1))
          (parabolaMap (q (tris t₂).2.2))))
    {dual : SimpleGraph (Fin (m - 2))} (hacyc : dual.IsAcyclic)
    (hside_dich : ∀ (t : Fin (m - 2)) (a b : Fin m), IsTriSide (tris t) a b →
      (polyCycleGraph m).Adj a b ∨
      ∃ t' : Fin (m - 2), t' ≠ t ∧ dual.Adj t t' ∧ IsTriSide (tris t') a b)
    {δ_step : ℝ} (hδ_pos : 0 < δ_step)
    (hδ_bound : ((m - 2 : ℕ) : ℝ) * δ_step ≤ 1 / 100000)
    (huncap : ∀ t : Fin (m - 2),
      (∃ z ∈ triangle (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2),
        dist UpperHalfPlane.I z ≤ 1) →
      (∃ (I_t : ℍ) (r_t : ℝ),
        IsIncircle (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2) I_t r_t ∧
        5 * Real.exp (-(dist UpperHalfPlane.I I_t - 1)) ≤ δ_step) ∧
      1 < dist UpperHalfPlane.I (q (tris t).1) ∧
      1 < dist UpperHalfPlane.I (q (tris t).2.1) ∧
      1 < dist UpperHalfPlane.I (q (tris t).2.2))
    {t₀ : Fin (m - 2)} {a₀ b₀ c₀ : Fin m}
    (hs₀ : IsTriSide (tris t₀) a₀ b₀)
    (hc₀_set : ({parabolaMap (q a₀), parabolaMap (q b₀), parabolaMap (q c₀)} : Set ℂ) =
      {parabolaMap (q (tris t₀).1), parabolaMap (q (tris t₀).2.1),
        parabolaMap (q (tris t₀).2.2)})
    {z₀ : ℍ} (hz₀_seg : z₀ ∈ geodesicSegment (q a₀) (q b₀))
    (hz₀_dist : dist UpperHalfPlane.I z₀ ≤ δ_step)
    {n₀ : ℂ} (hn₀_norm : ‖n₀‖ = 1)
    (hn₀_line : ∃ s₀ : ℝ, ∀ x : ℂ,
      dot2 (x - parabolaMap (q a₀)) n₀ =
        s₀ * SimpleGraph.cross2D (parabolaMap (q b₀) - parabolaMap (q a₀))
          (x - parabolaMap (q a₀)))
    (hn₀_in : 0 < dot2 (parabolaMap (q c₀) - parabolaMap (q a₀)) n₀) :
    ∃ (a b : Fin m) (z_b : ℍ) (ν : ℂ),
      (polyCycleGraph m).Adj a b ∧
      z_b ∈ geodesicSegment (q a) (q b) ∧
      dist UpperHalfPlane.I z_b ≤ ((m - 2 : ℕ) : ℝ) * δ_step ∧
      1 < dist UpperHalfPlane.I (q a) ∧
      1 < dist UpperHalfPlane.I (q b) ∧
      ‖ν‖ = 1 ∧
      (∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℂ,
        dot2 (x - parabolaMap (q a)) ν =
          s * SimpleGraph.cross2D (parabolaMap (q b) - parabolaMap (q a))
            (x - parabolaMap (q a))) ∧
      ∀ x ∈ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 200),
        0 ≤ dot2 (x - parabolaMap z₀) n₀ → 0 ≤ dot2 (x - parabolaMap z_b) ν := by
  let P : Fin m → ℂ := fun i ↦ parabolaMap (q i)
  let O : ℂ := parabolaMap UpperHalfPlane.I
  let R : ℝ := 1 / 200
  have hdot_shift : ∀ {a b : Fin m} {n : ℂ} {s : ℝ} {z : ℍ},
      (∀ x : ℂ, dot2 (x - P a) n = s * SimpleGraph.cross2D (P b - P a) (x - P a)) →
      z ∈ geodesicSegment (q a) (q b) →
      ∀ x : ℂ, dot2 (x - parabolaMap z) n = dot2 (x - P a) n := by
    intro a b n s z hline hz x
    have hseg : parabolaMap z ∈ segment ℝ (P a) (P b) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
    rcases hseg with ⟨u, v, _, _, huv, heq⟩
    have hdiff : parabolaMap z - P a = v • (P b - P a) := by
      calc parabolaMap z - P a = u • P a + v • P b - (u + v) • P a := by rw [heq, huv, one_smul]
        _ = v • (P b - P a) := by module
    have hz0 : dot2 (parabolaMap z - P a) n = 0 := by
      rw [hline, hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero,
        mul_zero]
    rw [show x - parabolaMap z = (x - P a) - (parabolaMap z - P a) by abel, dot2_sub_left, hz0,
      sub_zero]
  have hmem_ball_O : ∀ {z : ℍ}, dist UpperHalfPlane.I z ≤ ((m - 2 : ℕ) : ℝ) * δ_step →
      parabolaMap z ∈ Metric.ball O R := by
    intro z hz
    have hI : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_self]; norm_num
    have hz1 : z ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_comm]; linarith
    have hlip := dist_parabolaMap_le_of_mem_closedBall_I hI hz1
    rw [Metric.mem_ball, dist_comm]
    dsimp only [O, R]; linarith
  have hnc_tri : ∀ t : Fin (m - 2),
      NonCollinearH (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2) := fun t ↦
    nonCollinearH_iff_cross2D_ne_zero.mpr (hcross t)
  have hvert_gt1 : ∀ {t : Fin (m - 2)} {a : Fin m},
      (∃ z ∈ triangle (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2),
        dist UpperHalfPlane.I z ≤ 1) →
      (a = (tris t).1 ∨ a = (tris t).2.1 ∨ a = (tris t).2.2) →
      1 < dist UpperHalfPlane.I (q a) := by
    intro t a hnear ha
    have hu := huncap t hnear
    rcases ha with rfl | rfl | rfl
    · exact hu.2.1
    · exact hu.2.2.1
    · exact hu.2.2.2
  have hside_mem : ∀ {t : Fin (m - 2)} {a b : Fin m}, IsTriSide (tris t) a b →
      (a = (tris t).1 ∨ a = (tris t).2.1 ∨ a = (tris t).2.2) ∧
      (b = (tris t).1 ∨ b = (tris t).2.1 ∨ b = (tris t).2.2) := by
    intro t a b hs
    rcases isTriSide_iff.mp hs with h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hseg_sub_tri : ∀ {t : Fin (m - 2)} {a b : Fin m}, IsTriSide (tris t) a b →
      geodesicSegment (q a) (q b) ⊆
        triangle (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2) := by
    intro t a b hs z hz
    have hpa : P a ∈ convexHull ℝ ({P (tris t).1, P (tris t).2.1, P (tris t).2.2} : Set ℂ) :=
      subset_convexHull ℝ _ (by rcases (hside_mem hs).1 with rfl | rfl | rfl <;> simp)
    have hpb : P b ∈ convexHull ℝ ({P (tris t).1, P (tris t).2.1, P (tris t).2.2} : Set ℂ) :=
      subset_convexHull ℝ _ (by rcases (hside_mem hs).2 with rfl | rfl | rfl <;> simp)
    have hpz : parabolaMap z ∈ segment ℝ (P a) (P b) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
    have hcv := (convex_convexHull ℝ _).segment_subset hpa hpb hpz
    rw [← parabolaMap_image_triangle (hnc_tri t)] at hcv
    rcases hcv with ⟨z', hz', heq⟩
    rwa [← parabolaMap_injective heq]
  have hstep : ∀ (fuel : ℕ) (t : Fin (m - 2)) (W : dual.Walk t t₀),
      W.IsPath → (m - 2) - W.length ≤ fuel →
      ∀ (a b c : Fin m),
        IsTriSide (tris t) a b →
        ({P a, P b, P c} : Set ℂ) = {P (tris t).1, P (tris t).2.1, P (tris t).2.2} →
        (∀ (t_prev : Fin (m - 2)) (hprev : dual.Adj t t_prev) (rest : dual.Walk t_prev t₀),
          W = .cons hprev rest → ¬ IsTriSide (tris t_prev) a b) →
        ∀ (z : ℍ), z ∈ geodesicSegment (q a) (q b) →
        dist UpperHalfPlane.I z ≤ ((W.length + 1 : ℕ) : ℝ) * δ_step →
        ∀ (n_curr : ℂ), ‖n_curr‖ = 1 →
        (∃ s : ℝ, ∀ x : ℂ, dot2 (x - P a) n_curr = s * SimpleGraph.cross2D (P b - P a) (x - P a)) →
        0 < dot2 (P c - P a) n_curr →
        (∀ x ∈ Metric.ball O R,
          0 ≤ dot2 (x - parabolaMap z₀) n₀ → 0 ≤ dot2 (x - P a) n_curr) →
        ∃ (a' b' : Fin m) (z_b : ℍ) (ν : ℂ),
          (polyCycleGraph m).Adj a' b' ∧
          z_b ∈ geodesicSegment (q a') (q b') ∧
          dist UpperHalfPlane.I z_b ≤ ((m - 2 : ℕ) : ℝ) * δ_step ∧
          1 < dist UpperHalfPlane.I (q a') ∧
          1 < dist UpperHalfPlane.I (q b') ∧
          ‖ν‖ = 1 ∧
          (∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℂ,
            dot2 (x - P a') ν = s * SimpleGraph.cross2D (P b' - P a') (x - P a')) ∧
          ∀ x ∈ Metric.ball O R,
            0 ≤ dot2 (x - parabolaMap z₀) n₀ → 0 ≤ dot2 (x - parabolaMap z_b) ν := by
    intro fuel
    induction fuel with
    | zero =>
      intro t W hW hfuel
      have hlen_lt : W.length < m - 2 := by
        have h1 : W.support.length ≤ Fintype.card (Fin (m - 2)) := hW.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1; omega
      omega
    | succ fuel ih =>
      intro t W hW hfuel a b c hs_ab hset_c hno_back z hz_seg hz_dist n_curr hn_norm
        ⟨s_curr, hn_line⟩ hn_pos himp
      have hW_len_lt : W.length < m - 2 := by
        have h1 : W.support.length ≤ Fintype.card (Fin (m - 2)) := hW.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1; omega
      have hz_le_total : dist UpperHalfPlane.I z ≤ ((m - 2 : ℕ) : ℝ) * δ_step := by
        have h1 : ((W.length + 1 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hW_len_lt
        nlinarith [hδ_pos]
      have hz_le1 : dist UpperHalfPlane.I z ≤ 1 := by linarith
      have ht_near : ∃ w ∈ triangle (q (tris t).1) (q (tris t).2.1) (q (tris t).2.2),
          dist UpperHalfPlane.I w ≤ 1 := ⟨z, hseg_sub_tri hs_ab hz_seg, hz_le1⟩
      rcases hside_dich t a b hs_ab with hadj_bd | ⟨t', ht'_ne, hadj_dual, hs_t'⟩
      · have hs_ne : s_curr ≠ 0 := fun h0 ↦ by
          have := hn_line (P c); rw [h0, zero_mul] at this; linarith
        refine ⟨a, b, z, n_curr, hadj_bd, hz_seg, hz_le_total,
          hvert_gt1 ht_near (hside_mem hs_ab).1, hvert_gt1 ht_near (hside_mem hs_ab).2,
          hn_norm, ⟨s_curr, hs_ne, hn_line⟩, fun x hx h0 ↦ ?_⟩
        rw [hdot_shift hn_line hz_seg x]
        exact himp x hx h0
      · have ht'_not_mem : t' ∉ W.support := by
          cases W with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact ht'_ne
          | @cons _ t_prev _ hprev rest =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (rfl | ht'_rest)
            · exact ht'_ne rfl
            · have ht'_ne_prev : t' ≠ t_prev := fun heq ↦
                hno_back t_prev hprev rest rfl (heq ▸ hs_t')
              let sub : dual.Walk t_prev t' := rest.takeUntil t' ht'_rest
              let W2 : dual.Walk t t' := .cons hprev sub
              have hsub_sub : sub.support ⊆ rest.support :=
                SimpleGraph.Walk.support_takeUntil_subset_support rest ht'_rest
              have hW_nd : (t :: rest.support).Nodup := hW.support_nodup
              have ht_not_rest : t ∉ rest.support := (List.nodup_cons.mp hW_nd).1
              have hsub_nd : sub.support.Nodup :=
                (SimpleGraph.Walk.IsPath.takeUntil (SimpleGraph.Walk.IsPath.of_cons hW)
                  ht'_rest).support_nodup
              have hW2_path : W2.IsPath := by
                rw [SimpleGraph.Walk.isPath_def]
                exact List.nodup_cons.mpr ⟨fun h ↦ ht_not_rest (hsub_sub h), hsub_nd⟩
              let cyc : dual.Walk t' t' := .cons hadj_dual.symm W2
              have hcyc_trail : cyc.IsTrail := by
                rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                refine ⟨?_, hW2_path.isTrail.edges_nodup⟩
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
                rintro (heq | hmem_e)
                · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ht'_ne h1
                  · exact ht'_ne_prev h1
                · have ht_sub : t ∈ sub.support :=
                    SimpleGraph.Walk.fst_mem_support_of_mem_edges sub (Sym2.eq_swap ▸ hmem_e)
                  exact ht_not_rest (hsub_sub ht_sub)
              have hcyc_ne : cyc ≠ .nil := by simp [cyc]
              have hcyc_nd : cyc.support.tail.Nodup := by
                simpa [cyc, SimpleGraph.Walk.support_cons] using hW2_path.support_nodup
              exact hacyc cyc ⟨⟨hcyc_trail, hcyc_ne⟩, hcyc_nd⟩
        let W' : dual.Walk t' t₀ := .cons hadj_dual.symm W
        have hW'_path : W'.IsPath := SimpleGraph.Walk.IsPath.cons hW ht'_not_mem
        have hW'_len : W'.length = W.length + 1 := rfl
        obtain ⟨c_t, _, _, hab_ne, _, _, hcr_t', hset_t, hot_t'⟩ :=
          exists_third_vertex_of_isTriSide (P := P) (hcross t) hs_ab
        obtain ⟨c', hs'_ac, hs'_bc, _, hac', hbc', hcr', hset', hot'⟩ :=
          exists_third_vertex_of_isTriSide (P := P) (hcross t') hs_t'
        have hPc_eq : P c_t = P c := by
          have hmem : P c_t ∈ ({P a, P b, P c} : Set ℂ) := by
            rw [hset_c, ← hset_t]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h1 | h1
          · exfalso; exact hcr_t' (by rw [h1, sub_self, SimpleGraph.cross2D_zero_right])
          · exfalso; exact hcr_t' (by rw [h1, SimpleGraph.cross2D_self])
          · exact h1
        have hdisj_tt' : Disjoint (openTriangle (P a) (P b) (P c_t))
            (openTriangle (P a) (P b) (P c')) := by
          rw [hot_t', hot']; exact hdisj ht'_ne.symm
        have hopp := opposite_side_of_disjoint_openTriangle hcr_t' hcr' hdisj_tt'
        have hc'_neg : dot2 (P c' - P a) n_curr < 0 := by
          have h1 := hn_line (P c_t)
          have h2 := hn_line (P c')
          have hmul : dot2 (P c_t - P a) n_curr * dot2 (P c' - P a) n_curr =
              s_curr ^ 2 * (SimpleGraph.cross2D (P b - P a) (P c_t - P a) *
                SimpleGraph.cross2D (P b - P a) (P c' - P a)) := by
            rw [h1, h2]; ring
          have hpos_ct : 0 < dot2 (P c_t - P a) n_curr := by rwa [hPc_eq]
          have hs_sq_pos : 0 < s_curr ^ 2 := sq_pos_of_ne_zero (fun h0 ↦ by
            rw [h0, zero_mul] at h1; linarith)
          nlinarith
        have ht'_near : ∃ w ∈ triangle (q (tris t').1) (q (tris t').2.1) (q (tris t').2.2),
            dist UpperHalfPlane.I w ≤ 1 := ⟨z, hseg_sub_tri hs_t' hz_seg, hz_le1⟩
        have hnc_abc' : NonCollinearH (q a) (q b) (q c') :=
          nonCollinearH_iff_cross2D_ne_zero.mpr hcr'
        obtain ⟨I', r', hinc_t', hdecay_I'⟩ := (huncap t' ht'_near).1
        have htri_eq' : triangle (q a) (q b) (q c') =
            triangle (q (tris t').1) (q (tris t').2.1) (q (tris t').2.2) := by
          ext w
          constructor <;> intro hw
          · have h1 : parabolaMap w ∈ parabolaMap ''
                triangle (q (tris t').1) (q (tris t').2.1) (q (tris t').2.2) := by
              rw [parabolaMap_image_triangle (hnc_tri t'), ← hset',
                ← parabolaMap_image_triangle hnc_abc']
              exact ⟨w, hw, rfl⟩
            rcases h1 with ⟨w', hw', heq⟩; rwa [← parabolaMap_injective heq]
          · have h1 : parabolaMap w ∈ parabolaMap '' triangle (q a) (q b) (q c') := by
              rw [parabolaMap_image_triangle hnc_abc', hset',
                ← parabolaMap_image_triangle (hnc_tri t')]
              exact ⟨w, hw, rfl⟩
            rcases h1 with ⟨w', hw', heq⟩; rwa [← parabolaMap_injective heq]
        have hinc' : IsIncircle (q a) (q b) (q c') I' r' := by
          have hq_in : ∀ x : Fin m, (x = a ∨ x = b ∨ x = c') →
              q x = q (tris t').1 ∨ q x = q (tris t').2.1 ∨ q x = q (tris t').2.2 := fun x hx ↦ by
            have hPx : P x ∈ ({P (tris t').1, P (tris t').2.1, P (tris t').2.2} : Set ℂ) := by
              rw [← hset']; rcases hx with rfl | rfl | rfl <;> simp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hPx
            rcases hPx with h | h | h
            · exact Or.inl (parabolaMap_injective h)
            · exact Or.inr (Or.inl (parabolaMap_injective h))
            · exact Or.inr (Or.inr (parabolaMap_injective h))
          have hside_eq : ∀ u v : Fin m, (u = a ∨ u = b ∨ u = c') → (v = a ∨ v = b ∨ v = c') →
              q u ≠ q v → Metric.infDist I' (geodesicSegment (q u) (q v)) = r' := by
            intro u v hu hv hne_uv
            rcases hq_in u hu with h1 | h1 | h1 <;> rcases hq_in v hv with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hne_uv
            · rw [h1, h2]; exact hinc_t'.dist_ab
            · rw [h1, h2, geodesicSegment_comm]; exact hinc_t'.dist_ca
            · rw [h1, h2, geodesicSegment_comm]; exact hinc_t'.dist_ab
            · exact absurd (h1.trans h2.symm) hne_uv
            · rw [h1, h2]; exact hinc_t'.dist_bc
            · rw [h1, h2]; exact hinc_t'.dist_ca
            · rw [h1, h2, geodesicSegment_comm]; exact hinc_t'.dist_bc
            · exact absurd (h1.trans h2.symm) hne_uv
          exact
            { radius_pos := hinc_t'.radius_pos
              subset_triangle := htri_eq' ▸ hinc_t'.subset_triangle
              dist_ab := hside_eq a b (Or.inl rfl) (Or.inr (Or.inl rfl)) hnc_abc'.ne_ab
              dist_bc := hside_eq b c' (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hnc_abc'.ne_bc
              dist_ca := hside_eq c' a (Or.inr (Or.inr rfl)) (Or.inl rfl) hnc_abc'.ne_ac.symm }
        have hz_tri' : z ∈ triangle (q a) (q b) (q c') :=
          htri_eq'.symm ▸ hseg_sub_tri hs_t' hz_seg
        have hclose := exists_two_sides_exp_close_of_mem_triangle hnc_abc' hinc' hz_tri'
        have h5exp_le : 5 * Real.exp (-dist z I') ≤ δ_step := by
          have htri : dist UpperHalfPlane.I I' - 1 ≤ dist z I' := by
            linarith [dist_triangle UpperHalfPlane.I z I']
          exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)).trans
            hdecay_I'
        have hex_next : ∃ U V : Fin m,
            ((U = a ∧ V = b) ∨ (U = b ∧ V = a)) ∧
            Metric.infDist z (geodesicSegment (q U) (q c')) ≤ δ_step := by
          rcases hclose with ⟨_, hca⟩ | ⟨hbc, _⟩ | ⟨hca, _⟩
          · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩,
              (geodesicSegment_comm (q c') (q a) ▸ hca).trans h5exp_le⟩
          · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, hbc.trans h5exp_le⟩
          · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩,
              (geodesicSegment_comm (q c') (q a) ▸ hca).trans h5exp_le⟩
        obtain ⟨U, V, hUV, hinf_next⟩ := hex_next
        have hcomp : IsCompact (geodesicSegment (q U) (q c')) := by
          have h1 : IsCompact (parabolaMap '' geodesicSegment (q U) (q c')) := by
            rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
            exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
          exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
        obtain ⟨z', hz'_seg, hzz'_eq⟩ :=
          hcomp.exists_infDist_eq_dist ⟨q U, left_mem_geodesicSegment (q U) (q c')⟩ z
        have hz'_dist : dist UpperHalfPlane.I z' ≤ ((W'.length + 1 : ℕ) : ℝ) * δ_step := by
          have hzz' : dist z z' ≤ δ_step := hzz'_eq ▸ hinf_next
          rw [hW'_len]
          push_cast at hz_dist ⊢
          linarith [dist_triangle UpperHalfPlane.I z z']
        have hside_Uc' : IsTriSide (tris t') U c' := by
          rcases hUV with ⟨hUa, _⟩ | ⟨hUb, _⟩
          · rw [hUa]; exact hs'_ac
          · rw [hUb]; exact hs'_bc
        have hUc'_ne : P c' - P U ≠ 0 := by
          intro h0
          rcases hUV with ⟨hUa, _⟩ | ⟨hUb, _⟩
          · rw [hUa] at h0; exact hcr' (by rw [h0, SimpleGraph.cross2D_zero_right])
          · rw [hUb] at h0
            exact hcr' (by rw [show P c' = P b from sub_eq_zero.mp h0, SimpleGraph.cross2D_self])
        have hcr_UVc' : SimpleGraph.cross2D (P c' - P U) (P V - P U) ≠ 0 := by
          rcases hUV with ⟨hUa, hVb⟩ | ⟨hUb, hVa⟩
          · rw [hUa, hVb]; intro h0; apply hcr'
            have h1 : SimpleGraph.cross2D (P b - P a) (P c' - P a) =
                -SimpleGraph.cross2D (P c' - P a) (P b - P a) := by
              simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            linarith
          · rw [hUb, hVa]; intro h0; apply hcr'
            have h1 : SimpleGraph.cross2D (P b - P a) (P c' - P a) =
                SimpleGraph.cross2D (P c' - P b) (P a - P b) := by
              simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            linarith
        let sign_next : ℝ := if 0 < SimpleGraph.cross2D (P c' - P U) (P V - P U) then 1 else -1
        have hsign_abs : |sign_next| = 1 := by
          dsimp only [sign_next]; split_ifs <;> norm_num
        let s_next : ℝ := sign_next / ‖P c' - P U‖
        let n_next : ℂ := s_next • (Complex.I * (P c' - P U))
        have hn_next_norm : ‖n_next‖ = 1 := by
          dsimp only [n_next, s_next]
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_div, hsign_abs,
            abs_norm, one_div_mul_cancel (norm_pos_iff.mpr hUc'_ne).ne']
        have hn_next_line : ∀ x : ℂ,
            dot2 (x - P U) n_next =
              s_next * SimpleGraph.cross2D (P c' - P U) (x - P U) := fun x ↦ by
          dsimp only [n_next]
          rw [dot2_comm, dot2_smul_left, dot2_comm, dot2_I_mul_eq_cross2D]
        have hn_next_V : 0 < dot2 (P V - P U) n_next := by
          rw [hn_next_line]
          dsimp only [s_next, sign_next]
          split_ifs with hpos
          · exact mul_pos (div_pos zero_lt_one (norm_pos_iff.mpr hUc'_ne)) hpos
          · have hneg : SimpleGraph.cross2D (P c' - P U) (P V - P U) < 0 :=
              lt_of_le_of_ne (le_of_not_gt hpos) hcr_UVc'
            exact mul_pos_of_neg_of_neg
              (div_neg_of_neg_of_pos (by norm_num) (norm_pos_iff.mpr hUc'_ne)) hneg
        have hn_curr_U : ∃ s_U : ℝ, ∀ x : ℂ,
            dot2 (x - P U) n_curr = s_U * SimpleGraph.cross2D (P V - P U) (x - P U) := by
          rcases hUV with ⟨hUa, hVb⟩ | ⟨hUb, hVa⟩
          · rw [hUa, hVb]; exact ⟨s_curr, hn_line⟩
          · rw [hUb, hVa]; refine ⟨-s_curr, fun x ↦ ?_⟩
            have hba0 : dot2 (P b - P a) n_curr = 0 := by
              rw [hn_line, SimpleGraph.cross2D_self, mul_zero]
            have hsub : dot2 (x - P b) n_curr = dot2 (x - P a) n_curr := by
              rw [show x - P b = (x - P a) - (P b - P a) by abel, dot2_sub_left, hba0, sub_zero]
            rw [hsub, hn_line]
            have hcr_eq : SimpleGraph.cross2D (P a - P b) (x - P b) =
                -SimpleGraph.cross2D (P b - P a) (x - P a) := by
              simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
            rw [hcr_eq]; ring
        obtain ⟨s_U, hn_U_line⟩ := hn_curr_U
        have hdot_U_eq : ∀ x : ℂ, dot2 (x - P U) n_curr = dot2 (x - P a) n_curr := fun x ↦ by
          rcases hUV with ⟨hUa, _⟩ | ⟨hUb, _⟩
          · rw [hUa]
          · rw [hUb]
            have hba0 : dot2 (P b - P a) n_curr = 0 := by
              rw [hn_line, SimpleGraph.cross2D_self, mul_zero]
            rw [show x - P b = (x - P a) - (P b - P a) by abel, dot2_sub_left, hba0, sub_zero]
        have hU_out : P U ∉ Metric.ball O R := by
          apply parabolaMap_notMem_ball_of_one_lt_dist
          rcases hUV with ⟨hUa, _⟩ | ⟨hUb, _⟩
          · rw [hUa]; exact hvert_gt1 ht_near (hside_mem hs_ab).1
          · rw [hUb]; exact hvert_gt1 ht_near (hside_mem hs_ab).2
        have hz_seg_UV : parabolaMap z ∈ segment ℝ (P U) (P V) := by
          rw [← parabolaMap_image_geodesicSegment]
          rcases hUV with ⟨hUa, hVb⟩ | ⟨hUb, hVa⟩
          · rw [hUa, hVb]; exact ⟨z, hz_seg, rfl⟩
          · rw [hUb, hVa]; exact ⟨z, geodesicSegment_comm (q a) (q b) ▸ hz_seg, rfl⟩
        have hz'_seg_Uc' : parabolaMap z' ∈ segment ℝ (P U) (P c') := by
          rw [← parabolaMap_image_geodesicSegment]; exact ⟨z', hz'_seg, rfl⟩
        have hz'_le_total : dist UpperHalfPlane.I z' ≤ ((m - 2 : ℕ) : ℝ) * δ_step := by
          have hW'_len_lt : W'.length < m - 2 := by
            have h1 : W'.support.length ≤ Fintype.card (Fin (m - 2)) :=
              hW'_path.support_nodup.length_le_card
            rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1; omega
          have h1 : ((W'.length + 1 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hW'_len_lt
          exact hz'_dist.trans (mul_le_mul_of_nonneg_right h1 hδ_pos.le)
        have hstep_hp := halfplane_step_in_ball hU_out hz_seg_UV (hmem_ball_O hz_le_total)
          hz'_seg_Uc' (hmem_ball_O hz'_le_total) hn_U_line hn_next_line
          (by rw [hdot_U_eq]; exact hc'_neg) hn_next_V
        have hset_t' : ({P U, P c', P V} : Set ℂ) =
            {P (tris t').1, P (tris t').2.1, P (tris t').2.2} := by
          rw [← hset']
          rcases hUV with ⟨hUa, hVb⟩ | ⟨hUb, hVa⟩
          · rw [hUa, hVb]; ext w; simp [or_comm]
          · rw [hUb, hVa]; ext w; simp [or_comm, or_left_comm]
        have hno_back' : ∀ (t_prev : Fin (m - 2)) (hprev : dual.Adj t' t_prev)
            (rest : dual.Walk t_prev t₀), W' = .cons hprev rest →
            ¬ IsTriSide (tris t_prev) U c' := by
          intro t_prev hprev rest heq hside_prev
          have ht_prev_eq : t_prev = t := by dsimp only [W'] at heq; cases heq; rfl
          subst ht_prev_eq
          have hsame := ne_side_of_ne_tri_of_shared_side (P := P) hcross hdisj ht'_ne.symm
            hs_ab hs_t' hside_prev hside_Uc'
          rcases hUV with ⟨hUa, _⟩ | ⟨hUb, _⟩
          · rw [hUa] at hsame
            rcases Sym2.eq_iff.mp hsame with ⟨_, hbc_eq⟩ | ⟨hac_eq, _⟩
            · exact hbc' hbc_eq
            · exact hac' hac_eq
          · rw [hUb] at hsame
            rcases Sym2.eq_iff.mp hsame with ⟨hab_eq, _⟩ | ⟨hac_eq, _⟩
            · exact hab_ne hab_eq
            · exact hac' hac_eq
        exact ih t' W' hW'_path (by omega) U c' V hside_Uc' hset_t' hno_back' z' hz'_seg hz'_dist
          n_next hn_next_norm ⟨s_next, hn_next_line⟩ hn_next_V
          (fun x hx h0 ↦ (hstep_hp x hx (by rw [hdot_U_eq]; exact himp x hx h0)).le)
  obtain ⟨s₀, hn₀_l⟩ := hn₀_line
  exact hstep (m - 2) t₀ .nil SimpleGraph.Walk.IsPath.nil (by simp) a₀ b₀ c₀ hs₀ hc₀_set
    (fun _ _ _ h ↦ nomatch h) z₀ hz₀_seg (by simpa using hz₀_dist) n₀ hn₀_norm ⟨s₀, hn₀_l⟩ hn₀_in
    (fun x _ h0 ↦ by rwa [← hdot_shift hn₀_l hz₀_seg x])

end

end Papers.arxiv_2108_07441
