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
public import Papers.arxiv_2108_07441.GridVertexEdge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2108_07441.GridCapture
import Papers.arxiv_2108_07441.GridOuterFace
import Papers.arxiv_2108_07441.HyperbolicDisks
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.PolygonTriangulation

/-!
# Theorem 5: Limitations on Hyperbolic Drawings of Grid Graphs

This module proves Part 2 and the combined statement of **Theorem 5** (`thm:grid`,
`main.tex:239-252`) of David Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"*
(`arXiv:2108.07441`):

1. **Vertex-edge resolution** (`theorem_grid_ve_res`, re-exported from `GridVertexEdge`):
   every straight-line planar hyperbolic drawing of the `n × n` grid graph (`n ≥ 3`) has
   vertex-edge resolution `O(1 / √n)`.
2. **Vertex-vertex vs. angular resolution** (`theorem_grid_vv_angle`): for every constant `c > 0`,
   there exist `C > 0` and `γ > 0` such that every straight-line planar hyperbolic drawing of the
   `n × n` grid graph (`n ≥ 3`) with vertex-vertex resolution at least `c` has angular resolution
   at most `C * exp (-γ * n)`.
3. **Combined Theorem 5** (`theorem_grid`).

## Main results

* `Papers.arxiv_2108_07441.theorem_grid_vv_angle`
* `Papers.arxiv_2108_07441.theorem_grid`
-/

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Uncaptured Interior Grid Vertex Existence -/

/-- Given a triangulated outer polygon `cVert` of a `c`-separated hyperbolic grid drawing with
sufficiently many interior vertices not on `cVert`, some degree-4 interior vertex `v ∉ range cVert`
remains uncaptured by every triangle of the outer triangulation. -/
private theorem exists_uncaptured_grid_vertex {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (hm_le : m ≤ 4 * (n - 1)) {c γ₁ K_ball K_shell : ℝ} (hc : 0 < c) (hγ₁ : 0 < γ₁)
    (hKb_eq : K_ball = Real.sinh ((1 + c / 3) / 2) ^ 2 / Real.sinh (c / 6) ^ 2 + 1)
    (hKs_eq : K_shell = 6 * Real.sinh ((2.2 + 2 * 1 + c / 3) / 2) ^ 2 / Real.sinh (c / 6) ^ 2 + 1)
    (hcount_lt : 4 * (n : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) <
      ((n : ℝ) - 2) ^ 2 - 4)
    {p : Fin n × Fin n → ℍ} (hD : IsHyperbolicPlanarDrawing (gridGraph n) p)
    (hvv : c ≤ vertexVertexResolution p)
    {cVert : Fin m → Fin n × Fin n}
    (T_out : PolygonTriangulation hm (fun i ↦ parabolaMap (p (cVert i))))
    (hint_card : (n - 2) ^ 2 - 4 ≤
      (Finset.univ.filter fun v : Fin n × Fin n ↦
        0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
        v ∉ Set.range cVert).card)
    (I_t : Fin (m - 2) → ℍ) (r_t : Fin (m - 2) → ℝ)
    (hinc_t : ∀ t : Fin (m - 2),
      IsIncircle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
        (p (cVert (T_out.tris t).2.2)) (I_t t) (r_t t)) :
    ∃ v : Fin n × Fin n,
      0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
      v ∉ Set.range cVert ∧
      ∀ t : Fin (m - 2),
        (∃ z ∈ triangle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
          (p (cVert (T_out.tris t).2.2)), dist (p v) z ≤ 1) →
        γ₁ * (n : ℝ) < dist (p v) (I_t t) ∧
        1 < dist (p v) (p (cVert (T_out.tris t).1)) ∧
        1 < dist (p v) (p (cVert (T_out.tris t).2.1)) ∧
        1 < dist (p v) (p (cVert (T_out.tris t).2.2)) := by
  classical
  let q : Fin m → ℍ := fun i ↦ p (cVert i)
  have hs0_pos : 0 < Real.sinh (c / 6) ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr (by positivity))
  have hKb_pos : 0 < K_ball := by rw [hKb_eq]; positivity
  have hKs_pos : 0 < K_shell := by rw [hKs_eq]; positivity
  have hnc_tri : ∀ t : Fin (m - 2),
      NonCollinearH (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2) :=
    fun t ↦ nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t)
  let V_int : Finset (Fin n × Fin n) := Finset.univ.filter fun v : Fin n × Fin n ↦
    0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧ v ∉ Set.range cVert
  let CapSet : Fin (m - 2) → Finset (Fin n × Fin n) := fun t ↦ V_int.filter fun v ↦
    (∃ z ∈ triangle (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2),
      dist (p v) z ≤ 1) ∧
    (dist (p v) (I_t t) ≤ γ₁ * (n : ℝ) ∨
      dist (p v) (q (T_out.tris t).1) ≤ 1 ∨
      dist (p v) (q (T_out.tris t).2.1) ≤ 1 ∨
      dist (p v) (q (T_out.tris t).2.2) ≤ 1)
  have hsep_p : ∀ u v : Fin n × Fin n, u ≠ v → c ≤ dist (p u) (p v) := fun u v huv ↦
    hvv.trans (vertexVertexResolution_le p huv)
  have hball_card : ∀ (z₀ : ℍ),
      ((V_int.filter fun v ↦ dist (p v) z₀ ≤ 1).card : ℝ) ≤ K_ball := fun z₀ ↦ by
    let S : Finset ℍ := (V_int.filter fun v ↦ dist (p v) z₀ ≤ 1).image p
    have hcard : S.card = (V_int.filter fun v ↦ dist (p v) z₀ ≤ 1).card :=
      Finset.card_image_of_injective _ hD.injective
    have hbd := card_le_of_subset_closedBall_of_pairwise_dist (S := S) (z := z₀) (R := 1) (c := c)
      zero_le_one hc
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        exact Metric.mem_closedBall.mpr (Finset.mem_filter.mp hv).2)
      (fun x hx y hy hxy ↦ by
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
        exact hsep_p u v fun h ↦ hxy (congrArg p h))
    rw [← hcard]
    have h1 : (S.card : ℝ) ≤ Real.sinh ((1 + c / 3) / 2) ^ 2 / Real.sinh (c / 6) ^ 2 :=
      (le_div_iff₀ hs0_pos).mpr hbd
    linarith [hKb_eq]
  have hcap_card : ∀ t : Fin (m - 2),
      ((CapSet t).card : ℝ) ≤ 3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell := fun t ↦ by
    set L : ℕ := Nat.floor (γ₁ * (n : ℝ)) + 1
    let B1 := V_int.filter fun v ↦ dist (p v) (q (T_out.tris t).1) ≤ 1
    let B2 := V_int.filter fun v ↦ dist (p v) (q (T_out.tris t).2.1) ≤ 1
    let B3 := V_int.filter fun v ↦ dist (p v) (q (T_out.tris t).2.2) ≤ 1
    let Sh : Fin L → Finset (Fin n × Fin n) := fun k ↦ V_int.filter fun v ↦
      (∃ z ∈ triangle (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2),
        dist (p v) z ≤ 1) ∧
      (k.val : ℝ) ≤ dist (p v) (I_t t) ∧ dist (p v) (I_t t) ≤ (k.val : ℝ) + 1
    have hsub : CapSet t ⊆ B1 ∪ B2 ∪ B3 ∪ Finset.univ.biUnion Sh := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv_int, hnear, hdisj⟩
      rcases hdisj with hI | h1 | h2 | h3
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        set k0 : ℕ := Nat.floor (dist (p v) (I_t t))
        have hk0_lt : k0 < L := by
          have hfl : Nat.floor (dist (p v) (I_t t)) ≤ Nat.floor (γ₁ * (n : ℝ)) :=
            Nat.floor_mono hI
          dsimp only [L, k0]; omega
        refine ⟨⟨k0, hk0_lt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hv_int, hnear, ?_, ?_⟩⟩
        · exact Nat.floor_le dist_nonneg
        · exact (Nat.lt_floor_add_one (dist (p v) (I_t t))).le
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_int, h1⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_int, h2⟩)))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_int, h3⟩))
    have hsh_card : ∀ k : Fin L, ((Sh k).card : ℝ) ≤ K_shell := fun k ↦ by
      let S : Finset ℍ := (Sh k).image p
      have hcard : S.card = (Sh k).card := Finset.card_image_of_injective _ hD.injective
      have hbd := card_triangle_shell_le (hnc_tri t) (hinc_t t) zero_le_one hc
        (Nat.cast_nonneg k.val) (S := S)
        (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact (Finset.mem_filter.mp hv).2.1)
        (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact (Finset.mem_filter.mp hv).2.2)
        (fun x hx y hy hxy ↦ by
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
          exact hsep_p u v fun h ↦ hxy (congrArg p h))
      rw [← hcard]
      have h1 : (S.card : ℝ) ≤
          6 * Real.sinh ((2.2 + 2 * 1 + c / 3) / 2) ^ 2 / Real.sinh (c / 6) ^ 2 :=
        (le_div_iff₀ hs0_pos).mpr hbd
      linarith [hKs_eq]
    have hnat : (CapSet t).card ≤ B1.card + B2.card + B3.card + ∑ k : Fin L, (Sh k).card := by
      calc (CapSet t).card
          ≤ (B1 ∪ B2 ∪ B3 ∪ Finset.univ.biUnion Sh).card := Finset.card_le_card hsub
        _ ≤ (B1 ∪ B2 ∪ B3).card + (Finset.univ.biUnion Sh).card := Finset.card_union_le _ _
        _ ≤ (B1 ∪ B2).card + B3.card + ∑ k : Fin L, (Sh k).card := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_biUnion_le
        _ ≤ B1.card + B2.card + B3.card + ∑ k : Fin L, (Sh k).card := by
            gcongr; exact Finset.card_union_le _ _
    have hreal : ((CapSet t).card : ℝ) ≤
        (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + ∑ k : Fin L, ((Sh k).card : ℝ) := by
      exact_mod_cast hnat
    have hsum_sh : ∑ k : Fin L, ((Sh k).card : ℝ) ≤ (L : ℝ) * K_shell := by
      calc ∑ k : Fin L, ((Sh k).card : ℝ)
          ≤ ∑ _k : Fin L, K_shell := Finset.sum_le_sum fun k _ ↦ hsh_card k
        _ = (L : ℝ) * K_shell := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL_le : (L : ℝ) ≤ γ₁ * (n : ℝ) + 1 := by
      dsimp only [L]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ γ₁ * (n : ℝ))]
    have h1 := hball_card (q (T_out.tris t).1)
    have h2 := hball_card (q (T_out.tris t).2.1)
    have h3 := hball_card (q (T_out.tris t).2.2)
    have hLK : (L : ℝ) * K_shell ≤ (γ₁ * (n : ℝ) + 1) * K_shell :=
      mul_le_mul_of_nonneg_right hL_le hKs_pos.le
    linarith
  have hlt_card : (Finset.univ.biUnion CapSet).card < V_int.card := by
    have htot_r : ((Finset.univ.biUnion CapSet).card : ℝ) < (V_int.card : ℝ) := by
      have h1 : ((Finset.univ.biUnion CapSet).card : ℝ) ≤
          ∑ t : Fin (m - 2), ((CapSet t).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          (Finset.univ.biUnion CapSet).card ≤ ∑ t : Fin (m - 2), (CapSet t).card)
      have h2 : ∑ t : Fin (m - 2), ((CapSet t).card : ℝ) ≤
          4 * (n : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) := by
        calc ∑ t : Fin (m - 2), ((CapSet t).card : ℝ)
            ≤ ∑ _t : Fin (m - 2), (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) :=
              Finset.sum_le_sum fun t _ ↦ hcap_card t
          _ = ((m - 2 : ℕ) : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 4 * (n : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) := by
              have hm_r : ((m - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
                have : m - 2 ≤ 4 * n := by omega
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hm_r (by positivity)
      have hv_ge : ((n : ℝ) - 2) ^ 2 - 4 ≤ (V_int.card : ℝ) := by
        have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have h4le : 4 ≤ (n - 2) ^ 2 := by
          have : 2 ≤ n - 2 := by omega
          nlinarith
        have hnat_r : (((n - 2) ^ 2 - 4 : ℕ) : ℝ) ≤ (V_int.card : ℝ) := by
          exact_mod_cast hint_card
        rw [Nat.cast_sub h4le, Nat.cast_pow, hcast] at hnat_r
        simpa using hnat_r
      linarith
    exact_mod_cast htot_r
  obtain ⟨v, hv_int, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  rcases Finset.mem_filter.mp hv_int with ⟨_, hx0, hx1, hy0, hy1, hnotr⟩
  refine ⟨v, hx0, hx1, hy0, hy1, hnotr, fun t hnear ↦ ?_⟩
  have hnot_cap : v ∉ CapSet t :=
    fun ht ↦ hv_not (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩)
  simp only [CapSet, Finset.mem_filter, hv_int, true_and] at hnot_cap
  have hdisj : ¬ (dist (p v) (I_t t) ≤ γ₁ * (n : ℝ) ∨ dist (p v) (q (T_out.tris t).1) ≤ 1 ∨
      dist (p v) (q (T_out.tris t).2.1) ≤ 1 ∨ dist (p v) (q (T_out.tris t).2.2) ≤ 1) :=
    fun h ↦ hnot_cap ⟨hnear, h⟩
  push Not at hdisj
  exact hdisj

/-! ### 2. Corridor Squeezing and Four-Ray Angle Bound at an Uncaptured Grid Vertex -/

/-- A point `w_pt k` at distance `r'` along an incident grid edge from `I = p' v` stays on the
nonnegative halfplane side of any boundary edge `(q' ab_a, q' ab_b)` that passes within
`(m - 2) * δ_step` of `I` while its endpoints stay at distance `> 1` from `I`. -/
private lemma grid_boundary_side_nonneg {n m : ℕ} {c r' δ_step : ℝ}
    (hr'_le_c : r' ≤ c / 4) (hc_pos : 0 < c)
    (hδ_bound : ((m - 2 : ℕ) : ℝ) * δ_step ≤ 1 / 100000)
    {p' : Fin n × Fin n → ℍ} (hD' : IsHyperbolicPlanarDrawing (gridGraph n) p')
    {cVert : Fin m → Fin n × Fin n}
    (hcAdj : ∀ i j : Fin m, (polyCycleGraph m).Adj i j → (gridGraph n).Adj (cVert i) (cVert j))
    {v : Fin n × Fin n} (hp'v : p' v = UpperHalfPlane.I) (hv_not_range : v ∉ Set.range cVert)
    (hsep_p' : ∀ u w : Fin n × Fin n, u ≠ w → c ≤ dist (p' u) (p' w))
    {u_nb : Fin 4 → Fin n × Fin n} (hu_adj : ∀ k : Fin 4, (gridGraph n).Adj v (u_nb k))
    {w_pt : Fin 4 → ℍ} (hw_dist : ∀ k : Fin 4, dist UpperHalfPlane.I (w_pt k) = r')
    (hw_ball400 : ∀ k : Fin 4,
      parabolaMap (w_pt k) ∈ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 400))
    (hw_on_edge : ∀ k : Fin 4, geodesicSegment UpperHalfPlane.I (w_pt k) ⊆
      geodesicSegment (p' v) (p' (u_nb k)))
    {ab_a ab_b : Fin m} {zb : ℍ} {νb : ℂ} {sb : ℝ}
    (hadj_b : (polyCycleGraph m).Adj ab_a ab_b)
    (hzb_s : zb ∈ geodesicSegment (p' (cVert ab_a)) (p' (cVert ab_b)))
    (hzb_dist : dist UpperHalfPlane.I zb ≤ ((m - 2 : ℕ) : ℝ) * δ_step)
    (ha_g1 : 1 < dist UpperHalfPlane.I (p' (cVert ab_a)))
    (hb_g1 : 1 < dist UpperHalfPlane.I (p' (cVert ab_b)))
    (hsb_ne : sb ≠ 0)
    (hν_l : ∀ x : ℂ, dot2 (x - parabolaMap (p' (cVert ab_a))) νb =
      sb * SimpleGraph.cross2D (parabolaMap (p' (cVert ab_b)) - parabolaMap (p' (cVert ab_a)))
        (x - parabolaMap (p' (cVert ab_a))))
    (hO_ge : 0 ≤ dot2 (parabolaMap UpperHalfPlane.I - parabolaMap zb) νb) :
    ∀ k : Fin 4, 0 ≤ dot2 (parabolaMap (w_pt k) - parabolaMap zb) νb := by
  set O : ℂ := parabolaMap UpperHalfPlane.I
  set P' : Fin m → ℂ := fun i ↦ parabolaMap (p' (cVert i))
  have hO_ball : O ∈ Metric.ball O (1 / 200) := by rw [Metric.mem_ball, dist_self]; norm_num
  have hdot_shift : ∀ x : ℂ, dot2 (x - parabolaMap zb) νb = dot2 (x - P' ab_a) νb := by
    intro x
    have hseg : parabolaMap zb ∈ segment ℝ (P' ab_a) (P' ab_b) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨zb, hzb_s, rfl⟩
    rcases hseg with ⟨u, v', _, _, huv, heq⟩
    have hdiff : parabolaMap zb - P' ab_a = v' • (P' ab_b - P' ab_a) := by
      calc parabolaMap zb - P' ab_a = u • P' ab_a + v' • P' ab_b - (u + v') • P' ab_a := by
            rw [heq, huv, one_smul]
        _ = v' • (P' ab_b - P' ab_a) := by module
    have hz0 : dot2 (parabolaMap zb - P' ab_a) νb = 0 := by
      rw [hν_l, hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero,
        mul_zero]
    rw [show x - parabolaMap zb = (x - P' ab_a) - (parabolaMap zb - P' ab_a) by abel,
      dot2_sub_left, hz0, sub_zero]
  intro k
  by_contra hlt; push Not at hlt
  set α := dot2 (O - parabolaMap zb) νb
  set β := dot2 (parabolaMap (w_pt k) - parabolaMap zb) νb
  have hden : 0 < α - β := by linarith
  set lam : ℝ := α / (α - β)
  have hlam0 : 0 ≤ lam := div_nonneg hO_ge hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  set spt : ℂ := (1 - lam) • O + lam • parabolaMap (w_pt k)
  have hspt_seg : spt ∈ segment ℝ O (parabolaMap (w_pt k)) :=
    ⟨1 - lam, lam, sub_nonneg.mpr hlam1, hlam0, by ring, rfl⟩
  have hspt_ball : spt ∈ Metric.ball O (1 / 200) :=
    (convex_ball O (1 / 200)) hO_ball
      (Metric.ball_subset_ball (by norm_num) (hw_ball400 k))
      (sub_nonneg.mpr hlam1) hlam0 (by ring)
  have hspt_zero : dot2 (spt - parabolaMap zb) νb = 0 := by
    have hdiff : spt - parabolaMap zb =
        (1 - lam) • (O - parabolaMap zb) + lam • (parabolaMap (w_pt k) - parabolaMap zb) := by
      dsimp only [spt]; module
    rw [hdiff, dot2_add_left, dot2_smul_left, dot2_smul_left]
    change (1 - lam) * α + lam * β = 0
    dsimp only [lam]; field_simp [hden.ne']; ring
  have hspt_col : SimpleGraph.cross2D (P' ab_b - P' ab_a) (spt - P' ab_a) = 0 := by
    have h1 := hν_l spt
    rw [← hdot_shift spt, hspt_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hsb_ne
  have hzb_ball : parabolaMap zb ∈ Metric.ball O (1 / 200) := by
    have hI : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_self]; norm_num
    have hzb1 : zb ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_comm]; linarith
    have hlip := dist_parabolaMap_le_of_mem_closedBall_I hI hzb1
    rw [Metric.mem_ball, dist_comm]; dsimp only [O]; linarith
  have hzb_seg_e : parabolaMap zb ∈ segment ℝ (P' ab_a) (P' ab_b) := by
    rw [← parabolaMap_image_geodesicSegment]; exact ⟨zb, hzb_s, rfl⟩
  have hspt_open : spt ∈ openSegment ℝ (P' ab_a) (P' ab_b) :=
    segment_line_inter_ball_subset_openSegment
      (parabolaMap_notMem_ball_of_one_lt_dist ha_g1)
      (parabolaMap_notMem_ball_of_one_lt_dist hb_g1)
      hzb_seg_e hzb_ball hspt_ball hspt_col
  have hspt_edge1 : spt ∈ parabolaMap '' geodesicSegment UpperHalfPlane.I (w_pt k) := by
    rw [parabolaMap_image_geodesicSegment]; exact hspt_seg
  rcases hspt_edge1 with ⟨y, hy_Iw, hy_eq⟩
  have hy_vu : y ∈ geodesicSegment (p' v) (p' (u_nb k)) := hw_on_edge k hy_Iw
  have hy_open_ab : y ∈ openGeodesicSegment (p' (cVert ab_a)) (p' (cVert ab_b)) := by
    have hab_ne : p' (cVert ab_a) ≠ p' (cVert ab_b) :=
      hD'.injective.ne (hcAdj ab_a ab_b hadj_b).ne
    have h1 : parabolaMap y ∈
        parabolaMap '' openGeodesicSegment (p' (cVert ab_a)) (p' (cVert ab_b)) := by
      rw [parabolaMap_image_openGeodesicSegment hab_ne, hy_eq]; exact hspt_open
    rcases h1 with ⟨y', hy', heq⟩; rwa [← parabolaMap_injective heq]
  have hv_ne_a : v ≠ cVert ab_a := fun h ↦ hv_not_range ⟨ab_a, h.symm⟩
  have hv_ne_b : v ≠ cVert ab_b := fun h ↦ hv_not_range ⟨ab_b, h.symm⟩
  by_cases hyv : y = p' v
  · exact hD'.vertex_notMem_edge (hcAdj ab_a ab_b hadj_b) v hv_ne_a hv_ne_b
      (hyv ▸ (mem_openGeodesicSegment_iff.mp hy_open_ab).1)
  · have hyu : y ≠ p' (u_nb k) := by
      intro heq
      have hd1 : dist UpperHalfPlane.I y ≤ r' := by
        rw [mem_geodesicSegment_iff] at hy_Iw
        rcases hy_Iw with ⟨t, ⟨ht0, htr⟩, rfl⟩
        rw [hw_dist k] at htr
        have hd_eq : dist UpperHalfPlane.I
            (geodesicLine (geodesicBetween UpperHalfPlane.I (w_pt k)) t) = t := by
          conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I (w_pt k)]
          rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht0]
        linarith
      have hd2 : c ≤ dist UpperHalfPlane.I (p' (u_nb k)) := by
        rw [← hp'v]; exact hsep_p' v (u_nb k) (hu_adj k).ne
      rw [heq] at hd1; linarith
    have hy_open_vu : y ∈ openGeodesicSegment (p' v) (p' (u_nb k)) :=
      mem_openGeodesicSegment_iff.mpr ⟨hy_vu, hyv, hyu⟩
    have hedge_ne : s(v, u_nb k) ≠ s(cVert ab_a, cVert ab_b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hv_ne_a h1
      · exact hv_ne_b h1
    exact Set.disjoint_left.mp
      (hD'.disjoint_openEdges (hu_adj k) (hcAdj ab_a ab_b hadj_b) hedge_ne)
      hy_open_vu hy_open_ab

/-- Two nearly horizontal opposing halfplane inequalities in `ball O (1 / 400)` squeeze
`|w.re| ≤ 13 * η`. -/
private lemma grid_strip_from_halfplanes {w : ℍ} {n₁ n₂ : ℂ} {δ_step η : ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hη_pos : 0 < η) (hδ_η : 20 * δ_step ≤ 400 * η)
    (hw_ball : parabolaMap w ∈ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 400))
    (hc1 : -9 * η ≤ dot2 (parabolaMap w - parabolaMap UpperHalfPlane.I) n₁)
    (hc2 : -9 * η ≤ dot2 (parabolaMap w - parabolaMap UpperHalfPlane.I) n₂)
    (hn₁_est : 4 / 5 ≤ σ * n₁.re ∧ |n₁.im| ≤ 20 * δ_step)
    (hn₂_est : 4 / 5 ≤ (-σ) * n₂.re ∧ |n₂.im| ≤ 20 * δ_step) :
    |w.re| ≤ 13 * η := by
  set O : ℂ := parabolaMap UpperHalfPlane.I
  have hO_re : O.re = 0 := by simp [O, parabolaMap_re, UpperHalfPlane.I_re]
  have hdot2_eq : ∀ a b : ℂ, dot2 a b = a.re * b.re + a.im * b.im := fun a b ↦ by
    have h := dot2_I_mul_eq_cross2D (-Complex.I * b) a
    have hIb : Complex.I * (-Complex.I * b) = b := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hIb] at h; rw [h]
    simp only [SimpleGraph.cross2D_def, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have him_small : |(parabolaMap w - O).im| ≤ 1 / 400 := by
    have h1 := Complex.abs_im_le_norm (parabolaMap w - O)
    have h2 := Metric.mem_ball.mp hw_ball
    rw [dist_eq_norm] at h2; linarith
  have hre_eq : (parabolaMap w - O).re = w.re := by
    rw [Complex.sub_re, hO_re, sub_zero, parabolaMap_re]
  have hterm1 : |(parabolaMap w - O).im * n₁.im| ≤ η := by
    rw [abs_mul]
    have h1 := mul_le_mul him_small hn₁_est.2 (abs_nonneg _) (by norm_num)
    linarith
  have hterm2 : |(parabolaMap w - O).im * n₂.im| ≤ η := by
    rw [abs_mul]
    have h1 := mul_le_mul him_small hn₂_est.2 (abs_nonneg _) (by norm_num)
    linarith
  rw [hdot2_eq, hre_eq] at hc1 hc2
  rw [abs_le] at hterm1 hterm2
  have hre_n1 : -10 * η ≤ w.re * n₁.re := by linarith
  have hre_n2 : -10 * η ≤ w.re * n₂.re := by linarith
  rw [abs_le]
  rcases hσ with rfl | rfl
  · constructor
    · have h1 : (4 / 5 : ℝ) ≤ n₁.re := by linarith [hn₁_est.1]
      by_cases hw : 0 ≤ w.re
      · linarith
      · push Not at hw
        have h3 : w.re * n₁.re ≤ w.re * (4 / 5) := mul_le_mul_of_nonpos_left h1 hw.le
        linarith
    · have h1 : n₂.re ≤ -(4 / 5 : ℝ) := by linarith [hn₂_est.1]
      by_cases hw : w.re ≤ 0
      · linarith
      · push Not at hw
        have h3 : w.re * n₂.re ≤ w.re * (-(4 / 5)) := mul_le_mul_of_nonneg_left h1 hw.le
        linarith
  · constructor
    · have h1 : (4 / 5 : ℝ) ≤ n₂.re := by linarith [hn₂_est.1]
      by_cases hw : 0 ≤ w.re
      · linarith
      · push Not at hw
        have h3 : w.re * n₂.re ≤ w.re * (4 / 5) := mul_le_mul_of_nonpos_left h1 hw.le
        linarith
    · have h1 : n₁.re ≤ -(4 / 5 : ℝ) := by linarith [hn₁_est.1]
      by_cases hw : w.re ≤ 0
      · linarith
      · push Not at hw
        have h3 : w.re * n₁.re ≤ w.re * (-(4 / 5)) := mul_le_mul_of_nonneg_left h1 hw.le
        linarith

/-- Coordinate estimate for the rotated unit normal `(s / ‖vec‖) • (I * vec)` of a nearly vertical
downward vector `vec = (-(1 / t)) • w` with `5 < w.im` and `|w.re| ≤ 100 * δ_step`. -/
private lemma grid_unit_normal_coords {δ_step : ℝ} (hδ_pos : 0 < δ_step)
    (hδ_le_small : δ_step ≤ 1 / 100000) (w : ℂ) (t s : ℝ) (ht : 0 < t)
    (hw_im : 5 < w.im) (hw_re : |w.re| ≤ 100 * δ_step) (hs : |s| = 1) :
    let vec := (-(1 / t)) • w
    let n := (s / ‖vec‖) • (Complex.I * vec)
    4 / 5 ≤ s * n.re ∧ |n.im| ≤ 20 * δ_step := by
  intro vec n
  have hw_norm_pos : 0 < ‖w‖ :=
    norm_pos_iff.mpr fun h ↦ by rw [h, Complex.zero_im] at hw_im; linarith
  have hw_norm_ge : 5 < ‖w‖ :=
    lt_of_lt_of_le hw_im (le_trans (le_abs_self _) (Complex.abs_im_le_norm w))
  have hw_norm_le : ‖w‖ ≤ 5 / 4 * w.im := by
    have hsq : ‖w‖ ^ 2 ≤ (5 / 4 * w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_sq : w.re ^ 2 ≤ (100 * δ_step) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_re 2
      have h100 : 100 * δ_step ≤ 1 := by linarith
      have hsq1 : (100 * δ_step) ^ 2 ≤ 1 := by
        calc (100 * δ_step) ^ 2 = (100 * δ_step) * (100 * δ_step) := sq _
          _ ≤ 1 * 1 := mul_le_mul h100 h100 (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have him25 : 25 ≤ w.im ^ 2 := by
        calc (25 : ℝ) = 5 * 5 := by norm_num
          _ ≤ w.im * w.im := mul_le_mul hw_im.le hw_im.le (by norm_num) (by linarith)
          _ = w.im ^ 2 := (sq _).symm
      have hrew : (5 / 4 * w.im) ^ 2 = w.im ^ 2 + (9 / 16) * w.im ^ 2 := by ring
      rw [hrew, ← sq, ← sq]
      linarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hvec_norm : ‖vec‖ = (1 / t) * ‖w‖ := by
    dsimp only [vec]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr ht)]
  have hn_eq : n = (-s / ‖w‖) • (Complex.I * w) := by
    dsimp only [n]; rw [hvec_norm]; dsimp only [vec]; rw [mul_smul_comm, smul_smul]
    congr 1; field_simp [ht.ne', hw_norm_pos.ne']
  have hn_re : n.re = (s / ‖w‖) * w.im := by
    rw [hn_eq]; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hn_im : n.im = -(s / ‖w‖) * w.re := by
    rw [hn_eq]; simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hs_sq : s * s = 1 := by
    have := sq_abs s; rw [hs, one_pow] at this; linarith
  constructor
  · rw [hn_re, show s * (s / ‖w‖ * w.im) = (s * s) * (w.im / ‖w‖) by ring, hs_sq, one_mul,
      le_div_iff₀ hw_norm_pos]
    linarith
  · rw [hn_im, abs_mul, abs_neg, abs_div, hs, abs_of_pos hw_norm_pos, one_div,
      inv_mul_le_iff₀ hw_norm_pos]
    calc |w.re| ≤ 100 * δ_step := hw_re
      _ = 20 * δ_step * 5 := by ring
      _ ≤ 20 * δ_step * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge.le (by positivity)
      _ = ‖w‖ * (20 * δ_step) := mul_comm _ _

/-- Normalize an uncaptured point `pv` in an outer triangulation `T_out` to `UpperHalfPlane.I`
and run `walk_to_boundary_halfplane` along both exponentially close sides of `T_out.tris t₀` to
obtain two opposing boundary edges sandwiching `I`. -/
private theorem grid_uncaptured_two_boundary_walks {n m : ℕ} (hm : 3 ≤ m)
    {γ₁ δ_step : ℝ} (hδ_eq : δ_step = 5 * Real.exp (-(γ₁ * (n : ℝ) - 1)))
    (hδ_bound : ((m - 2 : ℕ) : ℝ) * δ_step ≤ 1 / 100000)
    {q : Fin m → ℍ} (T_out : PolygonTriangulation hm (fun i ↦ parabolaMap (q i)))
    (I_t : Fin (m - 2) → ℍ) (r_t : Fin (m - 2) → ℝ)
    (hinc_t : ∀ t : Fin (m - 2),
      IsIncircle (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2) (I_t t) (r_t t))
    {pv : ℍ} {t₀ : Fin (m - 2)}
    (hpv_tri₀ : pv ∈ triangle (q (T_out.tris t₀).1) (q (T_out.tris t₀).2.1) (q (T_out.tris t₀).2.2))
    (huncap_pv : ∀ t : Fin (m - 2),
      (∃ z ∈ triangle (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2),
        dist pv z ≤ 1) →
      γ₁ * (n : ℝ) < dist pv (I_t t) ∧
      1 < dist pv (q (T_out.tris t).1) ∧
      1 < dist pv (q (T_out.tris t).2.1) ∧
      1 < dist pv (q (T_out.tris t).2.2)) :
    ∃ (g : PSL(2, ℝ)) (a₁ b₁ a₂ b₂ : Fin m) (zb₁ zb₂ z₁' z₂' : ℍ)
      (ν₁ ν₂ n₁ n₂ : ℂ) (s₁ s₂ σ : ℝ),
      g • pv = UpperHalfPlane.I ∧ (σ = 1 ∨ σ = -1) ∧
      (polyCycleGraph m).Adj a₁ b₁ ∧ zb₁ ∈ geodesicSegment (g • q a₁) (g • q b₁) ∧
      dist UpperHalfPlane.I zb₁ ≤ ((m - 2 : ℕ) : ℝ) * δ_step ∧
      1 < dist UpperHalfPlane.I (g • q a₁) ∧ 1 < dist UpperHalfPlane.I (g • q b₁) ∧
      ‖ν₁‖ = 1 ∧ s₁ ≠ 0 ∧
      (∀ x : ℂ, dot2 (x - parabolaMap (g • q a₁)) ν₁ =
        s₁ * SimpleGraph.cross2D (parabolaMap (g • q b₁) - parabolaMap (g • q a₁))
          (x - parabolaMap (g • q a₁))) ∧
      ‖n₁‖ = 1 ∧ dist UpperHalfPlane.I z₁' ≤ δ_step ∧
      0 ≤ dot2 (parabolaMap UpperHalfPlane.I - parabolaMap z₁') n₁ ∧
      (4 / 5 ≤ σ * n₁.re ∧ |n₁.im| ≤ 20 * δ_step) ∧
      (∀ x ∈ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 200),
        0 ≤ dot2 (x - parabolaMap z₁') n₁ → 0 ≤ dot2 (x - parabolaMap zb₁) ν₁) ∧
      (polyCycleGraph m).Adj a₂ b₂ ∧ zb₂ ∈ geodesicSegment (g • q a₂) (g • q b₂) ∧
      dist UpperHalfPlane.I zb₂ ≤ ((m - 2 : ℕ) : ℝ) * δ_step ∧
      1 < dist UpperHalfPlane.I (g • q a₂) ∧ 1 < dist UpperHalfPlane.I (g • q b₂) ∧
      ‖ν₂‖ = 1 ∧ s₂ ≠ 0 ∧
      (∀ x : ℂ, dot2 (x - parabolaMap (g • q a₂)) ν₂ =
        s₂ * SimpleGraph.cross2D (parabolaMap (g • q b₂) - parabolaMap (g • q a₂))
          (x - parabolaMap (g • q a₂))) ∧
      ‖n₂‖ = 1 ∧ dist UpperHalfPlane.I z₂' ≤ δ_step ∧
      0 ≤ dot2 (parabolaMap UpperHalfPlane.I - parabolaMap z₂') n₂ ∧
      (4 / 5 ≤ (-σ) * n₂.re ∧ |n₂.im| ≤ 20 * δ_step) ∧
      (∀ x ∈ Metric.ball (parabolaMap UpperHalfPlane.I) (1 / 200),
        0 ≤ dot2 (x - parabolaMap z₂') n₂ → 0 ≤ dot2 (x - parabolaMap zb₂) ν₂) := by
  have hδ_pos : 0 < δ_step := by rw [hδ_eq]; positivity
  have hnc_tri : ∀ t : Fin (m - 2),
      NonCollinearH (q (T_out.tris t).1) (q (T_out.tris t).2.1) (q (T_out.tris t).2.2) :=
    fun t ↦ nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t)
  have ht₀_near : ∃ z ∈ triangle (q (T_out.tris t₀).1) (q (T_out.tris t₀).2.1)
      (q (T_out.tris t₀).2.2), dist pv z ≤ 1 := ⟨pv, hpv_tri₀, by simp⟩
  have ht₀_uncap := huncap_pv t₀ ht₀_near
  have hclose_t₀ : 5 * Real.exp (-dist pv (I_t t₀)) ≤ δ_step := by
    rw [hδ_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht₀_uncap.1])) (by norm_num)
  have hcomp_pt : ∀ {u w : ℍ}, Metric.infDist pv (geodesicSegment u w) ≤ δ_step →
      ∃ z ∈ geodesicSegment u w, dist pv z ≤ δ_step := fun {u w} hinf ↦ by
    have hcomp : IsCompact (geodesicSegment u w) := by
      have h1 : IsCompact (parabolaMap '' geodesicSegment u w) := by
        rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
        exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
      exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
    obtain ⟨z, hz, hdz⟩ := hcomp.exists_infDist_eq_dist ⟨u, left_mem_geodesicSegment u w⟩ pv
    exact ⟨z, hz, hdz ▸ hinf⟩
  have hex_corner : ∃ (a₀ b₀ c₀ : Fin m) (z₁ z₂ : ℍ),
      IsTriSide (T_out.tris t₀) a₀ b₀ ∧ IsTriSide (T_out.tris t₀) a₀ c₀ ∧
      ({a₀, b₀, c₀} : Set (Fin m)) = {(T_out.tris t₀).1, (T_out.tris t₀).2.1, (T_out.tris t₀).2.2} ∧
      z₁ ∈ geodesicSegment (q a₀) (q b₀) ∧ dist pv z₁ ≤ δ_step ∧
      z₂ ∈ geodesicSegment (q a₀) (q c₀) ∧ dist pv z₂ ≤ δ_step := by
    rcases exists_two_sides_exp_close_of_mem_triangle (hnc_tri t₀) (hinc_t t₀) hpv_tri₀ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := hcomp_pt (h1.trans hclose_t₀)
      obtain ⟨z₂, hz₂, hd₂⟩ := hcomp_pt (h2.trans hclose_t₀)
      exact ⟨(T_out.tris t₀).1, (T_out.tris t₀).2.1, (T_out.tris t₀).2.2, z₁, z₂,
        isTriSide_iff.mpr (Or.inl rfl), isTriSide_iff.mpr (Or.inr (Or.inr Sym2.eq_swap)), rfl,
        hz₁, hd₁, geodesicSegment_comm _ _ ▸ hz₂, hd₂⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := hcomp_pt (h1.trans hclose_t₀)
      obtain ⟨z₂, hz₂, hd₂⟩ := hcomp_pt (h2.trans hclose_t₀)
      exact ⟨(T_out.tris t₀).2.1, (T_out.tris t₀).2.2, (T_out.tris t₀).1, z₁, z₂,
        isTriSide_iff.mpr (Or.inr (Or.inl rfl)), isTriSide_iff.mpr (Or.inl Sym2.eq_swap),
        by ext w; simp [or_comm, or_left_comm], hz₁, hd₁, geodesicSegment_comm _ _ ▸ hz₂, hd₂⟩
    · obtain ⟨z₁, hz₁, hd₁⟩ := hcomp_pt (h1.trans hclose_t₀)
      obtain ⟨z₂, hz₂, hd₂⟩ := hcomp_pt (h2.trans hclose_t₀)
      exact ⟨(T_out.tris t₀).2.2, (T_out.tris t₀).1, (T_out.tris t₀).2.1, z₁, z₂,
        isTriSide_iff.mpr (Or.inr (Or.inr rfl)), isTriSide_iff.mpr (Or.inr (Or.inl Sym2.eq_swap)),
        by ext w; simp [or_comm, or_left_comm], hz₁, hd₁, geodesicSegment_comm _ _ ▸ hz₂, hd₂⟩
  obtain ⟨a₀, b₀, c₀, z₁, z₂, hs_ab₀, hs_ac₀, hset_fin, hz₁_seg, hz₁_d, hz₂_seg, hz₂_d⟩ :=
    hex_corner
  have ha₀_gt1 : 1 < dist pv (q a₀) := by
    have hmem : a₀ ∈ ({(T_out.tris t₀).1, (T_out.tris t₀).2.1,
        (T_out.tris t₀).2.2} : Set (Fin m)) := hset_fin ▸ by simp
    rcases hmem with rfl | rfl | rfl
    · exact ht₀_uncap.2.1
    · exact ht₀_uncap.2.2.1
    · exact ht₀_uncap.2.2.2
  let g : PSL(2, ℝ) := (geodesicBetween pv (q a₀))⁻¹
  let q' : Fin m → ℍ := fun i ↦ g • q i
  let P' : Fin m → ℂ := fun i ↦ parabolaMap (q' i)
  let O : ℂ := parabolaMap UpperHalfPlane.I
  have hgpv : g • pv = UpperHalfPlane.I := by
    dsimp only [g]
    conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_zero pv (q a₀)]
    rw [smul_geodesicLine, inv_mul_cancel, geodesicLine_one_apply]
    exact UpperHalfPlane.ext_re_im (by simp) (by simp)
  have hq'a₀ : q' a₀ = geodesicLine 1 (dist pv (q a₀)) := by
    dsimp only [q', g]
    conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist pv (q a₀)]
    rw [smul_geodesicLine, inv_mul_cancel]
  have hP'a₀_re : (P' a₀).re = 0 := by
    dsimp only [P']; rw [hq'a₀, parabolaMap_re, geodesicLine_one_apply]; simp
  have hP'a₀_im : 7 < (P' a₀).im := by
    dsimp only [P']; rw [hq'a₀, parabolaMap_im, geodesicLine_one_apply]
    simp only [Complex.normSq_apply, zero_mul, zero_add]
    have hsq : Real.exp (dist pv (q a₀)) * Real.exp (dist pv (q a₀)) =
        Real.exp (2 * dist pv (q a₀)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hsq]
    have h7 : (7 : ℝ) < Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 6
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact h7.trans (Real.exp_strictMono (by linarith))
  have hcross' : ∀ t : Fin (m - 2),
      SimpleGraph.cross2D (P' (T_out.tris t).2.1 - P' (T_out.tris t).1)
        (P' (T_out.tris t).2.2 - P' (T_out.tris t).1) ≠ 0 := fun t ↦
    nonCollinearH_iff_cross2D_ne_zero.mp ((hnc_tri t).smul g)
  have hdisj' : Pairwise fun t₁ t₂ : Fin (m - 2) ↦
      Disjoint (openTriangle (P' (T_out.tris t₁).1) (P' (T_out.tris t₁).2.1)
          (P' (T_out.tris t₁).2.2))
        (openTriangle (P' (T_out.tris t₂).1) (P' (T_out.tris t₂).2.1)
          (P' (T_out.tris t₂).2.2)) := fun t₁ t₂ hne ↦
    openTriangle_parabolaMap_disjoint_smul (hnc_tri t₁) (hnc_tri t₂) (T_out.pairwise_disjoint hne) g
  have huncap' : ∀ t : Fin (m - 2),
      (∃ z ∈ triangle (q' (T_out.tris t).1) (q' (T_out.tris t).2.1) (q' (T_out.tris t).2.2),
        dist UpperHalfPlane.I z ≤ 1) →
      (∃ (I' : ℍ) (r' : ℝ),
        IsIncircle (q' (T_out.tris t).1) (q' (T_out.tris t).2.1) (q' (T_out.tris t).2.2) I' r' ∧
        5 * Real.exp (-(dist UpperHalfPlane.I I' - 1)) ≤ δ_step) ∧
      1 < dist UpperHalfPlane.I (q' (T_out.tris t).1) ∧
      1 < dist UpperHalfPlane.I (q' (T_out.tris t).2.1) ∧
      1 < dist UpperHalfPlane.I (q' (T_out.tris t).2.2) := fun t hnear' ↦ by
    have hnear : ∃ z ∈ triangle (q (T_out.tris t).1) (q (T_out.tris t).2.1)
        (q (T_out.tris t).2.2), dist pv z ≤ 1 := by
      rcases hnear' with ⟨z, hz, hdz⟩
      refine ⟨g⁻¹ • z, ?_, ?_⟩
      · have hsm := smul_triangle g (hnc_tri t).ne_ab (hnc_tri t).ne_bc (hnc_tri t).ne_ac.symm
        rw [← hsm] at hz; rcases hz with ⟨w, hw, rfl⟩; rwa [inv_smul_smul]
      · rw [← (isometry_smul ℍ g).dist_eq, smul_inv_smul, hgpv]; exact hdz
    have hu := huncap_pv t hnear
    refine ⟨⟨g • I_t t, r_t t, (hinc_t t).smul (hnc_tri t) g, ?_⟩, ?_, ?_, ?_⟩
    · have hd : dist UpperHalfPlane.I (g • I_t t) = dist pv (I_t t) := by
        rw [← hgpv]; exact (isometry_smul ℍ g).dist_eq _ _
      rw [hd, hδ_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) (by norm_num)
    · rw [← hgpv, (isometry_smul ℍ g).dist_eq]; exact hu.2.1
    · rw [← hgpv, (isometry_smul ℍ g).dist_eq]; exact hu.2.2.1
    · rw [← hgpv, (isometry_smul ℍ g).dist_eq]; exact hu.2.2.2
  let z₁' : ℍ := g • z₁
  let z₂' : ℍ := g • z₂
  have hz₁'_seg : z₁' ∈ geodesicSegment (q' a₀) (q' b₀) := by
    rw [← smul_geodesicSegment]; exact Set.smul_mem_smul_set hz₁_seg
  have hz₂'_seg : z₂' ∈ geodesicSegment (q' a₀) (q' c₀) := by
    rw [← smul_geodesicSegment]; exact Set.smul_mem_smul_set hz₂_seg
  have hz₁'_d : dist UpperHalfPlane.I z₁' ≤ δ_step := by
    rw [← hgpv, (isometry_smul ℍ g).dist_eq]; exact hz₁_d
  have hz₂'_d : dist UpperHalfPlane.I z₂' ≤ δ_step := by
    rw [← hgpv, (isometry_smul ℍ g).dist_eq]; exact hz₂_d
  have hset_P' : ({P' a₀, P' b₀, P' c₀} : Set ℂ) =
      {P' (T_out.tris t₀).1, P' (T_out.tris t₀).2.1, P' (T_out.tris t₀).2.2} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · have : a₀ ∈ ({(T_out.tris t₀).1, (T_out.tris t₀).2.1,
            (T_out.tris t₀).2.2} : Set (Fin m)) := hset_fin ▸ by simp
        rcases this with rfl | rfl | rfl <;> simp
      · have : b₀ ∈ ({(T_out.tris t₀).1, (T_out.tris t₀).2.1,
            (T_out.tris t₀).2.2} : Set (Fin m)) := hset_fin ▸ by simp
        rcases this with rfl | rfl | rfl <;> simp
      · have : c₀ ∈ ({(T_out.tris t₀).1, (T_out.tris t₀).2.1,
            (T_out.tris t₀).2.2} : Set (Fin m)) := hset_fin ▸ by simp
        rcases this with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · have : (T_out.tris t₀).1 ∈ ({a₀, b₀, c₀} : Set (Fin m)) := hset_fin.symm ▸ by simp
        rcases this with h | h | h <;> (rw [h]; simp)
      · have : (T_out.tris t₀).2.1 ∈ ({a₀, b₀, c₀} : Set (Fin m)) := hset_fin.symm ▸ by simp
        rcases this with h | h | h <;> (rw [h]; simp)
      · have : (T_out.tris t₀).2.2 ∈ ({a₀, b₀, c₀} : Set (Fin m)) := hset_fin.symm ▸ by simp
        rcases this with h | h | h <;> (rw [h]; simp)
  have hcr_abc : SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀) ≠ 0 := by
    obtain ⟨c_tmp, _, _, _, _, _, hcr_tmp, hset_tmp, _⟩ :=
      exists_third_vertex_of_isTriSide (P := P') (hcross' t₀) hs_ab₀
    have hc_eq : P' c_tmp = P' c₀ := by
      have hmem : P' c_tmp ∈ ({P' a₀, P' b₀, P' c₀} : Set ℂ) := by
        rw [hset_P', ← hset_tmp]; simp
      rcases hmem with h | h | h
      · exact absurd (by rw [h, sub_self, SimpleGraph.cross2D_zero_right]) hcr_tmp
      · exact absurd (by rw [h, SimpleGraph.cross2D_self]) hcr_tmp
      · exact h
    rwa [← hc_eq]
  have hba_ne : P' b₀ - P' a₀ ≠ 0 := fun h ↦ hcr_abc (by rw [h, SimpleGraph.cross2D_zero_left])
  have hca_ne : P' c₀ - P' a₀ ≠ 0 := fun h ↦ hcr_abc (by rw [h, SimpleGraph.cross2D_zero_right])
  let σ : ℝ := if 0 < SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀) then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < σ * SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀) := by
    dsimp only [σ]; split_ifs with h
    · linarith
    · have hlt : SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀) < 0 :=
        lt_of_le_of_ne (le_of_not_gt h) hcr_abc
      linarith
  let n₁ : ℂ := (σ / ‖P' b₀ - P' a₀‖) • (Complex.I * (P' b₀ - P' a₀))
  let n₂ : ℂ := (-σ / ‖P' c₀ - P' a₀‖) • (Complex.I * (P' c₀ - P' a₀))
  have hn₁_norm : ‖n₁‖ = 1 := by
    dsimp only [n₁]
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_div, hσ_abs,
      abs_of_pos (norm_pos_iff.mpr hba_ne), one_div_mul_cancel (norm_ne_zero_iff.mpr hba_ne)]
  have hn₂_norm : ‖n₂‖ = 1 := by
    dsimp only [n₂]
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_div, abs_neg, hσ_abs,
      abs_of_pos (norm_pos_iff.mpr hca_ne), one_div_mul_cancel (norm_ne_zero_iff.mpr hca_ne)]
  have hn₁_line : ∀ x : ℂ, dot2 (x - P' a₀) n₁ =
      (σ / ‖P' b₀ - P' a₀‖) * SimpleGraph.cross2D (P' b₀ - P' a₀) (x - P' a₀) := fun x ↦ by
    dsimp only [n₁]; rw [dot2_comm, dot2_smul_left, dot2_comm, dot2_I_mul_eq_cross2D]
  have hn₂_line : ∀ x : ℂ, dot2 (x - P' a₀) n₂ =
      (-σ / ‖P' c₀ - P' a₀‖) * SimpleGraph.cross2D (P' c₀ - P' a₀) (x - P' a₀) := fun x ↦ by
    dsimp only [n₂]; rw [dot2_comm, dot2_smul_left, dot2_comm, dot2_I_mul_eq_cross2D]
  have hn₁_in : 0 < dot2 (P' c₀ - P' a₀) n₁ := by
    rw [hn₁_line, div_mul_eq_mul_div]
    exact div_pos hσ_pos (norm_pos_iff.mpr hba_ne)
  have hn₂_in : 0 < dot2 (P' b₀ - P' a₀) n₂ := by
    rw [hn₂_line, SimpleGraph.cross2D_skew]
    have : (-σ / ‖P' c₀ - P' a₀‖) * -SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀) =
        (σ * SimpleGraph.cross2D (P' b₀ - P' a₀) (P' c₀ - P' a₀)) / ‖P' c₀ - P' a₀‖ := by ring
    rw [this]; exact div_pos hσ_pos (norm_pos_iff.mpr hca_ne)
  have hδ_le_small : δ_step ≤ 1 / 100000 := by
    have hm1 : (1 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 2)
    nlinarith
  have hO_re : O.re = 0 := by dsimp only [O]; rw [parabolaMap_re]; simp
  have hO_im : O.im = 1 := by
    dsimp only [O]; rw [parabolaMap_im]; simp [Complex.normSq_apply]
  have hvec_est : ∀ {u : Fin m} {z : ℍ}, z ∈ geodesicSegment (q' a₀) (q' u) →
      dist UpperHalfPlane.I z ≤ δ_step →
      ∃ t : ℝ, 0 < t ∧ P' u - P' a₀ = (-(1 / t)) • (P' a₀ - parabolaMap z) ∧
        5 < (P' a₀ - parabolaMap z).im ∧ |(P' a₀ - parabolaMap z).re| ≤ 100 * δ_step := by
    intro u z hz_seg hz_d
    have hnz : ‖parabolaMap z - O‖ ≤ 100 * δ_step := by
      have hI : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
        rw [Metric.mem_closedBall, dist_self]; norm_num
      have hz1 : z ∈ Metric.closedBall UpperHalfPlane.I 1 := by
        rw [Metric.mem_closedBall, dist_comm]; linarith
      have h := dist_parabolaMap_le_of_mem_closedBall_I hI hz1
      rw [← dist_eq_norm, dist_comm]; exact h.trans (by linarith)
    have hre_z : |(parabolaMap z).re| ≤ 100 * δ_step := by
      have h1 : |(parabolaMap z - O).re| ≤ ‖parabolaMap z - O‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, hO_re, sub_zero] at h1; linarith
    have him_z : |(parabolaMap z).im - 1| ≤ 100 * δ_step := by
      have h1 : |(parabolaMap z - O).im| ≤ ‖parabolaMap z - O‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im, hO_im] at h1; linarith
    have hv_im : 5 < (P' a₀ - parabolaMap z).im := by
      rw [Complex.sub_im]; rw [abs_le] at him_z; linarith
    have hv_re : |(P' a₀ - parabolaMap z).re| ≤ 100 * δ_step := by
      rw [Complex.sub_re, hP'a₀_re, zero_sub, abs_neg]; exact hre_z
    have hseg : parabolaMap z ∈ segment ℝ (P' a₀) (P' u) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz_seg, rfl⟩
    rcases hseg with ⟨a, t, _, ht0, hat, heq⟩
    have hdiff : parabolaMap z - P' a₀ = t • (P' u - P' a₀) := by
      calc parabolaMap z - P' a₀ = a • P' a₀ + t • P' u - (a + t) • P' a₀ := by
            rw [heq, hat, one_smul]
        _ = t • (P' u - P' a₀) := by module
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
      have hzero : parabolaMap z - P' a₀ = 0 := by rw [hdiff, ← h0, zero_smul]
      have : (P' a₀ - parabolaMap z).im = 0 := by
        rw [show P' a₀ - parabolaMap z = -(parabolaMap z - P' a₀) by abel, hzero, neg_zero]; simp
      linarith
    refine ⟨t, ht_pos, ?_, hv_im, hv_re⟩
    have h1 : (1 / t) • (parabolaMap z - P' a₀) = P' u - P' a₀ := by
      rw [hdiff, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul]
    rw [← h1, show -(1 / t) • (P' a₀ - parabolaMap z) = (1 / t) • (parabolaMap z - P' a₀) by module]
  obtain ⟨t₁, ht₁_pos, hP'b_eq, hv₁_im, hv₁_re⟩ := hvec_est hz₁'_seg hz₁'_d
  obtain ⟨t₂, ht₂_pos, hP'c_eq, hv₂_im, hv₂_re⟩ := hvec_est hz₂'_seg hz₂'_d
  have hn₁_est := grid_unit_normal_coords hδ_pos hδ_le_small (P' a₀ - parabolaMap z₁')
    t₁ σ ht₁_pos hv₁_im hv₁_re hσ_abs
  rw [← hP'b_eq] at hn₁_est
  have hn₂_est := grid_unit_normal_coords hδ_pos hδ_le_small (P' a₀ - parabolaMap z₂')
    t₂ (-σ) ht₂_pos hv₂_im hv₂_re (by rw [abs_neg, hσ_abs])
  rw [← hP'c_eq] at hn₂_est
  have hsd' : ∀ (t : Fin (m - 2)) (a b : Fin m), IsTriSide (T_out.tris t) a b →
      (polyCycleGraph m).Adj a b ∨
      ∃ t' : Fin (m - 2), t' ≠ t ∧ T_out.dual.Adj t t' ∧ IsTriSide (T_out.tris t') a b :=
    fun t a b hs ↦ by
      rcases T_out.side_dichotomy t a b hs with ⟨h1, _⟩ | ⟨_, _, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
  obtain ⟨a₁, b₁, zb₁, ν₁, hadj₁, hzb₁_seg, hzb₁_d, ha₁_gt1', hb₁_gt1', hν₁_norm,
    ⟨s₁, hs₁_ne, hν₁_line⟩, himp₁⟩ :=
    walk_to_boundary_halfplane (q := q') hcross' hdisj' T_out.dual_acyclic hsd'
      hδ_pos hδ_bound huncap' hs_ab₀ hset_P' hz₁'_seg hz₁'_d hn₁_norm ⟨_, hn₁_line⟩ hn₁_in
  have hset_P'_ac : ({P' a₀, P' c₀, P' b₀} : Set ℂ) =
      {P' (T_out.tris t₀).1, P' (T_out.tris t₀).2.1, P' (T_out.tris t₀).2.2} := by
    rw [← hset_P']; ext w; simp [or_comm]
  obtain ⟨a₂, b₂, zb₂, ν₂, hadj₂, hzb₂_seg, hzb₂_d, ha₂_gt1', hb₂_gt1', hν₂_norm,
    ⟨s₂, hs₂_ne, hν₂_line⟩, himp₂⟩ :=
    walk_to_boundary_halfplane (q := q') hcross' hdisj' T_out.dual_acyclic hsd'
      hδ_pos hδ_bound huncap' hs_ac₀ hset_P'_ac hz₂'_seg hz₂'_d hn₂_norm ⟨_, hn₂_line⟩ hn₂_in
  have hO_cv : O ∈ convexHull ℝ ({P' a₀, P' b₀, P' c₀} : Set ℂ) := by
    have hpv_t' : UpperHalfPlane.I ∈ triangle (q' (T_out.tris t₀).1) (q' (T_out.tris t₀).2.1)
        (q' (T_out.tris t₀).2.2) := by
      rw [← hgpv, ← smul_triangle g (hnc_tri t₀).ne_ab (hnc_tri t₀).ne_bc (hnc_tri t₀).ne_ac.symm]
      exact Set.smul_mem_smul_set hpv_tri₀
    have h1 : O ∈ parabolaMap '' triangle (q' (T_out.tris t₀).1) (q' (T_out.tris t₀).2.1)
        (q' (T_out.tris t₀).2.2) := ⟨UpperHalfPlane.I, hpv_t', rfl⟩
    rw [parabolaMap_image_triangle ((hnc_tri t₀).smul g), ← hset_P'] at h1
    exact h1
  have hdot_shift_g : ∀ {a b : Fin m} {n : ℂ} {s : ℝ} {z : ℍ},
      (∀ x : ℂ, dot2 (x - P' a) n = s * SimpleGraph.cross2D (P' b - P' a) (x - P' a)) →
      z ∈ geodesicSegment (q' a) (q' b) →
      ∀ x : ℂ, dot2 (x - parabolaMap z) n = dot2 (x - P' a) n := by
    intro a b n s z hline hz x
    have hseg : parabolaMap z ∈ segment ℝ (P' a) (P' b) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
    rcases hseg with ⟨u, v', _, _, huv, heq⟩
    have hdiff : parabolaMap z - P' a = v' • (P' b - P' a) := by
      calc parabolaMap z - P' a = u • P' a + v' • P' b - (u + v') • P' a := by
            rw [heq, huv, one_smul]
        _ = v' • (P' b - P' a) := by module
    have hz0 : dot2 (parabolaMap z - P' a) n = 0 := by
      rw [hline, hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero,
        mul_zero]
    rw [show x - parabolaMap z = (x - P' a) - (parabolaMap z - P' a) by abel, dot2_sub_left, hz0,
      sub_zero]
  have hcv_nonneg : ∀ {n : ℂ}, 0 ≤ dot2 (P' a₀ - P' a₀) n → 0 ≤ dot2 (P' b₀ - P' a₀) n →
      0 ≤ dot2 (P' c₀ - P' a₀) n → 0 ≤ dot2 (O - P' a₀) n := by
    intro n ha hb hc'
    have hcv_set : Convex ℝ {x : ℂ | 0 ≤ dot2 (x - P' a₀) n} := by
      intro x hx y hy a b ha0 hb0 hab
      change 0 ≤ dot2 (a • x + b • y - P' a₀) n
      have h1 : a • x + b • y - P' a₀ = a • (x - P' a₀) + b • (y - P' a₀) := by
        calc a • x + b • y - P' a₀ = a • x + b • y - (a + b) • P' a₀ := by rw [hab, one_smul]
          _ = a • (x - P' a₀) + b • (y - P' a₀) := by module
      rw [h1, dot2_add_left, dot2_smul_left, dot2_smul_left]
      exact add_nonneg (mul_nonneg ha0 hx) (mul_nonneg hb0 hy)
    have hpts : ({P' a₀, P' b₀, P' c₀} : Set ℂ) ⊆ {x : ℂ | 0 ≤ dot2 (x - P' a₀) n} := by
      intro x hx; rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc'
    exact convexHull_min hpts hcv_set hO_cv
  have hO_n1 : 0 ≤ dot2 (O - parabolaMap z₁') n₁ := by
    rw [hdot_shift_g hn₁_line hz₁'_seg]
    exact hcv_nonneg (by rw [hn₁_line, sub_self, SimpleGraph.cross2D_zero_right, mul_zero])
      (by rw [hn₁_line, SimpleGraph.cross2D_self, mul_zero]) hn₁_in.le
  have hO_n2 : 0 ≤ dot2 (O - parabolaMap z₂') n₂ := by
    rw [hdot_shift_g hn₂_line hz₂'_seg]
    exact hcv_nonneg
      (by rw [hn₂_line, sub_self, SimpleGraph.cross2D_zero_right, mul_zero]) hn₂_in.le
      (by rw [hn₂_line, SimpleGraph.cross2D_self, mul_zero])
  exact ⟨g, a₁, b₁, a₂, b₂, zb₁, zb₂, z₁', z₂', ν₁, ν₂, n₁, n₂, s₁, s₂, σ,
    hgpv, hσ_pm, hadj₁, hzb₁_seg, hzb₁_d, ha₁_gt1', hb₁_gt1', hν₁_norm, hs₁_ne, hν₁_line,
    hn₁_norm, hz₁'_d, hO_n1, hn₁_est, himp₁,
    hadj₂, hzb₂_seg, hzb₂_d, ha₂_gt1', hb₂_gt1', hν₂_norm, hs₂_ne, hν₂_line,
    hn₂_norm, hz₂'_d, hO_n2, hn₂_est, himp₂⟩

/-- Given an uncaptured degree-4 interior vertex `v` of a `c`-separated hyperbolic grid drawing
whose outer triangulation `T_out` has step bound `δ_step`, two dual-tree walks sandwich `v`
between exponentially close boundary edges and force two of `v`'s four incident grid edges to form
an angle `≤ 10400 * (m - 2) * δ_step / r'`. -/
private theorem grid_uncaptured_corridor_angle {n m : ℕ} (hm : 3 ≤ m)
    {c γ₁ r' δ_step : ℝ} (hr'_pos : 0 < r') (hr'_c : r' ≤ c / 4) (hr'_small : r' ≤ 1 / 50000)
    (hδ_eq : δ_step = 5 * Real.exp (-(γ₁ * (n : ℝ) - 1)))
    (hδ_bound : ((m - 2 : ℕ) : ℝ) * δ_step ≤ 1 / 100000)
    (hδ_r' : ((m - 2 : ℕ) : ℝ) * δ_step ≤ r' / 200000)
    {p : Fin n × Fin n → ℍ} (hD : IsHyperbolicPlanarDrawing (gridGraph n) p)
    (hvv : c ≤ vertexVertexResolution p)
    {cVert : Fin m → Fin n × Fin n}
    (hcAdj : ∀ i j : Fin m, (polyCycleGraph m).Adj i j → (gridGraph n).Adj (cVert i) (cVert j))
    (T_out : PolygonTriangulation hm (fun i ↦ parabolaMap (p (cVert i))))
    (I_t : Fin (m - 2) → ℍ) (r_t : Fin (m - 2) → ℝ)
    (hinc_t : ∀ t : Fin (m - 2),
      IsIncircle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
        (p (cVert (T_out.tris t).2.2)) (I_t t) (r_t t))
    {v : Fin n × Fin n} (hv_x0 : 0 < v.1.val) (hv_x1 : v.1.val + 1 < n)
    (hv_y0 : 0 < v.2.val) (hv_y1 : v.2.val + 1 < n) (hv_not_range : v ∉ Set.range cVert)
    {t₀ : Fin (m - 2)}
    (hpv_tri₀ : p v ∈ triangle (p (cVert (T_out.tris t₀).1))
      (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)))
    (huncap_pv : ∀ t : Fin (m - 2),
      (∃ z ∈ triangle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
        (p (cVert (T_out.tris t).2.2)), dist (p v) z ≤ 1) →
      γ₁ * (n : ℝ) < dist (p v) (I_t t) ∧
      1 < dist (p v) (p (cVert (T_out.tris t).1)) ∧
      1 < dist (p v) (p (cVert (T_out.tris t).2.1)) ∧
      1 < dist (p v) (p (cVert (T_out.tris t).2.2))) :
    angularResolution (gridGraph n) p ≤ 10400 * ((m - 2 : ℕ) : ℝ) * δ_step / r' := by
  have hδ_pos : 0 < δ_step := by rw [hδ_eq]; positivity
  have hsep_p : ∀ u w : Fin n × Fin n, u ≠ w → c ≤ dist (p u) (p w) := fun u w huw ↦
    hvv.trans (vertexVertexResolution_le p huw)
  obtain ⟨g, a₁, b₁, a₂, b₂, zb₁, zb₂, z₁', z₂', ν₁, ν₂, n₁, n₂, s₁, s₂, σ,
    hp'v, hσ_pm, hadj₁, hzb₁_seg, hzb₁_d, ha₁_gt1', hb₁_gt1', hν₁_norm, hs₁_ne, hν₁_line,
    hn₁_norm, hz₁'_d, hO_n1, hn₁_est, himp₁,
    hadj₂, hzb₂_seg, hzb₂_d, ha₂_gt1', hb₂_gt1', hν₂_norm, hs₂_ne, hν₂_line,
    hn₂_norm, hz₂'_d, hO_n2, hn₂_est, himp₂⟩ :=
    grid_uncaptured_two_boundary_walks hm hδ_eq hδ_bound T_out I_t r_t hinc_t hpv_tri₀ huncap_pv
  let p' : Fin n × Fin n → ℍ := fun w ↦ g • p w
  let O : ℂ := parabolaMap UpperHalfPlane.I
  let u_nb : Fin 4 → Fin n × Fin n
    | ⟨0, _⟩ => (⟨v.1.val - 1, by omega⟩, v.2)
    | ⟨1, _⟩ => (⟨v.1.val + 1, hv_x1⟩, v.2)
    | ⟨2, _⟩ => (v.1, ⟨v.2.val - 1, by omega⟩)
    | ⟨3, _⟩ => (v.1, ⟨v.2.val + 1, hv_y1⟩)
  have hu_adj : ∀ k : Fin 4, (gridGraph n).Adj v (u_nb k) := fun k ↦ by
    fin_cases k
    · rw [gridGraph_adj]; left; exact ⟨Or.inr (show (v.1.val - 1) + 1 = v.1.val by omega), rfl⟩
    · rw [gridGraph_adj]; left; exact ⟨Or.inl rfl, rfl⟩
    · rw [gridGraph_adj]; right; exact ⟨rfl, Or.inr (show (v.2.val - 1) + 1 = v.2.val by omega)⟩
    · rw [gridGraph_adj]; right; exact ⟨rfl, Or.inl rfl⟩
  have hu_inj : Function.Injective u_nb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (simp only [u_nb, Prod.mk.injEq, Fin.ext_iff] at hij; omega)
  let w_pt : Fin 4 → ℍ := fun k ↦ geodesicLine (geodesicBetween UpperHalfPlane.I (p' (u_nb k))) r'
  have hw_dist : ∀ k : Fin 4, dist UpperHalfPlane.I (w_pt k) = r' := fun k ↦ by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_zero UpperHalfPlane.I (p' (u_nb k))]
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hr'_pos]
  have hw_ball400 : ∀ k : Fin 4, parabolaMap (w_pt k) ∈ Metric.ball O (1 / 400) := fun k ↦ by
    have hI : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_self]; norm_num
    have hwk1 : w_pt k ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_comm, hw_dist k]; linarith
    have hlip := dist_parabolaMap_le_of_mem_closedBall_I hI hwk1
    rw [Metric.mem_ball, dist_comm]; dsimp only [O]; rw [hw_dist k] at hlip; linarith
  have hw_on_edge : ∀ k : Fin 4, geodesicSegment UpperHalfPlane.I (w_pt k) ⊆
      geodesicSegment (p' v) (p' (u_nb k)) := fun k z hz ↦ by
    dsimp only [p']; rw [hp'v]
    have hdu : c ≤ dist UpperHalfPlane.I (g • p (u_nb k)) := by
      rw [← hp'v, (isometry_smul ℍ g).dist_eq]; exact hsep_p v (u_nb k) (hu_adj k).ne
    have hgb : geodesicBetween UpperHalfPlane.I (w_pt k) =
        geodesicBetween UpperHalfPlane.I (p' (u_nb k)) := by
      have h1 := geodesicBetween_geodesicLine_of_lt
        (geodesicBetween UpperHalfPlane.I (p' (u_nb k))) hr'_pos
      rw [geodesicLine_geodesicBetween_zero, Matrix.SpecialLinearGroup.dilation_zero,
        QuotientGroup.mk_one, mul_one] at h1
      exact h1
    rw [mem_geodesicSegment_iff] at hz ⊢
    rcases hz with ⟨t, ⟨ht0, htr⟩, rfl⟩
    rw [hw_dist k] at htr
    exact ⟨t, ⟨ht0, by linarith⟩, by rw [hgb]⟩
  have hO_ball : O ∈ Metric.ball O (1 / 200) := by rw [Metric.mem_ball, dist_self]; norm_num
  have hD' : IsHyperbolicPlanarDrawing (gridGraph n) p' := hD.smul g
  have hsep_p' : ∀ u w : Fin n × Fin n, u ≠ w → c ≤ dist (p' u) (p' w) := fun u w huw ↦ by
    rw [(isometry_smul ℍ g).dist_eq]; exact hsep_p u w huw
  have hw_pos1 : ∀ k : Fin 4, 0 ≤ dot2 (parabolaMap (w_pt k) - parabolaMap zb₁) ν₁ :=
    grid_boundary_side_nonneg hr'_c (by linarith) hδ_bound hD' hcAdj hp'v hv_not_range hsep_p'
      hu_adj hw_dist hw_ball400 hw_on_edge hadj₁ hzb₁_seg hzb₁_d ha₁_gt1' hb₁_gt1' hs₁_ne hν₁_line
      (himp₁ O hO_ball hO_n1)
  have hw_pos2 : ∀ k : Fin 4, 0 ≤ dot2 (parabolaMap (w_pt k) - parabolaMap zb₂) ν₂ :=
    grid_boundary_side_nonneg hr'_c (by linarith) hδ_bound hD' hcAdj hp'v hv_not_range hsep_p'
      hu_adj hw_dist hw_ball400 hw_on_edge hadj₂ hzb₂_seg hzb₂_d ha₂_gt1' hb₂_gt1' hs₂_ne hν₂_line
      (himp₂ O hO_ball hO_n2)
  set η : ℝ := 100 * ((m - 2 : ℕ) : ℝ) * δ_step
  have hm1_r : (1 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 2)
  have hη_pos : 0 < η := by positivity
  have hη_R : 16 * η ≤ 1 / 200 := by dsimp only [η]; linarith
  have hdist_zb : ∀ {z : ℍ}, dist UpperHalfPlane.I z ≤ ((m - 2 : ℕ) : ℝ) * δ_step →
      dist (parabolaMap z) O ≤ η := fun {z} hz ↦ by
    have hI : UpperHalfPlane.I ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_self]; norm_num
    have hz1 : z ∈ Metric.closedBall UpperHalfPlane.I 1 := by
      rw [Metric.mem_closedBall, dist_comm]; linarith
    have hlip := dist_parabolaMap_le_of_mem_closedBall_I hI hz1
    rw [dist_comm]; dsimp only [O, η]; linarith
  have hcone1 := halfplane_cone_bound_in_ball (R := 1 / 200) (η := η) (by norm_num) hη_pos.le hη_R
    hn₁_norm hν₁_norm (hdist_zb (hz₁'_d.trans (by nlinarith))) (hdist_zb hzb₁_d) himp₁
  have hcone2 := halfplane_cone_bound_in_ball (R := 1 / 200) (η := η) (by norm_num) hη_pos.le hη_R
    hn₂_norm hν₂_norm (hdist_zb (hz₂'_d.trans (by nlinarith))) (hdist_zb hzb₂_d) himp₂
  have hδ_η : 20 * δ_step ≤ 400 * η := by dsimp only [η]; nlinarith
  have hstrip : ∀ k : Fin 4, |(w_pt k).re| ≤ 13 * η := fun k ↦ by
    have hball_half : parabolaMap (w_pt k) ∈ Metric.ball O ((1 / 200) / 2) := by
      rw [show ((1 : ℝ) / 200) / 2 = 1 / 400 by norm_num]; exact hw_ball400 k
    exact grid_strip_from_halfplanes hσ_pm hη_pos hδ_η (hw_ball400 k)
      (hcone1 (parabolaMap (w_pt k)) hball_half (hw_pos1 k))
      (hcone2 (parabolaMap (w_pt k)) hball_half (hw_pos2 k)) hn₁_est hn₂_est
  have h13_le : 100 * (13 * η) ≤ r' := by dsimp only [η]; linarith
  obtain ⟨i, j, hij, hang_ij⟩ := two_rays_small_angle_of_four_narrow hr'_pos (by linarith)
    (by positivity) h13_le (u := fun k ↦ p' (u_nb k)) hstrip
  have hang_orig : angularResolution (gridGraph n) p ≤
      interiorAngle UpperHalfPlane.I (p' (u_nb i)) (p' (u_nb j)) := by
    have hsm : interiorAngle UpperHalfPlane.I (p' (u_nb i)) (p' (u_nb j)) =
        interiorAngle (p v) (p (u_nb i)) (p (u_nb j)) := by
      rw [← hp'v]
      exact interiorAngle_smul g (hD.injective.ne (hu_adj i).ne) (hD.injective.ne (hu_adj j).ne)
    rw [hsm]
    exact angularResolution_le (hu_adj i) (hu_adj j) (hu_inj.ne hij)
  have hrew : 8 * (13 * η) / r' = 10400 * ((m - 2 : ℕ) : ℝ) * δ_step / r' := by
    dsimp only [η]; ring
  rw [hrew] at hang_ij
  exact hang_orig.trans hang_ij

/-! ### 3. Part 2 of Theorem 5: Constant VV-Resolution Implies Exponentially Small Angle -/

/-- **Theorem 5, Part 2 (`thm:grid`, `main.tex:239-252`)**:
For every constant `c > 0`, there exist constants `C > 0` and `γ > 0` (depending only on `c`) such
that every straight-line planar hyperbolic drawing of the `n × n` grid graph (`n ≥ 3`) with
vertex-vertex resolution at least `c` has angular resolution at most `C * exp (-γ * n)`. -/
theorem theorem_grid_vv_angle {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n × Fin n → ℍ),
      IsHyperbolicPlanarDrawing (gridGraph n) p →
      c ≤ vertexVertexResolution p →
      angularResolution (gridGraph n) p ≤ C * Real.exp (-γ * (n : ℝ)) := by
  set s0 : ℝ := Real.sinh (c / 6) ^ 2
  have hs0_pos : 0 < s0 := sq_pos_of_pos (Real.sinh_pos_iff.mpr (by positivity))
  set K_ball : ℝ := Real.sinh ((1 + c / 3) / 2) ^ 2 / s0 + 1
  set K_shell : ℝ := 6 * Real.sinh ((2.2 + 2 * 1 + c / 3) / 2) ^ 2 / s0 + 1
  have hKb_pos : 0 < K_ball := by positivity
  have hKs_pos : 0 < K_shell := by positivity
  set γ₁ : ℝ := 1 / (16 * K_shell + 1)
  have hγ₁_pos : 0 < γ₁ := by positivity
  have hγ₁_Ks : 4 * γ₁ * K_shell ≤ 1 / 4 := by
    dsimp only [γ₁]
    rw [show 4 * (1 / (16 * K_shell + 1)) * K_shell = (4 * K_shell) / (16 * K_shell + 1) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  set r' : ℝ := min (c / 4) (1 / 50000)
  have hr'_pos : 0 < r' := lt_min (by positivity) (by norm_num)
  have hr'_c : r' ≤ c / 4 := min_le_left _ _
  have hr'_small : r' ≤ 1 / 50000 := min_le_right _ _
  set γ : ℝ := γ₁ / 2
  have hγ_pos : 0 < γ := by positivity
  let M_cap : ℝ := 12 * K_ball + 8 * K_shell + 10
  have hM_cap_pos : 0 < M_cap := by positivity
  let M_exp : ℝ := max (100000000 / r') (100000000 / γ₁ ^ 2) + 1
  obtain ⟨N₀, hN₀_ge⟩ := exists_nat_gt (max (max 10 (4 * M_cap)) (max (2 / γ₁) (M_exp / γ₁ ^ 2)))
  have hN₀_10 : 10 ≤ N₀ := by
    have h1 : (10 : ℝ) < (N₀ : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN₀_ge
    exact_mod_cast h1.le
  set C : ℝ := max (π * Real.exp (γ * (N₀ : ℝ))) (624000 / (γ * r')) + 1
  have hC_pos : 0 < C := by positivity [Real.pi_pos, Real.exp_pos (γ * (N₀ : ℝ))]
  refine ⟨C, hC_pos, γ, hγ_pos, fun n hn p hD hvv ↦ ?_⟩
  classical
  -- Small grids (`3 ≤ n < N₀`): trivial bound `angularResolution ≤ π ≤ C * exp (-γ * n)`.
  by_cases hn_lt : n < N₀
  · let v00 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let v10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let v01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have h00_10 : (gridGraph n).Adj v00 v10 := by
      rw [gridGraph_adj]; left; exact ⟨Or.inl rfl, rfl⟩
    have h00_01 : (gridGraph n).Adj v00 v01 := by
      rw [gridGraph_adj]; right; exact ⟨rfl, Or.inl rfl⟩
    have hne_10_01 : v10 ≠ v01 := fun h ↦ by
      have := congrArg (fun x : Fin n × Fin n ↦ x.1.val) h; simp [v10, v01] at this
    have hang_le_pi : angularResolution (gridGraph n) p ≤ π :=
      (angularResolution_le h00_10 h00_01 hne_10_01).trans
        (UpperHalfPlane.interiorAngle_le_pi _ _ _)
    have hexp : π ≤ π * Real.exp (γ * (N₀ : ℝ)) * Real.exp (-γ * (n : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : 0 ≤ γ * (N₀ : ℝ) + -γ * (n : ℝ) := by
        have hlt_r : (n : ℝ) < (N₀ : ℝ) := by exact_mod_cast hn_lt
        nlinarith
      have h1 : 1 ≤ Real.exp (γ * (N₀ : ℝ) + -γ * (n : ℝ)) := Real.one_le_exp harg
      nlinarith [Real.pi_pos]
    have hC_ge : π * Real.exp (γ * (N₀ : ℝ)) ≤ C := by
      have h1 : π * Real.exp (γ * (N₀ : ℝ)) ≤
          max (π * Real.exp (γ * (N₀ : ℝ))) (624000 / (γ * r')) := le_max_left _ _
      dsimp only [C]; linarith
    exact hang_le_pi.trans (hexp.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le))
  -- Large grids (`N₀ ≤ n`).
  push Not at hn_lt
  have hn_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lt
  have hn_gt_10 : (10 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hN₀_ge) hn_r
  have hn_gt_cap : 4 * M_cap < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN₀_ge) hn_r
  have hcount_lt : 4 * (n : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) <
      ((n : ℝ) - 2) ^ 2 - 4 := by
    have hexp1 : 4 * (n : ℝ) * (3 * K_ball + (γ₁ * (n : ℝ) + 1) * K_shell) =
        (4 * γ₁ * K_shell) * (n : ℝ) ^ 2 + (12 * K_ball + 4 * K_shell) * (n : ℝ) := by ring
    have hq : (4 * γ₁ * K_shell) * (n : ℝ) ^ 2 ≤ (1 / 4) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hγ₁_Ks (sq_nonneg _)
    have hlin : (12 * K_ball + 4 * K_shell + 4) * (n : ℝ) ≤ M_cap * (n : ℝ) := by
      dsimp only [M_cap]; nlinarith
    have hquad : M_cap * (n : ℝ) < (1 / 4) * (n : ℝ) ^ 2 := by nlinarith
    have hsq : ((n : ℝ) - 2) ^ 2 - 4 = (n : ℝ) ^ 2 - 4 * (n : ℝ) := by ring
    have hpos2 : 0 < (1 / 2) * (n : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨m, hm, cVert, _, hm_le, _, hcAdj, hcDraw, hfill, _, _, _, _, _, hint_card⟩ :=
    exists_grid_outer_polygon hn hD
  obtain ⟨T_out⟩ := exists_polygonTriangulation hm hcDraw
  have hnc_tri : ∀ t : Fin (m - 2),
      NonCollinearH (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
        (p (cVert (T_out.tris t).2.2)) :=
    fun t ↦ nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t)
  choose I_t r_t hinc_t _ using fun t : Fin (m - 2) ↦ lemma_inradius (hnc_tri t)
  obtain ⟨v, hv_x0, hv_x1, hv_y0, hv_y1, hv_not_range, huncap_pv⟩ :=
    exists_uncaptured_grid_vertex (by omega : 4 ≤ n) hm hm_le hc hγ₁_pos rfl rfl hcount_lt
      hD hvv T_out hint_card I_t r_t hinc_t
  set δ_step : ℝ := 5 * Real.exp (-(γ₁ * (n : ℝ) - 1))
  have hδ_pos : 0 < δ_step := by positivity
  have hexp_ge_sq : (γ₁ * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (γ₁ * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := γ₁ * (n : ℝ)) (by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [mul_nonneg hγ₁_pos.le (Nat.cast_nonneg n)]
  have hδ_mul_bound : ((m - 2 : ℕ) : ℝ) * δ_step ≤ min (1 / 100000) (r' / 200000) := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hδ_le : δ_step ≤ 30 / (γ₁ * (n : ℝ)) ^ 2 := by
      dsimp only [δ_step]
      rw [show -(γ₁ * (n : ℝ) - 1) = 1 + -(γ₁ * (n : ℝ)) by ring, Real.exp_add, Real.exp_neg,
        le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < γ₁ * (n : ℝ)))]
      have hmul : (Real.exp (γ₁ * (n : ℝ)))⁻¹ * ((γ₁ * (n : ℝ)) ^ 2 / 2) ≤ 1 := by
        rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact hexp_ge_sq
      calc 5 * (Real.exp 1 * (Real.exp (γ₁ * (n : ℝ)))⁻¹) * (γ₁ * (n : ℝ)) ^ 2
          = 10 * Real.exp 1 * ((Real.exp (γ₁ * (n : ℝ)))⁻¹ * ((γ₁ * (n : ℝ)) ^ 2 / 2)) := by ring
        _ ≤ 10 * 3 * 1 := mul_le_mul (by linarith) hmul (by positivity) (by norm_num)
        _ = 30 := by norm_num
    have hm_r : ((m - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have : m - 2 ≤ 4 * n := by omega
      exact_mod_cast this
    have hprod_le : ((m - 2 : ℕ) : ℝ) * δ_step ≤ 120 * (n : ℝ) / (γ₁ * (n : ℝ)) ^ 2 := by
      calc ((m - 2 : ℕ) : ℝ) * δ_step
          ≤ 4 * (n : ℝ) * (30 / (γ₁ * (n : ℝ)) ^ 2) :=
            mul_le_mul hm_r hδ_le hδ_pos.le (by positivity)
        _ = 120 * (n : ℝ) / (γ₁ * (n : ℝ)) ^ 2 := by ring
    have h1 : 120 * (n : ℝ) / (γ₁ * (n : ℝ)) ^ 2 = 120 / (γ₁ ^ 2 * (n : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hγ0 : γ₁ ≠ 0 := hγ₁_pos.ne'
      field_simp [hn0, hγ0]
    have hγ2n : M_exp < γ₁ ^ 2 * (n : ℝ) := by
      have h1' : M_exp / γ₁ ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN₀_ge) hn_r
      have h2' := (div_lt_iff₀ (sq_pos_of_pos hγ₁_pos)).mp h1'
      linarith
    have hM_r' : 100000000 / r' < M_exp := by
      dsimp only [M_exp]; linarith [le_max_left (100000000 / r') (100000000 / γ₁ ^ 2)]
    have hlt_r' : 100000000 < γ₁ ^ 2 * (n : ℝ) * r' :=
      (div_lt_iff₀ hr'_pos).mp (hM_r'.trans hγ2n)
    rw [le_min_iff]
    constructor
    · refine hprod_le.trans (by
        rw [h1, div_le_iff₀ (by positivity)]
        have hstep : 100000000 < γ₁ ^ 2 * (n : ℝ) * (1 / 50000) :=
          lt_of_lt_of_le hlt_r' (mul_le_mul_of_nonneg_left hr'_small (by positivity))
        linarith)
    · refine hprod_le.trans (by
        rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith)
  have hv_cov := T_out.cover_filledHull (hfill v)
  rw [Set.mem_iUnion] at hv_cov
  obtain ⟨t₀, ht₀⟩ := hv_cov
  have hpv_tri₀ : p v ∈ triangle (p (cVert (T_out.tris t₀).1))
      (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)) := by
    have h1 : parabolaMap (p v) ∈ parabolaMap '' triangle (p (cVert (T_out.tris t₀).1))
        (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)) := by
      rw [parabolaMap_image_triangle (hnc_tri t₀)]; exact ht₀
    rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
  have hang_corr := grid_uncaptured_corridor_angle hm hr'_pos hr'_c hr'_small rfl
    (hδ_mul_bound.trans (min_le_left _ _)) (hδ_mul_bound.trans (min_le_right _ _))
    hD hvv hcAdj T_out I_t r_t hinc_t hv_x0 hv_x1 hv_y0 hv_y1 hv_not_range hpv_tri₀ huncap_pv
  -- Convert `10400 * (m - 2) * δ_step / r'` to `C * exp (-γ * n)`.
  have hm_r : ((m - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    have : m - 2 ≤ 4 * n := by omega
    exact_mod_cast this
  have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hhalf : (n : ℝ) * Real.exp (-γ * (n : ℝ)) ≤ 1 / γ := by
    have h1 : γ * (n : ℝ) ≤ Real.exp (γ * (n : ℝ)) := by
      linarith [Real.add_one_le_exp (γ * (n : ℝ))]
    rw [show -γ * (n : ℝ) = -(γ * (n : ℝ)) by ring, Real.exp_neg, le_div_iff₀ hγ_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos (γ * (n : ℝ))).le)
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h2
    linarith
  have hsplit_exp : Real.exp (-(γ₁ * (n : ℝ) - 1)) =
      Real.exp 1 * Real.exp (-γ * (n : ℝ)) * Real.exp (-γ * (n : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [γ]; ring
  have hnum : 10400 * ((m - 2 : ℕ) : ℝ) * δ_step / r' ≤
      624000 / (γ * r') * Real.exp (-γ * (n : ℝ)) := by
    dsimp only [δ_step]; rw [hsplit_exp]
    have hcoeff : 52000 * ((m - 2 : ℕ) : ℝ) * Real.exp 1 ≤ 624000 * (n : ℝ) := by
      calc 52000 * ((m - 2 : ℕ) : ℝ) * Real.exp 1
          ≤ 52000 * (4 * (n : ℝ)) * 3 :=
            mul_le_mul (by linarith) he1 (Real.exp_pos 1).le (by positivity)
        _ = 624000 * (n : ℝ) := by ring
    have h1 : 10400 * ((m - 2 : ℕ) : ℝ) *
        (5 * (Real.exp 1 * Real.exp (-γ * (n : ℝ)) * Real.exp (-γ * (n : ℝ)))) ≤
        624000 * ((n : ℝ) * Real.exp (-γ * (n : ℝ))) * Real.exp (-γ * (n : ℝ)) := by
      have hL : 10400 * ((m - 2 : ℕ) : ℝ) *
          (5 * (Real.exp 1 * Real.exp (-γ * (n : ℝ)) * Real.exp (-γ * (n : ℝ)))) =
          (52000 * ((m - 2 : ℕ) : ℝ) * Real.exp 1) *
            (Real.exp (-γ * (n : ℝ)) * Real.exp (-γ * (n : ℝ))) := by ring
      have hR : 624000 * ((n : ℝ) * Real.exp (-γ * (n : ℝ))) * Real.exp (-γ * (n : ℝ)) =
          (624000 * (n : ℝ)) * (Real.exp (-γ * (n : ℝ)) * Real.exp (-γ * (n : ℝ))) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have h2 : 624000 * ((n : ℝ) * Real.exp (-γ * (n : ℝ))) * Real.exp (-γ * (n : ℝ)) ≤
        624000 * (1 / γ) * Real.exp (-γ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhalf (by norm_num)) (Real.exp_pos _).le
    rw [div_le_iff₀ hr'_pos]
    have heq : 624000 / (γ * r') * Real.exp (-γ * (n : ℝ)) * r' =
        624000 * (1 / γ) * Real.exp (-γ * (n : ℝ)) := by
      field_simp [hγ_pos.ne', hr'_pos.ne']
    rw [heq]; exact h1.trans h2
  have hC_ge : 624000 / (γ * r') ≤ C := by
    have h1 : 624000 / (γ * r') ≤
        max (π * Real.exp (γ * (N₀ : ℝ))) (624000 / (γ * r')) := le_max_right _ _
    dsimp only [C]; linarith
  exact hang_corr.trans (hnum.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le))

/-! ### 4. Combined Theorem 5 (`thm:grid`) -/

/-- **Theorem 5 (`thm:grid`, `main.tex:239-252`)**:
1. Every straight-line planar hyperbolic drawing of the `n × n` grid graph (`n ≥ 3`) has
   vertex-edge resolution `O(1 / √n)`.
2. For every constant `c > 0`, every straight-line planar hyperbolic drawing of the `n × n` grid
   graph (`n ≥ 3`) with vertex-vertex resolution at least `c` has angular resolution exponentially
   small in `n`. -/
theorem theorem_grid :
    (∃ C > 0, ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n × Fin n → ℍ),
      IsHyperbolicPlanarDrawing (gridGraph n) p →
      vertexEdgeResolution (gridGraph n) p ≤ C / Real.sqrt (n : ℝ)) ∧
    (∀ {c : ℝ}, 0 < c → ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n × Fin n → ℍ),
      IsHyperbolicPlanarDrawing (gridGraph n) p →
      c ≤ vertexVertexResolution p →
      angularResolution (gridGraph n) p ≤ C * Real.exp (-γ * (n : ℝ))) :=
  ⟨theorem_grid_ve_res, fun hc ↦ theorem_grid_vv_angle hc⟩

end

end Papers.arxiv_2108_07441
