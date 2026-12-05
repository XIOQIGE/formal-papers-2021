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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2108_07441.GridCapture
import Papers.arxiv_2108_07441.GridOuterFace
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.PlanarTriangleGeo
import Papers.arxiv_2108_07441.PolygonTriangulation

/-!
# Theorem 5 (Part 1): Vertex-Edge Resolution of Hyperbolic Grid Drawings

This module proves Part 1 of **Theorem 5** (`thm:grid`, `main.tex:239-245`) of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`): every straight-line
planar hyperbolic drawing of the `n × n` grid graph (`n ≥ 3`) has vertex-edge resolution
`O(1 / √n)`.

## Main results

* `Papers.arxiv_2108_07441.theorem_grid_ve_res`
-/

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set SimpleGraph UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped ENNReal MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Quadrilateral Triangulation Split and Unconditional Boundary Walk -/

/-- Any `PolygonTriangulation` of a simple Euclidean 4-gon splits it along one diagonal `i₀ -- i₂`
into two non-degenerate interior-disjoint triangles `△(i₀, i₁, i₂)` and `△(i₀, i₂, i₃)` inside
`jordanInside`. -/
private theorem quad_triangulation_split {P : Fin 4 → ℂ}
    (T : PolygonTriangulation (by omega : 3 ≤ 4) P) :
    ∃ i₀ i₁ i₂ i₃ : Fin 4,
      (polyCycleGraph 4).Adj i₀ i₁ ∧ (polyCycleGraph 4).Adj i₁ i₂ ∧
      (polyCycleGraph 4).Adj i₂ i₃ ∧ (polyCycleGraph 4).Adj i₃ i₀ ∧
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      SimpleGraph.cross2D (P i₁ - P i₀) (P i₂ - P i₀) ≠ 0 ∧
      SimpleGraph.cross2D (P i₂ - P i₀) (P i₃ - P i₀) ≠ 0 ∧
      Disjoint (openTriangle (P i₀) (P i₁) (P i₂)) (openTriangle (P i₀) (P i₂) (P i₃)) ∧
      openTriangle (P i₀) (P i₁) (P i₂) ⊆ TauCeti.jordanInside (polyCurve (by omega) P) ∧
      openTriangle (P i₀) (P i₂) (P i₃) ⊆ TauCeti.jordanInside (polyCurve (by omega) P) := by
  let t0 := T.tris 0
  have hcr0 := T.cross_ne 0
  have hne12 : t0.1 ≠ t0.2.1 := fun h ↦ hcr0 (by rw [h, sub_self, SimpleGraph.cross2D_zero_left])
  have hne13 : t0.1 ≠ t0.2.2 := fun h ↦ hcr0 (by rw [h, sub_self, SimpleGraph.cross2D_zero_right])
  have hne23 : t0.2.1 ≠ t0.2.2 := fun h ↦ hcr0 (by rw [h, SimpleGraph.cross2D_self])
  -- Pick `i₃ : Fin 4` omitted from `{t0.1, t0.2.1, t0.2.2}`.
  have hex3 : ∃ i₃ : Fin 4, i₃ ≠ t0.1 ∧ i₃ ≠ t0.2.1 ∧ i₃ ≠ t0.2.2 := by
    have hlt : ({t0.1, t0.2.1, t0.2.2} : Finset (Fin 4)).card <
        (Finset.univ : Finset (Fin 4)).card := by
      have hle : ({t0.1, t0.2.1, t0.2.2} : Finset (Fin 4)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i₃, _, hi₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₃
    exact ⟨i₃, hi₃.1, hi₃.2.1, hi₃.2.2⟩
  obtain ⟨i₃, hi3_1, hi3_2, hi3_3⟩ := hex3
  let i₀ : Fin 4 := ⟨(i₃.val + 1) % 4, by omega⟩
  let i₁ : Fin 4 := ⟨(i₃.val + 2) % 4, by omega⟩
  let i₂ : Fin 4 := ⟨(i₃.val + 3) % 4, by omega⟩
  have hadj01 : (polyCycleGraph 4).Adj i₀ i₁ := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    · dsimp [i₀, i₁]; omega
  have hadj12 : (polyCycleGraph 4).Adj i₁ i₂ := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    · dsimp [i₁, i₂]; omega
  have hadj23 : (polyCycleGraph 4).Adj i₂ i₃ := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [i₂] at this; omega
    · dsimp [i₂]; omega
  have hadj30 : (polyCycleGraph 4).Adj i₃ i₀ := by
    rw [polyCycleGraph_adj]; refine ⟨?_, Or.inl ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
    · dsimp [i₀]
  have hne01 : i₀ ≠ i₁ := hadj01.ne
  have hne02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
  have hne03 : i₀ ≠ i₃ := hadj30.ne.symm
  have hne12' : i₁ ≠ i₂ := hadj12.ne
  have hne13' : i₁ ≠ i₃ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
  have hne23' : i₂ ≠ i₃ := hadj23.ne
  have hfin4 : ∀ x : Fin 4, x = i₀ ∨ x = i₁ ∨ x = i₂ ∨ x = i₃ := fun x ↦ by
    have hx := x.isLt; have h3 := i₃.isLt
    by_cases h0 : x.val = (i₃.val + 1) % 4
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : x.val = (i₃.val + 2) % 4
      · exact Or.inr (Or.inl (Fin.ext h1))
      · by_cases h2 : x.val = (i₃.val + 3) % 4
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by omega))))
  have hmem_t0 : ∀ x : Fin 4, x ≠ i₃ → x = t0.1 ∨ x = t0.2.1 ∨ x = t0.2.2 := by
    intro x hx
    have hsub : ({t0.1, t0.2.1, t0.2.2} : Finset (Fin 4)) = Finset.univ.erase i₃ := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ y⟩
        rcases hy with rfl | rfl | rfl
        · exact hi3_1.symm
        · exact hi3_2.symm
        · exact hi3_3.symm
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hxin : x ∈ ({t0.1, t0.2.1, t0.2.2} : Finset (Fin 4)) := by
      rw [hsub, Finset.mem_erase]; exact ⟨hx, Finset.mem_univ x⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hxin
  have hs0_02 : IsTriSide (T.tris 0) i₀ i₂ := by
    rw [isTriSide_iff]
    rcases hmem_t0 i₀ hne03 with h0 | h0 | h0 <;>
    rcases hmem_t0 i₂ hne23' with h2 | h2 | h2
    · exact absurd (h0.trans h2.symm) hne02
    · exact Or.inl (by rw [h0, h2])
    · exact Or.inr (Or.inr (by rw [h0, h2, Sym2.eq_swap]))
    · exact Or.inl (by rw [h0, h2, Sym2.eq_swap])
    · exact absurd (h0.trans h2.symm) hne02
    · exact Or.inr (Or.inl (by rw [h0, h2]))
    · exact Or.inr (Or.inr (by rw [h0, h2]))
    · exact Or.inr (Or.inl (by rw [h0, h2, Sym2.eq_swap]))
    · exact absurd (h0.trans h2.symm) hne02
  have hnadj02 : ¬ (polyCycleGraph 4).Adj i₀ i₂ := by
    rw [polyCycleGraph_adj]; rintro ⟨_, h | h⟩ <;> (dsimp [i₀, i₂] at h; omega)
  have hsd := T.side_dichotomy 0 i₀ i₂ hs0_02
  have htri1 : ∃ t1 : Fin 2, t1 ≠ 0 ∧ IsTriSide (T.tris t1) i₀ i₂ := by
    rcases hsd with ⟨hadj, _⟩ | ⟨_, _, t1, ht1_ne, _, ht1_s⟩
    · exact absurd hadj hnadj02
    · exact ⟨t1, ht1_ne, ht1_s⟩
  obtain ⟨t1, ht1_ne, hs1_02⟩ := htri1
  obtain ⟨c0, hs0_ac, _, _, hc0_0, hc0_2, hcr_02c0, _, hot0⟩ :=
    exists_third_vertex_of_isTriSide (P := P) (T.cross_ne 0) hs0_02
  obtain ⟨c1, _, _, _, hc1_0, hc1_2, hcr_02c1, _, hot1⟩ :=
    exists_third_vertex_of_isTriSide (P := P) (T.cross_ne t1) hs1_02
  have hc0_ne3 : c0 ≠ i₃ := by
    intro heq; subst heq
    rcases isTriSide_iff.mp hs0_ac with h | h | h <;>
      (rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        first | exact hi3_1 h2 | exact hi3_2 h2 | exact hi3_3 h2)
  have hc0_eq : c0 = i₁ := by
    rcases hfin4 c0 with rfl | rfl | rfl | rfl
    · exact absurd rfl hc0_0
    · rfl
    · exact absurd rfl hc0_2
    · exact absurd rfl hc0_ne3
  have hc1_eq : c1 = i₃ := by
    rcases hfin4 c1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hc1_0
    · exfalso
      have hdisj := T.pairwise_disjoint ht1_ne.symm
      dsimp only at hdisj
      rw [← hot0, ← hot1, hc0_eq] at hdisj
      have hmid : (1 / 3 : ℝ) • P i₀ + (1 / 3 : ℝ) • P i₂ + (1 / 3 : ℝ) • P i₁ ∈
          openTriangle (P i₀) (P i₂) (P i₁) :=
        mem_openTriangle_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by module⟩
      exact Set.disjoint_left.mp hdisj hmid hmid
    · exact absurd rfl hc1_2
    · rfl
  rw [hc0_eq] at hcr_02c0 hot0
  rw [hc1_eq] at hcr_02c1 hot1
  have hot_swap : openTriangle (P i₀) (P i₁) (P i₂) = openTriangle (P i₀) (P i₂) (P i₁) := by
    ext w; simp only [mem_openTriangle_iff]; constructor <;>
      (rintro ⟨r, s, hr, hs, hrs, rfl⟩; exact ⟨s, r, hs, hr, by linarith, by module⟩)
  have hcr_swap : SimpleGraph.cross2D (P i₁ - P i₀) (P i₂ - P i₀) ≠ 0 := by
    intro h0; apply hcr_02c0
    have h1 : SimpleGraph.cross2D (P i₂ - P i₀) (P i₁ - P i₀) =
        -SimpleGraph.cross2D (P i₁ - P i₀) (P i₂ - P i₀) := by
      simp only [SimpleGraph.cross2D_def, Complex.sub_re, Complex.sub_im]; ring
    rw [h1, h0, neg_zero]
  refine ⟨i₀, i₁, i₂, i₃, hadj01, hadj12, hadj23, hadj30, hne01, hne02, hne03, hne12', hne13',
    hne23', hcr_swap, hcr_02c1, ?_, ?_, ?_⟩
  · rw [hot_swap, hot0, hot1]; exact T.pairwise_disjoint ht1_ne.symm
  · rw [hot_swap, hot0]; exact T.subset_inside 0
  · rw [hot1]; exact T.subset_inside t1

/-- **Unconditional bounded-step dual-tree boundary walk**: any point `x` inside a triangle of a
triangulated simple polygon `q : Fin m → ℍ` lies within hyperbolic distance `5 * (m - 2)` of some
boundary geodesic edge of the polygon. -/
private theorem walk_to_boundary_unconditional {m : ℕ} {hm : 3 ≤ m} {q : Fin m → ℍ}
    (T : PolygonTriangulation hm (fun i ↦ parabolaMap (q i)))
    {t₀ : Fin (m - 2)} {x : ℍ}
    (hx : x ∈ triangle (q (T.tris t₀).1) (q (T.tris t₀).2.1) (q (T.tris t₀).2.2)) :
    ∃ a b : Fin m, (polyCycleGraph m).Adj a b ∧
      Metric.infDist x (geodesicSegment (q a) (q b)) ≤ 5 * ((m - 2 : ℕ) : ℝ) := by
  let P : Fin m → ℂ := fun i ↦ parabolaMap (q i)
  have hnc_tri : ∀ t : Fin (m - 2),
      NonCollinearH (q (T.tris t).1) (q (T.tris t).2.1) (q (T.tris t).2.2) := fun t ↦
    nonCollinearH_iff_cross2D_ne_zero.mpr (T.cross_ne t)
  have hex_step : ∀ {A B C y : ℍ}, NonCollinearH A B C → y ∈ triangle A B C →
      (∃ z ∈ geodesicSegment A B, dist y z ≤ 5) ∧ (∃ z ∈ geodesicSegment C A, dist y z ≤ 5) ∨
      (∃ z ∈ geodesicSegment B C, dist y z ≤ 5) ∧ (∃ z ∈ geodesicSegment A B, dist y z ≤ 5) ∨
      (∃ z ∈ geodesicSegment C A, dist y z ≤ 5) ∧ (∃ z ∈ geodesicSegment B C, dist y z ≤ 5) := by
    intro A B C y hnc hy
    obtain ⟨I', r', hinc', _⟩ := lemma_inradius hnc
    have hfive : 5 * Real.exp (-dist y I') ≤ 5 := by
      have : Real.exp (-dist y I') ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [dist_nonneg (x := y) (y := I')])
      linarith
    have hcomp_pt : ∀ {u v : ℍ}, Metric.infDist y (geodesicSegment u v) ≤ 5 →
        ∃ z ∈ geodesicSegment u v, dist y z ≤ 5 := fun {u v} hinf ↦ by
      have hcomp : IsCompact (geodesicSegment u v) := by
        have h1 : IsCompact (parabolaMap '' geodesicSegment u v) := by
          rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
          exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
        exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
      obtain ⟨z, hz, hdz⟩ := hcomp.exists_infDist_eq_dist ⟨u, left_mem_geodesicSegment u v⟩ y
      exact ⟨z, hz, hdz ▸ hinf⟩
    rcases exists_two_sides_exp_close_of_mem_triangle hnc hinc' hy with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcomp_pt (h1.trans hfive), hcomp_pt (h2.trans hfive)⟩
    · exact Or.inr (Or.inl ⟨hcomp_pt (h1.trans hfive), hcomp_pt (h2.trans hfive)⟩)
    · exact Or.inr (Or.inr ⟨hcomp_pt (h1.trans hfive), hcomp_pt (h2.trans hfive)⟩)
  have hwalk : ∀ (fuel : ℕ) (t : Fin (m - 2)) (W : T.dual.Walk t t₀),
      W.IsPath → m - 2 - W.length ≤ fuel →
      ∀ (a b : Fin m), IsTriSide (T.tris t) a b →
      (∀ (t_prev : Fin (m - 2)) (hprev : T.dual.Adj t t_prev) (rest : T.dual.Walk t_prev t₀),
        W = .cons hprev rest → ¬ IsTriSide (T.tris t_prev) a b) →
      ∀ (z : ℍ), z ∈ geodesicSegment (q a) (q b) →
      dist x z ≤ 5 * ((W.length + 1 : ℕ) : ℝ) →
      ∃ a' b' : Fin m, (polyCycleGraph m).Adj a' b' ∧
        Metric.infDist x (geodesicSegment (q a') (q b')) ≤ 5 * ((m - 2 : ℕ) : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro t W hW hfuel
      have hlen : W.support.length ≤ m - 2 := by
        simpa [Fintype.card_fin] using hW.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support] at hlen; omega
    | succ fuel ih =>
      intro t W hW hfuel a b hs_ab hno_back z hz_seg hz_dist
      have hW_len_lt : W.length < m - 2 := by
        have hlen : W.support.length ≤ m - 2 := by
          simpa [Fintype.card_fin] using hW.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hlen; omega
      rcases T.side_dichotomy t a b hs_ab with ⟨hadj, _⟩ | ⟨_, _, t', ht'_ne, hadj_d, hs_t'⟩
      · refine ⟨a, b, hadj, (Metric.infDist_le_dist_of_mem hz_seg).trans (hz_dist.trans ?_)⟩
        have h1 : ((W.length + 1 : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hW_len_lt
        linarith
      · have ht'_not_mem : t' ∉ W.support := by
          cases W with
          | nil => simpa using ht'_ne
          | @cons _ t_prev _ hprev rest =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (rfl | ht'_rest)
            · exact ht'_ne rfl
            · have ht'_ne_prev : t' ≠ t_prev := fun heq ↦
                hno_back t_prev hprev rest rfl (heq ▸ hs_t')
              let sub := rest.takeUntil t' ht'_rest
              let W2 : T.dual.Walk t t' := .cons hprev sub
              have hsub_sub := SimpleGraph.Walk.support_takeUntil_subset_support rest ht'_rest
              have ht_not_rest : t ∉ rest.support := (List.nodup_cons.mp hW.support_nodup).1
              have hW2_path : W2.IsPath := by
                rw [SimpleGraph.Walk.isPath_def]
                exact List.nodup_cons.mpr ⟨fun h ↦ ht_not_rest (hsub_sub h),
                  (SimpleGraph.Walk.IsPath.takeUntil
                    (SimpleGraph.Walk.IsPath.of_cons hW) ht'_rest).support_nodup⟩
              let cyc : T.dual.Walk t' t' := .cons hadj_d.symm W2
              have hcyc_trail : cyc.IsTrail := by
                rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                refine ⟨?_, hW2_path.isTrail.edges_nodup⟩
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
                rintro (heq | hmem_e)
                · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ht'_ne h1
                  · exact ht'_ne_prev h1
                · exact ht_not_rest (hsub_sub
                    (SimpleGraph.Walk.fst_mem_support_of_mem_edges sub (Sym2.eq_swap ▸ hmem_e)))
              exact T.dual_acyclic cyc ⟨⟨hcyc_trail, by simp [cyc]⟩, by
                simpa [cyc, SimpleGraph.Walk.support_cons] using hW2_path.support_nodup⟩
        let W' : T.dual.Walk t' t₀ := .cons hadj_d.symm W
        have hW'_path : W'.IsPath := SimpleGraph.Walk.IsPath.cons hW ht'_not_mem
        obtain ⟨c', hs'_ac, hs'_bc, hab_ne, hac', hbc', hcr', hset', _⟩ :=
          exists_third_vertex_of_isTriSide (P := P) (T.cross_ne t') hs_t'
        have hnc' : NonCollinearH (q a) (q b) (q c') :=
          nonCollinearH_iff_cross2D_ne_zero.mpr hcr'
        have hz_tri : z ∈ triangle (q a) (q b) (q c') := by
          have hpz : parabolaMap z ∈ segment ℝ (P a) (P b) := by
            rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz_seg, rfl⟩
          have hpz_cv : parabolaMap z ∈ parabolaMap '' triangle (q a) (q b) (q c') := by
            rw [parabolaMap_image_triangle hnc']
            exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp [P])) (subset_convexHull ℝ _ (by simp [P])) hpz
          rcases hpz_cv with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
        have hex_next : ∃ (u : Fin m) (z' : ℍ),
            (u = a ∨ u = b) ∧ IsTriSide (T.tris t') u c' ∧
            z' ∈ geodesicSegment (q u) (q c') ∧ dist z z' ≤ 5 := by
          rcases hex_step hnc' hz_tri with ⟨_, ⟨z', hz', hd'⟩⟩ | ⟨⟨z', hz', hd'⟩, _⟩ |
            ⟨⟨z', hz', hd'⟩, _⟩
          · exact ⟨a, z', Or.inl rfl, hs'_ac, geodesicSegment_comm (q c') (q a) ▸ hz', hd'⟩
          · exact ⟨b, z', Or.inr rfl, hs'_bc, hz', hd'⟩
          · exact ⟨a, z', Or.inl rfl, hs'_ac, geodesicSegment_comm (q c') (q a) ▸ hz', hd'⟩
        obtain ⟨u, z', hu_ab, hs_uc', hz'_seg, hd_zz'⟩ := hex_next
        have hno_back' : ∀ (t_prev : Fin (m - 2)) (hprev : T.dual.Adj t' t_prev)
            (rest : T.dual.Walk t_prev t₀), W' = .cons hprev rest →
            ¬ IsTriSide (T.tris t_prev) u c' := by
          intro t_prev hprev rest heq hside_prev
          have ht_prev_eq : t_prev = t := by dsimp only [W'] at heq; cases heq; rfl
          subst ht_prev_eq
          have hsame := ne_side_of_ne_tri_of_shared_side (P := P) T.cross_ne T.pairwise_disjoint
            ht'_ne.symm hs_ab hs_t' hside_prev hs_uc'
          rcases hu_ab with rfl | rfl
          · rcases Sym2.eq_iff.mp hsame with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hbc' h2
            · exact hac' h1
          · rcases Sym2.eq_iff.mp hsame with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hab_ne h1
            · exact hac' h2
        have hz'_dist : dist x z' ≤ 5 * ((W'.length + 1 : ℕ) : ℝ) := by
          have htri := dist_triangle x z z'
          have hlen : ((W'.length + 1 : ℕ) : ℝ) = ((W.length + 1 : ℕ) : ℝ) + 1 := by
            simp [W']
          linarith
        exact ih t' W' hW'_path (by simp [W']; omega) u c' hs_uc' hno_back' z' hz'_seg hz'_dist
  have hstart : ∃ (a₀ b₀ : Fin m) (z₀ : ℍ),
      IsTriSide (T.tris t₀) a₀ b₀ ∧ z₀ ∈ geodesicSegment (q a₀) (q b₀) ∧ dist x z₀ ≤ 5 := by
    rcases hex_step (hnc_tri t₀) hx with ⟨⟨z₀, hz₀, hd₀⟩, _⟩ | ⟨⟨z₀, hz₀, hd₀⟩, _⟩ |
      ⟨⟨z₀, hz₀, hd₀⟩, _⟩
    · exact ⟨(T.tris t₀).1, (T.tris t₀).2.1, z₀, isTriSide_iff.mpr (Or.inl rfl), hz₀, hd₀⟩
    · exact ⟨(T.tris t₀).2.1, (T.tris t₀).2.2, z₀,
        isTriSide_iff.mpr (Or.inr (Or.inl rfl)), hz₀, hd₀⟩
    · exact ⟨(T.tris t₀).2.2, (T.tris t₀).1, z₀, isTriSide_iff.mpr (Or.inr (Or.inr rfl)), hz₀, hd₀⟩
  obtain ⟨a₀, b₀, z₀, hs₀, hz₀, hd₀⟩ := hstart
  exact hwalk (m - 2) t₀ .nil SimpleGraph.Walk.IsPath.nil (by simp) a₀ b₀ hs₀
    (fun _ _ _ h ↦ nomatch h) z₀ hz₀ (by simpa using hd₀)

/-! ### 2. Part 1 of Theorem 5: Vertex-Edge Resolution `O(1 / √n)` -/

/-- **Theorem 5, Part 1 (`thm:grid`, `main.tex:239-245`)**:
There exists a universal constant `C > 0` such that every straight-line planar hyperbolic drawing
of the `n × n` grid graph (`n ≥ 3`) has vertex-edge resolution at most `C / √n`. -/
theorem theorem_grid_ve_res :
    ∃ C > 0, ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n × Fin n → ℍ),
      IsHyperbolicPlanarDrawing (gridGraph n) p →
      vertexEdgeResolution (gridGraph n) p ≤ C / Real.sqrt (n : ℝ) := by
  refine ⟨200000, by norm_num, fun n hn p hD ↦ ?_⟩
  classical
  let ν : Fin n × Fin n → ℂ := fun v ↦ parabolaMap (p v)
  obtain ⟨m, hm, cVert, cells, hm_le, _, hcAdj, hcDraw, hfill, _, _, _,
    hcells_prop, hcells_disj, _⟩ := exists_grid_outer_polygon hn hD
  obtain ⟨T_out⟩ := exists_polygonTriangulation hm hcDraw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hn_small : n ≤ 450
  · -- Small grids (`3 ≤ n ≤ 450`): pick a vertex not on the outer cycle and walk to the boundary.
    have hcard_lt :
        (Finset.univ.image cVert).card < (Finset.univ : Finset (Fin n × Fin n)).card := by
      have h1 : (Finset.univ.image cVert).card ≤ m :=
        Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [h2]
      have h3 : 4 * (n - 1) < n * n := by
        zify [show 1 ≤ n by omega]; nlinarith
      omega
    obtain ⟨v, _, hv_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hv_not_range : v ∉ Set.range cVert := by
      rintro ⟨i, rfl⟩; exact hv_not_img (Finset.mem_image_of_mem cVert (Finset.mem_univ i))
    have hv_cov := T_out.cover_filledHull (hfill v)
    rw [Set.mem_iUnion] at hv_cov
    obtain ⟨t₀, ht₀⟩ := hv_cov
    have hnc₀ : NonCollinearH (p (cVert (T_out.tris t₀).1))
        (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)) :=
      nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t₀)
    have hpv_tri : p v ∈ triangle (p (cVert (T_out.tris t₀).1))
        (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)) := by
      have h1 : parabolaMap (p v) ∈ parabolaMap '' triangle (p (cVert (T_out.tris t₀).1))
          (p (cVert (T_out.tris t₀).2.1)) (p (cVert (T_out.tris t₀).2.2)) := by
        rw [parabolaMap_image_triangle hnc₀]; exact ht₀
      rcases h1 with ⟨w, hw, heq⟩; rwa [← parabolaMap_injective heq]
    obtain ⟨a, b, hab, hinf⟩ := walk_to_boundary_unconditional (q := p ∘ cVert) T_out hpv_tri
    have hve_le : vertexEdgeResolution (gridGraph n) p ≤ 5 * ((m - 2 : ℕ) : ℝ) :=
      (vertexEdgeResolution_le (hcAdj a b hab) (fun h ↦ hv_not_range ⟨a, h.symm⟩)
        (fun h ↦ hv_not_range ⟨b, h.symm⟩)).trans hinf
    have hm_real : ((m - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have : m - 2 ≤ 4 * n := by omega
      exact_mod_cast this
    have hsq_le : Real.sqrt (n : ℝ) ≤ 22 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 450 := by exact_mod_cast hn_small
      linarith
    have hn_le : (n : ℝ) ≤ 450 := by exact_mod_cast hn_small
    have hfinal : 5 * ((m - 2 : ℕ) : ℝ) ≤ 200000 / Real.sqrt (n : ℝ) := by
      rw [le_div_iff₀ hsqn_pos]
      nlinarith
    exact hve_le.trans hfinal
  · -- Large grids (`451 ≤ n`): triangulate every non-outer 4-cell and average areas!
    push Not at hn_small
    let N : ℕ := (n - 1) ^ 2 - 1
    have hN_eq : N = n * (n - 2) := by
      dsimp only [N]
      have h1 : (n - 1) ^ 2 = n * (n - 2) + 1 := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
      omega
    have hN_pos : 0 < N := by rw [hN_eq]; exact Nat.mul_pos (by omega) (by omega)
    have hcell_len : ∀ a b : Fin (n - 1), (gridCellList hn a b).length = 4 := fun a b ↦ by
      have hnd := (isSimpleCycle_gridCellList hn a b).1
      rw [← List.toFinset_card_of_nodup hnd]
      have heq : (gridCellList hn a b).toFinset =
          ({(⟨a.val, by omega⟩, ⟨b.val, by omega⟩),
            (⟨a.val + 1, by omega⟩, ⟨b.val, by omega⟩),
            (⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩),
            (⟨a.val, by omega⟩, ⟨b.val + 1, by omega⟩)} : Finset (Fin n × Fin n)) := by
        ext v
        simp only [List.mem_toFinset, mem_gridCellList_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        tauto
      rw [heq]
      rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]),
        Finset.card_singleton]
    let qVert : Fin N → Fin 4 → Fin n × Fin n := fun k i ↦
      (gridCellList hn (cells k).1 (cells k).2)[i.val]'(by rw [hcell_len]; exact i.isLt)
    have hsplit : ∀ k : Fin N,
        ∃ i₀ i₁ i₂ i₃ : Fin 4,
          (polyCycleGraph 4).Adj i₀ i₁ ∧ (polyCycleGraph 4).Adj i₁ i₂ ∧
          (polyCycleGraph 4).Adj i₂ i₃ ∧ (polyCycleGraph 4).Adj i₃ i₀ ∧
          i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          SimpleGraph.cross2D (ν (qVert k i₁) - ν (qVert k i₀))
            (ν (qVert k i₂) - ν (qVert k i₀)) ≠ 0 ∧
          SimpleGraph.cross2D (ν (qVert k i₂) - ν (qVert k i₀))
            (ν (qVert k i₃) - ν (qVert k i₀)) ≠ 0 ∧
          Disjoint (openTriangle (ν (qVert k i₀)) (ν (qVert k i₁)) (ν (qVert k i₂)))
            (openTriangle (ν (qVert k i₀)) (ν (qVert k i₂)) (ν (qVert k i₃))) ∧
          openTriangle (ν (qVert k i₀)) (ν (qVert k i₁)) (ν (qVert k i₂)) ⊆
            TauCeti.jordanInside (polyCurve (by omega) (ν ∘ qVert k)) ∧
          openTriangle (ν (qVert k i₀)) (ν (qVert k i₂)) (ν (qVert k i₃)) ⊆
            TauCeti.jordanInside (polyCurve (by omega) (ν ∘ qVert k)) := fun k ↦ by
      obtain ⟨Tk⟩ := exists_polygonTriangulation (by omega : 3 ≤ 4) (hcells_prop k).1
      exact quad_triangulation_split Tk
    choose i0 i1 i2 i3 h01 h12 h23 h30 hne01 hne02 hne03 hne12 hne13 hne23
      hcrA hcrB hdisjAB hsubA hsubB using hsplit
    let triA : Fin N → Set ℍ := fun k ↦
      triangle (p (qVert k (i0 k))) (p (qVert k (i1 k))) (p (qVert k (i2 k)))
    let triB : Fin N → Set ℍ := fun k ↦
      triangle (p (qVert k (i0 k))) (p (qVert k (i2 k))) (p (qVert k (i3 k)))
    have hncA : ∀ k, NonCollinearH (p (qVert k (i0 k))) (p (qVert k (i1 k)))
        (p (qVert k (i2 k))) := fun k ↦ nonCollinearH_iff_cross2D_ne_zero.mpr (hcrA k)
    have hncB : ∀ k, NonCollinearH (p (qVert k (i0 k))) (p (qVert k (i2 k)))
        (p (qVert k (i3 k))) := fun k ↦ nonCollinearH_iff_cross2D_ne_zero.mpr (hcrB k)
    -- All `2 * N` open triangles are pairwise disjoint and contained in the union of `T_out`'s
    -- `m - 2` closed triangles, whose total hyperbolic volume is `≤ (m - 2) * π < 4 * π * n`.
    let U : Fin N × Fin 2 → Set ℍ := fun kb ↦
      if kb.2 = 0 then
        parabolaMap ⁻¹' openTriangle (ν (qVert kb.1 (i0 kb.1)))
          (ν (qVert kb.1 (i1 kb.1))) (ν (qVert kb.1 (i2 kb.1)))
      else
        parabolaMap ⁻¹' openTriangle (ν (qVert kb.1 (i0 kb.1)))
          (ν (qVert kb.1 (i2 kb.1))) (ν (qVert kb.1 (i3 kb.1)))
    have hU_meas : ∀ kb : Fin N × Fin 2, MeasurableSet (U kb) := fun kb ↦ by
      dsimp only [U]; split_ifs
      · exact ((isOpen_openTriangle (hcrA kb.1)).preimage
          isOpenEmbedding_parabolaMap.continuous).measurableSet
      · exact ((isOpen_openTriangle (hcrB kb.1)).preimage
          isOpenEmbedding_parabolaMap.continuous).measurableSet
    have hU_disj : (↑(Finset.univ : Finset (Fin N × Fin 2)) : Set (Fin N × Fin 2)).PairwiseDisjoint
        U := by
      intro kb₁ _ kb₂ _ hne
      dsimp only [Function.onFun, U]
      by_cases hk : kb₁.1 = kb₂.1
      · have hb : kb₁.2 ≠ kb₂.2 := fun h ↦ hne (Prod.ext hk h)
        rcases kb₁ with ⟨k₁, b₁⟩; rcases kb₂ with ⟨k₂, b₂⟩
        dsimp only at hk hb ⊢; subst hk
        fin_cases b₁ <;> fin_cases b₂
        · exact absurd rfl hb
        · exact (hdisjAB k₁).preimage parabolaMap
        · exact (hdisjAB k₁).symm.preimage parabolaMap
        · exact absurd rfl hb
      · have hcell_d := hcells_disj hk
        have hsub1 : U kb₁ ⊆ parabolaMap ⁻¹'
            TauCeti.jordanInside (polyCurve (by omega) (ν ∘ qVert kb₁.1)) := by
          dsimp only [U]; split_ifs
          · exact Set.preimage_mono (hsubA kb₁.1)
          · exact Set.preimage_mono (hsubB kb₁.1)
        have hsub2 : U kb₂ ⊆ parabolaMap ⁻¹'
            TauCeti.jordanInside (polyCurve (by omega) (ν ∘ qVert kb₂.1)) := by
          dsimp only [U]; split_ifs
          · exact Set.preimage_mono (hsubA kb₂.1)
          · exact Set.preimage_mono (hsubB kb₂.1)
        exact (hcell_d.preimage parabolaMap).mono (by simpa [U] using hsub1)
          (by simpa [U] using hsub2)
    have hU_sub : (⋃ kb ∈ (Finset.univ : Finset (Fin N × Fin 2)), U kb) ⊆
        ⋃ t : Fin (m - 2),
          triangle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
            (p (cVert (T_out.tris t).2.2)) := by
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hz ⊢
      rcases hz with ⟨kb, hkb⟩
      have hzin : parabolaMap z ∈ TauCeti.jordanInside (polyCurve (by omega) (ν ∘ qVert kb.1)) := by
        dsimp only [U] at hkb; split_ifs at hkb
        · exact hsubA kb.1 hkb
        · exact hsubB kb.1 hkb
      have hz_cov := T_out.cover_filledHull
        (TauCeti.jordanInside_subset_filledHull _ ((hcells_prop kb.1).2.2 hzin))
      rw [Set.mem_iUnion] at hz_cov
      obtain ⟨t, ht⟩ := hz_cov
      have hnc_t : NonCollinearH (p (cVert (T_out.tris t).1))
          (p (cVert (T_out.tris t).2.1)) (p (cVert (T_out.tris t).2.2)) :=
        nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t)
      have h1 : parabolaMap z ∈ parabolaMap '' triangle (p (cVert (T_out.tris t).1))
          (p (cVert (T_out.tris t).2.1)) (p (cVert (T_out.tris t).2.2)) := by
        rw [parabolaMap_image_triangle hnc_t]; exact ht
      rcases h1 with ⟨w, hw, heq⟩
      exact ⟨t, parabolaMap_injective heq ▸ hw⟩
    have hvol_sum_enn :
        ∑ kb : Fin N × Fin 2, volume (U kb) ≤ ((m - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by
      calc ∑ kb : Fin N × Fin 2, volume (U kb)
          = volume (⋃ kb ∈ (Finset.univ : Finset (Fin N × Fin 2)), U kb) :=
            (measure_biUnion_finset hU_disj fun kb _ ↦ hU_meas kb).symm
        _ ≤ volume (⋃ t : Fin (m - 2),
              triangle (p (cVert (T_out.tris t).1)) (p (cVert (T_out.tris t).2.1))
                (p (cVert (T_out.tris t).2.2))) := measure_mono hU_sub
        _ ≤ ∑ t : Fin (m - 2), volume (triangle (p (cVert (T_out.tris t).1))
              (p (cVert (T_out.tris t).2.1)) (p (cVert (T_out.tris t).2.2))) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _t : Fin (m - 2), ENNReal.ofReal π :=
            Finset.sum_le_sum fun t _ ↦
              lemma_max_triangle_area (nonCollinearH_iff_cross2D_ne_zero.mpr (T_out.cross_ne t))
        _ = ((m - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by simp
    have hvol_fin : ∀ kb : Fin N × Fin 2, volume (U kb) ≠ ⊤ := fun kb ↦ by
      dsimp only [U]; split_ifs
      · rw [← volume_triangle_eq_openTriangle (hncA kb.1)]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lemma_max_triangle_area (hncA kb.1))
      · rw [← volume_triangle_eq_openTriangle (hncB kb.1)]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lemma_max_triangle_area (hncB kb.1))
    have hsum_real : ∑ k : Fin N, ((volume (triA k)).toReal + (volume (triB k)).toReal) ≤
        4 * π * (n : ℝ) := by
      have h1 : (∑ kb : Fin N × Fin 2, (volume (U kb)).toReal) ≤ ((m - 2 : ℕ) : ℝ) * π := by
        rw [← ENNReal.toReal_sum fun kb _ ↦ hvol_fin kb]
        have hrhs : (((m - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal π).toReal = ((m - 2 : ℕ) : ℝ) * π := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal Real.pi_pos.le]
        rw [← hrhs]
        exact ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hvol_sum_enn
      have hsplit_sum : (∑ kb : Fin N × Fin 2, (volume (U kb)).toReal) =
          ∑ k : Fin N, ((volume (triA k)).toReal + (volume (triB k)).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.sum_univ_two]
        dsimp only [U, ν, triA, triB]
        simp only [↓reduceIte, one_ne_zero]
        rw [← volume_triangle_eq_openTriangle (hncA k),
          ← volume_triangle_eq_openTriangle (hncB k)]
      rw [← hsplit_sum]
      have hm_r : ((m - 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
        have : m - 2 ≤ 4 * n := by omega
        exact_mod_cast this
      exact h1.trans (by nlinarith [Real.pi_pos])
    -- By pigeonhole, some cell `k : Fin N` has total area `≤ ε := 4 * π * n / N`.
    set ε : ℝ := 4 * π * (n : ℝ) / (N : ℝ)
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hε_pos : 0 < ε := by positivity [Real.pi_pos]
    have hex_cell : ∃ k : Fin N, (volume (triA k)).toReal + (volume (triB k)).toReal ≤ ε := by
      by_contra hnot; push Not at hnot
      have hgt : ∑ _k : Fin N, ε <
          ∑ k : Fin N, ((volume (triA k)).toReal + (volume (triB k)).toReal) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN_pos⟩⟩)
          fun k _ ↦ hnot k
      have heq : ∑ _k : Fin N, ε = 4 * π * (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
        field_simp [hN_rpos.ne']
      linarith
    obtain ⟨k, hk_area⟩ := hex_cell
    have hareaA : (volume (triA k)).toReal ≤ ε := by
      linarith [ENNReal.toReal_nonneg (a := volume (triB k))]
    have hareaB : (volume (triB k)).toReal ≤ ε := by
      linarith [ENNReal.toReal_nonneg (a := volume (triA k))]
    have hN_real : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 2) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hN_eq, Nat.cast_mul, hcast]
    have hε_lt : ε < 1 / 32 := by
      dsimp only [ε]
      rw [div_lt_iff₀ hN_rpos, hN_real]
      have hpi : π < 3.15 := Real.pi_lt_d2
      have hn451 : (451 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      nlinarith
    have hquad := quad_small_area_ve_res (hncA k) (hncB k) hε_pos hε_lt hareaA hareaB
    have hq_inj : Function.Injective (qVert k) := by
      have hcomp_inj := (SimpleGraph.isPlanarDrawing_iff.mp (hcells_prop k).1).1
      intro a b hab; exact hcomp_inj (congrArg ν hab)
    have hve_le : vertexEdgeResolution (gridGraph n) p ≤ 2 * Real.sqrt (32 * ε) := by
      rcases hquad with h | h | h | h | h | h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h12 k))
          (hq_inj.ne (hne01 k)) (hq_inj.ne (hne02 k))).trans h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h01 k))
          (hq_inj.ne (hne02 k).symm) (hq_inj.ne (hne12 k).symm)).trans h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h23 k))
          (hq_inj.ne (hne02 k)) (hq_inj.ne (hne03 k))).trans h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h30 k))
          (hq_inj.ne (hne23 k)) (hq_inj.ne (hne02 k).symm)).trans h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h30 k))
          (hq_inj.ne (hne13 k)) (hq_inj.ne (hne01 k).symm)).trans h
      · exact (vertexEdgeResolution_le ((hcells_prop k).2.1 _ _ (h23 k))
          (hq_inj.ne (hne12 k)) (hq_inj.ne (hne13 k))).trans h
    have hbound_C : 2 * Real.sqrt (32 * ε) ≤ 200000 / Real.sqrt (n : ℝ) := by
      rw [le_div_iff₀ hsqn_pos, mul_assoc, ← Real.sqrt_mul (by positivity)]
      have hprod : 32 * ε * (n : ℝ) ≤ 100000 ^ 2 := by
        dsimp only [ε]
        rw [show 32 * (4 * π * (n : ℝ) / (N : ℝ)) * (n : ℝ) =
            (128 * π * (n : ℝ) ^ 2) / (N : ℝ) by ring, div_le_iff₀ hN_rpos, hN_real]
        have hpi : π < 3.15 := Real.pi_lt_d2
        have hn451 : (451 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
        nlinarith
      have hsqrt_le : Real.sqrt (32 * ε * (n : ℝ)) ≤ 100000 :=
        (Real.sqrt_le_left (by norm_num)).mpr hprod
      linarith
    exact hve_le.trans hbound_C

end

end Papers.arxiv_2108_07441
