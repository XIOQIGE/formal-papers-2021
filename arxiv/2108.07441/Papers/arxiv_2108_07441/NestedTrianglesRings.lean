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

public import Papers.arxiv_2108_07441.NestedTrianglesPlanar
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.PlanarOuterTriangle
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import PaperLib.Topology.Path.Arc

/-!
# Topological Nesting of Rings in the Nested Triangles Graph

This module proves that every straight-line planar drawing of `nestedTrianglesGraph k` (`k ≥ 5`)
contains an outer triangle enclosing a strictly nested chain of `(k - 1) / 2` consecutive rings
(`exists_nested_rings`), using a direct `K_{3,3}` non-planarity contradiction.
-/

open scoped UpperHalfPlane Real
open UpperHalfPlane MeasureTheory

namespace Papers.arxiv_2108_07441

public section

/-- For any intermediate ring `0 < j < k - 1` of `nestedTrianglesGraph k`, rings `j - 1` and
`j + 1` CANNOT both lie in `jordanOutside (ringCurve ν j)` (otherwise adding the centroid of
`ringCurve ν j` inside `openTriangle` yields a topological planar drawing of `K_{3,3}`). -/
private theorem not_both_neighbors_jordanOutside_ring {k : ℕ} {ν : Fin k × Fin 3 → ℂ}
    (hE : (nestedTrianglesGraph k).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {j : Fin k} (hj0 : 0 < j.val) (hjk : j.val + 1 < k)
    (hprev : ∀ r : Fin 3, ν (⟨j.val - 1, by omega⟩, r) ∈ TauCeti.jordanOutside (ringCurve ν j))
    (hnext : ∀ r : Fin 3, ν (⟨j.val + 1, hjk⟩, r) ∈ TauCeti.jordanOutside (ringCurve ν j)) :
    False := by
  let G := nestedTrianglesGraph k
  let γ := fun (u v : Fin k × Fin 3) (_ : G.Adj u v) ↦ _root_.Path.segment (ν u) (ν v)
  let jP : Fin k := ⟨j.val - 1, by omega⟩
  let jN : Fin k := ⟨j.val + 1, hjk⟩
  have hcr := ring_cross2D_ne hE j
  have hJ := isJordanCurve_ringCurve hE j
  obtain ⟨hJin, hJfh⟩ := jordanInside_and_filledHull_triangle hcr hJ
  set o : ℂ := (1 / 3 : ℝ) • ν (j, 0) + (1 / 3 : ℝ) • ν (j, 1) + (1 / 3 : ℝ) • ν (j, 2)
  have ho_in : o ∈ TauCeti.jordanInside (ringCurve ν j) := by
    rw [hJin, mem_openTriangle_iff]
    exact ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by dsimp only [o]; module⟩
  -- Every open edge of `G` with at least one endpoint in `{jP, jN}` and neither endpoint equal
  -- (or one endpoint on ring `j`) lies ENTIRELY in `jordanOutside (ringCurve ν j)`!
  have hedge_out : ∀ {u v : Fin k × Fin 3} (huv : G.Adj u v),
      (u.1 = jP ∨ u.1 = jN) → (v.1 = jP ∨ v.1 = jN ∨ v.1 = j) →
      γ u v huv '' Set.Ioo (0 : unitInterval) 1 ⊆ TauCeti.jordanOutside (ringCurve ν j) := by
    intro u v huv hu hv
    have hu_out : ν u ∈ TauCeti.jordanOutside (ringCurve ν j) := by
      rcases hu with h1 | h1
      · rw [show u = (jP, u.2) from Prod.ext h1 rfl]; exact hprev u.2
      · rw [show u = (jN, u.2) from Prod.ext h1 rfl]; exact hnext u.2
    have hdisj : Disjoint (γ u v huv '' Set.Ioo (0 : unitInterval) 1) (ringCurve ν j) := by
      have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
      rw [Set.disjoint_left]
      intro z hz hrc
      have hne_ring : s(u, v) ≠ s((j, 0), (j, 1)) ∧ s(u, v) ≠ s((j, 1), (j, 2)) ∧
          s(u, v) ≠ s((j, 2), (j, 0)) := by
        have hne_uj : u.1 ≠ j := by
          rcases hu with h1 | h1 <;> intro heq <;>
            have := congrArg Fin.val (h1.symm.trans heq) <;> dsimp only [jP, jN] at this <;> omega
        refine ⟨?_, ?_, ?_⟩ <;> intro heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact hne_uj (congrArg Prod.fst h1)
      have hmem_seg : ∀ a b : Fin k × Fin 3, G.Adj a b → s(u, v) ≠ s(a, b) →
          z ∈ segment ℝ (ν a) (ν b) → False := by
        intro a b hab hnes hzseg
        rw [← _root_.Path.range_segment] at hzseg
        rcases hzseg with ⟨t, rfl⟩
        by_cases ht0 : t = 0
        · rw [ht0, _root_.Path.source] at hz; exact hiff.2.2.2.1 huv a hz
        · by_cases ht1 : t = 1
          · rw [ht1, _root_.Path.target] at hz; exact hiff.2.2.2.1 huv b hz
          · have htoo : t ∈ Set.Ioo (0 : unitInterval) 1 := unitInterval_mem_Ioo ht0 ht1
            exact (hiff.2.2.2.2 huv hab hnes).notMem_of_mem_left hz ⟨t, htoo, rfl⟩
      rcases hrc with (h | h) | h
      · exact hmem_seg (j, 0) (j, 1) (ring_adj_01 j) hne_ring.1 h
      · exact hmem_seg (j, 1) (j, 2) (ring_adj_12 j) hne_ring.2.1 h
      · exact hmem_seg (j, 2) (j, 0) (ring_adj_20 j) hne_ring.2.2 h
    have hpre : IsPreconnected (γ u v huv '' Set.Ioo (0 : unitInterval) 1) :=
      (isPreconnected_Ioo.image _ (γ u v huv).continuous.continuousOn)
    rcases hJ.subset_jordanInside_or_jordanOutside hpre hdisj with hin | hout
    · exfalso
      -- Closure of open segment contains `ν u`, which lies in the open set `jordanOutside`!
      have hopen : IsOpen (TauCeti.jordanOutside (ringCurve ν j)) := by
        rw [TauCeti.jordanOutside_def, hJfh]
        exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)).isClosed.isOpen_compl
      have hmem_cl : ν u ∈ closure (γ u v huv '' Set.Ioo (0 : unitInterval) 1) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set δ : ℝ := min (1 / 2) (ε / (2 * (‖ν v - ν u‖ + 1)))
        have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨γ u v huv ⟨δ, hδ0.le, hδ1.le⟩, ⟨⟨δ, hδ0.le, hδ1.le⟩, ⟨hδ0, hδ1⟩, rfl⟩, ?_⟩
        simp only [γ, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.dist_eq]
        have hdiff : ν u - ((1 - δ) • ν u + δ • ν v) = (-δ) • (ν v - ν u) := by module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
        have hδ2 : δ ≤ ε / (2 * (‖ν v - ν u‖ + 1)) := min_le_right _ _
        have hpos : 0 < ‖ν v - ν u‖ + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hδ2 (norm_nonneg (ν v - ν u))
        have hlt : ε / (2 * (‖ν v - ν u‖ + 1)) * ‖ν v - ν u‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        exact hmul.trans_lt hlt
      obtain ⟨z, hz_out, hz_ioo⟩ := mem_closure_iff.mp hmem_cl _ hopen hu_out
      exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left (hin hz_ioo) hz_out
    · exact hout
  -- Build a planar drawing of `K_{3,3}` (`completeBipartiteGraph (Fin 3) (Fin 3)`)!
  -- Left vertices `inl r ↦ ν (j, r)`; Right vertices `inr 0 ↦ ν (jP, 0)`, `inr 1 ↦ ν (jN, 1)`, `inr
  -- 2 ↦ o`.
  let ν' : Fin 3 ⊕ Fin 3 → ℂ
    | Sum.inl r => ν (j, r)
    | Sum.inr ⟨0, _⟩ => ν (jP, 0)
    | Sum.inr ⟨1, _⟩ => ν (jN, 1)
    | Sum.inr ⟨2, _⟩ => o
  have hν'_inj : Function.Injective ν' := by
    have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
    have hnot_o : ∀ v : Fin k × Fin 3, v.1 = j ∨ v.1 = jP ∨ v.1 = jN → ν v ≠ o := by
      intro v hv heq
      rcases hv with h1 | h1 | h1
      · have : ν v ∈ ringCurve ν j := by
          obtain ⟨v1, v2⟩ := v; dsimp only at h1 ⊢; rw [h1]; fin_cases v2
          · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
          · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
          · exact Or.inr (left_mem_segment ℝ _ _)
        exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left (heq ▸ ho_in) this
      · have hvout : ν v ∈ TauCeti.jordanOutside (ringCurve ν j) := by
          rw [show v = (jP, v.2) from Prod.ext h1 rfl]; exact hprev v.2
        exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (heq ▸ ho_in) hvout
      · have hvout : ν v ∈ TauCeti.jordanOutside (ringCurve ν j) := by
          rw [show v = (jN, v.2) from Prod.ext h1 rfl]; exact hnext v.2
        exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (heq ▸ ho_in) hvout
    intro x y hxy
    rcases x with a | a <;> rcases y with b | b
    · congr 1; exact congrArg Prod.snd (hiff.1 hxy)
    · exfalso; fin_cases b
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jP] at this; omega
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jN] at this; omega
      · exact hnot_o (j, a) (Or.inl rfl) hxy
    · exfalso; fin_cases a
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jP] at this; omega
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jN] at this; omega
      · exact hnot_o (j, b) (Or.inl rfl) hxy.symm
    · fin_cases a <;> fin_cases b <;> try rfl
      all_goals exfalso
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jP, jN] at this; omega
      · exact hnot_o (jP, 0) (Or.inr (Or.inl rfl)) hxy
      · have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) (hiff.1 hxy)
        dsimp only [jP, jN] at this; omega
      · exact hnot_o (jN, 1) (Or.inr (Or.inr rfl)) hxy
      · exact hnot_o (jP, 0) (Or.inr (Or.inl rfl)) hxy.symm
      · exact hnot_o (jN, 1) (Or.inr (Or.inr rfl)) hxy.symm
  -- Graph adjacencies in `G` used for the 6 outer paths of `K_{3,3}`:
  have hp0 : G.Adj (jP, 0) (j, 0) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inl ⟨by dsimp [jP]; omega, Or.inl rfl⟩))
  have hp1 : G.Adj (jP, 0) (j, 1) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inl ⟨by dsimp [jP]; omega, Or.inr rfl⟩))
  have hp02 : G.Adj (jP, 0) (jP, 2) :=
    nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, by simp⟩)
  have hp2 : G.Adj (jP, 2) (j, 2) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inl ⟨by dsimp [jP]; omega, Or.inl rfl⟩))
  have hn0 : G.Adj (jN, 1) (j, 0) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inr ⟨by dsimp [jN], Or.inr rfl⟩))
  have hn1 : G.Adj (jN, 1) (j, 1) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inr ⟨by dsimp [jN], Or.inl rfl⟩))
  have hn12 : G.Adj (jN, 1) (jN, 2) :=
    nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, by simp⟩)
  have hn2 : G.Adj (jN, 2) (j, 2) :=
    nestedTrianglesGraph_adj.mpr (Or.inr (Or.inr ⟨by dsimp [jN], Or.inl rfl⟩))
  -- Helper: the 3 inner segments from `o` to `ν (j, r)` lie in `openTriangle = jordanInside`
  -- and are pairwise disjoint on `(0, 1)`.
  have hseg_o_in : ∀ r : Fin 3,
      _root_.Path.segment o (ν (j, r)) '' Set.Ioo (0 : unitInterval) 1 ⊆
        TauCeti.jordanInside (ringCurve ν j) := by
    rintro r z ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    rw [hJin, mem_openTriangle_iff]
    simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, o]
    fin_cases r
    · dsimp only; simp only [Fin.zero_eta]
      exact ⟨(1 - (t : ℝ)) / 3, (1 - (t : ℝ)) / 3, by linarith, by linarith, by linarith,
        by module⟩
    · dsimp only; simp only [Fin.mk_one]
      exact ⟨(1 - (t : ℝ)) / 3 + (t : ℝ), (1 - (t : ℝ)) / 3, by linarith, by linarith,
        by linarith, by module⟩
    · dsimp only; simp only [Fin.reduceFinMk]
      exact ⟨(1 - (t : ℝ)) / 3, (1 - (t : ℝ)) / 3 + (t : ℝ), by linarith, by linarith,
        by linarith, by module⟩
  have hseg_o_inj : ∀ r : Fin 3, Function.Injective (_root_.Path.segment o (ν (j, r))) := by
    intro r s t hst
    have hne : o ≠ ν (j, r) := by
      intro heq
      have : ν (j, r) ∈ ringCurve ν j := by
        fin_cases r
        · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        · exact Or.inr (left_mem_segment ℝ _ _)
      exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left (heq ▸ ho_in) this
    have h1 : (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, r) =
        (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, r) := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using hst
    have h2 : ((s : ℝ) - (t : ℝ)) • (ν (j, r) - o) = 0 := by
      calc ((s : ℝ) - (t : ℝ)) • (ν (j, r) - o)
          = ((1 - (s : ℝ)) • o + (s : ℝ) • ν (j, r)) -
            ((1 - (t : ℝ)) • o + (t : ℝ) • ν (j, r)) := by module
        _ = 0 := sub_eq_zero.mpr h1
    rcases smul_eq_zero.mp h2 with hst' | hdiff
    · exact Subtype.ext (sub_eq_zero.mp hst')
    · exact absurd (sub_eq_zero.mp hdiff).symm hne
  have hseg_o_disj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
      Disjoint (_root_.Path.segment o (ν (j, r₁)) '' Set.Ioo (0 : unitInterval) 1)
        (_root_.Path.segment o (ν (j, r₂)) '' Set.Ioo (0 : unitInterval) 1) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hst⟩
    have hs0' : (0 : ℝ) < (s : ℝ) := hs0
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have hst' : (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, r₂) =
        (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, r₁) := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using hst
    -- Barycentric coordinates in `(ν(j,0), ν(j,1), ν(j,2))` are unique since `cross2D ≠ 0`!
    have huniq : ∀ x₁ y₁ x₂ y₂ : ℝ,
        (1 - x₁ - y₁) • ν (j, 0) + x₁ • ν (j, 1) + y₁ • ν (j, 2) =
        (1 - x₂ - y₂) • ν (j, 0) + x₂ • ν (j, 1) + y₂ • ν (j, 2) → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ heq
      have hd : (x₁ - x₂) • (ν (j, 1) - ν (j, 0)) + (y₁ - y₂) • (ν (j, 2) - ν (j, 0)) = 0 := by
        calc (x₁ - x₂) • (ν (j, 1) - ν (j, 0)) + (y₁ - y₂) • (ν (j, 2) - ν (j, 0))
            = ((1 - x₁ - y₁) • ν (j, 0) + x₁ • ν (j, 1) + y₁ • ν (j, 2)) -
              ((1 - x₂ - y₂) • ν (j, 0) + x₂ • ν (j, 1) + y₂ • ν (j, 2)) := by module
          _ = 0 := sub_eq_zero.mpr heq
      have h1 := congrArg (SimpleGraph.cross2D (ν (j, 1) - ν (j, 0))) hd
      rw [SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add,
        SimpleGraph.cross2D_zero_right] at h1
      have hy : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcr)
      have h2 := congrArg (fun w ↦ SimpleGraph.cross2D w (ν (j, 2) - ν (j, 0))) hd
      rw [SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
        SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero, add_zero,
        SimpleGraph.cross2D_zero_left] at h2
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hcr), hy⟩
    fin_cases r₁ <;> fin_cases r₂ <;> try contradiction
    · have hb := huniq ((1 - (t : ℝ)) / 3 + (t : ℝ)) ((1 - (t : ℝ)) / 3)
        ((1 - (s : ℝ)) / 3) ((1 - (s : ℝ)) / 3) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 1) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 0) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
    · have hb := huniq ((1 - (t : ℝ)) / 3) ((1 - (t : ℝ)) / 3 + (t : ℝ))
        ((1 - (s : ℝ)) / 3) ((1 - (s : ℝ)) / 3) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 2) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 0) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
    · have hb := huniq ((1 - (t : ℝ)) / 3) ((1 - (t : ℝ)) / 3)
        ((1 - (s : ℝ)) / 3 + (s : ℝ)) ((1 - (s : ℝ)) / 3) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 0) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 1) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
    · have hb := huniq ((1 - (t : ℝ)) / 3) ((1 - (t : ℝ)) / 3 + (t : ℝ))
        ((1 - (s : ℝ)) / 3 + (s : ℝ)) ((1 - (s : ℝ)) / 3) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 2) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 1) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
    · have hb := huniq ((1 - (t : ℝ)) / 3) ((1 - (t : ℝ)) / 3)
        ((1 - (s : ℝ)) / 3) ((1 - (s : ℝ)) / 3 + (s : ℝ)) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 0) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 2) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
    · have hb := huniq ((1 - (t : ℝ)) / 3 + (t : ℝ)) ((1 - (t : ℝ)) / 3)
        ((1 - (s : ℝ)) / 3) ((1 - (s : ℝ)) / 3 + (s : ℝ)) (by
          calc _ = (1 - (t : ℝ)) • o + (t : ℝ) • ν (j, 1) := by dsimp only [o]; module
            _ = (1 - (s : ℝ)) • o + (s : ℝ) • ν (j, 2) := hst'
            _ = _ := by dsimp only [o]; module)
      linarith [hb.1, hb.2]
  -- Define the 9 unsymmetrized paths for `K_{3,3}`:
  let pathRightLeft : ∀ (a b : Fin 3), _root_.Path (ν' (Sum.inr a)) (ν' (Sum.inl b))
    | ⟨0, _⟩, ⟨0, _⟩ => γ (jP, 0) (j, 0) hp0
    | ⟨0, _⟩, ⟨1, _⟩ => γ (jP, 0) (j, 1) hp1
    | ⟨0, _⟩, ⟨2, _⟩ => (γ (jP, 0) (jP, 2) hp02).trans (γ (jP, 2) (j, 2) hp2)
    | ⟨1, _⟩, ⟨0, _⟩ => γ (jN, 1) (j, 0) hn0
    | ⟨1, _⟩, ⟨1, _⟩ => γ (jN, 1) (j, 1) hn1
    | ⟨1, _⟩, ⟨2, _⟩ => (γ (jN, 1) (jN, 2) hn12).trans (γ (jN, 2) (j, 2) hn2)
    | ⟨2, _⟩, b => _root_.Path.segment o (ν (j, b))
  let γ' : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → _root_.Path (ν' u) (ν' v) :=
    fun u v huv ↦ match u, v, huv with
    | Sum.inl b, Sum.inr a, _ => (pathRightLeft a b).symm
    | Sum.inr a, Sum.inl b, _ => pathRightLeft a b
    | Sum.inl _, Sum.inl _, h => (by simp at h : False).elim
    | Sum.inr _, Sum.inr _, h => (by simp at h : False).elim
  have hrl_inj : ∀ a b : Fin 3, Function.Injective (pathRightLeft a b) := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact hE.injective_arc hp0
    · exact hE.injective_arc hp1
    · exact hE.injective_trans_of_ne hp02 hp2 (fun h ↦ by
        have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jP] at this; omega)
    · exact hE.injective_arc hn0
    · exact hE.injective_arc hn1
    · exact hE.injective_trans_of_ne hn12 hn2 (fun h ↦ by
        have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jN] at this; omega)
    · exact hseg_o_inj 0
    · exact hseg_o_inj 1
    · exact hseg_o_inj 2
  have hrl_ioo_out : ∀ (a : Fin 3) (ha : a ≠ 2) (b : Fin 3),
      pathRightLeft a b '' Set.Ioo (0 : unitInterval) 1 ⊆
        TauCeti.jordanOutside (ringCurve ν j) := by
    intro a ha b
    fin_cases a <;> fin_cases b <;> try contradiction
    · exact hedge_out hp0 (Or.inl rfl) (Or.inr (Or.inr rfl))
    · exact hedge_out hp1 (Or.inl rfl) (Or.inr (Or.inr rfl))
    · rw [show pathRightLeft 0 2 = (γ (jP, 0) (jP, 2) hp02).trans (γ (jP, 2) (j, 2) hp2) from rfl,
        hE.image_Ioo_trans_of_ne hp02 hp2 (fun h ↦ by
          have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jP] at this; omega)]
      exact Set.union_subset (Set.union_subset (hedge_out hp02 (Or.inl rfl) (Or.inl rfl))
        (Set.singleton_subset_iff.mpr (hprev 2))) (hedge_out hp2 (Or.inl rfl) (Or.inr (Or.inr rfl)))
    · exact hedge_out hn0 (Or.inr rfl) (Or.inr (Or.inr rfl))
    · exact hedge_out hn1 (Or.inr rfl) (Or.inr (Or.inr rfl))
    · rw [show pathRightLeft 1 2 = (γ (jN, 1) (jN, 2) hn12).trans (γ (jN, 2) (j, 2) hn2) from rfl,
        hE.image_Ioo_trans_of_ne hn12 hn2 (fun h ↦ by
          have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jN] at this; omega)]
      exact Set.union_subset (Set.union_subset (hedge_out hn12 (Or.inr rfl) (Or.inr (Or.inl rfl)))
        (Set.singleton_subset_iff.mpr (hnext 2))) (hedge_out hn2 (Or.inr rfl) (Or.inr (Or.inr rfl)))
  have hrl_avoid : ∀ (a b : Fin 3) (w : Fin 3 ⊕ Fin 3),
      ν' w ∉ pathRightLeft a b '' Set.Ioo (0 : unitInterval) 1 := by
    have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
    intro a b w hw
    rcases eq_or_ne a 2 with rfl | ha2
    · -- Path lies in `jordanInside`; only `w = inr 2` (`ν' w = o`) is in `jordanInside`,
      -- and `o` is endpoint `0`, not in `Ioo 0 1`!
      have hwin : ν' w ∈ TauCeti.jordanInside (ringCurve ν j) := hseg_o_in b hw
      rcases w with r | r
      · have : ν (j, r) ∈ ringCurve ν j := by
          fin_cases r
          · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
          · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
          · exact Or.inr (left_mem_segment ℝ _ _)
        exact (TauCeti.disjoint_jordanInside_self _).notMem_of_mem_left hwin this
      · fin_cases r
        · exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hwin (hprev 0)
        · exact (TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hwin (hnext 1)
        · rcases hw with ⟨t, ⟨ht0, _⟩, hto⟩
          have h0 := hseg_o_inj b (hto.trans (_root_.Path.source _).symm)
          exact ht0.ne' h0
    · -- Outer path lies in `jordanOutside`, so `w ≠ inr 2`, hence `ν' w = ν v` for some `v ∈ G`!
      have hw_out := hrl_ioo_out a ha2 b hw
      have hw_graph : ∃ v : Fin k × Fin 3, ν' w = ν v ∧ v ≠ (jP, 2) ∧ v ≠ (jN, 2) := by
        rcases w with r | r
        · refine ⟨(j, r), rfl, ?_, ?_⟩ <;> intro h <;>
            have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h <;> dsimp [jP, jN] at this <;>
            omega
        · fin_cases r
          · refine ⟨(jP, 0), rfl, ?_, ?_⟩
            · intro h; have := congrArg Prod.snd h; simp at this
            · intro h
              have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h
              dsimp [jP, jN] at this; omega
          · refine ⟨(jN, 1), rfl, ?_, ?_⟩
            · intro h
              have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h
              dsimp [jP, jN] at this; omega
            · intro h; have := congrArg Prod.snd h; simp at this
          · exact absurd hw_out
              ((TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left ho_in)
      rcases hw_graph with ⟨v, hvw, hvP2, hvN2⟩
      rw [hvw] at hw
      fin_cases a <;> fin_cases b <;> try contradiction
      · exact hiff.2.2.2.1 hp0 v hw
      · exact hiff.2.2.2.1 hp1 v hw
      · rw [show pathRightLeft 0 2 = (γ (jP, 0) (jP, 2) hp02).trans (γ (jP, 2) (j, 2) hp2) from rfl,
          hE.image_Ioo_trans_of_ne hp02 hp2 (fun h ↦ by
            have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jP] at this; omega)] at hw
        rcases hw with (h1 | h1) | h1
        · exact hiff.2.2.2.1 hp02 v h1
        · exact hvP2 (hiff.1 h1)
        · exact hiff.2.2.2.1 hp2 v h1
      · exact hiff.2.2.2.1 hn0 v hw
      · exact hiff.2.2.2.1 hn1 v hw
      · rw [show pathRightLeft 1 2 = (γ (jN, 1) (jN, 2) hn12).trans (γ (jN, 2) (j, 2) hn2) from rfl,
          hE.image_Ioo_trans_of_ne hn12 hn2 (fun h ↦ by
            have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h; dsimp [jN] at this; omega)] at hw
        rcases hw with (h1 | h1) | h1
        · exact hiff.2.2.2.1 hn12 v h1
        · exact hvN2 (hiff.1 h1)
        · exact hiff.2.2.2.1 hn2 v h1
  have hrl_disj : ∀ a₁ b₁ a₂ b₂ : Fin 3, (a₁, b₁) ≠ (a₂, b₂) →
      Disjoint (pathRightLeft a₁ b₁ '' Set.Ioo (0 : unitInterval) 1)
        (pathRightLeft a₂ b₂ '' Set.Ioo (0 : unitInterval) 1) := by
    have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
    -- Helper: disjointness of two sets formed by single/double edges of `G`.
    have hedge_disj : ∀ {u₁ v₁ u₂ v₂ : Fin k × Fin 3} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (γ u₁ v₁ h₁ '' Set.Ioo (0 : unitInterval) 1)
          (γ u₂ v₂ h₂ '' Set.Ioo (0 : unitInterval) 1) := fun h₁ h₂ hne ↦ hiff.2.2.2.2 h₁ h₂ hne
    have hne_P_N : jP ≠ jN := by intro h; have := congrArg Fin.val h; dsimp [jP, jN] at this; omega
    have hne_P_j : jP ≠ j := by intro h; have := congrArg Fin.val h; dsimp [jP] at this; omega
    have hne_N_j : jN ≠ j := by intro h; have := congrArg Fin.val h; dsimp [jN] at this; omega
    intro a₁ b₁ a₂ b₂ hne
    by_cases ha1 : a₁ = 2
    · subst ha1
      by_cases ha2 : a₂ = 2
      · subst ha2
        exact hseg_o_disj b₁ b₂ (fun h ↦ hne (by rw [h]))
      · exact Disjoint.mono (hseg_o_in b₁) (hrl_ioo_out a₂ ha2 b₂)
          (TauCeti.disjoint_jordanInside_jordanOutside _)
    · by_cases ha2 : a₂ = 2
      · subst ha2
        exact Disjoint.mono (hrl_ioo_out a₁ ha1 b₁) (hseg_o_in b₂)
          (TauCeti.disjoint_jordanInside_jordanOutside _).symm
      · -- Both `a₁, a₂ ∈ {0, 1}`: classify each piece by a predicate `edgeBelongs a b e` and
        -- `midBelongs a b v` uniquely identifying `(a, b)` — zero quadratic case explosion!
        let edgeBelongs (a b : Fin 3) (u v : Fin k × Fin 3) : Prop :=
          (if a = 0 then (u.1 = jP ∨ v.1 = jP) else (u.1 = jN ∨ v.1 = jN)) ∧
          (if b = 2 then ((u.2 = 2 ∨ v.2 = 2) ∧ (u.1 = j → u.2 = 2) ∧ (v.1 = j → v.2 = 2))
           else ((u.1 = j ∧ u.2 = b) ∨ (v.1 = j ∧ v.2 = b)))
        let midBelongs (a b : Fin 3) (w : Fin k × Fin 3) : Prop :=
          b = 2 ∧ w = (if a = 0 then (jP, 2) else (jN, 2))
        have hdecomp : ∀ (a : Fin 3), a ≠ 2 → ∀ (b : Fin 3) (z : ℂ),
            z ∈ pathRightLeft a b '' Set.Ioo (0 : unitInterval) 1 →
            (∃ (u v : Fin k × Fin 3) (huv : G.Adj u v), edgeBelongs a b u v ∧
              z ∈ γ u v huv '' Set.Ioo (0 : unitInterval) 1) ∨
            (∃ w : Fin k × Fin 3, midBelongs a b w ∧ z = ν w) := by
          intro a ha b z hz
          fin_cases a <;> fin_cases b <;> try contradiction
          · left; exact ⟨(jP, 0), (j, 0), hp0, ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, hz⟩
          · left; exact ⟨(jP, 0), (j, 1), hp1, ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, hz⟩
          · change z ∈ ((γ (jP, 0) (jP, 2) hp02).trans (γ (jP, 2) (j, 2) hp2)) ''
              Set.Ioo (0 : unitInterval) 1 at hz
            rw [hE.image_Ioo_trans_of_ne hp02 hp2 (fun h ↦ hne_P_j (congrArg Prod.fst h))] at hz
            rcases hz with (hz1 | hz2) | hz3
            · left; exact ⟨(jP, 0), (jP, 2), hp02,
                ⟨Or.inl rfl, Or.inr rfl, fun h ↦ absurd h hne_P_j, fun h ↦ absurd h hne_P_j⟩, hz1⟩
            · right; exact ⟨(jP, 2), ⟨rfl, rfl⟩, Set.mem_singleton_iff.mp hz2⟩
            · left; exact ⟨(jP, 2), (j, 2), hp2,
                ⟨Or.inl rfl, Or.inl rfl, fun h ↦ absurd h hne_P_j, fun _ ↦ rfl⟩, hz3⟩
          · left; exact ⟨(jN, 1), (j, 0), hn0, ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, hz⟩
          · left; exact ⟨(jN, 1), (j, 1), hn1, ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, hz⟩
          · change z ∈ ((γ (jN, 1) (jN, 2) hn12).trans (γ (jN, 2) (j, 2) hn2)) ''
              Set.Ioo (0 : unitInterval) 1 at hz
            rw [hE.image_Ioo_trans_of_ne hn12 hn2 (fun h ↦ hne_N_j (congrArg Prod.fst h))] at hz
            rcases hz with (hz1 | hz2) | hz3
            · left; exact ⟨(jN, 1), (jN, 2), hn12,
                ⟨Or.inl rfl, Or.inr rfl, fun h ↦ absurd h hne_N_j, fun h ↦ absurd h hne_N_j⟩, hz1⟩
            · right; exact ⟨(jN, 2), ⟨rfl, rfl⟩, Set.mem_singleton_iff.mp hz2⟩
            · left; exact ⟨(jN, 2), (j, 2), hn2,
                ⟨Or.inl rfl, Or.inl rfl, fun h ↦ absurd h hne_N_j, fun _ ↦ rfl⟩, hz3⟩
        have hedge_uniq : ∀ {a₁ b₁ a₂ b₂ : Fin 3} {u₁ v₁ u₂ v₂ : Fin k × Fin 3},
            a₁ ≠ 2 → a₂ ≠ 2 → edgeBelongs a₁ b₁ u₁ v₁ → edgeBelongs a₂ b₂ u₂ v₂ →
            G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) = s(u₂, v₂) → (a₁, b₁) = (a₂, b₂) := by
          intro a₁ b₁ a₂ b₂ u₁ v₁ u₂ v₂ h1a h2a he1 he2 hadj1 _ hsym
          have hno_PN : ∀ {u v : Fin k × Fin 3}, G.Adj u v → ¬ (u.1 = jP ∧ v.1 = jN) := by
            intro u v huv ⟨hu, hv⟩
            have h1 := nestedTrianglesGraph_adj.mp huv
            have hdu : u.1.val = j.val - 1 := by rw [hu]
            have hdv : v.1.val = j.val + 1 := by rw [hv]
            rcases h1 with ⟨heq, _⟩ | ⟨hinc, _⟩ | ⟨hdec, _⟩
            · have := congrArg Fin.val heq; omega
            · omega
            · omega
          have hmem2 : ∀ w : Fin k × Fin 3, (w = u₁ ∨ w = v₁) ↔ (w = u₂ ∨ w = v₂) := by
            intro w
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Iff.rfl
            · exact or_comm
          have ha_eq : a₁ = a₂ := by
            by_contra hne_a
            have ha1_01 : a₁ = 0 ∨ a₁ = 1 := by
              fin_cases a₁
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl h1a
            have ha2_01 : a₂ = 0 ∨ a₂ = 1 := by
              fin_cases a₂
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl h2a
            have hPN : (u₁.1 = jP ∨ v₁.1 = jP) ∧ (u₁.1 = jN ∨ v₁.1 = jN) := by
              rcases ha1_01 with rfl | rfl <;> rcases ha2_01 with rfl | rfl
              · exact absurd rfl hne_a
              · have h1' : u₁.1 = jP ∨ v₁.1 = jP := by
                  have h := he1.1; simp only [↓reduceIte] at h; exact h
                have h2 : u₂.1 = jN ∨ v₂.1 = jN := by
                  have h := he2.1; simp only [Fin.reduceEq, ↓reduceIte] at h; exact h
                refine ⟨h1', ?_⟩
                rcases h2 with h2 | h2
                · rcases (hmem2 u₂).mpr (Or.inl rfl) with h | h
                  · exact Or.inl (h ▸ h2)
                  · exact Or.inr (h ▸ h2)
                · rcases (hmem2 v₂).mpr (Or.inr rfl) with h | h
                  · exact Or.inl (h ▸ h2)
                  · exact Or.inr (h ▸ h2)
              · have h1' : u₁.1 = jN ∨ v₁.1 = jN := by
                  have h := he1.1; simp only [Fin.reduceEq, ↓reduceIte] at h; exact h
                have h2 : u₂.1 = jP ∨ v₂.1 = jP := by
                  have h := he2.1; simp only [↓reduceIte] at h; exact h
                refine ⟨?_, h1'⟩
                rcases h2 with h2 | h2
                · rcases (hmem2 u₂).mpr (Or.inl rfl) with h | h
                  · exact Or.inl (h ▸ h2)
                  · exact Or.inr (h ▸ h2)
                · rcases (hmem2 v₂).mpr (Or.inr rfl) with h | h
                  · exact Or.inl (h ▸ h2)
                  · exact Or.inr (h ▸ h2)
              · exact absurd rfl hne_a
            rcases hPN with ⟨hP | hP, hN | hN⟩
            · exact hne_P_N (hP.symm.trans hN)
            · exact hno_PN hadj1 ⟨hP, hN⟩
            · exact hno_PN hadj1.symm ⟨hP, hN⟩
            · exact hne_P_N (hP.symm.trans hN)
          have hb_eq : b₁ = b₂ := by
            have hnot_both_j : ¬ (u₁.1 = j ∧ v₁.1 = j) := by
              rintro ⟨hu, hv⟩
              have hP_or_N : (u₁.1 = jP ∨ v₁.1 = jP) ∨ (u₁.1 = jN ∨ v₁.1 = jN) := by
                by_cases h0 : a₁ = 0
                · left; have h := he1.1; simp only [h0, ↓reduceIte] at h; exact h
                · right; have h := he1.1; simp only [h0, ↓reduceIte] at h; exact h
              rcases hP_or_N with (h | h) | (h | h)
              · exact hne_P_j (h.symm.trans hu)
              · exact hne_P_j (h.symm.trans hv)
              · exact hne_N_j (h.symm.trans hu)
              · exact hne_N_j (h.symm.trans hv)
            by_cases hb1 : b₁ = 2 <;> by_cases hb2 : b₂ = 2
            · rw [hb1, hb2]
            · exfalso
              have h1 := he1.2; simp only [hb1, ↓reduceIte] at h1
              have h2 := he2.2; simp only [hb2, ↓reduceIte] at h2
              rcases h2 with ⟨hj2, hval⟩ | ⟨hj2, hval⟩
              · rcases (hmem2 u₂).mpr (Or.inl rfl) with h | h
                · rw [h] at hj2 hval; exact hb2 (hval.symm.trans (h1.2.1 hj2))
                · rw [h] at hj2 hval; exact hb2 (hval.symm.trans (h1.2.2 hj2))
              · rcases (hmem2 v₂).mpr (Or.inr rfl) with h | h
                · rw [h] at hj2 hval; exact hb2 (hval.symm.trans (h1.2.1 hj2))
                · rw [h] at hj2 hval; exact hb2 (hval.symm.trans (h1.2.2 hj2))
            · exfalso
              have h1 := he1.2; simp only [hb1, ↓reduceIte] at h1
              have h2 := he2.2; simp only [hb2, ↓reduceIte] at h2
              rcases h1 with ⟨hj1, hval⟩ | ⟨hj1, hval⟩
              · rcases (hmem2 u₁).mp (Or.inl rfl) with h | h
                · rw [h] at hj1 hval; exact hb1 (hval.symm.trans (h2.2.1 hj1))
                · rw [h] at hj1 hval; exact hb1 (hval.symm.trans (h2.2.2 hj1))
              · rcases (hmem2 v₁).mp (Or.inr rfl) with h | h
                · rw [h] at hj1 hval; exact hb1 (hval.symm.trans (h2.2.1 hj1))
                · rw [h] at hj1 hval; exact hb1 (hval.symm.trans (h2.2.2 hj1))
            · have h1 := he1.2; simp only [hb1, ↓reduceIte] at h1
              have h2 := he2.2; simp only [hb2, ↓reduceIte] at h2
              have hw1 : ∃ w : Fin k × Fin 3, (w = u₁ ∨ w = v₁) ∧ w.1 = j ∧ w.2 = b₁ := by
                rcases h1 with ⟨hj, hv⟩ | ⟨hj, hv⟩
                · exact ⟨u₁, Or.inl rfl, hj, hv⟩
                · exact ⟨v₁, Or.inr rfl, hj, hv⟩
              have hw2 : ∃ w : Fin k × Fin 3, (w = u₁ ∨ w = v₁) ∧ w.1 = j ∧ w.2 = b₂ := by
                rcases h2 with ⟨hj, hv⟩ | ⟨hj, hv⟩
                · exact ⟨u₂, (hmem2 u₂).mpr (Or.inl rfl), hj, hv⟩
                · exact ⟨v₂, (hmem2 v₂).mpr (Or.inr rfl), hj, hv⟩
              obtain ⟨w₁, hm1, hj1, hb1'⟩ := hw1
              obtain ⟨w₂, hm2, hj2, hb2'⟩ := hw2
              have heq_w : w₁ = w₂ := by
                rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                · rfl
                · exact absurd ⟨hj1, hj2⟩ hnot_both_j
                · exact absurd ⟨hj2, hj1⟩ hnot_both_j
                · rfl
              rw [← hb1', ← hb2', heq_w]
          exact Prod.ext ha_eq hb_eq
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rcases hdecomp a₁ ha1 b₁ z hz1 with ⟨u₁, v₁, huv1, he1, hz1'⟩ | ⟨w₁, hm1, hz1'⟩ <;>
        rcases hdecomp a₂ ha2 b₂ z hz2 with ⟨u₂, v₂, huv2, he2, hz2'⟩ | ⟨w₂, hm2, hz2'⟩
        · have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := fun hsym ↦
            hne (hedge_uniq ha1 ha2 he1 he2 huv1 huv2 hsym)
          exact Set.disjoint_left.mp (hedge_disj huv1 huv2 hne_s) hz1' hz2'
        · rw [hz2'] at hz1'
          exact hiff.2.2.2.1 huv1 w₂ hz1'
        · rw [hz1'] at hz2'
          exact hiff.2.2.2.1 huv2 w₁ hz2'
        · have hw : w₁ = w₂ := hiff.1 (hz1'.symm.trans hz2')
          rcases hm1 with ⟨rfl, rfl⟩; rcases hm2 with ⟨rfl, rfl⟩
          apply hne; congr 1
          by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
          · rw [h1, h2]
          · simp only [h1, h2, ↓reduceIte] at hw; exact absurd (congrArg Prod.fst hw) hne_P_N
          · simp only [h1, h2, ↓reduceIte] at hw; exact absurd (congrArg Prod.fst hw).symm hne_P_N
          · fin_cases a₁ <;> fin_cases a₂
            all_goals first | rfl | contradiction
  have hsymm_ioo : ∀ {x y : ℂ} (q : _root_.Path x y),
      q.symm '' Set.Ioo (0 : unitInterval) 1 = q '' Set.Ioo (0 : unitInterval) 1 := by
    intro x y q
    ext z
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
      · change (0 : ℝ) < 1 - (t : ℝ); have : (t : ℝ) < 1 := h1; linarith
      · change 1 - (t : ℝ) < 1; have : (0 : ℝ) < (t : ℝ) := h0; linarith
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, by simp [_root_.Path.symm_apply]⟩
      · change (0 : ℝ) < 1 - (t : ℝ); have : (t : ℝ) < 1 := h1; linarith
      · change 1 - (t : ℝ) < 1; have : (0 : ℝ) < (t : ℝ) := h0; linarith
  have hk33_planar : (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar := by
    refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν'_inj γ' ?_ ?_ ?_
    · intro u v huv
      rcases u with b | a <;> rcases v with b' | a'
      · simp at huv
      · exact (_root_.Path.injective_symm_iff _).mpr (hrl_inj a' b)
      · exact hrl_inj a b'
      · simp at huv
    · intro u v huv w
      rcases u with b | a <;> rcases v with b' | a'
      · simp at huv
      · dsimp only [γ']
        rw [hsymm_ioo (pathRightLeft a' b)]
        exact hrl_avoid a' b w
      · exact hrl_avoid a b' w
      · simp at huv
    · intro u v u' v' huv huv' hne
      rcases u with b₁ | a₁ <;> rcases v with b₁' | a₁' <;>
        rcases u' with b₂ | a₂ <;> rcases v' with b₂' | a₂'
      all_goals try (exfalso; simp at huv; done)
      all_goals try (exfalso; simp at huv'; done)
      · dsimp only [γ']
        rw [hsymm_ioo (pathRightLeft a₁' b₁), hsymm_ioo (pathRightLeft a₂' b₂)]
        exact hrl_disj a₁' b₁ a₂' b₂ (fun h ↦ by cases h; exact hne rfl)
      · dsimp only [γ']
        rw [hsymm_ioo (pathRightLeft a₁' b₁)]
        exact hrl_disj a₁' b₁ a₂ b₂' (fun h ↦ by cases h; exact hne Sym2.eq_swap)
      · dsimp only [γ']
        rw [hsymm_ioo (pathRightLeft a₂' b₂)]
        exact hrl_disj a₁ b₁' a₂' b₂ (fun h ↦ by cases h; exact hne Sym2.eq_swap)
      · exact hrl_disj a₁ b₁' a₂ b₂' (fun h ↦ by cases h; exact hne rfl)
  exact SimpleGraph.not_isTopologicallyPlanar_completeBipartiteGraph_fin3 hk33_planar

/-- Every Euclidean straight-line planar drawing of `nestedTrianglesGraph k` (`k ≥ 5`) contains an
outer triangle `(a₀, b₀, c₀)` and a strictly nested chain of `m = (k - 1) / 2` consecutive rings
`r 0, …, r (m -
  1)` inside it (`filledHull (ringCurve ν (r t)) ⊆ jordanInside (ringCurve ν (r (t+1)))`). -/
theorem exists_nested_rings {k : ℕ} (hk : 5 ≤ k) {ν : Fin k × Fin 3 → ℂ}
    (hE : (nestedTrianglesGraph k).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) :
    ∃ (a₀ b₀ c₀ : Fin k × Fin 3) (r : Fin ((k - 1) / 2) → Fin k),
      (nestedTrianglesGraph k).Adj a₀ b₀ ∧ (nestedTrianglesGraph k).Adj b₀ c₀ ∧
      (nestedTrianglesGraph k).Adj c₀ a₀ ∧
      SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) ≠ 0 ∧
      (∀ v, ν v ∈ convexHull ℝ ({ν a₀, ν b₀, ν c₀} : Set ℂ)) ∧
      Function.Injective r ∧
      (∀ t : ℕ, (ht : t + 1 < (k - 1) / 2) →
        TauCeti.filledHull (ringCurve ν (r ⟨t, by omega⟩)) ⊆
          TauCeti.jordanInside (ringCurve ν (r ⟨t + 1, ht⟩))) := by
  have hmax := isMaximalPlanarGraph_nestedTrianglesGraph k (by omega)
  obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hcr₀, hencl₀⟩ :=
    exists_outer_triangle_of_maximal_planar_eucl hmax hE
  -- Vertex `a₀ = (i₀, r₀)` is an extreme vertex of `K₀ := convexHull {ν a₀, ν b₀, ν c₀}`,
  -- so for every ring `j ≠ i₀`, `ν a₀ ∈ jordanOutside (ringCurve ν j)`!
  set i₀ : Fin k := a₀.1
  have ha0_out : ∀ j : Fin k, j ≠ i₀ → ν a₀ ∈ TauCeti.jordanOutside (ringCurve ν j) := by
    intro j hj
    have hJ := isJordanCurve_ringCurve hE j
    obtain ⟨hJin, hJfh⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE j) hJ
    rw [TauCeti.mem_jordanOutside_iff, hJfh]
    intro hmem
    -- If `ν a₀ ∈ convexHull {ν(j,0), ν(j,1), ν(j,2)}`, since `ν a₀` is not one of the 3 vertices
    -- and every point of `K₀` lies on the same side of each edge at `ν a₀`, `ν a₀` must be a
    -- vertex of the triangle `{ν(j,0), ν(j,1), ν(j,2)}`, contradicting `j ≠ i₀`!
    rw [mem_convexHull_triple_iff] at hmem
    rcases hmem with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hcomb⟩
    -- Use barycentric coordinates `s₁, s₂` in `K₀ = convexHull {ν a₀, ν b₀, ν c₀}`:
    -- `s₁(ν a₀) + s₂(ν a₀) = 0`, while every `z ∈ K₀` has `s₁(z) + s₂(z) ≥ 0` and equals `0`
    -- ONLY at `z = ν a₀`!
    have hK0_sum : ∀ v : Fin k × Fin 3, v ≠ a₀ →
        0 < SimpleGraph.cross2D (ν v - ν a₀) (ν c₀ - ν a₀) /
              SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) +
            SimpleGraph.cross2D (ν b₀ - ν a₀) (ν v - ν a₀) /
              SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) := by
      intro v hv
      have hmv := hencl₀ v
      rw [mem_convexHull_triple_iff] at hmv
      rcases hmv with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hucomb⟩
      have hdiff : ν v - ν a₀ = u₁ • (ν b₀ - ν a₀) + u₂ • (ν c₀ - ν a₀) := by
        calc ν v - ν a₀ = (u₀ • ν a₀ + u₁ • ν b₀ + u₂ • ν c₀) - (u₀ + u₁ + u₂) • ν a₀ := by
              rw [← hucomb, husum, one_smul]
          _ = u₁ • (ν b₀ - ν a₀) + u₂ • (ν c₀ - ν a₀) := by module
      have h1 : SimpleGraph.cross2D (ν v - ν a₀) (ν c₀ - ν a₀) /
          SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) = u₁ := by
        rw [hdiff, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
          SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero, add_zero,
          mul_div_cancel_right₀ _ hcr₀]
      have h2 : SimpleGraph.cross2D (ν b₀ - ν a₀) (ν v - ν a₀) /
          SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) = u₂ := by
        rw [hdiff, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
          SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add,
          mul_div_cancel_right₀ _ hcr₀]
      rw [h1, h2]
      by_contra hle; push Not at hle
      have hu10 : u₁ = 0 := by linarith
      have hu20 : u₂ = 0 := by linarith
      have hu01 : u₀ = 1 := by linarith
      rw [hu01, hu10, hu20] at hucomb
      simp only [one_smul, zero_smul, add_zero] at hucomb
      exact hv ((SimpleGraph.isPlanarDrawing_iff.mp hE).1 hucomb.symm)
    let f : ℂ → ℝ := fun z ↦
      SimpleGraph.cross2D (z - ν a₀) (ν c₀ - ν a₀) /
        SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀) +
      SimpleGraph.cross2D (ν b₀ - ν a₀) (z - ν a₀) /
        SimpleGraph.cross2D (ν b₀ - ν a₀) (ν c₀ - ν a₀)
    have hf_a0 : f (ν a₀) = 0 := by simp [f]
    have hf_aff : f (w₀ • ν (j, 0) + w₁ • ν (j, 1) + w₂ • ν (j, 2)) =
        w₀ * f (ν (j, 0)) + w₁ * f (ν (j, 1)) + w₂ * f (ν (j, 2)) := by
      have hd : w₀ • ν (j, 0) + w₁ • ν (j, 1) + w₂ • ν (j, 2) - ν a₀ =
          w₀ • (ν (j, 0) - ν a₀) + w₁ • (ν (j, 1) - ν a₀) + w₂ • (ν (j, 2) - ν a₀) := by
        calc w₀ • ν (j, 0) + w₁ • ν (j, 1) + w₂ • ν (j, 2) - ν a₀
            = w₀ • ν (j, 0) + w₁ • ν (j, 1) + w₂ • ν (j, 2) - (w₀ + w₁ + w₂) • ν a₀ := by
              rw [hwsum, one_smul]
          _ = _ := by module
      dsimp only [f]
      rw [hd, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_add_left,
        SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_smul_left,
        SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_add_right,
        SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
        SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right]
      ring
    have hpos0 : 0 < f (ν (j, 0)) := hK0_sum (j, 0) (fun h ↦ hj (congrArg Prod.fst h))
    have hpos1 : 0 < f (ν (j, 1)) := hK0_sum (j, 1) (fun h ↦ hj (congrArg Prod.fst h))
    have hpos2 : 0 < f (ν (j, 2)) := hK0_sum (j, 2) (fun h ↦ hj (congrArg Prod.fst h))
    rw [hcomb, hf_a0] at hf_aff
    set mf : ℝ := min (f (ν (j, 0))) (min (f (ν (j, 1))) (f (ν (j, 2))))
    have hmf_pos : 0 < mf := lt_min hpos0 (lt_min hpos1 hpos2)
    have hge0 : mf ≤ f (ν (j, 0)) := min_le_left _ _
    have hge1 : mf ≤ f (ν (j, 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hge2 : mf ≤ f (ν (j, 2)) := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith
  -- Connectivity of `L_j = {v | v.1 < j}` and `R_j = {v | j < v.1}` in `ℂ \ ringCurve ν j`:
  -- Any two vertices adjacent in `G` and both not on ring `j` lie on the SAME side of `ringCurve ν
  -- j`!
  have hsame_side : ∀ {j : Fin k} {u v : Fin k × Fin 3},
      (nestedTrianglesGraph k).Adj u v → u.1 ≠ j → v.1 ≠ j →
      (ν u ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
        ν v ∈ TauCeti.jordanOutside (ringCurve ν j)) := by
    intro j u v huv huj hvj
    have hJ := isJordanCurve_ringCurve hE j
    have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
    have hdisj : Disjoint (segment ℝ (ν u) (ν v)) (ringCurve ν j) := by
      rw [Set.disjoint_left]
      intro z hz hrc
      rw [← _root_.Path.range_segment] at hz
      rcases hz with ⟨t, rfl⟩
      have hnot_ring_vtx : ∀ x : Fin k × Fin 3, x.1 ≠ j → ν x ∉ ringCurve ν j := by
        intro x hxj hx
        have hm : ∀ a b : Fin k × Fin 3, (nestedTrianglesGraph k).Adj a b → a.1 = j → b.1 = j →
            ν x ∉ segment ℝ (ν a) (ν b) := by
          intro a b hab haj hbj hxs
          rw [← _root_.Path.range_segment] at hxs
          rcases hxs with ⟨s, hs⟩
          by_cases hs0 : s = 0
          · rw [hs0, _root_.Path.source] at hs
            exact hxj ((congrArg Prod.fst (hiff.1 hs)).symm.trans haj)
          · by_cases hs1 : s = 1
            · rw [hs1, _root_.Path.target] at hs
              exact hxj ((congrArg Prod.fst (hiff.1 hs)).symm.trans hbj)
            · exact hiff.2.2.2.1 hab x ⟨s, unitInterval_mem_Ioo hs0 hs1, hs⟩
        rcases hx with (h | h) | h
        · exact hm (j, 0) (j, 1) (ring_adj_01 j) rfl rfl h
        · exact hm (j, 1) (j, 2) (ring_adj_12 j) rfl rfl h
        · exact hm (j, 2) (j, 0) (ring_adj_20 j) rfl rfl h
      by_cases ht0 : t = 0
      · rw [ht0, _root_.Path.source] at hrc; exact hnot_ring_vtx u huj hrc
      · by_cases ht1 : t = 1
        · rw [ht1, _root_.Path.target] at hrc; exact hnot_ring_vtx v hvj hrc
        · have htoo : t ∈ Set.Ioo (0 : unitInterval) 1 := unitInterval_mem_Ioo ht0 ht1
          have hm : ∀ a b : Fin k × Fin 3, (nestedTrianglesGraph k).Adj a b → a.1 = j → b.1 = j →
              _root_.Path.segment (ν u) (ν v) t ∉ segment ℝ (ν a) (ν b) := by
            intro a b hab haj hbj hts
            rw [← _root_.Path.range_segment] at hts
            rcases hts with ⟨s, hs⟩
            by_cases hs0 : s = 0
            · rw [hs0, _root_.Path.source] at hs; exact hiff.2.2.2.1 huv a ⟨t, htoo, hs.symm⟩
            · by_cases hs1 : s = 1
              · rw [hs1, _root_.Path.target] at hs; exact hiff.2.2.2.1 huv b ⟨t, htoo, hs.symm⟩
              · have hne : s(u, v) ≠ s(a, b) := by
                  intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact huj ((congrArg Prod.fst h1).trans haj)
                  · exact huj ((congrArg Prod.fst h1).trans hbj)
                exact (hiff.2.2.2.2 huv hab hne).notMem_of_mem_left ⟨t, htoo, rfl⟩
                  ⟨s, unitInterval_mem_Ioo hs0 hs1, hs⟩
          rcases hrc with (h | h) | h
          · exact hm (j, 0) (j, 1) (ring_adj_01 j) rfl rfl h
          · exact hm (j, 1) (j, 2) (ring_adj_12 j) rfl rfl h
          · exact hm (j, 2) (j, 0) (ring_adj_20 j) rfl rfl h
    rcases hJ.subset_jordanInside_or_jordanOutside (convex_segment (ν u) (ν v)).isPreconnected
        hdisj with hin | hout
    · constructor <;> intro h
      · exact absurd h ((TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (hin (left_mem_segment ℝ _ _)))
      · exact absurd h ((TauCeti.disjoint_jordanInside_jordanOutside _).notMem_of_mem_left
          (hin (right_mem_segment ℝ _ _)))
    · exact ⟨fun _ ↦ hout (right_mem_segment ℝ _ _), fun _ ↦ hout (left_mem_segment ℝ _ _)⟩
  -- Propagate along rings `< j` and along rings `> j`!
  have hsame_ring : ∀ {j i : Fin k} (_ : i ≠ j) (r₁ r₂ : Fin 3),
      ν (i, r₁) ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
        ν (i, r₂) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
    intro j i hij r₁ r₂
    rcases eq_or_ne r₁ r₂ with rfl | hne
    · rfl
    · exact hsame_side (nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, hne⟩)) hij hij
  have hstep_below : ∀ {j : Fin k} {i₁ i₂ : Fin k} (hi₁ : i₁.val < j.val) (hi₂ : i₂.val < j.val),
      ν (i₁, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
        ν (i₂, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
    intro j
    have hdown : ∀ (n : ℕ) (hn : n < j.val),
        ν (⟨n, by omega⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
          ν (⟨0, by omega⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hadj : (nestedTrianglesGraph k).Adj (⟨m, by omega⟩, 0) (⟨m + 1, by omega⟩, 0) :=
          nestedTrianglesGraph_adj.mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        exact (hsame_side hadj (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)).symm.trans (ih (by omega))
    intro i₁ i₂ hi₁ hi₂
    exact (hdown i₁.val hi₁).trans (hdown i₂.val hi₂).symm
  have hstep_above : ∀ {j : Fin k} {i₁ i₂ : Fin k} (hi₁ : j.val < i₁.val) (hi₂ : j.val < i₂.val),
      ν (i₁, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
        ν (i₂, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
    intro j
    have hup : ∀ (d : ℕ) (hd : j.val + 1 + d < k),
        ν (⟨j.val + 1 + d, hd⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) ↔
          ν (⟨j.val + 1, by omega⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hadj : (nestedTrianglesGraph k).Adj (⟨j.val + 1 + m, by omega⟩, 0)
            (⟨j.val + 1 + (m + 1), hm⟩, 0) :=
          nestedTrianglesGraph_adj.mpr (Or.inr (Or.inl ⟨by simp; omega, Or.inl rfl⟩))
        exact (hsame_side hadj (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by intro h; have := congrArg Fin.val h; simp at this; omega)).symm.trans (ih (by omega))
    intro i₁ i₂ hi₁ hi₂
    have h1 : i₁ = ⟨j.val + 1 + (i₁.val - (j.val + 1)), by omega⟩ := Fin.ext (by simp; omega)
    have h2 : i₂ = ⟨j.val + 1 + (i₂.val - (j.val + 1)), by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, h2]
    exact (hup (i₁.val - (j.val + 1)) (by omega)).trans (hup (i₂.val - (j.val + 1)) (by omega)).symm
  -- Helper: if all 3 vertices of ring `i` (`i ≠ j`) lie in `jordanInside (ringCurve ν j)`,
  -- then `filledHull (ringCurve ν i) ⊆ jordanInside (ringCurve ν j)`.
  have hfill_in : ∀ {i j : Fin k},
      (∀ r : Fin 3, ν (i, r) ∈ TauCeti.jordanInside (ringCurve ν j)) →
      TauCeti.filledHull (ringCurve ν i) ⊆ TauCeti.jordanInside (ringCurve ν j) := by
    intro i j hin
    have hJi := isJordanCurve_ringCurve hE i
    have hJj := isJordanCurve_ringCurve hE j
    obtain ⟨_, hfi⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE i) hJi
    obtain ⟨hjj, _⟩ := jordanInside_and_filledHull_triangle (ring_cross2D_ne hE j) hJj
    rw [hfi, hjj]
    rw [hjj] at hin
    exact convexHull_min (by
      rintro z (rfl | rfl | rfl)
      · exact hin 0
      · exact hin 1
      · exact hin 2) (convex_openTriangle _ _ _)
  -- Split into `i₀.val ≥ (k - 1) / 2` (chain `0, 1, ..., m - 1`) vs `i₀.val < (k - 1) / 2`
  -- (chain `k - 1, k - 2, ..., k - m`)!
  set m : ℕ := (k - 1) / 2
  by_cases hhalf : m ≤ i₀.val
  · let r : Fin m → Fin k := fun t ↦ ⟨t.val, by omega⟩
    refine ⟨a₀, b₀, c₀, r, hab₀, hbc₀, hca₀, hcr₀, hencl₀,
      fun t₁ t₂ h ↦ Fin.ext (by simpa [r] using congrArg Fin.val h), fun t ht ↦ ?_⟩
    apply hfill_in
    intro s
    -- Show `ν (r t, s) ∉ jordanOutside (ringCurve ν (r (t+1)))` and `∉ ringCurve ν (r (t+1))`!
    set j : Fin k := r ⟨t + 1, ht⟩
    have hj0 : 0 < j.val := by dsimp [j, r]; omega
    have hjk : j.val + 1 < k := by dsimp [j, r]; omega
    have hji0 : j.val < i₀.val := by dsimp [j, r]; omega
    -- `a₀` lies in `jordanOutside (ringCurve ν j)`, so EVERY ring `> j` lies in `jordanOutside`!
    have ha0_j := ha0_out j (Fin.ne_of_lt hji0)
    have hi0_0_out : ν (i₀, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) :=
      (hsame_ring (Fin.ne_of_gt hji0) a₀.2 0).mp ha0_j
    have hnext_out : ∀ q : Fin 3,
        ν (⟨j.val + 1, hjk⟩, q) ∈ TauCeti.jordanOutside (ringCurve ν j) := fun q ↦
      (hsame_ring (by intro h; have := congrArg Fin.val h; simp at this) 0 q).mp
        ((hstep_above (by simp : j.val < j.val + 1) hji0).mpr hi0_0_out)
    have hnot_out : ν (r ⟨t, by omega⟩, s) ∉ TauCeti.jordanOutside (ringCurve ν j) := by
      intro hout
      have hprev_out : ∀ q : Fin 3,
          ν (⟨j.val - 1, by omega⟩, q) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
        intro q
        have h0 : ν (r ⟨t, by omega⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) :=
          (hsame_ring (by intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega) s 0).mp
            hout
        have heq : (⟨j.val - 1, by omega⟩ : Fin k) = r ⟨t, by omega⟩ :=
          Fin.ext (by dsimp [j, r])
        rw [heq]
        exact (hsame_ring (by intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega)
          0 q).mp h0
      exact not_both_neighbors_jordanOutside_ring hE hj0 hjk hprev_out hnext_out
    have hnot_on : ν (r ⟨t, by omega⟩, s) ∉ ringCurve ν j := by
      have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
      intro hrc
      have hm : ∀ a b : Fin k × Fin 3, (nestedTrianglesGraph k).Adj a b → a.1 = j → b.1 = j →
          ν (r ⟨t, by omega⟩, s) ∉ segment ℝ (ν a) (ν b) := by
        intro a b hab haj hbj hseg
        rw [← _root_.Path.range_segment] at hseg
        rcases hseg with ⟨u, hu⟩
        have hne : r ⟨t, by omega⟩ ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega
        by_cases hu0 : u = 0
        · rw [hu0, _root_.Path.source] at hu
          exact hne ((congrArg Prod.fst (hiff.1 hu)).symm.trans haj)
        · by_cases hu1 : u = 1
          · rw [hu1, _root_.Path.target] at hu
            exact hne ((congrArg Prod.fst (hiff.1 hu)).symm.trans hbj)
          · exact hiff.2.2.2.1 hab (r ⟨t, by omega⟩, s) ⟨u, unitInterval_mem_Ioo hu0 hu1, hu⟩
      rcases hrc with (h | h) | h
      · exact hm (j, 0) (j, 1) (ring_adj_01 j) rfl rfl h
      · exact hm (j, 1) (j, 2) (ring_adj_12 j) rfl rfl h
      · exact hm (j, 2) (j, 0) (ring_adj_20 j) rfl rfl h
    have hmem_compl : ν (r ⟨t, by omega⟩, s) ∈ (ringCurve ν j)ᶜ := hnot_on
    rw [← TauCeti.jordanInside_union_jordanOutside] at hmem_compl
    exact hmem_compl.resolve_right hnot_out
  · -- Symmetric case `i₀.val < m`: take descending rings `k - 1, k - 2, ..., k - m`!
    let r : Fin m → Fin k := fun t ↦ ⟨k - 1 - t.val, by omega⟩
    refine ⟨a₀, b₀, c₀, r, hab₀, hbc₀, hca₀, hcr₀, hencl₀,
      fun t₁ t₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [r] at this; omega),
      fun t ht ↦ ?_⟩
    apply hfill_in
    intro s
    set j : Fin k := r ⟨t + 1, ht⟩
    have hj0 : 0 < j.val := by dsimp [j, r]; omega
    have hjk : j.val + 1 < k := by dsimp [j, r]; omega
    have hi0j : i₀.val < j.val := by dsimp [j, r]; omega
    have ha0_j := ha0_out j (Fin.ne_of_gt hi0j)
    have hi0_0_out : ν (i₀, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) :=
      (hsame_ring (Fin.ne_of_lt hi0j) a₀.2 0).mp ha0_j
    have hprev_out : ∀ q : Fin 3,
        ν (⟨j.val - 1, by omega⟩, q) ∈ TauCeti.jordanOutside (ringCurve ν j) := fun q ↦
      (hsame_ring (by intro h; have := congrArg Fin.val h; simp at this; omega) 0 q).mp
        ((hstep_below (by simp; omega : j.val - 1 < j.val) hi0j).mpr hi0_0_out)
    have hnot_out : ν (r ⟨t, by omega⟩, s) ∉ TauCeti.jordanOutside (ringCurve ν j) := by
      intro hout
      have hnext_out : ∀ q : Fin 3,
          ν (⟨j.val + 1, hjk⟩, q) ∈ TauCeti.jordanOutside (ringCurve ν j) := by
        intro q
        have h0 : ν (r ⟨t, by omega⟩, 0) ∈ TauCeti.jordanOutside (ringCurve ν j) :=
          (hsame_ring (by intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega) s 0).mp
            hout
        have heq : (⟨j.val + 1, hjk⟩ : Fin k) = r ⟨t, by omega⟩ :=
          Fin.ext (by dsimp [j, r]; omega)
        rw [heq]
        exact (hsame_ring (by intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega)
          0 q).mp h0
      exact not_both_neighbors_jordanOutside_ring hE hj0 hjk hprev_out hnext_out
    have hnot_on : ν (r ⟨t, by omega⟩, s) ∉ ringCurve ν j := by
      have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
      intro hrc
      have hm : ∀ a b : Fin k × Fin 3, (nestedTrianglesGraph k).Adj a b → a.1 = j → b.1 = j →
          ν (r ⟨t, by omega⟩, s) ∉ segment ℝ (ν a) (ν b) := by
        intro a b hab haj hbj hseg
        rw [← _root_.Path.range_segment] at hseg
        rcases hseg with ⟨u, hu⟩
        have hne : r ⟨t, by omega⟩ ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp [j, r] at this; omega
        by_cases hu0 : u = 0
        · rw [hu0, _root_.Path.source] at hu
          exact hne ((congrArg Prod.fst (hiff.1 hu)).symm.trans haj)
        · by_cases hu1 : u = 1
          · rw [hu1, _root_.Path.target] at hu
            exact hne ((congrArg Prod.fst (hiff.1 hu)).symm.trans hbj)
          · exact hiff.2.2.2.1 hab (r ⟨t, by omega⟩, s) ⟨u, unitInterval_mem_Ioo hu0 hu1, hu⟩
      rcases hrc with (h | h) | h
      · exact hm (j, 0) (j, 1) (ring_adj_01 j) rfl rfl h
      · exact hm (j, 1) (j, 2) (ring_adj_12 j) rfl rfl h
      · exact hm (j, 2) (j, 0) (ring_adj_20 j) rfl rfl h
    have hmem_compl : ν (r ⟨t, by omega⟩, s) ∈ (ringCurve ν j)ᶜ := hnot_on
    rw [← TauCeti.jordanInside_union_jordanOutside] at hmem_compl
    exact hmem_compl.resolve_right hnot_out


end

end Papers.arxiv_2108_07441
