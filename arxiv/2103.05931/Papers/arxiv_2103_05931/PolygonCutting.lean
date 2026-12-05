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

public import Papers.arxiv_2103_05931.StarTraps
public import Papers.arxiv_2103_05931.BoseCutting

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Local Star Connectivity, Simple-Polygon Tree Theorem, and `TrapTreeRegion` Construction

This module completes the bridge between the concrete vertical decomposition (`VerticalDecomp.lean`,
`TrapGraph.lean`, `StarTraps.lean`) and the abstract trapezoid-tree cutting and funnel engine
(`TrapTree.lean`, `TrapTreeFunnel.lean`, `BoseCutting.lean`):

1. **Local star diameter `≤ 2` (`starTraps_diam_le_two`, `isPreconnected_starTraps`)**.
2. **Simple-polygon tree theorem (`SimplePolygonDomain.isTree_trapGraph`)** via simple-connectedness
   (`TauCeti.IsJordanDomain`) and crosscut separation
   (`Path.IsCrosscut.not_isPreconnected_sdiff_range`).
3. **Clean tree subregions (`PolygonalDomain.IsCleanTreeSubregion`, `toTrapTreeRegion`)**.
-/

public section

namespace Papers.arxiv_2103_05931

/-! ### 2. Local Star Diameter `≤ 2` -/

section StarDiameterTwo

/-- Helper: if an edge `e` avoids `Metric.ball z r` and `edgeY e x₀ < z.im` at `x₀` with
`|x₀ - z.re| < r`, then `edgeY e z.re < z.im` (provided `[x₀, z.re]` or `[z.re, x₀]` lies in
`[edgeXMin e, edgeXMax e]`). -/
private lemma edgeY_lt_of_disjoint_ball (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {e : P.VertIdx} {z : ℂ} {r x₀ : ℝ}
    (hdisj : Disjoint (Metric.ball z r) (P.edgeSet e))
    (hx₀_dist : |x₀ - z.re| < r)
    (hIcc : Set.uIcc x₀ z.re ⊆ Set.Icc (P.edgeXMin e) (P.edgeXMax e))
    (hlt : P.edgeY e x₀ < z.im) : P.edgeY e z.re < z.im := by
  by_contra hge; push Not at hge
  have hmem : z.im ∈ Set.Icc (P.edgeY e x₀) (P.edgeY e z.re) := ⟨hlt.le, hge⟩
  obtain ⟨x', hx', hy'⟩ := intermediate_value_uIcc (P.continuous_edgeY e).continuousOn
    (Set.Icc_subset_uIcc hmem)
  let w : ℂ := ⟨x', z.im⟩
  have hw_edge : w ∈ P.edgeSet e :=
    (P.mem_edgeSet_iff_eq_edgeY hgen e w).mpr ⟨hIcc hx', hy'.symm⟩
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (w - z) = (x' - z.re) ^ 2 := by
      simp [Complex.normSq_apply, w]; ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    rcases le_total x₀ z.re with hle | hle
    · rw [Set.uIcc_of_le hle] at hx'
      rw [abs_of_nonpos (by linarith [hx'.2])]
      rw [abs_of_nonpos (by linarith)] at hx₀_dist
      linarith [hx'.1]
    · rw [Set.uIcc_of_ge hle] at hx'
      rw [abs_of_nonneg (by linarith [hx'.1])]
      rw [abs_of_nonneg (by linarith)] at hx₀_dist
      linarith [hx'.2]
  exact Set.disjoint_left.mp hdisj hw_ball hw_edge

/-- Symmetric version of `edgeY_lt_of_disjoint_ball` for `z.im < edgeY e z.re`. -/
private lemma lt_edgeY_of_disjoint_ball (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {e : P.VertIdx} {z : ℂ} {r x₀ : ℝ}
    (hdisj : Disjoint (Metric.ball z r) (P.edgeSet e))
    (hx₀_dist : |x₀ - z.re| < r)
    (hIcc : Set.uIcc x₀ z.re ⊆ Set.Icc (P.edgeXMin e) (P.edgeXMax e))
    (hlt : z.im < P.edgeY e x₀) : z.im < P.edgeY e z.re := by
  by_contra hge; push Not at hge
  have hmem : z.im ∈ Set.Icc (P.edgeY e z.re) (P.edgeY e x₀) := ⟨hge, hlt.le⟩
  obtain ⟨x', hx', hy'⟩ := intermediate_value_uIcc (P.continuous_edgeY e).continuousOn
    (by rw [Set.uIcc_comm]; exact Set.Icc_subset_uIcc hmem)
  let w : ℂ := ⟨x', z.im⟩
  have hw_edge : w ∈ P.edgeSet e :=
    (P.mem_edgeSet_iff_eq_edgeY hgen e w).mpr ⟨hIcc hx', hy'.symm⟩
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def]
    have hsq : Complex.normSq (w - z) = (x' - z.re) ^ 2 := by
      simp [Complex.normSq_apply, w]; ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    rcases le_total x₀ z.re with hle | hle
    · rw [Set.uIcc_of_le hle] at hx'
      rw [abs_of_nonpos (by linarith [hx'.2])]
      rw [abs_of_nonpos (by linarith)] at hx₀_dist
      linarith [hx'.1]
    · rw [Set.uIcc_of_ge hle] at hx'
      rw [abs_of_nonneg (by linarith [hx'.1])]
      rw [abs_of_nonneg (by linarith)] at hx₀_dist
      linarith [hx'.2]
  exact Set.disjoint_left.mp hdisj hw_ball hw_edge

/-- **Lemma 2 (`starTraps_same_slab_common_nbr`)**: If two distinct active trapezoids `τ₁, τ₂` in
the same slab `s` both contain `z` in their closures, then there is an active trapezoid `σ` in an
adjacent slab containing `z` and adjacent to both `τ₁` and `τ₂`. -/
private lemma edgeY_slabEdge_mono_same_slab {P : PolygonalDomain} (hgen : P.HasGenericVertices)
    {s₁ s₂ : Fin P.numSlabs} (hs : s₁ = s₂)
    {i : Fin (P.slabEdges s₁).card} {j : Fin (P.slabEdges s₂).card} (hij : i.1 ≤ j.1)
    {x : ℝ} (hL : P.slabLeft s₁ ≤ x) (hR : x ≤ P.slabRight s₁) :
    P.edgeY (P.slabEdge hgen s₁ i) x ≤ P.edgeY (P.slabEdge hgen s₂ j) x := by
  subst hs
  exact P.slabEdge_mono_Icc hgen s₁ (Fin.le_def.mpr hij) hL hR

private lemma edgeY_slabEdge_strictMono_same_slab {P : PolygonalDomain}
    (hgen : P.HasGenericVertices) {s₁ s₂ : Fin P.numSlabs} (hs : s₁ = s₂)
    {i : Fin (P.slabEdges s₁).card} {j : Fin (P.slabEdges s₂).card} (hij : i.1 < j.1) :
    P.edgeY (P.slabEdge hgen s₁ i) (P.slabMid s₁) <
      P.edgeY (P.slabEdge hgen s₂ j) (P.slabMid s₁) := by
  subst hs
  exact P.slabEdge_strictMono_mid hgen s₁ (Fin.mk_lt_mk.mpr hij)

private lemma starTraps_same_slab_common_nbr (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen} (hs : τ₁.1.1 = τ₂.1.1) (hlt : τ₁.1.2.1 < τ₂.1.2.1)
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂) :
    ∃ σ : P.ActiveTrap hgen, z ∈ P.closedTrap hgen σ ∧
      (P.trapGraph hgen).Adj τ₁ σ ∧ (P.trapGraph hgen).Adj σ τ₂ := by
  have hz₁' := (P.mem_closedTrap_iff hgen τ₁ z).mp hz₁
  have hz₂' := (P.mem_closedTrap_iff hgen τ₂ z).mp hz₂
  have hnot_succ : τ₁.1.2.1 + 1 ≠ τ₂.1.2.1 := fun h ↦ P.not_active_succ_same_slab hgen hs h
  have hgap : τ₁.1.2.1 + 1 < τ₂.1.2.1 := by omega
  set s := τ₁.1.1
  have hτ₂_s : τ₂.1.1 = s := hs.symm
  have h1_top : P.topEdge hgen τ₁ =
      P.slabEdge hgen τ₁.1.1 ⟨τ₁.1.2.1 + 1, by have := τ₁.1.2.2; omega⟩ :=
    P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)
  have h1_bot : P.botEdge hgen τ₁ =
      P.slabEdge hgen τ₁.1.1 ⟨τ₁.1.2.1, by have := τ₁.1.2.2; omega⟩ :=
    P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)
  have h2_bot : P.botEdge hgen τ₂ =
      P.slabEdge hgen τ₂.1.1 ⟨τ₂.1.2.1, by have := τ₂.1.2.2; omega⟩ :=
    P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)
  have h2_top : P.topEdge hgen τ₂ =
      P.slabEdge hgen τ₂.1.1 ⟨τ₂.1.2.1 + 1, by have := τ₂.1.2.2; omega⟩ :=
    P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)
  have hmono_mid : P.edgeY (P.topEdge hgen τ₁) z.re ≤ P.edgeY (P.botEdge hgen τ₂) z.re := by
    rw [h1_top, h2_bot]
    exact edgeY_slabEdge_mono_same_slab hgen hs (by dsimp only; omega) hz₁'.1 hz₁'.2.1
  have hy_e1 : z.im = P.edgeY (P.topEdge hgen τ₁) z.re := by linarith [hz₁'.2.2.2, hz₂'.2.2.1]
  have hy_e2 : z.im = P.edgeY (P.botEdge hgen τ₂) z.re := by linarith [hz₁'.2.2.2, hz₂'.2.2.1]
  set e₁ := P.topEdge hgen τ₁
  set e₂ := P.botEdge hgen τ₂
  have he12_ne : e₁ ≠ e₂ := by
    intro heq
    have hmid_lt : P.edgeY e₁ (P.slabMid s) < P.edgeY e₂ (P.slabMid s) := by
      rw [h1_top, h2_bot]
      exact edgeY_slabEdge_strictMono_same_slab hgen hs (by dsimp only; omega)
    rw [heq] at hmid_lt
    exact lt_irrefl _ hmid_lt
  have hz_e1 : z ∈ P.edgeSet e₁ :=
    P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₁) hz₁'.1 hz₁'.2.1 hy_e1
  have hz_e2 : z ∈ P.edgeSet e₂ := by
    have hmem2 : e₂ ∈ P.slabEdges s := by rw [← hτ₂_s]; exact P.botEdge_mem_slabEdges hgen τ₂
    exact P.mem_edgeSet_of_slabEdge hgen hmem2 hz₁'.1 hz₁'.2.1 hy_e2
  obtain ⟨v, hv_eq⟩ := P.exists_vert_of_mem_edgeSet_inter he12_ne hz_e1 hz_e2
  have honly : ∀ e : P.VertIdx, z ∈ P.edgeSet e → e = e₁ ∨ e = e₂ := by
    intro e he
    rcases P.at_most_two_edges_through_point hz_e1 hz_e2 he with h | h | h
    · exact (he12_ne h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hbot1_ne1 : P.botEdge hgen τ₁ ≠ e₁ := fun h ↦ by
    have hlt' : P.edgeY (P.botEdge hgen τ₁) (P.slabMid s) < P.edgeY e₁ (P.slabMid s) := by
      rw [h1_bot, h1_top]
      exact edgeY_slabEdge_strictMono_same_slab hgen rfl (Nat.lt_succ_self _)
    rw [h] at hlt'; exact lt_irrefl _ hlt'
  have hbot1_ne2 : P.botEdge hgen τ₁ ≠ e₂ := fun h ↦ by
    have hlt' : P.edgeY (P.botEdge hgen τ₁) (P.slabMid s) < P.edgeY e₂ (P.slabMid s) := by
      rw [h1_bot, h2_bot]
      exact edgeY_slabEdge_strictMono_same_slab hgen hs (by dsimp only; omega)
    rw [h] at hlt'; exact lt_irrefl _ hlt'
  have htop2_ne1 : P.topEdge hgen τ₂ ≠ e₁ := fun h ↦ by
    have hlt' : P.edgeY e₁ (P.slabMid s) < P.edgeY (P.topEdge hgen τ₂) (P.slabMid s) := by
      rw [h1_top, h2_top]
      exact edgeY_slabEdge_strictMono_same_slab hgen hs (by dsimp only; omega)
    rw [h] at hlt'; exact lt_irrefl _ hlt'
  have htop2_ne2 : P.topEdge hgen τ₂ ≠ e₂ := fun h ↦ by
    have hlt' : P.edgeY e₂ (P.slabMid s) < P.edgeY (P.topEdge hgen τ₂) (P.slabMid s) := by
      rw [hs, h2_bot, h2_top]
      exact edgeY_slabEdge_strictMono_same_slab hgen rfl (Nat.lt_succ_self _)
    rw [h] at hlt'; exact lt_irrefl _ hlt'
  have hbot1_lt : P.edgeY (P.botEdge hgen τ₁) z.re < z.im := by
    refine lt_of_le_of_ne hz₁'.2.2.1 fun heq ↦ ?_
    have hm := P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen τ₁)
      hz₁'.1 hz₁'.2.1 heq.symm
    rcases honly _ hm with h | h
    · exact hbot1_ne1 h
    · exact hbot1_ne2 h
  have htop2_gt : z.im < P.edgeY (P.topEdge hgen τ₂) z.re := by
    refine lt_of_le_of_ne hz₂'.2.2.2 fun heq ↦ ?_
    have hm := P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen τ₂)
      hz₂'.1 hz₂'.2.1 heq
    rcases honly _ hm with h | h
    · exact htop2_ne1 h
    · exact htop2_ne2 h
  have hre_end_e : ∀ e : P.VertIdx, z ∈ P.edgeSet e →
      z.re = P.edgeXMin e ∨ z.re = P.edgeXMax e := by
    intro e he
    rw [hv_eq] at he ⊢
    rcases P.vert_eq_endpoints_of_mem_edgeSet he with hve | hve
    · rw [hve, P.edgeXMin_eq_min, P.edgeXMax_eq_max]
      rcases le_total (P.vert e).re (P.vert (P.nextVertIdx e)).re with hle | hle
      · left; exact (min_eq_left hle).symm
      · right; exact (max_eq_left hle).symm
    · rw [hve, P.edgeXMin_eq_min, P.edgeXMax_eq_max]
      rcases le_total (P.vert e).re (P.vert (P.nextVertIdx e)).re with hle | hle
      · right; exact (max_eq_right hle).symm
      · left; exact (min_eq_right hle).symm
  have hre_xc : z.re ∈ P.xCoords := by
    rcases hre_end_e e₁ hz_e1 with h | h
    · rw [h]; exact P.edgeXMin_mem_xCoords e₁
    · rw [h]; exact P.edgeXMax_mem_xCoords e₁
  have hre_end : z.re = P.slabLeft s ∨ z.re = P.slabRight s := by
    by_contra hne; push Not at hne
    exact P.notMem_xCoords_of_mem_slab s (lt_of_le_of_ne hz₁'.1 (Ne.symm hne.1))
      (lt_of_le_of_ne hz₁'.2.1 hne.2) hre_xc
  obtain ⟨r, hr_pos, hr_avoid⟩ := P.exists_ball_avoid_other_edges e₁ e₂ honly
  rcases hre_end with hzL | hzR
  · -- Case `z.re = P.slabLeft s`: common neighbor `σ` sits in slab `s' = s - 1`.
    have he1_xmin : P.edgeXMin e₁ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s e₁).mp
        ((P.mem_slabEdges_iff s e₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
      rcases hre_end_e e₁ hz_e1 with h | h
      · exact h.symm
      · exfalso; linarith [P.slabLeft_lt_slabRight s, hc.2]
    have he2_xmin : P.edgeXMin e₂ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s e₂).mp
        ((P.mem_slabEdges_iff s e₂).mp (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂))
      rcases hre_end_e e₂ hz_e2 with h | h
      · exact h.symm
      · exfalso; linarith [P.slabLeft_lt_slabRight s, hc.2]
    have hs_pos : 0 < s.1 := by
      have hc := (P.edgeCrossesSlab_iff s (P.botEdge hgen τ₁)).mp
        ((P.mem_slabEdges_iff s _).mp (P.botEdge_mem_slabEdges hgen τ₁))
      have hmin_lt : P.edgeXMin (P.botEdge hgen τ₁) < P.slabLeft s := by
        refine lt_of_le_of_ne hc.1 fun heq ↦ ?_
        have hx_eq : P.edgeXMin (P.botEdge hgen τ₁) = (P.vert v).re := by
          rw [heq, ← hzL, hv_eq]
        rw [P.edgeXMin_eq_min] at hx_eq
        rcases min_choice (P.vert (P.botEdge hgen τ₁)).re
            (P.vert (P.nextVertIdx (P.botEdge hgen τ₁))).re with hm | hm
        · rw [hm] at hx_eq
          have hv' : P.botEdge hgen τ₁ = v := hgen.injective_vert_re hx_eq
          have hzm : z ∈ P.edgeSet (P.botEdge hgen τ₁) := by
            rw [hv_eq, ← hv']; exact P.vert_mem_edgeSet _
          rcases honly _ hzm with h | h
          · exact hbot1_ne1 h
          · exact hbot1_ne2 h
        · rw [hm] at hx_eq
          have hv' : P.nextVertIdx (P.botEdge hgen τ₁) = v := hgen.injective_vert_re hx_eq
          have hzm : z ∈ P.edgeSet (P.botEdge hgen τ₁) := by
            rw [hv_eq, ← hv']; exact P.nextVert_mem_edgeSet _
          rcases honly _ hzm with h | h
          · exact hbot1_ne1 h
          · exact hbot1_ne2 h
      have hmem_rng : P.edgeXMin (P.botEdge hgen τ₁) ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact P.edgeXMin_mem_xCoords _
      obtain ⟨k, hk⟩ := hmem_rng
      have hs_card : s.1 < P.xCoords.card := by
        have h1 := s.2; have h2 := P.numSlabs_eq; omega
      rw [← hk, P.slabLeft_eq_sortedX s hs_card] at hmin_lt
      have hklt : k.1 < s.1 := P.sortedX.lt_iff_lt.mp hmin_lt
      omega
    let s' : Fin P.numSlabs := ⟨s.1 - 1, by have := s.2; omega⟩
    have hs'_succ : s'.1 + 1 = s.1 := by dsimp only [s']; omega
    have hs'_R : P.slabRight s' = z.re := by rw [P.slabRight_eq_slabLeft_succ hs'_succ, hzL]
    -- Find a horizontal segment `[wL, wR]` crossing `z.re` slightly below `z.im` inside `ball z r`.
    let y₁ : ℝ := (max (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2) + z.im) / 2
    have hy₁_lt : y₁ < z.im := by
      dsimp only [y₁]; linarith [max_lt hbot1_lt (show z.im - r / 2 < z.im by linarith)]
    have hy₁_gt_bot : P.edgeY (P.botEdge hgen τ₁) z.re < y₁ := by
      dsimp only [y₁]; linarith [le_max_left (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2),
        max_lt hbot1_lt (show z.im - r / 2 < z.im by linarith)]
    have hy₁_dist : |y₁ - z.im| < r / 2 := by
      rw [abs_of_neg (sub_neg.mpr hy₁_lt)]
      dsimp only [y₁]
      linarith [le_max_right (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2)]
    have ho_e1 : IsOpen {x : ℝ | y₁ < P.edgeY e₁ x} :=
      isOpen_lt continuous_const (P.continuous_edgeY e₁)
    have ho_e2 : IsOpen {x : ℝ | y₁ < P.edgeY e₂ x} :=
      isOpen_lt continuous_const (P.continuous_edgeY e₂)
    have ho_b1 : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < y₁} :=
      isOpen_lt (P.continuous_edgeY _) continuous_const
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp ((ho_e1.inter ho_e2).inter ho_b1) z.re
      ⟨⟨show y₁ < P.edgeY e₁ z.re by linarith [hy_e1],
        show y₁ < P.edgeY e₂ z.re by linarith [hy_e2]⟩, hy₁_gt_bot⟩
    let δ : ℝ := min (min (δ₁ / 2) (r / 4))
      (min ((P.slabRight s - P.slabLeft s) / 2) ((P.slabRight s' - P.slabLeft s') / 2))
    have hδ_pos : 0 < δ := by
      have h1 := P.slabLeft_lt_slabRight s
      have h2 := P.slabLeft_lt_slabRight s'
      dsimp only [δ]; positivity
    have hδ_lt_δ₁ : δ < δ₁ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hδ_lt_r4 : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_s : δ < P.slabRight s - P.slabLeft s :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (by linarith [P.slabLeft_lt_slabRight s])
    have hδ_lt_s' : δ < P.slabRight s' - P.slabLeft s' :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (by linarith [P.slabLeft_lt_slabRight s'])
    let wR : ℂ := ⟨z.re + δ, y₁⟩
    let wL : ℂ := ⟨z.re - δ, y₁⟩
    have hwR_open : wR ∈ P.openTrap hgen τ₁ := by
      have hdist : dist (z.re + δ) z.re < δ₁ := by
        rw [Real.dist_eq]; simp [abs_of_pos hδ_pos, hδ_lt_δ₁]
      have hmem := hsub₁ hdist
      exact (P.mem_openTrap_iff hgen τ₁ wR).mpr
        ⟨by change P.slabLeft s < z.re + δ; linarith,
          by change z.re + δ < P.slabRight s; linarith,
          hmem.2, hmem.1.1⟩
    let seg : Set ℂ := {w : ℂ | w.im = y₁ ∧ z.re - δ ≤ w.re ∧ w.re ≤ z.re + δ}
    have hseg_conv : Convex ℝ seg := by
      intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      refine ⟨by rw [him, ha.1, hb.1, ← add_mul, hs12, one_mul], ?_, ?_⟩
      · rw [hre]
        have h1 := mul_le_mul_of_nonneg_left ha.2.1 hs₁
        have h2 := mul_le_mul_of_nonneg_left hb.2.1 hs₂
        have h3 : s₁ * (z.re - δ) + s₂ * (z.re - δ) = z.re - δ := by rw [← add_mul, hs12, one_mul]
        linarith
      · rw [hre]
        have h1 := mul_le_mul_of_nonneg_left ha.2.2 hs₁
        have h2 := mul_le_mul_of_nonneg_left hb.2.2 hs₂
        have h3 : s₁ * (z.re + δ) + s₂ * (z.re + δ) = z.re + δ := by rw [← add_mul, hs12, one_mul]
        linarith
    have hseg_disj : Disjoint seg P.boundary := by
      rw [Set.disjoint_left]
      intro w hw hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have hre_a : |(w - z).re| ≤ δ := by
          rw [Complex.sub_re, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2]
        have him_a : |(w - z).im| < r / 2 := by rw [Complex.sub_im, hw.1]; exact hy₁_dist
        linarith
      by_cases h1 : e = e₁
      · subst h1
        have hmem := (P.mem_edgeSet_iff_eq_edgeY hgen e₁ w).mp hwe
        have hdist : dist w.re z.re < δ₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]
        have hlt_y : y₁ < P.edgeY e₁ w.re := (hsub₁ hdist).1.1
        linarith [hw.1, hmem.2]
      · by_cases h2 : e = e₂
        · subst h2
          have hmem := (P.mem_edgeSet_iff_eq_edgeY hgen e₂ w).mp hwe
          have hdist : dist w.re z.re < δ₁ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]
          have hlt_y : y₁ < P.edgeY e₂ w.re := (hsub₁ hdist).1.2
          linarith [hw.1, hmem.2]
        · exact Set.disjoint_left.mp (hr_avoid e h1 h2) hw_ball hwe
    have hwL_int : wL ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hseg_conv.isPreconnected hseg_disj
        (show wR ∈ seg from ⟨rfl, by dsimp only [wR]; linarith, by dsimp only [wR]; linarith⟩)
        (P.openTrap_subset_interiorFreeSpace hgen τ₁ hwR_open)
        ⟨rfl, by dsimp only [wL]; linarith, by dsimp only [wL]; linarith⟩
    let LHalf : Set ℂ := Metric.ball z r ∩ {w : ℂ | w.re < z.re}
    have hLHalf_conv : Convex ℝ LHalf :=
      (convex_ball z r).inter (convex_halfSpace_re_lt z.re)
    have hLHalf_disj : Disjoint LHalf P.boundary := by
      rw [Set.disjoint_left]
      intro w ⟨hw_ball, hw_lt⟩ hbd
      have hw_lt' : w.re < z.re := hw_lt
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1 : e = e₁
      · subst h1
        have := ((P.mem_edgeSet_iff_eq_edgeY hgen e₁ w).mp hwe).1.1
        linarith
      · by_cases h2 : e = e₂
        · subst h2
          have := ((P.mem_edgeSet_iff_eq_edgeY hgen e₂ w).mp hwe).1.1
          linarith
        · exact Set.disjoint_left.mp (hr_avoid e h1 h2) hw_ball hwe
    have hwL_mem : wL ∈ LHalf := by
      refine ⟨?_, by change z.re - δ < z.re; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have hnorm := Complex.norm_le_abs_re_add_abs_im (wL - z)
      have hre_a : |(wL - z).re| = δ := by
        rw [Complex.sub_re]; dsimp only [wL]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      have him_a : |(wL - z).im| < r / 2 := by rw [Complex.sub_im]; exact hy₁_dist
      linarith
    have hLHalf_sub : LHalf ⊆ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hLHalf_conv.isPreconnected hLHalf_disj
        hwL_mem hwL_int
    let w₀ : ℂ := ⟨z.re - δ, z.im⟩
    have hw₀_LHalf : w₀ ∈ LHalf := by
      refine ⟨?_, by change z.re - δ < z.re; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have hnorm := Complex.norm_le_abs_re_add_abs_im (w₀ - z)
      have hre_a : |(w₀ - z).re| = δ := by
        rw [Complex.sub_re]; dsimp only [w₀]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      have him_a : |(w₀ - z).im| = 0 := by rw [Complex.sub_im]; dsimp only [w₀]; simp
      linarith
    have hw₀_L : P.slabLeft s' < w₀.re := by dsimp only [w₀]; linarith
    have hw₀_R : w₀.re < P.slabRight s' := by dsimp only [w₀]; linarith
    obtain ⟨σ, hσ⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen (hLHalf_sub hw₀_LHalf)
      (P.notMem_xCoords_of_mem_slab s' hw₀_L hw₀_R)
    have hσ' := (P.mem_openTrap_iff hgen σ w₀).mp hσ
    have hσ_s : σ.1.1 = s' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
      · linarith [P.slabRight_le_slabLeft_of_lt hlt', hσ'.2.1]
      · linarith [P.slabRight_le_slabLeft_of_lt hlt', hσ'.1]
    have hbotσ_cross := (P.edgeCrossesSlab_iff s' (P.botEdge hgen σ)).mp
      ((P.mem_slabEdges_iff s' _).mp (hσ_s ▸ P.botEdge_mem_slabEdges hgen σ))
    have htopσ_cross := (P.edgeCrossesSlab_iff s' (P.topEdge hgen σ)).mp
      ((P.mem_slabEdges_iff s' _).mp (hσ_s ▸ P.topEdge_mem_slabEdges hgen σ))
    have hbotσ_ne1 : P.botEdge hgen σ ≠ e₁ := fun h ↦ by
      rw [h, he1_xmin] at hbotσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have hbotσ_ne2 : P.botEdge hgen σ ≠ e₂ := fun h ↦ by
      rw [h, he2_xmin] at hbotσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have htopσ_ne1 : P.topEdge hgen σ ≠ e₁ := fun h ↦ by
      rw [h, he1_xmin] at htopσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have htopσ_ne2 : P.topEdge hgen σ ≠ e₂ := fun h ↦ by
      rw [h, he2_xmin] at htopσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have hw₀_dist : |w₀.re - z.re| < r := by
      dsimp only [w₀]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; linarith
    have hIcc_bot : Set.uIcc w₀.re z.re ⊆
        Set.Icc (P.edgeXMin (P.botEdge hgen σ)) (P.edgeXMax (P.botEdge hgen σ)) := by
      rw [Set.uIcc_of_le (by dsimp only [w₀]; linarith)]
      intro x hx; exact ⟨hbotσ_cross.1.trans (hw₀_L.le.trans hx.1),
        hx.2.trans (hs'_R ▸ hbotσ_cross.2)⟩
    have hIcc_top : Set.uIcc w₀.re z.re ⊆
        Set.Icc (P.edgeXMin (P.topEdge hgen σ)) (P.edgeXMax (P.topEdge hgen σ)) := by
      rw [Set.uIcc_of_le (by dsimp only [w₀]; linarith)]
      intro x hx; exact ⟨htopσ_cross.1.trans (hw₀_L.le.trans hx.1),
        hx.2.trans (hs'_R ▸ htopσ_cross.2)⟩
    have hbotσ_lt : P.edgeY (P.botEdge hgen σ) z.re < z.im :=
      edgeY_lt_of_disjoint_ball P hgen (hr_avoid _ hbotσ_ne1 hbotσ_ne2) hw₀_dist hIcc_bot hσ'.2.2.1
    have htopσ_gt : z.im < P.edgeY (P.topEdge hgen σ) z.re :=
      lt_edgeY_of_disjoint_ball P hgen (hr_avoid _ htopσ_ne1 htopσ_ne2) hw₀_dist hIcc_top hσ'.2.2.2
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact (P.mem_closedTrap_iff hgen σ z).mpr
        ⟨by rw [hσ_s, ← hs'_R]; exact (P.slabLeft_lt_slabRight s').le,
          by rw [hσ_s, hs'_R], hbotσ_lt.le, htopσ_gt.le⟩
    · rw [P.trapGraph_adj_iff]; right
      rw [P.trapRightAdj_iff]
      refine ⟨by rw [hσ_s]; exact hs'_succ, ?_⟩
      rw [P.yBotRight_eq, P.yTopRight_eq, P.yBotLeft_eq, P.yTopLeft_eq, hσ_s, hs'_R, ← hzL]
      have h1 : max (P.edgeY (P.botEdge hgen σ) z.re) (P.edgeY (P.botEdge hgen τ₁) z.re) < z.im :=
        max_lt hbotσ_lt hbot1_lt
      have h2 : z.im ≤ min (P.edgeY (P.topEdge hgen σ) z.re) (P.edgeY (P.topEdge hgen τ₁) z.re) :=
        le_min htopσ_gt.le hy_e1.le
      exact h1.trans_le h2
    · rw [P.trapGraph_adj_iff]; left
      rw [P.trapRightAdj_iff]
      refine ⟨by rw [hσ_s, hτ₂_s]; exact hs'_succ, ?_⟩
      rw [P.yBotRight_eq, P.yTopRight_eq, P.yBotLeft_eq, P.yTopLeft_eq, hσ_s, hτ₂_s, hs'_R, ← hzL]
      have h1 : max (P.edgeY (P.botEdge hgen σ) z.re) (P.edgeY (P.botEdge hgen τ₂) z.re) ≤ z.im :=
        max_le hbotσ_lt.le hy_e2.ge
      have h2 : z.im < min (P.edgeY (P.topEdge hgen σ) z.re) (P.edgeY (P.topEdge hgen τ₂) z.re) :=
        lt_min htopσ_gt htop2_gt
      exact h1.trans_lt h2
  · -- Case `z.re = P.slabRight s`: symmetric common neighbor `σ` in slab `s' = s + 1`.
    have he1_xmax : P.edgeXMax e₁ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s e₁).mp
        ((P.mem_slabEdges_iff s e₁).mp (P.topEdge_mem_slabEdges hgen τ₁))
      rcases hre_end_e e₁ hz_e1 with h | h
      · exfalso; linarith [P.slabLeft_lt_slabRight s, hc.1]
      · exact h.symm
    have he2_xmax : P.edgeXMax e₂ = z.re := by
      have hc := (P.edgeCrossesSlab_iff s e₂).mp
        ((P.mem_slabEdges_iff s e₂).mp (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂))
      rcases hre_end_e e₂ hz_e2 with h | h
      · exfalso; linarith [P.slabLeft_lt_slabRight s, hc.1]
      · exact h.symm
    have hs_lt : s.1 + 1 < P.numSlabs := by
      have hc := (P.edgeCrossesSlab_iff s (P.botEdge hgen τ₁)).mp
        ((P.mem_slabEdges_iff s _).mp (P.botEdge_mem_slabEdges hgen τ₁))
      have hmax_gt : P.slabRight s < P.edgeXMax (P.botEdge hgen τ₁) := by
        refine lt_of_le_of_ne hc.2 fun heq ↦ ?_
        have hx_eq : P.edgeXMax (P.botEdge hgen τ₁) = (P.vert v).re := by
          rw [← heq, ← hzR, hv_eq]
        rw [P.edgeXMax_eq_max] at hx_eq
        rcases max_choice (P.vert (P.botEdge hgen τ₁)).re
            (P.vert (P.nextVertIdx (P.botEdge hgen τ₁))).re with hm | hm
        · rw [hm] at hx_eq
          have hv' : P.botEdge hgen τ₁ = v := hgen.injective_vert_re hx_eq
          have hzm : z ∈ P.edgeSet (P.botEdge hgen τ₁) := by
            rw [hv_eq, ← hv']; exact P.vert_mem_edgeSet _
          rcases honly _ hzm with h | h
          · exact hbot1_ne1 h
          · exact hbot1_ne2 h
        · rw [hm] at hx_eq
          have hv' : P.nextVertIdx (P.botEdge hgen τ₁) = v := hgen.injective_vert_re hx_eq
          have hzm : z ∈ P.edgeSet (P.botEdge hgen τ₁) := by
            rw [hv_eq, ← hv']; exact P.nextVert_mem_edgeSet _
          rcases honly _ hzm with h | h
          · exact hbot1_ne1 h
          · exact hbot1_ne2 h
      have hmem_rng : P.edgeXMax (P.botEdge hgen τ₁) ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact P.edgeXMax_mem_xCoords _
      obtain ⟨k, hk⟩ := hmem_rng
      have hs1_card : s.1 + 1 < P.xCoords.card := by
        have h1 := s.2; have h2 := P.numSlabs_eq; omega
      rw [← hk, P.slabRight_eq_sortedX s hs1_card] at hmax_gt
      have hlt' : s.1 + 1 < k.1 := P.sortedX.lt_iff_lt.mp hmax_gt
      have hk_lt : k.1 < P.xCoords.card := k.2
      have hns := P.numSlabs_eq; omega
    let s' : Fin P.numSlabs := ⟨s.1 + 1, hs_lt⟩
    have hs_succ : s.1 + 1 = s'.1 := rfl
    have hs'_L : P.slabLeft s' = z.re := by rw [← P.slabRight_eq_slabLeft_succ hs_succ, hzR]
    let y₁ : ℝ := (max (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2) + z.im) / 2
    have hy₁_lt : y₁ < z.im := by
      dsimp only [y₁]; linarith [max_lt hbot1_lt (show z.im - r / 2 < z.im by linarith)]
    have hy₁_gt_bot : P.edgeY (P.botEdge hgen τ₁) z.re < y₁ := by
      dsimp only [y₁]; linarith [le_max_left (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2),
        max_lt hbot1_lt (show z.im - r / 2 < z.im by linarith)]
    have hy₁_dist : |y₁ - z.im| < r / 2 := by
      rw [abs_of_neg (sub_neg.mpr hy₁_lt)]
      dsimp only [y₁]
      linarith [le_max_right (P.edgeY (P.botEdge hgen τ₁) z.re) (z.im - r / 2)]
    have ho_e1 : IsOpen {x : ℝ | y₁ < P.edgeY e₁ x} :=
      isOpen_lt continuous_const (P.continuous_edgeY e₁)
    have ho_e2 : IsOpen {x : ℝ | y₁ < P.edgeY e₂ x} :=
      isOpen_lt continuous_const (P.continuous_edgeY e₂)
    have ho_b1 : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < y₁} :=
      isOpen_lt (P.continuous_edgeY _) continuous_const
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp ((ho_e1.inter ho_e2).inter ho_b1) z.re
      ⟨⟨show y₁ < P.edgeY e₁ z.re by linarith [hy_e1],
        show y₁ < P.edgeY e₂ z.re by linarith [hy_e2]⟩, hy₁_gt_bot⟩
    let δ : ℝ := min (min (δ₁ / 2) (r / 4))
      (min ((P.slabRight s - P.slabLeft s) / 2) ((P.slabRight s' - P.slabLeft s') / 2))
    have hδ_pos : 0 < δ := by
      have h1 := P.slabLeft_lt_slabRight s
      have h2 := P.slabLeft_lt_slabRight s'
      dsimp only [δ]; positivity
    have hδ_lt_δ₁ : δ < δ₁ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hδ_lt_r4 : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_s : δ < P.slabRight s - P.slabLeft s :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
        (by linarith [P.slabLeft_lt_slabRight s])
    have hδ_lt_s' : δ < P.slabRight s' - P.slabLeft s' :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (by linarith [P.slabLeft_lt_slabRight s'])
    let wL : ℂ := ⟨z.re - δ, y₁⟩
    let wR : ℂ := ⟨z.re + δ, y₁⟩
    have hwL_open : wL ∈ P.openTrap hgen τ₁ := by
      have hdist : dist (z.re - δ) z.re < δ₁ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_δ₁
      have hmem := hsub₁ hdist
      exact (P.mem_openTrap_iff hgen τ₁ wL).mpr
        ⟨by change P.slabLeft s < z.re - δ; linarith,
          by change z.re - δ < P.slabRight s; linarith,
          hmem.2, hmem.1.1⟩
    let seg : Set ℂ := {w : ℂ | w.im = y₁ ∧ z.re - δ ≤ w.re ∧ w.re ≤ z.re + δ}
    have hseg_conv : Convex ℝ seg := by
      intro a ha b hb s₁ s₂ hs₁ hs₂ hs12
      have hre : (s₁ • a + s₂ • b).re = s₁ * a.re + s₂ * b.re := by simp [Complex.real_smul]
      have him : (s₁ • a + s₂ • b).im = s₁ * a.im + s₂ * b.im := by simp [Complex.real_smul]
      refine ⟨by rw [him, ha.1, hb.1, ← add_mul, hs12, one_mul], ?_, ?_⟩
      · rw [hre]
        have h1 := mul_le_mul_of_nonneg_left ha.2.1 hs₁
        have h2 := mul_le_mul_of_nonneg_left hb.2.1 hs₂
        have h3 : s₁ * (z.re - δ) + s₂ * (z.re - δ) = z.re - δ := by rw [← add_mul, hs12, one_mul]
        linarith
      · rw [hre]
        have h1 := mul_le_mul_of_nonneg_left ha.2.2 hs₁
        have h2 := mul_le_mul_of_nonneg_left hb.2.2 hs₂
        have h3 : s₁ * (z.re + δ) + s₂ * (z.re + δ) = z.re + δ := by rw [← add_mul, hs12, one_mul]
        linarith
    have hseg_disj : Disjoint seg P.boundary := by
      rw [Set.disjoint_left]
      intro w hw hbd
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - z)
        have hre_a : |(w - z).re| ≤ δ := by
          rw [Complex.sub_re, abs_le]; constructor <;> linarith [hw.2.1, hw.2.2]
        have him_a : |(w - z).im| < r / 2 := by rw [Complex.sub_im, hw.1]; exact hy₁_dist
        linarith
      by_cases h1 : e = e₁
      · subst h1
        have hmem := (P.mem_edgeSet_iff_eq_edgeY hgen e₁ w).mp hwe
        have hdist : dist w.re z.re < δ₁ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]
        have hlt_y : y₁ < P.edgeY e₁ w.re := (hsub₁ hdist).1.1
        linarith [hw.1, hmem.2]
      · by_cases h2 : e = e₂
        · subst h2
          have hmem := (P.mem_edgeSet_iff_eq_edgeY hgen e₂ w).mp hwe
          have hdist : dist w.re z.re < δ₁ := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]
          have hlt_y : y₁ < P.edgeY e₂ w.re := (hsub₁ hdist).1.2
          linarith [hw.1, hmem.2]
        · exact Set.disjoint_left.mp (hr_avoid e h1 h2) hw_ball hwe
    have hwR_int : wR ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hseg_conv.isPreconnected hseg_disj
        (show wL ∈ seg from ⟨rfl, by dsimp only [wL]; linarith, by dsimp only [wL]; linarith⟩)
        (P.openTrap_subset_interiorFreeSpace hgen τ₁ hwL_open)
        ⟨rfl, by dsimp only [wR]; linarith, by dsimp only [wR]; linarith⟩
    let RHalf : Set ℂ := Metric.ball z r ∩ {w : ℂ | z.re < w.re}
    have hRHalf_conv : Convex ℝ RHalf :=
      (convex_ball z r).inter (convex_halfSpace_re_gt z.re)
    have hRHalf_disj : Disjoint RHalf P.boundary := by
      rw [Set.disjoint_left]
      intro w ⟨hw_ball, hw_gt⟩ hbd
      have hw_gt' : z.re < w.re := hw_gt
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hwe⟩ := hbd
      by_cases h1 : e = e₁
      · subst h1
        have := ((P.mem_edgeSet_iff_eq_edgeY hgen e₁ w).mp hwe).1.2
        linarith
      · by_cases h2 : e = e₂
        · subst h2
          have := ((P.mem_edgeSet_iff_eq_edgeY hgen e₂ w).mp hwe).1.2
          linarith
        · exact Set.disjoint_left.mp (hr_avoid e h1 h2) hw_ball hwe
    have hwR_mem : wR ∈ RHalf := by
      refine ⟨?_, by change z.re < z.re + δ; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have hnorm := Complex.norm_le_abs_re_add_abs_im (wR - z)
      have hre_a : |(wR - z).re| = δ := by
        rw [Complex.sub_re]; dsimp only [wR]; rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      have him_a : |(wR - z).im| < r / 2 := by rw [Complex.sub_im]; exact hy₁_dist
      linarith
    have hRHalf_sub : RHalf ⊆ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint hRHalf_conv.isPreconnected hRHalf_disj
        hwR_mem hwR_int
    let w₀ : ℂ := ⟨z.re + δ, z.im⟩
    have hw₀_RHalf : w₀ ∈ RHalf := by
      refine ⟨?_, by change z.re < z.re + δ; linarith⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have hnorm := Complex.norm_le_abs_re_add_abs_im (w₀ - z)
      have hre_a : |(w₀ - z).re| = δ := by
        rw [Complex.sub_re]; dsimp only [w₀]; rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      have him_a : |(w₀ - z).im| = 0 := by rw [Complex.sub_im]; dsimp only [w₀]; simp
      linarith
    have hw₀_L : P.slabLeft s' < w₀.re := by dsimp only [w₀]; linarith
    have hw₀_R : w₀.re < P.slabRight s' := by dsimp only [w₀]; linarith
    obtain ⟨σ, hσ⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen (hRHalf_sub hw₀_RHalf)
      (P.notMem_xCoords_of_mem_slab s' hw₀_L hw₀_R)
    have hσ' := (P.mem_openTrap_iff hgen σ w₀).mp hσ
    have hσ_s : σ.1.1 = s' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
      · linarith [P.slabRight_le_slabLeft_of_lt hlt', hσ'.2.1]
      · linarith [P.slabRight_le_slabLeft_of_lt hlt', hσ'.1]
    have hbotσ_cross := (P.edgeCrossesSlab_iff s' (P.botEdge hgen σ)).mp
      ((P.mem_slabEdges_iff s' _).mp (hσ_s ▸ P.botEdge_mem_slabEdges hgen σ))
    have htopσ_cross := (P.edgeCrossesSlab_iff s' (P.topEdge hgen σ)).mp
      ((P.mem_slabEdges_iff s' _).mp (hσ_s ▸ P.topEdge_mem_slabEdges hgen σ))
    have hbotσ_ne1 : P.botEdge hgen σ ≠ e₁ := fun h ↦ by
      rw [h, he1_xmax] at hbotσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have hbotσ_ne2 : P.botEdge hgen σ ≠ e₂ := fun h ↦ by
      rw [h, he2_xmax] at hbotσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have htopσ_ne1 : P.topEdge hgen σ ≠ e₁ := fun h ↦ by
      rw [h, he1_xmax] at htopσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have htopσ_ne2 : P.topEdge hgen σ ≠ e₂ := fun h ↦ by
      rw [h, he2_xmax] at htopσ_cross; linarith [P.slabLeft_lt_slabRight s']
    have hw₀_dist : |w₀.re - z.re| < r := by
      dsimp only [w₀]; rw [add_sub_cancel_left, abs_of_pos hδ_pos]; linarith
    have hIcc_bot : Set.uIcc w₀.re z.re ⊆
        Set.Icc (P.edgeXMin (P.botEdge hgen σ)) (P.edgeXMax (P.botEdge hgen σ)) := by
      rw [Set.uIcc_of_ge (by dsimp only [w₀]; linarith)]
      intro x hx; exact ⟨(hs'_L ▸ hbotσ_cross.1).trans hx.1,
        hx.2.trans (hw₀_R.le.trans hbotσ_cross.2)⟩
    have hIcc_top : Set.uIcc w₀.re z.re ⊆
        Set.Icc (P.edgeXMin (P.topEdge hgen σ)) (P.edgeXMax (P.topEdge hgen σ)) := by
      rw [Set.uIcc_of_ge (by dsimp only [w₀]; linarith)]
      intro x hx; exact ⟨(hs'_L ▸ htopσ_cross.1).trans hx.1,
        hx.2.trans (hw₀_R.le.trans htopσ_cross.2)⟩
    have hbotσ_lt : P.edgeY (P.botEdge hgen σ) z.re < z.im :=
      edgeY_lt_of_disjoint_ball P hgen (hr_avoid _ hbotσ_ne1 hbotσ_ne2) hw₀_dist hIcc_bot hσ'.2.2.1
    have htopσ_gt : z.im < P.edgeY (P.topEdge hgen σ) z.re :=
      lt_edgeY_of_disjoint_ball P hgen (hr_avoid _ htopσ_ne1 htopσ_ne2) hw₀_dist hIcc_top hσ'.2.2.2
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact (P.mem_closedTrap_iff hgen σ z).mpr
        ⟨by rw [hσ_s, hs'_L], by rw [hσ_s, ← hs'_L]; exact (P.slabLeft_lt_slabRight s').le,
          hbotσ_lt.le, htopσ_gt.le⟩
    · rw [P.trapGraph_adj_iff]; left
      rw [P.trapRightAdj_iff]
      refine ⟨by rw [hσ_s], ?_⟩
      rw [P.yBotRight_eq, P.yTopRight_eq, P.yBotLeft_eq, P.yTopLeft_eq, hσ_s, hs'_L, ← hzR]
      have h1 : max (P.edgeY (P.botEdge hgen τ₁) z.re) (P.edgeY (P.botEdge hgen σ) z.re) < z.im :=
        max_lt hbot1_lt hbotσ_lt
      have h2 : z.im ≤ min (P.edgeY (P.topEdge hgen τ₁) z.re) (P.edgeY (P.topEdge hgen σ) z.re) :=
        le_min hy_e1.le htopσ_gt.le
      exact h1.trans_le h2
    · rw [P.trapGraph_adj_iff]; right
      rw [P.trapRightAdj_iff]
      refine ⟨by rw [hσ_s, hτ₂_s], ?_⟩
      rw [P.yBotRight_eq, P.yTopRight_eq, P.yBotLeft_eq, P.yTopLeft_eq, hσ_s, hτ₂_s, hs'_L, ← hzR]
      have h1 : max (P.edgeY (P.botEdge hgen τ₂) z.re) (P.edgeY (P.botEdge hgen σ) z.re) ≤ z.im :=
        max_le hy_e2.ge hbotσ_lt.le
      have h2 : z.im < min (P.edgeY (P.topEdge hgen τ₂) z.re) (P.edgeY (P.topEdge hgen σ) z.re) :=
        lt_min htop2_gt htopσ_gt
      exact h1.trans_lt h2

theorem PolygonalDomain.starTraps_diam_le_two (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {z : ℂ} {τ₁ τ₂ : P.ActiveTrap hgen}
    (hz₁ : z ∈ P.closedTrap hgen τ₁) (hz₂ : z ∈ P.closedTrap hgen τ₂) :
    τ₁ = τ₂ ∨ (P.trapGraph hgen).Adj τ₁ τ₂ ∨
      ∃ σ : P.ActiveTrap hgen, z ∈ P.closedTrap hgen σ ∧
        (P.trapGraph hgen).Adj τ₁ σ ∧ (P.trapGraph hgen).Adj σ τ₂ := by
  have hz₁' := (P.mem_closedTrap_iff hgen τ₁ z).mp hz₁
  have hz₂' := (P.mem_closedTrap_iff hgen τ₂ z).mp hz₂
  by_cases hs : τ₁.1.1 = τ₂.1.1
  · by_cases hj : τ₁.1.2.1 = τ₂.1.2.1
    · left
      rcases τ₁ with ⟨⟨s₁, j₁⟩, h₁⟩; rcases τ₂ with ⟨⟨s₂, j₂⟩, h₂⟩
      dsimp only at hs hj; subst hs
      have : j₁ = j₂ := Fin.ext hj
      subst this; rfl
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact Or.inr (Or.inr (starTraps_same_slab_common_nbr P hgen hs hlt hz₁ hz₂))
      · obtain ⟨σ, hσ, h1, h2⟩ := starTraps_same_slab_common_nbr P hgen hs.symm hgt hz₂ hz₁
        exact Or.inr (Or.inr ⟨σ, hσ, h2.symm, h1.symm⟩)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
    · by_cases hsucc : τ₁.1.1.1 + 1 = τ₂.1.1.1
      · exact Or.inr (Or.inl ((P.trapGraph_adj_iff hgen τ₁ τ₂).mpr
          (Or.inl (P.starTraps_diff_slab_adj hgen hsucc hz₁ hz₂))))
      · exfalso
        have hlt2 : τ₁.1.1.1 + 1 < τ₂.1.1.1 := by omega
        have hR : P.slabRight τ₁.1.1 < P.slabLeft τ₂.1.1 := by
          have h1c : τ₁.1.1.1 + 1 < P.xCoords.card := by
            have h1 := τ₁.1.1.2; have h2 := P.numSlabs_eq; omega
          have h2c : τ₂.1.1.1 < P.xCoords.card := by
            have h1 := τ₂.1.1.2; have h2 := P.numSlabs_eq; omega
          rw [P.slabRight_eq_sortedX τ₁.1.1 h1c, P.slabLeft_eq_sortedX τ₂.1.1 h2c]
          exact P.sortedX.strictMono (Fin.mk_lt_mk.mpr hlt2)
        linarith [hz₁'.2.1, hz₂'.1]
    · by_cases hsucc : τ₂.1.1.1 + 1 = τ₁.1.1.1
      · exact Or.inr (Or.inl ((P.trapGraph_adj_iff hgen τ₁ τ₂).mpr
          (Or.inr (P.starTraps_diff_slab_adj hgen hsucc hz₂ hz₁))))
      · exfalso
        have hlt2 : τ₂.1.1.1 + 1 < τ₁.1.1.1 := by omega
        have hR : P.slabRight τ₂.1.1 < P.slabLeft τ₁.1.1 := by
          have h2c : τ₂.1.1.1 + 1 < P.xCoords.card := by
            have h1 := τ₂.1.1.2; have h2 := P.numSlabs_eq; omega
          have h1c : τ₁.1.1.1 < P.xCoords.card := by
            have h1 := τ₁.1.1.2; have h2 := P.numSlabs_eq; omega
          rw [P.slabRight_eq_sortedX τ₂.1.1 h2c, P.slabLeft_eq_sortedX τ₁.1.1 h1c]
          exact P.sortedX.strictMono (Fin.mk_lt_mk.mpr hlt2)
        linarith [hz₂'.2.1, hz₁'.1]

/-- For every point `z : ℂ`, the closed trapezoids containing `z` induce a preconnected subgraph of
`P.trapGraph hgen`. -/
theorem PolygonalDomain.isPreconnected_starTraps (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (z : ℂ) :
    ((P.trapGraph hgen).induce {τ : P.ActiveTrap hgen | z ∈ P.closedTrap hgen τ}).Preconnected := by
  intro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
  rcases P.starTraps_diam_le_two hgen h₁ h₂ with rfl | hadj | ⟨σ, hσ, h1, h2⟩
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hadj
  · exact (SimpleGraph.Adj.reachable (show ((P.trapGraph hgen).induce _).Adj ⟨τ₁, h₁⟩ ⟨σ,
    hσ⟩ from h1)).trans
      (SimpleGraph.Adj.reachable (show ((P.trapGraph hgen).induce _).Adj ⟨σ, hσ⟩ ⟨τ₂, h₂⟩ from h2))

end StarDiameterTwo

/-! ### 3. Simple-Polygon Tree Theorem via Crosscut Separation -/

section SimplePolygonTree

theorem SimplePolygonDomain.toPolygonalDomain_interiorFreeSpace (Q : SimplePolygonDomain) :
    Q.toPolygonalDomain.interiorFreeSpace = Q.interior := by
  ext z
  rw [PolygonalDomain.mem_interiorFreeSpace_iff, Q.toPolygonalDomain_outer]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ Fin.elim0 (Q.toPolygonalDomain_numHoles ▸ i)⟩⟩

/-- Removing an edge lying on a cycle leaves a connected graph connected. -/
private lemma connected_deleteEdge_of_walk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (p : (G.deleteEdges {s(a, b)}).Walk a b) :
    (G.deleteEdges {s(a, b)}).Connected := by
  have : Nonempty V := hconn.nonempty
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨w⟩ := hconn u v
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hstep : (G.deleteEdges {s(a, b)}).Reachable x y := by
      by_cases he : s(x, y) = s(a, b)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨p⟩
        · exact ⟨p.reverse⟩
      · exact SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hxy, by simp [he]⟩)
    exact hstep.trans ih

/-- **Simple-Polygon Tree Theorem**: For any simple polygon `Q` in generic horizontal position,
the trapezoid adjacency graph `Q.toPolygonalDomain.trapGraph hgen` is a tree. -/
theorem SimplePolygonDomain.isTree_trapGraph (Q : SimplePolygonDomain)
    (hgen : Q.toPolygonalDomain.HasGenericVertices) :
    (Q.toPolygonalDomain.trapGraph hgen).IsTree := by
  set P := Q.toPolygonalDomain
  set G := P.trapGraph hgen
  have hconn : G.Connected := P.isConnected_trapGraph hgen
  refine ⟨hconn, ?_⟩
  intro τ₀ c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ τ₁ _ hadj rest =>
    have hnotmem : s(τ₀, τ₁) ∉ rest.edges := by
      have hnd := hc.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hrest_del : (G.deleteEdges {s(τ₀, τ₁)}).Walk τ₁ τ₀ :=
      rest.transfer (G.deleteEdges {s(τ₀, τ₁)}) fun e he ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨rest.edges_subset_edgeSet he, fun hmem ↦ hnotmem (by simpa using hmem ▸ he)⟩
    have hex_ab : ∃ a b : P.ActiveTrap hgen, P.trapRightAdj hgen a b ∧
        (G.deleteEdges {s(a, b)}).Connected := by
      rcases (P.trapGraph_adj_iff hgen τ₀ τ₁).mp hadj with hr | hl
      · exact ⟨τ₀, τ₁, hr, connected_deleteEdge_of_walk hconn hrest_del.reverse⟩
      · have hsymm : G.deleteEdges {s(τ₁, τ₀)} = G.deleteEdges {s(τ₀, τ₁)} := by
          rw [Sym2.eq_swap]
        exact ⟨τ₁, τ₀, hl, hsymm ▸ connected_deleteEdge_of_walk hconn hrest_del.reverse⟩
    obtain ⟨a, b, hab, hG'_conn⟩ := hex_ab
    have hab' := (P.trapRightAdj_iff hgen a b).mp hab
    -- Construct the vertical portal crosscut `γ` of `Q.interior`.
    set x₀ := P.slabRight a.1.1
    set yLo := max (P.yBotRight hgen a) (P.yBotLeft hgen b)
    set yHi := min (P.yTopRight hgen a) (P.yTopLeft hgen b)
    have hylt : yLo < yHi := hab'.2
    let zLo : ℂ := ⟨x₀, yLo⟩
    let zHi : ℂ := ⟨x₀, yHi⟩
    have hzne : zLo ≠ zHi := fun h ↦ hylt.ne (congrArg Complex.im h)
    have hxab : P.slabRight a.1.1 = P.slabLeft b.1.1 := P.slabRight_eq_slabLeft_succ hab'.1
    have hzLo_bd : zLo ∈ Q.boundary := by
      rw [← Q.toPolygonalDomain_boundary, P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
      rcases max_choice (P.yBotRight hgen a) (P.yBotLeft hgen b) with h | h
      · exact ⟨P.botEdge hgen a, P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen a)
          (P.slabLeft_lt_slabRight a.1.1).le le_rfl
          (by dsimp only [zLo, yLo]; rw [h, P.yBotRight_eq])⟩
      · exact ⟨P.botEdge hgen b, P.mem_edgeSet_of_slabEdge hgen (P.botEdge_mem_slabEdges hgen b)
          (by dsimp only [zLo, x₀]; rw [hxab])
          (by dsimp only [zLo, x₀]; rw [hxab]; exact (P.slabLeft_lt_slabRight b.1.1).le)
          (by dsimp only [zLo, yLo]; rw [h, P.yBotLeft_eq, ← hxab])⟩
    have hzHi_bd : zHi ∈ Q.boundary := by
      rw [← Q.toPolygonalDomain_boundary, P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion]
      rcases min_choice (P.yTopRight hgen a) (P.yTopLeft hgen b) with h | h
      · exact ⟨P.topEdge hgen a, P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen a)
          (P.slabLeft_lt_slabRight a.1.1).le le_rfl
          (by dsimp only [zHi, yHi]; rw [h, P.yTopRight_eq])⟩
      · exact ⟨P.topEdge hgen b, P.mem_edgeSet_of_slabEdge hgen (P.topEdge_mem_slabEdges hgen b)
          (by dsimp only [zHi, x₀]; rw [hxab])
          (by dsimp only [zHi, x₀]; rw [hxab]; exact (P.slabLeft_lt_slabRight b.1.1).le)
          (by dsimp only [zHi, yHi]; rw [h, P.yTopLeft_eq, ← hxab])⟩
    have hQ_int_eq : Q.interior = TauCeti.filledHull Q.boundary \ Q.boundary := by
      rw [SimplePolygonDomain.interior_eq_jordanInside]
      ext z; exact TauCeti.mem_jordanInside_iff
    have hfrontier : frontier Q.interior = Q.boundary := by
      rw [hQ_int_eq]; exact Q.isJordanCurve_boundary.frontier_filledHull_sdiff
    have hγ_crosscut : (Path.segment zLo zHi).IsCrosscut Q.interior := by
      rw [Path.isCrosscut_def]
      refine ⟨Path.segment_injective_of_ne hzne, hfrontier.symm ▸ hzLo_bd,
        hfrontier.symm ▸ hzHi_bd, fun t ht ↦ ?_⟩
      have ht0 : (0 : ℝ) < t := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hseg_eq : Path.segment zLo zHi t = (1 - (t : ℝ)) • zLo + (t : ℝ) • zHi := by
        have h1 : Path.segment zLo zHi t = (Path.segment zLo zHi).extend (t : ℝ) :=
          ((Path.segment zLo zHi).extend_extends' t).symm
        rw [h1, Path.eqOn_extend_segment zLo zHi t.2, AffineMap.lineMap_apply_module]
      have hre : (Path.segment zLo zHi t).re = x₀ := by
        rw [hseg_eq]; simp [Complex.real_smul, zLo, zHi]; ring
      have him : (Path.segment zLo zHi t).im = (1 - (t : ℝ)) * yLo + (t : ℝ) * yHi := by
        rw [hseg_eq]; simp [Complex.real_smul, zLo, zHi]
      have hmem_port : Path.segment zLo zHi t ∈ P.openPortal hgen a b :=
        (P.mem_openPortal_iff hgen a b _).mpr ⟨hre,
          by rw [him]; change yLo < _; nlinarith,
          by rw [him]; change _ < yHi; nlinarith⟩
      rw [← Q.toPolygonalDomain_interiorFreeSpace]
      exact (P.openPortal_mem_interior_and_nhds hgen hab hmem_port).1
    have hQ_open : IsOpen Q.interior := by
      rw [SimplePolygonDomain.interior_eq_jordanInside]
      exact Q.isJordanCurve_boundary.isOpen_jordanInside
    have hQ_sc : IsSimplyConnected Q.interior := by
      rw [hQ_int_eq]
      exact Q.isJordanCurve_boundary.isJordanDomain_filledHull_sdiff.isSimplyConnected
    have hnot_preconn : ¬ IsPreconnected (Q.interior \ Set.range (Path.segment zLo zHi)) :=
      hγ_crosscut.not_isPreconnected_sdiff_range hQ_open hQ_sc
    have hsdiff_eq : Q.interior \ Set.range (Path.segment zLo zHi) =
        P.interiorFreeSpace \ P.openPortal hgen a b := by
      rw [← Q.toPolygonalDomain_interiorFreeSpace, Path.range_segment]
      ext z
      simp only [Set.mem_sdiff]
      refine and_congr_right fun hzI ↦ not_congr ?_
      constructor
      · rintro ⟨s₁, s₂, hs₁, hs₂, hs12, hzeq⟩
        subst hzeq
        have hre : (s₁ • zLo + s₂ • zHi).re = x₀ := by
          simp [Complex.real_smul, zLo, zHi, ← add_mul, hs12]
        have him : (s₁ • zLo + s₂ • zHi).im = s₁ * yLo + s₂ * yHi := by
          simp [Complex.real_smul, zLo, zHi]
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
        · have hs₂1 : s₂ = 1 := by linarith
          subst hs₂1
          simp only [zero_smul, one_smul, zero_add] at hzI
          exact (Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hzI
            (Q.toPolygonalDomain_boundary ▸ hzHi_bd)).elim
        · rcases eq_or_lt_of_le hs₂ with rfl | hs₂'
          · have hs₁1 : s₁ = 1 := by linarith
            subst hs₁1
            simp only [one_smul, zero_smul, add_zero] at hzI
            exact (Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hzI
              (Q.toPolygonalDomain_boundary ▸ hzLo_bd)).elim
          · exact (P.mem_openPortal_iff hgen a b _).mpr ⟨hre,
              by rw [him]; change yLo < _;
                 have h1 : s₁ * yLo + s₂ * yLo = yLo := by rw [← add_mul, hs12, one_mul]
                 nlinarith,
              by rw [him]; change _ < yHi;
                 have h1 : s₁ * yHi + s₂ * yHi = yHi := by rw [← add_mul, hs12, one_mul]
                 nlinarith⟩
      · intro hp
        have hp' := (P.mem_openPortal_iff hgen a b z).mp hp
        let t : ℝ := (z.im - yLo) / (yHi - yLo)
        refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
        · have : t ≤ 1 := (div_le_one (sub_pos.mpr hylt)).mpr (by linarith [hp'.2.2])
          linarith
        · exact div_nonneg (by linarith [hp'.2.1]) (sub_pos.mpr hylt).le
        · apply Complex.ext
          · simp [Complex.real_smul, zLo, zHi, hp'.1]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, zLo, zHi]
            have hne : yHi - yLo ≠ 0 := (sub_pos.mpr hylt).ne'
            dsimp only [t]; field_simp; ring
    rw [hsdiff_eq] at hnot_preconn
    -- Now prove `S := P.interiorFreeSpace \ P.openPortal hgen a b` IS preconnected via `hG'_conn`.
    apply hnot_preconn
    let S : Set ℂ := P.interiorFreeSpace \ P.openPortal hgen a b
    let z₀ : ℂ := P.trapCenter hgen a
    have hopen_sub : ∀ τ : P.ActiveTrap hgen, P.openTrap hgen τ ⊆ S := by
      intro τ z hz
      refine ⟨P.openTrap_subset_interiorFreeSpace hgen τ hz, fun hp ↦ ?_⟩
      have hz' := (P.mem_openTrap_iff hgen τ z).mp hz
      have hp' := (P.mem_openPortal_iff hgen a b z).mp hp
      have hxc : z.re ∈ P.xCoords := hp'.1 ▸ P.slabRight_mem_xCoords a.1.1
      exact P.notMem_xCoords_of_mem_slab τ.1.1 hz'.1 hz'.2.1 hxc
    have hz₀_mem : z₀ ∈ S := hopen_sub a (P.trapCenter_mem_openTrap hgen a)
    have hport_disj : ∀ {u v : P.ActiveTrap hgen}, P.trapRightAdj hgen u v →
        s(u, v) ≠ s(a, b) → P.openPortal hgen u v ⊆ S := by
      intro u v huv hne z hz
      refine ⟨(P.openPortal_mem_interior_and_nhds hgen huv hz).1, fun hab_z ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := P.eq_of_mem_openPortal_inter hgen huv hab hz hab_z
      exact hne rfl
    have hpair_preconn : ∀ {u v : P.ActiveTrap hgen}, P.trapRightAdj hgen u v →
        s(u, v) ≠ s(a, b) →
        IsPreconnected (P.openTrap hgen u ∪ P.openPortal hgen u v ∪ P.openTrap hgen v) := by
      intro u v huv _
      have hm := P.portalMid_mem_openPortal hgen huv
      have hm' := (P.mem_openPortal_iff hgen u v _).mp hm
      have hm_cl : P.portalMid hgen u v ∈ P.closedPortal hgen u v :=
        (P.mem_closedPortal_iff hgen u v _).mpr ⟨hm'.1, hm'.2.1.le, hm'.2.2.le⟩
      have hm_cl_u : P.portalMid hgen u v ∈ closure (P.openTrap hgen u) := by
        rw [P.closure_openTrap hgen u]
        exact (P.closedPortal_eq_inter_closedTrap hgen huv ▸ hm_cl).1
      have hm_cl_v : P.portalMid hgen u v ∈ closure (P.openTrap hgen v) := by
        rw [P.closure_openTrap hgen v]
        exact (P.closedPortal_eq_inter_closedTrap hgen huv ▸ hm_cl).2
      have hport_conv : Convex ℝ (P.openPortal hgen u v) := by
        intro x hx y hy s₁ s₂ hs₁ hs₂ hs12
        have hx' := (P.mem_openPortal_iff hgen u v x).mp hx
        have hy' := (P.mem_openPortal_iff hgen u v y).mp hy
        have hre : (s₁ • x + s₂ • y).re = P.slabRight u.1.1 := by
          simp [Complex.real_smul, hx'.1, hy'.1, ← add_mul, hs12]
        have him : (s₁ • x + s₂ • y).im = s₁ * x.im + s₂ * y.im := by simp [Complex.real_smul]
        refine (P.mem_openPortal_iff hgen u v _).mpr ⟨hre, ?_, ?_⟩
        · rw [him]
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have : s₂ = 1 := by linarith
            subst this; simpa using hy'.2.1
          · have h1 : s₁ * max (P.yBotRight hgen u) (P.yBotLeft hgen v) +
                s₂ * max (P.yBotRight hgen u) (P.yBotLeft hgen v) =
                max (P.yBotRight hgen u) (P.yBotLeft hgen v) := by rw [← add_mul, hs12, one_mul]
            nlinarith [hx'.2.1, hy'.2.1]
        · rw [him]
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have : s₂ = 1 := by linarith
            subst this; simpa using hy'.2.2
          · have h1 : s₁ * min (P.yTopRight hgen u) (P.yTopLeft hgen v) +
                s₂ * min (P.yTopRight hgen u) (P.yTopLeft hgen v) =
                min (P.yTopRight hgen u) (P.yTopLeft hgen v) := by rw [← add_mul, hs12, one_mul]
            nlinarith [hx'.2.2, hy'.2.2]
      have h1 : IsPreconnected (P.openTrap hgen u ∪ {P.portalMid hgen u v}) :=
        (P.convex_openTrap hgen u).isPreconnected.subset_closure Set.subset_union_left
          (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hm_cl_u))
      have h2 : IsPreconnected
          ((P.openTrap hgen u ∪ {P.portalMid hgen u v}) ∪ P.openPortal hgen u v) :=
        h1.union' ⟨P.portalMid hgen u v, Or.inr rfl, hm⟩ hport_conv.isPreconnected
      have heq1 : (P.openTrap hgen u ∪ {P.portalMid hgen u v}) ∪ P.openPortal hgen u v =
          P.openTrap hgen u ∪ P.openPortal hgen u v := by
        ext w; simp only [Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rcases h with (h | rfl) | h; exacts [Or.inl h, Or.inr hm, Or.inr h],
          fun h ↦ by rcases h with h | h; exacts [Or.inl (Or.inl h), Or.inr h]⟩
      rw [heq1] at h2
      have h3 : IsPreconnected (P.openTrap hgen v ∪ {P.portalMid hgen u v}) :=
        (P.convex_openTrap hgen v).isPreconnected.subset_closure Set.subset_union_left
          (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hm_cl_v))
      have h4 := h2.union' ⟨P.portalMid hgen u v, Or.inr hm, Or.inr rfl⟩ h3
      have heq2 : (P.openTrap hgen u ∪ P.openPortal hgen u v) ∪
          (P.openTrap hgen v ∪ {P.portalMid hgen u v}) =
          P.openTrap hgen u ∪ P.openPortal hgen u v ∪ P.openTrap hgen v := by
        ext w; simp only [Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by
            rcases h with (h | h) | (h | rfl)
            exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h, Or.inl (Or.inr hm)],
          fun h ↦ by
            rcases h with (h | h) | h
            exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inl h)]⟩
      rwa [heq2] at h4
    have hcomp_all : S ⊆ connectedComponentIn S z₀ := by
      have hwalk_comp : ∀ {u v : P.ActiveTrap hgen}, (G.deleteEdges {s(a, b)}).Walk u v →
          P.trapCenter hgen u ∈ connectedComponentIn S z₀ →
          P.trapCenter hgen v ∈ connectedComponentIn S z₀ := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons u v t huv rest ih =>
          intro hu
          rw [SimpleGraph.deleteEdges_adj] at huv
          have hne : s(u, v) ≠ s(a, b) := by simpa using huv.2
          have hstep : P.trapCenter hgen v ∈ connectedComponentIn S (P.trapCenter hgen u) := by
            rcases (P.trapGraph_adj_iff hgen u v).mp huv.1 with hr | hl
            · have hsub : P.openTrap hgen u ∪ P.openPortal hgen u v ∪ P.openTrap hgen v ⊆ S :=
                Set.union_subset (Set.union_subset (hopen_sub u) (hport_disj hr hne)) (hopen_sub v)
              exact (hpair_preconn hr hne).subset_connectedComponentIn
                (Or.inl (Or.inl (P.trapCenter_mem_openTrap hgen u))) hsub
                (Or.inr (P.trapCenter_mem_openTrap hgen v))
            · have hne' : s(v, u) ≠ s(a, b) := by rwa [Sym2.eq_swap]
              have hsub : P.openTrap hgen v ∪ P.openPortal hgen v u ∪ P.openTrap hgen u ⊆ S :=
                Set.union_subset (Set.union_subset (hopen_sub v) (hport_disj hl hne')) (hopen_sub u)
              exact (hpair_preconn hl hne').subset_connectedComponentIn
                (Or.inr (P.trapCenter_mem_openTrap hgen u)) hsub
                (Or.inl (Or.inl (P.trapCenter_mem_openTrap hgen v)))
          have hv : P.trapCenter hgen v ∈ connectedComponentIn S z₀ := by
            rw [← connectedComponentIn_eq hu] at hstep; exact hstep
          exact ih hv
      have hcenter_in : ∀ τ : P.ActiveTrap hgen, P.trapCenter hgen τ ∈ connectedComponentIn S z₀ :=
        fun τ ↦ by
          obtain ⟨w⟩ := hG'_conn a τ
          exact hwalk_comp w (mem_connectedComponentIn hz₀_mem)
      intro z hz
      rcases P.mem_openTrap_or_openPortal_of_mem_interiorFreeSpace hgen hz.1 with
        ⟨τ, hτ⟩ | ⟨u, v, huv, hp⟩
      · have h1 : z ∈ connectedComponentIn S (P.trapCenter hgen τ) :=
          (P.convex_openTrap hgen τ).isPreconnected.subset_connectedComponentIn
            (P.trapCenter_mem_openTrap hgen τ) (hopen_sub τ) hτ
        rwa [← connectedComponentIn_eq (hcenter_in τ)] at h1
      · have hne : s(u, v) ≠ s(a, b) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz.2 hp
          · have huv' := ((P.trapRightAdj_iff hgen u v).mp huv).1
            have hab1 := ((P.trapRightAdj_iff hgen v u).mp hab).1
            omega
        have hsub : P.openTrap hgen u ∪ P.openPortal hgen u v ∪ P.openTrap hgen v ⊆ S :=
          Set.union_subset (Set.union_subset (hopen_sub u) (hport_disj huv hne)) (hopen_sub v)
        have h1 : z ∈ connectedComponentIn S (P.trapCenter hgen u) :=
          (hpair_preconn huv hne).subset_connectedComponentIn
            (Or.inl (Or.inl (P.trapCenter_mem_openTrap hgen u))) hsub (Or.inl (Or.inr hp))
        rwa [← connectedComponentIn_eq (hcenter_in u)] at h1
    have hcomp_eq : S = connectedComponentIn S z₀ :=
      Set.Subset.antisymm hcomp_all (connectedComponentIn_subset S z₀)
    change IsPreconnected S
    rw [hcomp_eq]
    exact isPreconnected_connectedComponentIn

end SimplePolygonTree

/-! ### 4. Clean Tree Subregions and Conversion to `TrapTreeRegion` -/

section CleanTreeSubregion

/-- A subset `A` of active trapezoids of `(P, hgen)` is a **clean tree subregion** if its induced
subgraph in `P.trapGraph hgen` is a tree and the closed-trapezoid star of every point `z : ℂ`
inside `A` is preconnected. -/
structure PolygonalDomain.IsCleanTreeSubregion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (A : Set (P.ActiveTrap hgen)) : Prop where
  isTree : ((P.trapGraph hgen).induce A).IsTree
  star_preconnected : ∀ z : ℂ,
    (((P.trapGraph hgen).induce A).induce {τ : A | z ∈ P.closedTrap hgen τ.1}).Preconnected

/-- On any generic simple polygon `Q`, `A = Set.univ` is a clean tree subregion. -/
theorem SimplePolygonDomain.isCleanTreeSubregion_univ (Q : SimplePolygonDomain)
    (hgen : Q.toPolygonalDomain.HasGenericVertices) :
    Q.toPolygonalDomain.IsCleanTreeSubregion hgen Set.univ := by
  set P := Q.toPolygonalDomain
  have hiso : ((P.trapGraph hgen).induce Set.univ) ≃g P.trapGraph hgen :=
    { toEquiv := Equiv.Set.univ _
      map_rel_iff' := by intro a b; rfl }
  refine ⟨hiso.isTree_iff.mpr (Q.isTree_trapGraph hgen), fun z ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨w⟩ := P.isPreconnected_starTraps hgen z ⟨a.1, ha⟩ ⟨b.1, hb⟩
  let f : ((P.trapGraph hgen).induce {τ : P.ActiveTrap hgen | z ∈ P.closedTrap hgen τ}) →g
      (((P.trapGraph hgen).induce Set.univ).induce
        {τ : (Set.univ : Set (P.ActiveTrap hgen)) | z ∈ P.closedTrap hgen τ.1}) :=
    { toFun := fun x ↦ ⟨⟨x.1, trivial⟩, x.2⟩
      map_rel' := fun h ↦ h }
  exact ⟨w.map f⟩

/-- Every singleton `{τ}` is a clean tree subregion of any generic polygonal domain. -/
theorem PolygonalDomain.isCleanTreeSubregion_singleton (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) (τ : P.ActiveTrap hgen) :
    P.IsCleanTreeSubregion hgen {τ} := by
  have : Nonempty ({τ} : Set (P.ActiveTrap hgen)) := ⟨⟨τ, Set.mem_singleton τ⟩⟩
  refine ⟨⟨SimpleGraph.Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, fun u c hc ↦ ?_⟩,
    fun z ⟨a, _⟩ ⟨b, _⟩ ↦ ?_⟩
  · have ha' : a = τ := Set.mem_singleton_iff.mp ha
    have hb' : b = τ := Set.mem_singleton_iff.mp hb
    subst ha' hb'
    exact SimpleGraph.Reachable.refl _
  · cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ huv _ =>
      have hu : u.1 = τ := Set.mem_singleton_iff.mp u.2
      have hv : v.1 = τ := Set.mem_singleton_iff.mp v.2
      have : u = v := Subtype.ext (hu.trans hv.symm)
      subst this
      exact (P.trapGraph hgen).loopless.irrefl u.1 huv
  · have ha : a.1 = τ := Set.mem_singleton_iff.mp a.2
    have hb : b.1 = τ := Set.mem_singleton_iff.mp b.2
    have : a = b := Subtype.ext (ha.trans hb.symm)
    subst this
    exact SimpleGraph.Reachable.refl _

/-- Any connected subset `A` of a spanning tree `T ≤ P.trapGraph hgen` that avoids all endpoints of
non-tree edges `E(trapGraph) \ E(T)` is a clean tree subregion! -/
theorem PolygonalDomain.isCleanTreeSubregion_of_tree_avoiding_chord_endpoints (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {T : SimpleGraph (P.ActiveTrap hgen)}
    (hT_tree : T.IsTree) (hT_le : T ≤ P.trapGraph hgen)
    {A : Set (P.ActiveTrap hgen)} (hA_conn : (T.induce A).Connected)
    (hA_no_chord : ∀ u ∈ A, ∀ v : P.ActiveTrap hgen, (P.trapGraph hgen).Adj u v → T.Adj u v) :
    P.IsCleanTreeSubregion hgen A := by
  have hind_eq : (P.trapGraph hgen).induce A = T.induce A := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun h ↦ hA_no_chord u hu v h, fun h ↦ hT_le h⟩
  have hA_tree : ((P.trapGraph hgen).induce A).IsTree := by
    rw [hind_eq]
    refine ⟨hA_conn, fun u c hc ↦ ?_⟩
    exact hT_tree.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := T) A).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := T) A).injective)
  refine ⟨hA_tree, fun z ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  by_cases hab : a.1 = b.1
  · have : a = b := Subtype.ext hab
    subst this; exact SimpleGraph.Reachable.refl _
  rcases P.starTraps_diam_le_two hgen ha hb with hEq | hadj | ⟨σ, hσ, h1, h2⟩
  · exact (hab hEq).elim
  · exact SimpleGraph.Adj.reachable hadj
  · have h1T : T.Adj a.1 σ := hA_no_chord a.1 a.2 σ h1
    have h2T : T.Adj σ b.1 := (hA_no_chord b.1 b.2 σ h2.symm).symm
    have hσA : σ ∈ A := by
      obtain ⟨wA⟩ := hA_conn a b
      let pA := wA.toPath
      let pA_T : T.Walk a.1 b.1 := pA.1.map (SimpleGraph.Embedding.induce A).toHom
      have hpA_path : pA_T.IsPath := pA.2.map (SimpleGraph.Embedding.induce (G := T) A).injective
      let p2 : T.Walk a.1 b.1 := SimpleGraph.Walk.cons h1T (SimpleGraph.Walk.cons h2T .nil)
      have hp2_path : p2.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        simp only [p2, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true]
        exact ⟨⟨T.ne_of_adj h1T, hab⟩, T.ne_of_adj h2T, not_false⟩
      have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hT_tree).2 a.1 b.1
      have heq_p : p2 = pA_T := huniq.unique hp2_path hpA_path
      have hσ_supp : σ ∈ pA_T.support := by
        rw [← heq_p]; simp [p2]
      have hσ_map : σ ∈ pA.1.support.map (SimpleGraph.Embedding.induce (G := T) A).toHom := by
        rwa [← SimpleGraph.Walk.support_map]
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hσ_map
      exact hx ▸ x.2
    exact (SimpleGraph.Adj.reachable
      (show (((P.trapGraph hgen).induce A).induce _).Adj ⟨a, ha⟩ ⟨⟨σ, hσA⟩, hσ⟩ from h1)).trans
      (SimpleGraph.Adj.reachable
      (show (((P.trapGraph hgen).induce A).induce _).Adj ⟨⟨σ, hσA⟩, hσ⟩ ⟨b, hb⟩ from h2))

/-- Convert any clean tree subregion `(P, hgen, A)` into a `TrapTreeRegion`. -/
noncomputable def PolygonalDomain.IsCleanTreeSubregion.toTrapTreeRegion {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} {A : Set (P.ActiveTrap hgen)}
    (hA : P.IsCleanTreeSubregion hgen A) : TrapTreeRegion := by
  classical
  let _ : Fintype ↥A := Fintype.ofFinite _
  let trapFn : ↥A → ClosedVertTrap := fun τ ↦
    { xL := P.slabLeft τ.1.1.1
      xR := P.slabRight τ.1.1.1
      hx := P.slabLeft_lt_slabRight τ.1.1.1
      yBot := P.edgeY (P.botEdge hgen τ.1)
      yTop := P.edgeY (P.topEdge hgen τ.1)
      continuous_yBot := P.continuous_edgeY _
      continuous_yTop := P.continuous_edgeY _
      yBot_aff := P.edgeY_convex_comb _
      yTop_aff := P.edgeY_convex_comb _
      hle := fun x hx ↦ by
        rw [P.botEdge_eq_slabEdge hgen τ.1 (by have := τ.1.1.2.2; omega),
          P.topEdge_eq_slabEdge hgen τ.1 (by have := τ.1.1.2.2; omega)]
        exact P.slabEdge_mono_Icc hgen τ.1.1.1
          (Fin.le_def.mpr (by dsimp only; omega)) hx.1 hx.2 }
  let rAdj : ↥A → ↥A → Prop := fun u v ↦ P.trapRightAdj hgen u.1 v.1
  have hrAdj_x : ∀ {u v : ↥A}, rAdj u v → (trapFn u).xR = (trapFn v).xL := fun h ↦
    P.slabRight_eq_slabLeft_succ ((P.trapRightAdj_iff hgen _ _).mp h).1
  have hgraph_eq : trapTreeGraphOf trapFn rAdj hrAdj_x = (P.trapGraph hgen).induce A := by
    ext u v
    rw [trapTreeGraphOf_adj_iff]
    exact (P.trapGraph_adj_iff hgen u.1 v.1).symm
  have htoSet_eq : ∀ τ : ↥A, (trapFn τ).toSet = P.closedTrap hgen τ.1 := fun τ ↦ by
    ext z; rw [ClosedVertTrap.mem_toSet_iff, P.mem_closedTrap_iff]
  exact
    { V := ↥A
      fintypeV := inferInstance
      decEqV := inferInstance
      trap := trapFn
      rightAdj := rAdj
      rightAdj_x := hrAdj_x
      rightAdj_nonempty := fun h ↦ by
        dsimp only [trapFn]
        rw [← P.yBotRight_eq, ← P.yBotLeft_eq, ← P.yTopRight_eq, ← P.yTopLeft_eq]
        exact ((P.trapRightAdj_iff hgen _ _).mp h).2.le
      isTree := hgraph_eq.symm ▸ hA.isTree
      leftDeg_le_two := fun v ↦ by
        have hinj : Set.InjOn Subtype.val {u : ↥A | rAdj u v} := fun _ _ _ _ h ↦ Subtype.ext h
        have hsub : Subtype.val '' {u : ↥A | rAdj u v} ⊆
            {u : P.ActiveTrap hgen | P.trapRightAdj hgen u v.1} := by
          rintro _ ⟨u, hu, rfl⟩; exact hu
        rw [← hinj.ncard_image]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (P.ncard_leftNeighbors_le_two hgen v.1)
      rightDeg_le_two := fun u ↦ by
        have hinj : Set.InjOn Subtype.val {v : ↥A | rAdj u v} := fun _ _ _ _ h ↦ Subtype.ext h
        have hsub : Subtype.val '' {v : ↥A | rAdj u v} ⊆
            {v : P.ActiveTrap hgen | P.trapRightAdj hgen u.1 v} := by
          rintro _ ⟨v, hv, rfl⟩; exact hv
        rw [← hinj.ncard_image]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (P.ncard_rightNeighbors_le_two hgen u.1)
      star_preconnected := fun z ↦ by
        have hset : {v : ↥A | z ∈ (trapFn v).toSet} = {v : ↥A | z ∈ P.closedTrap hgen v.1} := by
          ext v; simp [htoSet_eq]
        rw [hgraph_eq, hset]
        exact hA.star_preconnected z }

theorem PolygonalDomain.IsCleanTreeSubregion.toTrapTreeRegion_region {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} {A : Set (P.ActiveTrap hgen)}
    (hA : P.IsCleanTreeSubregion hgen A) :
    hA.toTrapTreeRegion.region = P.subRegion hgen A := by
  ext z
  rw [TrapTreeRegion.mem_region_iff, P.mem_subRegion_iff]
  constructor
  · rintro ⟨⟨τ, hτA⟩, hz⟩
    rw [ClosedVertTrap.mem_toSet_iff] at hz
    exact ⟨τ, hτA, (P.mem_closedTrap_iff hgen τ z).mpr hz⟩
  · rintro ⟨τ, hτA, hz⟩
    refine ⟨⟨τ, hτA⟩, ?_⟩
    rw [ClosedVertTrap.mem_toSet_iff]
    exact (P.mem_closedTrap_iff hgen τ z).mp hz

theorem SimplePolygonDomain.toTrapTreeRegion_region (Q : SimplePolygonDomain)
    (hgen : Q.toPolygonalDomain.HasGenericVertices) :
    (Q.isCleanTreeSubregion_univ hgen).toTrapTreeRegion.region = Q.region := by
  rw [(Q.isCleanTreeSubregion_univ hgen).toTrapTreeRegion_region,
    Q.toPolygonalDomain.subRegion_univ hgen, Q.toPolygonalDomain_freeSpace]

end CleanTreeSubregion

end Papers.arxiv_2103_05931
