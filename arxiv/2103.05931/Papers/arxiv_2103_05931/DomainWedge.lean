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


public import Papers.arxiv_2103_05931.DomainSweepDeg

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local-Extremum Wedge Dichotomy for Vertical Trapezoidal Decomposition

This module proves the degenerate-wedge characterizations (`yBotRight_eq_yTopRight_iff`,
`yBotLeft_eq_yTopLeft_iff`), adjacent-slot placement (`localMin_wedge_slot`, `localMax_wedge_slot`),
and wedge-activation dichotomy (`localMin_wedge_active_of_not_left`,
`localMax_wedge_active_of_not_right`) at local `x`-extrema of a generic polygonal domain.
-/

public section

namespace Papers.arxiv_2103_05931

/-- An active trapezoid in slab `sL` has `yBotRight = yTopRight` iff its bottom and top edges are
`{v, prevVertIdx v}` (the unique left wedge at `v`). -/
lemma yBotRight_eq_yTopRight_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    {τ₁ : P.ActiveTrap hgen} (hτ₁ : τ₁.1.1 = sL) :
    P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ ↔
      ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) = {v, P.prevVertIdx v} := by
  have hne : P.botEdge hgen τ₁ ≠ P.topEdge hgen τ₁ := fun h ↦ by
    have hlt := P.slabEdge_strictMono_mid hgen τ₁.1.1
      (j₁ := ⟨τ₁.1.2.1, by have := τ₁.1.2.2; omega⟩)
      (j₂ := ⟨τ₁.1.2.1 + 1, by have := τ₁.1.2.2; omega⟩)
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    rw [← P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega),
      ← P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega), h] at hlt
    exact lt_irrefl _ hlt
  constructor
  · intro heq
    rw [P.yBotRight_eq, P.yTopRight_eq, hτ₁] at heq
    let z : ℂ := ⟨P.slabRight sL, P.edgeY (P.botEdge hgen τ₁) (P.slabRight sL)⟩
    have hz1 : z ∈ P.edgeSet (P.botEdge hgen τ₁) :=
      P.mem_edgeSet_of_slabEdge hgen (hτ₁ ▸ P.botEdge_mem_slabEdges hgen τ₁)
        (P.slabLeft_lt_slabRight sL).le le_rfl rfl
    have hz2 : z ∈ P.edgeSet (P.topEdge hgen τ₁) :=
      P.mem_edgeSet_of_slabEdge hgen (hτ₁ ▸ P.topEdge_mem_slabEdges hgen τ₁)
        (P.slabLeft_lt_slabRight sL).le le_rfl heq
    obtain ⟨w, hw⟩ := P.exists_vert_of_mem_edgeSet_inter hne hz1 hz2
    have hwv : w = v := hgen.injective_vert_re
      (by dsimp only; rw [hv_re]; exact (congrArg Complex.re hw).symm)
    subst hwv
    have h1 := P.only_two_edges_at_vert w (hw ▸ hz1)
    have h2 := P.only_two_edges_at_vert w (hw ▸ hz2)
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
    · exact (hne (h1.trans h2.symm)).elim
  · intro hset
    have h1 : P.botEdge hgen τ₁ = v ∨ P.botEdge hgen τ₁ = P.prevVertIdx v := by
      have hm : P.botEdge hgen τ₁ ∈ ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) :=
        Or.inl rfl
      rwa [hset] at hm
    have h2 : P.topEdge hgen τ₁ = v ∨ P.topEdge hgen τ₁ = P.prevVertIdx v := by
      have hm : P.topEdge hgen τ₁ ∈ ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) :=
        Or.inr rfl
      rwa [hset] at hm
    rw [P.yBotRight_eq, P.yTopRight_eq, hτ₁, ← hv_re]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [h1, h2, (P.edgeY_at_vert_eq hgen v).1, (P.edgeY_at_vert_eq hgen v).2]

/-- Mirror of `yBotRight_eq_yTopRight_iff` on the left side of slab `sR`. -/
lemma yBotLeft_eq_yTopLeft_iff (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sR : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabLeft sR)
    {τ₂ : P.ActiveTrap hgen} (hτ₂ : τ₂.1.1 = sR) :
    P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ ↔
      ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) = {v, P.prevVertIdx v} := by
  have hne : P.botEdge hgen τ₂ ≠ P.topEdge hgen τ₂ := fun h ↦ by
    have hlt := P.slabEdge_strictMono_mid hgen τ₂.1.1
      (j₁ := ⟨τ₂.1.2.1, by have := τ₂.1.2.2; omega⟩)
      (j₂ := ⟨τ₂.1.2.1 + 1, by have := τ₂.1.2.2; omega⟩)
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    rw [← P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega),
      ← P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega), h] at hlt
    exact lt_irrefl _ hlt
  constructor
  · intro heq
    rw [P.yBotLeft_eq, P.yTopLeft_eq, hτ₂] at heq
    let z : ℂ := ⟨P.slabLeft sR, P.edgeY (P.botEdge hgen τ₂) (P.slabLeft sR)⟩
    have hz1 : z ∈ P.edgeSet (P.botEdge hgen τ₂) :=
      P.mem_edgeSet_of_slabEdge hgen (hτ₂ ▸ P.botEdge_mem_slabEdges hgen τ₂)
        le_rfl (P.slabLeft_lt_slabRight sR).le rfl
    have hz2 : z ∈ P.edgeSet (P.topEdge hgen τ₂) :=
      P.mem_edgeSet_of_slabEdge hgen (hτ₂ ▸ P.topEdge_mem_slabEdges hgen τ₂)
        le_rfl (P.slabLeft_lt_slabRight sR).le heq
    obtain ⟨w, hw⟩ := P.exists_vert_of_mem_edgeSet_inter hne hz1 hz2
    have hwv : w = v := hgen.injective_vert_re
      (by dsimp only; rw [hv_re]; exact (congrArg Complex.re hw).symm)
    subst hwv
    have h1 := P.only_two_edges_at_vert w (hw ▸ hz1)
    have h2 := P.only_two_edges_at_vert w (hw ▸ hz2)
    ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
    · exact (hne (h1.trans h2.symm)).elim
  · intro hset
    have h1 : P.botEdge hgen τ₂ = v ∨ P.botEdge hgen τ₂ = P.prevVertIdx v := by
      have hm : P.botEdge hgen τ₂ ∈ ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) :=
        Or.inl rfl
      rwa [hset] at hm
    have h2 : P.topEdge hgen τ₂ = v ∨ P.topEdge hgen τ₂ = P.prevVertIdx v := by
      have hm : P.topEdge hgen τ₂ ∈ ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) :=
        Or.inr rfl
      rwa [hset] at hm
    rw [P.yBotLeft_eq, P.yTopLeft_eq, hτ₂, ← hv_re]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp only [h1, h2, (P.edgeY_at_vert_eq hgen v).1, (P.edgeY_at_vert_eq hgen v).2]

/-- At a local `x`-min vertex `v` (`x_v < x_{u₁}` and `x_v < x_{u₂}`), the two incident edges
`v, prevVertIdx v` appear at consecutive indices `j_w` and `j_w + 1` in the right slab `sR`. -/
lemma localMin_wedge_slot (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sR : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabLeft sR)
    (hmin : (P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
      (P.vert v).re < (P.vert (P.prevVertIdx v)).re) :
    ∃ j_w : Fin ((P.slabEdges sR).card - 1),
      ({P.slabEdge hgen sR ⟨j_w.1, by omega⟩, P.slabEdge hgen sR ⟨j_w.1 + 1, by omega⟩} :
        Set P.VertIdx) = {v, P.prevVertIdx v} := by
  have hin : ∀ e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx), e ∈ P.slabEdges sR := by
    rintro e (he | he)
    · rw [he, P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        min_eq_left hmin.1.le, max_eq_right hmin.1.le, hv_re]
      refine ⟨le_rfl, ?_⟩
      obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
      have hs0 : sR.1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
      have hs1 : sR.1 + 1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
      have hlt := hmin.1
      rw [← hk, hv_re, P.slabLeft_eq_sortedX sR hs0] at hlt
      have hkl : sR.1 < k.1 := P.sortedX.lt_iff_lt.mp hlt
      rw [← hk, P.slabRight_eq_sortedX sR hs1]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
    · rw [he, P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        P.nextVertIdx_prevVertIdx, min_eq_right hmin.2.le, max_eq_left hmin.2.le, hv_re]
      refine ⟨le_rfl, ?_⟩
      obtain ⟨k, hk⟩ : (P.vert (P.prevVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.prevVertIdx v, rfl⟩
      have hs0 : sR.1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
      have hs1 : sR.1 + 1 < P.xCoords.card := by have := sR.2; have := P.numSlabs_eq; omega
      have hlt := hmin.2
      rw [← hk, hv_re, P.slabLeft_eq_sortedX sR hs0] at hlt
      have hkl : sR.1 < k.1 := P.sortedX.lt_iff_lt.mp hlt
      rw [← hk, P.slabRight_eq_sortedX sR hs1]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨k1, hk1⟩ := P.slabEdge_surj hgen sR (hin v (Or.inl rfl))
  obtain ⟨k2, hk2⟩ := P.slabEdge_surj hgen sR (hin (P.prevVertIdx v) (Or.inr rfl))
  have hk_ne : k1 ≠ k2 := fun h ↦ P.prevVertIdx_ne_self v (hk2.symm.trans (h ▸ hk1))
  have hconsec : ∀ a b : Fin (P.slabEdges sR).card,
      P.slabEdge hgen sR a ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      P.slabEdge hgen sR b ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      a.1 < b.1 → a.1 + 1 = b.1 := by
    intro a b ha hb hlt
    by_contra hne
    let c : Fin (P.slabEdges sR).card := ⟨a.1 + 1, by omega⟩
    have ha_y : P.edgeY (P.slabEdge hgen sR a) (P.slabLeft sR) = (P.vert v).im :=
      (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sR a)
        ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re).mpr ha
    have hb_y : P.edgeY (P.slabEdge hgen sR b) (P.slabLeft sR) = (P.vert v).im :=
      (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sR b)
        ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re).mpr hb
    have h1 := P.slabEdge_mono_Icc hgen sR (j₁ := a) (j₂ := c)
      (Fin.mk_le_mk.mpr (Nat.le_succ a.1)) le_rfl (P.slabLeft_lt_slabRight sR).le
    have h2 := P.slabEdge_mono_Icc hgen sR (j₁ := c) (j₂ := b)
      (Fin.mk_le_mk.mpr (by omega)) le_rfl (P.slabLeft_lt_slabRight sR).le
    have hc_y : P.edgeY (P.slabEdge hgen sR c) (P.slabLeft sR) = (P.vert v).im := by linarith
    have hc_in := (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sR c)
      ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re).mp hc_y
    have hca : P.slabEdge hgen sR c ≠ P.slabEdge hgen sR a := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sR (j₁ := a) (j₂ := c)
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
      rw [h] at this; exact lt_irrefl _ this
    have hcb : P.slabEdge hgen sR c ≠ P.slabEdge hgen sR b := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sR (j₁ := c) (j₂ := b)
        (Fin.mk_lt_mk.mpr (by omega))
      rw [h] at this; exact lt_irrefl _ this
    have hab : P.slabEdge hgen sR a ≠ P.slabEdge hgen sR b := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sR (j₁ := a) (j₂ := b) (Fin.mk_lt_mk.mpr hlt)
      rw [h] at this; exact lt_irrefl _ this
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc_in with hc | hc <;>
      first | exact hca (hc.trans ha.symm) | exact hcb (hc.trans hb.symm)
            | exact hab (ha.trans hb.symm)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
  · have hsucc := hconsec k1 k2 (Or.inl hk1) (Or.inr hk2) hlt
    refine ⟨⟨k1.1, by omega⟩, ?_⟩
    have h1 : (⟨k1.1, by omega⟩ : Fin (P.slabEdges sR).card) = k1 := Fin.ext rfl
    have h2 : (⟨k1.1 + 1, by omega⟩ : Fin (P.slabEdges sR).card) = k2 := Fin.ext hsucc
    rw [h1, h2, hk1, hk2]
  · have hsucc := hconsec k2 k1 (Or.inr hk2) (Or.inl hk1) hgt
    refine ⟨⟨k2.1, by omega⟩, ?_⟩
    have h1 : (⟨k2.1, by omega⟩ : Fin (P.slabEdges sR).card) = k2 := Fin.ext rfl
    have h2 : (⟨k2.1 + 1, by omega⟩ : Fin (P.slabEdges sR).card) = k1 := Fin.ext hsucc
    rw [h1, h2, hk1, hk2, Set.pair_comm]

/-- Mirror of `localMin_wedge_slot` at a local `x`-max vertex `v` in the left slab `sL`. -/
lemma localMax_wedge_slot (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    (hmax : (P.vert (P.nextVertIdx v)).re < (P.vert v).re ∧
      (P.vert (P.prevVertIdx v)).re < (P.vert v).re) :
    ∃ j_w : Fin ((P.slabEdges sL).card - 1),
      ({P.slabEdge hgen sL ⟨j_w.1, by omega⟩, P.slabEdge hgen sL ⟨j_w.1 + 1, by omega⟩} :
        Set P.VertIdx) = {v, P.prevVertIdx v} := by
  have hin : ∀ e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx), e ∈ P.slabEdges sL := by
    rintro e (he | he)
    · rw [he, P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        min_eq_right hmax.1.le, max_eq_left hmax.1.le, hv_re]
      refine ⟨?_, le_rfl⟩
      obtain ⟨k, hk⟩ : (P.vert (P.nextVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.nextVertIdx v, rfl⟩
      have hs0 : sL.1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hlt := hmax.1
      rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hlt
      have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hlt
      rw [← hk, P.slabLeft_eq_sortedX sL hs0]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
    · rw [he, P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, P.edgeXMin_eq_min, P.edgeXMax_eq_max,
        P.nextVertIdx_prevVertIdx, min_eq_left hmax.2.le, max_eq_right hmax.2.le, hv_re]
      refine ⟨?_, le_rfl⟩
      obtain ⟨k, hk⟩ : (P.vert (P.prevVertIdx v)).re ∈ Set.range P.sortedX := by
        rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨P.prevVertIdx v, rfl⟩
      have hs0 : sL.1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hs1 : sL.1 + 1 < P.xCoords.card := by have := sL.2; have := P.numSlabs_eq; omega
      have hlt := hmax.2
      rw [← hk, hv_re, P.slabRight_eq_sortedX sL hs1] at hlt
      have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hlt
      rw [← hk, P.slabLeft_eq_sortedX sL hs0]
      exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨k1, hk1⟩ := P.slabEdge_surj hgen sL (hin v (Or.inl rfl))
  obtain ⟨k2, hk2⟩ := P.slabEdge_surj hgen sL (hin (P.prevVertIdx v) (Or.inr rfl))
  have hk_ne : k1 ≠ k2 := fun h ↦ P.prevVertIdx_ne_self v (hk2.symm.trans (h ▸ hk1))
  have hconsec : ∀ a b : Fin (P.slabEdges sL).card,
      P.slabEdge hgen sL a ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      P.slabEdge hgen sL b ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      a.1 < b.1 → a.1 + 1 = b.1 := by
    intro a b ha hb hlt
    by_contra hne
    let c : Fin (P.slabEdges sL).card := ⟨a.1 + 1, by omega⟩
    have ha_y : P.edgeY (P.slabEdge hgen sL a) (P.slabRight sL) = (P.vert v).im :=
      (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sL a)
        ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re).mpr ha
    have hb_y : P.edgeY (P.slabEdge hgen sL b) (P.slabRight sL) = (P.vert v).im :=
      (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sL b)
        ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re).mpr hb
    have h1 := P.slabEdge_mono_Icc hgen sL (j₁ := a) (j₂ := c)
      (Fin.mk_le_mk.mpr (Nat.le_succ a.1)) (P.slabLeft_lt_slabRight sL).le le_rfl
    have h2 := P.slabEdge_mono_Icc hgen sL (j₁ := c) (j₂ := b)
      (Fin.mk_le_mk.mpr (by omega)) (P.slabLeft_lt_slabRight sL).le le_rfl
    have hc_y : P.edgeY (P.slabEdge hgen sL c) (P.slabRight sL) = (P.vert v).im := by linarith
    have hc_in := (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sL c)
      ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re).mp hc_y
    have hca : P.slabEdge hgen sL c ≠ P.slabEdge hgen sL a := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sL (j₁ := a) (j₂ := c)
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.1))
      rw [h] at this; exact lt_irrefl _ this
    have hcb : P.slabEdge hgen sL c ≠ P.slabEdge hgen sL b := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sL (j₁ := c) (j₂ := b)
        (Fin.mk_lt_mk.mpr (by omega))
      rw [h] at this; exact lt_irrefl _ this
    have hab : P.slabEdge hgen sL a ≠ P.slabEdge hgen sL b := fun h ↦ by
      have := P.slabEdge_strictMono_mid hgen sL (j₁ := a) (j₂ := b) (Fin.mk_lt_mk.mpr hlt)
      rw [h] at this; exact lt_irrefl _ this
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc_in with hc | hc <;>
      first | exact hca (hc.trans ha.symm) | exact hcb (hc.trans hb.symm)
            | exact hab (ha.trans hb.symm)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
  · have hsucc := hconsec k1 k2 (Or.inl hk1) (Or.inr hk2) hlt
    refine ⟨⟨k1.1, by omega⟩, ?_⟩
    have h1 : (⟨k1.1, by omega⟩ : Fin (P.slabEdges sL).card) = k1 := Fin.ext rfl
    have h2 : (⟨k1.1 + 1, by omega⟩ : Fin (P.slabEdges sL).card) = k2 := Fin.ext hsucc
    rw [h1, h2, hk1, hk2]
  · have hsucc := hconsec k2 k1 (Or.inr hk2) (Or.inl hk1) hgt
    refine ⟨⟨k2.1, by omega⟩, ?_⟩
    have h1 : (⟨k2.1, by omega⟩ : Fin (P.slabEdges sL).card) = k2 := Fin.ext rfl
    have h2 : (⟨k2.1 + 1, by omega⟩ : Fin (P.slabEdges sL).card) = k1 := Fin.ext hsucc
    rw [h1, h2, hk1, hk2, Set.pair_comm]

/-- At a local `x`-min vertex `v`, if `(v.re - t, v.im)` avoids `P.interiorFreeSpace` for small
`t > 0`, then the unique right wedge `openTrapRaw sR j_w` IS active (`⊆ P.interiorFreeSpace`). -/
lemma localMin_wedge_active_of_not_left (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sR : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabLeft sR)
    (hmin : (P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
      (P.vert v).re < (P.vert (P.prevVertIdx v)).re)
    {j_w : Fin ((P.slabEdges sR).card - 1)}
    (hjw : ({P.slabEdge hgen sR ⟨j_w.1, by omega⟩, P.slabEdge hgen sR ⟨j_w.1 + 1, by omega⟩} :
      Set P.VertIdx) = {v, P.prevVertIdx v})
    (hnot_left : ¬ (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      (⟨(P.vert v).re - t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace)) :
    P.openTrapRaw hgen sR j_w ⊆ P.interiorFreeSpace := by
  set z := P.vert v
  set e_bot := P.slabEdge hgen sR ⟨j_w.1, by omega⟩
  set e_top := P.slabEdge hgen sR ⟨j_w.1 + 1, by omega⟩
  have he_bt_pair : ({e_bot, e_top} : Set P.VertIdx) = {v, P.prevVertIdx v} := hjw
  have he_min : ∀ e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx), P.edgeXMin e = z.re := by
    rintro e (rfl | rfl)
    · rw [P.edgeXMin_eq_min, min_eq_left hmin.1.le]
    · rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, min_eq_right hmin.2.le]
  obtain ⟨r₁, hr₁_pos, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges v (P.prevVertIdx v)
    (fun e he ↦ P.only_two_edges_at_vert v he)
  -- Left half-ball `LHalf = ball z r₁ ∩ {w | w.re < z.re}` avoids `P.boundary`, hence is disjoint
  -- from `P.interiorFreeSpace` (else it would lie in `P.interiorFreeSpace`,
  -- contradicting `hnot_left`).
  let LHalf : Set ℂ := Metric.ball z r₁ ∩ {w : ℂ | w.re < z.re}
  have hLHalf_disj_bd : Disjoint LHalf P.boundary := by
    rw [Set.disjoint_left]
    intro w ⟨hw_ball, hw_lt⟩ hbd
    have hw_lt' : w.re < z.re := hw_lt
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
    obtain ⟨e, hwe⟩ := hbd
    by_cases h1 : e = v
    · rw [h1] at hwe
      have hle := ((P.mem_edgeSet_iff_eq_edgeY hgen v w).mp hwe).1.1
      rw [he_min v (Or.inl rfl)] at hle; linarith
    · by_cases h2 : e = P.prevVertIdx v
      · rw [h2] at hwe
        have hle := ((P.mem_edgeSet_iff_eq_edgeY hgen (P.prevVertIdx v) w).mp hwe).1.1
        rw [he_min (P.prevVertIdx v) (Or.inr rfl)] at hle; linarith
      · exact Set.disjoint_left.mp (hr₁_avoid e h1 h2) hw_ball hwe
  have hLHalf_disj_int : Disjoint LHalf P.interiorFreeSpace := by
    rw [Set.disjoint_left]
    intro w hwL hw_int
    have hsub := P.subset_interiorFreeSpace_of_preconnected_disjoint
      ((convex_ball z r₁).inter (convex_halfSpace_re_lt z.re)).isPreconnected hLHalf_disj_bd
      hwL hw_int
    apply hnot_left
    refine ⟨r₁, hr₁_pos, fun t ht ↦ hsub ⟨?_, by change z.re - t < z.re; linarith [ht.1]⟩⟩
    rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : ((⟨z.re - t, z.im⟩ : ℂ) - z).re = -t := by simp
    have him : ((⟨z.re - t, z.im⟩ : ℂ) - z).im = 0 := by simp
    rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq ht.1.le]
    exact ht.2
  -- Shrink `r ≤ min r₁ (slabRight sR - slabLeft sR)` so `w ∈ ball z r` with `w.re > z.re`
  -- has `w.re < slabRight sR`.
  let r := min (r₁ / 2) ((P.slabRight sR - P.slabLeft sR) / 2)
  have hr_pos : 0 < r := by
    have := P.slabLeft_lt_slabRight sR; dsimp only [r]; positivity
  -- Since `z ∈ P.boundary ⊆ closure P.interiorFreeSpace`, pick
  -- `w ∈ ball z r ∩ P.interiorFreeSpace`.
  have hz_cl : z ∈ closure P.interiorFreeSpace := by
    rw [P.closure_interiorFreeSpace]
    have hbd : z ∈ P.boundary := by
      rw [P.boundary_eq_iUnion_edgeSet]; exact Set.mem_iUnion.mpr ⟨v, P.vert_mem_edgeSet v⟩
    rw [PolygonalDomain.freeSpace_eq_sdiff]
    rw [PolygonalDomain.boundary_eq_union] at hbd
    rcases hbd with hout | hhole
    · refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hout, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro i hi
      have hsub := (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
        (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      have h1 : z ∈ TauCeti.jordanInside P.outer.boundary :=
        hsub (TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) h1 hout
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
      have hsub := (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
        (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _ (hsub (TauCeti.subset_filledHull hi)), ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _)
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj) hi
      · exact Set.disjoint_left.mp (P.holes_disjoint j i hji)
          (SimplePolygonDomain.region_eq_filledHull _ ▸
            TauCeti.jordanInside_subset_filledHull _
              (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj))
          (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hi)
  obtain ⟨w, hw_int, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl r hr_pos
  rw [dist_comm] at hw_dist
  have hw_ball1 : w ∈ Metric.ball z r₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hw_dist
  have hw_not_bd : w ∉ P.boundary :=
    Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hw_int
  have hw_re_gt : z.re < w.re := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Set.disjoint_left.mp hLHalf_disj_int ⟨hw_ball1, hlt⟩ hw_int
    · -- `w.re = z.re`, `w ≠ z` (since `w ∉ P.boundary`), so a tiny leftward step enters `LHalf`!
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace w hw_int
      let w' : ℂ := ⟨w.re - min (ρ / 2) ((r₁ - dist w z) / 2), w.im⟩
      have hd1 : 0 < r₁ - dist w z := sub_pos.mpr hw_ball1
      have hε_pos : 0 < min (ρ / 2) ((r₁ - dist w z) / 2) := by positivity
      have hw'_int : w' ∈ P.interiorFreeSpace := hρ_sub (by
        rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (w' - w).re = -min (ρ / 2) ((r₁ - dist w z) / 2) := by simp [w']
        have him : (w' - w).im = 0 := by simp [w']
        rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hε_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hw'_ball : w' ∈ Metric.ball z r₁ := by
        rw [Metric.mem_ball]
        have htri := dist_triangle w' w z
        have hd_w'w : dist w' w = min (ρ / 2) ((r₁ - dist w z) / 2) := by
          rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : (w' - w).re = -min (ρ / 2) ((r₁ - dist w z) / 2) := by simp [w']
          have him : (w' - w).im = 0 := by simp [w']
          rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hε_pos.le]
        have : dist w' w ≤ (r₁ - dist w z) / 2 := hd_w'w ▸ min_le_right _ _
        linarith
      exact Set.disjoint_left.mp hLHalf_disj_int
        ⟨hw'_ball, by change w.re - _ < z.re; linarith⟩ hw'_int
  have hw_re_lt : w.re < P.slabRight sR := by
    have habs : |w.re - z.re| ≤ dist w z := by
      rw [Complex.dist_eq]; exact Complex.abs_re_le_norm (w - z)
    have hlt_r : dist w z < r := hw_dist
    have hr_s : r ≤ (P.slabRight sR - P.slabLeft sR) / 2 := min_le_right _ _
    have := abs_le.mp habs
    linarith [P.slabLeft_lt_slabRight sR]
  -- Check `w` lies strictly between `e_bot` and `e_top` (else connect `w` to `LHalf`
  -- inside `ball z r₁` avoiding `P.boundary`, contradiction!).
  have hbt_in : e_bot ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) ∧
      e_top ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) :=
    ⟨he_bt_pair ▸ Or.inl rfl, he_bt_pair ▸ Or.inr rfl⟩
  have hnot_out_wedge : ∀ (e : P.VertIdx), e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      P.edgeY e w.re ≠ w.im := fun e he heq ↦ hw_not_bd (by
    rw [P.boundary_eq_iUnion_edgeSet]
    refine Set.mem_iUnion.mpr ⟨e, ?_⟩
    have he_sR : e ∈ P.slabEdges sR := by
      have : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ he
      rcases this with rfl | rfl <;> exact P.slabEdge_mem hgen sR _
    exact P.mem_edgeSet_of_slabEdge hgen he_sR (hv_re ▸ hw_re_gt.le) hw_re_lt.le heq.symm)
  -- Helper: the open connected region `ball z r₁ \ (edgeSet e_bot ∪ edgeSet e_top)` above `e_top`
  -- or below `e_bot` meets `LHalf`, so cannot contain `w`.
  have hw_gt_bot : P.edgeY e_bot w.re < w.im := by
    by_contra hle
    have hlt : w.im < P.edgeY e_bot w.re :=
      lt_of_le_of_ne (not_lt.mp hle) (hnot_out_wedge e_bot hbt_in.1).symm
    have hlt_top : w.im < P.edgeY e_top w.re :=
      hlt.trans (P.slabEdge_strictMono_Ioo hgen sR (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j_w.1))
        (hv_re ▸ hw_re_gt) hw_re_lt)
    -- Straight segment from `w` to `w' := ⟨z.re - (w.re - z.re), w.im⟩`? No, move straight left to
    -- `⟨z.re - ε, w.im⟩`? Careful: `e_bot` might slope DOWN! Instead, follow the ray/segment from
    -- `w` to `z_below := ⟨z.re, z.im - ε⟩` inside `ball z r₁`! Wait: `z_below` has `re = z.re` and
    -- `im < z.im = edgeY e_bot z.re = edgeY e_top z.re`! Since `edgeY` is AFFINE, on the segment
    -- `[z_below, w]`, BOTH `e_bot` and `e_top` stay STRICTLY ABOVE the segment!!
    let ε := min (r₁ / 4) (r / 4)
    have hε_pos : 0 < ε := by positivity
    let zb : ℂ := ⟨z.re, z.im - ε⟩
    have hzb_ball : zb ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (zb - z).re = 0 := by simp [zb]
      have him : (zb - z).im = -ε := by simp [zb]
      rw [hre, him, mul_zero, zero_add, neg_mul_neg, ← sq, Real.sqrt_sq hε_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hseg_disj : Disjoint (segment ℝ zb w) P.boundary := by
      rw [Set.disjoint_left]
      rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩ hbd
      have hu_ball : s₁ • zb + s₂ • w ∈ Metric.ball z r₁ :=
        (convex_ball z r₁) hzb_ball hw_ball1 hs₁ hs₂ hs12
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hue⟩ := hbd
      by_cases h1 : e = e_bot
      · subst h1
        have hre : (s₁ • zb + s₂ • w).re = s₁ * z.re + s₂ * w.re := by simp [zb, Complex.real_smul]
        have him : (s₁ • zb + s₂ • w).im = s₁ * (z.im - ε) + s₂ * w.im := by
          simp [zb, Complex.real_smul]
        have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_bot _).mp hue).2
        rw [hre, him, P.edgeY_convex_comb e_bot hs12] at hy_eq
        have hz_eb : P.edgeY e_bot z.re = z.im := by
          rcases hbt_in.1 with h | h <;> rw [h]
          · exact (P.edgeY_at_vert_eq hgen v).1
          · exact (P.edgeY_at_vert_eq hgen v).2
        rw [hz_eb] at hy_eq
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
        · have hs21 : s₂ = 1 := by linarith
          subst hs21; linarith
        · nlinarith
      · by_cases h2 : e = e_top
        · subst h2
          have hre : (s₁ • zb + s₂ • w).re = s₁ * z.re + s₂ * w.re := by
            simp [zb, Complex.real_smul]
          have him : (s₁ • zb + s₂ • w).im = s₁ * (z.im - ε) + s₂ * w.im := by
            simp [zb, Complex.real_smul]
          have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_top _).mp hue).2
          rw [hre, him, P.edgeY_convex_comb e_top hs12] at hy_eq
          have hz_et : P.edgeY e_top z.re = z.im := by
            rcases hbt_in.2 with h | h <;> rw [h]
            · exact (P.edgeY_at_vert_eq hgen v).1
            · exact (P.edgeY_at_vert_eq hgen v).2
          rw [hz_et] at hy_eq
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have hs21 : s₂ = 1 := by linarith
            subst hs21; linarith
          · nlinarith
        · have he_not : e ≠ v ∧ e ≠ P.prevVertIdx v := by
            constructor <;> intro heq
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inl heq
              rcases hm with rfl | rfl <;> contradiction
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inr heq
              rcases hm with rfl | rfl <;> contradiction
          exact Set.disjoint_left.mp (hr₁_avoid e he_not.1 he_not.2) hu_ball hue
    have hzb_int : zb ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint (convex_segment zb w).isPreconnected
        hseg_disj (right_mem_segment ℝ zb w) hw_int (left_mem_segment ℝ zb w)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace zb hzb_int
    let δ' := min (ρ / 2) ((r₁ - dist zb z) / 2)
    have hδ'_pos : 0 < δ' := by
      have : 0 < r₁ - dist zb z := sub_pos.mpr hzb_ball
      dsimp only [δ']; positivity
    let wl : ℂ := ⟨zb.re - δ', zb.im⟩
    have hwl_int : wl ∈ P.interiorFreeSpace := hρ_sub (by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (wl - zb).re = -δ' := by simp [wl]
      have him : (wl - zb).im = 0 := by simp [wl]
      rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hδ'_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith))
    have hwl_ball : wl ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball]
      have htri := dist_triangle wl zb z
      have hd : dist wl zb = δ' := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (wl - zb).re = -δ' := by simp [wl]
        have him : (wl - zb).im = 0 := by simp [wl]
        rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hδ'_pos.le]
      have : δ' ≤ (r₁ - dist zb z) / 2 := min_le_right _ _
      linarith
    exact Set.disjoint_left.mp hLHalf_disj_int
      ⟨hwl_ball, by change z.re - δ' < z.re; linarith⟩ hwl_int
  have hw_lt_top : w.im < P.edgeY e_top w.re := by
    by_contra hge
    have hgt : P.edgeY e_top w.re < w.im :=
      lt_of_le_of_ne (not_lt.mp hge) (hnot_out_wedge e_top hbt_in.2)
    have hgt_bot : P.edgeY e_bot w.re < w.im :=
      (P.slabEdge_strictMono_Ioo hgen sR (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j_w.1))
        (hv_re ▸ hw_re_gt) hw_re_lt).trans hgt
    let ε := min (r₁ / 4) (r / 4)
    have hε_pos : 0 < ε := by positivity
    let zt : ℂ := ⟨z.re, z.im + ε⟩
    have hzt_ball : zt ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (zt - z).re = 0 := by simp [zt]
      have him : (zt - z).im = ε := by simp [zt]
      rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq hε_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hseg_disj : Disjoint (segment ℝ zt w) P.boundary := by
      rw [Set.disjoint_left]
      rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩ hbd
      have hu_ball : s₁ • zt + s₂ • w ∈ Metric.ball z r₁ :=
        (convex_ball z r₁) hzt_ball hw_ball1 hs₁ hs₂ hs12
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hue⟩ := hbd
      by_cases h1 : e = e_bot
      · subst h1
        have hre : (s₁ • zt + s₂ • w).re = s₁ * z.re + s₂ * w.re := by simp [zt, Complex.real_smul]
        have him : (s₁ • zt + s₂ • w).im = s₁ * (z.im + ε) + s₂ * w.im := by
          simp [zt, Complex.real_smul]
        have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_bot _).mp hue).2
        rw [hre, him, P.edgeY_convex_comb e_bot hs12] at hy_eq
        have hz_eb : P.edgeY e_bot z.re = z.im := by
          rcases hbt_in.1 with h | h <;> rw [h]
          · exact (P.edgeY_at_vert_eq hgen v).1
          · exact (P.edgeY_at_vert_eq hgen v).2
        rw [hz_eb] at hy_eq
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
        · have hs21 : s₂ = 1 := by linarith
          subst hs21; linarith
        · nlinarith
      · by_cases h2 : e = e_top
        · subst h2
          have hre : (s₁ • zt + s₂ • w).re = s₁ * z.re + s₂ * w.re := by
            simp [zt, Complex.real_smul]
          have him : (s₁ • zt + s₂ • w).im = s₁ * (z.im + ε) + s₂ * w.im := by
            simp [zt, Complex.real_smul]
          have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_top _).mp hue).2
          rw [hre, him, P.edgeY_convex_comb e_top hs12] at hy_eq
          have hz_et : P.edgeY e_top z.re = z.im := by
            rcases hbt_in.2 with h | h <;> rw [h]
            · exact (P.edgeY_at_vert_eq hgen v).1
            · exact (P.edgeY_at_vert_eq hgen v).2
          rw [hz_et] at hy_eq
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have hs21 : s₂ = 1 := by linarith
            subst hs21; linarith
          · nlinarith
        · have he_not : e ≠ v ∧ e ≠ P.prevVertIdx v := by
            constructor <;> intro heq
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inl heq
              rcases hm with rfl | rfl <;> contradiction
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inr heq
              rcases hm with rfl | rfl <;> contradiction
          exact Set.disjoint_left.mp (hr₁_avoid e he_not.1 he_not.2) hu_ball hue
    have hzt_int : zt ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint (convex_segment zt w).isPreconnected
        hseg_disj (right_mem_segment ℝ zt w) hw_int (left_mem_segment ℝ zt w)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace zt hzt_int
    let δ' := min (ρ / 2) ((r₁ - dist zt z) / 2)
    have hδ'_pos : 0 < δ' := by
      have : 0 < r₁ - dist zt z := sub_pos.mpr hzt_ball
      dsimp only [δ']; positivity
    let wl : ℂ := ⟨zt.re - δ', zt.im⟩
    have hwl_int : wl ∈ P.interiorFreeSpace := hρ_sub (by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (wl - zt).re = -δ' := by simp [wl]
      have him : (wl - zt).im = 0 := by simp [wl]
      rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hδ'_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith))
    have hwl_ball : wl ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball]
      have htri := dist_triangle wl zt z
      have hd : dist wl zt = δ' := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (wl - zt).re = -δ' := by simp [wl]
        have him : (wl - zt).im = 0 := by simp [wl]
        rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq hδ'_pos.le]
      have : δ' ≤ (r₁ - dist zt z) / 2 := min_le_right _ _
      linarith
    exact Set.disjoint_left.mp hLHalf_disj_int
      ⟨hwl_ball, by change z.re - δ' < z.re; linarith⟩ hwl_int
  have hw_raw : w ∈ P.openTrapRaw hgen sR j_w :=
    (P.mem_openTrapRaw_iff hgen sR j_w w).mpr ⟨hv_re ▸ hw_re_gt, hw_re_lt, hw_gt_bot, hw_lt_top⟩
  rcases P.openTrapRaw_subset_or_disjoint hgen sR j_w with hin | hdisj
  · exact hin
  · exact absurd hw_int (Set.disjoint_left.mp hdisj hw_raw)

/-- Mirror of `localMin_wedge_active_of_not_left` at a local `x`-max vertex `v`. -/
lemma localMax_wedge_active_of_not_right (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {sL : Fin P.numSlabs} {v : P.VertIdx} (hv_re : (P.vert v).re = P.slabRight sL)
    (hmax : (P.vert (P.nextVertIdx v)).re < (P.vert v).re ∧
      (P.vert (P.prevVertIdx v)).re < (P.vert v).re)
    {j_w : Fin ((P.slabEdges sL).card - 1)}
    (hjw : ({P.slabEdge hgen sL ⟨j_w.1, by omega⟩, P.slabEdge hgen sL ⟨j_w.1 + 1, by omega⟩} :
      Set P.VertIdx) = {v, P.prevVertIdx v})
    (hnot_right : ¬ (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      (⟨(P.vert v).re + t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace)) :
    P.openTrapRaw hgen sL j_w ⊆ P.interiorFreeSpace := by
  set z := P.vert v
  set e_bot := P.slabEdge hgen sL ⟨j_w.1, by omega⟩
  set e_top := P.slabEdge hgen sL ⟨j_w.1 + 1, by omega⟩
  have he_bt_pair : ({e_bot, e_top} : Set P.VertIdx) = {v, P.prevVertIdx v} := hjw
  have he_max : ∀ e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx), P.edgeXMax e = z.re := by
    rintro e (rfl | rfl)
    · rw [P.edgeXMax_eq_max, max_eq_left hmax.1.le]
    · rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, max_eq_right hmax.2.le]
  obtain ⟨r₁, hr₁_pos, hr₁_avoid⟩ := P.exists_ball_avoid_other_edges v (P.prevVertIdx v)
    (fun e he ↦ P.only_two_edges_at_vert v he)
  let RHalf : Set ℂ := Metric.ball z r₁ ∩ {w : ℂ | z.re < w.re}
  have hRHalf_disj_bd : Disjoint RHalf P.boundary := by
    rw [Set.disjoint_left]
    intro w ⟨hw_ball, hw_gt⟩ hbd
    have hw_gt' : z.re < w.re := hw_gt
    rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
    obtain ⟨e, hwe⟩ := hbd
    by_cases h1 : e = v
    · rw [h1] at hwe
      have hge := ((P.mem_edgeSet_iff_eq_edgeY hgen v w).mp hwe).1.2
      rw [he_max v (Or.inl rfl)] at hge; linarith
    · by_cases h2 : e = P.prevVertIdx v
      · rw [h2] at hwe
        have hge := ((P.mem_edgeSet_iff_eq_edgeY hgen (P.prevVertIdx v) w).mp hwe).1.2
        rw [he_max (P.prevVertIdx v) (Or.inr rfl)] at hge; linarith
      · exact Set.disjoint_left.mp (hr₁_avoid e h1 h2) hw_ball hwe
  have hRHalf_disj_int : Disjoint RHalf P.interiorFreeSpace := by
    rw [Set.disjoint_left]
    intro w hwR hw_int
    have hsub := P.subset_interiorFreeSpace_of_preconnected_disjoint
      ((convex_ball z r₁).inter (convex_halfSpace_re_gt z.re)).isPreconnected hRHalf_disj_bd
      hwR hw_int
    apply hnot_right
    refine ⟨r₁, hr₁_pos, fun t ht ↦ hsub ⟨?_, by change z.re < z.re + t; linarith [ht.1]⟩⟩
    rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : ((⟨z.re + t, z.im⟩ : ℂ) - z).re = t := by simp
    have him : ((⟨z.re + t, z.im⟩ : ℂ) - z).im = 0 := by simp
    rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq ht.1.le]
    exact ht.2
  let r := min (r₁ / 2) ((P.slabRight sL - P.slabLeft sL) / 2)
  have hr_pos : 0 < r := by
    have := P.slabLeft_lt_slabRight sL; dsimp only [r]; positivity
  have hz_cl : z ∈ closure P.interiorFreeSpace := by
    rw [P.closure_interiorFreeSpace]
    have hbd : z ∈ P.boundary := by
      rw [P.boundary_eq_iUnion_edgeSet]; exact Set.mem_iUnion.mpr ⟨v, P.vert_mem_edgeSet v⟩
    rw [PolygonalDomain.freeSpace_eq_sdiff]
    rw [PolygonalDomain.boundary_eq_union] at hbd
    rcases hbd with hout | hhole
    · refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hout, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro i hi
      have hsub := (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
        (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      have h1 : z ∈ TauCeti.jordanInside P.outer.boundary :=
        hsub (TauCeti.jordanInside_subset_filledHull _
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hi))
      exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) h1 hout
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhole
      have hsub := (P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
        (P.holes i).isJordanCurve_boundary P.outer.isJordanCurve_boundary
      refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸
        TauCeti.jordanInside_subset_filledHull _ (hsub (TauCeti.subset_filledHull hi)), ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hj
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _)
          (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj) hi
      · exact Set.disjoint_left.mp (P.holes_disjoint j i hji)
          (SimplePolygonDomain.region_eq_filledHull _ ▸
            TauCeti.jordanInside_subset_filledHull _
              (SimplePolygonDomain.interior_eq_jordanInside _ ▸ hj))
          (SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hi)
  obtain ⟨w, hw_int, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl r hr_pos
  rw [dist_comm] at hw_dist
  have hw_ball1 : w ∈ Metric.ball z r₁ :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hw_dist
  have hw_not_bd : w ∉ P.boundary :=
    Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hw_int
  have hw_re_lt : w.re < z.re := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact Set.disjoint_left.mp hRHalf_disj_int ⟨hw_ball1, hgt⟩ hw_int
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace w hw_int
      let δ' := min (ρ / 2) ((r₁ - dist w z) / 2)
      have hδ'_pos : 0 < δ' := by
        have : 0 < r₁ - dist w z := sub_pos.mpr hw_ball1
        dsimp only [δ']; positivity
      let w' : ℂ := ⟨w.re + δ', w.im⟩
      have hw'_int : w' ∈ P.interiorFreeSpace := hρ_sub (by
        rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (w' - w).re = δ' := by simp [w']
        have him : (w' - w).im = 0 := by simp [w']
        rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hw'_ball : w' ∈ Metric.ball z r₁ := by
        rw [Metric.mem_ball]
        have htri := dist_triangle w' w z
        have hd : dist w' w = δ' := by
          rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          have hre : (w' - w).re = δ' := by simp [w']
          have him : (w' - w).im = 0 := by simp [w']
          rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
        have : δ' ≤ (r₁ - dist w z) / 2 := min_le_right _ _
        linarith
      exact Set.disjoint_left.mp hRHalf_disj_int
        ⟨hw'_ball, by change z.re < w.re + δ'; linarith⟩ hw'_int
  have hw_re_gt : P.slabLeft sL < w.re := by
    have habs : |w.re - z.re| ≤ dist w z := by
      rw [Complex.dist_eq]; exact Complex.abs_re_le_norm (w - z)
    have hlt_r : dist w z < r := hw_dist
    have hr_s : r ≤ (P.slabRight sL - P.slabLeft sL) / 2 := min_le_right _ _
    have := abs_le.mp habs
    linarith [P.slabLeft_lt_slabRight sL]
  have hbt_in : e_bot ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) ∧
      e_top ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) :=
    ⟨he_bt_pair ▸ Or.inl rfl, he_bt_pair ▸ Or.inr rfl⟩
  have hnot_out_wedge : ∀ (e : P.VertIdx), e ∈ ({v, P.prevVertIdx v} : Set P.VertIdx) →
      P.edgeY e w.re ≠ w.im := fun e he heq ↦ hw_not_bd (by
    rw [P.boundary_eq_iUnion_edgeSet]
    refine Set.mem_iUnion.mpr ⟨e, ?_⟩
    have he_sL : e ∈ P.slabEdges sL := by
      have : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ he
      rcases this with rfl | rfl <;> exact P.slabEdge_mem hgen sL _
    exact P.mem_edgeSet_of_slabEdge hgen he_sL hw_re_gt.le (hv_re ▸ hw_re_lt.le) heq.symm)
  have hw_gt_bot : P.edgeY e_bot w.re < w.im := by
    by_contra hle
    have hlt : w.im < P.edgeY e_bot w.re :=
      lt_of_le_of_ne (not_lt.mp hle) (hnot_out_wedge e_bot hbt_in.1).symm
    have hlt_top : w.im < P.edgeY e_top w.re :=
      hlt.trans (P.slabEdge_strictMono_Ioo hgen sL (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j_w.1))
        hw_re_gt (hv_re ▸ hw_re_lt))
    let ε := min (r₁ / 4) (r / 4)
    have hε_pos : 0 < ε := by positivity
    let zb : ℂ := ⟨z.re, z.im - ε⟩
    have hzb_ball : zb ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (zb - z).re = 0 := by simp [zb]
      have him : (zb - z).im = -ε := by simp [zb]
      rw [hre, him, mul_zero, zero_add, neg_mul_neg, ← sq, Real.sqrt_sq hε_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hseg_disj : Disjoint (segment ℝ zb w) P.boundary := by
      rw [Set.disjoint_left]
      rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩ hbd
      have hu_ball : s₁ • zb + s₂ • w ∈ Metric.ball z r₁ :=
        (convex_ball z r₁) hzb_ball hw_ball1 hs₁ hs₂ hs12
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hue⟩ := hbd
      by_cases h1 : e = e_bot
      · subst h1
        have hre : (s₁ • zb + s₂ • w).re = s₁ * z.re + s₂ * w.re := by simp [zb, Complex.real_smul]
        have him : (s₁ • zb + s₂ • w).im = s₁ * (z.im - ε) + s₂ * w.im := by
          simp [zb, Complex.real_smul]
        have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_bot _).mp hue).2
        rw [hre, him, P.edgeY_convex_comb e_bot hs12] at hy_eq
        have hz_eb : P.edgeY e_bot z.re = z.im := by
          rcases hbt_in.1 with h | h <;> rw [h]
          · exact (P.edgeY_at_vert_eq hgen v).1
          · exact (P.edgeY_at_vert_eq hgen v).2
        rw [hz_eb] at hy_eq
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
        · have hs21 : s₂ = 1 := by linarith
          subst hs21; linarith
        · nlinarith
      · by_cases h2 : e = e_top
        · subst h2
          have hre : (s₁ • zb + s₂ • w).re = s₁ * z.re + s₂ * w.re := by
            simp [zb, Complex.real_smul]
          have him : (s₁ • zb + s₂ • w).im = s₁ * (z.im - ε) + s₂ * w.im := by
            simp [zb, Complex.real_smul]
          have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_top _).mp hue).2
          rw [hre, him, P.edgeY_convex_comb e_top hs12] at hy_eq
          have hz_et : P.edgeY e_top z.re = z.im := by
            rcases hbt_in.2 with h | h <;> rw [h]
            · exact (P.edgeY_at_vert_eq hgen v).1
            · exact (P.edgeY_at_vert_eq hgen v).2
          rw [hz_et] at hy_eq
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have hs21 : s₂ = 1 := by linarith
            subst hs21; linarith
          · nlinarith
        · have he_not : e ≠ v ∧ e ≠ P.prevVertIdx v := by
            constructor <;> intro heq
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inl heq
              rcases hm with rfl | rfl <;> contradiction
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inr heq
              rcases hm with rfl | rfl <;> contradiction
          exact Set.disjoint_left.mp (hr₁_avoid e he_not.1 he_not.2) hu_ball hue
    have hzb_int : zb ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint (convex_segment zb w).isPreconnected
        hseg_disj (right_mem_segment ℝ zb w) hw_int (left_mem_segment ℝ zb w)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace zb hzb_int
    let δ' := min (ρ / 2) ((r₁ - dist zb z) / 2)
    have hδ'_pos : 0 < δ' := by
      have : 0 < r₁ - dist zb z := sub_pos.mpr hzb_ball
      dsimp only [δ']; positivity
    let wr : ℂ := ⟨zb.re + δ', zb.im⟩
    have hwr_int : wr ∈ P.interiorFreeSpace := hρ_sub (by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (wr - zb).re = δ' := by simp [wr]
      have him : (wr - zb).im = 0 := by simp [wr]
      rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith))
    have hwr_ball : wr ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball]
      have htri := dist_triangle wr zb z
      have hd : dist wr zb = δ' := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (wr - zb).re = δ' := by simp [wr]
        have him : (wr - zb).im = 0 := by simp [wr]
        rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
      have : δ' ≤ (r₁ - dist zb z) / 2 := min_le_right _ _
      linarith
    exact Set.disjoint_left.mp hRHalf_disj_int
      ⟨hwr_ball, by change z.re < z.re + δ'; linarith⟩ hwr_int
  have hw_lt_top : w.im < P.edgeY e_top w.re := by
    by_contra hge
    have hgt : P.edgeY e_top w.re < w.im :=
      lt_of_le_of_ne (not_lt.mp hge) (hnot_out_wedge e_top hbt_in.2)
    have hgt_bot : P.edgeY e_bot w.re < w.im :=
      (P.slabEdge_strictMono_Ioo hgen sL (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j_w.1))
        hw_re_gt (hv_re ▸ hw_re_lt)).trans hgt
    let ε := min (r₁ / 4) (r / 4)
    have hε_pos : 0 < ε := by positivity
    let zt : ℂ := ⟨z.re, z.im + ε⟩
    have hzt_ball : zt ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (zt - z).re = 0 := by simp [zt]
      have him : (zt - z).im = ε := by simp [zt]
      rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq hε_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hseg_disj : Disjoint (segment ℝ zt w) P.boundary := by
      rw [Set.disjoint_left]
      rintro u ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩ hbd
      have hu_ball : s₁ • zt + s₂ • w ∈ Metric.ball z r₁ :=
        (convex_ball z r₁) hzt_ball hw_ball1 hs₁ hs₂ hs12
      rw [P.boundary_eq_iUnion_edgeSet, Set.mem_iUnion] at hbd
      obtain ⟨e, hue⟩ := hbd
      by_cases h1 : e = e_bot
      · subst h1
        have hre : (s₁ • zt + s₂ • w).re = s₁ * z.re + s₂ * w.re := by simp [zt, Complex.real_smul]
        have him : (s₁ • zt + s₂ • w).im = s₁ * (z.im + ε) + s₂ * w.im := by
          simp [zt, Complex.real_smul]
        have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_bot _).mp hue).2
        rw [hre, him, P.edgeY_convex_comb e_bot hs12] at hy_eq
        have hz_eb : P.edgeY e_bot z.re = z.im := by
          rcases hbt_in.1 with h | h <;> rw [h]
          · exact (P.edgeY_at_vert_eq hgen v).1
          · exact (P.edgeY_at_vert_eq hgen v).2
        rw [hz_eb] at hy_eq
        rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
        · have hs21 : s₂ = 1 := by linarith
          subst hs21; linarith
        · nlinarith
      · by_cases h2 : e = e_top
        · subst h2
          have hre : (s₁ • zt + s₂ • w).re = s₁ * z.re + s₂ * w.re := by
            simp [zt, Complex.real_smul]
          have him : (s₁ • zt + s₂ • w).im = s₁ * (z.im + ε) + s₂ * w.im := by
            simp [zt, Complex.real_smul]
          have hy_eq := ((P.mem_edgeSet_iff_eq_edgeY hgen e_top _).mp hue).2
          rw [hre, him, P.edgeY_convex_comb e_top hs12] at hy_eq
          have hz_et : P.edgeY e_top z.re = z.im := by
            rcases hbt_in.2 with h | h <;> rw [h]
            · exact (P.edgeY_at_vert_eq hgen v).1
            · exact (P.edgeY_at_vert_eq hgen v).2
          rw [hz_et] at hy_eq
          rcases eq_or_lt_of_le hs₁ with rfl | hs₁'
          · have hs21 : s₂ = 1 := by linarith
            subst hs21; linarith
          · nlinarith
        · have he_not : e ≠ v ∧ e ≠ P.prevVertIdx v := by
            constructor <;> intro heq
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inl heq
              rcases hm with rfl | rfl <;> contradiction
            · have hm : e ∈ ({e_bot, e_top} : Set P.VertIdx) := he_bt_pair.symm ▸ Or.inr heq
              rcases hm with rfl | rfl <;> contradiction
          exact Set.disjoint_left.mp (hr₁_avoid e he_not.1 he_not.2) hu_ball hue
    have hzt_int : zt ∈ P.interiorFreeSpace :=
      P.subset_interiorFreeSpace_of_preconnected_disjoint (convex_segment zt w).isPreconnected
        hseg_disj (right_mem_segment ℝ zt w) hw_int (left_mem_segment ℝ zt w)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp P.isOpen_interiorFreeSpace zt hzt_int
    let δ' := min (ρ / 2) ((r₁ - dist zt z) / 2)
    have hδ'_pos : 0 < δ' := by
      have : 0 < r₁ - dist zt z := sub_pos.mpr hzt_ball
      dsimp only [δ']; positivity
    let wr : ℂ := ⟨zt.re + δ', zt.im⟩
    have hwr_int : wr ∈ P.interiorFreeSpace := hρ_sub (by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (wr - zt).re = δ' := by simp [wr]
      have him : (wr - zt).im = 0 := by simp [wr]
      rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
      exact (min_le_left _ _).trans_lt (by linarith))
    have hwr_ball : wr ∈ Metric.ball z r₁ := by
      rw [Metric.mem_ball]
      have htri := dist_triangle wr zt z
      have hd : dist wr zt = δ' := by
        rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        have hre : (wr - zt).re = δ' := by simp [wr]
        have him : (wr - zt).im = 0 := by simp [wr]
        rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq hδ'_pos.le]
      have : δ' ≤ (r₁ - dist zt z) / 2 := min_le_right _ _
      linarith
    exact Set.disjoint_left.mp hRHalf_disj_int
      ⟨hwr_ball, by change z.re < z.re + δ'; linarith⟩ hwr_int
  have hw_raw : w ∈ P.openTrapRaw hgen sL j_w :=
    (P.mem_openTrapRaw_iff hgen sL j_w w).mpr ⟨hw_re_gt, hv_re ▸ hw_re_lt, hw_gt_bot, hw_lt_top⟩
  rcases P.openTrapRaw_subset_or_disjoint hgen sL j_w with hin | hdisj
  · exact hin
  · exact absurd hw_int (Set.disjoint_left.mp hdisj hw_raw)

end Papers.arxiv_2103_05931
