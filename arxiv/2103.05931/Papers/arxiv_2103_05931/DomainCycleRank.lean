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


public import Papers.arxiv_2103_05931.DomainWedge

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Exact Cycle Rank of the Trapezoid Adjacency Graph (`|E| - |V| + 1 = h`)

This module proves unconditionally under standard Lean axioms that for every generic polygonal
domain `P` with `h = P.numHoles` holes, the trapezoid adjacency graph `G = P.trapGraph hgen` has
exact cycle rank `h`:

`G.edgeFinset.card + 1 = Fintype.card (P.ActiveTrap hgen) + P.numHoles`.

It combines the local sweep-line accounting from `DomainSweepDeg` with the wedge dichotomy from
`DomainWedge` to show `eventDegExcess P hgen r = P.vertDelta (eventVertEquiv P hgen r)` at every
event line `r`, deduces `∑ v, Q.toPolygonalDomain.vertDelta v = -2` on every generic simple
polygon `Q` via `SimplePolygonDomain.isTree_trapGraph`, and sums outer and hole contributions.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

private lemma edgeY_slabEdge_mono_eq {P : PolygonalDomain} (hgen : P.HasGenericVertices)
    {s₁ s₂ : Fin P.numSlabs} (hs : s₁ = s₂) {j₁ : Fin (P.slabEdges s₁).card}
    {j₂ : Fin (P.slabEdges s₂).card} (hj : j₁.1 ≤ j₂.1) {x₁ x₂ : ℝ} (hx : x₁ = x₂)
    (hxL : P.slabLeft s₁ ≤ x₁) (hxR : x₁ ≤ P.slabRight s₁) :
    P.edgeY (P.slabEdge hgen s₁ j₁) x₁ ≤ P.edgeY (P.slabEdge hgen s₂ j₂) x₂ := by
  subst hs; subst hx; exact P.slabEdge_mono_Icc hgen s₁ (Fin.mk_le_mk.mpr hj) hxL hxR

private lemma slabEdge_val_eq_of_eq {P : PolygonalDomain} (hgen : P.HasGenericVertices)
    {s₁ s₂ : Fin P.numSlabs} (hs : s₁ = s₂) {j₁ : Fin (P.slabEdges s₁).card}
    {j₂ : Fin (P.slabEdges s₂).card}
    (heq : P.slabEdge hgen s₁ j₁ = P.slabEdge hgen s₂ j₂) : j₁.1 = j₂.1 := by
  subst hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P.slabEdge_strictMono_mid hgen s₁ (j₁ := j₁) (j₂ := j₂) (Fin.mk_lt_mk.mpr hlt)
    rw [heq] at this; exact lt_irrefl _ this
  · have := P.slabEdge_strictMono_mid hgen s₁ (j₁ := j₂) (j₂ := j₁) (Fin.mk_lt_mk.mpr hgt)
    rw [heq] at this; exact lt_irrefl _ this

private lemma mem_pair_left {α : Type*} {a b c d : α}
    (h : ({a, b} : Set α) = {c, d}) : a = c ∨ a = d := by
  have hm : a ∈ ({a, b} : Set α) := Or.inl rfl
  rwa [h] at hm

/-- **Event-line identity**: at every vertex event `r : Fin P.xCoords.card`,
`eventDegExcess P hgen r = P.vertDelta (eventVertEquiv P hgen r)`. -/
private lemma eventDegExcess_eq_vertDelta (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    (r : Fin P.xCoords.card) :
    eventDegExcess P hgen r = P.vertDelta (eventVertEquiv P hgen r) := by
  classical
  set v := eventVertEquiv P hgen r
  have hv_re : (P.vert v).re = P.sortedX r := vert_re_eventVertEquiv P hgen r
  have hns := P.numSlabs_eq
  have hcard3 := P.three_le_card_xCoords hgen
  -- Helper: `P.vert u.re ≠ P.vert v.re` for neighbors `u ∈ {nextVertIdx v, prevVertIdx v}`.
  have hne_next : (P.vert v).re ≠ (P.vert (P.nextVertIdx v)).re := P.vert_re_ne_next hgen v
  have hne_prev : (P.vert v).re ≠ (P.vert (P.prevVertIdx v)).re := fun h ↦
    P.prevVertIdx_ne_self v (hgen.injective_vert_re h.symm)
  -- Case split on `r.1 = 0`, `r.1 = P.numSlabs`, or interior `0 < r.1 < P.numSlabs`.
  by_cases hr0 : r.1 = 0
  · -- Leftmost vertex of `P`: `r = 0`, `V_L = 0`, `slab 0` has only the 2 edges at `v`, `V_R = 1`.
    have hr_lt : r.1 < P.numSlabs := by omega
    have hs0_L : P.slabLeft ⟨r.1, hr_lt⟩ = (P.vert v).re := by
      rw [P.slabLeft_eq_sortedX ⟨r.1, hr_lt⟩ r.2, ← hv_re]
    have hmin_v : (P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
        (P.vert v).re < (P.vert (P.prevVertIdx v)).re := by
      have hle_all : ∀ u : P.VertIdx, (P.vert v).re ≤ (P.vert u).re := fun u ↦ by
        obtain ⟨k, hk⟩ : (P.vert u).re ∈ Set.range P.sortedX := by
          rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨u, rfl⟩
        rw [hv_re, ← hk]
        exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
      exact ⟨lt_of_le_of_ne (hle_all _) hne_next, lt_of_le_of_ne (hle_all _) hne_prev⟩
    have hnot_left : ¬ (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        (⟨(P.vert v).re - t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace) := by
      rintro ⟨δ, hδ, h⟩
      have hm := h (δ / 2) ⟨by linarith, by linarith⟩
      have hfree : (⟨(P.vert v).re - δ / 2, (P.vert v).im⟩ : ℂ) ∈ P.freeSpace :=
        P.interiorFreeSpace_subset_freeSpace hm
      rw [P.freeSpace_eq_iUnion_closedTrap hgen, Set.mem_iUnion] at hfree
      obtain ⟨τ, hτ⟩ := hfree
      have h1 := ((P.mem_closedTrap_iff hgen τ _).mp hτ).1
      have h2 : P.sortedX r ≤ P.slabLeft τ.1.1 := by
        have ht : τ.1.1.1 < P.xCoords.card := by have := τ.1.1.2; omega
        rw [P.slabLeft_eq_sortedX τ.1.1 ht]
        exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
      change P.slabLeft τ.1.1 ≤ (P.vert v).re - δ / 2 at h1
      linarith [hv_re]
    have hdelta : P.vertDelta v = -1 := by
      rw [PolygonalDomain.vertDelta_eq, localVertexDelta_eq]
      simp only [eq_true hmin_v, eq_false hnot_left, ↓reduceIte]
    -- Every edge in `slabEdges ⟨r.1, hr_lt⟩` must be `v` or `prevVertIdx v`.
    have hslab0_eq : P.slabEdges ⟨r.1, hr_lt⟩ = {v, P.prevVertIdx v} := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        have hc := (P.edgeCrossesSlab_iff _ e).mp ((P.mem_slabEdges_iff _ e).mp he)
        have hmin_ge : (P.vert v).re ≤ P.edgeXMin e := by
          obtain ⟨k, hk⟩ : P.edgeXMin e ∈ Set.range P.sortedX := by
            rw [P.range_sortedX]; exact P.edgeXMin_mem_xCoords e
          rw [hv_re, ← hk]; exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
        have hmin_eq : P.edgeXMin e = (P.vert v).re := le_antisymm (hs0_L ▸ hc.1) hmin_ge
        rw [P.edgeXMin_eq_min] at hmin_eq
        rcases min_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with hm | hm
        · have hev : e = v := hgen.injective_vert_re (by dsimp only; exact hm ▸ hmin_eq)
          exact Or.inl hev
        · have hev : P.nextVertIdx e = v :=
            hgen.injective_vert_re (by dsimp only; exact hm ▸ hmin_eq)
          have : P.vert v ∈ P.edgeSet e := hev ▸ P.nextVert_mem_edgeSet e
          exact P.only_two_edges_at_vert v this
      · rintro (rfl | rfl)
        · obtain ⟨j_w, hjw⟩ := localMin_wedge_slot P hgen hs0_L.symm hmin_v
          have hm : v ∈ ({P.slabEdge hgen ⟨r.1, hr_lt⟩ ⟨j_w.1, by omega⟩,
            P.slabEdge hgen ⟨r.1, hr_lt⟩ ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) := hjw ▸ Or.inl rfl
          rcases hm with h | h <;> rw [h] <;> exact P.slabEdge_mem hgen _ _
        · obtain ⟨j_w, hjw⟩ := localMin_wedge_slot P hgen hs0_L.symm hmin_v
          have hm : P.prevVertIdx v ∈ ({P.slabEdge hgen ⟨r.1, hr_lt⟩ ⟨j_w.1, by omega⟩,
            P.slabEdge hgen ⟨r.1, hr_lt⟩ ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) := hjw ▸ Or.inr rfl
          rcases hm with h | h <;> rw [h] <;> exact P.slabEdge_mem hgen _ _
    have hcard_s0 : (P.slabEdges ⟨r.1, hr_lt⟩).card = 2 := by
      rw [hslab0_eq, Finset.card_pair (P.prevVertIdx_ne_self v).symm]
    obtain ⟨j_w, hjw⟩ := localMin_wedge_slot P hgen hs0_L.symm hmin_v
    have hact := localMin_wedge_active_of_not_left P hgen hs0_L.symm hmin_v hjw hnot_left
    let τ₀ : P.ActiveTrap hgen := ⟨⟨⟨r.1, hr_lt⟩, j_w⟩, hact⟩
    have htraps0 : slabTraps P hgen ⟨r.1, hr_lt⟩ = {τ₀} := by
      ext τ
      simp only [mem_slabTraps_iff, Finset.mem_singleton]
      constructor
      · intro hs
        rcases τ with ⟨⟨s, j⟩, h⟩
        dsimp only at hs; subst hs
        have hj : j = j_w := Fin.ext (by have := j.2; have := j_w.2; omega)
        subst hj; rfl
      · rintro rfl; rfl
    have hleft0 : leftNbrs P hgen τ₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro τ₁ hτ₁
      have h1 := ((P.trapRightAdj_iff hgen τ₁ τ₀).mp ((mem_leftNbrs_iff P hgen τ₁ τ₀).mp hτ₁)).1
      dsimp only [τ₀] at h1; omega
    rw [eventDegExcess_eq]
    have hnot0 : ¬ (0 < r.1) := by omega
    simp only [hnot0, hr_lt, ↓reduceDIte, zero_add]
    rw [htraps0, Finset.sum_singleton, hleft0, Finset.card_empty, Nat.cast_zero, zero_sub, hdelta]
  · by_cases hrm : r.1 = P.numSlabs
    · -- Rightmost vertex of `P`: symmetric mirror of `r = 0`!
      have hr_pos : 0 < r.1 := by omega
      have hnot_lt : ¬ r.1 < P.numSlabs := by omega
      let sLast : Fin P.numSlabs := ⟨r.1 - 1, by omega⟩
      have hsL_R : P.slabRight sLast = (P.vert v).re := by
        have h1 : sLast.1 + 1 < P.xCoords.card := by dsimp only [sLast]; omega
        rw [P.slabRight_eq_sortedX sLast h1, hv_re]
        congr 1; exact Fin.ext (by dsimp only [sLast]; omega)
      have hmax_v : (P.vert (P.nextVertIdx v)).re < (P.vert v).re ∧
          (P.vert (P.prevVertIdx v)).re < (P.vert v).re := by
        have hge_all : ∀ u : P.VertIdx, (P.vert u).re ≤ (P.vert v).re := fun u ↦ by
          obtain ⟨k, hk⟩ : (P.vert u).re ∈ Set.range P.sortedX := by
            rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨u, rfl⟩
          rw [hv_re, ← hk]
          exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by have := k.2; omega))
        exact ⟨lt_of_le_of_ne (hge_all _) hne_next.symm, lt_of_le_of_ne (hge_all _) hne_prev.symm⟩
      have hnot_right : ¬ (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          (⟨(P.vert v).re + t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace) := by
        rintro ⟨δ, hδ, h⟩
        have hm := h (δ / 2) ⟨by linarith, by linarith⟩
        have hfree : (⟨(P.vert v).re + δ / 2, (P.vert v).im⟩ : ℂ) ∈ P.freeSpace :=
          P.interiorFreeSpace_subset_freeSpace hm
        rw [P.freeSpace_eq_iUnion_closedTrap hgen, Set.mem_iUnion] at hfree
        obtain ⟨τ, hτ⟩ := hfree
        have h1 := ((P.mem_closedTrap_iff hgen τ _).mp hτ).2.1
        have h2 : P.slabRight τ.1.1 ≤ P.sortedX r := by
          have ht : τ.1.1.1 + 1 < P.xCoords.card := by have := τ.1.1.2; omega
          rw [P.slabRight_eq_sortedX τ.1.1 ht]
          exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by have := τ.1.1.2; omega))
        change (P.vert v).re + δ / 2 ≤ P.slabRight τ.1.1 at h1
        linarith [hv_re]
      have hdelta : P.vertDelta v = -1 := by
        rw [PolygonalDomain.vertDelta_eq, localVertexDelta_eq]
        have hnot_min : ¬ ((P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
            (P.vert v).re < (P.vert (P.prevVertIdx v)).re) := fun h ↦ by linarith [hmax_v.1]
        simp only [eq_false hnot_min, eq_true hmax_v, eq_false hnot_right, ↓reduceIte]
      have hslabL_eq : P.slabEdges sLast = {v, P.prevVertIdx v} := by
        ext e
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he
          have hc := (P.edgeCrossesSlab_iff _ e).mp ((P.mem_slabEdges_iff _ e).mp he)
          have hmax_le : P.edgeXMax e ≤ (P.vert v).re := by
            obtain ⟨k, hk⟩ : P.edgeXMax e ∈ Set.range P.sortedX := by
              rw [P.range_sortedX]; exact P.edgeXMax_mem_xCoords e
            rw [hv_re, ← hk]; exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by have := k.2; omega))
          have hmax_eq : P.edgeXMax e = (P.vert v).re := le_antisymm hmax_le (hsL_R ▸ hc.2)
          rw [P.edgeXMax_eq_max] at hmax_eq
          rcases max_choice (P.vert e).re (P.vert (P.nextVertIdx e)).re with hm | hm
          · exact Or.inl (hgen.injective_vert_re (by dsimp only; exact hm ▸ hmax_eq))
          · have hev : P.nextVertIdx e = v :=
              hgen.injective_vert_re (by dsimp only; exact hm ▸ hmax_eq)
            exact P.only_two_edges_at_vert v (hev ▸ P.nextVert_mem_edgeSet e)
        · rintro (rfl | rfl)
          · obtain ⟨j_w, hjw⟩ := localMax_wedge_slot P hgen hsL_R.symm hmax_v
            have hm : v ∈ ({P.slabEdge hgen sLast ⟨j_w.1, by omega⟩,
              P.slabEdge hgen sLast ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) := hjw ▸ Or.inl rfl
            rcases hm with h | h <;> rw [h] <;> exact P.slabEdge_mem hgen _ _
          · obtain ⟨j_w, hjw⟩ := localMax_wedge_slot P hgen hsL_R.symm hmax_v
            have hm : P.prevVertIdx v ∈ ({P.slabEdge hgen sLast ⟨j_w.1, by omega⟩,
              P.slabEdge hgen sLast ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) := hjw ▸ Or.inr rfl
            rcases hm with h | h <;> rw [h] <;> exact P.slabEdge_mem hgen _ _
      have hcard_sL : (P.slabEdges sLast).card = 2 := by
        rw [hslabL_eq, Finset.card_pair (P.prevVertIdx_ne_self v).symm]
      obtain ⟨j_w, hjw⟩ := localMax_wedge_slot P hgen hsL_R.symm hmax_v
      have hact := localMax_wedge_active_of_not_right P hgen hsL_R.symm hmax_v hjw hnot_right
      let τ₀ : P.ActiveTrap hgen := ⟨⟨sLast, j_w⟩, hact⟩
      have htrapsL : slabTraps P hgen sLast = {τ₀} := by
        ext τ
        simp only [mem_slabTraps_iff, Finset.mem_singleton]
        constructor
        · intro hs
          rcases τ with ⟨⟨s, j⟩, h⟩
          dsimp only at hs; subst hs
          have hj : j = j_w := Fin.ext (by have := j.2; have := j_w.2; omega)
          subst hj; rfl
        · rintro rfl; rfl
      have hright0 : rightNbrs P hgen τ₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ₂ hτ₂
        have h1 := ((P.trapRightAdj_iff hgen τ₀ τ₂).mp ((mem_rightNbrs_iff P hgen τ₀ τ₂).mp hτ₂)).1
        have h2 := τ₂.1.1.2
        dsimp only [τ₀, sLast] at h1; omega
      rw [eventDegExcess_eq]
      simp only [hr_pos, hnot_lt, ↓reduceDIte, add_zero]
      change ∑ τ₁ ∈ slabTraps P hgen sLast, (((rightNbrs P hgen τ₁).card : ℤ) - 1) = _
      rw [htrapsL, Finset.sum_singleton, hright0, Finset.card_empty, Nat.cast_zero, zero_sub,
        hdelta]
    · -- Interior vertex event `0 < r.1 < P.numSlabs`: between `sL = r - 1` and `sR = r`.
      have hr_pos : 0 < r.1 := by omega
      have hr_lt : r.1 < P.numSlabs := by omega
      let sL : Fin P.numSlabs := ⟨r.1 - 1, by omega⟩
      let sR : Fin P.numSlabs := ⟨r.1, hr_lt⟩
      have hsucc : sL.1 + 1 = sR.1 := by dsimp only [sL, sR]; omega
      have hv_re_R : (P.vert v).re = P.slabRight sL := by
        have h1 : sL.1 + 1 < P.xCoords.card := by dsimp only [sL]; omega
        rw [P.slabRight_eq_sortedX sL h1, hv_re]
        congr 1; exact Fin.ext (by dsimp only [sL]; omega)
      have hv_re_L : (P.vert v).re = P.slabLeft sR :=
        hv_re_R.trans (P.slabRight_eq_slabLeft_succ hsucc)
      rw [eventDegExcess_eq]
      simp only [hr_pos, hr_lt, ↓reduceDIte]
      change (∑ τ₁ ∈ slabTraps P hgen sL, (((rightNbrs P hgen τ₁).card : ℤ) - 1)) +
        (∑ τ₂ ∈ slabTraps P hgen sR, (((leftNbrs P hgen τ₂).card : ℤ) - 1)) = P.vertDelta v
      have hsum_L_rew :
          ∑ τ₁ ∈ slabTraps P hgen sL, (((rightNbrs P hgen τ₁).card : ℤ) - 1) =
          ∑ τ₁ ∈ slabTraps P hgen sL,
            (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
             else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
               then 1 else 0) :=
        Finset.sum_congr rfl fun τ₁ hτ₁ ↦
          card_rightNbrs_interior P hgen hsucc hv_re_R ((mem_slabTraps_iff P hgen _ _).mp hτ₁)
      have hsum_R_rew :
          ∑ τ₂ ∈ slabTraps P hgen sR, (((leftNbrs P hgen τ₂).card : ℤ) - 1) =
          ∑ τ₂ ∈ slabTraps P hgen sR,
            (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
             else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
               then 1 else 0) :=
        Finset.sum_congr rfl fun τ₂ hτ₂ ↦
          card_leftNbrs_interior P hgen hsucc hv_re_R ((mem_slabTraps_iff P hgen _ _).mp hτ₂)
      rw [hsum_L_rew, hsum_R_rew]
      -- Helper: at most one `τ₁ ∈ slabTraps sL` has `y_v ∈ (yBotRight τ₁, yTopRight τ₁)`, and
      -- such a `τ₁` exists iff `(v.re - t, v.im) ∈ interiorFreeSpace` for small `t > 0` (when local
      -- x-min).
      have hsplit_L_iff : ∀ (hmin : (P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
          (P.vert v).re < (P.vert (P.prevVertIdx v)).re),
          (∃ τ₁ ∈ slabTraps P hgen sL,
            P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁) ↔
          (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
            (⟨(P.vert v).re - t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace) := by
        intro hmin
        constructor
        · rintro ⟨τ₁, hτ₁_m, hlo, hhi⟩
          have hτ₁ : τ₁.1.1 = sL := (mem_slabTraps_iff P hgen _ _).mp hτ₁_m
          have ho_b : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < (P.vert v).im} :=
            isOpen_lt (P.continuous_edgeY _) continuous_const
          have ho_t : IsOpen {x : ℝ | (P.vert v).im < P.edgeY (P.topEdge hgen τ₁) x} :=
            isOpen_lt continuous_const (P.continuous_edgeY _)
          have hmem_bt : (P.vert v).re ∈ {x : ℝ | P.edgeY (P.botEdge hgen τ₁) x < (P.vert v).im} ∩
              {x : ℝ | (P.vert v).im < P.edgeY (P.topEdge hgen τ₁) x} :=
            ⟨by change P.edgeY (P.botEdge hgen τ₁) (P.vert v).re < _
                rw [hv_re_R, ← hτ₁]; exact P.yBotRight_eq hgen τ₁ ▸ hlo,
             by change _ < P.edgeY (P.topEdge hgen τ₁) (P.vert v).re
                rw [hv_re_R, ← hτ₁]; exact P.yTopRight_eq hgen τ₁ ▸ hhi⟩
          obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (ho_b.inter ho_t) _ hmem_bt
          refine ⟨min δ₁ (P.slabRight sL - P.slabLeft sL),
            lt_min hδ₁ (sub_pos.mpr (P.slabLeft_lt_slabRight sL)), fun t ht ↦ ?_⟩
          have hdist : dist ((P.vert v).re - t) (P.vert v).re < δ₁ := by
            rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht.1]
            exact ht.2.trans_le (min_le_left _ _)
          have hbt := hsub₁ hdist
          have hts : t < P.slabRight sL - P.slabLeft sL := ht.2.trans_le (min_le_right _ _)
          exact P.openTrap_subset_interiorFreeSpace hgen τ₁
            ((P.mem_openTrap_iff hgen τ₁ _).mpr
              ⟨by rw [hτ₁]; change P.slabLeft sL < (P.vert v).re - t; linarith [hv_re_R],
               by rw [hτ₁]; change (P.vert v).re - t < P.slabRight sL; linarith [hv_re_R, ht.1],
               hbt.1, hbt.2⟩)
        · rintro ⟨δ, hδ, h⟩
          let t₀ := min (δ / 2) ((P.slabRight sL - P.slabLeft sL) / 2)
          have ht₀_pos : 0 < t₀ := by
            have := P.slabLeft_lt_slabRight sL; dsimp only [t₀]; positivity
          have ht₀_δ : t₀ < δ := (min_le_left _ _).trans_lt (by linarith)
          have ht₀_s : t₀ < P.slabRight sL - P.slabLeft sL :=
            (min_le_right _ _).trans_lt (by linarith [P.slabLeft_lt_slabRight sL])
          let w₀ : ℂ := ⟨(P.vert v).re - t₀, (P.vert v).im⟩
          have hw₀_int : w₀ ∈ P.interiorFreeSpace := h t₀ ⟨ht₀_pos, ht₀_δ⟩
          have hw₀_L : P.slabLeft sL < w₀.re := by dsimp only [w₀]; linarith [hv_re_R]
          have hw₀_R : w₀.re < P.slabRight sL := by dsimp only [w₀]; linarith [hv_re_R]
          obtain ⟨τ₁, hτ₁_open⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen hw₀_int
            (P.notMem_xCoords_of_mem_slab sL hw₀_L hw₀_R)
          have hτ₁' := (P.mem_openTrap_iff hgen τ₁ w₀).mp hτ₁_open
          have hτ₁_s : τ₁.1.1 = sL := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · linarith [P.slabRight_le_slabLeft_of_lt hlt, hτ₁'.2.1]
            · linarith [P.slabRight_le_slabLeft_of_lt hlt, hτ₁'.1]
          -- Neither `botEdge τ₁` nor `topEdge τ₁` can pass through `v` (since `v, prevVertIdx v ∉
          -- slabEdges sL`).
          have hnot_v_sL : v ∉ P.slabEdges sL ∧ P.prevVertIdx v ∉ P.slabEdges sL := by
            constructor <;> intro hm
            · have hc := (P.edgeCrossesSlab_iff sL v).mp ((P.mem_slabEdges_iff sL v).mp hm)
              rw [P.edgeXMin_eq_min, min_eq_left hmin.1.le, hv_re_R] at hc
              linarith [P.slabLeft_lt_slabRight sL]
            · have hc := (P.edgeCrossesSlab_iff sL _).mp ((P.mem_slabEdges_iff sL _).mp hm)
              rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, min_eq_right hmin.2.le,
                hv_re_R] at hc
              linarith [P.slabLeft_lt_slabRight sL]
          -- Also as `t → 0+`, `⟨v.re - t, v.im⟩` stays inside `openTrap τ₁` (connected segment in
          -- `P.interiorFreeSpace`!).
          have hseg_in : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, (⟨(P.vert v).re -
            t, (P.vert v).im⟩ : ℂ) ∈ P.openTrap hgen τ₁ := by
            intro t ht
            have hmem_int : (⟨(P.vert v).re - t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace :=
              h t ⟨ht.1, ht.2.trans ht₀_δ⟩
            -- The horizontal segment from `w₀` to `⟨v.re - t, v.im⟩` lies in `interiorFreeSpace`
            -- and avoids `P.boundary`,
            -- hence cannot cross `botEdge τ₁` or `topEdge τ₁`!
            have hL_t : P.slabLeft sL < (P.vert v).re - t := by linarith [hv_re_R, ht.2]
            have hR_t : (P.vert v).re - t < P.slabRight sL := by linarith [hv_re_R, ht.1]
            have hbot_lt : P.edgeY (P.botEdge hgen τ₁) ((P.vert v).re - t) < (P.vert v).im := by
              by_contra hge
              push Not at hge
              have hcont : Continuous (fun x ↦ P.edgeY (P.botEdge hgen τ₁) x - (P.vert v).im) :=
                (P.continuous_edgeY _).sub continuous_const
              have h0 : (0 : ℝ) ∈ Set.Icc (P.edgeY (P.botEdge hgen τ₁) w₀.re - (P.vert v).im)
                  (P.edgeY (P.botEdge hgen τ₁) ((P.vert v).re - t) - (P.vert v).im) :=
                ⟨by linarith [hτ₁'.2.2.1], by linarith⟩
              obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc (by dsimp only [w₀]; linarith [ht.2])
                hcont.continuousOn h0
              have hc_mem_t : (P.vert v).re - c ∈ Set.Ioo (0 : ℝ) δ :=
                ⟨by linarith [hcI.2, ht.1], by dsimp only [w₀] at hcI; linarith [hcI.1, ht₀_δ]⟩
              have hc_int : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace := by
                have := h ((P.vert v).re - c) hc_mem_t
                simpa [sub_sub_cancel] using this
              have hc_bd : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.boundary := by
                rw [P.boundary_eq_iUnion_edgeSet]
                exact Set.mem_iUnion.mpr ⟨P.botEdge hgen τ₁,
                  P.mem_edgeSet_of_slabEdge hgen (hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                    (hw₀_L.le.trans hcI.1) (hcI.2.trans hR_t.le) (by linarith)⟩
              exact Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hc_int hc_bd
            have htop_gt : (P.vert v).im < P.edgeY (P.topEdge hgen τ₁) ((P.vert v).re - t) := by
              by_contra hle
              push Not at hle
              have hcont : Continuous (fun x ↦ P.edgeY (P.topEdge hgen τ₁) x - (P.vert v).im) :=
                (P.continuous_edgeY _).sub continuous_const
              have h0 : (0 : ℝ) ∈ Set.Icc (P.edgeY (P.topEdge hgen τ₁) ((P.vert v).re - t) -
                (P.vert v).im)
                  (P.edgeY (P.topEdge hgen τ₁) w₀.re - (P.vert v).im) :=
                ⟨by linarith, by linarith [hτ₁'.2.2.2]⟩
              obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc' (by dsimp only [w₀]; linarith [ht.2])
                hcont.continuousOn h0
              have hc_mem_t : (P.vert v).re - c ∈ Set.Ioo (0 : ℝ) δ :=
                ⟨by linarith [hcI.2, ht.1], by dsimp only [w₀] at hcI; linarith [hcI.1, ht₀_δ]⟩
              have hc_int : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace := by
                have := h ((P.vert v).re - c) hc_mem_t
                simpa [sub_sub_cancel] using this
              have hc_bd : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.boundary := by
                rw [P.boundary_eq_iUnion_edgeSet]
                exact Set.mem_iUnion.mpr ⟨P.topEdge hgen τ₁,
                  P.mem_edgeSet_of_slabEdge hgen (hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
                    (hw₀_L.le.trans hcI.1) (hcI.2.trans hR_t.le) (by linarith)⟩
              exact Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hc_int hc_bd
            exact (P.mem_openTrap_iff hgen τ₁ _).mpr ⟨hτ₁_s ▸ hL_t, hτ₁_s ▸ hR_t, hbot_lt, htop_gt⟩
          have hcl_mem : P.vert v ∈ P.closedTrap hgen τ₁ := by
            rw [← P.closure_openTrap hgen τ₁, Metric.mem_closure_iff]
            intro ε hε
            let t1 := min (ε / 2) (t₀ / 2)
            have ht1_pos : 0 < t1 := by positivity
            refine ⟨⟨(P.vert v).re - t1, (P.vert v).im⟩,
              hseg_in t1 ⟨ht1_pos, (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
            rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
            have hre : (P.vert v - ⟨(P.vert v).re - t1, (P.vert v).im⟩).re = t1 := by simp
            have him : (P.vert v - ⟨(P.vert v).re - t1, (P.vert v).im⟩).im = 0 := by simp
            rw [hre, him, mul_zero, add_zero, ← sq, Real.sqrt_sq ht1_pos.le]
            exact (min_le_left _ _).trans_lt (by linarith)
          have hcl' := (P.mem_closedTrap_iff hgen τ₁ (P.vert v)).mp hcl_mem
          have hne_bot : P.edgeY (P.botEdge hgen τ₁) (P.slabRight sL) ≠ (P.vert v).im := by
            intro heq
            have hor := (edgeY_eq_vert_im_iff P hgen (hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
              ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mp heq
            rcases hor with h1 | h1
            · exact hnot_v_sL.1 (h1 ▸ hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
            · exact hnot_v_sL.2 (h1 ▸ hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
          have hne_top : P.edgeY (P.topEdge hgen τ₁) (P.slabRight sL) ≠ (P.vert v).im := by
            intro heq
            have hor := (edgeY_eq_vert_im_iff P hgen (hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
              ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mp heq
            rcases hor with h1 | h1
            · exact hnot_v_sL.1 (h1 ▸ hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
            · exact hnot_v_sL.2 (h1 ▸ hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
          refine ⟨τ₁, (mem_slabTraps_iff P hgen _ _).mpr hτ₁_s, ?_, ?_⟩
          · rw [P.yBotRight_eq, hτ₁_s]
            exact lt_of_le_of_ne (hv_re_R ▸ hcl'.2.2.1) hne_bot
          · rw [P.yTopRight_eq, hτ₁_s]
            exact lt_of_le_of_ne (hv_re_R ▸ hcl'.2.2.2) hne_top.symm
      -- Mirror for `sR` when `v` is a local `x`-max!
      have hsplit_R_iff : ∀ (hmax : (P.vert (P.nextVertIdx v)).re < (P.vert v).re ∧
          (P.vert (P.prevVertIdx v)).re < (P.vert v).re),
          (∃ τ₂ ∈ slabTraps P hgen sR,
            P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂) ↔
          (∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
            (⟨(P.vert v).re + t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace) := by
        intro hmax
        constructor
        · rintro ⟨τ₂, hτ₂_m, hlo, hhi⟩
          have hτ₂ : τ₂.1.1 = sR := (mem_slabTraps_iff P hgen _ _).mp hτ₂_m
          have ho_b : IsOpen {x : ℝ | P.edgeY (P.botEdge hgen τ₂) x < (P.vert v).im} :=
            isOpen_lt (P.continuous_edgeY _) continuous_const
          have ho_t : IsOpen {x : ℝ | (P.vert v).im < P.edgeY (P.topEdge hgen τ₂) x} :=
            isOpen_lt continuous_const (P.continuous_edgeY _)
          have hmem_bt : (P.vert v).re ∈ {x : ℝ | P.edgeY (P.botEdge hgen τ₂) x < (P.vert v).im} ∩
              {x : ℝ | (P.vert v).im < P.edgeY (P.topEdge hgen τ₂) x} :=
            ⟨by change P.edgeY (P.botEdge hgen τ₂) (P.vert v).re < _
                rw [hv_re_L, ← hτ₂]; exact P.yBotLeft_eq hgen τ₂ ▸ hlo,
             by change _ < P.edgeY (P.topEdge hgen τ₂) (P.vert v).re
                rw [hv_re_L, ← hτ₂]; exact P.yTopLeft_eq hgen τ₂ ▸ hhi⟩
          obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp (ho_b.inter ho_t) _ hmem_bt
          refine ⟨min δ₁ (P.slabRight sR - P.slabLeft sR),
            lt_min hδ₁ (sub_pos.mpr (P.slabLeft_lt_slabRight sR)), fun t ht ↦ ?_⟩
          have hdist : dist ((P.vert v).re + t) (P.vert v).re < δ₁ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1]
            exact ht.2.trans_le (min_le_left _ _)
          have hbt := hsub₁ hdist
          have hts : t < P.slabRight sR - P.slabLeft sR := ht.2.trans_le (min_le_right _ _)
          exact P.openTrap_subset_interiorFreeSpace hgen τ₂
            ((P.mem_openTrap_iff hgen τ₂ _).mpr
              ⟨by rw [hτ₂]; change P.slabLeft sR < (P.vert v).re + t; linarith [hv_re_L, ht.1],
               by rw [hτ₂]; change (P.vert v).re + t < P.slabRight sR; linarith [hv_re_L],
               hbt.1, hbt.2⟩)
        · rintro ⟨δ, hδ, h⟩
          let t₀ := min (δ / 2) ((P.slabRight sR - P.slabLeft sR) / 2)
          have ht₀_pos : 0 < t₀ := by
            have := P.slabLeft_lt_slabRight sR; dsimp only [t₀]; positivity
          have ht₀_δ : t₀ < δ := (min_le_left _ _).trans_lt (by linarith)
          have ht₀_s : t₀ < P.slabRight sR - P.slabLeft sR :=
            (min_le_right _ _).trans_lt (by linarith [P.slabLeft_lt_slabRight sR])
          let w₀ : ℂ := ⟨(P.vert v).re + t₀, (P.vert v).im⟩
          have hw₀_int : w₀ ∈ P.interiorFreeSpace := h t₀ ⟨ht₀_pos, ht₀_δ⟩
          have hw₀_L : P.slabLeft sR < w₀.re := by dsimp only [w₀]; linarith [hv_re_L]
          have hw₀_R : w₀.re < P.slabRight sR := by dsimp only [w₀]; linarith [hv_re_L]
          obtain ⟨τ₂, hτ₂_open⟩ := P.exists_openTrap_of_mem_interiorFreeSpace hgen hw₀_int
            (P.notMem_xCoords_of_mem_slab sR hw₀_L hw₀_R)
          have hτ₂' := (P.mem_openTrap_iff hgen τ₂ w₀).mp hτ₂_open
          have hτ₂_s : τ₂.1.1 = sR := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · linarith [P.slabRight_le_slabLeft_of_lt hlt, hτ₂'.2.1]
            · linarith [P.slabRight_le_slabLeft_of_lt hlt, hτ₂'.1]
          have hnot_v_sR : v ∉ P.slabEdges sR ∧ P.prevVertIdx v ∉ P.slabEdges sR := by
            constructor <;> intro hm
            · have hc := (P.edgeCrossesSlab_iff sR v).mp ((P.mem_slabEdges_iff sR v).mp hm)
              rw [P.edgeXMax_eq_max, max_eq_left hmax.1.le, hv_re_L] at hc
              linarith [P.slabLeft_lt_slabRight sR]
            · have hc := (P.edgeCrossesSlab_iff sR _).mp ((P.mem_slabEdges_iff sR _).mp hm)
              rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, max_eq_right hmax.2.le,
                hv_re_L] at hc
              linarith [P.slabLeft_lt_slabRight sR]
          have hseg_in : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, (⟨(P.vert v).re +
            t, (P.vert v).im⟩ : ℂ) ∈ P.openTrap hgen τ₂ := by
            intro t ht
            have hL_t : P.slabLeft sR < (P.vert v).re + t := by linarith [hv_re_L, ht.1]
            have hR_t : (P.vert v).re + t < P.slabRight sR := by linarith [hv_re_L, ht.2]
            have hbot_lt : P.edgeY (P.botEdge hgen τ₂) ((P.vert v).re + t) < (P.vert v).im := by
              by_contra hge
              push Not at hge
              have hcont : Continuous (fun x ↦ P.edgeY (P.botEdge hgen τ₂) x - (P.vert v).im) :=
                (P.continuous_edgeY _).sub continuous_const
              have h0 : (0 : ℝ) ∈ Set.Icc (P.edgeY (P.botEdge hgen τ₂) w₀.re - (P.vert v).im)
                  (P.edgeY (P.botEdge hgen τ₂) ((P.vert v).re + t) - (P.vert v).im) :=
                ⟨by linarith [hτ₂'.2.2.1], by linarith⟩
              obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc' (by dsimp only [w₀]; linarith [ht.2])
                hcont.continuousOn h0
              have hc_mem_t : c - (P.vert v).re ∈ Set.Ioo (0 : ℝ) δ :=
                ⟨by linarith [hcI.1, ht.1], by dsimp only [w₀] at hcI; linarith [hcI.2, ht₀_δ]⟩
              have hc_int : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace := by
                have := h (c - (P.vert v).re) hc_mem_t
                simpa [add_sub_cancel] using this
              have hc_bd : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.boundary := by
                rw [P.boundary_eq_iUnion_edgeSet]
                exact Set.mem_iUnion.mpr ⟨P.botEdge hgen τ₂,
                  P.mem_edgeSet_of_slabEdge hgen (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                    (hL_t.le.trans hcI.1) (hcI.2.trans hw₀_R.le) (by linarith)⟩
              exact Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hc_int hc_bd
            have htop_gt : (P.vert v).im < P.edgeY (P.topEdge hgen τ₂) ((P.vert v).re + t) := by
              by_contra hle
              push Not at hle
              have hcont : Continuous (fun x ↦ P.edgeY (P.topEdge hgen τ₂) x - (P.vert v).im) :=
                (P.continuous_edgeY _).sub continuous_const
              have h0 : (0 : ℝ) ∈ Set.Icc (P.edgeY (P.topEdge hgen τ₂) ((P.vert v).re +
                t) - (P.vert v).im)
                  (P.edgeY (P.topEdge hgen τ₂) w₀.re - (P.vert v).im) :=
                ⟨by linarith, by linarith [hτ₂'.2.2.2]⟩
              obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc (by dsimp only [w₀]; linarith [ht.2])
                hcont.continuousOn h0
              have hc_mem_t : c - (P.vert v).re ∈ Set.Ioo (0 : ℝ) δ :=
                ⟨by linarith [hcI.1, ht.1], by dsimp only [w₀] at hcI; linarith [hcI.2, ht₀_δ]⟩
              have hc_int : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace := by
                have := h (c - (P.vert v).re) hc_mem_t
                simpa [add_sub_cancel] using this
              have hc_bd : (⟨c, (P.vert v).im⟩ : ℂ) ∈ P.boundary := by
                rw [P.boundary_eq_iUnion_edgeSet]
                exact Set.mem_iUnion.mpr ⟨P.topEdge hgen τ₂,
                  P.mem_edgeSet_of_slabEdge hgen (hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
                    (hL_t.le.trans hcI.1) (hcI.2.trans hw₀_R.le) (by linarith)⟩
              exact Set.disjoint_left.mp P.disjoint_interiorFreeSpace_boundary hc_int hc_bd
            exact (P.mem_openTrap_iff hgen τ₂ _).mpr ⟨hτ₂_s ▸ hL_t, hτ₂_s ▸ hR_t, hbot_lt, htop_gt⟩
          have hcl_mem : P.vert v ∈ P.closedTrap hgen τ₂ := by
            rw [← P.closure_openTrap hgen τ₂, Metric.mem_closure_iff]
            intro ε hε
            let t1 := min (ε / 2) (t₀ / 2)
            have ht1_pos : 0 < t1 := by positivity
            refine ⟨⟨(P.vert v).re + t1, (P.vert v).im⟩,
              hseg_in t1 ⟨ht1_pos, (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
            rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
            have hre : (P.vert v - ⟨(P.vert v).re + t1, (P.vert v).im⟩).re = -t1 := by simp
            have him : (P.vert v - ⟨(P.vert v).re + t1, (P.vert v).im⟩).im = 0 := by simp
            rw [hre, him, mul_zero, add_zero, neg_mul_neg, ← sq, Real.sqrt_sq ht1_pos.le]
            exact (min_le_left _ _).trans_lt (by linarith)
          have hcl' := (P.mem_closedTrap_iff hgen τ₂ (P.vert v)).mp hcl_mem
          have hne_bot : P.edgeY (P.botEdge hgen τ₂) (P.slabLeft sR) ≠ (P.vert v).im := by
            intro heq
            have hor := (edgeY_eq_vert_im_iff P hgen (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
              ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mp heq
            rcases hor with h1 | h1
            · exact hnot_v_sR.1 (h1 ▸ hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
            · exact hnot_v_sR.2 (h1 ▸ hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
          have hne_top : P.edgeY (P.topEdge hgen τ₂) (P.slabLeft sR) ≠ (P.vert v).im := by
            intro heq
            have hor := (edgeY_eq_vert_im_iff P hgen (hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
              ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mp heq
            rcases hor with h1 | h1
            · exact hnot_v_sR.1 (h1 ▸ hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
            · exact hnot_v_sR.2 (h1 ▸ hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
          refine ⟨τ₂, (mem_slabTraps_iff P hgen _ _).mpr hτ₂_s, ?_, ?_⟩
          · rw [P.yBotLeft_eq, hτ₂_s]
            exact lt_of_le_of_ne (hv_re_L ▸ hcl'.2.2.1) hne_bot
          · rw [P.yTopLeft_eq, hτ₂_s]
            exact lt_of_le_of_ne (hv_re_L ▸ hcl'.2.2.2) hne_top.symm
      -- Now case split on local x-min, local x-max, or continuation!
      rw [PolygonalDomain.vertDelta_eq, localVertexDelta_eq]
      by_cases hmin : (P.vert v).re < (P.vert (P.nextVertIdx v)).re ∧
          (P.vert v).re < (P.vert (P.prevVertIdx v)).re
      · simp only [eq_true hmin, ↓reduceIte]
        -- Local x-min (`v, prevVertIdx v ∈ slabEdges sR`, neither in `slabEdges sL`).
        have hnot_sL : v ∉ P.slabEdges sL ∧ P.prevVertIdx v ∉ P.slabEdges sL := by
          constructor <;> intro hm
          · have hc := (P.edgeCrossesSlab_iff sL v).mp ((P.mem_slabEdges_iff sL v).mp hm)
            rw [P.edgeXMin_eq_min, min_eq_left hmin.1.le, hv_re_R] at hc
            linarith [P.slabLeft_lt_slabRight sL]
          · have hc := (P.edgeCrossesSlab_iff sL _).mp ((P.mem_slabEdges_iff sL _).mp hm)
            rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, min_eq_right hmin.2.le, hv_re_R] at hc
            linarith [P.slabLeft_lt_slabRight sL]
        -- No degenerate trap in `sL`, and no split trap in `sR`!
        have hno_deg_L : ∀ τ₁ ∈ slabTraps P hgen sL, P.yBotRight hgen τ₁ ≠ P.yTopRight hgen τ₁ := by
          intro τ₁ hτ₁ heq
          have hpair := (yBotRight_eq_yTopRight_iff P hgen hv_re_R
            ((mem_slabTraps_iff P hgen _ _).mp hτ₁)).mp heq
          have hv_m : v ∈ ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) :=
            hpair.symm ▸ Or.inl rfl
          rcases hv_m with h | h
          · exact hnot_sL.1
              (h ▸ ((mem_slabTraps_iff P hgen _ _).mp hτ₁) ▸ P.botEdge_mem_slabEdges hgen τ₁)
          · exact hnot_sL.1
              (h ▸ ((mem_slabTraps_iff P hgen _ _).mp hτ₁) ▸ P.topEdge_mem_slabEdges hgen τ₁)
        obtain ⟨j_w, hjw⟩ := localMin_wedge_slot P hgen hv_re_L hmin
        have hno_split_R : ∀ τ₂ ∈ slabTraps P hgen sR,
            ¬ (P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂) := by
          intro τ₂ hτ₂ hsp
          have hτ₂_s := (mem_slabTraps_iff P hgen _ _).mp hτ₂
          have hy_j : P.edgeY (P.slabEdge hgen sR ⟨j_w.1, by omega⟩) (P.slabLeft sR) =
            (P.vert v).im :=
            (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sR _)
              ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mpr
                (mem_pair_left hjw)
          by_cases hkj : j_w.1 ≤ τ₂.1.2.1
          · have hle : P.edgeY (P.slabEdge hgen sR ⟨j_w.1, by omega⟩) (P.slabLeft sR) ≤
                P.yBotLeft hgen τ₂ := by
              rw [P.yBotLeft_eq, P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
              exact edgeY_slabEdge_mono_eq hgen hτ₂_s.symm (by dsimp only; exact hkj)
                (congrArg P.slabLeft hτ₂_s.symm)
                le_rfl (P.slabLeft_lt_slabRight sR).le
            linarith [hsp.1]
          · have hge : P.yTopLeft hgen τ₂ ≤
                P.edgeY (P.slabEdge hgen sR ⟨j_w.1, by omega⟩) (P.slabLeft sR) := by
              rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
              exact edgeY_slabEdge_mono_eq hgen hτ₂_s (by dsimp only; omega)
                (congrArg P.slabLeft hτ₂_s)
                le_rfl (P.slabLeft_lt_slabRight _).le
            linarith [hsp.2]
        by_cases hleft : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
            (⟨(P.vert v).re - t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace
        · simp only [eq_true hleft, ↓reduceIte]
          -- SPLIT case: unique split trap `τ₁* ∈ sL`, and NO degenerate trap in `sR`!
          obtain ⟨τ₁_star, hτ₁_m, hsp_star⟩ := (hsplit_L_iff hmin).mpr hleft
          have hsumL : (∑ τ₁ ∈ slabTraps P hgen sL,
              (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
               else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
                 then 1 else 0)) = 1 := by
            rw [Finset.sum_eq_single τ₁_star]
            · simp only [hno_deg_L τ₁_star hτ₁_m, hsp_star, and_self, ↓reduceIte]
            · intro τ₁ hτ₁ hne
              have hnot_sp : ¬ (P.yBotRight hgen τ₁ < (P.vert v).im ∧
                  (P.vert v).im < P.yTopRight hgen τ₁) := by
                intro hsp
                have h1s := (mem_slabTraps_iff P hgen _ _).mp hτ₁
                have h2s := (mem_slabTraps_iff P hgen _ _).mp hτ₁_m
                have hj_ne : τ₁.1.2.1 ≠ τ₁_star.1.2.1 := fun hj ↦ hne (by
                  rcases τ₁ with ⟨⟨s1, j1⟩, h1⟩; rcases τ₁_star with ⟨⟨s2, j2⟩, h2⟩
                  dsimp only at h1s h2s hj
                  have hss : s1 = s2 := h1s.trans h2s.symm
                  subst hss; have : j1 = j2 := Fin.ext hj; subst this; rfl)
                rcases lt_or_gt_of_ne hj_ne with hlt | hgt
                · have hle : P.yTopRight hgen τ₁ ≤ P.yBotRight hgen τ₁_star := by
                    rw [P.yTopRight_eq, P.yBotRight_eq,
                      P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega),
                      P.botEdge_eq_slabEdge hgen τ₁_star (by have := τ₁_star.1.2.2; omega)]
                    have hss : τ₁.1.1 = τ₁_star.1.1 := h1s.trans h2s.symm
                    exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                      (congrArg P.slabRight hss)
                      (P.slabLeft_lt_slabRight _).le le_rfl
                  linarith [hsp.2, hsp_star.1]
                · have hle : P.yTopRight hgen τ₁_star ≤ P.yBotRight hgen τ₁ := by
                    rw [P.yTopRight_eq, P.yBotRight_eq,
                      P.topEdge_eq_slabEdge hgen τ₁_star (by have := τ₁_star.1.2.2; omega),
                      P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                    have hss : τ₁_star.1.1 = τ₁.1.1 := h2s.trans h1s.symm
                    exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                      (congrArg P.slabRight hss)
                      (P.slabLeft_lt_slabRight _).le le_rfl
                  linarith [hsp_star.2, hsp.1]
              simp only [hno_deg_L τ₁ hτ₁, hnot_sp, ↓reduceIte]
            · intro hnot; exact (hnot hτ₁_m).elim
          -- Show NO degenerate trap exists in `sR`: otherwise `openTrap τ₂` is wedge `j_w`,
          -- while `τ₁_star` connects to an active trap below `j_w` (slot `j_w - 1`), contradicting
          -- `not_active_succ_same_slab`!
          have hno_deg_R : ∀ τ₂ ∈ slabTraps P hgen sR, P.yBotLeft hgen τ₂ ≠ P.yTopLeft hgen τ₂ := by
            intro τ₂ hτ₂ heq
            have hτ₂_s := (mem_slabTraps_iff P hgen _ _).mp hτ₂
            have hpair := (yBotLeft_eq_yTopLeft_iff P hgen hv_re_L hτ₂_s).mp heq
            -- Pick a point `y` slightly below `(P.vert v).im` inside `(yBotRight τ₁_star, (P.vert
            -- v).im)`.
            -- Actually pick `y` above ALL edges of `sR` with index `< τ₂.1.2.1`!
            have hpos_j : 0 < τ₂.1.2.1 := by
              by_contra h0
              have hj0 : τ₂.1.2.1 = 0 := by omega
              -- `y_mid` in `(yBotRight τ₁_star, y_v)` hits a right neighbor `σ` in `sR` with
              -- `yBotLeft σ < y_v`,
              -- so `σ.1.2.1 < τ₂.1.2.1 = 0`, impossible!
              let ym := (P.yBotRight hgen τ₁_star + (P.vert v).im) / 2
              obtain ⟨σ, hσ_m, hσ_lo, hσ_hi⟩ := mem_rightNbr_openPortal_of_Ioo P hgen hsucc hv_re_R
                ((mem_slabTraps_iff P hgen _ _).mp hτ₁_m) (y := ym)
                (by dsimp only [ym]; linarith [hsp_star.1])
                (by dsimp only [ym]; linarith [hsp_star.1, hsp_star.2])
                (by dsimp only [ym]; linarith [hsp_star.1])
              have hσ_s : σ.1.1 = sR := Fin.ext (by
                have h1 := ((P.trapRightAdj_iff hgen τ₁_star σ).mp
                  ((mem_rightNbrs_iff P hgen τ₁_star σ).mp hσ_m)).1
                have h2 := (mem_slabTraps_iff P hgen _ _).mp hτ₁_m; omega)
              have hσ_lt : P.yBotLeft hgen σ < P.yBotLeft hgen τ₂ := by
                have hy_b : P.yBotLeft hgen τ₂ = (P.vert v).im := by
                  rw [P.yBotLeft_eq, hτ₂_s]
                  exact (edgeY_eq_vert_im_iff P hgen (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                    ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mpr
                      (mem_pair_left hpair)
                dsimp only [ym] at hσ_lo; linarith [hsp_star.1]
              have hle_b : P.yBotLeft hgen τ₂ ≤ P.yBotLeft hgen σ := by
                rw [P.yBotLeft_eq, P.yBotLeft_eq,
                  P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega),
                  P.botEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                have hss : τ₂.1.1 = σ.1.1 := hτ₂_s.trans hσ_s.symm
                exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                  (congrArg P.slabLeft hss)
                  le_rfl (P.slabLeft_lt_slabRight _).le
              linarith
            let j_prev : Fin ((P.slabEdges sR).card - 1) :=
              ⟨τ₂.1.2.1 - 1, by
                have h1 := τ₂.1.2.2
                have h2 := congrArg (fun s ↦ (P.slabEdges s).card) hτ₂_s
                omega⟩
            have hy_prev_lt : P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR) <
                (P.vert v).im := by
              have hle : P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR) ≤
                  (P.vert v).im := by
                have hy_b : P.yBotLeft hgen τ₂ = (P.vert v).im := by
                  rw [P.yBotLeft_eq, hτ₂_s]
                  exact (edgeY_eq_vert_im_iff P hgen (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                    ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mpr
                      (mem_pair_left hpair)
                rw [← hy_b, P.yBotLeft_eq,
                  P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
                exact edgeY_slabEdge_mono_eq hgen hτ₂_s.symm (by dsimp only [j_prev]; omega)
                  (congrArg P.slabLeft hτ₂_s.symm) le_rfl (P.slabLeft_lt_slabRight sR).le
              refine lt_of_le_of_ne hle fun heq' ↦ ?_
              have hm := (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sR _)
                ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mp heq'
              have hne1 : P.slabEdge hgen sR ⟨j_prev.1, by omega⟩ ≠ P.botEdge hgen τ₂ := fun h ↦ by
                rw [P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)] at h
                have := slabEdge_val_eq_of_eq hgen hτ₂_s.symm h
                dsimp only [j_prev] at this; omega
              have hne2 : P.slabEdge hgen sR ⟨j_prev.1, by omega⟩ ≠ P.topEdge hgen τ₂ := fun h ↦ by
                rw [P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)] at h
                have := slabEdge_val_eq_of_eq hgen hτ₂_s.symm h
                dsimp only [j_prev] at this; omega
              have hm2 : P.slabEdge hgen sR ⟨j_prev.1, by omega⟩ ∈
                  ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) := hpair.symm ▸ hm
              rcases hm2 with h | h <;> contradiction
            let ym := (max (P.yBotRight hgen τ₁_star)
              (P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR)) +
                (P.vert v).im) / 2
            have hym_lt : ym < (P.vert v).im := by
              dsimp only [ym]; linarith [max_lt hsp_star.1 hy_prev_lt]
            have hym_gt1 : P.yBotRight hgen τ₁_star < ym := by
              dsimp only [ym]
              linarith [le_max_left (P.yBotRight hgen τ₁_star)
                (P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR)),
                max_lt hsp_star.1 hy_prev_lt]
            have hym_gt2 : P.edgeY (P.slabEdge hgen sR ⟨j_prev.1,
              by omega⟩) (P.slabLeft sR) < ym := by
              dsimp only [ym]
              linarith [le_max_right (P.yBotRight hgen τ₁_star)
                (P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR)),
                max_lt hsp_star.1 hy_prev_lt]
            obtain ⟨σ, hσ_m, hσ_lo, hσ_hi⟩ := mem_rightNbr_openPortal_of_Ioo P hgen hsucc hv_re_R
              ((mem_slabTraps_iff P hgen _ _).mp hτ₁_m) hym_gt1 (hym_lt.trans hsp_star.2) hym_lt.ne
            have hσ_s : σ.1.1 = sR := Fin.ext (by
              have h1 := ((P.trapRightAdj_iff hgen τ₁_star σ).mp
                ((mem_rightNbrs_iff P hgen τ₁_star σ).mp hσ_m)).1
              have h2 := (mem_slabTraps_iff P hgen _ _).mp hτ₁_m; omega)
            -- `σ` must have `σ.1.2.1 + 1 = τ₂.1.2.1`!
            have hσ_j : σ.1.2.1 + 1 = τ₂.1.2.1 := by
              have hlt1 : σ.1.2.1 < τ₂.1.2.1 := by
                by_contra hge
                have hle : P.yBotLeft hgen τ₂ ≤ P.yBotLeft hgen σ := by
                  rw [P.yBotLeft_eq, P.yBotLeft_eq,
                    P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega),
                    P.botEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                  have hss : τ₂.1.1 = σ.1.1 := hτ₂_s.trans hσ_s.symm
                  exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                    (congrArg P.slabLeft hss)
                    le_rfl (P.slabLeft_lt_slabRight _).le
                have hy_b : P.yBotLeft hgen τ₂ = (P.vert v).im := by
                  rw [P.yBotLeft_eq, hτ₂_s]
                  exact (edgeY_eq_vert_im_iff P hgen (hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                    ⟨le_rfl, (P.slabLeft_lt_slabRight sR).le⟩ hv_re_L).mpr
                      (mem_pair_left hpair)
                linarith
              have hge1 : j_prev.1 ≤ σ.1.2.1 := by
                by_contra hlt2
                have hle : P.yTopLeft hgen σ ≤
                    P.edgeY (P.slabEdge hgen sR ⟨j_prev.1, by omega⟩) (P.slabLeft sR) := by
                  rw [P.yTopLeft_eq, P.topEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hσ_s (by dsimp only; omega)
                    (congrArg P.slabLeft hσ_s)
                    le_rfl (P.slabLeft_lt_slabRight _).le
                linarith
              dsimp only [j_prev] at hge1; omega
            exact P.not_active_succ_same_slab hgen (hσ_s.trans hτ₂_s.symm) hσ_j
          have hsumR : (∑ τ₂ ∈ slabTraps P hgen sR,
              (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
               else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
                 then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun τ₂ hτ₂ ↦ by
              simp only [hno_deg_R τ₂ hτ₂, hno_split_R τ₂ hτ₂, ↓reduceIte]
          rw [hsumL, hsumR]; norm_num
        · simp only [eq_false hleft, ↓reduceIte]
          -- START case: NO split trap in `sL`, and unique degenerate wedge trap `τ_w ∈ sR`!
          have hno_split_L : ∀ τ₁ ∈ slabTraps P hgen sL,
              ¬ (P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁) :=
            fun τ₁ hτ₁ hsp ↦ hleft ((hsplit_L_iff hmin).mp ⟨τ₁, hτ₁, hsp⟩)
          have hsumL : (∑ τ₁ ∈ slabTraps P hgen sL,
              (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
               else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
                 then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun τ₁ hτ₁ ↦ by
              simp only [hno_deg_L τ₁ hτ₁, hno_split_L τ₁ hτ₁, ↓reduceIte]
          have hact := localMin_wedge_active_of_not_left P hgen hv_re_L hmin hjw hleft
          let τ_w : P.ActiveTrap hgen := ⟨⟨sR, j_w⟩, hact⟩
          have hτw_m : τ_w ∈ slabTraps P hgen sR := (mem_slabTraps_iff P hgen _ _).mpr rfl
          have hτw_deg : P.yBotLeft hgen τ_w = P.yTopLeft hgen τ_w :=
            (yBotLeft_eq_yTopLeft_iff P hgen hv_re_L rfl).mpr (by
              rw [P.botEdge_eq_slabEdge hgen τ_w (by have := τ_w.1.2.2; omega),
                P.topEdge_eq_slabEdge hgen τ_w (by have := τ_w.1.2.2; omega)]; exact hjw)
          have hsumR : (∑ τ₂ ∈ slabTraps P hgen sR,
              (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
               else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
                 then 1 else 0)) = -1 := by
            rw [Finset.sum_eq_single τ_w]
            · simp only [hτw_deg, ↓reduceIte]
            · intro τ₂ hτ₂ hne
              have hndeg : P.yBotLeft hgen τ₂ ≠ P.yTopLeft hgen τ₂ := by
                intro heq
                have hτ₂_s := (mem_slabTraps_iff P hgen _ _).mp hτ₂
                have hp := (yBotLeft_eq_yTopLeft_iff P hgen hv_re_L hτ₂_s).mp heq
                have hj_eq : τ₂.1.2.1 = j_w.1 := by
                  by_contra hne_j
                  have h1 : P.botEdge hgen τ₂ ∈ ({P.slabEdge hgen sR ⟨j_w.1, by omega⟩,
                      P.slabEdge hgen sR ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) :=
                    hjw.symm ▸ hp ▸ Or.inl rfl
                  have h2 : P.topEdge hgen τ₂ ∈ ({P.slabEdge hgen sR ⟨j_w.1, by omega⟩,
                      P.slabEdge hgen sR ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) :=
                    hjw.symm ▸ hp ▸ Or.inr rfl
                  rw [P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)] at h1
                  rw [P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)] at h2
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · have := slabEdge_val_eq_of_eq hgen hτ₂_s h1; dsimp only at this; omega
                  · have := slabEdge_val_eq_of_eq hgen hτ₂_s h1; dsimp only at this; omega
                  · have a1 := slabEdge_val_eq_of_eq hgen hτ₂_s h1
                    have a2 := slabEdge_val_eq_of_eq hgen hτ₂_s h2
                    dsimp only at a1 a2; omega
                  · have a1 := slabEdge_val_eq_of_eq hgen hτ₂_s h1
                    have a2 := slabEdge_val_eq_of_eq hgen hτ₂_s h2
                    dsimp only at a1 a2; omega
                apply hne
                rcases τ₂ with ⟨⟨s2, j2⟩, h2⟩
                dsimp only [τ_w] at hτ₂_s hj_eq ⊢; subst hτ₂_s
                have : j2 = j_w := Fin.ext hj_eq; subst this; rfl
              simp only [hndeg, hno_split_R τ₂ hτ₂, ↓reduceIte]
            · intro hnot; exact (hnot hτw_m).elim
          rw [hsumL, hsumR]; norm_num
      · by_cases hmax : (P.vert (P.nextVertIdx v)).re < (P.vert v).re ∧
            (P.vert (P.prevVertIdx v)).re < (P.vert v).re
        · simp only [eq_false hmin, eq_true hmax, ↓reduceIte]
          -- Local x-max (`v, prevVertIdx v ∈ slabEdges sL`, neither in `slabEdges sR`): mirror!
          have hnot_sR : v ∉ P.slabEdges sR ∧ P.prevVertIdx v ∉ P.slabEdges sR := by
            constructor <;> intro hm
            · have hc := (P.edgeCrossesSlab_iff sR v).mp ((P.mem_slabEdges_iff sR v).mp hm)
              rw [P.edgeXMax_eq_max, max_eq_left hmax.1.le, hv_re_L] at hc
              linarith [P.slabLeft_lt_slabRight sR]
            · have hc := (P.edgeCrossesSlab_iff sR _).mp ((P.mem_slabEdges_iff sR _).mp hm)
              rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, max_eq_right hmax.2.le,
                hv_re_L] at hc
              linarith [P.slabLeft_lt_slabRight sR]
          have hno_deg_R : ∀ τ₂ ∈ slabTraps P hgen sR, P.yBotLeft hgen τ₂ ≠ P.yTopLeft hgen τ₂ := by
            intro τ₂ hτ₂ heq
            have hpair := (yBotLeft_eq_yTopLeft_iff P hgen hv_re_L
              ((mem_slabTraps_iff P hgen _ _).mp hτ₂)).mp heq
            have hv_m : v ∈ ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) :=
              hpair.symm ▸ Or.inl rfl
            rcases hv_m with h | h
            · exact hnot_sR.1
                (h ▸ ((mem_slabTraps_iff P hgen _ _).mp hτ₂) ▸ P.botEdge_mem_slabEdges hgen τ₂)
            · exact hnot_sR.1
                (h ▸ ((mem_slabTraps_iff P hgen _ _).mp hτ₂) ▸ P.topEdge_mem_slabEdges hgen τ₂)
          obtain ⟨j_w, hjw⟩ := localMax_wedge_slot P hgen hv_re_R hmax
          have hno_split_L : ∀ τ₁ ∈ slabTraps P hgen sL,
              ¬ (P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁) := by
            intro τ₁ hτ₁ hsp
            have hτ₁_s := (mem_slabTraps_iff P hgen _ _).mp hτ₁
            have hy_j : P.edgeY (P.slabEdge hgen sL ⟨j_w.1, by omega⟩) (P.slabRight sL) =
              (P.vert v).im :=
              (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sL _)
                ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mpr
                  (mem_pair_left hjw)
            by_cases hkj : j_w.1 ≤ τ₁.1.2.1
            · have hle : P.edgeY (P.slabEdge hgen sL ⟨j_w.1, by omega⟩) (P.slabRight sL) ≤
                  P.yBotRight hgen τ₁ := by
                rw [P.yBotRight_eq,
                  P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                exact edgeY_slabEdge_mono_eq hgen hτ₁_s.symm (by dsimp only; exact hkj)
                  (congrArg P.slabRight hτ₁_s.symm)
                  (P.slabLeft_lt_slabRight sL).le le_rfl
              linarith [hsp.1]
            · have hge : P.yTopRight hgen τ₁ ≤
                  P.edgeY (P.slabEdge hgen sL ⟨j_w.1, by omega⟩) (P.slabRight sL) := by
                rw [P.yTopRight_eq,
                  P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                exact edgeY_slabEdge_mono_eq hgen hτ₁_s (by dsimp only; omega)
                  (congrArg P.slabRight hτ₁_s)
                  (P.slabLeft_lt_slabRight _).le le_rfl
              linarith [hsp.2]
          by_cases hright : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
              (⟨(P.vert v).re + t, (P.vert v).im⟩ : ℂ) ∈ P.interiorFreeSpace
          · simp only [eq_true hright, ↓reduceIte]
            -- MERGE case: unique split trap `τ₂* ∈ sR`, and NO degenerate trap in `sL`!
            obtain ⟨τ₂_star, hτ₂_m, hsp_star⟩ := (hsplit_R_iff hmax).mpr hright
            have hsumR : (∑ τ₂ ∈ slabTraps P hgen sR,
                (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
                 else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
                   then 1 else 0)) = 1 := by
              rw [Finset.sum_eq_single τ₂_star]
              · simp only [hno_deg_R τ₂_star hτ₂_m, hsp_star, and_self, ↓reduceIte]
              · intro τ₂ hτ₂ hne
                have hnot_sp : ¬ (P.yBotLeft hgen τ₂ < (P.vert v).im ∧
                    (P.vert v).im < P.yTopLeft hgen τ₂) := by
                  intro hsp
                  have h1s := (mem_slabTraps_iff P hgen _ _).mp hτ₂
                  have h2s := (mem_slabTraps_iff P hgen _ _).mp hτ₂_m
                  have hj_ne : τ₂.1.2.1 ≠ τ₂_star.1.2.1 := fun hj ↦ hne (by
                    rcases τ₂ with ⟨⟨s1, j1⟩, h1⟩; rcases τ₂_star with ⟨⟨s2, j2⟩, h2⟩
                    dsimp only at h1s h2s hj
                    have hss : s1 = s2 := h1s.trans h2s.symm
                    subst hss; have : j1 = j2 := Fin.ext hj; subst this; rfl)
                  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
                  · have hle : P.yTopLeft hgen τ₂ ≤ P.yBotLeft hgen τ₂_star := by
                      rw [P.yTopLeft_eq, P.yBotLeft_eq,
                        P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega),
                        P.botEdge_eq_slabEdge hgen τ₂_star (by have := τ₂_star.1.2.2; omega)]
                      have hss : τ₂.1.1 = τ₂_star.1.1 := h1s.trans h2s.symm
                      exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                        (congrArg P.slabLeft hss)
                        le_rfl (P.slabLeft_lt_slabRight _).le
                    linarith [hsp.2, hsp_star.1]
                  · have hle : P.yTopLeft hgen τ₂_star ≤ P.yBotLeft hgen τ₂ := by
                      rw [P.yTopLeft_eq, P.yBotLeft_eq,
                        P.topEdge_eq_slabEdge hgen τ₂_star (by have := τ₂_star.1.2.2; omega),
                        P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
                      have hss : τ₂_star.1.1 = τ₂.1.1 := h2s.trans h1s.symm
                      exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                        (congrArg P.slabLeft hss)
                        le_rfl (P.slabLeft_lt_slabRight _).le
                    linarith [hsp_star.2, hsp.1]
                simp only [hno_deg_R τ₂ hτ₂, hnot_sp, ↓reduceIte]
              · intro hnot; exact (hnot hτ₂_m).elim
            have hno_deg_L : ∀ τ₁ ∈ slabTraps P hgen sL, P.yBotRight hgen τ₁ ≠
              P.yTopRight hgen τ₁ := by
              intro τ₁ hτ₁ heq
              have hτ₁_s := (mem_slabTraps_iff P hgen _ _).mp hτ₁
              have hpair := (yBotRight_eq_yTopRight_iff P hgen hv_re_R hτ₁_s).mp heq
              have hpos_j : 0 < τ₁.1.2.1 := by
                by_contra h0
                have hj0 : τ₁.1.2.1 = 0 := by omega
                let ym := (P.yBotLeft hgen τ₂_star + (P.vert v).im) / 2
                obtain ⟨σ, hσ_m, hσ_lo, hσ_hi⟩ := mem_leftNbr_openPortal_of_Ioo P hgen hsucc hv_re_R
                  ((mem_slabTraps_iff P hgen _ _).mp hτ₂_m) (y := ym)
                  (by dsimp only [ym]; linarith [hsp_star.1])
                  (by dsimp only [ym]; linarith [hsp_star.1, hsp_star.2])
                  (by dsimp only [ym]; linarith [hsp_star.1])
                have hσ_s : σ.1.1 = sL := Fin.ext (by
                  have h1 := ((P.trapRightAdj_iff hgen σ τ₂_star).mp
                    ((mem_leftNbrs_iff P hgen σ τ₂_star).mp hσ_m)).1
                  have h2 := (mem_slabTraps_iff P hgen _ _).mp hτ₂_m; omega)
                have hσ_lt : P.yBotRight hgen σ < P.yBotRight hgen τ₁ := by
                  have hy_b : P.yBotRight hgen τ₁ = (P.vert v).im := by
                    rw [P.yBotRight_eq, hτ₁_s]
                    exact (edgeY_eq_vert_im_iff P hgen (hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                      ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mpr
                        (mem_pair_left hpair)
                  dsimp only [ym] at hσ_lo; linarith [hsp_star.1]
                have hle_b : P.yBotRight hgen τ₁ ≤ P.yBotRight hgen σ := by
                  rw [P.yBotRight_eq, P.yBotRight_eq,
                    P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega),
                    P.botEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                  have hss : τ₁.1.1 = σ.1.1 := hτ₁_s.trans hσ_s.symm
                  exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                    (congrArg P.slabRight hss)
                    (P.slabLeft_lt_slabRight _).le le_rfl
                linarith
              let j_prev : Fin ((P.slabEdges sL).card - 1) :=
                ⟨τ₁.1.2.1 - 1, by
                  have h1 := τ₁.1.2.2
                  have h2 := congrArg (fun s ↦ (P.slabEdges s).card) hτ₁_s
                  omega⟩
              have hy_prev_lt : P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL) <
                  (P.vert v).im := by
                have hle : P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL) ≤
                    (P.vert v).im := by
                  have hy_b : P.yBotRight hgen τ₁ = (P.vert v).im := by
                    rw [P.yBotRight_eq, hτ₁_s]
                    exact (edgeY_eq_vert_im_iff P hgen (hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                      ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mpr
                        (mem_pair_left hpair)
                  rw [← hy_b, P.yBotRight_eq,
                    P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hτ₁_s.symm (by dsimp only [j_prev]; omega)
                    (congrArg P.slabRight hτ₁_s.symm) (P.slabLeft_lt_slabRight sL).le le_rfl
                refine lt_of_le_of_ne hle fun heq' ↦ ?_
                have hm := (edgeY_eq_vert_im_iff P hgen (P.slabEdge_mem hgen sL _)
                  ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mp heq'
                have hne1 : P.slabEdge hgen sL ⟨j_prev.1, by omega⟩ ≠ P.botEdge hgen τ₁ :=
                  fun h ↦ by
                  rw [P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)] at h
                  have := slabEdge_val_eq_of_eq hgen hτ₁_s.symm h
                  dsimp only [j_prev] at this; omega
                have hne2 : P.slabEdge hgen sL ⟨j_prev.1, by omega⟩ ≠ P.topEdge hgen τ₁ :=
                  fun h ↦ by
                  rw [P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)] at h
                  have := slabEdge_val_eq_of_eq hgen hτ₁_s.symm h
                  dsimp only [j_prev] at this; omega
                have hm2 : P.slabEdge hgen sL ⟨j_prev.1, by omega⟩ ∈
                    ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) := hpair.symm ▸ hm
                rcases hm2 with h | h <;> contradiction
              let ym := (max (P.yBotLeft hgen τ₂_star)
                (P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL)) +
                  (P.vert v).im) / 2
              have hym_lt : ym < (P.vert v).im := by
                dsimp only [ym]; linarith [max_lt hsp_star.1 hy_prev_lt]
              have hym_gt1 : P.yBotLeft hgen τ₂_star < ym := by
                dsimp only [ym]
                linarith [le_max_left (P.yBotLeft hgen τ₂_star)
                  (P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL)),
                  max_lt hsp_star.1 hy_prev_lt]
              have hym_gt2 : P.edgeY (P.slabEdge hgen sL ⟨j_prev.1,
                by omega⟩) (P.slabRight sL) < ym := by
                dsimp only [ym]
                linarith [le_max_right (P.yBotLeft hgen τ₂_star)
                  (P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL)),
                  max_lt hsp_star.1 hy_prev_lt]
              obtain ⟨σ, hσ_m, hσ_lo, hσ_hi⟩ := mem_leftNbr_openPortal_of_Ioo P hgen hsucc hv_re_R
                ((mem_slabTraps_iff P hgen _ _).mp hτ₂_m)
                hym_gt1 (hym_lt.trans hsp_star.2) hym_lt.ne
              have hσ_s : σ.1.1 = sL := Fin.ext (by
                have h1 := ((P.trapRightAdj_iff hgen σ τ₂_star).mp
                  ((mem_leftNbrs_iff P hgen σ τ₂_star).mp hσ_m)).1
                have h2 := (mem_slabTraps_iff P hgen _ _).mp hτ₂_m; omega)
              have hσ_j : σ.1.2.1 + 1 = τ₁.1.2.1 := by
                have hlt1 : σ.1.2.1 < τ₁.1.2.1 := by
                  by_contra hge
                  have hle : P.yBotRight hgen τ₁ ≤ P.yBotRight hgen σ := by
                    rw [P.yBotRight_eq, P.yBotRight_eq,
                      P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega),
                      P.botEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                    have hss : τ₁.1.1 = σ.1.1 := hτ₁_s.trans hσ_s.symm
                    exact edgeY_slabEdge_mono_eq hgen hss (by dsimp only; omega)
                      (congrArg P.slabRight hss)
                      (P.slabLeft_lt_slabRight _).le le_rfl
                  have hy_b : P.yBotRight hgen τ₁ = (P.vert v).im := by
                    rw [P.yBotRight_eq, hτ₁_s]
                    exact (edgeY_eq_vert_im_iff P hgen (hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                      ⟨(P.slabLeft_lt_slabRight sL).le, le_rfl⟩ hv_re_R).mpr
                        (mem_pair_left hpair)
                  linarith
                have hge1 : j_prev.1 ≤ σ.1.2.1 := by
                  by_contra hlt2
                  have hle : P.yTopRight hgen σ ≤
                      P.edgeY (P.slabEdge hgen sL ⟨j_prev.1, by omega⟩) (P.slabRight sL) := by
                    rw [P.yTopRight_eq,
                      P.topEdge_eq_slabEdge hgen σ (by have := σ.1.2.2; omega)]
                    exact edgeY_slabEdge_mono_eq hgen hσ_s (by dsimp only; omega)
                      (congrArg P.slabRight hσ_s)
                      (P.slabLeft_lt_slabRight _).le le_rfl
                  linarith
                dsimp only [j_prev] at hge1; omega
              exact P.not_active_succ_same_slab hgen (hσ_s.trans hτ₁_s.symm) hσ_j
            have hsumL : (∑ τ₁ ∈ slabTraps P hgen sL,
                (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
                 else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
                   then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun τ₁ hτ₁ ↦ by
                simp only [hno_deg_L τ₁ hτ₁, hno_split_L τ₁ hτ₁, ↓reduceIte]
            rw [hsumL, hsumR]; norm_num
          · simp only [eq_false hright, ↓reduceIte]
            -- END case: NO split trap in `sR`, and unique degenerate wedge trap `τ_w ∈ sL`!
            have hno_split_R : ∀ τ₂ ∈ slabTraps P hgen sR,
                ¬ (P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂) :=
              fun τ₂ hτ₂ hsp ↦ hright ((hsplit_R_iff hmax).mp ⟨τ₂, hτ₂, hsp⟩)
            have hsumR : (∑ τ₂ ∈ slabTraps P hgen sR,
                (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
                 else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
                   then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun τ₂ hτ₂ ↦ by
                simp only [hno_deg_R τ₂ hτ₂, hno_split_R τ₂ hτ₂, ↓reduceIte]
            have hact := localMax_wedge_active_of_not_right P hgen hv_re_R hmax hjw hright
            let τ_w : P.ActiveTrap hgen := ⟨⟨sL, j_w⟩, hact⟩
            have hτw_m : τ_w ∈ slabTraps P hgen sL := (mem_slabTraps_iff P hgen _ _).mpr rfl
            have hτw_deg : P.yBotRight hgen τ_w = P.yTopRight hgen τ_w :=
              (yBotRight_eq_yTopRight_iff P hgen hv_re_R rfl).mpr (by
                rw [P.botEdge_eq_slabEdge hgen τ_w (by have := τ_w.1.2.2; omega),
                  P.topEdge_eq_slabEdge hgen τ_w (by have := τ_w.1.2.2; omega)]; exact hjw)
            have hsumL : (∑ τ₁ ∈ slabTraps P hgen sL,
                (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
                 else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
                   then 1 else 0)) = -1 := by
              rw [Finset.sum_eq_single τ_w]
              · simp only [hτw_deg, ↓reduceIte]
              · intro τ₁ hτ₁ hne
                have hndeg : P.yBotRight hgen τ₁ ≠ P.yTopRight hgen τ₁ := by
                  intro heq
                  have hτ₁_s := (mem_slabTraps_iff P hgen _ _).mp hτ₁
                  have hp := (yBotRight_eq_yTopRight_iff P hgen hv_re_R hτ₁_s).mp heq
                  have hj_eq : τ₁.1.2.1 = j_w.1 := by
                    by_contra hne_j
                    have h1 : P.botEdge hgen τ₁ ∈ ({P.slabEdge hgen sL ⟨j_w.1, by omega⟩,
                        P.slabEdge hgen sL ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) :=
                      hjw.symm ▸ hp ▸ Or.inl rfl
                    have h2 : P.topEdge hgen τ₁ ∈ ({P.slabEdge hgen sL ⟨j_w.1, by omega⟩,
                        P.slabEdge hgen sL ⟨j_w.1 + 1, by omega⟩} : Set P.VertIdx) :=
                      hjw.symm ▸ hp ▸ Or.inr rfl
                    rw [P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)] at h1
                    rw [P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)] at h2
                    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                    · have := slabEdge_val_eq_of_eq hgen hτ₁_s h1; dsimp only at this; omega
                    · have := slabEdge_val_eq_of_eq hgen hτ₁_s h1; dsimp only at this; omega
                    · have a1 := slabEdge_val_eq_of_eq hgen hτ₁_s h1
                      have a2 := slabEdge_val_eq_of_eq hgen hτ₁_s h2
                      dsimp only at a1 a2; omega
                    · have a1 := slabEdge_val_eq_of_eq hgen hτ₁_s h1
                      have a2 := slabEdge_val_eq_of_eq hgen hτ₁_s h2
                      dsimp only at a1 a2; omega
                  apply hne
                  rcases τ₁ with ⟨⟨s1, j1⟩, h1⟩
                  dsimp only [τ_w] at hτ₁_s hj_eq ⊢; subst hτ₁_s
                  have : j1 = j_w := Fin.ext hj_eq; subst this; rfl
                simp only [hndeg, hno_split_L τ₁ hτ₁, ↓reduceIte]
              · intro hnot; exact (hnot hτw_m).elim
            rw [hsumL, hsumR]; norm_num
        · simp only [eq_false hmin, eq_false hmax, ↓reduceIte]
          -- Continuation vertex: one of `{v, prevVertIdx v}` crosses `sL`, the other `sR`.
          have hcont_cases :
              (v ∈ P.slabEdges sL ∧ P.prevVertIdx v ∉ P.slabEdges sL ∧
                v ∉ P.slabEdges sR ∧ P.prevVertIdx v ∈ P.slabEdges sR) ∨
              (P.prevVertIdx v ∈ P.slabEdges sL ∧ v ∉ P.slabEdges sL ∧
                P.prevVertIdx v ∉ P.slabEdges sR ∧ v ∈ P.slabEdges sR) := by
            have hgo_L : ∀ (e : P.VertIdx) (u : P.VertIdx),
                (P.edgeXMin e = (P.vert u).re ∧ P.edgeXMax e = (P.vert v).re) →
                (P.vert u).re < (P.vert v).re →
                e ∈ P.slabEdges sL ∧ e ∉ P.slabEdges sR := by
              intro e u ⟨hmn, hmx⟩ hlt
              constructor
              · rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, hmn, hmx, hv_re_R]
                refine ⟨?_, le_rfl⟩
                obtain ⟨k, hk⟩ : (P.vert u).re ∈ Set.range P.sortedX := by
                  rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨u, rfl⟩
                have hs0 : sL.1 < P.xCoords.card := by dsimp only [sL]; omega
                have hs1 : sL.1 + 1 < P.xCoords.card := by dsimp only [sL]; omega
                rw [← hk, hv_re_R, P.slabRight_eq_sortedX sL hs1] at hlt
                have hkl : k.1 < sL.1 + 1 := P.sortedX.lt_iff_lt.mp hlt
                rw [← hk, P.slabLeft_eq_sortedX sL hs0]
                exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
              · intro hm
                have hc := (P.edgeCrossesSlab_iff sR e).mp ((P.mem_slabEdges_iff sR e).mp hm)
                rw [hmx, hv_re_L] at hc; linarith [P.slabLeft_lt_slabRight sR]
            have hgo_R : ∀ (e : P.VertIdx) (u : P.VertIdx),
                (P.edgeXMin e = (P.vert v).re ∧ P.edgeXMax e = (P.vert u).re) →
                (P.vert v).re < (P.vert u).re →
                e ∈ P.slabEdges sR ∧ e ∉ P.slabEdges sL := by
              intro e u ⟨hmn, hmx⟩ hlt
              constructor
              · rw [P.mem_slabEdges_iff, P.edgeCrossesSlab_iff, hmn, hmx, hv_re_L]
                refine ⟨le_rfl, ?_⟩
                obtain ⟨k, hk⟩ : (P.vert u).re ∈ Set.range P.sortedX := by
                  rw [P.range_sortedX]; exact (P.mem_xCoords_iff _).mpr ⟨u, rfl⟩
                have hs0 : sR.1 < P.xCoords.card := by dsimp only [sR]; omega
                have hs1 : sR.1 + 1 < P.xCoords.card := by dsimp only [sR]; omega
                rw [← hk, hv_re_L, P.slabLeft_eq_sortedX sR hs0] at hlt
                have hkl : sR.1 < k.1 := P.sortedX.lt_iff_lt.mp hlt
                rw [← hk, P.slabRight_eq_sortedX sR hs1]
                exact P.sortedX.monotone (Fin.mk_le_mk.mpr (by omega))
              · intro hm
                have hc := (P.edgeCrossesSlab_iff sL e).mp ((P.mem_slabEdges_iff sL e).mp hm)
                rw [hmn, hv_re_R] at hc; linarith [P.slabLeft_lt_slabRight sL]
            rcases lt_or_gt_of_ne hne_next with h1 | h1 <;>
              rcases lt_or_gt_of_ne hne_prev with h2 | h2
            · exact (hmin ⟨h1, h2⟩).elim
            · right
              have hR := hgo_R v (P.nextVertIdx v)
                ⟨by rw [P.edgeXMin_eq_min, min_eq_left h1.le],
                 by rw [P.edgeXMax_eq_max, max_eq_right h1.le]⟩ h1
              have hL := hgo_L (P.prevVertIdx v) (P.prevVertIdx v)
                ⟨by rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, min_eq_left h2.le],
                 by rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, max_eq_right h2.le]⟩ h2
              exact ⟨hL.1, hR.2, hL.2, hR.1⟩
            · left
              have hL := hgo_L v (P.nextVertIdx v)
                ⟨by rw [P.edgeXMin_eq_min, min_eq_right h1.le],
                 by rw [P.edgeXMax_eq_max, max_eq_left h1.le]⟩ h1
              have hR := hgo_R (P.prevVertIdx v) (P.prevVertIdx v)
                ⟨by rw [P.edgeXMin_eq_min, P.nextVertIdx_prevVertIdx, min_eq_right h2.le],
                 by rw [P.edgeXMax_eq_max, P.nextVertIdx_prevVertIdx, max_eq_left h2.le]⟩ h2
              exact ⟨hL.1, hR.2, hL.2, hR.1⟩
            · exact (hmax ⟨h1, h2⟩).elim
          -- In both cases, BOTH sums vanish because every `τ₁ ∈ sL` has neither deg nor split, and
          -- same for `sR`!
          have hzero_L : ∀ τ₁ ∈ slabTraps P hgen sL,
              P.yBotRight hgen τ₁ ≠ P.yTopRight hgen τ₁ ∧
              ¬ (P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁) := by
            intro τ₁ hτ₁
            have hτ₁_s := (mem_slabTraps_iff P hgen _ _).mp hτ₁
            constructor
            · intro heq
              have hpair := (yBotRight_eq_yTopRight_iff P hgen hv_re_R hτ₁_s).mp heq
              rcases hcont_cases with ⟨_, hnot, _, _⟩ | ⟨_, hnot, _, _⟩
              · have hm : P.prevVertIdx v ∈ ({P.botEdge hgen τ₁,
                P.topEdge hgen τ₁} : Set P.VertIdx) :=
                  hpair.symm ▸ Or.inr rfl
                rcases hm with h | h
                · exact hnot (h ▸ hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                · exact hnot (h ▸ hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
              · have hm : v ∈ ({P.botEdge hgen τ₁, P.topEdge hgen τ₁} : Set P.VertIdx) :=
                  hpair.symm ▸ Or.inl rfl
                rcases hm with h | h
                · exact hnot (h ▸ hτ₁_s ▸ P.botEdge_mem_slabEdges hgen τ₁)
                · exact hnot (h ▸ hτ₁_s ▸ P.topEdge_mem_slabEdges hgen τ₁)
            · intro hsp
              have he_in : ∃ e ∈ P.slabEdges sL, P.edgeY e (P.slabRight sL) = (P.vert v).im := by
                rcases hcont_cases with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
                · exact ⟨v, h, hv_re_R ▸ (P.edgeY_at_vert_eq hgen v).1⟩
                · exact ⟨P.prevVertIdx v, h, hv_re_R ▸ (P.edgeY_at_vert_eq hgen v).2⟩
              obtain ⟨e, he, hy_e⟩ := he_in
              obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen sL he
              by_cases hkj : k.1 ≤ τ₁.1.2.1
              · have hle :
                    P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) ≤ P.yBotRight hgen τ₁ := by
                  rw [P.yBotRight_eq,
                    P.botEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hτ₁_s.symm (by dsimp only; exact hkj)
                    (congrArg P.slabRight hτ₁_s.symm)
                    (P.slabLeft_lt_slabRight sL).le le_rfl
                linarith [hsp.1]
              · have hge :
                    P.yTopRight hgen τ₁ ≤ P.edgeY (P.slabEdge hgen sL k) (P.slabRight sL) := by
                  rw [P.yTopRight_eq,
                    P.topEdge_eq_slabEdge hgen τ₁ (by have := τ₁.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hτ₁_s (by dsimp only; omega)
                    (congrArg P.slabRight hτ₁_s)
                    (P.slabLeft_lt_slabRight _).le le_rfl
                linarith [hsp.2]
          have hzero_R : ∀ τ₂ ∈ slabTraps P hgen sR,
              P.yBotLeft hgen τ₂ ≠ P.yTopLeft hgen τ₂ ∧
              ¬ (P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂) := by
            intro τ₂ hτ₂
            have hτ₂_s := (mem_slabTraps_iff P hgen _ _).mp hτ₂
            constructor
            · intro heq
              have hpair := (yBotLeft_eq_yTopLeft_iff P hgen hv_re_L hτ₂_s).mp heq
              rcases hcont_cases with ⟨_, _, hnot, _⟩ | ⟨_, _, hnot, _⟩
              · have hm : v ∈ ({P.botEdge hgen τ₂, P.topEdge hgen τ₂} : Set P.VertIdx) :=
                  hpair.symm ▸ Or.inl rfl
                rcases hm with h | h
                · exact hnot (h ▸ hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                · exact hnot (h ▸ hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
              · have hm : P.prevVertIdx v ∈ ({P.botEdge hgen τ₂,
                P.topEdge hgen τ₂} : Set P.VertIdx) :=
                  hpair.symm ▸ Or.inr rfl
                rcases hm with h | h
                · exact hnot (h ▸ hτ₂_s ▸ P.botEdge_mem_slabEdges hgen τ₂)
                · exact hnot (h ▸ hτ₂_s ▸ P.topEdge_mem_slabEdges hgen τ₂)
            · intro hsp
              have he_in : ∃ e ∈ P.slabEdges sR, P.edgeY e (P.slabLeft sR) = (P.vert v).im := by
                rcases hcont_cases with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
                · exact ⟨P.prevVertIdx v, h, hv_re_L ▸ (P.edgeY_at_vert_eq hgen v).2⟩
                · exact ⟨v, h, hv_re_L ▸ (P.edgeY_at_vert_eq hgen v).1⟩
              obtain ⟨e, he, hy_e⟩ := he_in
              obtain ⟨k, rfl⟩ := P.slabEdge_surj hgen sR he
              by_cases hkj : k.1 ≤ τ₂.1.2.1
              · have hle : P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) ≤ P.yBotLeft hgen τ₂ := by
                  rw [P.yBotLeft_eq,
                    P.botEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hτ₂_s.symm (by dsimp only; exact hkj)
                    (congrArg P.slabLeft hτ₂_s.symm)
                    le_rfl (P.slabLeft_lt_slabRight sR).le
                linarith [hsp.1]
              · have hge : P.yTopLeft hgen τ₂ ≤ P.edgeY (P.slabEdge hgen sR k) (P.slabLeft sR) := by
                  rw [P.yTopLeft_eq,
                    P.topEdge_eq_slabEdge hgen τ₂ (by have := τ₂.1.2.2; omega)]
                  exact edgeY_slabEdge_mono_eq hgen hτ₂_s (by dsimp only; omega)
                    (congrArg P.slabLeft hτ₂_s)
                    le_rfl (P.slabLeft_lt_slabRight _).le
                linarith [hsp.2]
          have hsumL : (∑ τ₁ ∈ slabTraps P hgen sL,
              (if P.yBotRight hgen τ₁ = P.yTopRight hgen τ₁ then (-1 : ℤ)
               else if P.yBotRight hgen τ₁ < (P.vert v).im ∧ (P.vert v).im < P.yTopRight hgen τ₁
                 then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun τ₁ hτ₁ ↦ by
              simp only [(hzero_L τ₁ hτ₁).1, (hzero_L τ₁ hτ₁).2, ↓reduceIte]
          have hsumR : (∑ τ₂ ∈ slabTraps P hgen sR,
              (if P.yBotLeft hgen τ₂ = P.yTopLeft hgen τ₂ then (-1 : ℤ)
               else if P.yBotLeft hgen τ₂ < (P.vert v).im ∧ (P.vert v).im < P.yTopLeft hgen τ₂
                 then 1 else 0)) = 0 :=
            Finset.sum_eq_zero fun τ₂ hτ₂ ↦ by
              simp only [(hzero_R τ₂ hτ₂).1, (hzero_R τ₂ hτ₂).2, ↓reduceIte]
          rw [hsumL, hsumR, add_zero]

/-- **Sweep-line identity**: `2 |E(trapGraph)| - 2 |V(trapGraph)| = ∑ v, P.vertDelta v`. -/
private lemma two_mul_edges_sub_verts_eq_sum_vertDelta (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) [Fintype (P.ActiveTrap hgen)]
    [Fintype (P.trapGraph hgen).edgeSet] :
    2 * ((P.trapGraph hgen).edgeFinset.card : ℤ) -
      2 * (Fintype.card (P.ActiveTrap hgen) : ℤ) =
    ∑ v : P.VertIdx, P.vertDelta v := by
  rw [← sum_eventDegExcess_eq P hgen]
  calc ∑ r : Fin P.xCoords.card, eventDegExcess P hgen r
      = ∑ r : Fin P.xCoords.card, P.vertDelta (eventVertEquiv P hgen r) :=
        Finset.sum_congr rfl fun r _ ↦ eventDegExcess_eq_vertDelta P hgen r
    _ = ∑ v : P.VertIdx, P.vertDelta v :=
        Fintype.sum_equiv (eventVertEquiv P hgen) _ _ fun _ ↦ rfl

/-- On any generic simple polygon `Q`, the sum of local vertex contributions equals `-2`
(directly from `SimplePolygonDomain.isTree_trapGraph`). -/
private lemma sum_vertDelta_simplePolygon (Q : SimplePolygonDomain)
    (hgen : Q.toPolygonalDomain.HasGenericVertices) :
    ∑ k : Fin Q.poly.numVertices, Q.toPolygonalDomain.vertDelta (Q.outerVertIdx k) = -2 := by
  classical
  let _ : Fintype (Q.toPolygonalDomain.ActiveTrap hgen) := Fintype.ofFinite _
  let _ : Fintype (Q.toPolygonalDomain.trapGraph hgen).edgeSet := Fintype.ofFinite _
  have htree := Q.isTree_trapGraph hgen
  have hcard : (Q.toPolygonalDomain.trapGraph hgen).edgeFinset.card + 1 =
      Fintype.card (Q.toPolygonalDomain.ActiveTrap hgen) :=
    htree.card_edgeFinset
  have hsum := two_mul_edges_sub_verts_eq_sum_vertDelta Q.toPolygonalDomain hgen
  have heq_sum : ∑ v : Q.toPolygonalDomain.VertIdx, Q.toPolygonalDomain.vertDelta v =
      ∑ k : Fin Q.poly.numVertices, Q.toPolygonalDomain.vertDelta (Q.outerVertIdx k) := by
    let e : Fin Q.poly.numVertices ≃ Q.toPolygonalDomain.VertIdx :=
      { toFun := Q.outerVertIdx
        invFun := fun ⟨c, k⟩ ↦ by
          cases c with
          | none =>
            exact k.cast (by rw [PolygonalDomain.compPoly_none, Q.toPolygonalDomain_outer])
          | some i => exact Fin.elim0 (Q.toPolygonalDomain_numHoles ▸ i)
        left_inv := fun k ↦ by
          rw [SimplePolygonDomain.outerVertIdx_eq]
          exact Fin.ext rfl
        right_inv := fun ⟨c, k⟩ ↦ by
          cases c with
          | none =>
            rw [SimplePolygonDomain.outerVertIdx_eq]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
          | some i => exact Fin.elim0 (Q.toPolygonalDomain_numHoles ▸ i) }
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rw [heq_sum] at hsum
  omega

/-- **Exact Cycle-Rank Theorem for Polygonal Domains**: for every generic polygonal domain `P`
with `h = P.numHoles` holes, the trapezoid adjacency graph `G = P.trapGraph hgen` satisfies
`G.edgeFinset.card + 1 = Fintype.card (P.ActiveTrap hgen) + P.numHoles`. -/
theorem PolygonalDomain.cycleRank_trapGraph (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    [Fintype (P.ActiveTrap hgen)] [Fintype (P.trapGraph hgen).edgeSet] :
    (P.trapGraph hgen).edgeFinset.card + 1 =
      Fintype.card (P.ActiveTrap hgen) + P.numHoles := by
  classical
  have hcast_poly : ∀ {Q₁ Q₂ : SimplePolygonDomain} (h : Q₁ = Q₂)
      (k : Fin Q₁.poly.numVertices),
      Q₂.poly.toPolygon (k.cast (by rw [h])) = Q₁.poly.toPolygon k := by
    rintro Q₁ _ rfl k; rfl
  have hgen_out : P.outer.toPolygonalDomain.HasGenericVertices := by
    refine PolygonalDomain.hasGenericVertices_of_injective_vert_re fun v₁ v₂ hre ↦ ?_
    rcases v₁ with ⟨c₁, k₁⟩; rcases v₂ with ⟨c₂, k₂⟩
    cases c₁ with
    | some i => exact Fin.elim0 (P.outer.toPolygonalDomain_numHoles ▸ i)
    | none =>
      cases c₂ with
      | some j => exact Fin.elim0 (P.outer.toPolygonalDomain_numHoles ▸ j)
      | none =>
        have hQ : P.outer.toPolygonalDomain.compPoly none = P.compPoly none := by
          rw [PolygonalDomain.compPoly_none, P.outer.toPolygonalDomain_outer,
            PolygonalDomain.compPoly_none]
        let k₁' : Fin (P.compPoly none).poly.numVertices := k₁.cast (by rw [hQ])
        let k₂' : Fin (P.compPoly none).poly.numVertices := k₂.cast (by rw [hQ])
        have hre' : (P.vert ⟨none, k₁'⟩).re = (P.vert ⟨none, k₂'⟩).re := by
          dsimp only at hre
          rw [P.vert_eq, P.vert_eq]
          rw [PolygonalDomain.vert_eq, PolygonalDomain.vert_eq] at hre
          dsimp only [k₁', k₂'] at hre ⊢
          rw [hcast_poly hQ k₁, hcast_poly hQ k₂]
          exact hre
        have hidx := hgen.injective_vert_re hre'
        have hk' : k₁' = k₂' := eq_of_heq (Sigma.mk.inj_iff.mp hidx).2
        have hk : k₁ = k₂ := Fin.ext (by simpa [k₁', k₂'] using congrArg Fin.val hk')
        subst hk; rfl
  have hgen_hole : ∀ i : Fin P.numHoles, (P.holes i).toPolygonalDomain.HasGenericVertices := by
    intro i
    refine PolygonalDomain.hasGenericVertices_of_injective_vert_re fun v₁ v₂ hre ↦ ?_
    rcases v₁ with ⟨c₁, k₁⟩; rcases v₂ with ⟨c₂, k₂⟩
    cases c₁ with
    | some a => exact Fin.elim0 ((P.holes i).toPolygonalDomain_numHoles ▸ a)
    | none =>
      cases c₂ with
      | some b => exact Fin.elim0 ((P.holes i).toPolygonalDomain_numHoles ▸ b)
      | none =>
        have hQ : (P.holes i).toPolygonalDomain.compPoly none = P.compPoly (some i) := by
          rw [PolygonalDomain.compPoly_none, (P.holes i).toPolygonalDomain_outer,
            PolygonalDomain.compPoly_some]
        let k₁' : Fin (P.compPoly (some i)).poly.numVertices := k₁.cast (by rw [hQ])
        let k₂' : Fin (P.compPoly (some i)).poly.numVertices := k₂.cast (by rw [hQ])
        have hre' : (P.vert ⟨some i, k₁'⟩).re = (P.vert ⟨some i, k₂'⟩).re := by
          dsimp only at hre
          rw [P.vert_eq, P.vert_eq]
          rw [PolygonalDomain.vert_eq, PolygonalDomain.vert_eq] at hre
          dsimp only [k₁', k₂'] at hre ⊢
          rw [hcast_poly hQ k₁, hcast_poly hQ k₂]
          exact hre
        have hidx := hgen.injective_vert_re hre'
        have hk' : k₁' = k₂' := eq_of_heq (Sigma.mk.inj_iff.mp hidx).2
        have hk : k₁ = k₂ := Fin.ext (by simpa [k₁', k₂'] using congrArg Fin.val hk')
        subst hk; rfl
  have hsum_all := two_mul_edges_sub_verts_eq_sum_vertDelta P hgen
  have hdecomp : ∑ v : P.VertIdx, P.vertDelta v =
      (∑ k : Fin P.outer.poly.numVertices, P.vertDelta ⟨none, k⟩) +
      ∑ i : Fin P.numHoles, ∑ k : Fin (P.holes i).poly.numVertices, P.vertDelta ⟨some i, k⟩ := by
    rw [Fintype.sum_sigma, Fintype.sum_option]
    rfl
  have hout_sum : ∑ k : Fin P.outer.poly.numVertices, P.vertDelta ⟨none, k⟩ = -2 := by
    calc ∑ k : Fin P.outer.poly.numVertices, P.vertDelta ⟨none, k⟩
        = ∑ k : Fin P.outer.poly.numVertices,
            P.outer.toPolygonalDomain.vertDelta (P.outer.outerVertIdx k) :=
          Finset.sum_congr rfl fun k _ ↦ vertDelta_outer_eq P k
      _ = -2 := sum_vertDelta_simplePolygon P.outer hgen_out
  have hhole_sum : ∀ i : Fin P.numHoles,
      ∑ k : Fin (P.holes i).poly.numVertices, P.vertDelta ⟨some i, k⟩ = 2 := by
    intro i
    calc ∑ k : Fin (P.holes i).poly.numVertices, P.vertDelta ⟨some i, k⟩
        = ∑ k : Fin (P.holes i).poly.numVertices,
            -((P.holes i).toPolygonalDomain.vertDelta ((P.holes i).outerVertIdx k)) :=
          Finset.sum_congr rfl fun k _ ↦ vertDelta_hole_eq_neg P hgen i k
      _ = -(∑ k : Fin (P.holes i).poly.numVertices,
            (P.holes i).toPolygonalDomain.vertDelta ((P.holes i).outerVertIdx k)) :=
          by simp only [Finset.sum_neg_distrib]
      _ = -(-2) := by rw [sum_vertDelta_simplePolygon (P.holes i) (hgen_hole i)]
      _ = 2 := by norm_num
  rw [hdecomp, hout_sum] at hsum_all
  have hsum_holes :
      (∑ i : Fin P.numHoles, ∑ k : Fin (P.holes i).poly.numVertices, P.vertDelta ⟨some i, k⟩) =
      2 * (P.numHoles : ℤ) := by
    calc ∑ i : Fin P.numHoles, ∑ k : Fin (P.holes i).poly.numVertices, P.vertDelta ⟨some i, k⟩
        = ∑ _i : Fin P.numHoles, (2 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hhole_sum i
      _ = 2 * (P.numHoles : ℤ) := by simp [mul_comm]
  rw [hsum_holes] at hsum_all
  omega

end Papers.arxiv_2103_05931
