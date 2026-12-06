module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.MaximalSimpleRing
public import Papers.arxiv_2108_12879.SimpleRing
public import Papers.arxiv_2108_12879.WheelPlanarity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Bounding the Hadwiger Number of Ring Blowups by 7 (Lemma 15 & Section 4)

This module proves **Lemma 15** (`lem: reduce-complication` in `per-hadw.tex`) and combines it
with **Lemma 13** (`lemma_makeSimple`) and **Lemma 16** (`lemma_complicationFree`) to conclude
that every finite ring blowup satisfies `η(G) ≤ 7` (`ringBlowup_hadwigerNum_le_seven`), i.e.,
excludes $K_8$ as a minor (`ringBlowup_not_isMinor_K8`).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 1. Type-a Split, Type-b Peeling, and Lemma 15 (`lem: reduce-complication`) -/

section LemmaFifteen

universe u

/-- **Lemma 15** (`lem: reduce-complication` in `per-hadw.tex`): if `η(Z) ≤ 7` holds for the
blowup `Z` of every finite triangulated and complication-free simple ring `(Z_hat, B)`, then
`η(Q) ≤ 7` holds for every finite simple ring blowup `Q`. -/
theorem lemma_reduceComplication
    (hbase : ∀ {W : Type u} [Finite W] (Z_hat : SimpleGraph W) (B : List W),
      IsTriangulatedSimpleRing Z_hat B → IsComplicationFree Z_hat B →
      hadwiger (blowupGraph Z_hat {w | w ∈ B}) ≤ 7) :
    ∀ {V : Type u} [Finite V] (Q : SimpleGraph V),
      IsSimpleRingBlowup Q → hadwiger Q ≤ 7 := by
  -- Prove by strong induction on `N = B.length + Nat.card {v : W // v ∉ B}` for all simple rings!
  suffices hmain : ∀ (N : ℕ) {W : Type u} [Finite W] (Q_hat : SimpleGraph W) (B : List W),
      B.length + Nat.card {v : W // v ∉ B} = N → IsSimpleRing Q_hat B →
      hadwiger (blowupGraph Q_hat {v | v ∈ B}) ≤ 7 by
    intro V _ Q ⟨W, hfin, Q_hat, B, hsr, ⟨f⟩⟩
    exact (hadwiger_mono_isMinor f.isMinor).trans (hmain _ Q_hat B rfl hsr)
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro W hfin Q_hat B hN hsr
    classical
    have : Fintype W := Fintype.ofFinite W
    have hnd : B.Nodup := hsr.1.1
    -- Base case: `B.length ≤ 2` ⇒ `|V(blowup)| ≤ 3 + 4 = 7`.
    by_cases hB2 : B.length ≤ 2
    · calc hadwiger (blowupGraph Q_hat {v | v ∈ B})
          ≤ Nat.card (BlowupVert {v | v ∈ B}) := hadwigerNum_le_card _
        _ = Nat.card {v : W // v ∉ B} + 2 * B.length := natCard_blowupVert B hnd
        _ ≤ 7 := by have := hsr.2.2; omega
    have hB3 : 3 ≤ B.length := by omega
    -- Step 1: Pass to an edge-maximal simple ring supergraph `Q* ≥ Q_hat` (monotonicity of `η`).
    obtain ⟨Q, hQle, hQsr, hQmax⟩ := exists_edgeMaximal_simpleRing hsr
    have hmono : hadwiger (blowupGraph Q_hat {v | v ∈ B}) ≤
        hadwiger (blowupGraph Q {v | v ∈ B}) := by
      have hcopy : (blowupGraph Q_hat {v | v ∈ B}).Copy (blowupGraph Q {v | v ∈ B}) :=
        ⟨⟨id, fun ⟨hne, h⟩ ↦ ⟨hne, h.elim Or.inl (fun hadj ↦ Or.inr (hQle hadj))⟩⟩,
          Function.injective_id⟩
      exact hadwiger_mono_isMinor hcopy.isMinor
    refine hmono.trans ?_
    -- Helper: lift any simple ring on a subtype `S : Set W` back to `Type u`!
    -- (Note `S : Set W` has `Subtype S : Type u` in the SAME universe `u`!)
    -- Step 2: Check for a **type-a complication** (non-consecutive chord `(u, v)` in `B`).
    by_cases htypeA : HasTypeAComplication Q B
    · obtain ⟨u, huB, v, hvB, huv_adj, hnot_cyc⟩ := htypeA
      obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem huB
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hvB
      have hi_ne : i₀ ≠ i₁ := fun h ↦ Q.loopless.irrefl _ (by subst h; exact huv_adj)
      -- Order `a < b` so `B[a] ~ B[b]` and `¬ CyclicAdjacent B B[a] B[b]`.
      have hab_ex : ∃ (a b : ℕ) (ha : a < B.length) (hb : b < B.length),
          a < b ∧ Q.Adj B[a] B[b] ∧ ¬ CyclicAdjacent B B[a] B[b] := by
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · exact ⟨i₀, i₁, hi₀, hi₁, hlt, huv_adj, hnot_cyc⟩
        · exact ⟨i₁, i₀, hi₁, hi₀, hgt, huv_adj.symm, fun hc ↦ hnot_cyc (cyclicAdjacent_symm hc)⟩
      obtain ⟨a, b, ha, hb, hab, hab_adj, hab_ncyc⟩ := hab_ex
      have ha1_lt_b : a + 1 < b := by
        by_contra hge
        have h1 : a + 1 = b := by omega
        apply hab_ncyc
        refine ⟨⟨a, ha⟩, Or.inl ⟨rfl, ?_⟩⟩
        change B[(a + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[b]
        congr 1; rw [h1, Nat.mod_eq_of_lt hb]
      have hnot_wrap : ¬ (a = 0 ∧ b = B.length - 1) := by
        rintro ⟨rfl, rfl⟩
        apply hab_ncyc
        refine ⟨⟨B.length - 1, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩
        change B[(B.length - 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[0]
        congr 1; rw [show B.length - 1 + 1 = B.length by omega, Nat.mod_self]
      -- Build the two strictly shorter boundary sublists `B₁` (`a .. b`) and `B₂` (`0 .. a, b ..
      -- k-1`).
      let B₁ : List W := (List.finRange (b - a + 1)).map fun t ↦ B[a + t.1]'(by omega)
      let B₂ : List W :=
        ((List.finRange (a + 1)).map fun t ↦ B[t.1]'(by omega)) ++
        ((List.finRange (B.length - b)).map fun t ↦ B[b + t.1]'(by omega))
      have hB₁_len : B₁.length < B.length := by simp [B₁]; omega
      have hB₂_len : B₂.length < B.length := by simp [B₂]; omega
      let O₁ : Set W := {x | x ∈ B₁ ∧ x ≠ B[a] ∧ x ≠ B[b]}
      let O₂ : Set W := {x | x ∈ B₂ ∧ x ≠ B[a] ∧ x ≠ B[b]}
      -- Membership characterizations for `B₁` and `B₂`
      have hmem_B₁ : ∀ (j : ℕ) (hj : j < B.length), B[j] ∈ B₁ ↔ a ≤ j ∧ j ≤ b := fun j hj ↦ by
        simp only [B₁, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨t, heq⟩
          have := (List.Nodup.getElem_inj_iff hnd).mp heq
          omega
        · rintro ⟨h1, h2⟩
          exact ⟨⟨j - a, by omega⟩, by congr 1; dsimp only; omega⟩
      have hmem_B₂ : ∀ (j : ℕ) (hj : j < B.length), B[j] ∈ B₂ ↔ j ≤ a ∨ b ≤ j := fun j hj ↦ by
        simp only [B₂, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro (⟨t, heq⟩ | ⟨t, heq⟩)
          · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        · rintro (h1 | h2)
          · exact Or.inl ⟨⟨j, by omega⟩, rfl⟩
          · exact Or.inr ⟨⟨j - b, by omega⟩, by congr 1; dsimp only; omega⟩
      -- By `not_crossing_paths`, NO connected subset `C` disjoint from `{B[a], B[b]}` (with `C ∩ B
      -- ⊆ {x, y}`)
      -- can connect `x ∈ O₁` to `y ∈ O₂`!
      have hno_cross : ∀ {x y : W} {C : Set W}, x ∈ O₁ → y ∈ O₂ →
          (Q.induce C).Connected → x ∈ C → y ∈ C →
          B[a] ∉ C → B[b] ∉ C → (∀ z ∈ C, z ∈ B → z = x ∨ z = y) → False := by
        intro x y C hxO₁ hyO₂ hCconn hxC hyC haC hbC hCB
        have hxB : x ∈ B := by
          rcases List.mem_map.mp hxO₁.1 with ⟨t, _, rfl⟩; exact List.getElem_mem _
        have hyB : y ∈ B := by
          rcases List.mem_append.mp hyO₂.1 with h | h <;>
            rcases List.mem_map.mp h with ⟨t, _, rfl⟩ <;> exact List.getElem_mem _
        obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hxB
        obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hyB
        have hjx_in : a < jx ∧ jx < b := by
          have h12 := (hmem_B₁ jx hjx).mp hxO₁.1
          have hne1 : jx ≠ a := fun h ↦ hxO₁.2.1 (by subst h; rfl)
          have hne2 : jx ≠ b := fun h ↦ hxO₁.2.2 (by subst h; rfl)
          omega
        have hjy_out : jy < a ∨ b < jy := by
          have h12 := (hmem_B₂ jy hjy).mp hyO₂.1
          have hne1 : jy ≠ a := fun h ↦ hyO₂.2.1 (by subst h; rfl)
          have hne2 : jy ≠ b := fun h ↦ hyO₂.2.2 (by subst h; rfl)
          omega
        let P : Set W := {B[a], B[b]}
        have hPconn : (Q.induce P).Connected := by
          have hne : Nonempty P := ⟨⟨B[a], Or.inl rfl⟩⟩
          refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact Reachable.refl _
          · exact SimpleGraph.Adj.reachable hab_adj
          · exact SimpleGraph.Adj.reachable hab_adj.symm
          · exact Reachable.refl _
        have hdisjPC : Disjoint P C := Set.disjoint_left.mpr fun z hzP hzC ↦ by
          rcases hzP with rfl | rfl
          · exact haC hzC
          · exact hbC hzC
        rcases hjy_out with hlt | hgt
        · -- `jy < a < jx < b`
          exact hQsr.1.not_crossing_paths (i₀ := ⟨jy, hjy⟩) (i₁ := ⟨a, ha⟩)
            (i₂ := ⟨jx, hjx⟩) (i₃ := ⟨b, hb⟩) hlt hjx_in.1 hjx_in.2
            hCconn hPconn hyC hxC (Or.inl rfl) (Or.inr rfl) hdisjPC.symm
            (fun z hz hzB ↦ (hCB z hz hzB).symm)
            (fun z hz _ ↦ hz)
        · -- `a < jx < b < jy`
          exact hQsr.1.not_crossing_paths (i₀ := ⟨a, ha⟩) (i₁ := ⟨jx, hjx⟩)
            (i₂ := ⟨b, hb⟩) (i₃ := ⟨jy, hjy⟩) hjx_in.1 hjx_in.2 hgt
            hPconn hCconn (Or.inl rfl) (Or.inr rfl) hxC hyC hdisjPC
            (fun z hz _ ↦ hz) hCB
      -- Consequence 1: No edge of `Q` connects `O₁` and `O₂`.
      have hno_O1O2 : ∀ ⦃x y : W⦄, x ∈ O₁ → y ∈ O₂ → ¬ Q.Adj x y := by
        intro x y hx hy hadj
        have hconn : (Q.induce ({x, y} : Set W)).Connected := by
          have hne : Nonempty ({x, y} : Set W) := ⟨⟨x, Or.inl rfl⟩⟩
          refine ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ?_⟩
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact Reachable.refl _
          · exact SimpleGraph.Adj.reachable hadj
          · exact SimpleGraph.Adj.reachable hadj.symm
          · exact Reachable.refl _
        exact hno_cross hx hy hconn (Or.inl rfl) (Or.inr rfl)
          (fun h ↦ h.elim (fun h ↦ hx.2.1 h.symm) (fun h ↦ hy.2.1 h.symm))
          (fun h ↦ h.elim (fun h ↦ hx.2.2 h.symm) (fun h ↦ hy.2.2 h.symm))
          (fun z hz _ ↦ hz)
      -- Consequence 2: `W_in = {w | w ∉ B}` cannot have neighbors in BOTH `O₁` and `O₂`!
      have hW_side : (∀ w, w ∉ B → ∀ x ∈ O₁, ¬ Q.Adj w x) ∨
          (∀ w, w ∉ B → ∀ y ∈ O₂, ¬ Q.Adj w y) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨w₁, hw₁, x, hx, hwx⟩, ⟨w₂, hw₂, y, hy, hwy⟩⟩ := hboth
        let C : Set W := {x, y, w₁, w₂}
        have hCconn : (Q.induce C).Connected := by
          have hne : Nonempty C := ⟨⟨x, Or.inl rfl⟩⟩
          have hr_xw1 : (Q.induce C).Reachable ⟨x, Or.inl rfl⟩ ⟨w₁, Or.inr (Or.inr (Or.inl rfl))⟩ :=
            SimpleGraph.Adj.reachable hwx.symm
          have hr_w1w2 : (Q.induce C).Reachable ⟨w₁, Or.inr (Or.inr (Or.inl rfl))⟩
              ⟨w₂, Or.inr (Or.inr (Or.inr rfl))⟩ := by
            by_cases h12 : w₁ = w₂
            · have : (⟨w₁, Or.inr (Or.inr (Or.inl rfl))⟩ : C) =
                  ⟨w₂, Or.inr (Or.inr (Or.inr rfl))⟩ := Subtype.ext h12
              rw [this]
            · exact SimpleGraph.Adj.reachable (hQsr.2.1 hw₁ hw₂ h12)
          have hr_w2y : (Q.induce C).Reachable ⟨w₂, Or.inr (Or.inr (Or.inr rfl))⟩
              ⟨y, Or.inr (Or.inl rfl)⟩ := SimpleGraph.Adj.reachable hwy
          have hall : ∀ z : C, (Q.induce C).Reachable ⟨x, Or.inl rfl⟩ z := by
            rintro ⟨z, rfl | rfl | rfl | rfl⟩
            · exact Reachable.refl _
            · exact hr_xw1.trans (hr_w1w2.trans hr_w2y)
            · exact hr_xw1
            · exact hr_xw1.trans hr_w1w2
          exact ⟨fun p q ↦ (hall p).symm.trans (hall q)⟩
        exact hno_cross hx hy hCconn (Or.inl rfl) (Or.inr (Or.inl rfl))
          (by rintro (h | h | h | h)
              · exact hx.2.1 h.symm
              · exact hy.2.1 h.symm
              · exact hw₁ (h ▸ List.getElem_mem ha)
              · exact hw₂ (h ▸ List.getElem_mem ha))
          (by rintro (h | h | h | h)
              · exact hx.2.2 h.symm
              · exact hy.2.2 h.symm
              · exact hw₁ (h ▸ List.getElem_mem hb)
              · exact hw₂ (h ▸ List.getElem_mem hb))
          (by rintro z (rfl | rfl | rfl | rfl) hzB
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hw₁ hzB).elim
              · exact (hw₂ hzB).elim)
      -- Helper: for any subset `V_s : Set W` containing a strictly increasing sublist `B_s` of `B`
      -- (with `V_s ∩ B = B_s` and `B_s.length < B.length`), `(Q.induce V_s, B_s_sub)` is a simple
      -- ring
      -- with strictly smaller `B_s.length + |W_s|`!
      have hsub_ring : ∀ (V_s : Set W) (B_s : List W)
          (hBs_sub : ∀ x ∈ B_s, x ∈ V_s)
          (hBs_inter : ∀ x : V_s, x.1 ∈ B ↔ x.1 ∈ B_s)
          (hBs_nd : B_s.Nodup)
          (hBs_len : B_s.length < B.length)
          (emb : Fin B_s.length → Fin B.length)
          (hemb : StrictMono emb)
          (hemb_eq : ∀ k : Fin B_s.length, B[emb k] = B_s[k]),
          hadwiger (blowupGraph (Q.induce V_s) {x : V_s | x.1 ∈ B}) ≤ 7 := by
        intro V_s B_s hBs_sub hBs_inter hBs_nd hBs_len emb hemb hemb_eq
        let B_s' : List V_s := B_s.pmap (fun x hx ↦ ⟨x, hx⟩) hBs_sub
        have hB'_len : B_s'.length = B_s.length := List.length_pmap
        have hB'_nd : B_s'.Nodup := hBs_nd.pmap fun _ _ _ _ h ↦ congrArg Subtype.val h
        have hB'_mem : ∀ x : V_s, x ∈ B_s' ↔ x.1 ∈ B := fun x ↦ by
          rw [hBs_inter x]
          simp only [B_s', List.mem_pmap]
          exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨x.1, h, rfl⟩⟩
        have hO_eq : {x : V_s | x.1 ∈ B} = {x : V_s | x ∈ B_s'} := by ext x; exact (hB'_mem x).symm
        rw [hO_eq]
        -- Outer-face planarity by `of_boundary_minor` with singleton branch sets `x ↦ {x.1}`!
        have hM_sub : IsMinorModel (Q.induce V_s) Q (fun x : V_s ↦ {x.1}) :=
          ⟨fun x ↦ ⟨x.1, rfl⟩,
           fun x ↦ ⟨fun ⟨u, h1⟩ ⟨v, h2⟩ ↦ by
             have hu : u = x.1 := h1; have hv : v = x.1 := h2
             subst hu; subst hv; exact Reachable.refl _⟩,
           fun x y hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy),
           fun x y hxy ↦ ⟨x.1, rfl, y.1, rfl, hxy⟩⟩
        have hpl_s : IsOuterPlaneGraph (Q.induce V_s) B_s' := by
          refine hQsr.1.of_boundary_minor hB'_nd (fun x : V_s ↦ {x.1}) hM_sub
            (fun k ↦ emb (Fin.cast hB'_len k)) (fun i j hij ↦ hemb hij) ?_ ?_
          · intro k; rw [hemb_eq (Fin.cast hB'_len k)]; simp [B_s']
          · intro x j hmem
            have hxj : B[j.1] = x.1 := Set.mem_singleton_iff.mp hmem
            have hxB' : x.1 ∈ B_s := (hBs_inter x).mp (hxj ▸ List.getElem_mem j.2)
            obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hxB'
            refine ⟨⟨k, by omega⟩, ?_, ?_⟩
            · have hBeq : B[(emb ⟨k, hk⟩).1] = B[j.1] :=
                (hemb_eq ⟨k, hk⟩).trans (hkeq.trans hxj.symm)
              exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hBeq)
            · apply Subtype.ext; simp [B_s', hkeq]
        have hW_le : Nat.card {x : V_s // x ∉ B_s'} ≤ Nat.card {v : W // v ∉ B} := by
          let inj : {x : V_s // x ∉ B_s'} → {v : W // v ∉ B} :=
            fun ⟨x, hx⟩ ↦ ⟨x.1, fun hB ↦ hx ((hB'_mem x).mpr hB)⟩
          exact Nat.card_le_card_of_injective inj fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : {v : W // v ∉ B} ↦ z.1) h))
        have hsr_s : IsSimpleRing (Q.induce V_s) B_s' :=
          ⟨hpl_s, fun x hx y hy hxy ↦
            hQsr.2.1 (fun hB ↦ hx ((hB'_mem x).mpr hB)) (fun hB ↦ hy ((hB'_mem y).mpr hB))
              (Subtype.coe_ne_coe.mpr hxy),
           hW_le.trans hQsr.2.2⟩
        exact ih (B_s'.length + Nat.card {x : V_s // x ∉ B_s'}) (by omega)
          (Q.induce V_s) B_s' rfl hsr_s
      -- Check `B₁` and `B₂` strictly increasing embeddings into `B`.
      have hB₁_nd : B₁.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [B₁, List.getElem_map, List.getElem_finRange] at hij
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
        dsimp only [Fin.val_cast] at hidx
        exact Fin.ext (by omega)
      have hB₂_nd : B₂.Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_getElem]; intro i j hij
          simp only [List.getElem_map, List.getElem_finRange] at hij
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
          dsimp only [Fin.val_cast] at hidx
          exact Fin.ext (by omega)
        · rw [List.nodup_iff_injective_getElem]; intro i j hij
          simp only [List.getElem_map, List.getElem_finRange] at hij
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp hij
          dsimp only [Fin.val_cast] at hidx
          exact Fin.ext (by omega)
        · intro x hx1 y hy2 hxy
          subst hxy
          rcases List.mem_map.mp hx1 with ⟨t1, _, rfl⟩
          rcases List.mem_map.mp hy2 with ⟨t2, _, heq⟩
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      let emb₁ : Fin B₁.length → Fin B.length := fun k ↦
        ⟨a + k.1, by have hk := k.2; simp [B₁] at hk; omega⟩
      have hemb₁_mono : StrictMono emb₁ := fun i j hij ↦ by
        simp only [emb₁, Fin.lt_def] at hij ⊢; omega
      have hemb₁_eq : ∀ k : Fin B₁.length, B[emb₁ k] = B₁[k] := fun k ↦ by
        simp [emb₁, B₁]
      let emb₂ : Fin B₂.length → Fin B.length := fun k ↦
        if h : k.1 < a + 1 then ⟨k.1, by omega⟩
        else ⟨b + (k.1 - (a + 1)), by have := k.2; simp [B₂] at this; omega⟩
      have hemb₂_mono : StrictMono emb₂ := fun i j hij ↦ by
        simp only [emb₂, Fin.lt_def] at hij ⊢
        split_ifs <;> dsimp only <;> omega
      have hemb₂_eq : ∀ k : Fin B₂.length, B[emb₂ k] = B₂[k] := fun k ↦ by
        dsimp only [emb₂, B₂]
        split_ifs with h
        · have hlt : k.1 < ((List.finRange (a + 1)).map fun t ↦ B[t.1]'(by omega)).length := by
            simpa using h
          change B[k.1]'(by omega) =
            (((List.finRange (a + 1)).map fun t ↦ B[t.1]'(by omega)) ++
              ((List.finRange (B.length - b)).map fun t ↦ B[b + t.1]'(by omega)))[k.1]'k.2
          rw [List.getElem_append_left hlt]; simp
        · have hge : ((List.finRange (a + 1)).map fun t ↦ B[t.1]'(by omega)).length ≤ k.1 := by
            simpa using h
          change B[b + (k.1 - (a + 1))]'(by have := k.2; simp [B₂] at this; omega) =
            (((List.finRange (a + 1)).map fun t ↦ B[t.1]'(by omega)) ++
              ((List.finRange (B.length - b)).map fun t ↦ B[b + t.1]'(by omega)))[k.1]'k.2
          rw [List.getElem_append_right hge]; simp
      -- Apply `blowupGraph_hadwigerNum_le_max_of_split` putting `W_in` on whichever side has its
      -- neighbors!
      have hS_clq : Q.IsClique ({B[a], B[b]} : Set W) := by
        rintro x (rfl | rfl) y (rfl | rfl) hne
        · exact (hne rfl).elim
        · exact hab_adj
        · exact hab_adj.symm
        · exact (hne rfl).elim
      rcases hW_side with hno_WO1 | hno_WO2
      · -- `W_in` has no edges to `O₁`: put `W_in` in `V₂ = {x | x ∈ B₂ ∨ x ∉ B}` and `V₁ = B₁`!
        let V₁ : Set W := {x | x ∈ B₁}
        let V₂ : Set W := {x | x ∈ B₂ ∨ x ∉ B}
        have hcov : V₁ ∪ V₂ = Set.univ := by
          ext x; simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          by_cases hxB : x ∈ B
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
            by_cases h1 : a ≤ j ∧ j ≤ b
            · exact Or.inl ((hmem_B₁ j hj).mpr h1)
            · exact Or.inr (Or.inl ((hmem_B₂ j hj).mpr (by omega)))
          · exact Or.inr (Or.inr hxB)
        have hint : V₁ ∩ V₂ = {B[a], B[b]} := by
          ext x; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1, hx2 | hxnB⟩
            · have hxB : x ∈ B := by
                rcases List.mem_map.mp hx1 with ⟨t, _, rfl⟩; exact List.getElem_mem _
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
              have h1 := (hmem_B₁ j hj).mp hx1
              have h2 := (hmem_B₂ j hj).mp hx2
              rcases h2 with hle | hge
              · left; congr 1; omega
              · right; congr 1; omega
            · exfalso; rcases List.mem_map.mp hx1 with ⟨t, _, rfl⟩
              exact hxnB (List.getElem_mem _)
          · rintro (rfl | rfl)
            · exact ⟨(hmem_B₁ a ha).mpr ⟨le_rfl, hab.le⟩,
                Or.inl ((hmem_B₂ a ha).mpr (Or.inl le_rfl))⟩
            · exact ⟨(hmem_B₁ b hb).mpr ⟨hab.le, le_rfl⟩,
                Or.inl ((hmem_B₂ b hb).mpr (Or.inr le_rfl))⟩
        have hedge : ∀ ⦃x y : W⦄, Q.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
          intro x y hxy
          by_cases hx1 : x ∈ O₁
          · by_cases hy1 : y ∈ V₁
            · exact Or.inl ⟨hx1.1, hy1⟩
            · exfalso
              by_cases hyB : y ∈ B
              · obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hyB
                have hny : ¬ (a ≤ jy ∧ jy ≤ b) := fun h ↦ hy1 ((hmem_B₁ jy hjy).mpr h)
                have hy2 : B[jy] ∈ O₂ := ⟨(hmem_B₂ jy hjy).mpr (by omega),
                  fun h ↦ hny ⟨by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega,
                               by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega⟩,
                  fun h ↦ hny ⟨by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega,
                               by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega⟩⟩
                exact hno_O1O2 hx1 hy2 hxy
              · exact hno_WO1 y hyB x hx1 hxy.symm
          · have hx2 : x ∈ V₂ := by
              by_cases hxB : x ∈ B
              · by_cases hxv1 : x ∈ V₁
                · have hxab : x = B[a] ∨ x = B[b] := by
                    by_contra hne; push Not at hne; exact hx1 ⟨hxv1, hne.1, hne.2⟩
                  rcases hxab with rfl | rfl
                  · exact Or.inl ((hmem_B₂ a ha).mpr (Or.inl le_rfl))
                  · exact Or.inl ((hmem_B₂ b hb).mpr (Or.inr le_rfl))
                · exact (hcov.symm ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂).resolve_left hxv1
              · exact Or.inr hxB
            by_cases hy1 : y ∈ O₁
            · by_cases hxV1 : x ∈ V₁
              · exact Or.inl ⟨hxV1, hy1.1⟩
              · exfalso
                by_cases hxB : x ∈ B
                · obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hxB
                  have hnx : ¬ (a ≤ jx ∧ jx ≤ b) := fun h ↦ hxV1 ((hmem_B₁ jx hjx).mpr h)
                  have hxO2 : B[jx] ∈ O₂ := ⟨(hmem_B₂ jx hjx).mpr (by omega),
                    fun h ↦ hnx ⟨by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega,
                                 by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega⟩,
                    fun h ↦ hnx ⟨by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega,
                                 by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega⟩⟩
                  exact hno_O1O2 hy1 hxO2 hxy.symm
                · exact hno_WO1 x hxB y hy1 hxy
            · have hy2 : y ∈ V₂ := by
                by_cases hyB : y ∈ B
                · by_cases hyv1 : y ∈ V₁
                  · have hyab : y = B[a] ∨ y = B[b] := by
                      by_contra hne; push Not at hne; exact hy1 ⟨hyv1, hne.1, hne.2⟩
                    rcases hyab with rfl | rfl
                    · exact Or.inl ((hmem_B₂ a ha).mpr (Or.inl le_rfl))
                    · exact Or.inl ((hmem_B₂ b hb).mpr (Or.inr le_rfl))
                  · exact (hcov.symm ▸ Set.mem_univ y : y ∈ V₁ ∪ V₂).resolve_left hyv1
                · exact Or.inr hyB
              exact Or.inr ⟨hx2, hy2⟩
        have hle1 := hsub_ring V₁ B₁ (fun _ h ↦ h) (fun x ↦ ⟨fun _ ↦ x.2, fun _ ↦ by
            rcases List.mem_map.mp x.2 with ⟨_, _, h⟩; rw [← h]; exact List.getElem_mem _⟩)
          hB₁_nd hB₁_len emb₁ hemb₁_mono hemb₁_eq
        have hle2 := hsub_ring V₂ B₂ (fun _ h ↦ Or.inl h)
          (fun x ↦ ⟨fun hxB ↦ x.2.resolve_right (not_not.mpr hxB), fun hx2 ↦ by
            rcases List.mem_append.mp hx2 with h | h <;>
              rcases List.mem_map.mp h with ⟨_, _, h'⟩ <;> rw [← h'] <;> exact List.getElem_mem _⟩)
          hB₂_nd hB₂_len emb₂ hemb₂_mono hemb₂_eq
        exact (blowupGraph_hadwigerNum_le_max_of_split hS_clq hcov hint hedge).trans
          (max_le hle1 hle2)
      · -- Symmetric: `W_in` has no edges to `O₂`, put `W_in` in `V₁ = B₁ ∪ W_in`, `V₂ = B₂`!
        let V₁ : Set W := {x | x ∈ B₁ ∨ x ∉ B}
        let V₂ : Set W := {x | x ∈ B₂}
        have hcov : V₁ ∪ V₂ = Set.univ := by
          ext x; simp only [V₁, V₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          by_cases hxB : x ∈ B
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
            by_cases h1 : a ≤ j ∧ j ≤ b
            · exact Or.inl (Or.inl ((hmem_B₁ j hj).mpr h1))
            · exact Or.inr ((hmem_B₂ j hj).mpr (by omega))
          · exact Or.inl (Or.inr hxB)
        have hint : V₁ ∩ V₂ = {B[a], B[b]} := by
          ext x; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hx1 | hxnB, hx2⟩
            · have hxB : x ∈ B := by
                rcases List.mem_map.mp hx1 with ⟨t, _, rfl⟩; exact List.getElem_mem _
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxB
              have h1 := (hmem_B₁ j hj).mp hx1
              have h2 := (hmem_B₂ j hj).mp hx2
              rcases h2 with hle | hge
              · left; congr 1; omega
              · right; congr 1; omega
            · exfalso; rcases List.mem_append.mp hx2 with h | h <;>
                rcases List.mem_map.mp h with ⟨t, _, rfl⟩ <;> exact hxnB (List.getElem_mem _)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl ((hmem_B₁ a ha).mpr ⟨le_rfl, hab.le⟩),
                (hmem_B₂ a ha).mpr (Or.inl le_rfl)⟩
            · exact ⟨Or.inl ((hmem_B₁ b hb).mpr ⟨hab.le, le_rfl⟩),
                (hmem_B₂ b hb).mpr (Or.inr le_rfl)⟩
        have hedge : ∀ ⦃x y : W⦄, Q.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
          intro x y hxy
          by_cases hx2 : x ∈ O₂
          · by_cases hy2 : y ∈ V₂
            · exact Or.inr ⟨hx2.1, hy2⟩
            · exfalso
              by_cases hyB : y ∈ B
              · obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hyB
                have hny : ¬ (jy ≤ a ∨ b ≤ jy) := fun h ↦ hy2 ((hmem_B₂ jy hjy).mpr h)
                have hy1 : B[jy] ∈ O₁ := ⟨(hmem_B₁ jy hjy).mpr (by omega),
                  fun h ↦ hny (Or.inl (by have :=
                    (List.Nodup.getElem_inj_iff hnd).mp h; omega)),
                  fun h ↦ hny (Or.inr (by have :=
                    (List.Nodup.getElem_inj_iff hnd).mp h; omega))⟩
                exact hno_O1O2 hy1 hx2 hxy.symm
              · exact hno_WO2 y hyB x hx2 hxy.symm
          · have hx1 : x ∈ V₁ := by
              by_cases hxB : x ∈ B
              · by_cases hxv2 : x ∈ V₂
                · have hxab : x = B[a] ∨ x = B[b] := by
                    by_contra hne; push Not at hne; exact hx2 ⟨hxv2, hne.1, hne.2⟩
                  rcases hxab with rfl | rfl
                  · exact Or.inl ((hmem_B₁ a ha).mpr ⟨le_rfl, hab.le⟩)
                  · exact Or.inl ((hmem_B₁ b hb).mpr ⟨hab.le, le_rfl⟩)
                · exact (hcov.symm ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂).resolve_right hxv2
              · exact Or.inr hxB
            by_cases hy2 : y ∈ O₂
            · by_cases hxV2 : x ∈ V₂
              · exact Or.inr ⟨hxV2, hy2.1⟩
              · exfalso
                by_cases hxB : x ∈ B
                · obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hxB
                  have hnx : ¬ (jx ≤ a ∨ b ≤ jx) := fun h ↦ hxV2 ((hmem_B₂ jx hjx).mpr h)
                  have hxO1 : B[jx] ∈ O₁ := ⟨(hmem_B₁ jx hjx).mpr (by omega),
                    fun h ↦ hnx (Or.inl (by have :=
                      (List.Nodup.getElem_inj_iff hnd).mp h; omega)),
                    fun h ↦ hnx (Or.inr (by have :=
                      (List.Nodup.getElem_inj_iff hnd).mp h; omega))⟩
                  exact hno_O1O2 hxO1 hy2 hxy
                · exact hno_WO2 x hxB y hy2 hxy
            · have hy1 : y ∈ V₁ := by
                by_cases hyB : y ∈ B
                · by_cases hyv2 : y ∈ V₂
                  · have hyab : y = B[a] ∨ y = B[b] := by
                      by_contra hne; push Not at hne; exact hy2 ⟨hyv2, hne.1, hne.2⟩
                    rcases hyab with rfl | rfl
                    · exact Or.inl ((hmem_B₁ a ha).mpr ⟨le_rfl, hab.le⟩)
                    · exact Or.inl ((hmem_B₁ b hb).mpr ⟨hab.le, le_rfl⟩)
                  · exact (hcov.symm ▸ Set.mem_univ y : y ∈ V₁ ∪ V₂).resolve_right hyv2
                · exact Or.inr hyB
              exact Or.inl ⟨hx1, hy1⟩
        have hle1 := hsub_ring V₁ B₁ (fun _ h ↦ Or.inl h)
          (fun x ↦ ⟨fun hxB ↦ x.2.resolve_right (not_not.mpr hxB), fun hx1 ↦ by
            rcases List.mem_map.mp hx1 with ⟨_, _, h'⟩; rw [← h']; exact List.getElem_mem _⟩)
          hB₁_nd hB₁_len emb₁ hemb₁_mono hemb₁_eq
        have hle2 := hsub_ring V₂ B₂ (fun _ h ↦ h) (fun x ↦ ⟨fun _ ↦ x.2, fun _ ↦ by
            rcases List.mem_append.mp x.2 with h | h <;>
              rcases List.mem_map.mp h with ⟨_, _, h'⟩ <;> rw [← h'] <;> exact List.getElem_mem _⟩)
          hB₂_nd hB₂_len emb₂ hemb₂_mono hemb₂_eq
        exact (blowupGraph_hadwigerNum_le_max_of_split hS_clq hcov hint hedge).trans
          (max_le hle1 hle2)
    -- Step 3: Now `Q` has NO type-a complications! `wheelExtend Q B` is `2`-vertex-connected.
    have h2 : (wheelExtend Q B).IsVertexConnected 2 := wheelExtend_isVertexConnected_two hQmax hB3
    have hW := (isOuterPlaneGraph_iff_wagner _ _).mp hQsr.1 |>.2
    -- Check whether `wheelExtend Q B` is `3`-vertex-connected!
    by_cases h3 : (wheelExtend Q B).IsVertexConnected 3
    · -- Step 4: `wheelExtend Q B` IS `3`-vertex-connected, so it admits a `PlanarMap M` whose
      -- every face is a triangle, hence `IsTriangulatedSimpleRing Q B`!
      obtain ⟨M⟩ := hW.exists_planarMap_of_isVertexConnected_three h3
      obtain ⟨hM_tri, hM_euler⟩ := threeConnected_edgeMaximal_triangulated hQmax hB3 h3 M
      have hQ_tri : IsTriangulatedSimpleRing Q B := ⟨hQsr, fun _ ↦ hM_euler⟩
      -- If `Q` has NO type-b complications, apply `hbase` directly!
      by_cases htypeB : HasTypeBComplication Q B
      · -- Step 5: `Q` has a type-b complication (and no type-a complications, and is a 3-connected
        -- triangulation)! Find `u = B[i] ∈ B` with `≤ 1` neighbor in `W_in = {v | v ∉ B}`!
        set Win : Finset W := Finset.univ.filter fun v : W ↦ v ∉ B
        have hWin_card : Win.card = Nat.card {v : W // v ∉ B} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hWin_le3 : Win.card ≤ 3 := hWin_card ▸ hQsr.2.2
        -- First handle `B.length = 3 ∧ Win.card ≤ 1` (at most 7 blowup vertices).
        by_cases hsmall : B.length = 3 ∧ Win.card ≤ 1
        · calc hadwiger (blowupGraph Q {v | v ∈ B})
              ≤ Nat.card (BlowupVert {v | v ∈ B}) := hadwigerNum_le_card _
            _ = Nat.card {v : W // v ∉ B} + 2 * B.length := natCard_blowupVert B hnd
            _ ≤ 7 := by omega
        -- Otherwise show there exists `i : Fin B.length` such that `B[i]` has `≤ 1` neighbor in
        -- `Win`!
        have hex_deg1 : ∃ i : Fin B.length, (Win.filter fun w ↦ Q.Adj w B[i]).card ≤ 1 := by
          by_cases hB4_or_w2 : 4 ≤ B.length ∨ Win.card ≤ 2
          · -- Count edges between `Win` and `B` via Euler: `e(Win, B) < 2 * B.length`.
            have hE_eq : (wheelExtend Q B).edgeFinset.card + 6 = 3 * (B.length + Win.card + 1) := by
              have hnc : (wheelExtend Q B).edgeSet.ncard = (wheelExtend Q B).edgeFinset.card := by
                rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
              have hVc : Nat.card W = B.length + Win.card := by
                rw [Nat.card_eq_fintype_card]
                have hB_c : (Finset.univ.filter fun v : W ↦ v ∈ B).card = B.length := by
                  have : Finset.univ.filter (fun v : W ↦ v ∈ B) = B.toFinset := by ext v; simp
                  rw [this, List.toFinset_card_of_nodup hnd]
                have hsum := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset W)) (p := fun v : W ↦ v ∈ B)
                have hWin_eq : (Finset.univ.filter fun v : W ↦ ¬ v ∈ B).card = Win.card := rfl
                rw [Finset.card_univ, hB_c, hWin_eq] at hsum
                omega
              omega
            -- Construct the 4 pairwise disjoint edge subsets inside `(wheelExtend Q B).edgeFinset`!
            let E₁ : Finset (Sym2 (Option W)) := B.toFinset.image fun b ↦ s(none, some b)
            let E₂ : Finset (Sym2 (Option W)) :=
              (Finset.univ : Finset (Fin B.length)).image fun j ↦
                s(some B[j], some (B[(j.1 + 1) % B.length]'(Nat.mod_lt _ (by omega))))
            let E₃ : Finset (Sym2 (Option W)) :=
              B.toFinset.biUnion fun b ↦ (Win.filter fun w ↦ Q.Adj w b).image fun w ↦ s(some w,
                some b)
            let E₄ : Finset (Sym2 (Option W)) :=
              (Win.offDiag).image fun p ↦ s(some p.1, some p.2)
            -- All 4 sets are subsets of `(wheelExtend Q B).edgeFinset` and pairwise disjoint!
            have hE1_sub : E₁ ⊆ (wheelExtend Q B).edgeFinset := by
              intro e he; rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
              rw [mem_edgeFinset, mem_edgeSet]; exact List.mem_toFinset.mp hb
            have hE2_sub : E₂ ⊆ (wheelExtend Q B).edgeFinset := by
              intro e he; rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
              rw [mem_edgeFinset, mem_edgeSet]; refine ⟨fun h ↦ ?_, Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩
              have := (List.Nodup.getElem_inj_iff hnd).mp h
              by_cases hlt : j.1 + 1 < B.length
              · rw [Nat.mod_eq_of_lt hlt] at this; omega
              · have h1 : j.1 + 1 = B.length := by omega
                rw [h1, Nat.mod_self] at this; omega
            have hE3_sub : E₃ ⊆ (wheelExtend Q B).edgeFinset := by
              intro e he; rcases Finset.mem_biUnion.mp he with ⟨b, _, hw⟩
              rcases Finset.mem_image.mp hw with ⟨w, hwf, rfl⟩
              rw [mem_edgeFinset, mem_edgeSet]
              have hadj := (Finset.mem_filter.mp hwf).2
              exact ⟨Q.ne_of_adj hadj, Or.inl hadj⟩
            have hE4_sub : E₄ ⊆ (wheelExtend Q B).edgeFinset := by
              intro e he; rcases Finset.mem_image.mp he with ⟨⟨w₁, w₂⟩, hp, rfl⟩
              rw [Finset.mem_offDiag] at hp
              rw [mem_edgeFinset, mem_edgeSet]
              exact ⟨hp.2.2,
                Or.inl (hQsr.2.1 (Finset.mem_filter.mp hp.1).2
                  (Finset.mem_filter.mp hp.2.1).2 hp.2.2)⟩
            -- Exact cardinalities: `E₁.card = |B|`, `E₂.card = |B|`, `E₃.card = ∑ b, deg_W(b)`,
            -- `E₄.card = |Win|*(|Win|-1)/2`!
            have hc1 : E₁.card = B.length := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by
                rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Option.some.inj h2
                · cases h1), List.toFinset_card_of_nodup hnd]
            have hc2 : E₂.card = B.length := by
              rw [Finset.card_image_of_injective _ (fun i j h ↦ by
                rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1))
                · exfalso
                  have he1 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h1)
                  have he2 := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h2)
                  -- `i = (j+1)%k` and `(i+1)%k = j` forces `2 ≡ 0 (mod k)`, impossible for `k ≥ 3`!
                  have : (j.1 + 2) % B.length = j.1 := by
                    rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, Nat.add_mod, ← he1,
                      ← Nat.mod_eq_of_lt i.2, ← Nat.add_mod, he2]
                  by_cases hlt : j.1 + 2 < B.length
                  · rw [Nat.mod_eq_of_lt hlt] at this; omega
                  · rw [show j.1 + 2 = (j.1 + 2 - B.length) + B.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega),
                Finset.card_univ, Fintype.card_fin]
            have hc3 : E₃.card = ∑ b ∈ B.toFinset, (Win.filter fun w ↦ Q.Adj w b).card := by
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun b hb ↦
                  Finset.card_image_of_injOn fun w₁ hw₁ w₂ _ h ↦ by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact Option.some.inj h1
                  · exfalso
                    have hwb : w₁ = b := Option.some.inj h1
                    have hw1_notB : w₁ ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
                    exact hw1_notB (hwb ▸ List.mem_toFinset.mp hb)
              · intro b₁ hb₁ b₂ hb₂ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro e he1 he2
                rcases Finset.mem_image.mp he1 with ⟨w₁, hw₁, rfl⟩
                rcases Finset.mem_image.mp he2 with ⟨w₂, hw₂, hEq⟩
                have hw1n : w₁ ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
                rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨_, h1⟩
                · exact hne (Option.some.inj hb).symm
                · have hb2 : b₂ = w₁ := Option.some.inj h1
                  rw [← hb2] at hw1n; exact hw1n (List.mem_toFinset.mp hb₂)
            have hc4 : 2 * E₄.card = Win.card * (Win.card - 1) := by
              have hfib : Win.offDiag.card =
                ∑ e ∈ E₄, (Win.offDiag.filter fun p ↦ s(some p.1, some p.2) = e).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext p
                  simp only [Finset.mem_biUnion, Finset.mem_filter, E₄, Finset.mem_image]
                  exact ⟨fun hp ↦ ⟨s(some p.1, some p.2), ⟨p, hp, rfl⟩, hp, rfl⟩,
                    fun ⟨_, _, hp, _⟩ ↦ hp⟩
                · intro e₁ _ e₂ _ hne
                  dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
                  exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
              have hpair : ∀ e ∈ E₄, (Win.offDiag.filter fun p ↦ s(some p.1, some p.2) = e).card =
                2 := by
                intro e he; rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
                have hba : (b, a) ∈ Win.offDiag := by
                  rw [Finset.mem_offDiag] at hab ⊢; exact ⟨hab.2.1, hab.1, hab.2.2.symm⟩
                have hne : (a, b) ≠ (b, a) :=
                  fun h ↦ (Finset.mem_offDiag.mp hab).2.2 (Prod.mk.inj h).1
                have heq : Win.offDiag.filter (fun p ↦ s(some p.1, some p.2) = s(some a, some b)) =
                    {(a, b), (b, a)} := by
                  ext ⟨x, y⟩
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                    Prod.mk.injEq, Sym2.eq_iff, Option.some.injEq]
                  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
                    ⟨h.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hab) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hba), h⟩⟩
                rw [heq, Finset.card_pair hne]
              rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
              rw [← hfib, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
            -- Disjointness of `E₁, E₂, E₃, E₄`:
            have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
            have hd13 : Disjoint E₁ E₃ := Finset.disjoint_left.mpr fun e h1 h3 ↦ by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_biUnion.mp h3 with ⟨_, _, hw⟩
              rcases Finset.mem_image.mp hw with ⟨_, _, h⟩
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
            have hd14 : Disjoint E₁ E₄ := Finset.disjoint_left.mpr fun e h1 h4 ↦ by
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h4 with ⟨_, _, h⟩
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
            have hd23 : Disjoint E₂ E₃ := Finset.disjoint_left.mpr fun e h2 h3 ↦ by
              rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
              rcases Finset.mem_biUnion.mp h3 with ⟨b, _, hw⟩
              rcases Finset.mem_image.mp hw with ⟨w, hwf, h⟩
              have hwn : w ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hwf).1).2
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
              · rw [Option.some.inj h'] at hwn; exact hwn (List.getElem_mem _)
              · rw [Option.some.inj h'] at hwn; exact hwn (List.getElem_mem _)
            have hd24 : Disjoint E₂ E₄ := Finset.disjoint_left.mpr fun e h2 h4 ↦ by
              rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
              rcases Finset.mem_image.mp h4 with ⟨⟨w₁, _⟩, hp, h⟩
              have hwn : w₁ ∉ B := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp).1).2
              dsimp only at h
              rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
              · rw [Option.some.inj h'] at hwn; exact hwn (List.getElem_mem j.2)
              · rw [Option.some.inj h'] at hwn; exact hwn (List.getElem_mem _)
            have hd34 : Disjoint E₃ E₄ := Finset.disjoint_left.mpr fun e h3 h4 ↦ by
              rcases Finset.mem_biUnion.mp h3 with ⟨b, hb, hw⟩
              rcases Finset.mem_image.mp hw with ⟨w, _, rfl⟩
              rcases Finset.mem_image.mp h4 with ⟨⟨w₁, w₂⟩, hp, h⟩
              have hwn1 : w₁ ∉ B := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp).1).2
              have hwn2 : w₂ ∉ B := (Finset.mem_filter.mp (Finset.mem_offDiag.mp hp).2.1).2
              dsimp only at h
              rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
              · rw [Option.some.inj h'] at hwn2; exact hwn2 (List.mem_toFinset.mp hb)
              · rw [Option.some.inj h'] at hwn1; exact hwn1 (List.mem_toFinset.mp hb)
            have hunion_sub : E₁ ∪ E₂ ∪ E₃ ∪ E₄ ⊆ (wheelExtend Q B).edgeFinset :=
              Finset.union_subset (Finset.union_subset
                (Finset.union_subset hE1_sub hE2_sub) hE3_sub) hE4_sub
            have hsum_le : E₁.card + E₂.card + E₃.card + E₄.card ≤
              (wheelExtend Q B).edgeFinset.card := by
              have hcard_u := Finset.card_le_card hunion_sub
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
                Finset.card_union_of_disjoint hd12] at hcard_u
              exact hcard_u
            have hE3_lt : E₃.card < 2 * B.length := by
              have hcases : Win.card = 0 ∨ Win.card = 1 ∨ Win.card = 2 ∨ Win.card = 3 := by omega
              rcases hcases with hw | hw | hw | hw <;>
                rw [hw] at hc4 hE_eq hB4_or_w2 hsmall <;>
                (rcases hB4_or_w2 with hB4 | hW2 <;> omega)
            by_contra hall
            push Not at hall
            have hge2 : 2 * B.length ≤ ∑ b ∈ B.toFinset, (Win.filter fun w ↦ Q.Adj w b).card := by
              calc 2 * B.length = ∑ _b ∈ B.toFinset, 2 := by
                    rw [Finset.sum_const, List.toFinset_card_of_nodup hnd, smul_eq_mul, mul_comm]
                _ ≤ ∑ b ∈ B.toFinset, (Win.filter fun w ↦ Q.Adj w b).card := by
                    refine Finset.sum_le_sum fun b hb ↦ ?_
                    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hb)
                    exact hall ⟨idx, hidx⟩
            omega
          · -- `B.length = 3` and `Win.card = 3`: since `HasTypeBComplication Q B`, some `w₁ ∈ Win`
            -- is adjacent to ALL `3` of `B`. By no `K_{3,3}` minor on `{none, w₁, {w₂, w₃}}` vs
            -- `B`,
            -- some `i : Fin 3` has NO neighbor in `{w₂, w₃}`, hence `≤ 1` neighbor in `Win`!
            have hB_eq3 : B.length = 3 := by omega
            have hW_eq3 : Win.card = 3 := by omega
            obtain ⟨w₁, hw₁_notB, hw₁_deg⟩ := htypeB
            have hw₁_all : ∀ j : Fin B.length, Q.Adj w₁ B[j] := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hw₁_deg
              have hsub : (Finset.univ.filter fun o : W ↦ o ∈ B ∧ Q.Adj w₁ o) ⊆ B.toFinset :=
                fun o ho ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp ho).2.1
              have heq := Finset.eq_of_subset_of_card_le hsub
                (by rw [List.toFinset_card_of_nodup hnd]; omega)
              intro j
              have hj : B[j] ∈ Finset.univ.filter fun o : W ↦ o ∈ B ∧ Q.Adj w₁ o := by
                rw [heq]; exact List.mem_toFinset.mpr (List.getElem_mem j.2)
              exact (Finset.mem_filter.mp hj).2.2
            -- `Win.erase w₁` has size `2` and is connected in `Q` (clique!).
            let W2 : Finset W := Win.erase w₁
            have hW2_card : W2.card = 2 := by
              have hw₁_Win : w₁ ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_notB⟩
              dsimp only [W2]
              rw [Finset.card_erase_of_mem hw₁_Win, hW_eq3]
            by_contra hall
            push Not at hall
            -- Every `B[j]` (`j : Fin 3`) has a neighbor in `W2`!
            have hW2_adj : ∀ j : Fin B.length, ∃ w ∈ W2, Q.Adj w B[j] := by
              intro j
              have hge2 : 2 ≤ (Win.filter fun w ↦ Q.Adj w B[j]).card := hall j
              have hex : ∃ w ∈ Win.filter (fun w ↦ Q.Adj w B[j]), w ≠ w₁ := by
                by_contra hnone; push Not at hnone
                have hsub : (Win.filter fun w ↦ Q.Adj w B[j]) ⊆ {w₁} := fun w hw ↦
                  Finset.mem_singleton.mpr (hnone w hw)
                have hle1 := Finset.card_le_card hsub
                simp only [Finset.card_singleton] at hle1; omega
              obtain ⟨w, hwf, hne⟩ := hex
              exact ⟨w, Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hwf).1⟩,
                (Finset.mem_filter.mp hwf).2⟩
            -- Build a `K_{3,3}` minor model in `wheelExtend Q B`!
            let M33 : Fin 3 ⊕ Fin 3 → Set (Option W) := fun x ↦ match x with
              | .inl 0 => {none}
              | .inl 1 => {some w₁}
              | .inl 2 => some '' (W2 : Set W)
              | .inr j => {some B[Fin.cast hB_eq3.symm j]}
            have hM33 : IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3))
              (wheelExtend Q B) M33 := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · rintro (a | j)
                · fin_cases a
                  · exact ⟨none, rfl⟩
                  · exact ⟨some w₁, rfl⟩
                  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W2.card)
                    exact ⟨some w, w, hw, rfl⟩
                · exact ⟨some B[Fin.cast hB_eq3.symm j], rfl⟩
              · rintro (a | j)
                · fin_cases a
                  · exact ⟨fun ⟨u, h1⟩ ⟨v, h2⟩ ↦ by
                      cases h1; cases h2; exact Reachable.refl _⟩
                  · exact ⟨fun ⟨u, h1⟩ ⟨v, h2⟩ ↦ by
                      cases h1; cases h2; exact Reachable.refl _⟩
                  · obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W2.card)
                    have hne : Nonempty (some '' (W2 : Set W)) := ⟨⟨some w₀, w₀, hw₀, rfl⟩⟩
                    refine ⟨fun ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩ ↦ ?_⟩
                    by_cases huv : u = v
                    · subst huv; exact Reachable.refl _
                    · exact SimpleGraph.Adj.reachable ⟨huv, Or.inl (hQsr.2.1
                        (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
                        (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2 huv)⟩
                · exact ⟨fun ⟨u, h1⟩ ⟨v, h2⟩ ↦ by
                    cases h1; cases h2; exact Reachable.refl _⟩
              · rintro (a | j₁) (b | j₂) hab
                · fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
                  all_goals rw [Set.disjoint_left]; intro z hz1 hz2
                  · rw [Set.mem_singleton_iff.mp hz1] at hz2; cases hz2
                  · rw [Set.mem_singleton_iff.mp hz1] at hz2
                    rcases hz2 with ⟨_, _, h⟩; cases h
                  · rw [Set.mem_singleton_iff.mp hz2] at hz1; cases hz1
                  · rw [Set.mem_singleton_iff.mp hz1] at hz2
                    rcases hz2 with ⟨w, hw, h⟩
                    exact (Finset.mem_erase.mp hw).1 (Option.some.inj h)
                  · rw [Set.mem_singleton_iff.mp hz2] at hz1
                    rcases hz1 with ⟨_, _, h⟩; cases h
                  · rw [Set.mem_singleton_iff.mp hz2] at hz1
                    rcases hz1 with ⟨w, hw, h⟩
                    exact (Finset.mem_erase.mp hw).1 (Option.some.inj h)
                · rw [Set.disjoint_left]; intro z hz1 hz2
                  rw [Set.mem_singleton_iff.mp hz2] at hz1
                  fin_cases a
                  · cases hz1
                  · exact hw₁_notB ((Option.some.inj hz1) ▸ List.getElem_mem _)
                  · rcases hz1 with ⟨w, hw, h⟩
                    have hwn : w ∉ B := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
                    exact hwn ((Option.some.inj h) ▸ List.getElem_mem _)
                · rw [Set.disjoint_left]; intro z hz1 hz2
                  rw [Set.mem_singleton_iff.mp hz1] at hz2
                  fin_cases b
                  · cases hz2
                  · exact hw₁_notB ((Option.some.inj hz2) ▸ List.getElem_mem _)
                  · rcases hz2 with ⟨w, hw, h⟩
                    have hwn : w ∉ B := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
                    exact hwn ((Option.some.inj h) ▸ List.getElem_mem _)
                · rw [Set.disjoint_singleton]
                  intro h
                  have hidx := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj h)
                  exact hab (congrArg Sum.inr (Fin.ext hidx))
              · rintro (a | j₁) (b | j₂) hab
                · simp [completeBipartiteGraph] at hab
                · fin_cases a
                  · exact ⟨none, rfl, some B[Fin.cast hB_eq3.symm j₂], rfl, List.getElem_mem _⟩
                  · exact ⟨some w₁, rfl, some B[Fin.cast hB_eq3.symm j₂], rfl,
                      ⟨Q.ne_of_adj (hw₁_all _), Or.inl (hw₁_all _)⟩⟩
                  · obtain ⟨w, hw, hadj⟩ := hW2_adj (Fin.cast hB_eq3.symm j₂)
                    exact ⟨some w, ⟨w, hw, rfl⟩, some B[Fin.cast hB_eq3.symm j₂], rfl,
                      ⟨Q.ne_of_adj hadj, Or.inl hadj⟩⟩
                · fin_cases b
                  · exact ⟨some B[Fin.cast hB_eq3.symm j₁], rfl, none, rfl, List.getElem_mem _⟩
                  · exact ⟨some B[Fin.cast hB_eq3.symm j₁], rfl, some w₁, rfl,
                      ⟨(Q.ne_of_adj (hw₁_all _)).symm, Or.inl (hw₁_all _).symm⟩⟩
                  · obtain ⟨w, hw, hadj⟩ := hW2_adj (Fin.cast hB_eq3.symm j₁)
                    exact ⟨some B[Fin.cast hB_eq3.symm j₁], rfl, some w, ⟨w, hw, rfl⟩,
                      ⟨(Q.ne_of_adj hadj).symm, Or.inl hadj.symm⟩⟩
                · simp [completeBipartiteGraph] at hab
            exact hW.2 ⟨M33, hM33⟩
        obtain ⟨i, hi_deg1⟩ := hex_deg1
        set u := B[i]
        set uPrev := B[(i.1 + B.length - 1) % B.length]'(Nat.mod_lt _ (by omega))
        set uNext := B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega))
        have hu_ne_prev : u ≠ uPrev := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          by_cases h0 : i.1 = 0
          · simp [h0, Nat.mod_eq_of_lt (by omega : B.length - 1 < B.length)] at this; omega
          · rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at this; omega
        have hu_ne_next : u ≠ uNext := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          by_cases hlt : i.1 + 1 < B.length
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · have h1 : i.1 + 1 = B.length := by omega
            rw [h1, Nat.mod_self] at this; omega
        have hprev_ne_next : uPrev ≠ uNext := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
            omega
          · rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at this
            by_cases hlt : i.1 + 1 < B.length
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · have h1 : i.1 + 1 = B.length := by omega
              rw [h1, Nat.mod_self] at this; omega
        -- Every neighbor of `u` in `B` is `uPrev` or `uNext` (since NO type-a complications!).
        have hu_B_nbrs : ∀ b ∈ B, Q.Adj u b → b = uPrev ∨ b = uNext := by
          intro b hb hadj
          have hcyc : CyclicAdjacent B u b := by
            by_contra hnc; exact htypeA ⟨u, List.getElem_mem i.2, b, hb, hadj, hnc⟩
          obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcyc
          · have hji : j = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
            subst hji; exact Or.inr h2.symm
          · have hj1 : (j.1 + 1) % B.length = i.1 := (List.Nodup.getElem_inj_iff hnd).mp h2
            left; rw [← h1]
            change B[j.1]'j.2 = B[(i.1 + B.length - 1) % B.length]'(Nat.mod_lt _ (by omega))
            congr 1
            by_cases hlt : j.1 + 1 < B.length
            · rw [Nat.mod_eq_of_lt hlt] at hj1
              rw [show i.1 + B.length - 1 = j.1 + B.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt j.2]
            · have h1' : j.1 + 1 = B.length := by omega
              rw [h1', Nat.mod_self] at hj1
              rw [← hj1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        let NW : Finset W := Win.filter fun w ↦ Q.Adj w u
        have hNW_le : NW.card ≤ 1 := hi_deg1
        have hNW_adj_prev_next : ∀ w ∈ NW, Q.Adj w uPrev ∧ Q.Adj w uNext := by
          intro w hw
          have hw_notB : w ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          have hwu : Q.Adj w u := (Finset.mem_filter.mp hw).2
          have hNW_eq : NW = {w} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            refine ⟨hw, fun w' hw' ↦ ?_⟩
            by_contra hne
            have hsub : {w, w'} ⊆ NW := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact hw
              · rw [Finset.mem_singleton.mp hz2]; exact hw'
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at h2
            omega
          have hu_nbrs_all : ∀ x : Option W, (wheelExtend Q B).Adj (some u) x →
              x = none ∨ x = some uPrev ∨ x = some uNext ∨ x = some w := by
            rintro (_ | y) hy
            · exact Or.inl rfl
            · by_cases hyB : y ∈ B
              · rcases hy.2 with hQ | hcyc
                · rcases hu_B_nbrs y hyB hQ with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                · rcases hu_B_nbrs y hyB (edgeMaximal_cyclicAdjacent hQmax hy.1 hcyc) with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
              · have hyQ : Q.Adj y u := by
                  rcases hy.2 with hQ | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                  · exact hQ.symm
                  · exact (hyB (h2 ▸ List.getElem_mem _)).elim
                  · exact (hyB (h1 ▸ List.getElem_mem _)).elim
                have hyNW : y ∈ NW := Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩, hyQ⟩
                rw [hNW_eq, Finset.mem_singleton] at hyNW
                exact Or.inr (Or.inr (Or.inr (congrArg some hyNW)))
          let d_uw : (wheelExtend Q B).Dart :=
            ⟨(some u, some w), ⟨Q.ne_of_adj hwu.symm, Or.inl hwu.symm⟩⟩
          set f1 := M.facePerm d_uw
          set f2 := M.facePerm f1
          have hf1_fst : f1.fst = some w := M.facePerm_fst d_uw
          have hf2_fst : f2.fst = f1.snd := M.facePerm_fst f1
          have hf3 : M.facePerm f2 = d_uw := by
            have := hM_tri d_uw; simpa [pow_succ', f1, f2] using this
          have hf2_snd : f2.snd = some u := by
            have := M.facePerm_fst f2; rw [hf3] at this; exact this.symm
          have hf2_symm_eq : f2.symm = M.rot⁻¹ d_uw := by
            apply M.rot.injective
            rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            exact hf3
          set g1 := M.facePerm d_uw.symm
          set g2 := M.facePerm g1
          have hg1_eq : g1 = M.rot d_uw := rfl
          have hg1_fst : g1.fst = some u := by rw [M.facePerm_fst]; rfl
          have hg2_fst : g2.fst = g1.snd := M.facePerm_fst g1
          have hg3 : M.facePerm g2 = d_uw.symm := by
            have := hM_tri d_uw.symm; simpa [pow_succ', g1, g2] using this
          have hg2_snd : g2.snd = some w := by
            have := M.facePerm_fst g2; rw [hg3] at this; exact this.symm
          have hg1_ne_f2s : g1 ≠ f2.symm := by
            intro hEq
            have hrot2 : M.rot (M.rot d_uw) = d_uw := by
              rw [← hg1_eq, hEq, hf2_symm_eq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            have hpow_two : ∀ k : ℕ, (M.rot ^ k) d_uw = d_uw ∨ (M.rot ^ k) d_uw = M.rot d_uw := by
              intro k
              induction k with
              | zero => exact Or.inl rfl
              | succ k ih =>
                rw [pow_succ', Equiv.Perm.mul_apply]
                rcases ih with h | h
                · exact Or.inr (congrArg M.rot h)
                · exact Or.inl (by rw [h, hrot2])
            have hmem2 : ∀ d' : (wheelExtend Q B).Dart, d'.fst = some u →
                d' = d_uw ∨ d' = M.rot d_uw := by
              intro d' hd'
              obtain ⟨k, rfl⟩ := (M.sameCycle_of_fst_eq d_uw d' hd'.symm).exists_nat_pow_eq
              exact hpow_two k
            have hprev_cyc : CyclicAdjacent B u uPrev := by
              refine ⟨⟨(i.1 + B.length - 1) % B.length, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨rfl, ?_⟩⟩
              change B[((i.1 + B.length - 1) % B.length + 1) % B.length]'(Nat.mod_lt _ (by omega)) =
                B[i.1]
              congr 1
              by_cases h0 : i.1 = 0
              · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : B.length - 1 < B.length),
                  show B.length - 1 + 1 = B.length by omega, Nat.mod_self]
              · rw [show i.1 + B.length - 1 = (i.1 - 1) + B.length by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : i.1 - 1 < B.length),
                  show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
            have hnext_cyc : CyclicAdjacent B u uNext := ⟨i, Or.inl ⟨rfl, rfl⟩⟩
            let d_none : (wheelExtend Q B).Dart := ⟨(some u, none), List.getElem_mem i.2⟩
            let d_prev : (wheelExtend Q B).Dart :=
              ⟨(some u, some uPrev), ⟨hu_ne_prev, Or.inr hprev_cyc⟩⟩
            let d_next : (wheelExtend Q B).Dart :=
              ⟨(some u, some uNext), ⟨hu_ne_next, Or.inr hnext_cyc⟩⟩
            have hne_np : d_none ≠ d_prev := fun h ↦ by
              have h2 : (none : Option W) = some uPrev :=
                congrArg (fun d : (wheelExtend Q B).Dart ↦ d.toProd.2) h
              cases h2
            have hne_nn : d_none ≠ d_next := fun h ↦ by
              have h2 : (none : Option W) = some uNext :=
                congrArg (fun d : (wheelExtend Q B).Dart ↦ d.toProd.2) h
              cases h2
            have hne_pn : d_prev ≠ d_next := fun h ↦
              hprev_ne_next (Option.some.inj
                (congrArg (fun d : (wheelExtend Q B).Dart ↦ d.toProd.2) h))
            rcases hmem2 d_none rfl with h1 | h1 <;>
              rcases hmem2 d_prev rfl with h2 | h2 <;>
              rcases hmem2 d_next rfl with h3 | h3
            · exact hne_np (h1.trans h2.symm)
            · exact hne_np (h1.trans h2.symm)
            · exact hne_nn (h1.trans h3.symm)
            · exact hne_pn (h2.trans h3.symm)
            · exact hne_pn (h2.trans h3.symm)
            · exact hne_nn (h1.trans h3.symm)
            · exact hne_np (h1.trans h2.symm)
            · exact hne_np (h1.trans h2.symm)
          have hne_snd : g1.snd ≠ f1.snd := fun h ↦ hg1_ne_f2s (SimpleGraph.Dart.ext _ _ (Prod.ext
            (by change g1.fst = f2.snd; rw [hg1_fst, hf2_snd])
            (by change g1.snd = f2.fst; rw [hf2_fst]; exact h)))
          have hcls : ∀ x : Option W, (wheelExtend Q B).Adj (some u) x →
              (wheelExtend Q B).Adj (some w) x →
              x = some uPrev ∨ x = some uNext := by
            intro x hux hwx
            rcases hu_nbrs_all x hux with rfl | rfl | rfl | rfl
            · exact (hw_notB hwx).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact ((wheelExtend Q B).loopless.irrefl _ hwx).elim
          have hQ_of_w : ∀ y : W, (wheelExtend Q B).Adj (some w) (some y) → Q.Adj w y := by
            intro y hwy
            rcases hwy.2 with hQ | ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact hQ
            · exact (hw_notB (h1 ▸ List.getElem_mem _)).elim
            · exact (hw_notB (h2 ▸ List.getElem_mem _)).elim
          have hf1_u : (wheelExtend Q B).Adj (some u) f1.snd := by
            have := f2.symm.adj; change (wheelExtend Q B).Adj f2.snd f2.fst at this
            rwa [hf2_snd, hf2_fst] at this
          have hf1_w : (wheelExtend Q B).Adj (some w) f1.snd := by
            have := f1.adj; rwa [hf1_fst] at this
          have hg1_u : (wheelExtend Q B).Adj (some u) g1.snd := by
            have := g1.adj; rwa [hg1_fst] at this
          have hg1_w : (wheelExtend Q B).Adj (some w) g1.snd := by
            have := g2.symm.adj; change (wheelExtend Q B).Adj g2.snd g2.fst at this
            rwa [hg2_snd, hg2_fst] at this
          rcases hcls f1.snd hf1_u hf1_w with hf_eq | hf_eq <;>
            rcases hcls g1.snd hg1_u hg1_w with hg_eq | hg_eq
          · exact (hne_snd (hg_eq.trans hf_eq.symm)).elim
          · exact ⟨hQ_of_w uPrev (hf_eq ▸ hf1_w), hQ_of_w uNext (hg_eq ▸ hg1_w)⟩
          · exact ⟨hQ_of_w uPrev (hg_eq ▸ hg1_w), hQ_of_w uNext (hf_eq ▸ hf1_w)⟩
          · exact (hne_snd (hg_eq.trans hf_eq.symm)).elim
        let Q_plus := addEdgeGraph Q uPrev uNext
        have hQ_le_plus : Q ≤ Q_plus := le_addEdgeGraph Q uPrev uNext
        have hmono_plus : hadwiger (blowupGraph Q {v | v ∈ B}) ≤
            hadwiger (blowupGraph Q_plus {v | v ∈ B}) := by
          have hc : (blowupGraph Q {v | v ∈ B}).Copy (blowupGraph Q_plus {v | v ∈ B}) :=
            ⟨⟨id, fun ⟨hne, h⟩ ↦ ⟨hne, h.elim Or.inl (fun hadj ↦ Or.inr (hQ_le_plus hadj))⟩⟩,
              Function.injective_id⟩
          exact hadwiger_mono_isMinor hc.isMinor
        refine hmono_plus.trans ?_
        let S : Set W := {uPrev, uNext} ∪ (NW : Set W)
        let V₁ : Set W := {v : W | v ≠ u}
        let V₂ : Set W := S ∪ {u}
        have hS_clq : Q_plus.IsClique S := by
          intro x hx y hy hxy
          rcases hx with (rfl | rfl) | hxW <;> rcases hy with (rfl | rfl) | hyW
          · exact (hxy rfl).elim
          · exact addEdgeGraph_adj_of_ne Q hprev_ne_next
          · exact hQ_le_plus (hNW_adj_prev_next y hyW).1.symm
          · exact (addEdgeGraph_adj_of_ne Q hprev_ne_next).symm
          · exact (hxy rfl).elim
          · exact hQ_le_plus (hNW_adj_prev_next y hyW).2.symm
          · exact hQ_le_plus (hNW_adj_prev_next x hxW).1
          · exact hQ_le_plus (hNW_adj_prev_next x hxW).2
          · exact hQ_le_plus (hQsr.2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hxW).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hyW).1).2 hxy)
        have hcov : V₁ ∪ V₂ = Set.univ := by
          ext v; by_cases hv : v = u
          · subst hv; simp [V₂]
          · simp [V₁, hv]
        have hint : V₁ ∩ V₂ = S := by
          ext v; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨fun ⟨hne, h⟩ ↦ h.elim id (fun heq ↦ (hne heq).elim), fun hvS ↦ ⟨?_, Or.inl hvS⟩⟩
          rcases hvS with (rfl | rfl) | hvW
          · exact hu_ne_prev.symm
          · exact hu_ne_next.symm
          · intro h; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hvW).1).2
              (h ▸ List.getElem_mem i.2)
        have hedge : ∀ ⦃x y : W⦄, Q_plus.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
          intro x y hxy
          by_cases hxu : x = u
          · subst hxu
            have hyS : y ∈ S := by
              rcases hxy with hQ | ⟨hsym, _⟩
              · by_cases hyB : y ∈ B
                · rcases hu_B_nbrs y hyB hQ with rfl | rfl
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inl (Or.inr rfl)
                · exact Or.inr (Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩, hQ.symm⟩)
              · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (hu_ne_prev h1).elim
                · exact (hu_ne_next h1).elim
            exact Or.inr ⟨Or.inr rfl, Or.inl hyS⟩
          · by_cases hyu : y = u
            · subst hyu
              have hxS : x ∈ S := by
                rcases hxy.symm with hQ | ⟨hsym, _⟩
                · by_cases hxB : x ∈ B
                  · rcases hu_B_nbrs x hxB hQ with rfl | rfl
                    · exact Or.inl (Or.inl rfl)
                    · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, hQ.symm⟩)
                · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact (hu_ne_prev h1).elim
                  · exact (hu_ne_next h1).elim
              exact Or.inr ⟨Or.inl hxS, Or.inr rfl⟩
            · exact Or.inl ⟨hxu, hyu⟩
        -- Bound piece 1 (`V₁`) by IH using `contractBoundaryVertex_isOuterPlaneGraph`!
        let B' : List V₁ := (B.erase u).pmap (fun v hv ↦ ⟨v, hv⟩)
          (fun v hv hvu ↦ by
            rw [hvu] at hv
            have hpos : 0 < (B.erase u).count u := List.count_pos_iff.mpr hv
            rw [List.count_erase_self] at hpos
            have hle1 : B.count u ≤ 1 := List.nodup_iff_count_le_one.mp hnd u
            omega)
        have hB'_mem : ∀ x : V₁, x ∈ B' ↔ x.1 ∈ B := fun x ↦ by
          simp only [B', List.mem_pmap]
          exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ List.mem_of_mem_erase h,
            fun hx ↦ ⟨x.1, (List.mem_erase_of_ne x.2).mpr hx, rfl⟩⟩
        have hpl1 : IsOuterPlaneGraph (Q_plus.induce V₁) B' :=
          contractBoundaryVertex_isOuterPlaneGraph hQsr.1 hB3 i
        have hW1_le : Nat.card {x : V₁ // x ∉ B'} ≤ Nat.card {v : W // v ∉ B} := by
          let inj : {x : V₁ // x ∉ B'} → {v : W // v ∉ B} :=
            fun ⟨x, hx⟩ ↦ ⟨x.1, fun hB ↦ hx ((hB'_mem x).mpr hB)⟩
          exact Nat.card_le_card_of_injective inj fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : {v : W // v ∉ B} ↦ z.1) h))
        have hB'_len : B'.length = B.length - 1 := by
          rw [List.length_pmap, List.length_erase_of_mem (show u ∈ B from List.getElem_mem i.2)]
        have hsr1 : IsSimpleRing (Q_plus.induce V₁) B' :=
          ⟨hpl1, fun x hx y hy hxy ↦ hQ_le_plus (hQsr.2.1
              (fun hB ↦ hx ((hB'_mem x).mpr hB)) (fun hB ↦ hy ((hB'_mem y).mpr hB))
              (Subtype.coe_ne_coe.mpr hxy)),
           hW1_le.trans hQsr.2.2⟩
        have hle1 : hadwiger (blowupGraph (Q_plus.induce V₁) {x : V₁ | x.1 ∈ B}) ≤ 7 := by
          have hOeq : {x : V₁ | x.1 ∈ B} = {x : V₁ | x ∈ B'} := by ext x; exact (hB'_mem x).symm
          rw [hOeq]
          exact ih (B'.length +
            Nat.card {x : V₁ // x ∉ B'}) (by omega) (Q_plus.induce V₁) B' rfl hsr1
        -- Bound piece 2 (`V₂`): at most `3` boundary vertices and `≤ 1` inner vertex.
        have hle2 : hadwiger (blowupGraph (Q_plus.induce V₂) {x : V₂ | x.1 ∈ B}) ≤ 7 := by
          refine (hadwigerNum_le_card _).trans ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_sum]
          have hV2_card : Fintype.card V₂ ≤ 4 := by
            have hsub : (Finset.univ.filter fun v : W ↦ v ∈ V₂) ⊆ {uPrev, uNext, u} ∪ NW := by
              intro v hv
              rcases (Finset.mem_filter.mp hv).2 with ((rfl | rfl) | hvW) | rfl
              · simp
              · simp
              · exact Finset.mem_union_right _ hvW
              · simp
            rw [Fintype.card_subtype]
            calc (Finset.univ.filter fun v : W ↦ v ∈ V₂).card
                ≤ ({uPrev, uNext, u} ∪ NW).card := Finset.card_le_card hsub
              _ ≤ ({uPrev, uNext, u} : Finset W).card + NW.card := Finset.card_union_le _ _
              _ ≤ 3 + 1 := by
                  have h3 : ({uPrev, uNext, u} : Finset W).card ≤ 3 :=
                    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
                  omega
          have hB2_card : Fintype.card {x : V₂ // x ∈ {x : V₂ | x.1 ∈ B}} ≤ 3 := by
            let f : {x : V₂ // x ∈ {x : V₂ | x.1 ∈ B}} → ({uPrev, uNext, u} : Finset W) :=
              fun ⟨⟨v, hv⟩, hvB⟩ ↦
              ⟨v, by
                rcases hv with ((rfl | rfl) | hvW) | rfl
                · simp
                · simp
                · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hvW).1).2 hvB).elim
                · simp⟩
            have hfinj : Function.Injective f := fun a b h ↦
              Subtype.ext (Subtype.ext (congrArg (fun z : ({uPrev, uNext, u} : Finset W) ↦ z.1) h))
            calc Fintype.card {x : V₂ // x ∈ {x : V₂ | x.1 ∈ B}}
                ≤ Fintype.card ({uPrev, uNext, u} : Finset W) :=
                  Fintype.card_le_of_injective f hfinj
              _ = ({uPrev, uNext, u} : Finset W).card := Fintype.card_coe _
              _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          omega
        exact (blowupGraph_hadwigerNum_le_max_of_split hS_clq hcov hint hedge).trans
          (max_le hle1 hle2)
      · -- No type-a and no type-b complications, AND triangulated: invoke `hbase`!
        exact hbase Q B hQ_tri ⟨htypeA, htypeB⟩
    · -- Step 6: `wheelExtend Q B` is `2`-vertex-connected but NOT `3`-vertex-connected!
      -- Extract a `2`-cut `{p, q}` of `wheelExtend Q B`. By `not_twoCut_none`, `p = some u`, `q =
      -- some v`.
      have hcard4 : 4 ≤ Fintype.card (Option W) := by
        have hB_le : B.length ≤ Fintype.card W := by
          rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
        rw [Fintype.card_option]; omega
      have hex_pair : ∃ p q : Option W, ¬ ((wheelExtend Q B).induce ({p,
        q}ᶜ : Set (Option W))).Connected := by
        by_contra hall; push Not at hall
        exact h3 ((isVertexConnected_three_iff_pair _).mpr ⟨hcard4, hall⟩)
      obtain ⟨p, q, hnot_pq⟩ := hex_pair
      have hpq : p ≠ q := by
        rintro rfl
        rw [Set.pair_eq_singleton] at hnot_pq
        exact hnot_pq (((isVertexConnected_two_iff_card _).mp h2).2 p)
      have hp_ne : p ≠ none := by
        rintro rfl
        rcases q with _ | v
        · exact hpq rfl
        · exact hnot_pq (not_twoCut_none hnd hB3 h2 v)
      have hq_ne : q ≠ none := by
        rintro rfl
        rcases p with _ | u
        · exact hpq rfl
        · rw [Set.pair_comm] at hnot_pq
          exact hnot_pq (not_twoCut_none hnd hB3 h2 u)
      rcases p with _ | u; · exact (hp_ne rfl).elim
      rcases q with _ | v; · exact (hq_ne rfl).elim
      have huv : u ≠ v := fun h ↦ hpq (congrArg some h)
      -- Split `{some u, some v}ᶜ` into `K₂` (connected component of `none`) and `A` (the rest,
      -- nonempty!).
      have hnone_mem : (none : Option W) ∈ ({some u, some v}ᶜ : Set (Option W)) := by simp
      let K₂ : Set (Option W) :=
        {x | ∃ hx : x ∈ ({some u, some v}ᶜ : Set (Option W)),
          ((wheelExtend Q B).induce ({some u, some v}ᶜ : Set (Option W))).Reachable
            ⟨none, hnone_mem⟩ ⟨x, hx⟩}
      let A : Set (Option W) := ({some u, some v}ᶜ : Set (Option W)) \ K₂
      have hK₂_ne : K₂.Nonempty := ⟨none, hnone_mem, Reachable.refl _⟩
      have hA_ne : A.Nonempty := by
        by_contra hA_emp
        rw [Set.not_nonempty_iff_eq_empty] at hA_emp
        apply hnot_pq
        have hne : Nonempty ({some u, some v}ᶜ : Set (Option W)) := ⟨⟨none, hnone_mem⟩⟩
        refine ⟨fun x y ↦ ?_⟩
        have hxK : x.1 ∈ K₂ := by
          by_contra hx; exact Set.notMem_empty x.1 (hA_emp ▸ ⟨x.2, hx⟩)
        have hyK : y.1 ∈ K₂ := by
          by_contra hy; exact Set.notMem_empty y.1 (hA_emp ▸ ⟨y.2, hy⟩)
        exact hxK.2.symm.trans hyK.2
      have hno_AK : ∀ ⦃x y : Option W⦄, (wheelExtend Q B).Adj x y → x ∈ A → y ∈ K₂ → False := by
        rintro x y hxy ⟨hx, hnxK⟩ ⟨hy, hry⟩
        exact hnxK ⟨hx, hry.trans (SimpleGraph.Adj.reachable (show
          ((wheelExtend Q B).induce ({some u, some v}ᶜ : Set (Option W))).Adj ⟨y, hy⟩ ⟨x,
            hx⟩ from hxy.symm))⟩
      -- By `isWagnerPlanar_addEdge_twoCut` + edge-maximality, `Q.Adj u v` MUST ALREADY HOLD!
      have huv_adj : Q.Adj u v := by
        by_contra hnadj
        apply hQmax.2 huv hnadj
        rw [isOuterPlaneGraph_iff_wagner]
        refine ⟨hnd, ?_⟩
        rw [← wheelExtend_addEdgeGraph Q B huv]
        exact isWagnerPlanar_addEdge_twoCut hW h2 hpq hA_ne hK₂_ne
          (fun h ↦ h.1 (Or.inl rfl)) (fun h ↦ h.1 (Or.inr rfl))
          (fun h ↦ h.1 (Or.inl rfl)) (fun h ↦ h.1 (Or.inr rfl))
          Set.disjoint_sdiff_left
          (fun z ↦ by
            by_cases hz1 : z = some u
            · exact Or.inl hz1
            · by_cases hz2 : z = some v
              · exact Or.inr (Or.inl hz2)
              · by_cases hzK : z ∈ K₂
                · exact Or.inr (Or.inr (Or.inr hzK))
                · exact Or.inr (Or.inr (Or.inl ⟨by simp [hz1, hz2], hzK⟩)))
          hno_AK
      -- Every `b ∈ B \ {u, v}` is adjacent to `none`, so `some b ∈ K₂`, hence `A ⊆ some '' {w | w ∉
      -- B}`!
      let A_W : Set W := {w : W | some w ∈ A}
      have hAW_notB : ∀ w ∈ A_W, w ∉ B := by
        intro w hw hwB
        have hmem_c : some w ∈ ({some u, some v}ᶜ : Set (Option W)) := hw.1
        have hreach : ((wheelExtend Q B).induce ({some u, some v}ᶜ : Set (Option W))).Reachable
            ⟨none, hnone_mem⟩ ⟨some w, hmem_c⟩ :=
          SimpleGraph.Adj.reachable hwB
        exact hw.2 ⟨hmem_c, hreach⟩
      have hAW_ne : A_W.Nonempty := by
        obtain ⟨x, hx⟩ := hA_ne
        rcases x with _ | w
        · exact (hx.2 ⟨hnone_mem, Reachable.refl _⟩).elim
        · exact ⟨w, hx⟩
      -- Split `Q` along clique `{u, v}` into `V₁ = A_W ∪ {u, v}` (blowup has `≤ |W| + 4 ≤ 7`
      -- vertices!)
      -- and `V₂ = A_Wᶜ` (simple ring with outer face `B` and STRICTLY FEWER inner vertices!)!
      let S : Set W := {u, v}
      let V₁ : Set W := A_W ∪ S
      let V₂ : Set W := A_Wᶜ
      have hS_clq : Q.IsClique S := by
        rintro x (rfl | rfl) y (rfl | rfl) hne
        · exact (hne rfl).elim
        · exact huv_adj
        · exact huv_adj.symm
        · exact (hne rfl).elim
      have hcov : V₁ ∪ V₂ = Set.univ := by
        ext w; by_cases hw : w ∈ A_W
        · exact iff_of_true (Or.inl (Or.inl hw)) trivial
        · exact iff_of_true (Or.inr hw) trivial
      have hint : V₁ ∩ V₂ = S := by
        ext w; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        constructor
        · rintro ⟨hwA | hwS, hnwA⟩
          · exact (hnwA hwA).elim
          · exact hwS
        · intro hwS
          refine ⟨Or.inr hwS, fun hwA ↦ ?_⟩
          rcases hwS with rfl | rfl
          · exact hwA.1 (Or.inl rfl)
          · exact hwA.1 (Or.inr rfl)
      have hedge : ∀ ⦃x y : W⦄, Q.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
        intro x y hxy
        by_cases hx : x ∈ A_W
        · by_cases hy : y ∈ V₁
          · exact Or.inl ⟨Or.inl hx, hy⟩
          · exfalso
            have hy_notS : some y ∈ ({some u, some v}ᶜ : Set (Option W)) := by
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Option.some.injEq]
              rintro (rfl | rfl)
              · exact hy (Or.inr (Or.inl rfl))
              · exact hy (Or.inr (Or.inr rfl))
            have hy_notA : some y ∉ A := fun h ↦ hy (Or.inl h)
            have hyK : some y ∈ K₂ := by
              by_contra hnyK; exact hy_notA ⟨hy_notS, hnyK⟩
            exact hno_AK
              (show (wheelExtend Q B).Adj (some x) (some y) from ⟨Q.ne_of_adj hxy, Or.inl hxy⟩)
              hx hyK
        · by_cases hy : y ∈ A_W
          · by_cases hx1 : x ∈ V₁
            · exact Or.inl ⟨hx1, Or.inl hy⟩
            · exfalso
              have hx_notS : some x ∈ ({some u, some v}ᶜ : Set (Option W)) := by
                simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Option.some.injEq]
                rintro (rfl | rfl)
                · exact hx1 (Or.inr (Or.inl rfl))
                · exact hx1 (Or.inr (Or.inr rfl))
              have hx_notA : some x ∉ A := fun h ↦ hx1 (Or.inl h)
              have hxK : some x ∈ K₂ := by
                by_contra hnxK; exact hx_notA ⟨hx_notS, hnxK⟩
              exact hno_AK
                (show (wheelExtend Q B).Adj (some y) (some x) from
                  ⟨Q.ne_of_adj hxy.symm, Or.inl hxy.symm⟩)
                hy hxK
          · exact Or.inr ⟨hx, hy⟩
      -- Piece 1 (`V₁ = A_W ∪ {u, v}`): `|V₁ \ B| ≤ |W| ≤ 3` and `|V₁ ∩ B| ≤ 2`, so `|BlowupVert| ≤
      -- 7`!
      have hle1 : hadwiger (blowupGraph (Q.induce V₁) {x : V₁ | x.1 ∈ B}) ≤ 7 := by
        refine (hadwigerNum_le_card _).trans ?_
        let _ : Fintype V₁ := Fintype.ofFinite V₁
        let _ : Fintype {x : V₁ // x ∈ {x : V₁ | x.1 ∈ B}} := Fintype.ofFinite _
        let _ : Fintype {x : V₁ // x ∉ {x : V₁ | x.1 ∈ B}} := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sum]
        have hB1 : Fintype.card {x : V₁ // x ∈ {x : V₁ | x.1 ∈ B}} ≤ 2 := by
          let f : {x : V₁ // x ∈ {x : V₁ | x.1 ∈ B}} → ({u, v} : Finset W) :=
            fun ⟨⟨w, hw⟩, hwB⟩ ↦
            ⟨w, by
              rcases hw with hwA | (rfl | rfl)
              · exact (hAW_notB w hwA hwB).elim
              · simp
              · simp⟩
          calc Fintype.card {x : V₁ // x ∈ {x : V₁ | x.1 ∈ B}}
              ≤ Fintype.card ({u, v} : Finset W) :=
                Fintype.card_le_of_injective f fun a b h ↦
                  Subtype.ext (Subtype.ext (congrArg (fun z : ({u, v} : Finset W) ↦ z.1) h))
            _ = ({u, v} : Finset W).card := Fintype.card_coe _
            _ ≤ 2 := Finset.card_le_two
        have hW1 : Fintype.card {x : V₁ // x ∉ {x : V₁ | x.1 ∈ B}} ≤ 3 := by
          let g : {x : V₁ // x ∉ {x : V₁ | x.1 ∈ B}} → {w : W // w ∉ B} := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
          have hle := Fintype.card_le_of_injective g fun a b h ↦
            Subtype.ext (Subtype.ext (congrArg (fun z : {w : W // w ∉ B} ↦ z.1) h))
          rw [← Nat.card_eq_fintype_card (α := {w : W // w ∉ B})] at hle
          exact hle.trans hQsr.2.2
        have htot : Fintype.card V₁ =
          Fintype.card {x : V₁ // x ∈ {x : V₁ | x.1 ∈ B}} +
            Fintype.card {x : V₁ // x ∉ {x : V₁ | x.1 ∈ B}} := by
          have := Fintype.card_subtype_compl (fun x : V₁ ↦ x ∈ {x : V₁ | x.1 ∈ B})
          have hle := Fintype.card_subtype_le (fun x : V₁ ↦ x ∈ {x : V₁ | x.1 ∈ B})
          omega
        omega
      -- Piece 2 (`V₂ = A_Wᶜ`): simple ring with same outer face `B` and strictly fewer inner verts.
      have hB_in_V2 : ∀ b ∈ B, b ∈ V₂ := fun b hb hbA ↦ hAW_notB b hbA hb
      let B₂ : List V₂ := B.pmap (fun b hb ↦ ⟨b, hb⟩) hB_in_V2
      have hB₂_nd : B₂.Nodup := hnd.pmap fun _ _ _ _ h ↦ congrArg Subtype.val h
      have hB₂_len : B₂.length = B.length := List.length_pmap
      have hB₂_mem : ∀ x : V₂, x ∈ B₂ ↔ x.1 ∈ B := fun x ↦ by
        simp only [B₂, List.mem_pmap]
        exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨x.1, h, rfl⟩⟩
      have hpl2 : IsOuterPlaneGraph (Q.induce V₂) B₂ := by
        have hM_sub : IsMinorModel (Q.induce V₂) Q (fun x : V₂ ↦ {x.1}) :=
          ⟨fun x ↦ ⟨x.1, rfl⟩,
           fun x ↦ ⟨fun ⟨u, h1⟩ ⟨v, h2⟩ ↦ by cases h1; cases h2; exact Reachable.refl _⟩,
           fun x y hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy),
           fun x y hxy ↦ ⟨x.1, rfl, y.1, rfl, hxy⟩⟩
        refine hQsr.1.of_boundary_minor hB₂_nd (fun x : V₂ ↦ {x.1}) hM_sub
          (Fin.cast hB₂_len) (fun _ _ h ↦ h) ?_ ?_
        · intro k; simp [B₂]
        · intro x j hmem
          have hxj : B[j.1] = x.1 := Set.mem_singleton_iff.mp hmem
          refine ⟨Fin.cast hB₂_len.symm j, by simp, ?_⟩
          apply Subtype.ext; simp [B₂, hxj.symm]
      have hW2_lt : Nat.card {x : V₂ // x ∉ B₂} < Nat.card {w : W // w ∉ B} := by
        obtain ⟨w₀, hw₀⟩ := hAW_ne
        let f : {x : V₂ // x ∉ B₂} → {w : W // w ∉ B} :=
          fun ⟨x, hx⟩ ↦ ⟨x.1, fun hB ↦ hx ((hB₂_mem x).mpr hB)⟩
        have hfinj : Function.Injective f := fun a b h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : {w : W // w ∉ B} ↦ z.1) h))
        have hw₀_not : ⟨w₀, hAW_notB w₀ hw₀⟩ ∉ Set.range f := by
          rintro ⟨⟨⟨x, hxV2⟩, _⟩, heq⟩
          have hx_eq : x = w₀ := congrArg (fun z : {w : W // w ∉ B} ↦ z.1) heq
          exact hxV2 (hx_eq ▸ hw₀)
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hsub : (Finset.univ.image f) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun hEq ↦ hw₀_not ?_⟩
          have : ⟨w₀, hAW_notB w₀ hw₀⟩ ∈ Finset.univ.image f := hEq.symm ▸ Finset.mem_univ _
          rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
          exact ⟨a, ha⟩
        calc Fintype.card {x : V₂ // x ∉ B₂}
            = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
          _ < (Finset.univ : Finset {w : W // w ∉ B}).card := Finset.card_lt_card hsub
          _ = Fintype.card {w : W // w ∉ B} := Finset.card_univ
      have hsr2 : IsSimpleRing (Q.induce V₂) B₂ :=
        ⟨hpl2, fun x hx y hy hxy ↦ hQsr.2.1
            (fun hB ↦ hx ((hB₂_mem x).mpr hB)) (fun hB ↦ hy ((hB₂_mem y).mpr hB))
            (Subtype.coe_ne_coe.mpr hxy),
         (le_of_lt hW2_lt).trans hQsr.2.2⟩
      have hle2 : hadwiger (blowupGraph (Q.induce V₂) {x : V₂ | x.1 ∈ B}) ≤ 7 := by
        have hOeq : {x : V₂ | x.1 ∈ B} = {x : V₂ | x ∈ B₂} := by ext x; exact (hB₂_mem x).symm
        rw [hOeq]
        exact ih (B₂.length + Nat.card {x : V₂ // x ∉ B₂}) (by omega) (Q.induce V₂) B₂ rfl hsr2
      exact (blowupGraph_hadwigerNum_le_max_of_split hS_clq hcov hint hedge).trans
        (max_le hle1 hle2)

/-! ### 4. Main Structural Theorem: Every Ring Blowup Excludes $K_8$ as a Minor -/

/-- Every finite simple ring blowup has Hadwiger number at most `7`. -/
theorem simpleRingBlowup_hadwigerNum_le_seven {V : Type u} [Finite V]
    (Q : SimpleGraph V) (hQ : IsSimpleRingBlowup Q) :
    hadwiger Q ≤ 7 :=
  lemma_reduceComplication (fun Z_hat B htri hcf ↦ lemma_complicationFree Z_hat B htri hcf) Q hQ

/-- **Main Structural Bound of Section 4**: every finite ring blowup `G` has Hadwiger number at
most `7` (`η(G) ≤ 7`). -/
theorem ringBlowup_hadwigerNum_le_seven {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : IsRingBlowup G) :
    hadwiger G ≤ 7 := by
  obtain ⟨W, hfin, Q, hQsr, hle⟩ := lemma_makeSimple G hG
  exact hle.trans (simpleRingBlowup_hadwigerNum_le_seven Q hQsr)

/-- Every finite ring blowup is $K_8$-minor-free. -/
theorem ringBlowup_not_isMinor_K8 {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : IsRingBlowup G) :
    ¬ IsMinor (completeGraph (Fin 8)) G :=
  (hadwigerNum_le_seven_iff_not_isMinor_K8 G).mp (ringBlowup_hadwigerNum_le_seven G hG)

end LemmaFifteen

end Papers.arxiv_2108_12879
