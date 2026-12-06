module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsWalls
public import Papers.arxiv_2112_07524.Blocks

import Mathlib.Tactic.FinCases

/-!
# Section 5: Disproof of Literal `tilde(φ_3)` and Claims 1–3

This module proves the first half of Theorem 7 (`arXiv:2112.07524`, Section 5):

1. **Case-1 source note witness (`not_weakTopMinor_tildeFanLiteral_three_four`)**: the literal
   L1516 definition `tildeFanLiteral k` fails monotonicity at `k = 3`, because subdividing edges
   between degree-3 vertices of `φ_3` also subdivides the central spoke `(0, 2)`, making
   `¬ WeakTopMinor (tildeFanLiteral 3) (tildeFanLiteral 4)`. (For `k ≥ 4`, `tildeFan k =
   tildeFanLiteral k`.)
2. **Claim 1 (`claim1_etwUnivObs_monotone`)**: each of the five families in `etwUnivObs` is
   `≤_wtp`-monotone.
3. **Claim 2 (`claim2_etwUnivObs_antichain`)**: `etwUnivObs` is a `≤_wtp`-antichain of five
   pairwise incomparable monotone families.
4. **Claim 3 (`claim3_etw_lower_bound`, `familyParam_etwUnivObs_le_etw_sq`)**: every obstruction
   `etwUnivObs j i` satisfies `3 + i ≤ etw (etwUnivObs j i) ^ 2`, hence
   `p_{≤_wtp, A}(G) ≤ etw(G)^2`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Exact `WeakContractStar` Invariants and Case-1 Disproof of `tildeFanLiteral` -/

section DisproofLiteralTildeFan

/-- Under `WeakContractStar A B`, the number of vertices of edge-degree `≥ d` (for `d ≥ 3`) is
strictly preserved (exact equality). -/
private theorem weakContractStar_count_edeg_ge_eq {A B : FinMultigraph} {d : ℕ} (hd : 3 ≤ d)
    (hs : WeakContractStar A B) :
    {v : Fin A.n | d ≤ edeg A.graph v}.ncard = {v : Fin B.n | d ≤ edeg B.graph v}.ncard := by
  have hstep : ∀ {X Y : FinMultigraph}, WeakContractStep X Y →
      {v : Fin X.n | d ≤ edeg X.graph v}.ncard = {v : Fin Y.n | d ≤ edeg Y.graph v}.ncard := by
    intro X Y hst
    rcases weakContractStep_iff.mp hst with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoY⟩⟩
    obtain ⟨hdeg_qx, _, hdeg_e, _⟩ := contractEdge_deg22_degrees hlink hvx hex hvy hey
    let q : Fin X.n → Quotient (X.graph.contractSetoid e₀) := Quotient.mk _
    have hqx : q y = q x := Quotient.sound ((Multigraph.contractSetoid_rel X.graph e₀).mpr
      (Or.inr (by rw [hlink.ends_eq, Sym2.eq_swap])))
    change edeg (X.graph.contractEdge e₀) (q x) = 2 at hdeg_qx
    have hY_eq : {v : Fin Y.n | d ≤ edeg Y.graph v}.ncard =
        {c : Quotient (X.graph.contractSetoid e₀) |
          d ≤ edeg (X.graph.contractEdge e₀) c}.ncard := by
      have himg : {v : Fin Y.n | d ≤ edeg Y.graph v} =
          isoY.vertexEquiv '' {c | d ≤ edeg (X.graph.contractEdge e₀) c} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hv; refine ⟨isoY.vertexEquiv.symm v, ?_, isoY.vertexEquiv.apply_symm_apply v⟩
          have := iso_edeg_eq isoY (isoY.vertexEquiv.symm v)
          rw [Equiv.apply_symm_apply] at this; omega
        · rintro ⟨c, hc, rfl⟩; rw [iso_edeg_eq isoY c]; exact hc
      rw [himg, Set.ncard_image_of_injective _ isoY.vertexEquiv.injective]
    rw [hY_eq]
    have himg : {c | d ≤ edeg (X.graph.contractEdge e₀) c} =
        q '' {v : Fin X.n | d ≤ edeg X.graph v} := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hc
        obtain ⟨u, rfl⟩ := Quotient.exists_rep c
        have hux : u ≠ x := fun h ↦ by rw [h] at hc; change d ≤ edeg _ (q x) at hc; omega
        have huy : u ≠ y := fun h ↦ by
          rw [h] at hc; change d ≤ edeg _ (q y) at hc; rw [hqx] at hc; omega
        have heq : edeg (X.graph.contractEdge e₀) (q u) = edeg X.graph u := hdeg_e u hux huy
        exact ⟨u, by change d ≤ edeg _ (q u) at hc; omega, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hux : u ≠ x := fun h ↦ by rw [h] at hu; omega
        have huy : u ≠ y := fun h ↦ by rw [h] at hu; omega
        have heq : edeg (X.graph.contractEdge e₀) (q u) = edeg X.graph u := hdeg_e u hux huy
        change d ≤ edeg (X.graph.contractEdge e₀) (q u); omega
    have hinj : Set.InjOn q {v : Fin X.n | d ≤ edeg X.graph v} := by
      intro a ha b _ hab
      change d ≤ edeg X.graph a at ha
      have hax : a ≠ x := fun h ↦ by rw [h] at ha; omega
      have hay : a ≠ y := fun h ↦ by rw [h] at ha; omega
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hab
      rcases hab with rfl | hpair
      · rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hax h1.symm).elim
        · exact (hay h2.symm).elim
    rw [himg]
    exact le_antisymm
      (Set.ncard_le_ncard_of_injOn q (fun _ h ↦ Set.mem_image_of_mem q h) hinj (Set.toFinite _))
      (Set.ncard_image_le (Set.toFinite _))
  induction hs with
  | @of_iso X Y e =>
    have himg : {v : Fin Y.n | d ≤ edeg Y.graph v} =
        e.vertexEquiv '' {v : Fin X.n | d ≤ edeg X.graph v} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hv; refine ⟨e.vertexEquiv.symm v, ?_, e.vertexEquiv.apply_symm_apply v⟩
        have := iso_edeg_eq e (e.vertexEquiv.symm v); rw [Equiv.apply_symm_apply] at this; omega
      · rintro ⟨u, hu, rfl⟩; rw [iso_edeg_eq e u]; exact hu
    rw [himg, Set.ncard_image_of_injective _ e.vertexEquiv.injective]
  | step hst _ ih => exact (hstep hst).trans ih

/-- Under `WeakContractStar A B`, absence of degree-1 vertices lifts backwards from `B` to `A`. -/
private theorem weakContractStar_forall_edeg_ne_one {A B : FinMultigraph}
    (hs : WeakContractStar A B) (hB : ∀ v : Fin B.n, edeg B.graph v ≠ 1) :
    ∀ v : Fin A.n, edeg A.graph v ≠ 1 := by
  have hstep : ∀ {X Y : FinMultigraph}, WeakContractStep X Y →
      (∀ v : Fin Y.n, edeg Y.graph v ≠ 1) → ∀ v : Fin X.n, edeg X.graph v ≠ 1 := by
    intro X Y hst hY u hu1
    rcases weakContractStep_iff.mp hst with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoY⟩⟩
    obtain ⟨_, _, hdeg_e, _⟩ := contractEdge_deg22_degrees hlink hvx hex hvy hey
    have hux : u ≠ x := fun h ↦ by rw [h] at hu1; omega
    have huy : u ≠ y := fun h ↦ by rw [h] at hu1; omega
    have h1 := hY (isoY.vertexEquiv (Quotient.mk _ u))
    rw [iso_edeg_eq isoY] at h1
    have h2 := hdeg_e u hux huy
    omega
  induction hs with
  | @of_iso X Y e =>
    intro u hu1
    have h1 := hB (e.vertexEquiv u)
    rw [iso_edeg_eq e u] at h1
    exact h1 hu1
  | step hst _ ih => exact hstep hst (ih hB)

/-- Under `WeakContractStar A B`, absence of adjacent vertices of edge-degree `≥ 3` lifts
backwards from `B` to `A`. -/
private theorem weakContractStar_no_adj_edeg_ge_three_rev {A B : FinMultigraph}
    (hs : WeakContractStar A B)
    (hB : ∀ u v : Fin B.n, B.graph.Adj u v → 3 ≤ edeg B.graph u → 3 ≤ edeg B.graph v → False) :
    ∀ u v : Fin A.n, A.graph.Adj u v → 3 ≤ edeg A.graph u → 3 ≤ edeg A.graph v → False := by
  have hstep : ∀ {X Y : FinMultigraph}, WeakContractStep X Y →
      (∀ u v : Fin Y.n, Y.graph.Adj u v → 3 ≤ edeg Y.graph u → 3 ≤ edeg Y.graph v → False) →
      ∀ u v : Fin X.n, X.graph.Adj u v → 3 ≤ edeg X.graph u → 3 ≤ edeg X.graph v → False := by
    intro X Y hst hY u v huv hu hv
    rcases weakContractStep_iff.mp hst with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨isoY⟩⟩
    obtain ⟨_, _, hdeg_e, _⟩ := contractEdge_deg22_degrees hlink hvx hex hvy hey
    let q : Fin X.n → Quotient (X.graph.contractSetoid e₀) := Quotient.mk _
    have hux : u ≠ x := fun h ↦ by rw [h] at hu; omega
    have huy : u ≠ y := fun h ↦ by rw [h] at hu; omega
    have hvx_ne : v ≠ x := fun h ↦ by rw [h] at hv; omega
    have hvy_ne : v ≠ y := fun h ↦ by rw [h] at hv; omega
    rcases (X.graph.adj_iff).mp huv with ⟨hne, e, he⟩
    have he_ne : e ≠ e₀ := fun h ↦ by
      rw [h, hlink.ends_eq] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hux h1.symm
      · exact huy h2.symm
    have hqu_ne : q u ≠ q v := fun h ↦ by
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at h
      rcases h with rfl | hpair
      · exact hne rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hux h1.symm
        · exact huy h2.symm
    have hadj_c : (X.graph.contractEdge e₀).Adj (q u) (q v) := by
      refine ((X.graph.contractEdge e₀).adj_iff).mpr ⟨hqu_ne, ⟨e, he_ne⟩, ?_⟩
      rw [Multigraph.contractEdge_ends, he]; rfl
    have hadj_Y : Y.graph.Adj (isoY.vertexEquiv (q u)) (isoY.vertexEquiv (q v)) := by
      have h3 := (isoToSimpleGraph isoY).map_rel_iff.mpr
        ((Multigraph.toSimpleGraph_adj _).mpr hadj_c)
      rw [isoToSimpleGraph_apply, isoToSimpleGraph_apply] at h3
      exact (Multigraph.toSimpleGraph_adj _).mp h3
    have hdu : 3 ≤ edeg Y.graph (isoY.vertexEquiv (q u)) := by
      rw [iso_edeg_eq isoY]
      have h1 : edeg (X.graph.contractEdge e₀) (q u) = edeg X.graph u := hdeg_e u hux huy
      omega
    have hdv : 3 ≤ edeg Y.graph (isoY.vertexEquiv (q v)) := by
      rw [iso_edeg_eq isoY]
      have h1 : edeg (X.graph.contractEdge e₀) (q v) = edeg X.graph v := hdeg_e v hvx_ne hvy_ne
      omega
    exact hY _ _ hadj_Y hdu hdv
  induction hs with
  | @of_iso X Y e =>
    intro u v huv hu hv
    have hadj_Y : Y.graph.Adj (e.vertexEquiv u) (e.vertexEquiv v) := by
      have h3 := (isoToSimpleGraph e).map_rel_iff.mpr ((Multigraph.toSimpleGraph_adj _).mpr huv)
      rw [isoToSimpleGraph_apply, isoToSimpleGraph_apply] at h3
      exact (Multigraph.toSimpleGraph_adj _).mp h3
    exact hB _ _ hadj_Y (by rw [iso_edeg_eq e u]; exact hu) (by rw [iso_edeg_eq e v]; exact hv)
  | step hst _ ih => exact hstep hst (ih hB)

/-- Surjectivity of an injective multigraph homomorphism onto incident edges at any vertex where
edge-degree is saturated. -/
private lemma hom_inc_surj_of_edeg_eq {S G : FinMultigraph} (f : Multigraph.Hom S.graph G.graph)
    (hfE : Function.Injective f.toEdge) {u : Fin S.n}
    (heq : edeg S.graph u = edeg G.graph (f.toVertex u)) {eG : Fin G.m}
    (hinc : G.graph.Inc eG (f.toVertex u)) :
    ∃ eS : Fin S.m, S.graph.Inc eS u ∧ f.toEdge eS = eG := by
  classical
  let A : Finset (Fin G.m) := (Finset.univ.filter fun eS : Fin S.m ↦ S.graph.Inc eS u).image
    f.toEdge
  let B : Finset (Fin G.m) := Finset.univ.filter fun e : Fin G.m ↦ G.graph.Inc e (f.toVertex u)
  have hsub : A ⊆ B := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨eS, heS, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_inc (Finset.mem_filter.mp heS).2⟩
  have hcardA : A.card = edeg S.graph u := by
    rw [Finset.card_image_of_injective _ hfE, edeg_eq, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [Multigraph.inc_iff]
  have hcardB : B.card = edeg G.graph (f.toVertex u) := by
    rw [edeg_eq, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [B, Multigraph.inc_iff]
  have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  have heA : eG ∈ A := hAB ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
  rcases Finset.mem_image.mp heA with ⟨eS, heS, hf⟩
  exact ⟨eS, (Finset.mem_filter.mp heS).2, hf⟩

/-- **Case-1 source note disproof** (`arXiv:2112.07524`, Section 5, L1516): under the literal prose
rule defining `tildeFanLiteral k` (subdivide every edge between two degree-`3` vertices of `φ_k`),
`tildeFanLiteral 3` is NOT a weak topological minor of `tildeFanLiteral 4`, breaking Claim 1 at
`i = 0`. (For all `k ≥ 4`, `tildeFan k = tildeFanLiteral k`.) -/
theorem not_weakTopMinor_tildeFanLiteral_three_four :
    ¬ WeakTopMinor (tildeFanLiteral 3) (tildeFanLiteral 4) := by
  classical
  intro hwtp
  rw [← tildeFan_eq_tildeFanLiteral (by omega : 4 ≤ 4)] at hwtp
  -- Properties of `H := tildeFanLiteral 3`:
  let S3 : Finset (Fin (fanGraph 3).m) :=
    Finset.univ.filter fun e : Fin (fanGraph 3).m ↦
      ∀ v ∈ (fanGraph 3).graph.ends e, vdeg (fanGraph 3).graph v = 3
  let H := tildeFanLiteral 3
  have hn3 : (fanGraph 3).n = 4 := rfl
  have hm3 : (fanGraph 3).m = 5 := rfl
  have hHn : H.n = 4 + S3.card := rfl
  have hHm : H.m = 5 + S3.card := rfl
  have hH_edeg : ∀ v : Fin H.n,
      edeg H.graph v = if v.1 = 0 ∨ v.1 = 2 then 3 else 2 := by
    intro v
    by_cases hv : v.1 < (fanGraph 3).n
    · have h1 := edeg_subdivideEdges_orig (fanGraph 3) S3 ⟨v.1, hv⟩
      have h2 : edeg H.graph v = edeg (fanGraph 3).graph ⟨v.1, hv⟩ := by
        change edeg (subdivideEdges (fanGraph 3) S3).graph
          (⟨v.1, v.isLt⟩ : Fin ((fanGraph 3).n + S3.card)) = _
        exact (congrArg (edeg (subdivideEdges (fanGraph 3) S3).graph) (Fin.ext rfl)).trans h1
      rw [h2, edeg_fanGraph (by omega)]
      dsimp only; split_ifs <;> omega
    · have h1 := edeg_subdivideEdges_new (fanGraph 3) S3 ⟨v.1 - (fanGraph 3).n, by
        have := v.isLt; omega⟩
      have h2 : edeg H.graph v = 2 := by
        change edeg (subdivideEdges (fanGraph 3) S3).graph
          (⟨v.1, v.isLt⟩ : Fin ((fanGraph 3).n + S3.card)) = 2
        exact (congrArg (edeg (subdivideEdges (fanGraph 3) S3).graph)
          (Fin.ext (by dsimp only; omega))).trans h1
      rw [h2]
      have hnot : ¬ (v.1 = 0 ∨ v.1 = 2) := by omega
      simp [hnot]
  have hH_ne1 : ∀ v : Fin H.n, edeg H.graph v ≠ 1 := fun v ↦ by
    rw [hH_edeg v]; split_ifs <;> omega
  have hH_cnt3 : {v : Fin H.n | 3 ≤ edeg H.graph v}.ncard = 2 := by
    let v0 : Fin H.n := ⟨0, by omega⟩
    let v2 : Fin H.n := ⟨2, by omega⟩
    have hv02 : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega
    have hset : {v : Fin H.n | 3 ≤ edeg H.graph v} = {v0, v2} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hH_edeg v]
      constructor
      · intro h; split_ifs at h with hor
        · rcases hor with h0 | h2
          · left; exact Fin.ext h0
          · right; exact Fin.ext h2
        · omega
      · rintro (rfl | rfl) <;> simp [v0, v2]
    rw [hset, Set.ncard_pair hv02]
  have hH_noadj : ∀ u v : Fin H.n, H.graph.Adj u v →
      3 ≤ edeg H.graph u → 3 ≤ edeg H.graph v → False := by
    intro u v huv hu hv
    rw [hH_edeg u] at hu; rw [hH_edeg v] at hv
    have hu02 : u.1 = 0 ∨ u.1 = 2 := by
      by_contra hnot; simp only [hnot, ↓reduceIte] at hu; omega
    have hv02 : v.1 = 0 ∨ v.1 = 2 := by
      by_contra hnot; simp only [hnot, ↓reduceIte] at hv; omega
    rcases (H.graph.adj_iff).mp huv with ⟨hne, e, he⟩
    have huv_ne : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
    have h02 : (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) := by omega
    have heLt : e.1 < 5 + S3.card := by have := e.isLt; omega
    have huLt : u.1 < 4 + S3.card := by omega
    have hvLt : v.1 < 4 + S3.card := by omega
    change subdivideEdgesEnds (fanGraph 3) S3 ⟨e.1, heLt⟩ =
      s(⟨u.1, huLt⟩, ⟨v.1, hvLt⟩) at he
    rw [subdivideEdgesEnds_eq] at he
    by_cases hlt : e.1 < (fanGraph 3).m
    · simp only [hlt, ↓reduceDIte] at he
      by_cases heS : (⟨e.1, hlt⟩ : Fin (fanGraph 3).m) ∈ S3
      · simp only [heS, ↓reduceDIte, Sym2.eq_iff] at he
        rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hv := congrArg Fin.val h2; change (fanGraph 3).n + _ = v.1 at hv; omega
        · have hv := congrArg Fin.val h2; change (fanGraph 3).n + _ = u.1 at hv; omega
      · simp only [heS, ↓reduceDIte] at he
        have he_ends : (fanGraph 3).graph.ends ⟨e.1, hlt⟩ =
            s((⟨0, by omega⟩ : Fin (fanGraph 3).n), ⟨2, by omega⟩) := by
          have hlink := edgeEnd_isLink (fanGraph 3) ⟨e.1, hlt⟩
          rw [hlink.ends_eq]
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            rcases h02 with ⟨hu0, hv2'⟩ | ⟨hu2, hv0⟩
            · exact congrArg₂ (fun x y ↦ s(x, y))
                (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
            · rw [Sym2.eq_swap]
              exact congrArg₂ (fun x y ↦ s(x, y))
                (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            rcases h02 with ⟨hu0, hv2'⟩ | ⟨hu2, hv0⟩
            · rw [Sym2.eq_swap]
              exact congrArg₂ (fun x y ↦ s(x, y))
                (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
            · exact congrArg₂ (fun x y ↦ s(x, y))
                (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        apply heS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
        rw [he_ends, Sym2.mem_iff] at hw
        rw [(isSimpleMultigraph_fanGraph 3).vdeg_eq_edeg w, edeg_fanGraph (by omega)]
        rcases hw with rfl | rfl <;> dsimp only <;> simp
    · simp only [hlt, ↓reduceDIte, Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val h1; change (fanGraph 3).n + _ = u.1 at hv; omega
      · have hv := congrArg Fin.val h1; change (fanGraph 3).n + _ = v.1 at hv; omega
  -- Now unpack `WeakTopMinor H (tildeFan 4)` as `S ⊆ G := tildeFan 4` with `WeakContractStar S H`.
  let G := tildeFan 4
  have hn4 : (fanGraph 4).n = 5 := rfl
  have hm4 : (fanGraph 4).m = 7 := rfl
  have hGn : G.n = 5 + (fanInteriorPathEdges 4).card := rfl
  have hGm : G.m = 7 + (fanInteriorPathEdges 4).card := rfl
  have hG_edeg : ∀ v : Fin G.n,
      edeg G.graph v = if v.1 = 0 then 4 else if v.1 = 2 ∨ v.1 = 3 then 3 else 2 := by
    intro v
    by_cases hv : v.1 < (fanGraph 4).n
    · have h1 := edeg_subdivideEdges_orig (fanGraph 4) (fanInteriorPathEdges 4) ⟨v.1, hv⟩
      have h2 : edeg G.graph v = edeg (fanGraph 4).graph ⟨v.1, hv⟩ := by
        change edeg (subdivideEdges (fanGraph 4) (fanInteriorPathEdges 4)).graph
          (⟨v.1, v.isLt⟩ : Fin ((fanGraph 4).n + (fanInteriorPathEdges 4).card)) = _
        exact (congrArg (edeg (subdivideEdges (fanGraph 4) (fanInteriorPathEdges 4)).graph)
          (Fin.ext rfl)).trans h1
      rw [h2, edeg_fanGraph (by omega)]
      dsimp only; split_ifs <;> omega
    · have h1 := edeg_subdivideEdges_new (fanGraph 4) (fanInteriorPathEdges 4)
        ⟨v.1 - (fanGraph 4).n, by have := v.isLt; omega⟩
      have h2 : edeg G.graph v = 2 := by
        change edeg (subdivideEdges (fanGraph 4) (fanInteriorPathEdges 4)).graph
          (⟨v.1, v.isLt⟩ : Fin ((fanGraph 4).n + (fanInteriorPathEdges 4).card)) = 2
        exact (congrArg (edeg (subdivideEdges (fanGraph 4) (fanInteriorPathEdges 4)).graph)
          (Fin.ext (by dsimp only; omega))).trans h1
      rw [h2]
      have hnot0 : v.1 ≠ 0 := by omega
      have hnot23 : ¬ (v.1 = 2 ∨ v.1 = 3) := by omega
      simp [hnot0, hnot23]
  have hG_unsub : ∀ (k : ℕ) (hk : k < 7) (hne5 : k ≠ 5),
      G.graph.ends ⟨k, by omega⟩ =
        Sym2.map (fun v : Fin (fanGraph 4).n ↦ (⟨v.1, by have := v.isLt; omega⟩ : Fin G.n))
          ((fanGraph 4).graph.ends ⟨k, hk⟩) := by
    intro k hk hne5
    have hnot : (⟨k, hk⟩ : Fin (fanGraph 4).m) ∉ fanInteriorPathEdges 4 := by
      rw [mem_fanInteriorPathEdges_iff]; dsimp only; omega
    change subdivideEdgesEnds (fanGraph 4) (fanInteriorPathEdges 4) ⟨k, by omega⟩ = _
    rw [subdivideEdgesEnds_eq]
    have hk' : k < (fanGraph 4).m := hk
    simp only [hk', ↓reduceDIte]
    have hnot' : (⟨k, hk'⟩ : Fin (fanGraph 4).m) ∉ fanInteriorPathEdges 4 := hnot
    simp only [hnot', ↓reduceDIte]
    rw [(edgeEnd_isLink (fanGraph 4) ⟨k, hk⟩).ends_eq, Sym2.map_mk]
    exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext rfl)
  have hG_e0 : G.graph.ends ⟨0, by omega⟩ = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
    rw [hG_unsub 0 (by omega) (by omega)]; rfl
  have hG_e1 : G.graph.ends ⟨1, by omega⟩ = s(⟨0, by omega⟩, ⟨2, by omega⟩) := by
    rw [hG_unsub 1 (by omega) (by omega)]; rfl
  have hG_e2 : G.graph.ends ⟨2, by omega⟩ = s(⟨0, by omega⟩, ⟨3, by omega⟩) := by
    rw [hG_unsub 2 (by omega) (by omega)]; rfl
  have hG_e4 : G.graph.ends ⟨4, by omega⟩ = s(⟨1, by omega⟩, ⟨2, by omega⟩) := by
    rw [hG_unsub 4 (by omega) (by omega)]; rfl
  rcases weakTopMinor_iff.mp hwtp with ⟨S, hsub, hstar⟩
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, hfE⟩
  have hS_cnt3 : {u : Fin S.n | 3 ≤ edeg S.graph u}.ncard = 2 :=
    (weakContractStar_count_edeg_ge_eq (by omega) hstar).trans hH_cnt3
  have hS_ne1 : ∀ u : Fin S.n, edeg S.graph u ≠ 1 :=
    weakContractStar_forall_edeg_ne_one hstar hH_ne1
  have hS_noadj : ∀ u v : Fin S.n, S.graph.Adj u v →
      3 ≤ edeg S.graph u → 3 ≤ edeg S.graph v → False :=
    weakContractStar_no_adj_edeg_ge_three_rev hstar hH_noadj
  obtain ⟨a, b, hab, hset_ab⟩ := Set.ncard_eq_two.mp hS_cnt3
  have ha3 : 3 ≤ edeg S.graph a := by
    have : a ∈ ({a, b} : Set (Fin S.n)) := Or.inl rfl
    rwa [← hset_ab] at this
  have hb3 : 3 ≤ edeg S.graph b := by
    have : b ∈ ({a, b} : Set (Fin S.n)) := Or.inr rfl
    rwa [← hset_ab] at this
  have hfa3 : 3 ≤ edeg G.graph (f.toVertex a) := ha3.trans (hom_edeg_le f hfE a)
  have hfb3 : 3 ≤ edeg G.graph (f.toVertex b) := hb3.trans (hom_edeg_le f hfE b)
  rw [hG_edeg] at hfa3 hfb3
  have hfa_cases : (f.toVertex a).1 = 0 ∨ (f.toVertex a).1 = 2 ∨ (f.toVertex a).1 = 3 := by
    split_ifs at hfa3 with h1 h2 <;> omega
  have hfb_cases : (f.toVertex b).1 = 0 ∨ (f.toVertex b).1 = 2 ∨ (f.toVertex b).1 = 3 := by
    split_ifs at hfb3 with h1 h2 <;> omega
  have hfab_ne : (f.toVertex a).1 ≠ (f.toVertex b).1 := fun h ↦ hab (hfV (Fin.ext h))
  have hS_adj_of_edge : ∀ {u v : Fin S.n} {eS : Fin S.m}, u ≠ v →
      G.graph.ends (f.toEdge eS) = s(f.toVertex u, f.toVertex v) → S.graph.Adj u v := by
    intro u v eS huv hend
    refine (S.graph.adj_iff).mpr ⟨huv, eS, ?_⟩
    apply Sym2.map.injective hfV
    rw [← f.map_ends eS, hend]; rfl
  have hcase02 : ∀ {u v : Fin S.n}, u ≠ v → 3 ≤ edeg S.graph u → 3 ≤ edeg S.graph v →
      (f.toVertex u).1 = 0 → (f.toVertex v).1 = 2 → False := by
    intro u v huv hu3 hv3 hfu hfv
    have hfv_eq : f.toVertex v = ⟨2, by omega⟩ := Fin.ext hfv
    have hfu_eq : f.toVertex u = ⟨0, by omega⟩ := Fin.ext hfu
    have heq : edeg S.graph v = edeg G.graph (f.toVertex v) := by
      have hle := hom_edeg_le f hfE v
      rw [hG_edeg, hfv] at hle ⊢; simp at hle ⊢; omega
    have hinc1 : G.graph.Inc ⟨1, by omega⟩ (f.toVertex v) := by
      rw [Multigraph.inc_iff, hG_e1, hfv_eq, Sym2.mem_iff]; exact Or.inr rfl
    obtain ⟨eS, _, heS⟩ := hom_inc_surj_of_edeg_eq f hfE heq hinc1
    exact hS_noadj u v (hS_adj_of_edge huv (by rw [heS, hG_e1, hfu_eq, hfv_eq])) hu3 hv3
  have hcase03 : ∀ {u v : Fin S.n}, u ≠ v → 3 ≤ edeg S.graph u → 3 ≤ edeg S.graph v →
      (f.toVertex u).1 = 0 → (f.toVertex v).1 = 3 → False := by
    intro u v huv hu3 hv3 hfu hfv
    have hfv_eq : f.toVertex v = ⟨3, by omega⟩ := Fin.ext hfv
    have hfu_eq : f.toVertex u = ⟨0, by omega⟩ := Fin.ext hfu
    have heq : edeg S.graph v = edeg G.graph (f.toVertex v) := by
      have hle := hom_edeg_le f hfE v
      rw [hG_edeg, hfv] at hle ⊢; simp at hle ⊢; omega
    have hinc2 : G.graph.Inc ⟨2, by omega⟩ (f.toVertex v) := by
      rw [Multigraph.inc_iff, hG_e2, hfv_eq, Sym2.mem_iff]; exact Or.inr rfl
    obtain ⟨eS, _, heS⟩ := hom_inc_surj_of_edeg_eq f hfE heq hinc2
    exact hS_noadj u v (hS_adj_of_edge huv (by rw [heS, hG_e2, hfu_eq, hfv_eq])) hu3 hv3
  have hcase23 : ∀ {u v : Fin S.n}, u ≠ v → 3 ≤ edeg S.graph u → 3 ≤ edeg S.graph v →
      (∀ w : Fin S.n, 3 ≤ edeg S.graph w → w = u ∨ w = v) →
      (f.toVertex u).1 = 2 → (f.toVertex v).1 = 3 → False := by
    intro u v _ hu3 hv3 hall hfu hfv
    have hfu_eq : f.toVertex u = ⟨2, by omega⟩ := Fin.ext hfu
    have hfv_eq : f.toVertex v = ⟨3, by omega⟩ := Fin.ext hfv
    have hequ : edeg S.graph u = edeg G.graph (f.toVertex u) := by
      have hle := hom_edeg_le f hfE u
      rw [hG_edeg, hfu] at hle ⊢; simp at hle ⊢; omega
    have heqv : edeg S.graph v = edeg G.graph (f.toVertex v) := by
      have hle := hom_edeg_le f hfE v
      rw [hG_edeg, hfv] at hle ⊢; simp at hle ⊢; omega
    let ge0 : Fin G.m := ⟨0, by omega⟩
    let ge1 : Fin G.m := ⟨1, by omega⟩
    let ge2 : Fin G.m := ⟨2, by omega⟩
    let ge4 : Fin G.m := ⟨4, by omega⟩
    obtain ⟨e1, _, he1⟩ := hom_inc_surj_of_edeg_eq f hfE hequ (eG := ge1) (by
      rw [Multigraph.inc_iff, hG_e1, hfu_eq, Sym2.mem_iff]; exact Or.inr rfl)
    obtain ⟨e4, _, he4⟩ := hom_inc_surj_of_edeg_eq f hfE hequ (eG := ge4) (by
      rw [Multigraph.inc_iff, hG_e4, hfu_eq, Sym2.mem_iff]; exact Or.inr rfl)
    obtain ⟨e2, _, he2⟩ := hom_inc_surj_of_edeg_eq f hfE heqv (eG := ge2) (by
      rw [Multigraph.inc_iff, hG_e2, hfv_eq, Sym2.mem_iff]; exact Or.inr rfl)
    have hmem0 : (⟨0, by omega⟩ : Fin G.n) ∈ Sym2.map f.toVertex (S.graph.ends e1) := by
      rw [← f.map_ends e1, he1, hG_e1, Sym2.mem_iff]; exact Or.inl rfl
    rcases Sym2.mem_map.mp hmem0 with ⟨u0, hu0_e1, hfu0⟩
    have hmem1 : (⟨1, by omega⟩ : Fin G.n) ∈ Sym2.map f.toVertex (S.graph.ends e4) := by
      rw [← f.map_ends e4, he4, hG_e4, Sym2.mem_iff]; exact Or.inl rfl
    rcases Sym2.mem_map.mp hmem1 with ⟨u1, hu1_e4, hfu1⟩
    have hu1_ge1 : 1 ≤ edeg S.graph u1 := by
      rw [edeg_eq]
      have : {e4} ⊆ {e : Fin S.m | S.graph.Inc e u1} := by
        intro e he; rw [Set.mem_singleton_iff.mp he]; exact (S.graph.inc_iff).mpr hu1_e4
      exact (by rw [Set.ncard_singleton] : 1 = ({e4} : Set (Fin S.m)).ncard) ▸
        Set.ncard_le_ncard this (Set.toFinite _)
    have hequ1 : edeg S.graph u1 = edeg G.graph (f.toVertex u1) := by
      have hle := hom_edeg_le f hfE u1
      have hne1 := hS_ne1 u1
      rw [hG_edeg, hfu1] at hle ⊢; dsimp only at hle ⊢; simp at hle ⊢; omega
    obtain ⟨e0, _, he0⟩ := hom_inc_surj_of_edeg_eq f hfE hequ1 (eG := ge0) (by
      rw [Multigraph.inc_iff, hG_e0, hfu1, Sym2.mem_iff]; exact Or.inr rfl)
    have hinc_u0 : ∀ {eS : Fin S.m}, (⟨0, by omega⟩ : Fin G.n) ∈ G.graph.ends (f.toEdge eS) →
        S.graph.Inc eS u0 := by
      intro eS hmem
      rw [f.map_ends eS, Sym2.mem_map] at hmem
      rcases hmem with ⟨w, hw, hfw⟩
      have hwu : w = u0 := hfV (hfw.trans hfu0.symm)
      exact (S.graph.inc_iff).mpr (hwu ▸ hw)
    have h0_u0 : S.graph.Inc e0 u0 := hinc_u0 (by rw [he0, hG_e0, Sym2.mem_iff]; exact Or.inl rfl)
    have h1_u0 : S.graph.Inc e1 u0 := (S.graph.inc_iff).mpr hu0_e1
    have h2_u0 : S.graph.Inc e2 u0 := hinc_u0 (by rw [he2, hG_e2, Sym2.mem_iff]; exact Or.inl rfl)
    have he01 : e0 ≠ e1 := fun h ↦ by
      have := congrArg (fun x ↦ (f.toEdge x).1) h
      rw [he0, he1] at this; dsimp only [ge0, ge1] at this; omega
    have he02 : e0 ≠ e2 := fun h ↦ by
      have := congrArg (fun x ↦ (f.toEdge x).1) h
      rw [he0, he2] at this; dsimp only [ge0, ge2] at this; omega
    have he12 : e1 ≠ e2 := fun h ↦ by
      have := congrArg (fun x ↦ (f.toEdge x).1) h
      rw [he1, he2] at this; dsimp only [ge1, ge2] at this; omega
    have hu0_ge3 : 3 ≤ edeg S.graph u0 := by
      rw [edeg_eq]
      have hsub3 : ({e0, e1, e2} : Set (Fin S.m)) ⊆ {e : Fin S.m | S.graph.Inc e u0} := by
        rintro e (rfl | rfl | rfl) <;> assumption
      have hcard3 : ({e0, e1, e2} : Set (Fin S.m)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [he01, he02]), Set.ncard_pair he12]
      exact hcard3 ▸ Set.ncard_le_ncard hsub3 (Set.toFinite _)
    rcases hall u0 hu0_ge3 with rfl | rfl
    · have := congrArg Fin.val hfu0; dsimp only at this; omega
    · have := congrArg Fin.val hfu0; dsimp only at this; omega
  have hall_ab : ∀ w : Fin S.n, 3 ≤ edeg S.graph w → w = a ∨ w = b := fun w hw ↦ by
    have : w ∈ ({a, b} : Set (Fin S.n)) := hset_ab ▸ hw
    exact this
  rcases hfa_cases with hfa0 | hfa2 | hfa3 <;> rcases hfb_cases with hfb0 | hfb2 | hfb3
  · exact hfab_ne (hfa0.trans hfb0.symm)
  · exact hcase02 hab ha3 hb3 hfa0 hfb2
  · exact hcase03 hab ha3 hb3 hfa0 hfb3
  · exact hcase02 hab.symm hb3 ha3 hfb0 hfa2
  · exact hfab_ne (hfa2.trans hfb2.symm)
  · exact hcase23 hab ha3 hb3 hall_ab hfa2 hfb3
  · exact hcase03 hab.symm hb3 ha3 hfb0 hfa3
  · exact hcase23 hab.symm hb3 ha3 (fun w hw ↦ (hall_ab w hw).symm) hfb2 hfa3
  · exact hfab_ne (hfa3.trans hfb3.symm)

end DisproofLiteralTildeFan

/-! ### 2. Claim 1: Monotonicity of All Five Obstruction Families -/

section Claim1

/-- Every multigraph subgraph is a weak topological minor. -/
private lemma weakTopMinor_of_subgraph {H G : FinMultigraph}
    (h : IsMultigraphSubgraph H.graph G.graph) : WeakTopMinor H G :=
  weakTopMinor_iff.mpr ⟨H, h, WeakContractStar.of_iso (Multigraph.Iso.refl H.graph)⟩

/-- General monotonicity principle for weak subdivisions: if `H` is simple, has minimum
edge-degree `≥ 2`, and is a subgraph of `G`, then `weakSubdiv H ≤_wtp weakSubdiv G`. -/
theorem weakSubdiv_weakTopMinor_of_subgraph {H G : FinMultigraph}
    (hSimple : IsSimpleMultigraph H) (hmin2 : ∀ v : Fin H.n, 2 ≤ edeg H.graph v)
    (hsub : IsMultigraphSubgraph H.graph G.graph) :
    WeakTopMinor (weakSubdiv H) (weakSubdiv G) := by
  classical
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨φ, hφV, hφE⟩
  let S_G : Finset (Fin G.m) :=
    Finset.univ.filter fun e : Fin G.m ↦ ∀ w ∈ G.graph.ends e, 3 ≤ edeg G.graph w
  let S_H : Finset (Fin H.m) := Finset.univ.filter fun e : Fin H.m ↦ φ.toEdge e ∈ S_G
  let S_0 : Finset (Fin H.m) :=
    Finset.univ.filter fun e : Fin H.m ↦ ∀ u ∈ H.graph.ends e, 3 ≤ edeg H.graph u
  have hsub1 : IsMultigraphSubgraph (subdivideEdges H S_H).graph (weakSubdiv G).graph :=
    subdivideEdges_subgraph_of_subgraph φ hφV hφE S_G
  have hsubS : S_0 ⊆ S_H := by
    intro e he
    have he0 := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩⟩
    rw [φ.map_ends e, Sym2.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩
    exact (he0 u hu).trans (hom_edeg_le φ hφE u)
  have hdeg2 : ∀ e ∈ S_H \ S_0, ∃ u ∈ H.graph.ends e, edeg H.graph u = 2 := by
    intro e he
    have hnot : e ∉ S_0 := (Finset.mem_sdiff.mp he).2
    have hex : ∃ u ∈ H.graph.ends e, ¬ (3 ≤ edeg H.graph u) := by
      by_contra hall; push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    rcases hex with ⟨u, hu, hlt⟩
    have hge := hmin2 u
    exact ⟨u, hu, by omega⟩
  exact (weakTopMinor_subdivideEdges_of_subset hSimple hsubS hdeg2).trans
    (weakTopMinor_of_subgraph hsub1)

/-- **Claim 1** (`arXiv:2112.07524`, Section 5): each of the five families in `etwUnivObs` is
`≤_wtp`-monotone. -/
theorem claim1_etwUnivObs_monotone (j : Fin 5) :
    IsMonotoneFamily WeakTopMinor (etwUnivObs j) := by
  classical
  rw [isMonotoneFamily_iff]
  intro i
  fin_cases j <;>
    simp only [etwUnivObs_mk_zero, etwUnivObs_mk_one, etwUnivObs_mk_two, etwUnivObs_mk_three,
      etwUnivObs_mk_four]
  · -- `0`: `θ_{3+i} ⊆ θ_{3+i+1}`
    exact weakTopMinor_of_subgraph (thetaGraph_subgraph_succ (3 + i))
  · -- `1`: `dot(θ_{3+i}) ⊆ dot(θ_{3+i+1})`
    exact weakTopMinor_of_subgraph (dotTheta_subgraph_succ (k := 3 + i) (by omega))
  · -- `2`: `tilde(φ_{3+i}) ≤_wtp tilde(φ_{3+i+1})`
    let k := 3 + i
    let φ := fanGraphSubHom k
    let S_G := fanInteriorPathEdges (k + 1)
    let S_H : Finset (Fin (fanGraph k).m) :=
      Finset.univ.filter fun e : Fin (fanGraph k).m ↦ φ.toEdge e ∈ S_G
    have hsub1 : IsMultigraphSubgraph (subdivideEdges (fanGraph k) S_H).graph
        (tildeFan (k + 1)).graph :=
      subdivideEdges_subgraph_of_subgraph φ (fanGraphSubHom_inj k).1
        (fanGraphSubHom_inj k).2 S_G
    have hsubS : fanInteriorPathEdges k ⊆ S_H := by
      intro e he
      have he' := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hnotlt : ¬ e.1 < k := by omega
      have hval : (φ.toEdge e).1 = e.1 + 1 := by
        dsimp only [φ]; rw [fanGraphSubHom_toEdge_val]; simp only [hnotlt, ↓reduceIte]
      rw [hval]; omega
    have hdeg2 : ∀ e ∈ S_H \ fanInteriorPathEdges k,
        ∃ u ∈ (fanGraph k).graph.ends e, edeg (fanGraph k).graph u = 2 := by
      intro e he
      have heH := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
      have heG := (Finset.mem_filter.mp heH).2
      have hnot := (Finset.mem_sdiff.mp he).2
      have hnot' : ¬ (k + 1 ≤ e.1 ∧ e.1 + 1 < k + (k - 1)) := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have heLt : e.1 < k + (k - 1) := e.isLt
      have hnotlt : ¬ e.1 < k := by
        intro hlt
        have hval : (φ.toEdge e).1 = e.1 := by
          dsimp only [φ]; rw [fanGraphSubHom_toEdge_val]; simp only [hlt, ↓reduceIte]
        rw [hval] at heG; omega
      have hval : (φ.toEdge e).1 = e.1 + 1 := by
        dsimp only [φ]; rw [fanGraphSubHom_toEdge_val]; simp only [hnotlt, ↓reduceIte]
      rw [hval] at heG
      have he_eq : e.1 = k + (k - 1) - 1 := by omega
      refine ⟨⟨k, by change k < k + 1; omega⟩, ?_, ?_⟩
      · change (⟨k, by omega⟩ : Fin (k + 1)) ∈ fanEnds k ⟨e.1, heLt⟩
        rw [fanEnds_eq]; simp only [hnotlt, ↓reduceDIte, Sym2.mem_iff]
        right; exact Fin.ext (by dsimp only; omega)
      · rw [edeg_fanGraph (by omega)]; dsimp only; split_ifs <;> omega
    exact (weakTopMinor_subdivideEdges_of_subset (isSimpleMultigraph_fanGraph k)
      hsubS hdeg2).trans (weakTopMinor_of_subgraph hsub1)
  · -- `3`: `dot(φ_{3+i}) ≤_wtp dot(φ_{3+i+1})`
    exact weakSubdiv_weakTopMinor_of_subgraph (isSimpleMultigraph_fanGraph (3 + i))
      (fun v ↦ by rw [edeg_fanGraph (by omega)]; split_ifs <;> omega)
      (isMultigraphSubgraph_iff.mpr ⟨fanGraphSubHom (3 + i),
        (fanGraphSubHom_inj (3 + i)).1, (fanGraphSubHom_inj (3 + i)).2⟩)
  · -- `4`: `dot(W_{3+i}) ≤_wtp dot(W_{3+i+1})`
    exact weakSubdiv_weakTopMinor_of_subgraph (isSimpleMultigraph_wallGraph (r := 3 + i) (by omega))
      (fun v ↦ (edeg_wallGraph_bounds (r := 3 + i) (by omega) v).1)
      (wallGraph_subgraph_succ (r := 3 + i) (by omega))

end Claim1

/-! ### 3. Claim 2: Pairwise Incomparability (`IsAntichainFamilies`) -/

section Claim2

/-- In `dotTheta k` (`k ≥ 3`), every vertex `v` has `edeg = k` if `v.1 < 2`, else `2`. -/
private lemma edeg_dotTheta {k : ℕ} (_hk : 3 ≤ k) (v : Fin (dotTheta k).n) :
    edeg (dotTheta k).graph v = if v.1 < 2 then k else 2 := by
  classical
  let S := Finset.univ.filter fun e : Fin (thetaGraph k).m ↦
    ∀ u ∈ (thetaGraph k).graph.ends e, 3 ≤ edeg (thetaGraph k).graph u
  have hn : (thetaGraph k).n = 2 := rfl
  have hdn : (dotTheta k).n = 2 + S.card := rfl
  by_cases hv : v.1 < (thetaGraph k).n
  · have h1 := edeg_subdivideEdges_orig (thetaGraph k) S ⟨v.1, hv⟩
    have h2 : edeg (dotTheta k).graph v = edeg (thetaGraph k).graph ⟨v.1, hv⟩ := by
      change edeg (subdivideEdges (thetaGraph k) S).graph
        (⟨v.1, v.isLt⟩ : Fin ((thetaGraph k).n + S.card)) = _
      exact (congrArg (edeg (subdivideEdges (thetaGraph k) S).graph) (Fin.ext rfl)).trans h1
    rw [h2, edeg_thetaGraph]; simp [show v.1 < 2 by omega]
  · have h1 := edeg_subdivideEdges_new (thetaGraph k) S
      ⟨v.1 - (thetaGraph k).n, by have := v.isLt; omega⟩
    have h2 : edeg (dotTheta k).graph v = 2 := by
      change edeg (subdivideEdges (thetaGraph k) S).graph
        (⟨v.1, v.isLt⟩ : Fin ((thetaGraph k).n + S.card)) = 2
      exact (congrArg (edeg (subdivideEdges (thetaGraph k) S).graph)
        (Fin.ext (by dsimp only; omega))).trans h1
    rw [h2]; simp [show ¬ v.1 < 2 by omega]

/-- For any `S : Finset (Fin (fanGraph k).m)` and `k ≥ 2`, `subdivideEdges (fanGraph k) S` has
edge-degree `k` at `0`, `3` at `2, …, k - 1`, and `2` everywhere else. -/
private lemma edeg_subdivideEdges_fanGraph {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin (fanGraph k).m)) (v : Fin (subdivideEdges (fanGraph k) S).n) :
    edeg (subdivideEdges (fanGraph k) S).graph v =
      if v.1 = 0 then k else if 2 ≤ v.1 ∧ v.1 < k then 3 else 2 := by
  have hn : (fanGraph k).n = k + 1 := rfl
  have hsn : (subdivideEdges (fanGraph k) S).n = (k + 1) + S.card := rfl
  by_cases hv : v.1 < (fanGraph k).n
  · have h1 := edeg_subdivideEdges_orig (fanGraph k) S ⟨v.1, hv⟩
    have h2 : edeg (subdivideEdges (fanGraph k) S).graph v = edeg (fanGraph k).graph ⟨v.1, hv⟩ := by
      change edeg (subdivideEdges (fanGraph k) S).graph
        (⟨v.1, v.isLt⟩ : Fin ((fanGraph k).n + S.card)) = _
      exact (congrArg (edeg (subdivideEdges (fanGraph k) S).graph) (Fin.ext rfl)).trans h1
    rw [h2, edeg_fanGraph hk]
    dsimp only; split_ifs <;> omega
  · have h1 := edeg_subdivideEdges_new (fanGraph k) S
      ⟨v.1 - (fanGraph k).n, by have := v.isLt; omega⟩
    have h2 : edeg (subdivideEdges (fanGraph k) S).graph v = 2 := by
      change edeg (subdivideEdges (fanGraph k) S).graph
        (⟨v.1, v.isLt⟩ : Fin ((fanGraph k).n + S.card)) = 2
      exact (congrArg (edeg (subdivideEdges (fanGraph k) S).graph)
        (Fin.ext (by dsimp only; omega))).trans h1
    rw [h2]
    have h0 : v.1 ≠ 0 := by omega
    have h2' : ¬ (2 ≤ v.1 ∧ v.1 < k) := by omega
    simp [h0, h2']

private lemma edeg_tildeFan {k : ℕ} (hk : 2 ≤ k) (v : Fin (tildeFan k).n) :
    edeg (tildeFan k).graph v = if v.1 = 0 then k else if 2 ≤ v.1 ∧ v.1 < k then 3 else 2 :=
  edeg_subdivideEdges_fanGraph hk (fanInteriorPathEdges k) v

private lemma edeg_dotFan {k : ℕ} (hk : 2 ≤ k) (v : Fin (dotFan k).n) :
    edeg (dotFan k).graph v = if v.1 = 0 then k else if 2 ≤ v.1 ∧ v.1 < k then 3 else 2 :=
  edeg_subdivideEdges_fanGraph hk _ v

/-- In `tildeFan k` (`k ≥ 2`), apex `0` has the star-domination property: every other vertex has
at most `2` incident edges not incident to `0`. -/
private lemma tildeFan_hasApexMaxEdegTwo {k : ℕ} (hk : 2 ≤ k) :
    ∃ u : Fin (tildeFan k).n, ∀ v : Fin (tildeFan k).n, v ≠ u →
      {e : Fin (tildeFan k).m | (tildeFan k).graph.Inc e v ∧ ¬ (tildeFan k).graph.Inc e u}.ncard
        ≤ 2 := by
  classical
  have hn : (fanGraph k).n = k + 1 := rfl
  have hm : (fanGraph k).m = k + (k - 1) := rfl
  have htn : (tildeFan k).n = (k + 1) + (fanInteriorPathEdges k).card := rfl
  have htm : (tildeFan k).m = (k + (k - 1)) + (fanInteriorPathEdges k).card := rfl
  let u0 : Fin (tildeFan k).n := ⟨0, by omega⟩
  refine ⟨u0, fun v hv ↦ ?_⟩
  have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
  by_cases h2k : 2 ≤ v.1 ∧ v.1 < k
  · let e_v : Fin (tildeFan k).m := ⟨v.1 - 1, by omega⟩
    have hlt_m : e_v.1 < (fanGraph k).m := by dsimp only [e_v]; omega
    have hnotS : (⟨e_v.1, hlt_m⟩ : Fin (fanGraph k).m) ∉ fanInteriorPathEdges k := by
      rw [mem_fanInteriorPathEdges_iff]; dsimp only [e_v]; omega
    have hends : (tildeFan k).graph.ends e_v = s(u0, v) := by
      have hlink := edgeEnd_isLink (fanGraph k) ⟨e_v.1, hlt_m⟩
      have hfan : (fanGraph k).graph.ends ⟨e_v.1, hlt_m⟩ =
          s((⟨0, by omega⟩ : Fin (fanGraph k).n), ⟨v.1, by omega⟩) := by
        change fanEnds k ⟨e_v.1, hlt_m⟩ = _
        dsimp only [e_v]; rw [fanEnds_eq]
        have hlt_k : v.1 - 1 < k := by omega
        simp only [hlt_k, ↓reduceDIte]
        exact congrArg₂ (fun x y ↦ s(x, y)) rfl (Fin.ext (by dsimp only; omega))
      change subdivideEdgesEnds (fanGraph k) (fanInteriorPathEdges k) ⟨e_v.1, by omega⟩ = s(u0, v)
      rw [subdivideEdgesEnds_eq]
      simp only [hlt_m, ↓reduceDIte, hnotS]
      have hpair : (edgeEndA (fanGraph k) ⟨e_v.1, hlt_m⟩ = ⟨0, by omega⟩ ∧
          edgeEndB (fanGraph k) ⟨e_v.1, hlt_m⟩ = ⟨v.1, by omega⟩) ∨
          (edgeEndA (fanGraph k) ⟨e_v.1, hlt_m⟩ = ⟨v.1, by omega⟩ ∧
          edgeEndB (fanGraph k) ⟨e_v.1, hlt_m⟩ = ⟨0, by omega⟩) :=
        Sym2.eq_iff.mp (hlink.ends_eq.symm.trans hfan)
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hvA := congrArg Fin.val hA; have hvB := congrArg Fin.val hB
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext hvA) (Fin.ext hvB)
      · have hvA := congrArg Fin.val hA; have hvB := congrArg Fin.val hB
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext hvB) (Fin.ext hvA)
    have hinc_v : (tildeFan k).graph.Inc e_v v :=
      (Multigraph.inc_iff _).mpr (hends ▸ Sym2.mem_mk_right u0 v)
    have hinc_u0 : (tildeFan k).graph.Inc e_v u0 :=
      (Multigraph.inc_iff _).mpr (hends ▸ Sym2.mem_mk_left u0 v)
    have hsub : {e : Fin (tildeFan k).m | (tildeFan k).graph.Inc e v ∧
        ¬ (tildeFan k).graph.Inc e u0} ⊆
        {e : Fin (tildeFan k).m | (tildeFan k).graph.Inc e v} \ {e_v} := fun e he ↦
      ⟨he.1, fun h ↦ he.2 ((Set.mem_singleton_iff.mp h) ▸ hinc_u0)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hinc_v) (Set.toFinite _),
      Set.ncard_singleton, ← edeg_eq, edeg_tildeFan hk] at hle
    simp only [hv0, h2k, and_self, ↓reduceIte] at hle
    omega
  · have hle : {e : Fin (tildeFan k).m | (tildeFan k).graph.Inc e v ∧
        ¬ (tildeFan k).graph.Inc e u0}.ncard ≤ edeg (tildeFan k).graph v := by
      rw [edeg_eq]; exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
    rw [edeg_tildeFan hk] at hle
    simp only [hv0, h2k, ↓reduceIte] at hle
    exact hle

/-- `dotFan 4` fails the apex star-domination property. -/
private lemma dotFan_four_not_hasApexMaxEdegTwo :
    ¬ ∃ u : Fin (dotFan 4).n, ∀ v : Fin (dotFan 4).n, v ≠ u →
      {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v ∧ ¬ (dotFan 4).graph.Inc e u}.ncard ≤ 2 := by
  classical
  rintro ⟨u, hu⟩
  have hn : (fanGraph 4).n = 5 := rfl
  let S := Finset.univ.filter fun e : Fin (fanGraph 4).m ↦
    ∀ w ∈ (fanGraph 4).graph.ends e, 3 ≤ edeg (fanGraph 4).graph w
  have hdn : (dotFan 4).n = 5 + S.card := rfl
  let v0 : Fin (dotFan 4).n := ⟨0, by omega⟩
  let v2 : Fin (dotFan 4).n := ⟨2, by omega⟩
  have hv0_deg : edeg (dotFan 4).graph v0 = 4 := by rw [edeg_dotFan (by omega)]; simp [v0]
  have hv2_deg : edeg (dotFan 4).graph v2 = 3 := by rw [edeg_dotFan (by omega)]; simp [v2]
  by_cases hu0 : u = v0
  · subst hu0
    have hv2_ne : v2 ≠ v0 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega
    have hbound := hu v2 hv2_ne
    have hno_both : ∀ e : Fin (dotFan 4).m, (dotFan 4).graph.Inc e v2 →
        ¬ (dotFan 4).graph.Inc e v0 := by
      intro e he2 he0
      have hadj : (dotFan 4).graph.Adj v2 v0 := by
        refine ((dotFan 4).graph.adj_iff).mpr ⟨hv2_ne, e, ?_⟩
        rcases (dotFan 4).graph.exists_isLink e with ⟨a, b, hab⟩
        have h2 := (Multigraph.inc_iff _).mp he2
        have h0 := (Multigraph.inc_iff _).mp he0
        rw [hab.ends_eq, Sym2.mem_iff] at h2 h0
        rw [hab.ends_eq]
        rcases h2 with h2 | h2 <;> rcases h0 with h0 | h0
        · exact (hv2_ne (h2.trans h0.symm)).elim
        · rw [h2, h0]
        · rw [h2, h0, Sym2.eq_swap]
        · exact (hv2_ne (h2.trans h0.symm)).elim
      have h2d : 3 ≤ edeg (weakSubdiv (fanGraph 4)).graph v2 := by
        change 3 ≤ edeg (dotFan 4).graph v2; omega
      have h0d : 3 ≤ edeg (weakSubdiv (fanGraph 4)).graph v0 := by
        change 3 ≤ edeg (dotFan 4).graph v0; omega
      exact weakSubdiv_no_adj_edeg_ge_three (fanGraph 4) v2 v0 hadj h2d h0d
    have hset : {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v2 ∧
        ¬ (dotFan 4).graph.Inc e v0} = {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v2} := by
      ext e; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hno_both e h⟩⟩
    rw [hset, ← edeg_eq, hv2_deg] at hbound
    omega
  · have hbound := hu v0 (Ne.symm hu0)
    have hsimple : IsSimpleMultigraph (dotFan 4) :=
      (isSimpleMultigraph_fanGraph 4).subdivideEdges _
    have hboth_le : {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v0 ∧
        (dotFan 4).graph.Inc e u}.ncard ≤ 1 := by
      have hends : ∀ e : Fin (dotFan 4).m, (dotFan 4).graph.Inc e v0 → (dotFan 4).graph.Inc e u →
          (dotFan 4).graph.ends e = s(v0, u) := by
        intro e he0 heu
        rcases (dotFan 4).graph.exists_isLink e with ⟨a, b, hab⟩
        have h0' := (Multigraph.inc_iff _).mp he0
        have hu' := (Multigraph.inc_iff _).mp heu
        rw [hab.ends_eq, Sym2.mem_iff] at h0' hu'
        rw [hab.ends_eq]
        rcases h0' with h0' | h0' <;> rcases hu' with hu' | hu'
        · exact (hu0 (hu'.trans h0'.symm)).elim
        · rw [h0', hu']
        · rw [h0', hu', Sym2.eq_swap]
        · exact (hu0 (hu'.trans h0'.symm)).elim
      by_cases hne : ({e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v0 ∧
          (dotFan 4).graph.Inc e u}).Nonempty
      · rcases hne with ⟨e₀, he₀⟩
        have hsub : {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v0 ∧
            (dotFan 4).graph.Inc e u} ⊆ {e₀} := fun e he ↦
          Set.mem_singleton_iff.mpr ((isSimpleMultigraph_iff.mp hsimple) e e₀
            ((hends e he.1 he.2).trans (hends e₀ he₀.1 he₀.2).symm))
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
    have hcov : {e : Fin (dotFan 4).m | (dotFan 4).graph.Inc e v0} ⊆
        {e | (dotFan 4).graph.Inc e v0 ∧ ¬ (dotFan 4).graph.Inc e u} ∪
        {e | (dotFan 4).graph.Inc e v0 ∧ (dotFan 4).graph.Inc e u} := by
      intro e he; by_cases h : (dotFan 4).graph.Inc e u
      · exact Or.inr ⟨he, h⟩
      · exact Or.inl ⟨he, h⟩
    have hle := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [← edeg_eq, hv0_deg] at hle
    omega

/-- **Claim 2** (`arXiv:2112.07524`, Section 5): `etwUnivObs` is a `≤_wtp`-antichain of five
pairwise incomparable monotone families. -/
theorem claim2_etwUnivObs_antichain : IsAntichainFamilies WeakTopMinor etwUnivObs := by
  classical
  rw [isAntichainFamilies_iff]
  refine ⟨claim1_etwUnivObs_monotone, fun j₁ j₂ hne hle ↦ ?_⟩
  rcases familyLe_iff.mp hle with ⟨f, hf⟩
  have htw_le_two : ∀ (j : Fin 5) (m : ℕ), j ≠ 4 →
      (etwUnivObs j m).graph.toSimpleGraph.treewidth ≤ 2 := by
    intro j m hj4
    fin_cases j <;>
    simp only [etwUnivObs_mk_zero, etwUnivObs_mk_one, etwUnivObs_mk_two, etwUnivObs_mk_three,
      etwUnivObs_mk_four]
    · exact treewidth_thetaGraph_le_two (3 + m)
    · exact treewidth_dotTheta_le_two (3 + m)
    · exact treewidth_tildeFan_le_two (by omega : 2 ≤ 3 + m)
    · exact treewidth_dotFan_le_two (by omega : 2 ≤ 3 + m)
    · exact (hj4 rfl).elim
  have hcnt4_ge1 : ∀ (j : Fin 5), j ≠ 4 →
      1 ≤ {v : Fin (etwUnivObs j 1).n | 4 ≤ edeg (etwUnivObs j 1).graph v}.ncard := by
    intro j hj4
    have h0_deg : ∀ {G : FinMultigraph} (v : Fin G.n), 4 ≤ edeg G.graph v →
        1 ≤ {w : Fin G.n | 4 ≤ edeg G.graph w}.ncard := by
      intro G v hv
      have hsub : {v} ⊆ {w : Fin G.n | 4 ≤ edeg G.graph w} := Set.singleton_subset_iff.mpr hv
      calc 1 = ({v} : Set (Fin G.n)).ncard := (Set.ncard_singleton v).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    fin_cases j <;>
    simp only [etwUnivObs_mk_zero, etwUnivObs_mk_one, etwUnivObs_mk_two, etwUnivObs_mk_three,
      etwUnivObs_mk_four]
    · exact h0_deg ⟨0, by change 0 < 2; omega⟩ (by rw [edeg_thetaGraph])
    · exact h0_deg ⟨0, by change 0 < 2 + _; omega⟩ (by rw [edeg_dotTheta (by omega)]; simp)
    · exact h0_deg ⟨0, by change 0 < (4 + 1) + _; omega⟩ (by rw [edeg_tildeFan (by omega)]; simp)
    · exact h0_deg ⟨0, by change 0 < (4 + 1) + _; omega⟩ (by rw [edeg_dotFan (by omega)]; simp)
    · exact (hj4 rfl).elim
  have hsimple_123 : ∀ (j : Fin 5) (m : ℕ), j = 1 ∨ j = 2 ∨ j = 3 →
      IsSimpleMultigraph (etwUnivObs j m) := by
    rintro j m (rfl | rfl | rfl)
    · exact isSimpleMultigraph_dotTheta (by omega)
    · exact (isSimpleMultigraph_fanGraph (3 + m)).subdivideEdges _
    · exact (isSimpleMultigraph_fanGraph (3 + m)).subdivideEdges _
  have hvdeg3_ge1 : ∀ (j : Fin 5), j = 1 ∨ j = 2 ∨ j = 3 →
      1 ≤ {v : Fin (etwUnivObs j 0).n | 3 ≤ vdeg (etwUnivObs j 0).graph v}.ncard := by
    intro j hj
    have hfrom_simple : ∀ {G : FinMultigraph} (hS : IsSimpleMultigraph G) (v : Fin G.n),
        3 ≤ edeg G.graph v → 1 ≤ {w : Fin G.n | 3 ≤ vdeg G.graph w}.ncard := by
      intro G hS v hv
      have hsub : {v} ⊆ {w : Fin G.n | 3 ≤ vdeg G.graph w} :=
        Set.singleton_subset_iff.mpr (by
          change 3 ≤ vdeg G.graph v; rw [hS.vdeg_eq_edeg v]; exact hv)
      calc 1 = ({v} : Set (Fin G.n)).ncard := (Set.ncard_singleton v).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    rcases hj with rfl | rfl | rfl <;>
      simp only [etwUnivObs_one, etwUnivObs_two, etwUnivObs_three]
    · exact hfrom_simple (isSimpleMultigraph_dotTheta (by omega))
        ⟨0, by change 0 < 2 + _; omega⟩ (by rw [edeg_dotTheta (by omega)]; simp)
    · exact hfrom_simple ((isSimpleMultigraph_fanGraph 3).subdivideEdges _)
        ⟨0, by change 0 < (3 + 1) + _; omega⟩ (by rw [edeg_tildeFan (by omega)]; simp)
    · exact hfrom_simple ((isSimpleMultigraph_fanGraph 3).subdivideEdges _)
        ⟨0, by change 0 < (3 + 1) + _; omega⟩ (by rw [edeg_dotFan (by omega)]; simp)
  have hfan_cnt4_le1 : ∀ {m : ℕ} (hm : 2 ≤ m) (S : Finset (Fin (fanGraph m).m)),
      {v : Fin (subdivideEdges (fanGraph m) S).n |
        4 ≤ edeg (subdivideEdges (fanGraph m) S).graph v}.ncard ≤ 1 := by
    intro m hm S
    have hsub : {v : Fin (subdivideEdges (fanGraph m) S).n |
        4 ≤ edeg (subdivideEdges (fanGraph m) S).graph v} ⊆
        {⟨0, by change 0 < (m + 1) + S.card; omega⟩} := by
      intro v hv
      change 4 ≤ edeg (subdivideEdges (fanGraph m) S).graph v at hv
      rw [edeg_subdivideEdges_fanGraph hm] at hv
      refine Set.mem_singleton_iff.mpr (Fin.ext ?_)
      dsimp only; split_ifs at hv with h0 h2 <;> omega
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
  have hfan4_cnt3_ge3 : ∀ (S : Finset (Fin (fanGraph 4).m)),
      3 ≤ {v : Fin (subdivideEdges (fanGraph 4) S).n |
        3 ≤ edeg (subdivideEdges (fanGraph 4) S).graph v}.ncard := by
    intro S
    let v0 : Fin (subdivideEdges (fanGraph 4) S).n := ⟨0, by change 0 < 5 + S.card; omega⟩
    let v2 : Fin (subdivideEdges (fanGraph 4) S).n := ⟨2, by change 2 < 5 + S.card; omega⟩
    let v3 : Fin (subdivideEdges (fanGraph 4) S).n := ⟨3, by change 3 < 5 + S.card; omega⟩
    have h02 : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega
    have h03 : v0 ≠ v3 := fun h ↦ by have := congrArg Fin.val h; dsimp only [v0, v3] at this; omega
    have h23 : v2 ≠ v3 := fun h ↦ by have := congrArg Fin.val h; dsimp only [v2, v3] at this; omega
    have hsub : ({v0, v2, v3} : Set _) ⊆
        {v | 3 ≤ edeg (subdivideEdges (fanGraph 4) S).graph v} := by
      rintro v (rfl | rfl | rfl) <;>
        simp [edeg_subdivideEdges_fanGraph (by omega : 2 ≤ 4), v0, v2, v3]
    have hcard : ({v0, v2, v3} : Set _).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h02, h03]), Set.ncard_pair h23]
    calc 3 = ({v0, v2, v3} : Set _).ncard := hcard.symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  -- Case A: `j₁ = 4`
  by_cases hj1_4 : j₁ = 4
  · subst hj1_4
    have htw : (dotWall 3 (by omega)).graph.toSimpleGraph.treewidth ≤
        (etwUnivObs j₂ (f 0)).graph.toSimpleGraph.treewidth := (hf 0).treewidth_le
    have h1 := le_treewidth_dotWall (r := 3) (by omega)
    have h2 := htw_le_two j₂ (f 0) (Ne.symm hne)
    omega
  -- Case B: `j₂ = 4`
  by_cases hj2_4 : j₂ = 4
  · subst hj2_4
    have hcnt := (hf 1).count_edeg_ge_le (d := 4) (by omega)
    have h1 := hcnt4_ge1 j₁ hj1_4
    have h0 : {v : Fin (dotWall (3 + f 1) (by omega)).n |
        4 ≤ edeg (dotWall (3 + f 1) (by omega)).graph v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := (edeg_dotWall_bounds (r := 3 + f 1) (by omega) v).2; omega
    change {v | 4 ≤ edeg (etwUnivObs j₁ 1).graph v}.ncard ≤
      {v : Fin (dotWall (3 + f 1) (by omega)).n |
        4 ≤ edeg (dotWall (3 + f 1) (by omega)).graph v}.ncard at hcnt
    rw [h0, Set.ncard_empty] at hcnt
    omega
  have hj1_lt : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 := by fin_cases j₁ <;> simp_all
  have hj2_lt : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := by fin_cases j₂ <;> simp_all
  -- Case C: `j₁ = 0`
  rcases hj1_lt with rfl | hj1_123
  · have hj2_123 : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := hj2_lt.resolve_left (Ne.symm hne)
    have hwtp0 : WeakTopMinor (thetaGraph 3) (etwUnivObs j₂ (f 0)) := hf 0
    obtain ⟨u, v, huv⟩ := hwtp0.exists_edgeMultiplicity_ge (d := 3) (by omega)
      ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, by rw [edgeMultiplicity_thetaGraph]⟩
    have hle1 := (isSimpleMultigraph_iff_edgeMultiplicity_le_one.mp (hsimple_123 j₂ (f 0) hj2_123))
      u v
    omega
  -- Case D: `j₂ = 0`
  rcases hj2_lt with rfl | hj2_123
  · have hcnt := (hf 0).count_vdeg_ge_le (d := 3) (by omega)
    have h1 := hvdeg3_ge1 j₁ hj1_123
    have h0 : {v : Fin (thetaGraph (3 + f 0)).n | 3 ≤ vdeg (thetaGraph (3 + f 0)).graph v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := vdeg_thetaGraph_le_one (3 + f 0) v; omega
    change {v | 3 ≤ vdeg (etwUnivObs j₁ 0).graph v}.ncard ≤
      {v : Fin (thetaGraph (3 + f 0)).n | 3 ≤ vdeg (thetaGraph (3 + f 0)).graph v}.ncard at hcnt
    rw [h0, Set.ncard_empty] at hcnt
    omega
  -- Case E: `j₁ = 1`
  rcases hj1_123 with rfl | hj1_23
  · have hj2_23 : j₂ = 2 ∨ j₂ = 3 := hj2_123.resolve_left (Ne.symm hne)
    have hcnt := (hf 1).count_edeg_ge_le (d := 4) (by omega)
    have h2 : 2 ≤ {v : Fin (dotTheta 4).n | 4 ≤ edeg (dotTheta 4).graph v}.ncard := by
      let v0 : Fin (dotTheta 4).n := ⟨0, by change 0 < 2 + _; omega⟩
      let v1 : Fin (dotTheta 4).n := ⟨1, by change 1 < 2 + _; omega⟩
      have hv01 : v0 ≠ v1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega
      have hsub : ({v0, v1} : Set _) ⊆ {v | 4 ≤ edeg (dotTheta 4).graph v} := by
        rintro v (rfl | rfl) <;> simp [edeg_dotTheta (by omega : 3 ≤ 4), v0, v1]
      calc 2 = ({v0, v1} : Set _).ncard := (Set.ncard_pair hv01).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle1 : {v : Fin (etwUnivObs j₂ (f 1)).n | 4 ≤ edeg (etwUnivObs j₂ (f 1)).graph v}.ncard
        ≤ 1 := by
      rcases hj2_23 with rfl | rfl
      · exact hfan_cnt4_le1 (by omega) _
      · exact hfan_cnt4_le1 (by omega) _
    change {v : Fin (dotTheta 4).n | 4 ≤ edeg (dotTheta 4).graph v}.ncard ≤ _ at hcnt
    omega
  -- Case F: `j₂ = 1`
  rcases hj2_123 with rfl | hj2_23
  · have hcnt := (hf 1).count_edeg_ge_le (d := 3) (by omega)
    have hge3 : 3 ≤ {v : Fin (etwUnivObs j₁ 1).n | 3 ≤ edeg (etwUnivObs j₁ 1).graph v}.ncard := by
      rcases hj1_23 with rfl | rfl
      · exact hfan4_cnt3_ge3 _
      · exact hfan4_cnt3_ge3 _
    have hle2 : {v : Fin (dotTheta (3 + f 1)).n |
        3 ≤ edeg (dotTheta (3 + f 1)).graph v}.ncard ≤ 2 := by
      let v0 : Fin (dotTheta (3 + f 1)).n := ⟨0, by change 0 < 2 + _; omega⟩
      let v1 : Fin (dotTheta (3 + f 1)).n := ⟨1, by change 1 < 2 + _; omega⟩
      have hsub : {v : Fin (dotTheta (3 + f 1)).n |
          3 ≤ edeg (dotTheta (3 + f 1)).graph v} ⊆ {v0, v1} := by
        intro v hv
        change 3 ≤ edeg (dotTheta (3 + f 1)).graph v at hv
        rw [edeg_dotTheta (by omega)] at hv
        by_cases hlt : v.1 < 2
        · by_cases h0 : v.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by dsimp only [v1]; omega))
        · simp only [hlt, ↓reduceIte] at hv; omega
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    change _ ≤ {v : Fin (dotTheta (3 + f 1)).n |
      3 ≤ edeg (dotTheta (3 + f 1)).graph v}.ncard at hcnt
    omega
  -- Case G: `{j₁, j₂} = {2, 3}` (`tilde(φ)` vs `dot(φ)`).
  rcases hj1_23 with rfl | rfl <;> rcases hj2_23 with rfl | rfl
  · exact hne rfl
  · have hwtp1 : WeakTopMinor (tildeFan 4) (dotFan (3 + f 1)) := hf 1
    have hno := hwtp1.no_adj_edeg_ge_three (weakSubdiv_no_adj_edeg_ge_three (fanGraph (3 + f 1)))
    have hn4 : (fanGraph 4).n = 5 := rfl
    have hm4 : (fanGraph 4).m = 7 := rfl
    let v0 : Fin (tildeFan 4).n := ⟨0, by change 0 < 5 + _; omega⟩
    let v2 : Fin (tildeFan 4).n := ⟨2, by change 2 < 5 + _; omega⟩
    have hadj02 : (tildeFan 4).graph.Adj v0 v2 := by
      refine ((tildeFan 4).graph.adj_iff).mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [v0, v2] at this; omega,
         ⟨1, by change 1 < 7 + _; omega⟩, ?_⟩
      change subdivideEdgesEnds (fanGraph 4) (fanInteriorPathEdges 4) ⟨1, by omega⟩ = s(v0, v2)
      rw [subdivideEdgesEnds_eq]
      have hlt : 1 < (fanGraph 4).m := by omega
      have hnotS : (⟨1, hlt⟩ : Fin (fanGraph 4).m) ∉ fanInteriorPathEdges 4 := by
        rw [mem_fanInteriorPathEdges_iff]; dsimp only; omega
      simp only [hlt, ↓reduceDIte, hnotS]
      have hlink := edgeEnd_isLink (fanGraph 4) ⟨1, hlt⟩
      have hpair : (edgeEndA (fanGraph 4) ⟨1, hlt⟩ = ⟨0, by omega⟩ ∧
          edgeEndB (fanGraph 4) ⟨1, hlt⟩ = ⟨2, by omega⟩) ∨
          (edgeEndA (fanGraph 4) ⟨1, hlt⟩ = ⟨2, by omega⟩ ∧
          edgeEndB (fanGraph 4) ⟨1, hlt⟩ = ⟨0, by omega⟩) :=
        Sym2.eq_iff.mp hlink.ends_eq.symm
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · have hvA := congrArg Fin.val hA; have hvB := congrArg Fin.val hB
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext hvA) (Fin.ext hvB)
      · have hvA := congrArg Fin.val hA; have hvB := congrArg Fin.val hB
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext hvB) (Fin.ext hvA)
    exact hno v0 v2 hadj02
      (by rw [edeg_tildeFan (by omega)]; simp [v0])
      (by rw [edeg_tildeFan (by omega)]; simp [v2])
  · have hwtp1 : WeakTopMinor (dotFan 4) (tildeFan (3 + f 1)) := hf 1
    exact dotFan_four_not_hasApexMaxEdegTwo
      (hwtp1.hasApexMaxEdegTwo (by change 0 < (4 + 1) + _; omega)
        (tildeFan_hasApexMaxEdegTwo (by omega)))
  · exact hne rfl

end Claim2

/-! ### 4. Claim 3: Lower Bound `p_{≤_wtp, A}(G) ≤ etw(G)^2` -/

section Claim3

/-- **Claim 3** (`arXiv:2112.07524`, Section 5): every obstruction `etwUnivObs j i` satisfies
`3 + i ≤ etw (etwUnivObs j i) ^ 2`. -/
theorem claim3_etw_lower_bound (j : Fin 5) (i : ℕ) :
    3 + i ≤ etw (etwUnivObs j i).graph ^ 2 := by
  fin_cases j <;>
    simp only [etwUnivObs_mk_zero, etwUnivObs_mk_one, etwUnivObs_mk_two, etwUnivObs_mk_three,
      etwUnivObs_mk_four]
  · obtain ⟨hconn, hcut⟩ := biconnected_thetaGraph (k := 3 + i) (by omega)
    have h := biconnected_edeg_le_etw_sq (thetaGraph (3 + i)).loopless hconn hcut
      ⟨0, Nat.zero_lt_two⟩
    rwa [edeg_thetaGraph] at h
  · obtain ⟨hconn, hcut⟩ := biconnected_dotTheta (k := 3 + i) (by omega)
    have h := biconnected_edeg_le_etw_sq (dotTheta (3 + i)).loopless hconn hcut
      ⟨0, by change 0 < 2 + _; omega⟩
    rw [edeg_dotTheta (by omega)] at h
    simpa only [show (0 : ℕ) < 2 by omega, ↓reduceIte] using h
  · obtain ⟨hconn, hcut⟩ := biconnected_tildeFan (k := 3 + i) (by omega)
    have h := biconnected_edeg_le_etw_sq (tildeFan (3 + i)).loopless hconn hcut
      ⟨0, by change 0 < (3 + i + 1) + _; omega⟩
    rw [edeg_tildeFan (by omega)] at h
    simpa only [↓reduceIte] using h
  · obtain ⟨hconn, hcut⟩ := biconnected_dotFan (k := 3 + i) (by omega)
    have h := biconnected_edeg_le_etw_sq (dotFan (3 + i)).loopless hconn hcut
      ⟨0, by change 0 < (3 + i + 1) + _; omega⟩
    rw [edeg_dotFan (by omega)] at h
    simpa only [↓reduceIte] using h
  · have h1 := le_treewidth_dotWall (r := 3 + i) (by omega)
    have h2 := treewidth_le_etw (dotWall (3 + i) (by omega)).graph
    have h3 : etw (dotWall (3 + i) (by omega)).graph ≤
        etw (dotWall (3 + i) (by omega)).graph ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    exact h1.trans (h2.trans h3)

/-- Corollary of Claim 3 and Theorem 2: `p_{≤_wtp, A}(G) ≤ etw(G)^2` for every finite loopless
multigraph `G`. -/
theorem familyParam_etwUnivObs_le_etw_sq (G : FinMultigraph) :
    familyParam WeakTopMinor etwUnivObs G ≤ etw G.graph ^ 2 := by
  refine familyParam_le_of_forall_le ?_
  rintro i ⟨j, hwtp⟩
  have h1 := claim3_etw_lower_bound j i
  have h2 := etw_le_of_weakTopMinor hwtp
  have h3 := Nat.pow_le_pow_left h2 2
  omega

end Claim3

end Papers.arxiv_2112_07524
