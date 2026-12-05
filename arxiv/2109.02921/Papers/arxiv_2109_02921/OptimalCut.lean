/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.UpperBoundFlow

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Block Symmetries and Maximal Connected Optimal Cuts in `H_{2k+1}`

This module formalizes the block-reversal and twisting automorphisms of `H_{2k+1}` together with
the maximal connected optimal cut choice and **`Claim 2`** from Section 3
(`goldberg.tex:176-195`).

## Source correspondence (`goldberg.tex`)

* `L176-177`: `BlockSlot.rev`, `BlockSlot.twist`, `ReducedVertex.rev`, `ReducedVertex.twist`,
  `revIso`, `twistIso`, and `Graph.Iso` transfer lemmas (`iso_phiCut_comap`,
  `iso_isOrientableBalancedValuation_comap`, `iso_valuationFlowNumber_comap`,
  `iso_induce_connected_comap`).
* `L188-190`: `exists_optimal_cut_maximal_connected`.
* `Claim 2` (`L191-193`): `connected_compl_of_maximal_optimal_cut`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

/-! ### Block Symmetries (`rev` and `twist`) and `Graph.Iso` Transfers -/

section BlockSymmetries

/-- Block-reversal involution on `BlockSlot`: swaps `a ↔ b`, `c ↔ e`, `f ↔ g`, fixes `d`. -/
@[expose] def BlockSlot.rev : BlockSlot → BlockSlot
  | .a => .b | .b => .a | .c => .e | .d => .d | .e => .c | .f => .g | .g => .f

@[simp] theorem BlockSlot.rev_a : BlockSlot.a.rev = .b := rfl
@[simp] theorem BlockSlot.rev_b : BlockSlot.b.rev = .a := rfl
@[simp] theorem BlockSlot.rev_c : BlockSlot.c.rev = .e := rfl
@[simp] theorem BlockSlot.rev_d : BlockSlot.d.rev = .d := rfl
@[simp] theorem BlockSlot.rev_e : BlockSlot.e.rev = .c := rfl
@[simp] theorem BlockSlot.rev_f : BlockSlot.f.rev = .g := rfl
@[simp] theorem BlockSlot.rev_g : BlockSlot.g.rev = .f := rfl

@[simp] theorem BlockSlot.rev_rev (s : BlockSlot) : s.rev.rev = s := by
  cases s <;> rfl

theorem BlockSlot.rev_inj : Function.Injective BlockSlot.rev :=
  Function.Involutive.injective BlockSlot.rev_rev

@[simp] theorem BlockSlot.rev_eq_iff (s t : BlockSlot) : s.rev = t ↔ s = t.rev :=
  ⟨fun h ↦ by rw [← h, rev_rev], fun h ↦ by rw [h, rev_rev]⟩

/-- Block-twisting involution on `BlockSlot`: swaps `a ↔ g`, `b ↔ f`, fixes `c, d, e`. -/
@[expose] def BlockSlot.twist : BlockSlot → BlockSlot
  | .a => .g | .b => .f | .c => .c | .d => .d | .e => .e | .f => .b | .g => .a

@[simp] theorem BlockSlot.twist_a : BlockSlot.a.twist = .g := rfl
@[simp] theorem BlockSlot.twist_b : BlockSlot.b.twist = .f := rfl
@[simp] theorem BlockSlot.twist_c : BlockSlot.c.twist = .c := rfl
@[simp] theorem BlockSlot.twist_d : BlockSlot.d.twist = .d := rfl
@[simp] theorem BlockSlot.twist_e : BlockSlot.e.twist = .e := rfl
@[simp] theorem BlockSlot.twist_f : BlockSlot.f.twist = .b := rfl
@[simp] theorem BlockSlot.twist_g : BlockSlot.g.twist = .a := rfl

@[simp] theorem BlockSlot.twist_twist (s : BlockSlot) : s.twist.twist = s := by
  cases s <;> rfl

theorem BlockSlot.twist_inj : Function.Injective BlockSlot.twist :=
  Function.Involutive.injective BlockSlot.twist_twist

@[simp] theorem BlockSlot.twist_eq_iff (s t : BlockSlot) : s.twist = t ↔ s = t.twist :=
  ⟨fun h ↦ by rw [← h, twist_twist], fun h ↦ by rw [h, twist_twist]⟩

/-- Global block-reversal involution on `ReducedVertex k`: sends `.block s i` to
`.block s.rev (-i)` and fixes `.center`. -/
@[expose] def ReducedVertex.rev {k : ℕ} : ReducedVertex k → ReducedVertex k
  | .block s i => .block s.rev (-i)
  | .center => .center

@[simp] theorem ReducedVertex.rev_block {k : ℕ} (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (ReducedVertex.block s i).rev = .block s.rev (-i) := rfl

@[simp] theorem ReducedVertex.rev_center {k : ℕ} :
    (ReducedVertex.center : ReducedVertex k).rev = .center := rfl

@[simp] theorem ReducedVertex.rev_rev {k : ℕ} (v : ReducedVertex k) : v.rev.rev = v := by
  cases v <;> simp

theorem ReducedVertex.rev_inj {k : ℕ} : Function.Injective (ReducedVertex.rev (k := k)) :=
  Function.Involutive.injective ReducedVertex.rev_rev

/-- Global block-twisting involution on `ReducedVertex k`: sends `.block s i` to
`.block s.twist (-i)` and fixes `.center`. -/
@[expose] def ReducedVertex.twist {k : ℕ} : ReducedVertex k → ReducedVertex k
  | .block s i => .block s.twist (-i)
  | .center => .center

@[simp] theorem ReducedVertex.twist_block {k : ℕ} (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (ReducedVertex.block s i).twist = .block s.twist (-i) := rfl

@[simp] theorem ReducedVertex.twist_center {k : ℕ} :
    (ReducedVertex.center : ReducedVertex k).twist = .center := rfl

@[simp] theorem ReducedVertex.twist_twist {k : ℕ} (v : ReducedVertex k) :
    v.twist.twist = v := by
  cases v <;> simp

theorem ReducedVertex.twist_inj {k : ℕ} : Function.Injective (ReducedVertex.twist (k := k)) :=
  Function.Involutive.injective ReducedVertex.twist_twist

/-- Global reversal involution on `ReducedEdge k`. -/
@[expose] def reducedEdgeRev {k : ℕ} : ReducedEdge k → ReducedEdge k
  | (.ab, i) => (.ab, -i) | (.ba, i) => (.ba, -i - 1) | (.ae, i) => (.bc, -i)
  | (.bc, i) => (.ae, -i) | (.cd, i) => (.de, -i) | (.de, i) => (.cd, -i)
  | (.cf, i) => (.eg, -i) | (.eg, i) => (.cf, -i) | (.fg, i) => (.fg, -i)
  | (.gf, i) => (.gf, -i - 1) | (.dh, i) => (.dh, -i)

private theorem reducedEdgeRev_rev {k : ℕ} (e : ReducedEdge k) :
    reducedEdgeRev (reducedEdgeRev e) = e := by
  rcases e with ⟨es, i⟩
  cases es <;> simp [reducedEdgeRev, neg_sub]

/-- Global twisting involution on `ReducedEdge k`. -/
@[expose] def reducedEdgeTwist {k : ℕ} : ReducedEdge k → ReducedEdge k
  | (.ab, i) => (.fg, -i) | (.fg, i) => (.ab, -i) | (.ba, i) => (.gf, -i - 1)
  | (.gf, i) => (.ba, -i - 1) | (.ae, i) => (.eg, -i) | (.eg, i) => (.ae, -i)
  | (.bc, i) => (.cf, -i) | (.cf, i) => (.bc, -i) | (.cd, i) => (.cd, -i)
  | (.de, i) => (.de, -i) | (.dh, i) => (.dh, -i)

private theorem reducedEdgeTwist_twist {k : ℕ} (e : ReducedEdge k) :
    reducedEdgeTwist (reducedEdgeTwist e) = e := by
  rcases e with ⟨es, i⟩
  cases es <;> simp [reducedEdgeTwist, neg_sub]

private theorem reducedEnds_rev {k : ℕ} (e : ReducedEdge k) :
    s((reducedEnds (reducedEdgeRev e)).1, (reducedEnds (reducedEdgeRev e)).2) =
      s((reducedEnds e).1.rev, (reducedEnds e).2.rev) := by
  rcases e with ⟨es, i⟩
  cases es <;> simp [reducedEdgeRev, BlockSlot.rev, ReducedVertex.rev,
    sub_eq_add_neg, add_comm]

private theorem reducedEnds_twist {k : ℕ} (e : ReducedEdge k) :
    s((reducedEnds (reducedEdgeTwist e)).1, (reducedEnds (reducedEdgeTwist e)).2) =
      s((reducedEnds e).1.twist, (reducedEnds e).2.twist) := by
  rcases e with ⟨es, i⟩
  cases es <;> simp [reducedEdgeTwist, BlockSlot.twist, ReducedVertex.twist,
    sub_eq_add_neg, add_comm]

/-- Block-reversal automorphism of `H_{2k+1}` (`goldberg.tex:177`). -/
def revIso (k : ℕ) : (reducedGoldbergGraph k).Iso (reducedGoldbergGraph k) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v.1.rev, by simp⟩
      invFun := fun v ↦ ⟨v.1.rev, by simp⟩
      left_inv := fun v ↦ Subtype.ext (ReducedVertex.rev_rev v.1)
      right_inv := fun v ↦ Subtype.ext (ReducedVertex.rev_rev v.1) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨reducedEdgeRev e.1, by simp⟩
      invFun := fun e ↦ ⟨reducedEdgeRev e.1, by simp⟩
      left_inv := fun e ↦ Subtype.ext (reducedEdgeRev_rev e.1)
      right_inv := fun e ↦ Subtype.ext (reducedEdgeRev_rev e.1) }
  map_isLink_iff := fun e x y ↦ by
    simp only [isLink_reducedGoldbergGraph_iff, Equiv.coe_fn_mk, reducedEnds_rev]
    constructor
    · intro h
      have h' : s(x.1.rev.rev, y.1.rev.rev) =
          s((reducedEnds e.1).1.rev.rev, (reducedEnds e.1).2.rev.rev) := by
        have := congrArg (Sym2.map ReducedVertex.rev) h
        simpa [Sym2.map_mk] using this
      simpa [ReducedVertex.rev_rev] using h'
    · intro h
      have := congrArg (Sym2.map ReducedVertex.rev) h
      simpa [Sym2.map_mk] using this

@[simp] theorem revIso_vertexEquiv_apply {k : ℕ} (v : V(reducedGoldbergGraph k)) :
    ((revIso k).vertexEquiv v).1 = v.1.rev := by
  unfold revIso; rfl

@[simp] theorem revIso_vertexEquiv_symm_apply {k : ℕ} (v : V(reducedGoldbergGraph k)) :
    ((revIso k).vertexEquiv.symm v).1 = v.1.rev := by
  unfold revIso; rfl

@[simp] theorem revIso_mem_mapVertexSet_iff {k : ℕ} (S : Set (ReducedVertex k))
    (v : ReducedVertex k) :
    v ∈ (revIso k).mapVertexSet S ↔ v.rev ∈ S := by
  have hv : v ∈ V(reducedGoldbergGraph k) := by simp
  rw [(revIso k).mem_mapVertexSet_iff S ⟨v, hv⟩, revIso_vertexEquiv_symm_apply]

/-- Block-twisting automorphism of `H_{2k+1}` (`goldberg.tex:177`). -/
def twistIso (k : ℕ) : (reducedGoldbergGraph k).Iso (reducedGoldbergGraph k) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨v.1.twist, by simp⟩
      invFun := fun v ↦ ⟨v.1.twist, by simp⟩
      left_inv := fun v ↦ Subtype.ext (ReducedVertex.twist_twist v.1)
      right_inv := fun v ↦ Subtype.ext (ReducedVertex.twist_twist v.1) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨reducedEdgeTwist e.1, by simp⟩
      invFun := fun e ↦ ⟨reducedEdgeTwist e.1, by simp⟩
      left_inv := fun e ↦ Subtype.ext (reducedEdgeTwist_twist e.1)
      right_inv := fun e ↦ Subtype.ext (reducedEdgeTwist_twist e.1) }
  map_isLink_iff := fun e x y ↦ by
    simp only [isLink_reducedGoldbergGraph_iff, Equiv.coe_fn_mk, reducedEnds_twist]
    constructor
    · intro h
      have h' : s(x.1.twist.twist, y.1.twist.twist) =
          s((reducedEnds e.1).1.twist.twist, (reducedEnds e.1).2.twist.twist) := by
        have := congrArg (Sym2.map ReducedVertex.twist) h
        simpa [Sym2.map_mk] using this
      simpa [ReducedVertex.twist_twist] using h'
    · intro h
      have := congrArg (Sym2.map ReducedVertex.twist) h
      simpa [Sym2.map_mk] using this

@[simp] theorem twistIso_vertexEquiv_apply {k : ℕ} (v : V(reducedGoldbergGraph k)) :
    ((twistIso k).vertexEquiv v).1 = v.1.twist := by
  unfold twistIso; rfl

@[simp] theorem twistIso_vertexEquiv_symm_apply {k : ℕ} (v : V(reducedGoldbergGraph k)) :
    ((twistIso k).vertexEquiv.symm v).1 = v.1.twist := by
  unfold twistIso; rfl

@[simp] theorem twistIso_mem_mapVertexSet_iff {k : ℕ} (S : Set (ReducedVertex k))
    (v : ReducedVertex k) :
    v ∈ (twistIso k).mapVertexSet S ↔ v.twist ∈ S := by
  have hv : v ∈ V(reducedGoldbergGraph k) := by simp
  rw [(twistIso k).mem_mapVertexSet_iff S ⟨v, hv⟩, twistIso_vertexEquiv_symm_apply]

section IsoTransfer

private theorem iso_comap_vertexSum {α β : Type*} {G : Graph α β} [Finite V(G)]
    (f : G.Iso G) (hV : V(G) = Set.univ) (b : α → ℤ) (S : Set α) :
    G.vertexSum (fun x ↦ b (f.vertexEquiv ⟨x, hV ▸ Set.mem_univ x⟩).1) S =
      G.vertexSum b (f.mapVertexSet S) := by
  classical
  let _ := Fintype.ofFinite V(G)
  rw [Graph.vertexSum_def, Graph.vertexSum_def]
  refine Finset.sum_bij (fun (v : V(G)) _ ↦ f.vertexEquiv v)
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f.mem_mapVertexSet_iff]
      simpa using hv)
    (fun _ _ _ _ h ↦ f.vertexEquiv.injective h)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f.mem_mapVertexSet_iff] at hw
      exact ⟨f.vertexEquiv.symm w, by simpa using hw, by simp⟩)
    fun _ _ ↦ rfl

private theorem iso_ncard_edgeCut_mapVertexSet {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (f : G.Iso H) (S : Set α) :
    (H.edgeCut (f.mapVertexSet S)).ncard = (G.edgeCut S).ncard := by
  rw [← f.mapEdgeSet_edgeCut]
  symm
  refine Set.ncard_congr
    (fun e he ↦ (f.edgeEquiv ⟨e, G.edgeCut_subset_edgeSet he⟩ : β'))
    (fun e he ↦ by
      rw [f.mem_mapEdgeSet_iff (G.edgeCut S)
        ⟨(f.edgeEquiv ⟨e, G.edgeCut_subset_edgeSet he⟩ : β'),
          (f.edgeEquiv ⟨e, G.edgeCut_subset_edgeSet he⟩).2⟩]
      simpa using he)
    (fun e₁ e₂ he₁ he₂ heq ↦ by
      have hinj : f.edgeEquiv ⟨e₁, G.edgeCut_subset_edgeSet he₁⟩ =
          f.edgeEquiv ⟨e₂, G.edgeCut_subset_edgeSet he₂⟩ := Subtype.ext heq
      exact congrArg Subtype.val (f.edgeEquiv.injective hinj))
    (fun e' he' ↦ by
      have he'E : e' ∈ E(H) := f.mapEdgeSet_subset_edgeSet (G.edgeCut S) he'
      have hmem := (f.mem_mapEdgeSet_iff (G.edgeCut S) ⟨e', he'E⟩).mp he'
      refine ⟨(f.edgeEquiv.symm ⟨e', he'E⟩).1, hmem, ?_⟩
      simp)

theorem iso_phiCut_comap {α β : Type*} {G : Graph α β} [Finite V(G)] (f : G.Iso G)
    (hV : V(G) = Set.univ) (b : α → ℤ) (S : Set α) :
    G.phiCut (fun x ↦ b (f.vertexEquiv ⟨x, hV ▸ Set.mem_univ x⟩).1) S =
      G.phiCut b (f.mapVertexSet S) := by
  rw [Graph.phiCut_def, Graph.phiCut_def, iso_comap_vertexSum f hV b S,
    ← iso_ncard_edgeCut_mapVertexSet f S]

theorem iso_isOrientableBalancedValuation_comap {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (f : G.Iso G) (hV : V(G) = Set.univ) {b : α → ℤ}
    (hb : G.IsOrientableBalancedValuation b) :
    G.IsOrientableBalancedValuation
      (fun x ↦ b (f.vertexEquiv ⟨x, hV ▸ Set.mem_univ x⟩).1) := by
  have hV_set : f.mapVertexSet V(G) = V(G) := by
    rw [hV]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [f.mem_mapVertexSet_iff Set.univ ⟨x, hV ▸ Set.mem_univ x⟩]
    exact Set.mem_univ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [iso_comap_vertexSum f hV, hV_set]
    exact hb.isBalancedValuation.vertexSum_vertexSet
  · intro S
    rw [iso_comap_vertexSum f hV, ← iso_ncard_edgeCut_mapVertexSet f S]
    exact hb.isBalancedValuation.vertexSum_le_ncard_edgeCut _
  · intro v hv
    have hv' : (f.vertexEquiv ⟨v, hv⟩ : α) ∈ V(G) := (f.vertexEquiv ⟨v, hv⟩).2
    have hsing : f.mapVertexSet {v} = {(f.vertexEquiv ⟨v, hv⟩ : α)} :=
      f.mapVertexSet_singleton ⟨v, hv⟩
    have hcut : (G.edgeCut {v}).ncard = (G.edgeCut {(f.vertexEquiv ⟨v, hv⟩ : α)}).ncard := by
      rw [← hsing, iso_ncard_edgeCut_mapVertexSet]
    rw [hcut]
    exact hb.isBalancedValuation.modEq_ncard_edgeCut_singleton _ hv'
  · intro S hS
    rw [iso_comap_vertexSum f hV, ← iso_ncard_edgeCut_mapVertexSet f S]
    refine hb.vertexSum_lt_ncard_edgeCut _ ?_
    rw [← f.mapEdgeSet_edgeCut]
    exact (f.mapEdgeSet_nonempty_iff G.edgeCut_subset_edgeSet).mpr hS

theorem iso_valuationFlowNumber_comap {α β : Type*} {G : Graph α β}
    [Finite V(G)] (f : G.Iso G) (hV : V(G) = Set.univ) (b : α → ℤ) :
    G.valuationFlowNumber (fun x ↦ b (f.vertexEquiv ⟨x, hV ▸ Set.mem_univ x⟩).1) =
      G.valuationFlowNumber b := by
  have hsurj : ∀ T : Set α, ∃ S : Set α, f.mapVertexSet S = T ∩ V(G) := fun T ↦
    ⟨f.symm.mapVertexSet T, by
      rw [← Graph.Iso.mapVertexSet_trans, f.symm_trans_self, Graph.Iso.mapVertexSet_refl]⟩
  simp only [Graph.valuationFlowNumber_def]
  congr 1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun ⟨S, hS, hEq⟩ ↦ ?_, fun ⟨T, hT, hEq⟩ ↦ ?_⟩
  · refine ⟨f.mapVertexSet S, ?_, ?_⟩
    · rw [← f.mapEdgeSet_edgeCut]
      exact (f.mapEdgeSet_nonempty_iff G.edgeCut_subset_edgeSet).mpr hS
    · rw [← iso_phiCut_comap f hV b S, hEq]
  · obtain ⟨S, hST⟩ := hsurj T
    refine ⟨S, ?_, ?_⟩
    · have hcut : G.edgeCut (f.mapVertexSet S) = G.edgeCut T := by
        rw [hST, hV, Set.inter_univ]
      rw [← f.mapEdgeSet_nonempty_iff G.edgeCut_subset_edgeSet, f.mapEdgeSet_edgeCut, hcut]
      exact hT
    · have hphi : G.phiCut b (f.mapVertexSet S) = G.phiCut b T := by
        rw [hST, hV, Set.inter_univ]
      rw [iso_phiCut_comap f hV b S, hphi, hEq]

theorem iso_induce_connected_comap {α β : Type*} {G : Graph α β} (f : G.Iso G)
    (hV : V(G) = Set.univ) (S : Set α) :
    (G.induce S).Connected ↔ (G.induce (f.mapVertexSet S)).Connected := by
  have hS : S ⊆ V(G) := hV ▸ Set.subset_univ S
  have hmem_iff : ∀ x (hx : x ∈ V(G)),
      (f.vertexEquiv ⟨x, hx⟩).1 ∈ f.mapVertexSet S ↔ x ∈ S := fun x hx ↦ by
    have hV' : (f.vertexEquiv ⟨x, hx⟩).1 ∈ V(G) := (f.vertexEquiv ⟨x, hx⟩).2
    change (f.vertexEquiv ⟨x, hx⟩).1 ∈ f.mapVertexSet S ↔ _
    rw [f.mem_mapVertexSet_iff S ⟨_, hV'⟩]
    simp
  have hmem_symm_iff : ∀ y (hy : y ∈ V(G)),
      (f.vertexEquiv.symm ⟨y, hy⟩).1 ∈ S ↔ y ∈ f.mapVertexSet S := fun y hy ↦ by
    rw [f.mem_mapVertexSet_iff S ⟨y, hy⟩]
  let φ : (G.induce S).Iso (G.induce (f.mapVertexSet S)) :=
    { vertexEquiv :=
        { toFun := fun v ↦ ⟨(f.vertexEquiv ⟨v.1, hS v.2⟩).1,
            (hmem_iff v.1 (hS v.2)).mpr v.2⟩
          invFun := fun w ↦ ⟨(f.vertexEquiv.symm ⟨w.1, hV ▸ Set.mem_univ _⟩).1,
            (hmem_symm_iff w.1 (hV ▸ Set.mem_univ _)).mpr w.2⟩
          left_inv := fun v ↦ Subtype.ext (by simp)
          right_inv := fun w ↦ Subtype.ext (by simp) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨(f.edgeEquiv ⟨e.1, (G.induce_le hS).edgeSet_mono e.2⟩).1, by
            let e₀ : β := e.1
            have he : e₀ ∈ E(G.induce S) := e.2
            rw [Graph.edgeSet_induce] at he
            change (f.edgeEquiv ⟨e₀, (G.induce_le hS).edgeSet_mono e.2⟩).1 ∈
              E(G.induce (f.mapVertexSet S))
            rw [Graph.edgeSet_induce]
            obtain ⟨x, y, hxy, hx, hy⟩ := he
            exact ⟨(f.vertexEquiv ⟨x, hS hx⟩).1, (f.vertexEquiv ⟨y, hS hy⟩).1,
              f.map_isLink hxy, (hmem_iff x (hS hx)).mpr hx, (hmem_iff y (hS hy)).mpr hy⟩⟩
          invFun := fun e ↦ ⟨(f.edgeEquiv.symm ⟨e.1,
              (G.induce_le (f.mapVertexSet_subset_vertexSet S)).edgeSet_mono e.2⟩).1, by
            let e₀ : β := e.1
            have he : e₀ ∈ E(G.induce (f.mapVertexSet S)) := e.2
            rw [Graph.edgeSet_induce] at he
            change (f.edgeEquiv.symm
              ⟨e₀, (G.induce_le (f.mapVertexSet_subset_vertexSet S)).edgeSet_mono e.2⟩).1 ∈
              E(G.induce S)
            rw [Graph.edgeSet_induce]
            obtain ⟨x, y, hxy, hx, hy⟩ := he
            refine ⟨(f.vertexEquiv.symm ⟨x, hV ▸ Set.mem_univ _⟩).1,
              (f.vertexEquiv.symm ⟨y, hV ▸ Set.mem_univ _⟩).1,
              ?_, (hmem_symm_iff x _).mpr hx, (hmem_symm_iff y _).mpr hy⟩
            simpa [Graph.Iso.symm_vertexEquiv] using f.symm.map_isLink hxy⟩
          left_inv := fun e ↦ Subtype.ext (by simp)
          right_inv := fun e ↦ Subtype.ext (by simp) }
      map_isLink_iff := fun e x y ↦ by
        simp only [Graph.induce_isLink, Equiv.coe_fn_mk]
        have hx' : (f.vertexEquiv ⟨x.1, hS x.2⟩).1 ∈ f.mapVertexSet S :=
          (hmem_iff x.1 (hS x.2)).mpr x.2
        have hy' : (f.vertexEquiv ⟨y.1, hS y.2⟩).1 ∈ f.mapVertexSet S :=
          (hmem_iff y.1 (hS y.2)).mpr y.2
        constructor
        · rintro ⟨hlink, _, _⟩
          have h1 := f.map_isLink_iff ⟨e.1, (G.induce_le hS).edgeSet_mono e.2⟩
            ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩
          exact ⟨h1.mp hlink, x.2, y.2⟩
        · rintro ⟨hlink, _, _⟩
          have h1 := (f.map_isLink_iff ⟨e.1, (G.induce_le hS).edgeSet_mono e.2⟩
            ⟨x.1, hS x.2⟩ ⟨y.1, hS y.2⟩).mpr hlink
          exact ⟨h1, hx', hy'⟩ }
  exact φ.connected_iff.symm

end IsoTransfer

end BlockSymmetries

/-! ### Optimal Cut Choice and `Claim 2` -/

section OptimalCut

/-- Existence of an orientable balanced valuation `b'` (with `φ(b') = φ(b)`) and an optimal cut
`S` containing `.center` such that `H[S]` is connected, `∂(S) ≥ 4k + 9`, and `|S|` is maximal
among all connected optimal cuts containing `.center` (`goldberg.tex:188-190`). -/
theorem exists_optimal_cut_maximal_connected {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1)) :
    ∃ (b' : ReducedVertex k → ℤ) (S : Set (ReducedVertex k)),
      (reducedGoldbergGraph k).IsOrientableBalancedValuation b' ∧
        (reducedGoldbergGraph k).valuationFlowNumber b' =
          (reducedGoldbergGraph k).valuationFlowNumber b ∧
        ((reducedGoldbergGraph k).edgeCut S).Nonempty ∧
        (reducedGoldbergGraph k).phiCut b' S = (reducedGoldbergGraph k).valuationFlowNumber b' ∧
        ReducedVertex.center ∈ S ∧
        ((reducedGoldbergGraph k).induce S).Connected ∧
        4 * k + 9 ≤ ((reducedGoldbergGraph k).edgeCut S).ncard ∧
        (∀ S' : Set (ReducedVertex k),
          ((reducedGoldbergGraph k).edgeCut S').Nonempty →
          (reducedGoldbergGraph k).phiCut b' S' = (reducedGoldbergGraph k).valuationFlowNumber b' →
          ReducedVertex.center ∈ S' →
          ((reducedGoldbergGraph k).induce S').Connected →
          S'.ncard ≤ S.ncard) := by
  classical
  let H := reducedGoldbergGraph k
  have hE_ne : E(H).Nonempty := ⟨(.dh, 0), by simp [H]⟩
  have h2le : 2 ≤ H.valuationFlowNumber b := Graph.two_le_valuationFlowNumber_of_loopless hE_ne hb
  let C : Finset (Finset (ReducedVertex k)) :=
    Finset.univ.filter fun F : Finset (ReducedVertex k) ↦
      (H.edgeCut (F : Set (ReducedVertex k))).Nonempty
  have hC_ne : C.Nonempty := by
    refine ⟨{.center}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨(.dh, 0), Graph.mem_edgeCut_iff.mpr ⟨.center, .block .d 0, ?_, by simp, ?_⟩⟩
    · simp [H, Sym2.eq_swap]
    · simp
  obtain ⟨F₀, hF₀_mem, hF₀_max⟩ :=
    C.exists_max_image (fun F ↦ H.phiCut b (F : Set (ReducedVertex k))) hC_ne
  have hF₀_cut : (H.edgeCut (F₀ : Set (ReducedVertex k))).Nonempty :=
    (Finset.mem_filter.mp hF₀_mem).2
  have hF₀_eq : H.phiCut b (F₀ : Set (ReducedVertex k)) = H.valuationFlowNumber b := by
    apply le_antisymm (Graph.phiCut_le_valuationFlowNumber b hF₀_cut)
    rw [Graph.valuationFlowNumber_def]
    refine csSup_le (Set.insert_nonempty 1 _) ?_
    rintro r (rfl | ⟨S, hS, rfl⟩)
    · rw [Graph.phiCut_def]
      have hden : (0 : ℝ) < ((H.edgeCut (F₀ : Set (ReducedVertex k))).ncard : ℝ) -
          (H.vertexSum b (F₀ : Set (ReducedVertex k)) : ℝ) := by
        exact_mod_cast (Int.sub_pos.mpr (hb.vertexSum_lt_ncard_edgeCut _ hF₀_cut))
      have hnum : (0 : ℝ) ≤ ((H.edgeCut (F₀ : Set (ReducedVertex k))).ncard : ℝ) +
          (H.vertexSum b (F₀ : Set (ReducedVertex k)) : ℝ) := by
        have hneg : -H.vertexSum b (F₀ : Set (ReducedVertex k)) ≤
            ((H.edgeCut (F₀ : Set (ReducedVertex k))).ncard : ℤ) := by
          have h0 := hb.neg.isBalancedValuation.vertexSum_le_ncard_edgeCut
            (F₀ : Set (ReducedVertex k))
          rw [Graph.vertexSum_neg] at h0
          exact h0
        exact_mod_cast (by omega : 0 ≤ ((H.edgeCut (F₀ : Set (ReducedVertex k))).ncard : ℤ) +
          H.vertexSum b (F₀ : Set (ReducedVertex k)))
      linarith [div_nonneg hnum hden.le]
    · let FS : Finset (ReducedVertex k) := Finset.univ.filter fun v ↦ v ∈ S
      have hFS_set : (FS : Set (ReducedVertex k)) = S := by ext v; simp [FS]
      have hFS_mem : FS ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hFS_set]⟩
      simpa [hFS_set] using hF₀_max FS hFS_mem
  have hex_center : ∃ (b' : ReducedVertex k → ℤ) (S₀ : Set (ReducedVertex k)),
      H.IsOrientableBalancedValuation b' ∧
        H.valuationFlowNumber b' = H.valuationFlowNumber b ∧
        (H.edgeCut S₀).Nonempty ∧
        H.phiCut b' S₀ = H.valuationFlowNumber b' ∧
        ReducedVertex.center ∈ S₀ := by
    by_cases hc : ReducedVertex.center ∈ (F₀ : Set (ReducedVertex k))
    · exact ⟨b, (F₀ : Set (ReducedVertex k)), hb, rfl, hF₀_cut, hF₀_eq, hc⟩
    · refine ⟨-b, V(H) \ (F₀ : Set (ReducedVertex k)), hb.neg,
        valuationFlowNumber_neg_eq hb.isBalancedValuation, ?_, ?_, ⟨by simp [H], hc⟩⟩
      · simpa [Graph.edgeCut_vertexSet_diff] using hF₀_cut
      · rw [← phiCut_complement hb.isBalancedValuation (F₀ : Set (ReducedVertex k)), hF₀_eq,
          valuationFlowNumber_neg_eq hb.isBalancedValuation]
  obtain ⟨b', S₀, hb', hval_eq, hS₀_cut, hS₀_eq, hc₀⟩ := hex_center
  let compC := (H.induce S₀).connectedComponentOf .center (by simpa using hc₀)
  let S₁ : Set (ReducedVertex k) := V(compC.1)
  have hc₁ : ReducedVertex.center ∈ S₁ :=
    Graph.mem_vertexSet_connectedComponentOf_self (G := H.induce S₀) (by simpa using hc₀)
  have hS₁_sub : S₁ ⊆ S₀ := fun x hx ↦ by
    have := compC.property.le.vertexSet_mono hx
    simpa [H] using this
  have hS₁_conn : (H.induce S₁).Connected := by
    have hcomp_eq : compC.1 = H.induce S₁ := by
      have hind := compC.property.isClosedSubgraph.isInducedSubgraph
      refine Graph.ext rfl fun e x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact ⟨(h.mono compC.property.le).1, h.left_mem, h.right_mem⟩
      · exact hind.isLink_of_mem_mem ⟨h.1, hS₁_sub h.2.1, hS₁_sub h.2.2⟩ h.2.1 h.2.2
    rw [← hcomp_eq]
    exact compC.property.connected
  have hS₁_cut_eq : (H.edgeCut S₁).Nonempty ∧ H.phiCut b' S₁ = H.valuationFlowNumber b' := by
    let B := S₀ \ S₁
    by_cases hB : B.Nonempty
    · have hno : ∀ e x y, H.IsLink e x y → x ∈ S₁ → y ∈ B → False := by
        intro e x y hlink hx hy
        have hind_link : (H.induce S₀).IsLink e x y := ⟨hlink, hS₁_sub hx, hy.1⟩
        have hreach : (H.induce S₀).Reachable .center y :=
          ((Graph.mem_vertexSet_connectedComponentOf_iff (G := H.induce S₀)
            (by simpa using hc₀)).mp hx).trans hind_link.reachable
        exact hy.2 ((Graph.mem_vertexSet_connectedComponentOf_iff (G := H.induce S₀)
          (by simpa using hc₀)).mpr hreach)
      have hdisj : Disjoint S₁ B := disjoint_sdiff_self_right
      have hunion : S₁ ∪ B = S₀ ∩ V(H) := by
        rw [vertexSet_reducedGoldbergGraph, Set.inter_univ]
        exact Set.union_sdiff_cancel hS₁_sub
      have ⟨a, ha⟩ := hB
      have hS₁_cut : (H.edgeCut S₁).Nonempty :=
        ((reducedGoldbergGraph_connected k).reachable (by simp) (by simp)).edgeCut_nonempty
          hc₁ (fun h ↦ ha.2 h)
      exact ⟨hS₁_cut, (phiCut_eq_of_partition_of_connected (reducedGoldbergGraph_connected k) hb'
        hS₀_cut hS₀_eq (by simp) (by simp) ⟨.center, hc₁⟩ hB hdisj hunion hno).1⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      have heq : S₁ = S₀ := Set.Subset.antisymm hS₁_sub (Set.sdiff_eq_empty.mp hB)
      rw [heq]
      exact ⟨hS₀_cut, hS₀_eq⟩
  let Good : Finset (Finset (ReducedVertex k)) :=
    Finset.univ.filter fun F : Finset (ReducedVertex k) ↦
      (H.edgeCut (F : Set (ReducedVertex k))).Nonempty ∧
        H.phiCut b' (F : Set (ReducedVertex k)) = H.valuationFlowNumber b' ∧
        ReducedVertex.center ∈ (F : Set (ReducedVertex k)) ∧
        (H.induce (F : Set (ReducedVertex k))).Connected
  let F₁ : Finset (ReducedVertex k) := Finset.univ.filter fun v ↦ v ∈ S₁
  have hF₁_set : (F₁ : Set (ReducedVertex k)) = S₁ := by ext v; simp [F₁]
  have hGood_ne : Good.Nonempty := ⟨F₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hF₁_set]; exact ⟨hS₁_cut_eq.1, hS₁_cut_eq.2, hc₁, hS₁_conn⟩⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Good.exists_max_image Finset.card hGood_ne
  obtain ⟨_, hF_cut, hF_eq, hF_center, hF_conn⟩ := Finset.mem_filter.mp hF_mem
  have hval' : H.valuationFlowNumber b' < 4 + 1 / ((k : ℝ) + 1) := by rwa [hval_eq]
  refine ⟨b', (F : Set (ReducedVertex k)), hb', hval_eq, hF_cut, hF_eq, hF_center, hF_conn,
    ncard_edgeCut_ge_four_mul_add_nine hk hb' hval' hF_cut hF_eq, fun S' h1 h2 h3 h4 ↦ ?_⟩
  let F' : Finset (ReducedVertex k) := Finset.univ.filter fun v ↦ v ∈ S'
  have hF'_set : (F' : Set (ReducedVertex k)) = S' := by ext v; simp [F']
  have hF'_mem : F' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hF'_set]; exact ⟨h1, h2, h3, h4⟩⟩
  simpa [← hF'_set, Set.ncard_coe_finset] using hF_max F' hF'_mem

/-- **`Claim 2` (`goldberg.tex:191-193`)**: if `S` is a maximal connected
optimal cut containing `.center`, then `H_{2k+1}[V \ S]` is connected. -/
theorem connected_compl_of_maximal_optimal_cut {k : ℕ}
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    {S : Set (ReducedVertex k)}
    (hS_cut : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b)
    (hcenter : ReducedVertex.center ∈ S)
    (hS_conn : ((reducedGoldbergGraph k).induce S).Connected)
    (hS_max : ∀ S' : Set (ReducedVertex k),
      ((reducedGoldbergGraph k).edgeCut S').Nonempty →
      (reducedGoldbergGraph k).phiCut b S' = (reducedGoldbergGraph k).valuationFlowNumber b →
      ReducedVertex.center ∈ S' →
      ((reducedGoldbergGraph k).induce S').Connected →
      S'.ncard ≤ S.ncard) :
    ((reducedGoldbergGraph k).induce (V(reducedGoldbergGraph k) \ S)).Connected := by
  let H := reducedGoldbergGraph k
  let U := V(H) \ S
  have hU_ne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hV : V(H) ⊆ S := Set.sdiff_eq_empty.mp h
    have he : H.edgeCut S = ∅ := by
      ext e
      simp only [Graph.mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hxy, _, hy⟩
      exact hy (hV hxy.right_mem)
    exact hS_cut.ne_empty he
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨by simpa [H, U] using hU_ne, fun x y hx hy ↦ ?_⟩
  by_contra hnr
  let compX := (H.induce U).connectedComponentOf x hx
  let A : Set (ReducedVertex k) := V(compX.1)
  let B : Set (ReducedVertex k) := U \ A
  have hA_sub : A ⊆ U := fun z hz ↦ by
    have := compX.property.le.vertexSet_mono hz
    simpa [H] using this
  have hxA : x ∈ A := Graph.mem_vertexSet_connectedComponentOf_self (G := H.induce U) hx
  have hyU : y ∈ U := by simpa [H, U] using hy
  have hyB : y ∈ B := ⟨hyU, fun hyA ↦
    hnr ((Graph.mem_vertexSet_connectedComponentOf_iff (G := H.induce U) hx).mp hyA)⟩
  have hno : ∀ e u v, H.IsLink e u v → u ∈ A → v ∈ B → False := fun e u v hlink hu hv ↦
    hv.2 ((Graph.mem_vertexSet_connectedComponentOf_iff (G := H.induce U) hx).mpr
      (((Graph.mem_vertexSet_connectedComponentOf_iff (G := H.induce U) hx).mp hu).trans
        (Graph.IsLink.reachable ⟨hlink, hA_sub hu, hv.1⟩)))
  have hphiB := (phiCut_compl_eq_of_partition_of_connected (reducedGoldbergGraph_connected k) hb
    hS_cut hS_eq ⟨x, hxA⟩ ⟨y, hyB⟩ disjoint_sdiff_self_right
    (Set.union_sdiff_cancel hA_sub) hno).1
  let S' := V(H) \ A
  have hS'_sub : S ⊆ S' := fun z hz ↦ ⟨by simp [H], fun hzA ↦ (hA_sub hzA).2 hz⟩
  have hB_sub_S' : B ⊆ S' := fun z hz ↦ ⟨hz.1.1, fun hzA ↦ hz.2 hzA⟩
  have hS'_cut : (H.edgeCut S').Nonempty :=
    ((reducedGoldbergGraph_connected k).reachable (by simp) (by simp)).edgeCut_nonempty
      (hS'_sub hcenter) (fun h ↦ h.2 hxA)
  have hc' : ReducedVertex.center ∈ S' := hS'_sub hcenter
  have hS'_conn : (H.induce S').Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨.center, by simpa using hc'⟩, fun u v hu hv ↦ ?_⟩
    have h_walk : ∀ {z dst : ReducedVertex k}, H.Walk z dst → dst ∈ S → z ∈ S' →
        ∃ s ∈ S, (H.induce S').Reachable z s := by
      intro z dst w hdst
      induction w with
      | nil => exact fun hz ↦ ⟨_, hdst, Graph.Reachable.refl (by simpa using hz)⟩
      | @cons u₀ m _ e hlink _ ih =>
        intro hu₀
        by_cases hmS : m ∈ S
        · exact ⟨m, hmS, Graph.IsLink.reachable ⟨hlink, hu₀, hS'_sub hmS⟩⟩
        · by_cases hu₀S : u₀ ∈ S
          · exact ⟨u₀, hu₀S, Graph.Reachable.refl (by simpa using hu₀)⟩
          · have hu₀B : u₀ ∈ B := ⟨⟨hu₀.1, hu₀S⟩, hu₀.2⟩
            have hmA : m ∉ A := fun hmA ↦ hno e m u₀ hlink.symm hmA hu₀B
            obtain ⟨s, hsS, hms⟩ := ih hdst ⟨hlink.right_mem, hmA⟩
            have h' : (H.induce S').IsLink e u₀ m := ⟨hlink, hu₀, ⟨hlink.right_mem, hmA⟩⟩
            exact ⟨s, hsS, h'.reachable.trans hms⟩
    have h_to_S : ∀ z ∈ S', ∃ s ∈ S, (H.induce S').Reachable z s := fun z hz ↦ by
      obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp
        ((reducedGoldbergGraph_connected k).reachable hz.1 (by simp))
      exact h_walk w hcenter hz
    obtain ⟨su, hsuS, hus⟩ := h_to_S u (by simpa using hu)
    obtain ⟨sv, hsvS, hvs⟩ := h_to_S v (by simpa using hv)
    have hle_ind : H.induce S ≤ H.induce S' :=
      Graph.isSubgraph_iff_le.mp ⟨hS'_sub, fun _ _ _ h ↦ ⟨h.1, hS'_sub h.2.1, hS'_sub h.2.2⟩⟩
    have hsu_sv : (H.induce S').Reachable su sv :=
      (hS_conn.reachable (by simpa using hsuS) (by simpa using hsvS)).mono hle_ind
    exact hus.trans (hsu_sv.trans hvs.symm)
  have hlt : S.ncard < S'.ncard :=
    Set.ncard_lt_ncard ⟨hS'_sub, fun hsub ↦ hyB.1.2 (hsub (hB_sub_S' hyB))⟩ (Set.toFinite _)
  have hle := hS_max S' hS'_cut hphiB hc' hS'_conn
  omega

end OptimalCut

end Papers.arxiv_2109_02921
