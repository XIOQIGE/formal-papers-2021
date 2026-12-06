module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.PolyTimeBFS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Kruskal MST, Bottleneck Cut Property, and Longest Edge Selection

This module builds on `PolyTimeBFS` to provide uniform polynomial-time (`ComputableInPolyTime`)
Kruskal spanning tree construction and longest-edge selection on encoded finite metric distance
matrices (`KCenter.encDistMatrix`):

* `kruskalMST`: polynomial-time Kruskal spanning tree on `(D, S)`.
* `kruskalMST_isTree`, `HasBottleneckCutProp`, `hasBottleneckCutProp_kruskalMST`.
* `longestEdgeOf`, `computableInPolyTime_longestEdgeOf`, `longestEdgeOf_spec`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Kruskal Minimum / Bottleneck Spanning Tree -/

/-- All ordered pairs `(u, v)` with `u, v ∈ S` and `u < v`. -/
@[expose] def kruskalPairs (S : List ℕ) : List (ℕ × ℕ) :=
  S.flatMap fun u => (S.filter fun v => decide (u < v)).map fun v => (u, v)

/-- Ordered vertex pairs of `S` sorted in non-decreasing order of `matGet D u v`. -/
@[expose] def kruskalSorted (D : List (List ℕ)) (S : List ℕ) : List (ℕ × ℕ) :=
  (kruskalPairs S).insertionSort fun e₁ e₂ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2

/-- Kruskal's greedy spanning tree on `(D, S)`. -/
@[expose] def kruskalMST (D : List (List ℕ)) (S : List ℕ) : List (ℕ × ℕ) :=
  (kruskalSorted D S).foldl
    (fun acc e => if decide (e.2 ∈ bfsReach S acc e.1) then acc else e :: acc) []

private theorem computableInPolyTime_kruskalPairs :
    ComputableInPolyTime kruskalPairs (encList encNat) (encList (encPair encNat encNat)) := by
  let encP := encPair (encList encNat) encNat
  have hinner : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.filter fun v => decide (p.2 < v)).map fun v => (p.2, v))
      encP (encList (encPair encNat encNat)) := by
    have hlhs : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2)
        (encPair encP encNat) encNat := (snd (encList encNat) encNat).comp (fst encP encNat)
    have hrhs : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2)
        (encPair encP encNat) encNat := snd encP encNat
    have hfilt := filterWithInput (test := fun p v => decide (p.2 < v))
      (fst (encList encNat) encNat) (binary_lt' hlhs hrhs)
    exact mapWithInput hfilt (hlhs.prod hrhs)
  exact flatMapWithInput id' hinner

private theorem computableInPolyTime_edgeWeight :
    ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => matGet p.1 p.2.1 p.2.2)
      (encPair KCenter.encDistMatrix (encPair encNat encNat)) encNat := by
  let encEdge := encPair encNat encNat
  let encP := encPair KCenter.encDistMatrix encEdge
  have hD : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.1)
      encP KCenter.encDistMatrix := fst KCenter.encDistMatrix encEdge
  have h1 : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.2.1) encP encNat :=
    (fst encNat encNat).comp (snd KCenter.encDistMatrix encEdge)
  have h2 : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.2.2) encP encNat :=
    (snd encNat encNat).comp (snd KCenter.encDistMatrix encEdge)
  exact computableInPolyTime_matGet.comp ((hD.prod h1).prod h2)

private theorem computableInPolyTime_edgeWeightCmp :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (matGet q.1.1 q.1.2.1 q.1.2.2 ≤ matGet q.1.1 q.2.1 q.2.2))
      (encCapturedComparison KCenter.encDistMatrix (encPair encNat encNat)) encBool := by
  let encEdge := encPair encNat encNat
  let encL := encPair KCenter.encDistMatrix encEdge
  let encQ := encPair encL encEdge
  have hw1 : ComputableInPolyTime
      (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => matGet q.1.1 q.1.2.1 q.1.2.2) encQ encNat :=
    computableInPolyTime_edgeWeight.comp (fst encL encEdge)
  have hD : ComputableInPolyTime
      (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ KCenter.encDistMatrix :=
    (fst KCenter.encDistMatrix encEdge).comp (fst encL encEdge)
  have hw2 : ComputableInPolyTime
      (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => matGet q.1.1 q.2.1 q.2.2) encQ encNat :=
    computableInPolyTime_edgeWeight.comp (hD.prod (snd encL encEdge))
  exact computableInPolyTime_binary_le' hw1 hw2

private theorem computableInPolyTime_kruskalSorted :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => kruskalSorted p.1 p.2)
      encMatrixVerts (encList (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encL := encPair encMatrixVerts encEdge
  let encCmp := encCapturedComparison encMatrixVerts encEdge
  have hpairs : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => kruskalPairs p.2)
      encMatrixVerts (encList encEdge) :=
    computableInPolyTime_kruskalPairs.comp (snd KCenter.encDistMatrix (encList encNat))
  have hproj : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => ((q.1.1.1, q.1.2), q.2))
      encCmp (encCapturedComparison KCenter.encDistMatrix encEdge) :=
    ((((fst KCenter.encDistMatrix (encList encNat)).comp
      ((fst encMatrixVerts encEdge).comp (fst encL encEdge))).prod
      ((snd encMatrixVerts encEdge).comp (fst encL encEdge))).prod (snd encL encEdge))
  have hrel : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (matGet q.1.1.1 q.1.2.1 q.1.2.2 ≤ matGet q.1.1.1 q.2.1 q.2.2))
      (encCapturedComparison encMatrixVerts encEdge) encBool :=
    computableInPolyTime_edgeWeightCmp.comp hproj
  exact insertionSortWithInput (r := fun p e₁ e₂ => matGet p.1 e₁.1 e₁.2 ≤ matGet p.1 e₂.1 e₂.2)
    hpairs hrel

/-- `kruskalMST` is computable in polynomial time. -/
theorem computableInPolyTime_kruskalMST :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => kruskalMST p.1 p.2)
      encMatrixVerts (encList (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encQ := encPair (encPair (encList encNat) (encList encEdge)) encEdge
  have hS : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.2)
      encMatrixVerts (encList encNat) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        if decide (q.2.2 ∈ bfsReach q.1.1 q.1.2 q.2.1) then q.1.2 else q.2 :: q.1.2)
      encQ (encList encEdge) := by
    have hproj : ComputableInPolyTime
        (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => ((q.1.1, q.1.2), q.2.1))
        encQ (encPair encVertsEdges encNat) :=
      (fst encVertsEdges encEdge).prod ((fst encNat encNat).comp (snd encVertsEdges encEdge))
    have hreach := computableInPolyTime_bfsReach.comp hproj
    have he2 : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        encQ encNat := (snd encNat encNat).comp (snd encVertsEdges encEdge)
    have hacc : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
        encQ (encList encEdge) :=
      (snd (encList encNat) (encList encEdge)).comp (fst encVertsEdges encEdge)
    exact ite' (decide_mem hreach he2) hacc
      (cons' (snd encVertsEdges encEdge) hacc)
  refine foldlWith_of_bounded_growth
    (step := fun (S : List ℕ) (acc : List (ℕ × ℕ)) (e : ℕ × ℕ) =>
      if decide (e.2 ∈ bfsReach S acc e.1) then acc else e :: acc)
    hS computableInPolyTime_kruskalSorted (const []) hstep
    (growth := fun p => 2 * (encList encEdge (kruskalSorted p.1 p.2)).length + 1)
    (((PolyBounded.const 2).mul computableInPolyTime_kruskalSorted.polyBounded_length).add
      (.const 1))
    (fun p acc e he => ?_)
  split_ifs
  · omega
  · have hsz := SizedListEncoding.length_elem_le
      (encA := encEdge) (encL := encList encEdge) (kruskalSorted p.1 p.2) e he
    simp only [encList_cons, List.length_append, length_frame]
    dsimp only [encEdge] at hsz ⊢
    omega

/-- Adding an edge between two vertices in distinct connected components preserves acyclicity. -/
private theorem isAcyclic_add_edge {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v : V} (hnot : ¬ G.Reachable u v) :
    let G' : SimpleGraph V :=
      { Adj := fun a b => G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        symm := ⟨fun _ _ h => by
          rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact G.loopless.irrefl a h
          · exact hnot (h ▸ SimpleGraph.Reachable.refl _)
          · exact hnot (h ▸ SimpleGraph.Reachable.refl _)⟩ }
    G'.IsAcyclic := by
  intro G' a c hc
  have hlift : ∀ {x y : V} (p : G'.Walk x y), s(u, v) ∉ p.edges → G.Reachable x y := by
    intro x y p hp
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x₁ y₁ z₁ hxy q ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
      have hxyG : G.Adj x₁ y₁ := by
        rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd rfl hp.1
        · exact absurd Sym2.eq_swap hp.1
      exact hxyG.reachable.trans (ih hp.2)
  by_cases hmem : s(u, v) ∈ c.edges
  · have hsplit : ∀ {x y : V} (p : G'.Walk x y), p.edges.Nodup → s(u, v) ∈ p.edges →
        (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
      intro x y p hnd hm
      induction p with
      | nil => simp at hm
      | @cons x₁ y₁ z₁ hxy q ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hm
        rcases hm with hhead | htail
        · have hqG : G.Reachable y₁ z₁ := hlift q (hhead ▸ hnd.1)
          rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hqG⟩
          · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hqG⟩
        · have hxyG : G.Adj x₁ y₁ := by
            rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact absurd htail hnd.1
            · exact absurd (Sym2.eq_swap ▸ htail) hnd.1
          rcases ih hnd.2 htail with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hxyG.reachable.trans h1, h2⟩
          · exact Or.inr ⟨hxyG.reachable.trans h1, h2⟩
    rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have hne : e ≠ s(u, v) := fun hEq => hmem (hEq ▸ he)
      have he' : e ∈ G'.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c he
      induction e using Sym2.ind with
      | _ x y =>
        rcases he' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd rfl hne
        · exact absurd Sym2.eq_swap hne
    exact hG (c.transfer G hsub) (hc.transfer hsub)

/-- Bottleneck cut property for a tree edge list `edges` on vertex set `S` under distance matrix
`D`: for every edge `(u, v)` of the tree and every `a, b` on opposite sides of `(u, v)`,
`TSP.finDist D u v ≤ TSP.finDist D a b`. -/
def HasBottleneckCutProp (D : List (List ℕ)) (S : List ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  let T := edgeListGraph D S edges
  T.IsTree ∧
    ∀ (u v : selectedVerts D S), T.Adj u v →
      ∀ (a b : selectedVerts D S),
        a ∈ SimpleGraph.edgeSide T u v → b ∉ SimpleGraph.edgeSide T u v →
        TSP.finDist D u.1 v.1 ≤ TSP.finDist D a.1 b.1

private theorem mem_kruskalPairs_iff {S : List ℕ} {e : ℕ × ℕ} :
    e ∈ kruskalPairs S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  simp only [kruskalPairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt⟩, rfl⟩; exact ⟨hu, hv, hlt⟩
  · rintro ⟨hu, hv, hlt⟩; exact ⟨e.1, hu, e.2, ⟨hv, hlt⟩, Prod.eta e⟩

private theorem kruskalScan_spec {D : List (List ℕ)} {S : List ℕ}
    (hSb : ∀ v ∈ S, v < D.length) (L : List (ℕ × ℕ))
    (hL : ∀ e ∈ L, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) :
    let scan := fun (init : List (ℕ × ℕ)) (es : List (ℕ × ℕ)) =>
      es.foldl (fun acc e => if decide (e.2 ∈ bfsReach S acc e.1) then acc else e :: acc) init
    ∀ init : List (ℕ × ℕ),
      (edgeListGraph D S init).IsAcyclic →
      (∀ e ∈ init, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2) →
      let res := scan init L
      (∀ e ∈ res, e ∈ init ∨ e ∈ L) ∧
      (∀ e ∈ init, e ∈ res) ∧
      (edgeListGraph D S res).IsAcyclic ∧
      (∀ e ∈ L,
        ∀ (u v : selectedVerts D S), u.1.1 = e.1 → v.1.1 = e.2 →
          (edgeListGraph D S res).Reachable u v) := by
  dsimp only
  induction L with
  | nil =>
    intro init hacyc _
    exact ⟨fun _ h => Or.inl h, fun _ h => h, hacyc, fun _ h => by simp at h⟩
  | cons e es ih =>
    intro init hacyc hinit
    simp only [List.foldl_cons]
    have heS := hL e List.mem_cons_self
    have hes := fun x hx => hL x (List.mem_cons_of_mem e hx)
    have hu_sel : (⟨e.1, hSb _ heS.1⟩ : Fin D.length) ∈ selectedVerts D S :=
      mem_selectedVerts.mpr heS.1
    have hv_sel : (⟨e.2, hSb _ heS.2.1⟩ : Fin D.length) ∈ selectedVerts D S :=
      mem_selectedVerts.mpr heS.2.1
    let u0 : selectedVerts D S := ⟨⟨e.1, hSb _ heS.1⟩, hu_sel⟩
    let v0 : selectedVerts D S := ⟨⟨e.2, hSb _ heS.2.1⟩, hv_sel⟩
    have hreach_iff : decide (e.2 ∈ bfsReach S init e.1) = true ↔
        (edgeListGraph D S init).Reachable u0 v0 := by
      rw [decide_eq_true_eq]
      exact mem_bfsReach_iff_reachable hSb u0 v0
    by_cases hconn : decide (e.2 ∈ bfsReach S init e.1) = true
    · rw [ite_eq_left hconn]
      obtain ⟨hsub, hmono, hacyc', hreach'⟩ := ih hes init hacyc hinit
      refine ⟨fun x hx => by
          rcases hsub x hx with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem e h),
        hmono, hacyc', fun x hx u v hu hv => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxes
      · have hu_eq : u = u0 := Subtype.ext (Fin.ext hu)
        have hv_eq : v = v0 := Subtype.ext (Fin.ext hv)
        rw [hu_eq, hv_eq]
        exact (hreach_iff.mp hconn).mono fun a b hab =>
          edgeListGraph_adj.mpr ⟨(edgeListGraph_adj.mp hab).1,
            (edgeListGraph_adj.mp hab).2.imp (hmono _) (hmono _)⟩
      · exact hreach' x hxes u v hu hv
    · rw [ite_eq_right hconn]
      have hnot_reach : ¬ (edgeListGraph D S init).Reachable u0 v0 := fun h =>
        hconn (hreach_iff.mpr h)
      have hacyc_cons : (edgeListGraph D S (e :: init)).IsAcyclic := by
        have hEq : edgeListGraph D S (e :: init) =
            { Adj := fun a b => (edgeListGraph D S init).Adj a b ∨
                (a = u0 ∧ b = v0) ∨ (a = v0 ∧ b = u0)
              symm := ⟨fun _ _ h => by
                rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl h.symm
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              loopless := ⟨fun a h => by
                rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
                · exact (edgeListGraph D S init).loopless.irrefl a h
                · exact hnot_reach (h ▸ SimpleGraph.Reachable.refl _)
                · exact hnot_reach (h ▸ SimpleGraph.Reachable.refl _)⟩ } := by
          ext a b
          simp only [edgeListGraph_adj, List.mem_cons]
          constructor
          · rintro ⟨hne, (h1 | h2) | (h3 | h4)⟩
            · right; left
              have h1' := Prod.mk.inj h1
              exact ⟨Subtype.ext (Fin.ext h1'.1), Subtype.ext (Fin.ext h1'.2)⟩
            · exact Or.inl ⟨hne, Or.inl h2⟩
            · right; right
              have h3' := Prod.mk.inj h3
              exact ⟨Subtype.ext (Fin.ext h3'.2), Subtype.ext (Fin.ext h3'.1)⟩
            · exact Or.inl ⟨hne, Or.inr h4⟩
          · rintro (⟨hne, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hne, h.imp Or.inr Or.inr⟩
            · exact ⟨fun h => hnot_reach (h ▸ SimpleGraph.Reachable.refl _),
                Or.inl (Or.inl (Prod.eta e).symm)⟩
            · exact ⟨fun h => hnot_reach (h ▸ SimpleGraph.Reachable.refl _),
                Or.inr (Or.inl (Prod.eta e).symm)⟩
        rw [hEq]
        exact isAcyclic_add_edge hacyc hnot_reach
      have hinit' : ∀ x ∈ e :: init, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact heS
        · exact hinit x hx
      obtain ⟨hsub, hmono, hacyc', hreach'⟩ := ih hes (e :: init) hacyc_cons hinit'
      refine ⟨fun x hx => by
          rcases hsub x hx with h | h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact Or.inr List.mem_cons_self
            · exact Or.inl h'
          · exact Or.inr (List.mem_cons_of_mem e h),
        fun x hx => hmono x (List.mem_cons_of_mem e hx), hacyc', fun x hx u v hu hv => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxes
      · have hne : u ≠ v := fun h => by
          have : u.1.1 = v.1.1 := congrArg (fun z : selectedVerts D S => z.1.1) h
          omega
        have he_in : x ∈ es.foldl (fun acc y =>
            if decide (y.2 ∈ bfsReach S acc y.1) then acc else y :: acc) (x :: init) :=
          hmono x List.mem_cons_self
        have hadj : (edgeListGraph D S _).Adj u v :=
          edgeListGraph_adj.mpr ⟨hne, Or.inl (by rw [hu, hv, Prod.eta]; exact he_in)⟩
        exact hadj.reachable
      · exact hreach' x hxes u v hu hv

/-- Every edge in `kruskalMST D S` has endpoints `(u, v)` in `S` with `u < v`. -/
theorem kruskalMST_mem_verts {D : List (List ℕ)} {S : List ℕ}
    (hSb : ∀ v ∈ S, v < D.length) {e : ℕ × ℕ} (he : e ∈ kruskalMST D S) :
    e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
  have hperm := List.perm_insertionSort
    (fun e₁ e₂ : ℕ × ℕ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) (kruskalPairs S)
  have hL : ∀ x ∈ kruskalSorted D S, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx =>
    mem_kruskalPairs_iff.mp (hperm.subset hx)
  have hacyc0 : (edgeListGraph D S []).IsAcyclic := fun _ c hc => by
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => simp [edgeListGraph_adj] at h
  have hsub := (kruskalScan_spec hSb (kruskalSorted D S) hL [] hacyc0
    (fun _ h => by simp at h)).1 e he
  rcases hsub with h | h
  · simp at h
  · exact hL e h

/-- `kruskalMST D S` is a spanning tree of `selectedVerts D S` whenever `S` is nonempty and
contained in `{0, …, D.length - 1}`. -/
theorem kruskalMST_isTree {D : List (List ℕ)} {S : List ℕ}
    (hSne : S ≠ []) (hSb : ∀ v ∈ S, v < D.length) :
    (edgeListGraph D S (kruskalMST D S)).IsTree := by
  have hperm := List.perm_insertionSort
    (fun e₁ e₂ : ℕ × ℕ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) (kruskalPairs S)
  have hL : ∀ x ∈ kruskalSorted D S, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx =>
    mem_kruskalPairs_iff.mp (hperm.subset hx)
  have hacyc0 : (edgeListGraph D S []).IsAcyclic := fun _ c hc => by
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => simp [edgeListGraph_adj] at h
  obtain ⟨_, _, hacyc, hreach⟩ :=
    kruskalScan_spec hSb (kruskalSorted D S) hL [] hacyc0 (fun _ h => by simp at h)
  obtain ⟨s0, t, rfl⟩ := List.exists_cons_of_ne_nil hSne
  have hnonempty : Nonempty (selectedVerts D (s0 :: t)) :=
    ⟨⟨⟨s0, hSb s0 List.mem_cons_self⟩, mem_selectedVerts.mpr List.mem_cons_self⟩⟩
  refine ⟨⟨fun u v => ?_⟩, hacyc⟩
  rcases lt_trichotomy u.1.1 v.1.1 with hlt | hEq | hgt
  · have hmem : (u.1.1, v.1.1) ∈ kruskalSorted D (s0 :: t) :=
      hperm.symm.subset (mem_kruskalPairs_iff.mpr
        ⟨mem_selectedVerts.mp u.2, mem_selectedVerts.mp v.2, hlt⟩)
    exact hreach _ hmem u v rfl rfl
  · exact (Subtype.ext (Fin.ext hEq)) ▸ SimpleGraph.Reachable.refl u
  · have hmem : (v.1.1, u.1.1) ∈ kruskalSorted D (s0 :: t) :=
      hperm.symm.subset (mem_kruskalPairs_iff.mpr
        ⟨mem_selectedVerts.mp v.2, mem_selectedVerts.mp u.2, hgt⟩)
    exact (hreach _ hmem v u rfl rfl).symm

/-- `kruskalMST D S` satisfies the bottleneck cut property (`HasBottleneckCutProp`). -/
theorem hasBottleneckCutProp_kruskalMST {D : List (List ℕ)} (hD : IsSymmetricDistMatrix D)
    {S : List ℕ} (hSne : S ≠ []) (hSb : ∀ v ∈ S, v < D.length) :
    HasBottleneckCutProp D S (kruskalMST D S) := by
  have hT := kruskalMST_isTree hSne hSb
  refine ⟨hT, fun u v huv a b ha hb => ?_⟩
  set T := edgeListGraph D S (kruskalMST D S)
  by_contra hlt
  push Not at hlt
  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
  have hab_val_ne : a.1.1 ≠ b.1.1 := fun h => hab_ne (Subtype.ext (Fin.ext h))
  let eab : ℕ × ℕ := if a.1.1 < b.1.1 then (a.1.1, b.1.1) else (b.1.1, a.1.1)
  let euv : ℕ × ℕ := if u.1.1 < v.1.1 then (u.1.1, v.1.1) else (v.1.1, u.1.1)
  have heab_w : matGet D eab.1 eab.2 = TSP.finDist D a.1 b.1 := by
    dsimp only [eab]; split_ifs
    · rfl
    · exact hD.symm b.1.1 b.1.2 a.1.1 a.1.2
  have heuv_w : matGet D euv.1 euv.2 = TSP.finDist D u.1 v.1 := by
    dsimp only [euv]; split_ifs
    · rfl
    · exact hD.symm v.1.1 v.1.2 u.1.1 u.1.2
  have hperm := List.perm_insertionSort
    (fun e₁ e₂ : ℕ × ℕ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) (kruskalPairs S)
  have heab_mem : eab ∈ kruskalSorted D S := by
    refine hperm.symm.subset (mem_kruskalPairs_iff.mpr ?_)
    dsimp only [eab]; split_ifs with h
    · exact ⟨mem_selectedVerts.mp a.2, mem_selectedVerts.mp b.2, h⟩
    · exact ⟨mem_selectedVerts.mp b.2, mem_selectedVerts.mp a.2, by omega⟩
  have hpair := List.pairwise_insertionSort
    (fun e₁ e₂ : ℕ × ℕ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) (kruskalPairs S)
  let pred : ℕ × ℕ → Bool := fun e => decide (matGet D e.1 e.2 < matGet D euv.1 euv.2)
  let pref := (kruskalSorted D S).takeWhile pred
  let suff := (kruskalSorted D S).dropWhile pred
  have hsplit : pref ++ suff = kruskalSorted D S := List.takeWhile_append_dropWhile
  have hpref_lt : ∀ e ∈ pref, matGet D e.1 e.2 < matGet D euv.1 euv.2 := fun e he =>
    of_decide_eq_true (List.mem_takeWhile_imp (p := pred) he)
  have hsuff_ge : ∀ e ∈ suff, matGet D euv.1 euv.2 ≤ matGet D e.1 e.2 := by
    have hdw_false : ∀ (L : List (ℕ × ℕ)) (hd : ℕ × ℕ) (tl : List (ℕ × ℕ)),
        L.dropWhile pred = hd :: tl → pred hd = false := by
      intro L
      induction L with
      | nil => intro _ _ h; simp at h
      | cons a t ih =>
        intro hd tl h
        rw [List.dropWhile_cons] at h
        cases hp : pred a
        · rw [hp] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          injection h with h1 _; exact h1 ▸ hp
        · rw [hp] at h; simp only [↓reduceIte] at h
          exact ih hd tl h
    cases hs : suff with
    | nil => intro _ h; simp at h
    | cons hd tl =>
      have hhd_ge : matGet D euv.1 euv.2 ≤ matGet D hd.1 hd.2 := by
        have hfalse : pred hd = false := hdw_false (kruskalSorted D S) hd tl hs
        simp only [pred, decide_eq_false_iff_not, not_lt] at hfalse
        exact hfalse
      have hpair_s : (hd :: tl).Pairwise (fun e₁ e₂ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) :=
        by
          have hpair' : (kruskalSorted D S).Pairwise
              (fun e₁ e₂ => matGet D e₁.1 e₁.2 ≤ matGet D e₂.1 e₂.2) := hpair
          rw [← hsplit, hs] at hpair'
          exact (List.pairwise_append.mp hpair').2.1
      intro e he
      rcases List.mem_cons.mp he with rfl | hetl
      · exact hhd_ge
      · exact hhd_ge.trans ((List.pairwise_cons.mp hpair_s).1 e hetl)
  have heab_pref : eab ∈ pref := by
    have h1 := hsplit.symm ▸ heab_mem
    rcases List.mem_append.mp h1 with h | h
    · exact h
    · exfalso; have := hsuff_ge eab h; omega
  let F_edges := pref.foldl
    (fun acc e => if decide (e.2 ∈ bfsReach S acc e.1) then acc else e :: acc) []
  have hL_all : ∀ x ∈ kruskalSorted D S, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx =>
    mem_kruskalPairs_iff.mp (hperm.subset hx)
  have hL_pref : ∀ x ∈ pref, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx =>
    hL_all x (hsplit ▸ List.mem_append_left suff hx)
  have hL_suff : ∀ x ∈ suff, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 < x.2 := fun x hx =>
    hL_all x (hsplit ▸ List.mem_append_right pref hx)
  have hacyc0 : (edgeListGraph D S []).IsAcyclic := fun _ c hc => by
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => simp [edgeListGraph_adj] at h
  obtain ⟨hF_sub, _, hF_acyc, hF_reach⟩ :=
    kruskalScan_spec hSb pref hL_pref [] hacyc0 (fun _ h => by simp at h)
  have hF_in_mst : ∀ e ∈ F_edges, e ∈ kruskalMST D S := by
    have hEq : kruskalMST D S = suff.foldl
        (fun acc e => if decide (e.2 ∈ bfsReach S acc e.1) then acc else e :: acc) F_edges := by
      rw [kruskalMST, ← hsplit, List.foldl_append]
    rw [hEq]
    exact (kruskalScan_spec hSb suff hL_suff F_edges hF_acyc (fun e he => by
      rcases hF_sub e he with h | h
      · simp at h
      · exact hL_pref e h)).2.1
  have hab_F : (edgeListGraph D S F_edges).Reachable a b := by
    dsimp only [eab] at heab_pref
    split_ifs at heab_pref with hlt'
    · exact hF_reach _ heab_pref a b rfl rfl
    · exact (hF_reach _ heab_pref b a rfl rfl).symm
  obtain ⟨p⟩ := hab_F
  have hstay : ∀ {x y : selectedVerts D S} (q : (edgeListGraph D S F_edges).Walk x y),
      x ∈ SimpleGraph.edgeSide T u v → y ∈ SimpleGraph.edgeSide T u v := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x₁ y₁ z₁ hxy q' ih =>
      intro hx
      apply ih
      have hxyT : T.Adj x₁ y₁ :=
        edgeListGraph_adj.mpr ⟨(edgeListGraph_adj.mp hxy).1,
          (edgeListGraph_adj.mp hxy).2.imp (hF_in_mst _) (hF_in_mst _)⟩
      have hne_uv : s(x₁, y₁) ≠ s(u, v) := by
        intro hEq
        have he_mem : euv ∈ F_edges := by
          rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
          · have hlt1 := (hL_pref _ ((hF_sub _ h1).resolve_left (by simp))).2.2
            rcases Sym2.eq_iff.mp hEq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
            · rw [hx1, hy1] at hlt1 h1
              simpa [euv, hlt1] using h1
            · rw [hx1, hy1] at hlt1 h1
              have hnot : ¬ u.1.1 < v.1.1 := by omega
              simpa [euv, hnot] using h1
          · have hlt2 := (hL_pref _ ((hF_sub _ h2).resolve_left (by simp))).2.2
            rcases Sym2.eq_iff.mp hEq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
            · rw [hx1, hy1] at hlt2 h2
              have hnot : ¬ u.1.1 < v.1.1 := by omega
              simpa [euv, hnot] using h2
            · rw [hx1, hy1] at hlt2 h2
              simpa [euv, hlt2] using h2
        rcases hF_sub euv he_mem with h | h
        · simp at h
        · exact lt_irrefl _ (hpref_lt euv h)
      exact SimpleGraph.mem_edgeSide.mpr
        ((SimpleGraph.mem_edgeSide.mp hx).trans
          (SimpleGraph.Adj.reachable
            ⟨hxyT, fun hmem => hne_uv (Set.mem_singleton_iff.mp hmem.1)⟩))
  exact hb (hstay p ha)

/-! ### Longest edge selection -/

/-- Select a maximum-weight edge in a list `edges` under `matGet D`. -/
@[expose] def longestEdgeOf (D : List (List ℕ)) (edges : List (ℕ × ℕ)) : ℕ × ℕ :=
  edges.foldl (fun best e => if matGet D best.1 best.2 < matGet D e.1 e.2 then e else best)
    (edges.headD (0, 0))

/-- `longestEdgeOf` is computable in polynomial time. -/
theorem computableInPolyTime_longestEdgeOf :
    ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => longestEdgeOf p.1 p.2)
      (encPair KCenter.encDistMatrix (encList (encPair encNat encNat)))
      (encPair encNat encNat) := by
  let encEdge := encPair encNat encNat
  let encIn := encPair KCenter.encDistMatrix (encList encEdge)
  let encQ := encPair (encPair KCenter.encDistMatrix encEdge) encEdge
  have hD : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => p.1)
      encIn KCenter.encDistMatrix := by fun_prop
  have hE : ComputableInPolyTime (fun p : List (List ℕ) × List (ℕ × ℕ) => p.2)
      encIn (encList encEdge) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × List (ℕ × ℕ) => p.2.headD (0, 0)) encIn encEdge :=
    (headD (0, 0)).comp hE
  have hstep : ComputableInPolyTime
      (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if matGet q.1.1 q.1.2.1 q.1.2.2 < matGet q.1.1 q.2.1 q.2.2 then q.2 else q.1.2)
      encQ encEdge := by
    let encL := encPair KCenter.encDistMatrix encEdge
    have hD' : ComputableInPolyTime
        (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ KCenter.encDistMatrix :=
      (fst KCenter.encDistMatrix encEdge).comp (fst encL encEdge)
    have hbest : ComputableInPolyTime
        (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2) encQ encEdge :=
      (snd KCenter.encDistMatrix encEdge).comp (fst encL encEdge)
    have he : ComputableInPolyTime
        (fun q : (List (List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2) encQ encEdge :=
      snd encL encEdge
    have hlt := binary_lt'
      (computableInPolyTime_edgeWeight.comp (hD'.prod hbest))
      (computableInPolyTime_edgeWeight.comp (hD'.prod he))
    exact ite_decide hlt he hbest
  refine foldlWith_of_bounded_growth
    (step := fun (D : List (List ℕ)) (best e : ℕ × ℕ) =>
      if matGet D best.1 best.2 < matGet D e.1 e.2 then e else best)
    hD hE hinit hstep
    (growth := fun p => (encList encEdge p.2).length) hE.polyBounded_length
    (fun p best e he => ?_)
  split_ifs
  · have hsz := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encList encEdge)
      p.2 e he
    dsimp only [encEdge] at hsz ⊢
    omega
  · omega

theorem longestEdgeOf_spec (D : List (List ℕ)) {edges : List (ℕ × ℕ)} (hne : edges ≠ []) :
    longestEdgeOf D edges ∈ edges ∧
      ∀ e ∈ edges,
        matGet D e.1 e.2 ≤ matGet D (longestEdgeOf D edges).1 (longestEdgeOf D edges).2 := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (init : ℕ × ℕ),
      let res := L.foldl (fun best e =>
        if matGet D best.1 best.2 < matGet D e.1 e.2 then e else best) init
      (res = init ∨ res ∈ L) ∧
      matGet D init.1 init.2 ≤ matGet D res.1 res.2 ∧
      ∀ e ∈ L, matGet D e.1 e.2 ≤ matGet D res.1 res.2 := by
    intro L
    induction L with
    | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      set next := if matGet D init.1 init.2 < matGet D a.1 a.2 then a else init
      obtain ⟨hmem, hle_n, hall⟩ := ih next
      have hnext_ge_i : matGet D init.1 init.2 ≤ matGet D next.1 next.2 := by
        dsimp only [next]; split_ifs <;> omega
      have hnext_ge_a : matGet D a.1 a.2 ≤ matGet D next.1 next.2 := by
        dsimp only [next]; split_ifs <;> omega
      refine ⟨?_, hnext_ge_i.trans hle_n, fun e he => ?_⟩
      · rcases hmem with h | h
        · rw [h]; dsimp only [next]; split_ifs
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a h)
      · rcases List.mem_cons.mp he with rfl | het
        · exact hnext_ge_a.trans hle_n
        · exact hall e het
  obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := hfold (hd :: tl) hd
  refine ⟨?_, h1.2.2⟩
  rcases h1.1 with h | h
  · rw [longestEdgeOf, List.headD_cons, h]; exact List.mem_cons_self
  · simpa [longestEdgeOf] using h

/-! ### Cutting a tree edge and preserving `IsTree` and `HasBottleneckCutProp` -/

/-- Remove both orientations of edge `e` from `edges`. -/
@[expose] def removeUndirEdge (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  edges.filter fun x => !decide (x = e) && !decide (x = (e.2, e.1))

/-- Filter `S` keeping only vertices present in `R`. -/
@[expose] def filterMemList (S R : List ℕ) : List ℕ :=
  S.filter fun v => decide (v ∈ R)

/-- `filterMemList` is computable in polynomial time. -/
theorem computableInPolyTime_filterMemList :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => filterMemList p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  let encL := encList encNat
  simpa only [filterMemList] using
    filterWithInput (test := fun p v => decide (v ∈ p.2))
      (fst encL encL) (decide_mem ((snd encL encL).comp (fst (encPair encL encL) encNat))
        (snd (encPair encL encL) encNat))

theorem filterMemList_eq_of_sublist {S rem : List ℕ} (hS : S.Nodup) (hsub : rem.Sublist S) :
    filterMemList S rem = rem := by
  induction hsub with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hS
    have ha : a ∉ l₁ := fun hm => hS.1 (h.subset hm)
    simp only [filterMemList, List.filter_cons, decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
    exact ih hS.2
  | @cons_cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hS
    simp only [filterMemList, List.filter_cons, List.mem_cons_self, decide_true, ↓reduceIte,
      List.cons.injEq, true_and]
    have hcongr : l₂.filter (fun x => decide (x ∈ a :: l₁)) =
        l₂.filter (fun x => decide (x ∈ l₁)) :=
      List.filter_congr fun x hx => by
        have hxa : x ≠ a := fun hEq => hS.1 (hEq ▸ hx)
        simp [hxa]
    rw [hcongr]
    exact ih hS.2

/-- Vertices of `S` in the `e.1`-component after removing undirected edge `e` from `edges`. -/
@[expose] def treeCutLeft (S : List ℕ) (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) : List ℕ :=
  filterMemList S (bfsReach S (removeUndirEdge edges e) e.1)

/-- Edges in `edges` with both endpoints in `S'`. -/
@[expose] def inducedEdges (S' : List ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  edges.filter fun x => decide (x.1 ∈ S') && decide (x.2 ∈ S')

theorem mem_inducedEdges {S' : List ℕ} {edges : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ inducedEdges S' edges ↔ e ∈ edges ∧ e.1 ∈ S' ∧ e.2 ∈ S' := by
  simp only [inducedEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

theorem inducedEdges_inducedEdges_of_subset {A S : List ℕ} {edges : List (ℕ × ℕ)}
    (hA : ∀ v ∈ A, v ∈ S) :
    inducedEdges A (inducedEdges S edges) = inducedEdges A edges := by
  simp only [inducedEdges, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases h1 : x.1 ∈ A <;> by_cases h2 : x.2 ∈ A <;> simp [h1, h2, hA]

theorem inducedEdges_congr {A B : List ℕ} {edges : List (ℕ × ℕ)} (hiff : ∀ v, v ∈ A ↔ v ∈ B) :
    inducedEdges A edges = inducedEdges B edges :=
  List.filter_congr fun _ _ => by simp [hiff]

/-- `inducedEdges` is computable in polynomial time. -/
theorem computableInPolyTime_inducedEdges :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => inducedEdges p.1 p.2)
      encVertsEdges (encList (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encQ := encPair encVertsEdges encEdge
  have hS : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
      encQ (encList encNat) :=
    (fst (encList encNat) (encList encEdge)).comp (fst encVertsEdges encEdge)
  have he1 : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (fst encNat encNat).comp (snd encVertsEdges encEdge)
  have he2 : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
      encQ encNat := (snd encNat encNat).comp (snd encVertsEdges encEdge)
  exact filterWithInput (test := fun p x => decide (x.1 ∈ p.1) && decide (x.2 ∈ p.1))
    (snd (encList encNat) (encList encEdge))
    (bool_and' (decide_mem hS he1) (decide_mem hS he2))

private theorem computableInPolyTime_removeUndirEdge :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => removeUndirEdge p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  let encEdge := encPair encNat encNat
  let encP := encPair (encList encEdge) encEdge
  let encQ := encPair encP encEdge
  have qx : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2)
      encQ encEdge := snd encP encEdge
  have qe : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
      encQ encEdge := (snd (encList encEdge) encEdge).comp (fst encP encEdge)
  have qeswap : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (q.1.2.2, q.1.2.1)) encQ encEdge :=
    ((snd encNat encNat).comp qe).prod ((fst encNat encNat).comp qe)
  have h1 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => !decide (q.2 = q.1.2)) encQ encBool :=
    bool_not.comp (decide_eq' qx qe)
  have h2 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => !decide (q.2 = (q.1.2.2, q.1.2.1)))
      encQ encBool :=
    bool_not.comp (decide_eq' qx qeswap)
  exact filterWithInput (test := fun p x => !decide (x = p.2) && !decide (x = (p.2.2, p.2.1)))
    (fst (encList encEdge) encEdge) (bool_and' h1 h2)

/-- `treeCutLeft` is computable in polynomial time. -/
theorem computableInPolyTime_treeCutLeft :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        treeCutLeft p.1.1 p.1.2 p.2)
      (encPair encVertsEdges (encPair encNat encNat)) (encList encNat) := by
  let encEdge := encPair encNat encNat
  let encP := encPair encVertsEdges encEdge
  have hS : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1)
      encP (encList encNat) :=
    (fst (encList encNat) (encList encEdge)).comp (fst encVertsEdges encEdge)
  have hE : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      encP (encList encEdge) :=
    (snd (encList encNat) (encList encEdge)).comp (fst encVertsEdges encEdge)
  have he : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2)
      encP encEdge := snd encVertsEdges encEdge
  have hrest : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => removeUndirEdge p.1.2 p.2)
      encP (encList encEdge) :=
    computableInPolyTime_removeUndirEdge.comp (hE.prod he)
  have hreach : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        bfsReach p.1.1 (removeUndirEdge p.1.2 p.2) p.2.1)
      encP (encList encNat) :=
    computableInPolyTime_bfsReach.comp ((hS.prod hrest).prod ((fst encNat encNat).comp he))
  exact computableInPolyTime_filterMemList.comp (hS.prod hreach)

private theorem isTree_not_mem_edgeSide_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (x : V) :
    x ∉ SimpleGraph.edgeSide T u v ↔ x ∈ SimpleGraph.edgeSide T v u := by
  classical
  have hne : u ≠ v := huv.ne
  have hdel_eq : T.deleteEdges {s(u, v)} = T.deleteEdges {s(v, u)} := by
    rw [Sym2.eq_swap]
  constructor
  · intro hnot
    obtain ⟨w⟩ := hT.1 v x
    let p := w.toPath
    have hno : s(v, u) ∉ p.1.edges := by
      intro hmem
      have hu_sup : u ∈ p.1.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p.1 hmem
      let q := p.1.dropUntil u hu_sup
      have hv_not : v ∉ q.support := by
        intro hv_q
        have hcat := SimpleGraph.Walk.take_spec p.1 hu_sup
        have hnd : p.1.support.Nodup := p.2.support_nodup
        have hsup : (p.1.takeUntil u hu_sup).support ++ q.support.tail = p.1.support := by
          rw [← SimpleGraph.Walk.support_append, hcat]
        rw [← hsup, List.nodup_append] at hnd
        have hv_take : v ∈ (p.1.takeUntil u hu_sup).support :=
          SimpleGraph.Walk.start_mem_support _
        have hv_tail : v ∈ q.support.tail := by
          cases hqs : q.support with
          | nil => simp [hqs] at hv_q
          | cons a t =>
            have ha : a = u := by
              have h := SimpleGraph.Walk.head_support q
              simpa only [hqs, List.head_cons] using h
            subst ha
            rw [hqs] at hv_q
            exact (List.mem_cons.mp hv_q).resolve_left hne.symm
        exact hnd.2.2 v hv_take v hv_tail rfl
      have hno_q : s(u, v) ∉ q.edges := by
        intro hmq
        exact hv_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmq)
      have hreach_ux : (T.deleteEdges {s(u, v)}).Reachable u x := by
        refine ⟨q.transfer (T.deleteEdges {s(u, v)}) ?_⟩
        intro e he
        have heT := q.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨heT, fun hmem => hno_q (Set.mem_singleton_iff.mp hmem ▸ he)⟩
      exact hnot (SimpleGraph.mem_edgeSide.mpr hreach_ux)
    refine SimpleGraph.mem_edgeSide.mpr ⟨p.1.transfer (T.deleteEdges {s(v, u)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.1.edges_subset_edgeSet he, fun hmem => hno (Set.mem_singleton_iff.mp hmem ▸ he)⟩
  · intro hvx hux
    have hru : (T.deleteEdges {s(u, v)}).Reachable u x := SimpleGraph.mem_edgeSide.mp hux
    have hrv : (T.deleteEdges {s(u, v)}).Reachable v x := by
      rw [hdel_eq]; exact SimpleGraph.mem_edgeSide.mp hvx
    have huv_r : (T.deleteEdges {s(u, v)}).Reachable u v := hru.trans hrv.symm
    obtain ⟨w⟩ := huv_r
    let p := w.toPath
    let q : T.Walk u v := p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    have hq_path : q.IsPath := p.2.map (fun _ _ h => h)
    have hno : s(u, v) ∉ q.edges := by
      intro hmem
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e, he, heq⟩ := hmem
      have hde := p.1.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_deleteEdges] at hde
      exact hde.2 (by simpa using heq)
    let p1 : T.Walk u v := SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil
    have hp1 : p1.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne])
    have hEq : p1 = q := (hT.existsUnique_path u v).unique hp1 hq_path
    have hmem1 : s(u, v) ∈ p1.edges := by simp [p1]
    rw [hEq] at hmem1
    exact hno hmem1

private theorem tree_restrict_edgeSide {D : List (List ℕ)} {S S' : List ℕ} {edges : List (ℕ × ℕ)}
    (hT : (edgeListGraph D S edges).IsTree) (hcut : HasBottleneckCutProp D S edges)
    {u v : selectedVerts D S}
    (hS'_sub : ∀ z ∈ S', z ∈ S)
    (hS'_iff : ∀ z : selectedVerts D S,
      z.1.1 ∈ S' ↔ z ∈ SimpleGraph.edgeSide (edgeListGraph D S edges) u v) :
    (edgeListGraph D S' (inducedEdges S' edges)).IsTree ∧
      HasBottleneckCutProp D S' (inducedEdges S' edges) := by
  let T := edgeListGraph D S edges
  let E' := inducedEdges S' edges
  let T' := edgeListGraph D S' E'
  let emb : selectedVerts D S' → selectedVerts D S := fun x =>
    ⟨x.1, mem_selectedVerts.mpr (hS'_sub x.1.1 (mem_selectedVerts.mp x.2))⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (congrArg (fun z : selectedVerts D S => z.1) h)
  have hadj_iff : ∀ a b : selectedVerts D S', T'.Adj a b ↔ T.Adj (emb a) (emb b) := by
    intro a b
    simp only [T', T, E', inducedEdges, edgeListGraph_adj, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    have ha : a.1.1 ∈ S' := mem_selectedVerts.mp a.2
    have hb : b.1.1 ∈ S' := mem_selectedVerts.mp b.2
    constructor
    · rintro ⟨hne, ⟨h1, _⟩ | ⟨h2, _⟩⟩
      · exact ⟨fun h => hne (hemb_inj h), Or.inl h1⟩
      · exact ⟨fun h => hne (hemb_inj h), Or.inr h2⟩
    · rintro ⟨hne, h1 | h2⟩
      · exact ⟨fun h => hne (congrArg emb h), Or.inl ⟨h1, ha, hb⟩⟩
      · exact ⟨fun h => hne (congrArg emb h), Or.inr ⟨h2, hb, ha⟩⟩
  have hu_S' : u.1.1 ∈ S' :=
    (hS'_iff u).mpr (SimpleGraph.mem_edgeSide.mpr (SimpleGraph.Reachable.refl u))
  let u' : selectedVerts D S' := ⟨u.1, mem_selectedVerts.mpr hu_S'⟩
  have hlift : ∀ {x y : selectedVerts D S} (w : (T.deleteEdges {s(u, v)}).Walk x y)
      (hx : x.1.1 ∈ S') (hy : y.1.1 ∈ S'),
      T'.Reachable ⟨x.1, mem_selectedVerts.mpr hx⟩ ⟨y.1, mem_selectedVerts.mpr hy⟩ := by
    intro x y w
    induction w with
    | nil =>
      intro hx hy
      exact SimpleGraph.Reachable.refl _
    | @cons x₁ y₁ z₁ hxy w' ih =>
      intro hx hz
      have hx_side : x₁ ∈ SimpleGraph.edgeSide T u v := (hS'_iff x₁).mp hx
      have hy_side : y₁ ∈ SimpleGraph.edgeSide T u v :=
        SimpleGraph.mem_edgeSide.mpr ((SimpleGraph.mem_edgeSide.mp hx_side).trans
          (SimpleGraph.Adj.reachable hxy))
      have hy : y₁.1.1 ∈ S' := (hS'_iff y₁).mpr hy_side
      have hadj : T'.Adj ⟨x₁.1, mem_selectedVerts.mpr hx⟩ ⟨y₁.1, mem_selectedVerts.mpr hy⟩ :=
        (hadj_iff _ _).mpr hxy.1
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hy hz)
  have hT'_conn : T'.Connected :=
    @SimpleGraph.Connected.mk _ T' (fun a b => by
      have ha_r : (T.deleteEdges {s(u, v)}).Reachable u (emb a) :=
        SimpleGraph.mem_edgeSide.mp ((hS'_iff (emb a)).mp (mem_selectedVerts.mp a.2))
      have hb_r : (T.deleteEdges {s(u, v)}).Reachable u (emb b) :=
        SimpleGraph.mem_edgeSide.mp ((hS'_iff (emb b)).mp (mem_selectedVerts.mp b.2))
      obtain ⟨wa⟩ := ha_r
      obtain ⟨wb⟩ := hb_r
      exact (hlift wa hu_S' (mem_selectedVerts.mp a.2)).symm.trans
        (hlift wb hu_S' (mem_selectedVerts.mp b.2))) ⟨u'⟩
  have hT'_acyc : T'.IsAcyclic := by
    let hom : T' →g T := ⟨emb, fun h => (hadj_iff _ _).mp h⟩
    intro x c hc
    have hmap := SimpleGraph.Walk.IsCycle.map (f := hom) hemb_inj hc
    exact hT.isAcyclic _ hmap
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  refine ⟨hT'_tree, hT'_tree, fun u₁ v₁ hu₁v₁ a b ha hb => ?_⟩
  have hu₁v₁T : T.Adj (emb u₁) (emb v₁) := (hadj_iff u₁ v₁).mp hu₁v₁
  have hside_fwd : ∀ (p q z : selectedVerts D S'),
      z ∈ SimpleGraph.edgeSide T' p q → emb z ∈ SimpleGraph.edgeSide T (emb p) (emb q) := by
    intro p q z hz
    obtain ⟨w⟩ := SimpleGraph.mem_edgeSide.mp hz
    let hom_del : T'.deleteEdges {s(p, q)} →g T.deleteEdges {s(emb p, emb q)} :=
      ⟨emb, fun {x y} h => ⟨(hadj_iff x y).mp h.1, fun hmem => h.2 ⟨by
        have hEq := Set.mem_singleton_iff.mp hmem.1
        change s(x, y) ∈ ({s(p, q)} : Set (Sym2 (selectedVerts D S')))
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hemb_inj h1, hemb_inj h2⟩
        · exact Or.inr ⟨hemb_inj h1, hemb_inj h2⟩, fun hxy => h.1.ne hxy⟩⟩⟩
    exact SimpleGraph.mem_edgeSide.mpr ⟨w.map hom_del⟩
  have haT : emb a ∈ SimpleGraph.edgeSide T (emb u₁) (emb v₁) := hside_fwd u₁ v₁ a ha
  have hbT : emb b ∉ SimpleGraph.edgeSide T (emb u₁) (emb v₁) := by
    have hb_v₁ : b ∈ SimpleGraph.edgeSide T' v₁ u₁ :=
      (isTree_not_mem_edgeSide_iff hT'_tree hu₁v₁ b).mp hb
    exact (isTree_not_mem_edgeSide_iff hT hu₁v₁T (emb b)).mpr (hside_fwd v₁ u₁ b hb_v₁)
  exact hcut.2 (emb u₁) (emb v₁) hu₁v₁T (emb a) (emb b) haT hbT

/-- Cutting an edge `e ∈ edges` of a tree with the bottleneck cut property yields two disjoint
subtrees `(S₁, E₁)` and `(S₂, E₂)` that both preserve `IsTree` and `HasBottleneckCutProp`, and
every edge crossing `(S₁, S₂)` has weight at least `matGet D e.1 e.2`. -/
theorem treeCut_spec {D : List (List ℕ)} {S : List ℕ} {edges : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hE_in : ∀ x ∈ edges, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2)
    (hT : (edgeListGraph D S edges).IsTree) (hcut : HasBottleneckCutProp D S edges)
    (he : e ∈ edges) :
    let S₁ := treeCutLeft S edges e
    let S₂ := S.filter fun v => !decide (v ∈ S₁)
    let E₁ := inducedEdges S₁ edges
    let E₂ := inducedEdges S₂ edges
    S₁.Nodup ∧ S₂.Nodup ∧
    (∀ v ∈ S₁, v ∈ S) ∧ (∀ v ∈ S₂, v ∈ S) ∧
    (∀ v ∈ S, v ∈ S₁ ∨ v ∈ S₂) ∧ (∀ v, ¬(v ∈ S₁ ∧ v ∈ S₂)) ∧
    e.1 ∈ S₁ ∧ e.2 ∈ S₂ ∧
    (∀ x ∈ E₁, x ∈ edges ∧ x.1 ∈ S₁ ∧ x.2 ∈ S₁ ∧ x.1 ≠ x.2) ∧
    (∀ x ∈ E₂, x ∈ edges ∧ x.1 ∈ S₂ ∧ x.2 ∈ S₂ ∧ x.1 ≠ x.2) ∧
    (edgeListGraph D S₁ E₁).IsTree ∧ (edgeListGraph D S₂ E₂).IsTree ∧
    HasBottleneckCutProp D S₁ E₁ ∧ HasBottleneckCutProp D S₂ E₂ ∧
    ∀ a ∈ S₁, ∀ b ∈ S₂, matGet D e.1 e.2 ≤ matGet D a b := by
  intro S₁ S₂ E₁ E₂
  let T := edgeListGraph D S edges
  let rest := removeUndirEdge edges e
  obtain ⟨he1S, he2S, hene⟩ := hE_in e he
  let u : selectedVerts D S := ⟨⟨e.1, hSb _ he1S⟩, mem_selectedVerts.mpr he1S⟩
  let v : selectedVerts D S := ⟨⟨e.2, hSb _ he2S⟩, mem_selectedVerts.mpr he2S⟩
  have huv : T.Adj u v :=
    edgeListGraph_adj.mpr
      ⟨fun h => hene (congrArg (fun z : selectedVerts D S => z.1.1) h), Or.inl he⟩
  have hs_iff : ∀ x y : selectedVerts D S,
      s(x, y) = s(u, v) ↔ (x.1.1, y.1.1) = e ∨ (x.1.1, y.1.1) = (e.2, e.1) := by
    intro x y
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Prod.ext (congrArg (fun z : selectedVerts D S => z.1.1) h1)
          (congrArg (fun z : selectedVerts D S => z.1.1) h2))
      · exact Or.inr (Prod.ext (congrArg (fun z : selectedVerts D S => z.1.1) h1)
          (congrArg (fun z : selectedVerts D S => z.1.1) h2))
    · rintro (h | h)
      · exact Or.inl ⟨Subtype.ext (Fin.ext (congrArg Prod.fst h)),
          Subtype.ext (Fin.ext (congrArg Prod.snd h))⟩
      · exact Or.inr ⟨Subtype.ext (Fin.ext (congrArg Prod.fst h)),
          Subtype.ext (Fin.ext (congrArg Prod.snd h))⟩
  have hrest_eq : edgeListGraph D S rest = T.deleteEdges {s(u, v)} := by
    ext x y
    simp only [edgeListGraph_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, rest,
      removeUndirEdge, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, T]
    constructor
    · rintro ⟨hne, ⟨h1, h1a, h1b⟩ | ⟨h2, h2a, h2b⟩⟩
      · exact ⟨⟨hne, Or.inl h1⟩, fun h => by
          rcases (hs_iff x y).mp h with h' | h' <;> contradiction⟩
      · exact ⟨⟨hne, Or.inr h2⟩, fun h => by
          rcases (hs_iff y x).mp (Sym2.eq_swap.trans h) with h' | h' <;> contradiction⟩
    · rintro ⟨⟨hne, h1 | h2⟩, hne_s⟩
      · refine ⟨hne, Or.inl ⟨h1, fun h => hne_s ((hs_iff x y).mpr (Or.inl h)),
          fun h => hne_s ((hs_iff x y).mpr (Or.inr h))⟩⟩
      · refine ⟨hne, Or.inr ⟨h2,
          fun h => hne_s (Sym2.eq_swap.trans ((hs_iff y x).mpr (Or.inl h))),
          fun h => hne_s (Sym2.eq_swap.trans ((hs_iff y x).mpr (Or.inr h)))⟩⟩
  have hS1_iff : ∀ z : selectedVerts D S, z.1.1 ∈ S₁ ↔ z ∈ SimpleGraph.edgeSide T u v := by
    intro z
    simp only [S₁, treeCutLeft, filterMemList, List.mem_filter, decide_eq_true_eq]
    rw [and_iff_right (mem_selectedVerts.mp z.2), mem_bfsReach_iff_reachable hSb u z, hrest_eq,
      SimpleGraph.mem_edgeSide]
  have hS2_iff : ∀ z : selectedVerts D S, z.1.1 ∈ S₂ ↔ z ∈ SimpleGraph.edgeSide T v u := by
    intro z
    simp only [S₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [and_iff_right (mem_selectedVerts.mp z.2), hS1_iff z, isTree_not_mem_edgeSide_iff hT huv z]
  have hS1_nd : S₁.Nodup := hSnd.filter _
  have hS2_nd : S₂.Nodup := hSnd.filter _
  have hS1_sub : ∀ z ∈ S₁, z ∈ S := fun z hz => (List.mem_filter.mp hz).1
  have hS2_sub : ∀ z ∈ S₂, z ∈ S := fun z hz => (List.mem_filter.mp hz).1
  have h1 := tree_restrict_edgeSide hT hcut hS1_sub hS1_iff
  have h2 := tree_restrict_edgeSide hT hcut hS2_sub hS2_iff
  refine ⟨hS1_nd, hS2_nd, hS1_sub, hS2_sub, ?_, ?_, ?_, ?_, ?_, ?_, h1.1, h2.1, h1.2, h2.2, ?_⟩
  · intro z hz
    by_cases h : z ∈ S₁
    · exact Or.inl h
    · exact Or.inr (List.mem_filter.mpr ⟨hz, by simp [h]⟩)
  · intro z ⟨h1z, h2z⟩
    have := (List.mem_filter.mp h2z).2
    simp [h1z] at this
  · exact (hS1_iff u).mpr (SimpleGraph.mem_edgeSide.mpr (SimpleGraph.Reachable.refl u))
  · exact (hS2_iff v).mpr (SimpleGraph.mem_edgeSide.mpr (SimpleGraph.Reachable.refl v))
  · intro x hx
    simp only [E₁, inducedEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2, (hE_in x hx.1).2.2⟩
  · intro x hx
    simp only [E₂, inducedEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2, (hE_in x hx.1).2.2⟩
  · intro a ha b hb
    let a' : selectedVerts D S := ⟨⟨a, hSb _ (hS1_sub a ha)⟩, mem_selectedVerts.mpr (hS1_sub a ha)⟩
    let b' : selectedVerts D S := ⟨⟨b, hSb _ (hS2_sub b hb)⟩, mem_selectedVerts.mpr (hS2_sub b hb)⟩
    have ha' : a' ∈ SimpleGraph.edgeSide T u v := (hS1_iff a').mp ha
    have hb' : b' ∉ SimpleGraph.edgeSide T u v :=
      (isTree_not_mem_edgeSide_iff hT huv b').mpr ((hS2_iff b').mp hb)
    exact hcut.2 u v huv a' b' ha' hb'

/-- Transfer `IsTree` and `HasBottleneckCutProp` across vertex lists with identical membership. -/
theorem tree_and_cut_of_mem_iff {D : List (List ℕ)} {A B : List ℕ} {es : List (ℕ × ℕ)}
    (hiff : ∀ v, v ∈ A ↔ v ∈ B)
    (hTA : (edgeListGraph D A es).IsTree) (hcutA : HasBottleneckCutProp D A es) :
    (edgeListGraph D B es).IsTree ∧ HasBottleneckCutProp D B es := by
  let iso : edgeListGraph D A es ≃g edgeListGraph D B es :=
    { toFun := fun x => ⟨x.1, mem_selectedVerts.mpr ((hiff x.1.1).mp (mem_selectedVerts.mp x.2))⟩
      invFun := fun x => ⟨x.1, mem_selectedVerts.mpr ((hiff x.1.1).mpr (mem_selectedVerts.mp x.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, edgeListGraph_adj]
        exact
          ⟨fun h => ⟨fun hEq => h.1 (Subtype.ext
              (congrArg (fun z : selectedVerts D A => z.1) hEq)), h.2⟩,
            fun h => ⟨fun hEq => h.1 (Subtype.ext
              (congrArg (fun z : selectedVerts D B => z.1) hEq)), h.2⟩⟩ }
  have hTB : (edgeListGraph D B es).IsTree := by
    have : Nonempty (selectedVerts D B) := ⟨iso hTA.1.nonempty.some⟩
    refine ⟨⟨fun x y => ?_⟩, fun x c hc =>
      hTA.2 (c.map iso.symm.toHom) (hc.map iso.symm.injective)⟩
    obtain ⟨w⟩ := hTA.1 (iso.symm x) (iso.symm y)
    exact ⟨(w.map iso.toHom).copy (iso.apply_symm_apply x) (iso.apply_symm_apply y)⟩
  refine ⟨hTB, hTB, fun u v huv a b ha hb => ?_⟩
  have hdel_map : ∀ {x y : selectedVerts D B},
      ((edgeListGraph D B es).deleteEdges {s(u, v)}).Reachable x y ↔
        ((edgeListGraph D A es).deleteEdges {s(iso.symm u, iso.symm v)}).Reachable
          (iso.symm x) (iso.symm y) := by
    intro x y
    have hstep : ∀ {p q : selectedVerts D B},
        ((edgeListGraph D B es).deleteEdges {s(u, v)}).Adj p q →
        ((edgeListGraph D A es).deleteEdges {s(iso.symm u, iso.symm v)}).Adj
          (iso.symm p) (iso.symm q) := by
      intro p q hpq
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hpq ⊢
      refine ⟨iso.symm.map_rel_iff.mpr hpq.1, fun hEq => hpq.2 ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨iso.symm.injective h1, iso.symm.injective h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨iso.symm.injective h1, iso.symm.injective h2⟩)
    have hstep' : ∀ {p q : selectedVerts D A},
        ((edgeListGraph D A es).deleteEdges {s(iso.symm u, iso.symm v)}).Adj p q →
        ((edgeListGraph D B es).deleteEdges {s(u, v)}).Adj (iso p) (iso q) := by
      intro p q hpq
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hpq ⊢
      refine ⟨iso.map_rel_iff.mpr hpq.1, fun hEq => hpq.2 ?_⟩
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [← iso.symm_apply_apply p, h1],
          by rw [← iso.symm_apply_apply q, h2]⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [← iso.symm_apply_apply p, h1],
          by rw [← iso.symm_apply_apply q, h2]⟩)
    constructor
    · rintro ⟨w⟩; exact ⟨w.map { toFun := iso.symm, map_rel' := hstep }⟩
    · rintro ⟨w⟩
      exact ⟨(w.map { toFun := iso, map_rel' := hstep' }).copy
        (iso.apply_symm_apply x) (iso.apply_symm_apply y)⟩
  exact hcutA.2 (iso.symm u) (iso.symm v) (iso.symm.map_rel_iff.mpr huv)
    (iso.symm a) (iso.symm b)
    (SimpleGraph.mem_edgeSide.mpr (hdel_map.mp (SimpleGraph.mem_edgeSide.mp ha)))
    (fun h => hb (SimpleGraph.mem_edgeSide.mpr (hdel_map.mpr (SimpleGraph.mem_edgeSide.mp h))))

end Papers.arxiv_2111_05780
