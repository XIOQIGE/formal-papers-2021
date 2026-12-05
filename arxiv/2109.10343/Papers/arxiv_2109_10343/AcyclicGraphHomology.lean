module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2109_10343.GraphComplex

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Oriented Graph Chains, Cycle Homology Classes, and Acyclic Graph Vanishing

This module defines oriented `1`-chains along graph edges, walks, and closed cycles, packages
cycle homology classes in `H₁(G; ℤ)`, computes coefficient support on simple cycles, and proves the
vanishing of `ker ∂₀` and `H₁(G; ℤ)` for arbitrary acyclic graphs and trees.

## Main declarations

* `Papers.arxiv_2109_10343.orientedEdgeChain`,
  `Papers.arxiv_2109_10343.listPathChain`, `Papers.arxiv_2109_10343.cycleChain`,
  `Papers.arxiv_2109_10343.cycleHomologyClass`: oriented `1`-chains along edges, paths, and
  closed cycles, their boundary formulas, and cycle homology classes.
* `Papers.arxiv_2109_10343.cycleChain_apply_edgeCell_of_mem_cycleDarts`,
  `Papers.arxiv_2109_10343.cycleChain_support_of_nodup`,
  `Papers.arxiv_2109_10343.cycleChain_apply_eq_zero_of_notMem_cycleEdgeCells`: exact
  coefficient evaluation and support formulas for simple cycles.
* `Papers.arxiv_2109_10343.ker_boundary_zero_eq_bot_of_isAcyclic`,
  `Papers.arxiv_2109_10343.boundary_zero_injective_of_isAcyclic`,
  `Papers.arxiv_2109_10343.subsingleton_simplicialHomology_one_of_isAcyclic`,
  `Papers.arxiv_2109_10343.subsingleton_simplicialHomology_one_of_isTree`: vanishing of first
  simplicial homology for acyclic graphs and trees.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 2 (lines 93–118): `orientedEdgeChain`, `listPathChain`, `cycleChain`,
    `cycleHomologyClass`.
  - Section 3 (line 169): `ker_boundary_zero_eq_bot_of_isAcyclic`,
    `subsingleton_simplicialHomology_one_of_isAcyclic`,
    `subsingleton_simplicialHomology_one_of_isTree`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### 1. Oriented Edge Chains, Walk Chains, and Cycle Chains -/

section OrientedChains

variable {ι : Type*} [LinearOrder ι]

/-- The oriented `1`-chain corresponding to a directed edge `u → v` (`G.Adj u v`):
`+[u, v]` if `u < v` and `-[v, u]` if `v < u`. -/
noncomputable def orientedEdgeChain (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1 :=
  (if u < v then (1 : ℤ) else -1) • Finsupp.single (graphEdgeCell G h) 1

/-- Definitional equation for `orientedEdgeChain`. -/
lemma orientedEdgeChain_def (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    orientedEdgeChain G h =
      (if u < v then (1 : ℤ) else -1) • Finsupp.single (graphEdgeCell G h) 1 := by
  rfl

/-- Coefficient evaluation of `orientedEdgeChain G h` on its own `1`-cell `graphEdgeCell G h`. -/
@[simp, grind =]
theorem orientedEdgeChain_apply_self (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    orientedEdgeChain G h (graphEdgeCell G h) = if u < v then (1 : ℤ) else -1 := by
  rw [orientedEdgeChain_def, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Coefficient evaluation of `orientedEdgeChain G h` on any `1`-cell distinct from
`graphEdgeCell G h`. -/
theorem orientedEdgeChain_apply_of_ne (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v)
    {c : (graphSimplicialComplex G).RealizationCell 1} (hc : c ≠ graphEdgeCell G h) :
    orientedEdgeChain G h c = 0 := by
  rw [orientedEdgeChain_def, Finsupp.smul_apply, Finsupp.single_eq_of_ne hc, smul_zero]

/-- Reversing the orientation of an edge negates its oriented `1`-chain. -/
@[simp]
theorem orientedEdgeChain_symm (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    orientedEdgeChain G h.symm = -orientedEdgeChain G h := by
  rw [orientedEdgeChain_def, orientedEdgeChain_def, graphEdgeCell_symm G h]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hnot : ¬ v < u := huv.asymm
    simp [huv, hnot]
  · exact absurd rfl h.ne
  · have hnot : ¬ u < v := hvu.asymm
    simp [hvu, hnot]

private lemma boundary_single_graphEdgeCell_of_lt (G : SimpleGraph ι) {u v : ι}
    (h : G.Adj u v) (hlt : u < v) :
    OrderedSimplicialChain.boundary ℤ 0 (Finsupp.single (graphEdgeCell G h) (1 : ℤ)) =
      Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) v) 1 -
        Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) u) 1 := by
  have hlt' : ∀ w ∈ (RealizationCell.vertex (graphSimplicialComplex G) u).1.1, w < v := by
    intro w hw
    rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw
    exact hw ▸ hlt
  have hmem : insert v (RealizationCell.vertex (graphSimplicialComplex G) u).1.1 ∈
      graphSimplicialComplex G := by
    rw [RealizationCell.vertex_val]
    simpa [Finset.pair_comm] using pair_mem_graphSimplicialComplex_of_adj h
  have hcone : graphEdgeCell G h =
      (RealizationCell.vertex (graphSimplicialComplex G) u).cone v hlt' hmem := by
    apply RealizationCell.ext
    rw [graphEdgeCell_val, RealizationCell.cone_val, RealizationCell.vertex_val, Finset.pair_comm]
  have hface1 :
      ((RealizationCell.vertex (graphSimplicialComplex G) u).cone v hlt' hmem).face 1 =
        RealizationCell.vertex (graphSimplicialComplex G) u :=
    RealizationCell.face_cone_last _ v hlt' hmem
  rw [hcone, OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
    RealizationCell.face_cone_zero, hface1]
  simp [sub_eq_add_neg]

/-- The simplicial `0`-boundary of `orientedEdgeChain G h` (for `h : G.Adj u v`) is `[v] - [u]`. -/
@[simp]
theorem boundary_orientedEdgeChain (G : SimpleGraph ι) {u v : ι} (h : G.Adj u v) :
    OrderedSimplicialChain.boundary ℤ 0 (orientedEdgeChain G h) =
      Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) v) 1 -
        Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) u) 1 := by
  rw [orientedEdgeChain_def, map_smul]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp [huv, boundary_single_graphEdgeCell_of_lt G h huv]
  · exact absurd rfl h.ne
  · have hnot : ¬ u < v := hvu.asymm
    have hb := boundary_single_graphEdgeCell_of_lt G h.symm hvu
    rw [graphEdgeCell_symm G h] at hb
    simp only [hnot, ↓reduceIte, neg_smul, one_smul, hb, neg_sub]

/-- The `1`-chain associated to a `G.Adj`-chain `L : List ι`, summing the oriented edges along
consecutive vertices of `L`. -/
noncomputable def listPathChain (G : SimpleGraph ι) :
    (L : List ι) → L.IsChain G.Adj → OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1
  | [], _ => 0
  | [_], _ => 0
  | _ :: v :: rest, h =>
      let h' := List.isChain_cons_cons.mp h
      orientedEdgeChain G h'.1 + listPathChain G (v :: rest) h'.2

/-- The path chain of the empty list is `0`. -/
@[simp, grind =]
lemma listPathChain_nil (G : SimpleGraph ι) (h : ([] : List ι).IsChain G.Adj) :
    listPathChain G [] h = 0 := by rfl

/-- The path chain of a singleton list is `0`. -/
@[simp, grind =]
lemma listPathChain_singleton (G : SimpleGraph ι) (u : ι) (h : [u].IsChain G.Adj) :
    listPathChain G [u] h = 0 := by rfl

/-- Recursive unfolding of `listPathChain` on a chain of length at least `2`. -/
@[simp, grind =]
lemma listPathChain_cons_cons (G : SimpleGraph ι) (u v : ι) (rest : List ι)
    (h : (u :: v :: rest).IsChain G.Adj) :
    listPathChain G (u :: v :: rest) h =
      orientedEdgeChain G (List.isChain_cons_cons.mp h).1 +
        listPathChain G (v :: rest) (List.isChain_cons_cons.mp h).2 := by rfl

/-- Expresses `listPathChain G L h` as the sum of oriented edge chains along
`listPathDarts G L h`. -/
theorem listPathChain_eq_sum_listPathDarts (G : SimpleGraph ι) (L : List ι) (h : L.IsChain G.Adj) :
    listPathChain G L h =
      ((listPathDarts G L h).map fun d ↦ orientedEdgeChain G d.adj).sum := by
  induction L using List.twoStepInduction with
  | nil => simp
  | singleton _ => simp
  | cons_cons u v rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    simp [listPathChain_cons_cons, listPathDarts_cons_cons, ih v h'.2]

/-- The `0`-boundary of `listPathChain G L h` from `u` to `v` is `[v] - [u]`. -/
theorem boundary_listPathChain (G : SimpleGraph ι) {L : List ι} (h : L.IsChain G.Adj)
    {u v : ι} (hu : L.head? = some u) (hv : L.getLast? = some v) :
    OrderedSimplicialChain.boundary ℤ 0 (listPathChain G L h) =
      Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) v) 1 -
        Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) u) 1 := by
  induction L using List.twoStepInduction generalizing u v with
  | nil => simp at hu
  | singleton a =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    simp
  | cons_cons a b rest _ ih =>
    have h' := List.isChain_cons_cons.mp h
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hv_tail : (b :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    rw [listPathChain_cons_cons, map_add, boundary_orientedEdgeChain G h'.1,
      ih b h'.2 rfl hv_tail]
    abel

/-- The `1`-chain around a closed cycle `C`, obtained by closing `listPathChain G C hchain` with
`orientedEdgeChain G hclose`. -/
noncomputable def cycleChain (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1 :=
  listPathChain G C hchain + orientedEdgeChain G hclose

/-- Definitional equation for `cycleChain`. -/
lemma cycleChain_def (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    cycleChain G C hne hchain hclose = listPathChain G C hchain + orientedEdgeChain G hclose := by
  rfl

/-- Expresses `cycleChain G C hne hchain hclose` as the sum of oriented edge chains along
`cycleDarts G C hne hchain hclose`. -/
theorem cycleChain_eq_sum_cycleDarts (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    cycleChain G C hne hchain hclose =
      ((cycleDarts G C hne hchain hclose).map fun d ↦ orientedEdgeChain G d.adj).sum := by
  rw [cycleChain_def, cycleDarts_def, List.map_append, List.sum_append,
    listPathChain_eq_sum_listPathDarts]
  simp

/-- Every closed cycle chain `cycleChain G C hne hchain hclose` is a `1`-cycle (`∂₀ = 0`). -/
@[simp]
theorem boundary_cycleChain (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    OrderedSimplicialChain.boundary ℤ 0 (cycleChain G C hne hchain hclose) = 0 := by
  rw [cycleChain_def, map_add,
    boundary_listPathChain G hchain (List.head?_eq_some_head hne)
      (List.getLast?_eq_some_getLast hne),
    boundary_orientedEdgeChain G hclose]
  abel

/-- The homology class in `H₁(G; ℤ)` represented by a closed cycle `C`. -/
noncomputable def cycleHomologyClass (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    (graphSimplicialComplex G).SimplicialHomology ℤ 1 :=
  (simplicialHomologyOneEquivKer G).symm
    ⟨cycleChain G C hne hchain hclose, boundary_cycleChain G C hne hchain hclose⟩

/-- Definitional equation for `cycleHomologyClass`. -/
lemma cycleHomologyClass_def (G : SimpleGraph ι) (C : List ι) (hne : C ≠ [])
    (hchain : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    cycleHomologyClass G C hne hchain hclose =
      (simplicialHomologyOneEquivKer G).symm
        ⟨cycleChain G C hne hchain hclose, boundary_cycleChain G C hne hchain hclose⟩ := by
  rfl

/-- Applying `simplicialHomologyOneEquivKer G` to `cycleHomologyClass` recovers the cycle
`cycleChain` inside `ker ∂₀`. -/
@[simp, grind =]
theorem simplicialHomologyOneEquivKer_cycleHomologyClass (G : SimpleGraph ι)
    (C : List ι) (hne : C ≠ []) (hchain : C.IsChain G.Adj)
    (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    simplicialHomologyOneEquivKer G (cycleHomologyClass G C hne hchain hclose) =
      ⟨cycleChain G C hne hchain hclose, boundary_cycleChain G C hne hchain hclose⟩ := by
  rw [cycleHomologyClass_def, LinearEquiv.apply_symm_apply]

private lemma list_sum_orientedEdgeChain_apply_eq_zero (G : SimpleGraph ι) {L : List G.Dart}
    {c : (graphSimplicialComplex G).RealizationCell 1}
    (hc : ∀ d ∈ L, graphEdgeCell G d.adj ≠ c) :
    ((L.map fun d ↦ orientedEdgeChain G d.adj).sum) c = 0 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply]
    have h0 : orientedEdgeChain G d.adj c = 0 :=
      orientedEdgeChain_apply_of_ne G d.adj (Ne.symm (hc d List.mem_cons_self))
    have h1 := ih fun d' hd' ↦ hc d' (List.mem_cons_of_mem d hd')
    rw [h0, h1, zero_add]

private lemma list_sum_orientedEdgeChain_apply_of_nodup (G : SimpleGraph ι) {L : List G.Dart}
    (hnd : (L.map fun d ↦ graphEdgeCell G d.adj).Nodup) {d : G.Dart} (hd : d ∈ L) :
    ((L.map fun d' ↦ orientedEdgeChain G d'.adj).sum) (graphEdgeCell G d.adj) =
      if d.fst < d.snd then (1 : ℤ) else -1 := by
  induction L with
  | nil => simp at hd
  | cons d₀ ds ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply]
    rcases List.mem_cons.mp hd with rfl | hds
    · have htail : ((ds.map fun d' ↦ orientedEdgeChain G d'.adj).sum) (graphEdgeCell G d.adj) =
          0 :=
        list_sum_orientedEdgeChain_apply_eq_zero G fun d' hd' heq ↦ hnd.1 d' hd' heq
      rw [htail, add_zero, orientedEdgeChain_apply_self]
    · have hne : graphEdgeCell G d.adj ≠ graphEdgeCell G d₀.adj := fun heq ↦ hnd.1 d hds heq
      rw [orientedEdgeChain_apply_of_ne G d₀.adj hne, zero_add, ih hnd.2 hds]

/-- For a simple cycle `C` (`C.Nodup` and `3 ≤ C.length`), the coefficient of each traversed dart
`d ∈ cycleDarts G C ...` in `cycleChain G C ...` is `1` if `d.fst < d.snd` and `-1` otherwise. -/
theorem cycleChain_apply_edgeCell_of_mem_cycleDarts (G : SimpleGraph ι)
    (C : List ι) (hne : C ≠ []) (hchain : C.IsChain G.Adj)
    (hclose : G.Adj (C.getLast hne) (C.head hne))
    (hnodup : C.Nodup) (hlen : 3 ≤ C.length)
    {d : G.Dart} (hd : d ∈ cycleDarts G C hne hchain hclose) :
    cycleChain G C hne hchain hclose (graphEdgeCell G d.adj) =
      if d.fst < d.snd then (1 : ℤ) else -1 := by
  rw [cycleChain_eq_sum_cycleDarts]
  apply list_sum_orientedEdgeChain_apply_of_nodup
  · rw [cycleDarts_map_graphEdgeCell]
    exact cycleEdgeCells_nodup G C hne hchain hclose hnodup hlen
  · exact hd

/-- For a simple cycle `C` (`C.Nodup` and `3 ≤ C.length`), the support of `cycleChain G C ...`
equals `(cycleEdgeCells G C ...).toFinset`. -/
theorem cycleChain_support_of_nodup (G : SimpleGraph ι)
    (C : List ι) (hne : C ≠ []) (hchain : C.IsChain G.Adj)
    (hclose : G.Adj (C.getLast hne) (C.head hne))
    (hnodup : C.Nodup) (hlen : 3 ≤ C.length) :
    (cycleChain G C hne hchain hclose).support =
      (cycleEdgeCells G C hne hchain hclose).toFinset := by
  ext c
  rw [Finsupp.mem_support_iff, List.mem_toFinset,
    ← cycleDarts_map_graphEdgeCell G C hne hchain hclose, List.mem_map]
  constructor
  · intro hc_ne
    by_contra hnot
    push Not at hnot
    have h0 : cycleChain G C hne hchain hclose c = 0 := by
      rw [cycleChain_eq_sum_cycleDarts]
      exact list_sum_orientedEdgeChain_apply_eq_zero G fun d hd heq ↦ hnot d hd heq
    exact hc_ne h0
  · rintro ⟨d, hd, rfl⟩
    rw [cycleChain_apply_edgeCell_of_mem_cycleDarts G C hne hchain hclose hnodup hlen hd]
    split_ifs <;> decide

/-- Any `1`-cell not lying in `cycleEdgeCells G C ...` has coefficient `0` in
`cycleChain G C ...`. -/
theorem cycleChain_apply_eq_zero_of_notMem_cycleEdgeCells (G : SimpleGraph ι)
    (C : List ι) (hne : C ≠ []) (hchain : C.IsChain G.Adj)
    (hclose : G.Adj (C.getLast hne) (C.head hne))
    {c : (graphSimplicialComplex G).RealizationCell 1}
    (hc : c ∉ cycleEdgeCells G C hne hchain hclose) :
    cycleChain G C hne hchain hclose c = 0 := by
  rw [cycleChain_eq_sum_cycleDarts]
  refine list_sum_orientedEdgeChain_apply_eq_zero G fun d hd heq ↦ hc ?_
  rw [← cycleDarts_map_graphEdgeCell G C hne hchain hclose, List.mem_map]
  exact ⟨d, hd, heq⟩

end OrientedChains

/-! ### 2. Vanishing of `H₁` for Acyclic Graphs and Trees -/

section AcyclicVanishing

variable {ι : Type*} [LinearOrder ι]

private lemma exists_erase_eq_singleton {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (hs : s.card = 2) {x : ι} (hx : x ∈ s) :
    ∃ y, s.erase x = {y} ∧ y ≠ x ∧ y ∈ s := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hs])
  have hy_mem : y ∈ s.erase x := by rw [hy]; exact Finset.mem_singleton_self y
  exact ⟨y, hy, (Finset.mem_erase.mp hy_mem).1, (Finset.mem_erase.mp hy_mem).2⟩

/-- For an arbitrary (not necessarily finite) acyclic graph `G`, the module of `1`-cycles
`ker ∂₀` is trivial. -/
theorem ker_boundary_zero_eq_bot_of_isAcyclic {G : SimpleGraph ι} (hG : G.IsAcyclic) :
    LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  by_contra hzne
  have hsupp_ne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hzne
  let S : Finset ι := z.support.biUnion fun c ↦ c.1.1
  let V := { v : ι // v ∈ S }
  have hV_nonempty : Nonempty V := by
    obtain ⟨c₀, hc₀⟩ := hsupp_ne
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [c₀.2]; decide : 0 < c₀.1.1.card)
    exact ⟨⟨v₀, Finset.mem_biUnion.mpr ⟨c₀, hc₀, hv₀⟩⟩⟩
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ c ∈ z.support, x.1 ∈ c.1.1 ∧ y.1 ∈ c.1.1 ∧ x ≠ y
      symm := ⟨fun _ _ ⟨c, hc, hx, hy, hne⟩ ↦ ⟨c, hc, hy, hx, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, _, _, hne⟩ ↦ hne rfl⟩ }
  have hH_le : H ≤ G.induce (S : Set ι) := fun _ _ ⟨c, _, hx, hy, hne⟩ ↦
    (mem_graphSimplicialComplex_iff.mp c.1.2).2.1 hx hy (fun hxy ↦ hne (Subtype.ext hxy))
  classical
  obtain ⟨x, hx_deg⟩ := ((hG.induce (S : Set ι)).anti hH_le).exists_degree_le_one
  obtain ⟨c₀, hc₀_supp, hx_c₀⟩ := Finset.mem_biUnion.mp x.2
  obtain ⟨y₀, hy₀_eq, hy₀_ne, hy₀_c₀⟩ := exists_erase_eq_singleton c₀.2 hx_c₀
  let y : V := ⟨y₀, Finset.mem_biUnion.mpr ⟨c₀, hc₀_supp, hy₀_c₀⟩⟩
  have hxy_adj : H.Adj x y :=
    ⟨c₀, hc₀_supp, hx_c₀, hy₀_c₀, fun heq ↦ hy₀_ne (congrArg Subtype.val heq).symm⟩
  have huniq_cell : ∀ c ∈ z.support, x.1 ∈ c.1.1 → c = c₀ := by
    intro c hc hx_c
    obtain ⟨w₀, hw₀_eq, hw₀_ne, hw₀_c⟩ := exists_erase_eq_singleton c.2 hx_c
    let w : V := ⟨w₀, Finset.mem_biUnion.mpr ⟨c, hc, hw₀_c⟩⟩
    have hxw_adj : H.Adj x w :=
      ⟨c, hc, hx_c, hw₀_c, fun heq ↦ hw₀_ne (congrArg Subtype.val heq).symm⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_deg
    have hw₀y₀ : w₀ = y₀ := congrArg Subtype.val <| Finset.card_le_one.mp hx_deg w
      ((SimpleGraph.mem_neighborFinset H x w).mpr hxw_adj) y
      ((SimpleGraph.mem_neighborFinset H x y).mpr hxy_adj)
    exact RealizationCell.ext (by
      rw [← Finset.insert_erase hx_c, ← Finset.insert_erase hx_c₀, hw₀_eq, hy₀_eq, hw₀y₀])
  have hzero : OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0 z
      (RealizationCell.vertex (graphSimplicialComplex G) x.1) = 0 := by
    rw [hz, Finsupp.coe_zero, Pi.zero_apply]
  have hsum : OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0 z
      (RealizationCell.vertex (graphSimplicialComplex G) x.1) =
      ∑ c ∈ z.support, z c * OrderedSimplicialChain.boundaryCell ℤ c
        (RealizationCell.vertex (graphSimplicialComplex G) x.1) := by
    conv_lhs => rw [← z.sum_single]
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsmul : Finsupp.single c (z c) = z c • Finsupp.single c (1 : ℤ) := by simp
    rw [hsmul, map_smul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      smul_eq_mul]
  rw [hsum, Finset.sum_eq_single c₀] at hzero
  · have hsub : (RealizationCell.vertex (graphSimplicialComplex G) x.1).1.1 ⊆ c₀.1.1 := by
      rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]; exact hx_c₀
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hc₀_supp)
      ((OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℤ c₀ _).mpr hsub) hzero
  · intro c hc hne_c
    have hnot_sub : ¬ (RealizationCell.vertex (graphSimplicialComplex G) x.1).1.1 ⊆ c.1.1 := by
      rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
      exact fun hmem ↦ hne_c (huniq_cell c hc hmem)
    rw [OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ c _ hnot_sub, mul_zero]
  · intro habs
    exact absurd hc₀_supp habs

/-- On an acyclic graph `G`, the `0`-boundary map `∂₀` on ordered `1`-chains is injective. -/
theorem boundary_zero_injective_of_isAcyclic {G : SimpleGraph ι} (hG : G.IsAcyclic) :
    Function.Injective
      (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) :=
  LinearMap.ker_eq_bot.mp (ker_boundary_zero_eq_bot_of_isAcyclic hG)

/-- The first simplicial homology `H₁(G; ℤ)` of any acyclic graph `G` is a subsingleton (trivial).
-/
theorem subsingleton_simplicialHomology_one_of_isAcyclic {G : SimpleGraph ι} (hG : G.IsAcyclic) :
    Subsingleton ((graphSimplicialComplex G).SimplicialHomology ℤ 1) := by
  have hker := ker_boundary_zero_eq_bot_of_isAcyclic hG
  have hsub : Subsingleton (LinearMap.ker
      (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)) := by
    rw [hker]
    infer_instance
  exact (simplicialHomologyOneEquivKer G).toEquiv.subsingleton

/-- The first simplicial homology `H₁(T; ℤ)` of any tree `T` is a subsingleton (trivial). -/
theorem subsingleton_simplicialHomology_one_of_isTree {G : SimpleGraph ι} (hG : G.IsTree) :
    Subsingleton ((graphSimplicialComplex G).SimplicialHomology ℤ 1) :=
  subsingleton_simplicialHomology_one_of_isAcyclic hG.isAcyclic

end AcyclicVanishing

end

end Papers.arxiv_2109_10343
