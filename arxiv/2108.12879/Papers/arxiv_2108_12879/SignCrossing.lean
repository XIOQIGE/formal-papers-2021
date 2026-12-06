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

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sign-Crossing Gadget, Multiple Crossings, Subdivision, and Weight-$k$ Fans

This module formalizes Section 2.1 of Curticapean and Xia (`arXiv:2108.12879`):

* `PerfectMatchingEdges`: representation of perfect matchings as `Finset (Sym2 V)` edge sets,
  canonically equivalent to `{M : G.Subgraph // M.IsPerfectMatching}`.
* `signCrossingGadget`, `signCrossingWeight`: the 6-vertex planar sign-crossing matchgate of
  Cai and Gorenstein (Figure `fig: sign-crossing`), with exact signature evaluation across all
  `2^4 = 16` external port configurations (Figure `fig: crossing-states`).
* `lemma_signCrossing` (**Lemma 3 / `lem: sign-crossing`**): inserting a sign-crossing gadget at
  distinct weight-`1` edges `e, f` multiplies each perfect matching `M` by `χ_{e,f}(M)`.
* `corollary_multipleCrossings` (**Corollary 4 / `cor: multiple-crossings`**): iterating
  sign-crossing insertions across `t` crossings multiplies each perfect matching `M` by
  `∏ i, χ_{e_i, f_i}(M)` (supporting repeated crossings of the same edge pair).
* `subdivideEdge2` & `perfMatchWeighted_subdivideEdge2`: 2-vertex edge subdivision preserves
  `#PerfMatch` and links the outer segments' membership to the original edge.
* `replaceEdgeWithFan` & `perfMatchWeighted_replaceEdgeWithFan`: replacing a single edge by `k`
  internally disjoint length-3 paths evaluates its weight at `k` (used in Lemma 10).
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

/-! ### 1. Edge-Set Representation of Perfect Matchings -/

section PerfectMatchingEdges

variable {V : Type*}

/-- A perfect matching of `G` represented as a finite set of edges `E : Finset (Sym2 V)` such that
every edge of `E` lies in `G.edgeSet` and every vertex is incident to a unique edge of `E`. -/
noncomputable abbrev PerfectMatchingEdges (G : SimpleGraph V) : Type _ :=
  let : DecidableEq V := Classical.decEq V
  {E : Finset (Sym2 V) //
    (∀ e ∈ E, e ∈ G.edgeSet) ∧ ∀ v : V, (E.filter (fun e ↦ v ∈ e)).card = 1}

/-- Every edge in a `PerfectMatchingEdges` is non-diagonal. -/
theorem PerfectMatchingEdges.not_isDiag {G : SimpleGraph V} (E : PerfectMatchingEdges G)
    {e : Sym2 V} (he : e ∈ E.1) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (E.2.1 e he)

/-- Canonical bijection between Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching` and
`PerfectMatchingEdges`. -/
@[expose]
noncomputable def perfectMatchingEquivEdges [Finite V] (G : SimpleGraph V) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ PerfectMatchingEdges G :=
  let : DecidableEq V := Classical.decEq V
  let : Fintype V := Fintype.ofFinite V
  { toFun := fun M ↦
      let : DecidablePred (· ∈ M.1.edgeSet) := Classical.decPred _
      ⟨M.1.edgeSet.toFinset, fun e he ↦ M.1.edgeSet_subset (Set.mem_toFinset.mp he),
      fun v ↦ by
        obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) v
        have hfilt : M.1.edgeSet.toFinset.filter (fun e ↦ v ∈ e) = {s(v, w)} := by
          ext e
          simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Subgraph.mem_edgeSet, Sym2.mem_iff]
            constructor
            · rintro ⟨hab, rfl | rfl⟩
              · rw [huniq b hab]
              · rw [huniq a hab.symm, Sym2.eq_swap]
            · intro heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hw, Or.inl rfl⟩
              · exact ⟨hw.symm, Or.inr rfl⟩
        rw [hfilt, Finset.card_singleton]⟩
    invFun := fun E ↦ ⟨{
      verts := Set.univ
      Adj := fun u v ↦ s(u, v) ∈ E.1
      adj_sub := fun {u v} h ↦ G.mem_edgeSet.mp (E.2.1 s(u, v) h)
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
    }, by
      rw [Subgraph.isPerfectMatching_iff]
      intro v
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (E.2.2 v)
      have he_mem : e ∈ E.1.filter (fun x ↦ v ∈ x) := by rw [he]; exact Finset.mem_singleton_self e
      obtain ⟨heE, hve⟩ := Finset.mem_filter.mp he_mem
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      refine ⟨w, heE, fun y hy ↦ ?_⟩
      have hy_mem : s(v, y) ∈ E.1.filter (fun x ↦ v ∈ x) :=
        Finset.mem_filter.mpr ⟨hy, Sym2.mem_mk_left v y⟩
      rw [he, Finset.mem_singleton] at hy_mem
      rcases Sym2.eq_iff.mp hy_mem with ⟨_, rfl⟩ | ⟨hvy, rfl⟩
      · rfl
      · exact (G.loopless.irrefl _ (G.mem_edgeSet.mp (E.2.1 _ hy) |> fun h ↦ hvy ▸ h)).elim⟩
    left_inv := fun M ↦ by
      apply Subtype.ext
      ext u v
      · simp only [Set.mem_univ, true_iff]
        obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) u
        exact M.1.edge_vert hw
      · simp only [Set.mem_toFinset, Subgraph.mem_edgeSet]
    right_inv := fun E ↦ by
      apply Subtype.ext
      ext e
      induction e using Sym2.ind with
      | _ u v => simp only [Set.mem_toFinset, Subgraph.mem_edgeSet] }

/-- Weighted perfect matching sum expressed over `PerfectMatchingEdges`. -/
theorem perfMatchWeighted_eq_sum_edges {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) :
    perfMatchWeighted G w = by
      classical
      have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
      exact ∑ E : PerfectMatchingEdges G, ∏ e ∈ E.1, w e := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [perfMatchWeighted_eq]
  refine Finset.sum_equiv (perfectMatchingEquivEdges G) (by simp) fun M _ ↦ ?_
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]

end PerfectMatchingEdges

/-! ### 2. The 6-Vertex Planar Sign-Crossing Gadget -/

section SignCrossingGadget

/-- Adjacency predicate for the 6-vertex planar sign-crossing gadget of Cai and Gorenstein
(Figure `fig: sign-crossing`): ports `0 = N, 1 = W, 2 = S, 3 = E`, internal vertices `4 = a, 5 = b`,
6 cycle edges `(0,4), (4,1), (1,2), (2,5), (5,3), (3,0)` of weight `1`, and internal chord `(4,5)`
of weight `-1`. -/
@[expose]
def signCrossingAdj (i j : Fin 6) : Bool :=
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 4 && j == 1) || (i == 1 && j == 4) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 2 && j == 5) || (i == 5 && j == 2) ||
  (i == 5 && j == 3) || (i == 3 && j == 5) ||
  (i == 3 && j == 0) || (i == 0 && j == 3) ||
  (i == 4 && j == 5) || (i == 5 && j == 4)

/-- The 6-vertex planar sign-crossing gadget graph `S`. -/
@[expose]
def signCrossingGadget : SimpleGraph (Fin 6) where
  Adj i j := signCrossingAdj i j = true
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [signCrossingAdj]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [signCrossingAdj] at h⟩

instance : DecidableRel signCrossingGadget.Adj := fun i j ↦
  inferInstanceAs (Decidable (signCrossingAdj i j = true))

/-- Weight function on `signCrossingGadget`: `-1` on the internal chord `s(4, 5)` and `1` on all
other edges. -/
@[expose]
def signCrossingWeight {R : Type*} [Ring R] (e : Sym2 (Fin 6)) : R :=
  if e = s((4 : Fin 6), (5 : Fin 6)) then -1 else 1

theorem signCrossingWeight_eq {R : Type*} [Ring R] (e : Sym2 (Fin 6)) :
    signCrossingWeight (R := R) e = if e = s((4 : Fin 6), (5 : Fin 6)) then -1 else 1 := rfl

/-- Internal edge sets of `signCrossingGadget` compatible with external port matching indicator
`T : Fin 4 → Bool` (where `T i = true` means port `i` is matched externally). -/
@[expose]
def GadgetExt (T : Fin 4 → Bool) : Type :=
  {E : Finset (Sym2 (Fin 6)) //
    (∀ e ∈ E, e ∈ signCrossingGadget.edgeSet) ∧
    (∀ i : Fin 4, (E.filter (fun e ↦ (i.castLE (by omega) : Fin 6) ∈ e)).card =
      if T i then 0 else 1) ∧
    (E.filter (fun e ↦ (4 : Fin 6) ∈ e)).card = 1 ∧
    (E.filter (fun e ↦ (5 : Fin 6) ∈ e)).card = 1}

instance (T : Fin 4 → Bool) : Fintype (GadgetExt T) :=
  inferInstanceAs (Fintype { _E : Finset (Sym2 (Fin 6)) // _ })

/-- Weighted sum of internal matchings of `signCrossingGadget` for external port state `T`
(Figure `fig: crossing-states`). -/
@[expose]
def signCrossingSignature {R : Type*} [CommRing R] (T : Fin 4 → Bool) : R :=
  ∑ E : GadgetExt T, ∏ e ∈ E.1, signCrossingWeight (R := R) e

/-- The 7 edges of `signCrossingGadget` as an explicit finset. -/
private def gadgetEdgeFinset : Finset (Sym2 (Fin 6)) :=
  {s(0, 4), s(4, 1), s(1, 2), s(2, 5), s(5, 3), s(3, 0), s(4, 5)}

private lemma gadget_edge_mem_iff (e : Sym2 (Fin 6)) :
    e ∈ signCrossingGadget.edgeSet ↔ e ∈ gadgetEdgeFinset := by
  induction e using Sym2.ind with
  | _ i j =>
    fin_cases i <;> fin_cases j <;> decide

private def gadgetExtList (T : Fin 4 → Bool) : List (Finset (Sym2 (Fin 6))) :=
  match T 0, T 1, T 2, T 3 with
  | false, false, false, false =>
    [{s(0, 4), s(1, 2), s(5, 3)}, {s(4, 1), s(2, 5), s(3, 0)}, {s(3, 0), s(1, 2), s(4, 5)}]
  | false, true, false, true => [{s(0, 4), s(2, 5)}]
  | true, false, true, false => [{s(4, 1), s(5, 3)}]
  | true, true, true, true => [{s(4, 5)}]
  | true, false, false, true => [{s(4, 1), s(2, 5)}, {s(1, 2), s(4, 5)}]
  | false, true, true, false => [{s(0, 4), s(5, 3)}, {s(3, 0), s(4, 5)}]
  | _, _, _, _ => []

private lemma gadgetExt_subset_powerset (T : Fin 4 → Bool) (E : Finset (Sym2 (Fin 6))) :
    ((∀ e ∈ E, e ∈ signCrossingGadget.edgeSet) ∧
      (∀ i : Fin 4, (E.filter (fun e ↦ (i.castLE (by omega) : Fin 6) ∈ e)).card =
        if T i then 0 else 1) ∧
      (E.filter (fun e ↦ (4 : Fin 6) ∈ e)).card = 1 ∧
      (E.filter (fun e ↦ (5 : Fin 6) ∈ e)).card = 1) ↔
    E ∈ gadgetExtList T := by
  have hsub : ∀ E : Finset (Sym2 (Fin 6)),
      (∀ e ∈ E, e ∈ signCrossingGadget.edgeSet) ↔ E ∈ gadgetEdgeFinset.powerset := fun E ↦ by
    simp only [Finset.mem_powerset, Finset.subset_iff, gadget_edge_mem_iff]
  rw [hsub]
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      let f : Fin 4 → Bool := ![b0, b1, b2, b3]
      (gadgetEdgeFinset.powerset.filter fun E ↦
        (∀ i : Fin 4, (E.filter (fun e ↦ (i.castLE (by omega) : Fin 6) ∈ e)).card =
          if f i then 0 else 1) ∧
        (E.filter (fun e ↦ (4 : Fin 6) ∈ e)).card = 1 ∧
        (E.filter (fun e ↦ (5 : Fin 6) ∈ e)).card = 1) = (gadgetExtList f).toFinset := by
    decide
  have hT : T = ![T 0, T 1, T 2, T 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hT]
  have hc := hcheck (T 0) (T 1) (T 2) (T 3)
  have hmem := Finset.ext_iff.mp hc E
  simpa only [Finset.mem_filter, List.mem_toFinset] using hmem

/-- **Figure `fig: crossing-states` calculation**: the sign-crossing gadget signature is `1` on
`(0,0,0,0)`, `(0,1,0,1)`, `(1,0,1,0)`, `-1` on `(1,1,1,1)`, and `0` on all other 12 port states. -/
theorem signCrossingSignature_eq {R : Type*} [CommRing R] (T : Fin 4 → Bool) :
    signCrossingSignature (R := R) T =
      if T 0 = T 2 ∧ T 1 = T 3 then
        if T 0 && T 1 then -1 else 1
      else 0 := by
  unfold signCrossingSignature
  have hsum : (∑ E : GadgetExt T, ∏ e ∈ E.1, signCrossingWeight (R := R) e) =
      ∑ E ∈ (gadgetExtList T).toFinset, ∏ e ∈ E, signCrossingWeight (R := R) e := by
    refine Finset.sum_nbij (fun E : GadgetExt T ↦ E.1) ?_ ?_ ?_ ?_
    · intro E _
      exact List.mem_toFinset.mpr ((gadgetExt_subset_powerset T E.1).mp E.2)
    · intro E₁ _ E₂ _ h
      exact Subtype.ext h
    · intro E hE
      exact ⟨⟨E, (gadgetExt_subset_powerset T E).mpr (List.mem_toFinset.mp hE)⟩,
        Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hsum]
  have hnodup : (gadgetExtList T).Nodup := by
    have hT : T = ![T 0, T 1, T 2, T 3] := by funext i; fin_cases i <;> rfl
    rw [hT]
    rcases T 0 with _ | _ <;> rcases T 1 with _ | _ <;>
      rcases T 2 with _ | _ <;> rcases T 3 with _ | _ <;> decide
  rw [List.sum_toFinset _ hnodup]
  rcases h0 : T 0 with _ | _ <;> rcases h1 : T 1 with _ | _ <;>
    rcases h2 : T 2 with _ | _ <;> rcases h3 : T 3 with _ | _ <;>
    simp [gadgetExtList, h0, h1, h2, h3, signCrossingWeight]

end SignCrossingGadget

/-! ### 3. Inserting a Sign-Crossing Gadget (Lemma 3 & Corollary 4) -/

section InsertSignCrossing

variable {V : Type*}

/-- Graph obtained from `G` by deleting edges `s(u₁, u₂)` and `s(v₁, v₂)` and inserting a
6-vertex planar sign-crossing gadget `Fin 6` connected via external edges
`e₁ = (u₁, 0), f₁ = (v₁, 1), e₂ = (u₂, 2), f₂ = (v₂, 3)`. -/
@[expose]
def insertSignCrossing (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V) :
    SimpleGraph (V ⊕ Fin 6) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b ∧ s(a, b) ≠ s(u₁, u₂) ∧ s(a, b) ≠ s(v₁, v₂)
    | Sum.inr i, Sum.inr j => signCrossingGadget.Adj i j
    | Sum.inl a, Sum.inr i =>
      (a = u₁ ∧ i = 0) ∨ (a = v₁ ∧ i = 1) ∨ (a = u₂ ∧ i = 2) ∨ (a = v₂ ∧ i = 3)
    | Sum.inr i, Sum.inl a =>
      (a = u₁ ∧ i = 0) ∨ (a = v₁ ∧ i = 1) ∨ (a = u₂ ∧ i = 2) ∨ (a = v₂ ∧ i = 3)
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1, by rw [Sym2.eq_swap]; exact h.2.2⟩
    · exact h
    · exact h
    · exact (signCrossingGadget.adj_comm _ _).mp h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl a h.1
    · exact signCrossingGadget.loopless.irrefl i h⟩

theorem insertSignCrossing_adj_inl_inl (G : SimpleGraph V) (u₁ u₂ v₁ v₂ a b : V) :
    (insertSignCrossing G u₁ u₂ v₁ v₂).Adj (Sum.inl a) (Sum.inl b) ↔
      G.Adj a b ∧ s(a, b) ≠ s(u₁, u₂) ∧ s(a, b) ≠ s(v₁, v₂) := Iff.rfl
theorem insertSignCrossing_adj_inr_inr (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V) (i j : Fin 6) :
    (insertSignCrossing G u₁ u₂ v₁ v₂).Adj (Sum.inr i) (Sum.inr j) ↔
      signCrossingGadget.Adj i j := Iff.rfl
theorem insertSignCrossing_adj_inl_inr (G : SimpleGraph V) (u₁ u₂ v₁ v₂ a : V) (i : Fin 6) :
    (insertSignCrossing G u₁ u₂ v₁ v₂).Adj (Sum.inl a) (Sum.inr i) ↔
      (a = u₁ ∧ i = 0) ∨ (a = v₁ ∧ i = 1) ∨ (a = u₂ ∧ i = 2) ∨ (a = v₂ ∧ i = 3) := Iff.rfl
theorem insertSignCrossing_adj_inr_inl (G : SimpleGraph V) (u₁ u₂ v₁ v₂ a : V) (i : Fin 6) :
    (insertSignCrossing G u₁ u₂ v₁ v₂).Adj (Sum.inr i) (Sum.inl a) ↔
      (a = u₁ ∧ i = 0) ∨ (a = v₁ ∧ i = 1) ∨ (a = u₂ ∧ i = 2) ∨ (a = v₂ ∧ i = 3) := Iff.rfl

/-- Edge weights on `insertSignCrossing G u₁ u₂ v₁ v₂`: preserves `w` on `G`, puts `1` on the
four external edges, and uses `signCrossingWeight` inside the gadget. -/
@[expose]
def insertSignCrossingWeight {R : Type*} [Ring R] (w : Sym2 V → R) :
    Sym2 (V ⊕ Fin 6) → R :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inl b => w s(a, b)
    | Sum.inr i, Sum.inr j => signCrossingWeight s(i, j)
    | _, _ => 1, by
    rintro (a | i) (b | j)
    · exact congrArg w (Sym2.eq_swap)
    · rfl
    · rfl
    · exact congrArg signCrossingWeight Sym2.eq_swap⟩

@[simp] theorem insertSignCrossingWeight_inl_inl {R : Type*} [Ring R] (w : Sym2 V → R) (a b : V) :
    insertSignCrossingWeight w s(Sum.inl a, Sum.inl b) = w s(a, b) := by
  simp [insertSignCrossingWeight]
@[simp] theorem insertSignCrossingWeight_inr_inr {R : Type*} [Ring R] (w : Sym2 V → R)
    (i j : Fin 6) :
    insertSignCrossingWeight w s(Sum.inr i, Sum.inr j) = signCrossingWeight s(i, j) := by
  simp [insertSignCrossingWeight]
@[simp] theorem insertSignCrossingWeight_inl_inr {R : Type*} [Ring R] (w : Sym2 V → R) (a : V)
    (i : Fin 6) : insertSignCrossingWeight w s(Sum.inl a, Sum.inr i) = 1 := by
  simp [insertSignCrossingWeight]
@[simp] theorem insertSignCrossingWeight_inr_inl {R : Type*} [Ring R] (w : Sym2 V → R) (i : Fin 6)
    (a : V) : insertSignCrossingWeight w s(Sum.inr i, Sum.inl a) = 1 := by
  simp [insertSignCrossingWeight]

/-- The 4 external edges of the inserted sign-crossing gadget. -/
@[expose]
def externalEdge (u₁ u₂ v₁ v₂ : V) : Fin 4 → Sym2 (V ⊕ Fin 6)
  | 0 => s(Sum.inl u₁, Sum.inr 0)
  | 1 => s(Sum.inl v₁, Sum.inr 1)
  | 2 => s(Sum.inl u₂, Sum.inr 2)
  | 3 => s(Sum.inl v₂, Sum.inr 3)

private lemma externalEdge_injective (u₁ u₂ v₁ v₂ : V) :
    Function.Injective (externalEdge u₁ u₂ v₁ v₂) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [externalEdge] at h ⊢

/-- Outer-graph partial matchings of `G - {e, f}` compatible with external port state `T`. -/
private noncomputable abbrev OuterExt (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V)
    (T : Fin 4 → Bool) : Type _ :=
  let : DecidableEq V := Classical.decEq V
  {E : Finset (Sym2 V) //
    (∀ e ∈ E, e ∈ G.edgeSet ∧ e ≠ s(u₁, u₂) ∧ e ≠ s(v₁, v₂)) ∧
    ∀ v : V,
      (E.filter (fun e ↦ v ∈ e)).card +
        (Finset.univ.filter (fun i : Fin 4 ↦
          T i = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i)).card = 1}

/-- Decomposing a perfect matching of `insertSignCrossing G u₁ u₂ v₁ v₂` into its external port
state `T : Fin 4 → Bool`, its outer edges in `OuterExt`, and its gadget edges in `GadgetExt`. -/
private noncomputable def insertMatchingDecomp [Finite V]
    (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V) :
    PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂) ≃
      Σ T : Fin 4 → Bool, OuterExt G u₁ u₂ v₁ v₂ T × GadgetExt T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let extSet : (Fin 4 → Bool) → Finset (Sym2 (V ⊕ Fin 6)) := fun T ↦
    (Finset.univ.filter (fun i : Fin 4 ↦ T i = true)).image (externalEdge u₁ u₂ v₁ v₂)
  let inlMap : Finset (Sym2 V) → Finset (Sym2 (V ⊕ Fin 6)) := fun E ↦
    E.image (Sym2.map Sum.inl)
  let inrMap : Finset (Sym2 (Fin 6)) → Finset (Sym2 (V ⊕ Fin 6)) := fun E ↦
    E.image (Sym2.map Sum.inr)
  have hmem_ext : ∀ (T : Fin 4 → Bool) (x : Sym2 (V ⊕ Fin 6)),
      x ∈ extSet T ↔ ∃ i : Fin 4, T i = true ∧ externalEdge u₁ u₂ v₁ v₂ i = x := by
    intro T x
    simp [extSet]
  have hdisj1 : ∀ (T : Fin 4 → Bool) (Eo : Finset (Sym2 V)),
      Disjoint (inlMap Eo) (extSet T) := by
    intro T Eo
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨i, _, hi⟩ := (hmem_ext T _).mp hx2
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases i <;> simp [externalEdge] at hi
  have hdisj2 : ∀ (T : Fin 4 → Bool) (Eg : Finset (Sym2 (Fin 6))),
      Disjoint (inrMap Eg) (extSet T) := by
    intro T Eg
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨i, _, hi⟩ := (hmem_ext T _).mp hx2
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases i <;> simp [externalEdge] at hi
  have hdisj3 : ∀ (Eo : Finset (Sym2 V)) (Eg : Finset (Sym2 (Fin 6))),
      Disjoint (inlMap Eo) (inrMap Eg) := by
    intro Eo Eg
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨e2, _, h2⟩ := Finset.mem_image.mp hx2
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d => simp at h2
  have hin_ext_inl : ∀ (T : Fin 4 → Bool) (v : V),
      ((extSet T).filter (fun e ↦ Sum.inl v ∈ e)).card =
        (Finset.univ.filter (fun i : Fin 4 ↦
          T i = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i)).card := by
    intro T v
    rw [Finset.filter_image, Finset.card_image_of_injective _ (externalEdge_injective u₁ u₂ v₁ v₂)]
    congr 1; ext i; simp
  have hin_ext_inr : ∀ (T : Fin 4 → Bool) (k : Fin 6),
      ((extSet T).filter (fun e ↦ Sum.inr k ∈ e)).card =
        if h : k.1 < 4 then if T ⟨k.1, h⟩ then 1 else 0 else 0 := by
    intro T k
    rw [Finset.filter_image, Finset.card_image_of_injective _ (externalEdge_injective u₁ u₂ v₁ v₂)]
    fin_cases k
    · by_cases h0 : T 0 = true
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (0 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = {0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h0]
        simp [Finset.filter_filter, this, h0]
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (0 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h0]
        simp [Finset.filter_filter, this, h0]
    · by_cases h1 : T 1 = true
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (1 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = {1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h1]
        simp [Finset.filter_filter, this, h1]
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (1 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h1]
        simp [Finset.filter_filter, this, h1]
    · by_cases h2 : T 2 = true
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (2 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = {2} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h2]
        simp [Finset.filter_filter, this, h2]
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (2 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h2]
        simp [Finset.filter_filter, this, h2]
    · by_cases h3 : T 3 = true
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (3 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = {3} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h3]
        simp [Finset.filter_filter, this, h3]
      · have : (Finset.univ.filter fun i : Fin 4 ↦
            T i = true ∧ Sum.inr (3 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          fin_cases i <;> simp [externalEdge, Sym2.mem_iff, h3]
        simp [Finset.filter_filter, this, h3]
    · have : (Finset.univ.filter fun i : Fin 4 ↦
          T i = true ∧ Sum.inr (4 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        fin_cases i <;> simp [externalEdge, Sym2.mem_iff]
      simp [Finset.filter_filter, this]
    · have : (Finset.univ.filter fun i : Fin 4 ↦
          T i = true ∧ Sum.inr (5 : Fin 6) ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        fin_cases i <;> simp [externalEdge, Sym2.mem_iff]
      simp [Finset.filter_filter, this]
  have hcard_inl_map : ∀ (Eo : Finset (Sym2 V)) (v : V),
      ((inlMap Eo).filter (fun e ↦ Sum.inl v ∈ e)).card = (Eo.filter (fun e ↦ v ∈ e)).card := by
    intro Eo v
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ a b => simp
  have hcard_inr_map : ∀ (Eg : Finset (Sym2 (Fin 6))) (k : Fin 6),
      ((inrMap Eg).filter (fun e ↦ Sum.inr k ∈ e)).card = (Eg.filter (fun e ↦ k ∈ e)).card := by
    intro Eg k
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ a b => simp
  have hcard_inl_zero : ∀ (Eg : Finset (Sym2 (Fin 6))) (v : V),
      ((inrMap Eg).filter (fun e ↦ Sum.inl v ∈ e)).card = 0 := by
    intro Eg v
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    induction e using Sym2.ind with
    | _ a b => simp
  have hcard_inr_zero : ∀ (Eo : Finset (Sym2 V)) (k : Fin 6),
      ((inlMap Eo).filter (fun e ↦ Sum.inr k ∈ e)).card = 0 := by
    intro Eo k
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    induction e using Sym2.ind with
    | _ a b => simp
  have hdecomp : ∀ (E : PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂)),
      let T : Fin 4 → Bool := fun i ↦ decide (externalEdge u₁ u₂ v₁ v₂ i ∈ E.1)
      let Eo : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inl e ∈ E.1)
      let Eg : Finset (Sym2 (Fin 6)) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inr e ∈ E.1)
      E.1 = inlMap Eo ∪ inrMap Eg ∪ extSet T := by
    intro E T Eo Eg
    ext x
    simp only [Finset.mem_union, inlMap, inrMap, Eo, Eg, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, hmem_ext, T, decide_eq_true_eq]
    constructor
    · intro hx
      have hG := E.2.1 x hx
      induction x using Sym2.ind with
      | _ a b =>
        rcases a with a | i <;> rcases b with b | j
        · exact Or.inl (Or.inl ⟨s(a, b), hx, rfl⟩)
        · simp only [SimpleGraph.mem_edgeSet, insertSignCrossing] at hG
          rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨0, hx, rfl⟩
          · exact Or.inr ⟨1, hx, rfl⟩
          · exact Or.inr ⟨2, hx, rfl⟩
          · exact Or.inr ⟨3, hx, rfl⟩
        · simp only [SimpleGraph.mem_edgeSet, insertSignCrossing] at hG
          rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨0, by rw [externalEdge, Sym2.eq_swap]; exact hx, Sym2.eq_swap⟩
          · exact Or.inr ⟨1, by rw [externalEdge, Sym2.eq_swap]; exact hx, Sym2.eq_swap⟩
          · exact Or.inr ⟨2, by rw [externalEdge, Sym2.eq_swap]; exact hx, Sym2.eq_swap⟩
          · exact Or.inr ⟨3, by rw [externalEdge, Sym2.eq_swap]; exact hx, Sym2.eq_swap⟩
        · exact Or.inl (Or.inr ⟨s(i, j), hx, rfl⟩)
    · rintro ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, hi, rfl⟩) <;> exact ‹_›
  refine
    { toFun := fun E ↦
        let T : Fin 4 → Bool := fun i ↦ decide (externalEdge u₁ u₂ v₁ v₂ i ∈ E.1)
        let Eo : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inl e ∈ E.1)
        let Eg : Finset (Sym2 (Fin 6)) := Finset.univ.filter (fun e ↦ Sym2.map Sum.inr e ∈ E.1)
        ⟨T, ⟨Eo, ?_, ?_⟩, ⟨Eg, ?_, ?_, ?_, ?_⟩⟩
      invFun := fun ⟨T, Eo, Eg⟩ ↦
        ⟨inlMap Eo.1 ∪ inrMap Eg.1 ∪ extSet T, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e he
    have hmem : Sym2.map Sum.inl e ∈ E.1 := (Finset.mem_filter.mp he).2
    have hG := E.2.1 _ hmem
    induction e using Sym2.ind with
    | _ a b => exact hG
  · intro v
    have hv : (E.1.filter (fun e ↦ Sum.inl v ∈ e)).card = 1 := by
      convert E.2.2 (Sum.inl v)
    rw [hdecomp E, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_union_left.mpr ⟨hdisj1 _ _, hdisj2 _ _⟩)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj3 _ _)),
      hcard_inl_map, hcard_inl_zero, add_zero, hin_ext_inl] at hv
    convert hv
  · intro e he
    have hmem : Sym2.map Sum.inr e ∈ E.1 := (Finset.mem_filter.mp he).2
    have hG := E.2.1 _ hmem
    induction e using Sym2.ind with
    | _ i j => exact hG
  · intro i
    have hi : (E.1.filter (fun e ↦ Sum.inr (i.castLE (by omega)) ∈ e)).card = 1 := by
      convert E.2.2 (Sum.inr (i.castLE (by omega)))
    rw [hdecomp E, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_union_left.mpr ⟨hdisj1 _ _, hdisj2 _ _⟩)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj3 _ _)),
      hcard_inr_zero, zero_add, hcard_inr_map, hin_ext_inr] at hi
    have hlt : (i.castLE (by omega) : Fin 6).1 < 4 := i.2
    simp only [hlt, ↓reduceDIte] at hi
    have hcast_eq : (⟨(i.castLE (by omega) : Fin 6).1, hlt⟩ : Fin 4) = i := Fin.ext rfl
    rw [hcast_eq] at hi
    have hi' : (Eg.filter (fun e ↦ i.castLE (by omega) ∈ e)).card +
        (if T i = true then 1 else 0) = 1 := by
      convert hi
    cases hTi : T i <;> simp only [hTi, Bool.false_eq_true, ↓reduceIte] at hi' ⊢ <;> omega
  · have h4 : (E.1.filter (fun e ↦ Sum.inr (4 : Fin 6) ∈ e)).card = 1 := by
      convert E.2.2 (Sum.inr 4)
    rw [hdecomp E, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_union_left.mpr ⟨hdisj1 _ _, hdisj2 _ _⟩)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj3 _ _)),
      hcard_inr_zero, zero_add, hcard_inr_map, hin_ext_inr] at h4
    simp only [show ¬ ((4 : Fin 6).1 < 4) by decide, ↓reduceDIte, add_zero] at h4
    convert h4
  · have h5 : (E.1.filter (fun e ↦ Sum.inr (5 : Fin 6) ∈ e)).card = 1 := by
      convert E.2.2 (Sum.inr 5)
    rw [hdecomp E, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_union_left.mpr ⟨hdisj1 _ _, hdisj2 _ _⟩)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj3 _ _)),
      hcard_inr_zero, zero_add, hcard_inr_map, hin_ext_inr] at h5
    simp only [show ¬ ((5 : Fin 6).1 < 4) by decide, ↓reduceDIte, add_zero] at h5
    convert h5
  · intro x hx
    simp only [Finset.mem_union, inlMap, inrMap, Finset.mem_image, hmem_ext] at hx
    rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, _, rfl⟩
    · have h := Eo.2.1 e he
      induction e using Sym2.ind with
      | _ a b => exact h
    · have h := Eg.2.1 e he
      induction e using Sym2.ind with
      | _ i j => exact h
    · fin_cases i <;> simp [externalEdge, SimpleGraph.mem_edgeSet, insertSignCrossing]
  · intro x
    suffices h : ((inlMap Eo.1 ∪ inrMap Eg.1 ∪ extSet T).filter (fun e ↦ x ∈ e)).card = 1 by
      convert h
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
        (Finset.disjoint_union_left.mpr ⟨hdisj1 _ _, hdisj2 _ _⟩)),
      Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj3 _ _))]
    rcases x with v | k
    · rw [hcard_inl_map, hcard_inl_zero, add_zero, hin_ext_inl]
      convert Eo.2.2 v
    · rw [hcard_inr_zero, zero_add, hcard_inr_map, hin_ext_inr]
      fin_cases k
      · have h := Eg.2.2.1 0; cases hT : T 0 <;> simp_all
      · have h := Eg.2.2.1 1; cases hT : T 1 <;> simp_all
      · have h := Eg.2.2.1 2; cases hT : T 2 <;> simp_all
      · have h := Eg.2.2.1 3; cases hT : T 3 <;> simp_all
      · simpa using Eg.2.2.2.1
      · simpa using Eg.2.2.2.2
  · intro E
    exact Subtype.ext (hdecomp E).symm
  · rintro ⟨T, Eo, Eg⟩
    have hT : (fun i : Fin 4 ↦
        decide (externalEdge u₁ u₂ v₁ v₂ i ∈ inlMap Eo.1 ∪ inrMap Eg.1 ∪ extSet T)) = T := by
      funext i
      have hnot1 : externalEdge u₁ u₂ v₁ v₂ i ∉ inlMap Eo.1 := by
        intro hm
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
        induction e using Sym2.ind with
        | _ a b => fin_cases i <;> simp [externalEdge] at he
      have hnot2 : externalEdge u₁ u₂ v₁ v₂ i ∉ inrMap Eg.1 := by
        intro hm
        obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
        induction e using Sym2.ind with
        | _ a b => fin_cases i <;> simp [externalEdge] at he
      simp only [Finset.mem_union, hnot1, hnot2, false_or, hmem_ext]
      cases hTi : T i
      · simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro j hj heq
        have := externalEdge_injective u₁ u₂ v₁ v₂ heq
        subst this; simp [hTi] at hj
      · exact decide_eq_true ⟨i, hTi, rfl⟩
    have hEo : (Finset.univ.filter fun e ↦
        Sym2.map Sum.inl e ∈ inlMap Eo.1 ∪ inrMap Eg.1 ∪ extSet T) = Eo.1 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have h1 : Sym2.map Sum.inl e ∈ inlMap Eo.1 ↔ e ∈ Eo.1 := by
        simp [inlMap, (Sym2.map.injective Sum.inl_injective).eq_iff]
      have h2 : Sym2.map Sum.inl e ∉ inrMap Eg.1 := by
        intro hm
        obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hm
        induction e using Sym2.ind with
        | _ a b => induction e' using Sym2.ind with | _ c d => simp at he'
      have h3 : Sym2.map Sum.inl e ∉ extSet T := by
        intro hm
        obtain ⟨i, _, hi⟩ := (hmem_ext T _).mp hm
        induction e using Sym2.ind with
        | _ a b => fin_cases i <;> simp [externalEdge] at hi
      simp [h1, h2, h3]
    have hEg : (Finset.univ.filter fun e ↦
        Sym2.map Sum.inr e ∈ inlMap Eo.1 ∪ inrMap Eg.1 ∪ extSet T) = Eg.1 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have h1 : Sym2.map Sum.inr e ∉ inlMap Eo.1 := by
        intro hm
        obtain ⟨e', _, he'⟩ := Finset.mem_image.mp hm
        induction e using Sym2.ind with
        | _ a b => induction e' using Sym2.ind with | _ c d => simp at he'
      have h2 : Sym2.map Sum.inr e ∈ inrMap Eg.1 ↔ e ∈ Eg.1 := by
        simp [inrMap, (Sym2.map.injective Sum.inr_injective).eq_iff]
      have h3 : Sym2.map Sum.inr e ∉ extSet T := by
        intro hm
        obtain ⟨i, _, hi⟩ := (hmem_ext T _).mp hm
        induction e using Sym2.ind with
        | _ a b => fin_cases i <;> simp [externalEdge] at hi
      simp [h1, h2, h3]
    refine Sigma.ext hT ?_
    have hpair : ∀ {T₁ T₂ : Fin 4 → Bool} (hTT : T₁ = T₂)
        (a₁ : OuterExt G u₁ u₂ v₁ v₂ T₁) (a₂ : OuterExt G u₁ u₂ v₁ v₂ T₂)
        (b₁ : GadgetExt T₁) (b₂ : GadgetExt T₂),
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → HEq (a₁, b₁) (a₂, b₂) := by
      rintro T₁ _ rfl a₁ a₂ b₁ b₂ ha hb
      rw [heq_eq_eq]
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    exact hpair hT _ _ _ _ hEo hEg

private lemma insertMatchingDecomp_prod_weight {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (u₁ u₂ v₁ v₂ : V)
    (E : PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂)) :
    (∏ e ∈ E.1, insertSignCrossingWeight w e) =
      (∏ e ∈ (insertMatchingDecomp G u₁ u₂ v₁ v₂ E).2.1.1, w e) *
      (∏ e ∈ (insertMatchingDecomp G u₁ u₂ v₁ v₂ E).2.2.1, signCrossingWeight e) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set d := insertMatchingDecomp G u₁ u₂ v₁ v₂ E
  have hE : E = (insertMatchingDecomp G u₁ u₂ v₁ v₂).symm d :=
    ((insertMatchingDecomp G u₁ u₂ v₁ v₂).symm_apply_apply E).symm
  have hE1 : E.1 =
      (d.2.1.1.image (Sym2.map Sum.inl)) ∪
      (d.2.2.1.image (Sym2.map Sum.inr)) ∪
      ((Finset.univ.filter (fun i : Fin 4 ↦ d.1 i = true)).image (externalEdge u₁ u₂ v₁ v₂)) :=
    congrArg Subtype.val hE
  have hdisj1 : Disjoint (d.2.1.1.image (Sym2.map Sum.inl))
      (d.2.2.1.image (Sym2.map Sum.inr)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e2, _, h2⟩ := Finset.mem_image.mp h2
    induction e1 using Sym2.ind with
    | _ a b => induction e2 using Sym2.ind with | _ c d => simp at h2
  have hdisj2 : Disjoint
      ((d.2.1.1.image (Sym2.map Sum.inl)) ∪ (d.2.2.1.image (Sym2.map Sum.inr)))
      ((Finset.univ.filter (fun i : Fin 4 ↦ d.1 i = true)).image (externalEdge u₁ u₂ v₁ v₂)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
      induction e using Sym2.ind with
      | _ a b => fin_cases i <;> simp [externalEdge] at hi
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
      induction e using Sym2.ind with
      | _ a b => fin_cases i <;> simp [externalEdge] at hi
  rw [hE1, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  have hprod_ext : ∏ e ∈ ((Finset.univ.filter (fun i : Fin 4 ↦ d.1 i = true)).image
      (externalEdge u₁ u₂ v₁ v₂)), insertSignCrossingWeight w e = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> rfl
  rw [hprod_ext, mul_one,
    Finset.prod_image (fun x _ y _ h ↦ Sym2.map.injective Sum.inl_injective h),
    Finset.prod_image (fun x _ y _ h ↦ Sym2.map.injective Sum.inr_injective h)]
  congr 1
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => rfl
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ i j => rfl

/-- Bijection between consistent outer matchings (where `T 0 = T 2` and `T 1 = T 3`) and perfect
matchings of `G` with matching membership `(e ∈ M ↔ T 0) ∧ (f ∈ M ↔ T 1)`. -/
private noncomputable def consistentOuterEquiv
    (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V)
    (he : G.Adj u₁ u₂) (hf : G.Adj v₁ v₂) (hne : s(u₁, u₂) ≠ s(v₁, v₂)) :
    (Σ p : Bool × Bool, OuterExt G u₁ u₂ v₁ v₂ ![p.1, p.2, p.1, p.2]) ≃
      PerfectMatchingEdges G := by
  classical
  let addEF : Bool → Bool → Finset (Sym2 V) := fun b1 b2 ↦
    (if b1 then {s(u₁, u₂)} else ∅) ∪ (if b2 then {s(v₁, v₂)} else ∅)
  have hadd_card : ∀ (b1 b2 : Bool) (v : V),
      ((addEF b1 b2).filter (fun e ↦ v ∈ e)).card =
        (Finset.univ.filter (fun i : Fin 4 ↦
          (![b1, b2, b1, b2] : Fin 4 → Bool) i = true ∧
          Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i)).card := by
    intro b1 b2 v
    have hdisj : Disjoint (if b1 then ({s(u₁, u₂)} : Finset (Sym2 V)) else ∅)
        (if b2 then ({s(v₁, v₂)} : Finset (Sym2 V)) else ∅) := by
      cases b1 <;> cases b2 <;> simp [hne]
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    have hsplit : (Finset.univ.filter (fun i : Fin 4 ↦
        (![b1, b2, b1, b2] : Fin 4 → Bool) i = true ∧
        Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i)) =
        (({0, 2} : Finset (Fin 4)).filter fun i ↦
          b1 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i) ∪
        (({1, 3} : Finset (Fin 4)).filter fun i ↦
          b2 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> simp [externalEdge, Sym2.mem_iff]
    have hdisj02 : Disjoint
        (({0, 2} : Finset (Fin 4)).filter fun i ↦
          b1 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i)
        (({1, 3} : Finset (Fin 4)).filter fun i ↦
          b2 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i) := by
      refine Finset.disjoint_filter_filter ?_
      decide
    rw [hsplit, Finset.card_union_of_disjoint hdisj02]
    have h1 : ((if b1 then ({s(u₁, u₂)} : Finset (Sym2 V)) else ∅).filter (fun e ↦ v ∈ e)).card =
        (({0, 2} : Finset (Fin 4)).filter fun i ↦
          b1 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i).card := by
      cases b1
      · simp
      · by_cases hv1 : v = u₁
        · subst v
          have hne12 : u₁ ≠ u₂ := he.ne
          have hL : (({s(u₁, u₂)} : Finset (Sym2 V)).filter (fun e ↦ u₁ ∈ e)) = {s(u₁, u₂)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; simp
          have hR : (({0, 2} : Finset (Fin 4)).filter fun i ↦
              Sum.inl u₁ ∈ externalEdge u₁ u₂ v₁ v₂ i) = {0} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hne12]
          simp [hL, hR]
        · by_cases hv2 : v = u₂
          · subst v
            have hL : (({s(u₁, u₂)} : Finset (Sym2 V)).filter (fun e ↦ u₂ ∈ e)) = {s(u₁, u₂)} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp
            have hR : (({0, 2} : Finset (Fin 4)).filter fun i ↦
                Sum.inl u₂ ∈ externalEdge u₁ u₂ v₁ v₂ i) = {2} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hv1]
            simp [hL, hR]
          · have hL : (({s(u₁, u₂)} : Finset (Sym2 V)).filter (fun e ↦ v ∈ e)) = ∅ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
                not_and]
              rintro rfl; simp [Sym2.mem_iff, hv1, hv2]
            have hR : (({0, 2} : Finset (Fin 4)).filter fun i ↦
                Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hv1, hv2]
            simp [hL, hR]
    have h2 : ((if b2 then ({s(v₁, v₂)} : Finset (Sym2 V)) else ∅).filter (fun e ↦ v ∈ e)).card =
        (({1, 3} : Finset (Fin 4)).filter fun i ↦
          b2 = true ∧ Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i).card := by
      cases b2
      · simp
      · by_cases hv1 : v = v₁
        · subst v
          have hne12 : v₁ ≠ v₂ := hf.ne
          have hL : (({s(v₁, v₂)} : Finset (Sym2 V)).filter (fun e ↦ v₁ ∈ e)) = {s(v₁, v₂)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; simp
          have hR : (({1, 3} : Finset (Fin 4)).filter fun i ↦
              Sum.inl v₁ ∈ externalEdge u₁ u₂ v₁ v₂ i) = {1} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hne12]
          simp [hL, hR]
        · by_cases hv2 : v = v₂
          · subst v
            have hL : (({s(v₁, v₂)} : Finset (Sym2 V)).filter (fun e ↦ v₂ ∈ e)) = {s(v₁, v₂)} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl; simp
            have hR : (({1, 3} : Finset (Fin 4)).filter fun i ↦
                Sum.inl v₂ ∈ externalEdge u₁ u₂ v₁ v₂ i) = {3} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hv1]
            simp [hL, hR]
          · have hL : (({s(v₁, v₂)} : Finset (Sym2 V)).filter (fun e ↦ v ∈ e)) = ∅ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
                not_and]
              rintro rfl; simp [Sym2.mem_iff, hv1, hv2]
            have hR : (({1, 3} : Finset (Fin 4)).filter fun i ↦
                Sum.inl v ∈ externalEdge u₁ u₂ v₁ v₂ i) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              fin_cases i <;> simp [externalEdge, Sym2.mem_iff, hv1, hv2]
            simp [hL, hR]
    rw [h1, h2]
  refine
    { toFun := fun ⟨⟨b1, b2⟩, Eo⟩ ↦ ⟨Eo.1 ∪ addEF b1 b2, ?_, ?_⟩
      invFun := fun M ↦
        ⟨(decide (s(u₁, u₂) ∈ M.1), decide (s(v₁, v₂) ∈ M.1)),
          ⟨(M.1.erase s(u₁, u₂)).erase s(v₁, v₂), ?_, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro e hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (Eo.2.1 e hm).1
    · simp only [addEF, Finset.mem_union] at hm
      rcases hm with hm | hm
      · cases b1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        subst hm; exact G.mem_edgeSet.mpr he
      · cases b2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        subst hm; exact G.mem_edgeSet.mpr hf
  · intro v
    have hdisj : Disjoint Eo.1 (addEF b1 b2) := by
      rw [Finset.disjoint_left]
      intro e heEo heAdd
      have hne1 := (Eo.2.1 e heEo).2.1
      have hne2 := (Eo.2.1 e heEo).2.2
      simp only [addEF, Finset.mem_union] at heAdd
      rcases heAdd with hm | hm
      · cases b1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        exact hne1 hm
      · cases b2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        exact hne2 hm
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      hadd_card]
    exact Eo.2.2 v
  · intro e hm
    rw [Finset.mem_erase, Finset.mem_erase] at hm
    exact ⟨M.2.1 e hm.2.2, hm.2.1, hm.1⟩
  · intro v
    rw [← hadd_card]
    have hEq : ((M.1.erase s(u₁, u₂)).erase s(v₁, v₂)) ∪
        addEF (decide (s(u₁, u₂) ∈ M.1)) (decide (s(v₁, v₂) ∈ M.1)) = M.1 := by
      ext e
      simp only [addEF, Finset.mem_union, Finset.mem_erase]
      by_cases he1 : e = s(u₁, u₂)
      · subst he1
        by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;> simp [h1, h2, hne]
      · by_cases he2 : e = s(v₁, v₂)
        · subst he2
          by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;>
            simp [h1, h2, hne.symm]
        · by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;>
            simp [h1, h2, he1, he2]
    have hdisj : Disjoint ((M.1.erase s(u₁, u₂)).erase s(v₁, v₂))
        (addEF (decide (s(u₁, u₂) ∈ M.1)) (decide (s(v₁, v₂) ∈ M.1))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_erase, Finset.mem_erase] at h1
      simp only [addEF, Finset.mem_union] at h2
      rcases h2 with hm | hm
      · cases hb : decide (s(u₁, u₂) ∈ M.1) <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        exact h1.2.1 hm
      · cases hb : decide (s(v₁, v₂) ∈ M.1) <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
            Finset.mem_singleton] at hm
        exact h1.1 hm
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ← Finset.filter_union, hEq]
    exact M.2.2 v
  · rintro ⟨⟨b1, b2⟩, Eo⟩
    have h1 : decide (s(u₁, u₂) ∈ Eo.1 ∪ addEF b1 b2) = b1 := by
      have hnot : s(u₁, u₂) ∉ Eo.1 := fun hm ↦ (Eo.2.1 _ hm).2.1 rfl
      cases b1 <;> cases b2 <;> simp [addEF, hnot, hne]
    have h2 : decide (s(v₁, v₂) ∈ Eo.1 ∪ addEF b1 b2) = b2 := by
      have hnot : s(v₁, v₂) ∉ Eo.1 := fun hm ↦ (Eo.2.1 _ hm).2.2 rfl
      cases b1 <;> cases b2 <;> simp [addEF, hnot, hne.symm]
    have hp : (decide (s(u₁, u₂) ∈ Eo.1 ∪ addEF b1 b2),
        decide (s(v₁, v₂) ∈ Eo.1 ∪ addEF b1 b2)) = (b1, b2) := Prod.ext h1 h2
    have hEo : ((Eo.1 ∪ addEF b1 b2).erase s(u₁, u₂)).erase s(v₁, v₂) = Eo.1 := by
      ext e
      simp only [Finset.mem_erase, Finset.mem_union, addEF]
      constructor
      · rintro ⟨hn2, hn1, hm | (hm | hm)⟩
        · exact hm
        · cases b1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
              Finset.mem_singleton] at hm
          exact (hn1 hm).elim
        · cases b2 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
              Finset.mem_singleton] at hm
          exact (hn2 hm).elim
      · intro hm
        exact ⟨(Eo.2.1 e hm).2.2, (Eo.2.1 e hm).2.1, Or.inl hm⟩
    refine Sigma.ext hp ?_
    have hcast : ∀ {p₁ p₂ : Bool × Bool} (h : p₁ = p₂)
        (a₁ : OuterExt G u₁ u₂ v₁ v₂ ![p₁.1, p₁.2, p₁.1, p₁.2])
        (a₂ : OuterExt G u₁ u₂ v₁ v₂ ![p₂.1, p₂.2, p₂.1, p₂.2]),
        a₁.1 = a₂.1 → HEq a₁ a₂ := by
      rintro p₁ _ rfl a₁ a₂ ha; rw [heq_eq_eq]; exact Subtype.ext ha
    exact hcast hp _ _ hEo
  · intro M
    apply Subtype.ext
    ext e
    simp only [addEF, Finset.mem_union, Finset.mem_erase]
    by_cases he1 : e = s(u₁, u₂)
    · subst he1
      by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;> simp [h1, h2, hne]
    · by_cases he2 : e = s(v₁, v₂)
      · subst he2
        by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;>
          simp [h1, h2, hne.symm]
      · by_cases h1 : s(u₁, u₂) ∈ M.1 <;> by_cases h2 : s(v₁, v₂) ∈ M.1 <;>
          simp [h1, h2, he1, he2]

/-- **Generalized Lemma 3** with an extra multiplicative matching weight `ψ : Finset (Sym2 V) → R`
that pulls back from `G'` to `G` (identifying `e₁` with `e` and `f₁` with `f`). Used both for
Lemma 3 (`ψ = 1`) and by induction for Corollary 4 (`ψ` = product of remaining crossing signs). -/
theorem sum_insertSignCrossing_mul {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (u₁ u₂ v₁ v₂ : V)
    (he : G.Adj u₁ u₂) (hf : G.Adj v₁ v₂) (hne : s(u₁, u₂) ≠ s(v₁, v₂))
    (hwe : w s(u₁, u₂) = 1) (hwf : w s(v₁, v₂) = 1)
    (ψ : Finset (Sym2 V) → R) :
    ((by
      classical
      have : Fintype V := Fintype.ofFinite V
      have : Fintype (PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂)) :=
        Fintype.ofFinite _
      exact ∑ E : PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂),
        ψ ((Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map Sum.inl e ∈ E.1)) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 then {s(u₁, u₂)} else ∅) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 then {s(v₁, v₂)} else ∅)) *
        ∏ e ∈ E.1, insertSignCrossingWeight w e) : R) =
    ((by
      classical
      have : Fintype V := Fintype.ofFinite V
      have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
      exact ∑ M : PerfectMatchingEdges G,
        ψ M.1 * (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : R) else 1) *
        ∏ e ∈ M.1, w e) : R) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂)) := Fintype.ofFinite _
  have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
  have : ∀ T : Fin 4 → Bool, Fintype (OuterExt G u₁ u₂ v₁ v₂ T) := fun _ ↦ Fintype.ofFinite _
  let recon : (T : Fin 4 → Bool) → OuterExt G u₁ u₂ v₁ v₂ T → Finset (Sym2 V) := fun T Eo ↦
    Eo.1 ∪ (if T 0 then {s(u₁, u₂)} else ∅) ∪ (if T 1 then {s(v₁, v₂)} else ∅)
  have hL :
      (∑ E : PerfectMatchingEdges (insertSignCrossing G u₁ u₂ v₁ v₂),
        ψ ((Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map Sum.inl e ∈ E.1)) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 then {s(u₁, u₂)} else ∅) ∪
          (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 then {s(v₁, v₂)} else ∅)) *
        ∏ e ∈ E.1, insertSignCrossingWeight w e) =
      ∑ T : Fin 4 → Bool,
        (∑ Eo : OuterExt G u₁ u₂ v₁ v₂ T, ψ (recon T Eo) * ∏ e ∈ Eo.1, w e) *
          signCrossingSignature (R := R) T := by
    rw [Fintype.sum_equiv (insertMatchingDecomp G u₁ u₂ v₁ v₂) _ (fun d ↦
      ψ (recon d.1 d.2.1) * ((∏ e ∈ d.2.1.1, w e) * (∏ e ∈ d.2.2.1, signCrossingWeight e)))]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Fintype.sum_prod_type, signCrossingSignature, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Eo _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Eg _ ↦ ?_
      ring
    · intro E
      rw [insertMatchingDecomp_prod_weight]
      congr 1
      congr 1
      ext e
      simp only [recon, insertMatchingDecomp, Equiv.coe_fn_mk, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
  have hcons :
      (∑ T : Fin 4 → Bool,
        (∑ Eo : OuterExt G u₁ u₂ v₁ v₂ T, ψ (recon T Eo) * ∏ e ∈ Eo.1, w e) *
          signCrossingSignature (R := R) T) =
      ∑ p : Bool × Bool,
        (∑ Eo : OuterExt G u₁ u₂ v₁ v₂ ![p.1, p.2, p.1, p.2],
          ψ (recon ![p.1, p.2, p.1, p.2] Eo) * ∏ e ∈ Eo.1, w e) *
          (if p.1 && p.2 then (-1 : R) else 1) := by
    let emb : Bool × Bool → (Fin 4 → Bool) := fun p ↦ ![p.1, p.2, p.1, p.2]
    have hinj : Function.Injective emb := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext h0 h1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [signCrossingSignature_eq]
      simp [emb]
    · intro T _ hnot
      rw [signCrossingSignature_eq]
      have hnc : ¬ (T 0 = T 2 ∧ T 1 = T 3) := by
        intro hc
        apply hnot
        refine Finset.mem_image.mpr ⟨(T 0, T 1), Finset.mem_univ _, ?_⟩
        funext i; fin_cases i <;> simp [emb, hc.1, hc.2]
      simp [hnc]
  have hsigma :
      (∑ p : Bool × Bool,
        (∑ Eo : OuterExt G u₁ u₂ v₁ v₂ ![p.1, p.2, p.1, p.2],
          ψ (recon ![p.1, p.2, p.1, p.2] Eo) * ∏ e ∈ Eo.1, w e) *
          (if p.1 && p.2 then (-1 : R) else 1)) =
      ∑ d : (Σ p : Bool × Bool, OuterExt G u₁ u₂ v₁ v₂ ![p.1, p.2, p.1, p.2]),
        ψ (recon ![d.1.1, d.1.2, d.1.1, d.1.2] d.2) *
          (if d.1.1 && d.1.2 then (-1 : R) else 1) * ∏ e ∈ d.2.1, w e := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Eo _ ↦ ?_
    ring
  have hR :
      (∑ d : (Σ p : Bool × Bool, OuterExt G u₁ u₂ v₁ v₂ ![p.1, p.2, p.1, p.2]),
        ψ (recon ![d.1.1, d.1.2, d.1.1, d.1.2] d.2) *
          (if d.1.1 && d.1.2 then (-1 : R) else 1) * ∏ e ∈ d.2.1, w e) =
      ∑ M : PerfectMatchingEdges G,
        ψ M.1 * (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : R) else 1) *
        ∏ e ∈ M.1, w e := by
    refine Fintype.sum_equiv (consistentOuterEquiv G u₁ u₂ v₁ v₂ he hf hne) _ _ ?_
    rintro ⟨⟨b1, b2⟩, Eo⟩
    have hrecon_eq : recon ![b1, b2, b1, b2] Eo =
        (consistentOuterEquiv G u₁ u₂ v₁ v₂ he hf hne ⟨(b1, b2), Eo⟩).1 := by
      ext e
      simp only [recon, consistentOuterEquiv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Equiv.coe_fn_mk, Finset.mem_union, or_assoc]
      exact Iff.rfl
    have hnot1 : s(u₁, u₂) ∉ Eo.1 := fun hm ↦ (Eo.2.1 _ hm).2.1 rfl
    have hnot2 : s(v₁, v₂) ∉ Eo.1 := fun hm ↦ (Eo.2.1 _ hm).2.2 rfl
    have hmem1 : s(u₁, u₂) ∈ (consistentOuterEquiv G u₁ u₂ v₁ v₂ he hf hne ⟨(b1, b2), Eo⟩).1 ↔
        b1 = true := by
      simp only [consistentOuterEquiv, Equiv.coe_fn_mk, Finset.mem_union]
      cases b1 <;> cases b2 <;> simp [hnot1, hne]
    have hmem2 : s(v₁, v₂) ∈ (consistentOuterEquiv G u₁ u₂ v₁ v₂ he hf hne ⟨(b1, b2), Eo⟩).1 ↔
        b2 = true := by
      simp only [consistentOuterEquiv, Equiv.coe_fn_mk, Finset.mem_union]
      cases b1 <;> cases b2 <;> simp [hnot2, hne.symm]
    have hprod :
        (∏ e ∈ (consistentOuterEquiv G u₁ u₂ v₁ v₂ he hf hne ⟨(b1, b2), Eo⟩).1, w e) =
        ∏ e ∈ Eo.1, w e := by
      simp only [consistentOuterEquiv, Equiv.coe_fn_mk]
      have hdisj : Disjoint Eo.1 ((if b1 then {s(u₁, u₂)} else ∅) ∪
          (if b2 then {s(v₁, v₂)} else ∅)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_union.mp he2 with hm | hm
        · cases b1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
              Finset.mem_singleton] at hm
          exact (Eo.2.1 e he1).2.1 hm
        · cases b2 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
              Finset.mem_singleton] at hm
          exact (Eo.2.1 e he1).2.2 hm
      have hdisj12 : Disjoint (if b1 then ({s(u₁, u₂)} : Finset (Sym2 V)) else ∅)
          (if b2 then ({s(v₁, v₂)} : Finset (Sym2 V)) else ∅) := by
        cases b1 <;> cases b2 <;> simp [hne]
      rw [Finset.prod_union hdisj, Finset.prod_union hdisj12]
      have hp1 : ∏ e ∈ (if b1 then ({s(u₁, u₂)} : Finset (Sym2 V)) else ∅), w e = 1 := by
        cases b1 <;> simp [hwe]
      have hp2 : ∏ e ∈ (if b2 then ({s(v₁, v₂)} : Finset (Sym2 V)) else ∅), w e = 1 := by
        cases b2 <;> simp [hwf]
      rw [hp1, hp2, mul_one, mul_one]
    simp only [hrecon_eq, hprod, hmem1, hmem2]
    cases b1 <;> cases b2 <;> simp
  convert hL.trans (hcons.trans (hsigma.trans hR)) using 1
  · refine Finset.sum_congr (by ext; simp) fun E _ ↦ ?_
    congr 1; congr 1; ext e; simp
  · refine Finset.sum_congr (by ext; simp) fun M _ ↦ rfl

/-- **Lemma 3** (`lem: sign-crossing` in `per-hadw.tex`): inserting a sign-crossing gadget at
distinct weight-`1` edges `e = s(u₁, u₂)` and `f = s(v₁, v₂)` of a weighted graph `(G, w)`
yields `#PerfMatch(G') = ∑_M χ_{e,f}(M) ∏_{e' ∈ M} w(e')`. -/
theorem lemma_signCrossing {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (u₁ u₂ v₁ v₂ : V)
    (he : G.Adj u₁ u₂) (hf : G.Adj v₁ v₂) (hne : s(u₁, u₂) ≠ s(v₁, v₂))
    (hwe : w s(u₁, u₂) = 1) (hwf : w s(v₁, v₂) = 1) :
    perfMatchWeighted (insertSignCrossing G u₁ u₂ v₁ v₂) (insertSignCrossingWeight w) =
      ((by
        classical
        have : Fintype V := Fintype.ofFinite V
        exact ∑ M : {M : G.Subgraph // M.IsPerfectMatching},
          chi (R := R) s(u₁, u₂) s(v₁, v₂) M.1 * ∏ e ∈ M.1.edgeSet.toFinset, w e) : R) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
  rw [perfMatchWeighted_eq_sum_edges]
  have h := sum_insertSignCrossing_mul G w u₁ u₂ v₁ v₂ he hf hne hwe hwf (fun _ ↦ (1 : R))
  simp only [one_mul] at h
  have h1 :
      (∑ M : PerfectMatchingEdges G,
        (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : R) else 1) * ∏ e ∈ M.1, w e) =
      ∑ M : {M : G.Subgraph // M.IsPerfectMatching},
        chi (R := R) s(u₁, u₂) s(v₁, v₂) M.1 * ∏ e ∈ M.1.edgeSet.toFinset, w e := by
    symm
    refine Fintype.sum_equiv (perfectMatchingEquivEdges G) _ _ fun M ↦ ?_
    have hm1 : s(u₁, u₂) ∈ M.1.edgeSet ↔ s(u₁, u₂) ∈ (perfectMatchingEquivEdges G M).1 := by
      simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]
    have hm2 : s(v₁, v₂) ∈ M.1.edgeSet ↔ s(v₁, v₂) ∈ (perfectMatchingEquivEdges G M).1 := by
      simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]
    simp only [chi_eq, hm1, hm2]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]
  exact (by convert h : _ = _).trans (by convert h1)

universe u v

/-- Edge-tracking structure for iterating sign-crossing gadget insertions (Corollary 4): maps each
original edge `e : G.edgeSet` to a designated surviving representative edge `rep e` in the current
graph `H` whose matching membership agrees with `e` on every consistent matching. -/
structure CrossingState {V : Type u} [Finite V] (G : SimpleGraph V) (R : Type v) [CommRing R] where
  /-- Current vertex type. -/
  Vert : Type u
  /-- Finiteness of `Vert`. -/
  instFinite : Finite Vert
  /-- Current graph. -/
  graph : SimpleGraph Vert
  /-- Current edge weights. -/
  weight : Sym2 Vert → R
  /-- Surviving representative endpoints for each original edge `e : G.edgeSet`. -/
  rep : G.edgeSet → Vert × Vert
  /-- Every original edge of `G` maps to an actual edge of `graph` of weight `1`. -/
  rep_adj : ∀ e : G.edgeSet, graph.Adj (rep e).1 (rep e).2
  rep_weight : ∀ e : G.edgeSet, weight s((rep e).1, (rep e).2) = 1
  rep_inj : ∀ e₁ e₂ : G.edgeSet,
    s((rep e₁).1, (rep e₁).2) = s((rep e₂).1, (rep e₂).2) → e₁ = e₂
  /-- Accumulated crossing pairs `(e_i, f_i)`. -/
  crossings : List (G.edgeSet × G.edgeSet)
  /-- Weighted sum identity with any pullback multiplier `ψ : (G.edgeSet → Prop) → R`. -/
  weighted_eq : ∀ (ψ : (G.edgeSet → Prop) → R),
    ((by
      classical
      have : Fintype Vert := Fintype.ofFinite Vert
      have : Fintype (PerfectMatchingEdges graph) := Fintype.ofFinite _
      exact ∑ E : PerfectMatchingEdges graph,
        ψ (fun e ↦ s((rep e).1, (rep e).2) ∈ E.1) * ∏ x ∈ E.1, weight x) : R) =
    ((by
      classical
      have : Fintype V := Fintype.ofFinite V
      have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
      exact ∑ M : PerfectMatchingEdges G,
        ψ (fun e ↦ e.1 ∈ M.1) *
        (crossings.map fun p ↦ if p.1.1 ∈ M.1 ∧ p.2.1 ∈ M.1 then (-1 : R) else 1).prod) : R)

/-- Initial `CrossingState` on an unweighted graph `G` with `0` crossings inserted. -/
noncomputable def CrossingState.init [Finite V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) : CrossingState G R := by
  classical
  refine
    { Vert := V
      instFinite := inferInstance
      graph := G
      weight := fun _ ↦ 1
      rep := fun e ↦ ((Quot.out e.1).1, (Quot.out e.1).2)
      rep_adj := fun e ↦ by
        have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
        rw [← G.mem_edgeSet, hq]; exact e.2
      rep_weight := fun _ ↦ rfl
      rep_inj := fun e₁ e₂ h ↦ by
        apply Subtype.ext
        have h1 : s((Quot.out e₁.1).1, (Quot.out e₁.1).2) = e₁.1 := Quot.out_eq e₁.1
        have h2 : s((Quot.out e₂.1).1, (Quot.out e₂.1).2) = e₂.1 := Quot.out_eq e₂.1
        rwa [h1, h2] at h
      crossings := []
      weighted_eq := fun ψ ↦ by
        have : Fintype V := Fintype.ofFinite V
        have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        simp only [List.map_nil, List.prod_nil, mul_one, Finset.prod_const_one]
        congr 1
        funext e
        have hq : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
        rw [hq] }

/-- Inserting one more sign-crossing gadget at distinct edges `e, f : G.edgeSet` (`e ≠ f`) updates
`CrossingState` by prepending `(e, f)` to `crossings`. -/
noncomputable def CrossingState.step [Finite V] {R : Type*} [CommRing R]
    {G : SimpleGraph V} (st : CrossingState G R)
    (e f : G.edgeSet) (hef : e ≠ f) : CrossingState G R := by
  classical
  have : Finite st.Vert := st.instFinite
  let u₁ := (st.rep e).1
  let u₂ := (st.rep e).2
  let v₁ := (st.rep f).1
  let v₂ := (st.rep f).2
  have hne : s(u₁, u₂) ≠ s(v₁, v₂) := fun h ↦ hef (st.rep_inj e f h)
  let nextRep : G.edgeSet → (st.Vert ⊕ Fin 6) × (st.Vert ⊕ Fin 6) := fun x ↦
    if x = e then (Sum.inl u₁, Sum.inr 0)
    else if x = f then (Sum.inl v₁, Sum.inr 1)
    else (Sum.inl (st.rep x).1, Sum.inl (st.rep x).2)
  refine
    { Vert := st.Vert ⊕ Fin 6
      instFinite := inferInstance
      graph := insertSignCrossing st.graph u₁ u₂ v₁ v₂
      weight := insertSignCrossingWeight st.weight
      rep := nextRep
      rep_adj := fun x ↦ by
        dsimp only [nextRep]
        split_ifs with h1 h2
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · refine ⟨st.rep_adj x, ?_, ?_⟩
          · intro h; exact h1 (st.rep_inj x e h)
          · intro h; exact h2 (st.rep_inj x f h)
      rep_weight := fun x ↦ by
        dsimp only [nextRep]
        split_ifs
        · rfl
        · rfl
        · exact st.rep_weight x
      rep_inj := fun x₁ x₂ h ↦ by
        dsimp only [nextRep] at h
        split_ifs at h with h1e h2e h2f h1f h2e' h2f'
        · exact h1e.trans h2e.symm
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact absurd (Sum.inr.inj hb) (by decide)
          · cases ha
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> cases hb
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact absurd (Sum.inr.inj hb) (by decide)
          · cases ha
        · exact h1f.trans h2f'.symm
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> cases hb
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · cases hb
          · cases ha
        · exfalso
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · cases hb
          · cases ha
        · have hmap : Sym2.map Sum.inl s((st.rep x₁).1, (st.rep x₁).2) =
              Sym2.map Sum.inl s((st.rep x₂).1, (st.rep x₂).2) := h
          exact st.rep_inj x₁ x₂ (Sym2.map.injective Sum.inl_injective hmap)
      crossings := (e, f) :: st.crossings
      weighted_eq := fun ψ ↦ by
        have : Fintype st.Vert := Fintype.ofFinite st.Vert
        have : Fintype (st.Vert ⊕ Fin 6) := inferInstance
        have : Fintype V := Fintype.ofFinite V
        have : Fintype (PerfectMatchingEdges st.graph) := Fintype.ofFinite _
        have : Fintype (PerfectMatchingEdges (insertSignCrossing st.graph u₁ u₂ v₁ v₂)) :=
          Fintype.ofFinite _
        have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
        let ψ' : Finset (Sym2 st.Vert) → R := fun S ↦
          ψ (fun x ↦ s((st.rep x).1, (st.rep x).2) ∈ S)
        have hpull : ∀ (E : PerfectMatchingEdges (insertSignCrossing st.graph u₁ u₂ v₁ v₂)),
            ψ (fun x ↦ s((nextRep x).1, (nextRep x).2) ∈ E.1) =
            ψ' ((Finset.univ.filter (fun y : Sym2 st.Vert ↦ Sym2.map Sum.inl y ∈ E.1)) ∪
              (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 then {s(u₁, u₂)} else ∅) ∪
              (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 then {s(v₁, v₂)} else ∅)) := by
          intro E
          congr 1
          funext x
          apply propext
          dsimp only [nextRep]
          by_cases hxe : x = e
          · subst hxe
            have hnot_inl : s(Sum.inl u₁, Sum.inl u₂) ∉ E.1 := fun hm ↦
              (E.2.1 _ hm).2.1 rfl
            dsimp only [u₁, u₂, v₁, v₂] at hnot_inl hne ⊢
            simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, externalEdge]
            by_cases h0 : s(Sum.inl (st.rep x).1, Sum.inr 0) ∈ E.1 <;>
              by_cases h1 : s(Sum.inl (st.rep f).1, Sum.inr 1) ∈ E.1 <;>
              simp [h0, h1, hnot_inl, hne]
          · by_cases hxf : x = f
            · subst hxf
              have hnot_inl : s(Sum.inl v₁, Sum.inl v₂) ∉ E.1 := fun hm ↦
                (E.2.1 _ hm).2.2 rfl
              dsimp only [u₁, u₂, v₁, v₂] at hnot_inl hne ⊢
              simp only [hxe, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and, externalEdge]
              by_cases h0 : s(Sum.inl (st.rep e).1, Sum.inr 0) ∈ E.1 <;>
                by_cases h1 : s(Sum.inl (st.rep x).1, Sum.inr 1) ∈ E.1 <;>
                simp [h0, h1, hnot_inl, hne.symm]
            · have hne_e : s((st.rep x).1, (st.rep x).2) ≠ s(u₁, u₂) := fun h ↦
                hxe (st.rep_inj x e h)
              have hne_f : s((st.rep x).1, (st.rep x).2) ≠ s(v₁, v₂) := fun h ↦
                hxf (st.rep_inj x f h)
              simp only [hxe, hxf, ↓reduceIte, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and, externalEdge]
              by_cases h0 : s(Sum.inl u₁, Sum.inr 0) ∈ E.1 <;>
                by_cases h1 : s(Sum.inl v₁, Sum.inr 1) ∈ E.1 <;>
                simp [h0, h1, hne_e, hne_f]
        have hstep := sum_insertSignCrossing_mul st.graph st.weight u₁ u₂ v₁ v₂
          (st.rep_adj e) (st.rep_adj f) hne (st.rep_weight e) (st.rep_weight f) ψ'
        have h1 :
            (∑ E : PerfectMatchingEdges (insertSignCrossing st.graph u₁ u₂ v₁ v₂),
              ψ (fun x ↦ s((nextRep x).1, (nextRep x).2) ∈ E.1) *
              ∏ y ∈ E.1, insertSignCrossingWeight st.weight y) =
            ∑ M : PerfectMatchingEdges st.graph,
              (ψ' M.1 * (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : R) else 1)) *
              ∏ y ∈ M.1, st.weight y := by
          trans (∑ E : PerfectMatchingEdges (insertSignCrossing st.graph u₁ u₂ v₁ v₂),
            ψ' ((Finset.univ.filter (fun y : Sym2 st.Vert ↦ Sym2.map Sum.inl y ∈ E.1)) ∪
              (if externalEdge u₁ u₂ v₁ v₂ 0 ∈ E.1 then {s(u₁, u₂)} else ∅) ∪
              (if externalEdge u₁ u₂ v₁ v₂ 1 ∈ E.1 then {s(v₁, v₂)} else ∅)) *
            ∏ y ∈ E.1, insertSignCrossingWeight st.weight y)
          · exact Finset.sum_congr rfl fun E _ ↦ by rw [hpull E]
          · convert hstep using 1
            · refine Finset.sum_congr (by ext; simp) fun E _ ↦ ?_
              congr 1; congr 1; ext y; simp
            · refine Finset.sum_congr (by ext; simp) fun M _ ↦ rfl
        have h2 := st.weighted_eq (fun P ↦ ψ P * (if P e ∧ P f then (-1 : R) else 1))
        calc _ = ∑ M : PerfectMatchingEdges st.graph,
                   (ψ' M.1 * (if s(u₁, u₂) ∈ M.1 ∧ s(v₁, v₂) ∈ M.1 then (-1 : R) else 1)) *
                   ∏ y ∈ M.1, st.weight y := by
                 convert h1 using 1
                 refine Finset.sum_congr (by ext; simp) fun E _ ↦ rfl
             _ = ∑ M : PerfectMatchingEdges G,
                   (ψ (fun x ↦ x.1 ∈ M.1) * (if e.1 ∈ M.1 ∧ f.1 ∈ M.1 then (-1 : R) else 1)) *
                   (st.crossings.map fun p ↦
                     if p.1.1 ∈ M.1 ∧ p.2.1 ∈ M.1 then (-1 : R) else 1).prod := by
                 convert h2 using 1
                 · refine Finset.sum_congr (by ext; simp) fun M _ ↦ ?_
                   congr 2
                   dsimp only [u₁, u₂, v₁, v₂]
                   by_cases h : s((st.rep e).1, (st.rep e).2) ∈ M.1 ∧
                       s((st.rep f).1, (st.rep f).2) ∈ M.1 <;> simp only [h, ↓reduceIte]
                 · refine Finset.sum_congr (by ext; simp) fun M _ ↦ ?_
                   congr 2
                   by_cases h : e.1 ∈ M.1 ∧ f.1 ∈ M.1 <;> simp only [h, ↓reduceIte]
             _ = _ := by
                 refine Finset.sum_congr (by ext; simp) fun M _ ↦ ?_
                 simp only [List.map_cons, List.prod_cons]
                 ring }

/-- Iteratively insert sign-crossing gadgets at a list `L` of distinct-edge pairs of `G`. -/
noncomputable def CrossingState.insertList [Finite V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) :
    (L : List (G.edgeSet × G.edgeSet)) → (∀ p ∈ L, p.1 ≠ p.2) → CrossingState G R
  | [], _ => CrossingState.init G
  | p :: ps, h =>
    (CrossingState.insertList G ps (fun q hq ↦ h q (List.mem_cons_of_mem p hq))).step
      p.1 p.2 (h p (List.mem_cons_self ..))

theorem CrossingState.insertList_crossings [Finite V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) (L : List (G.edgeSet × G.edgeSet)) (h : ∀ p ∈ L, p.1 ≠ p.2) :
    (CrossingState.insertList (R := R) G L h).crossings = L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    simp only [CrossingState.insertList, CrossingState.step]
    exact congrArg (List.cons p) (ih _)

/-- **Corollary 4** (`cor: multiple-crossings` in `per-hadw.tex`): inserting sign-crossing gadgets
at `t` crossings `(e_1, f_1), …, (e_t, f_t)` (possibly repeating edge pairs) of an unweighted
graph `G` yields `#PerfMatch(G') = ∑_M ∏_{i=1}^t χ_{e_i, f_i}(M)`. -/
theorem corollary_multipleCrossings [Finite V] {R : Type*} [CommRing R]
    (G : SimpleGraph V) (L : List (G.edgeSet × G.edgeSet)) (h : ∀ p ∈ L, p.1 ≠ p.2) :
    let st := CrossingState.insertList (R := R) G L h
    have : Finite st.Vert := st.instFinite
    perfMatchWeighted st.graph st.weight =
      ((by
        classical
        have : Fintype V := Fintype.ofFinite V
        exact ∑ M : {M : G.Subgraph // M.IsPerfectMatching},
          (L.map fun p ↦ chi (R := R) p.1.1 p.2.1 M.1).prod) : R) := by
  classical
  intro st hfin
  have : Fintype V := Fintype.ofFinite V
  have : Fintype st.Vert := Fintype.ofFinite st.Vert
  have : Fintype (PerfectMatchingEdges G) := Fintype.ofFinite _
  have : Fintype (PerfectMatchingEdges st.graph) := Fintype.ofFinite _
  rw [perfMatchWeighted_eq_sum_edges]
  have hcross : st.crossings = L := CrossingState.insertList_crossings G L h
  have hw := st.weighted_eq (fun _ ↦ (1 : R))
  simp only [one_mul, hcross] at hw
  calc _ = ∑ M : PerfectMatchingEdges G,
             (L.map fun p ↦ if p.1.1 ∈ M.1 ∧ p.2.1 ∈ M.1 then (-1 : R) else 1).prod := by
           convert hw using 1
           refine Finset.sum_congr (by ext; simp) fun E _ ↦ rfl
       _ = _ := by
           symm; refine Finset.sum_equiv (perfectMatchingEquivEdges G) (by simp) fun M _ ↦ ?_
           congr 1; refine List.map_congr_left fun p _ ↦ ?_
           have h1 : p.1.1 ∈ M.1.edgeSet ↔ p.1.1 ∈ (perfectMatchingEquivEdges G M).1 := by
             simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]
           have h2 : p.2.1 ∈ M.1.edgeSet ↔ p.2.1 ∈ (perfectMatchingEquivEdges G M).1 := by
             simp only [perfectMatchingEquivEdges, Equiv.coe_fn_mk, Set.mem_toFinset]
           simp only [chi_eq, h1, h2]

end InsertSignCrossing

end Papers.arxiv_2108_12879
