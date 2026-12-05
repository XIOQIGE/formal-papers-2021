/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00066.Board

/-!
# Good and Bad Connected Components, Crucial Edges, and Component Tracking

This module formalizes the dynamic classification of connected components of Client's graph into
good and bad components, `Papers.«arxiv-2103.00066».IsGoodComponentTracking`, the counting lower
  bound for
winning graphs with boundedly many declared good components, and crucial-edge uniqueness.

## Main declarations

* `Papers.«arxiv-2103.00066».addEdgeComponent`, `mem_supp_addEdgeComponent_iff`,
  `card_componentVerts_addEdgeComponent`, `card_componentEdges_addEdgeComponent`.
* `Papers.«arxiv-2103.00066».crucialMissingVertices`, `mem_crucialMissingVertices_iff`,
  `crucialMissingVertices_subset_componentVerts`, `crucialMissingVertices_eq_of_reachable`.
* `Papers.«arxiv-2103.00066».GoodComponentState`, `IsDeclaredGoodEdge`, `stepGoodComponentState`,
  `IsGoodComponentTracking`, `isGoodComponentTracking_initial`, `isGoodComponentTracking_step`.
* `Papers.«arxiv-2103.00066».four_mul_card_le_three_mul_card_edgeFinset_add_three_mul_declaredGood`,
  `seven_mul_le_six_mul_card_of_goodComponentTracking`.
* `Papers.«arxiv-2103.00066».IsCrucialEdge`, `reachable_of_isCrucialEdge`,
  `exists_unique_missing_triangle_of_isCrucialEdge`, `eq_of_isCrucialEdge_reachable`,
  `isThreeClique_iff_crucialMissing_of_addEdge_crucial`.

## Source correspondence

Section 2 and early Section 3 of `finalversion.tex`:
* Definition 2.2 (lines 156–164): `GoodComponentState`, `IsDeclaredGoodEdge`,
  `stepGoodComponentState`, `IsGoodComponentTracking`.
* Observation 2.3 (lines 182–190): `seven_mul_le_six_mul_card_of_goodComponentTracking`,
  `four_mul_card_le_three_mul_card_edgeFinset_add_three_mul_declaredGood`.
* Definition 3.1 (lines 200–202), Section 3 (line 206), and Lemma 3.5 (lines 235–244):
  `IsCrucialEdge`, `reachable_of_isCrucialEdge`, `exists_unique_missing_triangle_of_isCrucialEdge`,
  `eq_of_isCrucialEdge_reachable`, `isThreeClique_iff_crucialMissing_of_addEdge_crucial`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-! ### 1. Connected Component of an Added Edge and Missing-Triangle Vertices -/

section AddEdgeComponent

variable {V : Type*}

/-- The connected component of `addEdge G e` containing the endpoints of `e`. -/
def addEdgeComponent (G : SimpleGraph V) (e : Sym2 V) : (addEdge G e).ConnectedComponent :=
  Sym2.recOn (motive := fun x ↦ (addEdge G x).ConnectedComponent) e
    (fun a b ↦ (addEdge G s(a, b)).connectedComponentMk a) (fun a b c d h ↦ by
      have hnd : ∀ {e₁ e₂ : Sym2 V} (he : e₁ = e₂) (v : V), Eq.ndrec (motive := fun x ↦
          (addEdge G x).ConnectedComponent) ((addEdge G e₁).connectedComponentMk v) he =
          (addEdge G e₂).connectedComponentMk v := by rintro _ _ rfl _; rfl
      rw [hnd (Sym2.sound h) a]; rcases Sym2.rel_iff.mp h with ⟨hac, _⟩ | ⟨had, _⟩
      · rw [hac]
      · rw [had]; apply ConnectedComponent.sound; by_cases hcd : c = d
        exacts [hcd ▸ Reachable.rfl, ((addEdge_adj G s(c, d) d c).mpr
          (Or.inr ⟨Ne.symm hcd, Sym2.eq_swap⟩)).reachable])

/-- Definitional expansion of `Papers.«arxiv-2103.00066».addEdgeComponent`. -/
theorem addEdgeComponent_def (G : SimpleGraph V) (e : Sym2 V) :
    addEdgeComponent G e = Sym2.recOn (motive := fun x ↦ (addEdge G x).ConnectedComponent) e
      (fun a b ↦ (addEdge G s(a, b)).connectedComponentMk a) (fun a b c d h ↦ by
        have hnd : ∀ {e₁ e₂ : Sym2 V} (he : e₁ = e₂) (v : V), Eq.ndrec (motive := fun x ↦
            (addEdge G x).ConnectedComponent) ((addEdge G e₁).connectedComponentMk v) he =
            (addEdge G e₂).connectedComponentMk v := by rintro _ _ rfl _; rfl
        rw [hnd (Sym2.sound h) a]; rcases Sym2.rel_iff.mp h with ⟨hac, _⟩ | ⟨had, _⟩
        · rw [hac]
        · rw [had]; apply ConnectedComponent.sound; by_cases hcd : c = d
          exacts [hcd ▸ Reachable.rfl, ((addEdge_adj G s(c, d) d c).mpr
            (Or.inr ⟨Ne.symm hcd, Sym2.eq_swap⟩)).reachable]) := rfl

/-- Evaluation of `Papers.«arxiv-2103.00066».addEdgeComponent` on an unordered pair `s(a, b)`. -/
@[simp, grind =] theorem addEdgeComponent_mk (G : SimpleGraph V) (a b : V) :
    addEdgeComponent G s(a, b) = (addEdge G s(a, b)).connectedComponentMk a := rfl

/-- Any endpoint `v ∈ e` maps to `addEdgeComponent G e` in `addEdge G e`. -/
theorem connectedComponentMk_addEdge_eq_addEdgeComponent (G : SimpleGraph V) {e : Sym2 V}
    {v : V} (hv : v ∈ e) : (addEdge G e).connectedComponentMk v = addEdgeComponent G e := by
  induction e using Sym2.ind with | _ a b =>
  rw [addEdgeComponent_mk]; rcases Sym2.mem_iff.mp hv with rfl | hvb; · rfl
  rw [hvb]; apply ConnectedComponent.sound; by_cases hab : b = a
  exacts [hab ▸ Reachable.rfl,
    ((addEdge_adj G s(a, b) b a).mpr (Or.inr ⟨hab, Sym2.eq_swap⟩)).reachable]

/-- Support membership in `addEdgeComponent G e`. -/
theorem mem_supp_addEdgeComponent_iff (G : SimpleGraph V) (e : Sym2 V) (w : V) :
    w ∈ (addEdgeComponent G e).supp ↔ ∃ v ∈ e, G.Reachable v w := by
  induction e using Sym2.ind with | _ a b =>
  rw [addEdgeComponent_mk, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
    reachable_addEdge_mk_iff]
  refine ⟨?_, fun ⟨v, hv, hvw⟩ ↦ ?_⟩
  · rintro (hwa | ⟨hwa, _⟩ | ⟨hwb, _⟩)
    exacts [⟨a, Sym2.mem_mk_left a b, hwa.symm⟩, ⟨a, Sym2.mem_mk_left a b, hwa.symm⟩,
      ⟨b, Sym2.mem_mk_right a b, hwb.symm⟩]
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    exacts [Or.inl hvw.symm, Or.inr (Or.inr ⟨hvw.symm, Reachable.rfl⟩)]

/-- Support membership specialization for `addEdgeComponent G s(a, b)`. -/
theorem mem_supp_addEdgeComponent_mk_iff (G : SimpleGraph V) (a b w : V) :
    w ∈ (addEdgeComponent G s(a, b)).supp ↔ G.Reachable a w ∨ G.Reachable b w := by
  rw [mem_supp_addEdgeComponent_iff]; simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]

/-- Vertex cardinality of `componentVerts v` in `addEdge G e` for `v ∈ e`. -/
theorem card_componentVerts_addEdgeComponent [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    {v : V} (hv : v ∈ e) :
    (componentVerts (addEdge G e) v).card = (addEdgeComponent G e).supp.ncard := by
  rw [card_componentVerts_eq_ncard_supp, connectedComponentMk_addEdge_eq_addEdgeComponent G hv]

/-- Edge cardinality of `componentEdges v` in `addEdge G e` for `v ∈ e`. -/
theorem card_componentEdges_addEdgeComponent [Fintype V] (G : SimpleGraph V) (e : Sym2 V)
    [Fintype (addEdge G e).edgeSet] {v : V} (hv : v ∈ e) :
    (componentEdges (addEdge G e) v).card = (addEdgeComponent G e).toSimpleGraph.edgeSet.ncard := by
  rw [card_componentEdges_eq_ncard_edgeSet, connectedComponentMk_addEdge_eq_addEdgeComponent G hv]

end AddEdgeComponent

section CrucialMissing

variable {V : Type*}

/-- Vertices in the connected component of `v` in `G` belonging to no `3`-clique of `G`. -/
noncomputable def crucialMissingVertices [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  by classical exact (componentVerts G v).filter fun w ↦ ¬∃ t : Finset V, G.IsNClique 3 t ∧ w ∈ t

/-- Definitional expansion of `Papers.«arxiv-2103.00066».crucialMissingVertices`. -/
theorem crucialMissingVertices_def [Fintype V] (G : SimpleGraph V) (v : V) :
    crucialMissingVertices G v = @Finset.filter V (fun w ↦ ¬∃ t : Finset V,
      G.IsNClique 3 t ∧ w ∈ t) (Classical.decPred _) (componentVerts G v) := by
  classical exact Finset.ext fun w ↦ by simp [crucialMissingVertices]

/-- Membership characterization for `Papers.«arxiv-2103.00066».crucialMissingVertices`. -/
@[simp, grind =] theorem mem_crucialMissingVertices_iff [Fintype V] (G : SimpleGraph V) (v w : V) :
    w ∈ crucialMissingVertices G v ↔
      G.Reachable v w ∧ ∀ t : Finset V, G.IsNClique 3 t → w ∉ t := by
  classical simp [crucialMissingVertices]

/-- `crucialMissingVertices G v` is a subset of `componentVerts G v`. -/
theorem crucialMissingVertices_subset_componentVerts [Fintype V] (G : SimpleGraph V) (v : V) :
    crucialMissingVertices G v ⊆ componentVerts G v := fun w hw ↦
  (mem_componentVerts_iff G v w).mpr ((mem_crucialMissingVertices_iff G v w).mp hw).1

/-- Reachable vertices determine the same `crucialMissingVertices`. -/
theorem crucialMissingVertices_eq_of_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : crucialMissingVertices G u = crucialMissingVertices G v := by
  ext w; simp only [mem_crucialMissingVertices_iff]
  exact ⟨fun ⟨huw, hno⟩ ↦ ⟨h.symm.trans huw, hno⟩, fun ⟨hvw, hno⟩ ↦ ⟨h.trans hvw, hno⟩⟩

end CrucialMissing


/-! ### 2. Good/Bad Component Tracking State and Update Rules -/

section GoodComponentStateDef

/-- State tracking good component vertices (`goodVerts`) and declared good count. -/
@[ext] structure GoodComponentState (n : ℕ) where
  /-- The union of vertex sets of all currently good connected components. -/
  goodVerts : Finset (Fin n)
  /-- The total number of times a new good connected component has been declared. -/
  declaredGood : ℕ

namespace GoodComponentState

/-- The initial good-component state before any edges are added. -/
def initial (n : ℕ) : GoodComponentState n := ⟨∅, 0⟩
/-- Definitional expansion of `GoodComponentState.initial`. -/
theorem initial_def (n : ℕ) : initial n = ⟨∅, 0⟩ := rfl
/-- Initially no vertices belong to good connected components. -/
@[simp, grind =] theorem goodVerts_initial (n : ℕ) : (initial n).goodVerts = ∅ := rfl
/-- Initially zero connected components have been declared good. -/
@[simp, grind =] theorem declaredGood_initial (n : ℕ) : (initial n).declaredGood = 0 := rfl

end GoodComponentState

end GoodComponentStateDef

section StepAndTracking

variable {n : ℕ}

/-- Edge `e` creates a new declared-good connected component when added to `G`. -/
def IsDeclaredGoodEdge (G : SimpleGraph (Fin n)) (goodVerts : Finset (Fin n))
    (e : Sym2 (Fin n)) : Prop :=
  (∀ v ∈ e, v ∉ goodVerts) ∧ (addEdgeComponent G e).toSimpleGraph.HasTriangleFactor ∧
    3 * (addEdgeComponent G e).toSimpleGraph.edgeSet.ncard + 3 =
      4 * (addEdgeComponent G e).supp.ncard

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsDeclaredGoodEdge`. -/
theorem isDeclaredGoodEdge_def (G : SimpleGraph (Fin n)) (goodVerts : Finset (Fin n))
    (e : Sym2 (Fin n)) :
    IsDeclaredGoodEdge G goodVerts e = ((∀ v ∈ e, v ∉ goodVerts) ∧
      (addEdgeComponent G e).toSimpleGraph.HasTriangleFactor ∧
      3 * (addEdgeComponent G e).toSimpleGraph.edgeSet.ncard + 3 =
        4 * (addEdgeComponent G e).supp.ncard) := rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsDeclaredGoodEdge`. -/
theorem isDeclaredGoodEdge_iff (G : SimpleGraph (Fin n)) (goodVerts : Finset (Fin n))
    (e : Sym2 (Fin n)) :
    IsDeclaredGoodEdge G goodVerts e ↔ ((∀ v ∈ e, v ∉ goodVerts) ∧
      (addEdgeComponent G e).toSimpleGraph.HasTriangleFactor ∧
      3 * (addEdgeComponent G e).toSimpleGraph.edgeSet.ncard + 3 =
        4 * (addEdgeComponent G e).supp.ncard) := Iff.rfl

/-- Update of `GoodComponentState` when adding edge `e` to `G`, matching Definition 2.2. -/
noncomputable def stepGoodComponentState (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : Sym2 (Fin n)) : GoodComponentState n := by
  classical
  let K := Finset.univ.filter fun w ↦ (addEdge G e).connectedComponentMk w = addEdgeComponent G e
  exact if ∀ v ∈ e, v ∈ st.goodVerts then ⟨st.goodVerts ∪ K, st.declaredGood⟩
    else if ∃ v ∈ e, v ∈ st.goodVerts then ⟨st.goodVerts ∪ K, st.declaredGood⟩
    else if IsDeclaredGoodEdge G st.goodVerts e then ⟨st.goodVerts ∪ K, st.declaredGood + 1⟩
    else st

/-- Definitional expansion of `Papers.«arxiv-2103.00066».stepGoodComponentState`. -/
theorem stepGoodComponentState_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : Sym2 (Fin n)) :
    stepGoodComponentState G st e = (by classical
      let K := Finset.univ.filter fun w ↦
        (addEdge G e).connectedComponentMk w = addEdgeComponent G e
      exact if ∀ v ∈ e, v ∈ st.goodVerts then ⟨st.goodVerts ∪ K, st.declaredGood⟩
        else if ∃ v ∈ e, v ∈ st.goodVerts then ⟨st.goodVerts ∪ K, st.declaredGood⟩
        else if IsDeclaredGoodEdge G st.goodVerts e then ⟨st.goodVerts ∪ K, st.declaredGood + 1⟩
        else st) := rfl

private lemma mem_sym2_nonempty (e : Sym2 (Fin n)) : ∃ v, v ∈ e := by
  induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- Branch 1 of `stepGoodComponentState`: both endpoints of `e` are already good. -/
theorem stepGoodComponentState_of_both_good (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : Sym2 (Fin n)) (h : ∀ v ∈ e, v ∈ st.goodVerts) :
    stepGoodComponentState G st e = ⟨st.goodVerts ∪ (by
      classical exact Finset.univ.filter fun w ↦
        (addEdge G e).connectedComponentMk w = addEdgeComponent G e), st.declaredGood⟩ := by
  classical
  rw [stepGoodComponentState_def]; dsimp only; split_ifs; simp

/-- Branches 1–2 of `stepGoodComponentState`: at least one endpoint of `e` is already good. -/
theorem stepGoodComponentState_of_exists_good (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : Sym2 (Fin n)) (h : ∃ v ∈ e, v ∈ st.goodVerts) :
    stepGoodComponentState G st e = ⟨st.goodVerts ∪ (by
      classical exact Finset.univ.filter fun w ↦
        (addEdge G e).connectedComponentMk w = addEdgeComponent G e), st.declaredGood⟩ := by
  classical
  rw [stepGoodComponentState_def]; dsimp only; split_ifs <;> simp_all

/-- Branch 3 of `stepGoodComponentState`: `e` declares a new good connected component. -/
theorem stepGoodComponentState_of_isDeclaredGoodEdge (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (e : Sym2 (Fin n)) (h : IsDeclaredGoodEdge G st.goodVerts e) :
    stepGoodComponentState G st e = ⟨st.goodVerts ∪ (by
      classical exact Finset.univ.filter fun w ↦
        (addEdge G e).connectedComponentMk w = addEdgeComponent G e), st.declaredGood + 1⟩ := by
  classical
  have hno : ¬∃ v ∈ e, v ∈ st.goodVerts := fun ⟨v, hv, hvg⟩ ↦ h.1 v hv hvg
  have hnot : ¬∀ v ∈ e, v ∈ st.goodVerts := fun hall ↦
    let ⟨v, hv⟩ := mem_sym2_nonempty e; hno ⟨v, hv, hall v hv⟩
  rw [stepGoodComponentState_def]; dsimp only; simp only [hnot, ↓reduceIte, hno, h]

/-- Branch 4 of `stepGoodComponentState`: neither endpoint is good and `e` is not declared good. -/
theorem stepGoodComponentState_of_bad (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : Sym2 (Fin n)) (hno : ∀ v ∈ e, v ∉ st.goodVerts)
    (hnot : ¬IsDeclaredGoodEdge G st.goodVerts e) : stepGoodComponentState G st e = st := by
  classical
  have hnot_ex : ¬∃ v ∈ e, v ∈ st.goodVerts := fun ⟨v, hv, hvg⟩ ↦ hno v hv hvg
  have hnot_all : ¬∀ v ∈ e, v ∈ st.goodVerts := fun hall ↦
    let ⟨v, hv⟩ := mem_sym2_nonempty e; hnot_ex ⟨v, hv, hall v hv⟩
  rw [stepGoodComponentState_def]; dsimp only; simp only [hnot_all, ↓reduceIte, hnot_ex, hnot]

/-- `goodVerts` only grows under `stepGoodComponentState`. -/
theorem subset_goodVerts_stepGoodComponentState (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (e : Sym2 (Fin n)) :
    st.goodVerts ⊆ (stepGoodComponentState G st e).goodVerts := by
  classical
  rw [stepGoodComponentState_def]; dsimp only; split_ifs <;> simp

/-- `declaredGood` does not change when `¬IsDeclaredGoodEdge G st.goodVerts e`. -/
theorem declaredGood_stepGoodComponentState_of_not_isDeclaredGoodEdge (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (e : Sym2 (Fin n))
    (hnot : ¬IsDeclaredGoodEdge G st.goodVerts e) :
    (stepGoodComponentState G st e).declaredGood = st.declaredGood := by
  classical
  rw [stepGoodComponentState_def]; dsimp only; split_ifs <;> simp_all

/-- `declaredGood` increases by at most `1` under `stepGoodComponentState`. -/
theorem declaredGood_stepGoodComponentState_le (G : SimpleGraph (Fin n))
    (st : GoodComponentState n) (e : Sym2 (Fin n)) :
    (stepGoodComponentState G st e).declaredGood ≤ st.declaredGood + 1 := by
  classical
  rw [stepGoodComponentState_def]; dsimp only; split_ifs <;> simp

/-- State tracking invariant for good and bad connected components of `G`. -/
def IsGoodComponentTracking (G : SimpleGraph (Fin n)) (st : GoodComponentState n) : Prop :=
  by classical exact
    (∀ ⦃u v⦄, u ∈ st.goodVerts → G.Reachable u v → v ∈ st.goodVerts) ∧
      (∀ v ∉ st.goodVerts, (G.connectedComponentMk v).toSimpleGraph.HasTriangleFactor →
        4 * (componentVerts G v).card ≤ 3 * (componentEdges G v).card) ∧
      (Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts).card ≤
        st.declaredGood

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsGoodComponentTracking`. -/
theorem isGoodComponentTracking_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n) :
    IsGoodComponentTracking G st = (by classical exact
      (∀ ⦃u v⦄, u ∈ st.goodVerts → G.Reachable u v → v ∈ st.goodVerts) ∧
        (∀ v ∉ st.goodVerts, (G.connectedComponentMk v).toSimpleGraph.HasTriangleFactor →
          4 * (componentVerts G v).card ≤ 3 * (componentEdges G v).card) ∧
        (Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts).card ≤
          st.declaredGood) := rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsGoodComponentTracking` for arbitrary
  instances. -/
theorem isGoodComponentTracking_iff (G : SimpleGraph (Fin n)) [Fintype G.edgeSet]
    [Fintype G.ConnectedComponent] (st : GoodComponentState n)
    [DecidablePred fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts] :
    IsGoodComponentTracking G st ↔
      (∀ ⦃u v⦄, u ∈ st.goodVerts → G.Reachable u v → v ∈ st.goodVerts) ∧
        (∀ v ∉ st.goodVerts, (G.connectedComponentMk v).toSimpleGraph.HasTriangleFactor →
          4 * (componentVerts G v).card ≤ 3 * (componentEdges G v).card) ∧
        (Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts).card ≤
          st.declaredGood := by
  classical
  simp only [isGoodComponentTracking_def]
  have h1 : ∀ (v : Fin n) (i1 i2 : Fintype G.edgeSet), (@componentEdges (Fin n) _ G
      i1 v).card = (@componentEdges (Fin n) _ G i2 v).card := fun _ i1 i2 ↦
    congrArg Finset.card (by rw [Subsingleton.elim i1 i2])
  have h2 : ∀ (i1 i2 : Fintype G.ConnectedComponent) (d1 d2 : DecidablePred fun
      c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts),
      (@Finset.filter G.ConnectedComponent _ d1 (@Finset.univ G.ConnectedComponent i1)).card =
      (@Finset.filter G.ConnectedComponent _ d2 (@Finset.univ G.ConnectedComponent i2)).card :=
    fun i1 i2 _ _ ↦ by rw [Subsingleton.elim i1 i2, Finset.filter_congr_decidable]
  constructor <;> rintro ⟨hc, hb, hd⟩ <;> refine ⟨hc, fun v hv hfac ↦ ?_, ?_⟩
  exacts [by rw [← h1 v _ _]; exact hb v hv hfac, by rw [← h2 _ _ _ _]; exact hd,
    by rw [h1 v _ _]; exact hb v hv hfac, by rw [h2 _ _ _ _]; exact hd]

/-- Closure of `goodVerts` under reachability in `G`. -/
theorem IsGoodComponentTracking.goodVerts_closed {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st) {u v : Fin n}
    (hu : u ∈ st.goodVerts) (huv : G.Reachable u v) : v ∈ st.goodVerts := by
  classical exact ((isGoodComponentTracking_iff G st).mp hTrack).1 hu huv

/-- Bad connected components admitting a triangle factor satisfy `4 * |V(C)| ≤ 3 * |E(C)|`. -/
theorem IsGoodComponentTracking.bad_component_le {G : SimpleGraph (Fin n)} [Fintype G.edgeSet]
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st) {v : Fin n}
    (hv : v ∉ st.goodVerts) (hFac : (G.connectedComponentMk v).toSimpleGraph.HasTriangleFactor) :
    4 * (componentVerts G v).card ≤ 3 * (componentEdges G v).card := by
  classical exact ((isGoodComponentTracking_iff G st).mp hTrack).2.1 v hv hFac

/-- The number of good connected components of `G` is at most `st.declaredGood`. -/
theorem IsGoodComponentTracking.declaredGood_bound {G : SimpleGraph (Fin n)}
    [Fintype G.ConnectedComponent] {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking G st) :
    (@Finset.filter G.ConnectedComponent (fun c ↦ c.out ∈ st.goodVerts)
      (Classical.decPred _) Finset.univ).card ≤ st.declaredGood := by
  classical
  convert ((isGoodComponentTracking_iff G st).mp hTrack).2.2 using 2

/-- The initial state satisfies `IsGoodComponentTracking` for the edgeless graph `⊥`. -/
theorem isGoodComponentTracking_initial (n : ℕ) :
    IsGoodComponentTracking (⊥ : SimpleGraph (Fin n)) (GoodComponentState.initial n) := by
  classical
  rw [isGoodComponentTracking_def]
  refine ⟨fun u _ hu ↦ by simp at hu, fun v _ hFac ↦ ?_, by simp⟩
  let c := (⊥ : SimpleGraph (Fin n)).connectedComponentMk v
  have hiso : c.toSimpleGraph ≃g (⊥ : SimpleGraph c) := ⟨Equiv.refl c, fun {x y} ↦ by
    change (⊥ : SimpleGraph c).Adj x y ↔ c.toSimpleGraph.Adj x y
    simp [c.toSimpleGraph_adj x.2 y.2]⟩
  exact absurd ((Iso.hasTriangleFactor_iff hiso).mp hFac)
    (@SimpleGraph.not_hasTriangleFactor_bot c ⟨⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩)

private lemma out_mem_goodVerts_iff_of_closed {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st) (v : Fin n) :
    (G.connectedComponentMk v).out ∈ st.goodVerts ↔ v ∈ st.goodVerts :=
  have hreach := ConnectedComponent.exact (G.connectedComponentMk v).out_eq.symm
  ⟨fun hout ↦ hTrack.goodVerts_closed hout hreach.symm, fun hv ↦ hTrack.goodVerts_closed hv hreach⟩

private lemma injOn_mk_out (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (S : Set (addEdge G e).ConnectedComponent) :
    Set.InjOn (fun c : (addEdge G e).ConnectedComponent ↦ G.connectedComponentMk c.out) S :=
  fun c₁ _ c₂ _ hEq ↦ by
    rw [← c₁.out_eq, ← c₂.out_eq]
    exact ConnectedComponent.sound ((ConnectedComponent.exact hEq).mono (le_addEdge G e))

private lemma card_filter_out_addEdge_le {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st)
    (T : Finset (addEdge G e).ConnectedComponent) (hT : ∀ c ∈ T, c.out ∈ st.goodVerts) :
    T.card ≤ st.declaredGood := by
  classical
  let φ : (addEdge G e).ConnectedComponent → G.ConnectedComponent := fun c ↦
    G.connectedComponentMk c.out
  have hsub : T.image φ ⊆ Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts :=
    Finset.image_subset_iff.mpr fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (out_mem_goodVerts_iff_of_closed hTrack c.out).mpr (hT c hc)⟩
  calc T.card = (T.image φ).card := (Finset.card_image_of_injOn (injOn_mk_out G e T)).symm
    _ ≤ _ := (Finset.card_le_card hsub).trans hTrack.declaredGood_bound

private lemma isGoodComponentTracking_step_good {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st) (a b : Fin n)
    (hcase : (∃ v ∈ s(a, b), v ∈ st.goodVerts) ∨ IsDeclaredGoodEdge G st.goodVerts s(a, b)) :
    IsGoodComponentTracking (addEdge G s(a, b)) (stepGoodComponentState G st s(a, b)) := by
  classical
  rw [isGoodComponentTracking_iff (addEdge G s(a, b))]
  have hgoodVerts : (stepGoodComponentState G st s(a, b)).goodVerts = st.goodVerts ∪
      Finset.univ.filter fun w ↦
        (addEdge G s(a, b)).connectedComponentMk w = addEdgeComponent G s(a, b) :=
    hcase.elim (fun h ↦ congrArg _ (stepGoodComponentState_of_exists_good G st s(a, b) h))
      (fun h ↦ congrArg _ (stepGoodComponentState_of_isDeclaredGoodEdge G st s(a, b) h))
  have hmem : ∀ w, w ∈ (stepGoodComponentState G st s(a, b)).goodVerts ↔
      w ∈ st.goodVerts ∨ G.Reachable a w ∨ G.Reachable b w := fun w ↦ by
    rw [hgoodVerts, Finset.mem_union, Finset.mem_filter]; simp only [Finset.mem_univ, true_and,
      ← ConnectedComponent.mem_supp_iff, mem_supp_addEdgeComponent_mk_iff]
  refine ⟨fun u v hu huv ↦ ?_, fun v hv hFac ↦ ?_, ?_⟩
  · rw [hmem] at hu ⊢; rw [reachable_addEdge_mk_iff] at huv
    rcases huv with huvG | ⟨_, hbv⟩ | ⟨_, hav⟩
    · rcases hu with huG | hua | hub; exacts [Or.inl (hTrack.goodVerts_closed huG huvG),
        Or.inr (Or.inl (hua.trans huvG)), Or.inr (Or.inr (hub.trans huvG))]
    exacts [Or.inr (Or.inr hbv), Or.inr (Or.inl hav)]
  · rw [hmem] at hv; push Not at hv
    have hva : ¬G.Reachable v a := fun h ↦ hv.2.1 h.symm
    have hvb : ¬G.Reachable v b := fun h ↦ hv.2.2 h.symm
    rw [componentVerts_addEdge_other hva hvb, componentEdges_addEdge_other hva hvb]
    exact hTrack.bad_component_le hv.1 ((hasTriangleFactor_addEdge_other_iff hva hvb).mp hFac)
  · let cEdge := addEdgeComponent G s(a, b)
    let S' := Finset.univ.filter fun c : (addEdge G s(a, b)).ConnectedComponent ↦
      c.out ∈ (stepGoodComponentState G st s(a, b)).goodVerts
    have hT : ∀ c ∈ S'.erase cEdge, c.out ∈ st.goodVerts := fun c hc ↦ by
      have hc_good := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2; rw [hmem] at hc_good
      refine hc_good.elim id fun hr ↦ absurd (c.out_eq.symm.trans ?_) (Finset.mem_erase.mp hc).1
      exact (ConnectedComponent.mem_supp_iff _ _).mp
        ((mem_supp_addEdgeComponent_mk_iff G a b _).mpr hr)
    rcases hcase with ⟨x, hx, hxg⟩ | hdecl
    · rw [show (stepGoodComponentState G st s(a, b)).declaredGood = st.declaredGood from
        by rw [stepGoodComponentState_of_exists_good G st s(a, b) ⟨x, hx, hxg⟩]]
      by_cases hcEdge : cEdge ∈ S'
      · let φ : (addEdge G s(a, b)).ConnectedComponent → G.ConnectedComponent := fun c ↦
          G.connectedComponentMk c.out
        let S := Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts
        have hx_not : G.connectedComponentMk x ∉ (S'.erase cEdge).image φ := by
          rw [Finset.mem_image]; rintro ⟨c, hc, hc_eq⟩
          have hcx : c = (addEdge G s(a, b)).connectedComponentMk x := by
            rw [← c.out_eq]
            exact ConnectedComponent.sound ((ConnectedComponent.exact hc_eq).mono (le_addEdge G _))
          exact (Finset.mem_erase.mp hc).1
            (hcx.trans (connectedComponentMk_addEdge_eq_addEdgeComponent G hx))
        have hsub : insert (G.connectedComponentMk x) ((S'.erase cEdge).image φ) ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (out_mem_goodVerts_iff_of_closed hTrack x).mpr hxg⟩,
            Finset.image_subset_iff.mpr fun c hc ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (out_mem_goodVerts_iff_of_closed hTrack c.out).mpr (hT c hc)⟩⟩
        have hle_S := (Finset.card_insert_of_notMem hx_not).symm ▸ Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (injOn_mk_out G s(a, b) _),
          Finset.card_erase_add_one hcEdge] at hle_S
        exact hle_S.trans hTrack.declaredGood_bound
      · change S'.card ≤ st.declaredGood; rw [← Finset.erase_eq_of_notMem hcEdge]
        exact card_filter_out_addEdge_le hTrack (S'.erase cEdge) hT
    · rw [show (stepGoodComponentState G st s(a, b)).declaredGood = st.declaredGood + 1 from
        by rw [stepGoodComponentState_of_isDeclaredGoodEdge G st s(a, b) hdecl]]
      have hS'_le : S'.card ≤ (S'.erase cEdge).card + 1 := by
        by_cases hcEdge : cEdge ∈ S'; · rw [Finset.card_erase_add_one hcEdge]
        · rw [Finset.erase_eq_of_notMem hcEdge]; omega
      exact hS'_le.trans (Nat.add_le_add_right (card_filter_out_addEdge_le hTrack _ hT) 1)

/-- `IsGoodComponentTracking` is preserved when adding an edge `e` of `K_n`. -/
theorem isGoodComponentTracking_step {G : SimpleGraph (Fin n)} {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking G st) (e : (completeGraph (Fin n)).edgeSet) :
    IsGoodComponentTracking (addEdge G e.1) (stepGoodComponentState G st e.1) := by
  classical
  rcases e with ⟨eVal, _⟩; induction eVal using Sym2.ind with | _ a b =>
  change IsGoodComponentTracking (addEdge G s(a, b)) (stepGoodComponentState G st s(a, b))
  by_cases hcase : (∃ v ∈ s(a, b), v ∈ st.goodVerts) ∨ IsDeclaredGoodEdge G st.goodVerts s(a, b)
  · exact isGoodComponentTracking_step_good hTrack a b hcase
  · push Not at hcase; rw [isGoodComponentTracking_iff (addEdge G s(a, b))]
    have hno : ∀ v ∈ s(a, b), v ∉ st.goodVerts := fun v hv hvg ↦ hcase.1 v hv hvg
    rw [stepGoodComponentState_of_bad G st s(a, b) hno hcase.2]
    refine ⟨fun u v hu huv ↦ ?_, fun v hv hFac ↦ ?_,
      card_filter_out_addEdge_le hTrack _ fun c hc ↦ (Finset.mem_filter.mp hc).2⟩
    · rw [reachable_addEdge_mk_iff] at huv; rcases huv with huvG | ⟨hua, _⟩ | ⟨hub, _⟩
      exacts [hTrack.goodVerts_closed hu huvG,
        absurd (hTrack.goodVerts_closed hu hua) (hno a (Sym2.mem_mk_left a b)),
        absurd (hTrack.goodVerts_closed hu hub) (hno b (Sym2.mem_mk_right a b))]
    · by_cases hreach : G.Reachable v a ∨ G.Reachable v b
      · have hcomp_eq : (addEdge G s(a, b)).connectedComponentMk v = addEdgeComponent G s(a, b) :=
          (ConnectedComponent.mem_supp_iff _ _).mp
            ((mem_supp_addEdgeComponent_mk_iff G a b v).mpr (hreach.imp .symm .symm))
        have hReach_va : (addEdge G s(a, b)).Reachable v a := by
          rw [← ConnectedComponent.eq, hcomp_eq, addEdgeComponent_mk]
        rw [componentVerts_eq_of_reachable hReach_va,
          componentEdges_eq_of_reachable (addEdge G s(a, b)) hReach_va]
        have hbound := four_mul_card_componentVerts_le_three_mul_card_componentEdges_add_three
          (G := addEdge G s(a, b)) (v := a) (by rwa [← addEdgeComponent_mk, ← hcomp_eq])
        have hneq : 3 * (componentEdges (addEdge G s(a, b)) a).card + 3 ≠
            4 * (componentVerts (addEdge G s(a, b)) a).card := fun hEq ↦ hcase.2 ⟨hno,
          hcomp_eq ▸ hFac, by rw [← card_componentEdges_addEdgeComponent G s(a, b)
            (Sym2.mem_mk_left a b), ← card_componentVerts_addEdgeComponent G s(a, b)
            (Sym2.mem_mk_left a b)]; exact hEq⟩
        obtain ⟨_, _⟩ := hbound.2; have h1 := hbound.1; omega
      · push Not at hreach; rw [componentVerts_addEdge_other hreach.1 hreach.2,
          componentEdges_addEdge_other hreach.1 hreach.2]
        exact hTrack.bad_component_le hv
          ((hasTriangleFactor_addEdge_other_iff hreach.1 hreach.2).mp hFac)

end StepAndTracking

/-! ### 3. Edge-Count Lower Bound (Observation 2.3) -/

section KeyObsWaiter

/-- Global edge-count lower bound: `4 * n ≤ 3 * |E(G)| + 3 * st.declaredGood`. -/
theorem four_mul_card_le_three_mul_card_edgeFinset_add_three_mul_declaredGood {n : ℕ}
    {G : SimpleGraph (Fin n)} [Fintype G.edgeSet] {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking G st) (hFac : G.HasTriangleFactor) :
    4 * n ≤ 3 * G.edgeFinset.card + 3 * st.declaredGood := by
  classical
  let goodComps := Finset.univ.filter fun c : G.ConnectedComponent ↦ c.out ∈ st.goodVerts
  have hcomp : ∀ c : G.ConnectedComponent, 4 * (componentVerts G c.out).card ≤
      3 * (componentEdges G c.out).card + if c ∈ goodComps then 3 else 0 := fun c ↦ by
    have hFac_c : (G.connectedComponentMk c.out).toSimpleGraph.HasTriangleFactor := by
      rw [(c.mem_supp_iff c.out).mp c.out_eq]; exact hFac.connectedComponent_toSimpleGraph c
    by_cases hc : c ∈ goodComps <;> simp only [hc, ↓reduceIte]
    · exact (four_mul_card_componentVerts_le_three_mul_card_componentEdges_add_three hFac_c).1
    · have hout : c.out ∉ st.goodVerts := by simpa [goodComps, Finset.mem_filter] using hc
      simpa using hTrack.bad_component_le hout hFac_c
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hcomp c
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul] at hsum
  rw [sum_connectedComponent_card_componentVerts, sum_connectedComponent_card_componentEdges,
    Fintype.card_fin] at hsum
  have hgood : goodComps.card ≤ st.declaredGood := hTrack.declaredGood_bound; omega

/-- **Observation 2.3**: if Client's graph admits a triangle factor and
`6 * st.declaredGood ≤ n`, then Client has claimed at least `7 * n / 6` edges. -/
theorem seven_mul_le_six_mul_card_of_goodComponentTracking {n : ℕ}
    {S : Finset (completeGraph (Fin n)).edgeSet} {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking (clientGraph S) st)
    (hFac : (clientGraph S).HasTriangleFactor) (hle : 6 * st.declaredGood ≤ n) :
    7 * n ≤ 6 * S.card := by
  have hbound := four_mul_card_le_three_mul_card_edgeFinset_add_three_mul_declaredGood hTrack hFac
  rw [card_edgeFinset_clientGraph] at hbound; omega

/-- Variant of `seven_mul_le_six_mul_card_of_goodComponentTracking` with `n / 6`. -/
theorem seven_mul_le_six_mul_card_of_goodComponentTracking_div {n : ℕ}
    {S : Finset (completeGraph (Fin n)).edgeSet} {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking (clientGraph S) st)
    (hFac : (clientGraph S).HasTriangleFactor) (hle : st.declaredGood ≤ n / 6) :
    7 * n ≤ 6 * S.card := seven_mul_le_six_mul_card_of_goodComponentTracking hTrack hFac (by omega)

end KeyObsWaiter

/-! ### 4. Crucial Edges and Uniqueness (Definition 3.1, Line 206, Lemma 3.5) -/

section CrucialEdges

variable {n : ℕ}

/-- An unclaimed edge `e` of `K_n` is crucial if adding `e` creates a declared-good component. -/
def IsCrucialEdge (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : (completeGraph (Fin n)).edgeSet) : Prop :=
  e.1 ∉ G.edgeSet ∧ IsDeclaredGoodEdge G st.goodVerts e.1

/-- Definitional expansion of `Papers.«arxiv-2103.00066».IsCrucialEdge`. -/
theorem isCrucialEdge_def (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : (completeGraph (Fin n)).edgeSet) :
    IsCrucialEdge G st e = (e.1 ∉ G.edgeSet ∧ IsDeclaredGoodEdge G st.goodVerts e.1) := rfl

/-- Characterization of `Papers.«arxiv-2103.00066».IsCrucialEdge`. -/
theorem isCrucialEdge_iff (G : SimpleGraph (Fin n)) (st : GoodComponentState n)
    (e : (completeGraph (Fin n)).edgeSet) :
    IsCrucialEdge G st e ↔ e.1 ∉ G.edgeSet ∧ IsDeclaredGoodEdge G st.goodVerts e.1 := Iff.rfl

private lemma adj_of_addEdge_adj_ne {G : SimpleGraph (Fin n)} (a b : Fin n) {x y : Fin n}
    (hadj : (addEdge G s(a, b)).Adj x y) (hx : x ≠ a ∨ y ≠ b) (hy : x ≠ b ∨ y ≠ a) :
    G.Adj x y := by
  rw [addEdge_adj] at hadj; refine hadj.elim id fun ⟨_, heq⟩ ↦ False.elim ?_
  rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hx.elim (· rfl) (· rfl), hy.elim (· rfl) (· rfl)]

private lemma ne_of_mem_completeGraph {e : (completeGraph (Fin n)).edgeSet} {a b : Fin n}
    (he : e.1 = s(a, b)) : a ≠ b := by
  have hnd := (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet e.2
  rwa [he, Sym2.mk_isDiag_iff] at hnd

/-- **Line 206 of `finalversion.tex`**: the two endpoints of any crucial edge `e` already lie in
the same bad connected component of `G`. -/
theorem reachable_of_isCrucialEdge {G : SimpleGraph (Fin n)} {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking G st) {e : (completeGraph (Fin n)).edgeSet}
    (hCru : IsCrucialEdge G st e) {a b : Fin n} (he : e.1 = s(a, b)) :
    G.Reachable a b ∧ a ∉ st.goodVerts ∧ b ∉ st.goodVerts := by
  classical
  have hab_ne := ne_of_mem_completeGraph he
  refine ⟨?_, hCru.2.1 a (he ▸ Sym2.mem_mk_left a b), hCru.2.1 b (he ▸ Sym2.mem_mk_right a b)⟩
  by_contra hnot_reach
  obtain ⟨hFacA, hFacB⟩ := hasTriangleFactor_addEdge_bridge_components hnot_reach (by
    have h := hCru.2.2.1; rwa [he, addEdgeComponent_mk] at h)
  have hleA := hTrack.bad_component_le (hCru.2.1 a (he ▸ Sym2.mem_mk_left a b)) hFacA
  have hleB := hTrack.bad_component_le (hCru.2.1 b (he ▸ Sym2.mem_mk_right a b)) hFacB
  have hV_eq : (addEdgeComponent G e.1).supp.ncard =
      (componentVerts G a).card + (componentVerts G b).card := by
    rw [← card_componentVerts_addEdgeComponent G e.1 (he ▸ Sym2.mem_mk_left a b), he,
      componentVerts_addEdge_of_not_reachable,
      Finset.card_union_of_disjoint (componentVerts_disjoint_of_not_reachable hnot_reach)]
  have hE_eq : (addEdgeComponent G e.1).toSimpleGraph.edgeSet.ncard =
      (componentEdges G a).card + (componentEdges G b).card + 1 := by
    rw [← card_componentEdges_addEdgeComponent G e.1 (he ▸ Sym2.mem_mk_left a b), he,
      componentEdges_addEdge_of_not_reachable hab_ne, Finset.card_insert_of_notMem (by
        rw [Finset.mem_union]; rintro (hmem | hmem) <;>
          exact (he ▸ hCru.1) (mem_edgeFinset.mp (componentEdges_subset_edgeFinset G _ hmem))),
      Finset.card_union_of_disjoint (componentEdges_disjoint_of_not_reachable G hnot_reach)]
  have hEq := hCru.2.2.2; rw [hV_eq, hE_eq] at hEq; omega

private lemma existsUnique_threeClique_addEdge_of_isCrucialEdge {G : SimpleGraph (Fin n)}
    {e : (completeGraph (Fin n)).edgeSet} {st : GoodComponentState n}
    (hCru : IsCrucialEdge G st e) {a b : Fin n} (he : e.1 = s(a, b)) {v : Fin n}
    (hv : v ∈ componentVerts G a) :
    ∃! t : Finset (Fin n), (addEdge G e.1).IsNClique 3 t ∧ v ∈ t := by
  classical
  let c := (addEdge G s(a, b)).connectedComponentMk a
  have hvC : v ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ((mem_componentVerts_iff G a v).mp hv).symm.mono (le_addEdge G s(a, b))
  have hFacC : c.toSimpleGraph.HasTriangleFactor := by
    have h := hCru.2.2.1; rwa [he, addEdgeComponent_mk] at h
  have hEqC : 3 * c.toSimpleGraph.edgeFinset.card + 3 = 4 * Fintype.card c := by
    have hEq0 := hCru.2.2.2; rw [he, addEdgeComponent_mk] at hEq0
    rwa [← Nat.card_eq_fintype_card, ← c.ncard_supp, edgeFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨tC, htC, htC_uniq⟩ :=
    c.connected_toSimpleGraph.existsUnique_threeClique_of_card_edgeFinset_eq hFacC hEqC ⟨v, hvC⟩
  let valEmb : c ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨tC.map valEmb, ⟨⟨fun x hx y hy hxy ↦ ?_, by simp [htC.1.card_eq]⟩,
      Finset.mem_map.mpr ⟨⟨v, hvC⟩, htC.2, rfl⟩⟩, fun t ⟨ht, hvt⟩ ↦ ?_⟩
  · rw [Finset.coe_map] at hx hy; obtain ⟨xc, hxc, rfl⟩ := hx; obtain ⟨yc, hyc, rfl⟩ := hy
    rw [he]
    exact (c.toSimpleGraph_adj xc.2 yc.2).mp
      (htC.1.isClique hxc hyc fun h ↦ hxy (congrArg (Subtype.val : c → Fin n) h))
  · have hsub : ∀ w ∈ t, w ∈ c.supp := fun w hw ↦ if hwv : w = v then hwv ▸ hvC
      else c.mem_supp_of_adj_mem_supp hvC ((he ▸ ht).isClique hvt hw (Ne.symm hwv))
    let tC' : Finset c := t.subtype (· ∈ c.supp)
    have hftC' : tC'.map valEmb = t := by
      ext w
      simp only [valEmb, tC', Function.Embedding.coeFn_mk, Finset.mem_map, Finset.mem_subtype]
      exact ⟨fun ⟨_, hx, hxw⟩ ↦ hxw ▸ hx, fun hw ↦ ⟨⟨w, hsub w hw⟩, hw, rfl⟩⟩
    rw [← hftC', htC_uniq tC' ⟨⟨fun x hx y hy hxy ↦ (c.toSimpleGraph_adj x.2 y.2).mpr
      ((he ▸ ht).isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
        (Subtype.coe_ne_coe.mpr hxy)), by
      have hc : (tC'.map valEmb).card = tC'.card := Finset.card_map _
      rw [hftC'] at hc; exact hc.symm.trans ht.card_eq⟩, Finset.mem_subtype.mpr hvt⟩]

private lemma hasTriangleFactor_of_addEdge_avoiding {G : SimpleGraph (Fin n)} {a b : Fin n}
    (hab_reach : G.Reachable a b) (t₀ : Finset (Fin n)) (hb_not : b ∉ t₀)
    (ht₀_uniq : ∀ t, (addEdge G s(a, b)).IsNClique 3 t ∧ a ∈ t → t = t₀)
    (hFacC : ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph.HasTriangleFactor) :
    (G.connectedComponentMk a).toSimpleGraph.HasTriangleFactor := by
  classical
  obtain ⟨TC, hTC⟩ := hFacC
  have hsupp : ∀ w, w ∈ (G.connectedComponentMk a).supp ↔
      w ∈ ((addEdge G s(a, b)).connectedComponentMk a).supp := fun w ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq, ConnectedComponent.eq, reachable_addEdge_mk_of_reachable hab_reach]
  let toC : G.connectedComponentMk a ↪ (addEdge G s(a, b)).connectedComponentMk a :=
    ⟨fun x ↦ ⟨x.1, (hsupp x.1).mp x.2⟩, fun _ _ h ↦ Subtype.ext (by injection h)⟩
  let valEmb : ((addEdge G s(a, b)).connectedComponentMk a) ↪ Fin n :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let f : Finset (G.connectedComponentMk a) ↪
      Finset ((addEdge G s(a, b)).connectedComponentMk a) :=
    ⟨Finset.map toC, Finset.map_injective toC⟩
  refine ⟨TC.preimage f f.injective.injOn, fun tc htc ↦ ?_, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_, fun u ↦ ?_⟩
  · have hcl_H := hTC.1 (f tc) (Finset.mem_preimage.mp htc)
    have hnot_both : ¬(a ∈ (f tc).map valEmb ∧ b ∈ (f tc).map valEmb) := by
      rintro ⟨ha_f, hb_f⟩
      have htf_cl : (addEdge G s(a, b)).IsNClique 3 ((f tc).map valEmb) := ⟨fun x hx y hy hxy ↦ by
        rw [Finset.coe_map] at hx hy; obtain ⟨xc, hxc, rfl⟩ := hx; obtain ⟨yc, hyc, rfl⟩ := hy
        exact ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph_adj xc.2 yc.2 |>.mp
          (hcl_H.isClique hxc hyc fun h ↦ hxy (congrArg Subtype.val h)),
        by simp [hcl_H.card_eq]⟩
      exact hb_not (ht₀_uniq ((f tc).map valEmb) ⟨htf_cl, ha_f⟩ ▸ hb_f)
    refine ⟨fun x hx y hy hxy ↦ ?_, by simpa [f] using hcl_H.card_eq⟩
    rw [(G.connectedComponentMk a).toSimpleGraph_adj x.2 y.2]
    have hadj_H := ((addEdge G s(a, b)).connectedComponentMk a).toSimpleGraph_adj _ _ |>.mp
      (hcl_H.isClique (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
        (fun h ↦ hxy (toC.injective h)))
    rw [addEdge_adj] at hadj_H; refine hadj_H.elim id fun ⟨_, hxy_eq⟩ ↦ False.elim (hnot_both ?_)
    have hmem : ∀ z ∈ tc, ∀ w, z.1 = w → w ∈ (f tc).map valEmb :=
      fun z hz w hzw ↦ Finset.mem_map.mpr ⟨toC z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, hzw⟩
    rw [Sym2.eq_iff] at hxy_eq; rcases hxy_eq with ⟨hx_a, hy_b⟩ | ⟨hx_b, hy_a⟩
    exacts [⟨hmem x hx a hx_a, hmem y hy b hy_b⟩, ⟨hmem y hy a hy_a, hmem x hx b hx_b⟩]
  · have hdisj := hTC.2.1 (Finset.mem_preimage.mp (Finset.mem_coe.mp ht₁))
      (Finset.mem_preimage.mp (Finset.mem_coe.mp ht₂)) (fun h ↦ hne (f.injective h))
    exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_map.mpr ⟨u, hu₁, rfl⟩) (Finset.mem_map.mpr ⟨u, hu₂, rfl⟩)
  · have huH : u.1 ∈ (addEdge G s(a, b)).connectedComponentMk a := (hsupp u.1).mp u.2
    obtain ⟨tC, htC, hut⟩ := hTC.2.2 ⟨u.1, huH⟩; let tc := tC.preimage toC toC.injective.injOn
    have hftc : f tc = tC := Finset.ext fun z ↦ by
      simp only [f, tc, Function.Embedding.coeFn_mk, Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨_, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ?_⟩
      let zG : G.connectedComponentMk a := ⟨z.1, (hsupp z.1).mpr z.2⟩
      exact ⟨zG, (show toC zG = z from Subtype.ext rfl) ▸ hz, Subtype.ext rfl⟩
    exact ⟨tc, Finset.mem_preimage.mpr (hftc ▸ htC), (Finset.mem_preimage (f := toC)).mpr
      (by rwa [show toC u = ⟨u.1, huH⟩ from Subtype.ext rfl])⟩

/-- Structural characterization of the missing triangle completed by a crucial edge `e = s(a, b)`.
-/
theorem exists_unique_missing_triangle_of_isCrucialEdge {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st)
    {e : (completeGraph (Fin n)).edgeSet} (hCru : IsCrucialEdge G st e) {a b : Fin n}
    (he : e.1 = s(a, b)) :
    ∃ r ∈ componentVerts G a, r ≠ a ∧ r ≠ b ∧ G.Adj a r ∧ G.Adj b r ∧
      crucialMissingVertices G a = {a, b, r} ∧
      (∀ w ∈ componentVerts G a, w ∉ ({a, b, r} : Finset (Fin n)) →
        ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ w ∈ t) := by
  classical
  obtain ⟨hab_reach, ha_not, _⟩ := reachable_of_isCrucialEdge hTrack hCru he
  have hab_ne := ne_of_mem_completeGraph he
  have hnot_adj : ¬G.Adj a b := fun hadj ↦ hCru.1 (he ▸ G.mem_edgeSet.mpr hadj)
  obtain ⟨t₀, ⟨ht₀_cl, ha_t₀⟩, ht₀_uniq⟩ :=
    existsUnique_threeClique_addEdge_of_isCrucialEdge hCru he (mem_componentVerts_self G a)
  have hb_t₀ : b ∈ t₀ := by
    by_contra hb_not
    have hleA := hTrack.bad_component_le ha_not (hasTriangleFactor_of_addEdge_avoiding hab_reach t₀
      hb_not (fun t ht ↦ ht₀_uniq t (he ▸ ht))
      (by have h := hCru.2.2.1; rwa [he, addEdgeComponent_mk] at h))
    have hV_eq : (addEdgeComponent G e.1).supp.ncard = (componentVerts G a).card := by
      rw [← card_componentVerts_addEdgeComponent G e.1 (he ▸ Sym2.mem_mk_left a b), he,
        componentVerts_addEdge_of_reachable hab_reach]
    have hE_eq : (addEdgeComponent G e.1).toSimpleGraph.edgeSet.ncard =
        (componentEdges G a).card + 1 := by
      rw [← card_componentEdges_addEdgeComponent G e.1 (he ▸ Sym2.mem_mk_left a b), he,
        componentEdges_addEdge_of_reachable hab_ne hab_reach, Finset.card_insert_of_notMem
          (fun hmem ↦ hnot_adj (mem_componentEdges_mk_iff G a a b |>.mp hmem).1)]
    have hEq := hCru.2.2.2; rw [hV_eq, hE_eq] at hEq; omega
  have hcard_sdiff : (t₀ \ ({a, b} : Finset (Fin n))).card = 1 := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ t₀ := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ ha_t₀) fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hb_t₀
    rw [Finset.card_sdiff_of_subset hsub, ht₀_cl.card_eq, Finset.card_pair hab_ne]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  obtain ⟨hr_t₀, hr_not_ab⟩ := Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)
  have hra : r ≠ a := fun h ↦ hr_not_ab (by simp [h])
  have hrb : r ≠ b := fun h ↦ hr_not_ab (by simp [h])
  have ht₀_eq : t₀ = {a, b, r} := Finset.ext fun x ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl; exacts [ha_t₀, hb_t₀, hr_t₀]⟩
    by_cases hxa : x = a; · exact Or.inl hxa
    · by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp
          (hr_eq ▸ Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩)))
  have hr_comp : r ∈ componentVerts G a := by
    rw [← componentVerts_addEdge_of_reachable hab_reach, mem_componentVerts_iff]
    exact ((he ▸ ht₀_cl).isClique ha_t₀ hr_t₀ hra.symm).reachable
  have hadj_ar := adj_of_addEdge_adj_ne a b ((he ▸ ht₀_cl).isClique ha_t₀ hr_t₀ hra.symm)
    (Or.inr hrb) (Or.inl hab_ne)
  have hadj_br := adj_of_addEdge_adj_ne a b ((he ▸ ht₀_cl).isClique hb_t₀ hr_t₀ hrb.symm)
    (Or.inl hab_ne.symm) (Or.inr hra)
  have hother : ∀ w ∈ componentVerts G a, w ∉ ({a, b, r} : Finset (Fin n)) →
      ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ w ∈ t := fun w hw hw_not ↦ by
    obtain ⟨t, ⟨ht_cl, hwt⟩, _⟩ := existsUnique_threeClique_addEdge_of_isCrucialEdge hCru he hw
    have ha_not_t : a ∉ t := fun hat ↦ hw_not (ht₀_eq ▸ ht₀_uniq t ⟨ht_cl, hat⟩ ▸ hwt)
    refine ⟨t, ⟨fun x hx y hy hxy ↦ adj_of_addEdge_adj_ne a b ((he ▸ ht_cl).isClique hx hy hxy)
      (Or.inl fun h ↦ ha_not_t (h ▸ hx)) (Or.inr fun h ↦ ha_not_t (h ▸ hy)), ht_cl.card_eq⟩, hwt⟩
  have hmissing : crucialMissingVertices G a = {a, b, r} := by
    ext w; rw [mem_crucialMissingVertices_iff, ← mem_componentVerts_iff G a w]
    have hcomp_mem : ∀ z ∈ ({a, b, r} : Finset (Fin n)), z ∈ componentVerts G a := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact mem_componentVerts_self G z
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (mem_componentVerts_iff G a z).mpr hab_reach
        · exact (Finset.mem_singleton.mp hz) ▸ hr_comp
    refine ⟨fun ⟨hw_comp, hno⟩ ↦ by_contra fun hw_not ↦
      let ⟨t, ht, hwt⟩ := hother w hw_comp hw_not; hno t ht hwt,
      fun hw ↦ ⟨hcomp_mem w hw, fun t ht hwt ↦ ?_⟩⟩
    obtain ⟨t₁, _, ht₁_uniq⟩ :=
      existsUnique_threeClique_addEdge_of_isCrucialEdge hCru he (hcomp_mem w hw)
    have hteq : t = {a, b, r} := (ht₁_uniq t ⟨ht.mono (le_addEdge G e.1), hwt⟩).trans
      (ht₁_uniq {a, b, r} ⟨ht₀_eq ▸ ht₀_cl, hw⟩).symm
    exact hnot_adj (ht.isClique (hteq ▸ Finset.mem_insert_self a {b, r})
      (hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {r})) hab_ne)
  exact ⟨r, hr_comp, hra, hrb, hadj_ar, hadj_br, hmissing, hother⟩

/-- **Lemma 3.5**: if two crucial edges `e₁`, `e₂` for `(G, st)` have endpoints
in the same connected component of `G`, then `e₁ = e₂`. -/
theorem eq_of_isCrucialEdge_reachable {G : SimpleGraph (Fin n)} {st : GoodComponentState n}
    (hTrack : IsGoodComponentTracking G st) {e₁ e₂ : (completeGraph (Fin n)).edgeSet}
    (h₁ : IsCrucialEdge G st e₁) (h₂ : IsCrucialEdge G st e₂)
    {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ e₁.1) (hu₂ : u₂ ∈ e₂.1) (hreach : G.Reachable u₁ u₂) :
    e₁ = e₂ := by
  rcases e₁ with ⟨ev₁, _⟩; rcases e₂ with ⟨ev₂, he₂Top⟩
  induction ev₁ using Sym2.ind with | _ a₁ b₁ =>
  induction ev₂ using Sym2.ind with | _ a₂ b₂ =>
  have hRa₁u₁ : G.Reachable a₁ u₁ := (Sym2.mem_iff.mp hu₁).elim (· ▸ Reachable.rfl)
    fun h ↦ h ▸ (reachable_of_isCrucialEdge hTrack h₁ rfl).1
  have hRu₂a₂ : G.Reachable u₂ a₂ := (Sym2.mem_iff.mp hu₂).elim (· ▸ Reachable.rfl)
    fun h ↦ h ▸ (reachable_of_isCrucialEdge hTrack h₂ rfl).1.symm
  obtain ⟨r₁, _, _, _, hadj₁a, hadj₁b, hmiss₁, _⟩ :=
    exists_unique_missing_triangle_of_isCrucialEdge hTrack h₁ rfl
  obtain ⟨r₂, _, _, _, _, _, hmiss₂, _⟩ :=
    exists_unique_missing_triangle_of_isCrucialEdge hTrack h₂ rfl
  have heq_miss : ({a₁, b₁, r₁} : Finset (Fin n)) = {a₂, b₂, r₂} := by
    rw [← hmiss₁, ← hmiss₂,
      crucialMissingVertices_eq_of_reachable ((hRa₁u₁.trans hreach).trans hRu₂a₂)]
  have ha₂_mem : a₂ ∈ ({a₁, b₁, r₁} : Finset (Fin n)) := heq_miss ▸ by simp
  have hb₂_mem : b₂ ∈ ({a₁, b₁, r₁} : Finset (Fin n)) := heq_miss ▸ by simp
  have hab₂_ne := ne_of_mem_completeGraph (e := ⟨s(a₂, b₂), he₂Top⟩) rfl
  have hnot_adj₂ : ¬G.Adj a₂ b₂ := fun hadj ↦ h₂.1 (G.mem_edgeSet.mpr hadj)
  have hne : ∀ x y : Fin n, x ∈ ({a₁, b₁, r₁} : Finset (Fin n)) → x ≠ y → ¬G.Adj x y →
      y ∈ ({a₁, b₁, r₁} : Finset (Fin n)) → y = a₁ ∨ y = b₁ := by
    rintro x y hx hxy hnot hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hy with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl, False.elim
      (by rcases hx with rfl | rfl | rfl; exacts [hnot hadj₁a, hnot hadj₁b, hxy rfl])]
  have ha₂_ab := hne b₂ a₂ hb₂_mem hab₂_ne.symm (fun h ↦ hnot_adj₂ h.symm) ha₂_mem
  have hb₂_ab := hne a₂ b₂ ha₂_mem hab₂_ne hnot_adj₂ hb₂_mem
  apply Subtype.ext; change s(a₁, b₁) = s(a₂, b₂); rw [Sym2.eq_iff]
  rcases ha₂_ab with rfl | rfl <;> rcases hb₂_ab with rfl | rfl
  exacts [absurd rfl hab₂_ne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hab₂_ne]

/-- A `3`-clique of `addEdge G e.1` containing `a` (for a crucial edge `e` with `e.1 = s(a, b)`)
is precisely `crucialMissingVertices G a`. -/
theorem isThreeClique_iff_crucialMissing_of_addEdge_crucial {G : SimpleGraph (Fin n)}
    {st : GoodComponentState n} (hTrack : IsGoodComponentTracking G st)
    {e : (completeGraph (Fin n)).edgeSet} (hCru : IsCrucialEdge G st e) {a b : Fin n}
    (he : e.1 = s(a, b)) (t : Finset (Fin n)) :
    ((addEdge G e.1).IsNClique 3 t ∧ a ∈ t) ↔ t = crucialMissingVertices G a := by
  obtain ⟨r, _, _, _, hadj_ar, hadj_br, hmiss, _⟩ :=
    exists_unique_missing_triangle_of_isCrucialEdge hTrack hCru he
  have hcl_miss : (addEdge G e.1).IsNClique 3 (crucialMissingVertices G a) := by
    rw [hmiss, he]
    exact is3Clique_triple_iff.mpr ⟨(addEdge_adj G s(a, b) a b).mpr
      (Or.inr ⟨ne_of_mem_completeGraph he, rfl⟩),
      le_addEdge G s(a, b) hadj_ar, le_addEdge G s(a, b) hadj_br⟩
  have ha_miss : a ∈ crucialMissingVertices G a := hmiss ▸ Finset.mem_insert_self a {b, r}
  obtain ⟨t₀, _, ht₀_uniq⟩ :=
    existsUnique_threeClique_addEdge_of_isCrucialEdge hCru he (mem_componentVerts_self G a)
  exact ⟨fun ht ↦ (ht₀_uniq t ht).trans (ht₀_uniq _ ⟨hcl_miss, ha_miss⟩).symm,
    fun hteq ↦ hteq ▸ ⟨hcl_miss, ha_miss⟩⟩

end CrucialEdges

end Papers.arxiv_2103_00066
