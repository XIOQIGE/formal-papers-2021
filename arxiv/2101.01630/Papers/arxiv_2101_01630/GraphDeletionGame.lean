module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Shank, Devon Vukovich, "Partisan
   Combinatorial Game of Edge and Vertex Removal on Graphs", arXiv:2101.01630,
   https://arxiv.org/abs/2101.01630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.Infinitesimal
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Finite.Sum

import Mathlib.Algebra.BigOperators.Fin

/-!
# Graph Edge-and-Vertex Deletion Games (Shank–Vukovich)

Defines the three partisan graph deletion games of Shank and Vukovich (`arXiv:2101.01630`, §2.2,
§3.1 `d:Cl:BaseRules`, §3.2 `d:FL:FLRules`, §3.3 `d:MF:MFRules`) on Mathlib's `SimpleGraph V` and
`SetTheory.PGame` / `SetTheory.Game` (under standard Lean axioms):

1. Graph deletion operations (`deleteVertex`, `deleteEdge`) and Left/Right legality predicates.
2. Well-founded pre-game and game constructors (`classicGame`, `forbiddenLeafGame`,
   `mutualFailuresGame`) and `PGame.IsShort` proofs.
3. Graph-isomorphism invariance (`≃g`) and unconditional disjoint-sum decompositions (`⊕g`).
4. Option list (`Game.ofLists`) and winning-strategy (`LeftAlwaysWins`, `RightAlwaysWins`) lemmas.
-/

public section

namespace Papers.arxiv_2101_01630

open SimpleGraph SetTheory

universe u

/-! ### 1. Graph move operations and legality predicates -/

section MovesAndLegality
variable {V : Type u}

/-- Delete vertex `v` (and all incident edges) from a simple graph `G`. -/
def deleteVertex (G : SimpleGraph V) (v : V) : SimpleGraph {w : V // w ≠ v} :=
  G.induce {w : V | w ≠ v}
/-- Definitional unfolding of `deleteVertex`. -/
theorem deleteVertex_def (G : SimpleGraph V) (v : V) :
    deleteVertex G v = G.induce {w : V | w ≠ v} := by rfl
/-- Adjacency in `deleteVertex G v` agrees with adjacency in `G`. -/
@[simp, grind =]
theorem deleteVertex_adj (G : SimpleGraph V) (v : V) (x y : {w : V // w ≠ v}) :
    (deleteVertex G v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl
/-- Decidable adjacency instance for `deleteVertex G v`. -/
instance instDecidableRelDeleteVertexAdj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidableRel (deleteVertex G v).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x.1 y.1) (deleteVertex_adj G v x y).symm

/-- Delete a single edge `e` from a simple graph `G`. -/
def deleteEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V := G.deleteEdges {e}
/-- Definitional unfolding of `deleteEdge`. -/
theorem deleteEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    deleteEdge G e = G.deleteEdges {e} := by rfl
/-- Adjacency in `deleteEdge G e` holds iff `x` and `y` are adjacent in `G` and `s(x, y) ≠ e`. -/
@[simp, grind =]
theorem deleteEdge_adj (G : SimpleGraph V) (e : Sym2 V) (x y : V) :
    (deleteEdge G e).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ e := SimpleGraph.deleteEdges_adj
/-- Decidable adjacency instance for `deleteEdge G e`. -/
instance instDecidableRelDeleteEdgeAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : DecidableRel (deleteEdge G e).Adj :=
  fun x y ↦ decidable_of_iff (G.Adj x y ∧ s(x, y) ≠ e) (deleteEdge_adj G e x y).symm

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Classic Left legality (`d:Cl:BaseRules`): `v` is non-isolated and neighbors have degree
`≥ 2`. -/
def ClassicLeftLegal (v : V) : Prop := ¬ G.IsIsolated v ∧ ∀ w : V, G.Adj v w → 2 ≤ G.degree w
/-- Characterization of `ClassicLeftLegal`. -/
theorem classicLeftLegal_iff (v : V) :
    ClassicLeftLegal G v ↔ ¬ G.IsIsolated v ∧ ∀ w : V, G.Adj v w → 2 ≤ G.degree w := Iff.rfl

/-- Classic Right legality (`d:Cl:BaseRules`): `e` is an edge whose endpoints have degree `≥ 2`. -/
def ClassicRightLegal (e : Sym2 V) : Prop := e ∈ G.edgeSet ∧ ∀ a ∈ e, 2 ≤ G.degree a
/-- Characterization of `ClassicRightLegal`. -/
theorem classicRightLegal_iff (e : Sym2 V) :
    ClassicRightLegal G e ↔ e ∈ G.edgeSet ∧ ∀ a ∈ e, 2 ≤ G.degree a := Iff.rfl
/-- Characterization of `ClassicRightLegal` on `s(a, b)`. -/
@[simp, grind =]
theorem classicRightLegal_mk_iff (a b : V) :
    ClassicRightLegal G s(a, b) ↔ G.Adj a b ∧ 2 ≤ G.degree a ∧ 2 ≤ G.degree b := by
  rw [classicRightLegal_iff, SimpleGraph.mem_edgeSet]
  refine and_congr Iff.rfl ⟨fun h ↦ ⟨h a (by simp), h b (by simp)⟩, fun ⟨ha, hb⟩ x hx ↦ ?_⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- Forbidden Leaf Left legality (`d:FL:FLRules`): `v` and all its neighbors have degree `≥ 2`. -/
def ForbiddenLeafLeftLegal (v : V) : Prop := 2 ≤ G.degree v ∧ ∀ w : V, G.Adj v w → 2 ≤ G.degree w
/-- Characterization of `ForbiddenLeafLeftLegal`. -/
theorem forbiddenLeafLeftLegal_iff (v : V) :
    ForbiddenLeafLeftLegal G v ↔ 2 ≤ G.degree v ∧ ∀ w : V, G.Adj v w → 2 ≤ G.degree w := Iff.rfl
/-- Forbidden Leaf Right legality (`d:FL:FLRules`) coincides with Classic Right legality. -/
def ForbiddenLeafRightLegal (e : Sym2 V) : Prop := ClassicRightLegal G e
/-- Characterization of `ForbiddenLeafRightLegal`. -/
@[simp, grind =]
theorem forbiddenLeafRightLegal_iff (e : Sym2 V) :
    ForbiddenLeafRightLegal G e ↔ ClassicRightLegal G e := Iff.rfl

/-- Mutual Failures Left legality (`d:MF:MFRules`). -/
def MutualFailuresLeftLegal (v : V) : Prop := (∃ e, ClassicRightLegal G e) ∧ ClassicLeftLegal G v
/-- Characterization of `MutualFailuresLeftLegal`. -/
theorem mutualFailuresLeftLegal_iff (v : V) :
    MutualFailuresLeftLegal G v ↔ (∃ e, ClassicRightLegal G e) ∧ ClassicLeftLegal G v := Iff.rfl

/-- Mutual Failures Right legality (`d:MF:MFRules`). -/
def MutualFailuresRightLegal (e : Sym2 V) : Prop :=
  (∃ v, ClassicLeftLegal G v) ∧ ClassicRightLegal G e
/-- Characterization of `MutualFailuresRightLegal`. -/
theorem mutualFailuresRightLegal_iff (e : Sym2 V) :
    MutualFailuresRightLegal G e ↔ (∃ v, ClassicLeftLegal G v) ∧ ClassicRightLegal G e := Iff.rfl

variable {G}

/-- Every Forbidden Leaf Left move is also Classic-legal for Left. -/
theorem ForbiddenLeafLeftLegal.classicLeftLegal {v : V}
    (h : ForbiddenLeafLeftLegal G v) : ClassicLeftLegal G v := by
  refine (classicLeftLegal_iff G v).mpr ⟨?_, h.2⟩
  rw [← SimpleGraph.degree_pos]; exact Nat.lt_of_lt_of_le (by decide) h.1

private theorem exists_adj_ne_of_two_le_degree {a b : V} (hdeg : 2 ≤ G.degree a) :
    ∃ x : V, G.Adj a x ∧ x ≠ b := by
  classical
  have hle := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := b)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a).erase b).card)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx; exact ⟨x, hx.2, hx.1⟩

private theorem two_le_degree_of_adj_ne {a b x : V} (hab : G.Adj a b) (hax : G.Adj a x)
    (hxb : x ≠ b) : 2 ≤ G.degree a := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hxb.symm]
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hab, hax]

/-- On a graph without isolated vertices, `ClassicLeftLegal G v` holds iff `deleteVertex G v` has
no isolated vertices. -/
theorem classicLeftLegal_iff_no_isolated (hiso : ∀ u : V, ¬ G.IsIsolated u) (v : V) :
    ClassicLeftLegal G v ↔ ∀ w : {u : V // u ≠ v}, ¬ (deleteVertex G v).IsIsolated w := by
  refine ⟨fun hL ⟨u, huv⟩ ↦ ?_, fun h ↦ ⟨hiso v, fun w hvw ↦ ?_⟩⟩
  · by_cases hvu : G.Adj v u
    · obtain ⟨x, hux, hxv⟩ := exists_adj_ne_of_two_le_degree (hL.2 u hvu)
      exact fun h' ↦ h' ⟨x, hxv⟩ ((deleteVertex_adj G v ⟨u, huv⟩ ⟨x, hxv⟩).mpr hux)
    · obtain ⟨x, hux⟩ := not_forall_not.mp (hiso u)
      have hxv : x ≠ v := fun heq ↦ hvu (heq ▸ hux.symm)
      exact fun h' ↦ h' ⟨x, hxv⟩ ((deleteVertex_adj G v ⟨u, huv⟩ ⟨x, hxv⟩).mpr hux)
  · obtain ⟨⟨x, hxv⟩, hwx⟩ := not_forall_not.mp (h ⟨w, hvw.ne.symm⟩)
    exact two_le_degree_of_adj_ne hvw.symm ((deleteVertex_adj G v _ _).mp hwx) hxv

private theorem not_isolated_deleteEdge_of_two_le {a b : V} (ha : 2 ≤ G.degree a) :
    ¬ (deleteEdge G s(a, b)).IsIsolated a := by
  obtain ⟨x, hax, hxb⟩ := exists_adj_ne_of_two_le_degree ha
  refine fun h ↦ h x ((deleteEdge_adj G s(a, b) a x).mpr ⟨hax, fun heq ↦ ?_⟩)
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h2⟩ <;> [exact hxb rfl; exact hax.ne h2.symm]

/-- On a graph without isolated vertices, `ClassicRightLegal G e` holds iff `e ∈ G.edgeSet` and
`deleteEdge G e` has no isolated vertices. -/
theorem classicRightLegal_iff_no_isolated (hiso : ∀ u : V, ¬ G.IsIsolated u) (e : Sym2 V) :
    ClassicRightLegal G e ↔ e ∈ G.edgeSet ∧ ∀ w : V, ¬ (deleteEdge G e).IsIsolated w := by
  induction e with | h a b =>
  rw [classicRightLegal_mk_iff, SimpleGraph.mem_edgeSet]
  refine ⟨fun ⟨hab, ha, hb⟩ ↦ ⟨hab, fun w ↦ ?_⟩, fun ⟨hab, h⟩ ↦ ⟨hab, ?_, ?_⟩⟩
  · by_cases hwa : w = a
    · subst hwa; exact not_isolated_deleteEdge_of_two_le ha
    · by_cases hwb : w = b
      · subst hwb; rw [Sym2.eq_swap]; exact not_isolated_deleteEdge_of_two_le hb
      · obtain ⟨x, hwx⟩ := not_forall_not.mp (hiso w)
        refine fun h' ↦ h' x ((deleteEdge_adj G s(a, b) w x).mpr ⟨hwx, fun heq ↦ ?_⟩)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact hwa h1; exact hwb h2]
  · obtain ⟨x, hax⟩ := not_forall_not.mp (h a); rw [deleteEdge_adj] at hax
    exact two_le_degree_of_adj_ne hab hax.1 (fun hxb ↦ hax.2 (by rw [hxb]))
  · obtain ⟨x, hbx⟩ := not_forall_not.mp (h b); rw [deleteEdge_adj] at hbx
    exact two_le_degree_of_adj_ne hab.symm hbx.1 (fun hxa ↦ hbx.2 (by rw [hxa, Sym2.eq_swap]))

/-- **Left Bias (`p:Cl:LeftBias`).** A Classic-legal Right move implies a Classic-legal
Left move. -/
theorem exists_classicLeftLegal_of_classicRightLegal {e : Sym2 V}
    (he : ClassicRightLegal G e) : ∃ v : V, ClassicLeftLegal G v := by
  induction e with | h a b =>
  rw [classicRightLegal_mk_iff] at he
  by_cases h : ∀ w : V, G.Adj a w → 2 ≤ G.degree w
  · exact ⟨a, fun hiso ↦ hiso b he.1, h⟩
  · push Not at h; obtain ⟨w, haw, hw⟩ := h
    refine ⟨w, fun hiso ↦ hiso a haw.symm, fun u hwu ↦ ?_⟩
    by_cases hua : u = a
    · exact hua ▸ he.2.1
    · exfalso; exact Nat.not_le.mpr hw (two_le_degree_of_adj_ne haw.symm hwu hua)

/-- In any graph, `MutualFailuresRightLegal G e` is equivalent to `ClassicRightLegal G e`. -/
@[simp, grind =]
theorem mutualFailuresRightLegal_iff_classicRightLegal (e : Sym2 V) :
    MutualFailuresRightLegal G e ↔ ClassicRightLegal G e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨exists_classicLeftLegal_of_classicRightLegal h, h⟩⟩

/-- Every Forbidden Leaf Left move guarantees a Forbidden Leaf Right move (`p:FL:RightBias`). -/
theorem exists_forbiddenLeafRightLegal_of_forbiddenLeafLeftLegal {v : V}
    (hv : ForbiddenLeafLeftLegal G v) : ∃ e : Sym2 V, ForbiddenLeafRightLegal G e := by
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.lt_of_lt_of_le (by decide) hv.1)
  exact ⟨s(v, w), (classicRightLegal_mk_iff G v w).mpr ⟨hvw, hv.1, hv.2 w hvw⟩⟩

end MovesAndLegality

/-! ### 2. Well-founded pre-game and game constructors -/

section Constructors

private structure FinGraph : Type (u + 1) where
  V : Type u
  fintypeV : Fintype V
  decEqV : DecidableEq V
  G : SimpleGraph V
  decAdj : DecidableRel G.Adj

private noncomputable def FinGraph.measure : FinGraph.{u} → ℕ
  | ⟨V, _, _, G, _⟩ => Fintype.card V + G.edgeFinset.card

private noncomputable def componentFinGraph {W : Type u} [Finite W] {H : SimpleGraph W}
    (C : H.ConnectedComponent) : FinGraph.{u} :=
  let _ := Fintype.ofFinite (↥C); let _ := Classical.decEq (↥C)
  let _ := Classical.decRel C.toSimpleGraph.Adj
  ⟨↥C, inferInstance, inferInstance, C.toSimpleGraph, inferInstance⟩

private theorem measure_deleteVertex_lt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card {w : V // w ≠ v} + (deleteVertex G v).edgeFinset.card <
      Fintype.card V + G.edgeFinset.card := by
  have hV := Fintype.card_subtype_lt (p := fun w ↦ w ≠ v) (x := v) (fun h ↦ h rfl)
  have hE : (deleteVertex G v).edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_le_of_injective
      (SimpleGraph.Embedding.induce {w : V | w ≠ v}).mapEdgeSet
      (SimpleGraph.Embedding.mapEdgeSet _).injective
  omega

private theorem measure_deleteEdge_lt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Fintype.card V + (deleteEdge G e).edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
  have hE : (deleteEdge G e).edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff] at hx
      exact SimpleGraph.mem_edgeFinset.mpr hx.1
    · have hm := hsub (SimpleGraph.mem_edgeFinset.mpr he)
      simp [SimpleGraph.mem_edgeFinset, deleteEdge_def, SimpleGraph.edgeSet_deleteEdges] at hm
  omega

private theorem measure_componentFinGraph_le {W : Type u} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (C : H.ConnectedComponent) :
    (componentFinGraph C).measure ≤ Fintype.card W + H.edgeFinset.card := by
  dsimp [componentFinGraph, FinGraph.measure]
  let _ := Fintype.ofFinite (↥C); let _ := Classical.decEq (↥C)
  let _ := Classical.decRel C.toSimpleGraph.Adj
  refine Nat.add_le_add (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
  exact Fintype.card_le_of_injective C.toSimpleGraph_hom.mapEdgeSet
    (SimpleGraph.Hom.mapEdgeSet.injective _ Subtype.val_injective)

private noncomputable def pgameFinSum : ∀ {n : ℕ}, (Fin n → PGame.{u}) → PGame.{u}
  | 0, _ => 0 | _ + 1, f => pgameFinSum (f ∘ Fin.castSucc) + f (Fin.last _)

private theorem mk_pgameFinSum {n : ℕ} (f : Fin n → PGame.{u}) :
    Game.mk (pgameFinSum f) = ∑ i : Fin n, Game.mk (f i) := by
  induction n with
  | zero => simp [pgameFinSum]
  | succ k ih => rw [pgameFinSum, Game.mk_add, ih, Fin.sum_univ_castSucc]; rfl

private theorem isShort_pgameFinSum {n : ℕ} {f : Fin n → PGame.{u}}
    (hf : ∀ i, PGame.IsShort (f i)) : PGame.IsShort (pgameFinSum f) := by
  induction n with
  | zero => exact PGame.instIsShortZero
  | succ k ih => exact @PGame.instIsShortAdd _ _ (ih fun i ↦ hf i.castSucc) (hf (Fin.last k))

/-- Finite disjunctive sum of a family of pre-games indexed by a finite type `α`. -/
noncomputable def pgameSum {α : Type*} [Finite α] (f : α → PGame.{u}) : PGame.{u} :=
  let h := Finite.exists_equiv_fin α
  pgameFinSum (fun i ↦ f ((Classical.choice h.choose_spec).symm i))
/-- Quotient projection of `pgameSum f` equals the group sum in `Game.{u}`. -/
theorem mk_pgameSum {α : Type*} [Fintype α] (f : α → PGame.{u}) :
    Game.mk (pgameSum f) = ∑ a : α, Game.mk (f a) := by
  rw [pgameSum, mk_pgameFinSum]
  exact Fintype.sum_equiv (Classical.choice (Finite.exists_equiv_fin α).choose_spec).symm _ _
    fun _ ↦ rfl
/-- `pgameSum f` is short whenever every summand `f a` is short. -/
theorem isShort_pgameSum {α : Type*} [Finite α] {f : α → PGame.{u}}
    (hf : ∀ a, PGame.IsShort (f a)) : PGame.IsShort (pgameSum f) := by
  rw [pgameSum]; exact isShort_pgameFinSum fun _ ↦ hf _
/-- `pgameSum` respects `PGame.Equiv` along any equivalence of index types. -/
theorem pgameSum_equiv_of_equiv {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    {f : α → PGame.{u}} {g : β → PGame.{u}} (hfg : ∀ a, (f a).Equiv (g (e a))) :
    (pgameSum f).Equiv (pgameSum g) := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [← Game.mk_eq_mk, mk_pgameSum, mk_pgameSum]
  exact Fintype.sum_equiv e _ _ fun a ↦ Game.mk_eq_mk.mpr (hfg a)

private structure DeletionRule : Type (u + 1) where
  leftLegal : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], V → Prop
  rightLegal : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Sym2 V → Prop
  edge_of_rightLegal : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V}, rightLegal G e → e ∈ G.edgeSet
  isoL : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (v : V₁), leftLegal G₂ (e v) ↔ leftLegal G₁ v
  isoR : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (ed : Sym2 V₁), rightLegal G₂ (ed.map e) ↔ rightLegal G₁ ed
  split : Bool

private noncomputable def rulePGameStep (rule : DeletionRule.{u}) :
    ∀ (s : FinGraph.{u}), (∀ t : FinGraph.{u}, t.measure < s.measure → PGame.{u}) → PGame.{u}
  | ⟨V, _, _, G, _⟩, rec =>
    let post {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (hm : Fintype.card W + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card) :
        PGame.{u} :=
      if rule.split then
        have : Finite H.ConnectedComponent := Quot.finite _
        pgameSum fun C : H.ConnectedComponent ↦
          rec (componentFinGraph C) (Nat.lt_of_le_of_lt (measure_componentFinGraph_le H C) hm)
      else rec ⟨W, inferInstance, inferInstance, H, inferInstance⟩ hm
    PGame.mk {v : V // rule.leftLegal G v} {e : Sym2 V // rule.rightLegal G e}
      (fun v ↦ post (deleteVertex G v.1) (measure_deleteVertex_lt G v.1))
      (fun e ↦ post (deleteEdge G e.1) (measure_deleteEdge_lt G (rule.edge_of_rightLegal e.2)))

private noncomputable def rulePGameFix (rule : DeletionRule.{u}) : FinGraph.{u} → PGame.{u} :=
  WellFounded.fix (InvImage.wf FinGraph.measure Nat.lt_wfRel.wf) (rulePGameStep rule)

private noncomputable def rulePGame (rule : DeletionRule.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : PGame.{u} :=
  rulePGameFix rule ⟨V, inferInstance, inferInstance, G, inferInstance⟩

private theorem rulePGameFix_eq (rule : DeletionRule.{u}) (s : FinGraph.{u}) :
    rulePGameFix rule s =
      PGame.mk {v : s.V // @rule.leftLegal s.V s.fintypeV s.G s.decAdj v}
        {e : Sym2 s.V // @rule.rightLegal s.V s.fintypeV s.G s.decAdj e}
        (fun v ↦ let _ := s.fintypeV; let _ := s.decEqV; let _ := s.decAdj
          if rule.split then pgameSum fun C : (deleteVertex s.G v.1).ConnectedComponent ↦
            rulePGameFix rule (componentFinGraph C)
          else rulePGameFix rule
            ⟨_, inferInstance, inferInstance, deleteVertex s.G v.1, inferInstance⟩)
        (fun e ↦ let _ := s.fintypeV; let _ := s.decEqV; let _ := s.decAdj
          if rule.split then pgameSum fun C : (deleteEdge s.G e.1).ConnectedComponent ↦
            rulePGameFix rule (componentFinGraph C)
          else rulePGameFix rule
            ⟨_, inferInstance, inferInstance, deleteEdge s.G e.1, inferInstance⟩) := by
  rcases s with ⟨V, _fV, _dV, G, _dG⟩; rw [rulePGameFix, WellFounded.fix_eq, rulePGameStep]

private theorem rulePGame_eq_false (rule : DeletionRule.{u}) (hsplit : rule.split = false)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    rulePGame rule G = PGame.mk {v : V // rule.leftLegal G v} {e : Sym2 V // rule.rightLegal G e}
      (fun v ↦ rulePGame rule (deleteVertex G v.1))
      (fun e ↦ rulePGame rule (deleteEdge G e.1)) := by
  rw [rulePGame, rulePGameFix_eq, hsplit]; rfl

private theorem rulePGame_eq_true (rule : DeletionRule.{u}) (hsplit : rule.split = true)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    rulePGame rule G = PGame.mk {v : V // rule.leftLegal G v} {e : Sym2 V // rule.rightLegal G e}
      (fun v ↦ pgameSum fun C : (deleteVertex G v.1).ConnectedComponent ↦
        rulePGameFix rule (componentFinGraph C))
      (fun e ↦ pgameSum fun C : (deleteEdge G e.1).ConnectedComponent ↦
        rulePGameFix rule (componentFinGraph C)) := by
  rw [rulePGame, rulePGameFix_eq, hsplit]; rfl

private theorem isShort_rulePGameFix (rule : DeletionRule.{u}) (s : FinGraph.{u}) :
    PGame.IsShort (rulePGameFix rule s) := by
  suffices h : ∀ n : ℕ, ∀ t : FinGraph.{u}, t.measure = n → PGame.IsShort (rulePGameFix rule t) from
    h _ s rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    rintro ⟨W, fW, dW, H, dH⟩ hk; subst hk; rw [rulePGameFix_eq, PGame.isShort_mk_iff]
    cases hsplit : rule.split <;> dsimp
    · exact ⟨inferInstance, inferInstance, fun v ↦ ih _ (measure_deleteVertex_lt H v.1) _ rfl,
        fun e ↦ ih _ (measure_deleteEdge_lt H (rule.edge_of_rightLegal e.2)) _ rfl⟩
    · exact ⟨inferInstance, inferInstance,
        fun v ↦ isShort_pgameSum fun C ↦ ih _ (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C)
          (measure_deleteVertex_lt H v.1)) _ rfl,
        fun e ↦ isShort_pgameSum fun C ↦ ih _ (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C)
          (measure_deleteEdge_lt H (rule.edge_of_rightLegal e.2))) _ rfl⟩

section IsoHelpers
variable {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private def deleteVertexIso (e : G₁ ≃g G₂) (v : V₁) :
    deleteVertex G₁ v ≃g deleteVertex G₂ (e v) where
  toFun w := ⟨e w.1, fun h ↦ w.2 (e.injective h)⟩
  invFun w := ⟨e.symm w.1, fun h ↦ w.2 (by simpa using congrArg e h)⟩
  left_inv w := Subtype.ext (e.symm_apply_apply w.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := by simp [e.map_adj_iff]

private def deleteEdgeSymmIso (e : G₁ ≃g G₂) (ed : Sym2 V₂) :
    deleteEdge G₁ (ed.map e.symm) ≃g deleteEdge G₂ ed where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    simp only [RelIso.coe_fn_toEquiv, deleteEdge_adj, e.map_adj_iff]
    refine and_congr Iff.rfl (not_congr ?_)
    have h : s(u, v) = (s(e u, e v)).map e.symm := by simp [Sym2.map_mk]
    rw [h, (Sym2.map.injective e.symm.injective).eq_iff]

private def componentIso (e : G₁ ≃g G₂) (C : G₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (e.connectedComponentEquiv C).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp e C
  map_rel_iff' {_ _} := by
    simp [ConnectedComponent.toSimpleGraph, ConnectedComponent.isoEquivSupp, e.map_adj_iff]

variable [Fintype V₁] [DecidableRel G₁.Adj] [Fintype V₂] [DecidableRel G₂.Adj]

private theorem iso_forall_adj_two_le (e : G₁ ≃g G₂) (v : V₁) :
    (∀ w : V₂, G₂.Adj (e v) w → 2 ≤ G₂.degree w) ↔
      (∀ w : V₁, G₁.Adj v w → 2 ≤ G₁.degree w) := by
  refine ⟨fun h w hw ↦ by simpa only [e.degree_eq] using h (e w) (e.map_adj_iff.mpr hw), ?_⟩
  intro h w hw; rw [← e.apply_symm_apply w, e.degree_eq]
  exact h (e.symm w) (e.map_adj_iff.mp (by simpa using hw))

private theorem iso_classicLeftLegal_iff (e : G₁ ≃g G₂) (v : V₁) :
    ClassicLeftLegal G₂ (e v) ↔ ClassicLeftLegal G₁ v := by
  rw [classicLeftLegal_iff, classicLeftLegal_iff, ← SimpleGraph.degree_eq_zero,
    ← SimpleGraph.degree_eq_zero, e.degree_eq]
  exact and_congr Iff.rfl (iso_forall_adj_two_le e v)

private theorem iso_classicRightLegal_iff (e : G₁ ≃g G₂) (ed : Sym2 V₁) :
    ClassicRightLegal G₂ (ed.map e) ↔ ClassicRightLegal G₁ ed := by
  rw [classicRightLegal_iff, classicRightLegal_iff, e.map_mem_edgeSet_iff]
  refine and_congr Iff.rfl ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · simpa [e.degree_eq] using h (e a) (Sym2.mem_map.mpr ⟨a, ha, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp ha; simpa [e.degree_eq] using h x hx

private theorem iso_forbiddenLeafLeftLegal_iff (e : G₁ ≃g G₂) (v : V₁) :
    ForbiddenLeafLeftLegal G₂ (e v) ↔ ForbiddenLeafLeftLegal G₁ v := by
  rw [forbiddenLeafLeftLegal_iff, forbiddenLeafLeftLegal_iff, e.degree_eq]
  exact and_congr Iff.rfl (iso_forall_adj_two_le e v)

private theorem iso_mutualFailuresLeftLegal_iff (e : G₁ ≃g G₂) (v : V₁) :
    MutualFailuresLeftLegal G₂ (e v) ↔ MutualFailuresLeftLegal G₁ v := by
  rw [mutualFailuresLeftLegal_iff, mutualFailuresLeftLegal_iff, iso_classicLeftLegal_iff e v]
  exact and_congr ⟨fun ⟨ed, hed⟩ ↦ ⟨ed.map e.symm, (iso_classicRightLegal_iff e.symm ed).mpr hed⟩,
    fun ⟨ed, hed⟩ ↦ ⟨ed.map e, (iso_classicRightLegal_iff e ed).mpr hed⟩⟩ Iff.rfl

private theorem iso_mutualFailuresRightLegal_iff (e : G₁ ≃g G₂) (ed : Sym2 V₁) :
    MutualFailuresRightLegal G₂ (ed.map e) ↔ MutualFailuresRightLegal G₁ ed := by
  simp only [mutualFailuresRightLegal_iff_classicRightLegal]; exact iso_classicRightLegal_iff e ed

end IsoHelpers

private def classicRule : DeletionRule.{u} :=
  ⟨fun G ↦ ClassicLeftLegal G, fun G ↦ ClassicRightLegal G, fun h ↦ h.1,
    iso_classicLeftLegal_iff, iso_classicRightLegal_iff, false⟩
private def forbiddenLeafRule : DeletionRule.{u} :=
  ⟨fun G ↦ ForbiddenLeafLeftLegal G, fun G ↦ ForbiddenLeafRightLegal G, fun h ↦ h.1,
    iso_forbiddenLeafLeftLegal_iff, iso_classicRightLegal_iff, false⟩
private def mutualFailuresRule : DeletionRule.{u} :=
  ⟨fun G ↦ MutualFailuresLeftLegal G, fun G ↦ MutualFailuresRightLegal G, fun h ↦ h.2.1,
    iso_mutualFailuresLeftLegal_iff, iso_mutualFailuresRightLegal_iff, true⟩

section GraphParams
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Classic Variant pre-game (`d:Cl:BaseRules`) on a finite simple graph `G`. -/
noncomputable def classicPGame : PGame.{u} := rulePGame classicRule G
/-- Recursive unfolding equation for `classicPGame G`. -/
theorem classicPGame_eq :
    classicPGame G = PGame.mk {v : V // ClassicLeftLegal G v} {e : Sym2 V // ClassicRightLegal G e}
      (fun v ↦ classicPGame (deleteVertex G v.1)) (fun e ↦ classicPGame (deleteEdge G e.1)) :=
  rulePGame_eq_false classicRule rfl G
/-- The Classic Variant game position (`d:Cl:BaseRules`) in `Game.{u}`. -/
noncomputable def classicGame : Game.{u} := Game.mk (classicPGame G)
/-- Definitional unfolding of `classicGame`. -/
theorem classicGame_def : classicGame G = Game.mk (classicPGame G) := by rfl
/-- Every Classic Variant pre-game `classicPGame G` is short. -/
theorem isShort_classicPGame : PGame.IsShort (classicPGame G) := isShort_rulePGameFix classicRule _

/-- The Forbidden Leaf Variant pre-game (`d:FL:FLRules`) on a finite simple graph `G`. -/
noncomputable def forbiddenLeafPGame : PGame.{u} := rulePGame forbiddenLeafRule G
/-- Recursive unfolding equation for `forbiddenLeafPGame G`. -/
theorem forbiddenLeafPGame_eq :
    forbiddenLeafPGame G = PGame.mk {v : V // ForbiddenLeafLeftLegal G v}
      {e : Sym2 V // ForbiddenLeafRightLegal G e}
      (fun v ↦ forbiddenLeafPGame (deleteVertex G v.1))
      (fun e ↦ forbiddenLeafPGame (deleteEdge G e.1)) :=
  rulePGame_eq_false forbiddenLeafRule rfl G
/-- The Forbidden Leaf Variant game position (`d:FL:FLRules`) in `Game.{u}`. -/
noncomputable def forbiddenLeafGame : Game.{u} := Game.mk (forbiddenLeafPGame G)
/-- Definitional unfolding of `forbiddenLeafGame`. -/
theorem forbiddenLeafGame_def : forbiddenLeafGame G = Game.mk (forbiddenLeafPGame G) := by rfl
/-- Every Forbidden Leaf Variant pre-game `forbiddenLeafPGame G` is short. -/
theorem isShort_forbiddenLeafPGame : PGame.IsShort (forbiddenLeafPGame G) :=
  isShort_rulePGameFix forbiddenLeafRule _

/-- The Mutual Failures Variant pre-game (`d:MF:MFRules`) on a single finite graph `G`. -/
noncomputable def mutualFailuresConnectedPGame : PGame.{u} := rulePGame mutualFailuresRule G
/-- Pre-game associated to a single connected component `C` in the Mutual Failures Variant. -/
noncomputable def componentMutualFailuresPGame {W : Type u} [Finite W] {H : SimpleGraph W}
    (C : H.ConnectedComponent) : PGame.{u} :=
  rulePGameFix mutualFailuresRule (componentFinGraph C)
/-- Recursive unfolding equation for `mutualFailuresConnectedPGame G`. -/
theorem mutualFailuresConnectedPGame_eq :
    mutualFailuresConnectedPGame G = PGame.mk {v : V // MutualFailuresLeftLegal G v}
      {e : Sym2 V // MutualFailuresRightLegal G e}
      (fun v ↦ pgameSum fun C : (deleteVertex G v.1).ConnectedComponent ↦
        componentMutualFailuresPGame C)
      (fun e ↦ pgameSum fun C : (deleteEdge G e.1).ConnectedComponent ↦
        componentMutualFailuresPGame C) :=
  rulePGame_eq_true mutualFailuresRule rfl G
/-- In `mutualFailuresConnectedPGame G`, Left has a legal move iff Right has a legal move. -/
theorem mutualFailuresPGame_leftMoves_nonempty_iff_rightMoves :
    Nonempty (mutualFailuresConnectedPGame G).LeftMoves ↔
      Nonempty (mutualFailuresConnectedPGame G).RightMoves := by
  rw [mutualFailuresConnectedPGame_eq]; simp only [PGame.leftMoves_mk, PGame.rightMoves_mk]
  exact ⟨fun ⟨⟨v, he, hv⟩⟩ ↦ ⟨⟨he.choose, ⟨v, hv⟩, he.choose_spec⟩⟩,
    fun ⟨⟨e, hv, he⟩⟩ ↦ ⟨⟨hv.choose, ⟨e, he⟩, hv.choose_spec⟩⟩⟩
/-- Every Mutual Failures component pre-game `mutualFailuresConnectedPGame G` is short. -/
theorem isShort_mutualFailuresConnectedPGame : PGame.IsShort (mutualFailuresConnectedPGame G) :=
  isShort_rulePGameFix mutualFailuresRule _

end GraphParams

section MutualGameDefs
variable {V : Type u} [Finite V] (G : SimpleGraph V)

/-- Disjunctive sum of `mutualFailuresConnectedPGame` across all connected components of `G`. -/
noncomputable def mutualFailuresPGame : PGame.{u} :=
  pgameSum fun C : G.ConnectedComponent ↦ componentMutualFailuresPGame C
/-- Definitional unfolding of `mutualFailuresPGame`. -/
theorem mutualFailuresPGame_def :
    mutualFailuresPGame G =
      pgameSum fun C : G.ConnectedComponent ↦ componentMutualFailuresPGame C := by rfl
/-- The Mutual Failures Variant game position (`d:MF:MFRules`) in `Game.{u}`. -/
noncomputable def mutualFailuresGame : Game.{u} := Game.mk (mutualFailuresPGame G)
/-- Definitional unfolding of `mutualFailuresGame`. -/
theorem mutualFailuresGame_def : mutualFailuresGame G = Game.mk (mutualFailuresPGame G) := by rfl
/-- Every Mutual Failures pre-game `mutualFailuresPGame G` is short. -/
theorem isShort_mutualFailuresPGame : PGame.IsShort (mutualFailuresPGame G) := by
  rw [mutualFailuresPGame_def]
  exact isShort_pgameSum fun C ↦ isShort_rulePGameFix mutualFailuresRule (componentFinGraph C)

end MutualGameDefs

end Constructors

/-! ### 3. Graph-isomorphism invariance and disjoint-sum decomposition -/

section IsoAndSum

private theorem rulePGameFix_equiv_of_iso (rule : DeletionRule.{u}) :
    ∀ s₁ s₂ : FinGraph.{u}, (s₁.G ≃g s₂.G) →
      (rulePGameFix rule s₁).Equiv (rulePGameFix rule s₂) := by
  suffices h : ∀ n : ℕ, ∀ t₁ t₂ : FinGraph.{u}, t₁.measure = n → (t₁.G ≃g t₂.G) →
      (rulePGameFix rule t₁).Equiv (rulePGameFix rule t₂) from fun s₁ s₂ e ↦ h _ s₁ s₂ rfl e
  intro n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro s₁ s₂ hk φ; subst hk
    have hle : ∀ a b : FinGraph.{u}, a.measure = s₁.measure → (a.G ≃g b.G) →
        rulePGameFix rule a ≤ rulePGameFix rule b := by
      rintro ⟨A, fA, dA, GA, dGA⟩ ⟨B, fB, dB, GB, dGB⟩ hm ψ
      rw [rulePGameFix_eq, rulePGameFix_eq, PGame.le_iff_forall_lf]
      simp only [PGame.leftMoves_mk, PGame.rightMoves_mk, PGame.moveLeft_mk, PGame.moveRight_mk]
      cases hsplit : rule.split <;> dsimp
      · refine ⟨fun v ↦ PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
            (i := ⟨ψ v.1, (rule.isoL ψ v.1).mpr v.2⟩)
            (ih _ (Nat.lt_of_lt_of_eq (measure_deleteVertex_lt GA v.1) hm) _ _ rfl
              (deleteVertexIso ψ v.1)).le,
          fun ed ↦ ?_⟩
        have hed' := (rule.isoR ψ.symm ed.1).mpr ed.2
        exact PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _) (j := ⟨ed.1.map ψ.symm, hed'⟩)
          (ih _ (Nat.lt_of_lt_of_eq (measure_deleteEdge_lt GA (rule.edge_of_rightLegal hed')) hm)
            _ _ rfl (deleteEdgeSymmIso ψ ed.1)).le
      · refine ⟨fun v ↦ PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
            (i := ⟨ψ v.1, (rule.isoL ψ v.1).mpr v.2⟩) ?_, fun ed ↦ ?_⟩
        · let ψv := deleteVertexIso ψ v.1
          rw [PGame.moveLeft_mk]
          exact (pgameSum_equiv_of_equiv ψv.connectedComponentEquiv fun C ↦
            ih _ (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C)
              (measure_deleteVertex_lt GA v.1)) hm) _
              (componentFinGraph (ψv.connectedComponentEquiv C)) rfl (componentIso ψv C)).le
        · have hed' := (rule.isoR ψ.symm ed.1).mpr ed.2
          let ψe := deleteEdgeSymmIso ψ ed.1
          refine PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _)
            (j := ⟨ed.1.map ψ.symm, hed'⟩) ?_
          rw [PGame.moveRight_mk]
          exact (pgameSum_equiv_of_equiv ψe.connectedComponentEquiv fun C ↦
            ih _ (Nat.lt_of_lt_of_eq (Nat.lt_of_le_of_lt (measure_componentFinGraph_le _ C)
              (measure_deleteEdge_lt GA (rule.edge_of_rightLegal hed'))) hm) _
              (componentFinGraph (ψe.connectedComponentEquiv C)) rfl (componentIso ψe C)).le
    exact ⟨hle s₁ s₂ rfl φ, hle s₂ s₁ (by
      rcases s₁ with ⟨V₁, _, _, G₁, _⟩; rcases s₂ with ⟨V₂, _, _, G₂, _⟩
      dsimp [FinGraph.measure] at φ ⊢; rw [φ.symm.card_eq, φ.symm.card_edgeFinset_eq]) φ.symm⟩

/-- Graph isomorphism invariance for `classicGame`. -/
theorem classicGame_congr {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [Fintype V₂] [DecidableEq V₂]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    classicGame G₁ = classicGame G₂ :=
  Game.mk_eq_mk.mpr (rulePGameFix_equiv_of_iso classicRule _ _ e)

/-- Graph isomorphism invariance for `forbiddenLeafGame`. -/
theorem forbiddenLeafGame_congr {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] [Fintype V₂] [DecidableEq V₂]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    forbiddenLeafGame G₁ = forbiddenLeafGame G₂ :=
  Game.mk_eq_mk.mpr (rulePGameFix_equiv_of_iso forbiddenLeafRule _ _ e)

/-- Graph isomorphism invariance for `mutualFailuresGame`. -/
theorem mutualFailuresGame_congr {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    mutualFailuresGame G₁ = mutualFailuresGame G₂ := by
  rw [mutualFailuresGame_def, mutualFailuresGame_def, mutualFailuresPGame_def,
    mutualFailuresPGame_def, Game.mk_eq_mk]
  exact pgameSum_equiv_of_equiv e.connectedComponentEquiv fun C ↦
    rulePGameFix_equiv_of_iso mutualFailuresRule (componentFinGraph C) _ (componentIso e C)

/-- On any connected finite graph `G`, `mutualFailuresGame G` equals `Game.mk` of
`mutualFailuresConnectedPGame G`. -/
theorem mutualFailuresGame_of_connected {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    mutualFailuresGame G = Game.mk (mutualFailuresConnectedPGame G) := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  let uCC : Unique G.ConnectedComponent :=
    ⟨⟨G.connectedComponentMk hG.nonempty.some⟩,
      fun c ↦ hG.preconnected.subsingleton_connectedComponent.elim c _⟩
  rw [mutualFailuresGame_def, mutualFailuresPGame_def, mk_pgameSum, @Fintype.sum_unique _ _ _ _ uCC]
  exact Game.mk_eq_mk.mpr (rulePGameFix_equiv_of_iso mutualFailuresRule (componentFinGraph default)
    ⟨V, inferInstance, inferInstance, G, inferInstance⟩
    { toFun := fun v ↦ v.1
      invFun := fun v ↦ ⟨v, Subsingleton.elim (G.connectedComponentMk v) default⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl })

section SumHelpers
variable {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

/-- Scoped decidable adjacency instance for the disjoint sum `G₁ ⊕g G₂`. -/
scoped instance instDecidableRelSumAdj [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (G₁ ⊕g G₂).Adj := fun x y ↦ match x, y with
  | .inl u, .inl v => decidable_of_iff (G₁.Adj u v) SimpleGraph.sum_adj_inl.symm
  | .inr u, .inr v => decidable_of_iff (G₂.Adj u v) SimpleGraph.sum_adj_inr.symm
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)

private def deleteVertexSumInlIso (v : V₁) :
    deleteVertex (G₁ ⊕g G₂) (.inl v) ≃g (deleteVertex G₁ v) ⊕g G₂ where
  toFun | ⟨.inl u, h⟩ => .inl ⟨u, fun hu ↦ h (congrArg Sum.inl hu)⟩ | ⟨.inr w, _⟩ => .inr w
  invFun | .inl ⟨u, h⟩ => ⟨.inl u, fun hu ↦ h (Sum.inl.inj hu)⟩ | .inr w => ⟨.inr w, by simp⟩
  left_inv x := by rcases x with ⟨u | w, h⟩ <;> rfl
  right_inv x := by rcases x with ⟨u, h⟩ | w <;> rfl
  map_rel_iff' := by rintro ⟨u₁ | w₁, h₁⟩ ⟨u₂ | w₂, h₂⟩ <;> simp

private def deleteVertexSumInrIso (w : V₂) :
    deleteVertex (G₁ ⊕g G₂) (.inr w) ≃g G₁ ⊕g (deleteVertex G₂ w) where
  toFun | ⟨.inl u, _⟩ => .inl u | ⟨.inr u, h⟩ => .inr ⟨u, fun hu ↦ h (congrArg Sum.inr hu)⟩
  invFun | .inl u => ⟨.inl u, by simp⟩ | .inr ⟨u, h⟩ => ⟨.inr u, fun hu ↦ h (Sum.inr.inj hu)⟩
  left_inv x := by rcases x with ⟨u | u, h⟩ <;> rfl
  right_inv x := by rcases x with u | ⟨u, h⟩ <;> rfl
  map_rel_iff' := by rintro ⟨u₁ | w₁, h₁⟩ ⟨u₂ | w₂, h₂⟩ <;> simp

private def deleteEdgeSumInlIso (ed : Sym2 V₁) :
    deleteEdge (G₁ ⊕g G₂) (ed.map Sum.inl) ≃g (deleteEdge G₁ ed) ⊕g G₂ where
  toEquiv := Equiv.refl _
  map_rel_iff' := by induction ed with | h a b => rintro (u | u) (v | v) <;> simp [Sym2.map_mk]

private def deleteEdgeSumInrIso (ed : Sym2 V₂) :
    deleteEdge (G₁ ⊕g G₂) (ed.map Sum.inr) ≃g G₁ ⊕g (deleteEdge G₂ ed) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by induction ed with | h a b => rintro (u | u) (v | v) <;> simp [Sym2.map_mk]

private theorem reachable_sum_inl_iff {u v : V₁} :
    (G₁ ⊕g G₂).Reachable (.inl u) (.inl v) ↔ G₁.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.map SimpleGraph.Embedding.sumInl.toHom⟩
  have aux : ∀ {x y : V₁ ⊕ V₂}, (G₁ ⊕g G₂).Walk x y →
      ∀ u', x = .inl u' → ∀ v', y = .inl v' → G₁.Reachable u' v' := by
    intro x y p; induction p with
    | nil => rintro u' rfl v' hv; cases hv; exact Reachable.rfl
    | @cons x z y hxz _ ih =>
      rintro u' rfl v' hv; cases z with
      | inl z' => exact (SimpleGraph.sum_adj_inl.mp hxz).reachable.trans (ih z' rfl v' hv)
      | inr w' => simp at hxz
  exact aux p u rfl v rfl

private theorem reachable_sum_inr_iff {u v : V₂} :
    (G₁ ⊕g G₂).Reachable (.inr u) (.inr v) ↔ G₂.Reachable u v := by
  rw [← (SimpleGraph.Iso.sumComm (G := G₁) (H := G₂)).reachable_iff]
  exact reachable_sum_inl_iff G₂ G₁

private noncomputable def connectedComponentSumEquiv :
    (G₁ ⊕g G₂).ConnectedComponent ≃ G₁.ConnectedComponent ⊕ G₂.ConnectedComponent where
  toFun := ConnectedComponent.lift
    (Sum.elim (fun u ↦ .inl (G₁.connectedComponentMk u))
      (fun w ↦ .inr (G₂.connectedComponentMk w)))
    (fun x y p _ ↦ by
      rcases x with u | w <;> rcases y with u' | w'
      · exact congrArg Sum.inl
          (ConnectedComponent.eq.mpr ((reachable_sum_inl_iff G₁ G₂).mp p.reachable))
      · exact absurd p.reachable (SimpleGraph.not_reachable_sum_inl_inr u w')
      · exact absurd p.reachable.symm (SimpleGraph.not_reachable_sum_inl_inr u' w)
      · exact congrArg Sum.inr
          (ConnectedComponent.eq.mpr ((reachable_sum_inr_iff G₁ G₂).mp p.reachable)))
  invFun := Sum.elim
    (ConnectedComponent.map (SimpleGraph.Embedding.sumInl (G := G₁) (H := G₂)).toHom)
    (ConnectedComponent.map (SimpleGraph.Embedding.sumInr (G := G₁) (H := G₂)).toHom)
  left_inv c := by
    induction c using ConnectedComponent.ind with | h x => rcases x with u | w <;> rfl
  right_inv := by rintro (c | c) <;> induction c using ConnectedComponent.ind <;> rfl

private def componentSumInlIso (v : V₁) :
    (G₁.connectedComponentMk v).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (.inl v)).toSimpleGraph where
  toFun u := ⟨.inl u.1,
    ConnectedComponent.eq.mpr ((reachable_sum_inl_iff G₁ G₂).mpr (ConnectedComponent.eq.mp u.2))⟩
  invFun x := match hx : x.1 with
    | .inl u => ⟨u, ConnectedComponent.eq.mpr
        ((reachable_sum_inl_iff G₁ G₂).mp (ConnectedComponent.eq.mp (hx ▸ x.2)))⟩
    | .inr w => absurd (ConnectedComponent.eq.mp (hx ▸ x.2)).symm
      (SimpleGraph.not_reachable_sum_inl_inr v w)
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨u | w, h⟩
    · rfl
    · exact absurd (ConnectedComponent.eq.mp h).symm (SimpleGraph.not_reachable_sum_inl_inr v w)
  map_rel_iff' {_ _} := Iff.rfl

private def componentSumInrIso (w : V₂) :
    (G₂.connectedComponentMk w).toSimpleGraph ≃g
      ((G₁ ⊕g G₂).connectedComponentMk (.inr w)).toSimpleGraph :=
  (componentSumInlIso G₂ G₁ w).trans
    (componentIso (SimpleGraph.Iso.sumComm (G := G₂) (H := G₁))
      ((G₂ ⊕g G₁).connectedComponentMk (.inl w)))

private theorem degree_sum_inl [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) : (G₁ ⊕g G₂).degree (.inl v) = G₁.degree v :=
  SimpleGraph.Embedding.degree_eq_of_neighborSet_subset_range (f := SimpleGraph.Embedding.sumInl)
    (fun _ hx ↦ by
      simp only [SimpleGraph.Embedding.sumInl_apply, SimpleGraph.neighborSet_sum_inl] at hx
      obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, rfl⟩)

private theorem forall_adj_sum_inl_iff [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) :
    (∀ u : V₁ ⊕ V₂, (G₁ ⊕g G₂).Adj (.inl v) u → 2 ≤ (G₁ ⊕g G₂).degree u) ↔
      (∀ u : V₁, G₁.Adj v u → 2 ≤ G₁.degree u) := by
  refine ⟨fun h u hu ↦ by simpa [degree_sum_inl] using h (.inl u) hu, ?_⟩
  rintro h (u | w) hu <;> [simpa only [degree_sum_inl] using h u hu; simp at hu]

private theorem classicLeftLegal_sum_inl [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) :
    ClassicLeftLegal (G₁ ⊕g G₂) (.inl v) ↔ ClassicLeftLegal G₁ v := by
  rw [classicLeftLegal_iff, classicLeftLegal_iff, ← SimpleGraph.degree_eq_zero,
    ← SimpleGraph.degree_eq_zero, degree_sum_inl]
  exact and_congr Iff.rfl (forall_adj_sum_inl_iff G₁ G₂ v)

private theorem classicLeftLegal_sum_inr [Fintype V₁] [Fintype V₂] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂) :
    ClassicLeftLegal (G₁ ⊕g G₂) (.inr w) ↔ ClassicLeftLegal G₂ w := by
  classical
  exact (iso_classicLeftLegal_iff (SimpleGraph.Iso.sumComm (G := G₁) (H := G₂)) (.inr w)).symm.trans
    (classicLeftLegal_sum_inl G₂ G₁ w)

private theorem forbiddenLeafLeftLegal_sum_inl [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁) :
    ForbiddenLeafLeftLegal (G₁ ⊕g G₂) (.inl v) ↔ ForbiddenLeafLeftLegal G₁ v := by
  rw [forbiddenLeafLeftLegal_iff, forbiddenLeafLeftLegal_iff, degree_sum_inl]
  exact and_congr Iff.rfl (forall_adj_sum_inl_iff G₁ G₂ v)

private theorem forbiddenLeafLeftLegal_sum_inr [Fintype V₁] [Fintype V₂] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂) :
    ForbiddenLeafLeftLegal (G₁ ⊕g G₂) (.inr w) ↔ ForbiddenLeafLeftLegal G₂ w := by
  classical
  exact (iso_forbiddenLeafLeftLegal_iff (SimpleGraph.Iso.sumComm (G := G₁) (H := G₂))
    (.inr w)).symm.trans (forbiddenLeafLeftLegal_sum_inl G₂ G₁ w)

private theorem classicRightLegal_sum_inl [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (ed : Sym2 V₁) :
    ClassicRightLegal (G₁ ⊕g G₂) (ed.map Sum.inl) ↔ ClassicRightLegal G₁ ed := by
  induction ed with | h a b =>
  simp only [Sym2.map_mk, classicRightLegal_mk_iff, SimpleGraph.sum_adj_inl, degree_sum_inl]

private theorem classicRightLegal_sum_inr [Fintype V₁] [Fintype V₂] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] (ed : Sym2 V₂) :
    ClassicRightLegal (G₁ ⊕g G₂) (ed.map Sum.inr) ↔ ClassicRightLegal G₂ ed := by
  classical
  have hmap : (ed.map Sum.inr).map (SimpleGraph.Iso.sumComm (G := G₁) (H := G₂)) =
      ed.map Sum.inl := by simp [Sym2.map_map]; rfl
  have h1 := iso_classicRightLegal_iff (SimpleGraph.Iso.sumComm (G := G₁) (H := G₂))
    (ed.map Sum.inr)
  rw [hmap] at h1; exact h1.symm.trans (classicRightLegal_sum_inl G₂ G₁ ed)

end SumHelpers

private theorem rulePGame_equiv_sum (rule : DeletionRule.{u}) (hsplit : rule.split = false)
    (hL₁ : ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂]
      [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (v : V₁),
      rule.leftLegal (G₁ ⊕g G₂) (.inl v) ↔ rule.leftLegal G₁ v)
    (hL₂ : ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂]
      [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (w : V₂),
      rule.leftLegal (G₁ ⊕g G₂) (.inr w) ↔ rule.leftLegal G₂ w)
    (hR₁ : ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂]
      [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (ed : Sym2 V₁),
      rule.rightLegal (G₁ ⊕g G₂) (ed.map Sum.inl) ↔ rule.rightLegal G₁ ed)
    (hR₂ : ∀ {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂]
      [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] (ed : Sym2 V₂),
      rule.rightLegal (G₁ ⊕g G₂) (ed.map Sum.inr) ↔ rule.rightLegal G₂ ed)
    {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    [Fintype V₂] [DecidableEq V₂] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] :
    (rulePGame rule (G₁ ⊕g G₂)).Equiv (rulePGame rule G₁ + rulePGame rule G₂) := by
  suffices h : ∀ n : ℕ, ∀ (W₁ W₂ : Type u) [Fintype W₁] [DecidableEq W₁] (H₁ : SimpleGraph W₁)
      [DecidableRel H₁.Adj] [Fintype W₂] [DecidableEq W₂] (H₂ : SimpleGraph W₂)
      [DecidableRel H₂.Adj] [DecidableRel (H₁ ⊕g H₂).Adj],
      Fintype.card W₁ + H₁.edgeFinset.card + (Fintype.card W₂ + H₂.edgeFinset.card) = n →
      (rulePGame rule (H₁ ⊕g H₂)).Equiv (rulePGame rule H₁ + rulePGame rule H₂) from
    h _ V₁ V₂ G₁ G₂ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro W₁ W₂ _ _ H₁ _ _ _ H₂ _ _ hk; subst hk
    have mvL₁ : ∀ v₁ : W₁, (rulePGame rule (deleteVertex (H₁ ⊕g H₂) (.inl v₁))).Equiv
        (rulePGame rule (deleteVertex H₁ v₁) + rulePGame rule H₂) := fun v₁ ↦
      (rulePGameFix_equiv_of_iso rule _ _ (deleteVertexSumInlIso H₁ H₂ v₁)).trans
        (ih _ (Nat.add_lt_add_right (measure_deleteVertex_lt H₁ v₁) _) _ _ (deleteVertex H₁ v₁)
          H₂ rfl)
    have mvL₂ : ∀ v₂ : W₂, (rulePGame rule (deleteVertex (H₁ ⊕g H₂) (.inr v₂))).Equiv
        (rulePGame rule H₁ + rulePGame rule (deleteVertex H₂ v₂)) := fun v₂ ↦
      (rulePGameFix_equiv_of_iso rule _ _ (deleteVertexSumInrIso H₁ H₂ v₂)).trans
        (ih _ (Nat.add_lt_add_left (measure_deleteVertex_lt H₂ v₂) _) _ _ H₁
          (deleteVertex H₂ v₂) rfl)
    have mvR₁ : ∀ {ed : Sym2 W₁}, rule.rightLegal H₁ ed →
        (rulePGame rule (deleteEdge (H₁ ⊕g H₂) (ed.map Sum.inl))).Equiv
          (rulePGame rule (deleteEdge H₁ ed) + rulePGame rule H₂) := fun {ed} hed ↦ by
      let _ := Classical.decRel (deleteEdge H₁ ed ⊕g H₂).Adj
      exact (rulePGameFix_equiv_of_iso rule _ _ (deleteEdgeSumInlIso H₁ H₂ ed)).trans
        (ih _ (Nat.add_lt_add_right (measure_deleteEdge_lt H₁ (rule.edge_of_rightLegal hed)) _)
          _ _ (deleteEdge H₁ ed) H₂ rfl)
    have mvR₂ : ∀ {ed : Sym2 W₂}, rule.rightLegal H₂ ed →
        (rulePGame rule (deleteEdge (H₁ ⊕g H₂) (ed.map Sum.inr))).Equiv
          (rulePGame rule H₁ + rulePGame rule (deleteEdge H₂ ed)) := fun {ed} hed ↦ by
      let _ := Classical.decRel (H₁ ⊕g deleteEdge H₂ ed).Adj
      exact (rulePGameFix_equiv_of_iso rule _ _ (deleteEdgeSumInrIso H₁ H₂ ed)).trans
        (ih _ (Nat.add_lt_add_left (measure_deleteEdge_lt H₂ (rule.edge_of_rightLegal hed)) _)
          _ _ H₁ (deleteEdge H₂ ed) rfl)
    rw [rulePGame_eq_false rule hsplit (H₁ ⊕g H₂), rulePGame_eq_false rule hsplit H₁,
      rulePGame_eq_false rule hsplit H₂, PGame.add_mk, PGame.equiv_iff_le_and_ge]
    refine ⟨PGame.le_of_forall_lf (fun v ↦ ?_) (fun j ↦ ?_),
      PGame.le_of_forall_lf (fun i ↦ ?_) (fun ed ↦ ?_)⟩
    · rcases v with ⟨v₁ | v₂, hv⟩
      · refine PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
          (i := Sum.inl ⟨v₁, (hL₁ H₁ H₂ v₁).mp hv⟩) ?_
        rw [PGame.moveLeft_mk, PGame.moveLeft_mk, Sum.elim_inl, ← rulePGame_eq_false rule hsplit H₂]
        exact (mvL₁ v₁).le
      · refine PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
          (i := Sum.inr ⟨v₂, (hL₂ H₁ H₂ v₂).mp hv⟩) ?_
        rw [PGame.moveLeft_mk, PGame.moveLeft_mk, Sum.elim_inr, ← rulePGame_eq_false rule hsplit H₁]
        exact (mvL₂ v₂).le
    · rcases j with ⟨ed, hed⟩ | ⟨ed, hed⟩
      · refine PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _)
          (j := ⟨ed.map Sum.inl, (hR₁ H₁ H₂ ed).mpr hed⟩) ?_
        rw [PGame.moveRight_mk, PGame.moveRight_mk, Sum.elim_inl,
          ← rulePGame_eq_false rule hsplit H₂]
        exact (mvR₁ hed).le
      · refine PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _)
          (j := ⟨ed.map Sum.inr, (hR₂ H₁ H₂ ed).mpr hed⟩) ?_
        rw [PGame.moveRight_mk, PGame.moveRight_mk, Sum.elim_inr,
          ← rulePGame_eq_false rule hsplit H₁]
        exact (mvR₂ hed).le
    · rcases i with ⟨v₁, hv₁⟩ | ⟨v₂, hv₂⟩
      · refine PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
          (i := ⟨.inl v₁, (hL₁ H₁ H₂ v₁).mpr hv₁⟩) ?_
        rw [PGame.moveLeft_mk, PGame.moveLeft_mk, Sum.elim_inl, ← rulePGame_eq_false rule hsplit H₂]
        exact (mvL₁ v₁).ge
      · refine PGame.lf_of_le_moveLeft (y := PGame.mk _ _ _ _)
          (i := ⟨.inr v₂, (hL₂ H₁ H₂ v₂).mpr hv₂⟩) ?_
        rw [PGame.moveLeft_mk, PGame.moveLeft_mk, Sum.elim_inr, ← rulePGame_eq_false rule hsplit H₁]
        exact (mvL₂ v₂).ge
    · rcases ed with ⟨ed, hed⟩; induction ed with | h x y =>
      have hedge := rule.edge_of_rightLegal hed
      rcases x with a | a <;> rcases y with b | b
      · have hed₁ : rule.rightLegal H₁ s(a, b) := by
          simpa [Sym2.map_mk] using (hR₁ H₁ H₂ s(a, b)).mp hed
        refine PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _) (j := Sum.inl ⟨s(a, b), hed₁⟩) ?_
        rw [PGame.moveRight_mk, PGame.moveRight_mk, Sum.elim_inl,
          ← rulePGame_eq_false rule hsplit H₂]
        convert (mvR₁ hed₁).ge; simp [Sym2.map_mk]
      · exact absurd hedge (by simp)
      · exact absurd hedge (by simp)
      · have hed₂ : rule.rightLegal H₂ s(a, b) := by
          simpa [Sym2.map_mk] using (hR₂ H₁ H₂ s(a, b)).mp hed
        refine PGame.lf_of_moveRight_le (x := PGame.mk _ _ _ _) (j := Sum.inr ⟨s(a, b), hed₂⟩) ?_
        rw [PGame.moveRight_mk, PGame.moveRight_mk, Sum.elim_inr,
          ← rulePGame_eq_false rule hsplit H₁]
        convert (mvR₂ hed₂).ge; simp [Sym2.map_mk]

/-- Disjoint-sum decomposition: `classicGame (G₁ ⊕g G₂) = classicGame G₁ + classicGame G₂`. -/
theorem classicGame_sum {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] [Fintype V₂] [DecidableEq V₂] (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    classicGame (G₁ ⊕g G₂) = classicGame G₁ + classicGame G₂ := by
  rw [classicGame_def, classicGame_def, classicGame_def, ← Game.mk_add, Game.mk_eq_mk]
  exact rulePGame_equiv_sum classicRule rfl classicLeftLegal_sum_inl classicLeftLegal_sum_inr
    classicRightLegal_sum_inl classicRightLegal_sum_inr G₁ G₂

/-- Disjoint-sum decomposition:
`forbiddenLeafGame (G₁ ⊕g G₂) = forbiddenLeafGame G₁ + forbiddenLeafGame G₂`. -/
theorem forbiddenLeafGame_sum {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] [Fintype V₂] [DecidableEq V₂] (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    forbiddenLeafGame (G₁ ⊕g G₂) = forbiddenLeafGame G₁ + forbiddenLeafGame G₂ := by
  rw [forbiddenLeafGame_def, forbiddenLeafGame_def, forbiddenLeafGame_def, ← Game.mk_add,
    Game.mk_eq_mk]
  exact rulePGame_equiv_sum forbiddenLeafRule rfl forbiddenLeafLeftLegal_sum_inl
    forbiddenLeafLeftLegal_sum_inr classicRightLegal_sum_inl classicRightLegal_sum_inr G₁ G₂

/-- Disjoint-sum decomposition:
`mutualFailuresGame (G₁ ⊕g G₂) = mutualFailuresGame G₁ + mutualFailuresGame G₂`. -/
theorem mutualFailuresGame_sum {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    mutualFailuresGame (G₁ ⊕g G₂) = mutualFailuresGame G₁ + mutualFailuresGame G₂ := by
  let _ := Fintype.ofFinite (G₁ ⊕g G₂).ConnectedComponent
  let _ := Fintype.ofFinite G₁.ConnectedComponent; let _ := Fintype.ofFinite G₂.ConnectedComponent
  rw [mutualFailuresGame_def, mutualFailuresGame_def, mutualFailuresGame_def,
    mutualFailuresPGame_def, mutualFailuresPGame_def, mutualFailuresPGame_def,
    mk_pgameSum, mk_pgameSum, mk_pgameSum]
  refine Eq.trans (Fintype.sum_equiv (connectedComponentSumEquiv G₁ G₂).symm
    (Sum.elim (fun c : G₁.ConnectedComponent ↦ Game.mk (componentMutualFailuresPGame c))
      (fun c : G₂.ConnectedComponent ↦ Game.mk (componentMutualFailuresPGame c)))
    (fun c ↦ Game.mk (componentMutualFailuresPGame c)) ?_).symm (Fintype.sum_sum_type _)
  rintro (c₁ | c₂)
  · induction c₁ using ConnectedComponent.ind with | h v =>
    exact Game.mk_eq_mk.mpr (rulePGameFix_equiv_of_iso mutualFailuresRule _ _
      (componentSumInlIso G₁ G₂ v))
  · induction c₂ using ConnectedComponent.ind with | h w =>
    exact Game.mk_eq_mk.mpr (rulePGameFix_equiv_of_iso mutualFailuresRule _ _
      (componentSumInrIso G₁ G₂ w))

end IsoAndSum

/-! ### 4. Option list characterizations and winning-strategy lemmas -/

section OptionListsAndWinning

private theorem ruleGame_eq_ofLists (rule : DeletionRule.{u}) (hsplit : rule.split = false)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {L R : List Game.{u}}
    (hL₁ : ∀ v : V, rule.leftLegal G v → Game.mk (rulePGame rule (deleteVertex G v)) ∈ L)
    (hL₂ : ∀ g ∈ L, ∃ v : V, rule.leftLegal G v ∧ Game.mk (rulePGame rule (deleteVertex G v)) = g)
    (hR₁ : ∀ e : Sym2 V, rule.rightLegal G e → Game.mk (rulePGame rule (deleteEdge G e)) ∈ R)
    (hR₂ : ∀ g ∈ R, ∃ e : Sym2 V, rule.rightLegal G e ∧
      Game.mk (rulePGame rule (deleteEdge G e)) = g) :
    Game.mk (rulePGame rule G) = Game.ofLists L R := by
  rw [rulePGame_eq_false rule hsplit]
  refine Game.mk_eq_ofLists (fun v ↦ hL₁ v.1 v.2) (fun g hg ↦ ?_) (fun e ↦ hR₁ e.1 e.2)
    (fun g hg ↦ ?_)
  · obtain ⟨v, hv, hvg⟩ := hL₂ g hg; exact ⟨⟨v, hv⟩, hvg⟩
  · obtain ⟨e, he, heg⟩ := hR₂ g hg; exact ⟨⟨e, he⟩, heg⟩

/-- Finite-option list characterization of `classicGame G`. -/
theorem classicGame_eq_ofLists {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L R : List Game.{u}}
    (hL₁ : ∀ v : V, ClassicLeftLegal G v → classicGame (deleteVertex G v) ∈ L)
    (hL₂ : ∀ g ∈ L, ∃ v : V, ClassicLeftLegal G v ∧ classicGame (deleteVertex G v) = g)
    (hR₁ : ∀ e : Sym2 V, ClassicRightLegal G e → classicGame (deleteEdge G e) ∈ R)
    (hR₂ : ∀ g ∈ R, ∃ e : Sym2 V, ClassicRightLegal G e ∧ classicGame (deleteEdge G e) = g) :
    classicGame G = Game.ofLists L R := ruleGame_eq_ofLists classicRule rfl G hL₁ hL₂ hR₁ hR₂

/-- Finite-option list characterization of `forbiddenLeafGame G`. -/
theorem forbiddenLeafGame_eq_ofLists {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {L R : List Game.{u}}
    (hL₁ : ∀ v : V, ForbiddenLeafLeftLegal G v → forbiddenLeafGame (deleteVertex G v) ∈ L)
    (hL₂ : ∀ g ∈ L, ∃ v : V, ForbiddenLeafLeftLegal G v ∧ forbiddenLeafGame (deleteVertex G v) = g)
    (hR₁ : ∀ e : Sym2 V, ForbiddenLeafRightLegal G e → forbiddenLeafGame (deleteEdge G e) ∈ R)
    (hR₂ : ∀ g ∈ R, ∃ e : Sym2 V, ForbiddenLeafRightLegal G e ∧
      forbiddenLeafGame (deleteEdge G e) = g) :
    forbiddenLeafGame G = Game.ofLists L R :=
  ruleGame_eq_ofLists forbiddenLeafRule rfl G hL₁ hL₂ hR₁ hR₂

private theorem mk_pgameSum_component {W : Type u} [Finite W] (H : SimpleGraph W) :
    Game.mk (pgameSum fun C : H.ConnectedComponent ↦ componentMutualFailuresPGame C) =
      mutualFailuresGame H := by rw [mutualFailuresGame_def, mutualFailuresPGame_def]

/-- Finite-option list characterization of `mutualFailuresGame G` on a connected graph `G`. -/
theorem mutualFailuresGame_eq_ofLists {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {L R : List Game.{u}}
    (hL₁ : ∀ v : V, MutualFailuresLeftLegal G v → mutualFailuresGame (deleteVertex G v) ∈ L)
    (hL₂ : ∀ g ∈ L, ∃ v : V, MutualFailuresLeftLegal G v ∧
      mutualFailuresGame (deleteVertex G v) = g)
    (hR₁ : ∀ e : Sym2 V, ClassicRightLegal G e → mutualFailuresGame (deleteEdge G e) ∈ R)
    (hR₂ : ∀ g ∈ R, ∃ e : Sym2 V, ClassicRightLegal G e ∧ mutualFailuresGame (deleteEdge G e) = g) :
    mutualFailuresGame G = Game.ofLists L R := by
  let _ := Classical.decEq V
  rw [mutualFailuresGame_of_connected G hG, mutualFailuresConnectedPGame_eq]
  refine Game.mk_eq_ofLists (fun v ↦ ?_) (fun g hg ↦ ?_) (fun e ↦ ?_) (fun g hg ↦ ?_)
  · have h := hL₁ v.1 v.2; rwa [← mk_pgameSum_component] at h
  · obtain ⟨v, hv, hvg⟩ := hL₂ g hg; refine ⟨⟨v, hv⟩, ?_⟩; rwa [← mk_pgameSum_component] at hvg
  · have h := hR₁ e.1 e.2.2; rwa [← mk_pgameSum_component] at h
  · obtain ⟨e, he, heg⟩ := hR₂ g hg
    refine ⟨⟨e, (mutualFailuresRightLegal_iff_classicRightLegal (G := G) e).mpr he⟩, ?_⟩
    rwa [← mk_pgameSum_component] at heg

/-- A game `g` is a Left win regardless of who moves first iff `0 < g`. -/
def LeftAlwaysWins (g : Game.{u}) : Prop := 0 < g
/-- Left always wins `g` iff Left wins moving first (`¬ g ≤ 0`) and moving second (`0 ≤ g`). -/
theorem leftAlwaysWins_iff (g : Game.{u}) : LeftAlwaysWins g ↔ ¬ g ≤ 0 ∧ 0 ≤ g :=
  lt_iff_le_not_ge.trans and_comm
/-- A game `g` is a Right win regardless of who moves first iff `g < 0`. -/
def RightAlwaysWins (g : Game.{u}) : Prop := g < 0
/-- Right always wins `g` iff Right wins moving first (`¬ 0 ≤ g`) and moving second (`g ≤ 0`). -/
theorem rightAlwaysWins_iff (g : Game.{u}) : RightAlwaysWins g ↔ ¬ 0 ≤ g ∧ g ≤ 0 :=
  lt_iff_le_not_ge.trans and_comm

/-- `{L | R} ≤ 0` iff Left has no winning first move (`∀ x ∈ L, ¬ 0 ≤ x`). -/
theorem ofLists_le_zero_iff (L R : List Game.{u}) :
    Game.ofLists L R ≤ 0 ↔ ∀ x ∈ L, ¬ 0 ≤ x := by
  rw [← Game.ofLists_nil_nil, Game.ofLists_le_ofLists_iff]; simp
/-- `0 ≤ {L | R}` iff Right has no winning first move (`∀ y ∈ R, ¬ y ≤ 0`). -/
theorem zero_le_ofLists_iff (L R : List Game.{u}) :
    0 ≤ Game.ofLists L R ↔ ∀ y ∈ R, ¬ y ≤ 0 := by
  rw [← Game.ofLists_nil_nil, Game.ofLists_le_ofLists_iff]; simp
/-- Left wins moving first on `{L | R}` (`¬ {L | R} ≤ 0`) iff `∃ x ∈ L, 0 ≤ x`. -/
theorem not_ofLists_le_zero_iff (L R : List Game.{u}) :
    ¬ Game.ofLists L R ≤ 0 ↔ ∃ x ∈ L, 0 ≤ x := by rw [ofLists_le_zero_iff]; push Not; rfl
/-- Right wins moving first on `{L | R}` (`¬ 0 ≤ {L | R}`) iff `∃ y ∈ R, y ≤ 0`. -/
theorem not_zero_le_ofLists_iff (L R : List Game.{u}) :
    ¬ 0 ≤ Game.ofLists L R ↔ ∃ y ∈ R, y ≤ 0 := by rw [zero_le_ofLists_iff]; push Not; rfl
/-- `0 < {L | R}` iff Left has a winning first move and Right has none. -/
theorem zero_lt_ofLists_iff (L R : List Game.{u}) :
    0 < Game.ofLists L R ↔ (∃ x ∈ L, 0 ≤ x) ∧ (∀ y ∈ R, ¬ y ≤ 0) := by
  rw [lt_iff_le_not_ge, and_comm, not_ofLists_le_zero_iff, zero_le_ofLists_iff]
/-- `{L | R} < 0` iff Left has no winning first move and Right has one. -/
theorem ofLists_lt_zero_iff (L R : List Game.{u}) :
    Game.ofLists L R < 0 ↔ (∀ x ∈ L, ¬ 0 ≤ x) ∧ (∃ y ∈ R, y ≤ 0) := by
  rw [lt_iff_le_not_ge, ofLists_le_zero_iff, not_zero_le_ofLists_iff]
/-- `LeftAlwaysWins {L | R}` iff Left has a winning first move and Right has none. -/
theorem leftAlwaysWins_ofLists_iff (L R : List Game.{u}) :
    LeftAlwaysWins (Game.ofLists L R) ↔ (∃ x ∈ L, 0 ≤ x) ∧ (∀ y ∈ R, ¬ y ≤ 0) :=
  zero_lt_ofLists_iff L R
/-- `RightAlwaysWins {L | R}` iff Left has no winning first move and Right has one. -/
theorem rightAlwaysWins_ofLists_iff (L R : List Game.{u}) :
    RightAlwaysWins (Game.ofLists L R) ↔ (∀ x ∈ L, ¬ 0 ≤ x) ∧ (∃ y ∈ R, y ≤ 0) :=
  ofLists_lt_zero_iff L R

section GameOutcomeCriteria
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem ruleGame_le_zero_iff (rule : DeletionRule.{u}) (hsplit : rule.split = false)
    [DecidableEq V] : Game.mk (rulePGame rule G) ≤ 0 ↔
      ∀ v : V, rule.leftLegal G v → ¬ 0 ≤ Game.mk (rulePGame rule (deleteVertex G v)) := by
  rw [← Game.mk_zero, Game.mk_le_mk, PGame.le_zero_iff, rulePGame_eq_false rule hsplit]
  simp only [PGame.leftMoves_mk, PGame.moveLeft_mk, PGame.lf_iff_not_ge, ← Game.mk_le_mk]
  exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h ⟨v, hv⟩ ↦ h v hv⟩

private theorem zero_le_ruleGame_iff (rule : DeletionRule.{u}) (hsplit : rule.split = false)
    [DecidableEq V] : 0 ≤ Game.mk (rulePGame rule G) ↔
      ∀ e : Sym2 V, rule.rightLegal G e → ¬ Game.mk (rulePGame rule (deleteEdge G e)) ≤ 0 := by
  rw [← Game.mk_zero, Game.mk_le_mk, PGame.zero_le_iff, rulePGame_eq_false rule hsplit]
  simp only [PGame.rightMoves_mk, PGame.moveRight_mk, PGame.lf_iff_not_ge, ← Game.mk_le_mk]
  exact ⟨fun h e he ↦ h ⟨e, he⟩, fun h ⟨e, he⟩ ↦ h e he⟩

/-- `classicGame G ≤ 0` iff no Classic-legal Left deletion yields a position `≥ 0`. -/
theorem classicGame_le_zero_iff [DecidableEq V] :
    classicGame G ≤ 0 ↔ ∀ v : V, ClassicLeftLegal G v → ¬ 0 ≤ classicGame (deleteVertex G v) :=
  ruleGame_le_zero_iff G classicRule rfl
/-- `0 ≤ classicGame G` iff no Classic-legal Right deletion yields a position `≤ 0`. -/
theorem zero_le_classicGame_iff [DecidableEq V] :
    0 ≤ classicGame G ↔
      ∀ e : Sym2 V, ClassicRightLegal G e → ¬ classicGame (deleteEdge G e) ≤ 0 :=
  zero_le_ruleGame_iff G classicRule rfl

/-- `forbiddenLeafGame G ≤ 0` iff no Forbidden-Leaf-legal Left deletion gives `≥ 0`. -/
theorem forbiddenLeafGame_le_zero_iff [DecidableEq V] :
    forbiddenLeafGame G ≤ 0 ↔
      ∀ v : V, ForbiddenLeafLeftLegal G v → ¬ 0 ≤ forbiddenLeafGame (deleteVertex G v) :=
  ruleGame_le_zero_iff G forbiddenLeafRule rfl
/-- `0 ≤ forbiddenLeafGame G` iff no Forbidden-Leaf-legal Right deletion gives `≤ 0`. -/
theorem zero_le_forbiddenLeafGame_iff [DecidableEq V] :
    0 ≤ forbiddenLeafGame G ↔
      ∀ e : Sym2 V, ForbiddenLeafRightLegal G e → ¬ forbiddenLeafGame (deleteEdge G e) ≤ 0 :=
  zero_le_ruleGame_iff G forbiddenLeafRule rfl

/-- On a connected graph `G`, `mutualFailuresGame G ≤ 0` iff no Left deletion gives `≥ 0`. -/
theorem mutualFailuresGame_le_zero_iff (hG : G.Connected) :
    mutualFailuresGame G ≤ 0 ↔
      ∀ v : V, MutualFailuresLeftLegal G v → ¬ 0 ≤ mutualFailuresGame (deleteVertex G v) := by
  let _ := Classical.decEq V
  rw [mutualFailuresGame_of_connected G hG, ← Game.mk_zero, Game.mk_le_mk, PGame.le_zero_iff,
    mutualFailuresConnectedPGame_eq]
  simp only [PGame.leftMoves_mk, PGame.lf_iff_not_ge, ← Game.mk_le_mk]
  refine ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · have hv' := h ⟨v, hv⟩; rwa [PGame.moveLeft_mk, mk_pgameSum_component] at hv'
  · have hv' := h v hv; rwa [PGame.moveLeft_mk, mk_pgameSum_component]

/-- On a connected graph `G`, `0 ≤ mutualFailuresGame G` iff no Right deletion gives `≤ 0`. -/
theorem zero_le_mutualFailuresGame_iff (hG : G.Connected) :
    0 ≤ mutualFailuresGame G ↔
      ∀ e : Sym2 V, ClassicRightLegal G e → ¬ mutualFailuresGame (deleteEdge G e) ≤ 0 := by
  let _ := Classical.decEq V
  rw [mutualFailuresGame_of_connected G hG, ← Game.mk_zero, Game.mk_le_mk, PGame.zero_le_iff,
    mutualFailuresConnectedPGame_eq]
  simp only [PGame.rightMoves_mk, PGame.lf_iff_not_ge, ← Game.mk_le_mk]
  refine ⟨fun h e he ↦ ?_, fun h ⟨e, he⟩ ↦ ?_⟩
  · have he' := h ⟨e, (mutualFailuresRightLegal_iff_classicRightLegal (G := G) e).mpr he⟩
    rwa [PGame.moveRight_mk, mk_pgameSum_component] at he'
  · have he' := h e he.2; rwa [PGame.moveRight_mk, mk_pgameSum_component]

end GameOutcomeCriteria

end OptionListsAndWinning

end Papers.arxiv_2101_01630
