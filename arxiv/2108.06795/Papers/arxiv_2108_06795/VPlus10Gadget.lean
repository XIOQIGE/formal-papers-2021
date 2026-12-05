module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.BipartiteGirthEight

/-!
# The `vplus10Graph` Gadget and Its Structural Invariants

Formalization in Lean under standard Lean axioms of the `20`-vertex gadget attachment `G ↦ G^*`
(`vplus10Graph`), its `3`-regularity, bipartiteness, vertex count, connectivity, `10`-cycle
containment, and internal gadget walk-length lower bounds from Section 2 of Erskine, Griggs, and
Širáň, *"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795v1`,
`arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.vplus10Cycle`, `Papers.arxiv_2108_06795.vplus10Equiv`,
  `Papers.arxiv_2108_06795.vplus10DeletedPred`, `Papers.arxiv_2108_06795.vplus10CycleAdj`,
  `Papers.arxiv_2108_06795.vplus10Graph`:
  the `20`-vertex gadget graph `G^*` on `V ⊕ Fin 10` obtained by deleting five alternating edges
  of an embedded `10`-cycle `c : Fin 10 → V` in `G` and attaching the outer `10`-cycle
  `0 - 3 - 4 - 7 - 8 - 1 - 2 - 5 - 6 - 9`.
- `Papers.arxiv_2108_06795.isRegularOfDegree_vplus10Graph`,
  `Papers.arxiv_2108_06795.vplus10Coloring`,
  `Papers.arxiv_2108_06795.isBipartite_vplus10Graph`,
  `Papers.arxiv_2108_06795.fintypeCard_vplus10Graph`,
  `Papers.arxiv_2108_06795.connected_vplus10Graph`,
  `Papers.arxiv_2108_06795.hasTenCycle_vplus10Graph`:
  preservation of `3`-regularity, bipartiteness, order `2v + 10`, connectivity, and `10`-cycle
  containment.
- `Papers.arxiv_2108_06795.vplus10GadgetH0`,
  `Papers.arxiv_2108_06795.vplus10CycDist`,
  `Papers.arxiv_2108_06795.three_le_length_vplus10GadgetH0`,
  `Papers.arxiv_2108_06795.seven_le_length_vplus10GadgetH0_of_kept`,
  `Papers.arxiv_2108_06795.vplus10CycDist_le_length_vplus10GadgetH0`,
  `Papers.arxiv_2108_06795.ten_le_length_isCycle_cycleGraph10`:
  distance lower bounds inside the `20`-vertex gadget `H` and cycle length lower bound on `C_{10}`.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`), Section
  ``, Proposition `` and Figure ``
  (`GraphG.tex`, `GraphGp.tex`, `GraphH.tex`): definition of the graphs `G'`, `H`, and `G^*` and
  their basic degree, coloring, order, `10`-cycle, and internal distance properties.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

/-! ### The `vplus10Graph` construction and its structural invariants -/

section VPlus10Construction

/-- The cyclic permutation `![0, 3, 4, 7, 8, 1, 2, 5, 6, 9]` of `Fin 10` specifying the outer
`10`-cycle of the `20`-vertex gadget. -/
@[expose] def vplus10Cycle : Fin 10 → Fin 10 := ![0, 3, 4, 7, 8, 1, 2, 5, 6, 9]

/-- Definitional unfolding of `vplus10Cycle`. -/
lemma vplus10Cycle_def : vplus10Cycle = ![0, 3, 4, 7, 8, 1, 2, 5, 6, 9] := rfl

/-- Explicit equivalence on `Fin 10` given by `vplus10Cycle`. -/
@[expose] def vplus10Equiv : Fin 10 ≃ Fin 10 :=
  ⟨vplus10Cycle, ![0, 5, 6, 1, 2, 7, 8, 3, 4, 9], by decide, by decide⟩

/-- Definitional unfolding of `vplus10Equiv`. -/
lemma vplus10Equiv_def : (vplus10Equiv : Fin 10 → Fin 10) = vplus10Cycle := rfl

/-- Evaluation of `vplus10Equiv` reduces to `vplus10Cycle`. -/
@[simp, grind =] lemma vplus10Equiv_apply (k : Fin 10) : vplus10Equiv k = vplus10Cycle k := rfl

/-- Predicate identifying the five deleted cycle edges `{c (2i+1), c (2i+2)}` (`i : Fin 5`)
removed from `G` in the `G ↦ G^*` construction. -/
@[expose] def vplus10DeletedPred {V : Type*} (c : Fin 10 → V) (x y : V) : Prop :=
  ∃ i : Fin 5,
    (x = c (Fin.ofNat 10 (2 * i.1 + 1)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 2))) ∨
    (x = c (Fin.ofNat 10 (2 * i.1 + 2)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 1)))

/-- Definitional unfolding of `vplus10DeletedPred`. -/
lemma vplus10DeletedPred_def {V : Type*} (c : Fin 10 → V) (x y : V) :
    vplus10DeletedPred c x y =
      ∃ i : Fin 5,
        (x = c (Fin.ofNat 10 (2 * i.1 + 1)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 2))) ∨
        (x = c (Fin.ofNat 10 (2 * i.1 + 2)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 1))) := rfl

/-- Explicit characterization of `vplus10DeletedPred`. -/
@[simp, grind =] lemma vplus10DeletedPred_iff {V : Type*} {c : Fin 10 → V} {x y : V} :
    vplus10DeletedPred c x y ↔
      ∃ i : Fin 5,
        (x = c (Fin.ofNat 10 (2 * i.1 + 1)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 2))) ∨
        (x = c (Fin.ofNat 10 (2 * i.1 + 2)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 1))) := Iff.rfl

/-- Symmetry of `vplus10DeletedPred`. -/
lemma vplus10DeletedPred_symm {V : Type*} {c : Fin 10 → V} {x y : V}
    (h : vplus10DeletedPred c x y) : vplus10DeletedPred c y x := by
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- Decidability of `vplus10DeletedPred`. -/
instance instDecidableRelVPlus10DeletedPred {V : Type*} [DecidableEq V] (c : Fin 10 → V) :
    DecidableRel (vplus10DeletedPred c) :=
  fun x y ↦ inferInstanceAs <| Decidable (∃ i : Fin 5,
    (x = c (Fin.ofNat 10 (2 * i.1 + 1)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 2))) ∨
    (x = c (Fin.ofNat 10 (2 * i.1 + 2)) ∧ y = c (Fin.ofNat 10 (2 * i.1 + 1))))

/-- Adjacency relation of the outer `10`-cycle `vplus10Cycle` on `Fin 10`. -/
@[expose] def vplus10CycleAdj (a b : Fin 10) : Prop :=
  ∃ k : Fin 10,
    (a = vplus10Cycle k ∧ b = vplus10Cycle (k + 1)) ∨
    (a = vplus10Cycle (k + 1) ∧ b = vplus10Cycle k)

/-- Definitional unfolding of `vplus10CycleAdj`. -/
lemma vplus10CycleAdj_def (a b : Fin 10) :
    vplus10CycleAdj a b =
      ∃ k : Fin 10,
        (a = vplus10Cycle k ∧ b = vplus10Cycle (k + 1)) ∨
        (a = vplus10Cycle (k + 1) ∧ b = vplus10Cycle k) := rfl

/-- Explicit characterization of `vplus10CycleAdj`. -/
@[simp, grind =] lemma vplus10CycleAdj_iff {a b : Fin 10} :
    vplus10CycleAdj a b ↔
      ∃ k : Fin 10,
        (a = vplus10Cycle k ∧ b = vplus10Cycle (k + 1)) ∨
        (a = vplus10Cycle (k + 1) ∧ b = vplus10Cycle k) := Iff.rfl

/-- Symmetry of `vplus10CycleAdj`. -/
lemma vplus10CycleAdj_symm {a b : Fin 10} (h : vplus10CycleAdj a b) :
    vplus10CycleAdj b a := by
  rcases h with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨k, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩

/-- Decidability of `vplus10CycleAdj`. -/
instance instDecidableRelVPlus10CycleAdj : DecidableRel vplus10CycleAdj :=
  fun a b ↦ inferInstanceAs <| Decidable (∃ k : Fin 10,
    (a = vplus10Cycle k ∧ b = vplus10Cycle (k + 1)) ∨
    (a = vplus10Cycle (k + 1) ∧ b = vplus10Cycle k))

/-- Irreflexivity of `vplus10CycleAdj`. -/
lemma vplus10CycleAdj_irrefl (a : Fin 10) : ¬ vplus10CycleAdj a a := by revert a; decide

/-- The graph `G^*` on `V ⊕ Fin 10` obtained from `G` and a `10`-cycle `c : Fin 10 → V` by
deleting the five cycle edges `{c (2i+1), c (2i+2)}` (`i : Fin 5`), attaching `10` spoke edges
`{c a, u_a}`, and joining `{u_a}` along the `10`-cycle `0 - 3 - 4 - 7 - 8 - 1 - 2 - 5 - 6 - 9`.
-/
@[expose] def vplus10Graph {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    SimpleGraph (V ⊕ Fin 10) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ ¬ vplus10DeletedPred c x y
    | Sum.inl x, Sum.inr a => x = c a
    | Sum.inr a, Sum.inl x => x = c a
    | Sum.inr a, Sum.inr b => vplus10CycleAdj a b
  symm := ⟨fun u v ↦ by
    rcases u with x | a <;> rcases v with y | b
    · exact fun ⟨hxy, hdel⟩ ↦ ⟨hxy.symm, fun h ↦ hdel (vplus10DeletedPred_symm h)⟩
    · exact id
    · exact id
    · exact vplus10CycleAdj_symm⟩
  loopless := ⟨fun u ↦ by
    cases u with
    | inl x => exact fun ⟨hxx, _⟩ ↦ G.ne_of_adj hxx rfl
    | inr a => exact vplus10CycleAdj_irrefl a⟩

/-- Definitional unfolding of adjacency in `vplus10Graph`. -/
lemma vplus10Graph_def {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    (vplus10Graph G c).Adj = fun u v ↦ match u, v with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ ¬ vplus10DeletedPred c x y
      | Sum.inl x, Sum.inr a => x = c a
      | Sum.inr a, Sum.inl x => x = c a
      | Sum.inr a, Sum.inr b => vplus10CycleAdj a b := rfl

/-- Adjacency of two original vertices `Sum.inl x` and `Sum.inl y` in `vplus10Graph G c`. -/
@[simp, grind =] lemma vplus10Graph_adj_inl_inl {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {x y : V} :
    (vplus10Graph G c).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x y ∧ ¬ vplus10DeletedPred c x y := Iff.rfl

/-- Adjacency of `Sum.inl x` and `Sum.inr a` in `vplus10Graph G c`. -/
@[simp, grind =] lemma vplus10Graph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {x : V} {a : Fin 10} : (vplus10Graph G c).Adj (Sum.inl x) (Sum.inr a) ↔ x = c a := Iff.rfl

/-- Adjacency of `Sum.inr a` and `Sum.inl x` in `vplus10Graph G c`. -/
@[simp, grind =] lemma vplus10Graph_adj_inr_inl {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {a : Fin 10} {x : V} : (vplus10Graph G c).Adj (Sum.inr a) (Sum.inl x) ↔ x = c a := Iff.rfl

/-- Adjacency of two gadget vertices `Sum.inr a` and `Sum.inr b` in `vplus10Graph G c`. -/
@[simp, grind =] lemma vplus10Graph_adj_inr_inr {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    {a b : Fin 10} :
    (vplus10Graph G c).Adj (Sum.inr a) (Sum.inr b) ↔ vplus10CycleAdj a b := Iff.rfl

/-- Decidable adjacency on `vplus10Graph G c`. -/
instance instDecidableRelVPlus10GraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : Fin 10 → V) : DecidableRel (vplus10Graph G c).Adj
  | Sum.inl x, Sum.inl y => inferInstanceAs <| Decidable (G.Adj x y ∧ ¬ vplus10DeletedPred c x y)
  | Sum.inl x, Sum.inr a => inferInstanceAs <| Decidable (x = c a)
  | Sum.inr a, Sum.inl x => inferInstanceAs <| Decidable (x = c a)
  | Sum.inr a, Sum.inr b => inferInstanceAs <| Decidable (vplus10CycleAdj a b)

/-- Local finiteness of `vplus10Graph G c` when `G` is locally finite. -/
noncomputable instance instLocallyFiniteVPlus10Graph {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (c : Fin 10 → V) : (vplus10Graph G c).LocallyFinite := by
  classical
  intro u
  rcases u with x | a
  · refine Fintype.ofInjective (fun y : (vplus10Graph G c).neighborSet (Sum.inl x) ↦
      match y with
      | ⟨Sum.inl z, h⟩ =>
        (Sum.inl ⟨z, (vplus10Graph_adj_inl_inl.mp h).1⟩ : G.neighborSet x ⊕ Fin 10)
      | ⟨Sum.inr b, _⟩ => Sum.inr b) ?_
    rintro ⟨z₁ | b₁, h₁⟩ ⟨z₂ | b₂, h₂⟩ heq
    · rcases Sum.inl.inj heq with ⟨rfl⟩; rfl
    · simp at heq
    · simp at heq
    · simp_all
  · refine Fintype.ofInjective (fun y : (vplus10Graph G c).neighborSet (Sum.inr a) ↦
      match y with
      | ⟨Sum.inl _, _⟩ => (Sum.inl () : Unit ⊕ Fin 10)
      | ⟨Sum.inr b, _⟩ => Sum.inr b) ?_
    rintro ⟨z₁ | b₁, h₁⟩ ⟨z₂ | b₂, h₂⟩ heq
    · simp only [SimpleGraph.mem_neighborSet, vplus10Graph_adj_inr_inl] at h₁ h₂
      subst h₁ h₂
      rfl
    · simp at heq
    · simp at heq
    · simp_all

private def delPartner (a : Fin 10) : Fin 10 := if a.val % 2 = 1 then a + 1 else a - 1

private lemma adj_cycle_delPartner {V : Type*} {G : SimpleGraph V} {c : Fin 10 → V}
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) (a : Fin 10) :
    G.Adj (c a) (c (delPartner a)) := by
  unfold delPartner
  split_ifs
  · exact hc a
  · convert (hc (a - 1)).symm using 2; rw [sub_add_cancel]

private lemma vplus10DeletedPred_cycle_iff {V : Type*} {c : Fin 10 → V}
    (hinj : Function.Injective c) (a : Fin 10) (y : V) :
    vplus10DeletedPred c (c a) y ↔ y = c (delPartner a) := by
  have hkey : ∀ b : Fin 10,
      (∃ i : Fin 5,
        (a = Fin.ofNat 10 (2 * i.1 + 1) ∧ b = Fin.ofNat 10 (2 * i.1 + 2)) ∨
        (a = Fin.ofNat 10 (2 * i.1 + 2) ∧ b = Fin.ofNat 10 (2 * i.1 + 1))) ↔
      b = delPartner a := by revert a; decide
  rw [vplus10DeletedPred_iff]
  constructor
  · rintro ⟨i, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩
    · exact congrArg c ((hkey _).mp ⟨i, Or.inl ⟨hinj ha, rfl⟩⟩)
    · exact congrArg c ((hkey _).mp ⟨i, Or.inr ⟨hinj ha, rfl⟩⟩)
  · rintro rfl
    obtain ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := (hkey (delPartner a)).mpr rfl
    · exact ⟨i, Or.inl ⟨congrArg c ha, congrArg c hb⟩⟩
    · exact ⟨i, Or.inr ⟨congrArg c ha, congrArg c hb⟩⟩

private lemma vplus10CycleAdj_cycle_iff (k b : Fin 10) :
    vplus10CycleAdj (vplus10Cycle k) b ↔ b = vplus10Cycle (k + 1) ∨ b = vplus10Cycle (k - 1) := by
  rw [vplus10CycleAdj_iff]
  constructor
  · rintro ⟨m, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    · have hk' : vplus10Equiv k = vplus10Equiv m := hk
      rw [vplus10Equiv.injective hk']
      exact Or.inl rfl
    · have hk' : vplus10Equiv k = vplus10Equiv (m + 1) := hk
      rw [vplus10Equiv.injective hk', add_sub_cancel_right]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨k, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨k - 1, Or.inr ⟨congrArg vplus10Cycle (sub_add_cancel k 1).symm, rfl⟩⟩

/-- If `G` is `3`-regular and `c` is an embedded `10`-cycle in `G`, then `vplus10Graph G c` is
`3`-regular. -/
theorem isRegularOfDegree_vplus10Graph {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : Fin 10 → V} (hreg : G.IsRegularOfDegree 3) (hinj : Function.Injective c)
    (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Graph G c).IsRegularOfDegree 3 := by
  classical
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases u with x | a
  · by_cases hx : ∃ a : Fin 10, x = c a
    · obtain ⟨a, rfl⟩ := hx
      let leftSet : Finset (V ⊕ Fin 10) :=
        ((G.neighborFinset (c a)).erase (c (delPartner a))).map ⟨Sum.inl, Sum.inl_injective⟩
      have hdisj : Disjoint leftSet ({Sum.inr a} : Finset (V ⊕ Fin 10)) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_map]
        rintro ⟨_, _, h⟩
        exact Sum.inl_ne_inr h
      have hnf : (vplus10Graph G c).neighborFinset (Sum.inl (c a)) =
          insert (Sum.inr a) leftSet := by
        ext y
        rcases y with z | b
        · simp only [SimpleGraph.mem_neighborFinset, vplus10Graph_adj_inl_inl,
            vplus10DeletedPred_cycle_iff hinj, Finset.mem_insert, Sum.inl_ne_inr, Finset.mem_map,
            Finset.mem_erase, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
            false_or, leftSet]
          tauto
        · simp only [SimpleGraph.mem_neighborFinset, vplus10Graph_adj_inl_inr, Finset.mem_insert,
            Sum.inr.injEq, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk,
            Sum.inl_ne_inr, and_false, exists_false, or_false, leftSet]
          exact ⟨fun h ↦ hinj h.symm, fun h ↦ congrArg c h.symm⟩
      rw [hnf, Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj),
        Finset.card_map, Finset.card_erase_of_mem
          ((G.mem_neighborFinset _ _).mpr (adj_cycle_delPartner hc a)),
        G.card_neighborFinset_eq_degree, hreg (c a)]
    · have hnf : (vplus10Graph G c).neighborFinset (Sum.inl x) =
          (G.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext y
        rcases y with z | b
        · have hndel : ¬ vplus10DeletedPred c x z := by
            rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact hx ⟨_, rfl⟩
          simp only [SimpleGraph.mem_neighborFinset, vplus10Graph_adj_inl_inl, hndel,
            not_false_eq_true, and_true, Finset.mem_map, Function.Embedding.coeFn_mk,
            Sum.inl.injEq, exists_eq_right]
        · simp only [SimpleGraph.mem_neighborFinset, vplus10Graph_adj_inl_inr, Finset.mem_map,
            Function.Embedding.coeFn_mk, Sum.inl_ne_inr, and_false, exists_false, iff_false]
          exact fun h ↦ hx ⟨b, h⟩
      rw [hnf, Finset.card_map, G.card_neighborFinset_eq_degree, hreg x]
  · obtain ⟨k, rfl⟩ : ∃ k : Fin 10, a = vplus10Cycle k :=
      ⟨vplus10Equiv.symm a, (vplus10Equiv.apply_symm_apply a).symm⟩
    have hne3 : (Sum.inr (vplus10Cycle (k + 1)) : V ⊕ Fin 10) ≠
        Sum.inr (vplus10Cycle (k - 1)) := by
      have hclosed : ∀ m : Fin 10, vplus10Cycle (m + 1) ≠ vplus10Cycle (m - 1) := by decide
      exact fun h ↦ hclosed k (Sum.inr.inj h)
    have hnf : (vplus10Graph G c).neighborFinset (Sum.inr (vplus10Cycle k)) =
        {Sum.inl (c (vplus10Cycle k)), Sum.inr (vplus10Cycle (k + 1)),
          Sum.inr (vplus10Cycle (k - 1))} := by
      ext y
      rcases y with x | b
      · simp
      · simp only [SimpleGraph.mem_neighborFinset, vplus10Graph_adj_inr_inr,
          vplus10CycleAdj_cycle_iff, Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl,
          Sum.inr.injEq, false_or]
    rw [hnf, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne3
    · simp

private lemma coloring_cycle_parity {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    {c : Fin 10 → V} (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) (i : Fin 10) :
    col (c i) = if i.val % 2 = 0 then col (c 0) else !(col (c 0)) := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => simp
  | succ n ih =>
    have hn10 : n < 10 := Nat.lt_of_succ_lt hn
    have hadj : G.Adj (c ⟨n, hn10⟩) (c ⟨n + 1, hn⟩) := by
      convert hc ⟨n, hn10⟩ using 2
      ext
      simp [Fin.val_add]
      omega
    have hne : col (c ⟨n + 1, hn⟩) ≠ col (c ⟨n, hn10⟩) := (col.valid hadj).symm
    have heq : col (c ⟨n + 1, hn⟩) = !(col (c ⟨n, hn10⟩)) := by
      cases h1 : col (c ⟨n + 1, hn⟩) <;> cases h2 : col (c ⟨n, hn10⟩) <;> simp_all
    rw [heq, ih hn10]
    by_cases hmod : n % 2 = 0
    · have hmod' : (n + 1) % 2 ≠ 0 := by omega
      simp [hmod, hmod']
    · have hmod' : (n + 1) % 2 = 0 := by omega
      simp [hmod, hmod']

/-- Explicit `Bool`-coloring of `vplus10Graph G c` induced by a `Bool`-coloring `col` of `G`
along a `10`-cycle `c` in `G`. -/
@[expose] def vplus10Coloring {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    (c : Fin 10 → V) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Graph G c).Coloring Bool :=
  SimpleGraph.Coloring.mk (Sum.elim col (fun a ↦ !(col (c a)))) fun {u v} hadj ↦ by
    rcases u with x | a <;> rcases v with y | b
    · exact col.valid (vplus10Graph_adj_inl_inl.mp hadj).1
    · obtain rfl : x = c b := vplus10Graph_adj_inl_inr.mp hadj; simp
    · obtain rfl : y = c a := vplus10Graph_adj_inr_inl.mp hadj; simp
    · have hpar : ∀ k : Fin 10,
          decide ((vplus10Cycle k).val % 2 = 0) ≠
            decide ((vplus10Cycle (k + 1)).val % 2 = 0) := by decide
      simp only [vplus10Graph_adj_inr_inr, vplus10CycleAdj_iff] at hadj
      rcases hadj with ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        · simp only [Sum.elim_inr]
          rw [coloring_cycle_parity col hc (vplus10Cycle k),
            coloring_cycle_parity col hc (vplus10Cycle (k + 1))]
          have hp := hpar k
          rcases Nat.mod_two_eq_zero_or_one (vplus10Cycle k).val with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one (vplus10Cycle (k + 1)).val with h2 | h2 <;>
            simp_all

/-- Definitional unfolding of `vplus10Coloring`. -/
lemma vplus10Coloring_def {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    (c : Fin 10 → V) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Coloring col c hc : V ⊕ Fin 10 → Bool) = Sum.elim col (fun a ↦ !(col (c a))) := rfl

/-- Evaluation of `vplus10Coloring` on `Sum.inl x`. -/
@[simp, grind =] lemma vplus10Coloring_apply_inl {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (c : Fin 10 → V) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1)))
    (x : V) : vplus10Coloring col c hc (Sum.inl x) = col x := rfl

/-- Evaluation of `vplus10Coloring` on `Sum.inr a`. -/
@[simp, grind =] lemma vplus10Coloring_apply_inr {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (c : Fin 10 → V) (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1)))
    (a : Fin 10) : vplus10Coloring col c hc (Sum.inr a) = !(col (c a)) := rfl

/-- If `G` is bipartite and `c` is a `10`-cycle in `G`, then `vplus10Graph G c` is bipartite. -/
theorem isBipartite_vplus10Graph {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite)
    {c : Fin 10 → V} (hc : ∀ i : Fin 10, G.Adj (c i) (c (i + 1))) :
    (vplus10Graph G c).IsBipartite :=
  (vplus10Coloring (coloringBoolOfIsBipartite hbip) c hc).colorable

/-- If `V` has `2 * v` vertices, then `V ⊕ Fin 10` has `2 * (v + 5)` vertices. -/
theorem fintypeCard_vplus10Graph {V : Type*} [Fintype V] {v : ℕ}
    (hcard : Fintype.card V = 2 * v) : Fintype.card (V ⊕ Fin 10) = 2 * (v + 5) := by
  rw [Fintype.card_sum, Fintype.card_fin, hcard]
  omega

private def vplus10CycleHom {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    SimpleGraph.cycleGraph 10 →g vplus10Graph G c where
  toFun k := Sum.inr (vplus10Cycle k)
  map_rel' {i j} hij := by
    rw [vplus10Graph_adj_inr_inr, vplus10CycleAdj_iff]
    have hcyc : ∀ a b : Fin 10, (SimpleGraph.cycleGraph 10).Adj a b →
        ∃ k : Fin 10, (vplus10Cycle a = vplus10Cycle k ∧ vplus10Cycle b = vplus10Cycle (k + 1)) ∨
        (vplus10Cycle a = vplus10Cycle (k + 1) ∧ vplus10Cycle b = vplus10Cycle k) := by decide
    exact hcyc i j hij

private lemma inl_cycle_reachable {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) (a b : Fin 10) :
    (vplus10Graph G c).Reachable (Sum.inl (c a)) (Sum.inl (c b)) := by
  have hr2 : (vplus10Graph G c).Reachable (Sum.inr a) (Sum.inr b) := by
    have hc10 := (SimpleGraph.connected_cycleGraph_add_one (n := 9)).preconnected
      (vplus10Equiv.symm a) (vplus10Equiv.symm b)
    simpa [vplus10CycleHom, ← vplus10Equiv_apply] using hc10.map (vplus10CycleHom G c)
  exact (SimpleGraph.Adj.reachable rfl).trans (hr2.trans (SimpleGraph.Adj.reachable rfl))

/-- If `G` is connected, then `vplus10Graph G c` is connected. -/
theorem connected_vplus10Graph {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {c : Fin 10 → V} : (vplus10Graph G c).Connected := by
  have hadj_reach : ∀ {x y : V}, G.Adj x y →
      (vplus10Graph G c).Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y hxy
    by_cases hdel : vplus10DeletedPred c x y
    · obtain ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hdel <;> exact inl_cycle_reachable G c _ _
    · exact SimpleGraph.Adj.reachable ⟨hxy, hdel⟩
  have hinl_reach : ∀ x y : V, (vplus10Graph G c).Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y
    obtain ⟨w⟩ := hconn.preconnected x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hadj_reach h).trans ih
  refine ⟨fun u v ↦ ?_⟩
  rcases u with x | a <;> rcases v with y | b
  · exact hinl_reach x y
  · exact (hinl_reach x (c b)).trans (SimpleGraph.Adj.reachable rfl)
  · exact (SimpleGraph.Adj.reachable rfl).trans (hinl_reach (c a) y)
  · exact (SimpleGraph.Adj.reachable rfl).trans
      ((hinl_reach (c a) (c b)).trans (SimpleGraph.Adj.reachable rfl))

/-- `vplus10Graph G c` always contains an embedded `10`-cycle (namely the outer `10`-cycle of
the gadget). -/
theorem hasTenCycle_vplus10Graph {V : Type*} (G : SimpleGraph V) (c : Fin 10 → V) :
    HasTenCycle (vplus10Graph G c) :=
  ⟨fun k ↦ Sum.inr (vplus10Cycle k), Sum.inr_injective.comp vplus10Equiv.injective,
    fun k ↦ ⟨k, Or.inl ⟨rfl, rfl⟩⟩⟩

end VPlus10Construction

/-! ### Gadget graph `H` and internal walk-length bounds -/

section GadgetWalkBounds

/-- The `20`-vertex gadget graph `H` on `Fin 10 ⊕ Fin 10`, consisting of `10` spoke edges
`{Sum.inl a, Sum.inr a}` and the outer `10`-cycle `vplus10CycleAdj` on `Sum.inr`. -/
@[expose] def vplus10GadgetH0 : SimpleGraph (Fin 10 ⊕ Fin 10) where
  Adj
    | Sum.inl a, Sum.inr b => a = b
    | Sum.inr a, Sum.inl b => a = b
    | Sum.inr a, Sum.inr b => vplus10CycleAdj a b
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with a | a <;> rcases v with b | b
    · exact h
    · exact h.symm
    · exact h.symm
    · exact vplus10CycleAdj_symm h⟩
  loopless := ⟨fun u ↦ by
    cases u with
    | inl _ => exact id
    | inr a => exact vplus10CycleAdj_irrefl a⟩

private def anyNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, P => P n || anyNat n P

private lemma anyNat_eq_true :
    ∀ (n : ℕ) (P : ℕ → Bool), anyNat n P = true ↔ ∃ k, k < n ∧ P k = true
  | 0, P => by simp [anyNat]
  | n + 1, P => by
    simp only [anyNat, Bool.or_eq_true, anyNat_eq_true n P]
    constructor
    · rintro (h | ⟨k, hk, hPk⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
    · rintro ⟨k, hk, hPk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, hPk⟩
      · exact Or.inl hPk

private def vplus10CycleAdjB (a b : Fin 10) : Bool :=
  anyNat 10 (fun k ↦
    let x := vplus10Cycle (Fin.ofNat 10 k)
    let y := vplus10Cycle (Fin.ofNat 10 k + 1)
    (a == x && b == y) || (a == y && b == x))

private def gadgetH0AdjB : Fin 10 ⊕ Fin 10 → Fin 10 ⊕ Fin 10 → Bool
  | Sum.inl a, Sum.inr b => a == b
  | Sum.inr a, Sum.inl b => a == b
  | Sum.inr a, Sum.inr b => vplus10CycleAdjB a b
  | Sum.inl _, Sum.inl _ => false

private lemma gadgetH0AdjB_of_adj :
    ∀ {u v : Fin 10 ⊕ Fin 10}, vplus10GadgetH0.Adj u v → gadgetH0AdjB u v = true
  | Sum.inl _, Sum.inr _, h => beq_iff_eq.mpr h
  | Sum.inr _, Sum.inl _, h => beq_iff_eq.mpr h
  | Sum.inr _, Sum.inr _, h => by
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
      · simp only [gadgetH0AdjB, vplus10CycleAdjB, anyNat_eq_true]
        refine ⟨k.1, k.isLt, ?_⟩
        have hk : Fin.ofNat 10 k.1 = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
        rw [hk]
        simp
  | Sum.inl _, Sum.inl _, h => False.elim h

private def hasWalkH0 : ℕ → Fin 10 ⊕ Fin 10 → Fin 10 ⊕ Fin 10 → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
    hasWalkH0 k u v ||
      anyNat 10 (fun x ↦ gadgetH0AdjB u (Sum.inl (Fin.ofNat 10 x)) &&
        hasWalkH0 k (Sum.inl (Fin.ofNat 10 x)) v) ||
      anyNat 10 (fun y ↦ gadgetH0AdjB u (Sum.inr (Fin.ofNat 10 y)) &&
        hasWalkH0 k (Sum.inr (Fin.ofNat 10 y)) v)

private lemma length_ge_of_hasWalkH0_eq_false :
    ∀ (k : ℕ) {u v : Fin 10 ⊕ Fin 10},
      hasWalkH0 k u v = false → ∀ (w : vplus10GadgetH0.Walk u v), k + 1 ≤ w.length
  | 0, _, _, h, w => by
    simp only [hasWalkH0, beq_eq_false_iff_ne] at h
    rcases w with _ | ⟨_, _⟩
    · exact absurd rfl h
    · rw [SimpleGraph.Walk.length_cons]; omega
  | k + 1, _, v, h, w => by
    rw [hasWalkH0, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rcases h with ⟨⟨hk, hL⟩, hR⟩
    rw [← Bool.not_eq_true, anyNat_eq_true] at hL hR
    push Not at hL hR
    cases w with
    | nil =>
      have h0 := length_ge_of_hasWalkH0_eq_false k hk .nil
      change k + 1 ≤ 0 at h0
      omega
    | cons hadj w' =>
      rename_i z
      have hadjB := gadgetH0AdjB_of_adj hadj
      have hz : hasWalkH0 k z v = false := by
        rcases z with ⟨x, hx⟩ | ⟨y, hy⟩
        · have hx' : Fin.ofNat 10 x = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
          exact Bool.eq_false_iff.mpr fun h ↦
            hL x hx ((Bool.and_eq_true _ _).mpr ⟨hx'.symm ▸ hadjB, hx'.symm ▸ h⟩)
        · have hy' : Fin.ofNat 10 y = ⟨y, hy⟩ := Fin.ext (Nat.mod_eq_of_lt hy)
          exact Bool.eq_false_iff.mpr fun h ↦
            hR y hy ((Bool.and_eq_true _ _).mpr ⟨hy'.symm ▸ hadjB, hy'.symm ▸ h⟩)
      have hw' := length_ge_of_hasWalkH0_eq_false k hz w'
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- Cyclic distance modulo `10` on `Fin 10`. -/
@[expose] def vplus10CycDist (m n : Fin 10) : ℕ := min (m - n).val (n - m).val

/-- Definitional unfolding of `vplus10CycDist`. -/
lemma vplus10CycDist_def : vplus10CycDist = fun m n : Fin 10 ↦ min (m - n).val (n - m).val := rfl

/-- Evaluation of `vplus10CycDist` at `m` and `n`. -/
@[simp, grind =] lemma vplus10CycDist_apply (m n : Fin 10) :
    vplus10CycDist m n = min (m - n).val (n - m).val := rfl

private lemma hasWalkH0_two :
    ∀ m n : Fin 10, m ≠ n → hasWalkH0 2 (Sum.inl m) (Sum.inl n) = false := by decide

private lemma hasWalkH0_six_kept : ∀ i : Fin 5,
    hasWalkH0 6 (Sum.inl (Fin.ofNat 10 (2 * i.1)))
      (Sum.inl (Fin.ofNat 10 (2 * i.1 + 1))) = false := by decide

private lemma hasWalkH0_cycDist_sub_one : ∀ m n : Fin 10, m ≠ n →
    hasWalkH0 (vplus10CycDist m n - 1) (Sum.inl m) (Sum.inl n) = false := by decide

/-- Any walk in `vplus10GadgetH0` between distinct attachment vertices `Sum.inl m` and `Sum.inl n`
has length at least `3`. -/
theorem three_le_length_vplus10GadgetH0 {m n : Fin 10} (hne : m ≠ n)
    (w : vplus10GadgetH0.Walk (Sum.inl m) (Sum.inl n)) : 3 ≤ w.length :=
  length_ge_of_hasWalkH0_eq_false 2 (hasWalkH0_two m n hne) w

/-- Any walk in `vplus10GadgetH0` between endpoints of a kept cycle edge `{2i, 2i + 1}` has length
at least `7`. -/
theorem seven_le_length_vplus10GadgetH0_of_kept {m n : Fin 10}
    (hkept : ∃ i : Fin 5, (m = Fin.ofNat 10 (2 * i.1) ∧ n = Fin.ofNat 10 (2 * i.1 + 1)) ∨
      (m = Fin.ofNat 10 (2 * i.1 + 1) ∧ n = Fin.ofNat 10 (2 * i.1)))
    (w : vplus10GadgetH0.Walk (Sum.inl m) (Sum.inl n)) : 7 ≤ w.length := by
  rcases hkept with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact length_ge_of_hasWalkH0_eq_false 6 (hasWalkH0_six_kept i) w
  · simpa using length_ge_of_hasWalkH0_eq_false 6 (hasWalkH0_six_kept i) w.reverse

/-- Any walk in `vplus10GadgetH0` between distinct attachment vertices `Sum.inl m` and `Sum.inl n`
has length at least their `10`-cycle distance `vplus10CycDist m n`. -/
theorem vplus10CycDist_le_length_vplus10GadgetH0 {m n : Fin 10} (hne : m ≠ n)
    (w : vplus10GadgetH0.Walk (Sum.inl m) (Sum.inl n)) : vplus10CycDist m n ≤ w.length := by
  have hpos : ∀ x y : Fin 10, x ≠ y → 1 ≤ vplus10CycDist x y := by decide
  have hge := length_ge_of_hasWalkH0_eq_false (vplus10CycDist m n - 1)
    (hasWalkH0_cycDist_sub_one m n hne) w
  have := hpos m n hne
  omega

/-- Helper identity `Fin.ofNat 10 (k + 1) = 1 + Fin.ofNat 10 k`. -/
lemma fin10_ofNat_succ (k : ℕ) : Fin.ofNat 10 (k + 1) = 1 + Fin.ofNat 10 k := by
  ext
  simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one]
  omega

/-- Every cycle in `SimpleGraph.cycleGraph 10` has length at least `10`. -/
theorem ten_le_length_isCycle_cycleGraph10 {u : Fin 10}
    {w : (SimpleGraph.cycleGraph 10).Walk u u} (hw : w.IsCycle) : 10 ≤ w.length := by
  classical
  let S : Finset (Fin 10) := w.support.tail.toFinset
  have hcard : S.card = w.length := by
    rcases w with _ | ⟨h0, w0⟩
    · exact absurd hw SimpleGraph.Walk.not_isCycle_nil
    · have h1 := (List.toFinset_card_of_nodup hw.isPath_tail.support_nodup).trans
        (SimpleGraph.Walk.cons h0 w0).tail.length_support
      erw [SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.length_copy] at h1
      exact h1
  have hstep : ∀ x ∈ S, x + 1 ∈ S := by
    intro x hx
    have hx_sup : x ∈ w.support := List.mem_of_mem_tail (List.mem_toFinset.mp hx)
    let wx := w.rotate x hx_sup
    have hwx : wx.IsCycle := hw.rotate hx_sup
    have hsnd := wx.adj_snd hwx.not_nil
    have hpen := (wx.adj_penultimate hwx.not_nil).symm
    rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet] at hsnd hpen
    have hne : wx.snd ≠ wx.penultimate := hwx.snd_ne_penultimate
    have hor : wx.snd = x + 1 ∨ wx.penultimate = x + 1 := by
      rcases hsnd with h1 | h1 <;> rcases hpen with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Or.inr h2
      · exact Or.inl h1
      · exact Or.inl h1
    have hmem_wx : ∀ z ∈ wx.support.tail, z ∈ S := fun z hz ↦
      List.mem_toFinset.mpr (((SimpleGraph.Walk.support_rotate w x hx_sup).perm.mem_iff).mp hz)
    rcases hor with h | h
    · exact hmem_wx _ (h ▸ SimpleGraph.Walk.snd_mem_tail_support hwx.not_nil)
    · have hmem_sup := wx.getVert_mem_support (wx.length - 1)
      rw [← List.cons_head_tail (wx.support_ne_nil), List.mem_cons] at hmem_sup
      rcases hmem_sup with heq | hmem_tail
      · have hpend : wx.getVert (wx.length - 1) = x := by simpa using heq
        have h3 := hwx.three_le_length
        rcases (hwx.getVert_endpoint_iff (by omega)).mp hpend with h0 | h0 <;> omega
      · exact hmem_wx _ (h ▸ hmem_tail)
  have hu_mem : u ∈ S := List.mem_toFinset.mpr (w.end_mem_tail_support hw.not_nil)
  have hall_nat : ∀ k : ℕ, u + Fin.ofNat 10 k ∈ S := by
    intro k
    induction k with
    | zero => simpa using hu_mem
    | succ k ih => rw [fin10_ofNat_succ, ← add_assoc, add_right_comm]; exact hstep _ ih
  have huniv : Finset.univ ⊆ S := fun y _ ↦ by
    have hy : y = u + Fin.ofNat 10 (y - u).val := by
      have h : Fin.ofNat 10 (y - u).val = y - u := Fin.ext (Nat.mod_eq_of_lt (y - u).isLt)
      rw [h, add_sub_cancel]
    rw [hy]
    exact hall_nat (y - u).val
  have h10 : 10 ≤ S.card := by simpa using Finset.card_le_card huniv
  omega

end GadgetWalkBounds

end Papers.arxiv_2108_06795

end
