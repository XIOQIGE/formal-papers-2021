module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Pandey, Vibha Sahlot, "Role
   Coloring Bipartite Graphs", arXiv:2102.01124, https://arxiv.org/abs/2102.01124. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2102_01124.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1): Role Graph $R$, Counterexample to `main.tex:653-664`, and Fixed NO-Gadgets

Defines the looped $2$-vertex role graph `roleK2Loop` (`main.tex:653-654`), the intermediate
extension gadget `paperExtension` (`main.tex:654`), and proves `paperExtension_counterexample_C8`,
showing that the $8$-cycle $C_8$ is connected, bipartite, $2$-regular, and not
`roleK2Loop`-role colorable, yet `paperExtension cycle8 0` is `roleK2Loop`-role colorable (and
hence $2$-role colorable). Also constructs the fixed connected NO-instances `k2NoGraph` and
`triNoGraph` used in the repaired Section 5 reductions.

## Main definitions

* `Papers.arxiv_2102_01124.roleK2Loop`
* `Papers.arxiv_2102_01124.paperExtension`
* `Papers.arxiv_2102_01124.cycle8`

## Main results

* `Papers.arxiv_2102_01124.paperExtension_counterexample_C8`
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity

/-! ### The role graph $R = K_2$ with one self-loop (`main.tex:653-654`) -/

/-- The $2$-vertex role graph with one edge and a self-loop at `0`:
`V = {0, 1}`, `E = {(0, 0), (0, 1), (1, 0)}` (`main.tex:653-654`, where `0` encodes role `1` and
`1` encodes role `2`). -/
@[expose] def roleK2Loop : RoleGraph (Fin 2) where
  Adj a b := a = 0 ∨ b = 0
  symm _ _ h := h.symm

/-- The looped role `0` in `roleK2Loop` is adjacent to every role in `Fin 2`. -/
theorem roleK2Loop_neighborSet_zero : roleK2Loop.neighborSet 0 = Set.univ := by
  ext c; simp [RoleGraph.mem_neighborSet, roleK2Loop]

/-- The unlooped role `1` in `roleK2Loop` is adjacent only to role `0`. -/
theorem roleK2Loop_neighborSet_one : roleK2Loop.neighborSet 1 = {0} := by
  ext c
  simp only [RoleGraph.mem_neighborSet, roleK2Loop, Set.mem_singleton_iff]
  fin_cases c <;> decide

/-! ### Counterexample to the intermediate reduction gadget of `main.tex:653-664` -/

/-- The intermediate extension `G'` constructed in the proof of Theorem 5.1 (`main.tex:654`):
add three fresh vertices `a` (`0`), `b` (`1`), `c` (`2`) to `G` and edges `(a, b)`, `(a, c)`,
`(x, a)`, `(x, b)` at a base vertex `x ∈ V(G)`. -/
@[expose] def paperExtension {V : Type*} (G : SimpleGraph V) (x : V) :
    SimpleGraph (V ⊕ Fin 3) where
  Adj u v :=
    match u, v with
    | Sum.inl p, Sum.inl q => G.Adj p q
    | Sum.inl p, Sum.inr i => p = x ∧ (i = 0 ∨ i = 1)
    | Sum.inr i, Sum.inl p => p = x ∧ (i = 0 ∨ i = 1)
    | Sum.inr i, Sum.inr j => (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl p => exact G.loopless.irrefl p h
    | inr i => fin_cases i <;> simp at h⟩

/-- The $8$-cycle graph $C_8$ on `Fin 8`. -/
@[expose] def cycle8 : SimpleGraph (Fin 8) where
  Adj i j := (i.val + 1) % 8 = j.val ∨ (j.val + 1) % 8 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by have := i.isLt; rcases h with h | h <;> omega⟩

/-- **Counterexample to the intermediate reduction claim in `main.tex:653-664`**:
the $8$-cycle $C_8$ is connected, bipartite, and $2$-regular (non-degenerate), and has NO
`roleK2Loop`-role coloring, yet `paperExtension cycle8 0` admits a `roleK2Loop`-role coloring
(and therefore a $2$-role coloring). -/
theorem paperExtension_counterexample_C8 :
    cycle8.Connected ∧
      cycle8.IsBipartite ∧
      (∀ i : Fin 8, (cycle8.neighborSet i).ncard = 2) ∧
      ¬HasRRoleColoring cycle8 roleK2Loop ∧
      HasRRoleColoring (paperExtension cycle8 0) roleK2Loop ∧
      HasKRoleColoring (paperExtension cycle8 0) 2 := by
  have hconn : cycle8.Connected := by
    have hstep : ∀ k : ℕ, (hk : k < 8) → cycle8.Reachable 0 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        have hadj : cycle8.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
          Or.inl (by simp [Nat.mod_eq_of_lt hk])
        exact (ih (by omega)).trans hadj.reachable
    exact ⟨fun u v ↦ (hstep u.val u.isLt).symm.trans (hstep v.val v.isLt)⟩
  have hbip : cycle8.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro i j hij hEq
    have hmod : i.val % 2 = j.val % 2 := congrArg Fin.val hEq
    have := i.isLt; have := j.isLt
    rcases hij with h | h <;> omega
  have hadj_succ : ∀ i : Fin 8, cycle8.Adj i (i + 1) := by
    intro i; left; revert i; decide
  have hadj_pred : ∀ i : Fin 8, cycle8.Adj i (i - 1) := by
    intro i; right; revert i; decide
  have hN : ∀ i : Fin 8, cycle8.neighborSet i = {i - 1, i + 1} := fun i ↦ by
    ext j
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    change ((i.val + 1) % 8 = j.val ∨ (j.val + 1) % 8 = i.val) ↔ j = i - 1 ∨ j = i + 1
    revert i j; decide
  have hdeg : ∀ i : Fin 8, (cycle8.neighborSet i).ncard = 2 := fun i ↦ by
    rw [hN i, Set.ncard_pair]
    revert i; decide
  have hno : ¬HasRRoleColoring cycle8 roleK2Loop := by
    rintro ⟨α, hsurj, hrole⟩
    have hstep3 : ∀ i : Fin 8, α i = 1 → α (i + 1) = 0 ∧ α (i + 3) = 1 := by
      intro i hi1
      have h1 : α (i + 1) = 0 := by
        have hmem : α (i + 1) ∈ roleK2Loop.neighborSet (α i) := by
          rw [← hrole i]; exact ⟨i + 1, hadj_succ i, rfl⟩
        rw [hi1, roleK2Loop_neighborSet_one, Set.mem_singleton_iff] at hmem
        exact hmem
      have h2 : α (i + 2) = 0 := by
        have h0mem : (0 : Fin 2) ∈ α '' cycle8.neighborSet (i + 1) := by
          rw [hrole (i + 1), h1, roleK2Loop_neighborSet_zero]; trivial
        obtain ⟨w, hw, hαw⟩ := h0mem
        rw [hN (i + 1)] at hw
        have hsub : i + 1 - 1 = i := by fin_cases i <;> decide
        have hadd : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
        rw [hsub, hadd] at hw
        rcases hw with rfl | rfl
        · exact absurd (hi1.symm.trans hαw) (by decide)
        · exact hαw
      have h3 : α (i + 3) = 1 := by
        have h1mem : (1 : Fin 2) ∈ α '' cycle8.neighborSet (i + 2) := by
          rw [hrole (i + 2), h2, roleK2Loop_neighborSet_zero]; trivial
        obtain ⟨w, hw, hαw⟩ := h1mem
        rw [hN (i + 2)] at hw
        have hsub : i + 2 - 1 = i + 1 := by fin_cases i <;> decide
        have hadd : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
        rw [hsub, hadd] at hw
        rcases hw with rfl | rfl
        · exact absurd (h1.symm.trans hαw) (by decide)
        · exact hαw
      exact ⟨h1, h3⟩
    obtain ⟨i, hi1⟩ := hsurj 1
    have ⟨h1, h3⟩ := hstep3 i hi1
    have h6 : α (i + 6) = 1 := by
      have := (hstep3 (i + 3) h3).2
      have heq : i + 3 + 3 = i + 6 := by fin_cases i <;> decide
      rwa [heq] at this
    have h9 : α (i + 1) = 1 := by
      have := (hstep3 (i + 6) h6).2
      have heq : i + 6 + 3 = i + 1 := by fin_cases i <;> decide
      rwa [heq] at this
    exact absurd (h1.symm.trans h9) (by decide)
  have hyes : HasRRoleColoring (paperExtension cycle8 0) roleK2Loop := by
    let α : Fin 8 ⊕ Fin 3 → Fin 2 := fun v ↦
      match v with
      | Sum.inl 0 => 0
      | Sum.inl 1 => 1
      | Sum.inl 2 => 0
      | Sum.inl 3 => 0
      | Sum.inl 4 => 1
      | Sum.inl 5 => 0
      | Sum.inl 6 => 0
      | Sum.inl 7 => 1
      | Sum.inr 0 => 0
      | Sum.inr 1 => 1
      | Sum.inr 2 => 1
    refine ⟨α, ?_, ?_⟩
    · intro c
      fin_cases c
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inl 1, rfl⟩
    · intro v
      ext c
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet,
        Sum.exists, paperExtension, cycle8, roleK2Loop]
      cases v with
      | inl i => fin_cases i <;> fin_cases c <;> decide
      | inr j => fin_cases j <;> fin_cases c <;> decide
  exact ⟨hconn, hbip, hdeg, hno, hyes, hyes.imp fun _ h ↦ h.isKRoleColoring⟩


namespace SatReduction

open Cslib.Complexity

/-- Fixed connected bipartite NO-instance for `roleK2Loop`-role coloring (`K_2`). -/
@[expose] def k2NoGraph : Graph := ⟨[0, 1], [(0, 1)]⟩

/-- Fixed connected 1-vertex- and 1-edge-almost-bipartite NO-instance for $2$-role coloring:
triangle `0 - 1 - 2 - 0`, leaf `3 - 0`, and pendant $P_3$ `4 - 5 - 6 - 0`. -/
@[expose] def triNoGraph : Graph :=
  ⟨[0, 1, 2, 3, 4, 5, 6], [(0, 1), (1, 2), (0, 2), (0, 3), (0, 6), (6, 5), (5, 4)]⟩

/-! #### Basic properties of `k2NoGraph` and `triNoGraph` -/

/-- `k2NoGraph` is connected. -/
theorem k2NoGraph_connected : k2NoGraph.induced.Connected := by
  have h01 : k2NoGraph.induced.Adj ⟨0, by simp [k2NoGraph]⟩ ⟨1, by simp [k2NoGraph]⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [k2NoGraph])⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, by simp [k2NoGraph]⟩⟩ }
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  simp only [k2NoGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact .refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact .refl _

/-- `k2NoGraph` is bipartite. -/
theorem k2NoGraph_isBipartite : k2NoGraph.induced.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v.1 = 0 then 0 else 1) ?_⟩
  intro u v huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  rcases huv.2 with h | h <;> simp only [k2NoGraph, List.mem_singleton, Prod.mk.injEq] at h
  · rcases h with ⟨h1, h2⟩; simp [h1, h2]
  · rcases h with ⟨h1, h2⟩; simp [h1, h2]

/-- `k2NoGraph` (`K_2`) admits no `roleK2Loop`-role coloring. -/
theorem k2NoGraph_not_roleK2Loop : ¬HasRRoleColoring k2NoGraph.induced roleK2Loop := by
  rintro ⟨α, hsurj, hrole⟩
  have h0 : (0 : ℕ) ∈ k2NoGraph.vertices := by simp [k2NoGraph]
  have h1 : (1 : ℕ) ∈ k2NoGraph.vertices := by simp [k2NoGraph]
  have h01 : k2NoGraph.induced.Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; exact ⟨by simp, Or.inl (by simp [k2NoGraph])⟩
  have hN0 : k2NoGraph.induced.neighborSet ⟨0, h0⟩ = {⟨1, h1⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨hne, h | h⟩ <;> simp only [k2NoGraph, List.mem_singleton, Prod.mk.injEq] at h
      · exact h.2
      · omega
    · rintro rfl; exact ⟨by simp, Or.inl (by simp [k2NoGraph])⟩
  have hN1 : k2NoGraph.induced.neighborSet ⟨1, h1⟩ = {⟨0, h0⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨hne, h | h⟩ <;> simp only [k2NoGraph, List.mem_singleton, Prod.mk.injEq] at h
      · omega
      · exact h.1
    · rintro rfl; exact ⟨by simp, Or.inr (by simp [k2NoGraph])⟩
  obtain ⟨v, hv0⟩ := hsurj 0
  have hcard : (roleK2Loop.neighborSet 0).Nonempty := ⟨0, Or.inl rfl⟩
  have hv_mem := v.2
  simp only [k2NoGraph, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
  rcases hv_mem with hEq | hEq
  · have : v = ⟨0, h0⟩ := Subtype.ext hEq
    subst this
    have hS := hrole ⟨0, h0⟩
    rw [hv0, roleK2Loop_neighborSet_zero, hN0, Set.image_singleton] at hS
    have h0in : (0 : Fin 2) ∈ ({α ⟨1, h1⟩} : Set (Fin 2)) := hS.symm ▸ Set.mem_univ 0
    have h1in : (1 : Fin 2) ∈ ({α ⟨1, h1⟩} : Set (Fin 2)) := hS.symm ▸ Set.mem_univ 1
    exact absurd ((Set.mem_singleton_iff.mp h0in).trans (Set.mem_singleton_iff.mp h1in).symm)
      (by decide)
  · have : v = ⟨1, h1⟩ := Subtype.ext hEq
    subst this
    have hS := hrole ⟨1, h1⟩
    rw [hv0, roleK2Loop_neighborSet_zero, hN1, Set.image_singleton] at hS
    have h0in : (0 : Fin 2) ∈ ({α ⟨0, h0⟩} : Set (Fin 2)) := hS.symm ▸ Set.mem_univ 0
    have h1in : (1 : Fin 2) ∈ ({α ⟨0, h0⟩} : Set (Fin 2)) := hS.symm ▸ Set.mem_univ 1
    exact absurd ((Set.mem_singleton_iff.mp h0in).trans (Set.mem_singleton_iff.mp h1in).symm)
      (by decide)

/-- `triNoGraph` is connected. -/
theorem triNoGraph_connected : triNoGraph.induced.Connected := by
  have hadj : ∀ a b : ℕ, (a, b) ∈ triNoGraph.edges →
      ∀ (ha : a ∈ triNoGraph.vertices) (hb : b ∈ triNoGraph.vertices), a ≠ b →
        triNoGraph.induced.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b h ha hb hne ↦ by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]; exact ⟨hne, Or.inl h⟩
  have h0 : 0 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h1 : 1 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h2 : 2 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h3 : 3 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h4 : 4 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h5 : 5 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h6 : 6 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h01 := hadj 0 1 (by simp [triNoGraph]) h0 h1 (by decide)
  have h02 := hadj 0 2 (by simp [triNoGraph]) h0 h2 (by decide)
  have h03 := hadj 0 3 (by simp [triNoGraph]) h0 h3 (by decide)
  have h06 := hadj 0 6 (by simp [triNoGraph]) h0 h6 (by decide)
  have h65 := hadj 6 5 (by simp [triNoGraph]) h6 h5 (by decide)
  have h54 := hadj 5 4 (by simp [triNoGraph]) h5 h4 (by decide)
  have hto : ∀ v : {x // x ∈ triNoGraph.vertices}, triNoGraph.induced.Reachable v ⟨0, h0⟩ := by
    rintro ⟨v, hv⟩
    simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl _
    · exact h01.symm.reachable
    · exact h02.symm.reachable
    · exact h03.symm.reachable
    · exact h54.symm.reachable.trans (h65.symm.reachable.trans h06.symm.reachable)
    · exact h65.symm.reachable.trans h06.symm.reachable
    · exact h06.symm.reachable
  exact { preconnected := fun u v ↦ (hto u).trans (hto v).symm, nonempty := ⟨⟨0, h0⟩⟩ }

/-- Deleting vertex `2` from `triNoGraph` leaves a bipartite graph. -/
theorem triNoGraph_almostBipartiteVertex {d : ℕ} (hd : 1 ≤ d) :
    IsAlmostBipartiteVertex d triNoGraph.induced := by
  have h2 : 2 ∈ triNoGraph.vertices := by simp [triNoGraph]
  refine ⟨{⟨2, h2⟩}, by simp [hd], ⟨SimpleGraph.Coloring.mk
    (fun v ↦ if v.1.1 = 0 ∨ v.1.1 = 5 then 0 else 1) ?_⟩⟩
  rintro ⟨⟨u, hu⟩, hu2⟩ ⟨⟨v, hv⟩, hv2⟩ huv
  have hu2' : u ≠ 2 := fun h ↦ hu2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext h)))
  have hv2' : v ≠ 2 := fun h ↦ hv2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (Subtype.ext h)))
  rw [SimpleGraph.induce_adj, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  rcases huv.2 with h | h <;>
    simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    simp_all

/-- Deleting edge `(1, 2)` from `triNoGraph` leaves a bipartite graph. -/
theorem triNoGraph_almostBipartiteEdge {d : ℕ} (hd : 1 ≤ d) :
    IsAlmostBipartiteEdge d triNoGraph.induced := by
  have h1 : 1 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h2 : 2 ∈ triNoGraph.vertices := by simp [triNoGraph]
  refine ⟨{s(⟨1, h1⟩, ⟨2, h2⟩)}, by simp [hd], ⟨SimpleGraph.Coloring.mk
    (fun v ↦ if v.1 = 0 ∨ v.1 = 5 then 0 else 1) ?_⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  rw [SimpleGraph.deleteEdges_adj] at huv
  obtain ⟨hadj, hnot⟩ := huv
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
  rcases hadj.2 with h | h <;>
    simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    try (dsimp; decide)
  · exfalso; apply hnot; simp
  · exfalso; apply hnot; simp

/-- `triNoGraph` admits no $2$-role coloring. -/
theorem triNoGraph_not_two_role_colorable :
    ¬HasKRoleColoring triNoGraph.induced 2 := by
  classical
  rintro ⟨α, hα⟩
  have h0 : 0 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h1 : 1 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h2 : 2 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h3 : 3 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h4 : 4 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h5 : 5 ∈ triNoGraph.vertices := by simp [triNoGraph]
  have h6 : 6 ∈ triNoGraph.vertices := by simp [triNoGraph]
  let R := inducedRoleGraph triNoGraph.induced α
  have hR : IsRRoleColoring triNoGraph.induced R α := hα.isRRoleColoring_inducedRoleGraph
  have hRconn : R.Connected := hα.connected_inducedRoleGraph triNoGraph_connected
  have hN3 : triNoGraph.induced.neighborSet ⟨3, h3⟩ = {⟨0, h0⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨_, h | h⟩ <;>
        simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ <;> omega
    · rintro rfl; exact ⟨by decide, Or.inr (by simp [triNoGraph])⟩
  have hN4 : triNoGraph.induced.neighborSet ⟨4, h4⟩ = {⟨5, h5⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨_, h | h⟩ <;>
        simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ <;> omega
    · rintro rfl; exact ⟨by decide, Or.inr (by simp [triNoGraph])⟩
  have hN5 : triNoGraph.induced.neighborSet ⟨5, h5⟩ = {⟨4, h4⟩, ⟨6, h6⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨_, h | h⟩ <;>
        simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by decide, Or.inl (by simp [triNoGraph])⟩
      · exact ⟨by decide, Or.inr (by simp [triNoGraph])⟩
  have hN6 : triNoGraph.induced.neighborSet ⟨6, h6⟩ = {⟨5, h5⟩, ⟨0, h0⟩} := by
    ext ⟨x, hx⟩
    simp only [SimpleGraph.mem_neighborSet, Graph.induced_adj, Graph.toSimpleGraph_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨_, h | h⟩ <;>
        simp only [triNoGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by decide, Or.inl (by simp [triNoGraph])⟩
      · exact ⟨by decide, Or.inr (by simp [triNoGraph])⟩
  let c0 := α ⟨0, h0⟩
  let c1 := α ⟨3, h3⟩
  have hRN1 : R.neighborSet c1 = {c0} :=
    hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton hN3
  have hne : c1 ≠ c0 := R.ne_of_neighborSet_eq_singleton hRconn hRN1
  have h0loop : R.Adj c0 c0 := by
    by_contra hno
    have hloopless : ∀ a : Fin 2, ¬R.Adj a a := fun a ↦ by
      have ha : a = c0 ∨ a = c1 := by
        have := a.isLt; have := c0.isLt; have := c1.isLt
        have hne' : c1.val ≠ c0.val := fun h ↦ hne (Fin.ext h)
        rcases (by omega : a.val = c0.val ∨ a.val = c1.val) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases ha with rfl | rfl
      · exact hno
      · intro h; exact hne (Set.mem_singleton_iff.mp (hRN1 ▸ h))
    have h01 : triNoGraph.induced.Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      exact ⟨by simp, Or.inl (by simp [triNoGraph])⟩
    have h12 : triNoGraph.induced.Adj ⟨1, h1⟩ ⟨2, h2⟩ := by
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      exact ⟨by simp, Or.inl (by simp [triNoGraph])⟩
    have h02 : triNoGraph.induced.Adj ⟨0, h0⟩ ⟨2, h2⟩ := by
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
      exact ⟨by simp, Or.inl (by simp [triNoGraph])⟩
    have hne01 : α ⟨0, h0⟩ ≠ α ⟨1, h1⟩ := fun h ↦ hloopless _ ⟨_, _, h01, rfl, h.symm⟩
    have hne12 : α ⟨1, h1⟩ ≠ α ⟨2, h2⟩ := fun h ↦ hloopless _ ⟨_, _, h12, rfl, h.symm⟩
    have hne02 : α ⟨0, h0⟩ ≠ α ⟨2, h2⟩ := fun h ↦ hloopless _ ⟨_, _, h02, rfl, h.symm⟩
    have := (α ⟨0, h0⟩).isLt; have := (α ⟨1, h1⟩).isLt; have := (α ⟨2, h2⟩).isLt
    have e1 : (α ⟨0, h0⟩).val ≠ (α ⟨1, h1⟩).val := fun h ↦ hne01 (Fin.ext h)
    have e2 : (α ⟨1, h1⟩).val ≠ (α ⟨2, h2⟩).val := fun h ↦ hne12 (Fin.ext h)
    have e3 : (α ⟨0, h0⟩).val ≠ (α ⟨2, h2⟩).val := fun h ↦ hne02 (Fin.ext h)
    omega
  have hRN0 : R.neighborSet c0 = {c0, c1} := by
    ext x
    simp only [RoleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hx : x = c0 ∨ x = c1 := by
      have := x.isLt; have := c0.isLt; have := c1.isLt
      have hne' : c1.val ≠ c0.val := fun h ↦ hne (Fin.ext h)
      rcases (by omega : x.val = c0.val ∨ x.val = c1.val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hx with rfl | rfl
    · simp [h0loop]
    · have h01 : R.Adj c0 c1 := R.symm (by change c0 ∈ R.neighborSet c1; rw [hRN1]; rfl)
      simp [h01]
  have hRN4 : R.neighborSet (α ⟨4, h4⟩) = {α ⟨5, h5⟩} :=
    hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton hN4
  have hα4 : α ⟨4, h4⟩ = c1 := by
    by_contra h40
    have hEq : α ⟨4, h4⟩ = c0 := by
      have := (α ⟨4, h4⟩).isLt; have := c0.isLt; have := c1.isLt
      have h1' : (α ⟨4, h4⟩).val ≠ c1.val := fun h ↦ h40 (Fin.ext h)
      have h2' : c1.val ≠ c0.val := fun h ↦ hne (Fin.ext h)
      exact Fin.ext (by omega)
    rw [hEq, hRN0] at hRN4
    have h0in : c0 = α ⟨5, h5⟩ := Set.mem_singleton_iff.mp (hRN4 ▸ Or.inl rfl)
    have h1in : c1 = α ⟨5, h5⟩ := Set.mem_singleton_iff.mp (hRN4 ▸ Or.inr rfl)
    exact hne (h1in.trans h0in.symm)
  have hα5 : α ⟨5, h5⟩ = c0 := by
    rw [hα4, hRN1] at hRN4
    exact (Set.singleton_eq_singleton_iff.mp hRN4).symm
  have hRN5 := hR.neighborSet_eq_pair_of_neighborSet_eq_pair hN5
  rw [hα5, hα4, hRN0] at hRN5
  have hα6 : α ⟨6, h6⟩ = c0 := by
    have h0in : c0 ∈ ({c1, α ⟨6, h6⟩} : Set (Fin 2)) := hRN5 ▸ Or.inl rfl
    rcases h0in with h | h
    · exact (hne h.symm).elim
    · exact h.symm
  have hRN6 := hR.neighborSet_eq_pair_of_neighborSet_eq_pair hN6
  rw [hα6, hα5, hRN0] at hRN6
  have h1in : c1 ∈ ({c0, c0} : Set (Fin 2)) := hRN6 ▸ Or.inr rfl
  rcases h1in with h | h <;> exact hne h


end SatReduction

end Papers.arxiv_2102_01124
