module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13860.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Layer structure, distance preservation, and vertex contraction (Section 2)

This module formalizes Section 2 of Dębski, Piecyk, and Rzążewski (`arXiv:2104.13860`), including
the soundness of reduction rules R1–R2, the absence of edges between $V_1$ and $V_{\ge 3}$,
Proposition `prop:distance`, Corollary `cor:neighborhoods`, the $P_5$ diameter-4 sharpness example,
the closed-ball size bound $1 + \Delta^{d-1}$ for $d \in \{2, 3\}$, and vertex contraction used in
branching rule B3.

## Main results

* `Papers.arxiv_2104_13860.no_adj_layerOne_layerHigh`: no edge connects $V_1$ to $V_{\ge 3}$ in
  an R1-closed instance for any target graph satisfying `(P1)`.
* `Papers.arxiv_2104_13860.prop_distance_H`, `Papers.arxiv_2104_13860.prop_distance`:
  Proposition `prop:distance` (`main.tex:446-460`).
* `Papers.arxiv_2104_13860.cor_neighborhoods_H`, `Papers.arxiv_2104_13860.cor_neighborhoods`:
  Corollary `cor:neighborhoods` (`main.tex:466-470`).
* `Papers.arxiv_2104_13860.prop_distance_diam_four_counterexample`: the $P_5$ diameter-4
  counterexample (`main.tex:462-463`).
* `Papers.arxiv_2104_13860.card_closedBall_one_le`,
  `Papers.arxiv_2104_13860.card_closedBall_two_le`: ball size bounds
  $|N^{\le d-1}_G[v]| \le 1 + \Delta(G)^{d-1}$ for $d \in \{2, 3\}$.
* `Papers.arxiv_2104_13860.hasListHomomorphism_contractPair_iff` and
  `Papers.arxiv_2104_13860.ediam_contractPair_le`: correctness and diameter preservation of
  non-edge contraction (used in B3).
-/

public section

namespace Papers.arxiv_2104_13860

/-! ### Reduction-rule soundness and layer separation -/

section Reductions

variable {V C : Type*}

/-- Applying rule R1 at a singleton vertex `v` (pruning each neighbor's list to neighbors of `a`
in `H`) preserves `HasListHomomorphism`. -/
theorem hasListHomomorphism_r1_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : LoopGraph C) [DecidableRel H.Adj] (L : V → Finset C) {v : V} {a : C} (hv : L v = {a}) :
    HasListHomomorphism G H L ↔
      HasListHomomorphism G H
        (fun u => if G.Adj v u then (L u).filter (fun c => H.Adj a c) else L u) := by
  rw [hasListHomomorphism_iff, hasListHomomorphism_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [isListHomomorphism_iff] at hφ
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
    split_ifs with hvu
    · refine Finset.mem_filter.mpr ⟨hφ.2 u, ?_⟩
      have hφv : φ v = a := Finset.mem_singleton.mp (hv ▸ hφ.2 v)
      rw [← hφv]
      exact hφ.1 v u hvu
    · exact hφ.2 u
  · rintro ⟨φ, hφ⟩
    rw [isListHomomorphism_iff] at hφ
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨hφ.1, fun u => ?_⟩⟩
    have hu := hφ.2 u
    split_ifs at hu
    · exact (Finset.mem_filter.mp hu).1
    · exact hu

/-- Rule R2: if any vertex has an empty list, no list homomorphism exists. -/
theorem not_hasListHomomorphism_of_empty (G : SimpleGraph V) (H : LoopGraph C)
    (L : V → Finset C) {v : V} (hv : L v = ∅) :
    ¬ HasListHomomorphism G H L := by
  rw [hasListHomomorphism_iff]
  rintro ⟨φ, hφ⟩
  have hmem := (isListHomomorphism_iff.mp hφ).2 v
  rw [hv] at hmem
  exact Finset.notMem_empty (φ v) hmem

/-- In an R1-closed instance for a target graph `H` satisfying `(P1)`, every neighbor of a
singleton-list vertex `v ∈ V₁` has list size at most `2`. -/
theorem card_list_le_two_of_adj_layerOne {G : SimpleGraph V} {H : LoopGraph C}
    {L : V → Finset C} (hP1 : H.HasPropertyP1) (hR1 : IsR1Closed G H L)
    {v u : V} (hv : v ∈ layerOne L) (hvu : G.Adj v u) :
    (L u).card ≤ 2 := by
  rw [mem_layerOne] at hv
  rw [LoopGraph.hasPropertyP1_iff] at hP1
  rw [isR1Closed_iff] at hR1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hv
  let f : {c // c ∈ L u} → {w : C // H.Adj a w} :=
    fun c => ⟨c.1, hR1 v a ha u hvu c.1 c.2⟩
  have hfinj : Function.Injective f := fun c₁ c₂ h =>
    Subtype.ext (by simpa only [f, Subtype.mk.injEq] using h)
  have hle2 : ENat.card {c // c ∈ L u} ≤ 2 :=
    (ENat.card_le_card_of_injective hfinj).trans (hP1 a)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at hle2
  exact_mod_cast hle2

/-- No edge connects `V₁` to `V_{≥ 3}` in an R1-closed instance when `H` satisfies `(P1)`. -/
theorem no_adj_layerOne_layerHigh {G : SimpleGraph V} {H : LoopGraph C}
    {L : V → Finset C} (hP1 : H.HasPropertyP1) (hR1 : IsR1Closed G H L)
    {v u : V} (hv : v ∈ layerOne L) (hu : u ∈ layerHigh L) :
    ¬ G.Adj v u := by
  intro hvu
  have hle := card_list_le_two_of_adj_layerOne hP1 hR1 hv hvu
  rw [mem_layerHigh] at hu
  omega

/-- In a reduced instance for `H` satisfying `(P1)`, `N_G(V₁) ⊆ V₂` (`main.tex:443`). -/
theorem setOpenNeighborhood_layerOne_subset_layerTwo {G : SimpleGraph V} {H : LoopGraph C}
    {L : V → Finset C} (hP1 : H.HasPropertyP1) (hred : IsReducedH G H L) :
    setOpenNeighborhood G (layerOne L) ⊆ layerTwo L := by
  rw [isReducedH_iff] at hred
  intro u hu
  obtain ⟨⟨v, hv, hvu⟩, hu1⟩ := mem_setOpenNeighborhood.mp hu
  have hle : (L u).card ≤ 2 := card_list_le_two_of_adj_layerOne hP1 hred.1 hv hvu
  have hpos : 0 < (L u).card := Finset.card_pos.mpr (hred.2.1 u)
  rw [mem_layerOne] at hu1
  rw [mem_layerTwo]
  omega

end Reductions

/-! ### Proposition `prop:distance` and Corollary `cor:neighborhoods` -/

section DistanceAndNeighborhoods

variable {V C : Type*}

/-- Every walk in `G` whose support stays inside a vertex subset `S` lifts to a walk of equal
length in `G.induce S`. -/
private def liftWalkToInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v), (∀ x ∈ w.support, x ∈ S) →
      ∀ (hu : u ∈ S) (hv : v ∈ S), (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, hu, hv => by
    have heq : (⟨_, hu⟩ : S) = ⟨_, hv⟩ := Subtype.ext rfl
    exact heq ▸ .nil
  | u, v, .cons (v := z) huz w', hsupp, hu, hv =>
    have hz : z ∈ S := hsupp z (by simp [SimpleGraph.Walk.support_cons])
    have hsupp' : ∀ x ∈ w'.support, x ∈ S := fun x hx =>
      hsupp x (by simp [SimpleGraph.Walk.support_cons, hx])
    have hadj : (G.induce S).Adj ⟨u, hu⟩ ⟨z, hz⟩ := huz
    .cons hadj (liftWalkToInduce w' hsupp' hz hv)

private theorem length_liftWalkToInduce {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hsupp : ∀ x ∈ w.support, x ∈ S)
      (hu : u ∈ S) (hv : v ∈ S),
      (liftWalkToInduce w hsupp hu hv).length = w.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ w', hsupp, hu, hv => by
    simp only [liftWalkToInduce, SimpleGraph.Walk.length_cons]
    exact congrArg (· + 1) (length_liftWalkToInduce w' _ _ _)

/-- **Proposition `prop:distance` (general `List H-Coloring` form, `main.tex:446-460`)**:
In a reduced instance `(G, L)` of `List H-Coloring` where `H` satisfies `(P1)` and `G` has
diameter `d ≤ 3`, any two vertices `u, v ∈ V₂ ∪ V_{≥ 3}` either lie at distance at most `d` in
`G[V₂ ∪ V_{≥ 3}]` or satisfy `{u, v} ∩ V₂ ≠ ∅`. -/
theorem prop_distance_H {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C}
    {d : ℕ} (hP1 : H.HasPropertyP1) (hred : IsReducedH G H L)
    (hd : d ≤ 3) (hdiam : G.ediam ≤ d)
    {u v : V} (hu : u ∈ layerTwo L ∪ layerHigh L) (hv : v ∈ layerTwo L ∪ layerHigh L) :
    (G.induce (layerTwo L ∪ layerHigh L)).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ d ∨
      (u ∈ layerTwo L ∨ v ∈ layerTwo L) := by
  classical
  rw [isReducedH_iff] at hred
  by_cases huv2 : u ∈ layerTwo L ∨ v ∈ layerTwo L
  · exact Or.inr huv2
  · left
    push Not at huv2
    have hu3 : u ∈ layerHigh L := hu.resolve_left huv2.1
    have hv3 : v ∈ layerHigh L := hv.resolve_left huv2.2
    have hed : G.edist u v ≤ d := (G.edist_le_ediam).trans hdiam
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne
    have hwlen : w.length ≤ d := by
      have : (w.length : ℕ∞) ≤ d := hw ▸ hed
      exact_mod_cast this
    have hsupp : ∀ x ∈ w.support, x ∈ layerTwo L ∪ layerHigh L := by
      intro x hx
      by_contra hxnot
      have hpos : 0 < (L x).card := Finset.card_pos.mpr (hred.2.1 x)
      have hx1 : x ∈ layerOne L := by
        simp only [Set.mem_union, mem_layerTwo, mem_layerHigh, not_or] at hxnot
        rw [mem_layerOne]
        omega
      let w1 := w.takeUntil x hx
      let w2 := w.dropUntil x hx
      have hsum : w1.length + w2.length = w.length := by
        have hcat := congrArg SimpleGraph.Walk.length (w.take_spec hx)
        rw [SimpleGraph.Walk.length_append] at hcat
        exact hcat
      have hw1_ge : 2 ≤ w1.length := by
        cases hw1 : w1 with
        | nil =>
          have hcardu : 3 ≤ (L u).card := mem_layerHigh.mp hu3
          have hcardx : (L u).card = 1 := mem_layerOne.mp hx1
          omega
        | cons hadj rest =>
          cases rest with
          | nil =>
            exact absurd (G.symm.symm _ _ hadj) (no_adj_layerOne_layerHigh hP1 hred.1 hx1 hu3)
          | cons _ _ =>
            simp
      have hw2_ge : 2 ≤ w2.length := by
        cases hw2 : w2 with
        | nil =>
          have hcardv : 3 ≤ (L v).card := mem_layerHigh.mp hv3
          have hcardx : (L v).card = 1 := mem_layerOne.mp hx1
          omega
        | cons hadj rest =>
          cases rest with
          | nil =>
            exact absurd hadj (no_adj_layerOne_layerHigh hP1 hred.1 hx1 hv3)
          | cons _ _ =>
            simp
      omega
    let w' := liftWalkToInduce w hsupp hu hv
    calc (G.induce (layerTwo L ∪ layerHigh L)).edist ⟨u, hu⟩ ⟨v, hv⟩
        ≤ w'.length := SimpleGraph.edist_le w'
      _ = w.length := by rw [length_liftWalkToInduce]
      _ ≤ d := by exact_mod_cast hwlen

/-- **Proposition `prop:distance` (`main.tex:446-460`)** for `List 3-Coloring`. -/
theorem prop_distance {G : SimpleGraph V} {L : V → Finset (Fin 3)} {d : ℕ}
    (hred : IsReducedH G LoopGraph.K3 L) (hd : d ≤ 3) (hdiam : G.ediam ≤ d)
    {u v : V} (hu : u ∈ layerTwo L ∪ layerHigh L) (hv : v ∈ layerTwo L ∪ layerHigh L) :
    (G.induce (layerTwo L ∪ layerHigh L)).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ d ∨
      (u ∈ layerTwo L ∨ v ∈ layerTwo L) :=
  prop_distance_H LoopGraph.K3_hasPropertyP1 hred hd hdiam hu hv

/-- **Corollary `cor:neighborhoods` (general `List H-Coloring` form, `main.tex:466-470`)**:
In a reduced instance `(G, L)` where `H` satisfies `(P1)` and `G` has diameter `d ∈ {2, 3}`, for
every `v ∈ V_{≥ 3}`, the closed `(d - 1)`-ball around `v` in `G[V₂ ∪ V_{≥ 3}]` dominates `V_{≥ 3}`
in `G`. -/
theorem cor_neighborhoods_H {G : SimpleGraph V} {H : LoopGraph C} {L : V → Finset C}
    {d : ℕ} (hP1 : H.HasPropertyP1) (hred : IsReducedH G H L)
    (hd : d = 2 ∨ d = 3) (hdiam : G.ediam ≤ d) {v : V} (hv : v ∈ layerHigh L) :
    Dominates G
      (Subtype.val '' closedBall (G.induce (layerTwo L ∪ layerHigh L)) (d - 1) ⟨v, Or.inr hv⟩)
      (layerHigh L) := by
  rw [dominates_iff]
  intro u hu
  have hd3 : d ≤ 3 := by omega
  have hdist : (G.induce (layerTwo L ∪ layerHigh L)).edist ⟨v, Or.inr hv⟩ ⟨u, Or.inr hu⟩ ≤ d := by
    rcases prop_distance_H hP1 hred hd3 hdiam (Or.inr hv) (Or.inr hu) with h | h
    · exact h
    · exfalso
      rcases h with hv2 | hu2
      · have h1 := mem_layerHigh.mp hv
        have h2 := mem_layerTwo.mp hv2
        omega
      · have h1 := mem_layerHigh.mp hu
        have h2 := mem_layerTwo.mp hu2
        omega
  have hne : (G.induce (layerTwo L ∪ layerHigh L)).edist ⟨v, Or.inr hv⟩ ⟨u, Or.inr hu⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top d) hdist
  obtain ⟨w, hw⟩ := (G.induce (layerTwo L ∪ layerHigh L)).exists_walk_of_edist_ne_top hne
  have hwlen : w.length ≤ d := by
    have : (w.length : ℕ∞) ≤ d := hw ▸ hdist
    exact_mod_cast this
  by_cases hvu : v = u
  · subst hvu
    exact Or.inl ⟨⟨v, Or.inr hv⟩, self_mem_closedBall _ _ _, rfl⟩
  · have hrev_len : w.reverse.length ≤ d := by
      rw [SimpleGraph.Walk.length_reverse]
      exact hwlen
    generalize hwr : w.reverse = wr
    cases wr with
    | nil =>
      have hlen0 : w.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hwr
        simpa only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] using this
      cases w with
      | nil => exact absurd rfl hvu
      | cons _ _ => simp at hlen0
    | cons hadj rest =>
      rename_i x
      right
      have hlen_rest : rest.reverse.length ≤ d - 1 := by
        have h1 := congrArg SimpleGraph.Walk.length hwr
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
        rw [SimpleGraph.Walk.length_reverse]
        omega
      refine ⟨x.1, ⟨x, ?_, rfl⟩, G.symm.symm _ _ hadj⟩
      rw [mem_closedBall]
      exact (SimpleGraph.edist_le rest.reverse).trans (by exact_mod_cast hlen_rest)

/-- **Corollary `cor:neighborhoods` (`main.tex:466-470`)** for `List 3-Coloring`. -/
theorem cor_neighborhoods {G : SimpleGraph V} {L : V → Finset (Fin 3)} {d : ℕ}
    (hred : IsReducedH G LoopGraph.K3 L) (hd : d = 2 ∨ d = 3) (hdiam : G.ediam ≤ d)
    {v : V} (hv : v ∈ layerHigh L) :
    Dominates G
      (Subtype.val '' closedBall (G.induce (layerTwo L ∪ layerHigh L)) (d - 1) ⟨v, Or.inr hv⟩)
      (layerHigh L) :=
  cor_neighborhoods_H LoopGraph.K3_hasPropertyP1 hred hd hdiam hv

/-- **Diameter-4 sharpness remark (`main.tex:462-463`)**: on the 5-vertex path `P₅` (diameter 4)
with `V₁ = {v₂}`, `V₂ = {v₁, v₃}`, and `V₃ = {v₀, v₄}`, the instance is reduced yet the endpoints
`v₀, v₄ ∈ V₃` are disconnected in `P₅[V₂ ∪ V₃]`. -/
theorem prop_distance_diam_four_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (L : Fin 5 → Finset (Fin 3)),
      G.ediam = 4 ∧ IsReducedH G LoopGraph.K3 L ∧
      (0 : Fin 5) ∈ layerHigh L ∧ (4 : Fin 5) ∈ layerHigh L ∧
      ∀ (h0 : (0 : Fin 5) ∈ layerTwo L ∪ layerHigh L)
        (h4 : (4 : Fin 5) ∈ layerTwo L ∪ layerHigh L),
        ¬ (G.induce (layerTwo L ∪ layerHigh L)).Reachable ⟨0, h0⟩ ⟨4, h4⟩ := by
  let G : SimpleGraph (Fin 5) := (LoopGraph.path 5).toSimpleGraph
  let L : Fin 5 → Finset (Fin 3) := fun i =>
    if i.val = 2 then {0}
    else if i.val = 1 ∨ i.val = 3 then {1, 2}
    else {0, 1, 2}
  have h0 : (0 : Fin 5) ∈ layerHigh L := by
    rw [mem_layerHigh]; decide
  have h4 : (4 : Fin 5) ∈ layerHigh L := by
    rw [mem_layerHigh]; decide
  have hred : IsReducedH G LoopGraph.K3 L := by
    rw [isReducedH_iff]
    refine ⟨isR1Closed_iff.mpr ?_, ?_, ⟨0, mem_layerHigh.mp h0⟩⟩
    · intro v a hv u huv c hc
      have hcard : (L v).card = 1 := by rw [hv, Finset.card_singleton]
      have hv2 : v = 2 := by
        fin_cases v
        · simp [L] at hcard
        · simp [L] at hcard
        · rfl
        · simp [L] at hcard
        · simp [L] at hcard
      subst hv2
      have ha0 : a = 0 := by
        have h0in : (0 : Fin 3) ∈ ({a} : Finset (Fin 3)) := by
          rw [← hv]; simp [L]
        exact (Finset.mem_singleton.mp h0in).symm
      subst ha0
      have huv' : (2 : Fin 5) ≠ u ∧
          ((2 : Fin 5).val + 1 = u.val ∨ u.val + 1 = (2 : Fin 5).val) := by
        simpa only [G, LoopGraph.toSimpleGraph_adj, LoopGraph.path_adj] using huv
      have h2val : (2 : Fin 5).val = 2 := rfl
      have hu13 : u.val = 1 ∨ u.val = 3 := by omega
      have hLu : L u = {1, 2} := by
        rcases hu13 with h | h <;> simp [L, h]
      rw [hLu] at hc
      rw [LoopGraph.K3_adj]
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · decide
      · rw [Finset.mem_singleton.mp hc']
        decide
    · intro v
      fin_cases v <;> simp [L]
  have hediam : G.ediam = 4 := by
    have hle : G.ediam ≤ 4 := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      have hwalk : ∀ a b : Fin 5, a.val ≤ b.val → ∃ w : G.Walk a b, w.length = b.val - a.val := by
        intro a b hab
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
        induction k generalizing a with
        | zero =>
          have heq : a = b := Fin.ext (by omega)
          subst heq
          exact ⟨.nil, by simp⟩
        | succ k ih =>
          have hlt : a.val + 1 < 5 := by omega
          let a' : Fin 5 := ⟨a.val + 1, hlt⟩
          have hadj : G.Adj a a' := by
            rw [LoopGraph.toSimpleGraph_adj, LoopGraph.path_adj]
            exact ⟨Fin.ne_of_val_ne (by simp [a']), Or.inl rfl⟩
          obtain ⟨w', hw'⟩ := ih a' (by simp [a']; omega) (by simp [a']; omega)
          exact ⟨.cons hadj w', by simp [hw', a']; omega⟩
      rcases le_total u.val v.val with huv | hvu
      · obtain ⟨w, hw⟩ := hwalk u v huv
        exact (SimpleGraph.edist_le w).trans
          (by rw [hw]; exact_mod_cast (show v.val - u.val ≤ 4 by omega))
      · obtain ⟨w, hw⟩ := hwalk v u hvu
        rw [SimpleGraph.edist_comm]
        exact (SimpleGraph.edist_le w).trans
          (by rw [hw]; exact_mod_cast (show u.val - v.val ≤ 4 by omega))
    have hge : (4 : ℕ∞) ≤ G.ediam := by
      refine le_trans ?_ (G.edist_le_ediam (u := (0 : Fin 5)) (v := 4))
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      have hstep : ∀ {a b : Fin 5} (p : G.Walk a b), b.val ≤ a.val + p.length := by
        intro a b p
        induction p with
        | nil => omega
        | cons hadj _ ih =>
          have h1 : _ + 1 = _ ∨ _ + 1 = _ :=
            (LoopGraph.path_adj _ _).mp ((LoopGraph.toSimpleGraph_adj _ _ _).mp hadj).2
          simp only [SimpleGraph.Walk.length_cons]
          rcases h1 with h1 | h1 <;> omega
      have := hstep w
      simp only [Fin.val_zero, zero_add] at this
      have h4v : (4 : Fin 5).val = 4 := rfl
      rw [h4v] at this
      dsimp only
      exact_mod_cast this
    exact le_antisymm hle hge
  refine ⟨G, L, hediam, hred, h0, h4, ?_⟩
  intro h0' h4' hreach
  obtain ⟨w⟩ := hreach
  have hstay : ∀ {a b : ↑(layerTwo L ∪ layerHigh L)}
      (p : (G.induce (layerTwo L ∪ layerHigh L)).Walk a b), a.1.val < 2 → b.1.val < 2 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      have hyne : y.1 ≠ (2 : Fin 5) := by
        intro hy2
        have hy := y.2
        rw [hy2] at hy
        rcases hy with hy | hy
        · rw [mem_layerTwo] at hy; revert hy; simp [L]
        · rw [mem_layerHigh] at hy; revert hy; simp [L]
      have hadj : x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val :=
        (LoopGraph.path_adj _ _).mp ((LoopGraph.toSimpleGraph_adj _ _ _).mp hxy).2
      have hyne' : y.1.val ≠ 2 := fun h => hyne (Fin.ext h)
      omega
  have hstart : (⟨0, h0'⟩ : ↑(layerTwo L ∪ layerHigh L)).1.val < 2 := by
    change (0 : Fin 5).val < 2; decide
  have hend := hstay w hstart
  change (4 : Fin 5).val < 2 at hend
  have h4v : (4 : Fin 5).val = 4 := rfl
  omega

end DistanceAndNeighborhoods

/-! ### Closed-ball cardinality bound ($1 + \Delta^{d-1}$ for $d \in \{2, 3\}$) -/

section BallSize

variable {V : Type*} [Fintype V]

/-- For a finite graph with maximum degree at most `D`, the closed 1-ball around any vertex has
at most `1 + D` vertices. -/
theorem card_closedBall_one_le (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ x : V, G.degree x ≤ D) (v : V) :
    (Finset.univ.filter (fun u => G.edist v u ≤ 1)).card ≤ 1 + D := by
  classical
  have hsub : Finset.univ.filter (fun u => G.edist v u ≤ 1) ⊆ insert v (G.neighborFinset v) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by decide) hu
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne
      have hwlen : w.length ≤ 1 := by
        have : (w.length : ℕ∞) ≤ 1 := hw ▸ hu
        exact_mod_cast this
      cases w with
      | nil => exact absurd rfl huv
      | cons hadj rest =>
        cases rest with
        | nil => exact hadj
        | cons _ _ => simp at hwlen
  calc (Finset.univ.filter (fun u => G.edist v u ≤ 1)).card
      ≤ (insert v (G.neighborFinset v)).card := Finset.card_le_card hsub
    _ ≤ 1 + (G.neighborFinset v).card := by
        have := Finset.card_insert_le v (G.neighborFinset v)
        omega
    _ = 1 + G.degree v := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ 1 + D := Nat.add_le_add_left (hD v) 1

/-- For a finite graph with maximum degree at most `D`, the closed 2-ball around any vertex has
at most `1 + D ^ 2` vertices (`main.tex:505`). -/
theorem card_closedBall_two_le (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ x : V, G.degree x ≤ D) (v : V) :
    (Finset.univ.filter (fun u => G.edist v u ≤ 2)).card ≤ 1 + D ^ 2 := by
  classical
  let S := insert v (G.neighborFinset v ∪
    (G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v))
  have hsub : Finset.univ.filter (fun u => G.edist v u ≤ 2) ⊆ S := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases huv : u = v
    · exact Finset.mem_insert.mpr (Or.inl huv)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hne : G.edist v u ≠ ⊤ := ne_top_of_le_ne_top (by decide) hu
      obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne
      have hwlen : w.length ≤ 2 := by
        have : (w.length : ℕ∞) ≤ 2 := hw ▸ hu
        exact_mod_cast this
      cases w with
      | nil => exact absurd rfl huv
      | cons h1 rest =>
        cases rest with
        | nil =>
          exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G _ _).mpr h1)
        | cons h2 rest2 =>
          cases rest2 with
          | nil =>
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,
              (SimpleGraph.mem_neighborFinset G _ _).mpr h1,
              Finset.mem_erase.mpr ⟨huv, (SimpleGraph.mem_neighborFinset G _ _).mpr h2⟩⟩)
          | cons _ _ => simp at hwlen
  have hbi : ((G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)).card ≤
      (G.neighborFinset v).card * (D - 1) := by
    calc ((G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)).card
        ≤ ∑ x ∈ G.neighborFinset v, ((G.neighborFinset x).erase v).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ G.neighborFinset v, (D - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hvx : v ∈ G.neighborFinset x :=
            (SimpleGraph.mem_neighborFinset G _ _).mpr
              (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G _ _).mp hx))
          rw [Finset.card_erase_of_mem hvx, SimpleGraph.card_neighborFinset_eq_degree]
          have := hD x
          omega
      _ = (G.neighborFinset v).card * (D - 1) := by simp
  have hdegv : (G.neighborFinset v).card ≤ D := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hD v
  have hS : S.card ≤ 1 + (G.neighborFinset v).card + (G.neighborFinset v).card * (D - 1) := by
    calc S.card ≤ (G.neighborFinset v ∪
          (G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ (G.neighborFinset v).card +
          ((G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v)).card + 1 := by
            have := Finset.card_union_le (G.neighborFinset v)
              ((G.neighborFinset v).biUnion (fun x => (G.neighborFinset x).erase v))
            omega
      _ ≤ 1 + (G.neighborFinset v).card + (G.neighborFinset v).card * (D - 1) := by omega
  have hfinal : (G.neighborFinset v).card + (G.neighborFinset v).card * (D - 1) ≤ D ^ 2 := by
    cases D with
    | zero =>
      have : (G.neighborFinset v).card = 0 := by omega
      simp [this]
    | succ d =>
      simp only [Nat.add_sub_cancel]
      have hfactor : (G.neighborFinset v).card + (G.neighborFinset v).card * d =
          (G.neighborFinset v).card * (d + 1) := by ring
      rw [hfactor, sq]
      exact Nat.mul_le_mul_right (d + 1) hdegv
  exact (Finset.card_le_card hsub).trans (hS.trans (by omega))

end BallSize

/-! ### Non-edge vertex contraction (Branching rule B3) -/

section Contraction

variable {V C : Type*}

/-- Graph obtained by identifying two distinct vertices `u` and `v` into `u` (removing `v` and
connecting `u` to all neighbors of `v` other than `u`). -/
@[expose] def contractPair (G : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ v} where
  Adj x y :=
    x ≠ y ∧
      (G.Adj x.1 y.1 ∨ (x.1 = u ∧ G.Adj v y.1) ∨ (y.1 = u ∧ G.Adj v x.1))
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3
    · exact Or.inl (G.symm.symm _ _ h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Contracting two non-adjacent vertices `u, v` does not increase the extended diameter
(`main.tex:705`). -/
theorem ediam_contractPair_le (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (contractPair G u v).ediam ≤ G.ediam := by
  classical
  let q : V → {x : V // x ≠ v} := fun x =>
    if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  have hmap_adj : ∀ x y : V, G.Adj x y →
      q x = q y ∨ (contractPair G u v).Adj (q x) (q y) := by
    intro x y hxy
    by_cases hq : q x = q y
    · exact Or.inl hq
    · right
      refine ⟨hq, ?_⟩
      dsimp only [q]
      split_ifs with hx hy hy
      · subst hx; subst hy
        exact absurd hxy (G.loopless.irrefl _)
      · exact Or.inr (Or.inl ⟨rfl, hx ▸ hxy⟩)
      · exact Or.inr (Or.inr ⟨rfl, G.symm.symm _ _ (hy ▸ hxy)⟩)
      · exact Or.inl hxy
  have hwalk : ∀ {x y : V} (w : G.Walk x y),
      ∃ w' : (contractPair G u v).Walk (q x) (q y), w'.length ≤ w.length := by
    intro x y w
    induction w with
    | nil => exact ⟨.nil, le_rfl⟩
    | @cons a b c hab _ ih =>
      obtain ⟨w', hw'⟩ := ih
      rcases hmap_adj a b hab with hqeq | hadj
      · exact ⟨w'.copy hqeq.symm rfl, by simp; omega⟩
      · exact ⟨.cons hadj w', by simp; omega⟩
  rw [SimpleGraph.ediam_le_iff]
  intro a b
  have ha : q a.1 = a := by
    simp only [q, a.2, dite_false]
  have hb : q b.1 = b := by
    simp only [q, b.2, dite_false]
  by_cases htop : G.ediam = ⊤
  · simp [htop]
  · have hne : G.edist a.1 b.1 ≠ ⊤ := ne_top_of_le_ne_top htop (G.edist_le_ediam)
    obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne
    obtain ⟨w', hw'⟩ := hwalk w
    have hle : (contractPair G u v).edist (q a.1) (q b.1) ≤ G.edist a.1 b.1 := by
      rw [← hw]
      exact (SimpleGraph.edist_le w').trans (by exact_mod_cast hw')
    rw [ha, hb] at hle
    exact hle.trans G.edist_le_ediam

/-- A list homomorphism of `contractPair G u v` (with `u` given list `L u ∩ L v`) exists iff
`(G, L)` admits a list homomorphism assigning the same color to `u` and `v`. -/
theorem hasListHomomorphism_contractPair_iff [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) (H : LoopGraph C) (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    HasListHomomorphism (contractPair G u v) H
      (fun x => if x.1 = u then L u ∩ L v else L x.1) ↔
      ∃ φ : V → C, IsListHomomorphism G H L φ ∧ φ u = φ v := by
  rw [hasListHomomorphism_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [isListHomomorphism_iff] at hψ
    let φ : V → C := fun x => if hx : x = v then ψ ⟨u, huv⟩ else ψ ⟨x, hx⟩
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have hne : x ≠ y := G.ne_of_adj hxy
      dsimp only [φ]
      split_ifs with hx hy hy
      · exact absurd (hx.trans hy.symm) hne
      · have hyu : y ≠ u := fun h => hnadj (G.symm.symm _ _ (hx ▸ h ▸ hxy))
        exact hψ.1 ⟨u, huv⟩ ⟨y, hy⟩
          ⟨fun h => hyu (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hx ▸ hxy⟩)⟩
      · have hxu : x ≠ u := fun h => hnadj (h ▸ hy ▸ hxy)
        exact hψ.1 ⟨x, hx⟩ ⟨u, huv⟩
          ⟨fun h => hxu (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, G.symm.symm _ _ (hy ▸ hxy)⟩)⟩
      · exact hψ.1 ⟨x, hx⟩ ⟨y, hy⟩
          ⟨fun h => hne (congrArg Subtype.val h), Or.inl hxy⟩
    · intro x
      dsimp only [φ]
      split_ifs with hx
      · subst hx
        have h := hψ.2 ⟨u, huv⟩
        simp only [ite_true, Finset.mem_inter] at h
        exact h.2
      · have h := hψ.2 ⟨x, hx⟩
        by_cases hxu : x = u
        · subst hxu
          simp only [ite_true, Finset.mem_inter] at h
          exact h.1
        · simpa only [hxu, ite_false] using h
    · simp [φ, huv]
  · rintro ⟨φ, hφ, hφuv⟩
    rw [isListHomomorphism_iff] at hφ
    refine ⟨fun x => φ x.1, isListHomomorphism_iff.mpr ⟨?_, ?_⟩⟩
    · intro x y hxy
      rcases hxy.2 with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact hφ.1 x.1 y.1 h1
      · rw [hφuv]
        exact hφ.1 v y.1 h2
      · rw [hφuv]
        exact hφ.1 x.1 v (G.symm.symm _ _ h3)
    · intro x
      split_ifs with hxu
      · rw [hxu, Finset.mem_inter]
        exact ⟨hφ.2 u, hφuv ▸ hφ.2 v⟩
      · exact hφ.2 x.1

end Contraction

end Papers.arxiv_2104_13860
