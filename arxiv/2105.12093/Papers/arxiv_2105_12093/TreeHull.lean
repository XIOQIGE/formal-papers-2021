module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeVPT
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Tree Convex Hulls, Degree-3 Vertex Bounds, and Connected-Subtree Counting

This module establishes the structural and enumerative lemmas on finite trees used in Theorem
`thm:boundedspinetree` (`main.tex:584`) of `arXiv:2105.12093`:

* **Degree-3 vertex bound**: every finite tree `T` on `≥ 2` vertices has at most `|L(T)| - 2`
  vertices of degree at least `3` (`card_branchVertices_add_two_le_leaves`).
* **Tree convex hull & endpoint bound**: every nonempty connected induced subtree `S` of a tree
  `T` equals `treeHull T (treeEndpoints T S)` and has at most `max 1 |L(T)|` endpoints
  (`treeHull_endpoints_eq`, `card_endpoints_le_max_one_leaves`).
* **Connected-subtree counting**: a finite tree `T` has at most `|V(T)| ^ (max 1 |L(T)|)`
  nonempty connected induced subtrees (`card_connectedSubtrees_le_pow`), yielding the bounds
  `≤ n ^ (2 * d_G - 3)` (`d_G > 2`) and `≤ n ^ (2 * d_G - 2)` (`d_G ≥ 2`) on `spineTree G`
  (`card_connectedSubtrees_spineTree_le`).

## Main definitions

* `connectedSubtrees`: the finset of all nonempty vertex subsets inducing a connected subgraph.
* `treeHull`: the convex hull in a tree `T` of a vertex subset `A`.
* `treeEndpoints`: the vertices of `S` having degree at most `1` in `T[S]`.

## Main results

* `sum_degrees_of_isTree`, `card_branchVertices_add_two_le_leaves`.
* `treeHull_mem_connectedSubtrees`, `treeHull_endpoints_eq`, `card_endpoints_le_max_one_leaves`.
* `card_connectedSubtrees_le_pow`, `card_connectedSubtrees_spineTree_le`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Degree-3 Vertex Bound (`main.tex:584`) -/

/-- Degree-sum identity on any finite tree: `∑ v, deg v = 2 * (|V| - 1)`. -/
theorem sum_degrees_of_isTree {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    have : DecidableRel T.Adj := Classical.decRel _
    ∑ v : W, T.degree v = 2 * (Fintype.card W - 1) := by
  classical
  have h1 := T.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
  omega

/-- **Degree-3 vertex bound** (`main.tex:584`): a finite tree `T` on at least `2` vertices has at
most `|L(T)| - 2` vertices of degree at least `3`. -/
theorem card_branchVertices_add_two_le_leaves {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card W) :
    have : DecidableRel T.Adj := Classical.decRel _
    (Finset.univ.filter fun v : W => 3 ≤ T.degree v).card + 2 ≤ (treeLeaves T).card := by
  classical
  have hpt : ∀ v : W, 2 + (if 3 ≤ T.degree v then 1 else 0) ≤
      T.degree v + (if v ∈ treeLeaves T then 1 else 0) := by
    intro v
    have hpos := degree_pos_of_isTree hT hcard v
    by_cases h1 : v ∈ treeLeaves T
    · have hd1 : T.degree v = 1 := mem_treeLeaves_iff.mp h1
      simp only [h1, ↓reduceIte, hd1]
      split_ifs <;> omega
    · have hne1 : T.degree v ≠ 1 := fun h => h1 (mem_treeLeaves_iff.mpr h)
      simp only [h1, ↓reduceIte]
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_boole, Nat.cast_id] at hsum
  have hdeg := sum_degrees_of_isTree hT
  have hleaf : (Finset.univ.filter fun v : W => v ∈ treeLeaves T).card = (treeLeaves T).card := by
    congr 1; ext v; simp
  rw [hdeg, hleaf] at hsum
  omega

/-! ### Connected Subtrees and Tree Convex Hulls (`main.tex:584`) -/

/-- The finset of all nonempty vertex subsets `S ⊆ W` inducing a connected subgraph of `T`. -/
noncomputable def connectedSubtrees {W : Type u} [Fintype W] (T : SimpleGraph W) :
    Finset (Finset W) := by
  classical
  exact Finset.univ.filter fun S : Finset W => S.Nonempty ∧ (T.induce (S : Set W)).Connected

/-- Membership characterization for `connectedSubtrees`. -/
theorem mem_connectedSubtrees_iff {W : Type u} [Fintype W] {T : SimpleGraph W} {S : Finset W} :
    S ∈ connectedSubtrees T ↔ S.Nonempty ∧ (T.induce (S : Set W)).Connected := by
  classical
  simp [connectedSubtrees]

/-- The tree convex hull of a vertex subset `A ⊆ W`: all vertices lying on a simple path in `T`
between two vertices of `A`. -/
noncomputable def treeHull {W : Type u} [Fintype W] (T : SimpleGraph W) (A : Finset W) :
    Finset W := by
  classical
  exact Finset.univ.filter fun w : W =>
    ∃ u ∈ A, ∃ v ∈ A, ∃ p : T.Walk u v, p.IsPath ∧ w ∈ p.support

/-- Membership characterization for `treeHull`. -/
theorem mem_treeHull_iff {W : Type u} [Fintype W] {T : SimpleGraph W} {A : Finset W} {w : W} :
    w ∈ treeHull T A ↔ ∃ u ∈ A, ∃ v ∈ A, ∃ p : T.Walk u v, p.IsPath ∧ w ∈ p.support := by
  classical
  simp [treeHull]

/-- Endpoints of a vertex subset `S` in `T`: vertices of `S` with degree at most `1` in `T[S]`. -/
noncomputable def treeEndpoints {W : Type u} (T : SimpleGraph W) (S : Finset W) :
    Finset W := by
  classical
  exact S.filter fun v => ∃ hv : v ∈ S, (T.induce (S : Set W)).degree ⟨v, hv⟩ ≤ 1

/-- Membership characterization for `treeEndpoints`. -/
theorem mem_treeEndpoints_iff {W : Type u} {T : SimpleGraph W} {S : Finset W} {v : W}
    [DecidableRel (T.induce (S : Set W)).Adj] :
    v ∈ treeEndpoints T S ↔ ∃ hv : v ∈ S, (T.induce (S : Set W)).degree ⟨v, hv⟩ ≤ 1 := by
  classical
  simp only [treeEndpoints, Finset.mem_filter]
  constructor
  · rintro ⟨_, hv, hdeg⟩
    exact ⟨hv, by convert hdeg⟩
  · rintro ⟨hv, hdeg⟩
    exact ⟨hv, hv, by convert hdeg⟩

/-- A subset `A` is always contained in its `treeHull`. -/
theorem subset_treeHull {W : Type u} [Fintype W] {T : SimpleGraph W} (A : Finset W) :
    A ⊆ treeHull T A := fun u hu =>
  mem_treeHull_iff.mpr ⟨u, hu, u, hu, Walk.nil, Walk.IsPath.nil, by simp⟩

/-- In a tree `T`, the convex hull of any nonempty subset `A` is a connected subtree. -/
theorem treeHull_mem_connectedSubtrees {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {A : Finset W} (hA : A.Nonempty) :
    treeHull T A ∈ connectedSubtrees T := by
  classical
  rw [mem_connectedSubtrees_iff]
  obtain ⟨u₀, hu₀⟩ := hA
  have hu₀_mem : u₀ ∈ treeHull T A := subset_treeHull A hu₀
  refine ⟨⟨u₀, hu₀_mem⟩, { preconnected := fun x y => ?_, nonempty := ⟨⟨u₀, hu₀_mem⟩⟩ }⟩
  have hwalk_in : ∀ {a b : W} (q : T.Walk a b) (hq : ∀ z ∈ q.support, z ∈ treeHull T A),
      (T.induce (treeHull T A : Set W)).Reachable
        ⟨a, hq a (Walk.start_mem_support q)⟩ ⟨b, hq b (Walk.end_mem_support q)⟩ := by
    intro a b q hq
    induction q with
    | nil => exact Reachable.refl _
    | @cons a c b hac q' ih =>
      have ha : a ∈ treeHull T A := hq a (Walk.start_mem_support _)
      have hc : c ∈ treeHull T A := hq c (by simp)
      have hstep : (T.induce (treeHull T A : Set W)).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
      exact hstep.reachable.trans (ih fun z hz => hq z (by simp [hz]))
  have hreach_from_u₀ : ∀ z : {v : W // v ∈ (treeHull T A : Set W)},
      (T.induce (treeHull T A : Set W)).Reachable ⟨u₀, hu₀_mem⟩ z := by
    intro z
    obtain ⟨u, hu, v, hv, p, hp, hz_supp⟩ := mem_treeHull_iff.mp z.2
    obtain ⟨q0⟩ := hT.connected u₀ u
    let p0 := q0.toPath
    have hp0_in : ∀ w ∈ p0.1.support, w ∈ treeHull T A := fun w hw =>
      mem_treeHull_iff.mpr ⟨u₀, hu₀, u, hu, p0.1, p0.2, hw⟩
    have hp_in : ∀ w ∈ p.support, w ∈ treeHull T A := fun w hw =>
      mem_treeHull_iff.mpr ⟨u, hu, v, hv, p, hp, hw⟩
    have h1 : (T.induce (treeHull T A : Set W)).Reachable ⟨u₀, hu₀_mem⟩
        ⟨u, subset_treeHull A hu⟩ := hwalk_in p0.1 hp0_in
    let p_uz := p.takeUntil z.1 hz_supp
    have hp_uz_in : ∀ w ∈ p_uz.support, w ∈ treeHull T A := fun w hw =>
      hp_in w (Walk.support_takeUntil_subset_support p hz_supp hw)
    have h2 : (T.induce (treeHull T A : Set W)).Reachable ⟨u, subset_treeHull A hu⟩ z :=
      hwalk_in p_uz hp_uz_in
    exact h1.trans h2
  exact (hreach_from_u₀ x).symm.trans (hreach_from_u₀ y)

/-- In a tree `T`, a simple path `p` from `u` to `v` cannot be extended to a neighbor `z` of `u`
that already appears on `p` (unless `z` is the immediate successor of `u` on `p`). -/
private lemma not_mem_support_of_adj_ne_snd {W : Type u} {T : SimpleGraph W}
    (hAcyc : T.IsAcyclic) {u v z : W} (p : T.Walk u v) (hp : p.IsPath)
    (huz : T.Adj u z) (hne : ∀ {c : W} (huc : T.Adj u c) (q : T.Walk c v),
      p = Walk.cons huc q → z ≠ c) :
    z ∉ p.support := by
  classical
  intro hmem
  let q := p.takeUntil z hmem
  have hq_path : q.IsPath := hp.takeUntil hmem
  have h1 : (⟨q, hq_path⟩ : T.Path u z) = ⟨huz.toWalk, Walk.IsPath.cons Walk.IsPath.nil
      (by simp [huz.ne])⟩ := (hAcyc.subsingleton_path u z).elim _ _
  have hq_eq : q = huz.toWalk := congrArg Subtype.val h1
  cases p with
  | nil =>
    have : z = u := by simpa using hmem
    exact huz.ne this.symm
  | @cons _ c _ huc rest =>
    have hzc : z ≠ c := hne huc rest rfl
    have hzu : z ≠ u := huz.ne.symm
    have hmem_rest : z ∈ rest.support := by
      simp only [Walk.support_cons, List.mem_cons] at hmem
      exact hmem.resolve_left hzu
    have hq_cons : q = Walk.cons huc (rest.takeUntil z hmem_rest) := by
      change (Walk.cons huc rest).takeUntil z hmem = _
      simp [Walk.takeUntil, hzu.symm]
    rw [hq_cons] at hq_eq
    have hlen := congrArg Walk.length hq_eq
    simp only [Walk.length_cons, Adj.toWalk, Walk.length_nil] at hlen
    have hzero : (rest.takeUntil z hmem_rest).length = 0 := by omega
    cases hrt : rest.takeUntil z hmem_rest with
    | nil => exact hzc rfl
    | cons _ _ => simp [hrt] at hzero

/-- Every nonempty connected induced subtree `S` of a tree `T` equals the tree convex hull of its
endpoint set `treeEndpoints T S`. -/
theorem treeHull_endpoints_eq {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {S : Finset W} (hS : S ∈ connectedSubtrees T) :
    treeHull T (treeEndpoints T S) = S := by
  classical
  set TS := T.induce (S : Set W)
  rcases mem_connectedSubtrees_iff.mp hS with ⟨_, hS_conn⟩
  have hTS_tree : TS.IsTree := isTree_induce_of_connected hT hS_conn
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, v, hv, p, hp, hw_supp⟩ := mem_treeHull_iff.mp hw
    have huS : u ∈ S := (mem_treeEndpoints_iff.mp hu).1
    have hvS : v ∈ S := (mem_treeEndpoints_iff.mp hv).1
    obtain ⟨qS⟩ := hS_conn ⟨u, huS⟩ ⟨v, hvS⟩
    let pS := qS.toPath
    let emb : TS →g T := ⟨Subtype.val, fun h => h⟩
    have hmap_path : (pS.1.map emb).IsPath := pS.2.map Subtype.val_injective
    have heq : (⟨p, hp⟩ : T.Path u v) = ⟨pS.1.map emb, hmap_path⟩ :=
      (hT.isAcyclic.subsingleton_path u v).elim _ _
    have hp_eq : p = pS.1.map emb := congrArg Subtype.val heq
    rw [hp_eq, Walk.support_map] at hw_supp
    rcases List.mem_map.mp hw_supp with ⟨x, _, rfl⟩
    exact x.2
  · intro hwS
    let V_S := {v : W // v ∈ (S : Set W)}
    let pathOf : ∀ (a b : V_S), TS.Path a b := fun a b => (hS_conn a b).some.toPath
    let P_w : Finset (V_S × V_S) :=
      Finset.univ.filter fun uv => (⟨w, hwS⟩ : V_S) ∈ (pathOf uv.1 uv.2).1.support
    have hP_ne : P_w.Nonempty := ⟨(⟨w, hwS⟩, ⟨w, hwS⟩), by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hnil : pathOf ⟨w, hwS⟩ ⟨w, hwS⟩ = ⟨Walk.nil, Walk.IsPath.nil⟩ :=
        (hTS_tree.isAcyclic.subsingleton_path _ _).elim _ _
      rw [hnil]; simp⟩
    obtain ⟨⟨u, v⟩, huv_mem, hmax⟩ :=
      Finset.exists_max_image P_w (fun uv => (pathOf uv.1 uv.2).1.length) hP_ne
    have hw_on : (⟨w, hwS⟩ : V_S) ∈ (pathOf u v).1.support :=
      (Finset.mem_filter.mp huv_mem).2
    have hdeg_le1 : ∀ {a b : V_S} (p : TS.Path a b),
        (⟨w, hwS⟩ : V_S) ∈ p.1.support →
        (∀ c d : V_S, (⟨w, hwS⟩ : V_S) ∈ (pathOf c d).1.support →
          (pathOf c d).1.length ≤ p.1.length) →
        TS.degree a ≤ 1 := by
      intro a b p hwp hpm
      by_contra hgt
      have hge2 : 2 ≤ TS.degree a := by omega
      have hne_ext : ∃ z : V_S, TS.Adj a z ∧ z ∉ p.1.support := by
        cases hp1 : p.1 with
        | nil =>
          have hcard_pos : 0 < (TS.neighborFinset a).card := by rw [← SimpleGraph.degree]; omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
          have haz : TS.Adj a z := (TS.mem_neighborFinset a z).mp hz
          exact ⟨z, haz, by simp [haz.ne.symm]⟩
        | @cons _ c _ hac rest =>
          have hcard2 : 2 ≤ (TS.neighborFinset a).card := by rw [← SimpleGraph.degree]; exact hge2
          have hex : ∃ z ∈ TS.neighborFinset a, z ≠ c := by
            by_contra hall
            push Not at hall
            have hsub : TS.neighborFinset a ⊆ {c} := fun z hz =>
              Finset.mem_singleton.mpr (hall z hz)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c)
            omega
          obtain ⟨z, hz, hzc⟩ := hex
          have haz : TS.Adj a z := (TS.mem_neighborFinset a z).mp hz
          refine ⟨z, haz, ?_⟩
          rw [← hp1]
          refine not_mem_support_of_adj_ne_snd hTS_tree.isAcyclic p.1 p.2 haz ?_
          intro c' _ _ hpeq
          rw [hp1] at hpeq
          cases hpeq
          exact hzc
      obtain ⟨z, haz, hz_not⟩ := hne_ext
      let p' : TS.Path z b := ⟨Walk.cons haz.symm p.1, Walk.IsPath.cons p.2 hz_not⟩
      have hpeq : pathOf z b = p' := (hTS_tree.isAcyclic.subsingleton_path _ _).elim _ _
      have hw_on' : (⟨w, hwS⟩ : V_S) ∈ (pathOf z b).1.support := by
        rw [hpeq]; simp [p', hwp]
      have hlen_le := hpm z b hw_on'
      rw [hpeq] at hlen_le
      simp only [p', Walk.length_cons] at hlen_le
      omega
    have hu_deg : TS.degree u ≤ 1 := hdeg_le1 (pathOf u v) hw_on fun c d hcd =>
      hmax (c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd⟩)
    have hv_deg : TS.degree v ≤ 1 := by
      let prev : TS.Path v u := ⟨(pathOf u v).1.reverse, (pathOf u v).2.reverse⟩
      have hw_rev : (⟨w, hwS⟩ : V_S) ∈ prev.1.support := by simp [prev, hw_on]
      refine hdeg_le1 prev hw_rev fun c d hcd => ?_
      have := hmax (c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd⟩)
      simpa [prev] using this
    have hu_L : u.1 ∈ treeEndpoints T S := mem_treeEndpoints_iff.mpr ⟨u.2, hu_deg⟩
    have hv_L : v.1 ∈ treeEndpoints T S := mem_treeEndpoints_iff.mpr ⟨v.2, hv_deg⟩
    let emb : TS →g T := ⟨Subtype.val, fun h => h⟩
    refine mem_treeHull_iff.mpr ⟨u.1, hu_L, v.1, hv_L, (pathOf u v).1.map emb,
      (pathOf u v).2.map Subtype.val_injective, ?_⟩
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨w, hwS⟩, hw_on, rfl⟩

/-- Every nonempty connected induced subtree `S` of a finite tree `T` has at most
`max 1 (treeLeaves T).card` endpoints (`deg_{T[S]} ≤ 1`). -/
theorem card_endpoints_le_max_one_leaves {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) {S : Finset W} (hS : S ∈ connectedSubtrees T) :
    (treeEndpoints T S).card ≤ max 1 (treeLeaves T).card := by
  classical
  set TS := T.induce (S : Set W)
  set L_S := treeEndpoints T S
  rcases mem_connectedSubtrees_iff.mp hS with ⟨_, hS_conn⟩
  by_cases hS1 : S.card ≤ 1
  · have hsub : L_S ⊆ S := fun v hv => (mem_treeEndpoints_iff.mp hv).1
    exact ((Finset.card_le_card hsub).trans hS1).trans (le_max_left _ _)
  · have hS2 : 2 ≤ S.card := by omega
    have hW2 : 2 ≤ Fintype.card W := hS2.trans ((Finset.card_le_univ S).trans_eq Finset.card_univ)
    let pathT : ∀ (a b : W), T.Path a b := fun a b => (hT.connected a b).some.toPath
    have hex_leaf : ∀ u ∈ L_S, ∃ ℓ ∈ treeLeaves T,
        ∀ y ∈ (pathT u ℓ).1.support, y ∈ S → y = u := by
      intro u hu
      obtain ⟨huS, hu_degS⟩ := mem_treeEndpoints_iff.mp hu
      let Q_u : Finset W := Finset.univ.filter fun x => ∀ y ∈ (pathT u x).1.support, y ∈ S → y = u
      have hQ_ne : Q_u.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy _ => by
        have hnil : pathT u u = ⟨Walk.nil, Walk.IsPath.nil⟩ :=
          (hT.isAcyclic.subsingleton_path u u).elim _ _
        rw [hnil] at hy; simpa using hy⟩⟩
      obtain ⟨ℓ, hℓ_mem, hmax⟩ := Finset.exists_max_image Q_u (fun x => (pathT u x).1.length) hQ_ne
      have hℓ_prop : ∀ y ∈ (pathT u ℓ).1.support, y ∈ S → y = u := (Finset.mem_filter.mp hℓ_mem).2
      refine ⟨ℓ, mem_treeLeaves_iff.mpr ?_, hℓ_prop⟩
      have hdeg_pos : 1 ≤ T.degree ℓ := degree_pos_of_isTree hT hW2 ℓ
      by_contra hne1
      have hdeg2 : 2 ≤ T.degree ℓ := by omega
      by_cases hℓu : ℓ = u
      · subst hℓu
        have hex_out : ∃ z : W, T.Adj ℓ z ∧ z ∉ S := by
          by_contra hall
          push Not at hall
          have hsub : (T.neighborFinset ℓ).card ≤ (TS.neighborFinset ⟨ℓ, huS⟩).card := by
            refine Finset.card_le_card_of_injOn
              (fun z => if hz : z ∈ S then ⟨z, hz⟩ else ⟨ℓ, huS⟩) ?_ ?_
            · intro z hz
              have h_adj : T.Adj ℓ z := (T.mem_neighborFinset ℓ z).mp hz
              have hzS : z ∈ S := hall z h_adj
              simp only [hzS, ↓reduceDIte]
              exact (TS.mem_neighborFinset ⟨ℓ, huS⟩ ⟨z, hzS⟩).mpr h_adj
            · intro z₁ hz₁ z₂ hz₂ heq
              have hz₁S : z₁ ∈ S := hall z₁ ((T.mem_neighborFinset ℓ z₁).mp hz₁)
              have hz₂S : z₂ ∈ S := hall z₂ ((T.mem_neighborFinset ℓ z₂).mp hz₂)
              simp only [hz₁S, hz₂S, ↓reduceDIte] at heq
              exact congrArg Subtype.val heq
          rw [SimpleGraph.degree] at hdeg2 hu_degS
          change (TS.neighborFinset ⟨ℓ, huS⟩).card ≤ 1 at hu_degS
          omega
        obtain ⟨z, hℓz, hzS⟩ := hex_out
        let pz : T.Path ℓ z := ⟨hℓz.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by simp [hℓz.ne])⟩
        have hpeq : pathT ℓ z = pz := (hT.isAcyclic.subsingleton_path ℓ z).elim _ _
        have hzQ : z ∈ Q_u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hyS => ?_⟩
          rw [hpeq] at hy
          simp only [pz, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · rfl
          · exact absurd hyS hzS
        have hle := hmax z hzQ
        have hnil : pathT ℓ ℓ = ⟨Walk.nil, Walk.IsPath.nil⟩ :=
          (hT.isAcyclic.subsingleton_path ℓ ℓ).elim _ _
        rw [hpeq, hnil] at hle
        simp [pz] at hle
      · have hℓ_notS : ℓ ∉ S := fun h => hℓu (hℓ_prop ℓ (Walk.end_mem_support _) h)
        let prevPath : T.Path ℓ u := ⟨(pathT u ℓ).1.reverse, (pathT u ℓ).2.reverse⟩
        have hex_z : ∃ z : W, T.Adj ℓ z ∧ z ∉ prevPath.1.support := by
          cases hp : prevPath.1 with
          | nil => exact absurd rfl hℓu
          | @cons _ c _ hℓc rest =>
            have hcard2 : 2 ≤ (T.neighborFinset ℓ).card := by rw [← SimpleGraph.degree]; exact hdeg2
            have hex : ∃ z ∈ T.neighborFinset ℓ, z ≠ c := by
              by_contra hall
              push Not at hall
              have hsub : T.neighborFinset ℓ ⊆ {c} := fun z hz =>
                Finset.mem_singleton.mpr (hall z hz)
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c)
              omega
            obtain ⟨z, hz, hzc⟩ := hex
            have hℓz : T.Adj ℓ z := (T.mem_neighborFinset ℓ z).mp hz
            refine ⟨z, hℓz, ?_⟩
            rw [← hp]
            refine not_mem_support_of_adj_ne_snd hT.isAcyclic prevPath.1 prevPath.2 hℓz ?_
            intro c' _ _ hpeq
            rw [hp] at hpeq; cases hpeq; exact hzc
        obtain ⟨z, hℓz, hz_not⟩ := hex_z
        let extRev : T.Path z u :=
          ⟨Walk.cons hℓz.symm prevPath.1, Walk.IsPath.cons prevPath.2 hz_not⟩
        let extFwd : T.Path u z := ⟨extRev.1.reverse, extRev.2.reverse⟩
        have hpeq : pathT u z = extFwd := (hT.isAcyclic.subsingleton_path u z).elim _ _
        have hsupp_ext : ∀ y ∈ extFwd.1.support, y = z ∨ y ∈ (pathT u ℓ).1.support := by
          intro y hy
          simp only [extFwd, extRev, prevPath, Walk.support_reverse, List.mem_reverse,
            Walk.support_cons, List.mem_cons] at hy
          exact hy
        have hz_notS : z ∉ S := by
          intro hzS
          obtain ⟨qS⟩ := hS_conn ⟨u, huS⟩ ⟨z, hzS⟩
          let emb : TS →g T := ⟨Subtype.val, fun h => h⟩
          have hmap : (qS.toPath.1.map emb).IsPath := qS.toPath.2.map Subtype.val_injective
          have heq' : extFwd = ⟨qS.toPath.1.map emb, hmap⟩ :=
            (hT.isAcyclic.subsingleton_path u z).elim _ _
          have hℓ_in : ℓ ∈ extFwd.1.support := by simp [extFwd, extRev, prevPath]
          rw [congrArg Subtype.val heq', Walk.support_map] at hℓ_in
          rcases List.mem_map.mp hℓ_in with ⟨x, _, hx⟩
          exact hℓ_notS (hx ▸ x.2)
        have hzQ : z ∈ Q_u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy hyS => ?_⟩
          rw [hpeq] at hy
          rcases hsupp_ext y hy with rfl | hy'
          · exact absurd hyS hz_notS
          · exact hℓ_prop y hy' hyS
        have hle := hmax z hzQ
        rw [hpeq] at hle
        simp only [extFwd, extRev, prevPath, Walk.length_reverse, Walk.length_cons] at hle
        omega
    choose f hf_leaf hf_prop using hex_leaf
    have hcard_le : L_S.card ≤ (treeLeaves T).card := by
      refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ L_S then f u hu else u) ?_ ?_
      · intro u hu
        have hu' : u ∈ L_S := hu
        change (if hu : u ∈ L_S then f u hu else u) ∈ treeLeaves T
        simp only [hu', ↓reduceDIte]
        exact hf_leaf u hu'
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' : u₁ ∈ L_S := hu₁
        have hu₂' : u₂ ∈ L_S := hu₂
        dsimp only at heq
        simp only [hu₁', hu₂', ↓reduceDIte] at heq
        by_contra hne
        set ℓ := f u₁ hu₁'
        have h1 := hf_prop u₁ hu₁'
        have h2 : ∀ y ∈ (pathT u₂ ℓ).1.support, y ∈ S → y = u₂ := heq ▸ hf_prop u₂ hu₂'
        let w12 : T.Walk u₁ u₂ := (pathT u₁ ℓ).1.append (pathT u₂ ℓ).1.reverse
        let q12 : T.Path u₁ u₂ := w12.toPath
        obtain ⟨qS⟩ := hS_conn ⟨u₁, (mem_treeEndpoints_iff.mp hu₁').1⟩
          ⟨u₂, (mem_treeEndpoints_iff.mp hu₂').1⟩
        let emb : TS →g T := ⟨Subtype.val, fun h => h⟩
        have hmap : (qS.toPath.1.map emb).IsPath := qS.toPath.2.map Subtype.val_injective
        have hq_eq : q12 = ⟨qS.toPath.1.map emb, hmap⟩ :=
          (hT.isAcyclic.subsingleton_path u₁ u₂).elim _ _
        have hq_in_S : ∀ y ∈ q12.1.support, y ∈ S := by
          intro y hy
          rw [congrArg Subtype.val hq_eq, Walk.support_map] at hy
          rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
          exact x.2
        have hq_only : ∀ y ∈ q12.1.support, y = u₁ ∨ y = u₂ := by
          intro y hy
          have hyw : y ∈ w12.support := Walk.support_toPath_subset_support w12 hy
          have hyS : y ∈ S := hq_in_S y hy
          rw [Walk.support_append, List.mem_append] at hyw
          rcases hyw with h | h
          · exact Or.inl (h1 y h hyS)
          · have hy2 : y ∈ (pathT u₂ ℓ).1.reverse.support := List.mem_of_mem_tail h
            exact Or.inr (h2 y (by simpa using hy2) hyS)
        have h_edge_in : s(u₁, u₂) ∈ q12.1.edges := by
          cases hq : q12.1 with
          | nil => exact absurd rfl hne
          | @cons _ c _ hu1c rest =>
            have hc_supp : c ∈ q12.1.support := by rw [hq]; simp
            have hc_eq : c = u₂ := (hq_only c hc_supp).resolve_left hu1c.ne.symm
            subst hc_eq
            simp
        have h_edge_w : s(u₁, u₂) ∈ w12.edges := Walk.edges_toPath_subset_edges w12 h_edge_in
        rw [Walk.edges_append, List.mem_append] at h_edge_w
        rcases h_edge_w with h_e1 | h_e2
        · have hu2_supp : u₂ ∈ (pathT u₁ ℓ).1.support :=
            Walk.snd_mem_support_of_mem_edges _ h_e1
          exact hne (h1 u₂ hu2_supp (mem_treeEndpoints_iff.mp hu₂').1).symm
        · rw [Walk.edges_reverse, List.mem_reverse] at h_e2
          have hu1_supp : u₁ ∈ (pathT u₂ ℓ).1.support :=
            Walk.fst_mem_support_of_mem_edges _ h_e2
          exact hne (h2 u₁ hu1_supp (mem_treeEndpoints_iff.mp hu₁').1)
    exact hcard_le.trans (le_max_right _ _)

/-- **Connected-subtree counting theorem** (`main.tex:584`): a finite tree `T` on `|W|` vertices
with `d = |L(T)|` leaves has at most `|W| ^ (max 1 d)` nonempty connected induced subtrees. -/
theorem card_connectedSubtrees_le_pow {W : Type u} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsTree) :
    (connectedSubtrees T).card ≤ (Fintype.card W) ^ (max 1 (treeLeaves T).card) := by
  classical
  set k := max 1 (treeLeaves T).card
  let Φ : (Fin k → W) → Finset W := fun t => treeHull T (Finset.univ.image t)
  have hsurj : Set.SurjOn Φ (Finset.univ : Finset (Fin k → W))
      (connectedSubtrees T : Set (Finset W)) := by
    intro S hS
    have hS' : S ∈ connectedSubtrees T := hS
    set L_S := treeEndpoints T S
    have hL_hull : treeHull T L_S = S := treeHull_endpoints_eq hT hS'
    have hL_le : L_S.card ≤ k := card_endpoints_le_max_one_leaves hT hS'
    have hL_ne : L_S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hS_ne : S.Nonempty := (mem_connectedSubtrees_iff.mp hS').1
      have : treeHull T (∅ : Finset W) = ∅ := by
        ext w; simp [mem_treeHull_iff]
      rw [hempty, this] at hL_hull
      exact hS_ne.ne_empty hL_hull.symm
    obtain ⟨u₀, hu₀⟩ := hL_ne
    let l := L_S.toList
    have hl_len : l.length = L_S.card := Finset.length_toList L_S
    let t : Fin k → W := fun i => l.getD i.1 u₀
    refine ⟨t, Finset.mem_univ t, ?_⟩
    have himg : Finset.univ.image t = L_S := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, t]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < l.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact Finset.mem_toList.mp (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact hu₀
      · intro hv
        have hv_l : v ∈ l := Finset.mem_toList.mpr hv
        obtain ⟨idx, hidx, hv_eq⟩ := List.getElem_of_mem hv_l
        refine ⟨⟨idx, lt_of_lt_of_le hidx (hl_len ▸ hL_le)⟩, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx, hv_eq]
    dsimp only [Φ]
    rw [himg, hL_hull]
  have hle := Finset.card_le_card_of_surjOn Φ hsurj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle

/-- **Spine-tree connected-subtree bounds** (`main.tex:584`): for any finite tree `G` on `n ≥ 3`
vertices with spine tree `G' = spineTree G` having `d = spineLeafCount G` leaves, the number `N` of
nonempty connected induced subtrees of `G'` satisfies:
- `N ≤ n ^ max 1 d`,
- `N ≤ n ^ (2 * d - 3)` whenever `2 < d`, and
- `N ≤ n ^ (2 * d - 2)` whenever `2 ≤ d`. -/
theorem card_connectedSubtrees_spineTree_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    let N := (connectedSubtrees (spineTree G)).card
    let n := Fintype.card V
    let d := spineLeafCount G
    N ≤ n ^ max 1 d ∧ (2 < d → N ≤ n ^ (2 * d - 3)) ∧ (2 ≤ d → N ≤ n ^ (2 * d - 2)) := by
  classical
  intro N n d
  have hsp_tree : (spineTree G).IsTree := spineTree_isTree hTree hcard
  have h1 : N ≤ (Fintype.card {v : V // v ∈ spineVertices G}) ^ max 1 d := by
    rw [show d = (treeLeaves (spineTree G)).card from spineLeafCount_eq_card G]
    exact card_connectedSubtrees_le_pow hsp_tree
  have hsp_le : Fintype.card {v : V // v ∈ spineVertices G} ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans_eq Finset.card_univ
  have hmain : N ≤ n ^ max 1 d := h1.trans (Nat.pow_le_pow_left hsp_le _)
  have hn1 : 1 ≤ n := by omega
  refine ⟨hmain, fun hd3 => ?_, fun hd2 => ?_⟩
  · exact hmain.trans (Nat.pow_le_pow_right hn1 (by omega))
  · exact hmain.trans (Nat.pow_le_pow_right hn1 (by omega))

end Papers.arxiv_2105_12093
