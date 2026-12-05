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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Section 4: $3$-Role Coloring Bipartite Chain Graphs

Formalization of Section 4 (`main.tex:528-590`) of Sukanya Pandey and Vibha Sahlot,
*Role Coloring Bipartite Graphs* (`arXiv:2102.01124`):

* **Definition equivalence** (`main.tex:530`): a bipartite graph is a chain graph (neighborhoods
  in each partition are linearly ordered by inclusion) if and only if it is induced-$2K_2$-free.
* **Theorem 4.1 (structural characterization)** (`\label{thm:bichain}`, `main.tex:538-547`): a
  finite bipartite chain graph $G = (X, Y, E)$ with $|X \cup Y| \ge 3$ admits a $3$-role coloring
  if and only if at least one of the five structural conditions holds (including the complete
  converse for both $P_4$ and the double-star subcase $|X| = 2, |Y| > 2, |Y \setminus P_Y| = 1$).

## Main results

* `Papers.arxiv_2102_01124.isBipartiteChainWith_iff_isInducedTwoK2Free`
* `Papers.arxiv_2102_01124.isBipartiteChain_iff_isBipartite_and_isInducedTwoK2Free`
* `Papers.arxiv_2102_01124.hasKRoleColoring_three_iff_of_isBipartiteChainWith` (Theorem 4.1)
-/

public section

namespace Papers.arxiv_2102_01124

universe u

/-! ### Definition equivalence: chain bipartitions and induced-$2K_2$-freeness (`main.tex:530`) -/

/-- A bipartition `(X, Y)` of `G` is a chain bipartition iff `G` is induced-$2K_2$-free
(`main.tex:530`). -/
theorem isBipartiteChainWith_iff_isInducedTwoK2Free {V : Type u} {G : SimpleGraph V} {X Y : Set V}
    (hbip : IsBipartition G X Y) :
    IsBipartiteChainWith G X Y ↔ IsInducedTwoK2Free G := by
  have hdisj : Disjoint X Y := hbip.1.1
  have hXind : ∀ a ∈ X, ∀ b ∈ X, ¬G.Adj a b := fun a ha b hb hadj ↦ by
    rcases hbip.1.2 hadj with ⟨_, hby⟩ | ⟨hay, _⟩
    · exact Set.disjoint_left.mp hdisj hb hby
    · exact Set.disjoint_left.mp hdisj ha hay
  have hYind : ∀ a ∈ Y, ∀ b ∈ Y, ¬G.Adj a b := fun a ha b hb hadj ↦ by
    rcases hbip.1.2 hadj with ⟨hax, _⟩ | ⟨_, hbx⟩
    · exact Set.disjoint_left.mp hdisj hax ha
    · exact Set.disjoint_left.mp hdisj hbx hb
  constructor
  · intro ⟨_, hchain⟩ a b c d hac had hbc hbd hab hcd
    rcases hbip.1.2 hab with ⟨haX, hbY⟩ | ⟨haY, hbX⟩ <;>
      rcases hbip.1.2 hcd with ⟨hcX, hdY⟩ | ⟨hcY, hdX⟩
    · rcases hchain.1 a haX c hcX with hsub | hsub
      · exact Or.inr (Or.inr (Or.inl (SimpleGraph.Adj.symm (hsub hab))))
      · exact Or.inr (Or.inl (hsub hcd))
    · rcases hchain.1 a haX d hdX with hsub | hsub
      · exact Or.inr (Or.inr (Or.inr (SimpleGraph.Adj.symm (hsub hab))))
      · exact Or.inl (hsub (SimpleGraph.Adj.symm hcd))
    · rcases hchain.1 b hbX c hcX with hsub | hsub
      · exact Or.inl (SimpleGraph.Adj.symm (hsub (SimpleGraph.Adj.symm hab)))
      · exact Or.inr (Or.inr (Or.inr (hsub hcd)))
    · rcases hchain.1 b hbX d hdX with hsub | hsub
      · exact Or.inr (Or.inl (SimpleGraph.Adj.symm (hsub (SimpleGraph.Adj.symm hab))))
      · exact Or.inr (Or.inr (Or.inl (hsub (SimpleGraph.Adj.symm hcd))))
  · intro hfree
    refine ⟨hbip, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂
      by_contra h
      push Not at h
      obtain ⟨y₁, hy₁_adj, hy₁_nadj⟩ := Set.not_subset.mp h.1
      obtain ⟨y₂, hy₂_adj, hy₂_nadj⟩ := Set.not_subset.mp h.2
      have hxne : x₁ ≠ x₂ := fun hEq ↦ hy₁_nadj (hEq ▸ hy₁_adj)
      have hyne : y₁ ≠ y₂ := fun hEq ↦ hy₂_nadj (hEq ▸ hy₁_adj)
      have hy₁Y : y₁ ∈ Y := by
        rcases hbip.1.2 hy₁_adj with ⟨_, hY⟩ | ⟨hY, _⟩
        · exact hY
        · exact (Set.disjoint_left.mp hdisj hx₁ hY).elim
      have hy₂Y : y₂ ∈ Y := by
        rcases hbip.1.2 hy₂_adj with ⟨_, hY⟩ | ⟨hY, _⟩
        · exact hY
        · exact (Set.disjoint_left.mp hdisj hx₂ hY).elim
      have hcross := hfree x₁ y₁ x₂ y₂ hxne
        (fun hEq ↦ Set.disjoint_left.mp hdisj hx₁ (hEq ▸ hy₂Y))
        (fun hEq ↦ Set.disjoint_left.mp hdisj hx₂ (hEq ▸ hy₁Y))
        hyne hy₁_adj hy₂_adj
      rcases hcross with h1 | h1 | h1 | h1
      · exact hXind x₁ hx₁ x₂ hx₂ h1
      · exact hy₂_nadj h1
      · exact hy₁_nadj (SimpleGraph.Adj.symm h1)
      · exact hYind y₁ hy₁Y y₂ hy₂Y h1
    · intro y₁ hy₁ y₂ hy₂
      by_contra h
      push Not at h
      obtain ⟨x₁, hx₁_adj, hx₁_nadj⟩ := Set.not_subset.mp h.1
      obtain ⟨x₂, hx₂_adj, hx₂_nadj⟩ := Set.not_subset.mp h.2
      have hyne : y₁ ≠ y₂ := fun hEq ↦ hx₁_nadj (hEq ▸ hx₁_adj)
      have hxne : x₁ ≠ x₂ := fun hEq ↦ hx₂_nadj (hEq ▸ hx₁_adj)
      have hx₁X : x₁ ∈ X := by
        rcases hbip.1.2 hx₁_adj with ⟨hX, _⟩ | ⟨_, hX⟩
        · exact (Set.disjoint_left.mp hdisj hX hy₁).elim
        · exact hX
      have hx₂X : x₂ ∈ X := by
        rcases hbip.1.2 hx₂_adj with ⟨hX, _⟩ | ⟨_, hX⟩
        · exact (Set.disjoint_left.mp hdisj hX hy₂).elim
        · exact hX
      have hcross := hfree y₁ x₁ y₂ x₂ hyne
        (fun hEq ↦ Set.disjoint_left.mp hdisj (hEq ▸ hx₂X) hy₁)
        (fun hEq ↦ Set.disjoint_left.mp hdisj (hEq ▸ hx₁X) hy₂)
        hxne hx₁_adj hx₂_adj
      rcases hcross with h1 | h1 | h1 | h1
      · exact hYind y₁ hy₁ y₂ hy₂ h1
      · exact hx₂_nadj h1
      · exact hx₁_nadj (SimpleGraph.Adj.symm h1)
      · exact hXind x₁ hx₁X x₂ hx₂X h1

/-- A graph is a bipartite chain graph iff it is bipartite and induced-$2K_2$-free
(`main.tex:530`). -/
theorem isBipartiteChain_iff_isBipartite_and_isInducedTwoK2Free {V : Type u} {G : SimpleGraph V} :
    IsBipartiteChain G ↔ G.IsBipartite ∧ IsInducedTwoK2Free G := by
  constructor
  · rintro ⟨X, Y, hG⟩
    refine ⟨?_, (isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG⟩
    classical
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v ∈ X then 0 else 1) ?_⟩
    intro u v huv
    rcases hG.1.1.2 huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · have hvX : v ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h hvY
      simp [huX, hvX]
    · have huX : u ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h huY
      simp [huX, hvX]
  · rintro ⟨⟨col⟩, hfree⟩
    let X : Set V := {v | col v = 0}
    let Y : Set V := {v | col v = 1}
    have hbip : IsBipartition G X Y := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Set.disjoint_left]
        intro v h0 h1
        exact absurd (h0.symm.trans h1) (by decide)
      · intro u v huv
        have hne := col.valid huv
        have hu := (col u).isLt
        have hv := (col v).isLt
        have hne' : (col u).val ≠ (col v).val := fun h ↦ hne (Fin.ext h)
        rcases (by omega : (col u).val = 0 ∧ (col v).val = 1 ∨
            (col u).val = 1 ∧ (col v).val = 0) with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
        · exact Or.inr ⟨Fin.ext h1, Fin.ext h0⟩
      · ext v
        simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y, Set.mem_ofPred_eq]
        have hv := (col v).isLt
        rcases (by omega : (col v).val = 0 ∨ (col v).val = 1) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
    exact ⟨X, Y, (isBipartiteChainWith_iff_isInducedTwoK2Free hbip).mpr hfree⟩

/-! ### Structural lemmas for finite bipartite chain graphs -/

/-- Swapping the two parts of a bipartition yields a bipartition. -/
theorem isBipartition_symm {V : Type u} {G : SimpleGraph V} {X Y : Set V}
    (hbip : IsBipartition G X Y) : IsBipartition G Y X :=
  ⟨⟨hbip.1.1.symm, fun _ _ h ↦ (hbip.1.2 h).symm⟩, by rw [Set.union_comm, hbip.2]⟩

/-- Swapping the two parts of a chain bipartition yields a chain bipartition. -/
theorem isBipartiteChainWith_symm {V : Type u} {G : SimpleGraph V} {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) : IsBipartiteChainWith G Y X :=
  ⟨isBipartition_symm hG.1, hG.2.2, hG.2.1⟩

/-- Every neighbor of a vertex in `X` belongs to `Y`. -/
theorem adj_mem_other_left {V : Type u} {G : SimpleGraph V} {X Y : Set V}
    (hbip : IsBipartition G X Y) {x y : V} (hx : x ∈ X) (hxy : G.Adj x y) : y ∈ Y := by
  rcases hbip.1.2 hxy with ⟨_, hyY⟩ | ⟨hxY, _⟩
  · exact hyY
  · exact (Set.disjoint_left.mp hbip.1.1 hx hxY).elim

/-- Every neighbor of a vertex in `Y` belongs to `X`. -/
theorem adj_mem_other_right {V : Type u} {G : SimpleGraph V} {X Y : Set V}
    (hbip : IsBipartition G X Y) {x y : V} (hy : y ∈ Y) (hxy : G.Adj x y) : x ∈ X :=
  adj_mem_other_left (isBipartition_symm hbip) hy (SimpleGraph.Adj.symm hxy)

/-- A finite induced-$2K_2$-free graph with at least two vertices is connected iff it has no
isolated vertices. -/
theorem connected_iff_forall_degree_pos_of_twoK2Free {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsInducedTwoK2Free G)
    (hcard : 2 ≤ Fintype.card V) :
    G.Connected ↔ ∀ v : V, 1 ≤ G.degree v := by
  classical
  constructor
  · intro hconn v
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact (hvw rfl).elim
    | @cons _ u _ hvu _ =>
      have : u ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hvu
      exact Finset.card_pos.mpr ⟨u, this⟩
  · intro hdeg
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨u', hu'⟩ := Finset.card_pos.mp (hdeg u)
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp (hdeg v)
    rw [SimpleGraph.mem_neighborFinset] at hu' hv'
    by_cases h1 : u = v
    · subst h1; exact .refl _
    · by_cases h2 : u = v'
      · subst h2; exact hv'.symm.reachable
      · by_cases h3 : u' = v
        · subst h3; exact hu'.reachable
        · by_cases h4 : u' = v'
          · subst h4; exact hu'.reachable.trans hv'.symm.reachable
          · rcases hfree u u' v v' h1 h2 h3 h4 hu' hv' with h | h | h | h
            · exact h.reachable
            · exact h.reachable.trans hv'.symm.reachable
            · exact hu'.reachable.trans h.reachable
            · exact hu'.reachable.trans (h.reachable.trans hv'.symm.reachable)

/-- Every connected finite bipartite chain graph on at least two vertices has a universal vertex
in each partition (`main.tex:557`). -/
theorem exists_universal_of_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    {X Y : Set V} (hG : IsBipartiteChainWith G X Y) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (universalVertices G X Y).Nonempty := by
  classical
  have hXne : X.Nonempty := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn.preconnected u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw _ =>
      rcases hG.1.1.2 huw with ⟨huX, _⟩ | ⟨_, hwX⟩
      · exact ⟨u, huX⟩
      · exact ⟨w, hwX⟩
  let sX : Finset V := X.toFinset
  have hsX : sX.Nonempty := Set.toFinset_nonempty.mpr hXne
  obtain ⟨u, hu_mem, hmax⟩ := Finset.exists_max_image sX (fun x ↦ G.degree x) hsX
  have huX : u ∈ X := Set.mem_toFinset.mp hu_mem
  refine ⟨u, huX, fun y hy ↦ ?_⟩
  have hdeg_y : 1 ≤ G.degree y :=
    (connected_iff_forall_degree_pos_of_twoK2Free G
      ((isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG) hcard).mp hconn y
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdeg_y
  rw [SimpleGraph.mem_neighborFinset] at hx
  have hxX : x ∈ X := adj_mem_other_right hG.1 hy (SimpleGraph.Adj.symm hx)
  rcases hG.2.1 u huX x hxX with hsub | hsub
  · have hsubF : G.neighborFinset u ⊆ G.neighborFinset x := fun z hz ↦
      (G.mem_neighborFinset _ _).mpr (hsub ((G.mem_neighborFinset _ _).mp hz))
    have hle : G.degree x ≤ G.degree u := hmax x (Set.mem_toFinset.mpr hxX)
    have heq : G.neighborFinset u = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsubF hle
    exact (G.mem_neighborFinset _ _).mp
      (heq ▸ (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm hx))
  · exact hsub (SimpleGraph.Adj.symm hx)

/-- Every universal vertex in `X` has degree equal to `Y.ncard`. -/
theorem degree_eq_ncard_of_universal {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Set V} (hbip : IsBipartition G X Y) {u : V}
    (hu : u ∈ universalVertices G X Y) :
    G.degree u = Y.ncard := by
  classical
  have hEq : G.neighborFinset u = Y.toFinset := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Set.mem_toFinset]
    exact ⟨adj_mem_other_left hbip hu.1, hu.2 y⟩
  rw [SimpleGraph.degree, hEq, Set.ncard_eq_toFinset_card']

/-- The cardinalities of the two parts of a bipartition sum to `Fintype.card V`. -/
theorem ncard_add_ncard_eq_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    {X Y : Set V} (hbip : IsBipartition G X Y) :
    X.ncard + Y.ncard = Fintype.card V := by
  rw [← Set.ncard_union_eq hbip.1.1 (Set.toFinite X) (Set.toFinite Y), hbip.2, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- A set with `2 ≤ S.ncard` contains two distinct elements. -/
theorem exists_distinct_of_two_le_ncard {V : Type u} {S : Set V} (h : 2 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a, ha⟩ := hne
  have h1 : 0 < (S \ {a}).ncard := by
    have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
    rw [Set.ncard_sdiff_singleton_of_mem ha]
    omega
  obtain ⟨b, hbS, hba⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {a}).ncard ≠ 0)
  exact ⟨a, ha, b, hbS, fun hEq ↦ hba (Set.mem_singleton_iff.mpr hEq.symm)⟩

private theorem double_star_not_three_role_colorable {V : Type u} [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hG : IsBipartiteChainWith G X Y) (u v t : V)
    (hX : X = {u, v}) (huv : u ≠ v) (htY : t ∈ Y) (hPYne : (Y \ {t}).Nonempty)
    (hNu : ∀ y ∈ Y, G.Adj u y)
    (hNv : G.neighborSet v = {t})
    (hNp : ∀ p ∈ Y, p ≠ t → G.neighborSet p = {u}) :
    ¬HasKRoleColoring G 3 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rintro ⟨α, hα⟩
  have hnt : Nontrivial (Fin 3) := ⟨⟨0, 1, by decide⟩⟩
  let R := inducedRoleGraph G α
  have hR : IsRRoleColoring G R α := hα.isRRoleColoring_inducedRoleGraph
  have hconn : G.Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨u⟩ }
    have hto : ∀ z : V, G.Reachable z u := fun z ↦ by
      have hz : z ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ z
      rcases hz with hzX | hzY
      · rw [hX] at hzX
        rcases hzX with rfl | hzv
        · exact .refl _
        · rw [hzv]
          have hvt : G.Adj v t := by change t ∈ G.neighborSet v; rw [hNv]; rfl
          exact hvt.reachable.trans (SimpleGraph.Adj.symm (hNu t htY)).reachable
      · exact (SimpleGraph.Adj.symm (hNu z hzY)).reachable
    exact (hto a).trans (hto b).symm
  have hRconn : R.Connected := hα.connected_inducedRoleGraph hconn
  have hNt : G.neighborSet t = {u, v} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro htz
      have hzX : z ∈ X := adj_mem_other_right hG.1 htY (SimpleGraph.Adj.symm htz)
      rwa [hX] at hzX
    · rintro (rfl | hzv)
      · exact SimpleGraph.Adj.symm (hNu t htY)
      · rw [hzv]; exact SimpleGraph.Adj.symm (by change t ∈ G.neighborSet v; rw [hNv]; rfl)
  have hRNv : R.neighborSet (α v) = {α t} :=
    hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton hNv
  have hRNt : R.neighborSet (α t) = {α u, α v} :=
    hR.neighborSet_eq_pair_of_neighborSet_eq_pair hNt
  have hRNp : ∀ p ∈ Y, p ≠ t → R.neighborSet (α p) = {α u} := fun p hp hpt ↦
    hR.neighborSet_eq_singleton_of_neighborSet_eq_singleton (hNp p hp hpt)
  have hvt_ne : α v ≠ α t := R.ne_of_neighborSet_eq_singleton hRconn hRNv
  have hpu_ne : ∀ p ∈ Y, p ≠ t → α p ≠ α u := fun p hp hpt ↦
    R.ne_of_neighborSet_eq_singleton hRconn (hRNp p hp hpt)
  have htu_ne : α t ≠ α u := by
    intro hEq
    have hRNu : R.neighborSet (α u) = {α u, α v} := hEq ▸ hRNt
    have hsub : ∀ z : V, α z = α u ∨ α z = α v := fun z ↦ by
      have hz : z ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ z
      rcases hz with hzX | hzY
      · rw [hX] at hzX
        rcases hzX with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · by_cases hzt : z = t
        · subst hzt; exact Or.inl hEq
        · have hmem : α z ∈ R.neighborSet (α u) := by
            rw [← hR.2]; exact ⟨z, hNu z hzY, rfl⟩
          rw [hRNu] at hmem
          exact hmem
    have hcard : ({α u, α v} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    have hlt : ({α u, α v} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_fin]; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨z, rfl⟩ := hα.1 c
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases hsub z with h | h
    · exact hc.1 h
    · exact hc.2 h
  by_cases hvu_eq : α v = α u
  · have hRNu : R.neighborSet (α u) = {α t} := hvu_eq ▸ hRNv
    have hsub : ∀ z : V, α z = α u ∨ α z = α t := fun z ↦ by
      have hz : z ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ z
      rcases hz with hzX | hzY
      · rw [hX] at hzX
        rcases hzX with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl hvu_eq
      · have hmem : α z ∈ R.neighborSet (α u) := by
          rw [← hR.2]; exact ⟨z, hNu z hzY, rfl⟩
        rw [hRNu, Set.mem_singleton_iff] at hmem
        exact Or.inr hmem
    have hlt : ({α u, α t} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      have : ({α u, α t} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_fin]; omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨z, rfl⟩ := hα.1 c
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases hsub z with h | h
    · exact hc.1 h
    · exact hc.2 h
  · obtain ⟨p, hpY, hpt⟩ := hPYne
    have hpt' : p ≠ t := fun h ↦ hpt (Set.mem_singleton_iff.mpr h)
    have hfin3 : ∀ c : Fin 3, c = α u ∨ c = α t ∨ c = α v := fun c ↦ by
      have h1 : (α t).val ≠ (α u).val := fun h ↦ htu_ne (Fin.ext h)
      have h2 : (α v).val ≠ (α u).val := fun h ↦ hvu_eq (Fin.ext h)
      have h3 : (α v).val ≠ (α t).val := fun h ↦ hvt_ne (Fin.ext h)
      have := (α u).isLt; have := (α t).isLt; have := (α v).isLt; have := c.isLt
      rcases (by omega : c.val = (α u).val ∨ c.val = (α t).val ∨ c.val = (α v).val) with
        h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hfin3 (α p) with h | h | h
    · exact hpu_ne p hpY hpt' h
    · have hS := hRNp p hpY hpt'
      rw [h, hRNt] at hS
      have hv_mem : α v ∈ ({α u} : Set (Fin 3)) := hS ▸ Or.inr rfl
      exact hvu_eq (Set.mem_singleton_iff.mp hv_mem)
    · have hS := hRNp p hpY hpt'
      rw [h, hRNv] at hS
      have ht_mem : α t ∈ ({α u} : Set (Fin 3)) := hS ▸ rfl
      exact htu_ne (Set.mem_singleton_iff.mp ht_mem)

/-! ### Theorem 4.1: Structural characterization (`\label{thm:bichain}`, `main.tex:538-547`) -/

private theorem hasKRoleColoring_three_of_no_pendants_right {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hconn : G.Connected)
    (hX2 : 2 ≤ X.ncard) (hY1 : 1 ≤ Y.ncard) (hPY : pendantVertices G Y = ∅) :
    HasKRoleColoring G 3 := by
  classical
  have hcard : 2 ≤ Fintype.card V := by
    have := ncard_add_ncard_eq_card hG.1; omega
  obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn hcard
  have hXsub : 0 < (X \ {u}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hu.1]; omega
  obtain ⟨x₁, hx₁X, hx₁u⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (X \ {u}).ncard ≠ 0)
  obtain ⟨y₀, hy₀Y⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Y.ncard ≠ 0)
  let α : V → Fin 3 := fun v ↦ if v = u then 0 else if v ∈ Y then 1 else 2
  let R : RoleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)
      symm := fun _ _ h ↦ h.symm }
  refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
  · fin_cases c
    · exact ⟨u, by simp [α]⟩
    · have hyu : y₀ ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hy₀Y)
      exact ⟨y₀, by simp [α, hyu, hy₀Y]⟩
    · have hx₁u' : x₁ ≠ u := fun h ↦ hx₁u (Set.mem_singleton_iff.mpr h)
      have hx₁Y : x₁ ∉ Y := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hx₁X h
      exact ⟨x₁, by simp [α, hx₁u', hx₁Y]⟩
  · have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G
      ((isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG) hcard).mp hconn
    by_cases hvu : v = u
    · subst v
      simp only [α, ite_true]
      ext c
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
      dsimp only [R]
      constructor
      · rintro ⟨w, hvw, rfl⟩
        have hwY : w ∈ Y := adj_mem_other_left hG.1 hu.1 hvw
        have hwu : w ≠ u := fun h ↦ G.loopless.irrefl u (h ▸ hvw)
        simp [hwu, hwY]
      · rintro (⟨h01, -⟩ | ⟨rfl, -⟩)
        · exact absurd h01 (by decide)
        · have hyu : y₀ ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hy₀Y)
          exact ⟨y₀, hu.2 y₀ hy₀Y, by simp [hyu, hy₀Y]⟩
    · by_cases hvY : v ∈ Y
      · simp only [α, hvu, hvY, ite_false, ite_true]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hvw, rfl⟩
          have hwX : w ∈ X := adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hvw)
          have hwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hwX h
          by_cases hwu : w = u
          · subst w; simp
          · simp [hwu, hwY]
        · rintro (⟨-, hcne⟩ | ⟨rfl, h11⟩)
          · fin_cases c
            · exact ⟨u, SimpleGraph.Adj.symm (hu.2 v hvY), by simp⟩
            · exact (hcne rfl).elim
            · have hdeg2 : 2 ≤ G.degree v := by
                have h1 := hdeg v
                have hne1 : G.degree v ≠ 1 := fun h ↦ by
                  have : v ∈ pendantVertices G Y := ⟨hvY, h⟩
                  rw [hPY] at this; exact this
                omega
              have hlt : ({u} : Finset V).card < (G.neighborFinset v).card := by
                rw [Finset.card_singleton]; exact hdeg2
              obtain ⟨w, hwN, hwu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              rw [SimpleGraph.mem_neighborFinset] at hwN
              have hwu' : w ≠ u := fun h ↦ hwu (Finset.mem_singleton.mpr h)
              have hwX : w ∈ X := adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hwN)
              have hwY : w ∉ Y := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hwX h
              exact ⟨w, hwN, by simp [hwu', hwY]⟩
          · exact (h11 rfl).elim
      · have hvX : v ∈ X := by
          have : v ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ v
          exact this.resolve_right hvY
        simp only [α, hvu, hvY, ite_false]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hvw, rfl⟩
          have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hvw
          have hwu : w ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hwY)
          simp [hwu, hwY]
        · rintro (⟨h21, -⟩ | ⟨rfl, -⟩)
          · exact absurd h21 (by decide)
          · obtain ⟨w, hwN⟩ := Finset.card_pos.mp (hdeg v)
            rw [SimpleGraph.mem_neighborFinset] at hwN
            have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hwN
            have hwu : w ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hwY)
            exact ⟨w, hwN, by simp [hwu, hwY]⟩

private theorem hasKRoleColoring_three_of_x_two_y_gt_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hconn : G.Connected)
    (hX2 : X.ncard = 2) (hY2 : 2 < Y.ncard) (hT2 : 1 < (Y \ pendantVertices G Y).ncard) :
    HasKRoleColoring G 3 := by
  classical
  by_cases hPY : pendantVertices G Y = ∅
  · exact hasKRoleColoring_three_of_no_pendants_right G hG hconn (by omega) (by omega) hPY
  · have hcard : 2 ≤ Fintype.card V := by
      have := ncard_add_ncard_eq_card hG.1; omega
    obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn hcard
    have hXsub : (X \ {u}).ncard = 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hu.1]; omega
    obtain ⟨v, hvX, hvu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (X \ {u}).ncard ≠ 0)
    have hvu' : v ≠ u := fun h ↦ hvu (Set.mem_singleton_iff.mpr h)
    have hXeq : X = {u, v} := by
      symm; apply Set.eq_of_subset_of_ncard_le
      · intro z hz
        rcases hz with rfl | rfl
        · exact hu.1
        · exact hvX
      · rw [hX2, Set.ncard_pair hvu'.symm]
      · exact Set.toFinite X
    have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G
      ((isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG) hcard).mp hconn
    have hv_adj_iff : ∀ y ∈ Y, G.Adj v y ↔ y ∉ pendantVertices G Y := by
      intro y hy
      have hNsub : G.neighborFinset y ⊆ {u, v} := fun z hz ↦ by
        have hzX : z ∈ X :=
          adj_mem_other_right hG.1 hy (SimpleGraph.Adj.symm ((G.mem_neighborFinset _ _).mp hz))
        rw [hXeq] at hzX
        rcases hzX with rfl | rfl <;> simp
      have huN : u ∈ G.neighborFinset y :=
        (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hu.2 y hy))
      constructor
      · intro hvy hp
        have hvN : v ∈ G.neighborFinset y :=
          (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm hvy)
        have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset y := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ G.degree y := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvu'.symm).symm
            _ ≤ (G.neighborFinset y).card := Finset.card_le_card hsub
        exact absurd hp.2 (by omega)
      · intro hnotp
        have hne1 : G.degree y ≠ 1 := fun h ↦ hnotp ⟨hy, h⟩
        have h2 : 2 ≤ G.degree y := by have := hdeg y; omega
        have heq : G.neighborFinset y = {u, v} :=
          Finset.eq_of_subset_of_card_le hNsub (by rw [Finset.card_pair hvu'.symm]; exact h2)
        exact SimpleGraph.Adj.symm ((G.mem_neighborFinset _ _).mp (heq ▸ by simp))
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := exists_distinct_of_two_le_ncard hT2
    let α : V → Fin 3 := fun z ↦
      if z ∈ X then 1
      else if z ∈ pendantVertices G Y ∨ z = t₁ then 0
      else 2
    let R : RoleGraph (Fin 3) :=
      { Adj := fun a b ↦ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)
        symm := fun _ _ h ↦ h.symm }
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun z ↦ ?_⟩⟩
    · fin_cases c
      · have ht₁X : t₁ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h ht₁.1
        exact ⟨t₁, by simp [α, ht₁X]⟩
      · exact ⟨u, by simp [α, hu.1]⟩
      · have ht₂X : t₂ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h ht₂.1
        exact ⟨t₂, by simp [α, ht₂X, ht₂.2, ht12.symm]⟩
    · by_cases hzX : z ∈ X
      · simp only [α, hzX, ite_true]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hzw, rfl⟩
          have hwY : w ∈ Y := adj_mem_other_left hG.1 hzX hzw
          have hwX : w ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h hwY
          by_cases h0 : w ∈ pendantVertices G Y ∨ w = t₁
          · simp [hwX, h0]
          · simp [hwX, h0]
        · rintro (⟨-, hcne⟩ | ⟨rfl, h11⟩)
          · have hz_t : ∀ t ∈ Y \ pendantVertices G Y, G.Adj z t := fun t ht ↦ by
              rw [hXeq] at hzX
              rcases hzX with rfl | rfl
              · exact hu.2 t ht.1
              · exact (hv_adj_iff t ht.1).mpr ht.2
            fin_cases c
            · have ht₁X : t₁ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h ht₁.1
              exact ⟨t₁, hz_t t₁ ht₁, by simp [ht₁X]⟩
            · exact (hcne rfl).elim
            · have ht₂X : t₂ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h ht₂.1
              exact ⟨t₂, hz_t t₂ ht₂, by simp [ht₂X, ht₂.2, ht12.symm]⟩
          · exact (h11 rfl).elim
      · have hzY : z ∈ Y := (hG.1.2 ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_left hzX
        have hαz_ne1 : α z ≠ 1 := by
          simp only [α, hzX, ite_false]
          split_ifs <;> decide
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hzw, rfl⟩
          have hwX : w ∈ X := adj_mem_other_right hG.1 hzY (SimpleGraph.Adj.symm hzw)
          simp [α, hwX, hαz_ne1]
        · rintro (⟨h1, -⟩ | ⟨rfl, -⟩)
          · exact (hαz_ne1 h1).elim
          · exact ⟨u, SimpleGraph.Adj.symm (hu.2 z hzY), by simp [α, hu.1]⟩

private theorem hasKRoleColoring_three_of_both_ge_three {V : Type u} [Finite V]
    (G : SimpleGraph V) {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hconn : G.Connected)
    (hX3 : 3 ≤ X.ncard) (hY3 : 3 ≤ Y.ncard) :
    HasKRoleColoring G 3 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_cases hPY : pendantVertices G Y = ∅
  · exact hasKRoleColoring_three_of_no_pendants_right G hG hconn (by omega) (by omega) hPY
  · by_cases hPX : pendantVertices G X = ∅
    · exact hasKRoleColoring_three_of_no_pendants_right G (isBipartiteChainWith_symm hG)
        hconn (by omega) (by omega) hPX
    · have hcard : 2 ≤ Fintype.card V := by
        have := ncard_add_ncard_eq_card hG.1; omega
      obtain ⟨x₀, hx₀⟩ := exists_universal_of_connected hG hconn hcard
      obtain ⟨y₀, hy₀⟩ := exists_universal_of_connected (isBipartiteChainWith_symm hG) hconn hcard
      obtain ⟨px₀, hpx₀⟩ := Set.nonempty_iff_ne_empty.mpr hPX
      obtain ⟨py₀, hpy₀⟩ := Set.nonempty_iff_ne_empty.mpr hPY
      have hpx_N : ∀ p ∈ pendantVertices G X, G.neighborSet p = {y₀} := by
        intro p hp
        have hy₀_mem : y₀ ∈ G.neighborFinset p :=
          (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hy₀.2 p hp.1))
        have heq : G.neighborFinset p = {y₀} :=
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy₀_mem, fun z hz ↦ by
            have hle : ({y₀, z} : Finset V).card ≤ (G.neighborFinset p).card :=
              Finset.card_le_card (by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
            by_contra hne
            rw [Finset.card_pair (Ne.symm hne)] at hle
            have : (G.neighborFinset p).card = 1 := hp.2
            omega⟩)
        ext z
        simp only [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset, heq,
          Finset.mem_singleton, Set.mem_singleton_iff]
      have hpy_N : ∀ p ∈ pendantVertices G Y, G.neighborSet p = {x₀} := by
        intro p hp
        have hx₀_mem : x₀ ∈ G.neighborFinset p :=
          (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hx₀.2 p hp.1))
        have heq : G.neighborFinset p = {x₀} :=
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀_mem, fun z hz ↦ by
            have hle : ({x₀, z} : Finset V).card ≤ (G.neighborFinset p).card :=
              Finset.card_le_card (by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
            by_contra hne
            rw [Finset.card_pair (Ne.symm hne)] at hle
            have : (G.neighborFinset p).card = 1 := hp.2
            omega⟩)
        ext z
        simp only [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset, heq,
          Finset.mem_singleton, Set.mem_singleton_iff]
      have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G
        ((isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG) hcard).mp hconn
      have hx₀_notP : x₀ ∉ pendantVertices G X := fun h ↦ by
        have := degree_eq_ncard_of_universal G hG.1 hx₀
        exact absurd h.2 (by omega)
      have hy₀_notP : y₀ ∉ pendantVertices G Y := fun h ↦ by
        have := degree_eq_ncard_of_universal G (isBipartition_symm hG.1) hy₀
        exact absurd h.2 (by omega)
      let ZX : Set V := X \ ({x₀} ∪ pendantVertices G X)
      let ZY : Set V := Y \ ({y₀} ∪ pendantVertices G Y)
      have hZX_has_ZY : ∀ x ∈ ZX, ∃ y ∈ ZY, G.Adj x y := by
        intro x hx
        have hdeg2 : 2 ≤ G.degree x := by
          have h1 := hdeg x
          have hne1 : G.degree x ≠ 1 := fun h ↦ hx.2 (Or.inr ⟨hx.1, h⟩)
          omega
        have hlt : ({y₀} : Finset V).card < (G.neighborFinset x).card := by
          rw [Finset.card_singleton]; exact hdeg2
        obtain ⟨y, hyN, hyne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [SimpleGraph.mem_neighborFinset] at hyN
        have hyne' : y ≠ y₀ := fun h ↦ hyne (Finset.mem_singleton.mpr h)
        have hyY : y ∈ Y := adj_mem_other_left hG.1 hx.1 hyN
        have hy_notP : y ∉ pendantVertices G Y := fun hp ↦ by
          have : x ∈ G.neighborSet y := SimpleGraph.Adj.symm hyN
          rw [hpy_N y hp, Set.mem_singleton_iff] at this
          exact hx.2 (Or.inl this)
        exact ⟨y, ⟨hyY, fun h ↦ by rcases h with h | h; exacts [hyne' h, hy_notP h]⟩, hyN⟩
      have hZY_has_ZX : ∀ y ∈ ZY, ∃ x ∈ ZX, G.Adj y x := by
        intro y hy
        have hdeg2 : 2 ≤ G.degree y := by
          have h1 := hdeg y
          have hne1 : G.degree y ≠ 1 := fun h ↦ hy.2 (Or.inr ⟨hy.1, h⟩)
          omega
        have hlt : ({x₀} : Finset V).card < (G.neighborFinset y).card := by
          rw [Finset.card_singleton]; exact hdeg2
        obtain ⟨x, hxN, hxne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [SimpleGraph.mem_neighborFinset] at hxN
        have hxne' : x ≠ x₀ := fun h ↦ hxne (Finset.mem_singleton.mpr h)
        have hxX : x ∈ X := adj_mem_other_right hG.1 hy.1 (SimpleGraph.Adj.symm hxN)
        have hx_notP : x ∉ pendantVertices G X := fun hp ↦ by
          have : y ∈ G.neighborSet x := SimpleGraph.Adj.symm hxN
          rw [hpx_N x hp, Set.mem_singleton_iff] at this
          exact hy.2 (Or.inl this)
        exact ⟨x, ⟨hxX, fun h ↦ by rcases h with h | h; exacts [hxne' h, hx_notP h]⟩, hxN⟩
      by_cases hZ : ZX.Nonempty
      · -- Subcase 5.3a: `ZX` and `ZY` are both nonempty.
        obtain ⟨zx₀, hzx₀⟩ := hZ
        obtain ⟨zy₀, hzy₀, _⟩ := hZX_has_ZY zx₀ hzx₀
        let α : V → Fin 3 := fun v ↦
          if v = x₀ ∨ v = y₀ then 1
          else if v ∈ pendantVertices G X ∨ v ∈ pendantVertices G Y then 0
          else 2
        let R : RoleGraph (Fin 3) :=
          { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1) ∨ (a = 2 ∧ (b = 1 ∨ b = 2))
            symm := fun a b h ↦ by
              fin_cases a <;> fin_cases b <;> simp_all }
        have hαx₀ : α x₀ = 1 := by simp [α]
        have hαy₀ : α y₀ = 1 := by simp [α]
        have hαpx : ∀ p ∈ pendantVertices G X, α p = 0 := fun p hp ↦ by
          have h1 : p ≠ x₀ := fun h ↦ hx₀_notP (h ▸ hp)
          have h2 : p ≠ y₀ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hp.1 (h ▸ hy₀.1)
          simp [α, h1, h2, hp]
        have hαpy : ∀ p ∈ pendantVertices G Y, α p = 0 := fun p hp ↦ by
          have h1 : p ≠ x₀ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hx₀.1 (h ▸ hp.1)
          have h2 : p ≠ y₀ := fun h ↦ hy₀_notP (h ▸ hp)
          simp [α, h1, h2, hp]
        have hαzx : ∀ x ∈ ZX, α x = 2 := fun x hx ↦ by
          have h1 : x ≠ x₀ := fun h ↦ hx.2 (Or.inl h)
          have h2 : x ≠ y₀ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hx.1 (h ▸ hy₀.1)
          have h3 : x ∉ pendantVertices G X := fun h ↦ hx.2 (Or.inr h)
          have h4 : x ∉ pendantVertices G Y := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hx.1 h.1
          simp [α, h1, h2, h3, h4]
        have hαzy : ∀ y ∈ ZY, α y = 2 := fun y hy ↦ by
          have h1 : y ≠ x₀ := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hx₀.1 (h ▸ hy.1)
          have h2 : y ≠ y₀ := fun h ↦ hy.2 (Or.inl h)
          have h3 : y ∉ pendantVertices G X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h.1 hy.1
          have h4 : y ∉ pendantVertices G Y := fun h ↦ hy.2 (Or.inr h)
          simp [α, h1, h2, h3, h4]
        refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
        · fin_cases c
          · exact ⟨px₀, hαpx px₀ hpx₀⟩
          · exact ⟨x₀, hαx₀⟩
          · exact ⟨zx₀, hαzx zx₀ hzx₀⟩
        · by_cases hvx₀ : v = x₀
          · subst v; rw [hαx₀]
            ext c
            simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
            dsimp only [R]
            constructor
            · intro _; exact Or.inr (Or.inl rfl)
            · intro _
              fin_cases c
              · exact ⟨py₀, hx₀.2 py₀ hpy₀.1, hαpy py₀ hpy₀⟩
              · exact ⟨y₀, hx₀.2 y₀ hy₀.1, hαy₀⟩
              · exact ⟨zy₀, hx₀.2 zy₀ hzy₀.1, hαzy zy₀ hzy₀⟩
          · by_cases hvy₀ : v = y₀
            · subst v; rw [hαy₀]
              ext c
              simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
              dsimp only [R]
              constructor
              · intro _; exact Or.inr (Or.inl rfl)
              · intro _
                fin_cases c
                · exact ⟨px₀, hy₀.2 px₀ hpx₀.1, hαpx px₀ hpx₀⟩
                · exact ⟨x₀, hy₀.2 x₀ hx₀.1, hαx₀⟩
                · exact ⟨zx₀, hy₀.2 zx₀ hzx₀.1, hαzx zx₀ hzx₀⟩
            · by_cases hvpx : v ∈ pendantVertices G X
              · rw [hαpx v hvpx]
                ext c
                simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
                dsimp only [R]
                constructor
                · rintro ⟨w, hvw, rfl⟩
                  have hwy : w = y₀ := by
                    have : w ∈ G.neighborSet v := hvw
                    rwa [hpx_N v hvpx, Set.mem_singleton_iff] at this
                  subst hwy; rw [hαy₀]; exact Or.inl ⟨rfl, rfl⟩
                · rintro (⟨-, rfl⟩ | h01 | ⟨h02, -⟩)
                  · exact ⟨y₀, SimpleGraph.Adj.symm (hy₀.2 v hvpx.1), hαy₀⟩
                  · exact absurd h01 (by decide)
                  · exact absurd h02 (by decide)
              · by_cases hvpy : v ∈ pendantVertices G Y
                · rw [hαpy v hvpy]
                  ext c
                  simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
                  dsimp only [R]
                  constructor
                  · rintro ⟨w, hvw, rfl⟩
                    have hwx : w = x₀ := by
                      have : w ∈ G.neighborSet v := hvw
                      rwa [hpy_N v hvpy, Set.mem_singleton_iff] at this
                    subst hwx; rw [hαx₀]; exact Or.inl ⟨rfl, rfl⟩
                  · rintro (⟨-, rfl⟩ | h01 | ⟨h02, -⟩)
                    · exact ⟨x₀, SimpleGraph.Adj.symm (hx₀.2 v hvpy.1), hαx₀⟩
                    · exact absurd h01 (by decide)
                    · exact absurd h02 (by decide)
                · have hvXY : v ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ v
                  rcases hvXY with hvX | hvY
                  · have hvZX : v ∈ ZX := ⟨hvX, fun h ↦ by
                      rcases h with h | h; exacts [hvx₀ h, hvpx h]⟩
                    rw [hαzx v hvZX]
                    ext c
                    simp only [Set.mem_image, SimpleGraph.mem_neighborSet,
                      RoleGraph.mem_neighborSet]
                    dsimp only [R]
                    constructor
                    · rintro ⟨w, hvw, rfl⟩
                      have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hvw
                      by_cases hwy₀ : w = y₀
                      · subst hwy₀; rw [hαy₀]; exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
                      · have hw_notP : w ∉ pendantVertices G Y := fun hp ↦ by
                          have : v ∈ G.neighborSet w := SimpleGraph.Adj.symm hvw
                          rw [hpy_N w hp, Set.mem_singleton_iff] at this
                          exact hvx₀ this
                        have hwZY : w ∈ ZY := ⟨hwY, fun h ↦ by
                          rcases h with h | h; exacts [hwy₀ h, hw_notP h]⟩
                        rw [hαzy w hwZY]; exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
                    · rintro (⟨h20, -⟩ | h21 | ⟨-, rfl | rfl⟩)
                      · exact absurd h20 (by decide)
                      · exact absurd h21 (by decide)
                      · exact ⟨y₀, SimpleGraph.Adj.symm (hy₀.2 v hvX), hαy₀⟩
                      · obtain ⟨w, hwZY, hvw⟩ := hZX_has_ZY v hvZX
                        exact ⟨w, hvw, hαzy w hwZY⟩
                  · have hvZY : v ∈ ZY := ⟨hvY, fun h ↦ by
                      rcases h with h | h; exacts [hvy₀ h, hvpy h]⟩
                    rw [hαzy v hvZY]
                    ext c
                    simp only [Set.mem_image, SimpleGraph.mem_neighborSet,
                      RoleGraph.mem_neighborSet]
                    dsimp only [R]
                    constructor
                    · rintro ⟨w, hvw, rfl⟩
                      have hwX : w ∈ X := adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hvw)
                      by_cases hwx₀ : w = x₀
                      · subst hwx₀; rw [hαx₀]; exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
                      · have hw_notP : w ∉ pendantVertices G X := fun hp ↦ by
                          have : v ∈ G.neighborSet w := SimpleGraph.Adj.symm hvw
                          rw [hpx_N w hp, Set.mem_singleton_iff] at this
                          exact hvy₀ this
                        have hwZX : w ∈ ZX := ⟨hwX, fun h ↦ by
                          rcases h with h | h; exacts [hwx₀ h, hw_notP h]⟩
                        rw [hαzx w hwZX]; exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
                    · rintro (⟨h20, -⟩ | h21 | ⟨-, rfl | rfl⟩)
                      · exact absurd h20 (by decide)
                      · exact absurd h21 (by decide)
                      · exact ⟨x₀, SimpleGraph.Adj.symm (hx₀.2 v hvY), hαx₀⟩
                      · obtain ⟨w, hwZX, hvw⟩ := hZY_has_ZX v hvZY
                        exact ⟨w, hvw, hαzx w hwZX⟩
      · -- Subcase 5.3b: `ZX = ∅` and `ZY = ∅` (`X = {x₀} ∪ P_X`, `Y = {y₀} ∪ P_Y`).
        have hZXempty : ZX = ∅ := Set.not_nonempty_iff_eq_empty.mp hZ
        have hZYempty : ZY = ∅ := by
          by_contra hne
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
          obtain ⟨x, hx, _⟩ := hZY_has_ZX y hy
          exact hZ ⟨x, hx⟩
        have hPX_eq : pendantVertices G X = X \ {x₀} := by
          ext x
          constructor
          · intro hp; exact ⟨hp.1, fun h ↦ hx₀_notP ((Set.mem_singleton_iff.mp h) ▸ hp)⟩
          · rintro ⟨hxX, hne⟩
            by_contra hnotP
            have : x ∈ ZX := ⟨hxX, fun h ↦ by
              rcases h with h | h; exacts [hne h, hnotP h]⟩
            rw [hZXempty] at this; exact this
        have hPY_eq : pendantVertices G Y = Y \ {y₀} := by
          ext y
          constructor
          · intro hp; exact ⟨hp.1, fun h ↦ hy₀_notP ((Set.mem_singleton_iff.mp h) ▸ hp)⟩
          · rintro ⟨hyY, hne⟩
            by_contra hnotP
            have : y ∈ ZY := ⟨hyY, fun h ↦ by
              rcases h with h | h; exacts [hne h, hnotP h]⟩
            rw [hZYempty] at this; exact this
        have hPX2 : 2 ≤ (pendantVertices G X).ncard := by
          rw [hPX_eq, Set.ncard_sdiff_singleton_of_mem hx₀.1]; omega
        have hPY2 : 2 ≤ (pendantVertices G Y).ncard := by
          rw [hPY_eq, Set.ncard_sdiff_singleton_of_mem hy₀.1]; omega
        obtain ⟨px1, hpx1, px2, hpx2, hpx12⟩ := exists_distinct_of_two_le_ncard hPX2
        obtain ⟨py1, hpy1, py2, hpy2, hpy12⟩ := exists_distinct_of_two_le_ncard hPY2
        let α : V → Fin 3 := fun v ↦
          if v = x₀ ∨ v = y₀ then 1
          else if v = px1 ∨ v = py1 then 0
          else 2
        let R : RoleGraph (Fin 3) :=
          { Adj := fun a b ↦ a = 1 ∨ b = 1
            symm := fun _ _ h ↦ h.symm }
        have hpx_ne_x₀ : ∀ p ∈ pendantVertices G X, p ≠ x₀ := fun p hp h ↦ hx₀_notP (h ▸ hp)
        have hpx_ne_y₀ : ∀ p ∈ pendantVertices G X, p ≠ y₀ := fun p hp h ↦
          Set.disjoint_left.mp hG.1.1.1 hp.1 (h ▸ hy₀.1)
        have hpy_ne_x₀ : ∀ p ∈ pendantVertices G Y, p ≠ x₀ := fun p hp h ↦
          Set.disjoint_left.mp hG.1.1.1 hx₀.1 (h ▸ hp.1)
        have hpy_ne_y₀ : ∀ p ∈ pendantVertices G Y, p ≠ y₀ := fun p hp h ↦ hy₀_notP (h ▸ hp)
        have hpx2_ne_py1 : px2 ≠ py1 := fun h ↦
          Set.disjoint_left.mp hG.1.1.1 hpx2.1 (h ▸ hpy1.1)
        have hpy2_ne_px1 : py2 ≠ px1 := fun h ↦
          Set.disjoint_left.mp hG.1.1.1 hpx1.1 (h ▸ hpy2.1)
        refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
        · fin_cases c
          · exact ⟨px1, by simp [α, hpx_ne_x₀ px1 hpx1, hpx_ne_y₀ px1 hpx1]⟩
          · exact ⟨x₀, by simp [α]⟩
          · exact ⟨px2, by
              simp [α, hpx_ne_x₀ px2 hpx2, hpx_ne_y₀ px2 hpx2, hpx12.symm, hpx2_ne_py1]⟩
        · by_cases hvx₀ : v = x₀
          · subst v; simp only [α, true_or, ite_true]
            ext c
            simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
            dsimp only [R]
            constructor
            · intro _; exact Or.inl rfl
            · intro _
              fin_cases c
              · exact ⟨py1, hx₀.2 py1 hpy1.1, by simp [hpy_ne_x₀ py1 hpy1, hpy_ne_y₀ py1 hpy1]⟩
              · exact ⟨y₀, hx₀.2 y₀ hy₀.1, by simp⟩
              · exact ⟨py2, hx₀.2 py2 hpy2.1, by
                  simp [hpy_ne_x₀ py2 hpy2, hpy_ne_y₀ py2 hpy2, hpy2_ne_px1, hpy12.symm]⟩
          · by_cases hvy₀ : v = y₀
            · subst v; simp only [α, or_true, ite_true]
              ext c
              simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
              dsimp only [R]
              constructor
              · intro _; exact Or.inl rfl
              · intro _
                fin_cases c
                · exact ⟨px1, hy₀.2 px1 hpx1.1, by
                    simp [hpx_ne_x₀ px1 hpx1, hpx_ne_y₀ px1 hpx1]⟩
                · exact ⟨x₀, hy₀.2 x₀ hx₀.1, by simp⟩
                · exact ⟨px2, hy₀.2 px2 hpx2.1, by
                    simp [hpx_ne_x₀ px2 hpx2, hpx_ne_y₀ px2 hpx2, hpx12.symm, hpx2_ne_py1]⟩
            · have hαv_ne1 : α v ≠ 1 := by
                simp only [α, hvx₀, hvy₀, or_self, ite_false]
                split_ifs <;> decide
              have hvXY : v ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ v
              ext c
              simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
              dsimp only [R]
              rcases hvXY with hvX | hvY
              · have hvp : v ∈ pendantVertices G X := hPX_eq ▸ ⟨hvX, hvx₀⟩
                constructor
                · rintro ⟨w, hvw, rfl⟩
                  have hwy : w = y₀ := by
                    have : w ∈ G.neighborSet v := hvw
                    rwa [hpx_N v hvp, Set.mem_singleton_iff] at this
                  subst hwy; exact Or.inr (by simp [α])
                · rintro (h1 | rfl)
                  · exact (hαv_ne1 h1).elim
                  · exact ⟨y₀, SimpleGraph.Adj.symm (hy₀.2 v hvX), by simp [α]⟩
              · have hvp : v ∈ pendantVertices G Y := hPY_eq ▸ ⟨hvY, hvy₀⟩
                constructor
                · rintro ⟨w, hvw, rfl⟩
                  have hwx : w = x₀ := by
                    have : w ∈ G.neighborSet v := hvw
                    rwa [hpy_N v hvp, Set.mem_singleton_iff] at this
                  subst hwx; exact Or.inr (by simp [α])
                · rintro (h1 | rfl)
                  · exact (hαv_ne1 h1).elim
                  · exact ⟨x₀, SimpleGraph.Adj.symm (hx₀.2 v hvY), by simp [α]⟩

private theorem hasKRoleColoring_three_of_not_connected {V : Type u} [Fintype V]
    (G : SimpleGraph V) {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hcard : 3 ≤ Fintype.card V) (hdisc : ¬G.Connected) :
    HasKRoleColoring G 3 := by
  classical
  have hfree : IsInducedTwoK2Free G :=
    (isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG
  by_cases hedge : ∃ u v : V, G.Adj u v
  · obtain ⟨u₀, v₀, huv₀⟩ := hedge
    have hnotall : ∃ z : V, ¬G.Reachable u₀ z := by
      by_contra hall
      push Not at hall
      exact hdisc { preconnected := fun a b ↦ (hall a).symm.trans (hall b), nonempty := ⟨u₀⟩ }
    obtain ⟨z₀, hz₀⟩ := hnotall
    let C : Set V := {v | G.Reachable u₀ v}
    have hiso : ∀ w ∉ C, ∀ w', ¬G.Adj w w' := fun w hw w' hww' ↦ by
      have hw'C : w' ∉ C := fun h ↦ hw (h.trans hww'.symm.reachable)
      have hu₀C : u₀ ∈ C := .refl _
      have hv₀C : v₀ ∈ C := huv₀.reachable
      have hcross := hfree u₀ v₀ w w'
        (fun h ↦ hw (h ▸ hu₀C)) (fun h ↦ hw'C (h ▸ hu₀C))
        (fun h ↦ hw (h ▸ hv₀C)) (fun h ↦ hw'C (h ▸ hv₀C)) huv₀ hww'
      rcases hcross with h | h | h | h
      · exact hw (hu₀C.trans h.reachable)
      · exact hw'C (hu₀C.trans h.reachable)
      · exact hw (hv₀C.trans h.reachable)
      · exact hw'C (hv₀C.trans h.reachable)
    have hC_deg : ∀ v ∈ C, ∃ w ∈ C, G.Adj v w := fun v hv ↦ by
      by_cases hvu : v = u₀
      · subst v; exact ⟨v₀, huv₀.reachable, huv₀⟩
      · obtain ⟨p⟩ := hv.symm
        cases p with
        | nil => exact (hvu rfl).elim
        | @cons _ w _ hvw _ => exact ⟨w, hv.trans hvw.reachable, hvw⟩
    let α : V → Fin 3 := fun v ↦ if v ∈ C then if v ∈ X then 0 else 1 else 2
    let R : RoleGraph (Fin 3) :=
      { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
        symm := fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp }
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
    · fin_cases c
      · rcases hG.1.1.2 huv₀ with ⟨huX, _⟩ | ⟨_, hvX⟩
        · exact ⟨u₀, by simp [α, C, huX]⟩
        · exact ⟨v₀, by simp [α, C, huv₀.reachable, hvX]⟩
      · rcases hG.1.1.2 huv₀ with ⟨_, hvY⟩ | ⟨huY, _⟩
        · have hvX : v₀ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h hvY
          exact ⟨v₀, by simp [α, C, huv₀.reachable, hvX]⟩
        · have huX : u₀ ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h huY
          exact ⟨u₀, by simp [α, C, huX]⟩
      · exact ⟨z₀, by simp [α, C, hz₀]⟩
    · by_cases hvC : v ∈ C
      · by_cases hvX : v ∈ X
        · simp only [α, hvC, hvX, ite_true]
          ext c
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
          dsimp only [R]
          constructor
          · rintro ⟨w, hvw, rfl⟩
            have hwC : w ∈ C := hvC.trans hvw.reachable
            have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hvw
            have hwX : w ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h hwY
            simp [hwC, hwX]
          · rintro (⟨-, rfl⟩ | ⟨h01, -⟩)
            · obtain ⟨w, hwC, hvw⟩ := hC_deg v hvC
              have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hvw
              have hwX : w ∉ X := fun h ↦ Set.disjoint_left.mp hG.1.1.1 h hwY
              exact ⟨w, hvw, by simp [hwC, hwX]⟩
            · exact absurd h01 (by decide)
        · have hvY : v ∈ Y := (hG.1.2 ▸ Set.mem_univ v : v ∈ X ∪ Y).resolve_left hvX
          simp only [α, hvC, hvX, ite_true, ite_false]
          ext c
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
          dsimp only [R]
          constructor
          · rintro ⟨w, hvw, rfl⟩
            have hwC : w ∈ C := hvC.trans hvw.reachable
            have hwX : w ∈ X := adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hvw)
            simp [hwC, hwX]
          · rintro (⟨h10, -⟩ | ⟨-, rfl⟩)
            · exact absurd h10 (by decide)
            · obtain ⟨w, hwC, hvw⟩ := hC_deg v hvC
              have hwX : w ∈ X := adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hvw)
              exact ⟨w, hvw, by simp [hwC, hwX]⟩
      · simp only [α, hvC, ite_false]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hvw, -⟩; exact (hiso v hvC w hvw).elim
        · rintro (⟨h20, -⟩ | ⟨h21, -⟩)
          · exact absurd h20 (by decide)
          · exact absurd h21 (by decide)
  · push Not at hedge
    let e := Fintype.equivFin V
    let α : V → Fin 3 := fun v ↦ ⟨min (e v).val 2, by omega⟩
    refine ⟨α, ?_, fun u v _ ↦ ?_⟩
    · intro c
      have hc : c.val < Fintype.card V := by have := c.isLt; omega
      refine ⟨e.symm ⟨c.val, hc⟩, ?_⟩
      have := c.isLt
      exact Fin.ext (by simp [α]; omega)
    · have hE : ∀ x, G.neighborSet x = ∅ := fun x ↦ by
        ext y; simp [SimpleGraph.mem_neighborSet, hedge x y]
      rw [hE u, hE v]

private theorem hasKRoleColoring_three_of_card_one {V : Type u} [Fintype V]
    (G : SimpleGraph V) {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hcard : 3 ≤ Fintype.card V) (hX1 : X.ncard = 1) :
    HasKRoleColoring G 3 := by
  classical
  have hsum := ncard_add_ncard_eq_card hG.1
  by_cases hconn : G.Connected
  · obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
    have hXeq : X = {u} := by
      symm; apply Set.eq_of_subset_of_ncard_le
      · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hu.1
      · rw [Set.ncard_singleton, hX1]
      · exact Set.toFinite X
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_distinct_of_two_le_ncard (by omega : 2 ≤ Y.ncard)
    let α : V → Fin 3 := fun v ↦ if v = u then 0 else if v = y1 then 1 else 2
    let R : RoleGraph (Fin 3) :=
      { Adj := fun a b ↦ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
        symm := fun _ _ h ↦ h.symm }
    have hy1u : y1 ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hy1)
    have hy2u : y2 ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hu.1 (h ▸ hy2)
    refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun v ↦ ?_⟩⟩
    · fin_cases c
      · exact ⟨u, by simp [α]⟩
      · exact ⟨y1, by simp [α, hy1u]⟩
      · exact ⟨y2, by simp [α, hy2u, hy12.symm]⟩
    · by_cases hvu : v = u
      · subst v; simp only [α, ite_true]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hvw, rfl⟩
          have hwu : w ≠ u := fun h ↦ G.loopless.irrefl u (h ▸ hvw)
          by_cases h1 : w = y1 <;> simp [hwu, h1, hy1u]
        · rintro (⟨-, hcne⟩ | ⟨rfl, h00⟩)
          · fin_cases c
            · exact (hcne rfl).elim
            · exact ⟨y1, hu.2 y1 hy1, by simp [hy1u]⟩
            · exact ⟨y2, hu.2 y2 hy2, by simp [hy2u, hy12.symm]⟩
          · exact (h00 rfl).elim
      · have hvY : v ∈ Y := by
          have : v ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ v
          exact this.resolve_left (fun h ↦ hvu (Set.mem_singleton_iff.mp (hXeq ▸ h)))
        have hαv : α v ≠ 0 := by
          simp only [α, hvu, ite_false]; split_ifs <;> decide
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hvw, rfl⟩
          have hwu : w = u := Set.mem_singleton_iff.mp
            (hXeq ▸ adj_mem_other_right hG.1 hvY (SimpleGraph.Adj.symm hvw))
          subst hwu; exact Or.inr ⟨by simp [α], hαv⟩
        · rintro (⟨h0, -⟩ | ⟨rfl, -⟩)
          · exact (hαv h0).elim
          · exact ⟨u, SimpleGraph.Adj.symm (hu.2 v hvY), by simp [α]⟩
  · exact hasKRoleColoring_three_of_not_connected G hG hcard hconn

private theorem hasKRoleColoring_three_of_two_universal {V : Type u} [Fintype V]
    (G : SimpleGraph V) {X Y : Set V}
    (hG : IsBipartiteChainWith G X Y) (hcard : 3 ≤ Fintype.card V)
    (hX2 : X.ncard = 2) (hXu : X ⊆ universalVertices G X Y) :
    HasKRoleColoring G 3 := by
  classical
  have hsum := ncard_add_ncard_eq_card hG.1
  obtain ⟨u, huX, v, hvX, huv⟩ := exists_distinct_of_two_le_ncard (by omega : 2 ≤ X.ncard)
  have hXeq : X = {u, v} := by
    symm; apply Set.eq_of_subset_of_ncard_le
    · intro z hz; rcases hz with rfl | rfl; exacts [huX, hvX]
    · rw [hX2, Set.ncard_pair huv]
    · exact Set.toFinite X
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Y.ncard ≠ 0)
  let α : V → Fin 3 := fun z ↦ if z = u then 0 else if z = v then 1 else 2
  let R : RoleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 2 ∧ b ≠ 2) ∨ (b = 2 ∧ a ≠ 2)
      symm := fun _ _ h ↦ h.symm }
  have hy₀u : y₀ ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 huX (h ▸ hy₀)
  have hy₀v : y₀ ≠ v := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hvX (h ▸ hy₀)
  refine ⟨α, IsRRoleColoring.isKRoleColoring (R := R) ⟨fun c ↦ ?_, fun z ↦ ?_⟩⟩
  · fin_cases c
    · exact ⟨u, by simp [α]⟩
    · exact ⟨v, by simp [α, huv.symm]⟩
    · exact ⟨y₀, by simp [α, hy₀u, hy₀v]⟩
  · by_cases hzu : z = u
    · subst z; simp only [α, ite_true]
      ext c
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
      dsimp only [R]
      constructor
      · rintro ⟨w, hzw, rfl⟩
        have hwY : w ∈ Y := adj_mem_other_left hG.1 huX hzw
        have hwu : w ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 huX (h ▸ hwY)
        have hwv : w ≠ v := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hvX (h ▸ hwY)
        simp [hwu, hwv]
      · rintro (⟨h02, -⟩ | ⟨rfl, -⟩)
        · exact absurd h02 (by decide)
        · exact ⟨y₀, (hXu huX).2 y₀ hy₀, by simp [hy₀u, hy₀v]⟩
    · by_cases hzv : z = v
      · subst z; simp only [α, hzu, ite_false, ite_true]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hzw, rfl⟩
          have hwY : w ∈ Y := adj_mem_other_left hG.1 hvX hzw
          have hwu : w ≠ u := fun h ↦ Set.disjoint_left.mp hG.1.1.1 huX (h ▸ hwY)
          have hwv : w ≠ v := fun h ↦ Set.disjoint_left.mp hG.1.1.1 hvX (h ▸ hwY)
          simp [hwu, hwv]
        · rintro (⟨h12, -⟩ | ⟨rfl, -⟩)
          · exact absurd h12 (by decide)
          · exact ⟨y₀, (hXu hvX).2 y₀ hy₀, by simp [hy₀u, hy₀v]⟩
      · have hzY : z ∈ Y := by
          have : z ∈ X ∪ Y := hG.1.2 ▸ Set.mem_univ z
          exact this.resolve_left (fun h ↦ by
            rw [hXeq] at h; rcases h with rfl | rfl; exacts [hzu rfl, hzv rfl])
        simp only [α, hzu, hzv, ite_false]
        ext c
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, RoleGraph.mem_neighborSet]
        dsimp only [R]
        constructor
        · rintro ⟨w, hzw, rfl⟩
          have hwX : w ∈ X := adj_mem_other_right hG.1 hzY (SimpleGraph.Adj.symm hzw)
          rw [hXeq] at hwX
          rcases hwX with rfl | rfl
          · simp
          · simp [huv.symm]
        · rintro (⟨-, hcne⟩ | ⟨rfl, h22⟩)
          · fin_cases c
            · exact ⟨u, SimpleGraph.Adj.symm ((hXu huX).2 z hzY), by simp⟩
            · exact ⟨v, SimpleGraph.Adj.symm ((hXu hvX).2 z hzY), by simp [huv.symm]⟩
            · exact (hcne rfl).elim
          · exact (h22 rfl).elim

/-- **Theorem 4.1 (structural characterization)** (`\label{thm:bichain}`, `main.tex:538-547`):
a finite bipartite chain graph `G = (X, Y, E)` with `|X ∪ Y| ≥ 3` has a valid $3$-role coloring
iff at least one of the five structural conditions holds. -/
theorem hasKRoleColoring_three_iff_of_isBipartiteChainWith
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X Y : Set V} (hG : IsBipartiteChainWith G X Y) (hcard : 3 ≤ Fintype.card V) :
    HasKRoleColoring G 3 ↔
      ¬G.Connected ∨
      (X.ncard = 1 ∨ Y.ncard = 1) ∨
      ((X.ncard = 2 ∧ X ⊆ universalVertices G X Y) ∨
        (Y.ncard = 2 ∧ Y ⊆ universalVertices G Y X)) ∨
      ((X.ncard = 2 ∧ 2 < Y.ncard ∧ 1 < (Y \ pendantVertices G Y).ncard) ∨
        (Y.ncard = 2 ∧ 2 < X.ncard ∧ 1 < (X \ pendantVertices G X).ncard)) ∨
      (3 ≤ X.ncard ∧ 3 ≤ Y.ncard) := by
  classical
  have hsum := ncard_add_ncard_eq_card hG.1
  have hfree : IsInducedTwoK2Free G :=
    (isBipartiteChainWith_iff_isInducedTwoK2Free hG.1).mp hG
  constructor
  · -- Converse (`main.tex:585-587`, plus complete double-star subcase):
    -- if none of the 5 conditions hold, `G` is `P_4` or a double star with `|T| = 1`.
    intro h3
    by_contra hnone
    push Not at hnone
    obtain ⟨hconn, ⟨hXne1, hYne1⟩, ⟨hXu, hYu⟩, ⟨hXT, hYT⟩, hboth3⟩ := hnone
    have hdeg := (connected_iff_forall_degree_pos_of_twoK2Free G hfree (by omega)).mp hconn
    have hXpos : 1 ≤ X.ncard := by
      obtain ⟨u, hu⟩ := exists_universal_of_connected hG hconn (by omega)
      exact (Set.ncard_pos (Set.toFinite X)).mpr ⟨u, hu.1⟩
    have hYpos : 1 ≤ Y.ncard := by
      obtain ⟨w, hw⟩ :=
        exists_universal_of_connected (isBipartiteChainWith_symm hG) hconn (by omega)
      exact (Set.ncard_pos (Set.toFinite Y)).mpr ⟨w, hw.1⟩
    -- Helper proving contradiction when `|A| = 2`, `¬(A ⊆ U_A)`, `|B| ≥ 2`, `|B \ P_B| ≤ 1`.
    have hcontra_side : ∀ {A B : Set V}, IsBipartiteChainWith G A B →
        A.ncard = 2 → ¬(A ⊆ universalVertices G A B) → 2 ≤ B.ncard →
        (B \ pendantVertices G B).ncard ≤ 1 → False := by
      intro A B hAB hA2 hnotU hB2 hT1
      obtain ⟨u, hu⟩ := exists_universal_of_connected hAB hconn (by omega)
      have hAsub : (A \ {u}).ncard = 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem hu.1]; omega
      obtain ⟨v, hvA, hvu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A \ {u}).ncard ≠ 0)
      have hvu' : v ≠ u := fun h ↦ hvu (Set.mem_singleton_iff.mpr h)
      have hAeq : A = {u, v} := by
        symm; apply Set.eq_of_subset_of_ncard_le
        · intro z hz; rcases hz with rfl | rfl; exacts [hu.1, hvA]
        · rw [hA2, Set.ncard_pair hvu'.symm]
        · exact Set.toFinite A
      obtain ⟨t, htN⟩ := Finset.card_pos.mp (hdeg v)
      rw [SimpleGraph.mem_neighborFinset] at htN
      have htB : t ∈ B := adj_mem_other_left hAB.1 hvA htN
      have ht_notP : t ∉ pendantVertices G B := fun hp ↦ by
        have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset t := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hu.2 t htB))
          · exact (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm htN)
        have h2 : 2 ≤ G.degree t := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvu'.symm).symm
            _ ≤ (G.neighborFinset t).card := Finset.card_le_card hsub
        exact absurd hp.2 (by omega)
      have hTeq : B \ pendantVertices G B = {t} := by
        symm; apply Set.eq_of_subset_of_ncard_le
        · intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨htB, ht_notP⟩
        · rw [Set.ncard_singleton]; exact hT1
        · exact Set.toFinite _
      have hPBne : (B \ {t}).Nonempty := by
        have h1 : 0 < (B \ {t}).ncard := by
          rw [Set.ncard_sdiff_singleton_of_mem htB]; omega
        exact Set.nonempty_of_ncard_ne_zero (by omega)
      have hNp : ∀ p ∈ B, p ≠ t → G.neighborSet p = {u} := by
        intro p hp hpt
        have hpP : p ∈ pendantVertices G B := by
          by_contra hnot
          have : p ∈ B \ pendantVertices G B := ⟨hp, hnot⟩
          rw [hTeq, Set.mem_singleton_iff] at this
          exact hpt this
        have huN : u ∈ G.neighborFinset p :=
          (G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm (hu.2 p hp))
        have heq : G.neighborFinset p = {u} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨huN, fun z hz ↦ by
            have hle : ({u, z} : Finset V).card ≤ (G.neighborFinset p).card :=
              Finset.card_le_card (by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption)
            by_contra hne
            rw [Finset.card_pair (Ne.symm hne)] at hle
            have : (G.neighborFinset p).card = 1 := hpP.2
            omega⟩
        ext z
        simp only [SimpleGraph.mem_neighborSet, ← SimpleGraph.mem_neighborFinset, heq,
          Finset.mem_singleton, Set.mem_singleton_iff]
      have hNv : G.neighborSet v = {t} := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro hvz
          have hzB : z ∈ B := adj_mem_other_left hAB.1 hvA hvz
          by_contra hzt
          have : v ∈ G.neighborSet z := SimpleGraph.Adj.symm hvz
          rw [hNp z hzB hzt, Set.mem_singleton_iff] at this
          exact hvu' this
        · rintro rfl; exact htN
      exact double_star_not_three_role_colorable hAB u v t hAeq hvu'.symm htB hPBne
        hu.2 hNv hNp h3
    by_cases hX2 : X.ncard = 2
    · by_cases hY2 : Y.ncard = 2
      · have hY_T1 : (Y \ pendantVertices G Y).ncard ≤ 1 := by
          by_contra hgt
          have hT2 : (Y \ pendantVertices G Y).ncard = 2 := by
            have hle := Set.ncard_le_ncard
              (Set.sdiff_subset (t := pendantVertices G Y)) (Set.toFinite Y)
            omega
          have hPY0 : pendantVertices G Y = ∅ := by
            have hEq : Y \ pendantVertices G Y = Y :=
              Set.eq_of_subset_of_ncard_le Set.sdiff_subset (by omega) (Set.toFinite Y)
            ext y
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hp
            have : y ∈ Y \ pendantVertices G Y := by rw [hEq]; exact hp.1
            exact this.2 hp
          apply hXu hX2
          intro x hxX
          refine ⟨hxX, fun y hyY ↦ ?_⟩
          have hdeg2 : 2 ≤ G.degree y := by
            have h1 := hdeg y
            have hne1 : G.degree y ≠ 1 := fun h ↦ by
              have : y ∈ pendantVertices G Y := ⟨hyY, h⟩
              rw [hPY0] at this; exact this
            omega
          have hsub : G.neighborFinset y ⊆ X.toFinset := fun z hz ↦
            Set.mem_toFinset.mpr (adj_mem_other_right hG.1 hyY
              (SimpleGraph.Adj.symm ((G.mem_neighborFinset _ _).mp hz)))
          have heq : G.neighborFinset y = X.toFinset :=
            Finset.eq_of_subset_of_card_le hsub
              (by rw [← Set.ncard_eq_toFinset_card', hX2]; exact hdeg2)
          exact SimpleGraph.Adj.symm
            ((G.mem_neighborFinset _ _).mp (heq ▸ Set.mem_toFinset.mpr hxX))
        exact hcontra_side hG hX2 (hXu hX2) (by omega) hY_T1
      · have hYgt2 : 2 < Y.ncard := by omega
        exact hcontra_side hG hX2 (hXu hX2) (by omega) (hXT hX2 hYgt2)
    · have hXgt2 : 2 < X.ncard := by omega
      have hY2 : Y.ncard = 2 := by
        have : Y.ncard < 3 := hboth3 (by omega)
        omega
      exact hcontra_side (isBipartiteChainWith_symm hG) hY2 (hYu hY2) (by omega) (hYT hY2 hXgt2)
  · rintro (hdisc | (hX1 | hY1) | (⟨hX2, hXu⟩ | ⟨hY2, hYu⟩) |
        (⟨hX2, hY2, hT2⟩ | ⟨hY2, hX2, hT2⟩) | ⟨hX3, hY3⟩)
    · exact hasKRoleColoring_three_of_not_connected G hG hcard hdisc
    · exact hasKRoleColoring_three_of_card_one G hG hcard hX1
    · exact hasKRoleColoring_three_of_card_one G (isBipartiteChainWith_symm hG) hcard hY1
    · exact hasKRoleColoring_three_of_two_universal G hG hcard hX2 hXu
    · exact hasKRoleColoring_three_of_two_universal G (isBipartiteChainWith_symm hG) hcard hY2 hYu
    · by_cases hconn : G.Connected
      · exact hasKRoleColoring_three_of_x_two_y_gt_two G hG hconn hX2 hY2 hT2
      · exact hasKRoleColoring_three_of_not_connected G hG hcard hconn
    · by_cases hconn : G.Connected
      · exact hasKRoleColoring_three_of_x_two_y_gt_two G (isBipartiteChainWith_symm hG)
          hconn hY2 hX2 hT2
      · exact hasKRoleColoring_three_of_not_connected G hG hcard hconn
    · by_cases hconn : G.Connected
      · exact hasKRoleColoring_three_of_both_ge_three G hG hconn hX3 hY3
      · exact hasKRoleColoring_three_of_not_connected G hG hcard hconn

end Papers.arxiv_2102_01124
