module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A heuristic for listing
   almost-clique minimal separators of a graph", arXiv:2108.07551,
   https://arxiv.org/abs/2108.07551. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07551.TreeDecompositions
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.GraphMinor.CliqueSum

/-!
# Chordal Graphs, Clique Trees, and Minimal Triangulations

This module formalizes Sections 2.3 and 2.7 of Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`).

## Main results

* `isChordal_of_clique_partition`, `treewidth_of_clique_partition`: chordality preservation and
  the treewidth decomposition formula for a graph split across a clique `S` into two sides `A, B`,
  proved via `PaperLib.Combinatorics.GraphMinor.CliqueSum`.
* `prop_simplicial`: characterization of chordal graphs by perfect elimination orders
  (`prop:simplicial`, `main.tex:511-514`).
* `prop_chordal_clique_tree_exists`, `prop_chordal_clique_tree_separators`,
  `counterexample_duplicate_maximal_clique_bags`: clique-tree existence and exact separator
  characterization for chordal graphs (`main.tex:528-532`), together with the counterexample
  showing why distinct bags (`IsJunctionTree`) are required.
* `prop_fill_isTriangulation`, `exists_minimalTriangulation_le`,
  `treewidth_eq_sInf_minimalTriangulation`: bag-filling triangulations (`main.tex:540-543`) and
  the minimal-triangulation characterization of treewidth (`main.tex:536-539`).
* `prop_chordal_noncrossing`: minimal separators of a chordal graph never cross
  (`prop:chordal-noncrossing`, `main.tex:549-553`).
* `minimalTriangulation_same_components`, `prop_chordal_minimal`,
  `cor_minimalTriangulation_maximal_noncrossing`, `triangAlmostCliqueMinSeps_noncrossing`:
  every minimal separator of a minimal triangulation `H` of `G` is a minimal separator of `G`
  (`prop:chordal-minimal`, `main.tex:555-559`), the minimal separators of `H` form a maximal
  pairwise non-crossing family of minimal separators of `G` (`main.tex:560-564`), and the
  heuristic family `A(H, G)` is pairwise non-crossing (`main.tex:156-160, 314-319`).
* `elimTriangulation`, `elimTriangulation_isTriangulation`,
  `elimTriangulation_isPerfectElimination`, `elimTriangulation_maximal_clique_subset`:
  correctness of the elimination-order triangulation procedure (`main.tex:709-718`).
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

/-! ### Clique-Partition Bridge to `SimpleGraph.cliqueSum` -/

section CliquePartition

variable {V : Type*}

/-- Canonical copy of `completeGraph S` inside `G.induce (A ∪ S)` when `S` is a clique of `G`. -/
private def copyLeftOfClique {G : SimpleGraph V} {A S : Set V} (hS : G.IsClique S) :
    Copy (completeGraph S) (G.induce (A ∪ S)) where
  toHom :=
    { toFun := fun s ↦ ⟨s.1, Or.inr s.2⟩
      map_rel' := fun {s₁ s₂} hne ↦ hS s₁.2 s₂.2 (fun h ↦ hne (Subtype.ext h)) }
  injective' _ _ h := Subtype.ext (congrArg (fun z : (A ∪ S : Set V) ↦ z.1) h)

/-- Canonical copy of `completeGraph S` inside `G.induce (B ∪ S)` when `S` is a clique of `G`. -/
private def copyRightOfClique {G : SimpleGraph V} {B S : Set V} (hS : G.IsClique S) :
    Copy (completeGraph S) (G.induce (B ∪ S)) where
  toHom :=
    { toFun := fun s ↦ ⟨s.1, Or.inr s.2⟩
      map_rel' := fun {s₁ s₂} hne ↦ hS s₁.2 s₂.2 (fun h ↦ hne (Subtype.ext h)) }
  injective' _ _ h := Subtype.ext (congrArg (fun z : (B ∪ S : Set V) ↦ z.1) h)

/-- When `V` is partitioned into `A`, `B`, and a clique `S` with no edges between `A` and `B`,
`G` is isomorphic to the clique-sum of `G[A ∪ S]` and `G[B ∪ S]` along `S`. -/
private theorem nonempty_iso_cliqueSum_of_partition {G : SimpleGraph V} {A B S : Set V}
    (hdisjAB : Disjoint A B) (_hdisjAS : Disjoint A S) (_hdisjBS : Disjoint B S)
    (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ G.Adj x y)
    (hS : G.IsClique S) :
    Nonempty (G ≃g cliqueSum (copyLeftOfClique (A := A) hS) (copyRightOfClique (B := B) hS)) := by
  classical
  let g₁ := copyLeftOfClique (A := A) hS
  let g₂ := copyRightOfClique (B := B) hS
  let toQ : V → Quotient (amalgSetoid g₁ g₂) := fun v ↦
    if hv : v ∈ A ∪ S then amalgInl g₁ g₂ ⟨v, hv⟩
    else amalgInr g₁ g₂ ⟨v, by
      have hv_univ : v ∈ A ∪ B ∪ S := by rw [hcov]; trivial
      rcases hv_univ with (hvA | hvB) | hvS
      · exact False.elim (hv (Or.inl hvA))
      · exact Or.inl hvB
      · exact False.elim (hv (Or.inr hvS))⟩
  let fromQ : Quotient (amalgSetoid g₁ g₂) → V :=
    Quotient.lift (Sum.elim Subtype.val Subtype.val) (by
      intro x y hrel
      change (amalgSetoid g₁ g₂).r x y at hrel
      rw [amalgSetoid_rel_iff_of_injective g₁.injective g₂.injective] at hrel
      rcases hrel with rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> rfl)
  have htoQ_inl : ∀ x : (A ∪ S : Set V), toQ x.1 = amalgInl g₁ g₂ x := by
    intro x
    simp only [toQ, x.2, ↓reduceDIte]
  have htoQ_inr : ∀ y : (B ∪ S : Set V), toQ y.1 = amalgInr g₁ g₂ y := by
    intro y
    by_cases hy : y.1 ∈ A ∪ S
    · have hyS : y.1 ∈ S := by
        rcases y.2 with hyB | hyS
        · rcases hy with hyA | hyS
          · exact False.elim (Set.disjoint_left.mp hdisjAB hyA hyB)
          · exact hyS
        · exact hyS
      simp only [toQ, hy, ↓reduceDIte]
      have h1 : (⟨y.1, hy⟩ : (A ∪ S : Set V)) = g₁ ⟨y.1, hyS⟩ := rfl
      have h2 : y = g₂ ⟨y.1, hyS⟩ := rfl
      rw [h1]
      exact (amalgInl_apply_f₁_eq_amalgInr g₁ g₂ ⟨y.1, hyS⟩).trans
        (congrArg (amalgInr g₁ g₂) h2.symm)
    · simp only [toQ, hy, ↓reduceDIte]
  have hleft : Function.LeftInverse fromQ toQ := by
    intro v
    by_cases hv : v ∈ A ∪ S
    · simp only [toQ, hv, ↓reduceDIte, fromQ, amalgInl_def, Quotient.lift_mk, Sum.elim_inl]
    · simp only [toQ, hv, ↓reduceDIte, fromQ, amalgInr_def, Quotient.lift_mk, Sum.elim_inr]
  have hright : Function.RightInverse fromQ toQ := by
    intro q
    rcases exists_amalgInl_or_amalgInr (f₁ := g₁) (f₂ := g₂) q with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hfx : fromQ (amalgInl g₁ g₂ x) = x.1 := by
        simp [fromQ, amalgInl_def]
      rw [hfx, htoQ_inl]
    · have hfy : fromQ (amalgInr g₁ g₂ y) = y.1 := by
        simp [fromQ, amalgInr_def]
      rw [hfy, htoQ_inr]
  let e : V ≃ Quotient (amalgSetoid g₁ g₂) := ⟨toQ, fromQ, hleft, hright⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change (cliqueSum g₁ g₂).Adj (toQ u) (toQ v) ↔ G.Adj u v
  rw [hSum_adj_iff]
  constructor
  · rintro (⟨x₁, x₂, h1, hx₁, hx₂⟩ | ⟨y₁, y₂, h2, hy₁, hy₂⟩)
    · have hu : u = x₁.1 := by
        have := congrArg fromQ hx₁
        simpa [hleft u, fromQ, amalgInl_def] using this.symm
      have hv : v = x₂.1 := by
        have := congrArg fromQ hx₂
        simpa [hleft v, fromQ, amalgInl_def] using this.symm
      rw [hu, hv]; exact h1
    · have hu : u = y₁.1 := by
        have := congrArg fromQ hy₁
        simpa [hleft u, fromQ, amalgInr_def] using this.symm
      have hv : v = y₂.1 := by
        have := congrArg fromQ hy₂
        simpa [hleft v, fromQ, amalgInr_def] using this.symm
      rw [hu, hv]; exact h2
  · intro huv
    have hu_mem : u ∈ A ∪ B ∪ S := by rw [hcov]; trivial
    have hv_mem : v ∈ A ∪ B ∪ S := by rw [hcov]; trivial
    by_cases huA : u ∈ A
    · have hvB : v ∉ B := fun hvB ↦ hanti huA hvB huv
      have hvAS : v ∈ A ∪ S := by
        rcases hv_mem with (h | h) | h
        · exact Or.inl h
        · exact False.elim (hvB h)
        · exact Or.inr h
      left
      exact ⟨⟨u, Or.inl huA⟩, ⟨v, hvAS⟩, huv, (htoQ_inl _).symm, (htoQ_inl _).symm⟩
    · by_cases hvA : v ∈ A
      · have huB : u ∉ B := fun huB ↦ hanti hvA huB huv.symm
        have huAS : u ∈ A ∪ S := by
          rcases hu_mem with (h | h) | h
          · exact Or.inl h
          · exact False.elim (huB h)
          · exact Or.inr h
        left
        exact ⟨⟨u, huAS⟩, ⟨v, Or.inl hvA⟩, huv, (htoQ_inl _).symm, (htoQ_inl _).symm⟩
      · have huBS : u ∈ B ∪ S := by
          rcases hu_mem with (h | h) | h
          · exact False.elim (huA h)
          · exact Or.inl h
          · exact Or.inr h
        have hvBS : v ∈ B ∪ S := by
          rcases hv_mem with (h | h) | h
          · exact False.elim (hvA h)
          · exact Or.inl h
          · exact Or.inr h
        right
        exact ⟨⟨u, huBS⟩, ⟨v, hvBS⟩, huv, (htoQ_inr _).symm, (htoQ_inr _).symm⟩

/-- Gluing two chordal graphs along a clique separator produces a chordal graph. -/
theorem isChordal_of_clique_partition {G : SimpleGraph V} {A B S : Set V}
    (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ G.Adj x y)
    (hS : G.IsClique S)
    (hA : (G.induce (A ∪ S)).IsChordal) (hB : (G.induce (B ∪ S)).IsChordal) :
    G.IsChordal := by
  obtain ⟨e⟩ := nonempty_iso_cliqueSum_of_partition hdisjAB hdisjAS hdisjBS hcov hanti hS
  exact e.isChordal_iff.mpr (hA.cliqueSum hB _ _)

/-- Gluing two finite graphs along a clique separator satisfies
`tw(G) = max (tw(G[A ∪ S])) (tw(G[B ∪ S]))`. -/
theorem treewidth_of_clique_partition [Finite V] {G : SimpleGraph V} {A B S : Set V}
    (hdisjAB : Disjoint A B) (hdisjAS : Disjoint A S) (hdisjBS : Disjoint B S)
    (hcov : A ∪ B ∪ S = Set.univ)
    (hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ G.Adj x y)
    (hS : G.IsClique S) :
    G.treewidth = max (G.induce (A ∪ S)).treewidth (G.induce (B ∪ S)).treewidth := by
  obtain ⟨e⟩ := nonempty_iso_cliqueSum_of_partition hdisjAB hdisjAS hdisjBS hcov hanti hS
  exact e.treewidth_eq.trans (treewidth_cliqueSum _ _)

end CliquePartition

/-! ### Section 2.3: Chordal Graphs, Clique Trees, and Minimal Triangulations -/

section ChordalAndCliqueTrees

variable {V I : Type*}

/-- **Proposition (`prop:simplicial`, `main.tex:511-514`)**:
A finite graph `G` is chordal if and only if it has a perfect elimination order. Directly
recalls `SimpleGraph.isChordal_iff_exists_isPerfectElimination`. -/
theorem prop_simplicial [Fintype V] (G : SimpleGraph V) :
    G.IsChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ :=
  G.isChordal_iff_exists_isPerfectElimination

/-- **Unnumbered Proposition, Part 1 (`main.tex:528-530`)**:
Every finite chordal graph admits a clique tree (`IsJunctionTree`), a tree-decomposition whose
bags are precisely the distinct maximal cliques of `G`. Directly recalls
`SimpleGraph.IsChordal.exists_isJunctionTree`. -/
theorem prop_chordal_clique_tree_exists [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V), G.IsJunctionTree T X :=
  hG.exists_isJunctionTree

/-- Key chordal-graph lemma: in a finite chordal graph `G`, if `S` is a clique and `C ⊆ Sᶜ` is
a nonempty connected set whose external neighborhood contains `S`, then some vertex `v ∈ C` is
adjacent to every vertex of `S`. -/
private theorem exists_vertex_adj_all_of_chordal [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {S : Set V} (hS : G.IsClique S) :
    ∀ (n : ℕ) (C : Set V), C.ncard = n → C ⊆ Sᶜ → C.Nonempty → (G.induce C).Connected →
      (∀ s ∈ S, ∃ u ∈ C, G.Adj u s) → ∃ v ∈ C, ∀ s ∈ S, G.Adj v s := by
  intro n
  induction n with
  | zero =>
    intro C hcard _ hne _ _
    exfalso
    exact hne.ne_empty ((Set.ncard_eq_zero (Set.toFinite C)).mp hcard)
  | succ k ih =>
    intro C hcard hCsub hCne hCconn hfull
    classical
    let H : SimpleGraph (C ∪ S : Set V) := G.induce (C ∪ S)
    have hH : H.IsChordal := hG.induce (C ∪ S)
    by_cases htop : H = ⊤
    · obtain ⟨v, hv⟩ := hCne
      refine ⟨v, hv, fun s hs ↦ ?_⟩
      have hne_vs : (⟨v, Or.inl hv⟩ : (C ∪ S : Set V)) ≠ ⟨s, Or.inr hs⟩ := by
        intro h
        have hv_eq : v = s := congrArg (fun z : (C ∪ S : Set V) ↦ z.1) h
        exact hCsub hv (hv_eq ▸ hs)
      have hadj : H.Adj ⟨v, Or.inl hv⟩ ⟨s, Or.inr hs⟩ := by rw [htop]; exact hne_vs
      exact hadj
    · obtain ⟨x, y, hxy_ne, hxy_nadj, hx_simp, hy_simp⟩ :=
        hH.exists_two_not_adj_isSimplicial_of_ne_top htop
      have hex_simp_C : ∃ z : (C ∪ S : Set V), z.1 ∈ C ∧ H.IsSimplicial z := by
        by_cases hxC : x.1 ∈ C
        · exact ⟨x, hxC, hx_simp⟩
        · have hxS : x.1 ∈ S := x.2.resolve_left hxC
          by_cases hyC : y.1 ∈ C
          · exact ⟨y, hyC, hy_simp⟩
          · have hyS : y.1 ∈ S := y.2.resolve_left hyC
            exfalso
            exact hxy_nadj (hS hxS hyS fun h ↦ hxy_ne (Subtype.ext h))
      obtain ⟨x, hxC, hx_simp⟩ := hex_simp_C
      let C' : Set V := C \ {x.1}
      by_cases hC'ne : C'.Nonempty
      · -- `x` has a neighbor `w ∈ C'` since `G[C]` is connected.
        obtain ⟨u₀, hu₀⟩ := hC'ne
        have hC'ne' : C'.Nonempty := ⟨u₀, hu₀⟩
        obtain ⟨p⟩ := hCconn.preconnected ⟨x.1, hxC⟩ ⟨u₀, hu₀.1⟩
        have hx_ne_u₀ : (⟨x.1, hxC⟩ : C) ≠ ⟨u₀, hu₀.1⟩ := fun h ↦
          hu₀.2 (congrArg Subtype.val h).symm
        have hex_w : ∀ {a b : C}, (G.induce C).Walk a b → a ≠ b →
            ∃ w : C, (G.induce C).Adj a w := by
          intro a b q hne
          cases q with
          | nil => exact False.elim (hne rfl)
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨w, hxw⟩ := hex_w p hx_ne_u₀
        have hwC' : w.1 ∈ C' := ⟨w.2, fun h ↦ hxw.ne (Subtype.ext h.symm)⟩
        have hxwG : G.Adj x.1 w.1 := hxw
        -- Every neighbor of `x` in `C ∪ S` distinct from `w` is adjacent to `w`.
        have hnbr_w : ∀ z ∈ C ∪ S, z ≠ w.1 → G.Adj x.1 z → G.Adj w.1 z := by
          intro z hz hzw hxz
          have hw_mem : (⟨w.1, Or.inl w.2⟩ : (C ∪ S : Set V)) ∈ H.neighborSet x := hxwG
          have hz_mem : (⟨z, hz⟩ : (C ∪ S : Set V)) ∈ H.neighborSet x := hxz
          exact hx_simp hw_mem hz_mem (fun h ↦ hzw (congrArg Subtype.val h).symm)
        have hC'conn : (G.induce C').Connected := by
          let φ : C → C' := fun z ↦
            if hz : z.1 = x.1 then ⟨w.1, hwC'⟩ else ⟨z.1, z.2, hz⟩
          have hstep : ∀ a b : C, (G.induce C).Adj a b →
              (G.induce C').Reachable (φ a) (φ b) := by
            intro a b hab
            by_cases hfa : φ a = φ b
            · rw [hfa]
            · apply Adj.reachable
              by_cases ha : a.1 = x.1
              · have hb : b.1 ≠ x.1 := fun h ↦ hab.ne (Subtype.ext (ha.trans h.symm))
                have hbw : b.1 ≠ w.1 := fun h ↦ hfa (by simp [φ, ha, h])
                simp only [φ, ha, hb, ↓reduceDIte, induce_adj]
                exact hnbr_w b.1 (Or.inl b.2) hbw (ha ▸ hab)
              · by_cases hb : b.1 = x.1
                · have haw : a.1 ≠ w.1 := fun h ↦ hfa (by simp [φ, hb, h])
                  simp only [φ, ha, hb, ↓reduceDIte, induce_adj]
                  exact (hnbr_w a.1 (Or.inl a.2) haw (hb ▸ hab.symm)).symm
                · simp only [φ, ha, hb, ↓reduceDIte, induce_adj]
                  exact hab
          have hwalk : ∀ {a b : C} (q : (G.induce C).Walk a b),
              (G.induce C').Reachable (φ a) (φ b) := by
            intro a b q
            induction q with
            | nil => exact Reachable.refl _
            | cons hadj q ih => exact (hstep _ _ hadj).trans ih
          have : Nonempty C' := ⟨⟨w.1, hwC'⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨q⟩ := hCconn.preconnected ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
          have ha_ne : a.1 ≠ x.1 := a.2.2
          have hb_ne : b.1 ≠ x.1 := b.2.2
          have ha : φ ⟨a.1, a.2.1⟩ = a := by simp [φ, ha_ne]
          have hb : φ ⟨b.1, b.2.1⟩ = b := by simp [φ, hb_ne]
          simpa [ha, hb] using hwalk q
        have hfull' : ∀ s ∈ S, ∃ u ∈ C', G.Adj u s := by
          intro s hs
          obtain ⟨u, huC, hus⟩ := hfull s hs
          by_cases hux : u = x.1
          · refine ⟨w.1, hwC', hnbr_w s (Or.inr hs) (fun h ↦ hCsub w.2 (h ▸ hs)) (hux ▸ hus)⟩
          · exact ⟨u, ⟨huC, hux⟩, hus⟩
        have hcard' : C'.ncard = k := by
          rw [Set.ncard_sdiff_singleton_of_mem hxC, hcard]
          simp
        obtain ⟨v, hvC', hvS⟩ :=
          ih C' hcard' (Set.sdiff_subset.trans hCsub) hC'ne' hC'conn hfull'
        exact ⟨v, hvC'.1, hvS⟩
      · -- `C = {x.1}`, so `x.1` itself is adjacent to all of `S`.
        rw [Set.not_nonempty_iff_eq_empty] at hC'ne
        refine ⟨x.1, hxC, fun s hs ↦ ?_⟩
        obtain ⟨u, huC, hus⟩ := hfull s hs
        have hux : u = x.1 := by
          by_contra hne
          have : u ∈ C' := ⟨huC, hne⟩
          rw [hC'ne] at this
          exact this
        exact hux ▸ hus

/-- **Unnumbered Proposition, Part 2 (`main.tex:531-532`, for clique trees `IsJunctionTree`)**:
For every finite chordal graph `G` and every clique tree `(T, X)` of `G` (a tree-decomposition
whose bags are distinct maximal cliques of `G`), the set of separators induced by edges of `T`
equals the set of all minimal separators of `G`. -/
theorem prop_chordal_clique_tree_separators [Finite V] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hG : G.IsChordal) (hJT : G.IsJunctionTree T X) :
    {S : Set V | InducesSeparator T X S} = {S : Set V | IsMinimalSeparator G S} := by
  classical
  ext S
  simp only [Set.mem_ofPred_eq, inducesSeparator_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    have hTD := hJT.isTreeDecomposition
    have hXi_max := hJT.bag_maximal_isClique i
    have hXj_max := hJT.bag_maximal_isClique j
    have hne_ij : i ≠ j := hij.ne
    have hne_bag : X i ≠ X j := fun h ↦ hne_ij (hJT.bag_injective h)
    have hnot_sub_ij : ¬ X i ⊆ X j := fun hsub ↦
      hne_bag (hXi_max.eq_of_le hXj_max.prop hsub)
    have hnot_sub_ji : ¬ X j ⊆ X i := fun hsub ↦
      hne_bag (hXj_max.eq_of_le hXi_max.prop hsub).symm
    obtain ⟨a, haXi, haXj⟩ := Set.not_subset.mp hnot_sub_ij
    obtain ⟨b, hbXj, hbXi⟩ := Set.not_subset.mp hnot_sub_ji
    have hsep_prop := prop_edge_separator hTD hij
    have ha_side : a ∈ sideVertices T X i j \ sideVertices T X j i := by
      refine ⟨mem_sideVertices_iff.mpr ⟨i, self_mem_treeSide T i j, haXi⟩, fun hji ↦ ?_⟩
      have hmem : a ∈ sideVertices T X i j ∩ sideVertices T X j i :=
        ⟨mem_sideVertices_iff.mpr ⟨i, self_mem_treeSide T i j, haXi⟩, hji⟩
      rw [hsep_prop.1] at hmem
      exact haXj hmem.2
    have hb_side : b ∈ sideVertices T X j i \ sideVertices T X i j := by
      refine ⟨mem_sideVertices_iff.mpr ⟨j, self_mem_treeSide T j i, hbXj⟩, fun hij' ↦ ?_⟩
      have hmem : b ∈ sideVertices T X i j ∩ sideVertices T X j i :=
        ⟨hij', mem_sideVertices_iff.mpr ⟨j, self_mem_treeSide T j i, hbXj⟩⟩
      rw [hsep_prop.1] at hmem
      exact hbXi hmem.1
    have hab_sep : G.IsVertexSep a b (X i ∩ X j) := hsep_prop.2 a ha_side b hb_side
    have ha_not : a ∉ X i ∩ X j := hab_sep.1
    have hb_not : b ∉ X i ∩ X j := hab_sep.2.1
    let Ca := componentOf G (X i ∩ X j)ᶜ a ha_not
    let Cb := componentOf G (X i ∩ X j)ᶜ b hb_not
    have hCa := isComponentOf_componentOf G (X i ∩ X j)ᶜ ha_not
    have hCb := isComponentOf_componentOf G (X i ∩ X j)ᶜ hb_not
    have hCa_full : externalNeighborhood G Ca = X i ∩ X j := by
      apply Set.Subset.antisymm hCa.externalNeighborhood_subset
      intro s hs
      rw [mem_externalNeighborhood_iff]
      refine ⟨fun hsCa ↦ hCa.subset hsCa hs, a, self_mem_componentOf G (X i ∩ X j)ᶜ ha_not, ?_⟩
      exact hXi_max.prop haXi hs.1 (fun h ↦ ha_not (h ▸ hs))
    have hCb_full : externalNeighborhood G Cb = X i ∩ X j := by
      apply Set.Subset.antisymm hCb.externalNeighborhood_subset
      intro s hs
      rw [mem_externalNeighborhood_iff]
      refine ⟨fun hsCb ↦ hCb.subset hsCb hs, b, self_mem_componentOf G (X i ∩ X j)ᶜ hb_not, ?_⟩
      exact hXj_max.prop hbXj hs.2 (fun h ↦ hb_not (h ▸ hs))
    have hne_comp : Ca ≠ Cb := by
      intro heq
      rw [isVertexSep_iff_not_reachable_induce_compl] at hab_sep
      obtain ⟨_, _, hnreach⟩ := hab_sep
      have hb_in : b ∈ Ca := by rw [heq]; exact self_mem_componentOf G (X i ∩ X j)ᶜ hb_not
      rw [mem_componentOf_iff ha_not] at hb_in
      exact hnreach hb_in.2
    rw [isMinimalSeparator_iff_exists_two_fullComponents]
    exact ⟨Ca, Cb, isFullComponent_iff.mpr ⟨hCa, hCa_full⟩,
      isFullComponent_iff.mpr ⟨hCb, hCb_full⟩, hne_comp⟩
  · intro hS
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hS
    have hdisj : Disjoint C₁ C₂ :=
      (hC₁.isComponentOf.eq_or_disjoint hC₂.isComponentOf).resolve_left hne
    obtain ⟨a, b, hab_min⟩ := isMinimalSeparator_iff.mp hS
    have hS_cl : G.IsClique S := hG.isClique_of_isMinVertexSep hab_min
    have hfull₁ : ∀ s ∈ S, ∃ u ∈ C₁, G.Adj u s := fun s hs ↦
      (mem_externalNeighborhood_iff.mp (hC₁.externalNeighborhood_eq.symm ▸ hs)).2
    have hfull₂ : ∀ s ∈ S, ∃ u ∈ C₂, G.Adj u s := fun s hs ↦
      (mem_externalNeighborhood_iff.mp (hC₂.externalNeighborhood_eq.symm ▸ hs)).2
    obtain ⟨v₁, hv₁C₁, hv₁S⟩ := exists_vertex_adj_all_of_chordal hG hS_cl C₁.ncard C₁ rfl
      hC₁.isComponentOf.subset hC₁.isComponentOf.nonempty hC₁.isComponentOf.connected hfull₁
    obtain ⟨v₂, hv₂C₂, hv₂S⟩ := exists_vertex_adj_all_of_chordal hG hS_cl C₂.ncard C₂ rfl
      hC₂.isComponentOf.subset hC₂.isComponentOf.nonempty hC₂.isComponentOf.connected hfull₂
    have hcl₁ : G.IsClique (insert v₁ S) := by
      intro x hx y hy hne_xy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact False.elim (hne_xy rfl)
      · exact hv₁S y hyS
      · exact (hv₁S x hxS).symm
      · exact hS_cl hxS hyS hne_xy
    have hcl₂ : G.IsClique (insert v₂ S) := by
      intro x hx y hy hne_xy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact False.elim (hne_xy rfl)
      · exact hv₂S y hyS
      · exact (hv₂S x hxS).symm
      · exact hS_cl hxS hyS hne_xy
    let F : Fintype V := Fintype.ofFinite V
    obtain ⟨K₁, hK₁_mem, hK₁_sub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique
      (S := (Set.toFinite (insert v₁ S)).toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact hcl₁)
    obtain ⟨K₂, hK₂_mem, hK₂_sub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique
      (S := (Set.toFinite (insert v₂ S)).toFinset)
      (by rw [Set.Finite.coe_toFinset]; exact hcl₂)
    have hK₁_max : Maximal G.IsClique (K₁ : Set V) :=
      G.maximal_isClique_of_mem_maximalCliquesFinset hK₁_mem
    have hK₂_max : Maximal G.IsClique (K₂ : Set V) :=
      G.maximal_isClique_of_mem_maximalCliquesFinset hK₂_mem
    have hS_sub_K₁ : S ⊆ (K₁ : Set V) := fun s hs ↦
      hK₁_sub ((Set.Finite.mem_toFinset _).mpr (Or.inr hs))
    have hS_sub_K₂ : S ⊆ (K₂ : Set V) := fun s hs ↦
      hK₂_sub ((Set.Finite.mem_toFinset _).mpr (Or.inr hs))
    have hv₁_K₁ : v₁ ∈ (K₁ : Set V) :=
      hK₁_sub ((Set.Finite.mem_toFinset _).mpr (Or.inl rfl))
    have hv₂_K₂ : v₂ ∈ (K₂ : Set V) :=
      hK₂_sub ((Set.Finite.mem_toFinset _).mpr (Or.inl rfl))
    have hK₂_disj_C₁ : Disjoint (K₂ : Set V) C₁ := by
      rw [Set.disjoint_left]
      intro z hzK₂ hzC₁
      have hzv₂ : z ≠ v₂ := fun h ↦ Set.disjoint_left.mp hdisj hzC₁ (h ▸ hv₂C₂)
      have hadj : G.Adj z v₂ := hK₂_max.prop hzK₂ hv₂_K₂ hzv₂
      exact hC₁.isComponentOf.not_adj hzC₁ ⟨hC₂.isComponentOf.subset hv₂C₂,
        Set.disjoint_right.mp hdisj hv₂C₂⟩ hadj
    obtain ⟨i₁, hi₁⟩ := hJT.exists_bag_eq_of_maximal_isClique hK₁_max
    obtain ⟨i₂, hi₂⟩ := hJT.exists_bag_eq_of_maximal_isClique hK₂_max
    obtain ⟨p, hp, _⟩ := hJT.isTree.existsUnique_path i₁ i₂
    -- Every bag along `p` contains `S` (since `S ⊆ X i₁ ∩ X i₂`), and `X i₁` meets `C₁`
    -- while `X i₂` is disjoint from `C₁`. Find the first transition edge on `p`.
    have hstep_edge : ∀ {u w : I} (q : T.Walk u w),
        (∀ t ∈ q.support, S ⊆ X t) →
        (X u ∩ C₁).Nonempty → Disjoint (X w) C₁ →
        ∃ a b : I, T.Adj a b ∧ (X a ∩ C₁).Nonempty ∧ Disjoint (X b) C₁ ∧
          S ⊆ X a ∧ S ⊆ X b := by
      intro u w q hSq hu hw
      induction q with
      | nil =>
        obtain ⟨z, hzX, hzC₁⟩ := hu
        exact False.elim (Set.disjoint_left.mp hw hzX hzC₁)
      | @cons a b c hab q' ih =>
        by_cases hb : Disjoint (X b) C₁
        · exact ⟨a, b, hab, hu, hb, hSq a (by simp), hSq b (by simp)⟩
        · rw [Set.not_disjoint_iff_nonempty_inter] at hb
          exact ih (fun t ht ↦ hSq t (by simp [ht])) hb hw
    have hS_path : ∀ t ∈ p.support, S ⊆ X t := fun t ht s hs ↦
      hJT.isTreeDecomposition.inter_subset_of_mem_path hp ht
        ⟨hi₁.symm ▸ hS_sub_K₁ hs, hi₂.symm ▸ hS_sub_K₂ hs⟩
    obtain ⟨a, b, hab, ⟨z, hzXa, hzC₁⟩, hXb_disj, hSa, hSb⟩ :=
      hstep_edge p hS_path ⟨v₁, hi₁.symm ▸ hv₁_K₁, hv₁C₁⟩ (hi₂.symm ▸ hK₂_disj_C₁)
    refine ⟨a, b, hab, ?_⟩
    apply Set.Subset.antisymm _ (Set.subset_inter hSa hSb)
    intro x ⟨hxXa, hxXb⟩
    by_contra hxS
    have hxC₁ : x ∈ C₁ := by
      by_contra hnxC₁
      have hxz : x ≠ z := fun h ↦ hnxC₁ (h ▸ hzC₁)
      have hadj : G.Adj z x := (hJT.bag_isClique a) hzXa hxXa hxz.symm
      exact hC₁.isComponentOf.not_adj hzC₁ ⟨hxS, hnxC₁⟩ hadj
    exact Set.disjoint_left.mp hXb_disj hxXb hxC₁

/-- **Formalization-note counterexample (`main.tex:528-532`)**:
Without requiring bags to be distinct (injectivity / clique-tree condition), a
tree-decomposition of a chordal graph whose every bag is a maximal clique can induce a
non-minimal separator: on `K_2` with `T = K_2` and duplicate bags `X_0 = X_1 = Set.univ`,
every bag is a maximal clique, yet `X_0 ∩ X_1 = Set.univ` is not a minimal separator. -/
theorem counterexample_duplicate_maximal_clique_bags :
    ∃ (T : SimpleGraph (Fin 2)) (X : Fin 2 → Set (Fin 2)),
      (completeGraph (Fin 2)).IsChordal ∧
      (completeGraph (Fin 2)).IsTreeDecomposition T X ∧
      (∀ i : Fin 2, Maximal (completeGraph (Fin 2)).IsClique (X i)) ∧
      InducesSeparator T X Set.univ ∧
      ¬ IsMinimalSeparator (completeGraph (Fin 2)) Set.univ := by
  let T : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  let X : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
  refine ⟨T, X, isChordal_top, ?_, ?_, ?_, ?_⟩
  · rw [isTreeDecomposition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
      · fin_cases a <;> fin_cases b
        · exact Reachable.refl _
        · exact Adj.reachable (by decide)
        · exact Adj.reachable (by decide)
        · exact Reachable.refl _
      · intro v c hc
        have hlen := hc.three_le_length
        have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) := by
          simpa using hc.support_nodup.length_le_card
        have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        have htail : c.support.tail.length = c.length := by simp [Walk.length_support]
        omega
    · simp [X, Set.iUnion_const]
    · intro u v _; exact ⟨0, trivial, trivial⟩
    · intro v ⟨a, _⟩ ⟨b, _⟩
      fin_cases a <;> fin_cases b
      · exact Reachable.refl _
      · exact Adj.reachable (show T.Adj 0 1 by decide)
      · exact Adj.reachable (show T.Adj 1 0 by decide)
      · exact Reachable.refl _
  · intro i
    exact ⟨fun _ _ _ _ h ↦ h, fun _ _ _ ↦ Set.subset_univ _⟩
  · rw [inducesSeparator_iff]
    exact ⟨0, 1, by decide, by simp [X]⟩
  · intro hmin
    rw [isMinimalSeparator_iff] at hmin
    obtain ⟨a, _, hsep⟩ := hmin
    exact hsep.1.1 trivial

/-- **Unnumbered Proposition (`main.tex:540-543`)**:
For every graph `G` and every tree-decomposition `(T, X)` of `G`, `fill(G, T)` is a
triangulation of `G`. -/
theorem prop_fill_isTriangulation {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) : IsTriangulation G (tdFill G X) := by
  rw [isTriangulation_iff]
  refine ⟨le_tdFill G X, ?_⟩
  have hTD_fill : (tdFill G X).IsTreeDecomposition T X := by
    rw [isTreeDecomposition_iff]
    refine ⟨hTD.isTree, hTD.iUnion_eq_univ, ?_, hTD.preconnected_fiber⟩
    intro u v huv
    rw [tdFill_adj_iff] at huv
    rcases huv with hG | ⟨_, i, hu, hv⟩
    · exact hTD.exists_bag_of_adj hG
    · exact ⟨i, hu, hv⟩
  exact hTD_fill.isChordal_of_forall_isClique (isClique_tdFill_bag G X)

/-- Every triangulation of a finite graph `G` contains a minimal triangulation of `G`. -/
theorem exists_minimalTriangulation_le [Finite V] {G H₀ : SimpleGraph V}
    (hT : IsTriangulation G H₀) :
    ∃ H : SimpleGraph V, H ≤ H₀ ∧ IsMinimalTriangulation G H := by
  classical
  let F : Fintype V := Fintype.ofFinite V
  let S : Set (SimpleGraph V) := {H | H ≤ H₀ ∧ IsTriangulation G H}
  have hne : S.Nonempty := ⟨H₀, le_rfl, hT⟩
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨H, hHS, hmin⟩ := hfin.exists_minimal hne
  refine ⟨H, hHS.1, isMinimalTriangulation_iff.mpr ⟨hHS.2, fun H' hT' hle ↦ ?_⟩⟩
  exact le_antisymm hle (hmin ⟨hle.trans hHS.1, hT'⟩ hle)

/-- **Inline remark (`main.tex:536-539`)**:
For every finite nonempty graph `G`, `tw(G)` is the smallest `k` such that `G` admits a
minimal triangulation with clique number `k + 1` (equivalently, `tw(G)` is the minimum of
`ω(H) - 1` over all minimal triangulations `H` of `G`). -/
theorem treewidth_eq_sInf_minimalTriangulation [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth = sInf {k : ℕ | ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧
      H.cliqueNum = k + 1} := by
  classical
  have hbdd : ∀ G' : SimpleGraph V, BddAbove {n : ℕ | ∃ s : Finset V, G'.IsNClique n s} := by
    let F : Fintype V := Fintype.ofFinite V
    intro G'
    exact ⟨Fintype.card V, fun m ⟨s, hs⟩ ↦ hs.2 ▸ Finset.card_le_univ s⟩
  have hle_iff : ∀ k : ℕ, G.treewidth ≤ k ↔
      ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ H.cliqueNum ≤ k + 1 := by
    intro k
    rw [G.treewidth_le_iff_exists_isChordal_supergraph]
    constructor
    · rintro ⟨H₀, hGH₀, hch, hcl⟩
      obtain ⟨H, hHH₀, hmin⟩ := exists_minimalTriangulation_le (isTriangulation_iff.mpr ⟨hGH₀, hch⟩)
      have hcl' : H.cliqueNum ≤ H₀.cliqueNum := by
        apply csSup_le
        · exact ⟨0, ∅, by simp⟩
        · rintro m ⟨s, hs⟩
          exact le_csSup (hbdd H₀) ⟨s, hs.mono hHH₀⟩
      exact ⟨H, hmin, hcl'.trans hcl⟩
    · rintro ⟨H, hmin, hcl⟩
      have hT := (isMinimalTriangulation_iff.mp hmin).1
      rw [isTriangulation_iff] at hT
      exact ⟨H, hT.1, hT.2, hcl⟩
  have hmem : G.treewidth ∈ {k : ℕ | ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧
      H.cliqueNum = k + 1} := by
    obtain ⟨H, hmin, hcl⟩ := (hle_iff G.treewidth).mp le_rfl
    have hT := (isMinimalTriangulation_iff.mp hmin).1
    rw [isTriangulation_iff] at hT
    have htw_le : G.treewidth ≤ H.treewidth := G.treewidth_mono hT.1
    have hH_tw : H.treewidth = H.cliqueNum - 1 := hT.2.treewidth_eq_cliqueNum_sub_one
    have hpos : 1 ≤ H.cliqueNum := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact le_csSup (hbdd H) ⟨{v}, by simp⟩
    refine ⟨H, hmin, by omega⟩
  apply le_antisymm
  · apply le_csInf ⟨G.treewidth, hmem⟩
    rintro k ⟨H, hmin, hcl⟩
    exact (hle_iff k).mpr ⟨H, hmin, hcl.le⟩
  · exact Nat.sInf_le hmem

/-- **Proposition (`prop:chordal-noncrossing`, `main.tex:549-553`)**:
If `G` is chordal, then no pair of minimal separators `S₁` and `S₂` of `G` cross each other. -/
theorem prop_chordal_noncrossing {G : SimpleGraph V} (hG : G.IsChordal) {S₁ S₂ : Set V}
    (hS₂ : IsMinimalSeparator G S₂) : ¬ Crosses G S₁ S₂ := by
  intro hcross
  rw [crosses_iff] at hcross
  obtain ⟨a, ha, b, hb, hab⟩ := hcross
  rw [isMinimalSeparator_iff] at hS₂
  obtain ⟨u, v, huv⟩ := hS₂
  have hcl : G.IsClique S₂ := hG.isClique_of_isMinVertexSep huv
  exact hab.not_adj (hcl ha hb hab.ne)

/-- Key minimal-triangulation component lemma: if `H` is a minimal triangulation of `G` and `S`
is a clique of `H`, then every component `C` of `H \ S` is also a connected component of `G \ S`
and satisfies `N_G(C) = N_H(C)`. -/
theorem minimalTriangulation_same_components {G H : SimpleGraph V}
    (hmin : IsMinimalTriangulation G H) {S : Set V} (hS : H.IsClique S) :
    ∀ C : Set V, IsComponentOf H Sᶜ C →
      IsComponentOf G Sᶜ C ∧ externalNeighborhood G C = externalNeighborhood H C := by
  classical
  have hT := (isMinimalTriangulation_iff.mp hmin).1
  rw [isTriangulation_iff] at hT
  obtain ⟨hGH, hHch⟩ := hT
  have hminimal := (isMinimalTriangulation_iff.mp hmin).2
  intro C hC
  -- Step 1: `G[C]` is connected; otherwise deleting `H`-edges between two disconnected pieces
  -- of `G[C]` yields a strictly smaller chordal supergraph of `G`.
  have hC_conn_G : (G.induce C).Connected := by
    obtain ⟨x₀, hx₀C⟩ := hC.nonempty
    let A : Set V := componentOf G C x₀ hx₀C
    have hA : IsComponentOf G C A := isComponentOf_componentOf G C hx₀C
    by_cases hAC : A = C
    · rw [← hAC]; exact hA.connected
    · exfalso
      let B : Set V := (A ∪ S)ᶜ
      have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun _ h hB ↦ hB (Or.inl h)
      have hdisjAS : Disjoint A S :=
        Set.disjoint_left.mpr fun _ h hS_mem ↦ hC.subset (hA.subset h) hS_mem
      have hdisjBS : Disjoint B S := Set.disjoint_left.mpr fun _ hB hS_mem ↦ hB (Or.inr hS_mem)
      have hcov : A ∪ B ∪ S = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_compl_iff, B, Set.mem_univ, iff_true]; tauto
      -- Define `H'` by dropping all `H`-edges between `A` and `B`.
      let H' : SimpleGraph V :=
        { Adj := fun u v ↦ H.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦
            h.2 (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
          loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩ }
      have hH'_le_H : H' ≤ H := fun _ _ h ↦ h.1
      have hG_le_H' : G ≤ H' := by
        intro u v huv
        refine ⟨hGH huv, ?_⟩
        rintro (⟨huA, hvB⟩ | ⟨huB, hvA⟩)
        · have hvS : v ∉ S := fun h ↦ hvB (Or.inr h)
          have hvC : v ∈ C := by
            by_contra hnvC
            exact hC.not_adj (hA.subset huA) ⟨hvS, hnvC⟩ (hGH huv)
          exact hA.not_adj huA ⟨hvC, fun hvA ↦ hvB (Or.inl hvA)⟩ huv
        · have huS : u ∉ S := fun h ↦ huB (Or.inr h)
          have huC : u ∈ C := by
            by_contra hnuC
            exact hC.not_adj (hA.subset hvA) ⟨huS, hnuC⟩ (hGH huv.symm)
          exact hA.not_adj hvA ⟨huC, fun huA ↦ huB (Or.inl huA)⟩ huv.symm
      have hH'_AS : H'.induce (A ∪ S) = H.induce (A ∪ S) := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [induce_adj, H', and_iff_left_iff_imp]
        rintro _ (⟨_, hvB⟩ | ⟨huB, _⟩)
        · exact hvB hv
        · exact huB hu
      have hH'_BS : H'.induce (B ∪ S) = H.induce (B ∪ S) := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [induce_adj, H', and_iff_left_iff_imp]
        rintro _ (⟨huA, _⟩ | ⟨_, hvA⟩)
        · rcases hu with huB | huS
          · exact huB (Or.inl huA)
          · exact Set.disjoint_left.mp hdisjAS huA huS
        · rcases hv with hvB | hvS
          · exact hvB (Or.inl hvA)
          · exact Set.disjoint_left.mp hdisjAS hvA hvS
      have hS_H' : H'.IsClique S := by
        intro u hu v hv hne
        refine ⟨hS hu hv hne, ?_⟩
        rintro (⟨huA, _⟩ | ⟨huB, _⟩)
        · exact Set.disjoint_left.mp hdisjAS huA hu
        · exact huB (Or.inr hu)
      have hH'_ch : H'.IsChordal :=
        isChordal_of_clique_partition hdisjAB hdisjAS hdisjBS hcov
          (fun _ huA _ hvB h ↦ h.2 (Or.inl ⟨huA, hvB⟩)) hS_H'
          (hH'_AS ▸ hHch.induce _) (hH'_BS ▸ hHch.induce _)
      have hH'_eq : H' = H := hminimal H' (isTriangulation_iff.mpr ⟨hG_le_H', hH'_ch⟩) hH'_le_H
      -- Yet `C` is connected in `H`, and `A ⊂ C`, so there must be an `H`-edge between `A` and
      -- `C \ A ⊆ B`, contradicting `H' = H`.
      obtain ⟨y₀, hy₀C, hy₀A⟩ :=
        Set.not_subset.mp fun hsub ↦ hAC (Set.Subset.antisymm hA.subset hsub)
      obtain ⟨p⟩ := hC.connected.preconnected ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩
      have hex_cross : ∀ {a b : C} (q : (H.induce C).Walk a b),
          a.1 ∈ A → b.1 ∉ A → ∃ u v : C, H.Adj u.1 v.1 ∧ u.1 ∈ A ∧ v.1 ∉ A := by
        intro a b q ha hb
        induction q with
        | nil => exact False.elim (hb ha)
        | @cons u v w huv q' ih =>
          by_cases hv : v.1 ∈ A
          · exact ih hv hb
          · exact ⟨u, v, huv, ha, hv⟩
      obtain ⟨u, v, huv, huA, hvA⟩ := hex_cross p (self_mem_componentOf G C hx₀C) hy₀A
      have hvB : v.1 ∈ B := fun h ↦ by
        rcases h with hvA' | hvS
        · exact hvA hvA'
        · exact hC.subset v.2 hvS
      have huv' : H'.Adj u.1 v.1 := hH'_eq.symm ▸ huv
      exact huv'.2 (Or.inl ⟨huA, hvB⟩)
  have hC_comp_G : IsComponentOf G Sᶜ C :=
    isComponentOf_iff.mpr ⟨hC.subset, hC_conn_G, fun _ hx _ hy hadj ↦ hC.not_adj hx hy (hGH hadj)⟩
  refine ⟨hC_comp_G, ?_⟩
  -- Step 2: `N_G(C) = N_H(C)`; otherwise deleting all `H`-edges between `C` and some
  -- `s ∈ N_H(C) \ N_G(C)` yields a strictly smaller chordal supergraph of `G`.
  apply Set.Subset.antisymm
  · intro s hs
    rw [mem_externalNeighborhood_iff] at hs ⊢
    exact ⟨hs.1, hs.2.choose, hs.2.choose_spec.1, hGH hs.2.choose_spec.2⟩
  · intro s hsH
    by_contra hsG
    have hsS : s ∈ S := hC.externalNeighborhood_subset hsH
    let S' : Set V := S \ {s}
    let B : Set V := (C ∪ S')ᶜ
    have hdisjCB : Disjoint C B := Set.disjoint_left.mpr fun _ h hB ↦ hB (Or.inl h)
    have hdisjCS' : Disjoint C S' :=
      Set.disjoint_left.mpr fun _ hx hS' ↦ hC.subset hx hS'.1
    have hdisjBS' : Disjoint B S' := Set.disjoint_left.mpr fun _ hB hS' ↦ hB (Or.inr hS')
    have hcov : C ∪ B ∪ S' = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_compl_iff, B, Set.mem_univ, iff_true]; tauto
    let H' : SimpleGraph V :=
      { Adj := fun u v ↦ H.Adj u v ∧ ¬ ((u ∈ C ∧ v = s) ∨ (u = s ∧ v ∈ C))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦
          h.2 (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
        loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩ }
    have hH'_le_H : H' ≤ H := fun _ _ h ↦ h.1
    have hG_le_H' : G ≤ H' := by
      intro u v huv
      refine ⟨hGH huv, ?_⟩
      rintro (⟨huC, rfl⟩ | ⟨rfl, hvC⟩)
      · exact hsG (mem_externalNeighborhood_iff.mpr ⟨fun hsC ↦ hC.subset hsC hsS, u, huC, huv⟩)
      · exact hsG (mem_externalNeighborhood_iff.mpr
          ⟨fun hsC ↦ hC.subset hsC hsS, v, hvC, huv.symm⟩)
    have hH'_anti : ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ B → ¬ H'.Adj x y := by
      intro x hxC y hyB hxy
      by_cases hys : y = s
      · exact hxy.2 (Or.inl ⟨hxC, hys⟩)
      · have hyS : y ∉ S := fun hyS ↦ hyB (Or.inr ⟨hyS, hys⟩)
        exact hC.not_adj hxC ⟨hyS, fun hyC ↦ hyB (Or.inl hyC)⟩ hxy.1
    have hH'_CS' : H'.induce (C ∪ S') = H.induce (C ∪ S') := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, H', and_iff_left_iff_imp]
      rintro _ (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · rcases hv with hvC | hvS'
        · exact hC.subset hvC hsS
        · exact hvS'.2 rfl
      · rcases hu with huC | huS'
        · exact hC.subset huC hsS
        · exact huS'.2 rfl
    have hH'_BS' : H'.induce (B ∪ S') = H.induce (B ∪ S') := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, H', and_iff_left_iff_imp]
      rintro _ (⟨huC, _⟩ | ⟨_, hvC⟩)
      · rcases hu with huB | huS'
        · exact huB (Or.inl huC)
        · exact hC.subset huC huS'.1
      · rcases hv with hvB | hvS'
        · exact hvB (Or.inl hvC)
        · exact hC.subset hvC hvS'.1
    have hS'_H' : H'.IsClique S' := by
      intro u hu v hv hne
      refine ⟨hS hu.1 hv.1 hne, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact hv.2 rfl
      · exact hu.2 rfl
    have hH'_ch : H'.IsChordal :=
      isChordal_of_clique_partition hdisjCB hdisjCS' hdisjBS' hcov hH'_anti hS'_H'
        (hH'_CS' ▸ hHch.induce _) (hH'_BS' ▸ hHch.induce _)
    have hH'_eq : H' = H := hminimal H' (isTriangulation_iff.mpr ⟨hG_le_H', hH'_ch⟩) hH'_le_H
    obtain ⟨_, u, huC, hus⟩ := mem_externalNeighborhood_iff.mp hsH
    have hus' : H'.Adj u s := hH'_eq.symm ▸ hus
    exact hus'.2 (Or.inl ⟨huC, rfl⟩)

/-- **Proposition (`prop:chordal-minimal`, `main.tex:555-559`)**:
If `H` is a minimal triangulation of `G`, then every minimal separator of `H` is a minimal
separator of `G`. -/
theorem prop_chordal_minimal {G H : SimpleGraph V}
    (hmin : IsMinimalTriangulation G H) {S : Set V} (hS : IsMinimalSeparator H S) :
    IsMinimalSeparator G S := by
  have hHch : H.IsChordal := (isTriangulation_iff.mp (isMinimalTriangulation_iff.mp hmin).1).2
  obtain ⟨u, v, huv⟩ := isMinimalSeparator_iff.mp hS
  have hS_cl : H.IsClique S := hHch.isClique_of_isMinVertexSep huv
  obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hS
  have h1 := minimalTriangulation_same_components hmin hS_cl C₁ hC₁.isComponentOf
  have h2 := minimalTriangulation_same_components hmin hS_cl C₂ hC₂.isComponentOf
  rw [isMinimalSeparator_iff_exists_two_fullComponents]
  exact ⟨C₁, C₂,
    isFullComponent_iff.mpr ⟨h1.1, h1.2.trans hC₁.externalNeighborhood_eq⟩,
    isFullComponent_iff.mpr ⟨h2.1, h2.2.trans hC₂.externalNeighborhood_eq⟩, hne⟩

/-- **Unnumbered Corollary (`main.tex:560-564`, Parra–Scheffler 1997)**:
If `H` is a minimal triangulation of a finite graph `G`, then the set of all minimal separators
of `H` is an inclusion-maximal set of pairwise non-crossing minimal separators of `G`. -/
theorem cor_minimalTriangulation_maximal_noncrossing [Finite V] {G H : SimpleGraph V}
    (hmin : IsMinimalTriangulation G H) :
    Maximal (fun ℱ : Set (Set V) ↦ (∀ S ∈ ℱ, IsMinimalSeparator G S) ∧
      IsPairwiseNonCrossing G ℱ) {S : Set V | IsMinimalSeparator H S} := by
  classical
  have hT := (isMinimalTriangulation_iff.mp hmin).1
  rw [isTriangulation_iff] at hT
  obtain ⟨hGH, hHch⟩ := hT
  have hminimal := (isMinimalTriangulation_iff.mp hmin).2
  have hnoncross : IsPairwiseNonCrossing G {S : Set V | IsMinimalSeparator H S} := by
    rw [isPairwiseNonCrossing_iff]
    intro S₁ hS₁ S₂ hS₂ hcross
    rw [crosses_iff] at hcross
    obtain ⟨a, ha, b, hb, hab⟩ := hcross
    obtain ⟨u₁, v₁, huv₁⟩ := isMinimalSeparator_iff.mp hS₁
    obtain ⟨u₂, v₂, huv₂⟩ := isMinimalSeparator_iff.mp hS₂
    have hS₁_cl : H.IsClique S₁ := hHch.isClique_of_isMinVertexSep huv₁
    have hS₂_cl : H.IsClique S₂ := hHch.isClique_of_isMinVertexSep huv₂
    have habH : H.Adj a b := hS₂_cl ha hb hab.ne
    have ha_not : a ∉ S₁ := hab.1
    have hb_not : b ∉ S₁ := hab.2.1
    let C := componentOf H S₁ᶜ a ha_not
    have hC_H : IsComponentOf H S₁ᶜ C := isComponentOf_componentOf H S₁ᶜ ha_not
    have hb_C : b ∈ C := by
      rw [mem_componentOf_iff ha_not]
      exact ⟨hb_not, Adj.reachable (show (H.induce S₁ᶜ).Adj ⟨a, ha_not⟩ ⟨b, hb_not⟩ from habH)⟩
    have hC_G : IsComponentOf G S₁ᶜ C := (minimalTriangulation_same_components hmin hS₁_cl C hC_H).1
    obtain ⟨p⟩ := hC_G.connected.preconnected ⟨a, self_mem_componentOf H S₁ᶜ ha_not⟩ ⟨b, hb_C⟩
    let q : G.Walk a b := p.map (Embedding.induce C).toHom
    obtain ⟨w, hw, hwS₁⟩ := (isVertexSep_iff.mp hab).2.2 q
    have hwC : w ∈ C := by
      have hsupp_C : ∀ {x y : C} (r : (G.induce C).Walk x y) {z : V},
          z ∈ (r.map (Embedding.induce C).toHom).support → z ∈ C := by
        intro x y r z hz
        induction r with
        | @nil u =>
          simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ u.2
        | @cons u v w' _ r' ih =>
          simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact u.2
          · exact ih hz
      exact hsupp_C p hw
    exact hC_G.subset hwC hwS₁
  refine ⟨⟨fun _ hS ↦ prop_chordal_minimal hmin hS, hnoncross⟩, fun ℱ hℱ hsub R hRℱ ↦ ?_⟩
  -- Step 1: `R` must be a clique of `H`; otherwise a minimal `a`-`b` separator `S` of `H`
  -- separates `a, b ∈ R` in `H` (hence in `G`), so `S ∈ ℱ` crosses `R ∈ ℱ`.
  have hR_cl : H.IsClique R := by
    intro a ha b hb hne
    by_contra hnadj
    obtain ⟨S, hS_min⟩ := H.exists_isMinVertexSep_of_ne_of_not_adj hne hnadj
    have hS_mem : S ∈ ℱ := hsub (isMinimalSeparator_iff.mpr ⟨a, b, hS_min⟩)
    have hcross : Crosses G S R := by
      rw [crosses_iff]
      refine ⟨a, ha, b, hb, ?_⟩
      rw [isVertexSep_iff]
      refine ⟨hS_min.1.1, hS_min.1.2.1, fun p ↦ ?_⟩
      have hmap_supp : ∀ {x y : V} (q : G.Walk x y),
          (q.map (Hom.ofLE hGH)).support = q.support := by
        intro x y q
        induction q with
        | nil => rfl
        | cons _ r ih => simp [Walk.map_cons, ih]
      obtain ⟨w, hw, hwS⟩ := hS_min.1.2.2 (p.map (Hom.ofLE hGH))
      rw [hmap_supp] at hw
      exact ⟨w, hw, hwS⟩
    exact (isPairwiseNonCrossing_iff.mp hℱ.2) S hS_mem R hRℱ hcross
  -- Step 2: For any component `C` of `G \ R`, `H` has no edges from `C` to `(C ∪ R)ᶜ`,
  -- otherwise deleting those edges gives a strictly smaller chordal supergraph of `G`.
  have hRG : IsMinimalSeparator G R := hℱ.1 R hRℱ
  obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hRG
  have hno_H_edge : ∀ C : Set V, IsComponentOf G Rᶜ C →
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ Rᶜ \ C → ¬ H.Adj x y := by
    intro C hC
    let B : Set V := (C ∪ R)ᶜ
    have hdisjCB : Disjoint C B := Set.disjoint_left.mpr fun _ h hB ↦ hB (Or.inl h)
    have hdisjCR : Disjoint C R := Set.disjoint_left.mpr fun _ hx hR ↦ hC.subset hx hR
    have hdisjBR : Disjoint B R := Set.disjoint_left.mpr fun _ hB hR ↦ hB (Or.inr hR)
    have hcov : C ∪ B ∪ R = Set.univ := by
      ext v; simp only [Set.mem_union, Set.mem_compl_iff, B, Set.mem_univ, iff_true]; tauto
    let H' : SimpleGraph V :=
      { Adj := fun u v ↦ H.Adj u v ∧ ¬ ((u ∈ C ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ C))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦
          h.2 (h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
        loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩ }
    have hH'_le_H : H' ≤ H := fun _ _ h ↦ h.1
    have hG_le_H' : G ≤ H' := by
      intro u v huv
      refine ⟨hGH huv, ?_⟩
      rintro (⟨huC, hvB⟩ | ⟨huB, hvC⟩)
      · exact hC.not_adj huC ⟨fun hvR ↦ hvB (Or.inr hvR), fun hvC ↦ hvB (Or.inl hvC)⟩ huv
      · exact hC.not_adj hvC ⟨fun huR ↦ huB (Or.inr huR), fun huC ↦ huB (Or.inl huC)⟩ huv.symm
    have hH'_CR : H'.induce (C ∪ R) = H.induce (C ∪ R) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, H', and_iff_left_iff_imp]
      rintro _ (⟨_, hvB⟩ | ⟨huB, _⟩)
      · exact hvB hv
      · exact huB hu
    have hH'_BR : H'.induce (B ∪ R) = H.induce (B ∪ R) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, H', and_iff_left_iff_imp]
      rintro _ (⟨huC, _⟩ | ⟨_, hvC⟩)
      · rcases hu with huB | huR
        · exact huB (Or.inl huC)
        · exact hC.subset huC huR
      · rcases hv with hvB | hvR
        · exact hvB (Or.inl hvC)
        · exact hC.subset hvC hvR
    have hR_H' : H'.IsClique R := by
      intro u hu v hv hne_uv
      refine ⟨hR_cl hu hv hne_uv, ?_⟩
      rintro (⟨huC, _⟩ | ⟨huB, _⟩)
      · exact hC.subset huC hu
      · exact huB (Or.inr hu)
    have hH'_ch : H'.IsChordal :=
      isChordal_of_clique_partition hdisjCB hdisjCR hdisjBR hcov
        (fun _ hx _ hy h ↦ h.2 (Or.inl ⟨hx, hy⟩)) hR_H'
        (hH'_CR ▸ hHch.induce _) (hH'_BR ▸ hHch.induce _)
    have hH'_eq : H' = H := hminimal H' (isTriangulation_iff.mpr ⟨hG_le_H', hH'_ch⟩) hH'_le_H
    intro x hxC y hyRC hxy
    have hyB : y ∈ B := fun h ↦ by
      rcases h with hyC | hyR
      · exact hyRC.2 hyC
      · exact hyRC.1 hyR
    have hxy' : H'.Adj x y := hH'_eq.symm ▸ hxy
    exact hxy'.2 (Or.inl ⟨hxC, hyB⟩)
  -- Hence `C₁` and `C₂` remain distinct full components of `R` in `H`.
  have hfull_H : ∀ C : Set V, IsFullComponent G R C → IsFullComponent H R C := by
    intro C hC
    have hconnH : (H.induce C).Connected := by
      have : Nonempty C := hC.isComponentOf.connected.nonempty
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨p⟩ := hC.isComponentOf.connected.preconnected x y
      let f : G.induce C →g H.induce C := ⟨id, fun hadj ↦ hGH hadj⟩
      exact ⟨p.map f⟩
    have hcompH : IsComponentOf H Rᶜ C :=
      isComponentOf_iff.mpr ⟨hC.isComponentOf.subset, hconnH, hno_H_edge C hC.isComponentOf⟩
    refine isFullComponent_iff.mpr ⟨hcompH, ?_⟩
    apply Set.Subset.antisymm hcompH.externalNeighborhood_subset
    intro r hr
    have hrG : r ∈ externalNeighborhood G C := hC.externalNeighborhood_eq.symm ▸ hr
    rw [mem_externalNeighborhood_iff] at hrG ⊢
    exact ⟨hrG.1, hrG.2.choose, hrG.2.choose_spec.1, hGH hrG.2.choose_spec.2⟩
  rw [Set.mem_ofPred_eq, isMinimalSeparator_iff_exists_two_fullComponents]
  exact ⟨C₁, C₂, hfull_H C₁ hC₁, hfull_H C₂ hC₂, hne⟩

/-- **Heuristic validity (`main.tex:156-160, 314-319`)**:
For a minimal triangulation `H` of a finite graph `G`, `A(H, G)` is a set of pairwise
non-crossing almost-clique minimal separators of `G`. -/
theorem triangAlmostCliqueMinSeps_noncrossing [Finite V] {G H : SimpleGraph V}
    (hmin : IsMinimalTriangulation G H) :
    (∀ S ∈ triangAlmostCliqueMinSeps G H, IsAlmostCliqueMinimalSeparator G S) ∧
      IsPairwiseNonCrossing G (triangAlmostCliqueMinSeps G H) := by
  have hmax := (cor_minimalTriangulation_maximal_noncrossing hmin).prop
  refine ⟨fun _ hS ↦ (mem_triangAlmostCliqueMinSeps_iff.mp hS).1, ?_⟩
  exact hmax.2.mono fun _ hS ↦ (mem_triangAlmostCliqueMinSeps_iff.mp hS).2

end ChordalAndCliqueTrees

/-! ### Section 2.7: Elimination-Order Triangulations -/

section EliminationTriangulation

variable {V : Type*}

/-- Recursive elimination-game graph `H_k` after processing the first `k` vertices of an
ordering `σ : Fin n ≃ V`: at step `i`, fill the higher-numbered neighborhood of `σ i`
(`main.tex:709-718`, with `H_0 = G`). -/
def elimGraphStep {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) : ℕ → SimpleGraph V
  | 0 => G
  | k + 1 =>
    let Hk := elimGraphStep G σ k
    if hk : k < n then
      let v := σ ⟨k, hk⟩
      let higherNbrs : Set V := {u : V | ∃ j : Fin n, k < j.val ∧ σ j = u ∧ Hk.Adj v u}
      fillClique Hk higherNbrs
    else Hk

/-- The triangulation `H` produced by the elimination ordering `σ : Fin n ≃ V`
(`main.tex:709-716`). -/
def elimTriangulation {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) : SimpleGraph V :=
  elimGraphStep G σ n

/-- One-step recursion equation for `elimGraphStep`. -/
private theorem elimGraphStep_succ {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) (k : ℕ) :
    elimGraphStep G σ (k + 1) =
      if hk : k < n then
        fillClique (elimGraphStep G σ k)
          {u : V | ∃ j : Fin n, k < j.val ∧ σ j = u ∧ (elimGraphStep G σ k).Adj (σ ⟨k, hk⟩) u}
      else elimGraphStep G σ k :=
  rfl

/-- `elimGraphStep` is monotone in the step index. -/
theorem elimGraphStep_mono {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) {a b : ℕ} (hab : a ≤ b) :
    elimGraphStep G σ a ≤ elimGraphStep G σ b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      rw [elimGraphStep_succ]
      split_ifs
      · exact le_fillClique _ _
      · exact le_rfl

/-- Step `k + 1` adds edges only between vertices with index strictly greater than `k`. -/
private theorem elimGraphStep_adj_iff_of_le {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V)
    {k : ℕ} {i j : Fin n} (hi : i.val ≤ k) :
    ∀ {m : ℕ}, k ≤ m →
      ((elimGraphStep G σ m).Adj (σ i) (σ j) ↔ (elimGraphStep G σ k).Adj (σ i) (σ j)) := by
  intro m hkm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk; exact Iff.rfl
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact Iff.rfl
    · have hkr : k ≤ r := Nat.lt_succ_iff.mp hlt
      rw [← ih hkr, elimGraphStep_succ]
      split_ifs with hr
      · rw [fillClique_adj_iff]
        constructor
        · rintro (h | ⟨_, ⟨a, ha, hσa, _⟩, _⟩)
          · exact h
          · have hai : a = i := σ.injective hσa
            omega
        · exact Or.inl
      · exact Iff.rfl

/-- `σ` is a perfect elimination order of `elimTriangulation G σ` (`main.tex:715-717`). -/
theorem elimTriangulation_isPerfectElimination {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V) :
    (elimTriangulation G σ).IsPerfectElimination σ := by
  rw [isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_ij hadj_ik
  have hij' : (elimGraphStep G σ i.val).Adj (σ i) (σ j) :=
    (elimGraphStep_adj_iff_of_le G σ le_rfl (le_of_lt i.isLt)).mp hadj_ij
  have hik' : (elimGraphStep G σ i.val).Adj (σ i) (σ k) :=
    (elimGraphStep_adj_iff_of_le G σ le_rfl (le_of_lt i.isLt)).mp hadj_ik
  have hstep : (elimGraphStep G σ (i.val + 1)).Adj (σ j) (σ k) := by
    rw [elimGraphStep_succ]
    simp only [i.isLt, ↓reduceDIte]
    rw [fillClique_adj_iff]
    right
    exact ⟨fun h ↦ hjk (σ.injective h), ⟨j, hij, rfl, hij'⟩, ⟨k, hik, rfl, hik'⟩⟩
  exact elimGraphStep_mono G σ (Nat.succ_le_of_lt i.isLt) hstep

/-- `elimTriangulation G σ` is a triangulation of `G` (`main.tex:707-717`). -/
theorem elimTriangulation_isTriangulation [Fintype V] {G : SimpleGraph V}
    (σ : Fin (Fintype.card V) ≃ V) :
    IsTriangulation G (elimTriangulation G σ) := by
  rw [isTriangulation_iff]
  refine ⟨elimGraphStep_mono G σ (Nat.zero_le _), ?_⟩
  rw [isChordal_iff_exists_isPerfectElimination]
  exact ⟨σ, elimTriangulation_isPerfectElimination G σ⟩

/-- Every nonempty maximal clique `K` of `elimTriangulation G σ` equals `{σ i} ∪ N_{H_i}^+(σ i)`
for its earliest vertex `i` in `σ` (`main.tex:717-718`, corrected to closed neighborhood). -/
theorem elimTriangulation_maximal_clique_eq {n : ℕ} (G : SimpleGraph V) (σ : Fin n ≃ V)
    {K : Set V} (hK : Maximal (elimTriangulation G σ).IsClique K) (hne : K.Nonempty) :
    ∃ i : Fin n,
      K = insert (σ i) {u : V | ∃ j : Fin n, i < j ∧ σ j = u ∧
        (elimGraphStep G σ i.val).Adj (σ i) u} := by
  classical
  let H := elimTriangulation G σ
  have hpeo := elimTriangulation_isPerfectElimination G σ
  let S_idx : Finset (Fin n) := Finset.univ.filter fun j ↦ σ j ∈ K
  have hS_ne : S_idx.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
  let i : Fin n := S_idx.min' hS_ne
  have hi_mem : σ i ∈ K := (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2
  have hi_le : ∀ j : Fin n, σ j ∈ K → i ≤ j := fun j hj ↦
    Finset.min'_le S_idx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  let C : Set V := insert (σ i) {u : V | ∃ j : Fin n, i < j ∧ σ j = u ∧
    (elimGraphStep G σ i.val).Adj (σ i) u}
  have hC_cl : H.IsClique C := by
    intro x hx y hy hxy
    rcases hx with rfl | ⟨j, hij, rfl, hxj⟩ <;> rcases hy with rfl | ⟨k, hik, rfl, hyk⟩
    · exact False.elim (hxy rfl)
    · exact elimGraphStep_mono G σ (le_of_lt i.isLt) hyk
    · exact (elimGraphStep_mono G σ (le_of_lt i.isLt) hxj).symm
    · have hjk : j ≠ k := fun h ↦ hxy (congrArg σ h)
      exact hpeo hij hik hjk (elimGraphStep_mono G σ (le_of_lt i.isLt) hxj)
        (elimGraphStep_mono G σ (le_of_lt i.isLt) hyk)
  have hK_sub : K ⊆ C := by
    intro u hu
    let j := σ.symm u
    have hσj : σ j = u := σ.apply_symm_apply u
    have hij_le : i ≤ j := hi_le j (hσj ▸ hu)
    rcases eq_or_lt_of_le hij_le with heq | hij_lt
    · exact Or.inl (by rw [← hσj, heq])
    · right
      refine ⟨j, hij_lt, hσj, ?_⟩
      have hadj : H.Adj (σ i) (σ j) := hK.prop hi_mem (hσj ▸ hu) (fun h ↦ hij_lt.ne (σ.injective h))
      have hadj' := (elimGraphStep_adj_iff_of_le G σ le_rfl (le_of_lt i.isLt)).mp hadj
      exact hσj ▸ hadj'
  exact ⟨i, hK.eq_of_le hC_cl hK_sub⟩

end EliminationTriangulation

end Papers.arxiv_2108_07551
