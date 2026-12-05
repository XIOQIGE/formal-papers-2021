module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoon H. Boode, "Three new decompositions
   of graphs based on a vertex-removing synchronised graph product", arXiv:2105.10828,
   https://arxiv.org/abs/2105.10828. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10828.DecompositionCore

/-!
# The First Cut-Based VRSP Decomposition Theorem

This module formalizes cut-bipartite predicates and Theorem 1 of Section 4
of `arXiv:2105.10828` (originally from `[dam, ejgta1]`), both under the in-degree-only VRSP
`vrspIn` (where Theorem 1 holds verbatim) and under the full in/out-degree VRSP `vrsp` (where
Theorem 1 requires `G.sinks ⊆ Y`). Theorem 2 lives in
`ThreeCutDecompositions.lean`.

## Main declarations

- `sameLabelCutEdges`, `IsCompleteBipartiteCut`, `isCompleteBipartiteCut_iff_rect`
- `OnlyCutSynchronising`, `onlyCutSynchronising_iff`
- `theorem_1_vrspIn`, `theorem_1_vrsp`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_1}`,
  lines 280–286).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the `vrspIn` vs `vrsp` sink-vertex
counterexample to
Theorem 1 under full `vrsp`.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section CutPredicates

universe u v

/-- All arcs of the cut `[X, Y]` carrying label `l`. -/
@[expose] def sameLabelCutEdges {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (X Y : Set V) (l : L) : Set (V × V × L) :=
  {e ∈ G.cutEdges X Y | e.2.2 = l}

@[simp, grind =]
lemma mem_sameLabelCutEdges {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (X Y : Set V) (l : L) (e : V × V × L) :
    e ∈ sameLabelCutEdges G X Y l ↔ e ∈ G.cutEdges X Y ∧ e.2.2 = l := Iff.rfl

/-- Each maximal same-label arc subset of `[X, Y]` arc-induces a complete bipartite subgraph of
`G`. -/
@[expose] def IsCompleteBipartiteCut {V : Type u} {L : Type v} (G : LabelledDigraph V L)
    (X Y : Set V) : Prop :=
  ∀ l ∈ G.cutLabels X Y,
    ∃ V₁ V₂, (G.arcInduce (sameLabelCutEdges G X Y l)).IsCompleteBipartiteOn V₁ V₂

/-- Equivalence between `IsCompleteBipartiteCut` and the rectangular cut condition when `X, Y`
are disjoint and `[X, Y]` has no backward arcs. -/
lemma isCompleteBipartiteCut_iff_rect {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} {X Y : Set V}
    (hdisj : Disjoint X Y) (hfwd : G.HasNoBackwardArcs X Y) :
    IsCompleteBipartiteCut G X Y ↔
      ∀ u₁ u₂ v₁ v₂ : V, ∀ l : L, u₁ ∈ X → u₂ ∈ X → v₁ ∈ Y → v₂ ∈ Y →
        G.Adj u₁ v₁ l → G.Adj u₂ v₂ l → G.Adj u₁ v₂ l := by
  classical
  constructor
  · intro hcomp u₁ u₂ v₁ v₂ l hu₁ hu₂ hv₁ hv₂ h₁ h₂
    have hl : l ∈ G.cutLabels X Y := ⟨u₁, v₁, h₁, Or.inl ⟨hu₁, hv₁⟩⟩
    obtain ⟨V₁, V₂, hB, hc⟩ := hcomp l hl
    have he₁ : (u₁, v₁, l) ∈ sameLabelCutEdges G X Y l := ⟨⟨h₁, Or.inl ⟨hu₁, hv₁⟩⟩, rfl⟩
    have he₂ : (u₂, v₂, l) ∈ sameLabelCutEdges G X Y l := ⟨⟨h₂, Or.inl ⟨hu₂, hv₂⟩⟩, rfl⟩
    let a₁ : arcIncident (sameLabelCutEdges G X Y l) := ⟨u₁, (u₁, v₁, l), he₁, Or.inl rfl⟩
    let b₁ : arcIncident (sameLabelCutEdges G X Y l) := ⟨v₁, (u₁, v₁, l), he₁, Or.inr rfl⟩
    let a₂ : arcIncident (sameLabelCutEdges G X Y l) := ⟨u₂, (u₂, v₂, l), he₂, Or.inl rfl⟩
    let b₂ : arcIncident (sameLabelCutEdges G X Y l) := ⟨v₂, (u₂, v₂, l), he₂, Or.inr rfl⟩
    have ha₁_parts : (a₁ ∈ V₁ ∧ b₁ ∈ V₂) ∨ (a₁ ∈ V₂ ∧ b₁ ∈ V₁) :=
      hB.2.2.2.2 a₁ b₁ l ⟨he₁, h₁⟩
    have no_X_edge : ∀ x y : arcIncident (sameLabelCutEdges G X Y l),
        x.1 ∈ X → y.1 ∈ X → (x ∈ V₁ ∧ y ∈ V₂) → False := by
      intro x y hx hy ⟨hxV, hyV⟩
      obtain ⟨l', hxy⟩ := hc x hxV y hyV
      rcases hxy with ⟨⟨⟨_, ⟨_, hyY⟩ | ⟨hxY, _⟩⟩, -⟩, -⟩ |
          ⟨⟨⟨_, ⟨_, hxY⟩ | ⟨hyY, _⟩⟩, -⟩, -⟩
      · exact hdisj.le_bot ⟨hy, hyY⟩
      · exact hdisj.le_bot ⟨hx, hxY⟩
      · exact hdisj.le_bot ⟨hx, hxY⟩
      · exact hdisj.le_bot ⟨hy, hyY⟩
    have no_X_edge' : ∀ x y : arcIncident (sameLabelCutEdges G X Y l),
        x.1 ∈ X → y.1 ∈ X → x ∈ V₁ → y ∈ V₁ ∨ y ∈ V₂ → y ∈ V₁ := by
      intro x y hx hy hxV hyV
      rcases hyV with h | h
      · exact h
      · exact absurd ⟨hxV, h⟩ (no_X_edge x y hx hy)
    have no_X_edge'' : ∀ x y : arcIncident (sameLabelCutEdges G X Y l),
        x.1 ∈ X → y.1 ∈ X → x ∈ V₂ → y ∈ V₁ ∨ y ∈ V₂ → y ∈ V₂ := by
      intro x y hx hy hxV hyV
      rcases hyV with h | h
      · exact absurd ⟨h, hxV⟩ (no_X_edge y x hy hx)
      · exact h
    have mem_parts : ∀ z : arcIncident (sameLabelCutEdges G X Y l), z ∈ V₁ ∨ z ∈ V₂ := by
      intro z
      rw [← Set.mem_union, hB.2.2.2.1]
      trivial
    have ha₂_parts : (a₂ ∈ V₁ ∧ b₂ ∈ V₂) ∨ (a₂ ∈ V₂ ∧ b₂ ∈ V₁) :=
      hB.2.2.2.2 a₂ b₂ l ⟨he₂, h₂⟩
    rcases ha₁_parts with ⟨ha₁V1, _⟩ | ⟨ha₁V2, _⟩
    · have ha₂V1 : a₂ ∈ V₁ := no_X_edge' a₁ a₂ hu₁ hu₂ ha₁V1 (mem_parts a₂)
      have hb₂V2 : b₂ ∈ V₂ := by
        rcases ha₂_parts with ⟨_, hb₂⟩ | ⟨ha₂V2, _⟩
        · exact hb₂
        · exact absurd ha₂V2 (hB.2.2.1.notMem_of_mem_left ha₂V1)
      obtain ⟨l', hl'⟩ := hc a₁ ha₁V1 b₂ hb₂V2
      rcases hl' with ⟨⟨⟨_, _⟩, hl'_eq⟩, hadj⟩ | ⟨⟨⟨_, _⟩, hl'_eq⟩, hadj⟩
      · rw [show l = l' from hl'_eq.symm]; exact hadj
      · exact absurd hadj (hfwd v₂ hv₂ u₁ hu₁ l')
    · have ha₂V2 : a₂ ∈ V₂ := no_X_edge'' a₁ a₂ hu₁ hu₂ ha₁V2 (mem_parts a₂)
      have hb₂V1 : b₂ ∈ V₁ := by
        rcases ha₂_parts with ⟨ha₂V1, _⟩ | ⟨_, hb₂⟩
        · exact absurd ha₂V1 (hB.2.2.1.notMem_of_mem_right ha₂V2)
        · exact hb₂
      obtain ⟨l', hl'⟩ := hc b₂ hb₂V1 a₁ ha₁V2
      rcases hl' with ⟨⟨⟨_, _⟩, hl'_eq⟩, hadj⟩ | ⟨⟨⟨_, _⟩, hl'_eq⟩, hadj⟩
      · exact absurd hadj (hfwd v₂ hv₂ u₁ hu₁ l')
      · rw [show l = l' from hl'_eq.symm]; exact hadj
  · intro hrect l ⟨u₀, v₀, hadj₀, hmem₀⟩
    have hu₀X : u₀ ∈ X := by
      rcases hmem₀ with h | ⟨hu₀Y, hv₀X⟩
      · exact h.1
      · exact absurd hadj₀ (hfwd u₀ hu₀Y v₀ hv₀X l)
    have hv₀Y : v₀ ∈ Y := by
      rcases hmem₀ with h | ⟨hu₀Y, hv₀X⟩
      · exact h.2
      · exact absurd hadj₀ (hfwd u₀ hu₀Y v₀ hv₀X l)
    let S := sameLabelCutEdges G X Y l
    let V₁ : Set (arcIncident S) := {w | w.1 ∈ X}
    let V₂ : Set (arcIncident S) := {w | w.1 ∈ Y}
    have he₀ : (u₀, v₀, l) ∈ S := ⟨⟨hadj₀, Or.inl ⟨hu₀X, hv₀Y⟩⟩, rfl⟩
    refine ⟨V₁, V₂, ⟨⟨⟨u₀, (u₀, v₀, l), he₀, Or.inl rfl⟩, hu₀X⟩,
      ⟨⟨v₀, (u₀, v₀, l), he₀, Or.inr rfl⟩, hv₀Y⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]
      intro w hw1 hw2
      exact hdisj.le_bot ⟨hw1, hw2⟩
    · ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      change w.1 ∈ X ∨ w.1 ∈ Y
      obtain ⟨e, ⟨⟨he_adj, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩, _⟩, hwe⟩ := w.2
      · rcases hwe with hwe | hwe
        · exact Or.inl (hwe ▸ he1)
        · exact Or.inr (hwe ▸ he2)
      · exact absurd he_adj (hfwd e.1 he1 e.2.1 he2 e.2.2)
    · rintro a b l' ⟨⟨⟨_, ⟨haX, hbY⟩ | ⟨haY, hbX⟩⟩, _⟩, _⟩
      · exact Or.inl ⟨haX, hbY⟩
      · exact Or.inr ⟨haY, hbX⟩
    · rintro a haX b hbY
      obtain ⟨e₁, ⟨⟨he₁_adj, ⟨he₁X, he₁Y⟩ | ⟨he₁Y, he₁X⟩⟩, hle₁⟩, hwa⟩ := a.2
      swap
      · exact absurd he₁_adj (hfwd _ he₁Y _ he₁X _)
      obtain ⟨e₂, ⟨⟨he₂_adj, ⟨he₂X, he₂Y⟩ | ⟨he₂Y, he₂X⟩⟩, hle₂⟩, hwb⟩ := b.2
      swap
      · exact absurd he₂_adj (hfwd _ he₂Y _ he₂X _)
      have hv₁ : ∃ v₁ ∈ Y, G.Adj a.1 v₁ l := by
        rcases hwa with hwa | hwa
        · exact ⟨e₁.2.1, he₁Y, hwa ▸ (hle₁ ▸ he₁_adj)⟩
        · exact False.elim (hdisj.le_bot ⟨haX, hwa ▸ he₁Y⟩)
      have hu₂ : ∃ u₂ ∈ X, G.Adj u₂ b.1 l := by
        rcases hwb with hwb | hwb
        · exact False.elim (hdisj.le_bot ⟨hwb ▸ he₂X, hbY⟩)
        · exact ⟨e₂.1, he₂X, hwb ▸ (hle₂ ▸ he₂_adj)⟩
      obtain ⟨v₁, hv₁Y, h1⟩ := hv₁
      obtain ⟨u₂, hu₂X, h2⟩ := hu₂
      have hres := hrect a.1 u₂ v₁ b.1 l haX hu₂X hv₁Y hbY h1 h2
      exact ⟨l, Or.inl ⟨⟨⟨hres, Or.inl ⟨haX, hbY⟩⟩, rfl⟩, hres⟩⟩

/-- Cut-synchronising condition of Theorem 1: no intra-`X` arc shares a
label with any arc of `G / X`, and no intra-`Y` arc shares a label with any arc of `G / Y`. -/
@[expose] def OnlyCutSynchronising {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) (X Y : Set V) : Prop :=
  (∀ u ∈ X, ∀ v ∈ X, ∀ l, G.Adj u v l → l ∉ (G.contract X).labels) ∧
  (∀ u ∈ Y, ∀ v ∈ Y, ∀ l, G.Adj u v l → l ∉ (G.contract Y).labels)

/-- Equivalence with the literal arc-level statement of Theorem 1 on an acyclic graph: the arcs
corresponding to `[X, Y]` are the only synchronising arcs of `G / Y` and `G / X`. -/
lemma onlyCutSynchronising_iff {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) (hfwd : G.HasNoBackwardArcs X Y) :
    OnlyCutSynchronising G X Y ↔
      (∀ a b l, (G.contract Y).Adj a b l → l ∈ (G.contract X).labels →
        ∃ u ∈ X, ∃ v ∈ Y, contractMap Y u = a ∧ contractMap Y v = b ∧ G.Adj u v l) ∧
      (∀ a b l, (G.contract X).Adj a b l → l ∈ (G.contract Y).labels →
        ∃ u ∈ X, ∃ v ∈ Y, contractMap X u = a ∧ contractMap X v = b ∧ G.Adj u v l) := by
  have hmem : ∀ v : V, v ∈ X ∨ v ∈ Y := fun v ↦
    (Set.mem_union v X Y).mp (huniv ▸ Set.mem_univ v)
  constructor
  · intro ⟨hX, hY⟩
    refine ⟨?_, ?_⟩
    · rintro a b l ⟨hne, u, v, rfl, rfl, huv⟩ hlX
      rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
      · exact absurd hlX (hX u hu v hv l huv)
      · exact ⟨u, hu, v, hv, rfl, rfl, huv⟩
      · exact absurd huv (hfwd u hu v hv l)
      · rw [contractMap_of_mem hu, contractMap_of_mem hv] at hne
        exact absurd rfl hne
    · rintro a b l ⟨hne, u, v, rfl, rfl, huv⟩ hlY
      rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
      · rw [contractMap_of_mem hu, contractMap_of_mem hv] at hne
        exact absurd rfl hne
      · exact ⟨u, hu, v, hv, rfl, rfl, huv⟩
      · exact absurd huv (hfwd u hu v hv l)
      · exact absurd hlY (hY u hu v hv l huv)
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv l huv hlX
      have hne : u ≠ v := by
        rintro rfl
        exact hacyc u (.single ⟨l, huv⟩)
      have hadj : (G.contract Y).Adj (.keep ⟨u, hdisj.notMem_of_mem_left hu⟩)
          (.keep ⟨v, hdisj.notMem_of_mem_left hv⟩) l :=
        (G.contract_adj_keep_keep Y _ _ l).mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq), huv⟩
      obtain ⟨x, hx, y, hy, hx_eq, hy_eq, _⟩ := h1 _ _ l hadj hlX
      rw [contractMap_of_mem hy] at hy_eq
      cases hy_eq
    · intro u hu v hv l huv hlY
      have hne : u ≠ v := by
        rintro rfl
        exact hacyc u (.single ⟨l, huv⟩)
      have hadj : (G.contract X).Adj (.keep ⟨u, hdisj.notMem_of_mem_right hu⟩)
          (.keep ⟨v, hdisj.notMem_of_mem_right hv⟩) l :=
        (G.contract_adj_keep_keep X _ _ l).mpr ⟨fun heq ↦ hne (congrArg Subtype.val heq), huv⟩
      obtain ⟨x, hx, y, hy, hx_eq, hy_eq, _⟩ := h2 _ _ l hadj hlY
      rw [contractMap_of_mem hx] at hx_eq
      cases hx_eq

end CutPredicates

section Theorem1

universe u v

private lemma contract_isAcyclic_of_partition {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X Y : Set V}
    (huniv : X ∪ Y = Set.univ) (hfwd : G.HasNoBackwardArcs X Y) :
    (G.contract Y).IsAcyclic ∧ (G.contract X).IsAcyclic := by
  have hmem : ∀ v : V, v ∈ X ∨ v ∈ Y := fun v ↦
    (Set.mem_union v X Y).mp (huniv ▸ Set.mem_univ v)
  have hY_snk : ∀ a l, ¬ (G.contract Y).Adj .contracted a l := by
    intro a l hadj
    cases a with
    | contracted => exact hadj.1 rfl
    | keep v =>
      obtain ⟨u, hu, huv⟩ := (G.contract_adj_contracted_keep Y v l).mp hadj
      exact hfwd u hu v.1 ((hmem v.1).resolve_right v.2) l huv
  have hX_src : ∀ a l, ¬ (G.contract X).Adj a .contracted l := by
    intro a l hadj
    cases a with
    | contracted => exact hadj.1 rfl
    | keep u =>
      obtain ⟨v, hv, huv⟩ := (G.contract_adj_keep_contracted X u l).mp hadj
      exact hfwd u.1 ((hmem u.1).resolve_left u.2) v hv l huv
  have hY_inv : ∀ {a b : ContractVertex Y},
      TransGen (G.contract Y).toDigraph.Adj a b →
      a ≠ .contracted ∧ ∀ u v, a = .keep u → b = .keep v → TransGen G.toDigraph.Adj u.1 v.1 := by
    intro a b hab
    induction hab with
    | single hadj =>
      obtain ⟨l, hl⟩ := hadj
      refine ⟨fun ha ↦ hY_snk _ l (ha ▸ hl), ?_⟩
      rintro u v rfl rfl
      exact .single ⟨l, (G.contract_adj_keep_keep_of_isAcyclic hacyc Y u v l).mp hl⟩
    | @tail b c hab hbc ih =>
      obtain ⟨l, hl⟩ := hbc
      refine ⟨ih.1, ?_⟩
      rintro u w rfl rfl
      cases b with
      | contracted => exact absurd hl (hY_snk _ l)
      | keep v =>
        exact (ih.2 u v rfl rfl).tail
          ⟨l, (G.contract_adj_keep_keep_of_isAcyclic hacyc Y v w l).mp hl⟩
  have hX_inv : ∀ {a b : ContractVertex X},
      TransGen (G.contract X).toDigraph.Adj a b →
      b ≠ .contracted ∧ ∀ u v, a = .keep u → b = .keep v → TransGen G.toDigraph.Adj u.1 v.1 := by
    intro a b hab
    induction hab with
    | single hadj =>
      obtain ⟨l, hl⟩ := hadj
      refine ⟨fun hb ↦ hX_src _ l (hb ▸ hl), ?_⟩
      rintro u v rfl rfl
      exact .single ⟨l, (G.contract_adj_keep_keep_of_isAcyclic hacyc X u v l).mp hl⟩
    | @tail b c hab hbc ih =>
      obtain ⟨l, hl⟩ := hbc
      refine ⟨fun hc ↦ hX_src _ l (hc ▸ hl), ?_⟩
      rintro u w rfl rfl
      cases b with
      | contracted => exact absurd rfl ih.1
      | keep v =>
        exact (ih.2 u v rfl rfl).tail
          ⟨l, (G.contract_adj_keep_keep_of_isAcyclic hacyc X v w l).mp hl⟩
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · cases a with
    | contracted => exact (hY_inv ha).1 rfl
    | keep u => exact hacyc u.1 ((hY_inv ha).2 u u rfl rfl)
  · cases a with
    | contracted => exact (hX_inv ha).1 rfl
    | keep u => exact hacyc u.1 ((hX_inv ha).2 u u rfl rfl)

private lemma theorem_1_adj_iff {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ)
    (hcomp : IsCompleteBipartiteCut G X Y) (hsync : OnlyCutSynchronising G X Y)
    (hfwd : G.HasNoBackwardArcs X Y) (u v : V) (l : L) :
    (intermProd (G.contract Y) (G.contract X)).Adj
        (contractMap Y u, contractMap X u) (contractMap Y v, contractMap X v) l ↔
      G.Adj u v l := by
  have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦
    (Set.mem_union w X Y).mp (huniv ▸ Set.mem_univ w)
  have hrect := (isCompleteBipartiteCut_iff_rect hdisj hfwd).mp hcomp
  rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
  · have huY : u ∉ Y := hdisj.notMem_of_mem_left hu
    have hvY : v ∉ Y := hdisj.notMem_of_mem_left hv
    rw [contractMap_of_notMem huY, contractMap_of_notMem hvY,
      contractMap_of_mem hu, contractMap_of_mem hv]
    simp only [intermProd_adj, LabelledDigraph.contract_adj_contracted_contracted,
      false_and, and_false, or_false, and_true,
      G.contract_adj_keep_keep_of_isAcyclic hacyc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsync.1 u hu v hv l h⟩⟩
  · have huY : u ∉ Y := hdisj.notMem_of_mem_left hu
    have hvX : v ∉ X := hdisj.notMem_of_mem_right hv
    rw [contractMap_of_notMem huY, contractMap_of_mem hv,
      contractMap_of_mem hu, contractMap_of_notMem hvX]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_keep_contracted, LabelledDigraph.contract_adj_contracted_keep]
    constructor
    · rintro ⟨⟨y', hy', huy'⟩, ⟨x', hx', hx'v⟩⟩
      exact hrect u x' y' v l hu hx' hy' hv huy' hx'v
    · intro huv
      exact ⟨⟨v, hv, huv⟩, ⟨u, hu, huv⟩⟩
  · have huX : u ∉ X := hdisj.notMem_of_mem_right hu
    have hvY : v ∉ Y := hdisj.notMem_of_mem_left hv
    rw [contractMap_of_mem hu, contractMap_of_notMem hvY,
      contractMap_of_notMem huX, contractMap_of_mem hv]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_contracted_keep]
    constructor
    · rintro ⟨⟨y', hy', hy'v⟩, _⟩
      exact absurd hy'v (hfwd y' hy' v hv l)
    · intro huv
      exact absurd huv (hfwd u hu v hv l)
  · have huX : u ∉ X := hdisj.notMem_of_mem_right hu
    have hvX : v ∉ X := hdisj.notMem_of_mem_right hv
    rw [contractMap_of_mem hu, contractMap_of_mem hv,
      contractMap_of_notMem huX, contractMap_of_notMem hvX]
    simp only [intermProd_adj, LabelledDigraph.contract_adj_contracted_contracted,
      false_and, false_or, or_false, true_and,
      G.contract_adj_keep_keep_of_isAcyclic hacyc]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsync.2 u hu v hv l h⟩⟩

private lemma theorem_1_mem_Z_closed {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ)
    (hsync : OnlyCutSynchronising G X Y) (hfwd : G.HasNoBackwardArcs X Y) :
    let φ : V → ContractVertex Y × ContractVertex X := fun v ↦ (contractMap Y v, contractMap X v)
    ∀ v : V, ∀ p : ContractVertex Y × ContractVertex X,
      (intermProd (G.contract Y) (G.contract X)).HasEdge (φ v) p → p ∈ Set.range φ := by
  intro φ v p ⟨l, hl⟩
  have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦
    (Set.mem_union w X Y).mp (huniv ▸ Set.mem_univ w)
  have hY_snk : ∀ a l', ¬ (G.contract Y).Adj .contracted a l' := by
    intro a l' hadj
    cases a with
    | contracted => exact hadj.1 rfl
    | keep w =>
      obtain ⟨y, hy, hyw⟩ := (G.contract_adj_contracted_keep Y w l').mp hadj
      exact hfwd y hy w.1 ((hmem w.1).resolve_right w.2) l' hyw
  have hX_src_lbl : ∀ b l', (G.contract X).Adj .contracted b l' → l' ∈ (G.contract Y).labels := by
    intro b l' hadj
    cases b with
    | contracted => exact absurd hadj (G.contract_adj_contracted_contracted X l')
    | keep y =>
      obtain ⟨x, hx, hxy⟩ := (G.contract_adj_contracted_keep X y l').mp hadj
      exact ⟨.keep ⟨x, hdisj.notMem_of_mem_left hx⟩, .contracted,
        (G.contract_adj_keep_contracted Y _ l').mpr ⟨y.1, (hmem y.1).resolve_left y.2, hxy⟩⟩
  have hY_in_lbl : ∀ a l', (G.contract Y).Adj a .contracted l' → l' ∈ (G.contract X).labels := by
    intro a l' hadj
    cases a with
    | contracted => exact absurd hadj (G.contract_adj_contracted_contracted Y l')
    | keep x =>
      obtain ⟨y, hy, hxy⟩ := (G.contract_adj_keep_contracted Y x l').mp hadj
      exact ⟨.contracted, .keep ⟨y, hdisj.notMem_of_mem_right hy⟩,
        (G.contract_adj_contracted_keep X _ l').mpr ⟨x.1, (hmem x.1).resolve_right x.2, hxy⟩⟩
  rcases hmem v with hv | hv
  · have hvY : v ∉ Y := hdisj.notMem_of_mem_left hv
    dsimp [φ] at hl
    rw [contractMap_of_notMem hvY, contractMap_of_mem hv] at hl
    rcases hl with ⟨h1, hlX, h2⟩ | ⟨_, h2, hlY⟩ | ⟨h1, h2⟩
    · cases hp1 : p.1 with
      | contracted =>
        rw [hp1] at h1
        exact absurd (hY_in_lbl _ l h1) hlX
      | keep u =>
        have huX : u.1 ∈ X := (hmem u.1).resolve_right u.2
        refine ⟨u.1, ?_⟩
        dsimp only [φ]
        exact Prod.ext ((contractMap_of_notMem u.2).trans hp1.symm)
          ((contractMap_of_mem huX).trans h2)
    · exact absurd (hX_src_lbl p.2 l h2) hlY
    · cases hp2 : p.2 with
      | contracted =>
        rw [hp2] at h2
        exact absurd h2 (G.contract_adj_contracted_contracted X l)
      | keep y =>
        have hyY : y.1 ∈ Y := (hmem y.1).resolve_left y.2
        cases hp1 : p.1 with
        | contracted =>
          refine ⟨y.1, ?_⟩
          dsimp only [φ]
          exact Prod.ext ((contractMap_of_mem hyY).trans hp1.symm)
            ((contractMap_of_notMem y.2).trans hp2.symm)
        | keep u =>
          rw [hp1] at h1
          have hvu := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp h1
          have hlX : l ∈ (G.contract X).labels := ⟨.contracted, p.2, h2⟩
          exact absurd hlX (hsync.1 v hv u.1 ((hmem u.1).resolve_right u.2) l hvu)
  · have hvX : v ∉ X := hdisj.notMem_of_mem_right hv
    dsimp [φ] at hl
    rw [contractMap_of_mem hv, contractMap_of_notMem hvX] at hl
    rcases hl with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (hY_snk p.1 l)
    · cases hp2 : p.2 with
      | contracted =>
        rw [hp2] at h2
        obtain ⟨x, hx, hvx⟩ := (G.contract_adj_keep_contracted X _ l).mp h2
        exact absurd hvx (hfwd v hv x hx l)
      | keep y =>
        have hyY : y.1 ∈ Y := (hmem y.1).resolve_left y.2
        refine ⟨y.1, ?_⟩
        dsimp only [φ]
        exact Prod.ext ((contractMap_of_mem hyY).trans h1)
          ((contractMap_of_notMem y.2).trans hp2.symm)
    · exact absurd h1 (hY_snk p.1 l)

private lemma theorem_1_vrspInSet_eq {V : Type u} {L : Type v} [Finite V]
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X Y : Set V}
    (hYne : Y.Nonempty) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ)
    (hsync : OnlyCutSynchronising G X Y) (hsrc : G.sources ⊆ X)
    (hfwd : G.HasNoBackwardArcs X Y) :
    vrspInSet (G.contract Y) (G.contract X) =
      Set.range (fun v ↦ (contractMap Y v, contractMap X v)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let φ : V → ContractVertex Y × ContractVertex X := fun v ↦ (contractMap Y v, contractMap X v)
  let Z : Set (ContractVertex Y × ContractVertex X) := Set.range φ
  have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦
    (Set.mem_union w X Y).mp (huniv ▸ Set.mem_univ w)
  have hY_in_of_mem : ∀ y ∈ Y, ∃ q, (G.contract X).HasEdge q (contractMap X y) := by
    intro y hy
    have hns : y ∉ G.sources := fun hs ↦ hdisj.le_bot ⟨hsrc hs, hy⟩
    obtain ⟨u, l, huy⟩ := (G.notMem_sources_iff y).mp hns
    have hne : u ≠ y := by rintro rfl; exact hacyc _ (.single ⟨l, huy⟩)
    have hne' : contractMap X u ≠ contractMap X y := by
      simp only [ne_eq, contractMap_eq_iff]
      rintro (rfl | ⟨_, hyX⟩)
      · exact hne rfl
      · exact hdisj.le_bot ⟨hyX, hy⟩
    exact ⟨contractMap X u, l, hne', u, y, rfl, rfl, huy⟩
  have hZ_sub : Z ⊆ vrspInSet (G.contract Y) (G.contract X) := by
    refine subset_vrspInSet ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨v, rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    rcases hmem v with hv | hv
    · have hvY : v ∉ Y := hdisj.notMem_of_mem_left hv
      have hq' : (G.contract Y).HasEdge q.1 (contractMap Y v) ∨
          (G.contract X).HasEdge q.2 (contractMap X v) := by
        rw [cartesianProd_hasEdge_iff] at hq
        rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hq' with ⟨l, h1⟩ | ⟨l, h2⟩
      · rw [contractMap_of_notMem hvY] at h1
        cases hq1 : q.1 with
        | contracted =>
          rw [hq1] at h1
          obtain ⟨y, hy, hyv⟩ := (G.contract_adj_contracted_keep Y _ l).mp h1
          exact absurd hyv (hfwd y hy v hv l)
        | keep u =>
          rw [hq1] at h1
          have huX : u.1 ∈ X := (hmem u.1).resolve_right u.2
          have huv := (G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mp h1
          refine ⟨φ u.1, ⟨u.1, rfl⟩, l, ?_⟩
          dsimp only [φ]
          rw [contractMap_of_notMem u.2, contractMap_of_mem huX,
            contractMap_of_notMem hvY, contractMap_of_mem hv]
          exact Or.inl ⟨(G.contract_adj_keep_keep_of_isAcyclic hacyc Y _ _ l).mpr huv,
            hsync.1 u.1 huX v hv l huv, rfl⟩
      · rw [contractMap_of_mem hv] at h2
        cases hq2 : q.2 with
        | contracted =>
          rw [hq2] at h2
          exact absurd h2 (G.contract_adj_contracted_contracted X l)
        | keep y =>
          rw [hq2] at h2
          obtain ⟨x, hx, hyx⟩ := (G.contract_adj_keep_contracted X _ l).mp h2
          exact absurd hyx (hfwd y.1 ((hmem y.1).resolve_left y.2) x hx l)
    · have hns : v ∉ G.sources := fun hs ↦ hdisj.le_bot ⟨hsrc hs, hv⟩
      obtain ⟨u, l, huv⟩ := (G.notMem_sources_iff v).mp hns
      refine ⟨φ u, ⟨u, rfl⟩, l, ?_⟩
      dsimp only [φ]
      rcases hmem u with hu | hu
      · rw [contractMap_of_notMem (hdisj.notMem_of_mem_left hu), contractMap_of_mem hu,
          contractMap_of_mem hv, contractMap_of_notMem (hdisj.notMem_of_mem_right hv)]
        exact Or.inr (Or.inr
          ⟨(G.contract_adj_keep_contracted Y _ l).mpr ⟨v, hv, huv⟩,
            (G.contract_adj_contracted_keep X _ l).mpr ⟨u, hu, huv⟩⟩)
      · rw [contractMap_of_mem hu, contractMap_of_notMem (hdisj.notMem_of_mem_right hu),
          contractMap_of_mem hv, contractMap_of_notMem (hdisj.notMem_of_mem_right hv)]
        exact Or.inr (Or.inl ⟨rfl,
          (G.contract_adj_keep_keep_of_isAcyclic hacyc X _ _ l).mpr huv,
          hsync.2 u hu v hv l huv⟩)
  have hacyc_prod : (intermProd (G.contract Y) (G.contract X)).IsAcyclic := by
    have ha := contract_isAcyclic_of_partition hacyc huniv hfwd
    exact IsAcyclic.intermProd ha.1 ha.2
  have hdisj_Z : Disjoint Zᶜ (vrspInSet (G.contract Y) (G.contract X)) := by
    refine vrspInSet_disjoint_of_inClosed (hacyc_prod.induce _) ?_ ?_
    · intro p hp
      rcases p with ⟨a, b⟩
      cases a with
      | keep u =>
        cases b with
        | contracted =>
          exfalso
          apply hp
          exact ⟨u.1, Prod.ext (contractMap_of_notMem u.2)
            (contractMap_of_mem ((hmem u.1).resolve_right u.2))⟩
        | keep v =>
          have hvY : v.1 ∈ Y := (hmem v.1).resolve_left v.2
          obtain ⟨q, l, hqv⟩ := hY_in_of_mem v.1 hvY
          rw [contractMap_of_notMem v.2] at hqv
          exact ⟨(.keep u, q), l, Or.inr ⟨rfl, hqv⟩⟩
      | contracted =>
        cases b with
        | keep v =>
          exfalso
          apply hp
          exact ⟨v.1, Prod.ext (contractMap_of_mem ((hmem v.1).resolve_left v.2))
            (contractMap_of_notMem v.2)⟩
        | contracted =>
          obtain ⟨y₀, hy₀, hmin⟩ := exists_source_in_induce G hYne (hacyc.induce Y)
          have hns : y₀ ∉ G.sources := fun hs ↦ hdisj.le_bot ⟨hsrc hs, hy₀⟩
          obtain ⟨x₀, l, hx₀y₀⟩ := (G.notMem_sources_iff y₀).mp hns
          have hx₀X : x₀ ∈ X := by
            rcases hmem x₀ with h | h
            · exact h
            · exact absurd ⟨l, hx₀y₀⟩ (hmin x₀ h)
          exact ⟨(.keep ⟨x₀, hdisj.notMem_of_mem_left hx₀X⟩, .contracted), l,
            Or.inl ⟨(G.contract_adj_keep_contracted Y _ l).mpr ⟨y₀, hy₀, hx₀y₀⟩, rfl⟩⟩
    · intro p hp q _ hqp hqZ
      obtain ⟨v, rfl⟩ := hqZ
      exact hp (theorem_1_mem_Z_closed hacyc hdisj huniv hsync hfwd v p hqp)
  refine subset_antisymm ?_ hZ_sub
  intro p hp
  by_contra hpZ
  exact hdisj_Z.le_bot ⟨hpZ, hp⟩

private lemma theorem_1_phi_inj {V : Type u} {X Y : Set V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ) :
    Injective (fun v : V ↦ (contractMap Y v, contractMap X v)) := by
  have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦
    (Set.mem_union w X Y).mp (huniv ▸ Set.mem_univ w)
  intro u v heq
  have h1 : contractMap Y u = contractMap Y v := congrArg Prod.fst heq
  have h2 : contractMap X u = contractMap X v := congrArg Prod.snd heq
  rcases hmem u with hu | hu
  · rw [contractMap_of_mem hu] at h2
    have hvX : v ∈ X := by
      by_contra hnv
      rw [contractMap_of_notMem hnv] at h2
      cases h2
    rw [contractMap_of_notMem (hdisj.notMem_of_mem_left hu),
      contractMap_of_notMem (hdisj.notMem_of_mem_left hvX)] at h1
    cases h1
    rfl
  · rw [contractMap_of_mem hu] at h1
    have hvY : v ∈ Y := by
      by_contra hnv
      rw [contractMap_of_notMem hnv] at h1
      cases h1
    rw [contractMap_of_notMem (hdisj.notMem_of_mem_right hu),
      contractMap_of_notMem (hdisj.notMem_of_mem_right hvY)] at h2
    cases h2
    rfl

/-- First decomposition theorem under `vrspIn`: verbatim without any extra
sink condition. (`X.Nonempty` follows automatically from `Y.Nonempty`, acyclicity, and
`G.sources ⊆ X`.) -/
noncomputable def theorem_1_vrspIn {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) (hacyc : G.IsAcyclic) {X Y : Set V}
    (hYne : Y.Nonempty) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ)
    (hcomp : IsCompleteBipartiteCut G X Y) (hsync : OnlyCutSynchronising G X Y)
    (hsrc : G.sources ⊆ X) (hfwd : G.HasNoBackwardArcs X Y) :
    Iso G (vrspIn (G.contract Y) (G.contract X)) := by
  let φ : V → ContractVertex Y × ContractVertex X := fun v ↦ (contractMap Y v, contractMap X v)
  exact isoVrspInOfSetEq
    (theorem_1_vrspInSet_eq hacyc hYne hdisj huniv hsync hsrc hfwd)
    (Equiv.ofInjective φ (theorem_1_phi_inj hdisj huniv))
    (theorem_1_adj_iff hacyc hdisj huniv hcomp hsync hfwd)

/-- First decomposition theorem under full `vrsp`: repaired by requiring
`G.sinks ⊆ Y`. -/
noncomputable def theorem_1_vrsp {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) (hacyc : G.IsAcyclic) {X Y : Set V}
    (hYne : Y.Nonempty) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Set.univ)
    (hcomp : IsCompleteBipartiteCut G X Y) (hsync : OnlyCutSynchronising G X Y)
    (hsrc : G.sources ⊆ X) (hsnk : G.sinks ⊆ Y) (hfwd : G.HasNoBackwardArcs X Y) :
    Iso G (vrsp (G.contract Y) (G.contract X)) := by
  let φ : V → ContractVertex Y × ContractVertex X := fun v ↦ (contractMap Y v, contractMap X v)
  let Z : Set (ContractVertex Y × ContractVertex X) := Set.range φ
  have hmem : ∀ w : V, w ∈ X ∨ w ∈ Y := fun w ↦
    (Set.mem_union w X Y).mp (huniv ▸ Set.mem_univ w)
  have hZ_in : vrspInSet (G.contract Y) (G.contract X) = Z :=
    theorem_1_vrspInSet_eq hacyc hYne hdisj huniv hsync hsrc hfwd
  have hZ_sub : Z ⊆ vrspSet (G.contract Y) (G.contract X) := by
    refine subset_vrspSet ?_
    rintro _ ⟨v, rfl⟩
    have hv_in : φ v ∈ surviveStepIn (G.contract Y) (G.contract X) Z := by
      have hv_vrsp : φ v ∈ surviveStepIn (G.contract Y) (G.contract X)
          (vrspInSet (G.contract Y) (G.contract X)) := by
        rw [vrspInSet_fixed, hZ_in]
        exact ⟨v, rfl⟩
      rwa [hZ_in] at hv_vrsp
    refine ⟨⟨v, rfl⟩, hv_in.2, fun ⟨q, hq⟩ ↦ ?_⟩
    rcases hmem v with hv | hv
    · have hns : v ∉ G.sinks := fun hs ↦ hdisj.le_bot ⟨hv, hsnk hs⟩
      obtain ⟨w, l, hvw⟩ := (G.notMem_sinks_iff v).mp hns
      refine ⟨φ w, ⟨w, rfl⟩, l, ?_⟩
      exact (theorem_1_adj_iff hacyc hdisj huniv hcomp hsync hfwd v w l).mpr hvw
    · have hvX : v ∉ X := hdisj.notMem_of_mem_right hv
      rw [cartesianProd_hasEdge_iff] at hq
      rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
      · dsimp only [φ] at hl
        rw [contractMap_of_mem hv] at hl
        cases hq1 : q.1 with
        | contracted =>
          rw [hq1] at hl
          exact absurd hl (G.contract_adj_contracted_contracted Y l)
        | keep u =>
          rw [hq1] at hl
          obtain ⟨y, hy, hyu⟩ := (G.contract_adj_contracted_keep Y u l).mp hl
          exact absurd hyu (hfwd y hy u.1 ((hmem u.1).resolve_right u.2) l)
      · dsimp only [φ] at hl
        rw [contractMap_of_notMem hvX] at hl
        cases hq2 : q.2 with
        | contracted =>
          rw [hq2] at hl
          obtain ⟨x, hx, hvx⟩ := (G.contract_adj_keep_contracted X _ l).mp hl
          exact absurd hvx (hfwd v hv x hx l)
        | keep w =>
          rw [hq2] at hl
          have hvw := (G.contract_adj_keep_keep_of_isAcyclic hacyc X _ _ l).mp hl
          have hwY : w.1 ∈ Y := (hmem w.1).resolve_left w.2
          refine ⟨φ w.1, ⟨w.1, rfl⟩, l, ?_⟩
          dsimp only [φ]
          rw [contractMap_of_mem hv, contractMap_of_notMem hvX,
            contractMap_of_mem hwY, contractMap_of_notMem w.2]
          exact Or.inr (Or.inl ⟨rfl,
            (G.contract_adj_keep_keep_of_isAcyclic hacyc X _ _ l).mpr hvw,
            hsync.2 v hv w.1 hwY l hvw⟩)
  have hZ_eq : vrspSet (G.contract Y) (G.contract X) = Z :=
    subset_antisymm ((vrspSet_subset_vrspInSet _ _).trans hZ_in.le) hZ_sub
  exact isoVrspOfSetEq hZ_eq (Equiv.ofInjective φ (theorem_1_phi_inj hdisj huniv))
    (theorem_1_adj_iff hacyc hdisj huniv hcomp hsync hfwd)

end Theorem1

end Papers.arxiv_2105_10828
