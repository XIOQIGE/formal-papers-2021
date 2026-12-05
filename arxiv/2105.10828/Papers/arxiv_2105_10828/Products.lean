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

public import Papers.arxiv_2105_10828.Defs
public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint

/-!
# Cartesian Product, Intermediate Product, and Vertex-Removing Synchronised Product

This module defines the Cartesian product `G₁ □ G₂`, intermediate product `G₁ ⊠ G₂`, and both
versions of the vertex-removing synchronised product (VRSP) from Section 3 of `arXiv:2105.10828`:
- `vrspIn`: iterative deletion of vertices with `in-deg_Box > 0` and `in-deg_cur = 0` (text
  lines 234–238);
- `vrsp`: iterative deletion of vertices with `(in-deg_Box > 0 ∧ in-deg_cur = 0) ∨
  (out-deg_Box > 0 ∧ out-deg_cur = 0)` (text lines 240–242).

Both VRSP vertex sets are characterized cleanly via Knaster–Tarski deflationary interior fixed
points (`Order.interiorFixedPoint`) and proved equal to finite `while`-loop iteration on finite
vertex types. We also establish acyclicity preservation, commutativity and Cartesian associativity
isomorphisms, `n`-fold recursive products, trivial bipartite idempotence, and non-trivial
complete bipartite non-idempotence.

## Main declarations

- `cartesianProd`, `intermProd`, `surviveStepIn`, `surviveStep`, `vrspInSet`, `vrspSet`,
  `vrspIn`, `vrsp`
- `vrspInSet_eq_iterate_card`, `vrspSet_eq_iterate_card`, `IsAcyclic.cartesianProd`,
  `IsAcyclic.intermProd`, `IsAcyclic.vrspIn`, `IsAcyclic.vrsp`
- `cartesianProdComm`, `cartesianProdAssoc`, `intermProdComm`, `vrspInComm`, `vrspComm`
- `trivialBipartite_vrspIn_idemp`, `trivialBipartite_vrsp_idemp`,
  `completeBipartite_singleLabel_vrsp_card`

## Source correspondence

- `threenewgraphdecomposition.tex`:
  - `\label{Terminology_products}`: Cartesian product, intermediate product, `vrspIn`, `vrsp`,
    commutativity and Cartesian associativity.
  - Section 5 remarks (lines 1490, 1703–1705): trivial bipartite idempotence and non-trivial
    complete bipartite cardinality `|X₁|² + |X₂|²`.

## Formalization Notes

See `README.md#formalization-notes` for the Sec. 3 in-degree-only vs in/out-degree VRSP discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Products

universe u₁ u₂ u₃ v

/-- Cartesian product `G₁ □ G₂` on `V₁ × V₂` (Section 3). -/
def cartesianProd {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    LabelledDigraph (V₁ × V₂) L where
  Adj p q l := (G₁.Adj p.1 q.1 l ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2 l)

@[simp, grind =]
lemma cartesianProd_adj {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p q : V₁ × V₂) (l : L) :
    (cartesianProd G₁ G₂).Adj p q l ↔
      (G₁.Adj p.1 q.1 l ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2 l) :=
  Iff.rfl

/-- Intermediate product `G₁ ⊠ G₂` on `V₁ × V₂`: asynchronous arcs whose labels do not occur in
the other factor, together with synchronous pairs of matching-label arcs (Section 3). -/
def intermProd {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    LabelledDigraph (V₁ × V₂) L where
  Adj p q l :=
    (G₁.Adj p.1 q.1 l ∧ l ∉ G₂.labels ∧ p.2 = q.2) ∨
      (p.1 = q.1 ∧ G₂.Adj p.2 q.2 l ∧ l ∉ G₁.labels) ∨
      (G₁.Adj p.1 q.1 l ∧ G₂.Adj p.2 q.2 l)

@[simp, grind =]
lemma intermProd_adj {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p q : V₁ × V₂) (l : L) :
    (intermProd G₁ G₂).Adj p q l ↔
      (G₁.Adj p.1 q.1 l ∧ l ∉ G₂.labels ∧ p.2 = q.2) ∨
        (p.1 = q.1 ∧ G₂.Adj p.2 q.2 l ∧ l ∉ G₁.labels) ∨
        (G₁.Adj p.1 q.1 l ∧ G₂.Adj p.2 q.2 l) :=
  Iff.rfl

lemma cartesianProd_hasEdge_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p q : V₁ × V₂) :
    (cartesianProd G₁ G₂).HasEdge p q ↔
      (G₁.HasEdge p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G₂.HasEdge p.2 q.2) := by
  simp only [LabelledDigraph.hasEdge_iff, cartesianProd_adj]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨⟨l, h1⟩, h2⟩
    · exact Or.inr ⟨h1, ⟨l, h2⟩⟩
  · rintro (⟨⟨l, h1⟩, h2⟩ | ⟨h1, ⟨l, h2⟩⟩)
    · exact ⟨l, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨l, Or.inr ⟨h1, h2⟩⟩

lemma exists_cartesianProd_hasEdge_to_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p : V₁ × V₂) :
    (∃ q, (cartesianProd G₁ G₂).HasEdge q p) ↔ p.1 ∉ G₁.sources ∨ p.2 ∉ G₂.sources := by
  simp only [LabelledDigraph.notMem_sources_iff, LabelledDigraph.hasEdge_iff, cartesianProd_adj]
  constructor
  · rintro ⟨q, l, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact Or.inl ⟨q.1, l, h1⟩
    · exact Or.inr ⟨q.2, l, h2⟩
  · rintro (⟨u, l, h⟩ | ⟨w, l, h⟩)
    · exact ⟨(u, p.2), l, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(p.1, w), l, Or.inr ⟨rfl, h⟩⟩

lemma exists_cartesianProd_hasEdge_from_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p : V₁ × V₂) :
    (∃ q, (cartesianProd G₁ G₂).HasEdge p q) ↔ p.1 ∉ G₁.sinks ∨ p.2 ∉ G₂.sinks := by
  simp only [LabelledDigraph.notMem_sinks_iff, LabelledDigraph.hasEdge_iff, cartesianProd_adj]
  constructor
  · rintro ⟨q, l, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact Or.inl ⟨q.1, l, h1⟩
    · exact Or.inr ⟨q.2, l, h2⟩
  · rintro (⟨u, l, h⟩ | ⟨w, l, h⟩)
    · exact ⟨(u, p.2), l, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(p.1, w), l, Or.inr ⟨rfl, h⟩⟩

/-- One step of the in-degree-only VRSP survival filter on `S ⊆ V₁ × V₂`. -/
def surviveStepIn {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (S : Set (V₁ × V₂)) :
    Set (V₁ × V₂) :=
  {p ∈ S | (∃ q, (cartesianProd G₁ G₂).HasEdge q p) →
    ∃ q ∈ S, (intermProd G₁ G₂).HasEdge q p}

/-- One step of the full (in-degree and out-degree) VRSP survival filter on `S ⊆ V₁ × V₂`. -/
def surviveStep {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (S : Set (V₁ × V₂)) :
    Set (V₁ × V₂) :=
  {p ∈ S | ((∃ q, (cartesianProd G₁ G₂).HasEdge q p) →
      ∃ q ∈ S, (intermProd G₁ G₂).HasEdge q p) ∧
    ((∃ q, (cartesianProd G₁ G₂).HasEdge p q) →
      ∃ q ∈ S, (intermProd G₁ G₂).HasEdge p q)}

lemma surviveStepIn_isDeflationaryOperator {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Order.IsDeflationaryOperator (surviveStepIn G₁ G₂) := by
  refine ⟨fun S₁ S₂ hS p ⟨hp1, hp2⟩ ↦ ⟨hS hp1, fun hbox ↦ ?_⟩, fun S p hp ↦ hp.1⟩
  obtain ⟨q, hq, hedge⟩ := hp2 hbox
  exact ⟨q, hS hq, hedge⟩

lemma surviveStep_isDeflationaryOperator {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Order.IsDeflationaryOperator (surviveStep G₁ G₂) := by
  refine ⟨fun S₁ S₂ hS p ⟨hp1, hp2, hp3⟩ ↦ ⟨hS hp1, fun hbox ↦ ?_, fun hbox ↦ ?_⟩,
    fun S p hp ↦ hp.1⟩
  · obtain ⟨q, hq, hedge⟩ := hp2 hbox
    exact ⟨q, hS hq, hedge⟩
  · obtain ⟨q, hq, hedge⟩ := hp3 hbox
    exact ⟨q, hS hq, hedge⟩

/-- Surviving vertex set of the in-degree-only VRSP `G₁ \boxbackslash_{in} G₂`. -/
def vrspInSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) : Set (V₁ × V₂) :=
  Order.interiorFixedPoint (surviveStepIn G₁ G₂) Set.univ

/-- Surviving vertex set of the full VRSP `G₁ \boxbackslash G₂`. -/
def vrspSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) : Set (V₁ × V₂) :=
  Order.interiorFixedPoint (surviveStep G₁ G₂) Set.univ

/-- In-degree-only vertex-removing synchronised product `G₁ \boxbackslash_{in} G₂` (Section 3,
lines 234–238). -/
def vrspIn {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    LabelledDigraph (vrspInSet G₁ G₂) L :=
  (intermProd G₁ G₂).induce (vrspInSet G₁ G₂)

/-- Full vertex-removing synchronised product `G₁ \boxbackslash G₂` with both in-degree and
out-degree vertex removal (Section 3, lines 240–242). -/
def vrsp {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    LabelledDigraph (vrspSet G₁ G₂) L :=
  (intermProd G₁ G₂).induce (vrspSet G₁ G₂)

@[simp, grind =]
lemma vrspIn_adj {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L)
    (p q : vrspInSet G₁ G₂) (l : L) :
    (vrspIn G₁ G₂).Adj p q l ↔ (intermProd G₁ G₂).Adj p.1 q.1 l := Iff.rfl

@[simp, grind =]
lemma vrsp_adj {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L)
    (p q : vrspSet G₁ G₂) (l : L) :
    (vrsp G₁ G₂).Adj p q l ↔ (intermProd G₁ G₂).Adj p.1 q.1 l := Iff.rfl

lemma subset_vrspInSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L} {Z : Set (V₁ × V₂)}
    (hZ : Z ⊆ surviveStepIn G₁ G₂ Z) : Z ⊆ vrspInSet G₁ G₂ :=
  Order.le_interiorFixedPoint (Set.subset_univ Z) hZ

lemma subset_vrspSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L} {Z : Set (V₁ × V₂)}
    (hZ : Z ⊆ surviveStep G₁ G₂ Z) : Z ⊆ vrspSet G₁ G₂ :=
  Order.le_interiorFixedPoint (Set.subset_univ Z) hZ

lemma vrspInSet_fixed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    surviveStepIn G₁ G₂ (vrspInSet G₁ G₂) = vrspInSet G₁ G₂ :=
  (surviveStepIn_isDeflationaryOperator G₁ G₂).interiorFixedPoint_fixed Set.univ

lemma vrspSet_fixed {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    surviveStep G₁ G₂ (vrspSet G₁ G₂) = vrspSet G₁ G₂ :=
  (surviveStep_isDeflationaryOperator G₁ G₂).interiorFixedPoint_fixed Set.univ

lemma vrspSet_subset_vrspInSet {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    vrspSet G₁ G₂ ⊆ vrspInSet G₁ G₂ := by
  refine subset_vrspInSet fun p hp ↦ ?_
  have hp' : p ∈ surviveStep G₁ G₂ (vrspSet G₁ G₂) := (vrspSet_fixed G₁ G₂).symm ▸ hp
  exact ⟨hp'.1, hp'.2.1⟩

private lemma interiorFixedPoint_univ_eq_iterate_card {α : Type*} [Fintype α]
    {T : Set α → Set α} (hT : Order.IsDeflationaryOperator T) :
    Order.interiorFixedPoint T Set.univ = T^[Fintype.card α] Set.univ := by
  classical
  let gfp := Order.interiorFixedPoint T Set.univ
  have hle_iter : ∀ n, gfp ⊆ T^[n] Set.univ := by
    intro n
    induction n with
    | zero => exact Set.subset_univ _
    | succ n ih =>
      rw [Function.iterate_succ_apply' T n Set.univ]
      have hfix : gfp = T gfp := (hT.interiorFixedPoint_fixed Set.univ).symm
      rw [hfix]
      exact hT.monotone ih
  have hex : ∃ n ≤ Fintype.card α, T^[n + 1] Set.univ = T^[n] Set.univ := by
    by_contra h
    push Not at h
    have hlt : ∀ n ≤ Fintype.card α,
        (T^[n + 1] Set.univ).toFinset.card < (T^[n] Set.univ).toFinset.card := by
      intro n hn
      have hsub : (T^[n + 1] Set.univ).toFinset ⊆ (T^[n] Set.univ).toFinset := by
        intro x hx
        rw [Set.mem_toFinset] at hx ⊢
        rw [Function.iterate_succ_apply' T n Set.univ] at hx
        exact hT.apply_le _ hx
      have hne : (T^[n + 1] Set.univ).toFinset ≠ (T^[n] Set.univ).toFinset := by
        intro heq
        apply h n hn
        ext x
        have hx := Finset.ext_iff.mp heq x
        rwa [Set.mem_toFinset, Set.mem_toFinset] at hx
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hbound : ∀ n ≤ Fintype.card α + 1,
        (T^[n] Set.univ).toFinset.card + n ≤ Fintype.card α := by
      intro n hn
      induction n with
      | zero => simp [Finset.card_le_univ]
      | succ k ih =>
        have hk : k ≤ Fintype.card α := Nat.le_of_succ_le_succ hn
        have ihk := ih (Nat.le_trans (Nat.le_succ k) hn)
        have hlt_k := hlt k hk
        omega
    have hfin := hbound (Fintype.card α + 1) le_rfl
    omega
  obtain ⟨n, hn, hfix⟩ := hex
  have hconst : ∀ m, n ≤ m → T^[m] Set.univ = T^[n] Set.univ := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step k _ ih =>
      rw [Function.iterate_succ_apply' T k Set.univ, ih,
        ← Function.iterate_succ_apply' T n Set.univ, hfix]
  have heq_card : T^[Fintype.card α] Set.univ = T^[n] Set.univ := hconst _ hn
  rw [heq_card]
  refine le_antisymm (hle_iter n) (Order.le_interiorFixedPoint (Set.subset_univ _) ?_)
  rw [← Function.iterate_succ_apply' T n Set.univ, hfix]

/-- On finite vertex types, `vrspInSet G₁ G₂` equals iterating `surviveStepIn` `|V₁ × V₂|` times
starting from `Set.univ`. -/
theorem vrspInSet_eq_iterate_card {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    vrspInSet G₁ G₂ = (surviveStepIn G₁ G₂)^[Fintype.card (V₁ × V₂)] Set.univ :=
  interiorFixedPoint_univ_eq_iterate_card (surviveStepIn_isDeflationaryOperator G₁ G₂)

/-- On finite vertex types, `vrspSet G₁ G₂` equals iterating `surviveStep` `|V₁ × V₂|` times
starting from `Set.univ`. -/
theorem vrspSet_eq_iterate_card {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    vrspSet G₁ G₂ = (surviveStep G₁ G₂)^[Fintype.card (V₁ × V₂)] Set.univ :=
  interiorFixedPoint_univ_eq_iterate_card (surviveStep_isDeflationaryOperator G₁ G₂)

end Products

section AcyclicityAndAlgebra

universe u₁ u₂ u₃ v

private lemma reflTransGen_cartesianProd_fst {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L} {p q : V₁ × V₂}
    (h : TransGen (cartesianProd G₁ G₂).toDigraph.Adj p q) :
    (TransGen G₁.toDigraph.Adj p.1 q.1 ∧ ReflTransGen G₂.toDigraph.Adj p.2 q.2) ∨
      (ReflTransGen G₁.toDigraph.Adj p.1 q.1 ∧ TransGen G₂.toDigraph.Adj p.2 q.2) := by
  induction h with
  | single hadj =>
    obtain ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj
    · exact Or.inl ⟨.single ⟨l, h1⟩, h2 ▸ .refl⟩
    · exact Or.inr ⟨h1 ▸ .refl, .single ⟨l, h2⟩⟩
  | @tail b c _ hadj ih =>
    obtain ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj
    · rcases ih with ⟨ht1, hrt2⟩ | ⟨hrt1, ht2⟩
      · exact Or.inl ⟨ht1.tail ⟨l, h1⟩, h2 ▸ hrt2⟩
      · exact Or.inl ⟨TransGen.tail' hrt1 ⟨l, h1⟩, h2 ▸ ht2.to_reflTransGen⟩
    · rcases ih with ⟨ht1, hrt2⟩ | ⟨hrt1, ht2⟩
      · exact Or.inr ⟨h1 ▸ ht1.to_reflTransGen, TransGen.tail' hrt2 ⟨l, h2⟩⟩
      · exact Or.inr ⟨h1 ▸ hrt1, ht2.tail ⟨l, h2⟩⟩

/-- The Cartesian product of acyclic graphs is acyclic. -/
theorem IsAcyclic.cartesianProd {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) :
    (cartesianProd G₁ G₂).IsAcyclic := by
  intro p hp
  rcases reflTransGen_cartesianProd_fst hp with ⟨ht, _⟩ | ⟨_, ht⟩
  · exact h₁ p.1 ht
  · exact h₂ p.2 ht

private lemma reflTransGen_intermProd {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L} {p q : V₁ × V₂}
    (h : TransGen (intermProd G₁ G₂).toDigraph.Adj p q) :
    (TransGen G₁.toDigraph.Adj p.1 q.1 ∧ ReflTransGen G₂.toDigraph.Adj p.2 q.2) ∨
      (ReflTransGen G₁.toDigraph.Adj p.1 q.1 ∧ TransGen G₂.toDigraph.Adj p.2 q.2) := by
  induction h with
  | single hadj =>
    obtain ⟨l, ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩⟩ := hadj
    · exact Or.inl ⟨.single ⟨l, h1⟩, h2 ▸ .refl⟩
    · exact Or.inr ⟨h1 ▸ .refl, .single ⟨l, h2⟩⟩
    · exact Or.inl ⟨.single ⟨l, h1⟩, .single ⟨l, h2⟩⟩
  | @tail b c _ hadj ih =>
    obtain ⟨l, ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩⟩ := hadj
    · rcases ih with ⟨ht1, hrt2⟩ | ⟨hrt1, ht2⟩
      · exact Or.inl ⟨ht1.tail ⟨l, h1⟩, h2 ▸ hrt2⟩
      · exact Or.inl ⟨TransGen.tail' hrt1 ⟨l, h1⟩, h2 ▸ ht2.to_reflTransGen⟩
    · rcases ih with ⟨ht1, hrt2⟩ | ⟨hrt1, ht2⟩
      · exact Or.inr ⟨h1 ▸ ht1.to_reflTransGen, TransGen.tail' hrt2 ⟨l, h2⟩⟩
      · exact Or.inr ⟨h1 ▸ hrt1, ht2.tail ⟨l, h2⟩⟩
    · rcases ih with ⟨ht1, hrt2⟩ | ⟨hrt1, ht2⟩
      · exact Or.inl ⟨ht1.tail ⟨l, h1⟩, hrt2.tail ⟨l, h2⟩⟩
      · exact Or.inl ⟨TransGen.tail' hrt1 ⟨l, h1⟩, (ht2.tail ⟨l, h2⟩).to_reflTransGen⟩

/-- The intermediate product of acyclic graphs is acyclic. -/
theorem IsAcyclic.intermProd {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) :
    (intermProd G₁ G₂).IsAcyclic := by
  intro p hp
  rcases reflTransGen_intermProd hp with ⟨ht, _⟩ | ⟨_, ht⟩
  · exact h₁ p.1 ht
  · exact h₂ p.2 ht

/-- Both VRSP operations preserve acyclicity. -/
theorem IsAcyclic.vrspIn {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (vrspIn G₁ G₂).IsAcyclic :=
  (IsAcyclic.intermProd h₁ h₂).induce _

/-- Full VRSP preserves acyclicity. -/
theorem IsAcyclic.vrsp {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    {G₁ : LabelledDigraph V₁ L} {G₂ : LabelledDigraph V₂ L}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (vrsp G₁ G₂).IsAcyclic :=
  (IsAcyclic.intermProd h₁ h₂).induce _

/-- Commutativity of `cartesianProd`: `G₁ □ G₂ ≅ G₂ □ G₁`. -/
def cartesianProdComm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Iso (cartesianProd G₁ G₂) (cartesianProd G₂ G₁) where
  toEquiv := Equiv.prodComm V₁ V₂
  map_adj_iff p q l := by
    simp only [Equiv.prodComm_apply, cartesianProd_adj]
    tauto

/-- Associativity of `cartesianProd`: `(G₁ □ G₂) □ G₃ ≅ G₁ □ (G₂ □ G₃)`. -/
def cartesianProdAssoc {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (G₃ : LabelledDigraph V₃ L) :
    Iso (cartesianProd (cartesianProd G₁ G₂) G₃)
      (cartesianProd G₁ (cartesianProd G₂ G₃)) where
  toEquiv := Equiv.prodAssoc V₁ V₂ V₃
  map_adj_iff p q l := by
    simp only [Equiv.prodAssoc_apply, cartesianProd_adj, Prod.ext_iff]
    tauto

/-- Commutativity of `intermProd`: `G₁ ⊠ G₂ ≅ G₂ ⊠ G₁`. -/
def intermProdComm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Iso (intermProd G₁ G₂) (intermProd G₂ G₁) where
  toEquiv := Equiv.prodComm V₁ V₂
  map_adj_iff p q l := by
    simp only [Equiv.prodComm_apply, intermProd_adj]
    tauto

private lemma cartesianProd_hasEdge_swap_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p q : V₁ × V₂) :
    (cartesianProd G₁ G₂).HasEdge p q ↔ (cartesianProd G₂ G₁).HasEdge p.swap q.swap := by
  simp only [LabelledDigraph.hasEdge_iff, cartesianProd_adj, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨l, h⟩ <;> exact ⟨l, by tauto⟩

lemma swap_mem_vrspInSet_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p : V₁ × V₂) :
    p.swap ∈ vrspInSet G₂ G₁ ↔ p ∈ vrspInSet G₁ G₂ := by
  have h1 : Prod.swap '' vrspInSet G₁ G₂ ⊆ surviveStepIn G₂ G₁ (Prod.swap '' vrspInSet G₁ G₂) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hq' := (vrspInSet_fixed G₁ G₂).symm ▸ hq
    have hr' : (cartesianProd G₁ G₂).HasEdge r.swap q :=
      (cartesianProd_hasEdge_swap_iff G₁ G₂ r.swap q).mpr (by simpa using hr)
    obtain ⟨u, hu, l, hl⟩ := hq'.2 ⟨r.swap, hr'⟩
    exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₁ G₂).map_adj_iff u q l |>.mpr hl⟩
  have h2 : Prod.swap '' vrspInSet G₂ G₁ ⊆ surviveStepIn G₁ G₂ (Prod.swap '' vrspInSet G₂ G₁) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    have hq' := (vrspInSet_fixed G₂ G₁).symm ▸ hq
    have hr' : (cartesianProd G₂ G₁).HasEdge r.swap q :=
      (cartesianProd_hasEdge_swap_iff G₂ G₁ r.swap q).mpr (by simpa using hr)
    obtain ⟨u, hu, l, hl⟩ := hq'.2 ⟨r.swap, hr'⟩
    exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₂ G₁).map_adj_iff u q l |>.mpr hl⟩
  constructor
  · intro hp
    exact (subset_vrspInSet h2) ⟨p.swap, hp, by simp⟩
  · intro hp
    exact (subset_vrspInSet h1) ⟨p, hp, rfl⟩

/-- Commutativity of `vrspIn`: `G₁ \boxbackslash_{in} G₂ ≅ G₂ \boxbackslash_{in} G₁`. -/
def vrspInComm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Iso (vrspIn G₁ G₂) (vrspIn G₂ G₁) where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.1.swap, (swap_mem_vrspInSet_iff G₁ G₂ p.1).mpr p.2⟩
      invFun := fun p ↦ ⟨p.1.swap, (swap_mem_vrspInSet_iff G₁ G₂ p.1.swap).mp (by simp)⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Subtype.ext (by simp) }
  map_adj_iff p q l := (intermProdComm G₁ G₂).map_adj_iff p.1 q.1 l

lemma swap_mem_vrspSet_iff {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) (p : V₁ × V₂) :
    p.swap ∈ vrspSet G₂ G₁ ↔ p ∈ vrspSet G₁ G₂ := by
  have h1 : Prod.swap '' vrspSet G₁ G₂ ⊆ surviveStep G₂ G₁ (Prod.swap '' vrspSet G₁ G₂) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (vrspSet_fixed G₁ G₂).symm ▸ hq
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hr' : (cartesianProd G₁ G₂).HasEdge r.swap q :=
        (cartesianProd_hasEdge_swap_iff G₁ G₂ r.swap q).mpr (by simpa using hr)
      obtain ⟨u, hu, l, hl⟩ := hq'.2.1 ⟨r.swap, hr'⟩
      exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₁ G₂).map_adj_iff u q l |>.mpr hl⟩
    · have hr' : (cartesianProd G₁ G₂).HasEdge q r.swap :=
        (cartesianProd_hasEdge_swap_iff G₁ G₂ q r.swap).mpr (by simpa using hr)
      obtain ⟨u, hu, l, hl⟩ := hq'.2.2 ⟨r.swap, hr'⟩
      exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₁ G₂).map_adj_iff q u l |>.mpr hl⟩
  have h2 : Prod.swap '' vrspSet G₂ G₁ ⊆ surviveStep G₁ G₂ (Prod.swap '' vrspSet G₂ G₁) := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := (vrspSet_fixed G₂ G₁).symm ▸ hq
    refine ⟨⟨q, hq, rfl⟩, fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hr' : (cartesianProd G₂ G₁).HasEdge r.swap q :=
        (cartesianProd_hasEdge_swap_iff G₂ G₁ r.swap q).mpr (by simpa using hr)
      obtain ⟨u, hu, l, hl⟩ := hq'.2.1 ⟨r.swap, hr'⟩
      exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₂ G₁).map_adj_iff u q l |>.mpr hl⟩
    · have hr' : (cartesianProd G₂ G₁).HasEdge q r.swap :=
        (cartesianProd_hasEdge_swap_iff G₂ G₁ q r.swap).mpr (by simpa using hr)
      obtain ⟨u, hu, l, hl⟩ := hq'.2.2 ⟨r.swap, hr'⟩
      exact ⟨u.swap, ⟨u, hu, rfl⟩, l, (intermProdComm G₂ G₁).map_adj_iff q u l |>.mpr hl⟩
  constructor
  · intro hp
    exact (subset_vrspSet h2) ⟨p.swap, hp, by simp⟩
  · intro hp
    exact (subset_vrspSet h1) ⟨p, hp, rfl⟩

/-- Commutativity of `vrsp`: `G₁ \boxbackslash G₂ ≅ G₂ \boxbackslash G₁` (Section 3, line 245). -/
def vrspComm {V₁ : Type u₁} {V₂ : Type u₂} {L : Type v}
    (G₁ : LabelledDigraph V₁ L) (G₂ : LabelledDigraph V₂ L) :
    Iso (vrsp G₁ G₂) (vrsp G₂ G₁) where
  toEquiv :=
    { toFun := fun p ↦ ⟨p.1.swap, (swap_mem_vrspSet_iff G₁ G₂ p.1).mpr p.2⟩
      invFun := fun p ↦ ⟨p.1.swap, (swap_mem_vrspSet_iff G₁ G₂ p.1.swap).mp (by simp)⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Subtype.ext (by simp) }
  map_adj_iff p q l := (intermProdComm G₁ G₂).map_adj_iff p.1 q.1 l

/-- Dependent carrier for an `n`-fold recursive Cartesian product `G_0 □ G_1 □ ...`. -/
def cartesianProdList {L : Type v} : (n : ℕ) → (Fin n → Σ V : Type u₁, LabelledDigraph V L) →
    Σ V : Type u₁, LabelledDigraph V L
  | 0, _ => ⟨PUnit, ⟨fun _ _ _ ↦ False⟩⟩
  | 1, Gs => Gs 0
  | n + 2, Gs =>
    let tail := cartesianProdList (n + 1) (fun i ↦ Gs i.castSucc)
    ⟨tail.1 × (Gs (Fin.last (n + 1))).1,
      cartesianProd tail.2 (Gs (Fin.last (n + 1))).2⟩

/-- Dependent carrier for an `n`-fold recursive VRSP `G_0 \boxbackslash G_1 \boxbackslash ...`
(Section 3, line 245). -/
def vrspList {L : Type v} : (n : ℕ) → (Fin n → Σ V : Type u₁, LabelledDigraph V L) →
    Σ V : Type u₁, LabelledDigraph V L
  | 0, _ => ⟨PUnit, ⟨fun _ _ _ ↦ False⟩⟩
  | 1, Gs => Gs 0
  | n + 2, Gs =>
    let tail := vrspList (n + 1) (fun i ↦ Gs i.castSucc)
    ⟨vrspSet tail.2 (Gs (Fin.last (n + 1))).2,
      vrsp tail.2 (Gs (Fin.last (n + 1))).2⟩

end AcyclicityAndAlgebra

section BipartiteIdempotence

universe u v

private lemma completeBipartite_singleLabel_mem_labels {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀) :
    l₀ ∈ G.labels := by
  obtain ⟨x₀, hx₀⟩ := hcomp.1.1
  obtain ⟨y₀, hy₀⟩ := hcomp.1.2.1
  exact ⟨x₀, y₀, (harcs x₀ y₀ l₀).mpr ⟨hx₀, hy₀, rfl⟩⟩

private lemma completeBipartite_singleLabel_intermProd_adj {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀)
    (p q : V × V) (l : L) :
    (intermProd G G).Adj p q l ↔
      p.1 ∈ V₁ ∧ p.2 ∈ V₁ ∧ q.1 ∈ V₂ ∧ q.2 ∈ V₂ ∧ l = l₀ := by
  have hl0 : l₀ ∈ G.labels := completeBipartite_singleLabel_mem_labels hcomp l₀ harcs
  simp only [intermProd_adj, harcs]
  constructor
  · rintro (⟨⟨-, -, rfl⟩, hnot, -⟩ | ⟨-, ⟨-, -, rfl⟩, hnot⟩ |
      ⟨⟨hp1, hq1, rfl⟩, ⟨hp2, hq2, -⟩⟩)
    · exact absurd hl0 hnot
    · exact absurd hl0 hnot
    · exact ⟨hp1, hp2, hq1, hq2, rfl⟩
  · rintro ⟨hp1, hp2, hq1, hq2, rfl⟩
    exact Or.inr (Or.inr ⟨⟨hp1, hq1, rfl⟩, ⟨hp2, hq2, rfl⟩⟩)

/-- For a complete bipartite graph `B(V₁, V₂)` with a single label `l₀` and forward arcs only,
`vrspInSet B B` equals `(V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂)`. -/
theorem completeBipartite_singleLabel_vrspIn_eq {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀) :
    vrspInSet G G = (V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂) := by
  have hdisj := hcomp.1.2.2.1
  have huniv := hcomp.1.2.2.2.1
  obtain ⟨x₀, hx₀⟩ := hcomp.1.1
  have hadj := completeBipartite_singleLabel_intermProd_adj hcomp l₀ harcs
  have hZ_sub : (V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂) ⊆ vrspInSet G G := by
    refine subset_vrspInSet fun p hp ↦ ⟨hp, fun ⟨q, hq⟩ ↦ ?_⟩
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exfalso
      rw [cartesianProd_hasEdge_iff] at hq
      rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
      · exact hdisj.le_bot ⟨hp1, ((harcs q.1 p.1 l).mp hl).2.1⟩
      · exact hdisj.le_bot ⟨hp2, ((harcs q.2 p.2 l).mp hl).2.1⟩
    · refine ⟨(x₀, x₀), Or.inl ⟨hx₀, hx₀⟩, l₀, ?_⟩
      exact (hadj (x₀, x₀) p l₀).mpr ⟨hx₀, hx₀, hp1, hp2, rfl⟩
  refine subset_antisymm ?_ hZ_sub
  intro p hp
  have hp' := (vrspInSet_fixed G G).symm ▸ hp
  have h1 : p.1 ∈ V₁ ∨ p.1 ∈ V₂ := by
    rw [← Set.mem_union, huniv]
    trivial
  have h2 : p.2 ∈ V₁ ∨ p.2 ∈ V₂ := by
    rw [← Set.mem_union, huniv]
    trivial
  rcases h1 with hp1 | hp1 <;> rcases h2 with hp2 | hp2
  · exact Or.inl ⟨hp1, hp2⟩
  · exfalso
    have hbox : ∃ q, (cartesianProd G G).HasEdge q p := by
      refine ⟨(p.1, x₀), ?_⟩
      rw [cartesianProd_hasEdge_iff]
      exact Or.inr ⟨rfl, l₀, (harcs x₀ p.2 l₀).mpr ⟨hx₀, hp2, rfl⟩⟩
    obtain ⟨q, _, l, hql⟩ := hp'.2 hbox
    exact hdisj.le_bot ⟨hp1, ((hadj q p l).mp hql).2.2.1⟩
  · exfalso
    have hbox : ∃ q, (cartesianProd G G).HasEdge q p := by
      refine ⟨(x₀, p.2), ?_⟩
      rw [cartesianProd_hasEdge_iff]
      exact Or.inl ⟨⟨l₀, (harcs x₀ p.1 l₀).mpr ⟨hx₀, hp1, rfl⟩⟩, rfl⟩
    obtain ⟨q, _, l, hql⟩ := hp'.2 hbox
    exact hdisj.le_bot ⟨hp2, ((hadj q p l).mp hql).2.2.2.1⟩
  · exact Or.inr ⟨hp1, hp2⟩

/-- For a complete bipartite graph `B(V₁, V₂)` with a single label `l₀` and forward arcs only,
`vrspSet B B` equals `(V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂)`. -/
theorem completeBipartite_singleLabel_vrsp_eq {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀) :
    vrspSet G G = (V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂) := by
  have hdisj := hcomp.1.2.2.1
  obtain ⟨y₀, hy₀⟩ := hcomp.1.2.1
  have hadj := completeBipartite_singleLabel_intermProd_adj hcomp l₀ harcs
  have hZ_sub : (V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂) ⊆ vrspSet G G := by
    refine subset_vrspSet fun p hp ↦ ⟨hp, fun hbox ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hp_in : p ∈ vrspInSet G G :=
        (completeBipartite_singleLabel_vrspIn_eq G hcomp l₀ harcs).symm ▸ hp
      have hp_in' := (vrspInSet_fixed G G).symm ▸ hp_in
      obtain ⟨q, hq_in, hqp⟩ := hp_in'.2 hbox
      rw [completeBipartite_singleLabel_vrspIn_eq G hcomp l₀ harcs] at hq_in
      exact ⟨q, hq_in, hqp⟩
    · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · refine ⟨(y₀, y₀), Or.inr ⟨hy₀, hy₀⟩, l₀, ?_⟩
        exact (hadj p (y₀, y₀) l₀).mpr ⟨hp1, hp2, hy₀, hy₀, rfl⟩
      · exfalso
        rw [cartesianProd_hasEdge_iff] at hq
        rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩
        · exact hdisj.le_bot ⟨((harcs p.1 q.1 l).mp hl).1, hp1⟩
        · exact hdisj.le_bot ⟨((harcs p.2 q.2 l).mp hl).1, hp2⟩
  refine subset_antisymm ?_ hZ_sub
  exact (vrspSet_subset_vrspInSet G G).trans
    (completeBipartite_singleLabel_vrspIn_eq G hcomp l₀ harcs).le

/-- Cardinality of `(V₁ ×ˢ V₁) ∪ (V₂ ×ˢ V₂)` for a complete bipartite graph with a single label:
`|V(B \boxbackslash B)| = |V₁|² + |V₂|²`, hence `B \boxbackslash B ≇ B` whenever `|V₁| > 1` or
`|V₂| > 1` (Section 5, lines 1703–1704). -/
theorem completeBipartite_singleLabel_vrsp_ncard {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀) :
    (vrspSet G G).ncard = V₁.ncard ^ 2 + V₂.ncard ^ 2 := by
  rw [completeBipartite_singleLabel_vrsp_eq G hcomp l₀ harcs]
  have hdisj : Disjoint (V₁ ×ˢ V₁) (V₂ ×ˢ V₂) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha, _⟩ ⟨ha', _⟩
    exact hcomp.1.2.2.1.le_bot ⟨ha, ha'⟩
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_prod, Set.ncard_prod, sq, sq]

/-- Non-trivial complete bipartite graphs are not idempotent under VRSP (Section 5, lines
1703–1704). -/
theorem completeBipartite_singleLabel_not_iso_vrsp {V : Type u} {L : Type v} [Finite V]
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (hcomp : G.IsCompleteBipartiteOn V₁ V₂)
    (l₀ : L) (harcs : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀)
    (hnontriv : 1 < V₁.ncard ∨ 1 < V₂.ncard) :
    IsEmpty (Iso (vrsp G G) G) := by
  refine ⟨fun φ ↦ ?_⟩
  have hcard1 : (vrspSet G G).ncard = Nat.card V := by
    have : Fintype (vrspSet G G) := Fintype.ofFinite _
    have : Fintype V := Fintype.ofFinite _
    have h1 : (vrspSet G G).ncard = Nat.card (vrspSet G G) :=
      (Nat.card_coe_set_eq (vrspSet G G)).symm
    rw [h1]
    exact Nat.card_congr φ.toEquiv
  have hcard2 : Nat.card V = V₁.ncard + V₂.ncard := by
    rw [← Set.ncard_univ, ← hcomp.1.2.2.2.1]
    exact Set.ncard_union_eq hcomp.1.2.2.1 (Set.toFinite _) (Set.toFinite _)
  have hcard3 := completeBipartite_singleLabel_vrsp_ncard G hcomp l₀ harcs
  have hpos1 : 0 < V₁.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr hcomp.1.1
  have hpos2 : 0 < V₂.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr hcomp.1.2.1
  rcases hnontriv with hgt | hgt
  · have : V₁.ncard < V₁.ncard ^ 2 := by nlinarith
    have : V₂.ncard ≤ V₂.ncard ^ 2 := by nlinarith
    omega
  · have : V₁.ncard ≤ V₁.ncard ^ 2 := by nlinarith
    have : V₂.ncard < V₂.ncard ^ 2 := by nlinarith
    omega

/-- A trivial bipartite graph with a single directed arc (and single label) is idempotent under
`vrspIn`: `B(X, Y) \boxbackslash_{in} B(X, Y) ≅ B(X, Y)` (Section 5, lines 1490, 1705). -/
noncomputable def trivialBipartite_vrspIn_idemp {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (htriv : G.IsTrivialBipartiteOn V₁ V₂)
    {x y : V} {l₀ : L} (hx : x ∈ V₁) (hy : y ∈ V₂)
    (harcs : ∀ u v l, G.Adj u v l ↔ u = x ∧ v = y ∧ l = l₀) :
    Iso (vrspIn G G) G := by
  have hV1 : V₁ = {x} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp htriv.2.1
    subst ha
    exact congrArg singleton (Set.mem_singleton_iff.mp hx).symm
  have hV2 : V₂ = {y} := by
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp htriv.2.2
    subst hb
    exact congrArg singleton (Set.mem_singleton_iff.mp hy).symm
  have harcs' : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀ := by
    intro u v l
    simp only [harcs, hV1, hV2, Set.mem_singleton_iff]
  have hcomp : G.IsCompleteBipartiteOn V₁ V₂ :=
    ⟨htriv.1, fun a ha b hb ↦ ⟨l₀, Or.inl ((harcs' a b l₀).mpr ⟨ha, hb, rfl⟩)⟩⟩
  have hset := completeBipartite_singleLabel_vrspIn_eq G hcomp l₀ harcs'
  have hne : x ≠ y := htriv.1.2.2.1.ne_of_mem hx hy
  have hZ : vrspInSet G G = {(x, x), (y, y)} := by
    rw [hset, hV1, hV2]
    ext p
    simp [Prod.ext_iff]
    tauto
  let f : vrspInSet G G → V := fun p ↦ p.1.1
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rw [hZ] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp only [f] at hab <;> subst ha hb
      · rfl
      · exact absurd hab hne
      · exact absurd hab hne.symm
      · rfl
    · intro v
      have hv : v ∈ V₁ ∪ V₂ := htriv.1.2.2.2.1.symm ▸ Set.mem_univ v
      rw [hV1, hV2] at hv
      rcases hv with hvx | hvy
      · rw [Set.mem_singleton_iff] at hvx
        rw [hvx]
        exact ⟨⟨(x, x), by rw [hZ]; exact Or.inl rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at hvy
        rw [hvy]
        exact ⟨⟨(y, y), by rw [hZ]; exact Or.inr rfl⟩, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun ⟨a, ha⟩ ⟨b, hb⟩ l ↦ ?_ }
  rw [hZ] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [f, vrspIn_adj, intermProd_adj, harcs, hne, hne.symm]

/-- Full-VRSP version of trivial bipartite idempotence: `B(X, Y) \boxbackslash B(X, Y) ≅ B(X, Y)`
(Section 5, lines 1490, 1705). -/
noncomputable def trivialBipartite_vrsp_idemp {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) {V₁ V₂ : Set V} (htriv : G.IsTrivialBipartiteOn V₁ V₂)
    {x y : V} {l₀ : L} (hx : x ∈ V₁) (hy : y ∈ V₂)
    (harcs : ∀ u v l, G.Adj u v l ↔ u = x ∧ v = y ∧ l = l₀) :
    Iso (vrsp G G) G := by
  have hV1 : V₁ = {x} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp htriv.2.1
    subst ha
    exact congrArg singleton (Set.mem_singleton_iff.mp hx).symm
  have hV2 : V₂ = {y} := by
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp htriv.2.2
    subst hb
    exact congrArg singleton (Set.mem_singleton_iff.mp hy).symm
  have harcs' : ∀ u v l, G.Adj u v l ↔ u ∈ V₁ ∧ v ∈ V₂ ∧ l = l₀ := by
    intro u v l
    simp only [harcs, hV1, hV2, Set.mem_singleton_iff]
  have hcomp : G.IsCompleteBipartiteOn V₁ V₂ :=
    ⟨htriv.1, fun a ha b hb ↦ ⟨l₀, Or.inl ((harcs' a b l₀).mpr ⟨ha, hb, rfl⟩)⟩⟩
  have hset := completeBipartite_singleLabel_vrsp_eq G hcomp l₀ harcs'
  have hne : x ≠ y := htriv.1.2.2.1.ne_of_mem hx hy
  have hZ : vrspSet G G = {(x, x), (y, y)} := by
    rw [hset, hV1, hV2]
    ext p
    simp [Prod.ext_iff]
    tauto
  let f : vrspSet G G → V := fun p ↦ p.1.1
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rw [hZ] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp only [f] at hab <;> subst ha hb
      · rfl
      · exact absurd hab hne
      · exact absurd hab hne.symm
      · rfl
    · intro v
      have hv : v ∈ V₁ ∪ V₂ := htriv.1.2.2.2.1.symm ▸ Set.mem_univ v
      rw [hV1, hV2] at hv
      rcases hv with hvx | hvy
      · rw [Set.mem_singleton_iff] at hvx
        rw [hvx]
        exact ⟨⟨(x, x), by rw [hZ]; exact Or.inl rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at hvy
        rw [hvy]
        exact ⟨⟨(y, y), by rw [hZ]; exact Or.inr rfl⟩, rfl⟩
  refine
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun ⟨a, ha⟩ ⟨b, hb⟩ l ↦ ?_ }
  rw [hZ] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [f, vrsp_adj, intermProd_adj, harcs, hne, hne.symm]

end BipartiteIdempotence

end Papers.arxiv_2105_10828
