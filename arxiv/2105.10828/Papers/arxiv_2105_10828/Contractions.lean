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

/-!
# Graph Contractions, Simultaneous Family Contractions, and Sequential Overlap Quotients

This module defines vertex-subset contractions `G / X`, quotient contractions, simultaneous
pairwise-disjoint family contractions `contractFamily`, and iterated sequential contractions
`G /_{i=1}^n X_i` (`contractSeq`) via overlap equivalence classes (`OverlapRel`), together with
their basic adjacency and isomorphism characterizations.

## Main declarations

- `ContractVertex`, `contractMap`, `LabelledDigraph.contract`
- `LabelledDigraph.contractQuotient`
- `FamilyContractVertex`, `familyContractMap`, `LabelledDigraph.contractFamily`
- `OverlapRel`, `overlapSetoid`, `LabelledDigraph.contractSeq`
- `LabelledDigraph.contractSeqNilIso`, `LabelledDigraph.contractSeqSingletonIso`,
  `LabelledDigraph.contractSeqSnocIso`, `LabelledDigraph.contractFamilyIsoContractSeq`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{Terminology_morphisms}`,
  lines 262–270).

## Formalization Notes

None in this foundational module.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Contractions

universe u₁ u₂ v

/-- Vertex type of the contraction `G / X`: vertices outside `X` together with a single new
vertex `contracted` replacing `X`. -/
inductive ContractVertex {V : Type u₁} (X : Set V) : Type u₁
  | keep (v : {v : V // v ∉ X}) : ContractVertex X
  | contracted : ContractVertex X
  deriving DecidableEq

instance {V : Type u₁} (X : Set V) [Fintype {v : V // v ∉ X}] :
    Fintype (ContractVertex X) where
  elems := Finset.cons .contracted ((Finset.univ : Finset {v : V // v ∉ X}).map
    ⟨ContractVertex.keep, fun _ _ h ↦ by cases h; rfl⟩) (by simp)
  complete x := by
    cases x with
    | keep v => exact Finset.mem_cons_of_mem (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    | contracted => exact Finset.mem_cons_self _ _

/-- Canonical projection `V → ContractVertex X` mapping `X` to `contracted` and keeping `V \ X`. -/
noncomputable def contractMap {V : Type u₁} (X : Set V) (v : V) : ContractVertex X := by
  classical exact if hv : v ∈ X then .contracted else .keep ⟨v, hv⟩

lemma contractMap_of_mem {V : Type u₁} {X : Set V} {v : V} (hv : v ∈ X) :
    contractMap X v = .contracted := by
  classical simp [contractMap, hv]

lemma contractMap_of_notMem {V : Type u₁} {X : Set V} {v : V} (hv : v ∉ X) :
    contractMap X v = .keep ⟨v, hv⟩ := by
  classical simp [contractMap, hv]

lemma contractMap_surjective {V : Type u₁} {X : Set V} (hX : X.Nonempty) :
    Surjective (contractMap X) := by
  rintro (⟨v, hv⟩ | _)
  · exact ⟨v, contractMap_of_notMem hv⟩
  · obtain ⟨x, hx⟩ := hX
    exact ⟨x, contractMap_of_mem hx⟩

lemma contractMap_eq_iff {V : Type u₁} {X : Set V} {u v : V} :
    contractMap X u = contractMap X v ↔ u = v ∨ (u ∈ X ∧ v ∈ X) := by
  classical
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · simp [contractMap_of_mem hu, contractMap_of_mem hv, hu, hv]
  · simp only [contractMap_of_mem hu, contractMap_of_notMem hv, reduceCtorEq, false_iff,
      not_or, not_and]
    exact ⟨fun heq ↦ hv (heq ▸ hu), fun _ h ↦ absurd h hv⟩
  · simp only [contractMap_of_notMem hu, contractMap_of_mem hv, reduceCtorEq, false_iff,
      not_or, not_and]
    exact ⟨fun heq ↦ hu (heq ▸ hv), fun h ↦ absurd h hu⟩
  · simp [contractMap_of_notMem hu, contractMap_of_notMem hv, hu]

/-- Contraction `G / X` of a subset `X ⊆ V` into a single vertex `contracted`. -/
def LabelledDigraph.contract {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) : LabelledDigraph (ContractVertex X) L where
  Adj a b l := a ≠ b ∧ ∃ u v : V, contractMap X u = a ∧ contractMap X v = b ∧ G.Adj u v l

@[grind =]
lemma LabelledDigraph.contract_adj {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) (a b : ContractVertex X) (l : L) :
    (G.contract X).Adj a b l ↔
      a ≠ b ∧ ∃ u v : V, contractMap X u = a ∧ contractMap X v = b ∧ G.Adj u v l :=
  Iff.rfl

@[simp]
lemma LabelledDigraph.contract_adj_keep_keep {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) (u v : {w : V // w ∉ X}) (l : L) :
    (G.contract X).Adj (.keep u) (.keep v) l ↔ u ≠ v ∧ G.Adj u.1 v.1 l := by
  constructor
  · rintro ⟨hne, x, y, hx, hy, hxy⟩
    have hx' : x = u.1 := by
      classical
      by_cases h : x ∈ X
      · rw [contractMap_of_mem h] at hx; cases hx
      · rw [contractMap_of_notMem h] at hx; cases hx; rfl
    have hy' : y = v.1 := by
      classical
      by_cases h : y ∈ X
      · rw [contractMap_of_mem h] at hy; cases hy
      · rw [contractMap_of_notMem h] at hy; cases hy; rfl
    exact ⟨fun heq ↦ hne (by cases heq; rfl), hx' ▸ hy' ▸ hxy⟩
  · rintro ⟨huv, h⟩
    exact ⟨fun heq ↦ huv (by cases heq; rfl), u.1, v.1,
      contractMap_of_notMem u.2, contractMap_of_notMem v.2, h⟩

lemma LabelledDigraph.contract_adj_keep_keep_of_isAcyclic {V : Type u₁} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) (X : Set V) (u v : {w : V // w ∉ X})
    (l : L) :
    (G.contract X).Adj (.keep u) (.keep v) l ↔ G.Adj u.1 v.1 l := by
  rw [G.contract_adj_keep_keep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  rw [heq] at h
  exact hacyc v.1 (.single ⟨l, h⟩)

@[simp]
lemma LabelledDigraph.contract_adj_contracted_keep {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) (v : {w : V // w ∉ X}) (l : L) :
    (G.contract X).Adj .contracted (.keep v) l ↔ ∃ u ∈ X, G.Adj u v.1 l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    classical
    have hx' : x ∈ X := by
      by_contra hnx
      rw [contractMap_of_notMem hnx] at hx
      cases hx
    have hy' : y = v.1 := by
      by_cases hyx : y ∈ X
      · rw [contractMap_of_mem hyx] at hy; cases hy
      · rw [contractMap_of_notMem hyx] at hy; cases hy; rfl
    exact ⟨x, hx', hy' ▸ hxy⟩
  · rintro ⟨u, hu, huv⟩
    exact ⟨(by intro h; cases h), u, v.1, contractMap_of_mem hu, contractMap_of_notMem v.2, huv⟩

@[simp]
lemma LabelledDigraph.contract_adj_keep_contracted {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) (u : {w : V // w ∉ X}) (l : L) :
    (G.contract X).Adj (.keep u) .contracted l ↔ ∃ v ∈ X, G.Adj u.1 v l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    classical
    have hx' : x = u.1 := by
      by_cases hxx : x ∈ X
      · rw [contractMap_of_mem hxx] at hx; cases hx
      · rw [contractMap_of_notMem hxx] at hx; cases hx; rfl
    have hy' : y ∈ X := by
      by_contra hny
      rw [contractMap_of_notMem hny] at hy
      cases hy
    exact ⟨y, hy', hx' ▸ hxy⟩
  · rintro ⟨v, hv, huv⟩
    exact ⟨(by intro h; cases h), u.1, v, contractMap_of_notMem u.2, contractMap_of_mem hv, huv⟩

@[simp]
lemma LabelledDigraph.contract_adj_contracted_contracted {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (X : Set V) (l : L) :
    ¬ (G.contract X).Adj .contracted .contracted l :=
  fun h ↦ h.1 rfl

/-- Quotient contraction of `G` along any equivalence relation (setoid) `s` on `V`, deleting
intra-class arcs and keeping inter-class arcs. -/
def LabelledDigraph.contractQuotient {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (s : Setoid V) : LabelledDigraph (Quotient s) L where
  Adj a b l := a ≠ b ∧ ∃ u v : V, Quotient.mk s u = a ∧ Quotient.mk s v = b ∧ G.Adj u v l

@[simp, grind =]
lemma LabelledDigraph.contractQuotient_adj {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (s : Setoid V) (a b : Quotient s) (l : L) :
    (G.contractQuotient s).Adj a b l ↔
      a ≠ b ∧ ∃ u v : V, Quotient.mk s u = a ∧ Quotient.mk s v = b ∧ G.Adj u v l :=
  Iff.rfl

/-- Canonical vertex type for the simultaneous contraction of a pairwise disjoint family of
subsets `X : ι → Set V`. -/
inductive FamilyContractVertex {V : Type u₁} {ι : Type u₂} (X : ι → Set V) :
    Type (max u₁ u₂)
  | contracted (i : ι) : FamilyContractVertex X
  | keep (v : {v : V // ∀ i, v ∉ X i}) : FamilyContractVertex X
  deriving DecidableEq

/-- Projection from `V` to `FamilyContractVertex X`. -/
noncomputable def familyContractMap {V : Type u₁} {ι : Type u₂} (X : ι → Set V) (v : V) :
    FamilyContractVertex X := by
  classical
  exact if h : ∃ i, v ∈ X i then .contracted h.choose else .keep ⟨v, fun i hi ↦ h ⟨i, hi⟩⟩

lemma familyContractMap_of_mem {V : Type u₁} {ι : Type u₂} {X : ι → Set V}
    (hdisj : Pairwise (Disjoint on X)) {i : ι} {v : V} (hv : v ∈ X i) :
    familyContractMap X v = .contracted i := by
  classical
  have h : ∃ j, v ∈ X j := ⟨i, hv⟩
  simp only [familyContractMap, h, ↓reduceDIte]
  congr 1
  by_contra hne
  exact (hdisj hne).le_bot ⟨h.choose_spec, hv⟩

lemma familyContractMap_of_notMem {V : Type u₁} {ι : Type u₂} {X : ι → Set V} {v : V}
    (hv : ∀ i, v ∉ X i) : familyContractMap X v = .keep ⟨v, hv⟩ := by
  classical
  have h : ¬ ∃ i, v ∈ X i := by push Not; exact hv
  simp only [familyContractMap, h, ↓reduceDIte]

lemma familyContractMap_surjective {V : Type u₁} {ι : Type u₂} {X : ι → Set V}
    (hdisj : Pairwise (Disjoint on X)) (hne : ∀ i, (X i).Nonempty) :
    Surjective (familyContractMap X) := by
  rintro (i | ⟨v, hv⟩)
  · obtain ⟨x, hx⟩ := hne i
    exact ⟨x, familyContractMap_of_mem hdisj hx⟩
  · exact ⟨v, familyContractMap_of_notMem hv⟩

lemma familyContractMap_eq_iff {V : Type u₁} {ι : Type u₂} {X : ι → Set V}
    (hdisj : Pairwise (Disjoint on X)) {u v : V} :
    familyContractMap X u = familyContractMap X v ↔ u = v ∨ ∃ i, u ∈ X i ∧ v ∈ X i := by
  classical
  by_cases hu : ∃ i, u ∈ X i <;> by_cases hv : ∃ j, v ∈ X j
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    rw [familyContractMap_of_mem hdisj hi, familyContractMap_of_mem hdisj hj]
    constructor
    · intro heq
      cases heq
      exact Or.inr ⟨i, hi, hj⟩
    · rintro (rfl | ⟨k, hku, hkv⟩)
      · have hij : i = j := by
          by_contra h
          exact (hdisj h).le_bot ⟨hi, hj⟩
        rw [hij]
      · have hik : i = k := by
          by_contra h
          exact (hdisj h).le_bot ⟨hi, hku⟩
        have hjk : j = k := by
          by_contra h
          exact (hdisj h).le_bot ⟨hj, hkv⟩
        rw [hik, hjk]
  · obtain ⟨i, hi⟩ := hu
    push Not at hv
    rw [familyContractMap_of_mem hdisj hi, familyContractMap_of_notMem hv]
    constructor
    · intro heq; cases heq
    · rintro (rfl | ⟨k, -, hkv⟩)
      · exact absurd hi (hv i)
      · exact absurd hkv (hv k)
  · obtain ⟨j, hj⟩ := hv
    push Not at hu
    rw [familyContractMap_of_notMem hu, familyContractMap_of_mem hdisj hj]
    constructor
    · intro heq; cases heq
    · rintro (rfl | ⟨k, hku, -⟩)
      · exact absurd hj (hu j)
      · exact absurd hku (hu k)
  · push Not at hu hv
    rw [familyContractMap_of_notMem hu, familyContractMap_of_notMem hv]
    constructor
    · intro heq
      cases heq
      exact Or.inl rfl
    · rintro (rfl | ⟨k, hku, _⟩)
      · rfl
      · exact absurd hku (hu k)

/-- Simultaneous contraction of a pairwise disjoint family of subsets `X : ι → Set V`. -/
def LabelledDigraph.contractFamily {V : Type u₁} {ι : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (X : ι → Set V) :
    LabelledDigraph (FamilyContractVertex X) L where
  Adj a b l := a ≠ b ∧ ∃ u v : V,
    familyContractMap X u = a ∧ familyContractMap X v = b ∧ G.Adj u v l

@[simp, grind =]
lemma LabelledDigraph.contractFamily_adj {V : Type u₁} {ι : Type u₂} {L : Type v}
    (G : LabelledDigraph V L) (X : ι → Set V) (a b : FamilyContractVertex X) (l : L) :
    (G.contractFamily X).Adj a b l ↔
      a ≠ b ∧ ∃ u v : V,
        familyContractMap X u = a ∧ familyContractMap X v = b ∧ G.Adj u v l :=
  Iff.rfl

/-- Equivalence relation generated by contracting subsets in `Xs : List (Set V)` sequentially:
two vertices are equivalent iff they are connected by a chain of overlapping subsets in `Xs`. -/
def OverlapRel {V : Type u₁} (Xs : List (Set V)) : V → V → Prop :=
  Relation.EqvGen (fun u v ↦ ∃ X ∈ Xs, u ∈ X ∧ v ∈ X)

/-- Setoid induced by `OverlapRel Xs`. -/
def overlapSetoid {V : Type u₁} (Xs : List (Set V)) : Setoid V where
  r := OverlapRel Xs
  iseqv := EqvGen.is_equivalence _

/-- Iterated contraction `G /_{i=1}^n X_i` along `Xs : List (Set V)`. -/
def LabelledDigraph.contractSeq {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (Xs : List (Set V)) :
    LabelledDigraph (Quotient (overlapSetoid Xs)) L :=
  G.contractQuotient (overlapSetoid Xs)

@[simp, grind =]
lemma LabelledDigraph.contractSeq_adj {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (Xs : List (Set V))
    (a b : Quotient (overlapSetoid Xs)) (l : L) :
    (G.contractSeq Xs).Adj a b l ↔
      a ≠ b ∧ ∃ u v : V,
        Quotient.mk (overlapSetoid Xs) u = a ∧
          Quotient.mk (overlapSetoid Xs) v = b ∧ G.Adj u v l :=
  Iff.rfl

private lemma overlapRel_mono {V : Type u₁} {Xs Ys : List (Set V)}
    (hsub : ∀ X ∈ Xs, X ∈ Ys) {u v : V} (h : OverlapRel Xs u v) : OverlapRel Ys u v := by
  induction h with
  | rel _ _ hr => obtain ⟨X, hX, hu, hv⟩ := hr; exact EqvGen.rel _ _ ⟨X, hsub X hX, hu, hv⟩
  | refl _ => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂

lemma overlapRel_nil_iff {V : Type u₁} {u v : V} : OverlapRel ([] : List (Set V)) u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | rel _ _ hr => obtain ⟨X, hX, -⟩ := hr; simp at hX
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl; exact EqvGen.refl _

lemma overlapRel_snoc_iff {V : Type u₁} (Xs : List (Set V)) (Y : Set V) (u v : V) :
    OverlapRel (Xs ++ [Y]) u v ↔
      OverlapRel Xs u v ∨
        ((∃ u' ∈ Y, OverlapRel Xs u' u) ∧ (∃ v' ∈ Y, OverlapRel Xs v' v)) := by
  let R : V → V → Prop := fun a b ↦
    OverlapRel Xs a b ∨ ((∃ a' ∈ Y, OverlapRel Xs a' a) ∧ (∃ b' ∈ Y, OverlapRel Xs b' b))
  have hR_refl : ∀ a, R a a := fun a ↦ Or.inl (EqvGen.refl a)
  have hR_symm : ∀ a b, R a b → R b a := by
    rintro a b (hab | ⟨ha, hb⟩)
    · exact Or.inl (EqvGen.symm _ _ hab)
    · exact Or.inr ⟨hb, ha⟩
  have hR_trans : ∀ a b c, R a b → R b c → R a c := by
    rintro a b c (hab | ⟨ha, hb⟩) (hbc | ⟨hb', hc⟩)
    · exact Or.inl (EqvGen.trans _ _ _ hab hbc)
    · obtain ⟨a', ha', haa'⟩ := hb'
      exact Or.inr ⟨⟨a', ha', EqvGen.trans _ _ _ haa' (EqvGen.symm _ _ hab)⟩, hc⟩
    · obtain ⟨c', hc', hbc'⟩ := hb
      exact Or.inr ⟨ha, ⟨c', hc', EqvGen.trans _ _ _ hbc' hbc⟩⟩
    · exact Or.inr ⟨ha, hc⟩
  constructor
  · intro h
    induction h with
    | rel a b hr =>
      obtain ⟨X, hX, ha, hb⟩ := hr
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with hX | rfl
      · exact Or.inl (EqvGen.rel _ _ ⟨X, hX, ha, hb⟩)
      · exact Or.inr ⟨⟨a, ha, EqvGen.refl a⟩, ⟨b, hb, EqvGen.refl b⟩⟩
    | refl a => exact hR_refl a
    | symm a b _ ih => exact hR_symm a b ih
    | trans a b c _ _ ih₁ ih₂ => exact hR_trans a b c ih₁ ih₂
  · rintro (h | ⟨⟨u', hu', huu'⟩, ⟨v', hv', hvv'⟩⟩)
    · exact overlapRel_mono (Ys := Xs ++ [Y]) (fun X hX ↦ List.mem_append_left [Y] hX) h
    · have h1 := overlapRel_mono (Ys := Xs ++ [Y]) (fun X hX ↦ List.mem_append_left [Y] hX) huu'
      have h2 : OverlapRel (Xs ++ [Y]) u' v' := EqvGen.rel _ _ ⟨Y, by simp, hu', hv'⟩
      have h3 := overlapRel_mono (Ys := Xs ++ [Y]) (fun X hX ↦ List.mem_append_left [Y] hX) hvv'
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ h1) (EqvGen.trans _ _ _ h2 h3)

/-- `G.contractSeq []` is canonically isomorphic to `G` (when `G` is loopless/acyclic). -/
def LabelledDigraph.contractSeqNilIso {V : Type u₁} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) :
    Iso (G.contractSeq []) G where
  toEquiv :=
    { toFun := Quotient.lift id fun _ _ h ↦ overlapRel_nil_iff.mp h
      invFun := Quotient.mk (overlapSetoid [])
      left_inv q := by obtain ⟨v, rfl⟩ := Quotient.exists_rep q; rfl
      right_inv _ := rfl }
  map_adj_iff a b l := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    simp only [contractSeq_adj]
    change G.Adj u v l ↔ _
    constructor
    · intro h
      refine ⟨fun heq ↦ ?_, u, v, rfl, rfl, h⟩
      have huv : u = v := overlapRel_nil_iff.mp (Quotient.eq.mp heq)
      rw [huv] at h
      exact hacyc v (.single ⟨l, h⟩)
    · rintro ⟨_, x, y, hx, hy, hxy⟩
      have hux : x = u := overlapRel_nil_iff.mp (Quotient.eq.mp hx)
      have hvy : y = v := overlapRel_nil_iff.mp (Quotient.eq.mp hy)
      subst hux; subst hvy; exact hxy

/-- Contracting a single nonempty subset `[X]` agrees with `G.contract X`. -/
noncomputable def LabelledDigraph.contractSeqSingletonIso {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) {X : Set V} (hX : X.Nonempty) :
    Iso (G.contractSeq [X]) (G.contract X) := by
  classical
  have hrel : ∀ u v : V, OverlapRel [X] u v ↔ contractMap X u = contractMap X v := by
    intro u v
    rw [contractMap_eq_iff, OverlapRel]
    constructor
    · intro h
      induction h with
      | rel _ _ hr =>
        obtain ⟨Z, hZ, hu, hv⟩ := hr
        simp only [List.mem_singleton] at hZ
        subst hZ
        exact Or.inr ⟨hu, hv⟩
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih =>
        rcases ih with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨h3, h4⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h4⟩
    · rintro (rfl | ⟨hu, hv⟩)
      · exact EqvGen.refl _
      · exact EqvGen.rel _ _ ⟨X, by simp, hu, hv⟩
  let f : Quotient (overlapSetoid [X]) → ContractVertex X :=
    Quotient.lift (contractMap X) fun u v h ↦ (hrel u v).mp h
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      obtain ⟨v, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hrel u v).mpr hab)
    · intro c
      obtain ⟨u, rfl⟩ := contractMap_surjective hX c
      exact ⟨Quotient.mk _ u, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun a b l ↦ by
        obtain ⟨u, rfl⟩ := Quotient.exists_rep a
        obtain ⟨v, rfl⟩ := Quotient.exists_rep b
        simp only [Equiv.ofBijective_apply, contract_adj, contractSeq_adj]
        constructor
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne (congrArg f heq), x, y,
            Quotient.sound ((hrel x u).mpr hx), Quotient.sound ((hrel y v).mpr hy), hxy⟩
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne (Quotient.sound ((hrel u v).mpr heq)), x, y,
            congrArg f hx, congrArg f hy, hxy⟩ }

/-- Appending a nonempty subset `Y` to `Xs` agrees with contracting the image of `Y` in
`G.contractSeq Xs`. -/
noncomputable def LabelledDigraph.contractSeqSnocIso {V : Type u₁} {L : Type v}
    (G : LabelledDigraph V L) (Xs : List (Set V)) {Y : Set V} (hY : Y.Nonempty) :
    Iso (G.contractSeq (Xs ++ [Y]))
      ((G.contractSeq Xs).contract (Quotient.mk (overlapSetoid Xs) '' Y)) := by
  classical
  let s₁ := overlapSetoid Xs
  let s₂ := overlapSetoid (Xs ++ [Y])
  let imgY : Set (Quotient s₁) := Quotient.mk s₁ '' Y
  let g : V → ContractVertex imgY := contractMap imgY ∘ Quotient.mk s₁
  have hg_iff : ∀ u v : V, g u = g v ↔ OverlapRel (Xs ++ [Y]) u v := by
    intro u v
    dsimp [g]
    rw [contractMap_eq_iff, overlapRel_snoc_iff]
    constructor
    · rintro (heq | ⟨⟨u', hu', heq1⟩, ⟨v', hv', heq2⟩⟩)
      · exact Or.inl (Quotient.eq.mp heq)
      · exact Or.inr ⟨⟨u', hu', Quotient.eq.mp heq1⟩, ⟨v', hv', Quotient.eq.mp heq2⟩⟩
    · rintro (h | ⟨⟨u', hu', h1⟩, ⟨v', hv', h2⟩⟩)
      · exact Or.inl (Quotient.sound h)
      · exact Or.inr ⟨⟨u', hu', Quotient.sound h1⟩, ⟨v', hv', Quotient.sound h2⟩⟩
  let f : Quotient s₂ → ContractVertex imgY :=
    Quotient.lift g fun u v h ↦ (hg_iff u v).mpr h
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      obtain ⟨v, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hg_iff u v).mp hab)
    · intro c
      have himgY : imgY.Nonempty := hY.image _
      obtain ⟨q, rfl⟩ := contractMap_surjective himgY c
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk s₂ u, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective f hf_bij
      map_adj_iff := fun a b l ↦ by
        obtain ⟨u, rfl⟩ := Quotient.exists_rep a
        obtain ⟨v, rfl⟩ := Quotient.exists_rep b
        simp only [Equiv.ofBijective_apply, contract_adj, contractSeq_adj]
        constructor
        · rintro ⟨hne, q₁, q₂, hq₁, hq₂, hne', x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne (congrArg f heq), x, y, ?_, ?_, hxy⟩
          · have h1 : g x = g u := by
              calc
                g x = contractMap imgY q₁ := congrArg (contractMap imgY) hx
                _ = f (Quotient.mk s₂ u) := hq₁
                _ = g u := rfl
            exact Quotient.sound ((hg_iff x u).mp h1)
          · have h2 : g y = g v := by
              calc
                g y = contractMap imgY q₂ := congrArg (contractMap imgY) hy
                _ = f (Quotient.mk s₂ v) := hq₂
                _ = g v := rfl
            exact Quotient.sound ((hg_iff y v).mp h2)
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          have hne_q : Quotient.mk s₁ x ≠ Quotient.mk s₁ y := fun heq ↦
            hne (Quotient.sound ((hg_iff u v).mp (by
              have hx' : g x = g u := congrArg f hx
              have hy' : g y = g v := congrArg f hy
              rw [← hx', ← hy']
              exact congrArg (contractMap imgY) heq)))
          exact ⟨fun heq ↦ hne (Quotient.sound ((hg_iff u v).mp heq)),
            Quotient.mk s₁ x, Quotient.mk s₁ y,
            congrArg f hx, congrArg f hy, hne_q, x, y, rfl, rfl, hxy⟩ }

/-- Simultaneous contraction of a pairwise disjoint nonempty family `X : Fin n → Set V` is
isomorphic to sequential contraction `G.contractSeq (List.ofFn X)`. -/
noncomputable def LabelledDigraph.contractFamilyIsoContractSeq {V : Type u₁} {L : Type v} {n : ℕ}
    (G : LabelledDigraph V L) {X : Fin n → Set V}
    (hdisj : Pairwise (Disjoint on X)) (hne : ∀ i, (X i).Nonempty) :
    Iso (G.contractFamily X) (G.contractSeq (List.ofFn X)) := by
  classical
  have hrel : ∀ u v : V, OverlapRel (List.ofFn X) u v ↔
      familyContractMap X u = familyContractMap X v := by
    intro u v
    rw [familyContractMap_eq_iff hdisj, OverlapRel]
    constructor
    · intro h
      induction h with
      | rel _ _ hr =>
        obtain ⟨S, hS, hu, hv⟩ := hr
        rw [List.mem_ofFn] at hS
        obtain ⟨i, rfl⟩ := hS
        exact Or.inr ⟨i, hu, hv⟩
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih =>
        rcases ih with rfl | ⟨i, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, h2, h1⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨i, h1, h2⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨j, h3, h4⟩
          · exact Or.inr ⟨i, h1, h2⟩
          · have hij : i = j := by
              by_contra hne_ij
              exact (hdisj hne_ij).le_bot ⟨h2, h3⟩
            exact Or.inr ⟨i, h1, hij ▸ h4⟩
    · rintro (rfl | ⟨i, hu, hv⟩)
      · exact EqvGen.refl _
      · exact EqvGen.rel _ _ ⟨X i, List.mem_ofFn.mpr ⟨i, rfl⟩, hu, hv⟩
  let f : Quotient (overlapSetoid (List.ofFn X)) → FamilyContractVertex X :=
    Quotient.lift (familyContractMap X) fun u v h ↦ (hrel u v).mp h
  have hf_bij : Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      obtain ⟨v, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((hrel u v).mpr hab)
    · intro c
      obtain ⟨u, rfl⟩ := familyContractMap_surjective hdisj hne c
      exact ⟨Quotient.mk _ u, rfl⟩
  exact
    { toEquiv := (Equiv.ofBijective f hf_bij).symm
      map_adj_iff := fun a b l ↦ by
        obtain ⟨u, rfl⟩ := familyContractMap_surjective hdisj hne a
        obtain ⟨v, rfl⟩ := familyContractMap_surjective hdisj hne b
        have heq_u : (Equiv.ofBijective f hf_bij).symm (familyContractMap X u) =
            Quotient.mk (overlapSetoid (List.ofFn X)) u :=
          (Equiv.ofBijective f hf_bij).symm_apply_eq.mpr rfl
        have heq_v : (Equiv.ofBijective f hf_bij).symm (familyContractMap X v) =
            Quotient.mk (overlapSetoid (List.ofFn X)) v :=
          (Equiv.ofBijective f hf_bij).symm_apply_eq.mpr rfl
        rw [heq_u, heq_v]
        simp only [contractSeq_adj, contractFamily_adj]
        constructor
        · rintro ⟨hne', x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne' (Quotient.sound ((hrel u v).mpr heq)),
            x, y, (hrel x u).mp (Quotient.eq.mp hx), (hrel y v).mp (Quotient.eq.mp hy), hxy⟩
        · rintro ⟨hne', x, y, hx, hy, hxy⟩
          refine ⟨fun heq ↦ hne' ((hrel u v).mp (Quotient.eq.mp heq)), x, y,
            Quotient.sound ((hrel x u).mpr hx), Quotient.sound ((hrel y v).mpr hy), hxy⟩ }

end Contractions

end Papers.arxiv_2105_10828
