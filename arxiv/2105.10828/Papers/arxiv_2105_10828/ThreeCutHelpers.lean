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

public import Papers.arxiv_2105_10828.CutDecompositions

/-!
# Helpers for the Second (Three-Part Cut) VRSP Decomposition Theorem

This module provides the cut-synchronising predicate `OnlyThreeCutSynchronising` and the
structural lemmas (partition membership, simultaneous family contraction isomorphism, acyclicity
of `G / Y` and `G / X₁ / X₂`, and adjacency correspondence in `G / Y ⊠ G.contractFamily ![X₁, X₂]`)
used by `ThreeCutDecompositions.lean` to prove Theorem 2 under `vrspIn` and
`vrsp`.

## Main declarations

- `OnlyThreeCutSynchronising`

## Source correspondence

- `threenewgraphdecomposition.tex` (`\label{theorem_2}`,
  lines 287–293).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for the `vrspIn` vs `vrsp` sink-vertex
counterexample to
Theorem 2 under full `vrsp`.
-/

@[expose] public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Theorem2Helpers

universe u v

/-- Cut-synchronising condition of Theorem 2: no intra-`X₁` or intra-`X₂`
arc shares a label with `G / X₁ / X₂`, and no intra-`Y` arc shares a label with `G / Y`. -/
def OnlyThreeCutSynchronising {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) (X₁ Y X₂ : Set V) : Prop :=
  (∀ u ∈ X₁, ∀ v ∈ X₁, ∀ l, G.Adj u v l → l ∉ (G.contractSeq [X₁, X₂]).labels) ∧
  (∀ u ∈ X₂, ∀ v ∈ X₂, ∀ l, G.Adj u v l → l ∉ (G.contractSeq [X₁, X₂]).labels) ∧
  (∀ u ∈ Y, ∀ v ∈ Y, ∀ l, G.Adj u v l → l ∉ (G.contract Y).labels)

lemma mem_three_parts {V : Type u} {X₁ Y X₂ : Set V}
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) (v : V) : v ∈ X₁ ∨ v ∈ Y ∨ v ∈ X₂ := by
  have hv : v ∈ (X₁ ∪ Y) ∪ X₂ := huniv ▸ Set.mem_univ v
  rcases hv with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma pair_disjoint {V : Type u} {X₁ X₂ : Set V} (h12 : Disjoint X₁ X₂) :
    Pairwise (Disjoint on (![X₁, X₂] : Fin 2 → Set V)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h12
  · exact h12.symm
  · exact absurd rfl hij

lemma notMem_pair_of_mem_Y {V : Type u} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) {w : V} (hw : w ∈ Y) (i : Fin 2) :
    w ∉ (![X₁, X₂] : Fin 2 → Set V) i := by
  fin_cases i
  · exact h1Y.notMem_of_mem_right hw
  · exact hYX2.notMem_of_mem_left hw

/-- Canonical isomorphism between simultaneous contraction of `![X₁, X₂]` and sequential
contraction along `[X₁, X₂]`. -/
noncomputable def twoSeqIso {V : Type u} {L : Type v}
    (G : LabelledDigraph V L) {X₁ X₂ : Set V} (h12 : Disjoint X₁ X₂)
    (hX1 : X₁.Nonempty) (hX2 : X₂.Nonempty) :
    Iso (G.contractFamily ![X₁, X₂]) (G.contractSeq [X₁, X₂]) := by
  have hneF : ∀ i : Fin 2, (![X₁, X₂] : Fin 2 → Set V) i |>.Nonempty := by
    intro i; fin_cases i <;> assumption
  have hiso := G.contractFamilyIsoContractSeq (pair_disjoint h12) hneF
  have heq : List.ofFn (![X₁, X₂] : Fin 2 → Set V) = [X₁, X₂] := by simp [List.ofFn_succ]
  rwa [heq] at hiso

lemma fam_mem_keep_iff {V : Type u} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) (x : V)
    (a : {w : V // ∀ i : Fin 2, w ∉ (![X₁, X₂] : Fin 2 → Set V) i}) :
    familyContractMap ![X₁, X₂] x = .keep a → x = a.1 := by
  intro hx
  rcases mem_three_parts huniv x with h | h | h
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) h] at hx; cases hx
  · rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 h)] at hx; cases hx; rfl
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 1) h] at hx; cases hx

lemma fam_mem_contracted_0_iff {V : Type u} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) {x : V} :
    familyContractMap ![X₁, X₂] x = .contracted 0 → x ∈ X₁ := by
  intro hx
  rcases mem_three_parts huniv x with h | h | h
  · exact h
  · rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 h)] at hx; cases hx
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 1) h] at hx; cases hx

lemma fam_mem_contracted_1_iff {V : Type u} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) {x : V} :
    familyContractMap ![X₁, X₂] x = .contracted 1 → x ∈ X₂ := by
  intro hx
  rcases mem_three_parts huniv x with h | h | h
  · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) h] at hx; cases hx
  · rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 h)] at hx; cases hx
  · exact h

private lemma fam_adj_0_keep {V : Type u} {L : Type v} {G : LabelledDigraph V L} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (b : {w : V // ∀ i, w ∉ (![X₁, X₂] : Fin 2 → Set V) i}) (l : L) :
    (G.contractFamily ![X₁, X₂]).Adj (.contracted 0) (.keep b) l ↔ ∃ x ∈ X₁, G.Adj x b.1 l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    exact ⟨x, fam_mem_contracted_0_iff h1Y hYX2 h12 huniv hx,
      (fam_mem_keep_iff h1Y hYX2 h12 huniv y b hy) ▸ hxy⟩
  · rintro ⟨x, hx, hxb⟩
    exact ⟨(by intro h; cases h), x, b.1,
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx,
      familyContractMap_of_notMem b.2, hxb⟩

private lemma fam_adj_keep_1 {V : Type u} {L : Type v} {G : LabelledDigraph V L} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (a : {w : V // ∀ i, w ∉ (![X₁, X₂] : Fin 2 → Set V) i}) (l : L) :
    (G.contractFamily ![X₁, X₂]).Adj (.keep a) (.contracted 1) l ↔ ∃ y ∈ X₂, G.Adj a.1 y l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    exact ⟨y, fam_mem_contracted_1_iff h1Y hYX2 h12 huniv hy,
      (fam_mem_keep_iff h1Y hYX2 h12 huniv x a hx) ▸ hxy⟩
  · rintro ⟨y, hy, hay⟩
    exact ⟨(by intro h; cases h), a.1, y,
      familyContractMap_of_notMem a.2,
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hy, hay⟩

private lemma fam_adj_0_1 {V : Type u} {L : Type v} {G : LabelledDigraph V L} {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ) (l : L) :
    (G.contractFamily ![X₁, X₂]).Adj (.contracted 0) (.contracted 1) l ↔
      ∃ x ∈ X₁, ∃ y ∈ X₂, G.Adj x y l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    exact ⟨x, fam_mem_contracted_0_iff h1Y hYX2 h12 huniv hx,
      y, fam_mem_contracted_1_iff h1Y hYX2 h12 huniv hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨(by intro h; cases h), x, y,
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hx,
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hy, hxy⟩

private lemma fam_adj_keep_keep {V : Type u} {L : Type v} {G : LabelledDigraph V L}
    (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (a b : {w : V // ∀ i, w ∉ (![X₁, X₂] : Fin 2 → Set V) i}) (l : L) :
    (G.contractFamily ![X₁, X₂]).Adj (.keep a) (.keep b) l ↔ G.Adj a.1 b.1 l := by
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    exact (fam_mem_keep_iff h1Y hYX2 h12 huniv x a hx) ▸
      (fam_mem_keep_iff h1Y hYX2 h12 huniv y b hy) ▸ hxy
  · intro hab
    refine ⟨fun heq ↦ ?_, a.1, b.1,
      familyContractMap_of_notMem a.2, familyContractMap_of_notMem b.2, hab⟩
    cases heq
    exact hacyc a.1 (.single ⟨l, hab⟩)

lemma contract_isAcyclic_three {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂)
    (hX1ne : X₁.Nonempty) (hX2ne : X₂.Nonempty) :
    (G.contract Y).IsAcyclic ∧ (G.contractSeq [X₁, X₂]).IsAcyclic := by
  classical
  have hY_acyc : (G.contract Y).IsAcyclic := by
    let tier : ContractVertex Y → ℕ := fun a ↦ match a with
      | .contracted => 1
      | .keep v => if v.1 ∈ X₁ then 0 else 2
    have hstep : ∀ a b l, (G.contract Y).Adj a b l →
        tier a ≤ tier b ∧ (tier a = tier b →
          ∃ u v : {w : V // w ∉ Y}, a = .keep u ∧ b = .keep v ∧ G.Adj u.1 v.1 l) := by
      rintro a b l ⟨hne, u, v, rfl, rfl, huv⟩
      rcases mem_three_parts huniv u with hu | hu | hu <;>
        rcases mem_three_parts huniv v with hv | hv | hv
      · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
          contractMap_of_notMem (h1Y.notMem_of_mem_left hv)]
        refine ⟨by simp [tier, hu, hv], fun _ ↦ ⟨_, _, rfl, rfl, huv⟩⟩
      · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu), contractMap_of_mem hv]
        exact ⟨by simp [tier, hu], fun h ↦ by simp [tier, hu] at h⟩
      · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
          contractMap_of_notMem (hYX2.notMem_of_mem_right hv)]
        exact ⟨by simp [tier, hu, h12.notMem_of_mem_right hv],
          fun h ↦ by simp [tier, hu, h12.notMem_of_mem_right hv] at h⟩
      · exact absurd huv (hfwd1Y u hu v hv l)
      · rw [contractMap_of_mem hu, contractMap_of_mem hv] at hne
        exact absurd rfl hne
      · rw [contractMap_of_mem hu, contractMap_of_notMem (hYX2.notMem_of_mem_right hv)]
        exact ⟨by simp [tier, h12.notMem_of_mem_right hv],
          fun h ↦ by simp [tier, h12.notMem_of_mem_right hv] at h⟩
      · exact absurd huv (hfwd12 u hu v hv l)
      · exact absurd huv (hfwdYX2 u hu v hv l)
      · rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu),
          contractMap_of_notMem (hYX2.notMem_of_mem_right hv)]
        refine ⟨by simp [tier, h12.notMem_of_mem_right hu, h12.notMem_of_mem_right hv],
          fun _ ↦ ⟨_, _, rfl, rfl, huv⟩⟩
    have hpath : ∀ {a b : ContractVertex Y},
        TransGen (G.contract Y).toDigraph.Adj a b →
        tier a ≤ tier b ∧ (tier a = tier b → ∃ u v : {w : V // w ∉ Y},
          a = .keep u ∧ b = .keep v ∧ TransGen G.toDigraph.Adj u.1 v.1) := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨l, hl⟩ := h
        obtain ⟨hle, heq⟩ := hstep _ _ l hl
        refine ⟨hle, fun hti ↦ ?_⟩
        obtain ⟨u, v, rfl, rfl, huv⟩ := heq hti
        exact ⟨u, v, rfl, rfl, .single ⟨l, huv⟩⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hl⟩ := hbc
        obtain ⟨hle2, heq2⟩ := hstep _ _ l hl
        refine ⟨ih.1.trans hle2, fun hti ↦ ?_⟩
        have h1 : tier a = tier b := by omega
        have h2 : tier b = tier c := by omega
        obtain ⟨u, v, rfl, rfl, huv⟩ := ih.2 h1
        obtain ⟨v', w, hv', rfl, hvw⟩ := heq2 h2
        cases hv'
        exact ⟨u, w, rfl, rfl, huv.tail ⟨l, hvw⟩⟩
    intro a ha
    obtain ⟨_, heq⟩ := hpath ha
    obtain ⟨u, v, hu, hv, huv⟩ := heq rfl
    rw [hu] at hv
    cases hv
    exact hacyc u.1 huv
  have hfam_acyc : (G.contractFamily ![X₁, X₂]).IsAcyclic := by
    let tier : FamilyContractVertex ![X₁, X₂] → ℕ := fun a ↦ match a with
      | .contracted 0 => 0
      | .keep _ => 1
      | .contracted 1 => 2
    have hstep : ∀ a b l, (G.contractFamily ![X₁, X₂]).Adj a b l →
        tier a ≤ tier b ∧ (tier a = tier b →
          ∃ u v : {w : V // ∀ i, w ∉ (![X₁, X₂] : Fin 2 → Set V) i},
            a = .keep u ∧ b = .keep v ∧ G.Adj u.1 v.1 l) := by
      rintro a b l ⟨hne, u, v, rfl, rfl, huv⟩
      rcases mem_three_parts huniv u with hu | hu | hu <;>
        rcases mem_three_parts huniv v with hv | hv | hv
      · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
          familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv] at hne
        exact absurd rfl hne
      · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
        simp [tier]
      · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
        simp [tier]
      · exact absurd huv (hfwd1Y u hu v hv l)
      · rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
          familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
        exact ⟨le_rfl, fun _ ↦ ⟨_, _, rfl, rfl, huv⟩⟩
      · rw [familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
        simp [tier]
      · exact absurd huv (hfwd12 u hu v hv l)
      · exact absurd huv (hfwdYX2 u hu v hv l)
      · rw [familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu,
          familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv] at hne
        exact absurd rfl hne
    have hpath : ∀ {a b : FamilyContractVertex ![X₁, X₂]},
        TransGen (G.contractFamily ![X₁, X₂]).toDigraph.Adj a b →
        tier a ≤ tier b ∧ (tier a = tier b →
          ∃ u v : {w : V // ∀ i, w ∉ (![X₁, X₂] : Fin 2 → Set V) i},
            a = .keep u ∧ b = .keep v ∧ TransGen G.toDigraph.Adj u.1 v.1) := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨l, hl⟩ := h
        obtain ⟨hle, heq⟩ := hstep _ _ l hl
        refine ⟨hle, fun hti ↦ ?_⟩
        obtain ⟨u, v, rfl, rfl, huv⟩ := heq hti
        exact ⟨u, v, rfl, rfl, .single ⟨l, huv⟩⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hl⟩ := hbc
        obtain ⟨hle2, heq2⟩ := hstep _ _ l hl
        refine ⟨ih.1.trans hle2, fun hti ↦ ?_⟩
        have h1 : tier a = tier b := by omega
        have h2 : tier b = tier c := by omega
        obtain ⟨u, v, rfl, rfl, huv⟩ := ih.2 h1
        obtain ⟨v', w, hv', rfl, hvw⟩ := heq2 h2
        cases hv'
        exact ⟨u, w, rfl, rfl, huv.tail ⟨l, hvw⟩⟩
    intro a ha
    obtain ⟨_, heq⟩ := hpath ha
    obtain ⟨u, v, hu, hv, huv⟩ := heq rfl
    rw [hu] at hv
    cases hv
    exact hacyc u.1 huv
  exact ⟨hY_acyc, (twoSeqIso G h12 hX1ne hX2ne).isAcyclic_iff.mp hfam_acyc⟩

lemma theorem_2_family_adj_iff {V : Type u} {L : Type v}
    {G : LabelledDigraph V L} (hacyc : G.IsAcyclic) {X₁ Y X₂ : Set V}
    (h1Y : Disjoint X₁ Y) (hYX2 : Disjoint Y X₂) (h12 : Disjoint X₁ X₂)
    (huniv : X₁ ∪ Y ∪ X₂ = Set.univ)
    (hcomp1Y : IsCompleteBipartiteCut G X₁ Y) (hcompYX2 : IsCompleteBipartiteCut G Y X₂)
    (hsync : OnlyThreeCutSynchronising G X₁ Y X₂)
    (hfwd1Y : G.HasNoBackwardArcs X₁ Y) (hfwdYX2 : G.HasNoBackwardArcs Y X₂)
    (hfwd12 : G.HasNoBackwardArcs X₁ X₂)
    (hX1ne : X₁.Nonempty) (hX2ne : X₂.Nonempty)
    (u v : V) (l : L) :
    (intermProd (G.contract Y) (G.contractFamily ![X₁, X₂])).Adj
        (contractMap Y u, familyContractMap ![X₁, X₂] u)
        (contractMap Y v, familyContractMap ![X₁, X₂] v) l ↔
      G.Adj u v l := by
  have hlbl_eq : (G.contractFamily ![X₁, X₂]).labels = (G.contractSeq [X₁, X₂]).labels :=
    (twoSeqIso G h12 hX1ne hX2ne).symm.labels_eq
  have hrect1Y := (isCompleteBipartiteCut_iff_rect h1Y hfwd1Y).mp hcomp1Y
  have hrectYX2 := (isCompleteBipartiteCut_iff_rect hYX2 hfwdYX2).mp hcompYX2
  have hfam_no_loop : ∀ i : Fin 2,
      ¬ (G.contractFamily ![X₁, X₂]).Adj (.contracted i) (.contracted i) l := fun _ h ↦ h.1 rfl
  rcases mem_three_parts huniv u with hu | hu | hu <;>
    rcases mem_three_parts huniv v with hv | hv | hv
  · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
      contractMap_of_notMem (h1Y.notMem_of_mem_left hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv]
    simp only [intermProd_adj, hfam_no_loop, false_and, and_false, or_false, and_true,
      G.contract_adj_keep_keep_of_isAcyclic hacyc, hlbl_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsync.1 u hu v hv l h⟩⟩
  · rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu), contractMap_of_mem hv,
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_keep_contracted, fam_adj_0_keep h1Y hYX2 h12 huniv]
    constructor
    · rintro ⟨⟨y', hy', huy'⟩, ⟨x', hx', hx'v⟩⟩
      exact hrect1Y u x' y' v l hu hx' hy' hv huy' hx'v
    · intro huv
      exact ⟨⟨v, hv, huv⟩, ⟨u, hu, huv⟩⟩
  · have hne : (ContractVertex.keep ⟨u, h1Y.notMem_of_mem_left hu⟩ : ContractVertex Y) ≠
        ContractVertex.keep ⟨v, hYX2.notMem_of_mem_right hv⟩ := by
      intro heq; cases heq; exact h12.le_bot ⟨hu, hv⟩
    rw [contractMap_of_notMem (h1Y.notMem_of_mem_left hu),
      contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hu,
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
    simp only [intermProd_adj, hne, false_and, false_or,
      G.contract_adj_keep_keep_of_isAcyclic hacyc, fam_adj_0_1 h1Y hYX2 h12 huniv]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro huv; exact Or.inr ⟨huv, u, hu, v, hv, huv⟩
  · rw [contractMap_of_mem hu, contractMap_of_notMem (h1Y.notMem_of_mem_left hv),
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_contracted_keep]
    constructor
    · rintro ⟨⟨y', hy', hy'v⟩, _⟩
      exact absurd hy'v (hfwd1Y y' hy' v hv l)
    · intro huv
      exact absurd huv (hfwd1Y u hu v hv l)
  · rw [contractMap_of_mem hu, contractMap_of_mem hv,
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
    simp only [intermProd_adj, LabelledDigraph.contract_adj_contracted_contracted,
      false_and, false_or, or_false, true_and, fam_adj_keep_keep hacyc h1Y hYX2 h12 huniv]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsync.2.2 u hu v hv l h⟩⟩
  · rw [contractMap_of_mem hu, contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hu),
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_contracted_keep, fam_adj_keep_1 h1Y hYX2 h12 huniv]
    constructor
    · rintro ⟨⟨y', hy', hy'v⟩, ⟨x', hx', hux'⟩⟩
      exact hrectYX2 u y' x' v l hu hy' hx' hv hux' hy'v
    · intro huv
      exact ⟨⟨u, hu, huv⟩, ⟨v, hv, huv⟩⟩
  · have hne : (ContractVertex.keep ⟨u, hYX2.notMem_of_mem_right hu⟩ : ContractVertex Y) ≠
        ContractVertex.keep ⟨v, h1Y.notMem_of_mem_left hv⟩ := by
      intro heq; cases heq; exact h12.le_bot ⟨hv, hu⟩
    rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu),
      contractMap_of_notMem (h1Y.notMem_of_mem_left hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu,
      familyContractMap_of_mem (pair_disjoint h12) (i := 0) hv]
    simp only [intermProd_adj, hne, false_and, false_or,
      G.contract_adj_keep_keep_of_isAcyclic hacyc]
    constructor
    · rintro (⟨huv, -⟩ | ⟨huv, -⟩)
      · exact absurd huv (hfwd12 u hu v hv l)
      · exact absurd huv (hfwd12 u hu v hv l)
    · intro huv
      exact absurd huv (hfwd12 u hu v hv l)
  · rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu), contractMap_of_mem hv,
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu,
      familyContractMap_of_notMem (notMem_pair_of_mem_Y h1Y hYX2 hv)]
    simp only [intermProd_adj, reduceCtorEq, and_false, false_and, false_or,
      LabelledDigraph.contract_adj_keep_contracted]
    constructor
    · rintro ⟨⟨y', hy', huy'⟩, _⟩
      exact absurd huy' (hfwdYX2 u hu y' hy' l)
    · intro huv
      exact absurd huv (hfwdYX2 u hu v hv l)
  · rw [contractMap_of_notMem (hYX2.notMem_of_mem_right hu),
      contractMap_of_notMem (hYX2.notMem_of_mem_right hv),
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hu,
      familyContractMap_of_mem (pair_disjoint h12) (i := 1) hv]
    simp only [intermProd_adj, hfam_no_loop, false_and, and_false, or_false, and_true,
      G.contract_adj_keep_keep_of_isAcyclic hacyc, hlbl_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsync.2.1 u hu v hv l h⟩⟩

end Theorem2Helpers

end Papers.arxiv_2105_10828
