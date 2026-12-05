module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Sets with Bounded Sumset and Multipartite Containers

This module provides the shared definitions and API lemmas for the formalization of Campos,
Coulson, Serra, and Wötzel (`arXiv:2108.06253`), built on canonical `Mathlib` and `PaperLib`
carriers (`MultiHypergraph`, `Finset.addConvolution`, `AddSubgroup`, `Finset.gcd`).

## Main declarations

* `Papers.«arxiv-2108.06253».IsPartite`, `Papers.«arxiv-2108.06253».IsPartiteBounded`:
  `r`-partite vertex decompositions and `x`-boundedness on `MultiHypergraph V E`.
* `Papers.«arxiv-2108.06253».codegree`, `Papers.«arxiv-2108.06253».maxCodegree`:
  hypergraph codegree `d_H(L)` and profile maximum codegree `Δ_v(H)`.
* `Papers.«arxiv-2108.06253».indepSets`, `Papers.«arxiv-2108.06253».indepSetsLastBounded`:
  independent sets `ℐ(H)` and `ℐ_m(H)`.
* `Papers.«arxiv-2108.06253».mulTripleHypergraph`, `Papers.«arxiv-2108.06253».addTripleHypergraph`:
  the `3`-partite `(1, 1, 1)`-bounded group multiplication/addition hypergraph `ℋ(A, B, C)`.
* `Papers.«arxiv-2108.06253».maxBoundedSubgroupCard`:
  maximum finite subgroup order `β(t) = max {|H| : H ≤ G, |H| ≤ t}`.
* `Papers.«arxiv-2108.06253».alphaParam`:
  Campos's subgroup-span parameter `α(U, V)`.
* `Papers.«arxiv-2108.06253».restrictedSumset`, `Papers.«arxiv-2108.06253».IsRegularRestricted`:
  restricted sumset `U +_Γ V` and `(K, s)`-regularity (`\label{defn:regularrestrictedsumset}`).
* `Papers.«arxiv-2108.06253».intArithProg`, `Papers.«arxiv-2108.06253».IsIntArithProg`:
  proper finite integer arithmetic progressions with a prescribed positive common difference.
* `Papers.«arxiv-2108.06253».boundedSumsetPairs`:
  pairs `(X₁, X₂) ∈ binom(F₁, s₁) × binom(F₂, s₂)` satisfying `|X₁ + X₂| ≤ m`.

## Source correspondence

* `main.tex:144` — definition of `β(t)` (`maxBoundedSubgroupCard`).
* `main.tex:185-190` — `x`-bounded `r`-partite hypergraphs, `ℐ_m(ℋ)`, `d_ℋ(L)`, `Δ_v(ℋ)`.
* `main.tex:208-210` — `3`-partite group product hypergraph `ℋ(A, B, C)`.
* `main.tex:298-300` — parameter `α(U, V)` and representation count `r_{U,V}(x)`.
* `main.tex:356` — restricted sumset `U +_Γ V`.
* `main.tex:429-436` — `\label{defn:regularrestrictedsumset}` (`IsRegularRestricted`).
* `main.tex:524-526` — integer convex hull `[U]` and `gcd(U ∪ V)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Partite multi-hypergraphs, codegrees, and independent sets -/

section IndepSets

variable {V E : Type*}

/-- A subset `I ⊆ V` is independent in `H` if `I ⊆ H.verts` and no active hyperedge `e ∈ H.edges`
has `H.inc e ⊆ I`. -/
def IsIndepSet (H : MultiHypergraph V E) (I : Finset V) : Prop :=
  I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ (H.inc e ⊆ I)

lemma isIndepSet_def (H : MultiHypergraph V E) (I : Finset V) :
    IsIndepSet H I ↔ I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ (H.inc e ⊆ I) := by
  rfl

@[simp]
lemma isIndepSet_iff {H : MultiHypergraph V E} {I : Finset V} :
    IsIndepSet H I ↔ I ⊆ H.verts ∧ ∀ e ∈ H.edges, ¬ (H.inc e ⊆ I) := by
  rfl

/-- The family `ℐ(H)` of independent vertex subsets of `H`. -/
noncomputable def indepSets (H : MultiHypergraph V E) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun I ↦ ∀ e ∈ H.edges, ¬ (H.inc e ⊆ I))
    (Classical.decPred _) H.verts.powerset

lemma indepSets_def (H : MultiHypergraph V E) :
    indepSets H =
      @Finset.filter (Finset V) (fun I ↦ ∀ e ∈ H.edges, ¬ (H.inc e ⊆ I))
        (Classical.decPred _) H.verts.powerset := by
  rfl

@[simp]
lemma mem_indepSets_iff {H : MultiHypergraph V E} {I : Finset V} :
    I ∈ indepSets H ↔ IsIndepSet H I := by
  rw [indepSets, @Finset.mem_filter (Finset V) _ (Classical.decPred _), mem_powerset,
    isIndepSet_iff]

end IndepSets

section PartiteHypergraph

variable {V E : Type*} [DecidableEq V]

/-- An `r`-tuple `parts : Fin r → Finset V` forms an `r`-partition of the vertex set of a
`MultiHypergraph V E` if the parts are pairwise disjoint and their union equals `H.verts`. -/
def IsPartite {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V) : Prop :=
  (∀ i j : Fin r, i ≠ j → Disjoint (parts i) (parts j)) ∧ univ.biUnion parts = H.verts

lemma isPartite_def {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V) :
    IsPartite H parts ↔
      (∀ i j : Fin r, i ≠ j → Disjoint (parts i) (parts j)) ∧ univ.biUnion parts = H.verts := by
  rfl

lemma IsPartite.disjoint {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    (h : IsPartite H parts) {i j : Fin r} (hij : i ≠ j) : Disjoint (parts i) (parts j) :=
  h.1 i j hij

lemma IsPartite.biUnion_eq {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    (h : IsPartite H parts) : univ.biUnion parts = H.verts :=
  h.2

lemma IsPartite.part_subset_verts {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    (h : IsPartite H parts) (i : Fin r) : parts i ⊆ H.verts := by
  intro v hv
  rw [← h.2, mem_biUnion]
  exact ⟨i, mem_univ i, hv⟩

/-- An `r`-partite multi-hypergraph `(H, parts)` is `x`-bounded if every active hyperedge `e`
contains at most `x i` vertices from `parts i` for each `i : Fin r`. -/
def IsPartiteBounded {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (x : Fin r → ℕ) : Prop :=
  IsPartite H parts ∧ ∀ e ∈ H.edges, ∀ i : Fin r, #(H.inc e ∩ parts i) ≤ x i

lemma isPartiteBounded_def {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (x : Fin r → ℕ) :
    IsPartiteBounded H parts x ↔
      IsPartite H parts ∧ ∀ e ∈ H.edges, ∀ i : Fin r, #(H.inc e ∩ parts i) ≤ x i := by
  rfl

@[simp]
lemma isPartiteBounded_iff {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {x : Fin r → ℕ} :
    IsPartiteBounded H parts x ↔
      IsPartite H parts ∧ ∀ e ∈ H.edges, ∀ i : Fin r, #(H.inc e ∩ parts i) ≤ x i := by
  rfl

lemma IsPartiteBounded.isPartite {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {x : Fin r → ℕ} (h : IsPartiteBounded H parts x) : IsPartite H parts :=
  h.1

lemma IsPartiteBounded.card_inter_le {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {x : Fin r → ℕ} (h : IsPartiteBounded H parts x) {e : E} (he : e ∈ H.edges) (i : Fin r) :
    #(H.inc e ∩ parts i) ≤ x i :=
  h.2 e he i

lemma IsPartiteBounded.mono {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {x y : Fin r → ℕ} (h : IsPartiteBounded H parts x) (hxy : ∀ i, x i ≤ y i) :
    IsPartiteBounded H parts y :=
  ⟨h.1, fun e he i ↦ (h.2 e he i).trans (hxy i)⟩

/-- The codegree `d_H(L)` of a vertex subset `L ⊆ V`, counting active hyperedges `e ∈ H.edges`
with `L ⊆ H.inc e` (with multiplicity). -/
def codegree (H : MultiHypergraph V E) (L : Finset V) : ℕ :=
  #(H.edges.filter (fun e ↦ L ⊆ H.inc e))

lemma codegree_def (H : MultiHypergraph V E) (L : Finset V) :
    codegree H L = #(H.edges.filter (fun e ↦ L ⊆ H.inc e)) := by
  rfl

@[simp]
lemma codegree_empty (H : MultiHypergraph V E) : codegree H ∅ = #H.edges := by
  simp [codegree]

@[simp]
lemma codegree_singleton (H : MultiHypergraph V E) (u : V) :
    codegree H {u} = H.degree u := by
  rw [codegree, MultiHypergraph.degree_def]
  apply congrArg card
  ext e
  simp [MultiHypergraph.mem_incEdges_iff]

lemma codegree_anti {H : MultiHypergraph V E} {L₁ L₂ : Finset V} (h : L₁ ⊆ L₂) :
    codegree H L₂ ≤ codegree H L₁ := by
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

/-- The family of subsets `L ⊆ H.verts` having intersection size `#(L ∩ parts i) = v i` with each
part `parts i`. -/
def profileSubsets {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (v : Fin r → ℕ) : Finset (Finset V) :=
  H.verts.powerset.filter (fun L ↦ ∀ i : Fin r, #(L ∩ parts i) = v i)

lemma profileSubsets_def {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (v : Fin r → ℕ) :
    profileSubsets H parts v =
      H.verts.powerset.filter (fun L ↦ ∀ i : Fin r, #(L ∩ parts i) = v i) := by
  rfl

@[simp]
lemma mem_profileSubsets_iff {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {v : Fin r → ℕ} {L : Finset V} :
    L ∈ profileSubsets H parts v ↔ L ⊆ H.verts ∧ ∀ i : Fin r, #(L ∩ parts i) = v i := by
  simp [profileSubsets]

/-- The maximum `v`-codegree `Δ_v(H) = max {d_H(L) : L ⊆ V(H), |L ∩ V_i| = v_i}`. -/
def maxCodegree {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (v : Fin r → ℕ) : ℕ :=
  (profileSubsets H parts v).sup (codegree H)

lemma maxCodegree_def {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (v : Fin r → ℕ) :
    maxCodegree H parts v = (profileSubsets H parts v).sup (codegree H) := by
  rfl

lemma codegree_le_maxCodegree {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {v : Fin r → ℕ} {L : Finset V} (hL : L ⊆ H.verts) (hv : ∀ i : Fin r, #(L ∩ parts i) = v i) :
    codegree H L ≤ maxCodegree H parts v :=
  le_sup (mem_profileSubsets_iff.mpr ⟨hL, hv⟩)

lemma maxCodegree_le_iff {r : ℕ} {H : MultiHypergraph V E} {parts : Fin r → Finset V}
    {v : Fin r → ℕ} {B : ℕ} :
    maxCodegree H parts v ≤ B ↔
      ∀ L, L ⊆ H.verts → (∀ i : Fin r, #(L ∩ parts i) = v i) → codegree H L ≤ B := by
  simp [maxCodegree, Finset.sup_le_iff]

@[simp]
lemma maxCodegree_zero {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V) :
    maxCodegree H parts 0 = #H.edges := by
  apply le_antisymm
  · rw [maxCodegree_le_iff]
    intro L _ _
    exact (codegree_anti (empty_subset L)).trans_eq (codegree_empty H)
  · have hmem : (∅ : Finset V) ∈ profileSubsets H parts 0 := by simp
    exact (codegree_empty H).symm.trans_le (le_sup hmem)

/-- The family `ℐ_m(H)` of independent sets `I ∈ ℐ(H)` omitting at most `m` vertices of the last
part `V_r` (`|I ∩ V_r| ≥ |V_r| - m`, equivalently `|V_r \ I| ≤ m`). When `r = 0`, all independent
sets belong to `ℐ_m(H)`. -/
noncomputable def indepSetsLastBounded {r : ℕ} (H : MultiHypergraph V E)
    (parts : Fin r → Finset V) (m : ℕ) : Finset (Finset V) :=
  (indepSets H).filter (fun I ↦ ∀ h : 0 < r,
    #(parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) ≤
      #(I ∩ parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) + m)

lemma indepSetsLastBounded_def {r : ℕ} (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (m : ℕ) :
    indepSetsLastBounded H parts m =
      (indepSets H).filter (fun I ↦ ∀ h : 0 < r,
        #(parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) ≤
          #(I ∩ parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) + m) := by
  rfl

@[simp]
lemma mem_indepSetsLastBounded_iff {r : ℕ} {H : MultiHypergraph V E}
    {parts : Fin r → Finset V} {m : ℕ} {I : Finset V} :
    I ∈ indepSetsLastBounded H parts m ↔
      IsIndepSet H I ∧ ∀ h : 0 < r,
        #(parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) ≤
          #(I ∩ parts ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩) + m := by
  simp [indepSetsLastBounded]

lemma mem_indepSetsLastBounded_succ_iff {r : ℕ} {H : MultiHypergraph V E}
    {parts : Fin (r + 1) → Finset V} {m : ℕ} {I : Finset V} :
    I ∈ indepSetsLastBounded H parts m ↔
      IsIndepSet H I ∧ #(parts (Fin.last r)) ≤ #(I ∩ parts (Fin.last r)) + m := by
  simp only [mem_indepSetsLastBounded_iff, Nat.succ_pos, forall_true_left]
  rfl

end PartiteHypergraph

/-! ### Group product and sumset `3`-partite hypergraphs `ℋ(A, B, C)` -/

section GroupTripleHypergraph

/-- The three disjoint vertex parts `A ⊔ B ⊔ C` inside `Fin 3 × G` for `ℋ(A, B, C)`. -/
def tripleParts {G : Type*} [DecidableEq G] (A B C : Finset G) : Fin 3 → Finset (Fin 3 × G)
  | 0 => A.image (fun a ↦ (0, a))
  | 1 => B.image (fun b ↦ (1, b))
  | 2 => C.image (fun c ↦ (2, c))

@[simp]
lemma tripleParts_zero {G : Type*} [DecidableEq G] (A B C : Finset G) :
    tripleParts A B C 0 = A.image (fun a ↦ (0, a)) := by
  rfl

@[simp]
lemma tripleParts_one {G : Type*} [DecidableEq G] (A B C : Finset G) :
    tripleParts A B C 1 = B.image (fun b ↦ (1, b)) := by
  rfl

@[simp]
lemma tripleParts_two {G : Type*} [DecidableEq G] (A B C : Finset G) :
    tripleParts A B C 2 = C.image (fun c ↦ (2, c)) := by
  rfl

lemma card_tripleParts_zero {G : Type*} [DecidableEq G] (A B C : Finset G) :
    #(tripleParts A B C 0) = #A := by
  rw [tripleParts_zero]
  exact card_image_of_injective A fun _ _ h ↦ (Prod.mk.inj h).2

lemma card_tripleParts_one {G : Type*} [DecidableEq G] (A B C : Finset G) :
    #(tripleParts A B C 1) = #B := by
  rw [tripleParts_one]
  exact card_image_of_injective B fun _ _ h ↦ (Prod.mk.inj h).2

lemma card_tripleParts_two {G : Type*} [DecidableEq G] (A B C : Finset G) :
    #(tripleParts A B C 2) = #C := by
  rw [tripleParts_two]
  exact card_image_of_injective C fun _ _ h ↦ (Prod.mk.inj h).2

/-- The `3`-partite `(1, 1, 1)`-bounded multiplication hypergraph `ℋ(A, B, C)` over a group `G`,
with vertex set `A ⊔ B ⊔ C` and hyperedges `{(0, a), (1, b), (2, c)}` whenever `a ∈ A`, `b ∈ B`,
`c ∈ C`, and `a * b = c`. -/
@[to_additive /-- The `3`-partite `(1, 1, 1)`-bounded addition hypergraph `ℋ(A, B, C)` over an
additive group `G`, with vertex set `A ⊔ B ⊔ C` and hyperedges `{(0, a), (1, b), (2, c)}` whenever
`a ∈ A`, `b ∈ B`, `c ∈ C`, and `a + b = c`. -/]
def mulTripleHypergraph {G : Type*} [Mul G] [DecidableEq G] (A B C : Finset G) :
    MultiHypergraph (Fin 3 × G) (G × G × G) where
  verts := univ.biUnion (tripleParts A B C)
  edges := (A ×ˢ (B ×ˢ C)).filter (fun t ↦ t.1 * t.2.1 = t.2.2)
  inc t :=
    if t ∈ (A ×ˢ (B ×ˢ C)).filter (fun t ↦ t.1 * t.2.1 = t.2.2) then
      {(0, t.1), (1, t.2.1), (2, t.2.2)}
    else ∅
  inc_subset_verts := by
    intro t ht
    simp only [ht, ↓reduceIte]
    rw [mem_filter, mem_product, mem_product] at ht
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [mem_biUnion]
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, mem_univ 0, mem_image_of_mem _ ht.1.1⟩
    · exact ⟨1, mem_univ 1, mem_image_of_mem _ ht.1.2.1⟩
    · exact ⟨2, mem_univ 2, mem_image_of_mem _ ht.1.2.2⟩
  inc_eq_empty_of_notMem := by
    intro t ht
    simp [ht]

@[to_additive (attr := simp)]
lemma mulTripleHypergraph_verts {G : Type*} [Mul G] [DecidableEq G] (A B C : Finset G) :
    (mulTripleHypergraph A B C).verts = univ.biUnion (tripleParts A B C) := by
  rfl

@[to_additive (attr := simp)]
lemma mem_mulTripleHypergraph_edges_iff {G : Type*} [Mul G] [DecidableEq G] {A B C : Finset G}
    {t : G × G × G} :
    t ∈ (mulTripleHypergraph A B C).edges ↔
      t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.1 * t.2.1 = t.2.2 := by
  simp [mulTripleHypergraph, and_assoc]

@[to_additive]
lemma mulTripleHypergraph_inc_of_mem {G : Type*} [Mul G] [DecidableEq G] {A B C : Finset G}
    {t : G × G × G} (ht : t ∈ (mulTripleHypergraph A B C).edges) :
    (mulTripleHypergraph A B C).inc t = {(0, t.1), (1, t.2.1), (2, t.2.2)} := by
  change (if t ∈ (mulTripleHypergraph A B C).edges then _ else _) = _
  simp [ht]

@[to_additive]
lemma card_mulTripleHypergraph_edges {G : Type*} [Mul G] [DecidableEq G] (A B C : Finset G) :
    #(mulTripleHypergraph A B C).edges = #((A ×ˢ B).filter (fun p ↦ p.1 * p.2 ∈ C)) := by
  refine card_bij (fun t _ ↦ (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    rw [mem_mulTripleHypergraph_edges_iff] at ht
    rw [mem_filter, mem_product]
    exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2.2.symm ▸ ht.2.2.1⟩
  · intro t₁ ht₁ t₂ ht₂ h
    rw [mem_mulTripleHypergraph_edges_iff] at ht₁ ht₂
    have h1 : t₁.1 = t₂.1 := (Prod.mk.inj h).1
    have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj h).2
    ext
    · exact h1
    · exact h2
    · rw [← ht₁.2.2.2, ← ht₂.2.2.2, h1, h2]
  · intro p hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(p.1, p.2, p.1 * p.2), ?_, rfl⟩
    rw [mem_mulTripleHypergraph_edges_iff]
    exact ⟨hp.1.1, hp.1.2, hp.2, rfl⟩

lemma fst_eq_of_mem_tripleParts {G : Type*} [DecidableEq G] {A B C : Finset G} {i : Fin 3}
    {x : Fin 3 × G} (hx : x ∈ tripleParts A B C i) : x.1 = i := by
  match i with
  | 0 =>
    rw [tripleParts_zero, mem_image] at hx
    rcases hx with ⟨_, _, rfl⟩
    rfl
  | 1 =>
    rw [tripleParts_one, mem_image] at hx
    rcases hx with ⟨_, _, rfl⟩
    rfl
  | 2 =>
    rw [tripleParts_two, mem_image] at hx
    rcases hx with ⟨_, _, rfl⟩
    rfl

@[to_additive]
lemma isPartiteBounded_mulTripleHypergraph {G : Type*} [Mul G] [DecidableEq G]
    (A B C : Finset G) :
    IsPartiteBounded (mulTripleHypergraph A B C) (tripleParts A B C) (fun _ ↦ 1) := by
  refine ⟨⟨?_, mulTripleHypergraph_verts A B C⟩, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hij ((fst_eq_of_mem_tripleParts hx₁).symm.trans (fst_eq_of_mem_tripleParts hx₂))
  · intro t ht i
    rw [mulTripleHypergraph_inc_of_mem ht, Finset.card_le_one]
    intro x hx y hy
    rw [mem_inter] at hx hy
    have hxi := fst_eq_of_mem_tripleParts hx.2
    have hyi := fst_eq_of_mem_tripleParts hy.2
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl <;>
      first | rfl | (dsimp only at hxi hyi; exact absurd (hxi.trans hyi.symm) (by decide))

/-- Concrete non-degenerate witness showing `IsPartite` and `IsPartiteBounded` are jointly
inhabited by a nonempty `3`-partite hypergraph with multiple vertices per part and multiple
edges. -/
theorem nonvacuity_isPartiteBounded :
    ∃ (H : MultiHypergraph (Fin 3 × ℤ) (ℤ × ℤ × ℤ))
      (parts : Fin 3 → Finset (Fin 3 × ℤ)) (x : Fin 3 → ℕ),
      H.edges.Nonempty ∧ (∀ i, 2 ≤ #(parts i)) ∧ IsPartiteBounded H parts x := by
  refine ⟨addTripleHypergraph {0, 1} {0, 1} {0, 1}, tripleParts {0, 1} {0, 1} {0, 1},
    fun _ ↦ 1, ?_, ?_, isPartiteBounded_addTripleHypergraph {0, 1} {0, 1} {0, 1}⟩
  · refine ⟨(0, 0, 0), ?_⟩
    simp [mem_addTripleHypergraph_edges_iff]
  · intro i
    fin_cases i <;> simp

end GroupTripleHypergraph

/-! ### Subgroup parameters `β(t)` and `α(U, V)` -/

section SubgroupParams

/-- For an abelian group `G` and real threshold `t`, `maxBoundedSubgroupCard G t` is
`β(t) = max {|H| : H ≤ G, |H| ≤ t}`, counting only genuinely finite additive subgroups `H ≤ G`. -/
noncomputable def maxBoundedSubgroupCard (G : Type*) [AddCommGroup G] (t : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ H : AddSubgroup G, (H : Set G).Finite ∧ (H : Set G).ncard = k ∧ (k : ℝ) ≤ t}

lemma maxBoundedSubgroupCard_def (G : Type*) [AddCommGroup G] (t : ℝ) :
    maxBoundedSubgroupCard G t =
      sSup {k : ℕ | ∃ H : AddSubgroup G,
        (H : Set G).Finite ∧ (H : Set G).ncard = k ∧ (k : ℝ) ≤ t} := by
  rfl

private lemma bddAbove_boundedSubgroupOrders (G : Type*) [AddCommGroup G] (t : ℝ) :
    BddAbove {k : ℕ | ∃ H : AddSubgroup G,
      (H : Set G).Finite ∧ (H : Set G).ncard = k ∧ (k : ℝ) ≤ t} := by
  refine ⟨⌊t⌋₊, ?_⟩
  rintro k ⟨_, _, _, hkt⟩
  exact Nat.le_floor hkt

lemma le_maxBoundedSubgroupCard {G : Type*} [AddCommGroup G] {t : ℝ} (H : AddSubgroup G)
    (hfin : (H : Set G).Finite) (hle : ((H : Set G).ncard : ℝ) ≤ t) :
    (H : Set G).ncard ≤ maxBoundedSubgroupCard G t :=
  le_csSup (bddAbove_boundedSubgroupOrders G t) ⟨H, hfin, rfl, hle⟩

lemma one_le_maxBoundedSubgroupCard (G : Type*) [AddCommGroup G] {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ maxBoundedSubgroupCard G t := by
  have h0 : ((⊥ : AddSubgroup G) : Set G) = {0} := AddSubgroup.coe_bot
  have hfin : ((⊥ : AddSubgroup G) : Set G).Finite := by rw [h0]; exact Set.finite_singleton 0
  have hcard : ((⊥ : AddSubgroup G) : Set G).ncard = 1 := by rw [h0, Set.ncard_singleton]
  have hle : (((⊥ : AddSubgroup G) : Set G).ncard : ℝ) ≤ t := by
    rw [hcard]
    exact_mod_cast ht
  exact hcard ▸ le_maxBoundedSubgroupCard (⊥ : AddSubgroup G) hfin hle

lemma maxBoundedSubgroupCard_le_of_le (G : Type*) [AddCommGroup G] {t : ℝ} (ht : 0 ≤ t) :
    (maxBoundedSubgroupCard G t : ℝ) ≤ t := by
  by_cases hne : {k : ℕ | ∃ H : AddSubgroup G,
      (H : Set G).Finite ∧ (H : Set G).ncard = k ∧ (k : ℝ) ≤ t}.Nonempty
  · obtain ⟨_, _, _, hle⟩ := Nat.sSup_mem hne (bddAbove_boundedSubgroupOrders G t)
    exact hle
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [maxBoundedSubgroupCard, hne, ht]

lemma maxBoundedSubgroupCard_mono (G : Type*) [AddCommGroup G] {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    maxBoundedSubgroupCard G t₁ ≤ maxBoundedSubgroupCard G t₂ := by
  by_cases hne : {k : ℕ | ∃ H : AddSubgroup G,
      (H : Set G).Finite ∧ (H : Set G).ncard = k ∧ (k : ℝ) ≤ t₁}.Nonempty
  · exact csSup_le_csSup (bddAbove_boundedSubgroupOrders G t₂) hne
      fun k ⟨H, hfin, hk, hkt⟩ ↦ ⟨H, hfin, hk, hkt.trans h⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [maxBoundedSubgroupCard, hne]

/-- Campos's subgroup-span parameter
`α(U, V) = max {|V'| : V' ⊆ G, |V'| ≤ |V|, |⟨V'⟩| ≤ |U| + |V| - |V'|}`, where `⟨V'⟩` is required
to be finite. -/
noncomputable def alphaParam {G : Type*} [AddCommGroup G] (U V : Finset G) : ℕ :=
  sSup {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V ∧
    (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
    (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - k}

lemma alphaParam_def {G : Type*} [AddCommGroup G] (U V : Finset G) :
    alphaParam U V =
      sSup {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V ∧
        (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
        (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - k} := by
  rfl

private lemma bddAbove_alphaParamSet {G : Type*} [AddCommGroup G] (U V : Finset G) :
    BddAbove {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V ∧
      (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
      (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - k} := by
  refine ⟨#V, ?_⟩
  rintro k ⟨_, _, hkV, _, _⟩
  exact hkV

lemma le_alphaParam {G : Type*} [AddCommGroup G] {U V V' : Finset G}
    (hkV : #V' ≤ #V)
    (hfin : (AddSubgroup.closure (V' : Set G) : Set G).Finite)
    (hncard : (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - #V') :
    #V' ≤ alphaParam U V :=
  le_csSup (bddAbove_alphaParamSet U V) ⟨V', rfl, hkV, hfin, hncard⟩

lemma alphaParam_le_card_right {G : Type*} [AddCommGroup G] (U V : Finset G) :
    alphaParam U V ≤ #V := by
  by_cases hne : {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V ∧
      (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
      (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - k}.Nonempty
  · exact csSup_le hne fun k ⟨_, _, hkV, _, _⟩ ↦ hkV
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [alphaParam, hne]

lemma exists_mem_alphaParam_of_pos {G : Type*} [AddCommGroup G] {U V : Finset G}
    (hUV : 1 ≤ #U + #V) :
    ∃ V' : Finset G, #V' = alphaParam U V ∧ #V' ≤ #V ∧
      (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
      (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - #V' := by
  have hne : {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V ∧
      (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
      (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U + #V - k}.Nonempty := by
    refine ⟨0, ∅, card_empty, Nat.zero_le _, ?_, ?_⟩
    · simp [AddSubgroup.closure_empty, AddSubgroup.coe_bot]
    · simp [AddSubgroup.closure_empty, AddSubgroup.coe_bot, hUV]
  obtain ⟨V', hV'k, hkV, hfin, hncard⟩ := Nat.sSup_mem hne (bddAbove_alphaParamSet U V)
  refine ⟨V', hV'k, hV'k.symm ▸ hkV, hfin, ?_⟩
  rwa [hV'k]

lemma alphaParam_mono_cards {G : Type*} [AddCommGroup G] {U₁ V₁ U₂ V₂ : Finset G}
    (hV : #V₁ ≤ #V₂) (hsum : #U₁ + #V₁ ≤ #U₂ + #V₂) :
    alphaParam U₁ V₁ ≤ alphaParam U₂ V₂ := by
  by_cases hne : {k : ℕ | ∃ V' : Finset G, #V' = k ∧ k ≤ #V₁ ∧
      (AddSubgroup.closure (V' : Set G) : Set G).Finite ∧
      (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #U₁ + #V₁ - k}.Nonempty
  · refine csSup_le_csSup (bddAbove_alphaParamSet U₂ V₂) hne ?_
    rintro k ⟨V', hk, hkV, hfin, hncard⟩
    exact ⟨V', hk, hkV.trans hV, hfin, hncard.trans (Nat.sub_le_sub_right hsum k)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [alphaParam, hne]

end SubgroupParams

/-! ### Restricted sumsets, bipartite neighborhoods, and `(K, s)`-regularity -/

section RestrictedSumset

variable {G : Type*} [DecidableEq G]

/-- The restricted sumset `U +_Γ V = {u + v : (u, v) ∈ Γ}` determined by a pair set
`Γ : Finset (G × G)`. -/
def restrictedSumset [Add G] (Γ : Finset (G × G)) : Finset G :=
  Γ.image (fun p ↦ p.1 + p.2)

lemma restrictedSumset_def [Add G] (Γ : Finset (G × G)) :
    restrictedSumset Γ = Γ.image (fun p ↦ p.1 + p.2) := by
  rfl

@[simp]
lemma mem_restrictedSumset_iff [Add G] {Γ : Finset (G × G)} {c : G} :
    c ∈ restrictedSumset Γ ↔ ∃ p ∈ Γ, p.1 + p.2 = c := by
  simp [restrictedSumset]

@[simp]
lemma restrictedSumset_empty [Add G] : restrictedSumset (∅ : Finset (G × G)) = ∅ := by
  simp [restrictedSumset]

@[simp]
lemma restrictedSumset_product [Add G] (U V : Finset G) :
    restrictedSumset (U ×ˢ V) = U + V := by
  ext c
  simp only [restrictedSumset, mem_image, mem_product, mem_add, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

lemma restrictedSumset_mono [Add G] {Γ₁ Γ₂ : Finset (G × G)} (h : Γ₁ ⊆ Γ₂) :
    restrictedSumset Γ₁ ⊆ restrictedSumset Γ₂ :=
  image_subset_image h

lemma restrictedSumset_subset_add [Add G] {U V : Finset G} {Γ : Finset (G × G)}
    (hΓ : Γ ⊆ U ×ˢ V) : restrictedSumset Γ ⊆ U + V :=
  (restrictedSumset_mono hΓ).trans_eq (restrictedSumset_product U V)

/-- The right-hand neighborhood `N_Γ(u) = {v : (u, v) ∈ Γ}` of a left vertex `u` in `Γ`. -/
def leftNbh (Γ : Finset (G × G)) (u : G) : Finset G :=
  (Γ.filter (fun p ↦ p.1 = u)).image Prod.snd

lemma leftNbh_def (Γ : Finset (G × G)) (u : G) :
    leftNbh Γ u = (Γ.filter (fun p ↦ p.1 = u)).image Prod.snd := by
  rfl

@[simp]
lemma mem_leftNbh_iff {Γ : Finset (G × G)} {u v : G} :
    v ∈ leftNbh Γ u ↔ (u, v) ∈ Γ := by
  simp only [leftNbh, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨u, v, ⟨h, rfl⟩, rfl⟩

/-- The left-hand neighborhood `N_Γ(v) = {u : (u, v) ∈ Γ}` of a right vertex `v` in `Γ`. -/
def rightNbh (Γ : Finset (G × G)) (v : G) : Finset G :=
  (Γ.filter (fun p ↦ p.2 = v)).image Prod.fst

lemma rightNbh_def (Γ : Finset (G × G)) (v : G) :
    rightNbh Γ v = (Γ.filter (fun p ↦ p.2 = v)).image Prod.fst := by
  rfl

@[simp]
lemma mem_rightNbh_iff {Γ : Finset (G × G)} {u v : G} :
    u ∈ rightNbh Γ v ↔ (u, v) ∈ Γ := by
  simp only [rightNbh, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨u, v, ⟨h, rfl⟩, rfl⟩

/-- The degree `d_Γ(u) = |N_Γ(u)|` of a left vertex `u` in `Γ`. -/
def leftDeg (Γ : Finset (G × G)) (u : G) : ℕ :=
  #(leftNbh Γ u)

lemma leftDeg_def (Γ : Finset (G × G)) (u : G) : leftDeg Γ u = #(leftNbh Γ u) := by
  rfl

/-- The degree `d_Γ(v) = |N_Γ(v)|` of a right vertex `v` in `Γ`. -/
def rightDeg (Γ : Finset (G × G)) (v : G) : ℕ :=
  #(rightNbh Γ v)

lemma rightDeg_def (Γ : Finset (G × G)) (v : G) : rightDeg Γ v = #(rightNbh Γ v) := by
  rfl

lemma leftNbh_subset_of_subset_product {U V : Finset G} {Γ : Finset (G × G)}
    (hΓ : Γ ⊆ U ×ˢ V) (u : G) : leftNbh Γ u ⊆ V := by
  intro v hv
  exact (mem_product.mp (hΓ (mem_leftNbh_iff.mp hv))).2

lemma rightNbh_subset_of_subset_product {U V : Finset G} {Γ : Finset (G × G)}
    (hΓ : Γ ⊆ U ×ˢ V) (v : G) : rightNbh Γ v ⊆ U := by
  intro u hu
  exact (mem_product.mp (hΓ (mem_rightNbh_iff.mp hu))).1

lemma sum_leftDeg_eq_card {U V : Finset G} {Γ : Finset (G × G)} (hΓ : Γ ⊆ U ×ˢ V) :
    ∑ u ∈ U, leftDeg Γ u = #Γ := by
  have hbi : U.biUnion (fun u ↦ (leftNbh Γ u).image (fun v ↦ (u, v))) = Γ := by
    ext ⟨u, v⟩
    simp only [mem_biUnion, mem_image, mem_leftNbh_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u', _, v', hmem, rfl, rfl⟩; exact hmem
    · intro hmem
      exact ⟨u, (mem_product.mp (hΓ hmem)).1, v, hmem, rfl, rfl⟩
  conv_rhs => rw [← hbi]
  rw [card_biUnion]
  · refine sum_congr rfl fun u _ ↦ ?_
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, leftDeg]
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨v₁, _, rfl⟩
    rcases hp₂ with ⟨v₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

lemma sum_rightDeg_eq_card {U V : Finset G} {Γ : Finset (G × G)} (hΓ : Γ ⊆ U ×ˢ V) :
    ∑ v ∈ V, rightDeg Γ v = #Γ := by
  have hbi : V.biUnion (fun v ↦ (rightNbh Γ v).image (fun u ↦ (u, v))) = Γ := by
    ext ⟨u, v⟩
    simp only [mem_biUnion, mem_image, mem_rightNbh_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨v', _, u', hmem, rfl, rfl⟩; exact hmem
    · intro hmem
      exact ⟨v, (mem_product.mp (hΓ hmem)).2, u, hmem, rfl, rfl⟩
  conv_rhs => rw [← hbi]
  rw [card_biUnion]
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, rightDeg]
  · intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨u₁, _, rfl⟩
    rcases hp₂ with ⟨u₂, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- Definition 3.5 (`\label{defn:regularrestrictedsumset}`): a subset `Γ ⊆ U × V` in an abelian
group is `(K, s)`-regular if every `u ∈ U` has degree `d_Γ(u) ≥ |V| - s`, every `v ∈ V` has degree
`d_Γ(v) ≥ |U| - s`, and every `c ∈ U + V` with `r_{U,V}(c) ≥ K` belongs to `U +_Γ V`. -/
def IsRegularRestricted [AddCommGroup G] (U V : Finset G) (K s : ℕ)
    (Γ : Finset (G × G)) : Prop :=
  Γ ⊆ U ×ˢ V ∧
    (∀ u ∈ U, (#V : ℤ) - (s : ℤ) ≤ (leftDeg Γ u : ℤ)) ∧
    (∀ v ∈ V, (#U : ℤ) - (s : ℤ) ≤ (rightDeg Γ v : ℤ)) ∧
    (∀ c ∈ U + V, K ≤ U.addConvolution V c → c ∈ restrictedSumset Γ)

lemma isRegularRestricted_def [AddCommGroup G] (U V : Finset G) (K s : ℕ)
    (Γ : Finset (G × G)) :
    IsRegularRestricted U V K s Γ ↔
      Γ ⊆ U ×ˢ V ∧
        (∀ u ∈ U, (#V : ℤ) - (s : ℤ) ≤ (leftDeg Γ u : ℤ)) ∧
        (∀ v ∈ V, (#U : ℤ) - (s : ℤ) ≤ (rightDeg Γ v : ℤ)) ∧
        (∀ c ∈ U + V, K ≤ U.addConvolution V c → c ∈ restrictedSumset Γ) := by
  rfl

@[simp]
lemma isRegularRestricted_iff [AddCommGroup G] {U V : Finset G} {K s : ℕ}
    {Γ : Finset (G × G)} :
    IsRegularRestricted U V K s Γ ↔
      Γ ⊆ U ×ˢ V ∧
        (∀ u ∈ U, (#V : ℤ) - (s : ℤ) ≤ (leftDeg Γ u : ℤ)) ∧
        (∀ v ∈ V, (#U : ℤ) - (s : ℤ) ≤ (rightDeg Γ v : ℤ)) ∧
        (∀ c ∈ U + V, K ≤ U.addConvolution V c → c ∈ restrictedSumset Γ) := by
  rfl

lemma IsRegularRestricted.card_left_le [AddCommGroup G] {U V : Finset G} {K s : ℕ}
    {Γ : Finset (G × G)} (h : IsRegularRestricted U V K s Γ) {u : G} (hu : u ∈ U) :
    #V ≤ leftDeg Γ u + s := by
  have h1 := h.2.1 u hu
  omega

lemma IsRegularRestricted.card_right_le [AddCommGroup G] {U V : Finset G} {K s : ℕ}
    {Γ : Finset (G × G)} (h : IsRegularRestricted U V K s Γ) {v : G} (hv : v ∈ V) :
    #U ≤ rightDeg Γ v + s := by
  have h1 := h.2.2.1 v hv
  omega

end RestrictedSumset

/-! ### Integer intervals, convex hulls, set GCD, arithmetic progressions, and sumset pairs -/

section IntProgressions

/-- The discrete integer interval `[U] = [min(U), max(U)]` (convex hull in `ℤ`) of a finite set
`U : Finset ℤ`, returning `∅` when `U = ∅`. -/
def intConvexHull (U : Finset ℤ) : Finset ℤ :=
  if hU : U.Nonempty then Icc (U.min' hU) (U.max' hU) else ∅

lemma intConvexHull_def (U : Finset ℤ) :
    intConvexHull U = if hU : U.Nonempty then Icc (U.min' hU) (U.max' hU) else ∅ := by
  rfl

@[simp]
lemma intConvexHull_empty : intConvexHull ∅ = ∅ := by
  simp [intConvexHull]

lemma intConvexHull_of_nonempty {U : Finset ℤ} (hU : U.Nonempty) :
    intConvexHull U = Icc (U.min' hU) (U.max' hU) := by
  simp [intConvexHull, hU]

lemma subset_intConvexHull (U : Finset ℤ) : U ⊆ intConvexHull U := by
  by_cases hU : U.Nonempty
  · rw [intConvexHull_of_nonempty hU]
    intro x hx
    exact mem_Icc.mpr ⟨min'_le U x hx, le_max' U x hx⟩
  · rw [not_nonempty_iff_eq_empty.mp hU]
    exact empty_subset _

/-- The greatest common divisor `gcd(S) ∈ ℕ` of a finite set of integers `S : Finset ℤ`. -/
def intSetGcd (S : Finset ℤ) : ℕ :=
  S.gcd Int.natAbs

lemma intSetGcd_def (S : Finset ℤ) : intSetGcd S = S.gcd Int.natAbs := by
  rfl

@[simp]
lemma intSetGcd_empty : intSetGcd ∅ = 0 := by
  simp [intSetGcd]

lemma intSetGcd_dvd {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) : (intSetGcd S : ℤ) ∣ x :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd hx)

/-- The finite integer arithmetic progression `{a, a + d, …, a + (L - 1) d}` of length `L` and
common difference `d`. -/
def intArithProg (a d : ℤ) (L : ℕ) : Finset ℤ :=
  (range L).image (fun k : ℕ ↦ a + (k : ℤ) * d)

lemma intArithProg_def (a d : ℤ) (L : ℕ) :
    intArithProg a d L = (range L).image (fun k : ℕ ↦ a + (k : ℤ) * d) := by
  rfl

@[simp]
lemma intArithProg_zero (a d : ℤ) : intArithProg a d 0 = ∅ := by
  simp [intArithProg]

@[simp]
lemma mem_intArithProg_iff {a d x : ℤ} {L : ℕ} :
    x ∈ intArithProg a d L ↔ ∃ k < L, a + (k : ℤ) * d = x := by
  simp [intArithProg]

lemma card_intArithProg {a d : ℤ} (hd : d ≠ 0) (L : ℕ) :
    #(intArithProg a d L) = L := by
  rw [intArithProg, card_image_of_injective]
  · exact card_range L
  · intro k₁ k₂ h
    dsimp only at h
    have hmul : ((k₁ : ℤ) - (k₂ : ℤ)) * d = 0 := by
      calc ((k₁ : ℤ) - (k₂ : ℤ)) * d
          = (a + (k₁ : ℤ) * d) - (a + (k₂ : ℤ) * d) := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hmul with hk | hdz
    · exact Int.ofNat.inj (sub_eq_zero.mp hk)
    · exact absurd hdz hd

@[simp]
lemma intArithProg_one_step (a : ℤ) (L : ℕ) :
    intArithProg a 1 L = Ico a (a + (L : ℤ)) := by
  ext x
  rw [mem_intArithProg_iff, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro ⟨hlo, hhi⟩
    refine ⟨(x - a).toNat, ?_, ?_⟩ <;> omega

/-- A finite set `P : Finset ℤ` is a proper arithmetic progression with positive common difference
`d` if `0 < d` and `P = intArithProg a d L` for some start `a : ℤ` and length `L : ℕ`. -/
def IsIntArithProg (d : ℤ) (P : Finset ℤ) : Prop :=
  0 < d ∧ ∃ (a : ℤ) (L : ℕ), P = intArithProg a d L

lemma isIntArithProg_def (d : ℤ) (P : Finset ℤ) :
    IsIntArithProg d P ↔ 0 < d ∧ ∃ (a : ℤ) (L : ℕ), P = intArithProg a d L := by
  rfl

@[simp]
lemma isIntArithProg_iff {d : ℤ} {P : Finset ℤ} :
    IsIntArithProg d P ↔ 0 < d ∧ ∃ (a : ℤ) (L : ℕ), P = intArithProg a d L := by
  rfl

lemma isIntArithProg_intArithProg {d : ℤ} (hd : 0 < d) (a : ℤ) (L : ℕ) :
    IsIntArithProg d (intArithProg a d L) :=
  ⟨hd, a, L, rfl⟩

/-- The standard discrete interval `[n] = {1, 2, …, n}` inside `ℤ`. -/
def natInterval (n : ℕ) : Finset ℤ :=
  Icc (1 : ℤ) (n : ℤ)

lemma natInterval_def (n : ℕ) : natInterval n = Icc (1 : ℤ) (n : ℤ) := by
  rfl

@[simp]
lemma mem_natInterval_iff {n : ℕ} {x : ℤ} :
    x ∈ natInterval n ↔ 1 ≤ x ∧ x ≤ (n : ℤ) := by
  simp [natInterval]

@[simp]
lemma card_natInterval (n : ℕ) : #(natInterval n) = n := by
  rw [natInterval, Int.card_Icc]
  omega

/-- The family of pairs `(X₁, X₂) ∈ binom(F₁, s₁) × binom(F₂, s₂)` in an additive group `G`
whose sumset `X₁ + X₂` has cardinality at most `m`. -/
def boundedSumsetPairs {G : Type*} [AddCommGroup G] [DecidableEq G] (F₁ F₂ : Finset G)
    (s₁ s₂ m : ℕ) : Finset (Finset G × Finset G) :=
  (F₁.powersetCard s₁ ×ˢ F₂.powersetCard s₂).filter (fun P ↦ #(P.1 + P.2) ≤ m)

lemma boundedSumsetPairs_def {G : Type*} [AddCommGroup G] [DecidableEq G] (F₁ F₂ : Finset G)
    (s₁ s₂ m : ℕ) :
    boundedSumsetPairs F₁ F₂ s₁ s₂ m =
      (F₁.powersetCard s₁ ×ˢ F₂.powersetCard s₂).filter (fun P ↦ #(P.1 + P.2) ≤ m) := by
  rfl

@[simp]
lemma mem_boundedSumsetPairs_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {F₁ F₂ : Finset G} {s₁ s₂ m : ℕ} {P : Finset G × Finset G} :
    P ∈ boundedSumsetPairs F₁ F₂ s₁ s₂ m ↔
      P.1 ⊆ F₁ ∧ #P.1 = s₁ ∧ P.2 ⊆ F₂ ∧ #P.2 = s₂ ∧ #(P.1 + P.2) ≤ m := by
  simp [boundedSumsetPairs, mem_powersetCard, and_assoc]

end IntProgressions

end Papers.arxiv_2108_06253
