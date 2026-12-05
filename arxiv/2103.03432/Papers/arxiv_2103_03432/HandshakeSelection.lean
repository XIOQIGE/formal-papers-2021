module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silun Zhang, Thomas Ohlson Timoudas,
and Munther Dahleh, "Network Consensus with Privacy: A Secret Sharing Method",
arXiv:2103.03432 (v1), https://arxiv.org/abs/2103.03432.
Original paper copyright (c) 2021 Silun Zhang, Thomas Ohlson Timoudas, Munther Dahleh,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Decentralized Handshake Channel Selection and Product Probability Space

Formalizes decentralized handshake channel selection, proper edge-coloring guarantees, quadratic
edge-count bounds, permutation-invariant uniform single-edge marginals, and the infinite-horizon
product probability space of independent random channel selections from Silun Zhang, Thomas Ohlson
Timoudas, and Munther Dahleh, *Network Consensus with Privacy: A Secret Sharing Method*
(`arXiv:2103.03432v1`), under standard Lean axioms.

## Source correspondence
- Section IV.A (`privacy.tex`, line 552): positive-integer
  communication key coercions (`pnatKeys_injective`, `pnatKeys_ne_zero`).
- Section IV.B (`sec:channel_selection`, `privacy.tex`,
  lines 577–754): Algorithm 1 (`alg:handshake1`, `IsMutualHandshakePair.disjoint`), Lemma 4
  (`lem:property_Handshake`, eq. (8) `\label{eq:cij}`, `two_mul_le_add_one_iff_sub_one`,
  `two_mul_maxDegree_le_add_one_iff`, `injOn_neighborSet_of_isProperEdgeColoring`), Remark 2
  (line 726), and $\mathcal{O}(N^2)$ edge bounds (line 752;
  `two_mul_card_edgeFinset_eq_sum_card_neighborFinset`,
  `sum_card_neighborFinset_le_card_mul_maxDegree`, `card_edgeFinset_le_card_sq`).
- Section V.A (`lem:expactation_Lk(t)`, Lemma 8, line 938): uniform single-edge marginals $1 / M$
  and canonical product probability measure across $t \in \mathbb{N}$.

## Formalization notes
None.
-/
public section
namespace Papers.arxiv_2103_03432
open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory
section HandshakePing
variable {V : Type*} [LinearOrder V]
/-- Minimum unassigned neighbor selected by an active vertex under a linear order on vertices. -/
def handshakePingTarget (A : V → Finset V) (i : V) (h : (A i).Nonempty) : V := (A i).min' h
theorem handshakePingTarget_def (A : V → Finset V) :
    handshakePingTarget A = fun i h ↦ (A i).min' h := by rfl
@[simp, grind =] theorem handshakePingTarget_apply (A : V → Finset V) (i : V)
    (h : (A i).Nonempty) : handshakePingTarget A i h = (A i).min' h := by rfl
/-- The vertex `handshakePingTarget A i h` lies in `A i`. -/
theorem handshakePingTarget_mem (A : V → Finset V) (i : V) (h : (A i).Nonempty) :
    handshakePingTarget A i h ∈ A i := Finset.min'_mem (A i) h
/-- Every element of `A i` is at least `handshakePingTarget A i h`. -/
theorem handshakePingTarget_le (A : V → Finset V) (i : V) (h : (A i).Nonempty) {k : V}
    (hk : k ∈ A i) : handshakePingTarget A i h ≤ k := Finset.min'_le (A i) k hk
/-- Mutual handshake pair where `j = min' (A i)` and `i = min' (A j)`. -/
def IsMutualHandshakePair (A : V → Finset V) (i j : V) : Prop :=
  ∃ (h₁ : (A i).Nonempty) (h₂ : (A j).Nonempty), (A i).min' h₁ = j ∧ (A j).min' h₂ = i
theorem isMutualHandshakePair_def (A : V → Finset V) : IsMutualHandshakePair A = fun i j ↦
    ∃ (h₁ : (A i).Nonempty) (h₂ : (A j).Nonempty), (A i).min' h₁ = j ∧ (A j).min' h₂ = i := by rfl
@[simp, grind =] theorem isMutualHandshakePair_iff {A : V → Finset V} {i j : V} :
    IsMutualHandshakePair A i j ↔ ∃ (h₁ : (A i).Nonempty) (h₂ : (A j).Nonempty),
      (A i).min' h₁ = j ∧ (A j).min' h₂ = i := by rfl
/-- Symmetry of `IsMutualHandshakePair`. -/
theorem IsMutualHandshakePair.symm {A : V → Finset V} {i j : V}
    (h : IsMutualHandshakePair A i j) : IsMutualHandshakePair A j i :=
  let ⟨h₁, h₂, hij, hji⟩ := h; ⟨h₂, h₁, hji, hij⟩
/-- In a mutual handshake pair `(i, j)`, `j` belongs to `A i`. -/
theorem IsMutualHandshakePair.mem_left {A : V → Finset V} {i j : V}
    (h : IsMutualHandshakePair A i j) : j ∈ A i := by
  rcases h with ⟨h₁, _, rfl, _⟩; exact Finset.min'_mem (A i) h₁
/-- In a mutual handshake pair `(i, j)`, `i` belongs to `A j`. -/
theorem IsMutualHandshakePair.mem_right {A : V → Finset V} {i j : V}
    (h : IsMutualHandshakePair A i j) : i ∈ A j := h.symm.mem_left
/-- A mutual handshake pair between subsets of neighbor finsets spans an edge of `G`. -/
theorem IsMutualHandshakePair.adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : V → Finset V} {i j : V} (h : IsMutualHandshakePair A i j)
    (hsub : A i ⊆ G.neighborFinset i) : G.Adj i j :=
  (G.mem_neighborFinset i j).1 (hsub h.mem_left)
/-- Endpoints of a mutual handshake pair inside neighbor finsets are distinct. -/
theorem IsMutualHandshakePair.ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : V → Finset V} {i j : V} (h : IsMutualHandshakePair A i j)
    (hsub : A i ⊆ G.neighborFinset i) : i ≠ j := G.ne_of_adj (h.adj hsub)
private lemma min'_eq_of_nonempty {s : Finset V} (h₁ h₂ : s.Nonempty) :
    s.min' h₁ = s.min' h₂ :=
  le_antisymm (Finset.min'_le s _ (Finset.min'_mem s h₂))
    (Finset.min'_le s _ (Finset.min'_mem s h₁))
/-- Any two mutual handshake pairs `(i₁, j₁)` and `(i₂, j₂)` either have the same orientation
`i₁ = i₂ ∧ j₁ = j₂`, the reversed orientation `i₁ = j₂ ∧ j₁ = i₂`, or vertex-disjoint
endpoint sets `Disjoint {i₁, j₁} {i₂, j₂}`. -/
theorem IsMutualHandshakePair.eq_or_disjoint {A : V → Finset V} {i₁ j₁ i₂ j₂ : V}
    (h₁ : IsMutualHandshakePair A i₁ j₁) (h₂ : IsMutualHandshakePair A i₂ j₂) :
    (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) ∨ Disjoint ({i₁, j₁} : Finset V) {i₂, j₂} := by
  rcases h₁ with ⟨ha₁, hb₁, hij₁, hji₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hij₂, hji₂⟩
  by_cases hii : i₁ = i₂
  · subst hii
    exact Or.inl ⟨rfl, hij₁.symm.trans ((min'_eq_of_nonempty ha₁ ha₂).trans hij₂)⟩
  · by_cases hij : i₁ = j₂
    · subst hij
      exact Or.inr (Or.inl ⟨rfl, hij₁.symm.trans ((min'_eq_of_nonempty ha₁ hb₂).trans hji₂)⟩)
    · by_cases hji : j₁ = i₂
      · subst hji
        exact Or.inr (Or.inl ⟨hji₁.symm.trans ((min'_eq_of_nonempty hb₁ ha₂).trans hij₂), rfl⟩)
      · by_cases hjj : j₁ = j₂
        · subst hjj
          exact Or.inl ⟨hji₁.symm.trans ((min'_eq_of_nonempty hb₁ hb₂).trans hji₂), rfl⟩
        · refine Or.inr (Or.inr (Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ ?_))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
          · exact hii rfl
          · exact hij rfl
          · exact hji rfl
          · exact hjj rfl
/-- Any two mutual handshake pairs `{i₁, j₁}` and `{i₂, j₂}` either coincide as unordered
vertex pairs (`{i₁, j₁} = {i₂, j₂}`) or are vertex-disjoint (`Disjoint {i₁, j₁} {i₂, j₂}`),
showing that distinct mutual handshake pairs in Algorithm 1 never collide in parallel
execution. -/
theorem IsMutualHandshakePair.disjoint {A : V → Finset V} {i₁ j₁ i₂ j₂ : V}
    (h₁ : IsMutualHandshakePair A i₁ j₁) (h₂ : IsMutualHandshakePair A i₂ j₂) :
    ({i₁, j₁} : Finset V) = {i₂, j₂} ∨ Disjoint ({i₁, j₁} : Finset V) {i₂, j₂} := by
  rcases h₁.eq_or_disjoint h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hdisj
  · exact Or.inl rfl
  · exact Or.inl (Finset.pair_comm _ _)
  · exact Or.inr hdisj
/-- Distinct mutual handshake pairs `{i₁, j₁} ≠ {i₂, j₂}` are vertex-disjoint. -/
theorem IsMutualHandshakePair.disjoint_of_ne {A : V → Finset V} {i₁ j₁ i₂ j₂ : V}
    (h₁ : IsMutualHandshakePair A i₁ j₁) (h₂ : IsMutualHandshakePair A i₂ j₂)
    (hne : ({i₁, j₁} : Finset V) ≠ {i₂, j₂}) :
    Disjoint ({i₁, j₁} : Finset V) {i₂, j₂} :=
  (h₁.disjoint h₂).resolve_left hne
/-- Intersection form of `IsMutualHandshakePair.eq_or_disjoint`: any two mutual handshake pairs
either share the same endpoints (up to swap) or satisfy `{i₁, j₁} ∩ {i₂, j₂} = ∅`. -/
theorem IsMutualHandshakePair.eq_or_inter_eq_empty {A : V → Finset V} {i₁ j₁ i₂ j₂ : V}
    (h₁ : IsMutualHandshakePair A i₁ j₁) (h₂ : IsMutualHandshakePair A i₂ j₂) :
    (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) ∨
      ({i₁, j₁} : Finset V) ∩ {i₂, j₂} = ∅ := by
  simpa only [Finset.disjoint_iff_inter_eq_empty] using h₁.eq_or_disjoint h₂
/-- Ordered mutual handshake pairs `(i₁ ≤ j₁)` and `(i₂ ≤ j₂)` are either identical
(`i₁ = i₂ ∧ j₁ = j₂`) or vertex-disjoint (`Disjoint {i₁, j₁} {i₂, j₂}`). -/
theorem IsMutualHandshakePair.disjoint_of_le {A : V → Finset V} {i₁ j₁ i₂ j₂ : V}
    (h₁ : IsMutualHandshakePair A i₁ j₁) (h₂ : IsMutualHandshakePair A i₂ j₂)
    (hle₁ : i₁ ≤ j₁) (hle₂ : i₂ ≤ j₂) :
    (i₁ = i₂ ∧ j₁ = j₂) ∨ Disjoint ({i₁, j₁} : Finset V) {i₂, j₂} := by
  rcases h₁.eq_or_disjoint h₂ with hij | ⟨rfl, rfl⟩ | hdisj
  · exact Or.inl hij
  · have heq : i₁ = j₁ := le_antisymm hle₁ hle₂
    exact Or.inl ⟨heq, heq.symm⟩
  · exact Or.inr hdisj
/-- Whenever at least one active vertex remains under a symmetric neighbor-request family on a
finite linearly ordered vertex set, a mutual handshake pair exists. -/
theorem exists_isMutualHandshakePair [Finite V] {A : V → Finset V}
    (hSymm : ∀ u w, w ∈ A u ↔ u ∈ A w) (hA : ∃ v, (A v).Nonempty) :
    ∃ i j : V, IsMutualHandshakePair A i j := by
  cases nonempty_fintype V; rcases hA with ⟨v, hv⟩
  let S : Finset V := Finset.univ.filter fun u ↦ (A u).Nonempty
  have hS : S.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  let i : V := S.min' hS
  have h₁ : (A i).Nonempty := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  let j : V := (A i).min' h₁
  have hiAj : i ∈ A j := (hSymm i j).1 (Finset.min'_mem (A i) h₁)
  have h₂ : (A j).Nonempty := ⟨i, hiAj⟩
  refine ⟨i, j, h₁, h₂, rfl, le_antisymm (Finset.min'_le (A j) i hiAj) ?_⟩
  have hjAk : j ∈ A ((A j).min' h₂) := (hSymm j ((A j).min' h₂)).1 (Finset.min'_mem (A j) h₂)
  exact Finset.min'_le S ((A j).min' h₂) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, hjAk⟩⟩)
end HandshakePing

section HandshakeComplexity
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Twice the number of edges of `G` equals the sum of neighbor-finset cardinalities. -/
theorem two_mul_card_edgeFinset_eq_sum_card_neighborFinset :
    2 * G.edgeFinset.card = ∑ i : V, (G.neighborFinset i).card :=
  G.sum_degrees_eq_twice_card_edges.symm
/-- Sum of neighbor-finset cardinalities is bounded by `card V * G.maxDegree`. -/
theorem sum_card_neighborFinset_le_card_mul_maxDegree :
    ∑ i : V, (G.neighborFinset i).card ≤ Fintype.card V * G.maxDegree := by
  simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ G.degree_le_maxDegree i)
/-- Handshake complexity edge bound $2 |\mathcal{E}| \le N d_{\max}$. -/
theorem two_mul_card_edgeFinset_le_card_mul_maxDegree :
    2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree :=
  (two_mul_card_edgeFinset_eq_sum_card_neighborFinset G).trans_le
    (sum_card_neighborFinset_le_card_mul_maxDegree G)
/-- Quadratic bound on the edge count of a finite simple graph: $|\mathcal{E}| \le N^2$. -/
theorem card_edgeFinset_le_card_sq : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have hsum : ∑ i : V, (G.neighborFinset i).card ≤ Fintype.card V ^ 2 := by
    simpa [sq] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.card_le_univ (G.neighborFinset i))
  have h2 : G.edgeFinset.card ≤ 2 * G.edgeFinset.card := Nat.le_mul_of_pos_left _ two_pos
  rw [two_mul_card_edgeFinset_eq_sum_card_neighborFinset G] at h2; exact h2.trans hsum
end HandshakeComplexity

section AvailableChannels
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ}
variable (G) in
/-- Finset of channels already assigned to edges incident to vertex `i` under `c`. -/
def usedIncidentChannels (c : G.edgeSet → Option (Fin M)) (i : V) : Finset (Fin M) :=
  Finset.univ.filter fun ch : Fin M ↦ ∃ k : V, ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = some ch
variable (G) in
theorem usedIncidentChannels_def (c : G.edgeSet → Option (Fin M)) : usedIncidentChannels G c =
    fun i ↦ Finset.univ.filter fun ch : Fin M ↦
      ∃ k : V, ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = some ch := by rfl
@[simp, grind =] theorem mem_usedIncidentChannels_iff {c : G.edgeSet → Option (Fin M)} {i : V}
    {ch : Fin M} :
    ch ∈ usedIncidentChannels G c i ↔ ∃ k : V, ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = some ch := by
  simp [usedIncidentChannels]
/-- Expresses `usedIncidentChannels G c i` as the biUnion over `G.neighborFinset i`. -/
theorem usedIncidentChannels_eq_biUnion (c : G.edgeSet → Option (Fin M)) (i : V) :
    usedIncidentChannels G c i = (G.neighborFinset i).attach.biUnion
      (fun ⟨k, hk⟩ ↦ (c ⟨s(i, k), (G.mem_neighborFinset i k).1 hk⟩).toFinset) := by
  ext ch; simp [Option.mem_def, mem_neighborFinset]
@[simp] theorem usedIncidentChannels_none (i : V) :
    usedIncidentChannels G (fun _ : G.edgeSet ↦ (none : Option (Fin M))) i = ∅ := by ext ch; simp
/-- When edge `(i, j)` is unassigned, `usedIncidentChannels G c i` comes only from neighbors
distinct from `j`. -/
theorem usedIncidentChannels_subset_biUnion_erase [DecidableEq V]
    {c : G.edgeSet → Option (Fin M)} {i j : V} (h : G.Adj i j) (hc : c ⟨s(i, j), h⟩ = none) :
    usedIncidentChannels G c i ⊆ ((G.neighborFinset i).erase j).attach.biUnion (fun ⟨k, hk⟩ ↦
      (c ⟨s(i, k), (G.mem_neighborFinset i k).1 (Finset.mem_of_mem_erase hk)⟩).toFinset) := by
  intro ch hch; rcases mem_usedIncidentChannels_iff.1 hch with ⟨k, hik, hck⟩
  have hkj : k ≠ j := by rintro rfl; rw [hc] at hck; exact nomatch hck
  exact Finset.mem_biUnion.2 ⟨⟨k, Finset.mem_erase.2 ⟨hkj, (G.mem_neighborFinset i k).2 hik⟩⟩,
    Finset.mem_attach _ _, Option.mem_toFinset.2 hck⟩
/-- At most `degree i - 1` channels are used at `i` while edge `(i, j)` is unassigned. -/
theorem card_usedIncidentChannels_le_of_eq_none {c : G.edgeSet → Option (Fin M)} {i j : V}
    (h : G.Adj i j) (hc : c ⟨s(i, j), h⟩ = none) :
    (usedIncidentChannels G c i).card ≤ (G.neighborFinset i).card - 1 := by
  classical
  let s := ((G.neighborFinset i).erase j).attach
  let f : {k // k ∈ (G.neighborFinset i).erase j} → Finset (Fin M) := fun ⟨k, hk⟩ ↦
    (c ⟨s(i, k), (G.mem_neighborFinset i k).1 (Finset.mem_of_mem_erase hk)⟩).toFinset
  calc (usedIncidentChannels G c i).card ≤ (s.biUnion f).card :=
        Finset.card_le_card (usedIncidentChannels_subset_biUnion_erase h hc)
    _ ≤ ∑ x ∈ s, (f x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ s, 1 := Finset.sum_le_sum fun x _ ↦ by
        dsimp [f]
        cases c ⟨s(i, x.1), (G.mem_neighborFinset i x.1).1 (Finset.mem_of_mem_erase x.2)⟩ <;> simp
    _ = (G.neighborFinset i).card - 1 := by
        simp [s, Finset.card_erase_of_mem ((G.mem_neighborFinset i j).2 h)]
/-- At most `G.maxDegree - 1` channels are used at `i` while edge `(i, j)` is unassigned. -/
theorem card_usedIncidentChannels_le_maxDegree_sub_one {c : G.edgeSet → Option (Fin M)} {i j : V}
    (h : G.Adj i j) (hc : c ⟨s(i, j), h⟩ = none) :
    (usedIncidentChannels G c i).card ≤ G.maxDegree - 1 :=
  (card_usedIncidentChannels_le_of_eq_none h hc).trans
    (Nat.sub_le_sub_right (G.degree_le_maxDegree i) 1)
/-- Combined used channels incident to endpoints of unassigned edge `(i, j)` have size at most
`2 * (G.maxDegree - 1)`. -/
theorem card_usedIncidentChannels_union_le {c : G.edgeSet → Option (Fin M)} {i j : V}
    (h : G.Adj i j) (hc : c ⟨s(i, j), h⟩ = none) :
    (usedIncidentChannels G c i ∪ usedIncidentChannels G c j).card ≤ 2 * (G.maxDegree - 1) := by
  have hcj : c ⟨s(j, i), h.symm⟩ = none := by
    rwa [show (⟨s(j, i), h.symm⟩ : G.edgeSet) = ⟨s(i, j), h⟩ from Subtype.ext Sym2.eq_swap]
  have hi := card_usedIncidentChannels_le_maxDegree_sub_one h hc
  have hj := card_usedIncidentChannels_le_maxDegree_sub_one h.symm hcj
  have hunion := Finset.card_union_le (usedIncidentChannels G c i) (usedIncidentChannels G c j)
  omega
/-- Division-free equivalence `2 * d ≤ M + 1 ↔ 2 * d - 1 ≤ M` valid for all `d, M : ℕ`,
including `d = 0`. -/
theorem two_mul_le_add_one_iff_sub_one (d M : ℕ) :
    2 * d ≤ M + 1 ↔ 2 * d - 1 ≤ M := by omega
/-- Division-free equivalence `2 * G.maxDegree ≤ M + 1 ↔ 2 * G.maxDegree - 1 ≤ M` when
`1 ≤ G.maxDegree`. -/
theorem two_mul_maxDegree_le_add_one_iff (hd : 1 ≤ G.maxDegree) :
    2 * G.maxDegree ≤ M + 1 ↔ 2 * G.maxDegree - 1 ≤ M := by omega
variable (G) in
/-- Finset of available channels not yet used on any edge incident to `i` or `j`. -/
def availChannels (c : G.edgeSet → Option (Fin M)) (i j : V) : Finset (Fin M) :=
  Finset.univ \ (usedIncidentChannels G c i ∪ usedIncidentChannels G c j)
variable (G) in theorem availChannels_def (c : G.edgeSet → Option (Fin M)) : availChannels G c =
    fun i j ↦ Finset.univ \ (usedIncidentChannels G c i ∪ usedIncidentChannels G c j) := by rfl
@[simp, grind =] theorem mem_availChannels_iff {c : G.edgeSet → Option (Fin M)} {i j : V}
    {ch : Fin M} : ch ∈ availChannels G c i j ↔
      ch ∉ usedIncidentChannels G c i ∧ ch ∉ usedIncidentChannels G c j := by simp [availChannels]
/-- Symmetry of `availChannels` in `i` and `j`. -/
theorem availChannels_comm (c : G.edgeSet → Option (Fin M)) (i j : V) :
    availChannels G c i j = availChannels G c j i := by
  simp only [availChannels, Finset.union_comm]
/-- Under `2 * G.maxDegree ≤ M + 1` and `1 ≤ M`, at least one channel is available for an
unassigned edge `(i, j)`. -/
theorem one_le_card_availChannels {c : G.edgeSet → Option (Fin M)} {i j : V} (h : G.Adj i j)
    (hc : c ⟨s(i, j), h⟩ = none) (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    1 ≤ (availChannels G c i j).card := by
  have hunion := card_usedIncidentChannels_union_le h hc
  have hcard : M - (usedIncidentChannels G c i ∪ usedIncidentChannels G c j).card ≤
      (availChannels G c i j).card := by
    simp [availChannels, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  omega
/-- Nonemptiness of `availChannels G c i j` for any unassigned edge when `2 * G.maxDegree ≤ M + 1`
and `1 ≤ M`. -/
theorem availChannels_nonempty {c : G.edgeSet → Option (Fin M)} {i j : V} (h : G.Adj i j)
    (hc : c ⟨s(i, j), h⟩ = none) (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    (availChannels G c i j).Nonempty :=
  Finset.card_pos.1 (one_le_card_availChannels h hc hM hM₁)
/-- Equivariance of `usedIncidentChannels` under channel permutations `σ`. -/
theorem usedIncidentChannels_comp_perm (σ : Equiv.Perm (Fin M))
    (c : G.edgeSet → Option (Fin M)) (i : V) : usedIncidentChannels G (fun e ↦ (c e).map σ) i =
      (usedIncidentChannels G c i).map σ.toEmbedding := by
  ext ch; simp only [mem_usedIncidentChannels_iff, Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨?_, fun ⟨ch₀, ⟨k, hik, hck⟩, h⟩ ↦ ⟨k, hik, by simp [hck, h]⟩⟩
  rintro ⟨k, hik, hck⟩; rcases hc_eq : c ⟨s(i, k), hik⟩ with _ | ch₀
  · simp [hc_eq] at hck
  · simp only [hc_eq, Option.map_some, Option.some.injEq] at hck
    exact ⟨ch₀, ⟨k, hik, hc_eq⟩, hck⟩
/-- Equivariance of `availChannels` under channel permutations `σ`. -/
theorem availChannels_comp_perm (σ : Equiv.Perm (Fin M))
    (c : G.edgeSet → Option (Fin M)) (i j : V) :
    availChannels G (fun e ↦ (c e).map σ) i j = (availChannels G c i j).map σ.toEmbedding := by
  ext ch; simp only [mem_availChannels_iff, usedIncidentChannels_comp_perm, Finset.mem_map,
    Equiv.toEmbedding_apply]
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨σ.symm ch, ⟨fun hmem ↦ hi ⟨_, hmem, σ.apply_symm_apply ch⟩,
      fun hmem ↦ hj ⟨_, hmem, σ.apply_symm_apply ch⟩⟩, σ.apply_symm_apply ch⟩, ?_⟩
  rintro ⟨ch₀, ⟨hi, hj⟩, rfl⟩
  exact ⟨fun ⟨_, hmem, heq⟩ ↦ hi (σ.injective heq ▸ hmem),
    fun ⟨_, hmem, heq⟩ ↦ hj (σ.injective heq ▸ hmem)⟩
variable (G) in
/-- Finset of channels assigned under `c` to edges incident to `i` other than `(i, j)`. -/
def incidentOtherChannels [DecidableEq V] (c : G.EdgeLabeling (Fin M)) (i j : V) :
    Finset (Fin M) :=
  Finset.univ.filter fun ch : Fin M ↦ ∃ k : V, k ≠ j ∧ ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = ch
variable (G) in theorem incidentOtherChannels_def [DecidableEq V] (c : G.EdgeLabeling (Fin M)) :
    incidentOtherChannels G c = fun i j ↦ Finset.univ.filter fun ch : Fin M ↦
      ∃ k : V, k ≠ j ∧ ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = ch := by rfl
@[simp, grind =] theorem mem_incidentOtherChannels_iff [DecidableEq V]
    {c : G.EdgeLabeling (Fin M)} {i j : V} {ch : Fin M} : ch ∈ incidentOtherChannels G c i j ↔
      ∃ k : V, k ≠ j ∧ ∃ h : G.Adj i k, c ⟨s(i, k), h⟩ = ch := by simp [incidentOtherChannels]
/-- Characterization of proper edge colorings as avoiding `incidentOtherChannels` at both
endpoints of every edge. -/
theorem isProperEdgeColoring_iff_forall_notMem_incidentOtherChannels [DecidableEq V]
    {c : G.EdgeLabeling (Fin M)} : G.IsProperEdgeColoring c ↔ ∀ i j : V, ∀ h : G.Adj i j,
      c ⟨s(i, j), h⟩ ∉ incidentOtherChannels G c i j ∪ incidentOtherChannels G c j i := by
  rw [isProperEdgeColoring_iff_forall_adj]
  refine ⟨fun hc i j h hmem ↦ ?_, fun hc v w₁ w₂ h₁ h₂ hcol ↦ ?_⟩
  · rw [Finset.mem_union, mem_incidentOtherChannels_iff, mem_incidentOtherChannels_iff] at hmem
    rcases hmem with ⟨k, hkj, hik, hck⟩ | ⟨k, hki, hjk, hck⟩
    · exact hkj (hc i k j hik h hck)
    · have hsym : (⟨s(i, j), h⟩ : G.edgeSet) = ⟨s(j, i), h.symm⟩ := Subtype.ext Sym2.eq_swap
      rw [hsym] at hck; exact hki (hc j k i hjk h.symm hck)
  · by_contra hne; exact hc v w₁ h₁ (Finset.mem_union_left _
      (mem_incidentOtherChannels_iff.2 ⟨w₂, Ne.symm hne, h₂, hcol.symm⟩))
end AvailableChannels

/-- A proper edge coloring assigns pairwise distinct channels across the neighbors of `i`. -/
theorem injOn_neighborSet_of_isProperEdgeColoring {V α : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (dflt : α)
    (i : V) :
    Set.InjOn (fun j : V ↦ if h : G.Adj i j then c ⟨s(i, j), h⟩ else dflt) (G.neighborSet i) := by
  intro j₁ hj₁ j₂ hj₂ heq; have h₁ : G.Adj i j₁ := hj₁; have h₂ : G.Adj i j₂ := hj₂
  simp only [h₁, h₂, ↓reduceDIte] at heq
  exact isProperEdgeColoring_iff_forall_adj.1 hc i j₁ j₂ h₁ h₂ heq

section PartialProperChannelAssignment
variable {V : Type*} {G : SimpleGraph V} {M : ℕ}
variable (G) in
/-- Partial channel assignment where no two distinct adjacent edges share an assigned channel. -/
def IsPartialProperChannelAssignment (c : G.edgeSet → Option (Fin M)) : Prop :=
  ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (ch : Fin M),
    c ⟨s(v, w₁), h₁⟩ = some ch → c ⟨s(v, w₂), h₂⟩ = some ch → w₁ = w₂
variable (G) in theorem isPartialProperChannelAssignment_def :
    IsPartialProperChannelAssignment G = fun (c : G.edgeSet → Option (Fin M)) ↦
      ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (ch : Fin M),
        c ⟨s(v, w₁), h₁⟩ = some ch → c ⟨s(v, w₂), h₂⟩ = some ch → w₁ = w₂ := by rfl
@[simp, grind =] theorem isPartialProperChannelAssignment_iff {c : G.edgeSet → Option (Fin M)} :
    IsPartialProperChannelAssignment G c ↔
      ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (ch : Fin M),
        c ⟨s(v, w₁), h₁⟩ = some ch → c ⟨s(v, w₂), h₂⟩ = some ch → w₁ = w₂ := by rfl
variable (G) in
/-- The all-unassigned partial assignment is trivially partial-proper. -/
theorem isPartialProperChannelAssignment_none :
    IsPartialProperChannelAssignment G (fun _ : G.edgeSet ↦ (none : Option (Fin M))) :=
  fun _ _ _ _ _ _ h ↦ nomatch h
/-- Total partial-proper channel assignments coincide with proper edge colorings. -/
theorem isPartialProperChannelAssignment_some_iff {c : G.EdgeLabeling (Fin M)} :
    IsPartialProperChannelAssignment G (fun e ↦ some (c e)) ↔ G.IsProperEdgeColoring c := by
  rw [isPartialProperChannelAssignment_iff, isProperEdgeColoring_iff_forall_adj]
  exact ⟨fun hc v w₁ w₂ h₁ h₂ hcol ↦ hc v w₁ w₂ h₁ h₂ _ (congrArg some hcol) rfl,
    fun hc v w₁ w₂ h₁ h₂ _ hw₁ hw₂ ↦ hc v w₁ w₂ h₁ h₂ (Option.some.inj (hw₁.trans hw₂.symm))⟩
/-- Assigning any channel from `availChannels G c i j` to edge `(i, j)` preserves
`IsPartialProperChannelAssignment`. -/
theorem IsPartialProperChannelAssignment.update_of_mem_availChannels [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {c : G.edgeSet → Option (Fin M)}
    (hc : IsPartialProperChannelAssignment G c) {i j : V} (hij : G.Adj i j) {ch : Fin M}
    (hch : ch ∈ availChannels G c i j) : IsPartialProperChannelAssignment G
      (Function.update c (⟨s(i, j), hij⟩ : G.edgeSet) (some ch)) := by
  rcases mem_availChannels_iff.1 hch with ⟨hnot_i, hnot_j⟩; intro v w₁ w₂ h₁ h₂ ch' hw₁ hw₂
  let e₀ : G.edgeSet := ⟨s(i, j), hij⟩
  let e₁ : G.edgeSet := ⟨s(v, w₁), h₁⟩; let e₂ : G.edgeSet := ⟨s(v, w₂), h₂⟩
  change Function.update c e₀ (some ch) e₁ = some ch' at hw₁
  change Function.update c e₀ (some ch) e₂ = some ch' at hw₂
  by_cases he₁ : e₁ = e₀ <;> by_cases he₂ : e₂ = e₀
  · rcases Sym2.eq_iff.1 (congrArg Subtype.val (he₁.trans he₂.symm)) with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact hw
    · exact False.elim (G.loopless.irrefl v (hw ▸ h₁))
  · rw [he₁, Function.update_self] at hw₁; rw [Function.update_of_ne he₂] at hw₂
    injection hw₁ with hch_eq; subst hch_eq
    rcases Sym2.eq_iff.1 (congrArg Subtype.val he₁) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hnot_i (mem_usedIncidentChannels_iff.2 ⟨w₂, h₂, hw₂⟩))
    · exact False.elim (hnot_j (mem_usedIncidentChannels_iff.2 ⟨w₂, h₂, hw₂⟩))
  · rw [Function.update_of_ne he₁] at hw₁; rw [he₂, Function.update_self] at hw₂
    injection hw₂ with hch_eq; subst hch_eq
    rcases Sym2.eq_iff.1 (congrArg Subtype.val he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hnot_i (mem_usedIncidentChannels_iff.2 ⟨w₁, h₁, hw₁⟩))
    · exact False.elim (hnot_j (mem_usedIncidentChannels_iff.2 ⟨w₁, h₁, hw₁⟩))
  · rw [Function.update_of_ne he₁] at hw₁; rw [Function.update_of_ne he₂] at hw₂
    exact hc v w₁ w₂ h₁ h₂ ch' hw₁ hw₂
end PartialProperChannelAssignment

section UnassignedNeighbors
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ}
variable (G) in
/-- Finset of neighbors of vertex `i` whose connecting edge is unassigned under `c`. -/
def unassignedNeighbors (c : G.edgeSet → Option (Fin M)) (i : V) : Finset V :=
  Finset.univ.filter fun j : V ↦ ∃ h : G.Adj i j, (c ⟨s(i, j), h⟩).isNone
variable (G) in theorem unassignedNeighbors_def (c : G.edgeSet → Option (Fin M)) :
    unassignedNeighbors G c =
      fun i ↦ Finset.univ.filter fun j : V ↦ ∃ h : G.Adj i j, (c ⟨s(i, j), h⟩).isNone := by rfl
@[simp, grind =] theorem mem_unassignedNeighbors_iff {c : G.edgeSet → Option (Fin M)} {i j : V} :
    j ∈ unassignedNeighbors G c i ↔ ∃ h : G.Adj i j, c ⟨s(i, j), h⟩ = none := by
  simp [unassignedNeighbors, Option.isNone_iff_eq_none]
@[simp] theorem unassignedNeighbors_none (i : V) : unassignedNeighbors G
    (fun _ : G.edgeSet ↦ (none : Option (Fin M))) i = G.neighborFinset i := by
  ext j; simp [mem_neighborFinset]
/-- Symmetry of `unassignedNeighbors` membership across endpoints `i` and `j`. -/
theorem mem_unassignedNeighbors_comm (c : G.edgeSet → Option (Fin M)) (i j : V) :
    j ∈ unassignedNeighbors G c i ↔ i ∈ unassignedNeighbors G c j := by
  simp only [mem_unassignedNeighbors_iff]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨h.symm, ?_⟩, fun ⟨h, hc⟩ ↦ ⟨h.symm, ?_⟩⟩
  · rwa [show (⟨s(j, i), h.symm⟩ : G.edgeSet) = ⟨s(i, j), h⟩ from Subtype.ext Sym2.eq_swap]
  · rwa [show (⟨s(i, j), h.symm⟩ : G.edgeSet) = ⟨s(j, i), h⟩ from Subtype.ext Sym2.eq_swap]
/-- Every unassigned neighbor of `i` belongs to `G.neighborFinset i`. -/
theorem unassignedNeighbors_subset_neighborFinset (c : G.edgeSet → Option (Fin M)) (i : V) :
    unassignedNeighbors G c i ⊆ G.neighborFinset i :=
  fun j hj ↦ (G.mem_neighborFinset i j).2 (mem_unassignedNeighbors_iff.1 hj).1
@[simp] theorem unassignedNeighbors_comp_perm (σ : Equiv.Perm (Fin M))
    (c : G.edgeSet → Option (Fin M)) (i : V) :
    unassignedNeighbors G (fun e ↦ (c e).map σ) i = unassignedNeighbors G c i := by ext j; simp
variable (G) in
/-- Finset of active vertices that still have at least one unassigned incident edge. -/
def activeVertices (c : G.edgeSet → Option (Fin M)) : Finset V :=
  Finset.univ.filter fun v : V ↦ (unassignedNeighbors G c v).Nonempty
variable (G) in theorem activeVertices_def : activeVertices G =
    fun (c : G.edgeSet → Option (Fin M)) ↦
      Finset.univ.filter fun v : V ↦ (unassignedNeighbors G c v).Nonempty := by rfl
@[simp, grind =] theorem mem_activeVertices_iff {c : G.edgeSet → Option (Fin M)} {v : V} :
    v ∈ activeVertices G c ↔ (unassignedNeighbors G c v).Nonempty := by simp [activeVertices]
variable (G) in private def unassignedEdgeFinset (c : G.edgeSet → Option (Fin M)) :
    Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ (c e).isNone
private lemma activeVertices_nonempty_iff_unassignedEdgeFinset_nonempty
    (c : G.edgeSet → Option (Fin M)) :
    (activeVertices G c).Nonempty ↔ (unassignedEdgeFinset G c).Nonempty := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨e, he⟩, hmem⟩ ↦ ?_⟩
  · rcases (Finset.mem_filter.1 hv).2 with ⟨w, hw⟩
    rcases mem_unassignedNeighbors_iff.1 hw with ⟨hadj, hnone⟩
    exact ⟨⟨s(v, w), hadj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Option.isNone_iff_eq_none.2 hnone⟩⟩
  · have hnone : c ⟨e, he⟩ = none := Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 hmem).2
    induction e using Sym2.inductionOn with
    | _ v w => exact ⟨v, Finset.mem_filter.2
        ⟨Finset.mem_univ v, ⟨w, mem_unassignedNeighbors_iff.2 ⟨he, hnone⟩⟩⟩⟩
private lemma unassignedEdgeFinset_update_some [DecidableEq V] (c : G.edgeSet → Option (Fin M))
    (e : G.edgeSet) (ch : Fin M) : unassignedEdgeFinset G (Function.update c e (some ch)) =
      (unassignedEdgeFinset G c).erase e := by
  ext e'; by_cases he : e' = e <;> simp [unassignedEdgeFinset, he]
private lemma not_mem_unassignedEdgeFinset_iff {c : G.edgeSet → Option (Fin M)} {e : G.edgeSet} :
    e ∉ unassignedEdgeFinset G c ↔ (c e).isSome := by
  rcases h : c e <;> simp [unassignedEdgeFinset, h]
end UnassignedNeighbors
section HandshakeAlgorithm
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ}
private def nextHandshakeI (c : G.edgeSet → Option (Fin M)) (h : (activeVertices G c).Nonempty) :
    V := (activeVertices G c).min' h
private def nextHandshakeJ (c : G.edgeSet → Option (Fin M)) (h : (activeVertices G c).Nonempty) :
    V := (unassignedNeighbors G c (nextHandshakeI G c h)).min'
      (Finset.mem_filter.1 (Finset.min'_mem (activeVertices G c) h)).2
private lemma nextHandshake_mem (c : G.edgeSet → Option (Fin M))
    (h : (activeVertices G c).Nonempty) :
    nextHandshakeJ G c h ∈ unassignedNeighbors G c (nextHandshakeI G c h) := Finset.min'_mem _ _
private lemma nextHandshake_adj (c : G.edgeSet → Option (Fin M))
    (h : (activeVertices G c).Nonempty) : G.Adj (nextHandshakeI G c h) (nextHandshakeJ G c h) :=
  (mem_unassignedNeighbors_iff.1 (nextHandshake_mem G c h)).1
private def nextHandshakeEdge (c : G.edgeSet → Option (Fin M))
    (h : (activeVertices G c).Nonempty) : G.edgeSet :=
  ⟨s(nextHandshakeI G c h, nextHandshakeJ G c h), nextHandshake_adj G c h⟩
private lemma nextHandshakeEdge_eq_none (c : G.edgeSet → Option (Fin M))
    (h : (activeVertices G c).Nonempty) : c (nextHandshakeEdge G c h) = none :=
  (mem_unassignedNeighbors_iff.1 (nextHandshake_mem G c h)).2
private lemma card_unassignedEdgeFinset_update_nextHandshakeEdge
    (c : G.edgeSet → Option (Fin M)) (h : (activeVertices G c).Nonempty) (ch : Fin M) :
    (unassignedEdgeFinset G (Function.update c (nextHandshakeEdge G c h) (some ch))).card + 1 =
      (unassignedEdgeFinset G c).card := by
  rw [unassignedEdgeFinset_update_some]; exact Finset.card_erase_add_one (Finset.mem_filter.2
    ⟨Finset.mem_univ _, Option.isNone_iff_eq_none.2 (nextHandshakeEdge_eq_none G c h)⟩)
private def handshakeDeterministicStep (c : G.edgeSet → Option (Fin M)) :
    G.edgeSet → Option (Fin M) :=
  if h : (activeVertices G c).Nonempty then
    let avail := availChannels G c (nextHandshakeI G c h) (nextHandshakeJ G c h)
    if ha : avail.Nonempty then Function.update c (nextHandshakeEdge G c h) (some (avail.min' ha))
    else c
  else c
/-- Multi-step deterministic execution of handshake channel selection for `n` steps. -/
def handshakeDeterministicRun (n : ℕ) (c : G.edgeSet → Option (Fin M)) :
    G.edgeSet → Option (Fin M) :=
  match n with | 0 => c | n + 1 => handshakeDeterministicRun n (handshakeDeterministicStep G c)
private lemma handshakeDeterministicRun_proper_and_total
    (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) (n : ℕ) (c : G.edgeSet → Option (Fin M))
    (hprop : IsPartialProperChannelAssignment G c) (hcard : (unassignedEdgeFinset G c).card ≤ n) :
    IsPartialProperChannelAssignment G (handshakeDeterministicRun G n c) ∧
      ∀ e : G.edgeSet, (handshakeDeterministicRun G n c e).isSome := by
  induction n generalizing c with
  | zero =>
    have hempty := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    exact ⟨hprop, fun e ↦ not_mem_unassignedEdgeFinset_iff.1 (by
      dsimp [handshakeDeterministicRun]; rw [hempty]; exact Finset.notMem_empty e)⟩
  | succ n ih =>
    simp only [handshakeDeterministicRun, handshakeDeterministicStep]; split_ifs with h ha
    · have hprop' :=
        hprop.update_of_mem_availChannels (nextHandshake_adj G c h) (Finset.min'_mem _ ha)
      have hstep := card_unassignedEdgeFinset_update_nextHandshakeEdge G c h
        ((availChannels G c (nextHandshakeI G c h) (nextHandshakeJ G c h)).min' ha)
      exact ih _ hprop' (by omega)
    · exact False.elim (ha (availChannels_nonempty (nextHandshake_adj G c h)
        (nextHandshakeEdge_eq_none G c h) hM hM₁))
    · have hno := mt (activeVertices_nonempty_iff_unassignedEdgeFinset_nonempty c).2 h
      exact ih c hprop (by rw [Finset.not_nonempty_iff_eq_empty.1 hno]; simp)
/-- Total edge-channel labeling produced by deterministic handshake channel selection. -/
def handshakeEdgeColoring (hM₁ : 1 ≤ M) : G.EdgeLabeling (Fin M) :=
  fun e ↦ (handshakeDeterministicRun G (Fintype.card G.edgeSet) (fun _ ↦ none) e).getD ⟨0, hM₁⟩
theorem handshakeEdgeColoring_def (hM₁ : 1 ≤ M) : handshakeEdgeColoring G hM₁ = fun e ↦
    (handshakeDeterministicRun G (Fintype.card G.edgeSet) (fun _ ↦ none) e).getD ⟨0, hM₁⟩ := by
  rfl
@[simp, grind =] theorem handshakeEdgeColoring_apply (hM₁ : 1 ≤ M) (e : G.edgeSet) :
    handshakeEdgeColoring G hM₁ e =
      (handshakeDeterministicRun G (Fintype.card G.edgeSet) (fun _ ↦ none) e).getD ⟨0, hM₁⟩ := by
  rfl
private lemma some_handshakeEdgeColoring_eq (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M)
    (e : G.edgeSet) : some (handshakeEdgeColoring G hM₁ e) =
      handshakeDeterministicRun G (Fintype.card G.edgeSet) (fun _ ↦ none) e := by
  have htot := (handshakeDeterministicRun_proper_and_total G hM hM₁ (Fintype.card G.edgeSet)
    (fun _ ↦ none) (isPartialProperChannelAssignment_none G) (Finset.card_le_univ _)).2 e
  rw [handshakeEdgeColoring]
  rcases h : handshakeDeterministicRun G (Fintype.card G.edgeSet) (fun _ ↦ none) e with _ | ch
  · rw [h] at htot; exact nomatch htot
  · rfl
/-- Symmetry of `handshakeEdgeColoring` across reversed edge orientations `(i, j)` and `(j, i)`. -/
theorem handshakeEdgeColoring_symm (hM₁ : 1 ≤ M) {i j : V} (h : G.Adj i j) :
    handshakeEdgeColoring G hM₁ ⟨s(i, j), h⟩ =
      handshakeEdgeColoring G hM₁ ⟨s(j, i), h.symm⟩ := by congr 1; exact Subtype.ext Sym2.eq_swap
/-- Under `2 * G.maxDegree ≤ M + 1` and `1 ≤ M`, `handshakeEdgeColoring` is a proper edge
coloring of `G`. -/
theorem isProperEdgeColoring_handshakeEdgeColoring (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    G.IsProperEdgeColoring (handshakeEdgeColoring G hM₁) := by
  rw [← isPartialProperChannelAssignment_some_iff]
  have hprop := (handshakeDeterministicRun_proper_and_total G hM hM₁ (Fintype.card G.edgeSet)
    (fun _ ↦ none) (isPartialProperChannelAssignment_none G) (Finset.card_le_univ _)).1
  rwa [funext (some_handshakeEdgeColoring_eq G hM hM₁)]
/-- Under `handshakeEdgeColoring`, every edge's channel avoids all other incident edges at both
endpoints. -/
theorem handshakeEdgeColoring_notMem_incidentOtherChannels
    (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) {i j : V} (h : G.Adj i j) :
    handshakeEdgeColoring G hM₁ ⟨s(i, j), h⟩ ∉
      incidentOtherChannels G (handshakeEdgeColoring G hM₁) i j ∪
        incidentOtherChannels G (handshakeEdgeColoring G hM₁) j i :=
  isProperEdgeColoring_iff_forall_notMem_incidentOtherChannels.1
    (isProperEdgeColoring_handshakeEdgeColoring G hM hM₁) i j h
/-- Step-by-step uniform expectation operator for random handshake channel selection. -/
noncomputable def handshakeStepExpectation (n : ℕ) (c : G.edgeSet → Option (Fin M))
    (f : (G.edgeSet → Option (Fin M)) → ℝ) : ℝ :=
  match n with
  | 0 => f c
  | n + 1 => if h : (activeVertices G c).Nonempty then
      let avail := availChannels G c (nextHandshakeI G c h) (nextHandshakeJ G c h)
      (1 / (avail.card : ℝ)) * ∑ ch ∈ avail,
        handshakeStepExpectation n (Function.update c (nextHandshakeEdge G c h) (some ch)) f
    else f c
@[simp] theorem handshakeStepExpectation_zero (c : G.edgeSet → Option (Fin M))
    (f : (G.edgeSet → Option (Fin M)) → ℝ) : handshakeStepExpectation G 0 c f = f c := by rfl
/-- `handshakeStepExpectation` preserves pointwise nonnegativity. -/
theorem handshakeStepExpectation_nonneg (n : ℕ) (c : G.edgeSet → Option (Fin M))
    {f : (G.edgeSet → Option (Fin M)) → ℝ} (hf : ∀ c', 0 ≤ f c') :
    0 ≤ handshakeStepExpectation G n c f := by
  induction n generalizing c with
  | zero => exact hf c
  | succ n ih =>
    simp only [handshakeStepExpectation]; split_ifs with h
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ch _ ↦ ih _)
    · exact hf c
/-- Additivity of `handshakeStepExpectation` in the test functional. -/
theorem handshakeStepExpectation_add (n : ℕ) (c : G.edgeSet → Option (Fin M))
    (f g : (G.edgeSet → Option (Fin M)) → ℝ) :
    handshakeStepExpectation G n c (fun c' ↦ f c' + g c') =
      handshakeStepExpectation G n c f + handshakeStepExpectation G n c g := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [handshakeStepExpectation]; split_ifs with h <;>
      simp [ih, Finset.sum_add_distrib, mul_add]
/-- Commutativity of `handshakeStepExpectation` with finite sums of test functionals. -/
theorem handshakeStepExpectation_finset_sum {ι : Type*} (s : Finset ι)
    (n : ℕ) (c : G.edgeSet → Option (Fin M)) (f : ι → (G.edgeSet → Option (Fin M)) → ℝ) :
    handshakeStepExpectation G n c (fun c' ↦ ∑ x ∈ s, f x c') =
      ∑ x ∈ s, handshakeStepExpectation G n c (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; induction n generalizing c with
    | zero => rfl
    | succ n ih => simp only [handshakeStepExpectation]; split_ifs with h <;> simp [ih]
  | insert a s ha ihs => simp_rw [Finset.sum_insert ha]; rw [handshakeStepExpectation_add, ihs]
private lemma handshakeStepExpectation_eq_zero_of_invariant (n : ℕ)
    (c : G.edgeSet → Option (Fin M)) (f : (G.edgeSet → Option (Fin M)) → ℝ)
    (hprop : IsPartialProperChannelAssignment G c) (hcard : (unassignedEdgeFinset G c).card ≤ n)
    (hf : ∀ c', IsPartialProperChannelAssignment G c' → (∀ e, (c' e).isSome) → f c' = 0) :
    handshakeStepExpectation G n c f = 0 := by
  induction n generalizing c with
  | zero =>
    have hempty := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    exact hf c hprop fun e ↦ not_mem_unassignedEdgeFinset_iff.1 (by rw [hempty]; simp)
  | succ n ih =>
    simp only [handshakeStepExpectation]; split_ifs with h
    · rw [Finset.sum_eq_zero (fun ch hch ↦ ?_), mul_zero]
      have hstep := card_unassignedEdgeFinset_update_nextHandshakeEdge G c h ch
      exact ih _ (hprop.update_of_mem_availChannels (nextHandshake_adj G c h) hch) (by omega)
    · have hno := mt (activeVertices_nonempty_iff_unassignedEdgeFinset_nonempty c).2 h
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      exact hf c hprop fun e ↦ not_mem_unassignedEdgeFinset_iff.1 (by rw [hno]; simp)
/-- `handshakeStepExpectation` normalizes the constant functional `1` to `1`. -/
theorem handshakeStepExpectation_const_one (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M)
    (n : ℕ) (c : G.edgeSet → Option (Fin M)) :
    handshakeStepExpectation G n c (fun _ ↦ 1) = 1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [handshakeStepExpectation]; split_ifs with h
    · have hpos := one_le_card_availChannels (nextHandshake_adj G c h)
        (nextHandshakeEdge_eq_none G c h) hM hM₁
      simp only [ih, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega))
    · rfl
/-- Permutation equivariance of `handshakeStepExpectation` under `σ : Equiv.Perm (Fin M)`. -/
theorem handshakeStepExpectation_comp_perm (σ : Equiv.Perm (Fin M))
    (n : ℕ) (c : G.edgeSet → Option (Fin M)) (f : (G.edgeSet → Option (Fin M)) → ℝ) :
    handshakeStepExpectation G n (fun e ↦ (c e).map σ) f =
      handshakeStepExpectation G n c (fun c' ↦ f (fun e ↦ (c' e).map σ)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hact : activeVertices G (fun e ↦ (c e).map σ) = activeVertices G c := by
      ext v; simp [activeVertices]
    simp only [handshakeStepExpectation]; by_cases h₂ : (activeVertices G c).Nonempty
    · have h₁ : (activeVertices G (fun e ↦ (c e).map σ)).Nonempty := hact.symm ▸ h₂
      rw [dite_eq_left h₁, dite_eq_left h₂]
      have hI : nextHandshakeI G (fun e ↦ (c e).map σ) h₁ = nextHandshakeI G c h₂ := by
        simp only [nextHandshakeI, hact]
      have hJ : nextHandshakeJ G (fun e ↦ (c e).map σ) h₁ = nextHandshakeJ G c h₂ := by
        simp only [nextHandshakeJ, hI, unassignedNeighbors_comp_perm]
      have hE : nextHandshakeEdge G (fun e ↦ (c e).map σ) h₁ = nextHandshakeEdge G c h₂ := by
        ext; simp [nextHandshakeEdge, hI, hJ]
      rw [hI, hJ, hE, availChannels_comp_perm, Finset.card_map, Finset.sum_map]
      congr 1; refine Finset.sum_congr rfl fun ch _ ↦ ?_
      have hupd : Function.update (fun e ↦ (c e).map σ) (nextHandshakeEdge G c h₂) (some (σ ch)) =
          fun e ↦ (Function.update c (nextHandshakeEdge G c h₂) (some ch) e).map σ := by
        ext e; by_cases he : e = nextHandshakeEdge G c h₂ <;> simp [he]
      rw [Equiv.toEmbedding_apply, hupd, ih]
    · rw [dite_eq_right (hact.symm ▸ h₂), dite_eq_right h₂]
/-- Probability weight on `G.EdgeLabeling (Fin M)` induced by random handshake selection. -/
noncomputable def handshakeChannelDist (c : G.EdgeLabeling (Fin M)) : ℝ :=
  handshakeStepExpectation G (Fintype.card G.edgeSet) (fun _ ↦ none)
    (fun c' ↦ if c' = (fun e ↦ some (c e)) then 1 else 0)
theorem handshakeChannelDist_def : handshakeChannelDist G = fun (c : G.EdgeLabeling (Fin M)) ↦
    handshakeStepExpectation G (Fintype.card G.edgeSet) (fun _ ↦ none)
      (fun c' ↦ if c' = (fun e ↦ some (c e)) then 1 else 0) := by rfl
/-- Every edge labeling receives nonnegative probability weight under `handshakeChannelDist`. -/
theorem handshakeChannelDist_nonneg (c : G.EdgeLabeling (Fin M)) :
    0 ≤ handshakeChannelDist G c :=
  handshakeStepExpectation_nonneg G _ _ fun _ ↦ by split_ifs <;> norm_num
/-- Any edge labeling in the support of `handshakeChannelDist` is a proper edge coloring. -/
theorem isProperEdgeColoring_of_handshakeChannelDist_ne_zero
    {c : G.EdgeLabeling (Fin M)} (hne : handshakeChannelDist G c ≠ 0) :
    G.IsProperEdgeColoring c := by
  by_contra hnot; apply hne; rw [handshakeChannelDist]
  refine handshakeStepExpectation_eq_zero_of_invariant G (Fintype.card G.edgeSet) (fun _ ↦ none) _
    (isPartialProperChannelAssignment_none G) (Finset.card_le_univ _) fun c' hprop' _ ↦ ?_
  split_ifs with heq
  · subst heq; exact False.elim (hnot (isPartialProperChannelAssignment_some_iff.1 hprop'))
  · rfl
/-- Total probability mass of `handshakeChannelDist` across `G.EdgeLabeling (Fin M)` equals `1`. -/
theorem sum_handshakeChannelDist (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    ∑ c : G.EdgeLabeling (Fin M), handshakeChannelDist G c = 1 := by
  simp only [handshakeChannelDist, ← handshakeStepExpectation_finset_sum]
  let g : (G.edgeSet → Option (Fin M)) → ℝ :=
    fun c' ↦ ∑ x : G.EdgeLabeling (Fin M), if c' = (fun e ↦ some (x e)) then (1 : ℝ) else 0
  have hdiff : handshakeStepExpectation G (Fintype.card G.edgeSet) (fun _ ↦ none)
      (fun c' ↦ g c' - 1) = 0 := by
    refine handshakeStepExpectation_eq_zero_of_invariant G (Fintype.card G.edgeSet)
      (fun _ ↦ none) _ (isPartialProperChannelAssignment_none G) (Finset.card_le_univ _)
      fun c' _ htot ↦ ?_
    let x₀ : G.EdgeLabeling (Fin M) := fun e ↦ (c' e).getD ⟨0, hM₁⟩
    have hx₀ : c' = (fun e ↦ some (x₀ e)) := by
      funext e; have htot_e := htot e; dsimp [x₀]; rcases h : c' e with _ | ch
      · rw [h] at htot_e; exact nomatch htot_e
      · rfl
    dsimp only [g]; rw [Finset.sum_eq_single x₀]
    · simp [hx₀]
    · intro x _ hne; split_ifs with heq
      · exact False.elim (hne (funext fun e ↦
          Option.some.inj ((congrFun heq e).symm.trans (congrFun hx₀ e))))
      · rfl
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ x₀))
  have hlin : g = fun c' ↦ (g c' - 1) + 1 := funext fun _ ↦ by ring
  change handshakeStepExpectation G (Fintype.card G.edgeSet) (fun _ ↦ none) g = 1
  rw [hlin, handshakeStepExpectation_add, hdiff, zero_add,
    handshakeStepExpectation_const_one G hM hM₁]
/-- `handshakeChannelDist` is invariant under arbitrary channel permutations `σ`. -/
theorem handshakeChannelDist_compRight_perm (σ : Equiv.Perm (Fin M))
    (c : G.EdgeLabeling (Fin M)) :
    handshakeChannelDist G (c.compRight σ) = handshakeChannelDist G c := by
  rw [handshakeChannelDist, show (fun _ : G.edgeSet ↦ (none : Option (Fin M))) =
      fun _ ↦ ((none : Option (Fin M))).map σ from rfl,
    handshakeStepExpectation_comp_perm, handshakeChannelDist]
  congr 1; ext c'
  have hiff :
      ((fun e ↦ (c' e).map σ) = fun e ↦ some (c.compRight σ e)) ↔ c' = fun e ↦ some (c e) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    funext e; have he := congrFun h e; rcases hc' : c' e with _ | ch
    · simp [hc'] at he
    · simp only [hc', Option.map_some, EdgeLabeling.compRight_apply, Option.some.injEq] at he
      rw [σ.injective he]
  split_ifs with h₁ h₂ <;> tauto
end HandshakeAlgorithm

section UniformProperChannelDist
variable {V : Type*} (G : SimpleGraph V) {M : ℕ}
/-- Any normalized channel-permutation-invariant distribution over edge labelings has uniform
`1 / M` single-edge marginals. -/
theorem uniform_edge_marginal_of_perm_invariant [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {p : G.EdgeLabeling (Fin M) → ℝ} (hsum : ∑ c : G.EdgeLabeling (Fin M), p c = 1)
    (hperm : ∀ (σ : Equiv.Perm (Fin M)) (c : G.EdgeLabeling (Fin M)), p (c.compRight σ) = p c)
    (e : G.edgeSet) (k : Fin M) :
    (∑ c : G.EdgeLabeling (Fin M), p c * (if c e = k then 1 else 0)) = 1 / (M : ℝ) := by
  have h_eq : ∀ k' : Fin M,
      (∑ c : G.EdgeLabeling (Fin M), p c * (if c e = k' then (1 : ℝ) else 0)) =
        ∑ c : G.EdgeLabeling (Fin M), p c * (if c e = k then (1 : ℝ) else 0) := fun k' ↦ by
    let σ : Equiv.Perm (Fin M) := Equiv.swap k k'
    let ev : G.EdgeLabeling (Fin M) ≃ G.EdgeLabeling (Fin M) :=
      ⟨fun c ↦ c.compRight σ, fun c ↦ c.compRight σ,
        fun c ↦ by funext e'; simp [σ], fun c ↦ by funext e'; simp [σ]⟩
    rw [← Equiv.sum_comp ev]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    change p (c.compRight σ) * (if c.compRight σ e = k' then (1 : ℝ) else 0) = _
    rw [hperm σ c]
    have hiff : c.compRight σ e = k' ↔ c e = k :=
      ⟨fun h ↦ by simpa [σ] using congrArg σ h, fun h ↦ by simp [σ, h]⟩
    congr 1; split_ifs <;> tauto
  have htotal : ∑ k' : Fin M,
      (∑ c : G.EdgeLabeling (Fin M), p c * (if c e = k' then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_comm]
    simpa [← Finset.mul_sum] using hsum
  simp_rw [h_eq] at htotal
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at htotal
  exact eq_one_div_of_mul_eq_one_left htotal
/-- Each edge receives channel `k` with probability `1 / M` under `handshakeChannelDist`. -/
theorem handshakeChannelDist_edge_marginal [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hM : 2 * G.maxDegree ≤ M + 1) (e : G.edgeSet) (k : Fin M) :
    (∑ c : G.EdgeLabeling (Fin M),
      handshakeChannelDist G c * (if c e = k then 1 else 0)) = 1 / (M : ℝ) :=
  uniform_edge_marginal_of_perm_invariant G
    (sum_handshakeChannelDist G hM k.pos) (handshakeChannelDist_compRight_perm G) e k
/-- Random edge labeling whose realizations are proper edge colorings with uniform `1 / M`
single-edge channel marginals. -/
def IsUniformProperChannelDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : Ω → G.EdgeLabeling (Fin M)) : Prop :=
  (∀ ω, G.IsProperEdgeColoring (c ω)) ∧
    ∀ (e : G.edgeSet) (k : Fin M), (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ)
theorem isUniformProperChannelDist_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsUniformProperChannelDist G μ = fun (c : Ω → G.EdgeLabeling (Fin M)) ↦
      (∀ ω, G.IsProperEdgeColoring (c ω)) ∧
        ∀ (e : G.edgeSet) (k : Fin M),
          (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ) := by rfl
@[simp, grind =] theorem isUniformProperChannelDist_iff {G : SimpleGraph V} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {c : Ω → G.EdgeLabeling (Fin M)} :
    IsUniformProperChannelDist G μ c ↔ (∀ ω, G.IsProperEdgeColoring (c ω)) ∧
      ∀ (e : G.edgeSet) (k : Fin M),
        (∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) = 1 / (M : ℝ) := by rfl
/-- Any proper random edge coloring whose edge indicators have permutation-invariant expectations
satisfies `IsUniformProperChannelDist`. -/
theorem isUniformProperChannelDist_of_perm_invariant {G : SimpleGraph V}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {c : Ω → G.EdgeLabeling (Fin M)} (hproper : ∀ ω, G.IsProperEdgeColoring (c ω))
    (hint : ∀ (e : G.edgeSet) (k : Fin M),
      Integrable (fun ω ↦ if c ω e = k then (1 : ℝ) else 0) μ)
    (hperm : ∀ (σ : Equiv.Perm (Fin M)) (e : G.edgeSet) (k : Fin M),
      (∫ ω, (if (c ω).compRight σ e = k then (1 : ℝ) else 0) ∂μ) =
        ∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ) :
    IsUniformProperChannelDist G μ c := by
  refine ⟨hproper, fun e k ↦ ?_⟩
  have h_eq : ∀ k' : Fin M, (∫ ω, (if c ω e = k' then (1 : ℝ) else 0) ∂μ) =
      ∫ ω, (if c ω e = k then (1 : ℝ) else 0) ∂μ := fun k' ↦ by
    rw [← hperm (Equiv.swap k k') e k']; congr 1; ext ω
    have hiff : (c ω).compRight (Equiv.swap k k') e = k' ↔ c ω e = k :=
      ⟨fun h ↦ by simpa using congrArg (Equiv.swap k k') h, fun h ↦ by simp [h]⟩
    split_ifs <;> tauto
  have hsum : ∑ k' : Fin M, (∫ ω, (if c ω e = k' then (1 : ℝ) else 0) ∂μ) = 1 := by
    rw [← integral_finsetSum Finset.univ (fun k' _ ↦ hint e k'),
      show (fun ω ↦ ∑ k' : Fin M, if c ω e = k' then (1 : ℝ) else 0) = fun _ ↦ (1 : ℝ) by
        ext ω; simp, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  simp_rw [h_eq] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hsum
  exact eq_one_div_of_mul_eq_one_left hsum
end UniformProperChannelDist

section HandshakeProductSpace
/-- Bundled proper edge-channel assignment of `G` with `M` channels. -/
@[ext] structure ProperChannelChoice {V : Type*} (G : SimpleGraph V) (M : ℕ) where
  /-- Underlying total channel assignment on `G.edgeSet`. -/
  coloring : G.EdgeLabeling (Fin M)
  /-- Proof that adjacent edges of `G` receive distinct channels. -/
  isProper : G.IsProperEdgeColoring coloring
/-- `Fintype` instance on `ProperChannelChoice G M` inherited from `G.EdgeLabeling (Fin M)`. -/
noncomputable instance instFintypeProperChannelChoice {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (M : ℕ) :
    Fintype (ProperChannelChoice G M) := by
  classical
  exact Fintype.ofEquiv {c : G.EdgeLabeling (Fin M) // G.IsProperEdgeColoring c}
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.coloring, x.isProper⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Classical `DecidableEq` instance on `ProperChannelChoice G M`. -/
noncomputable instance instDecidableEqProperChannelChoice {V : Type*} (G : SimpleGraph V)
    (M : ℕ) : DecidableEq (ProperChannelChoice G M) := Classical.decEq _
/-- Discrete measurable space structure on `ProperChannelChoice G M`. -/
instance instMeasurableSpaceProperChannelChoice {V : Type*} (G : SimpleGraph V) (M : ℕ) :
    MeasurableSpace (ProperChannelChoice G M) := ⊤
/-- `DiscreteMeasurableSpace` instance on `ProperChannelChoice G M`. -/
instance instDiscreteMeasurableSpaceProperChannelChoice {V : Type*} (G : SimpleGraph V) (M : ℕ) :
    DiscreteMeasurableSpace (ProperChannelChoice G M) := ⟨fun _ ↦ trivial⟩
/-- Infinite-horizon sample space of proper channel assignments across discrete time `ℕ`. -/
abbrev HandshakeSampleSpace {V : Type*} (G : SimpleGraph V) (M : ℕ) :=
  ℕ → ProperChannelChoice G M

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {M : ℕ}
private lemma sum_properChannelChoice_eq_sum_edgeLabeling (g : G.EdgeLabeling (Fin M) → ℝ) :
    (∑ x : ProperChannelChoice G M, handshakeChannelDist G x.coloring * g x.coloring) =
      ∑ c : G.EdgeLabeling (Fin M), handshakeChannelDist G c * g c := by
  refine Fintype.sum_of_injective ProperChannelChoice.coloring
    (fun _ _ h ↦ ProperChannelChoice.ext h)
    (fun x ↦ handshakeChannelDist G x.coloring * g x.coloring)
    (fun c ↦ handshakeChannelDist G c * g c) (fun c hc ↦ ?_) (fun _ ↦ rfl)
  have hdist : handshakeChannelDist G c = 0 := by
    by_contra hne; exact hc ⟨⟨c, isProperEdgeColoring_of_handshakeChannelDist_ne_zero G hne⟩, rfl⟩
  rw [hdist, zero_mul]
/-- The nonnegative `ENNReal` weights induced by `handshakeChannelDist` on `ProperChannelChoice`
sum to `1`. -/
theorem sum_ofReal_handshakeChannelDist_properChannelChoice
    (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    (∑ x : ProperChannelChoice G M, ENNReal.ofReal (handshakeChannelDist G x.coloring)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ handshakeChannelDist_nonneg G x.coloring)]
  have hsum : (∑ x : ProperChannelChoice G M, handshakeChannelDist G x.coloring) = 1 := by
    simpa using (sum_properChannelChoice_eq_sum_edgeLabeling G (M := M) (fun _ ↦ 1)).trans
      (by simpa using sum_handshakeChannelDist G hM hM₁)
  rw [hsum, ENNReal.ofReal_one]
/-- Single-step probability mass function on `ProperChannelChoice G M`. -/
noncomputable def handshakeProperPMF (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    PMF (ProperChannelChoice G M) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (handshakeChannelDist G x.coloring))
    (sum_ofReal_handshakeChannelDist_properChannelChoice G hM hM₁)
theorem handshakeProperPMF_def (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    handshakeProperPMF G hM hM₁ =
      PMF.ofFintype (fun x ↦ ENNReal.ofReal (handshakeChannelDist G x.coloring))
        (sum_ofReal_handshakeChannelDist_properChannelChoice G hM hM₁) := by rfl
@[simp, grind =] theorem handshakeProperPMF_apply (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M)
    (x : ProperChannelChoice G M) :
    handshakeProperPMF G hM hM₁ x = ENNReal.ofReal (handshakeChannelDist G x.coloring) := by
  simp [handshakeProperPMF]
/-- Canonical infinite-product probability measure on `HandshakeSampleSpace G M`. -/
noncomputable def handshakeSampleMeasure (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    Measure (HandshakeSampleSpace G M) :=
  Measure.infinitePi (fun _ : ℕ ↦ (handshakeProperPMF G hM hM₁).toMeasure)
theorem handshakeSampleMeasure_def (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    handshakeSampleMeasure G hM hM₁ =
      Measure.infinitePi (fun _ : ℕ ↦ (handshakeProperPMF G hM hM₁).toMeasure) := by rfl
/-- `handshakeSampleMeasure` is a probability measure on `HandshakeSampleSpace G M`. -/
instance instIsProbabilityMeasureHandshakeSampleMeasure
    (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    IsProbabilityMeasure (handshakeSampleMeasure G hM hM₁) := by
  rw [handshakeSampleMeasure]; infer_instance
/-- Time steps `ω t` are mutually independent under `handshakeSampleMeasure`. -/
theorem iIndepFun_handshakeSample (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) :
    ProbabilityTheory.iIndepFun (fun (t : ℕ) (ω : HandshakeSampleSpace G M) ↦ ω t)
      (handshakeSampleMeasure G hM hM₁) := by
  rw [handshakeSampleMeasure]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
/-- Any measurable function of the history prefix `ω 0, ..., ω (t - 1)` is independent of `ω t`
under `handshakeSampleMeasure`. -/
theorem indepFun_prefix_handshakeSample {α : Type*} [MeasurableSpace α]
    (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M) (t : ℕ)
    {f : (Fin t → ProperChannelChoice G M) → α} (hf : Measurable f) :
    (fun ω : HandshakeSampleSpace G M ↦ f (fun s : Fin t ↦ ω s.1))
      ⟂ᵢ[handshakeSampleMeasure G hM hM₁] (fun ω ↦ ω t) := by
  have hfin := ProbabilityTheory.iIndepFun.indepFun_finset (Finset.range t) ({t} : Finset ℕ)
    (by simp) (iIndepFun_handshakeSample G hM hM₁) (fun _ ↦ measurable_pi_apply _)
  have hg₁ : Measurable (fun (u : Finset.range t → ProperChannelChoice G M) ↦
      f (fun s : Fin t ↦ u ⟨s.1, Finset.mem_range.2 s.2⟩)) :=
    hf.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  exact hfin.comp hg₁ (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
/-- At every step `t`, the random channel assignment `(ω t).coloring` satisfies
`IsUniformProperChannelDist` under `handshakeSampleMeasure`. -/
theorem isUniformProperChannelDist_handshakeSample (hM : 2 * G.maxDegree ≤ M + 1) (hM₁ : 1 ≤ M)
    (t : ℕ) : IsUniformProperChannelDist G (handshakeSampleMeasure G hM hM₁)
      (fun ω ↦ (ω t).coloring) := by
  refine ⟨fun ω ↦ (ω t).isProper, fun e k ↦ ?_⟩
  let g : ProperChannelChoice G M → ℝ := fun x ↦ if x.coloring e = k then 1 else 0
  have hmap : (handshakeSampleMeasure G hM hM₁).map (fun ω ↦ ω t) =
      (handshakeProperPMF G hM hM₁).toMeasure := by
    rw [handshakeSampleMeasure]; exact Measure.infinitePi_map_eval _ t
  have hint_eq : (∫ ω, g (ω t) ∂handshakeSampleMeasure G hM hM₁) =
      ∫ x, g x ∂(handshakeProperPMF G hM hM₁).toMeasure := by
    rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  change (∫ ω, g (ω t) ∂handshakeSampleMeasure G hM hM₁) = 1 / (M : ℝ)
  rw [hint_eq, integral_fintype Integrable.of_finite]
  have hreal : ∀ x : ProperChannelChoice G M,
      ((handshakeProperPMF G hM hM₁).toMeasure.real {x}) • g x =
        handshakeChannelDist G x.coloring * (if x.coloring e = k then 1 else 0) := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ x MeasurableSet.of_discrete,
      handshakeProperPMF_apply, ENNReal.toReal_ofReal (handshakeChannelDist_nonneg G x.coloring),
      smul_eq_mul]
  simp_rw [hreal]
  rw [sum_properChannelChoice_eq_sum_edgeLabeling G (fun c ↦ if c e = k then (1 : ℝ) else 0)]
  exact handshakeChannelDist_edge_marginal G hM e k
end HandshakeProductSpace

section CommunicationKeys
/-- Distinct positive integer communication keys `s : Fin M → ℕ+` coerce to injective real
communication keys `fun k ↦ (s k : ℝ)`. -/
theorem pnatKeys_injective {M : ℕ} {s : Fin M → ℕ+} (hs : Function.Injective s) :
    Function.Injective (fun k ↦ (s k : ℝ)) :=
  fun _ _ h ↦ hs (PNat.coe_injective (Nat.cast_injective h))
/-- Equivalence between injectivity of a positive integer key sequence `s : Fin M → ℕ+` and
injectivity of its real coercion `fun k ↦ (s k : ℝ)`. -/
theorem pnatKeys_injective_iff {M : ℕ} (s : Fin M → ℕ+) :
    Function.Injective (fun k ↦ (s k : ℝ)) ↔ Function.Injective s :=
  ⟨fun h k₁ k₂ hk ↦ h (by simp [hk]), pnatKeys_injective⟩
/-- Any positive integer communication key sequence `s : Fin M → ℕ+` coerces to pointwise
nonzero real keys `(s k : ℝ) ≠ 0`. -/
theorem pnatKeys_ne_zero {M : ℕ} (s : Fin M → ℕ+) (k : Fin M) : (s k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (s k).ne_zero
end CommunicationKeys

end Papers.arxiv_2103_03432
