module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy

/-!
# Minimum-Degree Upper Bound for the L-Grundy Domination Number

Formalization of Section 2 (``, ``, and ``)
of Rebekah Herrman and Stephen G. Z. Smith, *On the length of L-Grundy sequences*
(`arXiv:2108.12264v1`, `main.tex`), proving the conjecture of
Brešar, Gologranc, Henning, and Kos that $\gamma_{\mathrm{gr}}^L(G) \le |V(G)| - \delta(G) + 1$.

## Main declarations

- General minimum-degree bound:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_le_natCard_sub_add_one_of_le_ncard_neighborSet`
  ($\gamma_{\mathrm{gr}}^L(G) \le |V| - \delta + 1$ whenever every vertex has open neighborhood
  cardinality at least $\delta$).
- `Papers.arxiv_2108_12264.lGrundyDominationNumber_le_natCard_sub_minDegree_add_one`:
  `Nat.card`-valued minimum-degree bound $\gamma_{\mathrm{gr}}^L(G) \le |V| - \delta(G) + 1$.
- `Papers.arxiv_2108_12264.lGrundyDominationNumber_le_card_sub_minDegree_add_one`:
  `Fintype.card`-valued minimum-degree bound $\gamma_{\mathrm{gr}}^L(G) \le |V| - \delta(G) + 1$.
- `Papers.arxiv_2108_12264.lGrundyDominationNumber_le_card_sub_one_of_minDegree_eq_two`:
  the $\delta(G) = 2$ specialization $\gamma_{\mathrm{gr}}^L(G) \le |V| - 1$ derived from
  `SimpleGraph.lGrundyDominationNumber_le_card_sub_one_of_two_le_degree`.
- `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleGraph_five_le` and
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cycleGraph_five`: concrete application and
  sharpness check on the 5-cycle `cycleGraph 5`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`):
- `` (Section 1) and Section 2 (``, ``):
  `lGrundyDominationNumber_le_natCard_sub_add_one_of_le_ncard_neighborSet`,
  `lGrundyDominationNumber_le_natCard_sub_minDegree_add_one`,
  `lGrundyDominationNumber_le_card_sub_minDegree_add_one`,
  `lGrundyDominationNumber_le_card_sub_one_of_minDegree_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

section MinDegreeBound

variable {V : Type*}

/-- **Minimum-degree upper bound for L-Grundy domination (neighborhood-cardinality form)**:
if `G` is a finite simple graph in which every vertex has at least `δ` neighbors, then
$\gamma_{\mathrm{gr}}^L(G) \le |V| - \delta + 1$. -/
theorem lGrundyDominationNumber_le_natCard_sub_add_one_of_le_ncard_neighborSet
    [Finite V] (G : SimpleGraph V) {δ : ℕ}
    (hδ : ∀ v : V, δ ≤ (G.neighborSet v).ncard) :
    G.lGrundyDominationNumber ≤ Nat.card V - δ + 1 := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp
  · by_cases hδ1 : δ ≤ 1
    · have hcard : 1 ≤ Nat.card V := Nat.card_pos
      have hle : G.lGrundyDominationNumber ≤ Nat.card V := G.lGrundyDominationNumber_le_natCard
      omega
    · classical
      have : Fintype V := Fintype.ofFinite V
      by_contra hnot
      have hlt : Nat.card V - δ + 2 ≤ G.lGrundyDominationNumber := by omega
      obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
      obtain ⟨v₀⟩ := hNonempty
      have hdeg0 : δ ≤ (G.neighborSet v₀).ncard := hδ v₀
      have hlt0 : (G.neighborSet v₀).ncard < Fintype.card V := by
        rw [SimpleGraph.ncard_neighborSet]
        exact G.degree_lt_card_verts v₀
      have hk3 : 3 ≤ S.length := by
        rw [Nat.card_eq_fintype_card] at hlt
        omega
      let lastIdx : Fin S.length := ⟨S.length - 1, by omega⟩
      let last : V := S[lastIdx]
      let T : Set V := {v : V | v ∉ S}
      have hT_eq : T = ((S.toFinsetᶜ : Finset V) : Set V) := by
        ext v
        simp [T]
      have hT_card : T.ncard = Nat.card V - S.length := by
        rw [hT_eq, Set.ncard_coe_finset, Finset.card_compl,
          List.toFinset_card_of_nodup hS.nodup, Nat.card_eq_fintype_card]
      have hT_le : T.ncard ≤ δ - 2 := by
        rw [hT_card, hSlen, Nat.card_eq_fintype_card]
        rw [Nat.card_eq_fintype_card] at hlt
        omega
      obtain ⟨w, hw⟩ := hS.2 lastIdx
      rw [mem_lGrundyFootprint_iff] at hw
      have hsub : G.neighborSet w ⊆ insert last T := fun u hu ↦ by
        rw [mem_neighborSet] at hu
        by_cases huT : u ∈ T
        · exact Set.mem_insert_of_mem last huT
        · have huS : u ∈ S := by simpa [T] using huT
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huS
          have hj_eq : j = S.length - 1 := by
            by_contra hjne
            have hjlt : (⟨j, hj⟩ : Fin S.length) < lastIdx := by
              change j < S.length - 1
              omega
            exact hw.2 ⟨j, hj⟩ hjlt ((mem_neighborSet ..).mpr hu.symm)
          exact Set.mem_insert_iff.mpr (Or.inl (by simp [last, lastIdx, hj_eq]))
      have hncard_le : (G.neighborSet w).ncard ≤ (insert last T).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hinsert_le : (insert last T).ncard ≤ T.ncard + 1 := Set.ncard_insert_le last T
      have hδw : δ ≤ (G.neighborSet w).ncard := hδ w
      omega

/-- **Minimum-degree upper bound for L-Grundy domination (`Nat.card` form)**:
for every finite simple graph `G`, $\gamma_{\mathrm{gr}}^L(G) \le |V| - \delta(G) + 1$. -/
theorem lGrundyDominationNumber_le_natCard_sub_minDegree_add_one
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lGrundyDominationNumber ≤ Nat.card V - G.minDegree + 1 :=
  lGrundyDominationNumber_le_natCard_sub_add_one_of_le_ncard_neighborSet G
    fun v ↦ by simpa [SimpleGraph.ncard_neighborSet] using G.minDegree_le_degree v

/-- **Minimum-degree upper bound for L-Grundy domination** (conjecture of
Brešar–Gologranc–Henning–Kos, proved by Herrman–Smith): for every finite simple graph `G`,
$\gamma_{\mathrm{gr}}^L(G) \le |V(G)| - \delta(G) + 1$. -/
theorem lGrundyDominationNumber_le_card_sub_minDegree_add_one
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lGrundyDominationNumber ≤ Fintype.card V - G.minDegree + 1 := by
  simpa [Nat.card_eq_fintype_card] using
    lGrundyDominationNumber_le_natCard_sub_minDegree_add_one G

/-- **Degree-two case of the minimum-degree bound**: for every finite simple graph `G` with
`G.minDegree = 2`, $\gamma_{\mathrm{gr}}^L(G) \le |V(G)| - 1$. -/
theorem lGrundyDominationNumber_le_card_sub_one_of_minDegree_eq_two
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.minDegree = 2) :
    G.lGrundyDominationNumber ≤ Fintype.card V - 1 := by
  have : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by simp at h
  exact lGrundyDominationNumber_le_card_sub_one_of_two_le_degree fun v ↦
    h ▸ G.minDegree_le_degree v

/-- Concrete application of the minimum-degree bound to the 5-cycle `cycleGraph 5`. -/
theorem lGrundyDominationNumber_cycleGraph_five_le :
    (cycleGraph 5).lGrundyDominationNumber ≤ 4 := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le
  have hmin : (cycleGraph 5).minDegree = 2 := hreg.minDegree_eq
  simpa [hmin] using lGrundyDominationNumber_le_card_sub_minDegree_add_one (cycleGraph 5)

/-- Exact evaluation and sharpness witness on the 5-cycle:
$\gamma_{\mathrm{gr}}^L(C_5) = 4 = 5 - \delta(C_5) + 1$. -/
theorem lGrundyDominationNumber_cycleGraph_five :
    (cycleGraph 5).lGrundyDominationNumber = 4 := by
  refine le_antisymm lGrundyDominationNumber_cycleGraph_five_le ?_
  have hseq : (cycleGraph 5).IsLGrundySeq [0, 2, 4, 1] := by
    rw [isLGrundySeq_iff]
    refine ⟨by decide, fun i ↦ ?_⟩
    refine ⟨![0, 2, 0, 2] i, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
    · rw [mem_closedNeighborSet]
      revert i
      decide
    · rw [mem_neighborSet]
      revert i j hj
      decide
  simpa using hseq.length_le_lGrundyDominationNumber

end MinDegreeBound

end Papers.arxiv_2108_12264
