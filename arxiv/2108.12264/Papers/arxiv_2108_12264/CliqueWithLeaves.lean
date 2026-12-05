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
# Clique-with-Leaves Examples and Infinite Full-Order Non-Tree Families

Formalization of the second half of Section 3.1 (``) of
Rebekah Herrman and Stephen G. Z. Smith, *On the length of L-Grundy sequences*
(`arXiv:2108.12264v1`, `main.tex`), covering the 4-vertex
triangle-with-leaf example (``), the odd and even clique-with-leaves
constructions (``), and the exact order-by-order repair of the non-tree
full-order existence corollary.

## Main declarations

- **4-vertex clique-with-leaf example**: `Papers.arxiv_2108_12264.cliqueExampleGraph`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_cliqueExampleGraph`.
- **Odd and even clique-with-leaves families**:
  `Papers.arxiv_2108_12264.oddCliqueWithLeaves`,
  `Papers.arxiv_2108_12264.oddCliqueWithLeaves_connected`,
  `Papers.arxiv_2108_12264.not_isTree_oddCliqueWithLeaves`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_oddCliqueWithLeaves`,
  `Papers.arxiv_2108_12264.evenCliqueWithLeaves`,
  `Papers.arxiv_2108_12264.evenCliqueWithLeaves_connected`,
  `Papers.arxiv_2108_12264.not_isTree_evenCliqueWithLeaves`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_evenCliqueWithLeaves`.
- **Order-by-order classification and counterexamples for ``**:
  `Papers.arxiv_2108_12264.isTree_fin_one`,
  `Papers.arxiv_2108_12264.not_forall_exists_nonTree_lGrundyDominationNumber_eq`,
  `Papers.arxiv_2108_12264.not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three`,
  `Papers.arxiv_2108_12264.exists_connected_nonTree_lGrundyDominationNumber_eq`,
  `Papers.arxiv_2108_12264.exists_nonTree_lGrundyDominationNumber_eq_of_ne_one`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`, Section 3.1
``):
- `` (`cliqueExampleGraph`,
  `lGrundyDominationNumber_cliqueExampleGraph`);
- `` (`oddCliqueWithLeaves`, `evenCliqueWithLeaves`,
  `isTree_fin_one`, `not_forall_exists_nonTree_lGrundyDominationNumber_eq`,
  `not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three`,
  `exists_connected_nonTree_lGrundyDominationNumber_eq`,
  `exists_nonTree_lGrundyDominationNumber_eq_of_ne_one`).

## Formalization Notes

Corollary `` states "For all $n$, there exists a non-tree graph $G$,
$|V(G)| = n$ such that $\gamma_{gr}^L(G) = n$." At $n = 1$, every simple graph on `Fin 1` is a
tree (`isTree_fin_one`), so no non-tree graph of order `1` exists; moreover, no connected non-tree
graph of order `n ≤ 3` has $\gamma_{\mathrm{gr}}^L(G) = n$
(`not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three`). The proof construction
attaches leaves to `k - 1` vertices of `K_k` (giving odd orders `n = 2k - 1 ≥ 5`). Leaving two
clique vertices un-leafed gives even orders `n = 2k - 2 ≥ 4`, yielding connected non-tree graphs
for every `n ≥ 4` (`exists_connected_nonTree_lGrundyDominationNumber_eq`), while `⊥` handles
unconnected non-trees of orders `0, 2, 3` (`exists_nonTree_lGrundyDominationNumber_eq_of_ne_one`).
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Four-Vertex Clique-with-Leaf Example -/

section CliqueExample

/-- The 4-vertex graph consisting of a triangle on `{0, 1, 2}` and a leaf `3` adjacent to `2`. -/
@[expose] def cliqueExampleGraph : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ ((x.1 < 3 ∧ y.1 < 3) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hx, hy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma cliqueExampleGraph_def (x y : Fin 4) :
    cliqueExampleGraph.Adj x y =
      (x ≠ y ∧ ((x.1 < 3 ∧ y.1 < 3) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))) := rfl

@[simp, grind =] lemma cliqueExampleGraph_adj (x y : Fin 4) :
    cliqueExampleGraph.Adj x y ↔
      x ≠ y ∧ ((x.1 < 3 ∧ y.1 < 3) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := Iff.rfl

instance instDecidableRelCliqueExampleGraphAdj : DecidableRel cliqueExampleGraph.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ((x.1 < 3 ∧ y.1 < 3) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))))

/-- The 4-vertex triangle-with-leaf graph `cliqueExampleGraph` has L-Grundy domination number
`4`. -/
theorem lGrundyDominationNumber_cliqueExampleGraph :
    cliqueExampleGraph.lGrundyDominationNumber = 4 := by
  have hle : cliqueExampleGraph.lGrundyDominationNumber ≤ 4 := by
    simpa [Nat.card_eq_fintype_card] using cliqueExampleGraph.lGrundyDominationNumber_le_natCard
  have hseq : cliqueExampleGraph.IsLGrundySeq ([0, 1, 3, 2] : List (Fin 4)) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, (mem_lGrundyFootprint_iff cliqueExampleGraph [0, 1, 3, 2] 0 0).mpr
        ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
    · refine ⟨0, (mem_lGrundyFootprint_iff cliqueExampleGraph [0, 1, 3, 2] 1 0).mpr
        ⟨Or.inr (by decide), fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      all_goals (exfalso; simp at hj)
    · refine ⟨3, (mem_lGrundyFootprint_iff cliqueExampleGraph [0, 1, 3, 2] 2 3).mpr
        ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      all_goals (exfalso; simp at hj)
    · refine ⟨3, (mem_lGrundyFootprint_iff cliqueExampleGraph [0, 1, 3, 2] 3 3).mpr
        ⟨Or.inr (by decide), fun j hj ↦ ?_⟩⟩
      fin_cases j
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      · rw [mem_neighborSet]; decide
      · exfalso; simp at hj
  have hge : 4 ≤ cliqueExampleGraph.lGrundyDominationNumber := by
    simpa using hseq.length_le_lGrundyDominationNumber
  exact le_antisymm hle hge

end CliqueExample

/-! ### 2. Odd and Even Clique-with-Leaves Families -/

section CliqueWithLeaves

private lemma cliqueWithLeaves_connected {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin m)} (hinl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ a ≠ b)
    (hinr : ∀ a i, G.Adj (.inl a) (.inr i) ↔ a.1 = i.1) : G.Connected := by
  let u₀ : Fin k := ⟨0, hk⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl u₀, fun x ↦ ?_⟩
  rcases x with a | i
  · by_cases ha : a = u₀
    · exact ha ▸ Reachable.rfl
    · exact Adj.reachable ((hinl u₀ a).mpr (Ne.symm ha))
  · let a : Fin k := ⟨i.1, lt_of_lt_of_le i.2 hm⟩
    have h1 : G.Reachable (.inl u₀) (.inl a) := by
      by_cases ha : a = u₀
      · exact ha ▸ Reachable.rfl
      · exact Adj.reachable ((hinl u₀ a).mpr (Ne.symm ha))
    have h2 : G.Adj (.inl a) (.inr i) := (hinr a i).mpr rfl
    exact h1.trans h2.reachable

private lemma not_isTree_cliqueWithLeaves {k m : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin m)} (hinl : ∀ a b, G.Adj (.inl a) (.inl b) ↔ a ≠ b) :
    ¬ G.IsTree := by
  intro htree
  let v₀ : Fin k ⊕ Fin m := .inl ⟨0, by omega⟩
  let v₁ : Fin k ⊕ Fin m := .inl ⟨1, by omega⟩
  let v₂ : Fin k ⊕ Fin m := .inl ⟨2, by omega⟩
  have htri : G.IsNClique 3 {v₀, v₁, v₂} := by
    classical
    refine is3Clique_triple_iff.mpr ⟨(hinl _ _).mpr ?_, (hinl _ _).mpr ?_, (hinl _ _).mpr ?_⟩ <;>
      simp [Fin.ext_iff]
  exact htri.not_cliqueFree htree.isAcyclic.cliqueFree_three

/-- The graph on `2 * k - 1` vertices obtained from a `k`-clique by attaching one degree-1 leaf to
each of `k - 1` clique vertices. -/
@[expose] def oddCliqueWithLeaves (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k - 1)) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr i => a.1 = i.1
    | .inr i, .inl a => a.1 = i.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact h rfl
    · exact h⟩

lemma oddCliqueWithLeaves_def (k : ℕ) (x y : Fin k ⊕ Fin (k - 1)) :
    (oddCliqueWithLeaves k).Adj x y = match x, y with
      | .inl a, .inl b => a ≠ b
      | .inl a, .inr i => a.1 = i.1
      | .inr i, .inl a => a.1 = i.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma oddCliqueWithLeaves_adj_inl_inl (k : ℕ) (a b : Fin k) :
    (oddCliqueWithLeaves k).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] lemma oddCliqueWithLeaves_adj_inl_inr (k : ℕ) (a : Fin k) (i : Fin (k - 1)) :
    (oddCliqueWithLeaves k).Adj (.inl a) (.inr i) ↔ a.1 = i.1 := Iff.rfl

@[simp, grind =] lemma oddCliqueWithLeaves_adj_inr_inl (k : ℕ) (i : Fin (k - 1)) (a : Fin k) :
    (oddCliqueWithLeaves k).Adj (.inr i) (.inl a) ↔ a.1 = i.1 := Iff.rfl

@[simp, grind =] lemma oddCliqueWithLeaves_adj_inr_inr (k : ℕ) (i j : Fin (k - 1)) :
    (oddCliqueWithLeaves k).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

instance instDecidableRelOddCliqueWithLeavesAdj (k : ℕ) :
    DecidableRel (oddCliqueWithLeaves k).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr i => inferInstanceAs (Decidable (a.1 = i.1))
  | .inr i, .inl a => inferInstanceAs (Decidable (a.1 = i.1))
  | .inr _, .inr _ => Decidable.isFalse id

/-- `oddCliqueWithLeaves k` is connected for all `1 ≤ k`. -/
theorem oddCliqueWithLeaves_connected {k : ℕ} (hk : 1 ≤ k) :
    (oddCliqueWithLeaves k).Connected :=
  cliqueWithLeaves_connected hk (Nat.sub_le k 1)
    (oddCliqueWithLeaves_adj_inl_inl k) (oddCliqueWithLeaves_adj_inl_inr k)

/-- `oddCliqueWithLeaves k` is not a tree for `3 ≤ k`. -/
theorem not_isTree_oddCliqueWithLeaves {k : ℕ} (hk : 3 ≤ k) :
    ¬ (oddCliqueWithLeaves k).IsTree :=
  not_isTree_cliqueWithLeaves hk (oddCliqueWithLeaves_adj_inl_inl k)

/-- For `2 ≤ k`, `oddCliqueWithLeaves k` has L-Grundy domination number `2 * k - 1`. -/
theorem lGrundyDominationNumber_oddCliqueWithLeaves {k : ℕ} (hk : 2 ≤ k) :
    (oddCliqueWithLeaves k).lGrundyDominationNumber = 2 * k - 1 := by
  have hle : (oddCliqueWithLeaves k).lGrundyDominationNumber ≤ 2 * k - 1 := by
    have hcard := (oddCliqueWithLeaves k).lGrundyDominationNumber_le_natCard
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  let uLast : Fin k := ⟨k - 1, by omega⟩
  let leaves : List (Fin k ⊕ Fin (k - 1)) := (List.finRange (k - 1)).map Sum.inr
  let others : List (Fin k ⊕ Fin (k - 1)) :=
    (List.finRange (k - 1)).map fun i ↦ .inl ⟨i.1, by omega⟩
  let S : List (Fin k ⊕ Fin (k - 1)) := [.inl uLast] ++ leaves ++ others
  have hSlen : S.length = 2 * k - 1 := by
    simp [S, leaves, others]; omega
  have hSnod : S.Nodup := by
    dsimp only [S]
    rw [List.nodup_append, List.nodup_append]
    have hoth : others.Nodup := (List.nodup_finRange _).map fun a b h ↦
      Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h))
    refine ⟨⟨List.nodup_singleton _, (List.nodup_finRange _).map Sum.inr_injective, ?_⟩,
      hoth, ?_⟩
    · intro a ha b hb
      simp only [List.mem_singleton] at ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      simp [ha]
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_append, List.mem_singleton, leaves, List.mem_map] at hx
      rcases hx with rfl | ⟨j, _, rfl⟩
      · intro h
        have hv := congrArg Fin.val (Sum.inl.inj h)
        dsimp [uLast] at hv
        omega
      · simp
  have hS : (oddCliqueWithLeaves k).IsLGrundySeq S := by
    refine ⟨hSnod, fun idx ↦ ?_⟩
    rcases idx with ⟨_ | idx', hidx'⟩
    · refine ⟨.inl uLast, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
      · simp [S, mem_closedNeighborSet]
      · have hlt : j.1 < 0 := hj
        omega
    · by_cases h1 : idx' < k - 1
      · have hget : S[idx' + 1] = .inr ⟨idx', h1⟩ := by
          change (leaves ++ others)[idx']'(by simpa [S] using hidx') = _
          rw [List.getElem_append_left (by simpa [leaves] using h1)]
          simp [leaves]
        refine ⟨.inr ⟨idx', h1⟩, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hget]; exact Or.inl rfl
        · rcases j with ⟨_ | j', hj'⟩
          · have hjget : S[0] = .inl uLast := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, oddCliqueWithLeaves_adj_inl_inr]
            dsimp [uLast]
            omega
          · have hj1 : j' < k - 1 := by
              have hlt : j' + 1 < idx' + 1 := hj
              omega
            have hjget : S[j' + 1] = .inr ⟨j', hj1⟩ := by
              change (leaves ++ others)[j']'(by simpa [S] using hj') = _
              rw [List.getElem_append_left (by simpa [leaves] using hj1)]
              simp [leaves]
            rw [mem_neighborSet, Fin.getElem_fin, hjget]
            simp
      · let m : ℕ := idx' - (k - 1)
        have hm : m < k - 1 := by simp [S, leaves, others] at hidx'; omega
        have hget : S[idx' + 1] = .inl ⟨m, by omega⟩ := by
          change (leaves ++ others)[idx']'(by simpa [S] using hidx') = _
          rw [List.getElem_append_right (by simpa [leaves] using h1)]
          simp [others, leaves, m]
        refine ⟨.inr ⟨m, hm⟩, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hget, mem_closedNeighborSet, oddCliqueWithLeaves_adj_inl_inr]
          exact Or.inr rfl
        · rcases j with ⟨_ | j', hj'⟩
          · have hjget : S[0] = .inl uLast := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, oddCliqueWithLeaves_adj_inl_inr]
            dsimp [uLast]
            omega
          · by_cases hj1 : j' < k - 1
            · have hjget : S[j' + 1] = .inr ⟨j', hj1⟩ := by
                change (leaves ++ others)[j']'(by simpa [S] using hj') = _
                rw [List.getElem_append_left (by simpa [leaves] using hj1)]
                simp [leaves]
              rw [mem_neighborSet, Fin.getElem_fin, hjget]
              simp
            · have hjget : S[j' + 1] = .inl ⟨j' - (k - 1), by omega⟩ := by
                change (leaves ++ others)[j']'(by simpa [S] using hj') = _
                rw [List.getElem_append_right (by simpa [leaves] using hj1)]
                simp [others, leaves]
              rw [mem_neighborSet, Fin.getElem_fin, hjget, oddCliqueWithLeaves_adj_inl_inr]
              have hlt : j' + 1 < idx' + 1 := hj
              dsimp [m]
              omega
  have hge := hS.length_le_lGrundyDominationNumber
  rw [hSlen] at hge
  exact le_antisymm hle hge

/-- The graph on `2 * k - 2` vertices obtained from a `k`-clique by attaching one degree-1 leaf to
each of `k - 2` clique vertices. -/
@[expose] def evenCliqueWithLeaves (k : ℕ) : SimpleGraph (Fin k ⊕ Fin (k - 2)) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr i => a.1 = i.1
    | .inr i, .inl a => a.1 = i.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact h rfl
    · exact h⟩

lemma evenCliqueWithLeaves_def (k : ℕ) (x y : Fin k ⊕ Fin (k - 2)) :
    (evenCliqueWithLeaves k).Adj x y = match x, y with
      | .inl a, .inl b => a ≠ b
      | .inl a, .inr i => a.1 = i.1
      | .inr i, .inl a => a.1 = i.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma evenCliqueWithLeaves_adj_inl_inl (k : ℕ) (a b : Fin k) :
    (evenCliqueWithLeaves k).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] lemma evenCliqueWithLeaves_adj_inl_inr (k : ℕ) (a : Fin k) (i : Fin (k - 2)) :
    (evenCliqueWithLeaves k).Adj (.inl a) (.inr i) ↔ a.1 = i.1 := Iff.rfl

@[simp, grind =] lemma evenCliqueWithLeaves_adj_inr_inl (k : ℕ) (i : Fin (k - 2)) (a : Fin k) :
    (evenCliqueWithLeaves k).Adj (.inr i) (.inl a) ↔ a.1 = i.1 := Iff.rfl

@[simp, grind =] lemma evenCliqueWithLeaves_adj_inr_inr (k : ℕ) (i j : Fin (k - 2)) :
    (evenCliqueWithLeaves k).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

instance instDecidableRelEvenCliqueWithLeavesAdj (k : ℕ) :
    DecidableRel (evenCliqueWithLeaves k).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl a, .inr i => inferInstanceAs (Decidable (a.1 = i.1))
  | .inr i, .inl a => inferInstanceAs (Decidable (a.1 = i.1))
  | .inr _, .inr _ => Decidable.isFalse id

/-- `evenCliqueWithLeaves k` is connected for all `1 ≤ k`. -/
theorem evenCliqueWithLeaves_connected {k : ℕ} (hk : 1 ≤ k) :
    (evenCliqueWithLeaves k).Connected :=
  cliqueWithLeaves_connected hk (Nat.sub_le k 2)
    (evenCliqueWithLeaves_adj_inl_inl k) (evenCliqueWithLeaves_adj_inl_inr k)

/-- `evenCliqueWithLeaves k` is not a tree for `3 ≤ k`. -/
theorem not_isTree_evenCliqueWithLeaves {k : ℕ} (hk : 3 ≤ k) :
    ¬ (evenCliqueWithLeaves k).IsTree :=
  not_isTree_cliqueWithLeaves hk (evenCliqueWithLeaves_adj_inl_inl k)

/-- For `3 ≤ k`, `evenCliqueWithLeaves k` has L-Grundy domination number `2 * k - 2`. -/
theorem lGrundyDominationNumber_evenCliqueWithLeaves {k : ℕ} (hk : 3 ≤ k) :
    (evenCliqueWithLeaves k).lGrundyDominationNumber = 2 * k - 2 := by
  have hle : (evenCliqueWithLeaves k).lGrundyDominationNumber ≤ 2 * k - 2 := by
    have hcard := (evenCliqueWithLeaves k).lGrundyDominationNumber_le_natCard
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
    omega
  let uPen : Fin k := ⟨k - 2, by omega⟩
  let uLast : Fin k := ⟨k - 1, by omega⟩
  let leaves : List (Fin k ⊕ Fin (k - 2)) := (List.finRange (k - 2)).map Sum.inr
  let others : List (Fin k ⊕ Fin (k - 2)) :=
    (List.finRange (k - 2)).map fun i ↦ .inl ⟨i.1, by omega⟩
  let S : List (Fin k ⊕ Fin (k - 2)) := [.inl uPen, .inl uLast] ++ leaves ++ others
  have hSlen : S.length = 2 * k - 2 := by
    simp [S, leaves, others]; omega
  have hSnod : S.Nodup := by
    dsimp only [S]
    rw [List.nodup_append, List.nodup_append]
    have hpen_last : uPen ≠ uLast := by simp [uPen, uLast, Fin.ext_iff]; omega
    have hoth : others.Nodup := (List.nodup_finRange _).map fun a b h ↦
      Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h))
    refine ⟨⟨by simp [hpen_last], (List.nodup_finRange _).map Sum.inr_injective, ?_⟩,
      hoth, ?_⟩
    · intro a ha b hb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp
    · intro x hx y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, leaves,
        List.mem_map] at hx
      rcases hx with (rfl | rfl) | ⟨j, _, rfl⟩
      · intro h
        have hv := congrArg Fin.val (Sum.inl.inj h)
        dsimp [uPen] at hv
        omega
      · intro h
        have hv := congrArg Fin.val (Sum.inl.inj h)
        dsimp [uLast] at hv
        omega
      · simp
  have hS : (evenCliqueWithLeaves k).IsLGrundySeq S := by
    refine ⟨hSnod, fun idx ↦ ?_⟩
    rcases idx with ⟨_ | _ | idx', hidx'⟩
    · refine ⟨.inl uPen, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
      · simp [S, mem_closedNeighborSet]
      · have hlt : j.1 < 0 := hj
        omega
    · refine ⟨.inl uPen, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
      · have hget : S[1] = .inl uLast := rfl
        rw [Fin.getElem_fin, hget, mem_closedNeighborSet, evenCliqueWithLeaves_adj_inl_inl]
        refine Or.inr ?_
        simp [uLast, uPen, Fin.ext_iff]
        omega
      · have hlt : j.1 < 1 := hj
        have hj0 : j.1 = 0 := by omega
        have hjget : S[j] = .inl uPen := by simp [S, hj0]
        rw [mem_neighborSet, hjget]
        exact (evenCliqueWithLeaves k).loopless.irrefl _
    · by_cases h2 : idx' < k - 2
      · have hget : S[idx' + 2] = .inr ⟨idx', h2⟩ := by
          change (leaves ++ others)[idx']'(by simpa [S] using hidx') = _
          rw [List.getElem_append_left (by simpa [leaves] using h2)]
          simp [leaves]
        refine ⟨.inr ⟨idx', h2⟩, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hget]; exact Or.inl rfl
        · rcases j with ⟨_ | _ | j', hj'⟩
          · have hjget : S[0] = .inl uPen := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, evenCliqueWithLeaves_adj_inl_inr]
            dsimp [uPen]
            omega
          · have hjget : S[1] = .inl uLast := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, evenCliqueWithLeaves_adj_inl_inr]
            dsimp [uLast]
            omega
          · have hj2 : j' < k - 2 := by
              have hlt : j' + 2 < idx' + 2 := hj
              omega
            have hjget : S[j' + 2] = .inr ⟨j', hj2⟩ := by
              change (leaves ++ others)[j']'(by simpa [S] using hj') = _
              rw [List.getElem_append_left (by simpa [leaves] using hj2)]
              simp [leaves]
            rw [mem_neighborSet, Fin.getElem_fin, hjget]
            simp
      · let m : ℕ := idx' - (k - 2)
        have hm : m < k - 2 := by simp [S, leaves, others] at hidx'; omega
        have hget : S[idx' + 2] = .inl ⟨m, by omega⟩ := by
          change (leaves ++ others)[idx']'(by simpa [S] using hidx') = _
          rw [List.getElem_append_right (by simpa [leaves] using h2)]
          simp [others, leaves, m]
        refine ⟨.inr ⟨m, hm⟩, (mem_lGrundyFootprint_iff ..).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
        · rw [Fin.getElem_fin, hget, mem_closedNeighborSet, evenCliqueWithLeaves_adj_inl_inr]
          exact Or.inr rfl
        · rcases j with ⟨_ | _ | j', hj'⟩
          · have hjget : S[0] = .inl uPen := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, evenCliqueWithLeaves_adj_inl_inr]
            dsimp [uPen]
            omega
          · have hjget : S[1] = .inl uLast := rfl
            rw [mem_neighborSet, Fin.getElem_fin, hjget, evenCliqueWithLeaves_adj_inl_inr]
            dsimp [uLast]
            omega
          · by_cases hj2 : j' < k - 2
            · have hjget : S[j' + 2] = .inr ⟨j', hj2⟩ := by
                change (leaves ++ others)[j']'(by simpa [S] using hj') = _
                rw [List.getElem_append_left (by simpa [leaves] using hj2)]
                simp [leaves]
              rw [mem_neighborSet, Fin.getElem_fin, hjget]
              simp
            · have hjget : S[j' + 2] = .inl ⟨j' - (k - 2), by omega⟩ := by
                change (leaves ++ others)[j']'(by simpa [S] using hj') = _
                rw [List.getElem_append_right (by simpa [leaves] using hj2)]
                simp [others, leaves]
              rw [mem_neighborSet, Fin.getElem_fin, hjget, evenCliqueWithLeaves_adj_inl_inr]
              have hlt : j' + 2 < idx' + 2 := hj
              dsimp [m]
              omega
  have hge := hS.length_le_lGrundyDominationNumber
  rw [hSlen] at hge
  exact le_antisymm hle hge

end CliqueWithLeaves

/-! ### 3. Exact Order Classification and Counterexamples for Non-Tree Full-Order Graphs -/

section OrderClassification

/-- Every simple graph on `Fin 1` is a tree, refuting the existence of a non-tree graph of order
`1` in the unrestricted statement of the full-order non-tree corollary. -/
theorem isTree_fin_one (G : SimpleGraph (Fin 1)) : G.IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · rw [Fin.eq_zero u, Fin.eq_zero v]
  · intro u p hp
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | @cons _ w _ hadj _ =>
      have : w = u := by rw [Fin.eq_zero w, Fin.eq_zero u]
      exact G.ne_of_adj hadj this.symm

/-- Negation of the unrestricted statement of Corollary ``: at `n = 1`
every simple graph on `Fin 1` is a tree, so no non-tree graph of order `1` exists. -/
theorem not_forall_exists_nonTree_lGrundyDominationNumber_eq :
    ¬ ∀ n : ℕ, ∃ G : SimpleGraph (Fin n), ¬ G.IsTree ∧ G.lGrundyDominationNumber = n := by
  intro h
  obtain ⟨G, hnt, _⟩ := h 1
  exact hnt (isTree_fin_one G)

/-- No connected non-tree graph of order at most `3` has L-Grundy domination number equal to its
number of vertices. -/
theorem not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three
    {n : ℕ} (hn : n ≤ 3) :
    ¬ ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ G.IsTree ∧ G.lGrundyDominationNumber = n := by
  rintro ⟨G, hconn, hntree, hgamma⟩
  match n with
  | 0 => exact absurd hconn.nonempty (by simp)
  | 1 => exact hntree (isTree_fin_one G)
  | 2 =>
    apply hntree
    refine ⟨hconn, ?_⟩
    intro u p hp
    have hlen : p.length ≤ 2 := by
      have hsub := hp.support_nodup.length_le_card
      simp only [List.length_tail, Walk.length_support, Nat.add_one_sub_one,
        Fintype.card_fin] at hsub
      exact hsub
    have hthree := hp.three_le_length
    omega
  | 3 =>
    have htop : G = ⊤ := by
      ext u v
      refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
      by_contra hnadj
      have hacyc : G.IsAcyclic := by
        intro w p hp
        have hlen : p.length = 3 := by
          have h1 := hp.support_nodup.length_le_card
          simp only [List.length_tail, Walk.length_support, Nat.add_one_sub_one,
            Fintype.card_fin] at h1
          have h2 := hp.three_le_length
          omega
        match p with
        | .cons h₁ (.cons h₂ (.cons h₃ .nil)) =>
          rename_i b c
          have hwb : w ≠ b := G.ne_of_adj h₁
          have hbc : b ≠ c := G.ne_of_adj h₂
          have hcw : c ≠ w := G.ne_of_adj h₃
          have hwbc : ({w, b, c} : Finset (Fin 3)) = {0, 1, 2} := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_insert_of_notMem (by simp [hwb, hcw.symm]),
              Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
            rfl
          have hmem : ∀ z : Fin 3, z = w ∨ z = b ∨ z = c := fun z ↦ by
            have hz : z ∈ ({w, b, c} : Finset (Fin 3)) := by rw [hwbc]; fin_cases z <;> simp
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
          rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
          · exact huv rfl
          · exact hnadj h₁
          · exact hnadj h₃.symm
          · exact hnadj h₁.symm
          · exact huv rfl
          · exact hnadj h₂
          · exact hnadj h₃
          · exact hnadj h₂.symm
          · exact huv rfl
      exact hntree ⟨hconn, hacyc⟩
    rw [htop, lGrundyDominationNumber_top] at hgamma
    omega
  | n + 4 => exact absurd hn (by omega)

private lemma exists_connected_nonTree_of_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hntree : ¬ G.IsTree)
    (hgamma : G.lGrundyDominationNumber = Fintype.card V) {n : ℕ} (hn : Fintype.card V = n) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ ¬ H.IsTree ∧ H.lGrundyDominationNumber = n := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  let H : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g H := ⟨e, fun {a b} ↦ by simp [H]⟩
  exact ⟨H, iso.connected_iff.mp hconn, fun ht ↦ hntree (iso.isTree_iff.mpr ht),
    iso.lGrundyDominationNumber_eq.symm.trans (hgamma.trans hn)⟩

/-- For every `n ≥ 4`, there exists a connected non-tree simple graph on `n` vertices with
$\gamma_{\mathrm{gr}}^L(G) = n$. -/
theorem exists_connected_nonTree_lGrundyDominationNumber_eq :
    ∀ n : ℕ, 4 ≤ n →
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ G.IsTree ∧ G.lGrundyDominationNumber = n := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · let k : ℕ := m + 1
    have hk : 3 ≤ k := by omega
    have hcard : Fintype.card (Fin k ⊕ Fin (k - 2)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    exact exists_connected_nonTree_of_card_eq
      (evenCliqueWithLeaves_connected (by omega))
      (not_isTree_evenCliqueWithLeaves hk)
      (by
        rw [lGrundyDominationNumber_evenCliqueWithLeaves hk, hcard]
        omega)
      hcard
  · let k : ℕ := m + 1
    have hk : 3 ≤ k := by omega
    have hcard : Fintype.card (Fin k ⊕ Fin (k - 1)) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    exact exists_connected_nonTree_of_card_eq
      (oddCliqueWithLeaves_connected (by omega))
      (not_isTree_oddCliqueWithLeaves hk)
      (by
        rw [lGrundyDominationNumber_oddCliqueWithLeaves (by omega), hcard]
        omega)
      hcard

/-- For every `n ≠ 1`, there exists a (possibly disconnected when `n ∈ {0, 2, 3}`) non-tree
simple graph on `n` vertices with $\gamma_{\mathrm{gr}}^L(G) = n$. -/
theorem exists_nonTree_lGrundyDominationNumber_eq_of_ne_one :
    ∀ n : ℕ, n ≠ 1 → ∃ G : SimpleGraph (Fin n), ¬ G.IsTree ∧ G.lGrundyDominationNumber = n := by
  intro n hn
  by_cases hn4 : 4 ≤ n
  · obtain ⟨G, _, hnt, hg⟩ := exists_connected_nonTree_lGrundyDominationNumber_eq n hn4
    exact ⟨G, hnt, hg⟩
  · refine ⟨(⊥ : SimpleGraph (Fin n)), fun htree ↦ ?_, ?_⟩
    · match n with
      | 0 => exact absurd htree.connected.nonempty (by simp)
      | 1 => exact hn rfl
      | 2 =>
        have hreach := htree.connected (0 : Fin 2) (1 : Fin 2)
        rcases hreach with ⟨w⟩
        cases w with
        | cons hadj _ => exact hadj
      | 3 =>
        have hreach := htree.connected (0 : Fin 3) (1 : Fin 3)
        rcases hreach with ⟨w⟩
        cases w with
        | cons hadj _ => exact hadj
      | _ + 4 => exact absurd hn4 (by omega)
    · simpa [Nat.card_eq_fintype_card] using lGrundyDominationNumber_bot (V := Fin n)

end OrderClassification

end Papers.arxiv_2108_12264
