module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moharram N. Iradmusa, "Counterexamples to a
   conjecture on matching Kneser graphs", arXiv:2107.04998, https://arxiv.org/abs/2107.04998.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Combinatorics.Ramsey.StahlMatching
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Matching Kneser Graphs, Matching Extremal Numbers, and the Alishahi–Hajiabolhassan Conjecture

This module formalizes the foundational definitions and background results from the opening section
and abstract of Moharram N. Iradmusa, *"Counterexamples to a conjecture on matching Kneser graphs"*
(`arXiv:2107.04998`).

## Main declarations

- `Papers.arxiv_2107_04998.matchingKneserGraph`,
  `Papers.arxiv_2107_04998.matchingKneserGraphIso`,
  `Papers.arxiv_2107_04998.matchingKneserGraph_cliqueUnion_two_iso`:
  the matching Kneser graph $\mathrm{KG}(G, rK_2)$ whose vertices are $r$-matchings in `G` and
  whose edges join edge-disjoint $r$-matchings, together with graph-isomorphism functoriality and
  $\mathrm{KG}(n K_2, r K_2) \cong \mathrm{KG}(n, r)$.
- `Papers.arxiv_2107_04998.hasMatchingOfSize_iff_cliqueUnion_two_isContained`,
  `Papers.arxiv_2107_04998.matchingExtremalNumber`,
  `Papers.arxiv_2107_04998.matchingExtremalNumber_eq_sSup_not_isContained`:
  the matching extremal number $\mathrm{ex}(G, rK_2)$ (maximum number of edges in a spanning
  subgraph of `G` with no matching of size `r`) and its equivalence with avoiding $r K_2$.
- `Papers.arxiv_2107_04998.chromaticNumber_matchingKneserGraph_le`:
  the greedy coloring upper bound $\chi(\mathrm{KG}(G, rK_2)) \le |E(G)| - \mathrm{ex}(G, rK_2)$
  for $r \ge 1$.
- `Papers.arxiv_2107_04998.AlishahiHajiabolhassanConjecture`:
  the conjecture of Alishahi and Hajiabolhassan (2020) that
  $\chi(\mathrm{KG}(G, rK_2)) = |E(G)| - \mathrm{ex}(G, rK_2)$ for every finite connected graph `G`
  and integer $r \ge 2$.

## Source correspondence

- `main.tex` lines 29–41 (`arXiv:2107.04998`, abstract, matching
  Kneser graph $\mathrm{KG}(G, rK_2)$, $\mathrm{KG}(n K_2, r K_2) \cong \mathrm{KG}(n, r)$, greedy
  coloring bound, and the Alishahi–Hajiabolhassan conjecture).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04998

open SimpleGraph

section MatchingKneserGraph

variable {U V W : Type*}

/-- The **matching Kneser graph** `KG(G, rK_2)` of a simple graph `G`: its vertices are the
`r`-element matching edge finsets of `G`, and two vertices are adjacent iff they are distinct and
edge-disjoint (`M ≠ N ∧ Disjoint M.1 N.1`). -/
@[expose]
def matchingKneserGraph (G : SimpleGraph V) (r : ℕ) :
    SimpleGraph { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r } where
  Adj M N := M ≠ N ∧ Disjoint M.1 N.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `matchingKneserGraph`. -/
theorem matchingKneserGraph_def (G : SimpleGraph V) (r : ℕ) :
    (matchingKneserGraph G r).Adj = fun M N ↦ M ≠ N ∧ Disjoint M.1 N.1 :=
  rfl

/-- Logical characterization of adjacency in `matchingKneserGraph`. -/
@[simp, grind =]
theorem matchingKneserGraph_adj (G : SimpleGraph V) (r : ℕ)
    (M N : { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r }) :
    (matchingKneserGraph G r).Adj M N ↔ M ≠ N ∧ Disjoint M.1 N.1 :=
  Iff.rfl

/-- For `1 ≤ r`, two `r`-matchings are adjacent in `matchingKneserGraph G r` iff they are
edge-disjoint. -/
theorem matchingKneserGraph_adj_iff_disjoint (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r)
    (M N : { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r }) :
    (matchingKneserGraph G r).Adj M N ↔ Disjoint M.1 N.1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  have hcard := M.2.2
  rw [Disjoint.eq_bot_of_self h, Finset.bot_eq_empty, Finset.card_empty] at hcard
  omega

/-- Decidable adjacency instance for `matchingKneserGraph G r` when `[DecidableEq V]`. -/
instance instDecidableRelMatchingKneserGraphAdj [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    DecidableRel (matchingKneserGraph G r).Adj :=
  fun M N ↦ inferInstanceAs (Decidable (M ≠ N ∧ Disjoint M.1 N.1))

/-- At `r = 0`, `matchingKneserGraph G 0` is edgeless (`⊥`) with unique vertex `∅`. -/
@[simp, grind =]
theorem matchingKneserGraph_zero (G : SimpleGraph V) : matchingKneserGraph G 0 = ⊥ := by
  ext M N
  simp only [matchingKneserGraph_adj, bot_adj, iff_false, not_and]
  intro hne
  exact absurd (Subtype.ext ((Finset.card_eq_zero.mp M.2.2).trans
    (Finset.card_eq_zero.mp N.2.2).symm)) hne

/-- A graph isomorphism `e : G ≃g H` induces a graph isomorphism
`matchingKneserGraph G r ≃g matchingKneserGraph H r`. -/
@[expose]
def matchingKneserGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    matchingKneserGraph G r ≃g matchingKneserGraph H r where
  toFun M :=
    ⟨M.1.map e.toEquiv.toEmbedding.sym2Map, by
      refine ⟨?_, by simp [M.2.2]⟩
      simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (M.1 : Set (Sym2 V))).mpr M.2.1⟩
  invFun N :=
    ⟨N.1.map e.symm.toEquiv.toEmbedding.sym2Map, by
      refine ⟨?_, by simp [N.2.2]⟩
      simpa [Finset.coe_map] using
        (e.symm.isMatchingSet_image_iff (N.1 : Set (Sym2 W))).mpr N.2.1⟩
  left_inv M := by
    apply Subtype.ext
    dsimp only
    rw [Finset.map_map]
    ext x
    simp [Sym2.map_map]
  right_inv N := by
    apply Subtype.ext
    dsimp only
    rw [Finset.map_map]
    ext y
    simp [Sym2.map_map]
  map_rel_iff' {M N} := by
    have hdisj : Disjoint (M.1.map e.toEquiv.toEmbedding.sym2Map)
        (N.1.map e.toEquiv.toEmbedding.sym2Map) ↔ Disjoint M.1 N.1 :=
      Finset.disjoint_map e.toEquiv.toEmbedding.sym2Map
    have hne : (⟨M.1.map e.toEquiv.toEmbedding.sym2Map, by
          refine ⟨?_, by simp [M.2.2]⟩
          simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (M.1 : Set (Sym2 V))).mpr M.2.1⟩ :
          { P : Finset (Sym2 W) // H.IsMatchingSet (P : Set (Sym2 W)) ∧ P.card = r }) ≠
        ⟨N.1.map e.toEquiv.toEmbedding.sym2Map, by
          refine ⟨?_, by simp [N.2.2]⟩
          simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (N.1 : Set (Sym2 V))).mpr N.2.1⟩ ↔
        M ≠ N := by
      simp only [ne_eq, Subtype.ext_iff, Finset.map_inj]
    dsimp only [matchingKneserGraph, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [hne, hdisj]

@[simp, grind =]
theorem matchingKneserGraphIso_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (M : { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r }) :
    (matchingKneserGraphIso e r M).1 = M.1.map e.toEquiv.toEmbedding.sym2Map :=
  rfl

@[simp, grind =]
theorem matchingKneserGraphIso_symm_apply_val {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ)
    (N : { N : Finset (Sym2 W) // H.IsMatchingSet (N : Set (Sym2 W)) ∧ N.card = r }) :
    ((matchingKneserGraphIso e r).symm N).1 = N.1.map e.symm.toEquiv.toEmbedding.sym2Map :=
  rfl

@[simp, grind =]
theorem matchingKneserGraphIso_refl (G : SimpleGraph V) (r : ℕ) :
    matchingKneserGraphIso (Iso.refl : G ≃g G) r = Iso.refl := by
  ext M e
  simp

@[simp, grind =]
theorem matchingKneserGraphIso_trans {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (e₁ : G ≃g H) (e₂ : H ≃g K) (r : ℕ) :
    matchingKneserGraphIso (e₁.trans e₂) r =
      (matchingKneserGraphIso e₁ r).trans (matchingKneserGraphIso e₂ r) := by
  ext M e
  simp [Finset.map_map, Sym2.map_map]

private def cliqueUnionPairEdge (n : ℕ) :
    Fin n ↪ Sym2 (Σ _ : Fin n, Fin 2) where
  toFun i := s(⟨i, 0⟩, ⟨i, 1⟩)
  inj' i j h := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg Sigma.fst h1
    · exact congrArg Sigma.fst h1

private lemma cliqueUnion_two_mem_edgeSet_iff {n : ℕ} {e : Sym2 (Σ _ : Fin n, Fin 2)} :
    e ∈ (cliqueUnion (fun _ : Fin n ↦ 2)).edgeSet ↔ ∃ i : Fin n, cliqueUnionPairEdge n i = e := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, cliqueUnion_adj]
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  constructor
  · rintro ⟨hne, hij⟩
    dsimp only at hij
    subst hij
    refine ⟨i, ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  · rintro ⟨k, hk⟩
    change (s(⟨k, 0⟩, ⟨k, 1⟩) : Sym2 (Σ _ : Fin n, Fin 2)) = s(⟨i, a⟩, ⟨j, b⟩) at hk
    rw [Sym2.eq_iff] at hk
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2
      exact ⟨by simp, rfl⟩
    · cases h1; cases h2
      exact ⟨by simp, rfl⟩

/-- **Matching Kneser generalization of the classical Kneser graph**:
$\mathrm{KG}(n K_2, r K_2) \cong \mathrm{KG}(n, r)$. -/
noncomputable def matchingKneserGraph_cliqueUnion_two_iso (n r : ℕ) :
    matchingKneserGraph (cliqueUnion (fun _ : Fin n ↦ 2)) r ≃g kneserGraph (Fin n) r where
  toFun M :=
    ⟨M.1.preimage (cliqueUnionPairEdge n) (cliqueUnionPairEdge n).injective.injOn, by
      have hcard :
          (M.1.preimage (cliqueUnionPairEdge n)
            (cliqueUnionPairEdge n).injective.injOn).card = M.1.card := by
        rw [Finset.card_preimage, Finset.filter_eq_self.mpr]
        intro e he
        exact cliqueUnion_two_mem_edgeSet_iff.mp (M.2.1.1 he)
      exact hcard.trans M.2.2⟩
  invFun s :=
    ⟨s.1.map (cliqueUnionPairEdge n), by
      refine ⟨⟨?_, ?_⟩, by simp [s.2]⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
        exact cliqueUnion_two_mem_edgeSet_iff.mpr ⟨i, rfl⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
        have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        change v ∈ s(⟨i₁, 0⟩, ⟨i₁, 1⟩) at hv₁
        change v ∈ s(⟨i₂, 0⟩, ⟨i₂, 1⟩) at hv₂
        rw [Sym2.mem_iff] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> exact hij (congrArg Sigma.fst h)⟩
  left_inv M := by
    apply Subtype.ext
    ext e
    simp only [Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro he
      obtain ⟨i, rfl⟩ := cliqueUnion_two_mem_edgeSet_iff.mp (M.2.1.1 he)
      exact ⟨i, he, rfl⟩
  right_inv s := by
    apply Subtype.ext
    ext i
    simp
  map_rel_iff' {M N} := by
    have hinj := (cliqueUnionPairEdge n).injective
    have hdisj : Disjoint
        (M.1.preimage (cliqueUnionPairEdge n) hinj.injOn)
        (N.1.preimage (cliqueUnionPairEdge n) hinj.injOn) ↔ Disjoint M.1 N.1 := by
      simp only [Finset.disjoint_left, Finset.mem_preimage]
      constructor
      · intro h e heM heN
        obtain ⟨i, rfl⟩ := cliqueUnion_two_mem_edgeSet_iff.mp (M.2.1.1 heM)
        exact h heM heN
      · intro h i hiM hiN
        exact h hiM hiN
    have hne : (⟨M.1.preimage (cliqueUnionPairEdge n) hinj.injOn, by
          have hcard : (M.1.preimage (cliqueUnionPairEdge n) hinj.injOn).card = M.1.card := by
            rw [Finset.card_preimage, Finset.filter_eq_self.mpr]
            exact fun e he ↦ cliqueUnion_two_mem_edgeSet_iff.mp (M.2.1.1 he)
          exact hcard.trans M.2.2⟩ : { s : Finset (Fin n) // s.card = r }) ≠
        ⟨N.1.preimage (cliqueUnionPairEdge n) hinj.injOn, by
          have hcard : (N.1.preimage (cliqueUnionPairEdge n) hinj.injOn).card = N.1.card := by
            rw [Finset.card_preimage, Finset.filter_eq_self.mpr]
            exact fun e he ↦ cliqueUnion_two_mem_edgeSet_iff.mp (N.2.1.1 he)
          exact hcard.trans N.2.2⟩ ↔ M ≠ N := by
      simp only [ne_eq, Subtype.ext_iff]
      constructor
      · intro h hMN
        apply h
        ext i
        simp [hMN]
      · intro hMN hpre
        apply hMN
        ext e
        constructor
        · intro he
          obtain ⟨i, rfl⟩ := cliqueUnion_two_mem_edgeSet_iff.mp (M.2.1.1 he)
          have hmem := Finset.ext_iff.mp hpre i
          rw [Finset.mem_preimage, Finset.mem_preimage] at hmem
          exact hmem.mp he
        · intro he
          obtain ⟨i, rfl⟩ := cliqueUnion_two_mem_edgeSet_iff.mp (N.2.1.1 he)
          have hmem := Finset.ext_iff.mp hpre i
          rw [Finset.mem_preimage, Finset.mem_preimage] at hmem
          exact hmem.mpr he
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [kneserGraph_adj, matchingKneserGraph_adj, hne, hdisj]

@[simp, grind =]
theorem mem_matchingKneserGraph_cliqueUnion_two_iso_apply (n r : ℕ)
    (M : { M : Finset (Sym2 (Σ _ : Fin n, Fin 2)) //
      (cliqueUnion (fun _ : Fin n ↦ 2)).IsMatchingSet (M : Set (Sym2 (Σ _ : Fin n, Fin 2))) ∧
        M.card = r })
    (i : Fin n) :
    i ∈ (matchingKneserGraph_cliqueUnion_two_iso n r M).1 ↔
      s((⟨i, 0⟩ : Σ _ : Fin n, Fin 2), ⟨i, 1⟩) ∈ M.1 := by
  simp only [matchingKneserGraph_cliqueUnion_two_iso, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
    Finset.mem_preimage]
  rfl

@[simp, grind =]
theorem matchingKneserGraph_cliqueUnion_two_iso_symm_apply_val (n r : ℕ)
    (S : { s : Finset (Fin n) // s.card = r }) :
    ((matchingKneserGraph_cliqueUnion_two_iso n r).symm S).1 =
      S.1.image (fun i : Fin n ↦ s((⟨i, 0⟩ : Σ _ : Fin n, Fin 2), ⟨i, 1⟩)) := by
  ext e
  simp only [matchingKneserGraph_cliqueUnion_two_iso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk,
    Finset.mem_map, Finset.mem_image]
  rfl

end MatchingKneserGraph

section MatchingExtremalNumber

variable {V : Type*}

/-- A graph `G` has a matching of size `r` (`G.HasMatchingOfSize r`) iff it contains the canonical
`r`-edge matching graph `cliqueUnion (fun _ : Fin r ↦ 2)`. -/
theorem hasMatchingOfSize_iff_cliqueUnion_two_isContained {G : SimpleGraph V} {r : ℕ} :
    G.HasMatchingOfSize r ↔ cliqueUnion (fun _ : Fin r ↦ 2) ⊑ G := by
  classical
  rw [hasMatchingOfSize_iff, cliqueUnion_two_isContained_iff]
  constructor
  · rintro ⟨M, hM, hcard⟩
    let e : Fin r ≃ M := (Fintype.equivFinOfCardEq ((Fintype.card_coe M).trans hcard)).symm
    have hrep : ∀ x : Sym2 V, ∃ a b : V, s(a, b) = x := fun x ↦ by
      induction x using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    let f : Fin r → V := fun i ↦ (hrep (e i).1).choose
    let g : Fin r → V := fun i ↦ (hrep (e i).1).choose_spec.choose
    have hp : ∀ i : Fin r, s(f i, g i) = (e i).1 :=
      fun i ↦ (hrep (e i).1).choose_spec.choose_spec
    refine ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have he_ne : (e i).1 ≠ (e j).1 := fun h ↦ hne (e.injective (Subtype.ext h))
      have hdisj := hM.2 (e i).2 (e j).2 he_ne
      have hi : f i ∈ ((e i).1 : Set V) := by
        rw [← hp i]
        exact Sym2.mem_iff.mpr (Or.inl rfl)
      have hj : f i ∈ ((e j).1 : Set V) := by
        rw [hij, ← hp j]
        exact Sym2.mem_iff.mpr (Or.inl rfl)
      exact Set.disjoint_left.mp hdisj hi hj
    · intro i j hij
      by_contra hne
      have he_ne : (e i).1 ≠ (e j).1 := fun h ↦ hne (e.injective (Subtype.ext h))
      have hdisj := hM.2 (e i).2 (e j).2 he_ne
      have hi : g i ∈ ((e i).1 : Set V) := by
        rw [← hp i]
        exact Sym2.mem_iff.mpr (Or.inr rfl)
      have hj : g i ∈ ((e j).1 : Set V) := by
        rw [hij, ← hp j]
        exact Sym2.mem_iff.mpr (Or.inr rfl)
      exact Set.disjoint_left.mp hdisj hi hj
    · intro i j hij
      by_cases heq : i = j
      · subst heq
        have hadj : G.Adj (f i) (g i) := by
          rw [← G.mem_edgeSet, hp i]
          exact hM.1 (e i).2
        exact G.ne_of_adj hadj hij
      · have he_ne : (e i).1 ≠ (e j).1 := fun h ↦ heq (e.injective (Subtype.ext h))
        have hdisj := hM.2 (e i).2 (e j).2 he_ne
        have hi : f i ∈ ((e i).1 : Set V) := by
          rw [← hp i]
          exact Sym2.mem_iff.mpr (Or.inl rfl)
        have hj : f i ∈ ((e j).1 : Set V) := by
          rw [hij, ← hp j]
          exact Sym2.mem_iff.mpr (Or.inr rfl)
        exact Set.disjoint_left.mp hdisj hi hj
    · intro i
      rw [← G.mem_edgeSet, hp i]
      exact hM.1 (e i).2
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    let pair : Fin r ↪ Sym2 V :=
      { toFun := fun i ↦ s(f i, g i)
        inj' := fun i j h ↦ by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hf h1
          · exact absurd h1 (hfg i j) }
    refine ⟨Finset.univ.map pair, ⟨?_, ?_⟩, by simp⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
      exact hadj i
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      have hij : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      change v ∈ s(f i₁, g i₁) at hv₁
      change v ∈ s(f i₂, g i₂) at hv₂
      rw [Sym2.mem_iff] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact hij (hf h)
      · exact hfg i₁ i₂ h
      · exact hfg i₂ i₁ h.symm
      · exact hij (hg h)

/-- The **matching extremal number** $\mathrm{ex}(G, rK_2)$ of a simple graph `G`: the maximum
cardinality `H.edgeSet.ncard` over all spanning subgraphs `H ≤ G` containing no matching of size
`r`. -/
@[expose]
noncomputable def matchingExtremalNumber (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧ H.edgeSet.ncard = m }

/-- Definitional expansion of `matchingExtremalNumber`. -/
theorem matchingExtremalNumber_def (G : SimpleGraph V) (r : ℕ) :
    matchingExtremalNumber G r =
      sSup { m : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧ H.edgeSet.ncard = m } :=
  rfl

/-- The matching extremal number `matchingExtremalNumber G r` equals the supremum of
`H.edgeSet.ncard` over all spanning subgraphs `H ≤ G` that do not contain the canonical `r`-edge
matching graph `cliqueUnion (fun _ : Fin r ↦ 2)`. -/
theorem matchingExtremalNumber_eq_sSup_not_isContained (G : SimpleGraph V) (r : ℕ) :
    matchingExtremalNumber G r =
      sSup { m : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
        ¬ cliqueUnion (fun _ : Fin r ↦ 2) ⊑ H ∧ H.edgeSet.ncard = m } := by
  simp_rw [← hasMatchingOfSize_iff_cliqueUnion_two_isContained]
  rfl

private lemma bddAbove_matchingExtremalSet [Finite V] (G : SimpleGraph V) (r : ℕ) :
    BddAbove { m : ℕ |
      ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧ H.edgeSet.ncard = m } := by
  refine ⟨G.edgeSet.ncard, ?_⟩
  rintro m ⟨H, hHG, -, rfl⟩
  exact Set.ncard_le_ncard (edgeSet_mono hHG) (Set.toFinite G.edgeSet)

/-- For any finite simple graph `G`, `matchingExtremalNumber G r ≤ G.edgeSet.ncard`. -/
theorem matchingExtremalNumber_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (r : ℕ) :
    matchingExtremalNumber G r ≤ G.edgeSet.ncard := by
  by_cases hne :
      ({ m : ℕ |
        ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧ H.edgeSet.ncard = m } :
        Set ℕ).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨_, hHG, _, rfl⟩
    exact Set.ncard_le_ncard (edgeSet_mono hHG) (Set.toFinite G.edgeSet)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [matchingExtremalNumber_def, hne, csSup_empty]
    exact Nat.zero_le _

/-- For `1 ≤ r` and a finite simple graph `G`, `G` has a subgraph `H ≤ G` with no `r`-matching and
`H.edgeSet.ncard = matchingExtremalNumber G r`. -/
theorem exists_le_not_hasMatchingOfSize_ncard_edgeSet_eq [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧
      H.edgeSet.ncard = matchingExtremalNumber G r := by
  have hbot : 0 ∈ { m : ℕ |
      ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧ H.edgeSet.ncard = m } := by
    refine ⟨⊥, bot_le, ?_, by simp⟩
    rintro ⟨M, hM, rfl⟩
    have hMempty : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      have he' := hM.1 he
      simp at he'
    simp [hMempty] at hr
  exact Nat.sSup_mem ⟨0, hbot⟩ (bddAbove_matchingExtremalSet G r)

/-- Any subgraph `H ≤ G` of a finite simple graph avoiding `r`-matchings satisfies
`H.edgeSet.ncard ≤ matchingExtremalNumber G r`. -/
theorem ncard_edgeSet_le_matchingExtremalNumber_of_not_hasMatchingOfSize [Finite V]
    {G H : SimpleGraph V} {r : ℕ} (hHG : H ≤ G) (hno : ¬ H.HasMatchingOfSize r) :
    H.edgeSet.ncard ≤ matchingExtremalNumber G r :=
  le_csSup (bddAbove_matchingExtremalSet G r) ⟨H, hHG, hno, rfl⟩

/-- For a finite simple graph `G` and `1 ≤ r`, `matchingExtremalNumber G r ≤ k` holds iff every
spanning subgraph `H ≤ G` avoiding `r`-matchings satisfies `H.edgeSet.ncard ≤ k`. -/
theorem matchingExtremalNumber_le_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} (hr : 1 ≤ r) :
    matchingExtremalNumber G r ≤ k ↔
      ∀ H : SimpleGraph V, H ≤ G → ¬ H.HasMatchingOfSize r → H.edgeSet.ncard ≤ k := by
  refine ⟨fun h H hHG hno ↦
      (ncard_edgeSet_le_matchingExtremalNumber_of_not_hasMatchingOfSize hHG hno).trans h,
    fun h ↦ ?_⟩
  obtain ⟨H, hHG, hno, hcard⟩ := exists_le_not_hasMatchingOfSize_ncard_edgeSet_eq G hr
  exact hcard ▸ h H hHG hno

/-- **Greedy coloring upper bound** (Alishahi–Hajiabolhassan 2020): for every finite simple graph
`G` and every integer `r ≥ 1`,
$\chi(\mathrm{KG}(G, rK_2)) \le |E(G)| - \mathrm{ex}(G, rK_2)$. -/
theorem chromaticNumber_matchingKneserGraph_le [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) :
    (matchingKneserGraph G r).chromaticNumber ≤
      ((G.edgeSet.ncard - matchingExtremalNumber G r : ℕ) : ℕ∞) := by
  classical
  obtain ⟨H, hHG, hno, hHcard⟩ := exists_le_not_hasMatchingOfSize_ncard_edgeSet_eq G hr
  have hex_edge : ∀ M : { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r },
      ∃ e : Sym2 V, e ∈ M.1 ∧ e ∈ G.edgeSet \ H.edgeSet := by
    intro M
    by_contra! hall
    apply hno
    refine ⟨M.1, ⟨fun e he ↦ ?_, M.2.1.2⟩, M.2.2⟩
    have heG : e ∈ G.edgeSet := M.2.1.1 he
    by_contra heH
    exact hall e he ⟨heG, heH⟩
  let col : { M : Finset (Sym2 V) // G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = r } →
      ↥(G.edgeSet \ H.edgeSet) :=
    fun M ↦ ⟨(hex_edge M).choose, (hex_edge M).choose_spec.2⟩
  let C : (matchingKneserGraph G r).Coloring ↥(G.edgeSet \ H.edgeSet) :=
    Coloring.mk col fun {M N} hadj hcol ↦ by
      have heM : (hex_edge M).choose ∈ M.1 := (hex_edge M).choose_spec.1
      have heN : (hex_edge N).choose ∈ N.1 := (hex_edge N).choose_spec.1
      have heq : (hex_edge M).choose = (hex_edge N).choose := congrArg Subtype.val hcol
      exact Finset.disjoint_left.mp hadj.2 heM (heq ▸ heN)
  have hcol_able : (matchingKneserGraph G r).Colorable
      (G.edgeSet.ncard - matchingExtremalNumber G r) := by
    have : Fintype ↥(G.edgeSet \ H.edgeSet) := Fintype.ofFinite _
    have hcard_diff : Nat.card ↥(G.edgeSet \ H.edgeSet) =
        G.edgeSet.ncard - matchingExtremalNumber G r := by
      rw [Nat.card_coe_set_eq, Set.ncard_sdiff (edgeSet_mono hHG), hHcard]
    let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard_diff)
    exact ⟨Coloring.mk (fun M ↦ e (C M)) fun hadj h ↦ C.valid hadj (e.injective h)⟩
  exact hcol_able.chromaticNumber_le

end MatchingExtremalNumber

section Conjecture

universe u

/-- **Alishahi–Hajiabolhassan Conjecture (2020)** (`Combin. Probab. Comput.` 29 (2020), no. 1,
1–21): for every finite connected simple graph `G` and every integer `r ≥ 2`,
$\chi(\mathrm{KG}(G, rK_2)) = |E(G)| - \mathrm{ex}(G, rK_2)$. -/
@[expose]
def AlishahiHajiabolhassanConjecture : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (r : ℕ),
    G.Connected → 2 ≤ r →
      (matchingKneserGraph G r).chromaticNumber =
        ((G.edgeSet.ncard - matchingExtremalNumber G r : ℕ) : ℕ∞)

/-- Definitional expansion of `AlishahiHajiabolhassanConjecture`. -/
theorem alishahiHajiabolhassanConjecture_def :
    AlishahiHajiabolhassanConjecture.{u} =
      (∀ {V : Type u} [Finite V] (G : SimpleGraph V) (r : ℕ),
        G.Connected → 2 ≤ r →
          (matchingKneserGraph G r).chromaticNumber =
            ((G.edgeSet.ncard - matchingExtremalNumber G r : ℕ) : ℕ∞)) :=
  rfl

/-- Logical characterization of `AlishahiHajiabolhassanConjecture`. -/
theorem alishahiHajiabolhassanConjecture_iff :
    AlishahiHajiabolhassanConjecture.{u} ↔
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (r : ℕ),
        G.Connected → 2 ≤ r →
          (matchingKneserGraph G r).chromaticNumber =
            ((G.edgeSet.ncard - matchingExtremalNumber G r : ℕ) : ℕ∞) :=
  Iff.rfl

end Conjecture

end Papers.arxiv_2107_04998
