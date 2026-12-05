module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2110_02101.LineGraph

import Mathlib.Tactic.FinCases

/-!
# Section 9 (Part II): Line-Graph Characterizations for `μ = 4, 2, 1` and Witnesses

Continuation of `Papers.arxiv_2110_02101.LineGraph`, completing Section 9 ("Line graph") of
Jeepamol J. Palathingal, Aparna Lakshmanan S., and Greg Markowsky, *The transformation of
edge-regular and pseudo strongly regular graphs under graph operations* (`arXiv:2110.02101`):

1. **Structural characterizations of Theorem 9.3 (`μ = 4, 2, 1`)**:
   - `EdgesBelongToCycleFour` and `EdgesBelongToPathFour` (with `_def` unfolding lemmas).
   - `exists_isPseudoSRGWith_four_lineGraph_iff` (`μ = 4`, `G = ⊤ ∧ 4 ≤ Fintype.card V`).
   - `exists_isPseudoSRGWith_two_lineGraph_iff` (`μ = 2`, `(diamond, K₄)`-free and every pair of
     distinct edges belongs to a `C₄`).
   - `exists_isPseudoSRGWith_one_lineGraph_iff` (`μ = 1`, `(diamond, K₄, C₄)`-free and every
     pair of distinct edges belongs to a `P₄`).
   - Combined `IsPseudoSRGWith` wrappers `exists_isPseudoSRGWith_four_lineGraph_of_psrg_iff`,
     `exists_isPseudoSRGWith_two_lineGraph_of_psrg_iff`, and
     `exists_isPseudoSRGWith_one_lineGraph_of_psrg_iff`.
2. **Concrete non-vacuous witnesses and boundary counterexamples**:
   - `isPseudoSRGWith_lineGraph_top_four`: `L(K₄)` is `(6, 4, 4)`-pseudo strongly regular.
   - `isPseudoSRGWith_lineGraph_cycleGraph_four`: `L(C₄)` is `(4, 2, 2)`-pseudo strongly regular.
   - `isPseudoSRGWith_lineGraph_cycleGraph_five`: `L(C₅)` is `(5, 2, 1)`-pseudo strongly regular.
   - `isPseudoSRGWith_lineGraph_top_three`: `L(K₃) = ⊤` is `(3, 2, μ)`-PSRG for every `μ`,
     witnessing the necessity of the guard `G.lineGraph ≠ ⊤` in Lemma 9.2 and Theorem 9.3.

## Source correspondence

From `main.tex`, Section 9 (lines 268–285):
- Theorem 9.3, parts (1)–(3) (lines 274–284):
  `exists_isPseudoSRGWith_four_lineGraph_iff`, `exists_isPseudoSRGWith_two_lineGraph_iff`,
  `exists_isPseudoSRGWith_one_lineGraph_iff` (and the `IsPseudoSRGWith` wrappers).

## Formalization Notes

See `README.md#formalization-notes`:
- When `G.lineGraph = ⊤` (for `G = K₃`, `K_{1,n}`, `⊥`, etc.), pairs of distinct non-adjacent
  vertices in `G.lineGraph` are vacuously quantified, so `L(K₃)` is `(3, 2, μ)`-pseudo
  strongly regular for **every** `μ : ℕ`, including `μ = 3` (failing Lemma 9.2), `μ = 4` (with
  `n = 3 < 4`, failing Theorem 9.3(1)), and `μ = 1, 2` (without `C₄`/`P₄` pairs, failing
  Theorem 9.3(2)–(3)); similarly `L(K_{1,3}) ≃ K₃` (which has `(3, 2, 3)`-PSRG even though
  `K_{1,3}` is not regular). Excluding `G.lineGraph = ⊤` makes Lemma 9.2 and Theorem 9.3(1)–(3)
  exact for all regular (and pseudo strongly regular) graphs `G`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Edge-Containment Predicates and Subgraph Embedding Helpers -/

section Theorem94

/-- Two distinct edges of `G` belong to a `C₄` subgraph when every pair of distinct edges lies in
the edge image of some `Copy (cycleGraph 4) G`. -/
def EdgesBelongToCycleFour {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    ∃ φ : Copy (cycleGraph 4) G, e₁ ∈ Set.range φ.mapEdgeSet ∧ e₂ ∈ Set.range φ.mapEdgeSet

/-- Unfolding characterization of `EdgesBelongToCycleFour`. -/
theorem edgesBelongToCycleFour_def {V : Type*} (G : SimpleGraph V) :
    EdgesBelongToCycleFour G ↔
      ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
        ∃ φ : Copy (cycleGraph 4) G, e₁ ∈ Set.range φ.mapEdgeSet ∧ e₂ ∈ Set.range φ.mapEdgeSet :=
  Iff.rfl

/-- Two distinct edges of `G` belong to a `P₄` subgraph when every pair of distinct edges lies in
the edge image of some `Copy (pathGraph 4) G`. -/
def EdgesBelongToPathFour {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    ∃ φ : Copy (pathGraph 4) G, e₁ ∈ Set.range φ.mapEdgeSet ∧ e₂ ∈ Set.range φ.mapEdgeSet

/-- Unfolding characterization of `EdgesBelongToPathFour`. -/
theorem edgesBelongToPathFour_def {V : Type*} (G : SimpleGraph V) :
    EdgesBelongToPathFour G ↔
      ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
        ∃ φ : Copy (pathGraph 4) G, e₁ ∈ Set.range φ.mapEdgeSet ∧ e₂ ∈ Set.range φ.mapEdgeSet :=
  Iff.rfl

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pathGraph_four_adj_iff (i j : Fin 4) :
    (pathGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma diamondGraph_adj_iff (i j : Fin 4) :
    diamondGraph.Adj i j ↔ i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleGraph_four_disjoint_edges_cross :
    ∀ i₁ j₁ i₂ j₂ : Fin 4,
      (cycleGraph 4).Adj i₁ j₁ → (cycleGraph 4).Adj i₂ j₂ →
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      ((cycleGraph 4).Adj i₁ i₂ ∧ (cycleGraph 4).Adj j₁ j₂) ∨
      ((cycleGraph 4).Adj i₁ j₂ ∧ (cycleGraph 4).Adj j₁ i₂) := by
  decide

private lemma pathGraph_four_disjoint_edges_cross :
    ∀ i₁ j₁ i₂ j₂ : Fin 4,
      (pathGraph 4).Adj i₁ j₁ → (pathGraph 4).Adj i₂ j₂ →
      i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      (pathGraph 4).Adj i₁ i₂ ∨ (pathGraph 4).Adj i₁ j₂ ∨
      (pathGraph 4).Adj j₁ i₂ ∨ (pathGraph 4).Adj j₁ j₂ := by
  decide

private lemma embTopFour {V : Type*} {G : SimpleGraph V} (u₀ u₁ u₂ u₃ : V)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e02 : G.Adj u₀ u₂) (e03 : G.Adj u₀ u₃)
    (e12 : G.Adj u₁ u₂) (e13 : G.Adj u₁ u₃) (e23 : G.Adj u₂ u₃) :
    (⊤ : SimpleGraph (Fin 4)) ⊴ G := by
  let f : Fin 4 → V := ![u₀, u₁, u₂, u₃]
  refine ⟨⟨⟨f, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]⟩, fun {i j} ↦ ?_⟩⟩
  change G.Adj (f i) (f j) ↔ _
  have e10 := e01.symm; have e20 := e02.symm; have e30 := e03.symm
  have e21 := e12.symm; have e31 := e13.symm; have e32 := e23.symm
  rw [top_adj]
  fin_cases i <;> fin_cases j <;> simp_all [f]

private lemma embDiamond {V : Type*} {G : SimpleGraph V} (u₀ u₁ u₂ u₃ : V)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e02 : G.Adj u₀ u₂) (e12 : G.Adj u₁ u₂)
    (e13 : G.Adj u₁ u₃) (e23 : G.Adj u₂ u₃) (hne03 : ¬ G.Adj u₀ u₃) :
    diamondGraph ⊴ G := by
  let f : Fin 4 → V := ![u₀, u₁, u₂, u₃]
  refine ⟨⟨⟨f, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f]⟩, fun {i j} ↦ ?_⟩⟩
  change G.Adj (f i) (f j) ↔ _
  have e10 := e01.symm; have e20 := e02.symm; have e21 := e12.symm
  have e31 := e13.symm; have e32 := e23.symm; have hne30 : ¬ G.Adj u₃ u₀ := fun h ↦ hne03 h.symm
  rw [diamondGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> simp_all [f]

private def copyCycleFour {V : Type*} {G : SimpleGraph V} (u₀ u₁ u₂ u₃ : V)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e12 : G.Adj u₁ u₂) (e23 : G.Adj u₂ u₃) (e30 : G.Adj u₃ u₀) :
    Copy (cycleGraph 4) G :=
  ⟨⟨![u₀, u₁, u₂, u₃], fun {i j} hij ↦ by
    rw [cycleGraph_four_adj_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e01, e01.symm, e12, e12.symm, e23, e23.symm, e30, e30.symm]⟩, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def copyPathFour {V : Type*} {G : SimpleGraph V} (u₀ u₁ u₂ u₃ : V)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e12 : G.Adj u₁ u₂) (e23 : G.Adj u₂ u₃) :
    Copy (pathGraph 4) G :=
  ⟨⟨![u₀, u₁, u₂, u₃], fun {i j} hij ↦ by
    rw [pathGraph_four_adj_iff] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [e01, e01.symm, e12, e12.symm, e23, e23.symm]⟩, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma not_diamond_not_topFour_of_cross_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    {m k' μ : ℕ} (hL : G.lineGraph.IsPseudoSRGWith m k' μ) (hμ : μ ≤ 2) :
    ¬ (diamondGraph ⊴ G) ∧ ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f⟩
    have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
    have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
    have hsum := lineGraph_cross_sum_eq_mu hL h01 h23
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
    have h02 : G.Adj (f 0) (f 2) := f.map_adj_iff.mpr (by decide)
    have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
    have h13 : G.Adj (f 1) (f 3) := f.map_adj_iff.mpr (by decide)
    classical
    simp only [h02, h12, h13, ↓reduceIte] at hsum
    split_ifs at hsum <;> omega
  · rintro ⟨f⟩
    have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
    have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
    have hsum := lineGraph_cross_sum_eq_mu hL h01 h23
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
    have h02 : G.Adj (f 0) (f 2) := f.map_adj_iff.mpr (by decide)
    have h03 : G.Adj (f 0) (f 3) := f.map_adj_iff.mpr (by decide)
    have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
    have h13 : G.Adj (f 1) (f 3) := f.map_adj_iff.mpr (by decide)
    classical
    simp only [h02, h03, h12, h13, ↓reduceIte] at hsum
    omega

private lemma le_two_cross_of_not_diamond_not_topFour {V : Type*} {G : SimpleGraph V}
    (hnd : ¬ (diamondGraph ⊴ G)) (hnt : ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G))
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (by classical exact
      (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) ≤ 2 := by
  classical
  by_contra! hgt
  have hsum : (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) = 3 ∨
      (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) = 4 := by
    split_ifs at hgt ⊢ <;> omega
  rcases hsum with h3 | h4
  · obtain ⟨u₁, u₂, u₃, u₄, h12, h13, h14, h23, h24, h34,
      hu12, hu13, hu23, hu24, hu34, hnu14⟩ :=
      exists_diamond_of_cross_sum_three hab hcd hac had hbc hbd (by convert h3)
    exact hnd (embDiamond u₁ u₂ u₃ u₄ h12 h13 h14 h23 h24 h34 hu12 hu13 hu23 hu24 hu34 hnu14)
  · have ha : G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d := by
      split_ifs at h4 <;> simp_all
    exact hnt (embTopFour a b c d hab.ne hac had hbc hbd hcd.ne
      hab ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hcd)

private lemma exists_mem_ne_pair {V : Type*} (S : Finset V) (hS : 3 ≤ S.card)
    (x y : V) : ∃ p ∈ S, p ≠ x ∧ p ≠ y := by
  classical
  have hpos : 0 < ((S.erase x).erase y).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase, Finset.mem_erase] at hp
  exact ⟨p, hp.2.2, hp.2.1, hp.1⟩

private lemma exists_two_mem_ne_pair {V : Type*} (S : Finset V) (hS : 4 ≤ S.card)
    (x y : V) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by
  classical
  have hlt : 1 < ((S.erase x).erase y).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase x) (a := y)
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_erase, Finset.mem_erase] at hp hq
  exact ⟨p, hp.2.2, q, hq.2.2, hpq, hp.2.1, hp.1, hq.2.1, hq.1⟩

/-! ### 2. Part (1) of Theorem 9.3 (`μ = 4`) -/

private lemma lineGraph_card_commonNeighbors_eq_of_cross {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] (μ : ℕ)
    (hcross : ∀ a b c d : V, G.Adj a b → G.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (by classical exact
        (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
        (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) = μ) :
    ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → ¬ G.lineGraph.Adj e₁ e₂ →
      Fintype.card (G.lineGraph.commonNeighbors e₁ e₂) = μ := by
  intro e₁ e₂ hne hna
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna rfl rfl
  rcases hdisj with ⟨_, _, hac, had, hbc, hbd⟩
  rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl]
  convert hcross a b c d (G.mem_edgeSet.mp hs₁) (G.mem_edgeSet.mp hs₂) hac had hbc hbd

/-- For a finite `k`-regular graph `G` with `G.lineGraph ≠ ⊤`, `G.lineGraph` is
`(m, k', 4)`-pseudo strongly regular for some `m, k'` iff `G = ⊤` and `4 ≤ Fintype.card V`. -/
theorem exists_isPseudoSRGWith_four_lineGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤) [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 4) ↔ G = ⊤ ∧ 4 ≤ Fintype.card V := by
  classical
  refine ⟨fun ⟨m, k', hL⟩ ↦ ?_, fun ⟨hGtop, hcard4⟩ ↦ ?_⟩
  · obtain ⟨e₁, e₂, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
    rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna rfl rfl
    rcases hdisj with ⟨hab_ne, hcd_ne, hac_ne, had_ne, hbc_ne, hbd_ne⟩
    have hab : G.Adj a b := G.mem_edgeSet.mp hs₁
    have hcd : G.Adj c d := G.mem_edgeSet.mp hs₂
    obtain ⟨hac, had, hbc, hbd⟩ :=
      cross_of_sum_four (lineGraph_cross_sum_eq_mu hL hab hcd hac_ne had_ne hbc_ne hbd_ne)
    let S : Finset V := {a, b, c, d}
    have hS_card : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, had_ne]),
        Finset.card_insert_of_notMem (by simp [hbc_ne, hbd_ne]), Finset.card_pair hcd_ne]
    have hcard4 : 4 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
    have hk3 : 3 ≤ k := by
      rw [← hreg a, ← card_neighborFinset_eq_degree]
      have hsub : {b, c, d} ⊆ G.neighborFinset a := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (mem_neighborFinset G a _).mpr hab
        · exact (mem_neighborFinset G a _).mpr hac
        · exact (mem_neighborFinset G a _).mpr had
      have hc3 : ({b, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc_ne, hbd_ne]), Finset.card_pair hcd_ne]
      exact hc3 ▸ Finset.card_le_card hsub
    have hS_cl : G.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact had
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hbd
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
      · exact hcd
      · exact had.symm
      · exact hbd.symm
      · exact hcd.symm
      · exact (hxy rfl).elim
    have hadj_S : ∀ z t : V, t ∈ S → z ≠ t → G.Adj z t := by
      intro z t ht hzt
      by_cases hzS : z ∈ S
      · exact hS_cl hzS ht hzt
      · obtain ⟨w, hzw⟩ := (G.degree_pos_iff_exists_adj z).mp (by rw [hreg z]; omega)
        by_cases htw : t = w
        · exact htw ▸ hzw
        · obtain ⟨q, hqS, hqt_ne, hqw_ne⟩ := exists_mem_ne_pair S (by omega) t w
          have hqt : G.Adj t q := hS_cl ht hqS hqt_ne.symm
          exact (cross_of_sum_four (lineGraph_cross_sum_eq_mu hL hzw hqt hzt
            (fun h ↦ hzS (h ▸ hqS)) (Ne.symm htw) hqw_ne.symm)).1
    refine ⟨?_, hcard4⟩
    ext x y
    refine ⟨fun h ↦ (top_adj x y).mpr h.ne, fun hxy ↦ ?_⟩
    rw [top_adj] at hxy
    obtain ⟨p, hpS, q, hqS, hpq, hpx, hpy, hqx, hqy⟩ := exists_two_mem_ne_pair S (by omega) x y
    exact (cross_of_sum_four (lineGraph_cross_sum_eq_mu hL (hadj_S x p hpS hpx.symm)
      (hadj_S y q hqS hqy.symm) hxy hqx.symm hpy hpq)).1
  · have hmpos : 0 < Fintype.card G.edgeSet := by
      obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
      exact Fintype.card_pos_iff.mpr
        ⟨⟨s(x, y), G.mem_edgeSet.mpr (by rw [hGtop, top_adj]; exact hxy)⟩⟩
    refine ⟨Fintype.card G.edgeSet, 2 * k - 2,
      ⟨rfl, hmpos, isRegularOfDegree_lineGraph hreg, fun e₁ e₂ hne hna ↦ ?_⟩⟩
    rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna rfl rfl
    rcases hdisj with ⟨_, _, hac, had, hbc, hbd⟩
    rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl]
    have hac' : G.Adj a c := by rw [hGtop, top_adj]; exact hac
    have had' : G.Adj a d := by rw [hGtop, top_adj]; exact had
    have hbc' : G.Adj b c := by rw [hGtop, top_adj]; exact hbc
    have hbd' : G.Adj b d := by rw [hGtop, top_adj]; exact hbd
    simp only [hac', had', hbc', hbd', ↓reduceIte]

/-! ### 3. Part (2) of Theorem 9.3 (`μ = 2`) -/

private lemma copyCycleFour_mem_edges {V : Type*} {G : SimpleGraph V}
    {u₀ u₁ u₂ u₃ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e12 : G.Adj u₁ u₂) (e23 : G.Adj u₂ u₃) (e30 : G.Adj u₃ u₀) :
    let φ := copyCycleFour u₀ u₁ u₂ u₃ h01 h02 h03 h12 h13 h23 e01 e12 e23 e30
    (⟨s(u₀, u₁), e01⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet ∧
    (⟨s(u₁, u₂), e12⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet ∧
    (⟨s(u₂, u₃), e23⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet ∧
    (⟨s(u₃, u₀), e30⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet :=
  ⟨⟨⟨s(0, 1), by decide⟩, Subtype.ext (by rfl)⟩,
   ⟨⟨s(1, 2), by decide⟩, Subtype.ext (by rfl)⟩,
   ⟨⟨s(2, 3), by decide⟩, Subtype.ext (by rfl)⟩,
   ⟨⟨s(3, 0), by decide⟩, Subtype.ext (by rfl)⟩⟩

private lemma copyPathFour_mem_edges {V : Type*} {G : SimpleGraph V}
    {u₀ u₁ u₂ u₃ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : G.Adj u₀ u₁) (e12 : G.Adj u₁ u₂) (e23 : G.Adj u₂ u₃) :
    let φ := copyPathFour u₀ u₁ u₂ u₃ h01 h02 h03 h12 h13 h23 e01 e12 e23
    (⟨s(u₀, u₁), e01⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet ∧
    (⟨s(u₁, u₂), e12⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet ∧
    (⟨s(u₂, u₃), e23⟩ : G.edgeSet) ∈ Set.range φ.mapEdgeSet :=
  ⟨⟨⟨s(0, 1), by decide⟩, Subtype.ext (by rfl)⟩,
   ⟨⟨s(1, 2), by decide⟩, Subtype.ext (by rfl)⟩,
   ⟨⟨s(2, 3), by decide⟩, Subtype.ext (by rfl)⟩⟩

private lemma not_two_adj_of_triangle_not_dia_top {V : Type*} {G : SimpleGraph V}
    (hnd : ¬ (diamondGraph ⊴ G)) (hnt : ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G))
    {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w)
    (exy : G.Adj x y) (exz : G.Adj x z) (eyz : G.Adj y z)
    (ewx : G.Adj w x) (ewy : G.Adj w y) : False := by
  by_cases ewz : G.Adj w z
  · exact hnt (embTopFour x y z w hxy hxz hxw hyz hyw hzw exy exz ewx.symm eyz ewy.symm ewz.symm)
  · exact hnd (embDiamond z x y w hxz.symm hyz.symm hzw hxy hxw hyw exz.symm eyz.symm exy
      ewx.symm ewy.symm (fun h ↦ ewz h.symm))

private lemma mem_range_of_copy_edge {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : Copy H G) {x y : V} (hxy : G.Adj x y) {e : H.edgeSet}
    (he : φ.mapEdgeSet e = ⟨s(x, y), hxy⟩) : x ∈ Set.range φ ∧ y ∈ Set.range φ := by
  rcases e with ⟨se, hse⟩
  induction se using Sym2.ind with | _ i j =>
  have hs' : s(φ i, φ j) = s(x, y) := Subtype.ext_iff.mp he
  refine ⟨?_, ?_⟩
  · have hx : x ∈ s(φ i, φ j) := by rw [hs']; simp
    rcases Sym2.mem_iff.mp hx with rfl | rfl; exacts [⟨i, rfl⟩, ⟨j, rfl⟩]
  · have hy : y ∈ s(φ i, φ j) := by rw [hs']; simp
    rcases Sym2.mem_iff.mp hy with rfl | rfl; exacts [⟨i, rfl⟩, ⟨j, rfl⟩]

private lemma copy_map_adj {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : Copy H G) {i j : W} (h : H.Adj i j) : G.Adj (φ i) (φ j) :=
  φ.toHom.map_rel h

private lemma cliqueFree_three_of_edgesBelongToCycleFour {V : Type*} {G : SimpleGraph V}
    (hnd : ¬ (diamondGraph ⊴ G)) (hnt : ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G))
    (hcyc : EdgesBelongToCycleFour G) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  have eab : G.Adj a b := hs.isClique (by simp [hseq]) (by simp [hseq]) hab
  have eac : G.Adj a c := hs.isClique (by simp [hseq]) (by simp [hseq]) hac
  have ebc : G.Adj b c := hs.isClique (by simp [hseq]) (by simp [hseq]) hbc
  have hne : (⟨s(a, b), eab⟩ : G.edgeSet) ≠ ⟨s(b, c), ebc⟩ :=
    mk_edge_ne_of_not_mem eab ebc hab hac
  obtain ⟨φ, ⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hcyc ⟨s(a, b), eab⟩ ⟨s(b, c), ebc⟩ hne
  obtain ⟨⟨ia, hia⟩, ⟨ib, hib⟩⟩ := mem_range_of_copy_edge φ eab hea
  obtain ⟨_, ⟨ic, hic⟩⟩ := mem_range_of_copy_edge φ ebc heb
  have hia_ib : ia ≠ ib := by rintro rfl; exact hab (hia.symm.trans hib)
  have hia_ic : ia ≠ ic := by rintro rfl; exact hac (hia.symm.trans hic)
  have hib_ic : ib ≠ ic := by rintro rfl; exact hbc (hib.symm.trans hic)
  have hid_ex : ∃ id : Fin 4, id ≠ ia ∧ id ≠ ib ∧ id ≠ ic := by
    have : ∃ id : Fin 4, id ∉ ({ia, ib, ic} : Finset (Fin 4)) := by
      by_contra hnone; push Not at hnone
      have hcard : ({ia, ib, ic} : Finset (Fin 4)).card = 4 := by
        rw [Finset.eq_univ_iff_forall.mpr hnone, Finset.card_univ, Fintype.card_fin]
      have h3 : ({ia, ib, ic} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hia_ib, hia_ic]), Finset.card_pair hib_ic]
      omega
    obtain ⟨id, hid⟩ := this
    exact ⟨id, fun h ↦ hid (by simp [h]), fun h ↦ hid (by simp [h]), fun h ↦ hid (by simp [h])⟩
  obtain ⟨id, hda, hdb, hdc⟩ := hid_ex
  let d := φ id
  have had_ne : a ≠ d := by rw [← hia]; exact φ.injective.ne hda.symm
  have hbd_ne : b ≠ d := by rw [← hib]; exact φ.injective.ne hdb.symm
  have hcd_ne : c ≠ d := by rw [← hic]; exact φ.injective.ne hdc.symm
  have hdeg_id : ((cycleGraph 4).Adj id ia ∧ (cycleGraph 4).Adj id ib) ∨
      ((cycleGraph 4).Adj id ia ∧ (cycleGraph 4).Adj id ic) ∨
      ((cycleGraph 4).Adj id ib ∧ (cycleGraph 4).Adj id ic) := by
    fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> fin_cases id <;>
      first | (exfalso; apply hia_ib; rfl) | (exfalso; apply hia_ic; rfl) |
        (exfalso; apply hib_ic; rfl) | (exfalso; apply hda; rfl) |
        (exfalso; apply hdb; rfl) | (exfalso; apply hdc; rfl) | decide
  rcases hdeg_id with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_two_adj_of_triangle_not_dia_top hnd hnt hab hac hbc had_ne hbd_ne hcd_ne
      eab eac ebc (hia ▸ copy_map_adj φ h1) (hib ▸ copy_map_adj φ h2)
  · exact not_two_adj_of_triangle_not_dia_top hnd hnt hac hab hbc.symm had_ne hcd_ne hbd_ne
      eac eab ebc.symm (hia ▸ copy_map_adj φ h1) (hic ▸ copy_map_adj φ h2)
  · exact not_two_adj_of_triangle_not_dia_top hnd hnt hbc hab.symm hac.symm hbd_ne hcd_ne had_ne
      ebc eab.symm eac.symm (hib ▸ copy_map_adj φ h1) (hic ▸ copy_map_adj φ h2)

private lemma exists_disjoint_edge_of_clique_three_deg_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 2) (htop : G.lineGraph ≠ ⊤)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : G.Adj a b) (eac : G.Adj a c) (ebc : G.Adj b c) :
    ∃ x y : V, G.Adj x y ∧
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧
      ∀ z, (z = a ∨ z = b ∨ z = c) → ∀ w, w ≠ a → w ≠ b → w ≠ c → ¬ G.Adj z w := by
  classical
  have hnb_two : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y → G.Adj x z → G.neighborFinset x = {y, z} := fun x y z _ _ hyz exy exz ↦
    (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [(mem_neighborFinset G x _).mpr exy, (mem_neighborFinset G x _).mpr exz])
      (by rw [Finset.card_pair hyz, card_neighborFinset_eq_degree, hreg x])).symm
  have hnb_a := hnb_two a b c hab hac hbc eab eac
  have hnb_b := hnb_two b a c hab.symm hbc hac eab.symm ebc
  have hnb_c := hnb_two c a b hac.symm hbc.symm hab eac.symm ebc.symm
  have hmem_tri : ∀ {x y : V}, G.Adj x y → x ∈ ({a, b, c} : Finset V) →
      y ∈ ({a, b, c} : Finset V) := by
    intro x y hxy hx; have hy := (mem_neighborFinset G x y).mpr hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rw [hnb_a, Finset.mem_insert, Finset.mem_singleton] at hy; tauto
    · rw [hnb_b, Finset.mem_insert, Finset.mem_singleton] at hy; tauto
    · rw [hnb_c, Finset.mem_insert, Finset.mem_singleton] at hy; tauto
  obtain ⟨e₁, e₂, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  have hsub : ∃ e : G.edgeSet, ¬ ∃ u ∈ ({a, b, c} : Finset V), u ∈ (e : Sym2 V) := by
    by_contra hnone; push Not at hnone
    obtain ⟨u₁, hu₁, he₁⟩ := hnone e₁; obtain ⟨u₂, hu₂, he₂⟩ := hnone e₂
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hna (lineGraph_adj_iff.mpr ⟨hne, u₁, he₁, h ▸ he₂⟩)
    have hother : ∀ {e : G.edgeSet} {u : V}, u ∈ ({a, b, c} : Finset V) → u ∈ (e : Sym2 V) →
        ∃ v ∈ ({a, b, c} : Finset V), (e : Sym2 V) = s(u, v) ∧ u ≠ v := fun {e u} hu he ↦ by
      have hadj : G.Adj u (Sym2.Mem.other he) :=
        G.mem_edgeSet.mp ((Sym2.other_spec he).symm ▸ e.2)
      exact ⟨Sym2.Mem.other he, hmem_tri hadj hu, (Sym2.other_spec he).symm, hadj.ne⟩
    obtain ⟨v₁, hv₁, hse₁, huv₁⟩ := hother hu₁ he₁
    obtain ⟨v₂, hv₂, hse₂, huv₂⟩ := hother hu₂ he₂
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦
      hna (lineGraph_adj_iff.mpr ⟨hne, v₁, by simp [hse₁], by simp [hse₂, h]⟩)
    have hv₁u₂ : v₁ ≠ u₂ := fun h ↦
      hna (lineGraph_adj_iff.mpr ⟨hne, v₁, by simp [hse₁], h ▸ he₂⟩)
    have hu₁v₂ : u₁ ≠ v₂ := fun h ↦
      hna (lineGraph_adj_iff.mpr ⟨hne, v₂, h ▸ he₁, by simp [hse₂]⟩)
    have hc4 : ({u₁, v₁, u₂, v₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv₁, hu₁₂, hu₁v₂]),
        Finset.card_insert_of_notMem (by simp [hv₁u₂, hv₁₂]), Finset.card_pair huv₂]
    have hc3 : ({u₁, v₁, u₂, v₂} : Finset V).card ≤ ({a, b, c} : Finset V).card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu₁,
        Finset.insert_subset_iff.mpr ⟨hv₁, Finset.insert_subset_iff.mpr ⟨hu₂,
          Finset.singleton_subset_iff.mpr hv₂⟩⟩⟩)
    have hc_abc : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    omega
  obtain ⟨⟨se, hse⟩, hnone⟩ := hsub
  have hxy_ex : ∃ x y : V, se = s(x, y) ∧ G.Adj x y := by
    induction se using Sym2.ind with | _ x y => exact ⟨x, y, rfl, G.mem_edgeSet.mp hse⟩
  obtain ⟨x, y, hse_eq, hxy⟩ := hxy_ex
  have hx_out : x ∉ ({a, b, c} : Finset V) := fun hx ↦ hnone ⟨x, hx, by simp [hse_eq]⟩
  have hy_out : y ∉ ({a, b, c} : Finset V) := fun hy ↦ hnone ⟨y, hy, by simp [hse_eq]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_out hy_out
  exact ⟨x, y, hxy, hx_out.1, hx_out.2.1, hx_out.2.2, hy_out.1, hy_out.2.1, hy_out.2.2,
    fun z hz w hwa hwb hwc hadj ↦ by
      have hw := hmem_tri hadj (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      tauto⟩

private lemma is3Clique_unpack {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {s : Finset V} (hs : G.IsNClique 3 s) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ 2 ≤ k := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  have eab : G.Adj a b := hs.isClique (by simp [hseq]) (by simp [hseq]) hab
  have eac : G.Adj a c := hs.isClique (by simp [hseq]) (by simp [hseq]) hac
  have ebc : G.Adj b c := hs.isClique (by simp [hseq]) (by simp [hseq]) hbc
  have hk2 : 2 ≤ k := by
    rw [← hreg a, ← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr
      ⟨b, (mem_neighborFinset G a b).mpr eab, c, (mem_neighborFinset G a c).mpr eac, hbc⟩
  exact ⟨a, b, c, hab, hac, hbc, eab, eac, ebc, hk2⟩

private lemma cliqueFree_three_of_lineGraph_psrg_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    {k m k' : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤)
    (hL : G.lineGraph.IsPseudoSRGWith m k' 2) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, eab, eac, ebc, hk2⟩ := is3Clique_unpack hreg hs
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
  · obtain ⟨x, y, hxy, hxa, hxb, hxc, hya, hyb, hyc, hn_adj⟩ :=
      exists_disjoint_edge_of_clique_three_deg_two hreg htop hab hac hbc eab eac ebc
    have hsum := lineGraph_cross_sum_eq_mu hL eab hxy hxa.symm hya.symm hxb.symm hyb.symm
    simp only [hn_adj a (Or.inl rfl) x hxa hxb hxc, hn_adj a (Or.inl rfl) y hya hyb hyc,
      hn_adj b (Or.inr (Or.inl rfl)) x hxa hxb hxc,
      hn_adj b (Or.inr (Or.inl rfl)) y hya hyb hyc, ↓reduceIte] at hsum; omega
  · have ha_gt : ({b, c} : Finset V).card < (G.neighborFinset a).card := by
      rw [Finset.card_pair hbc, card_neighborFinset_eq_degree, hreg a]; exact hk3
    obtain ⟨u, hu_mem, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card ha_gt
    have eau : G.Adj a u := (mem_neighborFinset G a u).mp hu_mem
    have hub : u ≠ b := fun h ↦ hu_not (by simp [h])
    have huc : u ≠ c := fun h ↦ hu_not (by simp [h])
    obtain ⟨hnd, hnt⟩ := not_diamond_not_topFour_of_cross_le_two hL (by omega)
    have hnub : ¬ G.Adj u b ∨ ¬ G.Adj u c := by
      by_contra hboth; push Not at hboth
      exact not_two_adj_of_triangle_not_dia_top hnd hnt hbc hab.symm hac.symm hub.symm huc.symm
        eau.ne ebc eab.symm eac.symm hboth.1 hboth.2
    have hsum := lineGraph_cross_sum_eq_mu hL eau ebc hab hac hub huc
    have ⟨hnub', hnuc⟩ : ¬ G.Adj u b ∧ ¬ G.Adj u c := by
      rcases hnub with h | h
      · have hsum_au : (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
            (if G.Adj u b then 1 else 0) + (if G.Adj u c then 1 else 0) = 2 := by convert hsum
        simp only [eab, eac, h, ↓reduceIte] at hsum_au
        exact ⟨h, fun hc ↦ by simp [hc] at hsum_au⟩
      · have hsum_au : (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
            (if G.Adj u b then 1 else 0) + (if G.Adj u c then 1 else 0) = 2 := by convert hsum
        simp only [eab, eac, h, ↓reduceIte] at hsum_au
        exact ⟨fun hb ↦ by simp [hb] at hsum_au, h⟩
    have hc_gt : ({a, b} : Finset V).card < (G.neighborFinset c).card := by
      rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hreg c]; exact hk3
    obtain ⟨d, hd_mem, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hc_gt
    have ecd : G.Adj c d := (mem_neighborFinset G c d).mp hd_mem
    have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
    have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
    have hdu : d ≠ u := by rintro rfl; exact hnuc ecd.symm
    have hnd_ad : ¬ G.Adj a d ∨ ¬ G.Adj b d := by
      by_contra hboth; push Not at hboth
      exact not_two_adj_of_triangle_not_dia_top hnd hnt hab hac hbc hda.symm hdb.symm ecd.ne
        eab eac ebc hboth.1.symm hboth.2.symm
    have hsum1 := lineGraph_cross_sum_eq_mu hL eab ecd hac hda.symm hbc hdb.symm
    have hnad_nbd : ¬ G.Adj a d ∧ ¬ G.Adj b d := by
      rcases hnd_ad with h | h
      · have hsum_cd : (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
            (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) = 2 := by convert hsum1
        simp only [eac, ebc, h, ↓reduceIte] at hsum_cd
        exact ⟨h, fun h' ↦ by simp [h'] at hsum_cd⟩
      · have hsum_cd : (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
            (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) = 2 := by convert hsum1
        simp only [eac, ebc, h, ↓reduceIte] at hsum_cd
        exact ⟨fun h' ↦ by simp [h'] at hsum_cd, h⟩
    have hsum_ud := lineGraph_cross_sum_eq_mu hL eau ecd hac hda.symm huc hdu.symm
    have hud_adj : G.Adj u d := by
      have hsum' : (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
          (if G.Adj u c then 1 else 0) + (if G.Adj u d then 1 else 0) = 2 := by convert hsum_ud
      simp only [eac, hnad_nbd.1, hnuc, ↓reduceIte] at hsum'
      split_ifs at hsum'
      · assumption
      · omega
    have hsum_bc_ud := lineGraph_cross_sum_eq_mu hL ebc hud_adj hub.symm hdb.symm huc.symm ecd.ne
    have hbu_adj : ¬ G.Adj b u := fun h ↦ hnub' h.symm
    have hbd_adj : ¬ G.Adj b d := hnad_nbd.2
    have hcu_adj : ¬ G.Adj c u := fun h ↦ hnuc h.symm
    simp only [hbu_adj, hbd_adj, hcu_adj, ecd, ↓reduceIte] at hsum_bc_ud; omega

/-- For a finite `k`-regular graph `G` with `G.lineGraph ≠ ⊤`, `G.lineGraph` is
`(m, k', 2)`-pseudo strongly regular for some `m, k'` iff `G` is `(diamond, K₄)`-free and any
two distinct edges of `G` belong to a `C₄` subgraph. -/
theorem exists_isPseudoSRGWith_two_lineGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤) [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 2) ↔
      ¬ (diamondGraph ⊴ G) ∧ ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G) ∧
      EdgesBelongToCycleFour G := by
  classical
  refine ⟨fun ⟨m, k', hL⟩ ↦ ?_, fun ⟨hnd, hnt, hcyc⟩ ↦ ?_⟩
  · obtain ⟨hnd, hnt⟩ := not_diamond_not_topFour_of_cross_le_two hL (by omega)
    have hcf := cliqueFree_three_of_lineGraph_psrg_two hreg htop hL
    refine ⟨hnd, hnt, fun e₁ e₂ hne ↦ ?_⟩
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · obtain ⟨w, a, b, _, _, hab_ne, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
      have hab_not : ¬ G.Adj a b := fun h ↦ hcf {w, a, b} (is3Clique_triple_iff.mpr ⟨hwa, hwb, h⟩)
      have hdeg2 : 2 ≤ k := by
        rw [← hreg w, ← card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨a, (mem_neighborFinset G w a).mpr hwa, b, (mem_neighborFinset G w b).mpr hwb, hab_ne⟩
      have ha_deg : 1 < (G.neighborFinset a).card := by
        rw [card_neighborFinset_eq_degree, hreg a]; exact hdeg2
      obtain ⟨u, hu⟩ := Finset.exists_mem_ne ha_deg w
      have hau : G.Adj a u := (mem_neighborFinset G a u).mp hu.1
      have huw : u ≠ w := hu.2
      have hub_ne : u ≠ b := by rintro rfl; exact hab_not hau
      have huw_adj : ¬ G.Adj u w := fun h ↦
        hcf {w, a, u} (is3Clique_triple_iff.mpr ⟨hwa, h.symm, hau⟩)
      have hsum := lineGraph_cross_sum_eq_mu hL hau hwb hwa.ne.symm hab_ne huw hub_ne
      have hub : G.Adj u b := by
        simp only [hwa.symm, hab_not, huw_adj, ↓reduceIte] at hsum
        split_ifs at hsum
        · assumption
        · omega
      obtain ⟨m₁, _, _, m₄⟩ := copyCycleFour_mem_edges hwa.ne huw.symm hwb.ne hau.ne hab_ne
        hub_ne hwa hau hub hwb.symm
      exact ⟨_, by rwa [show (⟨s(w, a), hwa⟩ : G.edgeSet) = e₁ from Subtype.ext he₁.symm] at m₁,
        by rwa [show (⟨s(b, w), hwb.symm⟩ : G.edgeSet) = e₂ from
          Subtype.ext (Sym2.eq_swap.trans he₂.symm)] at m₄⟩
    · rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
      induction s₁ using Sym2.ind with | _ a b =>
      induction s₂ using Sym2.ind with | _ c d =>
      have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hadj rfl rfl
      rcases hdisj with ⟨hab_ne, hcd_ne, hac_ne, had_ne, hbc_ne, hbd_ne⟩
      have hab : G.Adj a b := G.mem_edgeSet.mp hs₁
      have hcd : G.Adj c d := G.mem_edgeSet.mp hs₂
      have hsum := lineGraph_cross_sum_eq_mu hL hab hcd hac_ne had_ne hbc_ne hbd_ne
      by_cases hac : G.Adj a c <;> by_cases had : G.Adj a d <;>
        by_cases hbc : G.Adj b c <;> by_cases hbd : G.Adj b d
      all_goals (simp only [hac, had, hbc, hbd, ↓reduceIte] at hsum; try omega)
      · exact (hcf {a, c, d} (is3Clique_triple_iff.mpr ⟨hac, had, hcd⟩)).elim
      · exact (hcf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)).elim
      · obtain ⟨m₁, _, m₃, _⟩ := copyCycleFour_mem_edges hab_ne had_ne hac_ne hbd_ne hbc_ne
          hcd_ne.symm hab hbd hcd.symm hac.symm
        exact ⟨_, m₁, by simpa only [Sym2.eq_swap] using m₃⟩
      · obtain ⟨m₁, _, m₃, _⟩ := copyCycleFour_mem_edges hab_ne hac_ne had_ne hbc_ne hbd_ne
          hcd_ne hab hbc hcd had.symm
        exact ⟨_, m₁, m₃⟩
      · exact (hcf {a, b, d} (is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)).elim
      · exact (hcf {b, c, d} (is3Clique_triple_iff.mpr ⟨hbc, hbd, hcd⟩)).elim
  · obtain ⟨e₀, _, _, _⟩ := ne_top_iff_exists_not_adj.mp htop
    have hmpos : 0 < Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨e₀⟩
    refine ⟨Fintype.card G.edgeSet, 2 * k - 2,
      ⟨rfl, hmpos, isRegularOfDegree_lineGraph hreg, fun e₁ e₂ hne hna ↦ ?_⟩⟩
    rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna rfl rfl
    rcases hdisj with ⟨hab_ne, hcd_ne, hac_ne, had_ne, hbc_ne, hbd_ne⟩
    have hab : G.Adj a b := G.mem_edgeSet.mp hs₁
    have hcd : G.Adj c d := G.mem_edgeSet.mp hs₂
    have hle := le_two_cross_of_not_diamond_not_topFour hnd hnt hab hcd
      hac_ne had_ne hbc_ne hbd_ne
    obtain ⟨φ, ⟨ea, hea⟩, ⟨ec, hec⟩⟩ := hcyc ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ hne
    rcases ea with ⟨sa, hsa⟩; rcases ec with ⟨sc, hsc⟩
    induction sa using Sym2.ind with | _ i₁ j₁ =>
    induction sc using Sym2.ind with | _ i₂ j₂ =>
    have hi₁j₁ : (cycleGraph 4).Adj i₁ j₁ := (cycleGraph 4).mem_edgeSet.mp hsa
    have hi₂j₂ : (cycleGraph 4).Adj i₂ j₂ := (cycleGraph 4).mem_edgeSet.mp hsc
    have ha' : s(φ i₁, φ j₁) = s(a, b) := Subtype.ext_iff.mp hea
    have hc' : s(φ i₂, φ j₂) = s(c, d) := Subtype.ext_iff.mp hec
    have hij_disj : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
      have ha1 : φ i₁ = a ∨ φ i₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_left _ _)
      have hb1 : φ j₁ = a ∨ φ j₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_right _ _)
      have hc2 : φ i₂ = c ∨ φ i₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_left _ _)
      have hd2 : φ j₂ = c ∨ φ j₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_right _ _)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases ha1 with h' | h' <;> rcases hc2 with h'' | h'' <;>
          have heq := h'.symm.trans ((congrArg φ h).trans h'')
        exacts [hac_ne heq, had_ne heq, hbc_ne heq, hbd_ne heq]
      · rcases ha1 with h' | h' <;> rcases hd2 with h'' | h'' <;>
          have heq := h'.symm.trans ((congrArg φ h).trans h'')
        exacts [hac_ne heq, had_ne heq, hbc_ne heq, hbd_ne heq]
      · rcases hb1 with h' | h' <;> rcases hc2 with h'' | h'' <;>
          have heq := h'.symm.trans ((congrArg φ h).trans h'')
        exacts [hac_ne heq, had_ne heq, hbc_ne heq, hbd_ne heq]
      · rcases hb1 with h' | h' <;> rcases hd2 with h'' | h'' <;>
          have heq := h'.symm.trans ((congrArg φ h).trans h'')
        exacts [hac_ne heq, had_ne heq, hbc_ne heq, hbd_ne heq]
    have hcross := cycleGraph_four_disjoint_edges_cross i₁ j₁ i₂ j₂
      hi₁j₁ hi₂j₂ hij_disj.1 hij_disj.2.1 hij_disj.2.2.1 hij_disj.2.2.2
    rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl]
    have hle' :
        (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
        (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) ≤ 2 := by
      convert hle
    have hge : 2 ≤
        (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
        (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
      have two_of_ab_cd : ∀ {x y z w : V}, (x = a ∧ y = b ∨ x = b ∧ y = a) →
          (z = c ∧ w = d ∨ z = d ∧ w = c) → G.Adj x z → G.Adj y w →
          2 ≤
            (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
            (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
        intro x y z w hxy hzw g1 g2
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [g1, g2, ↓reduceIte] <;> omega
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact two_of_ab_cd (Sym2.eq_iff.mp ha') (Sym2.eq_iff.mp hc')
          (copy_map_adj φ h1) (copy_map_adj φ h2)
      · exact two_of_ab_cd (Sym2.eq_iff.mp ha') (Sym2.eq_iff.mp (Sym2.eq_swap.trans hc'))
          (copy_map_adj φ h1) (copy_map_adj φ h2)
    have heq := le_antisymm hle' hge
    convert heq

/-! ### 4. Part (3) of Theorem 9.3 (`μ = 1`) -/

private lemma cliqueFree_three_of_lineGraph_psrg_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    {k m k' : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤)
    (hL : G.lineGraph.IsPseudoSRGWith m k' 1) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, eab, eac, ebc, hk2⟩ := is3Clique_unpack hreg hs
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
  · obtain ⟨x, y, hxy, hxa, hxb, hxc, hya, hyb, hyc, hn_adj⟩ :=
      exists_disjoint_edge_of_clique_three_deg_two hreg htop hab hac hbc eab eac ebc
    have hsum := lineGraph_cross_sum_eq_mu hL eab hxy hxa.symm hya.symm hxb.symm hyb.symm
    simp only [hn_adj a (Or.inl rfl) x hxa hxb hxc, hn_adj a (Or.inl rfl) y hya hyb hyc,
      hn_adj b (Or.inr (Or.inl rfl)) x hxa hxb hxc,
      hn_adj b (Or.inr (Or.inl rfl)) y hya hyb hyc, ↓reduceIte] at hsum; omega
  · have hc_gt : ({a, b} : Finset V).card < (G.neighborFinset c).card := by
      rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hreg c]; exact hk3
    obtain ⟨d, hd_mem, hd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hc_gt
    have ecd : G.Adj c d := (mem_neighborFinset G c d).mp hd_mem
    have hda : d ≠ a := fun h ↦ hd_not (by simp [h])
    have hdb : d ≠ b := fun h ↦ hd_not (by simp [h])
    have hsum := lineGraph_cross_sum_eq_mu hL eab ecd hac hda.symm hbc hdb.symm
    simp only [eac, ebc, ↓reduceIte] at hsum
    split_ifs at hsum <;> omega

private lemma cliqueFree_three_of_edgesBelongToPathFour {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤)
    (hnd : ¬ (diamondGraph ⊴ G)) (hnt : ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G))
    (hnc4 : ¬ (cycleGraph 4 ⊑ G)) (hp4 : EdgesBelongToPathFour G) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, eab, eac, ebc, hk2⟩ := is3Clique_unpack hreg hs
  have hcross_of_p4 : ∀ {x y z w : V} (hxy : G.Adj x y) (hzw : G.Adj z w),
      x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨ G.Adj y w := by
    intro x y z w hxy hzw hxz hxw hyz hyw
    have hne := mk_edge_ne_of_not_mem hxy hzw hxz hxw
    obtain ⟨φ, ⟨ea, hea⟩, ⟨ec, hec⟩⟩ := hp4 ⟨s(x, y), hxy⟩ ⟨s(z, w), hzw⟩ hne
    rcases ea with ⟨sa, hsa⟩; rcases ec with ⟨sc, hsc⟩
    induction sa using Sym2.ind with | _ i₁ j₁ =>
    induction sc using Sym2.ind with | _ i₂ j₂ =>
    have hi₁j₁ : (pathGraph 4).Adj i₁ j₁ := (pathGraph 4).mem_edgeSet.mp hsa
    have hi₂j₂ : (pathGraph 4).Adj i₂ j₂ := (pathGraph 4).mem_edgeSet.mp hsc
    have hx' : s(φ i₁, φ j₁) = s(x, y) := Subtype.ext_iff.mp hea
    have hz' : s(φ i₂, φ j₂) = s(z, w) := Subtype.ext_iff.mp hec
    have hij : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
      have h1 : φ i₁ = x ∨ φ i₁ = y := Sym2.mem_iff.mp (hx' ▸ Sym2.mem_mk_left _ _)
      have h2 : φ j₁ = x ∨ φ j₁ = y := Sym2.mem_iff.mp (hx' ▸ Sym2.mem_mk_right _ _)
      have h3 : φ i₂ = z ∨ φ i₂ = w := Sym2.mem_iff.mp (hz' ▸ Sym2.mem_mk_left _ _)
      have h4 : φ j₂ = z ∨ φ j₂ = w := Sym2.mem_iff.mp (hz' ▸ Sym2.mem_mk_right _ _)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h1 with e | e <;> rcases h3 with f | f <;>
          have q := e.symm.trans ((congrArg φ h).trans f)
        exacts [hxz q, hxw q, hyz q, hyw q]
      · rcases h1 with e | e <;> rcases h4 with f | f <;>
          have q := e.symm.trans ((congrArg φ h).trans f)
        exacts [hxz q, hxw q, hyz q, hyw q]
      · rcases h2 with e | e <;> rcases h3 with f | f <;>
          have q := e.symm.trans ((congrArg φ h).trans f)
        exacts [hxz q, hxw q, hyz q, hyw q]
      · rcases h2 with e | e <;> rcases h4 with f | f <;>
          have q := e.symm.trans ((congrArg φ h).trans f)
        exacts [hxz q, hxw q, hyz q, hyw q]
    have hc := pathGraph_four_disjoint_edges_cross i₁ j₁ i₂ j₂
      hi₁j₁ hi₂j₂ hij.1 hij.2.1 hij.2.2.1 hij.2.2.2
    have lift : ∀ {u v : Fin 4}, (pathGraph 4).Adj u v →
        (φ u = x ∨ φ u = y) → (φ v = z ∨ φ v = w) →
        G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨ G.Adj y w := by
      intro u v huv hu hv
      have g := copy_map_adj φ huv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
    have hx1 : φ i₁ = x ∨ φ i₁ = y := Sym2.mem_iff.mp (hx' ▸ Sym2.mem_mk_left _ _)
    have hy1 : φ j₁ = x ∨ φ j₁ = y := Sym2.mem_iff.mp (hx' ▸ Sym2.mem_mk_right _ _)
    have hz2 : φ i₂ = z ∨ φ i₂ = w := Sym2.mem_iff.mp (hz' ▸ Sym2.mem_mk_left _ _)
    have hw2 : φ j₂ = z ∨ φ j₂ = w := Sym2.mem_iff.mp (hz' ▸ Sym2.mem_mk_right _ _)
    rcases hc with h | h | h | h
    · exact lift h hx1 hz2
    · exact lift h hx1 hw2
    · exact lift h hy1 hz2
    · exact lift h hy1 hw2
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
  · obtain ⟨x, y, hxy, hxa, hxb, hxc, hya, hyb, hyc, hn_adj⟩ :=
      exists_disjoint_edge_of_clique_three_deg_two hreg htop hab hac hbc eab eac ebc
    rcases hcross_of_p4 eab hxy hxa.symm hya.symm hxb.symm hyb.symm with h | h | h | h
    exacts [hn_adj a (Or.inl rfl) x hxa hxb hxc h,
      hn_adj a (Or.inl rfl) y hya hyb hyc h,
      hn_adj b (Or.inr (Or.inl rfl)) x hxa hxb hxc h,
      hn_adj b (Or.inr (Or.inl rfl)) y hya hyb hyc h]
  · have hno_other_nb : ∀ {x y z u : V}, x ≠ y → x ≠ z → y ≠ z →
        G.Adj x y → G.Adj x z → G.Adj y z → G.Adj x u → u ≠ y → u ≠ z →
        ¬ G.Adj u y ∧ ¬ G.Adj u z := fun {x y z u} hxy hxz hyz exy exz eyz exu huy huz ↦
      ⟨fun h ↦ not_two_adj_of_triangle_not_dia_top hnd hnt hxy hxz hyz exu.ne huy.symm huz.symm
          exy exz eyz exu.symm h,
       fun h ↦ not_two_adj_of_triangle_not_dia_top hnd hnt hxz hxy hyz.symm exu.ne huz.symm huy.symm
          exz exy eyz.symm exu.symm h⟩
    let A := ((G.neighborFinset a).erase b).erase c
    let B := ((G.neighborFinset b).erase a).erase c
    let C := ((G.neighborFinset c).erase a).erase b
    have hcard_part : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y → G.Adj x z →
        (((G.neighborFinset x).erase y).erase z).card = k - 2 := by
      intro x y z _ _ hyz exy exz
      have hy_mem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr exy
      have hz_mem : z ∈ (G.neighborFinset x).erase y := Finset.mem_erase.mpr
        ⟨hyz.symm, (mem_neighborFinset G x z).mpr exz⟩
      rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hy_mem,
        card_neighborFinset_eq_degree, hreg x]
      omega
    have hA_card : A.card = k - 2 := hcard_part a b c hab hac hbc eab eac
    have hB_card : B.card = k - 2 := hcard_part b a c hab.symm hbc hac eab.symm ebc
    have hC_card : C.card = k - 2 := hcard_part c a b hac.symm hbc.symm hab eac.symm ebc.symm
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    simp only [C, Finset.mem_erase, mem_neighborFinset] at hc₁
    rcases hc₁ with ⟨hc₁b, hc₁a, ecc₁⟩
    have hc₁_no := hno_other_nb hac.symm hbc.symm hab eac.symm ebc.symm eab ecc₁ hc₁a hc₁b
    have hnb_c₁_sub : G.neighborFinset c₁ ⊆ insert c (A ∪ B) := by
      intro w hw
      have ec₁w : G.Adj c₁ w := (mem_neighborFinset G c₁ w).mp hw
      by_cases hwc : w = c
      · rw [hwc]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
        have hwa : w ≠ a := by rintro rfl; exact hc₁_no.1 ec₁w
        have hwb : w ≠ b := by rintro rfl; exact hc₁_no.2 ec₁w
        have hac₁ : a ≠ c₁ := by rintro rfl; exact hc₁a rfl
        have hbc₁ : b ≠ c₁ := by rintro rfl; exact hc₁b rfl
        rcases hcross_of_p4 eab ec₁w hac₁ hwa.symm hbc₁ hwb.symm with h | h | h | h
        · exact (hc₁_no.1 h.symm).elim
        · exact Or.inl (Finset.mem_erase.mpr ⟨fun q ↦ hwc q, Finset.mem_erase.mpr
            ⟨fun q ↦ hwb q, (mem_neighborFinset G a w).mpr h⟩⟩)
        · exact (hc₁_no.2 h.symm).elim
        · exact Or.inr (Finset.mem_erase.mpr ⟨fun q ↦ hwc q, Finset.mem_erase.mpr
            ⟨fun q ↦ hwa q, (mem_neighborFinset G b w).mpr h⟩⟩)
    have h_at_most_one : ∀ (x : V) (S : Finset V), (∀ u ∈ S, G.Adj x u) →
        x ≠ c₁ → ((G.neighborFinset c₁) ∩ S).card ≤ 1 := by
      intro x S hSx hxc₁
      by_contra! hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      rw [Finset.mem_inter, mem_neighborFinset] at hu hv
      have exu := hSx u hu.2
      have exv := hSx v hv.2
      have hxu : x ≠ u := exu.ne
      have hxv : x ≠ v := exv.ne
      have huc₁ : u ≠ c₁ := hu.1.ne.symm
      have hvc₁ : v ≠ c₁ := hv.1.ne.symm
      exact hnc4 ⟨copyCycleFour x u c₁ v hxu hxc₁ hxv huc₁ huv hvc₁.symm exu
        hu.1.symm hv.1 exv.symm⟩
    have hc₁_le_A : ((G.neighborFinset c₁) ∩ A).card ≤ 1 :=
      h_at_most_one a A (fun u hu ↦ by
        simp only [A, Finset.mem_erase, mem_neighborFinset] at hu; exact hu.2.2) hc₁a.symm
    have hc₁_le_B : ((G.neighborFinset c₁) ∩ B).card ≤ 1 :=
      h_at_most_one b B (fun u hu ↦ by
        simp only [B, Finset.mem_erase, mem_neighborFinset] at hu; exact hu.2.2) hc₁b.symm
    have h_deg_c₁ : (G.neighborFinset c₁).card ≤
        1 + ((G.neighborFinset c₁) ∩ A).card + ((G.neighborFinset c₁) ∩ B).card := by
      have hsub2 : G.neighborFinset c₁ ⊆
          ({c} ∪ ((G.neighborFinset c₁) ∩ A)) ∪ ((G.neighborFinset c₁) ∩ B) := by
        intro w hw
        have hmem := hnb_c₁_sub hw
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_inter] at hmem ⊢
        rcases hmem with rfl | hA | hB
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hw, hA⟩)
        · exact Or.inr ⟨hw, hB⟩
      have hcard := Finset.card_le_card hsub2
      have hu1 := Finset.card_union_le ({c} ∪ (G.neighborFinset c₁ ∩ A)) (G.neighborFinset c₁ ∩ B)
      have hu2 := Finset.card_union_le {c} (G.neighborFinset c₁ ∩ A)
      simp only [Finset.card_singleton] at hu2
      omega
    have hk_eq3 : k = 3 := by
      rw [card_neighborFinset_eq_degree, hreg c₁] at h_deg_c₁; omega
    have hc₁_A1 : ((G.neighborFinset c₁) ∩ A).card = 1 := by
      rw [card_neighborFinset_eq_degree, hreg c₁, hk_eq3] at h_deg_c₁; omega
    have hc₁_B1 : ((G.neighborFinset c₁) ∩ B).card = 1 := by
      rw [card_neighborFinset_eq_degree, hreg c₁, hk_eq3] at h_deg_c₁; omega
    obtain ⟨a₁, ha₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset c₁) ∩ A).card)
    obtain ⟨b₁, hb₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset c₁) ∩ B).card)
    rw [Finset.mem_inter, mem_neighborFinset] at ha₁_mem hb₁_mem
    have ha₁_A : a₁ ∈ A := ha₁_mem.2
    have hb₁_B : b₁ ∈ B := hb₁_mem.2
    simp only [A, Finset.mem_erase, mem_neighborFinset] at ha₁_A
    simp only [B, Finset.mem_erase, mem_neighborFinset] at hb₁_B
    rcases ha₁_A with ⟨ha₁c, ha₁b, eaa₁⟩
    rcases hb₁_B with ⟨hb₁c, hb₁a, ebb₁⟩
    have ha₁_no := hno_other_nb hab hac hbc eab eac ebc eaa₁ ha₁b ha₁c
    have hb₁_no := hno_other_nb hab.symm hbc hac eab.symm ebc eac ebb₁ hb₁a hb₁c
    have ha₁b₁ : a₁ ≠ b₁ := by rintro rfl; exact ha₁_no.1 ebb₁.symm
    have ha₁_nb_sub : G.neighborFinset a₁ ⊆ insert a (B ∪ C) := by
      intro w hw
      have ea₁w : G.Adj a₁ w := (mem_neighborFinset G a₁ w).mp hw
      by_cases hwa : w = a
      · rw [hwa]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
        have hwb : w ≠ b := by rintro rfl; exact ha₁_no.1 ea₁w
        have hwc : w ≠ c := by rintro rfl; exact ha₁_no.2 ea₁w
        have hba₁ : b ≠ a₁ := ha₁b.symm
        have hca₁ : c ≠ a₁ := ha₁c.symm
        rcases hcross_of_p4 ebc ea₁w hba₁ hwb.symm hca₁ hwc.symm with h | h | h | h
        · exact (ha₁_no.1 h.symm).elim
        · exact Or.inl (Finset.mem_erase.mpr ⟨fun q ↦ hwc q, Finset.mem_erase.mpr
            ⟨fun q ↦ hwa q, (mem_neighborFinset G b w).mpr h⟩⟩)
        · exact (ha₁_no.2 h.symm).elim
        · exact Or.inr (Finset.mem_erase.mpr ⟨fun q ↦ hwb q, Finset.mem_erase.mpr
            ⟨fun q ↦ hwa q, (mem_neighborFinset G c w).mpr h⟩⟩)
    have hB_eq : B = {b₁} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [hB_card, hk_eq3])
      have hb₁w : b₁ = w := Finset.mem_singleton.mp (hw ▸ hb₁_mem.2)
      exact hb₁w ▸ hw
    have hC_eq : C = {c₁} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [hC_card, hk_eq3])
      have hc₁w : c₁ = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_erase.mpr
        ⟨hc₁b, Finset.mem_erase.mpr ⟨hc₁a, (mem_neighborFinset G c c₁).mpr ecc₁⟩⟩)
      exact hc₁w ▸ hw
    have ha₁_sub3 : G.neighborFinset a₁ ⊆ {a, b₁, c₁} := fun w hw ↦ by
      have hm := ha₁_nb_sub hw
      rw [hB_eq, hC_eq] at hm
      simpa only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] using hm
    have ha₁_b₁_c₁_disj : a ≠ b₁ ∧ a ≠ c₁ ∧ b₁ ≠ c₁ :=
      ⟨hb₁a.symm, hc₁a.symm, fun h ↦ hb₁_no.2 (h ▸ ecc₁.symm)⟩
    have h_eq3 : G.neighborFinset a₁ = {a, b₁, c₁} :=
      Finset.eq_of_subset_of_card_le ha₁_sub3 (by
        rw [card_neighborFinset_eq_degree, hreg a₁, hk_eq3,
          Finset.card_insert_of_notMem (by simp [ha₁_b₁_c₁_disj.1, ha₁_b₁_c₁_disj.2.1]),
          Finset.card_pair ha₁_b₁_c₁_disj.2.2])
    have ea₁b₁ : G.Adj a₁ b₁ := (mem_neighborFinset G a₁ b₁).mp (h_eq3 ▸ by simp)
    exact hnc4 ⟨copyCycleFour a b b₁ a₁ hab hb₁a.symm eaa₁.ne ebb₁.ne ha₁b.symm ha₁b₁.symm
      eab ebb₁ ea₁b₁.symm eaa₁.symm⟩

/-- For a finite `k`-regular graph `G` with `G.lineGraph ≠ ⊤`, `G.lineGraph` is
`(m, k', 1)`-pseudo strongly regular for some `m, k'` iff `G` is `(diamond, K₄, C₄)`-free and
any two distinct edges of `G` belong to a `P₄` subgraph. -/
theorem exists_isPseudoSRGWith_one_lineGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 1) ↔
      ¬ (diamondGraph ⊴ G) ∧ ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G) ∧
      ¬ (cycleGraph 4 ⊑ G) ∧ EdgesBelongToPathFour G := by
  classical
  refine ⟨fun ⟨m, k', hL⟩ ↦ ?_, fun ⟨hnd, hnt, hnc4, hp4⟩ ↦ ?_⟩
  · obtain ⟨hnd, hnt⟩ := not_diamond_not_topFour_of_cross_le_two hL (by omega)
    have hnc4 : ¬ (cycleGraph 4 ⊑ G) := by
      rintro ⟨φ⟩
      have h01 : G.Adj (φ 0) (φ 1) := copy_map_adj φ (by decide)
      have h23 : G.Adj (φ 2) (φ 3) := copy_map_adj φ (by decide)
      have h03 : G.Adj (φ 0) (φ 3) := copy_map_adj φ (by decide)
      have h12 : G.Adj (φ 1) (φ 2) := copy_map_adj φ (by decide)
      have hsum := lineGraph_cross_sum_eq_mu hL h01 h23
        (φ.injective.ne (by decide)) (φ.injective.ne (by decide))
        (φ.injective.ne (by decide)) (φ.injective.ne (by decide))
      simp only [h03, h12, ↓reduceIte] at hsum; omega
    have hcf := cliqueFree_three_of_lineGraph_psrg_one hreg htop hL
    refine ⟨hnd, hnt, hnc4, fun e₁ e₂ hne ↦ ?_⟩
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · obtain ⟨w, a, b, _, _, hab_ne, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
      have hab_not : ¬ G.Adj a b := fun h ↦ hcf {w, a, b} (is3Clique_triple_iff.mpr ⟨hwa, hwb, h⟩)
      have hdeg2 : 2 ≤ k := by
        rw [← hreg w, ← card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨a, (mem_neighborFinset G w a).mpr hwa, b, (mem_neighborFinset G w b).mpr hwb, hab_ne⟩
      have ha_deg : 1 < (G.neighborFinset a).card := by
        rw [card_neighborFinset_eq_degree, hreg a]; exact hdeg2
      obtain ⟨u, hu⟩ := Finset.exists_mem_ne ha_deg w
      have hau : G.Adj a u := (mem_neighborFinset G a u).mp hu.1
      have huw : u ≠ w := hu.2
      have hub : u ≠ b := by rintro rfl; exact hab_not hau
      obtain ⟨_, m₂, m₃⟩ := copyPathFour_mem_edges hau.ne.symm huw hub hwa.ne.symm hab_ne
        hwb.ne hau.symm hwa.symm hwb
      exact ⟨_, by rwa [show (⟨s(a, w), hwa.symm⟩ : G.edgeSet) = e₁ from
          Subtype.ext (Sym2.eq_swap.trans he₁.symm)] at m₂,
        by rwa [show (⟨s(w, b), hwb⟩ : G.edgeSet) = e₂ from Subtype.ext he₂.symm] at m₃⟩
    · rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
      induction s₁ using Sym2.ind with | _ a b =>
      induction s₂ using Sym2.ind with | _ c d =>
      have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hadj rfl rfl
      rcases hdisj with ⟨hab_ne, hcd_ne, hac_ne, had_ne, hbc_ne, hbd_ne⟩
      have hab : G.Adj a b := G.mem_edgeSet.mp hs₁
      have hcd : G.Adj c d := G.mem_edgeSet.mp hs₂
      have hsum := lineGraph_cross_sum_eq_mu hL hab hcd hac_ne had_ne hbc_ne hbd_ne
      by_cases hac : G.Adj a c <;> by_cases had : G.Adj a d <;>
        by_cases hbc : G.Adj b c <;> by_cases hbd : G.Adj b d
      all_goals (simp only [hac, had, hbc, hbd, ↓reduceIte] at hsum; try omega)
      · obtain ⟨m₁, _, m₃⟩ := copyPathFour_mem_edges hab_ne.symm hbc_ne hbd_ne hac_ne had_ne hcd_ne
          hab.symm hac hcd
        exact ⟨_, by simpa only [Sym2.eq_swap] using m₁, m₃⟩
      · obtain ⟨m₁, _, m₃⟩ := copyPathFour_mem_edges hab_ne.symm hbd_ne hbc_ne had_ne hac_ne
          hcd_ne.symm hab.symm had hcd.symm
        exact ⟨_, by simpa only [Sym2.eq_swap] using m₁, by simpa only [Sym2.eq_swap] using m₃⟩
      · obtain ⟨m₁, _, m₃⟩ := copyPathFour_mem_edges hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
          hab hbc hcd
        exact ⟨_, m₁, m₃⟩
      · obtain ⟨m₁, _, m₃⟩ := copyPathFour_mem_edges hab_ne had_ne hac_ne hbd_ne hbc_ne
          hcd_ne.symm hab hbd hcd.symm
        exact ⟨_, m₁, by simpa only [Sym2.eq_swap] using m₃⟩
  · obtain ⟨e₀, _, _, _⟩ := ne_top_iff_exists_not_adj.mp htop
    have hmpos : 0 < Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨e₀⟩
    have hcf := cliqueFree_three_of_edgesBelongToPathFour hreg htop hnd hnt hnc4 hp4
    refine ⟨Fintype.card G.edgeSet, 2 * k - 2,
      ⟨rfl, hmpos, isRegularOfDegree_lineGraph hreg,
        lineGraph_card_commonNeighbors_eq_of_cross 1
          fun a b c d hab hcd hac_ne had_ne hbc_ne hbd_ne ↦ ?_⟩⟩
    have hne : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd⟩ :=
      mk_edge_ne_of_not_mem hab hcd hac_ne had_ne
    have hab_ne : a ≠ b := hab.ne
    have hcd_ne : c ≠ d := hcd.ne
    have hge : 1 ≤ (by classical exact
        (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
        (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) := by
      obtain ⟨φ, ⟨ea, hea⟩, ⟨ec, hec⟩⟩ := hp4 ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ hne
      rcases ea with ⟨sa, hsa⟩; rcases ec with ⟨sc, hsc⟩
      induction sa using Sym2.ind with | _ i₁ j₁ =>
      induction sc using Sym2.ind with | _ i₂ j₂ =>
      have hi₁j₁ : (pathGraph 4).Adj i₁ j₁ := (pathGraph 4).mem_edgeSet.mp hsa
      have hi₂j₂ : (pathGraph 4).Adj i₂ j₂ := (pathGraph 4).mem_edgeSet.mp hsc
      have ha' : s(φ i₁, φ j₁) = s(a, b) := Subtype.ext_iff.mp hea
      have hc' : s(φ i₂, φ j₂) = s(c, d) := Subtype.ext_iff.mp hec
      have hij : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
        have ha1 : φ i₁ = a ∨ φ i₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_left _ _)
        have hb1 : φ j₁ = a ∨ φ j₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_right _ _)
        have hc2 : φ i₂ = c ∨ φ i₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_left _ _)
        have hd2 : φ j₂ = c ∨ φ j₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_right _ _)
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases ha1 with h' | h' <;> rcases hc2 with h'' | h'' <;>
            have q := h'.symm.trans ((congrArg φ h).trans h'')
          exacts [hac_ne q, had_ne q, hbc_ne q, hbd_ne q]
        · rcases ha1 with h' | h' <;> rcases hd2 with h'' | h'' <;>
            have q := h'.symm.trans ((congrArg φ h).trans h'')
          exacts [hac_ne q, had_ne q, hbc_ne q, hbd_ne q]
        · rcases hb1 with h' | h' <;> rcases hc2 with h'' | h'' <;>
            have q := h'.symm.trans ((congrArg φ h).trans h'')
          exacts [hac_ne q, had_ne q, hbc_ne q, hbd_ne q]
        · rcases hb1 with h' | h' <;> rcases hd2 with h'' | h'' <;>
            have q := h'.symm.trans ((congrArg φ h).trans h'')
          exacts [hac_ne q, had_ne q, hbc_ne q, hbd_ne q]
      have hc := pathGraph_four_disjoint_edges_cross i₁ j₁ i₂ j₂
        hi₁j₁ hi₂j₂ hij.1 hij.2.1 hij.2.2.1 hij.2.2.2
      have one_of_adj : ∀ {u v : Fin 4}, (pathGraph 4).Adj u v →
          (φ u = a ∨ φ u = b) → (φ v = c ∨ φ v = d) →
          1 ≤ (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
            (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) := by
        intro u v huv hu hv
        have g := copy_map_adj φ huv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          simp only [g, ↓reduceIte] <;> omega
      have ha1 : φ i₁ = a ∨ φ i₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_left _ _)
      have hb1 : φ j₁ = a ∨ φ j₁ = b := Sym2.mem_iff.mp (ha' ▸ Sym2.mem_mk_right _ _)
      have hc2 : φ i₂ = c ∨ φ i₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_left _ _)
      have hd2 : φ j₂ = c ∨ φ j₂ = d := Sym2.mem_iff.mp (hc' ▸ Sym2.mem_mk_right _ _)
      rcases hc with h | h | h | h
      · exact one_of_adj h ha1 hc2
      · exact one_of_adj h ha1 hd2
      · exact one_of_adj h hb1 hc2
      · exact one_of_adj h hb1 hd2
    have hle : (by classical exact
        (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
        (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) ≤ 1 := by
      by_cases hac : G.Adj a c
      · by_cases had : G.Adj a d
        · exact (hcf {a, c, d} (is3Clique_triple_iff.mpr ⟨hac, had, hcd⟩)).elim
        · by_cases hbc : G.Adj b c
          · exact (hcf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)).elim
          · by_cases hbd : G.Adj b d
            · exact (hnc4 ⟨copyCycleFour a c d b hac_ne had_ne hab_ne hcd_ne hbc_ne.symm hbd_ne.symm
                hac hcd hbd.symm hab.symm⟩).elim
            · simp only [hac, had, hbc, hbd, ↓reduceIte]; decide
      · by_cases had : G.Adj a d
        · by_cases hbc : G.Adj b c
          · by_cases hbd : G.Adj b d
            · exact (hcf {a, b, d} (is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)).elim
            · exact (hnc4 ⟨copyCycleFour a d c b had_ne hac_ne hab_ne hcd_ne.symm
                hbd_ne.symm hbc_ne.symm had hcd.symm hbc.symm hab.symm⟩).elim
          · by_cases hbd : G.Adj b d
            · exact (hcf {a, b, d} (is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)).elim
            · simp only [hac, had, hbc, hbd, ↓reduceIte]; decide
        · by_cases hbc : G.Adj b c
          · by_cases hbd : G.Adj b d
            · exact (hcf {b, c, d} (is3Clique_triple_iff.mpr ⟨hbc, hbd, hcd⟩)).elim
            · simp only [hac, had, hbc, hbd, ↓reduceIte]; decide
          · by_cases hbd : G.Adj b d <;> simp only [hac, had, hbc, hbd, ↓reduceIte] <;> decide
    have heq := le_antisymm hle hge
    convert heq

/-! ### 5. Pseudo Strongly Regular Graph Form of Theorem 9.3 -/

/-- Pseudo strongly regular form for `μ' = 4` (with `G.lineGraph ≠ ⊤`): `G.lineGraph` is
`(m, k', 4)`-pseudo strongly regular for some `m, k'` iff `G = ⊤` and `4 ≤ n`. -/
theorem exists_isPseudoSRGWith_four_lineGraph_of_psrg_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k μ : ℕ} (hG : G.IsPseudoSRGWith n k μ) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 4) ↔ G = ⊤ ∧ 4 ≤ n := by
  simpa [hG.card_eq] using exists_isPseudoSRGWith_four_lineGraph_iff hG.regular htop

/-- Pseudo strongly regular form for `μ' = 2` (with `G.lineGraph ≠ ⊤`): `G.lineGraph` is
`(m, k', 2)`-pseudo strongly regular for some `m, k'` iff `G` is `(diamond, K₄)`-free and any
two distinct edges of `G` belong to a `C₄` subgraph. -/
theorem exists_isPseudoSRGWith_two_lineGraph_of_psrg_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k μ : ℕ} (hG : G.IsPseudoSRGWith n k μ) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 2) ↔
      ¬ (diamondGraph ⊴ G) ∧ ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G) ∧
      EdgesBelongToCycleFour G :=
  exists_isPseudoSRGWith_two_lineGraph_iff hG.regular htop

/-- Pseudo strongly regular form for `μ' = 1` (with `G.lineGraph ≠ ⊤`): `G.lineGraph` is
`(m, k', 1)`-pseudo strongly regular for some `m, k'` iff `G` is `(diamond, K₄, C₄)`-free and
any two distinct edges of `G` belong to a `P₄` subgraph. -/
theorem exists_isPseudoSRGWith_one_lineGraph_of_psrg_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k μ : ℕ} (hG : G.IsPseudoSRGWith n k μ) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 1) ↔
      ¬ (diamondGraph ⊴ G) ∧ ¬ ((⊤ : SimpleGraph (Fin 4)) ⊴ G) ∧
      ¬ (cycleGraph 4 ⊑ G) ∧ EdgesBelongToPathFour G :=
  exists_isPseudoSRGWith_one_lineGraph_iff hG.regular htop

end Theorem94

/-! ### 6. Non-Vacuous Witnesses and Boundary Counterexamples -/

section Witnesses

/-- `L(K₄)` is `(6, 4, 4)`-pseudo strongly regular (witnessing `μ' = 4`). -/
theorem isPseudoSRGWith_lineGraph_top_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.IsPseudoSRGWith 6 4 4 := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := IsRegularOfDegree.top
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by decide
  refine ⟨hcard, by omega, by simpa using isRegularOfDegree_lineGraph hreg,
    lineGraph_card_commonNeighbors_eq_of_cross 4 fun a b c d _ _ hac had hbc hbd ↦ by
      have hac' : (⊤ : SimpleGraph (Fin 4)).Adj a c := (top_adj a c).mpr hac
      have had' : (⊤ : SimpleGraph (Fin 4)).Adj a d := (top_adj a d).mpr had
      have hbc' : (⊤ : SimpleGraph (Fin 4)).Adj b c := (top_adj b c).mpr hbc
      have hbd' : (⊤ : SimpleGraph (Fin 4)).Adj b d := (top_adj b d).mpr hbd
      classical
      simp [hac', had', hbc', hbd']⟩

private lemma isRegularOfDegree_lineGraph_cycleGraph {n : ℕ} :
    (cycleGraph (n + 3)).lineGraph.IsRegularOfDegree 2 := by
  have hreg : (cycleGraph (n + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  simpa using isRegularOfDegree_lineGraph hreg

private lemma card_edgeSet_cycleGraph {n : ℕ} :
    Fintype.card (cycleGraph (n + 3)).edgeSet = n + 3 := by
  have h := card_edgeSet_eq_div_two_of_regular (G := cycleGraph (n + 3))
    (fun _ ↦ cycleGraph_degree_three_le)
  rw [Fintype.card_fin] at h; omega

private lemma cycleGraph_four_cross_sum_eq_two {a b c d : Fin 4}
    (hab : (cycleGraph 4).Adj a b) (hcd : (cycleGraph 4).Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (by classical exact
      (if (cycleGraph 4).Adj a c then 1 else 0) + (if (cycleGraph 4).Adj a d then 1 else 0) +
      (if (cycleGraph 4).Adj b c then 1 else 0) +
      (if (cycleGraph 4).Adj b d then 1 else 0)) = 2 := by
  have heq :
      (if (cycleGraph 4).Adj a c then 1 else 0) + (if (cycleGraph 4).Adj a d then 1 else 0) +
      (if (cycleGraph 4).Adj b c then 1 else 0) +
      (if (cycleGraph 4).Adj b d then 1 else 0) = 2 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      revert hab hcd hac had hbc hbd <;> decide
  convert heq

private lemma cycleGraph_five_cross_sum_eq_one {a b c d : Fin 5}
    (hab : (cycleGraph 5).Adj a b) (hcd : (cycleGraph 5).Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (by classical exact
      (if (cycleGraph 5).Adj a c then 1 else 0) + (if (cycleGraph 5).Adj a d then 1 else 0) +
      (if (cycleGraph 5).Adj b c then 1 else 0) +
      (if (cycleGraph 5).Adj b d then 1 else 0)) = 1 := by
  have hab' : b = a - 1 ∨ b = a + 1 := by
    have hb := (mem_neighborFinset (cycleGraph 5) a b).mpr hab
    rwa [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hb
  have hcd' : d = c - 1 ∨ d = c + 1 := by
    have hd := (mem_neighborFinset (cycleGraph 5) c d).mpr hcd
    rwa [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hd
  have heq :
      (if (cycleGraph 5).Adj a c then 1 else 0) + (if (cycleGraph 5).Adj a d then 1 else 0) +
      (if (cycleGraph 5).Adj b c then 1 else 0) +
      (if (cycleGraph 5).Adj b d then 1 else 0) = 1 := by
    fin_cases a <;> rcases hab' with rfl | rfl <;> fin_cases c <;> rcases hcd' with rfl | rfl <;>
      first | (exfalso; apply hac; decide) | (exfalso; apply had; decide) |
        (exfalso; apply hbc; decide) | (exfalso; apply hbd; decide) | decide
  convert heq

/-- `L(C₄)` is `(4, 2, 2)`-pseudo strongly regular (witnessing `μ' = 2`). -/
theorem isPseudoSRGWith_lineGraph_cycleGraph_four :
    (cycleGraph 4).lineGraph.IsPseudoSRGWith 4 2 2 := by
  have hcard : Fintype.card (cycleGraph 4).edgeSet = 4 := card_edgeSet_cycleGraph (n := 1)
  refine ⟨hcard, by omega, isRegularOfDegree_lineGraph_cycleGraph (n := 1),
    lineGraph_card_commonNeighbors_eq_of_cross 2
      fun a b c d hab hcd hac had hbc hbd ↦
        cycleGraph_four_cross_sum_eq_two hab hcd hac had hbc hbd⟩

/-- `L(C₅)` is `(5, 2, 1)`-pseudo strongly regular (witnessing `μ' = 1`). -/
theorem isPseudoSRGWith_lineGraph_cycleGraph_five :
    (cycleGraph 5).lineGraph.IsPseudoSRGWith 5 2 1 := by
  have hcard : Fintype.card (cycleGraph 5).edgeSet = 5 := card_edgeSet_cycleGraph (n := 2)
  refine ⟨hcard, by omega, isRegularOfDegree_lineGraph_cycleGraph (n := 2),
    lineGraph_card_commonNeighbors_eq_of_cross 1
      fun a b c d hab hcd hac had hbc hbd ↦
        cycleGraph_five_cross_sum_eq_one hab hcd hac had hbc hbd⟩

/-- `L(K₃) = ⊤` on 3 vertices, so `L(K₃)` is `(3, 2, μ)`-pseudo strongly regular for *every*
`μ : ℕ` (including `μ = 3`, `μ = 4` with `n = 3 < 4`, and `μ = 1, 2`), demonstrating why
`G.lineGraph ≠ ⊤` is needed in the `μ' ∈ {1, 2, 3, 4}` line-graph results. -/
theorem isPseudoSRGWith_lineGraph_top_three (μ : ℕ) :
    (⊤ : SimpleGraph (Fin 3)).lineGraph.IsPseudoSRGWith 3 2 μ := by
  have htop : (⊤ : SimpleGraph (Fin 3)).lineGraph = ⊤ := by
    ext e₁ e₂
    rw [top_adj]
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with | _ a b =>
    induction s₂ using Sym2.ind with | _ c d =>
    have hne' : s(a, b) ≠ s(c, d) := fun h ↦ hne (Subtype.ext h)
    have ha : a ≠ b := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp hs₁
    have hc : c ≠ d := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp hs₂
    rw [lineGraph_adj_mk_iff hs₁ hs₂]
    refine ⟨hne', ?_⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by decide
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  refine ⟨hcard, by omega, by simpa using isRegularOfDegree_lineGraph hreg,
    fun e₁ e₂ hne hna ↦ ?_⟩
  exact (hna (htop ▸ (top_adj e₁ e₂).mpr hne)).elim

end Witnesses

end Papers.arxiv_2110_02101
