module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2109_06779.GraphFamilies
public import Papers.arxiv_2109_06779.PathsAndCycles
public import Papers.arxiv_2109_06779.RealizabilityAB
public import Papers.arxiv_2109_06779.RealizabilityCD
public import Papers.arxiv_2109_06779.RealizabilityEF

/-!
# Section 7 Realizability Theorem for Domination, Eternal Domination, and Autonomous Domination

Assembles the graph families from Sections 4, 5, and 7 of Peter Ulrickson, "Autonomous Domination"
(`arXiv:2109.06779v1`) to prove the main parameter-realizability theorem
(``, `autonomousDomination.tex:714-752`) under standard Lean axioms,
together with the complete `ℕ` necessity-and-sufficiency characterization and explicit
counterexample witnesses for the source statement's `a = 0` boundary and proof-formula index
slips.

## Main declarations

- **Complete and disjoint-sum parameter realizations**:
  `Papers.arxiv_2109_06779.dominationNumber_top`,
  `Papers.arxiv_2109_06779.dominationParams_top`,
  `Papers.arxiv_2109_06779.dominationParams_graphBZero_sum_copies_top`.
- **Main realizability theorem and full characterization**:
  `Papers.arxiv_2109_06779.realizability_positive`,
  `Papers.arxiv_2109_06779.realizability_iff`.
- **Source discrepancy witnesses (``)**:
  `Papers.arxiv_2109_06779.not_realizable_zero_one_one`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphC_two_five_ne`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_graphBZero_two_ne`.

## Source correspondence

Formalizes Section 7 (``, `autonomousDomination.tex:714-752`) of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- Positive realizability (``): `realizability_positive` and
  `realizability_iff`, covering all 9 case splits:
  - $c = 1$: complete graphs `⊤ : SimpleGraph (Fin (n + 1))` (`dominationParams_top`);
  - $a = 1, b = 2$: `pathGraph 3` ($c = 2$) and `graphA (c - 2)` ($c > 2$);
  - $a = 1, b > 2$: `graphC (b - 1) (c - b + 1)`;
  - $a = 2, b = 2$: `pathGraph 4` ($c = 2$) and `graphBZero (c - 3)` ($c > 2$);
  - $a = 2, b = 3$: `completeBipartiteGraph (Fin 2) (Fin 3)` ($c = 3$) and `graphD 1 (c - 2)`
    ($c > 3$);
  - $a = 2, b > 3$: `completeBipartiteGraph (Fin 2) (Fin b)` ($b = c$) and
    `graphE (c - b) (b - 3)` ($b < c$);
  - $a \ge 3, b = a$: `(⊤ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin (a + 1)))` ($c = a$) and
    `graphBZero (c - a - 1) ⊕g sigmaGraph (fun _ : Fin (a - 2) ↦ (⊤ : SimpleGraph (Fin 2)))`
    ($c > a$, `dominationParams_graphBZero_sum_copies_top`);
  - $a \ge 3, b = a + 1$: `graphD (a - 1) (c - a)`;
  - $a \ge 3, b \ge a + 2$: `graphF a (b - a - 1) (c - b + 1)`.

## Formalization Notes

1. In $\mathbb{N}$ starting at `0`, `` omits `1 ≤ a` (treating natural
   numbers as positive integers, as in $K_n$ for $c = 1$): `(0, 1, 1)` satisfies
   `0 ≤ 1 ≤ 1 ∧ (1 = 1 ∨ 1 < 1)` while no finite graph has `dominationNumber = 0` and
   `eternalDominationNumber = 1` (`not_realizable_zero_one_one`). The full `ℕ` characterization
   is `a ≤ b ∧ b ≤ c ∧ (b = 1 → c = 1) ∧ (a = 0 → c = 0)` (`realizability_iff`).
2. Inside the proof of `` (`autonomousDomination.tex:724-750`), several
   index formulas are adjusted to match the actual graph invariants:
   - Case $a = 1, b = 2, c > 2$: $\mathcal{A}_{c-2}$ rather than $\mathcal{A}_{c-1}$
     (`autonomousDominationNumber_graphA_two_ne`).
   - Case $a = 1, b > 2$: $\mathcal{C}_{b-1, c-b+1}$ rather than $\mathcal{C}_{b-1, b-1+c}$
     (`autonomousDominationNumber_graphC_two_five_ne` at $(1, 3, 3)$).
   - Case $a = 2, b = 2, c > 2$: $\mathcal{B}^0_{c-3}$ rather than $\mathcal{B}_{0, c-1}$
     (`autonomousDominationNumber_graphBZero_two_ne` at $(2, 2, 3)$).
   - Case $a \ge 3, b = a$: $K_a \square K_{a+1}$ for $c = a$, and
     $\mathcal{B}^0_{c-a-1} \oplus \bigsqcup_{i < a-2} K_2$ for $c > a$, rather than
     $\mathcal{B}_{b-2, c-b-1}$ (`autonomousDominationNumber_graphBExtended_one_zero_ne`).
   - Case $a \ge 3, b \ge a + 2$: the text reads `$b = a \ge 2$`, a typo for $b \ge a + 2$.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

/-! ### 1. Complete Graphs, Disjoint Sums, and Universe Lifting -/

section RealizabilityHelpers

/-- Every nonempty finite complete graph has domination number `1`. -/
theorem dominationNumber_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationNumber = 1 := by
  classical
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet (({v₀} : Finset V) : Set V) :=
    ((⊤ : SimpleGraph V).isDominatingSet_iff _).mpr fun u hu ↦
      ⟨v₀, Finset.mem_coe.mpr (Finset.mem_singleton_self v₀),
        (top_adj u v₀).mpr fun heq ↦ hu (Finset.mem_coe.mpr (heq ▸ Finset.mem_singleton_self v₀))⟩
  exact ((⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet hdom).trans_eq
    (Finset.card_singleton v₀)

/-- Every nonempty finite complete graph realizes `(1, 1, 1)`. -/
theorem dominationParams_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationNumber = 1 ∧
      (⊤ : SimpleGraph V).eternalDominationNumber = 1 ∧
      autonomousDominationNumber (⊤ : SimpleGraph V) = 1 :=
  ⟨dominationNumber_top, eternalDominationNumber_top, autonomousDominationNumber_top⟩

/-- For `3 ≤ a` and `a < c`, the disjoint union of $\mathcal{B}^0_{c - a - 1}$ and `a - 2`
copies of $K_2$ realizes `(a, a, c)`. -/
theorem dominationParams_graphBZero_sum_copies_top {a c : ℕ} (ha : 3 ≤ a) (hac : a < c) :
    (graphBZero (c - a - 1) ⊕g
      sigmaGraph (fun _ : Fin (a - 2) ↦ (⊤ : SimpleGraph (Fin 2)))).dominationNumber = a ∧
    (graphBZero (c - a - 1) ⊕g
      sigmaGraph (fun _ : Fin (a - 2) ↦ (⊤ : SimpleGraph (Fin 2)))).eternalDominationNumber = a ∧
    autonomousDominationNumber (graphBZero (c - a - 1) ⊕g
      sigmaGraph (fun _ : Fin (a - 2) ↦ (⊤ : SimpleGraph (Fin 2)))) = c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dominationNumber_sum, dominationNumber_graphBZero, dominationNumber_sigmaGraph]
    simp only [dominationNumber_top, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  · rw [eternalDominationNumber_sum, eternalDominationNumber_graphBZero,
      eternalDominationNumber_sigmaGraph]
    simp only [eternalDominationNumber_top, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  · rw [autonomousDominationNumber_sum, autonomousDominationNumber_graphBZero,
      autonomousDominationNumber_sigmaGraph]
    simp only [autonomousDominationNumber_top, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega

section ULiftUniverse

universe u

private lemma exists_graph_ulift {a b c : ℕ}
    (h : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = a ∧ G.eternalDominationNumber = b ∧
      autonomousDominationNumber G = c) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = a ∧ G.eternalDominationNumber = b ∧
      autonomousDominationNumber G = c := by
  obtain ⟨V, _, G, hg, he, ha⟩ := h
  let e : G.comap (ULift.down : ULift.{u, 0} V → V) ≃g G :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  exact ⟨ULift.{u, 0} V, inferInstance, G.comap ULift.down,
    e.dominationNumber_eq.trans hg, e.eternalDominationNumber_eq.trans he,
    (iso_autonomousDominationNumber_eq e).trans ha⟩

end ULiftUniverse

private lemma realizability_positive_type_zero {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hunit : c = 1 ∨ 1 < b) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = a ∧ G.eternalDominationNumber = b ∧
      autonomousDominationNumber G = c := by
  by_cases hc1 : c = 1
  · subst hc1
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1; subst hb1
    exact ⟨Fin 1, inferInstance, ⊤, dominationParams_top⟩
  · have hb1 : 1 < b := hunit.resolve_left hc1
    by_cases ha1 : a = 1
    · subst ha1
      by_cases hb2 : b = 2
      · subst hb2
        by_cases hc2 : c = 2
        · subst hc2
          exact ⟨Fin 3, inferInstance, pathGraph 3,
            dominationNumber_pathGraph_three, eternalDominationNumber_pathGraph_three,
            autonomousDominationNumber_pathGraph_three⟩
        · exact ⟨GraphAVertex (c - 2), inferInstance, graphA (c - 2),
            dominationNumber_graphA (c - 2), eternalDominationNumber_graphA (by omega),
            by rw [autonomousDominationNumber_graphA (by omega)]; omega⟩
      · exact ⟨GraphCVertex (b - 1) (c - b + 1), inferInstance, graphC (b - 1) (c - b + 1),
          dominationNumber_graphC _ _,
          by rw [eternalDominationNumber_graphC _ (by omega)]; omega,
          by rw [autonomousDominationNumber_graphC (by omega) (by omega)]; omega⟩
    · by_cases ha2 : a = 2
      · subst ha2
        by_cases hb2 : b = 2
        · subst hb2
          by_cases hc2 : c = 2
          · subst hc2
            exact ⟨Fin 4, inferInstance, pathGraph 4,
              dominationNumber_pathGraph_four, eternalDominationNumber_pathGraph_four,
              autonomousDominationNumber_pathGraph_four⟩
          · exact ⟨GraphBZeroVertex (c - 3), inferInstance, graphBZero (c - 3),
              dominationNumber_graphBZero _, eternalDominationNumber_graphBZero _,
              by rw [autonomousDominationNumber_graphBZero]; omega⟩
        · by_cases hb3 : b = 3
          · subst hb3
            by_cases hc3 : c = 3
            · subst hc3
              exact ⟨Fin 2 ⊕ Fin 3, inferInstance, completeBipartiteGraph (Fin 2) (Fin 3),
                dominationNumber_completeBipartiteGraph_two (by omega),
                eternalDominationNumber_completeBipartiteGraph_two (by omega),
                autonomousDominationNumber_completeBipartiteGraph_two (by omega)⟩
            · exact ⟨GraphDVertex 1 (c - 2), inferInstance, graphD 1 (c - 2),
                dominationNumber_graphD (by omega) (by omega),
                eternalDominationNumber_graphD (by omega) (by omega),
                by rw [autonomousDominationNumber_graphD (by omega) (by omega)]; omega⟩
          · by_cases hbc_eq : b = c
            · exact ⟨Fin 2 ⊕ Fin b, inferInstance, completeBipartiteGraph (Fin 2) (Fin b),
                dominationNumber_completeBipartiteGraph_two (by omega),
                eternalDominationNumber_completeBipartiteGraph_two (by omega),
                (autonomousDominationNumber_completeBipartiteGraph_two (by omega)).trans hbc_eq⟩
            · exact ⟨GraphEVertex (c - b) (b - 3), inferInstance, graphE (c - b) (b - 3),
                dominationNumber_graphE _ (by omega),
                by rw [eternalDominationNumber_graphE (by omega) _]; omega,
                by rw [autonomousDominationNumber_graphE (by omega) (by omega)]; omega⟩
      · have ha3 : 3 ≤ a := by omega
        by_cases hba : b = a
        · by_cases hca : c = a
          · exact ⟨Fin a × Fin (a + 1), inferInstance,
              (⊤ : SimpleGraph (Fin a)) □ (⊤ : SimpleGraph (Fin (a + 1))),
              dominationNumber_completeGraph_boxProd_of_lt (by omega),
              (eternalDominationNumber_completeGraph_boxProd (by omega)).trans hba.symm,
              (autonomousDominationNumber_completeGraph_boxProd (by omega)).trans hca.symm⟩
          · obtain ⟨h1, h2, h3⟩ :=
              dominationParams_graphBZero_sum_copies_top (a := a) (c := c) ha3 (by omega)
            exact ⟨GraphBZeroVertex (c - a - 1) ⊕ (Σ _ : Fin (a - 2), Fin 2), inferInstance,
              graphBZero (c - a - 1) ⊕g
                sigmaGraph (fun _ : Fin (a - 2) ↦ (⊤ : SimpleGraph (Fin 2))),
              h1, h2.trans hba.symm, h3⟩
        · by_cases hba1 : b = a + 1
          · subst hba1
            exact ⟨GraphDVertex (a - 1) (c - a), inferInstance, graphD (a - 1) (c - a),
              by rw [dominationNumber_graphD (by omega) (by omega)]; omega,
              by rw [eternalDominationNumber_graphD (by omega) (by omega)]; omega,
              by rw [autonomousDominationNumber_graphD (by omega) (by omega)]; omega⟩
          · exact ⟨GraphFVertex a (b - a - 1) (c - b + 1), inferInstance,
              graphF a (b - a - 1) (c - b + 1),
              dominationNumber_graphF (by omega) _ _,
              by rw [eternalDominationNumber_graphF _ _ (by omega)]; omega,
              by rw [autonomousDominationNumber_graphF (by omega) (by omega) (by omega)]; omega⟩

end RealizabilityHelpers

/-! ### 2. Main Parameter-Realizability Theorem and Characterization -/

section MainTheorem

universe u

/-- **Parameter realizability** (``, positive natural numbers): for all
`1 ≤ a ≤ b ≤ c` with `c = 1` or `1 < b`, there exists a finite graph `G` satisfying
`G.dominationNumber = a`, `G.eternalDominationNumber = b`, and
`autonomousDominationNumber G = c`. -/
theorem realizability_positive {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hunit : c = 1 ∨ 1 < b) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = a ∧ G.eternalDominationNumber = b ∧
      autonomousDominationNumber G = c :=
  exists_graph_ulift.{u} (realizability_positive_type_zero ha hab hbc hunit)

/-- **Complete `ℕ` parameter-realizability characterization**: a triple `(a, b, c) : ℕ × ℕ × ℕ`
occurs as `(G.dominationNumber, G.eternalDominationNumber, autonomousDominationNumber G)` for a
finite simple graph `G` iff `a ≤ b`, `b ≤ c`, `b = 1 → c = 1`, and `a = 0 → c = 0`. -/
theorem realizability_iff {a b c : ℕ} :
    (∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = a ∧ G.eternalDominationNumber = b ∧
      autonomousDominationNumber G = c) ↔
      a ≤ b ∧ b ≤ c ∧ (b = 1 → c = 1) ∧ (a = 0 → c = 0) := by
  constructor
  · rintro ⟨V, _, G, rfl, rfl, rfl⟩
    refine ⟨G.dominationNumber_le_eternalDominationNumber,
      eternalDominationNumber_le_autonomousDominationNumber G,
      fun hb ↦ autonomousDominationNumber_eq_one_of_eternal_eq_one hb, fun ha ↦ ?_⟩
    have : IsEmpty V := G.dominationNumber_eq_zero_iff.mp ha
    exact autonomousDominationNumber_of_isEmpty G
  · rintro ⟨hab, hbc, h1, h0⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hc0 : c = 0 := h0 rfl
      have hb0 : b = 0 := by omega
      subst hc0; subst hb0
      exact exists_graph_ulift.{u}
        ⟨Empty, inferInstance, ⊥, dominationNumber_of_isEmpty _,
          eternalDominationNumber_of_isEmpty _, autonomousDominationNumber_of_isEmpty _⟩
    · have hunit : c = 1 ∨ 1 < b := by
        rcases Nat.lt_trichotomy b 1 with hlt | heq | hgt
        · omega
        · exact Or.inl (h1 heq)
        · exact Or.inr hgt
      exact realizability_positive.{u} ha hab hbc hunit

end MainTheorem

/-! ### 3. Source Discrepancy Witnesses for `` -/

section RealizabilityErrata

universe u

/-- Boundary witness showing that `1 ≤ a` cannot be dropped in `realizability_positive`: the triple
`(0, 1, 1)` satisfies `0 ≤ 1 ≤ 1` and `1 = 1 ∨ 1 < 1`, yet no finite graph realizes `(0, 1, 1)`. -/
theorem not_realizable_zero_one_one :
    ¬ ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
      G.dominationNumber = 0 ∧ G.eternalDominationNumber = 1 ∧
      autonomousDominationNumber G = 1 := by
  rintro ⟨V, _, G, ha, hb, _⟩
  have : IsEmpty V := G.dominationNumber_eq_zero_iff.mp ha
  rw [eternalDominationNumber_of_isEmpty G] at hb
  omega

/-- Index-formula erratum witness for Case $a = 1, b > 2$ (`autonomousDomination.tex:729`): at
`(a, b, c) = (1, 3, 3)`, the paper's formula $\mathcal{C}_{b-1, b-1+c} = \mathcal{C}_{2, 5}$ has
`autonomousDominationNumber = 7 ≠ 3`, whereas `graphC 2 1` realizes `(1, 3, 3)`. -/
theorem autonomousDominationNumber_graphC_two_five_ne :
    autonomousDominationNumber (graphC 2 5) ≠ 3 := by
  rw [autonomousDominationNumber_graphC (by omega) (by omega)]; omega

/-- Index-formula erratum witness for Case $a = 2, b = 2, c > 2$ (`autonomousDomination.tex:733`):
at `(a, b, c) = (2, 2, 3)`, even the repaired `graphBZero (3 - 1) = graphBZero 2` has
`autonomousDominationNumber = 5 ≠ 3`, whereas `graphBZero 0` realizes `(2, 2, 3)`. -/
theorem autonomousDominationNumber_graphBZero_two_ne :
    autonomousDominationNumber (graphBZero 2) ≠ 3 := by
  rw [autonomousDominationNumber_graphBZero]; omega

end RealizabilityErrata

end Papers.arxiv_2109_06779
