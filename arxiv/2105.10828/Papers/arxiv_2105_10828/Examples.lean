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

public import Papers.arxiv_2105_10828.ThreeCutDecompositions
public import Papers.arxiv_2105_10828.CartesianDecomp

/-!
# Worked Examples, Figure 3, and Non-Vacuity Witnesses

This module provides concrete examples and joint intended-domain non-vacuity witnesses for Sections
2–5 of `arXiv:2105.10828`:
- `levelSet_ne_sinks_witness`: Section 2 remark (`\label{sec:term}`, line 174) that the top level
  `S^t(G)` does not coincide with `S''(G)` in general;
- `vrsp_not_associative`: Section 3 remark (`\label{Terminology_products}`, line 245) that VRSP
  is not associative in general;
- `theorem_1_witness` and `theorem_2_witness`: nontrivial joint intended-domain witnesses for the
  repaired cut decomposition theorems;
- `fig3Graph` and `fig3_decomp`: Figure 3 (`\label{ThirdDecomposition}`, lines 2185–2497, 3×4
  Cartesian grid with 12 vertices and 17 arcs) plus 2-fold iterative `vrspList` decomposition.

Bipartite idempotence examples and Figure 1 live in
`ExampleBipartite.lean`; Figure 2 and Figure 4 live in `ExampleFig2.lean` and `ExampleFig4.lean`.

## Main declarations

- `levelWitnessG`, `levelSet_ne_sinks_witness`, `nonAssocG1`, `nonAssocG2`, `nonAssocG3`,
  `vrsp_not_associative`
- `thm1G`, `theorem_1_witness`, `thm2G`, `theorem_2_witness`
- `fig3Vert`, `fig3Horiz`, `fig3Graph`, `fig3_decomp`

## Source correspondence

- `threenewgraphdecomposition.tex` (Sections 2–5, Figure 3, lines
  174, 245, 280–293, 2185–2497).

## Formalization Notes

None in this positive-examples module.
-/

public section

namespace Papers.arxiv_2105_10828

open Function Relation Set

section Helpers

private lemma isAcyclic_of_rank_lt {V L : Type*} (G : LabelledDigraph V L) (rank : V → ℕ)
    (h : ∀ u v l, G.Adj u v l → rank u < rank v) : G.IsAcyclic := by
  have hlt : ∀ u v, TransGen G.toDigraph.Adj u v → rank u < rank v := by
    intro u v huv
    induction huv with
    | single h1 => obtain ⟨l, hl⟩ := h1; exact h _ _ l hl
    | tail _ h2 ih => obtain ⟨l, hl⟩ := h2; exact lt_trans ih (h _ _ l hl)
  intro v hv
  exact Nat.lt_irrefl _ (hlt v v hv)

end Helpers

section Section2And3Witnesses

/-- A 4-vertex acyclic graph whose top nonempty level `{2}` differs from its sink set `{2, 3}`. -/
@[expose] def levelWitnessG : LabelledDigraph (Fin 4) (Fin 3) where
  Adj u v l := (u = 0 ∧ v = 1 ∧ l = 0) ∨ (u = 1 ∧ v = 2 ∧ l = 1) ∨ (u = 0 ∧ v = 3 ∧ l = 2)

/-- The highest nonempty level `S^2(G) = {2}` is strictly smaller than `G.sinks = {2, 3}`. -/
lemma levelSet_ne_sinks_witness :
    levelWitnessG.levelSet 2 ≠ levelWitnessG.sinks := by
  have h0 : (0 : Fin 4) ∈ levelWitnessG.cumulativeLevels 1 := by
    intro u l h; simp [levelWitnessG] at h
  have h1 : (1 : Fin 4) ∈ levelWitnessG.cumulativeLevels 2 := by
    intro u l h
    simp only [levelWitnessG] at h
    rcases h with ⟨rfl, -⟩ | ⟨-, h2, -⟩ | ⟨-, h3, -⟩
    · exact h0
    · exact absurd h2 (by decide)
    · exact absurd h3 (by decide)
  have h3_1 : (3 : Fin 4) ∈ levelWitnessG.cumulativeLevels 2 := by
    intro u l h
    simp only [levelWitnessG] at h
    rcases h with ⟨-, h1', -⟩ | ⟨-, h2, -⟩ | ⟨rfl, -⟩
    · exact absurd h1' (by decide)
    · exact absurd h2 (by decide)
    · exact h0
  have h3_not : (3 : Fin 4) ∉ levelWitnessG.levelSet 2 := fun h ↦ h.2 h3_1
  have h3_snk : (3 : Fin 4) ∈ levelWitnessG.sinks :=
    (levelWitnessG.mem_sinks_iff 3).mpr fun w l h ↦ by simp [levelWitnessG] at h
  intro heq
  exact h3_not (heq ▸ h3_snk)

/-- First factor witnessing non-associativity of VRSP. -/
@[expose] def nonAssocG1 : LabelledDigraph (Fin 2) (Fin 2) where
  Adj u v l := u = 0 ∧ v = 1 ∧ (l = 0 ∨ l = 1)

/-- Second factor witnessing non-associativity of VRSP. -/
@[expose] def nonAssocG2 : LabelledDigraph (Fin 2) (Fin 2) where
  Adj u v l := u = 0 ∧ v = 1 ∧ l = 1

/-- Third factor witnessing non-associativity of VRSP. -/
@[expose] def nonAssocG3 : LabelledDigraph (Fin 2) (Fin 2) where
  Adj u v l := u = 0 ∧ v = 1 ∧ l = 0

private lemma nonAssoc_left_nonempty :
    Nonempty (vrspSet (vrsp nonAssocG1 nonAssocG2) nonAssocG3) := by
  have h12 : vrspSet nonAssocG1 nonAssocG2 = {(0, 0), (1, 1)} := by
    have hZ : ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) ⊆ vrspSet nonAssocG1 nonAssocG2 := by
      refine subset_vrspSet fun p hp ↦ ⟨hp, fun hbox ↦ ?_, fun hbox ↦ ?_⟩
      · rcases hp with rfl | rfl
        · exfalso
          obtain ⟨q, hq⟩ := hbox
          rw [cartesianProd_hasEdge_iff] at hq
          rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩ <;> simp [nonAssocG1, nonAssocG2] at hl
        · refine ⟨(0, 0), Or.inl rfl, 1, ?_⟩
          simp [intermProd_adj, nonAssocG1, nonAssocG2]
      · rcases hp with rfl | rfl
        · refine ⟨(1, 1), Or.inr rfl, 1, ?_⟩
          simp [intermProd_adj, nonAssocG1, nonAssocG2]
        · exfalso
          obtain ⟨q, hq⟩ := hbox
          rw [cartesianProd_hasEdge_iff] at hq
          rcases hq with ⟨⟨l, hl⟩, _⟩ | ⟨_, ⟨l, hl⟩⟩ <;> simp [nonAssocG1, nonAssocG2] at hl
    refine subset_antisymm ?_ hZ
    intro p hp
    have hp' := (vrspSet_fixed nonAssocG1 nonAssocG2).symm ▸ hp
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    · exfalso
      have hbox : ∃ q, (cartesianProd nonAssocG1 nonAssocG2).HasEdge q (0, 1) :=
        ⟨(0, 0), 1, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      obtain ⟨q, -, l, hl⟩ := hp'.2.1 hbox
      rw [intermProd_adj] at hl
      rcases hl with ⟨h1, -, h2⟩ | ⟨-, -, hl1⟩ | ⟨h1, -⟩
      · simp [nonAssocG1] at h1
      · apply hl1
        fin_cases l
        · exact ⟨0, 1, rfl, rfl, Or.inl rfl⟩
        · exact ⟨0, 1, rfl, rfl, Or.inr rfl⟩
      · simp [nonAssocG1] at h1
    · exfalso
      have hbox : ∃ q, (cartesianProd nonAssocG1 nonAssocG2).HasEdge (1, 0) q :=
        ⟨(1, 1), 1, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      obtain ⟨q, -, l, hl⟩ := hp'.2.2 hbox
      rw [intermProd_adj] at hl
      rcases hl with ⟨h1, -, -⟩ | ⟨-, h2, hl1⟩ | ⟨h1, -⟩
      · exact absurd h1.1 (by decide)
      · exact hl1 ⟨0, 1, rfl, rfl, Or.inr h2.2.2⟩
      · exact absurd h1.1 (by decide)
    · exact Or.inr rfl
  have hdisj : Disjoint (vrsp nonAssocG1 nonAssocG2).labels nonAssocG3.labels := by
    rw [Set.disjoint_left]
    rintro l ⟨a, b, hadj⟩ ⟨u, v, h3⟩
    have hl0 : l = 0 := h3.2.2
    subst hl0
    have ha : a.1 ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := h12 ▸ a.2
    have hb : b.1 ∈ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) := h12 ▸ b.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [vrsp_adj, intermProd_adj] at hadj
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases hadj with ⟨h1, -, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩ <;>
      rw [ha, hb] at h1 h2 <;> simp [nonAssocG1, nonAssocG2] at h1 h2
  have h00 : (0, 0) ∈ vrspSet nonAssocG1 nonAssocG2 := h12 ▸ Or.inl rfl
  have huniv := vrspSet_eq_univ_of_disjoint hdisj
  exact ⟨⟨(⟨(0, 0), h00⟩, 0), huniv.symm ▸ Set.mem_univ _⟩⟩

private lemma nonAssoc_right_isEmpty :
    IsEmpty (vrspSet nonAssocG1 (vrsp nonAssocG2 nonAssocG3)) := by
  have hdisj23 : Disjoint nonAssocG2.labels nonAssocG3.labels := by
    rw [Set.disjoint_left]
    rintro l ⟨u, v, h2⟩ ⟨x, y, h3⟩
    have h1 : l = 1 := h2.2.2
    have h0 : l = 0 := h3.2.2
    rw [h1] at h0
    cases h0
  have hu23 : vrspSet nonAssocG2 nonAssocG3 = Set.univ :=
    vrspSet_eq_univ_of_disjoint hdisj23
  let R := vrsp nonAssocG2 nonAssocG3
  have hadjR0 : ∀ p q : vrspSet nonAssocG2 nonAssocG3,
      R.Adj p q 0 ↔ p.1.1 = q.1.1 ∧ p.1.2 = 0 ∧ q.1.2 = 1 := by
    intro p q
    dsimp only [R]
    rw [vrsp_adj, intermProd_adj]
    constructor
    · rintro (⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩)
      · exact absurd h1.2.2 (by decide)
      · exact ⟨h1, h2.1, h2.2.1⟩
      · exact absurd h1.2.2 (by decide)
    · rintro ⟨h1, h2, h3⟩
      refine Or.inr (Or.inl ⟨h1, ⟨h2, h3, rfl⟩, fun ⟨u, v, huv⟩ ↦ ?_⟩)
      cases huv.2.2
  have hadjR1 : ∀ p q : vrspSet nonAssocG2 nonAssocG3,
      R.Adj p q 1 ↔ p.1.1 = 0 ∧ q.1.1 = 1 ∧ p.1.2 = q.1.2 := by
    intro p q
    dsimp only [R]
    rw [vrsp_adj, intermProd_adj]
    constructor
    · rintro (⟨h1, -, h2⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩)
      · exact ⟨h1.1, h1.2.1, h2⟩
      · exact absurd h2.2.2 (by decide)
      · exact absurd h2.2.2 (by decide)
    · rintro ⟨h1, h2, h3⟩
      refine Or.inl ⟨⟨h1, h2, rfl⟩, fun ⟨u, v, huv⟩ ↦ ?_, h3⟩
      cases huv.2.2
  have hl0R : (0 : Fin 2) ∈ R.labels := by
    refine ⟨⟨(0, 0), hu23 ▸ trivial⟩, ⟨(0, 1), hu23 ▸ trivial⟩, ?_⟩
    exact (hadjR0 _ _).mpr ⟨rfl, rfl, rfl⟩
  have hl1R : (1 : Fin 2) ∈ R.labels := by
    refine ⟨⟨(0, 0), hu23 ▸ trivial⟩, ⟨(1, 0), hu23 ▸ trivial⟩, ?_⟩
    exact (hadjR1 _ _).mpr ⟨rfl, rfl, rfl⟩
  have hl0G1 : (0 : Fin 2) ∈ nonAssocG1.labels := ⟨0, 1, rfl, rfl, Or.inl rfl⟩
  have hl1G1 : (1 : Fin 2) ∈ nonAssocG1.labels := ⟨0, 1, rfl, rfl, Or.inr rfl⟩
  have hinterm_cases : ∀ u v : Fin 2 × vrspSet nonAssocG2 nonAssocG3, ∀ l : Fin 2,
      (intermProd nonAssocG1 R).Adj u v l → u.1 = 0 ∧ v.1 = 1 ∧ R.Adj u.2 v.2 l := by
    rintro u v l (⟨h1, hl, _⟩ | ⟨_, h2, hl⟩ | ⟨h1, h2⟩)
    · fin_cases l
      · exact absurd hl0R hl
      · exact absurd hl1R hl
    · fin_cases l
      · exact absurd hl0G1 hl
      · exact absurd hl1G1 hl
    · exact ⟨h1.1, h1.2.1, h2⟩
  have hn0 : ∀ x : vrspSet nonAssocG2 nonAssocG3,
      x.1 ≠ (0, 0) → (0, x) ∉ vrspSet nonAssocG1 R := by
    intro x hx hp
    have hp' := (vrspSet_fixed nonAssocG1 R).symm ▸ hp
    have hbox : ∃ q, (cartesianProd nonAssocG1 R).HasEdge q (0, x) := by
      rcases x with ⟨⟨a, b⟩, _⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hx
      · refine ⟨(0, ⟨(0, 0), hu23 ▸ trivial⟩), 0, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR0 _ _).mpr ⟨rfl, rfl, rfl⟩
      · refine ⟨(0, ⟨(0, 0), hu23 ▸ trivial⟩), 1, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR1 _ _).mpr ⟨rfl, rfl, rfl⟩
      · refine ⟨(0, ⟨(0, 1), hu23 ▸ trivial⟩), 1, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR1 _ _).mpr ⟨rfl, rfl, rfl⟩
    obtain ⟨q, -, l, hl⟩ := hp'.2.1 hbox
    exact absurd (hinterm_cases q (0, x) l hl).2.1 (by simp)
  have hn1 : ∀ x : vrspSet nonAssocG2 nonAssocG3,
      x.1 ≠ (1, 1) → (1, x) ∉ vrspSet nonAssocG1 R := by
    intro x hx hp
    have hp' := (vrspSet_fixed nonAssocG1 R).symm ▸ hp
    have hbox : ∃ q, (cartesianProd nonAssocG1 R).HasEdge (1, x) q := by
      rcases x with ⟨⟨a, b⟩, _⟩
      fin_cases a <;> fin_cases b
      · refine ⟨(1, ⟨(0, 1), hu23 ▸ trivial⟩), 0, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR0 _ _).mpr ⟨rfl, rfl, rfl⟩
      · refine ⟨(1, ⟨(1, 1), hu23 ▸ trivial⟩), 1, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR1 _ _).mpr ⟨rfl, rfl, rfl⟩
      · refine ⟨(1, ⟨(1, 1), hu23 ▸ trivial⟩), 0, Or.inr ⟨rfl, ?_⟩⟩
        exact (hadjR0 _ _).mpr ⟨rfl, rfl, rfl⟩
      · exact absurd rfl hx
    obtain ⟨q, -, l, hl⟩ := hp'.2.2 hbox
    exact absurd (hinterm_cases (1, x) q l hl).1 (by simp)
  refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
  have hp' := (vrspSet_fixed nonAssocG1 R).symm ▸ hp
  rcases p with ⟨a, x⟩
  fin_cases a
  · by_cases hx : x.1 = (0, 0)
    · have hbox : ∃ q, (cartesianProd nonAssocG1 R).HasEdge (0, x) q :=
        ⟨(1, x), 0, Or.inl ⟨⟨rfl, rfl, Or.inl rfl⟩, rfl⟩⟩
      obtain ⟨q, hq, l, hl⟩ := hp'.2.2 hbox
      have hc := hinterm_cases (0, x) q l hl
      have hq1 : q = (1, q.2) := Prod.ext hc.2.1 rfl
      rw [hq1] at hq
      apply hn1 q.2 _ hq
      fin_cases l
      · have h0 := (hadjR0 x q.2).mp hc.2.2
        intro heq; rw [heq, hx] at h0; cases h0.1
      · have h1 := (hadjR1 x q.2).mp hc.2.2
        intro heq; rw [heq, hx] at h1; cases h1.2.2
    · exact hn0 x hx hp
  · by_cases hx : x.1 = (1, 1)
    · have hbox : ∃ q, (cartesianProd nonAssocG1 R).HasEdge q (1, x) :=
        ⟨(0, x), 0, Or.inl ⟨⟨rfl, rfl, Or.inl rfl⟩, rfl⟩⟩
      obtain ⟨q, hq, l, hl⟩ := hp'.2.1 hbox
      have hc := hinterm_cases q (1, x) l hl
      have hq0 : q = (0, q.2) := Prod.ext hc.1 rfl
      rw [hq0] at hq
      apply hn0 q.2 _ hq
      fin_cases l
      · have h0 := (hadjR0 q.2 x).mp hc.2.2
        intro heq; rw [heq, hx] at h0; cases h0.1
      · have h1 := (hadjR1 q.2 x).mp hc.2.2
        intro heq; rw [heq, hx] at h1; cases h1.2.2
    · exact hn1 x hx hp

/-- VRSP is not associative in general (`(G₁ \boxbackslash G₂) \boxbackslash G₃ ≇
G₁ \boxbackslash (G₂ \boxbackslash G₃)`). -/
lemma vrsp_not_associative :
    IsEmpty (Iso (vrsp (vrsp nonAssocG1 nonAssocG2) nonAssocG3)
      (vrsp nonAssocG1 (vrsp nonAssocG2 nonAssocG3))) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨v⟩ := nonAssoc_left_nonempty
  exact nonAssoc_right_isEmpty.false (φ.toEquiv v)

end Section2And3Witnesses

section CutNonVacuityWitnesses

/-- A 4-vertex acyclic graph realizing a complete-bipartite two-part cut `[X, Y]` (`X = {0, 1}`,
`Y = {2, 3}`). -/
@[expose] def thm1G : LabelledDigraph (Fin 4) (Fin 3) where
  Adj u v l := (u, v, l) ∈
    [(0, 1, 1), (0, 2, 0), (0, 3, 0), (1, 2, 0), (1, 3, 0), (2, 3, 2)]

/-- Joint intended-domain non-vacuity witness for both `vrspIn` and `vrsp` versions of the first
cut decomposition (`X = {0, 1}`, `Y = {2, 3}`). -/
noncomputable def theorem_1_witness :
    Iso thm1G (vrspIn (thm1G.contract {2, 3}) (thm1G.contract {0, 1})) ×
    Iso thm1G (vrsp (thm1G.contract {2, 3}) (thm1G.contract {0, 1})) := by
  let X : Set (Fin 4) := {0, 1}
  let Y : Set (Fin 4) := {2, 3}
  have hacyc : thm1G.IsAcyclic := isAcyclic_of_rank_lt thm1G Fin.val fun u v l h ↦ by
    simp only [thm1G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
  have hYne : Y.Nonempty := ⟨2, Or.inl rfl⟩
  have hdisj : Disjoint X Y := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    fin_cases x <;> revert hx hy <;> decide
  have huniv : X ∪ Y = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y]
    fin_cases x <;> simp
  have hfwd : thm1G.HasNoBackwardArcs X Y := by
    intro y hy x hx l h
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff, thm1G,
      List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hy hx h
    fin_cases y <;> fin_cases x <;> fin_cases l <;> revert hy hx h <;> decide
  have hcomp : IsCompleteBipartiteCut thm1G X Y := by
    rw [isCompleteBipartiteCut_iff_rect hdisj hfwd]
    intro u₁ u₂ v₁ v₂ l hu₁ hu₂ hv₁ hv₂ h₁ h₂
    simp only [X, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hu₂ hv₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
      rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> fin_cases l <;>
      simp [thm1G] at h₁ h₂ ⊢
  have hsync : OnlyCutSynchronising thm1G X Y := by
    constructor
    · intro u hu v hv l huv ⟨a, b, hne, x, y, hx, hy, hxy⟩
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl1 : l = 1 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm1G] at huv ⊢
      subst hl1
      simp only [thm1G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hxy
      rcases hxy with ⟨rfl, rfl, _⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
      · rw [contractMap_of_mem (show (0 : Fin 4) ∈ X from Or.inl rfl)] at hx
        rw [contractMap_of_mem (show (1 : Fin 4) ∈ X from Or.inr rfl)] at hy
        exact hne (hx.symm.trans hy)
      all_goals cases h
    · intro u hu v hv l huv ⟨a, b, hne, x, y, hx, hy, hxy⟩
      simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl2 : l = 2 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm1G] at huv ⊢
      subst hl2
      simp only [thm1G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hxy
      rcases hxy with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨rfl, rfl, _⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · rw [contractMap_of_mem (show (2 : Fin 4) ∈ Y from Or.inl rfl)] at hx
        rw [contractMap_of_mem (show (3 : Fin 4) ∈ Y from Or.inr rfl)] at hy
        exact hne (hx.symm.trans hy)
  have hsrc : thm1G.sources ⊆ X := by
    intro v hv
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (by simp [thm1G]) ((thm1G.mem_sources_iff 2).mp hv 0 0)
    · exact absurd (by simp [thm1G]) ((thm1G.mem_sources_iff 3).mp hv 0 0)
  have hsnk : thm1G.sinks ⊆ Y := by
    intro v hv
    fin_cases v
    · exact absurd (by simp [thm1G]) ((thm1G.mem_sinks_iff 0).mp hv 1 1)
    · exact absurd (by simp [thm1G]) ((thm1G.mem_sinks_iff 1).mp hv 2 0)
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨theorem_1_vrspIn thm1G hacyc hYne hdisj huniv hcomp hsync hsrc hfwd,
    theorem_1_vrsp thm1G hacyc hYne hdisj huniv hcomp hsync hsrc hsnk hfwd⟩

/-- A 6-vertex acyclic graph realizing a three-part cut decomposition (`X₁ = {0, 1}`, `Y = {2, 3}`,
`X₂ = {4, 5}`) with shared cut labels between `[X₁, Y]` and `[Y, X₂]` and a direct `[X₁, X₂]`
arc. -/
@[expose] def thm2G : LabelledDigraph (Fin 6) (Fin 5) where
  Adj u v l := (u, v, l) ∈
    [ (0, 1, 0),
      (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1),
      (2, 3, 2),
      (2, 4, 1), (2, 5, 1), (3, 4, 1), (3, 5, 1),
      (0, 5, 3),
      (4, 5, 4) ]

private lemma thm2_adj_1Y {u v : Fin 6} {l : Fin 5}
    (hu : u ∈ ({0, 1} : Set (Fin 6))) (hv : v ∈ ({2, 3} : Set (Fin 6)))
    (h : thm2G.Adj u v l) : l = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    fin_cases l <;> simp [thm2G] at h ⊢

private lemma thm2_adj_YX2 {u v : Fin 6} {l : Fin 5}
    (hu : u ∈ ({2, 3} : Set (Fin 6))) (hv : v ∈ ({4, 5} : Set (Fin 6)))
    (h : thm2G.Adj u v l) : l = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    fin_cases l <;> simp [thm2G] at h ⊢

/-- Joint intended-domain non-vacuity witness for both `vrspIn` and `vrsp` versions of the
three-part cut decomposition (`X₁ = {0, 1}`, `Y = {2, 3}`, `X₂ = {4, 5}`). -/
noncomputable def theorem_2_witness :
    Iso thm2G (vrspIn (thm2G.contract {2, 3}) (thm2G.contractSeq [{0, 1}, {4, 5}])) ×
    Iso thm2G (vrsp (thm2G.contract {2, 3}) (thm2G.contractSeq [{0, 1}, {4, 5}])) := by
  let X₁ : Set (Fin 6) := {0, 1}
  let Y : Set (Fin 6) := {2, 3}
  let X₂ : Set (Fin 6) := {4, 5}
  have hacyc : thm2G.IsAcyclic := isAcyclic_of_rank_lt thm2G Fin.val fun u v l h ↦ by
    simp only [thm2G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
  have hYne : Y.Nonempty := ⟨2, Or.inl rfl⟩
  have hX2ne : X₂.Nonempty := ⟨4, Or.inl rfl⟩
  have h1Y : Disjoint X₁ Y := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X₁, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    fin_cases x <;> revert hx hy <;> decide
  have hYX2 : Disjoint Y X₂ := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [Y, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    fin_cases x <;> revert hx hy <;> decide
  have h12 : Disjoint X₁ X₂ := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [X₁, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    fin_cases x <;> revert hx hy <;> decide
  have huniv : X₁ ∪ Y ∪ X₂ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, X₁, Y, X₂]
    fin_cases x <;> simp
  have hfwd1Y : thm2G.HasNoBackwardArcs X₁ Y := by
    intro y hy x hx l h
    simp only [Y, X₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;> fin_cases l <;> simp [thm2G] at h
  have hfwdYX2 : thm2G.HasNoBackwardArcs Y X₂ := by
    intro y hy x hx l h
    simp only [X₂, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;> fin_cases l <;> simp [thm2G] at h
  have hfwd12 : thm2G.HasNoBackwardArcs X₁ X₂ := by
    intro y hy x hx l h
    simp only [X₂, X₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hx
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;> fin_cases l <;> simp [thm2G] at h
  have hcomp1Y : IsCompleteBipartiteCut thm2G X₁ Y := by
    rw [isCompleteBipartiteCut_iff_rect h1Y hfwd1Y]
    intro u₁ u₂ v₁ v₂ l hu₁ _ hv₁ hv₂ h₁ _
    obtain rfl := thm2_adj_1Y hu₁ hv₁ h₁
    simp only [X₁, Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> simp [thm2G]
  have hcompYX2 : IsCompleteBipartiteCut thm2G Y X₂ := by
    rw [isCompleteBipartiteCut_iff_rect hYX2 hfwdYX2]
    intro u₁ u₂ v₁ v₂ l hu₁ _ hv₁ hv₂ h₁ _
    obtain rfl := thm2_adj_YX2 hu₁ hv₁ h₁
    simp only [Y, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> simp [thm2G]
  have hdisj_lbl :
      Disjoint (thm2G.cutLabels X₁ X₂) (thm2G.cutLabels X₁ Y ∪ thm2G.cutLabels Y X₂) := by
    rw [Set.disjoint_left]
    rintro l ⟨u, v, huv, hmem⟩ h2
    have hl3 : l = 3 := by
      rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [X₁, X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm2G] at huv ⊢
      · exact False.elim (hfwd12 u hu v hv l huv)
    subst hl3
    rcases h2 with ⟨x, y, hxy, hxmem⟩ | ⟨x, y, hxy, hxmem⟩
    · rcases hxmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · cases thm2_adj_1Y hx hy hxy
      · exact hfwd1Y x hx y hy 3 hxy
    · rcases hxmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · cases thm2_adj_YX2 hx hy hxy
      · exact hfwdYX2 x hx y hy 3 hxy
  have hsync : OnlyThreeCutSynchronising thm2G X₁ Y X₂ := by
    have hseq_not_04 : ∀ l : Fin 5, l = 0 ∨ l = 4 → l ∉ (thm2G.contractSeq [X₁, X₂]).labels := by
      intro l hl ⟨a, b, hne, x, y, hx, hy, hxy⟩
      simp only [thm2G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hxy
      rcases hl with rfl | rfl
      · rcases hxy with ⟨rfl, rfl, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · apply hne; rw [← hx, ← hy]
          exact Quotient.sound (EqvGen.rel 0 1 ⟨X₁, by simp, Or.inl rfl, Or.inr rfl⟩)
        all_goals cases h
      · rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · apply hne; rw [← hx, ← hy]
          exact Quotient.sound (EqvGen.rel 4 5 ⟨X₂, by simp, Or.inl rfl, Or.inr rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv l huv
      simp only [X₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl0 : l = 0 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm2G] at huv ⊢
      exact hseq_not_04 l (Or.inl hl0)
    · intro u hu v hv l huv
      simp only [X₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl4 : l = 4 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm2G] at huv ⊢
      exact hseq_not_04 l (Or.inr hl4)
    · intro u hu v hv l huv ⟨a, b, hne, x, y, hx, hy, hxy⟩
      simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hl2 : l = 2 := by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases l <;>
          simp [thm2G] at huv ⊢
      subst hl2
      simp only [thm2G, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hxy
      rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩ |
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · rw [contractMap_of_mem (show (2 : Fin 6) ∈ Y from Or.inl rfl)] at hx
        rw [contractMap_of_mem (show (3 : Fin 6) ∈ Y from Or.inr rfl)] at hy
        exact hne (hx.symm.trans hy)
      all_goals cases h
  have hsrc : thm2G.sources ⊆ X₁ := by
    intro v hv
    fin_cases v
    · exact Or.inl rfl
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sources_iff 1).mp hv 0 0)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sources_iff 2).mp hv 0 1)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sources_iff 3).mp hv 0 1)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sources_iff 4).mp hv 2 1)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sources_iff 5).mp hv 2 1)
  have hsnk : thm2G.sinks ⊆ X₂ := by
    intro v hv
    fin_cases v
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sinks_iff 0).mp hv 1 0)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sinks_iff 1).mp hv 2 1)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sinks_iff 2).mp hv 3 2)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sinks_iff 3).mp hv 4 1)
    · exact absurd (by simp [thm2G]) ((thm2G.mem_sinks_iff 4).mp hv 5 4)
    · exact Or.inr rfl
  exact ⟨theorem_2_vrspIn thm2G hacyc hYne hX2ne h1Y hYX2 h12 huniv hcomp1Y hcompYX2 hdisj_lbl
      hsync hsrc hfwd1Y hfwdYX2 hfwd12,
    theorem_2_vrsp thm2G hacyc hYne hX2ne h1Y hYX2 h12 huniv hcomp1Y hcompYX2 hdisj_lbl
      hsync hsrc hsnk hfwd1Y hfwdYX2 hfwd12⟩

end CutNonVacuityWitnesses

section Figure3Example

/-- Vertical 3-vertex path factor (`b, c`) of the Cartesian decomposition example. -/
@[expose] def fig3Vert : LabelledDigraph (Fin 3) (Fin 5) where
  Adj u v l := (u = 0 ∧ v = 1 ∧ l = 0) ∨ (u = 1 ∧ v = 2 ∧ l = 1)

/-- Horizontal 4-vertex path factor (`d, e, f`) of the Cartesian decomposition example. -/
@[expose] def fig3Horiz : LabelledDigraph (Fin 4) (Fin 5) where
  Adj u v l := (u = 0 ∧ v = 1 ∧ l = 2) ∨ (u = 1 ∧ v = 2 ∧ l = 3) ∨ (u = 2 ∧ v = 3 ∧ l = 4)

/-- The 12-vertex, 17-arc 3×4 Cartesian grid graph `G = fig3Vert □ fig3Horiz`. -/
@[expose] def fig3Graph : LabelledDigraph (Fin 3 × Fin 4) (Fin 5) :=
  cartesianProd fig3Vert fig3Horiz

lemma fig3_labels_disjoint : Disjoint fig3Vert.labels fig3Horiz.labels := by
  rw [Set.disjoint_left]; rintro l ⟨u, v, h1⟩ ⟨x, y, h2⟩
  rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- Decomposition of the 3×4 Cartesian matrix graph `fig3Graph` under full `vrsp`, `vrspIn`, and
the 2-fold iterative `vrspList` correspondence. -/
noncomputable def fig3_decomp :
    let M := cartesianProd_cartesianMatrixGraph fig3Vert fig3Horiz fig3_labels_disjoint
    Iso fig3Graph (vrsp (fig3Graph.contractSeq M.rowSlices) (fig3Graph.contractSeq M.colSlices)) ×
    Iso fig3Graph (vrspIn (fig3Graph.contractSeq M.rowSlices) (fig3Graph.contractSeq M.colSlices)) ×
    Iso (vrspList 2 (![(⟨Fin 3, fig3Vert⟩ : Σ V : Type, LabelledDigraph V (Fin 5)),
        ⟨Fin 4, fig3Horiz⟩])).2 fig3Graph := by
  have hacycV : fig3Vert.IsAcyclic := isAcyclic_of_rank_lt fig3Vert Fin.val fun u v l h ↦ by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hacycH : fig3Horiz.IsAcyclic := isAcyclic_of_rank_lt fig3Horiz Fin.val fun u v l h ↦ by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hacyc : fig3Graph.IsAcyclic := IsAcyclic.cartesianProd hacycV hacycH
  let Gs : Fin 2 → Σ V : Type, LabelledDigraph V (Fin 5) :=
    ![⟨Fin 3, fig3Vert⟩, ⟨Fin 4, fig3Horiz⟩]
  have hpair : Pairwise (Disjoint on fun i : Fin 2 ↦ (Gs i).2.labels) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact fig3_labels_disjoint
    · exact fig3_labels_disjoint.symm
    · exact absurd rfl hij
  exact ⟨theorem_6_vrsp hacyc _, theorem_6_vrspIn hacyc _,
    vrspList_iso_cartesianProdList 2 Gs hpair⟩

end Figure3Example

end Papers.arxiv_2105_10828
