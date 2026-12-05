module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2108_03281.GVS

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering Graph, GVS Integer Program, Greedy Heuristic, and Degree–Substitution Separation

Formalizes Section 4 (`main.tex:498-683`) and the analytical trade-off observation of Sections 5–6
(`main.tex:740, 787`) of `arXiv:2108.03281`:

- **Covering graph (`main.tex:508`, Fig. 4)**: bipartite graph `coveringGraph` between candidate
  pairs `S` and the expansion 3-set `ES₃`, proved `IsBipartite`.
- **GVS Integer Program (`main.tex:535-548`)**:
  - Formalization Note 4 counterexample (`ipConstraint19_paper_counterexample`) showing that the
    summed Eq. (19) (`main.tex:540`) forbids reusing any substitution across `≥ 2` clauses and
    renders Example 1's own solution infeasible, whereas the per-clause constraint of
    `main.tex:609-610` is exact.
  - Exact equivalence between `GVSIPSolution` and `ThreeSATGVSPlan` / `GVSDecomposition.fullGraph`.
  - **Lexicographic optimality** of Eq. (15) (`obj + (1 / (10 |C|)) * ∑ y_s`): since
    `|S| ≤ 3 |C|`, the tie-breaking term lies in `[0, 3/10] ⊂ [0, 1)`, so minimizing Eq. (15)
    lexicographically minimizes `(maxDegree, #substitutions)`.
- **Greedy by Covering Heuristic (`alg:covering`, `main.tex:666-683`)**: well-founded recursive
  implementation with arbitrary tie-breaker, termination in `≤ |C|` steps, exact covering
  soundness, and IP feasibility.
- **Min-substitutions vs. min-degree separation (`main.tex:740, 787`)**: explicit 2-clause,
  4-variable 3-SAT instance where the unique 1-substitution covering gives `Δ = 7`, while a
  2-substitution covering achieves `Δ = 6 < 7`.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset

section CoveringGraphAndSets

variable {V C : Type*}

/-- The 3 candidate 2-variable subsets covering a 3-SAT clause (`main.tex:508, 558`). -/
def clausePairs [DecidableEq V] (c : ThreeClause V) : Finset (Finset V) :=
  {{c.lit₁.1, c.lit₂.1}, {c.lit₁.1, c.lit₃.1}, {c.lit₂.1, c.lit₃.1}}

/-- Every pair in `clausePairs c` has cardinality `2` and is a subset of `c.vars`. -/
theorem mem_clausePairs_card [DecidableEq V] {c : ThreeClause V} {s : Finset V}
    (hs : s ∈ clausePairs c) : s.card = 2 ∧ s ⊆ c.vars := by
  simp only [clausePairs, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · refine ⟨Finset.card_pair c.ne₁₂, ?_⟩
    intro v hv
    simp only [ThreeClause.mem_vars_iff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    tauto
  · refine ⟨Finset.card_pair c.ne₁₃, ?_⟩
    intro v hv
    simp only [ThreeClause.mem_vars_iff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    tauto
  · refine ⟨Finset.card_pair c.ne₂₃, ?_⟩
    intro v hv
    simp only [ThreeClause.mem_vars_iff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    tauto

/-- Membership characterization of `clausePairs c`. -/
theorem mem_clausePairs_iff [DecidableEq V] {c : ThreeClause V} {s : Finset V} :
    s ∈ clausePairs c ↔
      s = {c.lit₁.1, c.lit₂.1} ∨ s = {c.lit₁.1, c.lit₃.1} ∨ s = {c.lit₂.1, c.lit₃.1} := by
  simp [clausePairs]

/-- Every clause has exactly 3 candidate covering pairs (`main.tex:558`). -/
theorem card_clausePairs [DecidableEq V] (c : ThreeClause V) : (clausePairs c).card = 3 := by
  unfold clausePairs
  have h1 : ({c.lit₁.1, c.lit₂.1} : Finset V) ≠ {c.lit₁.1, c.lit₃.1} := by
    intro h
    have h2 : c.lit₂.1 ∈ ({c.lit₁.1, c.lit₃.1} : Finset V) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h21 | h23
    · exact c.ne₁₂ h21.symm
    · exact c.ne₂₃ h23
  have h2 : ({c.lit₁.1, c.lit₂.1} : Finset V) ≠ {c.lit₂.1, c.lit₃.1} := by
    intro h
    have h1' : c.lit₁.1 ∈ ({c.lit₂.1, c.lit₃.1} : Finset V) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
    rcases h1' with h12 | h13
    · exact c.ne₁₂ h12
    · exact c.ne₁₃ h13
  have h3 : ({c.lit₁.1, c.lit₃.1} : Finset V) ≠ {c.lit₂.1, c.lit₃.1} := by
    intro h
    have h1' : c.lit₁.1 ∈ ({c.lit₂.1, c.lit₃.1} : Finset V) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
    rcases h1' with h12 | h13
    · exact c.ne₁₂ h12
    · exact c.ne₁₃ h13
  rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
  simp [h1, h2]

/-- The 2-variable monomials (as 2-element `Finset V`s) arising from expanding `c.clauseProduct`
(`main.tex:393, 558`, Table 1). -/
def clauseExpPairSets [DecidableEq V] (c : ThreeClause V) : Finset (Finset V) :=
  (if c.lit₁.2 then {{c.lit₂.1, c.lit₃.1}} else ∅) ∪
  (if c.lit₂.2 then {{c.lit₁.1, c.lit₃.1}} else ∅) ∪
  (if c.lit₃.2 then {{c.lit₁.1, c.lit₂.1}} else ∅)

/-- Membership characterization of `clauseExpPairSets c`. -/
theorem mem_clauseExpPairSets_iff [DecidableEq V] {c : ThreeClause V} {s : Finset V} :
    s ∈ clauseExpPairSets c ↔
      (c.lit₁.2 = true ∧ s = {c.lit₂.1, c.lit₃.1}) ∨
      (c.lit₂.2 = true ∧ s = {c.lit₁.1, c.lit₃.1}) ∨
      (c.lit₃.2 = true ∧ s = {c.lit₁.1, c.lit₂.1}) := by
  unfold clauseExpPairSets
  cases c.lit₁.2 <;> cases c.lit₂.2 <;> cases c.lit₃.2 <;> simp

/-- Every expansion 2-variable monomial of `c` belongs to `clausePairs c`. -/
theorem clauseExpPairSets_subset_clausePairs [DecidableEq V] (c : ThreeClause V) :
    clauseExpPairSets c ⊆ clausePairs c := by
  intro s hs
  unfold clauseExpPairSets at hs
  unfold clausePairs
  cases b1 : c.lit₁.2 <;> cases b2 : c.lit₂.2 <;> cases b3 : c.lit₃.2 <;>
    simp [b1, b2, b3] at hs ⊢ <;> tauto

/-- The set `S` of all candidate 2-variable substitutions appearing in at least one clause
(`main.tex:508, 584`). -/
def allCandidatePairs [DecidableEq V] [Fintype C] (I : C → ThreeClause V) : Finset (Finset V) :=
  Finset.univ.biUnion fun c : C ↦ clausePairs (I c)

/-- Membership characterization of `allCandidatePairs I`. -/
theorem mem_allCandidatePairs_iff [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {s : Finset V} : s ∈ allCandidatePairs I ↔ ∃ c : C, s ∈ clausePairs (I c) := by
  simp [allCandidatePairs]

/-- Every candidate pair in `S` has cardinality `2`. -/
theorem mem_allCandidatePairs_card [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {s : Finset V} (hs : s ∈ allCandidatePairs I) : s.card = 2 := by
  obtain ⟨c, _, hsc⟩ := Finset.mem_biUnion.1 hs
  exact (mem_clausePairs_card hsc).1

/-- Cardinality bound `|S| ≤ 3 |C|`: each 3-clause contributes at most `3` candidate pairs. -/
theorem card_allCandidatePairs_le [DecidableEq V] [Fintype C] (I : C → ThreeClause V) :
    (allCandidatePairs I).card ≤ 3 * Fintype.card C := by
  calc (allCandidatePairs I).card
      ≤ ∑ c : C, (clausePairs (I c)).card := Finset.card_biUnion_le
    _ = ∑ _c : C, 3 := Finset.sum_congr rfl fun c _ ↦ card_clausePairs (I c)
    _ = 3 * Fintype.card C := by simp [mul_comm]

/-- The set `P` of all 2-variable monomials arising from the product expansion of all clauses
(`main.tex:393, 585`). -/
def allExpansionPairs [DecidableEq V] [Fintype C] (I : C → ThreeClause V) : Finset (Finset V) :=
  Finset.univ.biUnion fun c : C ↦ clauseExpPairSets (I c)

/-- Membership characterization of `allExpansionPairs I`. -/
theorem mem_allExpansionPairs_iff [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {s : Finset V} : s ∈ allExpansionPairs I ↔ ∃ c : C, s ∈ clauseExpPairSets (I c) := by
  simp [allExpansionPairs]

/-- Every expansion pair in `P` is a candidate pair in `S`. -/
theorem allExpansionPairs_subset_allCandidatePairs [DecidableEq V] [Fintype C]
    (I : C → ThreeClause V) :
    allExpansionPairs I ⊆ allCandidatePairs I := by
  intro s hs
  obtain ⟨c, hc, hsc⟩ := Finset.mem_biUnion.1 hs
  exact Finset.mem_biUnion.2 ⟨c, hc, clauseExpPairSets_subset_clausePairs (I c) hsc⟩

/-- Every expansion pair in `P` has cardinality `2`. -/
theorem mem_allExpansionPairs_card [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {s : Finset V} (hs : s ∈ allExpansionPairs I) : s.card = 2 :=
  mem_allCandidatePairs_card (allExpansionPairs_subset_allCandidatePairs I hs)

/-- The expansion 3-set `ES₃` of all 3-variable monomials from the clauses (`main.tex:508`). -/
def expansionThreeSet [DecidableEq V] [Fintype C] (I : C → ThreeClause V) : Finset (Finset V) :=
  Finset.univ.image fun c : C ↦ (I c).vars

/-- Membership characterization of `expansionThreeSet I`. -/
theorem mem_expansionThreeSet_iff [DecidableEq V] [Fintype C] {I : C → ThreeClause V}
    {m : Finset V} : m ∈ expansionThreeSet I ↔ ∃ c : C, (I c).vars = m := by
  simp [expansionThreeSet]

/-- The bipartite **covering graph** (`main.tex:508`, Fig. 4) on vertex set `S ⊕ ES₃`, placing an
edge between a candidate pair `s ∈ S` and a 3-monomial `m ∈ ES₃` iff `s ⊆ m`. -/
def coveringGraph [DecidableEq V] [Fintype C] (I : C → ThreeClause V) :
    SimpleGraph (allCandidatePairs I ⊕ expansionThreeSet I) where
  Adj u v :=
    (∃ (s : allCandidatePairs I) (m : expansionThreeSet I),
      u = .inl s ∧ v = .inr m ∧ s.1 ⊆ m.1) ∨
    (∃ (s : allCandidatePairs I) (m : expansionThreeSet I),
      u = .inr m ∧ v = .inl s ∧ s.1 ⊆ m.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨s, m, rfl, rfl, hsub⟩ | ⟨s, m, rfl, rfl, hsub⟩
    · exact Or.inr ⟨s, m, rfl, rfl, hsub⟩
    · exact Or.inl ⟨s, m, rfl, rfl, hsub⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨s, m, h1, h2, _⟩ | ⟨s, m, h1, h2, _⟩
    · exact Sum.inl_ne_inr (h1.symm.trans h2)
    · exact Sum.inr_ne_inl (h1.symm.trans h2)⟩

/-- The covering graph is bipartite (`main.tex:508`). -/
theorem coveringGraph_isBipartite [DecidableEq V] [Fintype C] (I : C → ThreeClause V) :
    (coveringGraph I).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun w ↦ match w with | .inl _ => 0 | .inr _ => 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ <;> simp

end CoveringGraphAndSets

section ThreeSATGVSPlanAndIP

variable {V C : Type*}

/-- A valid 3-SAT global variable substitution plan choosing a subset `usedSubs ⊆ S` of pair
substitutions and assigning each clause `c` a covering pair `cover c ∈ clausePairs (I c)` active in
`usedSubs`. -/
structure ThreeSATGVSPlan [DecidableEq V] [Fintype C] (I : C → ThreeClause V) where
  /-- Pair substitution selected to cover clause `c`. -/
  cover : C → Finset V
  /-- Every clause's chosen pair is one of its 3 candidate pairs. -/
  cover_mem : ∀ c : C, cover c ∈ clausePairs (I c)
  /-- Set `U ⊆ S` of active global substitutions. -/
  usedSubs : Finset (Finset V)
  /-- Every clause's covering pair is active in `U`. -/
  cover_mem_used : ∀ c : C, cover c ∈ usedSubs
  /-- All active substitutions are candidate pairs in `S`. -/
  used_subset : usedSubs ⊆ allCandidatePairs I

/-- Convert a `ThreeSATGVSPlan I` (on an instance with distinct 3-variable monomials, as in Sec. 4)
into a general `GVSDecomposition V` with `|u| = 2` and `m_u = 1`. -/
noncomputable def ThreeSATGVSPlan.toGVSDecomposition [DecidableEq V] [Fintype C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I) :
    GVSDecomposition V := by
  classical
  let pickClause : Finset V → Option C := fun m ↦
    if h : ∃ c : C, (I c).vars = m then some h.choose else none
  let fA : Finset V → Finset V := fun m ↦
    match pickClause m with
    | some c => plan.cover c
    | none => ∅
  let fB : Finset V → Finset V := fun m ↦ m \ fA m
  have hpick : ∀ m ∈ expansionThreeSet I, ∃ c : C, pickClause m = some c ∧ (I c).vars = m := by
    intro m hm
    obtain ⟨c₀, _, hc₀⟩ := Finset.mem_image.1 hm
    have hex : ∃ c : C, (I c).vars = m := ⟨c₀, hc₀⟩
    exact ⟨hex.choose, by simp [pickClause, hex], hex.choose_spec⟩
  refine
    { monomials := expansionThreeSet I
      monomial_card_ge_three := fun m hm ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hm
        rw [(I c).card_vars]
      subs := plan.usedSubs
      sub_card_ge_two := fun u hu ↦ by
        rw [mem_allCandidatePairs_card (plan.used_subset hu)]
      slackCount := fun _ ↦ 1
      factorA := fA
      factorB := fB
      split_disjoint := fun m _ ↦ Finset.disjoint_sdiff
      split_union := fun m hm ↦ by
        obtain ⟨c, hpc, hvars⟩ := hpick m hm
        have hfA : fA m = plan.cover c := by simp [fA, hpc]
        have hsub : plan.cover c ⊆ m := hvars ▸ (mem_clausePairs_card (plan.cover_mem c)).2
        simp [fB, hfA, Finset.union_sdiff_of_subset hsub]
      split_nonemptyA := fun m hm ↦ by
        obtain ⟨c, hpc, _⟩ := hpick m hm
        have hfA : fA m = plan.cover c := by simp [fA, hpc]
        rw [hfA]
        exact Finset.card_pos.1 (by rw [(mem_clausePairs_card (plan.cover_mem c)).1]; omega)
      split_nonemptyB := fun m hm ↦ by
        obtain ⟨c, hpc, hvars⟩ := hpick m hm
        have hfA : fA m = plan.cover c := by simp [fA, hpc]
        have hsub : plan.cover c ⊆ m := hvars ▸ (mem_clausePairs_card (plan.cover_mem c)).2
        have hcard : (m \ plan.cover c).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, ← hvars, (I c).card_vars,
            (mem_clausePairs_card (plan.cover_mem c)).1]
        exact Finset.card_pos.1 (by simp [fB, hfA, hcard])
      factorA_mem_subs := fun m hm _ ↦ by
        obtain ⟨c, hpc, _⟩ := hpick m hm
        have hfA : fA m = plan.cover c := by simp [fA, hpc]
        rw [hfA]; exact plan.cover_mem_used c
      factorB_mem_subs := fun m hm hge2 ↦ by
        obtain ⟨c, hpc, hvars⟩ := hpick m hm
        have hfA : fA m = plan.cover c := by simp [fA, hpc]
        have hsub : plan.cover c ⊆ m := hvars ▸ (mem_clausePairs_card (plan.cover_mem c)).2
        have hcard : (fB m).card = 1 := by
          simp only [fB, hfA]
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, ← hvars, (I c).card_vars,
            (mem_clausePairs_card (plan.cover_mem c)).1]
        omega }

/-- `plan.toGVSDecomposition.subs` equals `plan.usedSubs`. -/
@[simp] theorem ThreeSATGVSPlan.toGVSDecomposition_subs [DecidableEq V] [Fintype C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I) :
    plan.toGVSDecomposition.subs = plan.usedSubs := by
  simp [ThreeSATGVSPlan.toGVSDecomposition]

/-- `plan.toGVSDecomposition.monomials` equals `expansionThreeSet I`. -/
@[simp] theorem ThreeSATGVSPlan.toGVSDecomposition_monomials [DecidableEq V] [Fintype C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I) :
    plan.toGVSDecomposition.monomials = expansionThreeSet I := by
  simp [ThreeSATGVSPlan.toGVSDecomposition]

/-- `plan.toGVSDecomposition.slackCount` is identically `1`. -/
@[simp] theorem ThreeSATGVSPlan.toGVSDecomposition_slackCount [DecidableEq V] [Fintype C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I) (u : Finset V) :
    plan.toGVSDecomposition.slackCount u = 1 := by
  simp [ThreeSATGVSPlan.toGVSDecomposition]

/-- When distinct clauses have distinct 3-variable monomials, `plan.toGVSDecomposition` recovers
`plan.cover c` as `factorA ((I c).vars)` and `(I c).vars \ plan.cover c` as `factorB ((I c).vars)`.
-/
theorem ThreeSATGVSPlan.toGVSDecomposition_factors [DecidableEq V] [Fintype C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars) (c : C) :
    plan.toGVSDecomposition.factorA (I c).vars = plan.cover c ∧
      plan.toGVSDecomposition.factorB (I c).vars = (I c).vars \ plan.cover c := by
  classical
  have hex : ∃ c' : C, (I c').vars = (I c).vars := ⟨c, rfl⟩
  have hch : hex.choose = c := hinj hex.choose_spec
  simp [ThreeSATGVSPlan.toGVSDecomposition, hex, hch]

/-- Exact degree formula for every vertex of the full derived graph of `plan.toGVSDecomposition`. -/
theorem ThreeSATGVSPlan.fullGraph_degrees [Fintype V] [Fintype C] [DecidableEq V]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] :
    let D := plan.toGVSDecomposition
    let G := D.fullGraph (allExpansionPairs I)
    (∀ (u : D.subs) (k : Fin (D.slackCount u.1)), G.degree (.slack1 u k) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ (u : D.subs) (i : u.1), G.degree (.slack2 u i) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ a : V,
      let U_a := plan.usedSubs.filter fun s ↦ a ∈ s
      let P_a := (allExpansionPairs I).filter fun s ↦ a ∈ s
      G.degree (.var a) =
        4 * U_a.card - (P_a ∩ U_a).card + P_a.card +
          (Finset.univ.filter fun c : C ↦ a ∈ (I c).vars ∧ a ∉ plan.cover c).card) ∧
    (∀ u : D.subs,
      G.degree (.sub u) = 5 + (Finset.univ.filter fun c : C ↦ plan.cover c = u.1).card) := by
  classical
  let D := plan.toGVSDecomposition
  have hpair : ∀ u ∈ D.subs, u.card = 2 := fun u hu ↦
    mem_allCandidatePairs_card (plan.used_subset hu)
  have hm1 : ∀ u ∈ D.subs, D.slackCount u = 1 := fun _ _ ↦ rfl
  have hbase := D.fullGraph_degrees_threeSAT (allExpansionPairs I)
    (fun e he ↦ mem_allExpansionPairs_card he) hpair hm1
  refine ⟨hbase.1, hbase.2.1, ?_, ?_⟩
  · intro a
    dsimp only
    rw [hbase.2.2.1 a]
    have hsubs_eq : D.subsContaining a = plan.usedSubs.filter fun s ↦ a ∈ s := by
      ext s
      simp only [GVSDecomposition.mem_subsContaining_iff, Finset.mem_filter, D,
        ThreeSATGVSPlan.toGVSDecomposition_subs]
    have hunsub_eq : (D.unsubMonomials a).card =
        (Finset.univ.filter fun c : C ↦ a ∈ (I c).vars ∧ a ∉ plan.cover c).card := by
      have hmE_of : ∀ {m}, m ∈ D.unsubMonomials a → m ∈ expansionThreeSet I := fun hm ↦
        (D.mem_unsubMonomials_iff.1 hm).1
      refine Finset.card_bij (fun m hm ↦ Classical.choose (Finset.mem_image.1 (hmE_of hm)))
        ?_ ?_ ?_
      · intro m hm
        let c := Classical.choose (Finset.mem_image.1 (hmE_of hm))
        have hc : (I c).vars = m := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm))).2
        have hfac := plan.toGVSDecomposition_factors hinj c
        have hAB := (D.mem_unsubMonomials_iff.1 hm).2
        rw [← hc, hfac.1, hfac.2] at hAB
        refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
        rcases hAB with hA | hB
        · have h2 := (mem_clausePairs_card (plan.cover_mem c)).1
          rw [hA, Finset.card_singleton] at h2; omega
        · have ham : a ∈ (I c).vars \ plan.cover c := hB ▸ Finset.mem_singleton_self a
          exact Finset.mem_sdiff.1 ham
      · intro m₁ hm₁ m₂ hm₂ hEqc
        have hc₁ := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm₁))).2
        have hc₂ := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm₂))).2
        rw [← hc₁, ← hc₂, hEqc]
      · intro c hc
        obtain ⟨_, hac, hanot⟩ := Finset.mem_filter.1 hc
        have hsub : plan.cover c ⊆ (I c).vars := (mem_clausePairs_card (plan.cover_mem c)).2
        have hsdiff_card : ((I c).vars \ plan.cover c).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, (I c).card_vars,
            (mem_clausePairs_card (plan.cover_mem c)).1]
        have hsdiff_eq : (I c).vars \ plan.cover c = {a} := by
          obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hsdiff_card
          have hab : a ∈ ({b} : Finset V) := hb ▸ Finset.mem_sdiff.2 ⟨hac, hanot⟩
          rw [← Finset.mem_singleton.1 hab] at hb
          exact hb
        have hfac := plan.toGVSDecomposition_factors hinj c
        have hm_mem : (I c).vars ∈ D.unsubMonomials a :=
          D.mem_unsubMonomials_iff.2
            ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩, Or.inr (hfac.2.trans hsdiff_eq)⟩
        refine ⟨(I c).vars, hm_mem, ?_⟩
        exact hinj (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm_mem))).2
    rw [hsubs_eq, hunsub_eq]
  · intro u
    rw [hbase.2.2.2 u]
    congr 1
    have hmE_of : ∀ {m}, m ∈ D.monomialsUsing u.1 → m ∈ expansionThreeSet I := fun hm ↦
      (D.mem_monomialsUsing_iff.1 hm).1
    refine Finset.card_bij (fun m hm ↦ Classical.choose (Finset.mem_image.1 (hmE_of hm)))
      ?_ ?_ ?_
    · intro m hm
      let c := Classical.choose (Finset.mem_image.1 (hmE_of hm))
      have hc : (I c).vars = m := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm))).2
      have hfac := plan.toGVSDecomposition_factors hinj c
      have hAB := (D.mem_monomialsUsing_iff.1 hm).2
      rw [← hc, hfac.1, hfac.2] at hAB
      refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
      rcases hAB with hA | hB
      · exact hA
      · have hsub : plan.cover c ⊆ (I c).vars := (mem_clausePairs_card (plan.cover_mem c)).2
        have hcard1 : ((I c).vars \ plan.cover c).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, (I c).card_vars,
            (mem_clausePairs_card (plan.cover_mem c)).1]
        have hcard2 := hpair u.1 u.2
        rw [hB] at hcard1; omega
    · intro m₁ hm₁ m₂ hm₂ hEqc
      have hc₁ := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm₁))).2
      have hc₂ := (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm₂))).2
      rw [← hc₁, ← hc₂, hEqc]
    · intro c hc
      have hcov : plan.cover c = u.1 := (Finset.mem_filter.1 hc).2
      have hfac := plan.toGVSDecomposition_factors hinj c
      have hm_mem : (I c).vars ∈ D.monomialsUsing u.1 :=
        D.mem_monomialsUsing_iff.2
          ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩, Or.inl (hfac.1.trans hcov)⟩
      refine ⟨(I c).vars, hm_mem, ?_⟩
      exact hinj (Classical.choose_spec (Finset.mem_image.1 (hmE_of hm_mem))).2

/-- The paper's literal Eq. (19) (`main.tex:540`), summing over all clauses `c ∈ C`:
`∑_{c ∈ C} z(c, s) - y_s ≤ 0`. -/
def paperIPConstraint19 [Fintype C] (z : C → Finset V → Bool) (y : Finset V → Bool)
    (s : Finset V) : Prop :=
  (∑ c : C, boolInt (z c s)) - boolInt (y s) ≤ 0

/-- **Formalization Note 4 (counterexample to Eq. (19), `main.tex:540`)**:
1. The summed constraint `∑_c z(c, s) - y_s ≤ 0` fails on Example 1's own optimal solution
   (`y_{1,3} = 1`, `z(c₀, s_{1,3}) = z(c₁, s_{1,3}) = 1`), where `2 - 1 = 1 > 0`.
2. In general, any `(y, z)` satisfying Eq. (18) (every clause covered once) and the literal summed
   Eq. (19) must activate at least `|C|` substitutions (`∑_s y_s ≥ |C|`), prohibiting any global
   substitution reuse across two or more clauses. -/
theorem ipConstraint19_paper_counterexample :
    (let s13 : Finset (Fin 5) := {0, 2}
     let z : Fin 4 → Finset (Fin 5) → Bool := fun c s ↦
       if (c = 0 ∨ c = 1) ∧ s = s13 then true else false
     let y : Finset (Fin 5) → Bool := fun s ↦ if s = s13 then true else false
     ¬ paperIPConstraint19 z y s13) ∧
    (∀ (V' C' : Type) [DecidableEq V'] [Fintype C'] (I : C' → ThreeClause V')
      (z : C' → Finset V' → Bool) (y : Finset V' → Bool),
      (∀ c : C', ((clausePairs (I c)).filter fun s ↦ z c s = true).card = 1) →
      (∀ c : C', ∀ s, z c s = true → s ∈ clausePairs (I c)) →
      (∀ s ∈ allCandidatePairs I, paperIPConstraint19 z y s) →
      (Fintype.card C' : ℤ) ≤ ∑ s ∈ allCandidatePairs I, boolInt (y s)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro h
    unfold paperIPConstraint19 at h
    simp [Fin.sum_univ_four] at h
  · intro V' C' _ _ I z y hcover hzsup h19
    have hsum_c : ∀ c : C', ∑ s ∈ allCandidatePairs I, boolInt (z c s) = 1 := by
      intro c
      have hsub : clausePairs (I c) ⊆ allCandidatePairs I := fun s hs ↦
        Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, hs⟩
      have h1 : ∑ s ∈ allCandidatePairs I, boolInt (z c s) =
          ∑ s ∈ clausePairs (I c), boolInt (z c s) := by
        symm
        refine Finset.sum_subset hsub fun s _ hnot ↦ ?_
        cases hz : z c s
        · simp
        · exact (hnot (hzsup c s hz)).elim
      rw [h1]
      have hstep : ∀ s, boolInt (z c s) = if z c s = true then 1 else 0 := fun s ↦ by
        cases z c s <;> simp
      simp_rw [hstep]
      rw [Finset.sum_boole, hcover c]
      norm_num
    calc (Fintype.card C' : ℤ) = ∑ _c : C', (1 : ℤ) := by simp
      _ = ∑ c : C', ∑ s ∈ allCandidatePairs I, boolInt (z c s) :=
          Finset.sum_congr rfl fun c _ ↦ (hsum_c c).symm
      _ = ∑ s ∈ allCandidatePairs I, ∑ c : C', boolInt (z c s) := Finset.sum_comm
      _ ≤ ∑ s ∈ allCandidatePairs I, boolInt (y s) :=
          Finset.sum_le_sum fun s hs ↦ by
            have := h19 s hs; unfold paperIPConstraint19 at this; omega

/-- A feasible solution to the repaired GVS Integer Program (Eqs. 16–21, `main.tex:537-543`,
with per-clause linking constraint `z(c, s) ≤ y_s` from `main.tex:609-610`). -/
structure GVSIPSolution [Fintype V] [Fintype C] [DecidableEq V] (I : C → ThreeClause V) where
  /-- Upper bound `obj ∈ ℕ` on the maximum vertex degree (`main.tex:541`). -/
  obj : ℕ
  /-- Binary substitution indicators `y_s ∈ {0, 1}` (`main.tex:542`). -/
  y : Finset V → Bool
  /-- Binary covering indicators `z(c, s) ∈ {0, 1}` (`main.tex:520, 542`). -/
  z : C → Finset V → Bool
  /-- `y_s = 1` only for candidate pairs `s ∈ S`. -/
  y_support : ∀ s, y s = true → s ∈ allCandidatePairs I
  /-- `z(c, s) = 1` only when `s ∈ clausePairs (I c)`. -/
  z_support : ∀ c s, z c s = true → s ∈ clausePairs (I c)
  /-- Eq. (16) (`main.tex:537`): degree bound for every literal vertex `x_a`. -/
  deg_var_le : ∀ a : V,
    let S_a := (allCandidatePairs I).filter fun s ↦ a ∈ s
    let P_a := (allExpansionPairs I).filter fun s ↦ a ∈ s
    4 * (S_a.filter fun s ↦ y s = true).card - (P_a.filter fun s ↦ y s = true).card +
      P_a.card +
      (Finset.univ.filter fun c : C ↦
        ∃ s ∈ clausePairs (I c), a ∈ (I c).vars ∧ a ∉ s ∧ z c s = true).card ≤ obj
  /-- Eq. (17) (`main.tex:538`): degree bound for every substitution variable `u_s`. -/
  deg_sub_le : ∀ s ∈ allCandidatePairs I,
    5 + (Finset.univ.filter fun c : C ↦ z c s = true).card ≤ obj
  /-- Eq. (18) (`main.tex:539`): each clause is covered by exactly one candidate pair. -/
  set_cover : ∀ c : C, ((clausePairs (I c)).filter fun s ↦ z c s = true).card = 1
  /-- Repaired Eq. (19) (`main.tex:540, 609-610`): per-clause linking `z(c, s) ≤ y_s`. -/
  sub_indicator : ∀ c : C, ∀ s ∈ clausePairs (I c), z c s = true → y s = true

namespace GVSIPSolution

variable [Fintype V] [Fintype C] [DecidableEq V] {I : C → ThreeClause V}

/-- Number of active substitutions `∑_{s ∈ S} y_s`. -/
def subCount (sol : GVSIPSolution I) : ℕ :=
  ((allCandidatePairs I).filter fun s ↦ sol.y s = true).card

/-- Characterization of `sol.subCount` as the cardinality of active candidate pairs. -/
theorem subCount_eq_card_filter (sol : GVSIPSolution I) :
    sol.subCount = ((allCandidatePairs I).filter fun s ↦ sol.y s = true).card := by
  rfl

/-- The GVS IP objective Eq. (15) (`main.tex:536`): `obj + (1 / (10 |C|)) * ∑_{s ∈ S} y_s`. -/
noncomputable def objective (sol : GVSIPSolution I) : ℝ :=
  (sol.obj : ℝ) + (sol.subCount : ℝ) / (10 * (Fintype.card C : ℝ))

/-- Additive formula for `sol.objective`. -/
theorem objective_eq_add (sol : GVSIPSolution I) :
    sol.objective = (sol.obj : ℝ) + (sol.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) := by
  rfl

/-- The tie-breaking penalty satisfies `0 ≤ (∑ y_s) / (10 |C|) ≤ 3 / 10 < 1` whenever `C` is
nonempty. -/
theorem penalty_bounds [Nonempty C] (sol : GVSIPSolution I) :
    0 ≤ (sol.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) ∧
      (sol.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) ≤ 3 / 10 := by
  have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hle : sol.subCount ≤ 3 * Fintype.card C :=
    (Finset.card_filter_le _ _).trans (card_allCandidatePairs_le I)
  have hleR : (sol.subCount : ℝ) ≤ 3 * (Fintype.card C : ℝ) := by exact_mod_cast hle
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- **Lexicographic optimality of Eq. (15) (`main.tex:536, 546`)**: because the tie-breaking penalty
lies strictly in `[0, 3/10] ⊂ [0, 1)`, comparing `objective` values compares `(obj, subCount)`
lexicographically — strictly prioritizing minimum maximum degree `obj` first, and minimum
substitution count (ancillary qubits `4 * subCount`) second. -/
theorem objective_le_iff_lex [Nonempty C] (sol₁ sol₂ : GVSIPSolution I) :
    sol₁.objective ≤ sol₂.objective ↔
      sol₁.obj < sol₂.obj ∨ (sol₁.obj = sol₂.obj ∧ sol₁.subCount ≤ sol₂.subCount) := by
  have hCpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hp1 := sol₁.penalty_bounds
  have hp2 := sol₂.penalty_bounds
  unfold objective
  constructor
  · intro hle
    by_cases hlt : sol₁.obj < sol₂.obj
    · exact Or.inl hlt
    · by_cases heq : sol₁.obj = sol₂.obj
      · right
        refine ⟨heq, ?_⟩
        rw [heq] at hle
        have hdiv : (sol₁.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) ≤
            (sol₂.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) := by linarith
        have hmul : (sol₁.subCount : ℝ) ≤ (sol₂.subCount : ℝ) :=
          (div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 10 * Fintype.card C)).1 hdiv
        exact_mod_cast hmul
      · have hgt : sol₂.obj + 1 ≤ sol₁.obj := by omega
        have hgtR : (sol₂.obj : ℝ) + 1 ≤ (sol₁.obj : ℝ) := by exact_mod_cast hgt
        linarith
  · rintro (hlt | ⟨heq, hsc⟩)
    · have hge : sol₁.obj + 1 ≤ sol₂.obj := by omega
      have hgeR : (sol₁.obj : ℝ) + 1 ≤ (sol₂.obj : ℝ) := by exact_mod_cast hge
      linarith
    · rw [heq]
      have hscR : (sol₁.subCount : ℝ) ≤ (sol₂.subCount : ℝ) := by exact_mod_cast hsc
      have hdiv : (sol₁.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) ≤
          (sol₂.subCount : ℝ) / (10 * (Fintype.card C : ℝ)) :=
        div_le_div_of_nonneg_right hscR (by linarith)
      linarith

/-- Extract the underlying `ThreeSATGVSPlan I` from any feasible IP solution `sol`. -/
noncomputable def toPlan (sol : GVSIPSolution I) : ThreeSATGVSPlan I := by
  classical
  have hex : ∀ c : C, ∃ s ∈ clausePairs (I c), sol.z c s = true := fun c ↦ by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [sol.set_cover c]; omega)
    exact ⟨s, (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
  refine
    { cover := fun c ↦ (hex c).choose
      cover_mem := fun c ↦ (hex c).choose_spec.1
      usedSubs := (allCandidatePairs I).filter fun s ↦ sol.y s = true
      cover_mem_used := fun c ↦ by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c,
          (hex c).choose_spec.1⟩, sol.sub_indicator c _ (hex c).choose_spec.1
          (hex c).choose_spec.2⟩
      used_subset := Finset.filter_subset _ _ }

/-- The selected covering pair in `sol.toPlan` satisfies `sol.z c (sol.toPlan.cover c) = true`. -/
theorem z_toPlan_cover (sol : GVSIPSolution I) (c : C) :
    sol.z c (sol.toPlan.cover c) = true := by
  classical
  have hex : ∃ s ∈ clausePairs (I c), sol.z c s = true := by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [sol.set_cover c]; omega)
    exact ⟨s, (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
  exact hex.choose_spec.2

/-- **Soundness of the GVS IP (`main.tex:535-548`)**: the full derived graph of any feasible IP
solution `sol` has maximum degree at most `sol.obj` (when `C` is nonempty). -/
theorem toPlan_maxDegree_le [Nonempty C] (sol : GVSIPSolution I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (sol.toPlan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] :
    (sol.toPlan.toGVSDecomposition.fullGraph (allExpansionPairs I)).maxDegree ≤ sol.obj := by
  classical
  let plan := sol.toPlan
  let D := plan.toGVSDecomposition
  let G := D.fullGraph (allExpansionPairs I)
  have hdeg := plan.fullGraph_degrees hinj
  dsimp only at hdeg
  have h5_le_obj : 5 ≤ sol.obj := by
    obtain ⟨c₀⟩ := ‹Nonempty C›
    have hs : plan.cover c₀ ∈ allCandidatePairs I :=
      Finset.mem_biUnion.2 ⟨c₀, Finset.mem_univ c₀, plan.cover_mem c₀⟩
    have h14 := sol.deg_sub_le (plan.cover c₀) hs
    omega
  have hcover_iff : ∀ c : C, ∀ s, sol.z c s = true ↔ s = plan.cover c := by
    intro c s
    have hcard1 := sol.set_cover c
    obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 hcard1
    have hcov_mem : plan.cover c ∈ (clausePairs (I c)).filter fun t ↦ sol.z c t = true :=
      Finset.mem_filter.2 ⟨plan.cover_mem c, sol.z_toPlan_cover c⟩
    have hcov_eq : plan.cover c = s₀ := Finset.mem_singleton.1 (hs₀ ▸ hcov_mem)
    constructor
    · intro hz
      have hmem : s ∈ (clausePairs (I c)).filter fun t ↦ sol.z c t = true :=
        Finset.mem_filter.2 ⟨sol.z_support c s hz, hz⟩
      exact (Finset.mem_singleton.1 (hs₀ ▸ hmem)).trans hcov_eq.symm
    · rintro rfl
      exact (Finset.mem_filter.1 hcov_mem).2
  refine SimpleGraph.maxDegree_le_of_forall_degree_le G sol.obj fun w ↦ ?_
  cases w with
  | slack1 u k =>
    have hmem : G.degree (.slack1 u k) ∈ ({2, 3} : Set ℕ) := hdeg.1 u k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h2 | h3 <;> omega
  | slack2 u i =>
    have hmem : G.degree (.slack2 u i) ∈ ({2, 3} : Set ℕ) := hdeg.2.1 u i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h2 | h3 <;> omega
  | sub u =>
    have hdu : G.degree (.sub u) = 5 + (Finset.univ.filter fun c : C ↦ plan.cover c = u.1).card :=
      hdeg.2.2.2 u
    rw [hdu]
    have hflt : (Finset.univ.filter fun c : C ↦ plan.cover c = u.1) =
        (Finset.univ.filter fun c : C ↦ sol.z c u.1 = true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcover_iff c u.1]
      exact eq_comm
    rw [hflt]
    exact sol.deg_sub_le u.1 (plan.used_subset u.2)
  | var a =>
    have hda := hdeg.2.2.1 a
    change G.degree (.var a) ≤ sol.obj
    rw [hda]
    have h13 := sol.deg_var_le a
    dsimp only at h13
    have hU : plan.usedSubs.filter (fun s ↦ a ∈ s) =
        ((allCandidatePairs I).filter fun s ↦ a ∈ s).filter fun s ↦ sol.y s = true := by
      ext s
      simp only [plan, toPlan, Finset.mem_filter]
      tauto
    have hPU : ((allExpansionPairs I).filter fun s ↦ a ∈ s) ∩
        (plan.usedSubs.filter fun s ↦ a ∈ s) =
        ((allExpansionPairs I).filter fun s ↦ a ∈ s).filter fun s ↦ sol.y s = true := by
      ext s
      simp only [Finset.mem_inter, Finset.mem_filter, plan, toPlan]
      constructor
      · rintro ⟨⟨hP, ha⟩, ⟨_, hy⟩, _⟩; exact ⟨⟨hP, ha⟩, hy⟩
      · rintro ⟨⟨hP, ha⟩, hy⟩
        exact ⟨⟨hP, ha⟩, ⟨allExpansionPairs_subset_allCandidatePairs I hP, hy⟩, ha⟩
    have hunsub : (Finset.univ.filter fun c : C ↦ a ∈ (I c).vars ∧ a ∉ plan.cover c) =
        (Finset.univ.filter fun c : C ↦
          ∃ s ∈ clausePairs (I c), a ∈ (I c).vars ∧ a ∉ s ∧ sol.z c s = true) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hnot⟩
        exact ⟨plan.cover c, plan.cover_mem c, ha, hnot, (hcover_iff c _).2 rfl⟩
      · rintro ⟨s, _, ha, hnot, hz⟩
        rw [(hcover_iff c s).1 hz] at hnot
        exact ⟨ha, hnot⟩
    rw [hPU, hU, hunsub]
    exact h13

end GVSIPSolution

/-- **Completeness of the GVS IP (`main.tex:535-548`)**: every valid 3-SAT GVS plan `plan` induces
a feasible IP solution with `obj = Δ(G_full)` and `subCount = |U|` (when `C` is nonempty). -/
noncomputable def ThreeSATGVSPlan.toIPSolution [Fintype V] [Fintype C] [DecidableEq V] [Nonempty C]
    {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] :
    GVSIPSolution I := by
  classical
  let D := plan.toGVSDecomposition
  let G := D.fullGraph (allExpansionPairs I)
  have hdeg := plan.fullGraph_degrees hinj
  dsimp only at hdeg
  have h5_le_max : 5 ≤ G.maxDegree := by
    obtain ⟨c₀⟩ := ‹Nonempty C›
    let u₀ : D.subs := ⟨plan.cover c₀, plan.cover_mem_used c₀⟩
    have hdu : G.degree (.sub u₀) = 5 + (Finset.univ.filter fun c : C ↦ plan.cover c = u₀.1).card :=
      hdeg.2.2.2 u₀
    have hle := G.degree_le_maxDegree (.sub u₀)
    omega
  refine
    { obj := G.maxDegree
      y := fun s ↦ decide (s ∈ plan.usedSubs)
      z := fun c s ↦ decide (s = plan.cover c)
      y_support := fun s hs ↦ plan.used_subset (of_decide_eq_true hs)
      z_support := fun c s hs ↦ (of_decide_eq_true hs) ▸ plan.cover_mem c
      deg_var_le := fun a ↦ by
        dsimp only
        have hda := hdeg.2.2.1 a
        have hle := G.degree_le_maxDegree (.var a)
        have hU : ((allCandidatePairs I).filter fun s ↦ a ∈ s).filter
            (fun s ↦ decide (s ∈ plan.usedSubs) = true) =
            plan.usedSubs.filter fun s ↦ a ∈ s := by
          ext s; simp only [Finset.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨⟨_, ha⟩, hu⟩ ↦ ⟨hu, ha⟩, fun ⟨hu, ha⟩ ↦ ⟨⟨plan.used_subset hu, ha⟩, hu⟩⟩
        have hPU : ((allExpansionPairs I).filter fun s ↦ a ∈ s).filter
            (fun s ↦ decide (s ∈ plan.usedSubs) = true) =
            ((allExpansionPairs I).filter fun s ↦ a ∈ s) ∩
              (plan.usedSubs.filter fun s ↦ a ∈ s) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_inter, decide_eq_true_eq]
          tauto
        have hunsub : (Finset.univ.filter fun c : C ↦
            ∃ s ∈ clausePairs (I c), a ∈ (I c).vars ∧ a ∉ s ∧ decide (s = plan.cover c) = true) =
            (Finset.univ.filter fun c : C ↦ a ∈ (I c).vars ∧ a ∉ plan.cover c) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨s, _, ha, hnot, rfl⟩; exact ⟨ha, hnot⟩
          · rintro ⟨ha, hnot⟩; exact ⟨plan.cover c, plan.cover_mem c, ha, hnot, rfl⟩
        rw [hU, hPU, hunsub, ← hda]
        exact hle
      deg_sub_le := fun s hs ↦ by
        by_cases hmem : s ∈ plan.usedSubs
        · let u : D.subs := ⟨s, hmem⟩
          have hdu := hdeg.2.2.2 u
          have hle := G.degree_le_maxDegree (.sub u)
          have hflt : (Finset.univ.filter fun c : C ↦ decide (s = plan.cover c) = true) =
              (Finset.univ.filter fun c : C ↦ plan.cover c = u.1) := by
            ext c; simp [u, eq_comm]
          rw [hflt, ← hdu]
          exact hle
        · have hempty : (Finset.univ.filter fun c : C ↦ decide (s = plan.cover c) = true) = ∅ := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.notMem_empty, iff_false]
            intro h; exact hmem (h ▸ plan.cover_mem_used c)
          rw [hempty, Finset.card_empty, add_zero]
          exact h5_le_max
      set_cover := fun c ↦ by
        have hEq : (clausePairs (I c)).filter (fun s ↦ decide (s = plan.cover c) = true) =
            {plan.cover c} := by
          ext s
          simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ plan.cover_mem c, h⟩⟩
        rw [hEq, Finset.card_singleton]
      sub_indicator := fun c s _ hz ↦ by
        rw [decide_eq_true_eq] at hz ⊢
        exact hz ▸ plan.cover_mem_used c }

/-- The `obj` field of `plan.toIPSolution` equals the maximum degree of the full derived graph. -/
@[simp] theorem ThreeSATGVSPlan.toIPSolution_obj [Fintype V] [Fintype C] [DecidableEq V]
    [Nonempty C] {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] :
    (plan.toIPSolution hinj).obj =
      (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).maxDegree := by
  simp [ThreeSATGVSPlan.toIPSolution]

/-- The `y` field of `plan.toIPSolution` indicates membership in `plan.usedSubs`. -/
@[simp] theorem ThreeSATGVSPlan.toIPSolution_y [Fintype V] [Fintype C] [DecidableEq V]
    [Nonempty C] {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] (s : Finset V) :
    (plan.toIPSolution hinj).y s = decide (s ∈ plan.usedSubs) := by
  simp [ThreeSATGVSPlan.toIPSolution]

/-- The `subCount` of `plan.toIPSolution` equals `plan.usedSubs.card`. -/
@[simp] theorem ThreeSATGVSPlan.toIPSolution_subCount [Fintype V] [Fintype C] [DecidableEq V]
    [Nonempty C] {I : C → ThreeClause V} (plan : ThreeSATGVSPlan I)
    (hinj : Function.Injective fun c : C ↦ (I c).vars)
    [DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj] :
    (plan.toIPSolution hinj).subCount = plan.usedSubs.card := by
  rw [GVSIPSolution.subCount_eq_card_filter]
  have hEq : (allCandidatePairs I).filter (fun s ↦ (plan.toIPSolution hinj).y s = true) =
      plan.usedSubs := by
    ext s
    simp only [Finset.mem_filter, ThreeSATGVSPlan.toIPSolution_y, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨plan.used_subset h, h⟩⟩
  rw [hEq]

end ThreeSATGVSPlanAndIP

section GreedyHeuristic

variable {V C : Type*}

/-- A valid greedy tie-breaking rule for Algorithm 1 (`alg:covering`, `main.tex:670-682`): given
nonempty uncovered clauses `U` and remaining candidate pairs `S` covering every clause in `U`,
returns a pair `s ∈ S` maximizing the number of clauses in `U` covered by `s`. -/
structure GreedySelector [DecidableEq V] [DecidableEq C] (I : C → ThreeClause V) where
  /-- Select a maximum-coverage pair `s ∈ S` for uncovered set `U`. -/
  pick : (U : Finset C) → (S : Finset (Finset V)) → U.Nonempty →
    (∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)) → Finset V
  /-- The selected pair belongs to `S`. -/
  pick_mem : ∀ (U : Finset C) (S : Finset (Finset V)) (hU : U.Nonempty)
    (hcov : ∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)), pick U S hU hcov ∈ S
  /-- The selected pair maximizes coverage over `S`. -/
  pick_max : ∀ (U : Finset C) (S : Finset (Finset V)) (hU : U.Nonempty)
    (hcov : ∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)), ∀ s' ∈ S,
    (U.filter fun c ↦ s' ∈ clausePairs (I c)).card ≤
      (U.filter fun c ↦ pick U S hU hcov ∈ clausePairs (I c)).card

/-- Existence of a greedy tie-breaking selector for any 3-SAT instance. -/
noncomputable def defaultGreedySelector [DecidableEq V] [DecidableEq C]
    (I : C → ThreeClause V) : GreedySelector I where
  pick U S hU hcov := by
    classical
    have hSne : S.Nonempty := by
      obtain ⟨c, hc⟩ := hU
      obtain ⟨s, hs, _⟩ := hcov c hc
      exact ⟨s, hs⟩
    exact (Finset.exists_max_image S (fun s ↦ (U.filter fun c ↦ s ∈ clausePairs (I c)).card)
      hSne).choose
  pick_mem U S hU hcov := by
    classical
    have hSne : S.Nonempty := by
      obtain ⟨c, hc⟩ := hU
      obtain ⟨s, hs, _⟩ := hcov c hc
      exact ⟨s, hs⟩
    exact (Finset.exists_max_image S (fun s ↦ (U.filter fun c ↦ s ∈ clausePairs (I c)).card)
      hSne).choose_spec.1
  pick_max U S hU hcov s' hs' := by
    classical
    have hSne : S.Nonempty := by
      obtain ⟨c, hc⟩ := hU
      obtain ⟨s, hs, _⟩ := hcov c hc
      exact ⟨s, hs⟩
    exact (Finset.exists_max_image S (fun s ↦ (U.filter fun c ↦ s ∈ clausePairs (I c)).card)
      hSne).choose_spec.2 s' hs'

/-- The greedy pair chosen by `sel` always covers at least one uncovered clause in `U`. -/
theorem GreedySelector.pick_covers_pos [DecidableEq V] [DecidableEq C] {I : C → ThreeClause V}
    (sel : GreedySelector I) (U : Finset C) (S : Finset (Finset V)) (hU : U.Nonempty)
    (hcov : ∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)) :
    0 < (U.filter fun c ↦ sel.pick U S hU hcov ∈ clausePairs (I c)).card := by
  have ⟨c₀, hc₀⟩ := hU
  obtain ⟨s₀, hs₀, hcs₀⟩ := hcov c₀ hc₀
  have h1 : 1 ≤ (U.filter fun c ↦ s₀ ∈ clausePairs (I c)).card :=
    Finset.card_pos.2 ⟨c₀, Finset.mem_filter.2 ⟨hc₀, hcs₀⟩⟩
  exact lt_of_lt_of_le (by omega) (sel.pick_max U S hU hcov s₀ hs₀)

/-- State produced by Algorithm 1 (`alg:covering`, `main.tex:670-682`): chosen pair set and
covering map on covered clauses. -/
def greedyLoop [DecidableEq V] [DecidableEq C] {I : C → ThreeClause V}
    (sel : GreedySelector I) :
    (U : Finset C) → (S : Finset (Finset V)) →
    (∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)) →
    Finset (Finset V) × (C → Finset V) :=
  fun U S hcov ↦
    if hU : U.Nonempty then
      let s := sel.pick U S hU hcov
      let covered := U.filter fun c ↦ s ∈ clausePairs (I c)
      let U' := U \ covered
      let S' := S.erase s
      have hpos : 0 < covered.card := sel.pick_covers_pos U S hU hcov
      have hsub : covered ⊆ U := Finset.filter_subset _ _
      have hlt : U'.card < U.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
        have hle := Finset.card_le_card hsub
        omega
      have hcov' : ∀ c ∈ U', ∃ t ∈ S', t ∈ clausePairs (I c) := by
        intro c hc
        have hcU : c ∈ U := (Finset.mem_sdiff.1 hc).1
        have hnot : s ∉ clausePairs (I c) := fun hmem ↦
          (Finset.mem_sdiff.1 hc).2 (Finset.mem_filter.2 ⟨hcU, hmem⟩)
        obtain ⟨t, htS, htc⟩ := hcov c hcU
        have hts : t ≠ s := fun h ↦ hnot (h ▸ htc)
        exact ⟨t, Finset.mem_erase.2 ⟨hts, htS⟩, htc⟩
      let recRes := greedyLoop sel U' S' hcov'
      (insert s recRes.1, fun c ↦ if c ∈ covered then s else recRes.2 c)
    else
      (∅, fun _ ↦ ∅)
termination_by U _ _ => U.card

/-- Base case of `greedyLoop` when the uncovered clause set is empty. -/
@[simp] theorem greedyLoop_empty [DecidableEq V] [DecidableEq C] {I : C → ThreeClause V}
    (sel : GreedySelector I) (S : Finset (Finset V))
    (hcov : ∀ c ∈ (∅ : Finset C), ∃ s ∈ S, s ∈ clausePairs (I c)) :
    greedyLoop sel ∅ S hcov = (∅, fun _ ↦ ∅) := by
  unfold greedyLoop
  simp

/-- One step of `greedyLoop` when the uncovered clause set `U` is nonempty. -/
theorem greedyLoop_nonempty [DecidableEq V] [DecidableEq C] {I : C → ThreeClause V}
    (sel : GreedySelector I) (U : Finset C) (S : Finset (Finset V)) (hU : U.Nonempty)
    (hcov : ∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)) :
    let s := sel.pick U S hU hcov
    let covered := U.filter fun c ↦ s ∈ clausePairs (I c)
    let U' := U \ covered
    let S' := S.erase s
    ∃ hcov' : ∀ c ∈ U', ∃ t ∈ S', t ∈ clausePairs (I c),
      greedyLoop sel U S hcov =
        (insert s (greedyLoop sel U' S' hcov').1,
          fun c ↦ if c ∈ covered then s else (greedyLoop sel U' S' hcov').2 c) := by
  intro s covered U' S'
  have hcov' : ∀ c ∈ U', ∃ t ∈ S', t ∈ clausePairs (I c) := by
    intro c hc
    have hcU : c ∈ U := (Finset.mem_sdiff.1 hc).1
    have hnot : s ∉ clausePairs (I c) := fun hmem ↦
      (Finset.mem_sdiff.1 hc).2 (Finset.mem_filter.2 ⟨hcU, hmem⟩)
    obtain ⟨t, htS, htc⟩ := hcov c hcU
    exact ⟨t, Finset.mem_erase.2 ⟨fun h ↦ hnot (h ▸ htc), htS⟩, htc⟩
  refine ⟨hcov', ?_⟩
  conv_lhs => unfold greedyLoop
  simp only [hU, ↓reduceDIte]
  rfl

private theorem greedyLoop_spec [DecidableEq V] [DecidableEq C] {I : C → ThreeClause V}
    (sel : GreedySelector I) (U : Finset C) (S : Finset (Finset V))
    (hcov : ∀ c ∈ U, ∃ s ∈ S, s ∈ clausePairs (I c)) :
    let res := greedyLoop sel U S hcov
    res.1 ⊆ S ∧ res.1.card ≤ U.card ∧
      ∀ c ∈ U, res.2 c ∈ clausePairs (I c) ∧ res.2 c ∈ res.1 := by
  induction hn : U.card using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    unfold greedyLoop
    by_cases hU : U.Nonempty
    · simp only [hU, ↓reduceDIte]
      let s := sel.pick U S hU hcov
      let covered := U.filter fun c ↦ s ∈ clausePairs (I c)
      let U' := U \ covered
      let S' := S.erase s
      have hpos : 0 < covered.card := sel.pick_covers_pos U S hU hcov
      have hsub : covered ⊆ U := Finset.filter_subset _ _
      have hcard_lt : U'.card < n := by
        rw [← hn, Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
        have hle := Finset.card_le_card hsub
        omega
      have hcov' : ∀ c ∈ U', ∃ t ∈ S', t ∈ clausePairs (I c) := by
        intro c hc
        have hcU : c ∈ U := (Finset.mem_sdiff.1 hc).1
        have hnot : s ∉ clausePairs (I c) := fun hmem ↦
          (Finset.mem_sdiff.1 hc).2 (Finset.mem_filter.2 ⟨hcU, hmem⟩)
        obtain ⟨t, htS, htc⟩ := hcov c hcU
        exact ⟨t, Finset.mem_erase.2 ⟨fun h ↦ hnot (h ▸ htc), htS⟩, htc⟩
      have hrec := ih U'.card hcard_lt U' S' hcov' rfl
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht'
        · exact sel.pick_mem U S hU hcov
        · exact Finset.erase_subset s S (hrec.1 ht')
      · calc (insert s (greedyLoop sel U' S' hcov').1).card
            ≤ (greedyLoop sel U' S' hcov').1.card + 1 := Finset.card_insert_le _ _
          _ ≤ U'.card + 1 := Nat.add_le_add_right hrec.2.1 1
          _ ≤ U.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
              have hle := Finset.card_le_card hsub
              omega
          _ = n := hn
      · intro c hcU
        by_cases hcc : c ∈ covered
        · have hcc' : c ∈ U.filter (fun c ↦ sel.pick U S hU hcov ∈ clausePairs (I c)) := hcc
          simp only [hcc', ↓reduceIte]
          exact ⟨(Finset.mem_filter.1 hcc).2, Finset.mem_insert_self s _⟩
        · have hcc' : c ∉ U.filter (fun c ↦ sel.pick U S hU hcov ∈ clausePairs (I c)) := hcc
          simp only [hcc', ↓reduceIte]
          have hcU' : c ∈ U' := Finset.mem_sdiff.2 ⟨hcU, hcc⟩
          have hr := hrec.2.2 c hcU'
          exact ⟨hr.1, Finset.mem_insert_of_mem hr.2⟩
    · simp only [hU, ↓reduceDIte]
      refine ⟨Finset.empty_subset S, Nat.zero_le _, ?_⟩
      intro c hc
      exact (hU ⟨c, hc⟩).elim

/-- **Algorithm 1 (`alg:covering`, `main.tex:670-682`)**: the Greedy by Covering Heuristic produces
a valid `ThreeSATGVSPlan I` covering every clause of the 3-SAT instance. -/
def greedyCoveringPlan [DecidableEq V] [Fintype C] [DecidableEq C]
    (I : C → ThreeClause V) (sel : GreedySelector I) : ThreeSATGVSPlan I :=
  let hcov : ∀ c ∈ (Finset.univ : Finset C), ∃ s ∈ allCandidatePairs I, s ∈ clausePairs (I c) :=
    fun c _ ↦ ⟨{(I c).lit₁.1, (I c).lit₂.1},
      Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, by simp [clausePairs]⟩, by simp [clausePairs]⟩
  let res := greedyLoop sel Finset.univ (allCandidatePairs I) hcov
  have hspec := greedyLoop_spec sel Finset.univ (allCandidatePairs I) hcov
  { cover := res.2
    cover_mem := fun c ↦ (hspec.2.2 c (Finset.mem_univ c)).1
    usedSubs := res.1
    cover_mem_used := fun c ↦ (hspec.2.2 c (Finset.mem_univ c)).2
    used_subset := hspec.1 }

/-- `greedyCoveringPlan` returns the `usedSubs` and `cover` computed by `greedyLoop` from
`Finset.univ` and `allCandidatePairs I`. -/
theorem greedyCoveringPlan_eq_greedyLoop [DecidableEq V] [Fintype C] [DecidableEq C]
    (I : C → ThreeClause V) (sel : GreedySelector I)
    (hcov : ∀ c ∈ (Finset.univ : Finset C), ∃ s ∈ allCandidatePairs I, s ∈ clausePairs (I c)) :
    (greedyCoveringPlan I sel).usedSubs =
      (greedyLoop sel Finset.univ (allCandidatePairs I) hcov).1 ∧
    (greedyCoveringPlan I sel).cover =
      (greedyLoop sel Finset.univ (allCandidatePairs I) hcov).2 :=
  ⟨rfl, rfl⟩

/-- **Greedy substitution bound (`alg:covering`, `main.tex:670-682`)**: Algorithm 1 terminates using
at most `|C|` substitutions. -/
theorem greedyCoveringPlan_card_le [DecidableEq V] [Fintype C] [DecidableEq C]
    (I : C → ThreeClause V) (sel : GreedySelector I) :
    (greedyCoveringPlan I sel).usedSubs.card ≤ Fintype.card C := by
  let hcov : ∀ c ∈ (Finset.univ : Finset C), ∃ s ∈ allCandidatePairs I, s ∈ clausePairs (I c) :=
    fun c _ ↦ ⟨{(I c).lit₁.1, (I c).lit₂.1},
      Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, by simp [clausePairs]⟩, by simp [clausePairs]⟩
  simpa [greedyCoveringPlan, Finset.card_univ] using
    (greedyLoop_spec sel Finset.univ (allCandidatePairs I) hcov).2.1

end GreedyHeuristic

section MinSubsVsMinDegreeSeparation

/-- **Separation theorem (`main.tex:740, 787`)**: "minimizing the number of substitutions per
problem instance does not necessarily minimize the maximum degree."
On the 2-clause, 4-variable 3-SAT instance `¬x₀ ∨ ¬x₁ ∨ ¬x₂` and `¬x₀ ∨ ¬x₁ ∨ ¬x₃`, every
minimum-substitution covering (`1` substitution) produces a derived graph with maximum degree at
least `7`, whereas a `2`-substitution covering achieves maximum degree `6`. -/
theorem minSubs_not_implies_minMaxDegree :
    ∃ (I : Fin 2 → ThreeClause (Fin 4))
      (plan_minSubs plan_minDeg : ThreeSATGVSPlan I),
      (Function.Injective fun c ↦ (I c).vars) ∧
      plan_minSubs.usedSubs.card = 1 ∧
      (∀ plan : ThreeSATGVSPlan I, 1 ≤ plan.usedSubs.card) ∧
      (∀ plan : ThreeSATGVSPlan I, plan.usedSubs.card = 1 →
        ∃ (_ : DecidableRel (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj),
          7 ≤ (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).maxDegree) ∧
      plan_minDeg.usedSubs.card = 2 ∧
      (∃ (_ : DecidableRel (plan_minDeg.toGVSDecomposition.fullGraph (allExpansionPairs I)).Adj),
        (plan_minDeg.toGVSDecomposition.fullGraph (allExpansionPairs I)).maxDegree = 6) := by
  classical
  let c0 : ThreeClause (Fin 4) :=
    ⟨(0, false), (1, false), (2, false), by decide, by decide, by decide⟩
  let c1 : ThreeClause (Fin 4) :=
    ⟨(0, false), (1, false), (3, false), by decide, by decide, by decide⟩
  let I : Fin 2 → ThreeClause (Fin 4) := ![c0, c1]
  have hinj : Function.Injective fun c : Fin 2 ↦ (I c).vars := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have hab' : (I 0).vars = (I 1).vars := hab
      have h2 : (2 : Fin 4) ∈ (I 0).vars := by rw [ThreeClause.mem_vars_iff]; decide
      have h2' : (2 : Fin 4) ∈ (I 1).vars := hab' ▸ h2
      rw [ThreeClause.mem_vars_iff] at h2'
      revert h2'; decide
    · exfalso
      have hab' : (I 1).vars = (I 0).vars := hab
      have h2 : (2 : Fin 4) ∈ (I 0).vars := by rw [ThreeClause.mem_vars_iff]; decide
      have h2' : (2 : Fin 4) ∈ (I 1).vars := hab'.symm ▸ h2
      rw [ThreeClause.mem_vars_iff] at h2'
      revert h2'; decide
    · rfl
  let s01 : Finset (Fin 4) := {0, 1}
  let s02 : Finset (Fin 4) := {0, 2}
  let s13 : Finset (Fin 4) := {1, 3}
  let plan1 : ThreeSATGVSPlan I :=
    { cover := fun _ ↦ s01
      cover_mem := fun c ↦ by fin_cases c <;> decide
      usedSubs := {s01}
      cover_mem_used := fun _ ↦ by simp
      used_subset := by decide }
  let plan2 : ThreeSATGVSPlan I :=
    { cover := ![s02, s13]
      cover_mem := fun c ↦ by fin_cases c <;> decide
      usedSubs := {s02, s13}
      cover_mem_used := fun c ↦ by fin_cases c <;> simp
      used_subset := by decide }
  refine ⟨I, plan1, plan2, hinj, by decide, ?_, ?_, by decide, inferInstance, ?_⟩
  · intro plan
    exact Finset.card_pos.2 ⟨plan.cover 0, plan.cover_mem_used 0⟩
  · intro plan hcard1
    refine ⟨inferInstance, ?_⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard1
    have hcov0 : plan.cover 0 = u := Finset.mem_singleton.1 (hu ▸ plan.cover_mem_used 0)
    have hcov1 : plan.cover 1 = u := Finset.mem_singleton.1 (hu ▸ plan.cover_mem_used 1)
    let D := plan.toGVSDecomposition
    let u_sub : D.subs := ⟨u, by rw [show D.subs = plan.usedSubs from rfl, hu]; simp⟩
    have hdeg := (plan.fullGraph_degrees hinj).2.2.2 u_sub
    have hflt : (Finset.univ.filter fun c : Fin 2 ↦ plan.cover c = u_sub.1) = Finset.univ := by
      ext c; fin_cases c <;> simp [u_sub, hcov0, hcov1]
    rw [hflt, Finset.card_univ, Fintype.card_fin] at hdeg
    have hle := (plan.toGVSDecomposition.fullGraph (allExpansionPairs I)).degree_le_maxDegree
      (.sub u_sub)
    omega
  · let D2 := plan2.toGVSDecomposition
    let G2 := D2.fullGraph (allExpansionPairs I)
    have hdeg2 := plan2.fullGraph_degrees hinj
    dsimp only at hdeg2
    have hP_empty : allExpansionPairs I = ∅ := by decide
    have hge6 : 6 ≤ G2.maxDegree := by
      let u02 : D2.subs := ⟨s02, by simp [D2, plan2]⟩
      have hd : G2.degree (.sub u02) =
          5 + (Finset.univ.filter fun c : Fin 2 ↦ plan2.cover c = u02.1).card := hdeg2.2.2.2 u02
      have hflt : (Finset.univ.filter fun c : Fin 2 ↦ plan2.cover c = u02.1).card = 1 := by decide
      have hle := G2.degree_le_maxDegree (.sub u02)
      omega
    have hle6 : G2.maxDegree ≤ 6 := by
      refine SimpleGraph.maxDegree_le_of_forall_degree_le G2 6 fun w ↦ ?_
      cases w with
      | slack1 u k =>
        have hm : G2.degree (.slack1 u k) ∈ ({2, 3} : Set ℕ) := hdeg2.1 u k
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with h | h <;> omega
      | slack2 u i =>
        have hm : G2.degree (.slack2 u i) ∈ ({2, 3} : Set ℕ) := hdeg2.2.1 u i
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with h | h <;> omega
      | sub u =>
        have hdu : G2.degree (.sub u) =
            5 + (Finset.univ.filter fun c : Fin 2 ↦ plan2.cover c = u.1).card := hdeg2.2.2.2 u
        rw [hdu]
        have hu : u.1 = s02 ∨ u.1 = s13 := by
          have := u.2; simp only [D2, ThreeSATGVSPlan.toGVSDecomposition_subs, plan2,
            Finset.mem_insert, Finset.mem_singleton] at this; exact this
        rcases hu with h | h
        · rw [h]; have : (Finset.univ.filter fun c : Fin 2 ↦ plan2.cover c = s02).card = 1 := by
            decide
          omega
        · rw [h]; have : (Finset.univ.filter fun c : Fin 2 ↦ plan2.cover c = s13).card = 1 := by
            decide
          omega
      | var a =>
        have hda := hdeg2.2.2.1 a
        change G2.degree (.var a) ≤ 6
        rw [hda]
        simp only [hP_empty, Finset.filter_empty, Finset.empty_inter, Finset.card_empty,
          Nat.sub_zero, add_zero]
        have hflt_rw : ∀ v : Fin 4,
            (Finset.univ.filter fun c : Fin 2 ↦ v ∈ (I c).vars ∧ v ∉ plan2.cover c) =
            (Finset.univ.filter fun c : Fin 2 ↦
              (v = (I c).lit₁.1 ∨ v = (I c).lit₂.1 ∨ v = (I c).lit₃.1) ∧ v ∉ plan2.cover c) := by
          intro v; ext c; simp only [Finset.mem_filter, ThreeClause.mem_vars_iff]
        fin_cases a <;> (rw [hflt_rw]; decide)
    exact le_antisymm hle6 hge6

end MinSubsVsMinDegreeSeparation

end Papers.arxiv_2108_03281
