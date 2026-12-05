module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitava Bhattacharya, Aloysius Godinho,
   Pritam Majumder, Navin Singhi, "Reconstruction of hypergraphs from line graphs and degree
   sequences", arXiv:2104.14863, https://arxiv.org/abs/2104.14863. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14863.ClawsAndCliques

import Mathlib.Tactic.FinCases

/-!
# Proof-Step Counterexamples and Arithmetic Gap in Large-Clique Construction

This module records two proof-step discrepancies in the proof of Lemma 2.6 of Bhattacharya,
Godinho, Majumder, and Singhi (`arXiv:2104.14863`, Section 2, lines 341–352) via compiling Lean 4
counterexamples on genuine `MultiHypergraph` line-graph carriers and exact natural-number
arithmetic identities.

## Main declarations

- `Papers.arxiv_2104_14863.IsClawAt`, `Papers.arxiv_2104_14863.isClawAt_def`,
  `Papers.arxiv_2104_14863.IsMaximalClawAt`, `Papers.arxiv_2104_14863.isMaximalClawAt_def`,
  `Papers.arxiv_2104_14863.isMaximalClawAt_iff`: claws and inclusion-maximal claws centered at a
  vertex.
- `Papers.arxiv_2104_14863.CounterVert`, `Papers.arxiv_2104_14863.CounterEdge`,
  `Papers.arxiv_2104_14863.counterInc`, `Papers.arxiv_2104_14863.counterHypergraph`: explicit
  `3`-uniform multi-hypergraph of maximum pair degree `3` on `499` vertices and `250` hyperedges.
- `Papers.arxiv_2104_14863.counterLineGraph_inLineGraphClass`,
  `Papers.arxiv_2104_14863.counterLineGraph_hasNoForbiddenInduced`,
  `Papers.arxiv_2104_14863.counterLineGraph_hasMinEdgeDegree`,
  `Papers.arxiv_2104_14863.counterLineGraph_survivingSet_not_isClique`,
  `Papers.arxiv_2104_14863.lemma_2_6_case1_maximal_claw_counterexample`: genuine line-graph
  counterexample at `(k, p) = (3, 3)` (`thresholdPoly 3 3 = 82`) satisfying all hypotheses of the
  lemma and two inclusion-maximal `2`-claws whose surviving common-neighbor set fails to be a
  clique.
- `Papers.arxiv_2104_14863.lemma_2_6_z_eq_y_arithmetic_eq`,
  `Papers.arxiv_2104_14863.lemma_2_6_z_eq_y_arithmetic_gap`,
  `Papers.arxiv_2104_14863.lemma_2_6_z_eq_y_arithmetic_repaired`: exact evaluation showing that
  the subtracted expression at `z = y` falls short of `cliqueThreshold k p` by `1` when adding the
  two distinct vertices `x` and `y`, whereas omitting the extra `- 1` yields `cliqueThreshold k p`.

## Source correspondence

- `main.tex` (`arXiv:2104.14863`):
  - Section 2, Lemma 2.6 (``), Case 1 (lines 341–352):
    `lemma_2_6_case1_maximal_claw_counterexample`.
  - Section 2, Lemma 2.6 (``), line 348: `lemma_2_6_z_eq_y_arithmetic_gap`,
    `lemma_2_6_z_eq_y_arithmetic_eq`, `lemma_2_6_z_eq_y_arithmetic_repaired`.

## Formalization Notes

- **Inclusion-maximal claw step (Lemma 2.6, Case 1, lines 341–352)**: After taking an
  inclusion-maximal claw $\langle x; y, w_1, \dots, w_r \rangle$ ($r > 0$) and extending
  $\langle x; w_1, \dots, w_r \rangle$ to an inclusion-maximal claw
  $\langle x; w_1, \dots, w_r, v_1, \dots, v_s \rangle$ with $z = v_s$, the proof asserts that the
  surviving vertices in $N(\{x, z\}) \setminus \bigcup_{u \in \{w_1, \dots, v_{s-1}\}} N(u)$ form
  a clique together with $x, y, z$. At $(k, p) = (3, 3)$, the line graph of `counterHypergraph` lies
  in $L_3^{(3)}$, avoids $\mathcal{F}(3, 3)$, has minimum edge degree at least
  $f(3, 3) = 82$, and admits inclusion-maximal $2$-claws $\langle x; y, w_1 \rangle$ and
  $\langle x; w_1, z \rangle$ whose surviving set contains two non-adjacent hyperedges
  (`counterCa 0` and `counterCb 0`). (Using a *maximum-cardinality* claw extending
  $\{w_1, \dots, w_r\}$ closes the surviving-set non-adjacency gap, while $y$ itself need not belong
  to that clique when $z \neq y$.)
- **Arithmetic slip when $z = y$ (Lemma 2.6, line 348)**: The proof claims at least
  $f(k, p) - (k - 1)(p k^2 - 1) - 1 = p k^2 + (p - 2)k - 1$ surviving vertices when $z = y$ and adds
  $\{x, y, z\}$ to reach $p k^2 + (p - 2)k + 2$. Because $\{x, y, z\} = \{x, y\}$ has only two
  distinct vertices when $z = y$, this yields $p k^2 + (p - 2)k + 1 = \mathrm{cliqueThreshold}\ k\ p
  - 1$; omitting the unwarranted extra $- 1$ recovers $p k^2 + (p - 2)k + 2$.
-/

namespace Papers.arxiv_2104_14863

public section

open scoped Finset

/-! ### Claws and inclusion-maximal claws at a center -/

section MaximalClaws

variable {V : Type*}

/-- A finite vertex set `S` forms the leaves of a claw centered at `x` in `G` if every vertex in
`S` is adjacent to `x` and no two distinct vertices of `S` are adjacent. -/
def IsClawAt (G : SimpleGraph V) (x : V) (S : Finset V) : Prop :=
  (∀ u ∈ S, G.Adj x u) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

/-- Definitional unfolding of `IsClawAt G x S`. -/
lemma isClawAt_def (G : SimpleGraph V) (x : V) (S : Finset V) :
    IsClawAt G x S ↔ (∀ u ∈ S, G.Adj x u) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v :=
  Iff.rfl

/-- A claw `S` centered at `x` in `G` is inclusion-maximal if no strictly larger claw centered at
`x` contains `S`. -/
def IsMaximalClawAt (G : SimpleGraph V) (x : V) (S : Finset V) : Prop :=
  IsClawAt G x S ∧ ∀ S' : Finset V, IsClawAt G x S' → S ⊆ S' → S' = S

/-- Definitional unfolding of `IsMaximalClawAt G x S`. -/
lemma isMaximalClawAt_def (G : SimpleGraph V) (x : V) (S : Finset V) :
    IsMaximalClawAt G x S ↔
      IsClawAt G x S ∧ ∀ S' : Finset V, IsClawAt G x S' → S ⊆ S' → S' = S :=
  Iff.rfl

/-- A claw `S` centered at `x` is inclusion-maximal iff every neighbor of `x` outside `S` is
adjacent to at least one leaf in `S`. -/
theorem isMaximalClawAt_iff (G : SimpleGraph V) (x : V) (S : Finset V) :
    IsMaximalClawAt G x S ↔
      IsClawAt G x S ∧ ∀ u : V, G.Adj x u → u ∉ S → ∃ w ∈ S, G.Adj u w := by
  classical
  constructor
  · rintro ⟨hcl, hmax⟩
    refine ⟨hcl, fun u hxu huS ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hins : IsClawAt G x (insert u S) := by
      refine ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | haS
        · exact hxu
        · exact hcl.1 a haS
      · rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact False.elim (hab rfl)
        · exact hnone b hbS
        · exact fun hadj ↦ hnone a haS hadj.symm
        · exact hcl.2 a haS b hbS hab
    have heq := hmax (insert u S) hins (Finset.subset_insert u S)
    exact huS (heq ▸ Finset.mem_insert_self u S)
  · rintro ⟨hcl, hdom⟩
    refine ⟨hcl, fun S' hcl' hSS' ↦ Finset.Subset.antisymm (fun u huS' ↦ ?_) hSS'⟩
    by_contra huS
    obtain ⟨w, hwS, huw⟩ := hdom u (hcl'.1 u huS') huS
    have hne : u ≠ w := fun heq ↦ huS (heq ▸ hwS)
    exact hcl'.2 u huS' w (hSS' hwS) hne huw

end MaximalClaws

/-! ### Counterexample multi-hypergraph at `(k, p) = (3, 3)` -/

section CounterexampleHypergraph

/-- Vertex type for the `(k, p) = (3, 3)` counterexample hypergraph: five shared vertices
`a, b, c, d, e` together with private pairs for the three star branches. -/
inductive CounterVert : Type
  | a
  | b
  | c
  | d
  | e
  | pa (i : Fin 82) (s : Bool)
  | pb (i : Fin 82) (s : Bool)
  | pc (i : Fin 83) (s : Bool)
  deriving DecidableEq

/-- Hyperedge-index type for the `(k, p) = (3, 3)` counterexample hypergraph: three core edges
`x, y, v1` sharing `{a, b}`, together with `82 + 82 + 83` star edges incident to `a, b, c`. -/
inductive CounterEdge : Type
  | x
  | y
  | v1
  | ca (i : Fin 82)
  | cb (i : Fin 82)
  | cc (i : Fin 83)
  deriving DecidableEq

/-- Explicit equivalence from `CounterVert` to a finite sum of `Fin` and `Bool` types. -/
def counterVertEquiv :
    CounterVert ≃ Fin 5 ⊕ (Fin 82 × Bool) ⊕ (Fin 82 × Bool) ⊕ (Fin 83 × Bool) where
  toFun
    | .a => .inl 0
    | .b => .inl 1
    | .c => .inl 2
    | .d => .inl 3
    | .e => .inl 4
    | .pa i s => .inr (.inl (i, s))
    | .pb i s => .inr (.inr (.inl (i, s)))
    | .pc i s => .inr (.inr (.inr (i, s)))
  invFun
    | .inl 0 => .a
    | .inl 1 => .b
    | .inl 2 => .c
    | .inl 3 => .d
    | .inl 4 => .e
    | .inr (.inl (i, s)) => .pa i s
    | .inr (.inr (.inl (i, s))) => .pb i s
    | .inr (.inr (.inr (i, s))) => .pc i s
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with i | p | p | p
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

/-- Explicit equivalence from `CounterEdge` to a finite sum of `Fin` types. -/
def counterEdgeEquiv :
    CounterEdge ≃ Fin 3 ⊕ Fin 82 ⊕ Fin 82 ⊕ Fin 83 where
  toFun
    | .x => .inl 0
    | .y => .inl 1
    | .v1 => .inl 2
    | .ca i => .inr (.inl i)
    | .cb i => .inr (.inr (.inl i))
    | .cc i => .inr (.inr (.inr i))
  invFun
    | .inl 0 => .x
    | .inl 1 => .y
    | .inl 2 => .v1
    | .inr (.inl i) => .ca i
    | .inr (.inr (.inl i)) => .cb i
    | .inr (.inr (.inr i)) => .cc i
  left_inv e := by cases e <;> rfl
  right_inv e := by
    rcases e with i | i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

instance : Fintype CounterVert := Fintype.ofEquiv _ counterVertEquiv.symm

instance : Fintype CounterEdge := Fintype.ofEquiv _ counterEdgeEquiv.symm

/-- Incidence finset assigning each `CounterEdge` its `3` vertices in `CounterVert`. -/
def counterInc : CounterEdge → Finset CounterVert
  | .x => {.a, .b, .c}
  | .y => {.a, .b, .d}
  | .v1 => {.a, .b, .e}
  | .ca i => {.a, .pa i false, .pa i true}
  | .cb i => {.b, .pb i false, .pb i true}
  | .cc i => {.c, .pc i false, .pc i true}

/-- Explicit `3`-uniform multi-hypergraph of multiplicity `3` on `499` vertices and `250`
hyperedges. -/
def counterHypergraph : MultiHypergraph CounterVert CounterEdge where
  verts := Finset.univ
  edges := Finset.univ
  inc := counterInc
  inc_subset_verts := fun e _ ↦ Finset.subset_univ (counterInc e)
  inc_eq_empty_of_notMem := fun e he ↦ False.elim (he (Finset.mem_univ e))

instance : DecidableRel counterHypergraph.lineGraph.Adj := fun e₁ e₂ ↦
  inferInstanceAs
    (Decidable (e₁ ≠ e₂ ∧ ¬ Disjoint (counterHypergraph.inc e₁.1) (counterHypergraph.inc e₂.1)))

/-- The edge `x = {a, b, c}` in `counterHypergraph.edges`. -/
def counterX : counterHypergraph.edges := ⟨CounterEdge.x, Finset.mem_univ _⟩

/-- The edge `y = {a, b, d}` in `counterHypergraph.edges`. -/
def counterY : counterHypergraph.edges := ⟨CounterEdge.y, Finset.mem_univ _⟩

/-- The edge `v₁ = {a, b, e}` in `counterHypergraph.edges`. -/
def counterV1 : counterHypergraph.edges := ⟨CounterEdge.v1, Finset.mem_univ _⟩

/-- The `i`-th edge `{a, pa i false, pa i true}` in the `a`-star branch. -/
def counterCa (i : Fin 82) : counterHypergraph.edges :=
  ⟨CounterEdge.ca i, Finset.mem_univ _⟩

/-- The `i`-th edge `{b, pb i false, pb i true}` in the `b`-star branch. -/
def counterCb (i : Fin 82) : counterHypergraph.edges :=
  ⟨CounterEdge.cb i, Finset.mem_univ _⟩

/-- The `i`-th edge `{c, pc i false, pc i true}` in the `c`-star branch. -/
def counterCc (i : Fin 83) : counterHypergraph.edges :=
  ⟨CounterEdge.cc i, Finset.mem_univ _⟩

/-- Every hyperedge of `counterHypergraph` has cardinality `3`. -/
theorem counterHypergraph_isUniform : counterHypergraph.IsUniform 3 := by
  intro e _
  change #(counterInc e) = 3
  cases e <;> simp only [counterInc] <;>
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

private lemma exists_unique_edge_of_not_abc {u : CounterVert}
    (hu : u ≠ .a ∧ u ≠ .b ∧ u ≠ .c) :
    ∃ e₀ : CounterEdge, ∀ e : CounterEdge, u ∈ counterInc e → e = e₀ := by
  cases u with
  | a => exact False.elim (hu.1 rfl)
  | b => exact False.elim (hu.2.1 rfl)
  | c => exact False.elim (hu.2.2 rfl)
  | d =>
      refine ⟨.y, fun e he ↦ ?_⟩
      cases e <;> simp [counterInc] at he ⊢
  | e =>
      refine ⟨.v1, fun e he ↦ ?_⟩
      cases e <;> simp [counterInc] at he ⊢
  | pa i s =>
      refine ⟨.ca i, fun e he ↦ ?_⟩
      cases e with
      | ca j =>
          simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h | h | h
          · exact False.elim (by cases h)
          · cases h; rfl
          · cases h; rfl
      | _ => simp [counterInc] at he
  | pb i s =>
      refine ⟨.cb i, fun e he ↦ ?_⟩
      cases e with
      | cb j =>
          simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h | h | h
          · exact False.elim (by cases h)
          · cases h; rfl
          · cases h; rfl
      | _ => simp [counterInc] at he
  | pc i s =>
      refine ⟨.cc i, fun e he ↦ ?_⟩
      cases e with
      | cc j =>
          simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with h | h | h
          · exact False.elim (by cases h)
          · cases h; rfl
          · cases h; rfl
      | _ => simp [counterInc] at he

private lemma mem_coreEdges_of_mem_pairIncEdges_abc {u v : CounterVert}
    (hu : u = .a ∨ u = .b ∨ u = .c) (hv : v = .a ∨ v = .b ∨ v = .c) (huv : u ≠ v)
    {e : CounterEdge} (he : e ∈ counterHypergraph.pairIncEdges u v) :
    e ∈ ({CounterEdge.x, CounterEdge.y, CounterEdge.v1} : Finset CounterEdge) := by
  rw [MultiHypergraph.mem_pairIncEdges_iff] at he
  rcases he with ⟨_, heu, hev⟩
  change u ∈ counterInc e at heu
  change v ∈ counterInc e at hev
  cases e with
  | x => simp
  | y => simp
  | v1 => simp
  | ca i =>
      have hua : u = .a := by
        rcases hu with rfl | rfl | rfl
        · rfl
        · simp [counterInc] at heu
        · simp [counterInc] at heu
      have hva : v = .a := by
        rcases hv with rfl | rfl | rfl
        · rfl
        · simp [counterInc] at hev
        · simp [counterInc] at hev
      exact False.elim (huv (hua.trans hva.symm))
  | cb i =>
      have hub : u = .b := by
        rcases hu with rfl | rfl | rfl
        · simp [counterInc] at heu
        · rfl
        · simp [counterInc] at heu
      have hvb : v = .b := by
        rcases hv with rfl | rfl | rfl
        · simp [counterInc] at hev
        · rfl
        · simp [counterInc] at hev
      exact False.elim (huv (hub.trans hvb.symm))
  | cc i =>
      have huc : u = .c := by
        rcases hu with rfl | rfl | rfl
        · simp [counterInc] at heu
        · simp [counterInc] at heu
        · rfl
      have hvc : v = .c := by
        rcases hv with rfl | rfl | rfl
        · simp [counterInc] at hev
        · simp [counterInc] at hev
        · rfl
      exact False.elim (huv (huc.trans hvc.symm))

/-- Every pair of distinct vertices in `counterHypergraph` lies in at most `3` hyperedges. -/
theorem counterHypergraph_maxPairDegree_le : counterHypergraph.maxPairDegree ≤ 3 := by
  rw [MultiHypergraph.maxPairDegree_le_iff]
  intro u v huv
  by_cases hu : u = .a ∨ u = .b ∨ u = .c
  · by_cases hv : v = .a ∨ v = .b ∨ v = .c
    · have hsub : counterHypergraph.pairIncEdges u v ⊆
          ({CounterEdge.x, CounterEdge.y, CounterEdge.v1} : Finset CounterEdge) :=
        fun _ he ↦ mem_coreEdges_of_mem_pairIncEdges_abc hu hv huv he
      rw [MultiHypergraph.pairDegree_def]
      have hcard3 : #({CounterEdge.x, CounterEdge.y, CounterEdge.v1} : Finset CounterEdge) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
      exact (Finset.card_le_card hsub).trans hcard3.le
    · push Not at hv
      obtain ⟨e₀, he₀⟩ := exists_unique_edge_of_not_abc hv
      have hsub : counterHypergraph.pairIncEdges u v ⊆ {e₀} := fun e he ↦ by
        rw [MultiHypergraph.mem_pairIncEdges_iff] at he
        exact Finset.mem_singleton.mpr (he₀ e he.2.2)
      rw [MultiHypergraph.pairDegree_def]
      exact (Finset.card_le_card hsub).trans (by simp)
  · push Not at hu
    obtain ⟨e₀, he₀⟩ := exists_unique_edge_of_not_abc hu
    have hsub : counterHypergraph.pairIncEdges u v ⊆ {e₀} := fun e he ↦ by
      rw [MultiHypergraph.mem_pairIncEdges_iff] at he
      exact Finset.mem_singleton.mpr (he₀ e he.2.1)
    rw [MultiHypergraph.pairDegree_def]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- The line graph of `counterHypergraph` belongs to the `3`-uniform multiplicity-`3` line
graph class. -/
theorem counterLineGraph_inLineGraphClass :
    InLineGraphClass counterHypergraph.lineGraph 3 3 :=
  ⟨CounterVert, CounterEdge, counterHypergraph, counterHypergraph_isUniform,
    counterHypergraph_maxPairDegree_le, ⟨SimpleGraph.Iso.refl⟩⟩

/-- The line graph of `counterHypergraph` avoids all forbidden induced subgraphs for `(3, 3)`. -/
theorem counterLineGraph_hasNoForbiddenInduced :
    HasNoForbiddenInduced 3 3 counterHypergraph.lineGraph :=
  hasNoForbiddenInduced_of_inLineGraphClass (by decide) (by decide)
    counterLineGraph_inLineGraphClass

private def starCa : Finset counterHypergraph.edges :=
  Finset.univ.map ⟨counterCa, fun _ _ h ↦ by injection Subtype.ext_iff.mp h⟩

private def starCb : Finset counterHypergraph.edges :=
  Finset.univ.map ⟨counterCb, fun _ _ h ↦ by injection Subtype.ext_iff.mp h⟩

private def starCc : Finset counterHypergraph.edges :=
  Finset.univ.map ⟨counterCc, fun _ _ h ↦ by injection Subtype.ext_iff.mp h⟩

private def starA : Finset counterHypergraph.edges :=
  insert counterX (insert counterY (insert counterV1 starCa))

private def starB : Finset counterHypergraph.edges :=
  insert counterX (insert counterY (insert counterV1 starCb))

private def starC : Finset counterHypergraph.edges :=
  insert counterX starCc

private lemma starA_card : starA.card = 85 := by
  have hca : starCa.card = 82 := by
    rw [starCa, Finset.card_map, Finset.card_fin]
  have hv1 : counterV1 ∉ starCa := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    have hv : (counterCa i).1 = counterV1.1 := congrArg Subtype.val hi
    simp [counterCa, counterV1] at hv
  have hy : counterY ∉ insert counterV1 starCa := by
    intro h
    rcases Finset.mem_insert.mp h with hy1 | hmem
    · have hv := congrArg Subtype.val hy1
      simp [counterY, counterV1] at hv
    · rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      have hv : (counterCa i).1 = counterY.1 := congrArg Subtype.val hi
      simp [counterCa, counterY] at hv
  have hx : counterX ∉ insert counterY (insert counterV1 starCa) := by
    intro h
    rcases Finset.mem_insert.mp h with hx1 | h
    · have hv := congrArg Subtype.val hx1
      simp [counterX, counterY] at hv
    · rcases Finset.mem_insert.mp h with hx2 | hmem
      · have hv := congrArg Subtype.val hx2
        simp [counterX, counterV1] at hv
      · rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
        have hv : (counterCa i).1 = counterX.1 := congrArg Subtype.val hi
        simp [counterCa, counterX] at hv
  rw [starA, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy,
    Finset.card_insert_of_notMem hv1, hca]

private lemma starB_card : starB.card = 85 := by
  have hcb : starCb.card = 82 := by
    rw [starCb, Finset.card_map, Finset.card_fin]
  have hv1 : counterV1 ∉ starCb := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    have hv : (counterCb i).1 = counterV1.1 := congrArg Subtype.val hi
    simp [counterCb, counterV1] at hv
  have hy : counterY ∉ insert counterV1 starCb := by
    intro h
    rcases Finset.mem_insert.mp h with hy1 | hmem
    · have hv := congrArg Subtype.val hy1
      simp [counterY, counterV1] at hv
    · rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
      have hv : (counterCb i).1 = counterY.1 := congrArg Subtype.val hi
      simp [counterCb, counterY] at hv
  have hx : counterX ∉ insert counterY (insert counterV1 starCb) := by
    intro h
    rcases Finset.mem_insert.mp h with hx1 | h
    · have hv := congrArg Subtype.val hx1
      simp [counterX, counterY] at hv
    · rcases Finset.mem_insert.mp h with hx2 | hmem
      · have hv := congrArg Subtype.val hx2
        simp [counterX, counterV1] at hv
      · rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
        have hv : (counterCb i).1 = counterX.1 := congrArg Subtype.val hi
        simp [counterCb, counterX] at hv
  rw [starB, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy,
    Finset.card_insert_of_notMem hv1, hcb]

private lemma starC_card : starC.card = 84 := by
  have hcc : starCc.card = 83 := by
    rw [starCc, Finset.card_map, Finset.card_fin]
  have hx : counterX ∉ starCc := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    have hv : (counterCc i).1 = counterX.1 := congrArg Subtype.val hi
    simp [counterCc, counterX] at hv
  rw [starC, Finset.card_insert_of_notMem hx, hcc]

private lemma mem_inc_a_of_mem_starA {w : counterHypergraph.edges} (hw : w ∈ starA) :
    CounterVert.a ∈ counterInc w.1 := by
  rw [starA, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at hw
  rcases hw with rfl | rfl | rfl | hw
  · simp [counterX, counterInc]
  · simp [counterY, counterInc]
  · simp [counterV1, counterInc]
  · rcases Finset.mem_map.mp hw with ⟨i, _, hi⟩
    have hwi : w = counterCa i := hi.symm
    subst hwi
    simp [counterCa, counterInc]

private lemma mem_inc_b_of_mem_starB {w : counterHypergraph.edges} (hw : w ∈ starB) :
    CounterVert.b ∈ counterInc w.1 := by
  rw [starB, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert] at hw
  rcases hw with rfl | rfl | rfl | hw
  · simp [counterX, counterInc]
  · simp [counterY, counterInc]
  · simp [counterV1, counterInc]
  · rcases Finset.mem_map.mp hw with ⟨i, _, hi⟩
    have hwi : w = counterCb i := hi.symm
    subst hwi
    simp [counterCb, counterInc]

private lemma mem_inc_c_of_mem_starC {w : counterHypergraph.edges} (hw : w ∈ starC) :
    CounterVert.c ∈ counterInc w.1 := by
  rw [starC, Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · simp [counterX, counterInc]
  · rcases Finset.mem_map.mp hw with ⟨i, _, hi⟩
    have hwi : w = counterCc i := hi.symm
    subst hwi
    simp [counterCc, counterInc]

private lemma card_erase_two_ge {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) :
    S.card - 2 ≤ ((S.erase x).erase y).card := by
  have h1 : S.card - 1 ≤ (S.erase x).card := by
    by_cases hx : x ∈ S
    · rw [Finset.card_erase_of_mem hx]
    · rw [Finset.erase_eq_of_notMem hx]; omega
  have h2 : (S.erase x).card - 1 ≤ ((S.erase x).erase y).card := by
    by_cases hy : y ∈ S.erase x
    · rw [Finset.card_erase_of_mem hy]
    · rw [Finset.erase_eq_of_notMem hy]; omega
  omega

/-- Every edge of `counterHypergraph.lineGraph` has edge degree at least `thresholdPoly 3 3 = 82`.
-/
theorem counterLineGraph_hasMinEdgeDegree :
    HasMinEdgeDegree counterHypergraph.lineGraph (thresholdPoly 3 3) := by
  have hthr : thresholdPoly 3 3 = 82 := by decide
  rw [hthr, hasMinEdgeDegree_iff]
  intro e₁ e₂ hadj
  obtain ⟨hne, v, hv₁, hv₂⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp hadj
  change v ∈ counterInc e₁.1 at hv₁
  change v ∈ counterInc e₂.1 at hv₂
  have hvabc : v = .a ∨ v = .b ∨ v = .c := by
    by_contra hnot
    push Not at hnot
    obtain ⟨e₀, he₀⟩ := exists_unique_edge_of_not_abc hnot
    exact hne (Subtype.ext ((he₀ e₁.1 hv₁).trans (he₀ e₂.1 hv₂).symm))
  have hpair_ge : ∀ (S : Finset counterHypergraph.edges), 84 ≤ S.card →
      (∀ w ∈ S, ∀ u : counterHypergraph.edges,
        u = e₁ ∨ u = e₂ → w ≠ u → counterHypergraph.lineGraph.Adj u w) →
      82 ≤ #(counterHypergraph.lineGraph.neighborFinset e₁ ∩
        counterHypergraph.lineGraph.neighborFinset e₂) := by
    intro S hScard hadjS
    have hsub : (S.erase e₁).erase e₂ ⊆
        counterHypergraph.lineGraph.neighborFinset e₁ ∩
          counterHypergraph.lineGraph.neighborFinset e₂ := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      rcases hw with ⟨hwe₂, hwe₁, hwS⟩
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨hadjS w hwS e₁ (Or.inl rfl) hwe₁, hadjS w hwS e₂ (Or.inr rfl) hwe₂⟩
    have hcard := card_erase_two_ge S e₁ e₂
    exact (by omega : 82 ≤ S.card - 2).trans (hcard.trans (Finset.card_le_card hsub))
  rcases hvabc with rfl | rfl | rfl
  · refine hpair_ge starA (by rw [starA_card]; decide) fun w hw u hu hwu ↦ ?_
    refine MultiHypergraph.lineGraph_adj_iff_exists.mpr
      ⟨hwu.symm, .a, ?_, mem_inc_a_of_mem_starA hw⟩
    rcases hu with rfl | rfl <;> assumption
  · refine hpair_ge starB (by rw [starB_card]; decide) fun w hw u hu hwu ↦ ?_
    refine MultiHypergraph.lineGraph_adj_iff_exists.mpr
      ⟨hwu.symm, .b, ?_, mem_inc_b_of_mem_starB hw⟩
    rcases hu with rfl | rfl <;> assumption
  · refine hpair_ge starC (by rw [starC_card]) fun w hw u hu hwu ↦ ?_
    refine MultiHypergraph.lineGraph_adj_iff_exists.mpr
      ⟨hwu.symm, .c, ?_, mem_inc_c_of_mem_starC hw⟩
    rcases hu with rfl | rfl <;> assumption

/-! ### Case 1 inclusion-maximal claw counterexample -/

private lemma adj_x_y : counterHypergraph.lineGraph.Adj counterX counterY :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterX, counterY] at hv), .a,
      by simp [counterX, counterHypergraph, counterInc],
      by simp [counterY, counterHypergraph, counterInc]⟩

private lemma adj_x_v1 : counterHypergraph.lineGraph.Adj counterX counterV1 :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterX, counterV1] at hv), .a,
      by simp [counterX, counterHypergraph, counterInc],
      by simp [counterV1, counterHypergraph, counterInc]⟩

private lemma adj_x_cc0 : counterHypergraph.lineGraph.Adj counterX (counterCc 0) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterX, counterCc] at hv), .c,
      by simp [counterX, counterHypergraph, counterInc],
      by simp [counterCc, counterHypergraph, counterInc]⟩

private lemma not_adj_y_cc0 : ¬ counterHypergraph.lineGraph.Adj counterY (counterCc 0) := by
  intro h
  obtain ⟨_, v, hvy, hvc⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp h
  change v ∈ counterInc .y at hvy
  change v ∈ counterInc (.cc 0) at hvc
  simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvy hvc
  rcases hvy with rfl | rfl | rfl <;> simp at hvc

private lemma not_adj_cc0_v1 : ¬ counterHypergraph.lineGraph.Adj (counterCc 0) counterV1 := by
  intro h
  obtain ⟨_, v, hvc, hvv⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp h
  change v ∈ counterInc (.cc 0) at hvc
  change v ∈ counterInc .v1 at hvv
  simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvc hvv
  rcases hvv with rfl | rfl | rfl <;> simp at hvc

private lemma adj_x_ca (i : Fin 82) : counterHypergraph.lineGraph.Adj counterX (counterCa i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterX, counterCa] at hv), .a,
      by simp [counterX, counterHypergraph, counterInc],
      by simp [counterCa, counterHypergraph, counterInc]⟩

private lemma adj_v1_ca (i : Fin 82) : counterHypergraph.lineGraph.Adj counterV1 (counterCa i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterV1, counterCa] at hv), .a,
      by simp [counterV1, counterHypergraph, counterInc],
      by simp [counterCa, counterHypergraph, counterInc]⟩

private lemma adj_y_ca (i : Fin 82) : counterHypergraph.lineGraph.Adj counterY (counterCa i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterY, counterCa] at hv), .a,
      by simp [counterY, counterHypergraph, counterInc],
      by simp [counterCa, counterHypergraph, counterInc]⟩

private lemma adj_x_cb (i : Fin 82) : counterHypergraph.lineGraph.Adj counterX (counterCb i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterX, counterCb] at hv), .b,
      by simp [counterX, counterHypergraph, counterInc],
      by simp [counterCb, counterHypergraph, counterInc]⟩

private lemma adj_v1_cb (i : Fin 82) : counterHypergraph.lineGraph.Adj counterV1 (counterCb i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterV1, counterCb] at hv), .b,
      by simp [counterV1, counterHypergraph, counterInc],
      by simp [counterCb, counterHypergraph, counterInc]⟩

private lemma adj_y_cb (i : Fin 82) : counterHypergraph.lineGraph.Adj counterY (counterCb i) :=
  MultiHypergraph.lineGraph_adj_iff_exists.mpr
    ⟨(fun h ↦ by have hv := congrArg Subtype.val h; simp [counterY, counterCb] at hv), .b,
      by simp [counterY, counterHypergraph, counterInc],
      by simp [counterCb, counterHypergraph, counterInc]⟩

private lemma not_adj_cc0_ca (i : Fin 82) :
    ¬ counterHypergraph.lineGraph.Adj (counterCc 0) (counterCa i) := by
  intro h
  obtain ⟨_, v, hvc, hva⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp h
  change v ∈ counterInc (.cc 0) at hvc
  change v ∈ counterInc (.ca i) at hva
  simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvc hva
  rcases hva with rfl | rfl | rfl <;> simp at hvc

private lemma not_adj_cc0_cb (i : Fin 82) :
    ¬ counterHypergraph.lineGraph.Adj (counterCc 0) (counterCb i) := by
  intro h
  obtain ⟨_, v, hvc, hvb⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp h
  change v ∈ counterInc (.cc 0) at hvc
  change v ∈ counterInc (.cb i) at hvb
  simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvc hvb
  rcases hvb with rfl | rfl | rfl <;> simp at hvc

private lemma not_adj_ca0_cb0 :
    ¬ counterHypergraph.lineGraph.Adj (counterCa 0) (counterCb 0) := by
  intro h
  obtain ⟨_, v, hva, hvb⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp h
  change v ∈ counterInc (.ca 0) at hva
  change v ∈ counterInc (.cb 0) at hvb
  simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hva hvb
  rcases hva with rfl | rfl | rfl <;> simp at hvb

/-- The `2`-claw centered at `counterX` with leaves `{counterY, counterCc 0}` is
inclusion-maximal in `counterHypergraph.lineGraph`. -/
theorem counterLineGraph_isMaximalClawAt_x_y_w1 :
    IsMaximalClawAt counterHypergraph.lineGraph counterX {counterY, counterCc 0} := by
  rw [isMaximalClawAt_iff]
  refine ⟨⟨fun u hu ↦ ?_, fun u hu v hv huv hadj ↦ ?_⟩, fun u hxu huS ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact adj_x_y
    · exact adj_x_cc0
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact not_adj_y_cc0 hadj
    · exact not_adj_y_cc0 hadj.symm
    · exact huv rfl
  · obtain ⟨_, v, hvx, hvu⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp hxu
    change v ∈ counterInc .x at hvx
    simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvx
    have hney : u ≠ counterY := fun h ↦ huS (h ▸ Finset.mem_insert_self _ _)
    have hnew : u ≠ counterCc 0 :=
      fun h ↦ huS (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hvx with rfl | rfl | rfl
    · exact ⟨counterY, Finset.mem_insert_self _ _, MultiHypergraph.lineGraph_adj_iff_exists.mpr
        ⟨hney, .a, hvu, by simp [counterY, counterHypergraph, counterInc]⟩⟩
    · exact ⟨counterY, Finset.mem_insert_self _ _, MultiHypergraph.lineGraph_adj_iff_exists.mpr
        ⟨hney, .b, hvu, by simp [counterY, counterHypergraph, counterInc]⟩⟩
    · exact ⟨counterCc 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        MultiHypergraph.lineGraph_adj_iff_exists.mpr
          ⟨hnew, .c, hvu, by simp [counterCc, counterHypergraph, counterInc]⟩⟩

/-- The `2`-claw centered at `counterX` with leaves `{counterCc 0, counterV1}` is
inclusion-maximal in `counterHypergraph.lineGraph`. -/
theorem counterLineGraph_isMaximalClawAt_x_w1_v1 :
    IsMaximalClawAt counterHypergraph.lineGraph counterX {counterCc 0, counterV1} := by
  rw [isMaximalClawAt_iff]
  refine ⟨⟨fun u hu ↦ ?_, fun u hu v hv huv hadj ↦ ?_⟩, fun u hxu huS ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact adj_x_cc0
    · exact adj_x_v1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact not_adj_cc0_v1 hadj
    · exact not_adj_cc0_v1 hadj.symm
    · exact huv rfl
  · obtain ⟨_, v, hvx, hvu⟩ := MultiHypergraph.lineGraph_adj_iff_exists.mp hxu
    change v ∈ counterInc .x at hvx
    simp only [counterInc, Finset.mem_insert, Finset.mem_singleton] at hvx
    have hnew : u ≠ counterCc 0 := fun h ↦ huS (h ▸ Finset.mem_insert_self _ _)
    have hnev : u ≠ counterV1 :=
      fun h ↦ huS (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hvx with rfl | rfl | rfl
    · exact ⟨counterV1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        MultiHypergraph.lineGraph_adj_iff_exists.mpr
          ⟨hnev, .a, hvu, by simp [counterV1, counterHypergraph, counterInc]⟩⟩
    · exact ⟨counterV1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        MultiHypergraph.lineGraph_adj_iff_exists.mpr
          ⟨hnev, .b, hvu, by simp [counterV1, counterHypergraph, counterInc]⟩⟩
    · exact ⟨counterCc 0, Finset.mem_insert_self _ _,
        MultiHypergraph.lineGraph_adj_iff_exists.mpr
          ⟨hnew, .c, hvu, by simp [counterCc, counterHypergraph, counterInc]⟩⟩

/-- Surviving neighbors in `N({counterX, counterV1})` not adjacent to `counterCc 0`. -/
def counterSurvivingSet : Finset counterHypergraph.edges :=
  (commonNeighbors counterHypergraph.lineGraph {counterX, counterV1}).filter
    (fun u ↦ ¬ counterHypergraph.lineGraph.Adj (counterCc 0) u)

/-- Every `counterCa i` belongs to `counterSurvivingSet`. -/
lemma counterCa_mem_counterSurvivingSet (i : Fin 82) : counterCa i ∈ counterSurvivingSet := by
  rw [counterSurvivingSet, Finset.mem_filter, mem_commonNeighbors_iff]
  refine ⟨fun u hu ↦ ?_, not_adj_cc0_ca i⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact adj_x_ca i
  · exact adj_v1_ca i

/-- Every `counterCb i` belongs to `counterSurvivingSet`. -/
lemma counterCb_mem_counterSurvivingSet (i : Fin 82) : counterCb i ∈ counterSurvivingSet := by
  rw [counterSurvivingSet, Finset.mem_filter, mem_commonNeighbors_iff]
  refine ⟨fun u hu ↦ ?_, not_adj_cc0_cb i⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact adj_x_cb i
  · exact adj_v1_cb i

/-- `counterSurvivingSet` satisfies the lower cardinality bound
`thresholdPoly 3 3 - (3 - 1) * (3 * 3 ^ 2 - 1) ≤ counterSurvivingSet.card`. -/
theorem counterSurvivingSet_card_ge :
    thresholdPoly 3 3 - (3 - 1) * (3 * 3 ^ 2 - 1) ≤ counterSurvivingSet.card := by
  have hsub : starCa ⊆ counterSurvivingSet := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨i, _, hi⟩
    have hwi : w = counterCa i := hi.symm
    subst hwi
    exact counterCa_mem_counterSurvivingSet i
  have hcard : 82 ≤ counterSurvivingSet.card := by
    have hca : starCa.card = 82 := by rw [starCa, Finset.card_map, Finset.card_fin]
    exact hca ▸ Finset.card_le_card hsub
  have hbound : thresholdPoly 3 3 - (3 - 1) * (3 * 3 ^ 2 - 1) = 30 := by decide
  omega

/-- `counterSurvivingSet` is not a clique in `counterHypergraph.lineGraph` because `counterCa 0`
and `counterCb 0` are non-adjacent members. -/
theorem counterLineGraph_survivingSet_not_isClique :
    ¬ counterHypergraph.lineGraph.IsClique (counterSurvivingSet : Set counterHypergraph.edges) := by
  intro hcl
  have hne : counterCa 0 ≠ counterCb 0 := fun h ↦ by
    have hv := congrArg Subtype.val h
    simp [counterCa, counterCb] at hv
  exact not_adj_ca0_cb0
    (hcl (counterCa_mem_counterSurvivingSet 0) (counterCb_mem_counterSurvivingSet 0) hne)

/-- Even when `z = counterY`, the surviving neighbors in `N({counterX, counterY})` non-adjacent to
`counterCc 0` fail to form a clique. -/
theorem counterLineGraph_survivingSet_z_eq_y_not_isClique :
    ¬ counterHypergraph.lineGraph.IsClique
        (((commonNeighbors counterHypergraph.lineGraph {counterX, counterY}).filter
          (fun u ↦ ¬ counterHypergraph.lineGraph.Adj (counterCc 0) u) :
            Finset counterHypergraph.edges) : Set counterHypergraph.edges) := by
  intro hcl
  have ha : counterCa 0 ∈ (commonNeighbors counterHypergraph.lineGraph
      {counterX, counterY}).filter
        (fun u ↦ ¬ counterHypergraph.lineGraph.Adj (counterCc 0) u) := by
    rw [Finset.mem_filter, mem_commonNeighbors_iff]
    refine ⟨fun u hu ↦ ?_, not_adj_cc0_ca 0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact adj_x_ca 0
    · exact adj_y_ca 0
  have hb : counterCb 0 ∈ (commonNeighbors counterHypergraph.lineGraph
      {counterX, counterY}).filter
        (fun u ↦ ¬ counterHypergraph.lineGraph.Adj (counterCc 0) u) := by
    rw [Finset.mem_filter, mem_commonNeighbors_iff]
    refine ⟨fun u hu ↦ ?_, not_adj_cc0_cb 0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact adj_x_cb 0
    · exact adj_y_cb 0
  have hne : counterCa 0 ≠ counterCb 0 := fun h ↦ by
    have hv := congrArg Subtype.val h
    simp [counterCa, counterCb] at hv
  exact not_adj_ca0_cb0 (hcl ha hb hne)

/-- Genuine line-graph counterexample at `(k, p) = (3, 3)`: `counterHypergraph.lineGraph` belongs
to $L_3^{(3)}$, avoids all forbidden induced subgraphs in $\mathcal{F}(3, 3)$, has minimum edge
degree at least `thresholdPoly 3 3 = 82`, and admits two inclusion-maximal `2`-claws
`{y, w₁}` and `{w₁, z}` centered at `x` whose surviving common-neighbor set
`N({x, z}) \ N(w₁)` satisfies the edge-count lower bound yet fails to be a clique (both before
and after adjoining `{x, y, z}`). -/
theorem lemma_2_6_case1_maximal_claw_counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (x y w₁ z : V),
      InLineGraphClass G 3 3 ∧
      HasNoForbiddenInduced 3 3 G ∧
      HasMinEdgeDegree G (thresholdPoly 3 3) ∧
      G.Adj x y ∧ y ≠ w₁ ∧ w₁ ≠ z ∧ y ≠ z ∧
      IsMaximalClawAt G x {y, w₁} ∧
      IsMaximalClawAt G x {w₁, z} ∧
      let S := (commonNeighbors G {x, z}).filter (fun u ↦ ¬ G.Adj w₁ u)
      thresholdPoly 3 3 - (3 - 1) * (3 * 3 ^ 2 - 1) ≤ S.card ∧
      ¬ G.IsClique (S : Set V) ∧
      ¬ G.IsClique (({x, y, z} ∪ S : Finset V) : Set V) := by
  refine ⟨counterHypergraph.edges, inferInstance, inferInstance, counterHypergraph.lineGraph,
    inferInstance, counterX, counterY, counterCc 0, counterV1,
    counterLineGraph_inLineGraphClass, counterLineGraph_hasNoForbiddenInduced,
    counterLineGraph_hasMinEdgeDegree, adj_x_y,
    (fun h ↦ by have hv := congrArg Subtype.val h; simp [counterY, counterCc] at hv),
    (fun h ↦ by have hv := congrArg Subtype.val h; simp [counterCc, counterV1] at hv),
    (fun h ↦ by have hv := congrArg Subtype.val h; simp [counterY, counterV1] at hv),
    counterLineGraph_isMaximalClawAt_x_y_w1, counterLineGraph_isMaximalClawAt_x_w1_v1, ?_⟩
  refine ⟨counterSurvivingSet_card_ge, counterLineGraph_survivingSet_not_isClique, fun hcl ↦ ?_⟩
  exact counterLineGraph_survivingSet_not_isClique
    (hcl.subset (Finset.coe_subset.mpr Finset.subset_union_right))

end CounterexampleHypergraph

/-! ### Arithmetic discrepancy when `z = y` -/

section ArithmeticDiscrepancy

private lemma thresholdPoly_coe_int {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (thresholdPoly k p : ℤ) = (p : ℤ) * (k : ℤ) ^ 3 + ((p : ℤ) - 3) * (k : ℤ) + 1 := by
  have hdef : thresholdPoly k p = p * k ^ 3 + p * k + 1 - 3 * k := rfl
  have h3k : 3 * k ≤ p * k ^ 3 + p * k + 1 := by
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    have hk3 : 4 * k ≤ k ^ 3 := by nlinarith
    have hpk3 : k ^ 3 ≤ p * k ^ 3 := Nat.le_mul_of_pos_left _ hp
    omega
  rw [hdef, Int.ofNat_sub h3k]
  push_cast
  ring

private lemma two_le_surviving_bound {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (k - 1) * (p * k ^ 2 - 1) + 2 ≤ thresholdPoly k p := by
  have h1k : 1 ≤ k := by omega
  have h1pk2 : 1 ≤ p * k ^ 2 := by nlinarith
  zify [h1k, h1pk2]
  rw [thresholdPoly_coe_int hk hp]
  nlinarith

/-- Without the extra `- 1`, `(thresholdPoly k p - (k - 1) * (p * k ^ 2 - 1)) + 2` equals
`cliqueThreshold k p` for all `2 ≤ k` and `1 ≤ p`. -/
theorem lemma_2_6_z_eq_y_arithmetic_repaired {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (thresholdPoly k p - (k - 1) * (p * k ^ 2 - 1)) + 2 = cliqueThreshold k p := by
  have hsurv := two_le_surviving_bound hk hp
  have h1k : 1 ≤ k := by omega
  have h1pk2 : 1 ≤ p * k ^ 2 := by nlinarith
  have hthr_ge : (k - 1) * (p * k ^ 2 - 1) ≤ thresholdPoly k p := by omega
  zify [hthr_ge, h1k, h1pk2]
  rw [thresholdPoly_coe_int hk hp, cliqueThreshold_coe_int h1k hp]
  ring

/-- For all `2 ≤ k` and `1 ≤ p`, subtracting the extra `1` from the edge-count lower bound and
adding the two distinct vertices `{x, y}` equals `cliqueThreshold k p - 1`. -/
theorem lemma_2_6_z_eq_y_arithmetic_eq {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (thresholdPoly k p - (k - 1) * (p * k ^ 2 - 1) - 1) + 2 = cliqueThreshold k p - 1 := by
  have hrep := lemma_2_6_z_eq_y_arithmetic_repaired hk hp
  have hsurv := two_le_surviving_bound hk hp
  omega

/-- For all `2 ≤ k` and `1 ≤ p`, `(thresholdPoly k p - (k - 1) * (p * k ^ 2 - 1) - 1) + 2` falls
strictly below `cliqueThreshold k p`. -/
theorem lemma_2_6_z_eq_y_arithmetic_gap {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (thresholdPoly k p - (k - 1) * (p * k ^ 2 - 1) - 1) + 2 < cliqueThreshold k p := by
  rw [lemma_2_6_z_eq_y_arithmetic_eq hk hp]
  have h4 := four_le_cliqueThreshold hk hp
  omega

end ArithmeticDiscrepancy

end

end Papers.arxiv_2104_14863
