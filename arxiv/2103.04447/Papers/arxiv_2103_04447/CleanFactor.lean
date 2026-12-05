module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Latapy, Thi Ha Duong Phan,
   Christophe Crespelle, Thanh Qui Nguyen, "Termination of Multipartite Graph Series Arising
   from Complex Network Modelling", arXiv:2103.04447 (v1), https://arxiv.org/abs/2103.04447, DOI:
   https://doi.org/10.1007/978-3-642-17458-2_1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04447.WeakAndRegularFactor

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Clean Factor Series, Characterising Sequences, and Termination

This module formalizes the clean factor graph, clean factor series, level-wise neighborhoods,
characterising sequence, and induction invariant from Section 4 of Latapy, Phan, Crespelle, and
Nguyen, *Termination of Multipartite Graph Series Arising from Complex Network Modelling*
(`arXiv:2103.04447v1`):

1. **Clean factor graph (`MultipartiteGraph.cleanFactorSet`,
   `MultipartiteGraph.cleanFactorGraph`)** (`\label{CleanFactor}`):
   for a `(k + 4)`-partite graph `M`, keeps those sets `X ∈ M.factorSet` whose upper-level
   vertices `X ∩ V_{k+3}` have identical level-`p` neighborhoods `N_p(x) = N_p(y)` for every
   `p ∈ {0} ∪ {2, ..., k + 1}` (excluding level `1` and level `k + 2`).
2. **Clean factor series `CFS(G)` (`cleanFactorSeries`)** and **finiteness
   (`IsFiniteCleanFactorSeries`)**:
   `G_1 = B(G)` (2-partite), `G_2 = G_1^∘` (3-partite), `G_3 = G_2^∘` (4-partite), and
   `G_{i+1} = G_i^*` for `i ≥ 3` (clean factor graph at every `(k + 4)`-partite stage).
3. **Level-wise neighborhoods (`cfsLevelNeighbors`)** (`\label{ThickClean}`) and
   **characterising sequence (`charSeq`, `charSeqElem`)**
   (`\label{DefCharSeq}`): for `x ∈ V_k` (`k ≥ 2`), `O_1(x) = V_0(x)` and for `2 ≤ j ≤ k - 1`,
   `O_j(x)` is the unique vertex subset in `Ō' ∪ {V(G)}` such that
   `K(O_j(x)) = ⋂_{y ∈ V_j(x)} V_1(y)` (defined canonically as
   `cliqueSetOfCliques (⋂_{y ∈ V_j(x)} V_1(y))`, returning `V(G)` when the intersection of
   level-1 cliques is empty).
4. **Structural invariants and level-2 correspondence (`CharSeqInvariant`,
   `cfsLevelTwo_v0_mem_nontrivialCliqueIntersections`,
   `exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections`)**:
   packages the joint induction properties `H₁(k)`, `H₂(k)`, `H₃(k)` (on `O`, with upper-index
   domain `Ō' ∪ {V(G)}` as documented in `README.md#formalization-notes`), and `H₄(k)` (exact
   characterization of
   `V_j(x)` for `2 ≤ j < k`), and proves the level-2 bijection with `O`.

## Main declarations

- `MultipartiteGraph.cleanFactorSet`,
  `MultipartiteGraph.cleanFactorGraph`
- `cleanFactorSeriesVertex`, `cleanFactorSeries`,
  `IsFiniteCleanFactorSeries`
- `CFSLevelVertex`, `cfsLevelNeighbors`,
  `cfsLevelOneCliques`, `charSeqElem`, `charSeq`
- `cfsLevelTwo_v0_mem_nontrivialCliqueIntersections`,
  `exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections`
- `CharSeqInvariant`

## Source correspondence

Corresponds to `Multipartis.tex` (Section 4,
`arXiv:2103.04447v1`):
- `cleanFactorSet`, `cleanFactorGraph`: `\label{CleanFactor}` ($V^*_k$ and $G^*$).
- `cleanFactorSeries`, `IsFiniteCleanFactorSeries`: clean factor series $\mathcal{CFS}(G)$ and
  finiteness.
- `cfsLevelNeighbors`, `mem_cfsLevelNeighbors_iff_cfsToStage_mem_levelNeighbors`:
  `\label{ThickClean}` ($V_j(x)$) and the remark identifying $N_p(x)$ with $V_p(x)$ for
  $x \in V_{k-1}$ and $p \le k - 3$ (`Multipartis.tex:382-384`).
- `charSeqElem`, `charSeq`: `\label{DefCharSeq}` ($S(x) = (O_1(x), \ldots, O_{k-1}(x))$).
- `CharSeqInvariant`: inductive invariant for `\label{ThCharSeq}`.

## Formalization notes

In Section 4 (`\label{ThCharSeq}` part (1)), the paper claims that for $k \ge 4$ every
intermediate entry $(O_2(x), \ldots, O_{k-2}(x))$ lies in $\mathcal{O}^{k-3}$ (intersections of
at least two maximal cliques). While $O_j(x) \in \mathcal{O}$ holds for all $2 \le j \le k - 3$,
starting at $k = 5$ the entry $O_{k-2}(x)$ can be a single maximal clique $C \in \mathcal{K}(G)$
(lying in $\overline{\mathcal{O}} = \{O \in \mathcal{O}' \cup \mathcal{K}(G) \mid |O| \ge 2\}$
rather than $\mathcal{O}$); meanwhile $O_{k-2}(x)$ is never $V(G)$ (because $O_{k-2}(x) \subsetneq
O_{k-1}(x) \subseteq V(G)$), whereas the final entry $O_{k-1}(x)$ lies in $\overline{\mathcal{O}}'
\cup \{V(G)\}$. Both the counterexample at $k = 5$ and the sharp repaired domain memberships
($O_j(x) \in \mathcal{O}$ for $2 \le j \le k - 3$ and $O_{k-2}(x) \in \overline{\mathcal{O}}$)
are formalized in `Papers/arxiv-2103.04447/Errata.lean` and documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_04447

open Finset SimpleGraph

namespace MultipartiteGraph

section CleanFactor

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The clean factor candidate family `V_{k+4}^*` (Definition `CleanFactor`) for a `(k + 4)`-partite
graph `M`: sets `X ∈ M.factorSet` such that all upper vertices `x, y ∈ X ∩ V_{k+3}` have the
same neighbors `N_p(x) = N_p(y)` at every level `p ∈ {0} ∪ {2, ..., k + 1}`. -/
noncomputable def cleanFactorSet (M : MultipartiteGraph (k + 4) V) : Finset (Finset V) := by
  classical
  exact M.factorSet.filter fun X ↦
    ∀ x ∈ X ∩ M.level (Fin.last (k + 3)), ∀ y ∈ X ∩ M.level (Fin.last (k + 3)),
      ∀ p : Fin (k + 4), p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ k + 1) →
        M.levelNeighbors p x = M.levelNeighbors p y

/-- Characterization of `X ∈ M.cleanFactorSet`. -/
theorem mem_cleanFactorSet_iff (M : MultipartiteGraph (k + 4) V) {X : Finset V} :
    X ∈ M.cleanFactorSet ↔
      X ∈ M.factorSet ∧
        ∀ x ∈ X ∩ M.level (Fin.last (k + 3)), ∀ y ∈ X ∩ M.level (Fin.last (k + 3)),
          ∀ p : Fin (k + 4), p.val = 0 ∨ (2 ≤ p.val ∧ p.val ≤ k + 1) →
            M.levelNeighbors p x = M.levelNeighbors p y := by
  classical
  simp [cleanFactorSet]

/-- Every element of `M.cleanFactorSet` lies in `M.factorSet`. -/
theorem cleanFactorSet_subset_factorSet (M : MultipartiteGraph (k + 4) V) :
    M.cleanFactorSet ⊆ M.factorSet :=
  Finset.filter_subset _ _

/-- Every element of `M.cleanFactorSet` lies in `M.weakFactorSet`. -/
theorem cleanFactorSet_subset_weakFactorSet (M : MultipartiteGraph (k + 4) V) :
    M.cleanFactorSet ⊆ M.weakFactorSet :=
  (cleanFactorSet_subset_factorSet M).trans (factorSet_subset_weakFactorSet M)

/-- The **clean factor graph** `M^*` (Definition `CleanFactor`) is the factorisation of `M`
with respect to `M.cleanFactorSet`. -/
noncomputable def cleanFactorGraph (M : MultipartiteGraph (k + 4) V) :
    MultipartiteGraph (k + 5) (FactoriseVertex V M.cleanFactorSet) :=
  M.factorise M.cleanFactorSet

end CleanFactor

end MultipartiteGraph

/-! ### 2. The Clean Factor Series `CFS(G)` -/

section CleanFactorSeries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Dependent step pair `(Vertex_n, M_n)` for the clean factor series `CFS(G)`:
- `n = 0`: `G_1 = B(G)` (2-partite)
- `n = 1`: `G_2 = G_1^∘` (3-partite)
- `n = 2`: `G_3 = G_2^∘` (4-partite)
- `n = m + 3`: `G_{m+4} = G_{m+3}^*` (`(m + 5)`-partite). -/
noncomputable def cleanFactorSeriesPair (G : SimpleGraph V) :
    (n : ℕ) → Σ W : Type _, Σ (_ : Fintype W) (_ : DecidableEq W),
      MultipartiteGraph (n + 2) W
  | 0 => ⟨CliqueIncidenceVertex G, inferInstance, inferInstance, cliqueIncidenceGraph G⟩
  | 1 =>
    let ⟨W, instF, instD, M⟩ := cleanFactorSeriesPair G 0
    let _ := instF
    let _ := instD
    ⟨MultipartiteGraph.FactoriseVertex W M.factorSet, inferInstance, inferInstance,
      M.factorGraph⟩
  | 2 =>
    let ⟨W, instF, instD, M⟩ := cleanFactorSeriesPair G 1
    let _ := instF
    let _ := instD
    ⟨MultipartiteGraph.FactoriseVertex W M.factorSet, inferInstance, inferInstance,
      M.factorGraph⟩
  | m + 3 =>
    let ⟨W, instF, instD, M⟩ := cleanFactorSeriesPair G (m + 2)
    let _ := instF
    let _ := instD
    ⟨MultipartiteGraph.FactoriseVertex W M.cleanFactorSet, inferInstance, inferInstance,
      M.cleanFactorGraph⟩

/-- Vertex type at stage `n` of `CFS(G)` (`n = 0` gives `G_1 = B(G)`). -/
abbrev cleanFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) : Type _ :=
  (cleanFactorSeriesPair G n).1

/-- Fintype instance on `cleanFactorSeriesVertex`. -/
noncomputable instance instFintypeCleanFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) :
    Fintype (cleanFactorSeriesVertex G n) :=
  (cleanFactorSeriesPair G n).2.1

/-- DecidableEq instance on `cleanFactorSeriesVertex`. -/
noncomputable instance instDecidableEqCleanFactorSeriesVertex (G : SimpleGraph V) (n : ℕ) :
    DecidableEq (cleanFactorSeriesVertex G n) :=
  (cleanFactorSeriesPair G n).2.2.1

/-- The `(n + 2)`-partite graph `G_{n + 1}` in `CFS(G)`: `cleanFactorSeries G 0 = B(G)`. -/
noncomputable def cleanFactorSeries (G : SimpleGraph V) (n : ℕ) :
    MultipartiteGraph (n + 2) (cleanFactorSeriesVertex G n) :=
  (cleanFactorSeriesPair G n).2.2.2

/-- The candidate set `V'_{n+2}` used to construct `G_{n+2}` from `G_{n+1}` (`factorSet` for
`n = 0, 1`, and `cleanFactorSet` for `n ≥ 2`). -/
noncomputable def cleanFactorStepCand (G : SimpleGraph V) :
    (n : ℕ) → Finset (Finset (cleanFactorSeriesVertex G n))
  | 0 => (cleanFactorSeries G 0).factorSet
  | 1 => (cleanFactorSeries G 1).factorSet
  | m + 2 => (cleanFactorSeries G (m + 2)).cleanFactorSet

/-- The clean factor series `CFS(G)` is *finite* (terminates) if at some stage `n` the step is
not effective (equivalently, level `n + 2` in `G_{n + 2}` is empty). -/
def IsFiniteCleanFactorSeries (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, ¬MultipartiteGraph.IsEffective (cleanFactorStepCand G n)

/-- Definitional expansion of `IsFiniteCleanFactorSeries`. -/
lemma isFiniteCleanFactorSeries_def (G : SimpleGraph V) :
    IsFiniteCleanFactorSeries G =
      (∃ n : ℕ, ¬MultipartiteGraph.IsEffective (cleanFactorStepCand G n)) := rfl

end CleanFactorSeries

/-! ### 3. Level-Indexed Birth Vertices, `V_j(x)`, and Characterising Sequences `S(x)` -/

section CleanFactorStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical type of vertices created at level `i` in `CFS(G)`:
- `i = 0`: original vertices `V`
- `i = 1`: maximal cliques `{C : Finset V // C ∈ G.maximalCliquesFinset}`
- `i = n + 2`: `{X : Finset (cleanFactorSeriesVertex G n) //
    X ∈ maximalElements (cleanFactorStepCand G n)}`. -/
def CFSLevelVertex (G : SimpleGraph V) : ℕ → Type _
  | 0 => V
  | 1 => {C : Finset V // C ∈ G.maximalCliquesFinset}
  | n + 2 =>
    {X : Finset (cleanFactorSeriesVertex G n) //
      X ∈ MultipartiteGraph.maximalElements (cleanFactorStepCand G n)}

noncomputable instance instFintypeCFSLevelVertex (G : SimpleGraph V) (i : ℕ) :
    Fintype (CFSLevelVertex G i) := by
  cases i with
  | zero => dsimp [CFSLevelVertex]; infer_instance
  | succ i =>
    cases i with
    | zero => dsimp [CFSLevelVertex]; infer_instance
    | succ n => dsimp [CFSLevelVertex]; infer_instance

noncomputable instance instDecidableEqCFSLevelVertex (G : SimpleGraph V) (i : ℕ) :
    DecidableEq (CFSLevelVertex G i) := by
  cases i with
  | zero => dsimp [CFSLevelVertex]; infer_instance
  | succ i =>
    cases i with
    | zero => dsimp [CFSLevelVertex]; infer_instance
    | succ n => dsimp [CFSLevelVertex]; infer_instance

/-- One-step inclusion `Sum.inl` from stage `n` to stage `n + 1` of `CFS(G)`. -/
def cfsStepInl (G : SimpleGraph V) :
    (n : ℕ) → cleanFactorSeriesVertex G n → cleanFactorSeriesVertex G (n + 1)
  | 0 => Sum.inl
  | 1 => Sum.inl
  | _ + 2 => Sum.inl

/-- One-step inclusion `Sum.inr` of a level-`(n + 2)` birth vertex into stage `n + 1`. -/
def cfsStepInr (G : SimpleGraph V) :
    (n : ℕ) → CFSLevelVertex G (n + 2) → cleanFactorSeriesVertex G (n + 1)
  | 0 => Sum.inr
  | 1 => Sum.inr
  | _ + 2 => Sum.inr

theorem cfsStepInl_injective (G : SimpleGraph V) (n : ℕ) :
    Function.Injective (cfsStepInl G n) := by
  rcases n with _ | _ | _ <;> exact Sum.inl_injective

theorem cfsStepInr_injective (G : SimpleGraph V) (n : ℕ) :
    Function.Injective (cfsStepInr G n) := by
  rcases n with _ | _ | _ <;> exact Sum.inr_injective

theorem cfsStepInl_ne_cfsStepInr (G : SimpleGraph V) (n : ℕ)
    (u : cleanFactorSeriesVertex G n) (x : CFSLevelVertex G (n + 2)) :
    cfsStepInl G n u ≠ cfsStepInr G n x := by
  rcases n with _ | _ | _ <;> exact Sum.inl_ne_inr

@[simp]
theorem cfsStepInl_part (G : SimpleGraph V) (n : ℕ) (u : cleanFactorSeriesVertex G n) :
    (cleanFactorSeries G (n + 1)).part (cfsStepInl G n u) =
      ((cleanFactorSeries G n).part u).castSucc := by
  rcases n with _ | _ | _ <;> rfl

@[simp]
theorem cfsStepInr_part (G : SimpleGraph V) (n : ℕ) (x : CFSLevelVertex G (n + 2)) :
    (cleanFactorSeries G (n + 1)).part (cfsStepInr G n x) = Fin.last (n + 2) := by
  rcases n with _ | _ | _ <;> rfl

@[simp]
theorem cfsStepInr_adj_cfsStepInl_iff (G : SimpleGraph V) (n : ℕ)
    (x : CFSLevelVertex G (n + 2)) (u : cleanFactorSeriesVertex G n) :
    (cleanFactorSeries G (n + 1)).graph.Adj (cfsStepInr G n x) (cfsStepInl G n u) ↔
      u ∈ x.1 := by
  rcases n with _ | _ | _ <;> rfl

theorem cfsStepInl_adj_cfsStepInl_of_part_ne_last (G : SimpleGraph V) (n : ℕ)
    {u v : cleanFactorSeriesVertex G n}
    (hu : (cleanFactorSeries G n).part u ≠ Fin.last (n + 1))
    (hv : (cleanFactorSeries G n).part v ≠ Fin.last (n + 1)) :
    (cleanFactorSeries G (n + 1)).graph.Adj (cfsStepInl G n u) (cfsStepInl G n v) ↔
      (cleanFactorSeries G n).graph.Adj u v := by
  rcases n with _ | _ | m
  · exact MultipartiteGraph.factorise_adj_inl_inl_of_part_ne_last _ _ hu hv
  · exact MultipartiteGraph.factorise_adj_inl_inl_of_part_ne_last _ _ hu hv
  · exact MultipartiteGraph.factorise_adj_inl_inl_of_part_ne_last _ _ hu hv

/-- Embedding of `CFSLevelVertex G i` into `cleanFactorSeriesVertex G n` whenever `i ≤ n + 1`. -/
def cfsToStage (G : SimpleGraph V) :
    (i n : ℕ) → i ≤ n + 1 → CFSLevelVertex G i → cleanFactorSeriesVertex G n
  | 0, 0, _, v => (Sum.inl v : CliqueIncidenceVertex G)
  | 1, 0, _, C => (Sum.inr C : CliqueIncidenceVertex G)
  | 0, n + 1, _, v => cfsStepInl G n (cfsToStage G 0 n (Nat.zero_le _) v)
  | 1, n + 1, _, C => cfsStepInl G n (cfsToStage G 1 n (by omega) C)
  | m + 2, 0, h, _ => absurd h (by omega)
  | m + 2, n + 1, h, x =>
    if heq : m + 2 = n + 2 then
      have hm : m = n := Nat.succ.inj (Nat.succ.inj heq)
      cfsStepInr G n (hm ▸ x)
    else
      cfsStepInl G n (cfsToStage G (m + 2) n (by omega) x)

@[simp]
theorem cfsToStage_zero_succ (G : SimpleGraph V) (n : ℕ) (v : CFSLevelVertex G 0) :
    cfsToStage G 0 (n + 1) (Nat.zero_le _) v =
      cfsStepInl G n (cfsToStage G 0 n (Nat.zero_le _) v) :=
  rfl

@[simp]
theorem cfsToStage_one_succ (G : SimpleGraph V) (n : ℕ) (C : CFSLevelVertex G 1) :
    cfsToStage G 1 (n + 1) (by omega) C = cfsStepInl G n (cfsToStage G 1 n (by omega) C) :=
  rfl

@[simp]
theorem cfsToStage_succ_top (G : SimpleGraph V) (n : ℕ) (x : CFSLevelVertex G (n + 2)) :
    cfsToStage G (n + 2) (n + 1) le_rfl x = cfsStepInr G n x := by
  dsimp [cfsToStage]
  simp only [↓reduceDIte]

@[simp]
theorem cfsToStage_succ_of_lt (G : SimpleGraph V) (m n : ℕ) (h : m + 2 < n + 2)
    (x : CFSLevelVertex G (m + 2)) :
    cfsToStage G (m + 2) (n + 1) (by omega) x =
      cfsStepInl G n (cfsToStage G (m + 2) n (by omega) x) := by
  dsimp [cfsToStage]
  have hne : m + 2 ≠ n + 2 := by omega
  simp only [hne, ↓reduceDIte]

theorem cfsToStage_injective (G : SimpleGraph V) (i n : ℕ) (h : i ≤ n + 1) :
    Function.Injective (cfsToStage G i n h) := by
  induction n generalizing i with
  | zero =>
    rcases i with _ | _ | _
    · exact Sum.inl_injective
    · exact Sum.inr_injective
    · exact absurd h (by omega)
  | succ n ih =>
    rcases i with _ | _ | m
    · exact (cfsStepInl_injective G n).comp (ih 0 (Nat.zero_le _))
    · exact (cfsStepInl_injective G n).comp (ih 1 (by omega))
    · dsimp [cfsToStage]
      split_ifs with heq
      · have hm : m = n := by omega
        rcases hm with rfl
        exact cfsStepInr_injective G _
      · exact (cfsStepInl_injective G n).comp (ih (m + 2) (by omega))

@[simp]
theorem cfsToStage_part (G : SimpleGraph V) (i n : ℕ) (h : i ≤ n + 1)
    (x : CFSLevelVertex G i) :
    (cleanFactorSeries G n).part (cfsToStage G i n h x) = ⟨i, by omega⟩ := by
  induction n generalizing i with
  | zero =>
    rcases i with _ | _ | _
    · rfl
    · rfl
    · exact absurd h (by omega)
  | succ n ih =>
    rcases i with _ | _ | m
    · simp [cfsToStage, cfsStepInl_part, ih 0 (Nat.zero_le _)]
    · simp [cfsToStage, cfsStepInl_part, ih 1 (by omega)]
    · dsimp [cfsToStage]
      split_ifs with heq
      · have hm : m = n := by omega
        rcases hm with rfl
        ext
        simp
      · simp [cfsStepInl_part, ih (m + 2) (by omega)]

/-- Surjectivity onto level `i` of `cleanFactorSeries G n`: every vertex of `cleanFactorSeries G n`
at level `i` is `cfsToStage G i n h x` for a unique `x : CFSLevelVertex G i`. -/
theorem existsUnique_cfsToStage_eq (G : SimpleGraph V) (n : ℕ)
    (w : cleanFactorSeriesVertex G n) :
    ∃ x : CFSLevelVertex G ((cleanFactorSeries G n).part w).val,
      cfsToStage G ((cleanFactorSeries G n).part w).val n
        (Nat.le_of_lt_succ ((cleanFactorSeries G n).part w).isLt) x = w := by
  induction n with
  | zero =>
    rcases w with v | C
    · exact ⟨v, rfl⟩
    · exact ⟨C, rfl⟩
  | succ n ih =>
    have hw_cases : (∃ u, w = cfsStepInl G n u) ∨ (∃ x, w = cfsStepInr G n x) := by
      rcases n with _ | _ | m
      · rcases w with u | x
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨x, rfl⟩
      · rcases w with u | x
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨x, rfl⟩
      · rcases w with u | x
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨x, rfl⟩
    rcases hw_cases with ⟨u, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ := ih u
      have hp : ((cleanFactorSeries G (n + 1)).part (cfsStepInl G n u)).val =
          ((cleanFactorSeries G n).part u).val := by
        simp [cfsStepInl_part]
      have hcast : ∀ (i : ℕ) (hi : i ≤ n + 1) (y : CFSLevelVertex G i),
          cfsToStage G i n hi y = u →
          ∀ (j : ℕ) (hj : j ≤ n + 2), j = i →
            ∃ z : CFSLevelVertex G j, cfsToStage G j (n + 1) hj z = cfsStepInl G n u := by
        rintro i hi y hy j hj rfl
        rcases j with _ | _ | m
        · exact ⟨y, by simp [cfsToStage, hy]⟩
        · exact ⟨y, by simp [cfsToStage, hy]⟩
        · refine ⟨y, ?_⟩
          dsimp [cfsToStage]
          split_ifs with heq
          · exfalso; omega
          · rw [hy]
      exact hcast _ _ y hy _ _ hp
    · have hp : ((cleanFactorSeries G (n + 1)).part (cfsStepInr G n x)).val = n + 2 := by
        simp [cfsStepInr_part]
      have hcast : ∀ (j : ℕ) (hj : j ≤ n + 2) (hej : j = n + 2),
          ∃ z : CFSLevelVertex G j, cfsToStage G j (n + 1) hj z = cfsStepInr G n x := by
        rintro _ hj rfl
        refine ⟨x, ?_⟩
        simp [cfsToStage]
      exact hcast _ _ hp

/-- The level-`i` equivalence `(cleanFactorSeries G n).level ⟨i, h⟩ ≃ CFSLevelVertex G i`. -/
theorem mem_level_cfsToStage_iff (G : SimpleGraph V) (n : ℕ) {i : ℕ} (hi : i ≤ n + 1)
    {w : cleanFactorSeriesVertex G n} :
    w ∈ (cleanFactorSeries G n).level ⟨i, by omega⟩ ↔
      ∃ x : CFSLevelVertex G i, cfsToStage G i n hi x = w := by
  constructor
  · intro hw
    rw [MultipartiteGraph.mem_level_iff] at hw
    obtain ⟨x, hx⟩ := existsUnique_cfsToStage_eq G n w
    have hval : ((cleanFactorSeries G n).part w).val = i := congrArg Fin.val hw
    subst hval
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [MultipartiteGraph.mem_level_iff, cfsToStage_part]

/-- Level-wise neighborhoods (`\label{ThickClean}`): For `j < k` and `x : CFSLevelVertex G k`,
`cfsLevelNeighbors G k j x` is `V_j(x) = N_j^{G_k}(x)` as a finset of `CFSLevelVertex G j`. -/
noncomputable def cfsLevelNeighbors (G : SimpleGraph V) (k j : ℕ) (hjk : j < k)
    (x : CFSLevelVertex G k) : Finset (CFSLevelVertex G j) := by
  classical
  exact Finset.univ.filter fun y ↦
    match k, hjk, x with
    | 0, h, _ => False.elim (Nat.not_lt_zero j h)
    | 1, h, C =>
      have hj0 : j = 0 := by omega
      (cleanFactorSeries G 0).graph.Adj (Sum.inr C) (cfsToStage G j 0 (by omega) y)
    | m + 2, h, X =>
      cfsToStage G j m (by omega) y ∈ X.1

/-- Successor-form correspondence between `cfsLevelNeighbors G (m + 1) j hj x` and level-`j`
neighbors in the birth graph `cleanFactorSeries G m`. -/
theorem mem_cfsLevelNeighbors_succ_iff (G : SimpleGraph V) {m j : ℕ} (hj : j < m + 1)
    (x : CFSLevelVertex G (m + 1)) (y : CFSLevelVertex G j) :
    y ∈ cfsLevelNeighbors G (m + 1) j hj x ↔
      (cleanFactorSeries G m).graph.Adj
        (cfsToStage G (m + 1) m le_rfl x)
        (cfsToStage G j m (by omega) y) := by
  classical
  cases m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [cfsLevelNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  | succ m =>
    simp only [cfsLevelNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    change cfsToStage G j m (by omega) y ∈ x.1 ↔ _
    have hx_eq : cfsToStage G (m + 2) (m + 1) le_rfl x = cfsStepInr G m x := by
      simp [cfsToStage]
    have hy_eq : cfsToStage G j (m + 1) (by omega) y =
        cfsStepInl G m (cfsToStage G j m (by omega) y) := by
      rcases j with _ | _ | j'
      · rfl
      · rfl
      · dsimp [cfsToStage]
        split_ifs with heq
        · exfalso; omega
        · rfl
    rw [hx_eq, hy_eq, cfsStepInr_adj_cfsStepInl_iff]

/-- Exact correspondence between `cfsLevelNeighbors G k j hjk x` and level-`j` neighbors in the
birth graph `cleanFactorSeries G (k - 1)`. -/
theorem mem_cfsLevelNeighbors_iff (G : SimpleGraph V) {k j : ℕ} (hjk : j < k)
    (x : CFSLevelVertex G k) (y : CFSLevelVertex G j) :
    y ∈ cfsLevelNeighbors G k j hjk x ↔
      (cleanFactorSeries G (k - 1)).graph.Adj
        (cfsToStage G k (k - 1) (by omega) x)
        (cfsToStage G j (k - 1) (by omega) y) := by
  cases k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ m => exact mem_cfsLevelNeighbors_succ_iff G hjk x y

/-- Remark (`Multipartis.tex:382-384`): in `cleanFactorSeries G (k - 1)` (with `1 ≤ k`, e.g.,
`k = m + 3` for the `(m + 4)`-partite stage `cleanFactorSeries G (m + 2)` in `cleanFactorSet`
where `p = 0 ∨ (2 ≤ p ∧ p ≤ m + 1)`), for `y : CFSLevelVertex G k` and `p < k`, a vertex
`z : CFSLevelVertex G p` lies in `V_p(y)` (`cfsLevelNeighbors G k p hp y`) iff its
stage-`(k - 1)` representative lies in `N_p^{G_k}(y)` (`levelNeighbors`). -/
theorem mem_cfsLevelNeighbors_iff_cfsToStage_mem_levelNeighbors (G : SimpleGraph V)
    {k p : ℕ} (hk : 1 ≤ k) (hp : p < k) (y : CFSLevelVertex G k) (z : CFSLevelVertex G p) :
    z ∈ cfsLevelNeighbors G k p hp y ↔
      cfsToStage G p (k - 1) (by omega) z ∈
        (cleanFactorSeries G (k - 1)).levelNeighbors ⟨p, by omega⟩
          (cfsToStage G k (k - 1) (by omega) y) := by
  rw [mem_cfsLevelNeighbors_iff G hp y z, MultipartiteGraph.mem_levelNeighbors_iff,
    cfsToStage_part]
  exact ⟨fun h ↦ ⟨h, rfl⟩, And.left⟩

private lemma cfsStepCand_subset_weakFactorSet (G : SimpleGraph V) (m : ℕ) :
    cleanFactorStepCand G m ⊆ (cleanFactorSeries G m).weakFactorSet := by
  rcases m with _ | _ | r
  · exact MultipartiteGraph.factorSet_subset_weakFactorSet _
  · exact MultipartiteGraph.factorSet_subset_weakFactorSet _
  · exact MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _

private lemma cfsStepInr_toStage_eq (G : SimpleGraph V) (m : ℕ) (x : CFSLevelVertex G (m + 2)) :
    cfsToStage G (m + 2) (m + 1) le_rfl x = cfsStepInr G m x := by
  simp [cfsToStage]

private lemma cfsStepInl_toStage_eq (G : SimpleGraph V) {m j : ℕ} (hj : j < m + 2)
    (y : CFSLevelVertex G j) :
    cfsToStage G j (m + 1) (by omega) y = cfsStepInl G m (cfsToStage G j m (by omega) y) := by
  rcases j with _ | _ | r
  · rfl
  · rfl
  · exact cfsToStage_succ_of_lt G r m (by omega) y

lemma not_mem_inf_neighbors_of_part_eq (G : SimpleGraph V) {m : ℕ}
    {S : Finset (cleanFactorSeriesVertex G m)}
    (hSsub : S ⊆ (cleanFactorSeries G m).level (Fin.last (m + 1)))
    (hSne : S.Nonempty) {u : cleanFactorSeriesVertex G m}
    (hu_part : (cleanFactorSeries G m).part u = Fin.last (m + 1)) :
    u ∉ S.inf (cleanFactorSeries G m).neighbors := by
  intro huI
  obtain ⟨v, hvS⟩ := hSne
  have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨v, hvS⟩).mp huI v hvS
  have hv_part := (MultipartiteGraph.mem_level_iff _).mp (hSsub hvS)
  exact (cleanFactorSeries G m).part_ne_of_adj hadj (hv_part.trans hu_part.symm)

private lemma mem_cfsLevelNeighbors_pred_iff_mem_S (G : SimpleGraph V) {m : ℕ}
    {S : Finset (cleanFactorSeriesVertex G m)}
    (hSsub : S ⊆ (cleanFactorSeries G m).level (Fin.last (m + 1)))
    (hSne : S.Nonempty) (x : CFSLevelVertex G (m + 2))
    (hx_eq : x.1 = S ∪ S.inf (cleanFactorSeries G m).neighbors) (y : CFSLevelVertex G (m + 1)) :
    y ∈ cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x ↔
      cfsToStage G (m + 1) m le_rfl y ∈ S := by
  rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y, cfsStepInr_toStage_eq,
    cfsStepInl_toStage_eq G (by omega) y, cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]
  constructor
  · rintro (hyS | hyI)
    · exact hyS
    · exfalso
      have hy_part : (cleanFactorSeries G m).part (cfsToStage G (m + 1) m le_rfl y) =
          Fin.last (m + 1) := by rw [cfsToStage_part]; ext; rfl
      exact not_mem_inf_neighbors_of_part_eq G hSsub hSne hy_part hyI
  · exact Or.inl

lemma sdiff_level_last_eq_inf_neighbors {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (M : MultipartiteGraph (k + 1) W) {S : Finset W} (hSsub : S ⊆ M.level (Fin.last k))
    (hSne : S.Nonempty) :
    (S ∪ S.inf M.neighbors) \ M.level (Fin.last k) = S.inf M.neighbors := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hnot⟩
    · exact absurd (hSsub h) hnot
    · exact h
  · intro h
    obtain ⟨w, hwS⟩ := hSne
    have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mp h w hwS
    refine ⟨Or.inr h, fun huL ↦ M.part_ne_of_adj hadj ?_⟩
    exact ((MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)).trans
      ((MultipartiteGraph.mem_level_iff _).mp huL).symm

/-- At birth of `x : CFSLevelVertex G (m + 2)`, its candidate set `x.1` is a maximal element of
`cleanFactorStepCand G m ⊆ weakFactorSet`, hence `x.1 = S ∪ S.inf (G_{m+1}).neighbors` where
`S = x.1 ∩ V_{m+1}` corresponds to `V_{m+1}(x)`. Consequently, for every `j < m + 1`,
`V_j(x) = ⋂_{y ∈ V_{m+1}(x)} V_j(y)`. -/
theorem cfsLevelNeighbors_eq_biInter_top (G : SimpleGraph V) {m j : ℕ} (hj : j < m + 1)
    (x : CFSLevelVertex G (m + 2)) :
    ∀ z : CFSLevelVertex G j,
      z ∈ cfsLevelNeighbors G (m + 2) j (by omega) x ↔
        ∀ y ∈ cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x,
          z ∈ cfsLevelNeighbors G (m + 1) j hj y := by
  have hx_mem := cfsStepCand_subset_weakFactorSet G m
    (MultipartiteGraph.maximalElements_subset _ x.2)
  obtain ⟨S, hSsub, hS2, _, hx_eq⟩ := ((cleanFactorSeries G m).mem_weakFactorSet_iff).mp hx_mem
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_iff := mem_cfsLevelNeighbors_pred_iff_mem_S G hSsub hSne x hx_eq
  intro z
  rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x z, cfsStepInr_toStage_eq,
    cfsStepInl_toStage_eq G (by omega) z, cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]
  constructor
  · rintro (hzS | hzI)
    · exfalso
      have hz_part : (cleanFactorSeries G m).part (cfsToStage G j m (by omega) z) ≠
          Fin.last (m + 1) := by
        rw [cfsToStage_part]
        intro h
        have := congrArg Fin.val h
        simp at this; omega
      exact hz_part ((MultipartiteGraph.mem_level_iff _).mp (hSsub hzS))
    · intro y hy
      rw [mem_cfsLevelNeighbors_succ_iff G hj y z]
      exact (MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hzI _ ((hS_iff y).mp hy)
  · intro hall
    right
    rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
    intro u huS
    obtain ⟨y, hy⟩ := ((mem_level_cfsToStage_iff G m le_rfl).mp (hSsub huS))
    rw [← hy] at huS ⊢
    rw [← mem_cfsLevelNeighbors_succ_iff G hj y z]
    exact hall y ((hS_iff y).mpr huS)

/-- `cfsLevelNeighbors G (m + 2) (m + 1) _ x` has cardinality at least `2`. -/
theorem two_le_card_cfsLevelNeighbors_pred (G : SimpleGraph V) (m : ℕ)
    (x : CFSLevelVertex G (m + 2)) :
    2 ≤ (cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x).card := by
  have hx_mem := cfsStepCand_subset_weakFactorSet G m
    (MultipartiteGraph.maximalElements_subset _ x.2)
  obtain ⟨S, hSsub, hS2, _, hx_eq⟩ := ((cleanFactorSeries G m).mem_weakFactorSet_iff).mp hx_mem
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_iff := mem_cfsLevelNeighbors_pred_iff_mem_S G hSsub hSne x hx_eq
  have himage : (cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x).image
      (cfsToStage G (m + 1) m le_rfl) = S := by
    ext u
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hS_iff y).mp hy
    · intro huS
      obtain ⟨y, hy⟩ := (mem_level_cfsToStage_iff G m le_rfl).mp (hSsub huS)
      exact ⟨y, (hS_iff y).mpr (hy ▸ huS), hy⟩
  rw [← himage, Finset.card_image_of_injective _ (cfsToStage_injective G (m + 1) m le_rfl)] at hS2
  exact hS2

/-- At level `k = m + 3`, `factorSet` ensures at least `2` common neighbors at level `m + 1`. -/
theorem two_le_card_cfsLevelNeighbors_pred_pred (G : SimpleGraph V) (m : ℕ)
    (x : CFSLevelVertex G (m + 3)) :
    2 ≤ (cfsLevelNeighbors G (m + 3) (m + 1) (by omega) x).card := by
  have hcand_sub : cleanFactorStepCand G (m + 1) ⊆ (cleanFactorSeries G (m + 1)).factorSet := by
    rcases m with _ | r
    · exact Finset.Subset.rfl
    · exact MultipartiteGraph.cleanFactorSet_subset_factorSet _
  have hx_mem : x.1 ∈ (cleanFactorSeries G (m + 1)).factorSet :=
    hcand_sub (MultipartiteGraph.maximalElements_subset _ x.2)
  obtain ⟨_, h2⟩ := ((cleanFactorSeries G (m + 1)).mem_factorSet_iff).mp hx_mem
  have himage : (cfsLevelNeighbors G (m + 3) (m + 1) (by omega) x).image
      (cfsToStage G (m + 1) (m + 1) (by omega)) =
      (x.1 \ (cleanFactorSeries G (m + 1)).level (Fin.last (m + 2))) ∩
        (cleanFactorSeries G (m + 1)).level (⟨m + 1, by omega⟩ : Fin (m + 3)) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff,
      MultipartiteGraph.mem_level_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y, cfsStepInr_toStage_eq,
        cfsStepInl_toStage_eq G (by omega) y, cfsStepInr_adj_cfsStepInl_iff] at hy
      refine ⟨⟨hy, ?_⟩, ?_⟩ <;> rw [cfsToStage_part]
      intro h; have := congrArg Fin.val h; simp at this
    · rintro ⟨⟨huX, _⟩, hu_part⟩
      obtain ⟨y, hy⟩ := (mem_level_cfsToStage_iff G (m + 1) (by omega)).mp
        ((MultipartiteGraph.mem_level_iff _).mpr hu_part)
      refine ⟨y, ?_, hy⟩
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x y, cfsStepInr_toStage_eq,
        cfsStepInl_toStage_eq G (by omega) y, cfsStepInr_adj_cfsStepInl_iff]
      exact hy ▸ huX
  rw [← himage, Finset.card_image_of_injective _ (cfsToStage_injective G (m + 1) (m + 1) _)] at h2
  exact h2

/-- At level `k = 2` (`m = 0`), `factorSet` requires at least `2` common neighbors at level `0`,
so `2 ≤ |V_0(x)|`. -/
theorem two_le_card_cfsLevelNeighbors_two_zero (G : SimpleGraph V) (x : CFSLevelVertex G 2) :
    2 ≤ (cfsLevelNeighbors G 2 0 (by omega) x).card := by
  have hx_mem : x.1 ∈ (cleanFactorSeries G 0).factorSet :=
    MultipartiteGraph.maximalElements_subset _ x.2
  obtain ⟨_, h2⟩ := ((cleanFactorSeries G 0).mem_factorSet_iff).mp hx_mem
  have himage : (cfsLevelNeighbors G 2 0 (by omega) x).image
      (cfsToStage G 0 0 (by omega)) =
      (x.1 \ (cleanFactorSeries G 0).level (Fin.last 1)) ∩
        (cleanFactorSeries G 0).level (⟨0, by omega⟩ : Fin 2) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff,
      MultipartiteGraph.mem_level_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x v, cfsStepInr_toStage_eq,
        cfsStepInl_toStage_eq G (by omega) v, cfsStepInr_adj_cfsStepInl_iff] at hv
      refine ⟨⟨hv, ?_⟩, rfl⟩
      rw [cfsToStage_part]
      intro h; have := congrArg Fin.val h; simp at this
    · rintro ⟨⟨huX, _⟩, hu_part⟩
      obtain ⟨v, hv⟩ := (mem_level_cfsToStage_iff G 0 (by omega)).mp
        ((MultipartiteGraph.mem_level_iff _).mpr hu_part)
      refine ⟨v, ?_, hv⟩
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x v, cfsStepInr_toStage_eq,
        cfsStepInl_toStage_eq G (by omega) v, cfsStepInr_adj_cfsStepInl_iff]
      exact hv ▸ huX
  rw [← himage, Finset.card_image_of_injective _ (cfsToStage_injective G 0 0 _)] at h2
  exact h2

/-- At level `k = m + 4`, `cleanFactorSet` enforces `V_p(y) = V_p(x)` for every
`y ∈ V_{m+3}(x)` and every `p ∈ {0} ∪ {2, ..., m + 1}`. -/
theorem cfsLevelNeighbors_eq_of_mem_top_clean (G : SimpleGraph V) (m : ℕ)
    (x : CFSLevelVertex G (m + 4)) {y : CFSLevelVertex G (m + 3)}
    (hy : y ∈ cfsLevelNeighbors G (m + 4) (m + 3) (by omega) x)
    {p : ℕ} (hp : p = 0 ∨ (2 ≤ p ∧ p ≤ m + 1)) :
    cfsLevelNeighbors G (m + 3) p (by omega) y = cfsLevelNeighbors G (m + 4) p (by omega) x := by
  have hx_mem : x.1 ∈ (cleanFactorSeries G (m + 2)).cleanFactorSet :=
    MultipartiteGraph.maximalElements_subset _ x.2
  obtain ⟨_, hclean⟩ := ((cleanFactorSeries G (m + 2)).mem_cleanFactorSet_iff).mp hx_mem
  obtain ⟨S, hSsub, hS2, _, hx_eq⟩ := ((cleanFactorSeries G (m + 2)).mem_weakFactorSet_iff).mp
    (MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _ hx_mem)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_eq : x.1 ∩ (cleanFactorSeries G (m + 2)).level (Fin.last (m + 3)) = S := by
    rw [hx_eq, MultipartiteGraph.weakFactorSet_inter_level_last hSsub hSne]
  have hS_iff := mem_cfsLevelNeighbors_pred_iff_mem_S G hSsub hSne x hx_eq
  ext z
  rw [cfsLevelNeighbors_eq_biInter_top G (by omega) x z]
  constructor
  · intro hz y' hy'
    have hEq_nbr := hclean (cfsToStage G (m + 3) (m + 2) le_rfl y)
      (hS_eq ▸ (hS_iff y).mp hy) (cfsToStage G (m + 3) (m + 2) le_rfl y')
      (hS_eq ▸ (hS_iff y').mp hy') ⟨p, by omega⟩ hp
    have hz_mem_N : cfsToStage G p (m + 2) (by omega) z ∈
        (cleanFactorSeries G (m + 2)).levelNeighbors ⟨p, by omega⟩
          (cfsToStage G (m + 3) (m + 2) le_rfl y) := by
      rw [MultipartiteGraph.mem_levelNeighbors_iff]
      exact ⟨(mem_cfsLevelNeighbors_succ_iff G (by omega) y z).mp hz, cfsToStage_part ..⟩
    rw [hEq_nbr, MultipartiteGraph.mem_levelNeighbors_iff] at hz_mem_N
    exact (mem_cfsLevelNeighbors_succ_iff G (by omega) y' z).mpr hz_mem_N.1
  · intro hz
    exact hz y hy

/-- Level-1 maximal cliques adjacent to `x : CFSLevelVertex G k` (`k ≥ 2`), as a `Finset (Finset V)`
subset of `G.maximalCliquesFinset` (representing `V_1(x)` via `C ↦ C.1`). -/
noncomputable def cfsLevelOneCliques (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun C ↦
    ∃ hC : C ∈ G.maximalCliquesFinset,
      (⟨C, hC⟩ : CFSLevelVertex G 1) ∈ cfsLevelNeighbors G k 1 (by omega) x

@[simp, grind =]
theorem mem_cfsLevelOneCliques_iff (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) {C : Finset V} :
    C ∈ cfsLevelOneCliques G k hk x ↔
      ∃ hC : C ∈ G.maximalCliquesFinset,
        (⟨C, hC⟩ : CFSLevelVertex G 1) ∈ cfsLevelNeighbors G k 1 (by omega) x := by
  classical
  simp [cfsLevelOneCliques]

/-- Every clique in `cfsLevelOneCliques G k hk x` belongs to `G.maximalCliquesFinset`. -/
theorem cfsLevelOneCliques_subset_maximalCliques (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) :
    cfsLevelOneCliques G k hk x ⊆ G.maximalCliquesFinset := by
  intro C hC
  exact ((mem_cfsLevelOneCliques_iff G hk x).mp hC).1

/-- For `k ≥ 3` (`k = m + 3`), `cfsLevelOneCliques G (m + 3) _ x` equals the intersection over
`y ∈ V_{m+2}(x)` of `cfsLevelOneCliques G (m + 2) _ y`. -/
theorem mem_cfsLevelOneCliques_succ_iff (G : SimpleGraph V) (m : ℕ)
    (x : CFSLevelVertex G (m + 3)) {C : Finset V} :
    C ∈ cfsLevelOneCliques G (m + 3) (by omega) x ↔
      C ∈ G.maximalCliquesFinset ∧
        ∀ y ∈ cfsLevelNeighbors G (m + 3) (m + 2) (by omega) x,
          C ∈ cfsLevelOneCliques G (m + 2) (by omega) y := by
  simp only [mem_cfsLevelOneCliques_iff]
  constructor
  · rintro ⟨hC, hmem⟩
    refine ⟨hC, fun y hy ↦ ⟨hC, ?_⟩⟩
    exact (@cfsLevelNeighbors_eq_biInter_top _ _ _ G (m + 1) 1 (by omega) x
      (⟨C, hC⟩ : CFSLevelVertex G 1)).mp hmem y hy
  · rintro ⟨hC, hall⟩
    refine ⟨hC, ?_⟩
    exact (@cfsLevelNeighbors_eq_biInter_top _ _ _ G (m + 1) 1 (by omega) x
      (⟨C, hC⟩ : CFSLevelVertex G 1)).mpr fun y hy ↦ (hall y hy).2

private def cliqueOfLevel0 {G : SimpleGraph V} : cleanFactorSeriesVertex G 0 → Finset V :=
  fun u ↦ match (u : CliqueIncidenceVertex G) with | Sum.inl _ => ∅ | Sum.inr C => C.1

private lemma cfsLevelTwo_v0_decomp (G : SimpleGraph V) (x : CFSLevelVertex G 2) :
    ∃ (S : Finset (cleanFactorSeriesVertex G 0)),
      S ⊆ (cleanFactorSeries G 0).level (Fin.last 1) ∧
      2 ≤ S.card ∧ 2 ≤ (S.inf (cleanFactorSeries G 0).neighbors).card ∧
      x.1 = S ∪ S.inf (cleanFactorSeries G 0).neighbors ∧
      cfsLevelOneCliques G 2 (by omega) x = S.image cliqueOfLevel0 ∧
      2 ≤ (cfsLevelOneCliques G 2 (by omega) x).card ∧
      (cfsLevelNeighbors G 2 0 (by omega) x : Finset V) =
        cliqueSetOfCliques (cfsLevelOneCliques G 2 (by omega) x) := by
  have hx_wf := MultipartiteGraph.factorSet_subset_weakFactorSet _
    (MultipartiteGraph.maximalElements_subset _ x.2)
  obtain ⟨S, hSsub, hS2, hI2, hx_eq⟩ := ((cleanFactorSeries G 0).mem_weakFactorSet_iff).mp hx_wf
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_inr : ∀ {u}, u ∈ S → ∀ (v : V), (u : CliqueIncidenceVertex G) = Sum.inl v → False := by
    intro u huS v huv
    have hu_p := (MultipartiteGraph.mem_level_iff _).mp (hSsub huS)
    rw [show (cleanFactorSeries G 0).part u =
      (cliqueIncidenceGraph G).part (u : CliqueIncidenceVertex G) from rfl, huv] at hu_p
    exact (by decide : (0 : Fin 2) ≠ 1) hu_p
  have hV1_eq : cfsLevelOneCliques G 2 (by omega) x = S.image cliqueOfLevel0 := by
    ext C
    rw [mem_cfsLevelOneCliques_iff, Finset.mem_image]
    constructor
    · rintro ⟨hC, hmem⟩
      let c1 : CFSLevelVertex G 1 := ⟨C, hC⟩
      have hmem' : c1 ∈ cfsLevelNeighbors G 2 1 (by omega) x := hmem
      rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x c1] at hmem'
      have hmem'' : (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
          (cfsStepInl G 0 (cfsToStage G 1 0 le_rfl c1)) := hmem'
      rw [cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union] at hmem''
      rcases hmem'' with hS | hI
      · exact ⟨cfsToStage G 1 0 le_rfl c1, hS, rfl⟩
      · exact absurd hI (not_mem_inf_neighbors_of_part_eq G hSsub hSne
          (cfsToStage_part G 1 0 le_rfl c1))
    · rintro ⟨u, huS, rfl⟩
      have hu_part : (cleanFactorSeries G 0).part u = 1 :=
        (MultipartiteGraph.mem_level_iff _).mp (hSsub huS)
      rcases (u : CliqueIncidenceVertex G) with v | D
      · change (0 : Fin 2) = 1 at hu_part
        exact absurd hu_part (by decide)
      · refine ⟨D.2, ?_⟩
        let d1 : CFSLevelVertex G 1 := ⟨D.1, D.2⟩
        change d1 ∈ cfsLevelNeighbors G 2 1 (by omega) x
        rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x d1]
        change (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
          (cfsStepInl G 0 (cfsToStage G 1 0 le_rfl d1))
        rw [cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]
        exact Or.inl huS
  let V0 : Finset V := cfsLevelNeighbors G 2 0 (by omega) x
  have hV0_eq : V0 = cliqueSetOfCliques (cfsLevelOneCliques G 2 (by omega) x) := by
    ext v
    have hmem_v : (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G 2 0 (by omega) x ↔
        (cleanFactorSeries G 1).graph.Adj
          (cfsToStage G 2 1 le_rfl x) (cfsToStage G 0 1 (by omega) (v : CFSLevelVertex G 0)) :=
      mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) x (v : CFSLevelVertex G 0)
    change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G 2 0 (by omega) x ↔
      v ∈ cliqueSetOfCliques (cfsLevelOneCliques G 2 (by omega) x)
    rw [hmem_v]
    have hmem_v' : (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
        (cfsStepInl G 0 (cfsToStage G 0 0 (by omega) (v : CFSLevelVertex G 0))) ↔
        (cfsToStage G 0 0 (by omega) (v : CFSLevelVertex G 0)) ∈ x.1 :=
      cfsStepInr_adj_cfsStepInl_iff G 0 x _
    change (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
        (cfsStepInl G 0 (cfsToStage G 0 0 (by omega) (v : CFSLevelVertex G 0))) ↔
      v ∈ cliqueSetOfCliques (cfsLevelOneCliques G 2 (by omega) x)
    rw [hmem_v', hx_eq, Finset.mem_union, mem_cliqueSetOfCliques_iff]
    constructor
    · rintro (hvS | hvI) C hC
      · exact absurd rfl (hS_inr hvS v)
      · obtain ⟨hCmax, hCmem⟩ := (mem_cfsLevelOneCliques_iff G (by omega) x).mp hC
        let c1 : CFSLevelVertex G 1 := ⟨C, hCmax⟩
        have hc' : (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
            (cfsStepInl G 0 (cfsToStage G 1 0 le_rfl c1)) :=
          (mem_cfsLevelNeighbors_succ_iff G (by omega) x c1).mp hCmem
        rw [cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union] at hc'
        have hC_in_S : cfsToStage G 1 0 le_rfl c1 ∈ S := hc'.resolve_right
          (not_mem_inf_neighbors_of_part_eq G hSsub hSne (cfsToStage_part G 1 0 le_rfl c1))
        exact (cliqueIncidenceGraph_adj_inr_inl G ⟨C, hCmax⟩ v).mp
          ((MultipartiteGraph.mem_inf_neighbors_iff hSne).mp hvI _ hC_in_S)
    · intro hall
      right
      rw [MultipartiteGraph.mem_inf_neighbors_iff hSne]
      intro u huS
      have hu_part : (cleanFactorSeries G 0).part u = 1 :=
        (MultipartiteGraph.mem_level_iff _).mp (hSsub huS)
      rcases (u : CliqueIncidenceVertex G) with w | D
      · change (0 : Fin 2) = 1 at hu_part
        exact absurd hu_part (by decide)
      · have hDin : D.1 ∈ cfsLevelOneCliques G 2 (by omega) x := by
          rw [mem_cfsLevelOneCliques_iff]
          refine ⟨D.2, ?_⟩
          let d1 : CFSLevelVertex G 1 := ⟨D.1, D.2⟩
          change d1 ∈ cfsLevelNeighbors G 2 1 (by omega) x
          rw [mem_cfsLevelNeighbors_succ_iff G (by omega) x d1]
          change (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x)
            (cfsStepInl G 0 (cfsToStage G 1 0 le_rfl d1))
          rw [cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]
          exact Or.inl huS
        exact (cliqueIncidenceGraph_adj_inl_inr G v D).mpr (hall D.1 hDin)
  have hcard_V1 : 2 ≤ (cfsLevelOneCliques G 2 (by omega) x).card := by
    have hinj : Set.InjOn cliqueOfLevel0 (S : Set (cleanFactorSeriesVertex G 0)) := by
      intro a ha b hb heq
      have ha_p : (cleanFactorSeries G 0).part a = 1 :=
        (MultipartiteGraph.mem_level_iff _).mp (hSsub ha)
      have hb_p : (cleanFactorSeries G 0).part b = 1 :=
        (MultipartiteGraph.mem_level_iff _).mp (hSsub hb)
      rcases (a : CliqueIncidenceVertex G) with v | C
      · change (0 : Fin 2) = 1 at ha_p; exact absurd ha_p (by decide)
      · rcases (b : CliqueIncidenceVertex G) with w | D
        · change (0 : Fin 2) = 1 at hb_p; exact absurd hb_p (by decide)
        · have hCD : C.1 = D.1 := heq
          exact congrArg (Sum.inr : _ → CliqueIncidenceVertex G) (Subtype.ext hCD)
    rw [hV1_eq, Finset.card_image_of_injOn hinj]
    exact hS2
  exact ⟨S, hSsub, hS2, hI2, hx_eq, hV1_eq, hcard_V1, hV0_eq⟩

private lemma cfsLevelTwo_extend_clique_inf_eq (G : SimpleGraph V) (x : CFSLevelVertex G 2)
    {S : Finset (cleanFactorSeriesVertex G 0)}
    (hSsub : S ⊆ (cleanFactorSeries G 0).level (Fin.last 1)) (hSne : S.Nonempty)
    (hx_eq : x.1 = S ∪ S.inf (cleanFactorSeries G 0).neighbors)
    {C : Finset V} (hC : C ∈ (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) x)) :
    let cVert : cleanFactorSeriesVertex G 0 :=
      cfsToStage G 1 0 le_rfl ⟨C, (mem_containingCliques_iff G).mp hC |>.1⟩
    (insert cVert S).inf (cleanFactorSeries G 0).neighbors =
      S.inf (cleanFactorSeries G 0).neighbors := by
  intro cVert
  have hCm := (mem_containingCliques_iff G).mp hC
  ext u
  have hS'ne : (insert cVert S).Nonempty := ⟨cVert, Finset.mem_insert_self _ _⟩
  rw [MultipartiteGraph.mem_inf_neighbors_iff hS'ne, MultipartiteGraph.mem_inf_neighbors_iff hSne]
  constructor
  · intro h a ha; exact h a (Finset.mem_insert_of_mem ha)
  · intro h a ha
    rcases Finset.mem_insert.mp ha with rfl | haS
    · obtain ⟨w, hwS⟩ := hSne
      have hadj_w := h w hwS
      have hw_p := (MultipartiteGraph.mem_level_iff _).mp (hSsub hwS)
      have hu_ne : (cleanFactorSeries G 0).part u ≠ Fin.last 1 := fun heq ↦
        (cleanFactorSeries G 0).part_ne_of_adj hadj_w (hw_p.trans heq.symm)
      have hu_p0 : (cleanFactorSeries G 0).part u = ⟨0, by omega⟩ := by
        have hlt := ((cleanFactorSeries G 0).part u).isLt
        have hne : ((cleanFactorSeries G 0).part u).val ≠ 1 := fun hv ↦ hu_ne (Fin.ext hv)
        ext; change ((cleanFactorSeries G 0).part u).val = 0; omega
      obtain ⟨v, hv_eq⟩ := (mem_level_cfsToStage_iff G 0 (by omega)).mp
        ((MultipartiteGraph.mem_level_iff _).mpr hu_p0)
      have hv_in_V0 : (v : V) ∈ cfsLevelNeighbors G 2 0 (by omega) x := by
        change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G 2 0 (by omega) x
        rw [mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) x v,
          cfsStepInr_toStage_eq, cfsStepInl_toStage_eq G (m := 0) (j := 0) (by omega) v,
          cfsStepInr_adj_cfsStepInl_iff, hx_eq, Finset.mem_union]
        right; rw [hv_eq]
        exact (MultipartiteGraph.mem_inf_neighbors_iff ⟨w, hwS⟩).mpr h
      rw [← hv_eq]
      exact (cliqueIncidenceGraph_adj_inr_inl G ⟨C, hCm.1⟩ v).mpr (hCm.2 hv_in_V0)
    · exact h a haS

/-- At level `2`, the level-1 cliques `V_1(x)` of `x` are precisely `K(V_0(x))`, and
`V_0(x) ∈ O`. -/
theorem cfsLevelTwo_v0_mem_nontrivialCliqueIntersections (G : SimpleGraph V)
    (x : CFSLevelVertex G 2) :
    cfsLevelNeighbors G 2 0 (by omega) x ∈ (nontrivialCliqueIntersections G) ∧
      cfsLevelOneCliques G 2 (by omega) x =
        (containingCliques G) (cfsLevelNeighbors G 2 0 (by omega) x) := by
  have hx_mem : x.1 ∈ (cleanFactorSeries G 0).factorSet :=
    MultipartiteGraph.maximalElements_subset _ x.2
  have hx_max := x.2
  obtain ⟨S, hSsub, hS2, hI2, hx_eq, hV1_eq, hcard_V1, hV0_eq⟩ := cfsLevelTwo_v0_decomp G x
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let V0 : Finset V := cfsLevelNeighbors G 2 0 (by omega) x
  have hO_mem : V0 ∈ (nontrivialCliqueIntersections G) := by
    rw [mem_nontrivialCliqueIntersections_iff]
    refine ⟨?_, two_le_card_cfsLevelNeighbors_two_zero G x⟩
    rw [mem_cliqueIntersections_iff]
    exact ⟨cfsLevelOneCliques G 2 (by omega) x,
      cfsLevelOneCliques_subset_maximalCliques G (by omega) x, hcard_V1, hV0_eq⟩
  refine ⟨hO_mem, Finset.Subset.antisymm ?_ ?_⟩
  · intro C hC
    change C ∈ (containingCliques G) V0
    rw [mem_containingCliques_iff]
    refine ⟨(cfsLevelOneCliques_subset_maximalCliques G (by omega) x) hC, fun v hv ↦ ?_⟩
    change v ∈ V0 at hv
    dsimp only [V0] at hv
    rw [hV0_eq, mem_cliqueSetOfCliques_iff] at hv
    exact hv C hC
  · intro C hC
    have hCm := (mem_containingCliques_iff G).mp hC
    by_contra hC_not
    let cVert : cleanFactorSeriesVertex G 0 := cfsToStage G 1 0 le_rfl ⟨C, hCm.1⟩
    let S' : Finset (cleanFactorSeriesVertex G 0) := insert cVert S
    have hS'_sub : S' ⊆ (cleanFactorSeries G 0).level (Fin.last 1) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact (MultipartiteGraph.mem_level_iff _).mpr rfl
      · exact hSsub huS
    have hS'_not_in : cVert ∉ S := fun hmem ↦ hC_not (by
      rw [hV1_eq, Finset.mem_image]; exact ⟨cVert, hmem, rfl⟩)
    have hI'_eq : S'.inf (cleanFactorSeries G 0).neighbors =
        S.inf (cleanFactorSeries G 0).neighbors :=
      cfsLevelTwo_extend_clique_inf_eq G x hSsub hSne hx_eq hC
    let Y : Finset (cleanFactorSeriesVertex G 0) := S' ∪ S'.inf (cleanFactorSeries G 0).neighbors
    have hY_mem : Y ∈ (cleanFactorSeries G 0).factorSet := by
      rw [MultipartiteGraph.mem_factorSet_iff]
      refine ⟨(MultipartiteGraph.mem_weakFactorSet_iff _).mpr ⟨S', hS'_sub, ?_, ?_, rfl⟩, ?_⟩
      · dsimp only [S']; rw [Finset.card_insert_of_notMem hS'_not_in]; omega
      · rw [hI'_eq]; exact hI2
      · have hX_sdiff : x.1 \ (cleanFactorSeries G 0).level (Fin.last 1) =
            S.inf (cleanFactorSeries G 0).neighbors := by
          rw [hx_eq]; exact sdiff_level_last_eq_inf_neighbors _ hSsub hSne
        have hY_sdiff : Y \ (cleanFactorSeries G 0).level (Fin.last 1) =
            S'.inf (cleanFactorSeries G 0).neighbors :=
          sdiff_level_last_eq_inf_neighbors _ hS'_sub ⟨cVert, Finset.mem_insert_self _ _⟩
        rw [hY_sdiff, hI'_eq, ← hX_sdiff]
        exact (((cleanFactorSeries G 0).mem_factorSet_iff).mp hx_mem).2
    have hX_sub_Y : x.1 ⊆ Y := by
      intro u hu
      rw [hx_eq, Finset.mem_union] at hu
      change u ∈ S' ∪ S'.inf (cleanFactorSeries G 0).neighbors
      rw [Finset.mem_union, hI'_eq]
      exact hu.imp (fun huS ↦ Finset.mem_insert_of_mem huS) id
    have hEq := ((MultipartiteGraph.mem_maximalElements_iff).mp hx_max).2 Y hY_mem hX_sub_Y
    apply hS'_not_in
    have hmem_X : cVert ∈ x.1 := by
      rw [← hEq]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    rw [hx_eq, Finset.mem_union] at hmem_X
    exact hmem_X.resolve_right (not_mem_inf_neighbors_of_part_eq G hSsub hSne rfl)

private lemma exists_cfsLevelTwo_maximal_cand (G : SimpleGraph V) {O : Finset V}
    (hO : O ∈ (nontrivialCliqueIntersections G)) :
    let mkClique : {C : Finset V // C ∈ (containingCliques G) O} → CliqueIncidenceVertex G :=
      fun C ↦ Sum.inr ⟨C.1, ((mem_containingCliques_iff G).mp C.2).1⟩
    let S : Finset (CliqueIncidenceVertex G) := ((containingCliques G) O).attach.image mkClique
    let X : Finset (CliqueIncidenceVertex G) := S ∪ S.inf (cliqueIncidenceGraph G).neighbors
    X ∈ MultipartiteGraph.maximalElements (cliqueIncidenceGraph G).factorSet ∧
      S.inf (cliqueIncidenceGraph G).neighbors = O.image Sum.inl ∧
      S ⊆ (cliqueIncidenceGraph G).level (Fin.last 1) := by
  intro mkClique S X
  have hO' := (mem_nontrivialCliqueIntersections_iff G).mp hO |>.1
  have hO_cl := (cliqueIntersections_subset_cliqueClosureFamily G) hO'
  have hO2 := (mem_nontrivialCliqueIntersections_iff G).mp hO |>.2
  have hKO2 := (two_le_card_containingCliques_of_mem_cliqueIntersections G) hO'
  have hmk_inj : Function.Injective mkClique := fun a b hab ↦
    Subtype.ext (congrArg (fun x : {D : Finset V // D ∈ G.maximalCliquesFinset} ↦ x.1)
      (Sum.inr.inj hab))
  have hSsub : S ⊆ (cleanFactorSeries G 0).level (Fin.last 1) := by
    intro u hu; obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hu
    exact (MultipartiteGraph.mem_level_iff _).mpr rfl
  have hSne : S.Nonempty := by
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < ((containingCliques G) O).card)
    exact ⟨mkClique ⟨C, hC⟩, Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hS2 : 2 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hmk_inj]; simpa using hKO2
  have hI_eq : S.inf (cliqueIncidenceGraph G).neighbors = O.image Sum.inl := by
    ext u
    rw [MultipartiteGraph.mem_inf_neighbors_iff hSne, Finset.mem_image]
    rcases u with v | D
    · constructor
      · intro hall; refine ⟨v, ?_, rfl⟩
        have hv_mem : v ∈ cliqueSetOfCliques ((containingCliques G) O) := by
          rw [mem_cliqueSetOfCliques_iff]; intro C hC
          exact (cliqueIncidenceGraph_adj_inr_inl G _ v).mp (hall (mkClique ⟨C, hC⟩)
            (Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩))
        rwa [(cliqueSetOfCliques_containingCliques G) hO_cl] at hv_mem
      · rintro ⟨w, hwO, hw_eq⟩; cases Sum.inl.inj hw_eq
        intro a ha; obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp ha
        exact (cliqueIncidenceGraph_adj_inr_inl G _ _).mpr
          (((mem_containingCliques_iff G).mp C.2).2 hwO)
    · constructor
      · intro hall; exfalso; obtain ⟨w, hwS⟩ := hSne
        have hadj := hall w hwS; obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hwS; exact hadj
      · rintro ⟨_, _, h⟩; exact absurd h Sum.inl_ne_inr
  have hX_mem : X ∈ (cliqueIncidenceGraph G).factorSet := by
    rw [MultipartiteGraph.mem_factorSet_iff]
    have hsdiff : X \ (cliqueIncidenceGraph G).level (Fin.last 1) = O.image Sum.inl := by
      have hsub' : S ⊆ (cliqueIncidenceGraph G).level (Fin.last 1) := hSsub
      change (S ∪ S.inf (cliqueIncidenceGraph G).neighbors) \
          (cliqueIncidenceGraph G).level (Fin.last 1) = O.image Sum.inl
      rw [sdiff_level_last_eq_inf_neighbors _ hsub' hSne, hI_eq]
    have himg : (O.image (Sum.inl : V → CliqueIncidenceVertex G)) ∩
        (cliqueIncidenceGraph G).level (⟨0, by omega⟩ : Fin 2) = O.image Sum.inl := by
      ext u; simp only [Finset.mem_inter, Finset.mem_image]
      refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨v, hv, heq⟩ ↦ ⟨⟨v, hv, heq⟩, ?_⟩⟩
      subst heq; exact (MultipartiteGraph.mem_level_iff _).mpr rfl
    refine ⟨(MultipartiteGraph.mem_weakFactorSet_iff _).mpr ⟨S, hSsub, hS2, ?_, rfl⟩, ?_⟩
    · rw [hI_eq, Finset.card_image_of_injective _ Sum.inl_injective]; exact hO2
    · rw [hsdiff, himg, Finset.card_image_of_injective _ Sum.inl_injective]; exact hO2
  refine ⟨(MultipartiteGraph.mem_maximalElements_iff).mpr ⟨hX_mem, fun Y hYF hsub ↦ ?_⟩,
    hI_eq, hSsub⟩
  obtain ⟨S', hS'sub, hS'2, _, rfl⟩ := ((cliqueIncidenceGraph G).mem_weakFactorSet_iff).mp
    (MultipartiteGraph.factorSet_subset_weakFactorSet _ hYF)
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS_sub_S' : S ⊆ S' := fun u huS ↦
    (Finset.mem_union.mp (hsub (Finset.mem_union_left _ huS))).resolve_right
      (not_mem_inf_neighbors_of_part_eq G hS'sub hS'ne
        ((MultipartiteGraph.mem_level_iff _).mp (hSsub huS)))
  have hS'_sub_S : S' ⊆ S := by
    intro u huS'
    have hu_p := (MultipartiteGraph.mem_level_iff _).mp (hS'sub huS')
    rcases u with v | C
    · exact absurd hu_p (by decide : (0 : Fin 2) ≠ Fin.last 1)
    · have hOC : O ⊆ C.1 := fun v hvO ↦ by
        have hv_in_Y := hsub (Finset.mem_union_right _ (hI_eq ▸ Finset.mem_image_of_mem _ hvO))
        have hvI' := (Finset.mem_union.mp hv_in_Y).resolve_left fun hvS' ↦
          absurd ((MultipartiteGraph.mem_level_iff _).mp (hS'sub hvS'))
            (by decide : (0 : Fin 2) ≠ Fin.last 1)
        exact (cliqueIncidenceGraph_adj_inr_inl G C v).mp
          ((MultipartiteGraph.mem_inf_neighbors_iff hS'ne).mp hvI' (Sum.inr C) huS')
      exact Finset.mem_image.mpr ⟨⟨C.1, ((mem_containingCliques_iff G)).mpr ⟨C.2, hOC⟩⟩,
        Finset.mem_attach _ _, rfl⟩
  rw [Finset.Subset.antisymm hS'_sub_S hS_sub_S']

/-- Conversely, for any `O ∈ (nontrivialCliqueIntersections G)`, there exists a level-2 vertex
`x : CFSLevelVertex G 2` with `V_0(x) = O`. -/
theorem exists_cfsLevelTwo_eq_of_mem_nontrivialCliqueIntersections (G : SimpleGraph V)
    {O : Finset V} (hO : O ∈ (nontrivialCliqueIntersections G)) :
    ∃ x : CFSLevelVertex G 2, cfsLevelNeighbors G 2 0 (by omega) x = O := by
  obtain ⟨hX_max, hI_eq, hSsub⟩ := exists_cfsLevelTwo_maximal_cand G hO
  let mkClique : {C : Finset V // C ∈ (containingCliques G) O} → CliqueIncidenceVertex G :=
    fun C ↦ Sum.inr ⟨C.1, ((mem_containingCliques_iff G).mp C.2).1⟩
  let S : Finset (CliqueIncidenceVertex G) := ((containingCliques G) O).attach.image mkClique
  let X : Finset (CliqueIncidenceVertex G) := S ∪ S.inf (cliqueIncidenceGraph G).neighbors
  let x2 : CFSLevelVertex G 2 := ⟨X, hX_max⟩
  refine ⟨x2, ?_⟩
  ext v
  change (v : CFSLevelVertex G 0) ∈ cfsLevelNeighbors G 2 0 (by omega) x2 ↔ v ∈ O
  rw [mem_cfsLevelNeighbors_succ_iff G (m := 1) (j := 0) (by omega) x2 (v : CFSLevelVertex G 0)]
  change (cleanFactorSeries G 1).graph.Adj (cfsStepInr G 0 x2)
    (cfsStepInl G 0 (cfsToStage G 0 0 (by omega) (v : CFSLevelVertex G 0))) ↔ v ∈ O
  rw [cfsStepInr_adj_cfsStepInl_iff]
  change (Sum.inl v : CliqueIncidenceVertex G) ∈
      S ∪ S.inf (cliqueIncidenceGraph G).neighbors ↔ v ∈ O
  rw [Finset.mem_union]
  have hI_eq' : S.inf (cliqueIncidenceGraph G).neighbors = O.image Sum.inl := hI_eq
  rw [hI_eq']
  constructor
  · rintro (hS | hw)
    · exact absurd ((MultipartiteGraph.mem_level_iff _).mp (hSsub hS))
        (by decide : (0 : Fin 2) ≠ Fin.last 1)
    · obtain ⟨w, hwO, hwv⟩ := Finset.mem_image.mp hw
      exact (Sum.inl.inj hwv) ▸ hwO
  · intro hvO
    exact Or.inr (Finset.mem_image.mpr ⟨v, hvO, rfl⟩)

/-- Extensionality at level `m + 2`: two vertices in `CFSLevelVertex G (m + 2)` with the same
level-`(m + 1)` neighborhood are equal. -/
theorem cfsLevelVertex_ext_of_cfsLevelNeighbors_pred_eq (G : SimpleGraph V) (m : ℕ)
    {x y : CFSLevelVertex G (m + 2)}
    (h : cfsLevelNeighbors G (m + 2) (m + 1) (by omega) x =
      cfsLevelNeighbors G (m + 2) (m + 1) (by omega) y) :
    x = y := by
  have himage : ∀ z : CFSLevelVertex G (m + 2), ∃ S : Finset (cleanFactorSeriesVertex G m),
      S = (cfsLevelNeighbors G (m + 2) (m + 1) (by omega) z).image
        (cfsToStage G (m + 1) m le_rfl) ∧
      z.1 = S ∪ S.inf (cleanFactorSeries G m).neighbors := by
    intro z
    have hcand_sub : cleanFactorStepCand G m ⊆ (cleanFactorSeries G m).weakFactorSet := by
      rcases m with _ | _ | r
      · exact MultipartiteGraph.factorSet_subset_weakFactorSet _
      · exact MultipartiteGraph.factorSet_subset_weakFactorSet _
      · exact MultipartiteGraph.cleanFactorSet_subset_weakFactorSet _
    have hz_mem : z.1 ∈ (cleanFactorSeries G m).weakFactorSet :=
      hcand_sub (MultipartiteGraph.maximalElements_subset _ z.2)
    obtain ⟨S, hSsub, hS2, _, hz_eq⟩ := ((cleanFactorSeries G m).mem_weakFactorSet_iff).mp hz_mem
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have himg : (cfsLevelNeighbors G (m + 2) (m + 1) (by omega) z).image
        (cfsToStage G (m + 1) m le_rfl) = S := by
      ext u
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_cfsLevelNeighbors_succ_iff G (by omega) z w] at hw
        have hz' : cfsToStage G (m + 2) (m + 1) le_rfl z = cfsStepInr G m z := by
          simp [cfsToStage]
        have hw' : cfsToStage G (m + 1) (m + 1) (by omega) w =
            cfsStepInl G m (cfsToStage G (m + 1) m le_rfl w) := by
          rcases m with _ | r <;> simp [cfsToStage]
        rw [hz', hw', cfsStepInr_adj_cfsStepInl_iff, hz_eq, Finset.mem_union] at hw
        rcases hw with huS | huI
        · exact huS
        · exfalso
          obtain ⟨v, hvS⟩ := hSne
          have hadj := (MultipartiteGraph.mem_inf_neighbors_iff ⟨v, hvS⟩).mp huI v hvS
          have hv_part := (MultipartiteGraph.mem_level_iff _).mp (hSsub hvS)
          have hu_part : (cleanFactorSeries G m).part (cfsToStage G (m + 1) m le_rfl w) =
              Fin.last (m + 1) := by rw [cfsToStage_part]; ext; rfl
          exact (cleanFactorSeries G m).part_ne_of_adj hadj (hv_part.trans hu_part.symm)
      · intro huS
        obtain ⟨w, hw⟩ := (mem_level_cfsToStage_iff G m le_rfl).mp (hSsub huS)
        refine ⟨w, ?_, hw⟩
        rw [mem_cfsLevelNeighbors_succ_iff G (by omega) z w]
        have hz' : cfsToStage G (m + 2) (m + 1) le_rfl z = cfsStepInr G m z := by
          simp [cfsToStage]
        have hw' : cfsToStage G (m + 1) (m + 1) (by omega) w =
            cfsStepInl G m (cfsToStage G (m + 1) m le_rfl w) := by
          rcases m with _ | r <;> simp [cfsToStage]
        rw [hz', hw', cfsStepInr_adj_cfsStepInl_iff, hz_eq, Finset.mem_union]
        exact Or.inl (hw ▸ huS)
    exact ⟨S, himg.symm, hz_eq⟩
  obtain ⟨Sx, hSx, hx_eq⟩ := himage x
  obtain ⟨Sy, hSy, hy_eq⟩ := himage y
  have hS_eq : Sx = Sy := by rw [hSx, hSy, h]
  exact Subtype.ext (by rw [hx_eq, hy_eq, hS_eq])

/-- If `G` has at least two maximal cliques, then `Finset.univ` is not a maximal clique and
`(containingCliques G) Finset.univ = ∅`. -/
theorem containingCliques_univ_eq_empty_of_two_le_card (G : SimpleGraph V)
    (h2 : 2 ≤ G.maximalCliquesFinset.card) :
    (containingCliques G) Finset.univ = ∅ := by
  ext C
  simp only [mem_containingCliques_iff, Finset.univ_subset_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hC, rfl⟩
  have hne : (G.maximalCliquesFinset.erase Finset.univ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : G.maximalCliquesFinset ⊆ {Finset.univ} := by
      intro D hD
      by_contra hDne
      have hmem : D ∈ G.maximalCliquesFinset.erase Finset.univ :=
        Finset.mem_erase.mpr ⟨by simpa using hDne, hD⟩
      rw [hempty] at hmem
      simp at hmem
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  obtain ⟨D, hD⟩ := hne
  obtain ⟨hDne, hDmem⟩ := Finset.mem_erase.mp hD
  have hmaxD := G.maximal_isClique_of_mem_maximalCliquesFinset hDmem
  have hclU := G.isClique_of_mem_maximalCliquesFinset hC
  have hsub : ((Finset.univ : Finset V) : Set V) ⊆ (D : Set V) :=
    hmaxD.2 hclU (by simp)
  have hDeq : D = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v ↦ hsub (Finset.mem_coe.mpr (Finset.mem_univ v))
  exact hDne hDeq

/-- Existence of any vertex in `CFSLevelVertex G (m + 2)` implies
`2 ≤ G.maximalCliquesFinset.card`. -/
theorem two_le_card_maximalCliques_of_cfsLevelVertex (G : SimpleGraph V) :
    ∀ {k : ℕ}, 2 ≤ k → CFSLevelVertex G k → 2 ≤ G.maximalCliquesFinset.card
  | 0, hk, _ => absurd hk (by omega)
  | 1, hk, _ => absurd hk (by omega)
  | 2, _, x => by
    classical
    let O : Finset V := cfsLevelNeighbors G 2 0 (by omega) x
    have hO : O ∈ (nontrivialCliqueIntersections G) :=
      (cfsLevelTwo_v0_mem_nontrivialCliqueIntersections G x).1
    have hO' : O ∈ (cliqueIntersections G) := (mem_nontrivialCliqueIntersections_iff G).mp hO |>.1
    have hK2 : 2 ≤ ((containingCliques G) O).card :=
      (two_le_card_containingCliques_of_mem_cliqueIntersections G) hO'
    exact hK2.trans (Finset.card_le_card (Finset.filter_subset _ _))
  | m + 3, _, x => by
    have hne : (cfsLevelNeighbors G (m + 3) (m + 2) (by omega) x).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h2 : 2 ≤ (cfsLevelNeighbors G (m + 3) (m + 2) (by omega) x).card :=
        two_le_card_cfsLevelNeighbors_pred G (m + 1) x
      omega
    obtain ⟨y, _⟩ := hne
    exact two_le_card_maximalCliques_of_cfsLevelVertex G (by omega) y

/-- Characterising sequence entries: the `j`-th entry `O_{j+1}(x)` (`j : Fin (k - 1)`) of
`S(x) = (O_1(x), ..., O_{k-1}(x))` for `x : CFSLevelVertex G k` (`k ≥ 2`):
- `j = 0`: `O_1(x) = V_0(x)`
- `j = m + 1` (`1 ≤ m + 1 ≤ k - 2`, corresponding to 1-based index `m + 2 ∈ ⟦2, k - 1⟧`):
  `O_{m+2}(x) = cliqueSetOfCliques (⋂_{y ∈ V_{m+2}(x)} V_1(y))`, which is the unique element of
  `Ō' ∪ {V(G)}` such that `K(O_{m+2}(x)) = ⋂_{y ∈ V_{m+2}(x)} V_1(y)` (with `O_{m+2}(x) = V(G)`
  when the intersection is empty). -/
noncomputable def charSeqElem (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) : ℕ → Finset V
  | 0 => cfsLevelNeighbors G k 0 (by omega) x
  | m + 1 =>
    if h : m + 2 < k then
      cliqueSetOfCliques
        (G.maximalCliquesFinset.filter fun C ↦
          ∀ y ∈ cfsLevelNeighbors G k (m + 2) h x,
            C ∈ cfsLevelOneCliques G (m + 2) (by omega) y)
    else Finset.univ

/-- The full **characterising sequence** `S(x) = (O_1(x), ..., O_{k-1}(x))` of `x ∈ V_k` as a
vector of length `k - 1`. -/
noncomputable def charSeq (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) : Fin (k - 1) → Finset V :=
  fun i ↦ charSeqElem G k hk x i.val

/-- Congruence for `charSeqElem` at index `m + 1` when two vertices share `V_{m + 2}`. -/
theorem charSeqElem_succ_eq_of_cfsLevelNeighbors_eq (G : SimpleGraph V)
    {k k' m : ℕ} (hk : 2 ≤ k) (hk' : 2 ≤ k') (hm : m + 2 < k) (hm' : m + 2 < k')
    {x : CFSLevelVertex G k} {y : CFSLevelVertex G k'}
    (h : cfsLevelNeighbors G k (m + 2) hm x = cfsLevelNeighbors G k' (m + 2) hm' y) :
    charSeqElem G k hk x (m + 1) = charSeqElem G k' hk' y (m + 1) := by
  simp only [charSeqElem, hm, hm', ↓reduceDIte, h]

/-- Basic property for `j ≥ 1` (`m + 2 < k`): the filter in `charSeqElem G k hk x (m + 1)` is a
subset of `G.maximalCliquesFinset` and equals `V_1(x)` when `m + 2 = k - 1`. -/
theorem charSeqElem_last_cliqueFamily (G : SimpleGraph V) (m : ℕ)
    (x : CFSLevelVertex G (m + 3)) :
    G.maximalCliquesFinset.filter
        (fun C ↦ ∀ y ∈ cfsLevelNeighbors G (m + 3) (m + 2) (by omega) x,
          C ∈ cfsLevelOneCliques G (m + 2) (by omega) y) =
      cfsLevelOneCliques G (m + 3) (by omega) x := by
  ext C
  simp only [Finset.mem_filter, mem_cfsLevelOneCliques_succ_iff]

/-- Evaluation lemma for `charSeqElem` at index `0`. -/
@[simp]
theorem charSeqElem_zero_eq (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x : CFSLevelVertex G k) :
    charSeqElem G k hk x 0 = cfsLevelNeighbors G k 0 (by omega) x :=
  rfl

/-- Evaluation lemma for `charSeqElem` at index `m + 1` when `m + 2 < k`. -/
theorem charSeqElem_succ_of_lt (G : SimpleGraph V) {k m : ℕ} (hk : 2 ≤ k) (hm : m + 2 < k)
    (x : CFSLevelVertex G k) :
    charSeqElem G k hk x (m + 1) =
      cliqueSetOfCliques
        (G.maximalCliquesFinset.filter fun C ↦
          ∀ y ∈ cfsLevelNeighbors G k (m + 2) hm x,
            C ∈ cfsLevelOneCliques G (m + 2) (by omega) y) := by
  simp only [charSeqElem, hm, ↓reduceDIte]

/-- Evaluation lemma for the last entry `m + 1` at level `m + 3`:
`charSeqElem G (m + 3) _ x (m + 1) = cliqueSetOfCliques (cfsLevelOneCliques G (m + 3) _ x)`. -/
theorem charSeqElem_last_eq (G : SimpleGraph V) (m : ℕ) (x : CFSLevelVertex G (m + 3)) :
    charSeqElem G (m + 3) (by omega) x (m + 1) =
      cliqueSetOfCliques (cfsLevelOneCliques G (m + 3) (by omega) x) := by
  rw [charSeqElem_succ_of_lt G (by omega) (by omega) x, charSeqElem_last_cliqueFamily]

/-- Joint induction invariant `(H₁, H₂, H₃, H₄)`, proved by induction on `k ≥ 2`. -/
structure CharSeqInvariant (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) : Prop where
  /-- Strict inclusion along `charSeq G k hk x`. -/
  strictMono : ∀ x : CFSLevelVertex G k, StrictMono (charSeq G k hk x)
  /-- `O_1(x) ∈ O'` for all `x ∈ V_k`. -/
  first_mem_O' : ∀ x : CFSLevelVertex G k,
    charSeqElem G k hk x 0 ∈ (cliqueIntersections G)
  /-- At `k = 2`, `O_1(x) ∈ O`. -/
  first_mem_O_of_eq_two : k = 2 → ∀ x : CFSLevelVertex G k,
    charSeqElem G k hk x 0 ∈ (nontrivialCliqueIntersections G)
  /-- For `k ≥ 3`, `O_2(x) ∈ O`. -/
  two_mem_O : 3 ≤ k → ∀ x : CFSLevelVertex G k,
    charSeqElem G k hk x 1 ∈ (nontrivialCliqueIntersections G)
  /-- Every intermediate entry `O_{r+1}(x)` (`1 ≤ r < k - 2`) lies in `O` for `1 ≤ r < k - 3`,
  and in `Ō` for all `1 ≤ r < k - 2`. -/
  mid_mem : ∀ x : CFSLevelVertex G k, ∀ r : ℕ, 1 ≤ r → r + 1 < k - 1 →
    (r + 2 < k - 1 → charSeqElem G k hk x r ∈ (nontrivialCliqueIntersections G)) ∧
    (charSeqElem G k hk x r ∈ (nontrivialCliqueClosureFamily G))
  /-- Last entry `O_{k-1}(x)` lies in `Ō' ∪ {univ}` and satisfies `K(O_{k-1}(x)) = V_1(x)`. -/
  last_closed : ∀ x : CFSLevelVertex G k,
    (charSeqElem G k hk x (k - 2) ∈ (cliqueClosureFamily G) ∨
      charSeqElem G k hk x (k - 2) = Finset.univ) ∧
    (containingCliques G) (charSeqElem G k hk x (k - 2)) = cfsLevelOneCliques G k hk x
  /-- Special case `k = 3`: `O_2(x) ∈ O`. -/
  last_mem_O_of_eq_three : k = 3 → ∀ x : CFSLevelVertex G k,
    charSeqElem G k hk x 1 ∈ (nontrivialCliqueIntersections G)
  /-- `H₂(k)`: injectivity of `charSeq`. -/
  inj : Function.Injective (charSeq G k hk)
  /-- `H₃(k)`: surjectivity onto strictly increasing chains in `O^{k-1}`. -/
  surj_O : ∀ s : Fin (k - 1) → Finset V,
    (∀ i, s i ∈ (nontrivialCliqueIntersections G)) → StrictMono s →
      ∃ x : CFSLevelVertex G k, charSeq G k hk x = s
  /-- Upward extension of the top entry `O_{k-1}` to any `P ∈ O` containing it, preserving
  all lower entries `O_1, ..., O_{k-2}`. -/
  extend_top : ∀ (y : CFSLevelVertex G k) (P : Finset V),
    P ∈ (nontrivialCliqueIntersections G) →
    charSeqElem G k hk y (k - 2) ⊆ P →
    ∃ x : CFSLevelVertex G k,
      charSeqElem G k hk x (k - 2) = P ∧
      ∀ r < k - 2, charSeqElem G k hk x r = charSeqElem G k hk y r
  /-- `H₄(k)`: exact characterization of `V_j(x)` for `2 ≤ j < k`. -/
  level_char : ∀ {j : ℕ} (hj2 : 2 ≤ j) (hjk : j < k) (x : CFSLevelVertex G k)
    (y : CFSLevelVertex G j),
    y ∈ cfsLevelNeighbors G k j hjk x ↔
      charSeqElem G k hk x (j - 2) ⊆ charSeqElem G j (by omega) y (j - 2) ∧
      charSeqElem G j (by omega) y (j - 2) ⊆ charSeqElem G k hk x (j - 1) ∧
      ∀ r < j - 2, charSeqElem G j (by omega) y r = charSeqElem G k hk x r

end CleanFactorStructure

end Papers.arxiv_2103_04447


