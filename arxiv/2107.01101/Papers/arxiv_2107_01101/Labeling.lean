module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01101.Formulations

import Mathlib.Tactic.FinCases

/-!
# Path-Enumeration and Constrained Shortest-Path Labeling Algorithms for NDSR

This module formalizes the two dynamic-programming labeling algorithms for Network Design with
Service Requirements (NDSR) from `arXiv:2107.01101v1` under standard Lean axioms:

1. **All-paths enumeration (`algo:labelling-all`, Section 2.2)** together with the shortest-path
   lookahead optimization (lines 594–599), modeled safely over `WithTop ℝ` via
   `TauCeti.shortestPathCompletion`.
2. **Dominance relations and Literal Algorithm 2 (`algo:labelling-best`, Section 3.1)
   counterexample (Erratum 2)**: symmetric non-strict dominance without tie-breaking or precedence
   marks mutually equal labels at the sink, returning an empty label set on a 4-vertex acyclic
   digraph with nonnegative costs and weights. The repaired exact BCSP labeling algorithm and its
   soundness, termination, and optimality proofs live in
   `Papers.arxiv_2107_01101.BestPathLabeling`.

## Main declarations

* `Papers.arxiv_2107_01101.NDSRInstance.PathLabel`: simple path labels `(u, p)`.
* `Papers.arxiv_2107_01101.NDSRInstance.labelCost`,
  `Papers.arxiv_2107_01101.NDSRInstance.labelUsage`,
  `Papers.arxiv_2107_01101.NDSRInstance.IsLabelFeasible`,
  `Papers.arxiv_2107_01101.NDSRInstance.IsLookaheadFeasible`.
* `Papers.arxiv_2107_01101.NDSRInstance.AllPathsState`,
  `Papers.arxiv_2107_01101.NDSRInstance.expandAllPathsStep`,
  `Papers.arxiv_2107_01101.NDSRInstance.exists_terminal_allPathsState`,
  `Papers.arxiv_2107_01101.NDSRInstance.allPaths_sound_and_complete`.
* `Papers.arxiv_2107_01101.NDSRInstance.DominatesNonStrict`,
  `Papers.arxiv_2107_01101.NDSRInstance.DominatesStrict`,
  `Papers.arxiv_2107_01101.NDSRInstance.literalBestInsertLabel`,
  `Papers.arxiv_2107_01101.NDSRInstance.literalBestExpandStep`,
  `Papers.arxiv_2107_01101.erratum2_self_dominance`,
  `Papers.arxiv_2107_01101.erratum2_mutual_dominance_empty_result`.

## Source correspondence

* Section 2.2, Algorithm 1 (`algo:labelling-all`, lines 533–599): `PathLabel`,
  `IsLabelFeasible`, `IsLookaheadFeasible`, `AllPathsState`, `expandAllPathsStep`,
  `exists_terminal_allPathsState`, `allPaths_sound_and_complete`.
* Section 3.1, Algorithm 2 (`algo:labelling-best`, lines 824–881): `DominatesNonStrict`,
  `DominatesStrict`, `literalBestInsertLabel`, `literalBestExpandStep` (see also
  `Papers.arxiv_2107_01101.BestPathLabeling` for the repaired exact BCSP labeling algorithm).

## Formalization Notes

* Algorithm 2 (`algo:labelling-best`, lines 830–833, 860–873, 878) defines dominance using
  non-strict inequalities (`≤` on cost and metric usages) and applies both checks independently
  without self-exclusion or tie-breaking precedence. On an acyclic 4-vertex diamond with positive
  costs and weights, equal-cost/equal-weight labels mutually mark each other, leaving zero unmarked
  labels at the sink (`erratum2_mutual_dominance_empty_result`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset

namespace NDSRInstance

section PathLabels

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- A labeling-algorithm label for commodity `k`, pairing a current vertex `u` with a simple
directed path from `I.source k` to `u`. -/
structure PathLabel (k : K) where
  /-- Current endpoint vertex of the label. -/
  vertex : V
  /-- Simple directed path from `I.source k` to `vertex`. -/
  path : TauCeti.SimplePath I.graph.AdjHom (I.source k) vertex

variable {I}

lemma PathLabel.ext_vertices {k : K} {ℓ₁ ℓ₂ : I.PathLabel k}
    (h : ℓ₁.path.1.vertices = ℓ₂.path.1.vertices) : ℓ₁ = ℓ₂ := by
  have hlast : some ℓ₁.vertex = some ℓ₂.vertex := by
    rw [← TauCeti.ArrowWalk.vertices_getLast? ℓ₁.path.1,
      ← TauCeti.ArrowWalk.vertices_getLast? ℓ₂.path.1, h]
  have hv : ℓ₁.vertex = ℓ₂.vertex := Option.some.inj hlast
  cases ℓ₁ with
  | mk v₁ p₁ =>
    cases ℓ₂ with
    | mk v₂ p₂ =>
      dsimp only at hv h
      subst hv
      congr 1
      exact Subtype.ext (TauCeti.ArrowWalk.vertices_injective h)

@[ext]
lemma PathLabel.ext {k : K} {ℓ₁ ℓ₂ : I.PathLabel k} (hv : ℓ₁.vertex = ℓ₂.vertex)
    (hp : HEq ℓ₁.path ℓ₂.path) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | mk v₁ p₁ =>
    cases ℓ₂ with
    | mk v₂ p₂ =>
      dsimp only at hv hp
      subst hv
      obtain rfl := eq_of_heq hp
      rfl

lemma PathLabel.eq_iff_vertices {k : K} (ℓ₁ ℓ₂ : I.PathLabel k) :
    ℓ₁ = ℓ₂ ↔ ℓ₁.path.1.vertices = ℓ₂.path.1.vertices :=
  ⟨fun h ↦ h ▸ rfl, PathLabel.ext_vertices⟩

/-- Decidable equality on simple path labels when vertex equality is decidable. -/
instance instDecidableEqPathLabel [DecidableEq V] (k : K) : DecidableEq (I.PathLabel k) :=
  fun ℓ₁ ℓ₂ ↦ decidable_of_iff (ℓ₁.path.1.vertices = ℓ₂.path.1.vertices)
    (PathLabel.eq_iff_vertices ℓ₁ ℓ₂).symm

/-- Finiteness of the type of simple path labels on a finite vertex type. -/
instance instFinitePathLabel [Finite V] (k : K) : Finite (I.PathLabel k) := by
  refine Finite.of_injective
    (fun ℓ : I.PathLabel k ↦ (⟨ℓ.vertex, ℓ.path⟩ :
      Σ v : V, TauCeti.SimplePath I.graph.AdjHom (I.source k) v))
    fun ℓ₁ ℓ₂ h ↦ ?_
  have hv : ℓ₁.vertex = ℓ₂.vertex := congrArg Sigma.fst h
  have hp : HEq ℓ₁.path ℓ₂.path := by
    cases ℓ₁; cases ℓ₂; cases h; exact HEq.rfl
  exact PathLabel.ext hv hp

variable (I)

/-- Finite set of all simple path labels for commodity `k` on a finite vertex type. -/
noncomputable def allPathLabels [Fintype V] (k : K) : Finset (I.PathLabel k) :=
  @Finset.univ (I.PathLabel k) (Fintype.ofFinite (I.PathLabel k))

lemma allPathLabels_def [Fintype V] (k : K) :
    I.allPathLabels k = @Finset.univ (I.PathLabel k) (Fintype.ofFinite (I.PathLabel k)) := rfl

@[simp]
lemma mem_allPathLabels [Fintype V] (k : K) (ℓ : I.PathLabel k) : ℓ ∈ I.allPathLabels k :=
  @Finset.mem_univ (I.PathLabel k) (Fintype.ofFinite (I.PathLabel k)) ℓ

/-- Initial label `{s^k, 0, 0}` at the source `I.source k`. -/
def initialLabel (k : K) : I.PathLabel k :=
  ⟨I.source k, TauCeti.SimplePath.nil (I.source k)⟩

lemma initialLabel_def (k : K) :
    I.initialLabel k = ⟨I.source k, TauCeti.SimplePath.nil (I.source k)⟩ := rfl

@[simp]
lemma initialLabel_vertex (k : K) : (I.initialLabel k).vertex = I.source k := rfl

@[simp]
lemma initialLabel_path_val (k : K) :
    (I.initialLabel k).path.1 = TauCeti.ArrowWalk.nil (I.source k) := rfl

/-- Extend a label `ℓ` along an outgoing arc `e : I.graph.AdjHom ℓ.vertex v` to an unvisited
vertex `v ∉ ℓ.path.1.vertices`. -/
def extendLabel {k : K} (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices) : I.PathLabel k :=
  ⟨v, ⟨ℓ.path.1.cons e, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    exact ((TauCeti.ArrowWalk.isPath_def _).mp ℓ.path.2).append (List.nodup_singleton v)
      (List.disjoint_singleton.mpr hv)⟩⟩

lemma extendLabel_def {k : K} (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices) :
    (I.extendLabel ℓ e hv).vertex = v ∧ (I.extendLabel ℓ e hv).path.1 = ℓ.path.1.cons e :=
  ⟨rfl, rfl⟩

@[simp]
lemma extendLabel_vertex {k : K} (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices) : (I.extendLabel ℓ e hv).vertex = v := rfl

@[simp]
lemma extendLabel_path_val {k : K} (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices) : (I.extendLabel ℓ e hv).path.1 = ℓ.path.1.cons e := rfl

/-- Embed a simple `s^k`–`t^k` path as a label at `I.sink k`. -/
def ofSimplePath (k : K) (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.PathLabel k :=
  ⟨I.sink k, p⟩

lemma ofSimplePath_def (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.ofSimplePath k p = ⟨I.sink k, p⟩ := rfl

@[simp]
lemma ofSimplePath_vertex (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    (I.ofSimplePath k p).vertex = I.sink k := rfl

@[simp]
lemma ofSimplePath_path (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    (I.ofSimplePath k p).path = p := rfl

/-- Extract the underlying simple `s^k`–`t^k` path from a label ending at `I.sink k`. -/
def toSimplePath {k : K} (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k) :
    TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k) :=
  ht ▸ ℓ.path

lemma toSimplePath_ofSimplePath (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.toSimplePath (I.ofSimplePath k p) rfl = p := rfl

lemma ofSimplePath_toSimplePath {k : K} (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k) :
    I.ofSimplePath k (I.toSimplePath ℓ ht) = ℓ := by
  cases ℓ with
  | mk v p =>
    dsimp only at ht
    subst ht
    rfl

/-- Additive arc cost `c` accumulated along a label `ℓ`. -/
def labelCost {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ : I.PathLabel k) : ℝ :=
  TauCeti.walkCost arcCost ℓ.path.1

lemma labelCost_def {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ : I.PathLabel k) :
    I.labelCost arcCost ℓ = TauCeti.walkCost arcCost ℓ.path.1 := rfl

@[simp]
lemma labelCost_initialLabel (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (k : K) :
    I.labelCost arcCost (I.initialLabel k) = 0 :=
  TauCeti.walkCost_nil arcCost (I.source k)

@[simp]
lemma labelCost_extendLabel {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v) (hv : v ∉ ℓ.path.1.vertices) :
    I.labelCost arcCost (I.extendLabel ℓ e hv) = I.labelCost arcCost ℓ + arcCost e :=
  TauCeti.walkCost_cons arcCost ℓ.path.1 e

@[simp]
lemma labelCost_ofSimplePath (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.labelCost arcCost (I.ofSimplePath k p) = TauCeti.walkCost arcCost p.1 := rfl

lemma labelCost_toSimplePath {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k) :
    TauCeti.walkCost arcCost (I.toSimplePath ℓ ht).1 = I.labelCost arcCost ℓ := by
  cases ℓ with
  | mk v p =>
    dsimp only at ht
    subst ht
    rfl

/-- Resource usage `w_m` of a label `ℓ` under metric `m` for commodity `k`. -/
def labelUsage (k : K) (ℓ : I.PathLabel k) (m : M) : ℝ :=
  TauCeti.walkCost (I.weight k m) ℓ.path.1

lemma labelUsage_def (k : K) (ℓ : I.PathLabel k) (m : M) :
    I.labelUsage k ℓ m = TauCeti.walkCost (I.weight k m) ℓ.path.1 := rfl

@[simp]
lemma labelUsage_initialLabel (k : K) (m : M) :
    I.labelUsage k (I.initialLabel k) m = 0 :=
  TauCeti.walkCost_nil (I.weight k m) (I.source k)

@[simp]
lemma labelUsage_extendLabel {k : K} (ℓ : I.PathLabel k) {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices) (m : M) :
    I.labelUsage k (I.extendLabel ℓ e hv) m = I.labelUsage k ℓ m + I.weight k m e :=
  TauCeti.walkCost_cons (I.weight k m) ℓ.path.1 e

@[simp]
lemma labelUsage_ofSimplePath (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) (m : M) :
    I.labelUsage k (I.ofSimplePath k p) m = TauCeti.walkCost (I.weight k m) p.1 := rfl

lemma labelUsage_toSimplePath {k : K} (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k) (m : M) :
    TauCeti.walkCost (I.weight k m) (I.toSimplePath ℓ ht).1 = I.labelUsage k ℓ m := by
  cases ℓ with
  | mk v p =>
    dsimp only at ht
    subst ht
    rfl

/-- Resource feasibility of a label `ℓ`: `w_m ≤ W^{km}` for every metric `m`. -/
def IsLabelFeasible {k : K} (ℓ : I.PathLabel k) : Prop :=
  ∀ m : M, I.labelUsage k ℓ m ≤ I.limit k m

lemma isLabelFeasible_def {k : K} (ℓ : I.PathLabel k) :
    I.IsLabelFeasible ℓ ↔ ∀ m : M, I.labelUsage k ℓ m ≤ I.limit k m :=
  Iff.rfl

@[simp]
lemma isLabelFeasible_ofSimplePath_iff (k : K)
    (p : TauCeti.SimplePath I.graph.AdjHom (I.source k) (I.sink k)) :
    I.IsLabelFeasible (I.ofSimplePath k p) ↔ I.IsPathFeasible k p := by
  rw [isLabelFeasible_def, I.isPathFeasible_def]
  simp [labelUsage_ofSimplePath]

lemma isPathFeasible_toSimplePath_iff {k : K} (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k) :
    I.IsPathFeasible k (I.toSimplePath ℓ ht) ↔ I.IsLabelFeasible ℓ := by
  rw [I.isPathFeasible_def, isLabelFeasible_def]
  refine forall_congr' fun m ↦ ?_
  rw [I.labelUsage_toSimplePath ℓ ht m]

lemma walkCost_nonneg_of_nonneg {c : TauCeti.Assignment I.graph.AdjHom ℝ} (hc : 0 ≤ c)
    {u v : V} (p : TauCeti.ArrowWalk I.graph.AdjHom u v) : 0 ≤ TauCeti.walkCost c p := by
  induction p with
  | nil => simp
  | cons p e ih => rw [TauCeti.walkCost_cons]; exact add_nonneg ih (hc _ _ e)

lemma nonneg_limit_of_nonempty_feasiblePath {k : K} (hw : ∀ m : M, 0 ≤ I.weight k m)
    (hne : Nonempty (I.FeasiblePath k)) : ∀ m : M, 0 ≤ I.limit k m := by
  obtain ⟨p⟩ := hne
  intro m
  exact (I.walkCost_nonneg_of_nonneg (hw m) p.1.1).trans (p.2 m)

/-- Lookahead metric feasibility check in `WithTop ℝ`: the shortest-path metric completion from
`ℓ.vertex` to `I.sink k` plus `I.labelUsage k ℓ m` does not exceed `I.limit k m`. -/
noncomputable def IsLookaheadFeasible {k : K} (ℓ : I.PathLabel k) : Prop :=
  ∀ m : M, TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) +
    (I.labelUsage k ℓ m : WithTop ℝ) ≤ (I.limit k m : WithTop ℝ)

lemma isLookaheadFeasible_def {k : K} (ℓ : I.PathLabel k) :
    I.IsLookaheadFeasible ℓ ↔
      ∀ m : M, TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) +
        (I.labelUsage k ℓ m : WithTop ℝ) ≤ (I.limit k m : WithTop ℝ) :=
  Iff.rfl

/-- Bridge to finite `TauCeti.shortestPathCost` whenever `I.sink k` is reachable from `ℓ.vertex`.
-/
lemma isLookaheadFeasible_iff_shortestPathCost [Finite V] {k : K}
    (hw : ∀ m : M, 0 ≤ I.weight k m) {ℓ : I.PathLabel k}
    (hreach : Nonempty (TauCeti.ArrowWalk I.graph.AdjHom ℓ.vertex (I.sink k))) :
    I.IsLookaheadFeasible ℓ ↔
      ∀ m : M, TauCeti.shortestPathCost (I.weight k m) ℓ.vertex (I.sink k) +
        I.labelUsage k ℓ m ≤ I.limit k m := by
  rw [isLookaheadFeasible_def]
  refine forall_congr' fun m ↦ ?_
  rw [← TauCeti.coe_shortestPathCost_of_nonempty (hw m) hreach, ← WithTop.coe_add,
    WithTop.coe_le_coe]

/-- Under nonnegative metric weights, lookahead feasibility implies label feasibility. -/
lemma isLookaheadFeasible_implies_isLabelFeasible [Finite V] {k : K}
    (hw : ∀ m : M, 0 ≤ I.weight k m) {ℓ : I.PathLabel k} (h : I.IsLookaheadFeasible ℓ) :
    I.IsLabelFeasible ℓ := fun m ↦ by
  have hsp : (0 : WithTop ℝ) ≤
      TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) :=
    TauCeti.shortestPathCompletion_nonneg (hw m) ℓ.vertex (I.sink k)
  have hle : (I.labelUsage k ℓ m : WithTop ℝ) ≤
      TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) +
        (I.labelUsage k ℓ m : WithTop ℝ) := by
    simpa only [zero_add] using add_le_add hsp (le_refl (I.labelUsage k ℓ m : WithTop ℝ))
  exact WithTop.coe_le_coe.mp (hle.trans (h m))

/-- At the sink vertex `I.sink k`, lookahead feasibility coincides with label feasibility. -/
lemma isLookaheadFeasible_self_iff {k : K} (hw : ∀ m : M, 0 ≤ I.weight k m)
    {ℓ : I.PathLabel k} (ht : ℓ.vertex = I.sink k) :
    I.IsLookaheadFeasible ℓ ↔ I.IsLabelFeasible ℓ := by
  rw [isLookaheadFeasible_def, isLabelFeasible_def]
  refine forall_congr' fun m ↦ ?_
  rw [ht, TauCeti.shortestPathCompletion_self (hw m) (I.sink k), zero_add, WithTop.coe_le_coe]

/-- **Lookahead completeness.** Any prefix label `ℓ` of a feasible `s^k`–`t^k` path
`ℓ.path.1.comp suf` satisfies `I.IsLookaheadFeasible ℓ` under nonnegative weights. -/
theorem isLookaheadFeasible_of_comp_isPathFeasible [Finite V] {k : K}
    (hw : ∀ m : M, 0 ≤ I.weight k m) {ℓ : I.PathLabel k}
    {suf : TauCeti.ArrowWalk I.graph.AdjHom ℓ.vertex (I.sink k)}
    (hp : (ℓ.path.1.comp suf).IsPath)
    (hfeas : I.IsPathFeasible k ⟨ℓ.path.1.comp suf, hp⟩) :
    I.IsLookaheadFeasible ℓ := fun m ↦ by
  have hsp : TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) ≤
      ((TauCeti.walkCost (I.weight k m) suf : ℝ) : WithTop ℝ) :=
    TauCeti.shortestPathCompletion_le_walkCost (hw m) suf
  have hsum : TauCeti.shortestPathCompletion (I.weight k m) ℓ.vertex (I.sink k) +
      (I.labelUsage k ℓ m : WithTop ℝ) ≤
      ((TauCeti.walkCost (I.weight k m) suf + I.labelUsage k ℓ m : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_add]
    exact add_le_add hsp (le_refl (I.labelUsage k ℓ m : WithTop ℝ))
  refine hsum.trans (WithTop.coe_le_coe.mpr ?_)
  rw [add_comm, labelUsage_def, ← TauCeti.walkCost_comp (I.weight k m) ℓ.path.1 suf]
  exact (I.isPathFeasible_def k _).mp hfeas m

/-- **Lookahead soundness.** If a prefix label `ℓ` fails `I.IsLookaheadFeasible`, no extension
`ℓ.path.1.comp suf` to `I.sink k` can be metric-feasible. -/
theorem not_isPathFeasible_comp_of_not_isLookaheadFeasible [Finite V] {k : K}
    (hw : ∀ m : M, 0 ≤ I.weight k m) {ℓ : I.PathLabel k} (hnot : ¬ I.IsLookaheadFeasible ℓ)
    (suf : TauCeti.ArrowWalk I.graph.AdjHom ℓ.vertex (I.sink k))
    (hp : (ℓ.path.1.comp suf).IsPath) :
    ¬ I.IsPathFeasible k ⟨ℓ.path.1.comp suf, hp⟩ :=
  fun hfeas ↦ hnot (I.isLookaheadFeasible_of_comp_isPathFeasible hw hp hfeas)

end PathLabels

section Algorithm1

variable {V K M : Type*} [Fintype V] [DecidableEq V] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- State of the path-enumeration labeling algorithm for commodity `k`: active node set `T`,
unmarked labels waiting for expansion, and marked (expanded) labels. -/
@[ext]
structure AllPathsState (k : K) where
  /-- Active nodes `T` with pending unmarked labels. -/
  activeNodes : Finset V
  /-- Unmarked labels generated so far. -/
  unmarked : Finset (I.PathLabel k)
  /-- Marked (already expanded) labels. -/
  marked : Finset (I.PathLabel k)

/-- Initial state of the path-enumeration labeling algorithm for commodity `k`: `T = {s^k}`, one
unmarked trivial label at `s^k`, and no marked labels. -/
def initialAllPathsState (k : K) : I.AllPathsState k where
  activeNodes := {I.source k}
  unmarked := {I.initialLabel k}
  marked := ∅

/-- Candidate feasible (and optionally lookahead-feasible) 1-arc extensions from a set of
unmarked labels `unmarkedAtU`. -/
noncomputable def allPathsCandidates (useLookahead : Bool) {k : K}
    (unmarkedAtU : Finset (I.PathLabel k)) : Finset (I.PathLabel k) := by
  classical
  exact unmarkedAtU.biUnion fun ℓ ↦
    (Finset.univ : Finset V).biUnion fun v ↦
      if h : I.graph.Adj ℓ.vertex v ∧ v ∉ ℓ.path.1.vertices then
        if I.IsLabelFeasible (I.extendLabel ℓ ⟨h.1⟩ h.2) ∧
            (useLookahead = true → I.IsLookaheadFeasible (I.extendLabel ℓ ⟨h.1⟩ h.2)) then
          {I.extendLabel ℓ ⟨h.1⟩ h.2}
        else ∅
      else ∅

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- Membership characterization for candidate 1-arc label extensions. -/
lemma mem_allPathsCandidates_iff [Fintype V] [DecidableRel I.graph.Adj]
    (useLookahead : Bool) {k : K} (unmarkedAtU : Finset (I.PathLabel k)) (ℓ' : I.PathLabel k) :
    ℓ' ∈ I.allPathsCandidates useLookahead unmarkedAtU ↔
      ∃ ℓ ∈ unmarkedAtU, ∃ (v : V) (e : I.graph.AdjHom ℓ.vertex v)
        (hv : v ∉ ℓ.path.1.vertices),
        ℓ' = I.extendLabel ℓ e hv ∧ I.IsLabelFeasible ℓ' ∧
          (useLookahead = true → I.IsLookaheadFeasible ℓ') := by
  classical
  dsimp only [allPathsCandidates]
  constructor
  · intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨ℓ, hℓ, hmem2⟩
    rcases Finset.mem_biUnion.mp hmem2 with ⟨v, _, hcond⟩
    split_ifs at hcond with hadj hfeas
    · rw [Finset.mem_singleton] at hcond
      subst hcond
      exact ⟨ℓ, hℓ, v, ⟨hadj.1⟩, hadj.2, rfl, hfeas⟩
    · simp at hcond
    · simp at hcond
  · rintro ⟨ℓ, hℓ, v, ⟨hadj⟩, hv, rfl, hfeas⟩
    refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩⟩
    split_ifs with h1
    · exact Finset.mem_singleton.mpr rfl
    · exact False.elim (h1 ⟨hadj, hv⟩)

/-- Single outer-loop expansion of node `u` in the path-enumeration labeling algorithm,
parameterized by `useLookahead : Bool` to toggle shortest-path lookahead pruning. -/
noncomputable def expandAllPathsStep (useLookahead : Bool) {k : K} (u : V)
    (s : I.AllPathsState k) : I.AllPathsState k := by
  classical
  let unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  let marked' := s.marked ∪ unmarkedAtU
  let generated := I.allPathsCandidates useLookahead unmarkedAtU \ marked'
  exact {
    activeNodes :=
      (s.activeNodes.erase u) ∪ (generated.image PathLabel.vertex).filter (· ≠ I.sink k)
    unmarked := (s.unmarked \ unmarkedAtU) ∪ generated
    marked := marked'
  }

/-- Finite-step reachability under nondeterministic node choices `u ∈ s.activeNodes` in the
path-enumeration labeling algorithm. -/
inductive AllPathsReachable (useLookahead : Bool) {k : K} :
    I.AllPathsState k → I.AllPathsState k → Prop
  | refl (s : I.AllPathsState k) : AllPathsReachable useLookahead s s
  | step {s₁ s₂ s₃ : I.AllPathsState k} {u : V} (hu : u ∈ s₁.activeNodes)
      (hstep : s₂ = I.expandAllPathsStep useLookahead u s₁)
      (hrest : AllPathsReachable useLookahead s₂ s₃) :
      AllPathsReachable useLookahead s₁ s₃

/-- Invariant maintained by the path-enumeration labeling algorithm across all node selections
`u ∈ s.activeNodes`. -/
structure AllPathsInv (useLookahead : Bool) {k : K} (s : I.AllPathsState k) : Prop where
  /-- Marked and unmarked label sets remain disjoint. -/
  disjoint : Disjoint s.marked s.unmarked
  /-- Every node in `T` owns at least one unmarked label. -/
  active_nonempty : ∀ v ∈ s.activeNodes, ∃ ℓ ∈ s.unmarked, ℓ.vertex = v
  /-- Every unmarked label not at `t^k` sits at an active node in `T`. -/
  unmarked_ne_sink : ∀ ℓ ∈ s.unmarked, ℓ.vertex ≠ I.sink k → ℓ.vertex ∈ s.activeNodes
  /-- The initial label `{s^k, 0, 0}` always remains recorded. -/
  initial_mem : I.initialLabel k ∈ s.marked ∪ s.unmarked
  /-- Every generated label (other than the initial label) passes feasibility and lookahead. -/
  sound : ∀ ℓ ∈ s.marked ∪ s.unmarked,
    ℓ = I.initialLabel k ∨
      (I.IsLabelFeasible ℓ ∧ (useLookahead = true → I.IsLookaheadFeasible ℓ))
  /-- Every marked label has all its valid feasible (and lookahead-feasible) 1-arc extensions
  recorded in `marked ∪ unmarked`. -/
  marked_closed : ∀ ℓ ∈ s.marked, ∀ {v : V} (e : I.graph.AdjHom ℓ.vertex v)
    (hv : v ∉ ℓ.path.1.vertices),
    I.IsLabelFeasible (I.extendLabel ℓ e hv) →
    (useLookahead = true → I.IsLookaheadFeasible (I.extendLabel ℓ e hv)) →
    I.extendLabel ℓ e hv ∈ s.marked ∪ s.unmarked

omit [Fintype V] [DecidableRel I.graph.Adj] in
private lemma allPathsInv_initial (useLookahead : Bool) (k : K) :
    I.AllPathsInv useLookahead (I.initialAllPathsState k) where
  disjoint := by simp [initialAllPathsState]
  active_nonempty v hv := by
    simp only [initialAllPathsState, Finset.mem_singleton] at hv
    exact ⟨I.initialLabel k, by simp [initialAllPathsState], hv.symm⟩
  unmarked_ne_sink ℓ hℓ _ := by
    simp only [initialAllPathsState, Finset.mem_singleton] at hℓ
    simp [initialAllPathsState, hℓ]
  initial_mem := by simp [initialAllPathsState]
  sound ℓ hℓ := by
    simp only [initialAllPathsState, Finset.empty_union, Finset.mem_singleton] at hℓ
    exact Or.inl hℓ
  marked_closed ℓ hℓ := by simp [initialAllPathsState] at hℓ

private lemma mem_expandAllPathsStep_union_iff (useLookahead : Bool) {k : K} (u : V)
    (s : I.AllPathsState k) :
    let s' := I.expandAllPathsStep useLookahead u s
    (s.marked ∪ s.unmarked ⊆ s'.marked ∪ s'.unmarked) ∧
    (∀ ℓ ∈ s.unmarked, ℓ.vertex = u →
      ∀ {v : V} (e : I.graph.AdjHom ℓ.vertex v) (hv : v ∉ ℓ.path.1.vertices),
      I.IsLabelFeasible (I.extendLabel ℓ e hv) →
      (useLookahead = true → I.IsLookaheadFeasible (I.extendLabel ℓ e hv)) →
      I.extendLabel ℓ e hv ∈ s'.marked ∪ s'.unmarked) := by
  classical
  dsimp only [expandAllPathsStep]
  set unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  set marked' := s.marked ∪ unmarkedAtU
  set generated := I.allPathsCandidates useLookahead unmarkedAtU \ marked'
  constructor
  · intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with hm | hu
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
    · by_cases huv : ℓ.vertex = u
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, huv⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hu, fun hm ↦ huv (Finset.mem_filter.mp hm).2⟩))
  · intro ℓ hℓ huv v e hv hf hl
    have hcand : I.extendLabel ℓ e hv ∈ I.allPathsCandidates useLookahead unmarkedAtU :=
      (I.mem_allPathsCandidates_iff useLookahead unmarkedAtU _).mpr
        ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, huv⟩, v, e, hv, rfl, hf, hl⟩
    by_cases hm : I.extendLabel ℓ e hv ∈ marked'
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcand, hm⟩))

lemma allPathsInv_expandAllPathsStep {useLookahead : Bool} {k : K} {u : V}
    {s : I.AllPathsState k} (hs : I.AllPathsInv useLookahead s) :
    I.AllPathsInv useLookahead (I.expandAllPathsStep useLookahead u s) := by
  classical
  have haux := I.mem_expandAllPathsStep_union_iff useLookahead u s
  dsimp only [expandAllPathsStep]
  set unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  set marked' := s.marked ∪ unmarkedAtU
  set generated := I.allPathsCandidates useLookahead unmarkedAtU \ marked'
  refine ⟨?_, ?_, ?_, haux.1 hs.initial_mem, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun ℓ hℓm hℓu ↦ ?_
    rcases Finset.mem_union.mp hℓu with hrem | hgen
    · obtain ⟨hsu, hnot⟩ := Finset.mem_sdiff.mp hrem
      rcases Finset.mem_union.mp hℓm with hm | hu
      · exact Finset.disjoint_left.mp hs.disjoint hm hsu
      · exact hnot hu
    · exact (Finset.mem_sdiff.mp hgen).2 hℓm
  · intro v hv
    rcases Finset.mem_union.mp hv with her | himg
    · obtain ⟨hne, hact⟩ := Finset.mem_erase.mp her
      obtain ⟨ℓ, hℓu, hℓv⟩ := hs.active_nonempty v hact
      refine ⟨ℓ, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hℓu, fun hm ↦ ?_⟩), hℓv⟩
      exact hne (hℓv.symm.trans (Finset.mem_filter.mp hm).2)
    · obtain ⟨ℓ', hℓ'g, hℓ'v⟩ := Finset.mem_image.mp (Finset.mem_filter.mp himg).1
      exact ⟨ℓ', Finset.mem_union_right _ hℓ'g, hℓ'v⟩
  · intro ℓ hℓ hne
    rcases Finset.mem_union.mp hℓ with hrem | hgen
    · obtain ⟨hsu, hnot⟩ := Finset.mem_sdiff.mp hrem
      have hvu : ℓ.vertex ≠ u := fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hsu, heq⟩)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvu, hs.unmarked_ne_sink ℓ hsu hne⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hne⟩)
      exact Finset.mem_image.mpr ⟨ℓ, hgen, rfl⟩
  · intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with hm | hu
    · rcases Finset.mem_union.mp hm with hsm | hsu
      · exact hs.sound ℓ (Finset.mem_union_left _ hsm)
      · exact hs.sound ℓ (Finset.mem_union_right _ (Finset.mem_filter.mp hsu).1)
    · rcases Finset.mem_union.mp hu with hrem | hgen
      · exact hs.sound ℓ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hrem).1)
      · obtain ⟨_, _, _, _, _, rfl, hfeas⟩ :=
          (I.mem_allPathsCandidates_iff useLookahead unmarkedAtU ℓ).mp
            (Finset.mem_sdiff.mp hgen).1
        exact Or.inr hfeas
  · intro ℓ hℓ v e hv hfeas hl
    rcases Finset.mem_union.mp hℓ with hsm | hsu
    · exact haux.1 (hs.marked_closed ℓ hsm e hv hfeas hl)
    · obtain ⟨hℓu, huv⟩ := Finset.mem_filter.mp hsu
      exact haux.2 ℓ hℓu huv e hv hfeas hl

lemma allPathsReachable_preserves_inv {useLookahead : Bool} {k : K}
    {s₁ s₂ : I.AllPathsState k} (hr : I.AllPathsReachable useLookahead s₁ s₂)
    (hs₁ : I.AllPathsInv useLookahead s₁) : I.AllPathsInv useLookahead s₂ := by
  induction hr with
  | refl => exact hs₁
  | step _ hstep _ ih => subst hstep; exact ih (I.allPathsInv_expandAllPathsStep hs₁)

/-- Strict decrease of `(I.allPathLabels k \ s.marked).card` on every active-node expansion step. -/
theorem card_marked_lt_expandAllPathsStep (useLookahead : Bool) {k : K} {u : V}
    {s : I.AllPathsState k} (hs : I.AllPathsInv useLookahead s) (hu : u ∈ s.activeNodes) :
    (I.allPathLabels k \ (I.expandAllPathsStep useLookahead u s).marked).card <
      (I.allPathLabels k \ s.marked).card := by
  classical
  obtain ⟨ℓ₀, hℓ₀u, hℓ₀v⟩ := hs.active_nonempty u hu
  have hsub : s.marked ⊆ (I.expandAllPathsStep useLookahead u s).marked := by
    dsimp [expandAllPathsStep]
    exact Finset.subset_union_left
  have hmem : ℓ₀ ∈ (I.expandAllPathsStep useLookahead u s).marked := by
    dsimp [expandAllPathsStep]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ₀u, hℓ₀v⟩)
  have hnot : ℓ₀ ∉ s.marked := fun hm ↦ Finset.disjoint_left.mp hs.disjoint hm hℓ₀u
  have hssub : I.allPathLabels k \ (I.expandAllPathsStep useLookahead u s).marked ⊂
      I.allPathLabels k \ s.marked := by
    rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Subset.rfl hsub)]
    exact ⟨ℓ₀, Finset.mem_sdiff.mpr ⟨I.mem_allPathLabels k ℓ₀, hnot⟩,
      fun h ↦ (Finset.mem_sdiff.mp h).2 hmem⟩
  exact Finset.card_lt_card hssub

/-- **Termination of path-enumeration labeling.** Starting from `initialAllPathsState`, any
nondeterministic selection sequence reaches a terminal state `sTerm` with `sTerm.activeNodes = ∅`
in finitely many steps. -/
theorem exists_terminal_allPathsState (useLookahead : Bool) (k : K) :
    ∃ sTerm : I.AllPathsState k,
      I.AllPathsReachable useLookahead (I.initialAllPathsState k) sTerm ∧
      sTerm.activeNodes = ∅ ∧
      I.AllPathsInv useLookahead sTerm := by
  have hgen : ∀ n (s : I.AllPathsState k), (I.allPathLabels k \ s.marked).card = n →
      I.AllPathsInv useLookahead s →
      ∃ sTerm : I.AllPathsState k,
        I.AllPathsReachable useLookahead s sTerm ∧ sTerm.activeNodes = ∅ ∧
        I.AllPathsInv useLookahead sTerm := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hn hs
      by_cases hemp : s.activeNodes = ∅
      · exact ⟨s, AllPathsReachable.refl s, hemp, hs⟩
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hlt : (I.allPathLabels k \ (I.expandAllPathsStep useLookahead u s).marked).card < n :=
          hn ▸ I.card_marked_lt_expandAllPathsStep useLookahead hs hu
        obtain ⟨sTerm, hr, hterm, hinv⟩ := ih _ hlt (I.expandAllPathsStep useLookahead u s) rfl
          (I.allPathsInv_expandAllPathsStep hs)
        exact ⟨sTerm, AllPathsReachable.step hu rfl hr, hterm, hinv⟩
  exact hgen _ (I.initialAllPathsState k) rfl (I.allPathsInv_initial useLookahead k)

private lemma walk_comp_cons_eq_comp {V : Type*} {Q : V → V → Type*} {s u v t : V}
    (p : TauCeti.ArrowWalk Q s u) (e : Q u v) (suf : TauCeti.ArrowWalk Q v t) :
    (p.comp ((TauCeti.ArrowWalk.nil u).cons e)).comp suf =
      p.comp (((TauCeti.ArrowWalk.nil u).cons e).comp suf) := by
  induction suf with
  | nil => rfl
  | cons suf' e' ih =>
    change ((p.comp ((TauCeti.ArrowWalk.nil u).cons e)).comp suf').cons e' =
      (p.comp (((TauCeti.ArrowWalk.nil u).cons e).comp suf')).cons e'
    rw [ih]

private lemma eq_nil_of_comp_isPath {V : Type*} {Q : V → V → Type*} {s v : V}
    {p : TauCeti.ArrowWalk Q s v} {suf : TauCeti.ArrowWalk Q v v}
    (hp : (p.comp suf).IsPath) : suf = TauCeti.ArrowWalk.nil v :=
  congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨suf, hp.of_comp_right⟩)

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- **Soundness of path-enumeration labeling.** Every label generated at `I.sink k` in a state
satisfying `AllPathsInv` is feasible under `I.source k ≠ I.sink k ∨ ∀ m, 0 ≤ I.limit k m`. -/
theorem allPaths_sound (useLookahead : Bool) {k : K}
    (hsound : I.source k ≠ I.sink k ∨ ∀ m : M, 0 ≤ I.limit k m)
    {s : I.AllPathsState k} (hinv : I.AllPathsInv useLookahead s) :
    ∀ ℓ ∈ (s.marked ∪ s.unmarked).filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      I.IsLabelFeasible ℓ := by
  intro ℓ hℓ
  obtain ⟨hmem, hvt⟩ := Finset.mem_filter.mp hℓ
  rcases hinv.sound ℓ hmem with rfl | hfeas
  · rcases hsound with hne | hlim
    · exact absurd hvt hne
    · intro m; simpa using hlim m
  · exact hfeas.1

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- **Completeness of path-enumeration labeling (both standard and lookahead variants).** Upon
termination (`s.activeNodes = ∅`), under nonnegative weights, every feasible `s^k`–`t^k` path
belongs to `s.marked ∪ s.unmarked`. -/
theorem allPaths_complete [Finite V] (useLookahead : Bool) {k : K} (hw : ∀ m : M, 0 ≤ I.weight k m)
    {s : I.AllPathsState k} (hinv : I.AllPathsInv useLookahead s) (hterm : s.activeNodes = ∅) :
    ∀ p : I.FeasiblePath k, I.ofSimplePath k p.1 ∈ s.marked ∪ s.unmarked := by
  intro p
  have hprefix : ∀ {v : V} (q : TauCeti.ArrowWalk I.graph.AdjHom (I.source k) v)
      (hq : q.IsPath) (suf : TauCeti.ArrowWalk I.graph.AdjHom v (I.sink k)),
      p.1.1 = q.comp suf → (⟨v, ⟨q, hq⟩⟩ : I.PathLabel k) ∈ s.marked ∪ s.unmarked := by
    intro v q hq suf heq
    induction q with
    | nil => exact hinv.initial_mem
    | @cons u v q₀ e ih =>
      change TauCeti.ArrowWalk I.graph.AdjHom (I.source k) u at q₀
      change I.graph.AdjHom u v at e
      have hcomp : p.1.1 = q₀.comp (((TauCeti.ArrowWalk.nil u).cons e).comp suf) := by
        rw [heq]; exact walk_comp_cons_eq_comp q₀ e suf
      have hq₀ : q₀.IsPath := hq.of_cons
      have hmem_q₀ : (⟨u, ⟨q₀, hq₀⟩⟩ : I.PathLabel k) ∈ s.marked ∪ s.unmarked :=
        ih hq₀ (((TauCeti.ArrowWalk.nil u).cons e).comp suf) hcomp
      have hne_sink : u ≠ I.sink k := by
        rintro rfl
        have hpcomp :
            (q₀.comp (((TauCeti.ArrowWalk.nil (I.sink k)).cons e).comp suf)).IsPath :=
          hcomp ▸ p.1.2
        have hnil := eq_nil_of_comp_isPath hpcomp
        have hlen := congrArg TauCeti.ArrowWalk.length hnil
        simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_comp,
          Quiver.Path.length_cons, Quiver.Path.length_nil] at hlen
        omega
      have hmarked_q₀ : (⟨u, ⟨q₀, hq₀⟩⟩ : I.PathLabel k) ∈ s.marked := by
        rcases Finset.mem_union.mp hmem_q₀ with hm | hu
        · exact hm
        · exfalso
          have hact := hinv.unmarked_ne_sink _ hu hne_sink
          rw [hterm] at hact
          simp at hact
      have hv_not : v ∉ q₀.vertices := hq.target_notMem_vertices_of_cons
      let ℓ₀ : I.PathLabel k := ⟨u, ⟨q₀, hq₀⟩⟩
      let ℓ₁ : I.PathLabel k := I.extendLabel ℓ₀ e hv_not
      have hℓ₁_eq : ℓ₁ = ⟨v, ⟨q₀.cons e, hq⟩⟩ := rfl
      have hcomp₁ : ℓ₁.path.1.comp suf = p.1.1 := by
        change (q₀.cons e).comp suf = p.1.1
        exact heq.symm
      have hp_comp : (ℓ₁.path.1.comp suf).IsPath := hcomp₁ ▸ p.1.2
      have hfeas_comp : I.IsPathFeasible k ⟨ℓ₁.path.1.comp suf, hp_comp⟩ := fun m ↦ by
        change TauCeti.walkCost (I.weight k m) (ℓ₁.path.1.comp suf) ≤ I.limit k m
        rw [hcomp₁]
        exact p.2 m
      have hl₁ : I.IsLookaheadFeasible ℓ₁ :=
        I.isLookaheadFeasible_of_comp_isPathFeasible hw hp_comp hfeas_comp
      have hf₁ : I.IsLabelFeasible ℓ₁ := I.isLookaheadFeasible_implies_isLabelFeasible hw hl₁
      rw [← hℓ₁_eq]
      exact hinv.marked_closed ℓ₀ hmarked_q₀ e hv_not hf₁ (fun _ ↦ hl₁)
  have hid : (⟨I.sink k, p.1⟩ : I.PathLabel k) = I.ofSimplePath k p.1 := rfl
  rw [← hid]
  exact hprefix p.1.1 p.1.2 (TauCeti.ArrowWalk.nil (I.sink k)) rfl

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- **Soundness and completeness of path-enumeration labeling (both standard and lookahead
variants).** Upon termination (`s.activeNodes = ∅`), under nonnegative weights and either
`s^k ≠ t^k` or `0 ≤ W^k` (in particular whenever `Nonempty (I.FeasiblePath k)`), the generated
target labels at `I.sink k` stand in exact bijection (`≃`) with `I.FeasiblePath k`. -/
noncomputable def allPaths_sound_and_complete [Finite V] (useLookahead : Bool) {k : K}
    (hw : ∀ m : M, 0 ≤ I.weight k m)
    (hsound : I.source k ≠ I.sink k ∨ ∀ m : M, 0 ≤ I.limit k m)
    {s : I.AllPathsState k} (hinv : I.AllPathsInv useLookahead s)
    (hterm : s.activeNodes = ∅) :
    {ℓ : I.PathLabel k // ℓ ∈ (s.marked ∪ s.unmarked).filter (fun ℓ ↦ ℓ.vertex = I.sink k)} ≃
      I.FeasiblePath k where
  toFun x :=
    let ht := (Finset.mem_filter.mp x.2).2
    ⟨I.toSimplePath x.1 ht,
      (I.isPathFeasible_toSimplePath_iff x.1 ht).mpr
        (I.allPaths_sound useLookahead hsound hinv x.1 x.2)⟩
  invFun p :=
    ⟨I.ofSimplePath k p.1,
      Finset.mem_filter.mpr ⟨I.allPaths_complete useLookahead hw hinv hterm p, rfl⟩⟩
  left_inv x := by
    ext1
    exact I.ofSimplePath_toSimplePath x.1 (Finset.mem_filter.mp x.2).2
  right_inv p := by
    ext1
    exact I.toSimplePath_ofSimplePath k p.1

omit [Fintype V] [DecidableRel I.graph.Adj] in
/-- Exact bijection between terminal sink labels of the path-enumeration labeling algorithm and
`I.feasiblePaths k` when `I.feasiblePaths k` is nonempty and weights are nonnegative. -/
noncomputable def allPaths_sound_and_complete_feasiblePaths [Finite V] (useLookahead : Bool)
    {k : K} (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : Nonempty (I.FeasiblePath k))
    {s : I.AllPathsState k} (hinv : I.AllPathsInv useLookahead s) (hterm : s.activeNodes = ∅) :
    {ℓ : I.PathLabel k // ℓ ∈ (s.marked ∪ s.unmarked).filter (fun ℓ ↦ ℓ.vertex = I.sink k)} ≃
      ↥(I.feasiblePaths k) :=
  (I.allPaths_sound_and_complete useLookahead hw
      (Or.inr (I.nonneg_limit_of_nonempty_feasiblePath hw hne)) hinv hterm).trans
    { toFun := fun p ↦ ⟨p, I.mem_feasiblePaths k p⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Algorithm1

section Dominance

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Non-strict dominance between two labels at the same commodity `k`: `ℓ₁` dominates `ℓ₂` if its
cost and every metric usage are at most those of `ℓ₂`. -/
def DominatesNonStrict {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ₁ ℓ₂ : I.PathLabel k) : Prop :=
  I.labelCost arcCost ℓ₁ ≤ I.labelCost arcCost ℓ₂ ∧
    ∀ m : M, I.labelUsage k ℓ₁ m ≤ I.labelUsage k ℓ₂ m

lemma dominatesNonStrict_def {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ₁ ℓ₂ : I.PathLabel k) :
    I.DominatesNonStrict arcCost ℓ₁ ℓ₂ ↔
      I.labelCost arcCost ℓ₁ ≤ I.labelCost arcCost ℓ₂ ∧
        ∀ m : M, I.labelUsage k ℓ₁ m ≤ I.labelUsage k ℓ₂ m :=
  Iff.rfl

lemma dominatesNonStrict_refl {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ : I.PathLabel k) : I.DominatesNonStrict arcCost ℓ ℓ :=
  ⟨le_rfl, fun _ ↦ le_rfl⟩

lemma dominatesNonStrict_trans {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    {ℓ₁ ℓ₂ ℓ₃ : I.PathLabel k} (h₁₂ : I.DominatesNonStrict arcCost ℓ₁ ℓ₂)
    (h₂₃ : I.DominatesNonStrict arcCost ℓ₂ ℓ₃) : I.DominatesNonStrict arcCost ℓ₁ ℓ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun m ↦ (h₁₂.2 m).trans (h₂₃.2 m)⟩

/-- Strict dominance between two labels: `ℓ₁` non-strictly dominates `ℓ₂` and `ℓ₂` does not
non-strictly dominate `ℓ₁`. -/
def DominatesStrict {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ₁ ℓ₂ : I.PathLabel k) : Prop :=
  I.DominatesNonStrict arcCost ℓ₁ ℓ₂ ∧ ¬ I.DominatesNonStrict arcCost ℓ₂ ℓ₁

lemma dominatesStrict_def {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    (ℓ₁ ℓ₂ : I.PathLabel k) :
    I.DominatesStrict arcCost ℓ₁ ℓ₂ ↔
      I.DominatesNonStrict arcCost ℓ₁ ℓ₂ ∧ ¬ I.DominatesNonStrict arcCost ℓ₂ ℓ₁ :=
  Iff.rfl

lemma dominatesStrict_iff_exists_lt {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
    {ℓ₁ ℓ₂ : I.PathLabel k} :
    I.DominatesStrict arcCost ℓ₁ ℓ₂ ↔
      I.DominatesNonStrict arcCost ℓ₁ ℓ₂ ∧
        (I.labelCost arcCost ℓ₁ < I.labelCost arcCost ℓ₂ ∨
          ∃ m : M, I.labelUsage k ℓ₁ m < I.labelUsage k ℓ₂ m) := by
  rw [dominatesStrict_def, dominatesNonStrict_def, dominatesNonStrict_def]
  constructor
  · rintro ⟨h12, hnot⟩
    refine ⟨h12, ?_⟩
    by_contra hle
    push Not at hle
    exact hnot ⟨hle.1, hle.2⟩
  · rintro ⟨h12, hlt | ⟨m, hm⟩⟩
    · exact ⟨h12, fun h21 ↦ hlt.not_ge h21.1⟩
    · exact ⟨h12, fun h21 ↦ hm.not_ge (h21.2 m)⟩

end Dominance

section LiteralAlgorithm2

variable {V K M : Type*} [DecidableEq V] (I : NDSRInstance V K M)

/-- Single-label insertion under symmetric non-strict dominance: non-strict dominance is tested
independently in both directions (`markNew` and `domOld`) without `else if` precedence, and
`excludeSelf` controls whether `ℓ'' ≠ ℓ'` is enforced. -/
noncomputable def literalBestInsertLabel (excludeSelf : Bool) {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ' : I.PathLabel k)
    (s : I.AllPathsState k) : I.AllPathsState k := by
  classical
  let existingAtV := s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)
  let pool := if excludeSelf then existingAtV.erase ℓ' else insert ℓ' existingAtV
  let markNew := ∃ ℓ'' ∈ pool, I.DominatesNonStrict arcCost ℓ'' ℓ'
  let domOld := existingAtV.filter fun ℓ'' ↦
    (excludeSelf = false ∨ ℓ'' ≠ ℓ') ∧ I.DominatesNonStrict arcCost ℓ' ℓ''
  exact {
    activeNodes :=
      if ℓ'.vertex ≠ I.sink k ∧ ¬ markNew then insert ℓ'.vertex s.activeNodes else s.activeNodes
    unmarked := if markNew then s.unmarked \ domOld else insert ℓ' (s.unmarked \ domOld)
    marked := if markNew then insert ℓ' (s.marked ∪ domOld) else s.marked ∪ domOld
  }

lemma literalBestInsertLabel_def (excludeSelf : Bool) {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ' : I.PathLabel k)
    (s : I.AllPathsState k) :
    I.literalBestInsertLabel excludeSelf arcCost ℓ' s = (by
      classical
      let existingAtV := s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)
      let pool := if excludeSelf then existingAtV.erase ℓ' else insert ℓ' existingAtV
      let markNew := ∃ ℓ'' ∈ pool, I.DominatesNonStrict arcCost ℓ'' ℓ'
      let domOld := existingAtV.filter fun ℓ'' ↦
        (excludeSelf = false ∨ ℓ'' ≠ ℓ') ∧ I.DominatesNonStrict arcCost ℓ' ℓ''
      exact {
        activeNodes :=
          if ℓ'.vertex ≠ I.sink k ∧ ¬ markNew then insert ℓ'.vertex s.activeNodes
          else s.activeNodes
        unmarked := if markNew then s.unmarked \ domOld else insert ℓ' (s.unmarked \ domOld)
        marked := if markNew then insert ℓ' (s.marked ∪ domOld) else s.marked ∪ domOld
      }) := rfl

/-- Node-expansion step under symmetric non-strict dominance insertion. -/
noncomputable def literalBestExpandStep [Fintype V] [DecidableRel I.graph.Adj]
    (excludeSelf : Bool) {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (u : V)
    (s : I.AllPathsState k) : I.AllPathsState k := by
  classical
  let unmarkedAtU := s.unmarked.filter (fun ℓ ↦ ℓ.vertex = u)
  let s₁ : I.AllPathsState k :=
    { activeNodes := s.activeNodes.erase u
      unmarked := s.unmarked \ unmarkedAtU
      marked := s.marked ∪ unmarkedAtU }
  let candidates := I.allPathsCandidates false unmarkedAtU
  exact candidates.toList.foldl (fun st ℓ' ↦ I.literalBestInsertLabel excludeSelf arcCost ℓ' st) s₁

/-- Reachability under arbitrary `u ∈ s₁.activeNodes` picks for symmetric non-strict dominance
labeling. -/
inductive LiteralBestReachable [Fintype V] [DecidableRel I.graph.Adj] (excludeSelf : Bool)
    {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) :
    I.AllPathsState k → I.AllPathsState k → Prop
  | refl (s : I.AllPathsState k) : LiteralBestReachable excludeSelf arcCost s s
  | step {s₁ s₂ s₃ : I.AllPathsState k} {u : V} (hu : u ∈ s₁.activeNodes)
      (hstep : s₂ = I.literalBestExpandStep excludeSelf arcCost u s₁)
      (hrest : LiteralBestReachable excludeSelf arcCost s₂ s₃) :
      LiteralBestReachable excludeSelf arcCost s₁ s₃

omit [DecidableEq V] in
/-- When self-exclusion is omitted (`excludeSelf = false`), every generated label `ℓ'` dominates
itself reflexively and is immediately marked. -/
theorem literalBestInsertLabel_self_marked {k : K} [DecidableEq V]
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ' : I.PathLabel k)
    (s : I.AllPathsState k) :
    ℓ' ∈ (I.literalBestInsertLabel false arcCost ℓ' s).marked ∧
      ℓ' ∉ (I.literalBestInsertLabel false arcCost ℓ' s).unmarked := by
  classical
  dsimp only [literalBestInsertLabel]
  have hmark : ∃ ℓ'' ∈ insert ℓ' (s.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ'.vertex)),
      I.DominatesNonStrict arcCost ℓ'' ℓ' :=
    ⟨ℓ', Finset.mem_insert_self _ _, I.dominatesNonStrict_refl arcCost ℓ'⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hmark]
  refine ⟨Finset.mem_insert_self _ _, fun h ↦ ?_⟩
  obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp h
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, rfl⟩,
    Or.inl trivial, I.dominatesNonStrict_refl arcCost ℓ'⟩)

end LiteralAlgorithm2

end NDSRInstance

section Erratum2Counterexample

private lemma foldl_perm_eq {α σ : Type*} (f : σ → α → σ) {s : Finset α}
    (hcomm : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ st : σ, f (f st a) b = f (f st b) a)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (hsub : ∀ a ∈ l₁, a ∈ s) (st : σ) :
    l₁.foldl f st = l₂.foldl f st := by
  induction hperm generalizing st with
  | nil => rfl
  | @cons x l₁ l₂ _ ih =>
    simp only [List.foldl_cons]
    exact ih (fun a ha ↦ hsub a (List.mem_cons_of_mem x ha)) (f st x)
  | @swap x y l =>
    simp only [List.foldl_cons]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [hcomm y (hsub y (List.mem_cons_self)) x
        (hsub x (List.mem_cons_of_mem y (List.mem_cons_self))) (Ne.symm hxy) st]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    have hsub₂ : ∀ a ∈ l₂, a ∈ s := fun a ha ↦ hsub a (h₁₂.mem_iff.mpr ha)
    exact (ih₁ hsub st).trans (ih₂ hsub₂ st)

private lemma filter_vertex_literalBestInsertLabel_ne {V K M : Type*} [DecidableEq V]
    (I : NDSRInstance V K M) (excludeSelf : Bool) {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) {ℓ₁ : I.PathLabel k} {w : V}
    (hw : ℓ₁.vertex ≠ w) (st : I.AllPathsState k) :
    (I.literalBestInsertLabel excludeSelf arcCost ℓ₁ st).unmarked.filter (·.vertex = w) =
      st.unmarked.filter (·.vertex = w) := by
  classical
  dsimp only [NDSRInstance.literalBestInsertLabel]
  ext ℓ
  simp only [Finset.mem_filter]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter] <;>
    constructor <;> intro h <;>
    first
    | exact ⟨h.1.1, h.2⟩
    | exact ⟨⟨h.1, fun hdom ↦ hw (hdom.1.2.symm.trans h.2)⟩, h.2⟩
    | (rcases h.1 with rfl | hs; exact absurd h.2 hw; exact ⟨hs.1, h.2⟩)
    | exact ⟨Or.inr ⟨h.1, fun hdom ↦ hw (hdom.1.2.symm.trans h.2)⟩, h.2⟩

private lemma literalBestInsertLabel_comm {V K M : Type*} [DecidableEq V]
    (I : NDSRInstance V K M) (excludeSelf : Bool) {k : K}
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) {ℓ₁ ℓ₂ : I.PathLabel k}
    (hv : ℓ₁.vertex ≠ ℓ₂.vertex) (st : I.AllPathsState k) :
    I.literalBestInsertLabel excludeSelf arcCost ℓ₂
        (I.literalBestInsertLabel excludeSelf arcCost ℓ₁ st) =
      I.literalBestInsertLabel excludeSelf arcCost ℓ₁
        (I.literalBestInsertLabel excludeSelf arcCost ℓ₂ st) := by
  classical
  have h12 := filter_vertex_literalBestInsertLabel_ne I excludeSelf arcCost hv st
  have h21 := filter_vertex_literalBestInsertLabel_ne I excludeSelf arcCost hv.symm st
  rw [NDSRInstance.literalBestInsertLabel_def
      (s := I.literalBestInsertLabel excludeSelf arcCost ℓ₁ st),
    NDSRInstance.literalBestInsertLabel_def
      (s := I.literalBestInsertLabel excludeSelf arcCost ℓ₂ st)]
  dsimp only
  rw [h12, h21]
  rw [NDSRInstance.literalBestInsertLabel_def, NDSRInstance.literalBestInsertLabel_def]
  dsimp only
  set e1 := st.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ₁.vertex)
  set e2 := st.unmarked.filter (fun ℓ'' ↦ ℓ''.vertex = ℓ₂.vertex)
  set p1 := if excludeSelf then e1.erase ℓ₁ else insert ℓ₁ e1
  set p2 := if excludeSelf then e2.erase ℓ₂ else insert ℓ₂ e2
  set d1 := e1.filter fun ℓ'' ↦
    (excludeSelf = false ∨ ℓ'' ≠ ℓ₁) ∧ I.DominatesNonStrict arcCost ℓ₁ ℓ''
  set d2 := e2.filter fun ℓ'' ↦
    (excludeSelf = false ∨ ℓ'' ≠ ℓ₂) ∧ I.DominatesNonStrict arcCost ℓ₂ ℓ''
  have hd1 : ℓ₂ ∉ d1 := fun h ↦ hv (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.symm
  have hd2 : ℓ₁ ∉ d2 := fun h ↦ hv.symm (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.symm
  refine NDSRInstance.AllPathsState.ext ?_ ?_ ?_ <;> dsimp only
  · split_ifs <;> first
      | exact Finset.insert_comm _ _ _
      | rfl
  · split_ifs <;>
      (ext x; simp only [Finset.mem_insert, Finset.mem_sdiff];
       by_cases hx1 : x = ℓ₁ <;> by_cases hx2 : x = ℓ₂ <;> simp_all; tauto)
  · split_ifs <;>
      (ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto)

private def erratum2Graph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

private def erratum2Instance : NDSRInstance (Fin 4) Unit Unit where
  graph := erratum2Graph
  source _ := 0
  sink _ := 3
  activationCost := 0
  flowCost _ _ _ _ := 1
  weight _ _ _ _ _ := 1
  limit _ _ := 2

private instance instDecidableErratum2Adj : DecidableRel erratum2Instance.graph.Adj :=
  fun u v ↦ by dsimp [erratum2Instance, erratum2Graph]; infer_instance

private def erratum2Cost : TauCeti.Assignment erratum2Instance.graph.AdjHom ℝ := fun _ _ _ ↦ 1

/-- Under symmetric non-strict dominance insertion without self-exclusion (`excludeSelf = false`),
every generated label immediately dominates and marks itself upon insertion. -/
theorem erratum2_self_dominance {V K M : Type*} [DecidableEq V] (I : NDSRInstance V K M)
    {k : K} (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (ℓ' : I.PathLabel k)
    (s : I.AllPathsState k) :
    ℓ' ∈ (I.literalBestInsertLabel false arcCost ℓ' s).marked ∧
      ℓ' ∉ (I.literalBestInsertLabel false arcCost ℓ' s).unmarked :=
  I.literalBestInsertLabel_self_marked arcCost ℓ' s

/-- On an acyclic 4-vertex diamond (`0 → 1 → 3`, `0 → 2 → 3`) with nonnegative arc costs and
weights (`1`), distinct terminals `s = 0 ≠ 3 = t`, budget `W = 2`, and feasible `0`–`3` paths,
symmetric non-strict dominance labeling (even with `ℓ'' ≠ ℓ'`) marks both equal-cost, equal-weight
labels at `t = 3`, returning zero unmarked sink labels for every valid node-selection order. -/
theorem erratum2_mutual_dominance_empty_result :
    ∃ (I : NDSRInstance (Fin 4) Unit Unit)
      (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ)
      (_ : DecidableRel I.graph.Adj),
      0 ≤ arcCost ∧
      (∀ m, 0 ≤ I.weight () m) ∧
      I.source () ≠ I.sink () ∧
      Nonempty (I.FeasiblePath ()) ∧
      ∀ sTerm : I.AllPathsState (),
        I.LiteralBestReachable true arcCost (I.initialAllPathsState ()) sTerm →
        sTerm.activeNodes = ∅ →
        sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink ()) = ∅ := by
  let e01 : erratum2Instance.graph.AdjHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e13 : erratum2Instance.graph.AdjHom 1 3 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e02 : erratum2Instance.graph.AdjHom 0 2 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let e23 : erratum2Instance.graph.AdjHom 2 3 := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let ℓ₀ : erratum2Instance.PathLabel () := erratum2Instance.initialLabel ()
  have hv01 : (1 : Fin 4) ∉ ℓ₀.path.1.vertices := by
    change (1 : Fin 4) ∉ [(0 : Fin 4)]; decide
  have hv02 : (2 : Fin 4) ∉ ℓ₀.path.1.vertices := by
    change (2 : Fin 4) ∉ [(0 : Fin 4)]; decide
  let ℓ₀₁ : erratum2Instance.PathLabel () := erratum2Instance.extendLabel ℓ₀ e01 hv01
  let ℓ₀₂ : erratum2Instance.PathLabel () := erratum2Instance.extendLabel ℓ₀ e02 hv02
  have hv13 : (3 : Fin 4) ∉ ℓ₀₁.path.1.vertices := by
    change (3 : Fin 4) ∉ ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e01).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide
  have hv23 : (3 : Fin 4) ∉ ℓ₀₂.path.1.vertices := by
    change (3 : Fin 4) ∉ ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e02).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide
  let ℓ₁₃ : erratum2Instance.PathLabel () := erratum2Instance.extendLabel ℓ₀₁ e13 hv13
  let ℓ₂₃ : erratum2Instance.PathLabel () := erratum2Instance.extendLabel ℓ₀₂ e23 hv23
  have hfeas01 : erratum2Instance.IsLabelFeasible ℓ₀₁ := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 ≤ 2; norm_num
  have hfeas02 : erratum2Instance.IsLabelFeasible ℓ₀₂ := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 ≤ 2; norm_num
  have hfeas13 : erratum2Instance.IsLabelFeasible ℓ₁₃ := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_extendLabel,
      NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 + 1 ≤ 2; norm_num
  have hfeas23 : erratum2Instance.IsLabelFeasible ℓ₂₃ := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_extendLabel,
      NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 + 1 ≤ 2; norm_num
  have hcost13 : erratum2Instance.labelCost erratum2Cost ℓ₁₃ = 2 := by
    erw [NDSRInstance.labelCost_extendLabel, NDSRInstance.labelCost_extendLabel,
      NDSRInstance.labelCost_initialLabel]
    change (0 : ℝ) + 1 + 1 = 2; norm_num
  have hcost23 : erratum2Instance.labelCost erratum2Cost ℓ₂₃ = 2 := by
    erw [NDSRInstance.labelCost_extendLabel, NDSRInstance.labelCost_extendLabel,
      NDSRInstance.labelCost_initialLabel]
    change (0 : ℝ) + 1 + 1 = 2; norm_num
  have huse13 : ∀ m, erratum2Instance.labelUsage () ℓ₁₃ m = 2 := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_extendLabel,
      NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 + 1 = 2; norm_num
  have huse23 : ∀ m, erratum2Instance.labelUsage () ℓ₂₃ m = 2 := fun _ ↦ by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_extendLabel,
      NDSRInstance.labelUsage_initialLabel]
    change (0 : ℝ) + 1 + 1 = 2; norm_num
  have hne12 : ℓ₀₁ ≠ ℓ₀₂ := by
    intro h
    have hv : (1 : Fin 4) = 2 := congrArg NDSRInstance.PathLabel.vertex h
    exact absurd hv (by decide)
  have hne13_23 : ℓ₁₃ ≠ ℓ₂₃ := by
    intro h
    have hv := congrArg (fun ℓ : erratum2Instance.PathLabel () ↦ ℓ.path.1.vertices) h
    dsimp only [ℓ₁₃, ℓ₀₁, ℓ₂₃, ℓ₀₂, ℓ₀, NDSRInstance.extendLabel, NDSRInstance.initialLabel] at hv
    simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hv
    have hv' : ([0, 1, 3] : List (Fin 4)) = [0, 2, 3] := hv
    exact absurd hv' (by decide)
  have hcand0 : erratum2Instance.allPathsCandidates false {ℓ₀} = {ℓ₀₁, ℓ₀₂} := by
    ext ℓ
    rw [erratum2Instance.mem_allPathsCandidates_iff]
    constructor
    · rintro ⟨ℓ', hℓ', v, ⟨hadj⟩, hv, rfl, _⟩
      rw [Finset.mem_singleton] at hℓ'; subst hℓ'
      dsimp [erratum2Instance, erratum2Graph] at hadj
      rw [show ℓ₀.vertex = 0 from rfl] at hadj
      fin_cases v <;> dsimp only at hadj <;> simp at hadj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    · intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem2
      · exact ⟨ℓ₀, Finset.mem_singleton_self _, 1, e01, hv01, rfl, hfeas01, fun h ↦ by cases h⟩
      · rw [Finset.mem_singleton] at hmem2; subst hmem2
        exact ⟨ℓ₀, Finset.mem_singleton_self _, 2, e02, hv02, rfl, hfeas02, fun h ↦ by cases h⟩
  have hcand1 : erratum2Instance.allPathsCandidates false {ℓ₀₁} = {ℓ₁₃} := by
    ext ℓ
    rw [erratum2Instance.mem_allPathsCandidates_iff]
    constructor
    · rintro ⟨ℓ', hℓ', v, ⟨hadj⟩, hv, rfl, _⟩
      rw [Finset.mem_singleton] at hℓ'; subst hℓ'
      dsimp [erratum2Instance, erratum2Graph] at hadj
      rw [show ℓ₀₁.vertex = 1 from rfl] at hadj
      fin_cases v <;> dsimp only at hadj <;> simp at hadj
      exact Finset.mem_singleton.mpr (NDSRInstance.PathLabel.ext_vertices rfl)
    · intro hmem; rw [Finset.mem_singleton] at hmem; subst hmem
      exact ⟨ℓ₀₁, Finset.mem_singleton_self _, 3, e13, hv13, rfl, hfeas13, fun h ↦ by cases h⟩
  have hcand2 : erratum2Instance.allPathsCandidates false {ℓ₀₂} = {ℓ₂₃} := by
    ext ℓ
    rw [erratum2Instance.mem_allPathsCandidates_iff]
    constructor
    · rintro ⟨ℓ', hℓ', v, ⟨hadj⟩, hv, rfl, _⟩
      rw [Finset.mem_singleton] at hℓ'; subst hℓ'
      dsimp [erratum2Instance, erratum2Graph] at hadj
      rw [show ℓ₀₂.vertex = 2 from rfl] at hadj
      fin_cases v <;> dsimp only at hadj <;> simp at hadj
      exact Finset.mem_singleton.mpr (NDSRInstance.PathLabel.ext_vertices rfl)
    · intro hmem; rw [Finset.mem_singleton] at hmem; subst hmem
      exact ⟨ℓ₀₂, Finset.mem_singleton_self _, 3, e23, hv23, rfl, hfeas23, fun h ↦ by cases h⟩
  let S0 : erratum2Instance.AllPathsState () := erratum2Instance.initialAllPathsState ()
  let S1 : erratum2Instance.AllPathsState () := ⟨{1, 2}, {ℓ₀₁, ℓ₀₂}, {ℓ₀}⟩
  let S2a : erratum2Instance.AllPathsState () := ⟨{2}, {ℓ₀₂, ℓ₁₃}, {ℓ₀, ℓ₀₁}⟩
  let S2b : erratum2Instance.AllPathsState () := ⟨{1}, {ℓ₀₁, ℓ₂₃}, {ℓ₀, ℓ₀₂}⟩
  let S3 : erratum2Instance.AllPathsState () := ⟨∅, ∅, {ℓ₀, ℓ₀₁, ℓ₀₂, ℓ₁₃, ℓ₂₃}⟩
  have hstep0 : erratum2Instance.literalBestExpandStep true erratum2Cost 0 S0 = S1 := by
    classical
    dsimp only [NDSRInstance.literalBestExpandStep]
    have hu0 : S0.unmarked.filter (fun ℓ ↦ ℓ.vertex = (0 : Fin 4)) = {ℓ₀} := by
      ext ℓ; simp only [S0, NDSRInstance.initialAllPathsState, Finset.mem_filter,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ (rfl : ℓ₀.vertex = 0)⟩⟩
    rw [hu0, hcand0]
    have hperm :
        ({ℓ₀₁, ℓ₀₂} : Finset (erratum2Instance.PathLabel ())).toList.Perm [ℓ₀₁, ℓ₀₂] := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun a ↦ ?_
      · simp [hne12]
      · simp [Finset.mem_toList]
    have hfold := foldl_perm_eq
      (fun st ℓ' ↦ erratum2Instance.literalBestInsertLabel true erratum2Cost ℓ' st)
      (s := {ℓ₀₁, ℓ₀₂}) (fun a ha b hb hab st ↦ by
        refine literalBestInsertLabel_comm erratum2Instance true erratum2Cost ?_ st
        rcases Finset.mem_insert.mp ha with rfl | ha2 <;>
          rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact absurd rfl hab
        · rw [Finset.mem_singleton] at hb2; subst hb2; change (1 : Fin 4) ≠ 2; decide
        · rw [Finset.mem_singleton] at ha2; subst ha2; change (2 : Fin 4) ≠ 1; decide
        · rw [Finset.mem_singleton] at ha2 hb2; subst ha2 hb2; exact absurd rfl hab)
      hperm (fun a ha ↦ Finset.mem_toList.mp ha)
    rw [hfold]
    simp only [List.foldl_cons, List.foldl_nil, NDSRInstance.literalBestInsertLabel, S0, S1,
      NDSRInstance.initialAllPathsState]
    have h00 : ({erratum2Instance.initialLabel ()} : Finset (erratum2Instance.PathLabel ())) \
        {ℓ₀} = ∅ := by simp [ℓ₀]
    rw [h00, Finset.filter_empty, Finset.erase_empty]
    simp only [Finset.notMem_empty, false_and, exists_false, ↓reduceIte,
      Finset.filter_empty, Finset.sdiff_empty, Finset.union_empty]
    have he2 : (insert ℓ₀₁ (∅ : Finset (erratum2Instance.PathLabel ()))).filter
        (fun ℓ'' ↦ ℓ''.vertex = ℓ₀₂.vertex) = ∅ := by
      rw [Finset.filter_insert, Finset.filter_empty, ite_eq_right_iff]
      intro h; have h12' : (1 : Fin 4) = 2 := h; exact absurd h12' (by decide)
    rw [he2]
    simp only [Finset.erase_empty, Finset.notMem_empty, false_and, exists_false, ↓reduceIte,
      Finset.filter_empty, Finset.sdiff_empty, Finset.union_empty]
    have h13' : (1 : Fin 4) ≠ 3 := by decide
    have h23' : (2 : Fin 4) ≠ 3 := by decide
    refine NDSRInstance.AllPathsState.ext ?_ ?_ ?_ <;> dsimp only
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h23', not_false⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨h13', not_false⟩ h]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun h2 ↦ Or.inr h2) (fun h1 ↦ h1.elim Or.inl
        (fun h0 ↦ absurd h0.2 h0.1)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1)) (fun h2 ↦ Or.inl h2)⟩
    · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact Finset.empty_union _
  have hstep1a : erratum2Instance.literalBestExpandStep true erratum2Cost 1 S1 = S2a := by
    classical
    dsimp only [NDSRInstance.literalBestExpandStep]
    have hu1 : S1.unmarked.filter (fun ℓ ↦ ℓ.vertex = (1 : Fin 4)) = {ℓ₀₁} := by
      ext ℓ; simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.elim id fun h2 ↦ by
        rw [h2] at h; have h21 : (2 : Fin 4) = 1 := h.2; exact absurd h21 (by decide),
        fun h ↦ ⟨Or.inl h, h ▸ (rfl : ℓ₀₁.vertex = 1)⟩⟩
    rw [hu1, hcand1, Finset.toList_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [NDSRInstance.literalBestInsertLabel, S1, S2a]
    have hsdiff : ({ℓ₀₁, ℓ₀₂} : Finset (erratum2Instance.PathLabel ())) \ {ℓ₀₁} = {ℓ₀₂} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, h ▸ hne12.symm⟩⟩
    have he3 : ({ℓ₀₂} : Finset (erratum2Instance.PathLabel ())).filter
        (fun ℓ'' ↦ ℓ''.vertex = ℓ₁₃.vertex) = ∅ := by
      rw [Finset.filter_singleton, ite_eq_right_iff]
      intro h; have h23 : (2 : Fin 4) = 3 := h; exact absurd h23 (by decide)
    rw [hsdiff, he3]
    simp only [Finset.erase_empty, Finset.notMem_empty, false_and, exists_false, ↓reduceIte,
      Finset.filter_empty, Finset.sdiff_empty, Finset.union_empty]
    ext v <;> dsimp only
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (rfl : ℓ₁₃.vertex = erratum2Instance.sink ()) h.1]
      simp
    · simp [Finset.mem_insert]; tauto
    · simp [Finset.mem_insert]
  have hstep2b : erratum2Instance.literalBestExpandStep true erratum2Cost 2 S1 = S2b := by
    classical
    dsimp only [NDSRInstance.literalBestExpandStep]
    have hu2 : S1.unmarked.filter (fun ℓ ↦ ℓ.vertex = (2 : Fin 4)) = {ℓ₀₂} := by
      ext ℓ; simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.elim (fun h1 ↦ by
        rw [h1] at h; have h12 : (1 : Fin 4) = 2 := h.2; exact absurd h12 (by decide)) id,
        fun h ↦ ⟨Or.inr h, h ▸ (rfl : ℓ₀₂.vertex = 2)⟩⟩
    rw [hu2, hcand2, Finset.toList_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [NDSRInstance.literalBestInsertLabel, S1, S2b]
    have hsdiff : ({ℓ₀₁, ℓ₀₂} : Finset (erratum2Instance.PathLabel ())) \ {ℓ₀₂} = {ℓ₀₁} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨Or.inl h, h ▸ hne12⟩⟩
    have he3 : ({ℓ₀₁} : Finset (erratum2Instance.PathLabel ())).filter
        (fun ℓ'' ↦ ℓ''.vertex = ℓ₂₃.vertex) = ∅ := by
      rw [Finset.filter_singleton, ite_eq_right_iff]
      intro h; have h13 : (1 : Fin 4) = 3 := h; exact absurd h13 (by decide)
    rw [hsdiff, he3]
    simp only [Finset.erase_empty, Finset.notMem_empty, false_and, exists_false, ↓reduceIte,
      Finset.filter_empty, Finset.sdiff_empty, Finset.union_empty]
    ext v <;> dsimp only
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (rfl : ℓ₂₃.vertex = erratum2Instance.sink ()) h.1]
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ by decide, Or.inl h⟩⟩
    · simp [Finset.mem_insert]; tauto
    · simp [Finset.mem_insert]
  have hdom12 : erratum2Instance.DominatesNonStrict erratum2Cost ℓ₁₃ ℓ₂₃ :=
    ⟨by rw [hcost13, hcost23], fun m ↦ by rw [huse13 m, huse23 m]⟩
  have hdom21 : erratum2Instance.DominatesNonStrict erratum2Cost ℓ₂₃ ℓ₁₃ :=
    ⟨by rw [hcost13, hcost23], fun m ↦ by rw [huse13 m, huse23 m]⟩
  have hstep2a : erratum2Instance.literalBestExpandStep true erratum2Cost 2 S2a = S3 := by
    classical
    dsimp only [NDSRInstance.literalBestExpandStep]
    have hu2 : S2a.unmarked.filter (fun ℓ ↦ ℓ.vertex = (2 : Fin 4)) = {ℓ₀₂} := by
      ext ℓ; simp only [S2a, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.elim id fun h2 ↦ by
        rw [h2] at h; have h32 : (3 : Fin 4) = 2 := h.2; exact absurd h32 (by decide),
        fun h ↦ ⟨Or.inl h, h ▸ (rfl : ℓ₀₂.vertex = 2)⟩⟩
    rw [hu2, hcand2, Finset.toList_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [NDSRInstance.literalBestInsertLabel, S2a, S3]
    have hsdiff : ({ℓ₀₂, ℓ₁₃} : Finset (erratum2Instance.PathLabel ())) \ {ℓ₀₂} = {ℓ₁₃} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, h ▸ fun he ↦ ?_⟩⟩
      have hv : (3 : Fin 4) = 2 := congrArg NDSRInstance.PathLabel.vertex he
      exact absurd hv (by decide)
    have he3 : ({ℓ₁₃} : Finset (erratum2Instance.PathLabel ())).filter
        (fun ℓ'' ↦ ℓ''.vertex = ℓ₂₃.vertex) = {ℓ₁₃} := by
      rw [Finset.filter_singleton, ite_eq_left_iff]
      intro h; exact absurd (rfl : ℓ₁₃.vertex = ℓ₂₃.vertex) h
    rw [hsdiff, he3]
    have hmark : ∃ ℓ'' ∈ (({ℓ₁₃} : Finset (erratum2Instance.PathLabel ())).erase ℓ₂₃),
        erratum2Instance.DominatesNonStrict erratum2Cost ℓ'' ℓ₂₃ :=
      ⟨ℓ₁₃, Finset.mem_erase.mpr ⟨hne13_23, Finset.mem_singleton_self _⟩, hdom12⟩
    have hd : (({ℓ₁₃} : Finset (erratum2Instance.PathLabel ())).filter fun ℓ'' ↦
        (true = false ∨ ℓ'' ≠ ℓ₂₃) ∧
          erratum2Instance.DominatesNonStrict erratum2Cost ℓ₂₃ ℓ'') = {ℓ₁₃} := by
      rw [Finset.filter_singleton]; simp [hne13_23, hdom21]
    simp only [↓reduceIte, hmark, hd, not_true_eq_false, and_false, sdiff_self]
    ext v <;> [simp; simp; (simp [Finset.mem_insert]; tauto)]
  have hstep1b : erratum2Instance.literalBestExpandStep true erratum2Cost 1 S2b = S3 := by
    classical
    dsimp only [NDSRInstance.literalBestExpandStep]
    have hu1 : S2b.unmarked.filter (fun ℓ ↦ ℓ.vertex = (1 : Fin 4)) = {ℓ₀₁} := by
      ext ℓ; simp only [S2b, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.elim id fun h2 ↦ by
        rw [h2] at h; have h31 : (3 : Fin 4) = 1 := h.2; exact absurd h31 (by decide),
        fun h ↦ ⟨Or.inl h, h ▸ (rfl : ℓ₀₁.vertex = 1)⟩⟩
    rw [hu1, hcand1, Finset.toList_singleton, List.foldl_cons, List.foldl_nil]
    dsimp only [NDSRInstance.literalBestInsertLabel, S2b, S3]
    have hsdiff : ({ℓ₀₁, ℓ₂₃} : Finset (erratum2Instance.PathLabel ())) \ {ℓ₀₁} = {ℓ₂₃} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, h ▸ fun he ↦ ?_⟩⟩
      have hv : (3 : Fin 4) = 1 := congrArg NDSRInstance.PathLabel.vertex he
      exact absurd hv (by decide)
    have he3 : ({ℓ₂₃} : Finset (erratum2Instance.PathLabel ())).filter
        (fun ℓ'' ↦ ℓ''.vertex = ℓ₁₃.vertex) = {ℓ₂₃} := by
      rw [Finset.filter_singleton, ite_eq_left_iff]
      intro h; exact absurd (rfl : ℓ₂₃.vertex = ℓ₁₃.vertex) h
    rw [hsdiff, he3]
    have hmark : ∃ ℓ'' ∈ (({ℓ₂₃} : Finset (erratum2Instance.PathLabel ())).erase ℓ₁₃),
        erratum2Instance.DominatesNonStrict erratum2Cost ℓ'' ℓ₁₃ :=
      ⟨ℓ₂₃, Finset.mem_erase.mpr ⟨hne13_23.symm, Finset.mem_singleton_self _⟩, hdom21⟩
    have hd : (({ℓ₂₃} : Finset (erratum2Instance.PathLabel ())).filter fun ℓ'' ↦
        (true = false ∨ ℓ'' ≠ ℓ₁₃) ∧
          erratum2Instance.DominatesNonStrict erratum2Cost ℓ₁₃ ℓ'') = {ℓ₂₃} := by
      rw [Finset.filter_singleton]; simp [hne13_23.symm, hdom12]
    simp only [↓reduceIte, hmark, hd, not_true_eq_false, and_false, sdiff_self]
    ext v <;> [simp; simp; (simp [Finset.mem_insert]; tauto)]
  have horbit : ∀ s₁ s₂ : erratum2Instance.AllPathsState (),
      erratum2Instance.LiteralBestReachable true erratum2Cost s₁ s₂ →
      (s₁ = S0 ∨ s₁ = S1 ∨ s₁ = S2a ∨ s₁ = S2b ∨ s₁ = S3) →
      (s₂ = S0 ∨ s₂ = S1 ∨ s₂ = S2a ∨ s₂ = S2b ∨ s₂ = S3) := by
    intro s₁ s₂ hr hs₁
    induction hr with
    | refl => exact hs₁
    | @step a b c u hu hstep _ ih =>
      subst hstep
      refine ih ?_
      rcases hs₁ with rfl | rfl | rfl | rfl | rfl
      · have : u = 0 := by simpa [S0, NDSRInstance.initialAllPathsState, erratum2Instance] using hu
        subst this; exact Or.inr (Or.inl hstep0)
      · rcases show u = 1 ∨ u = 2 by simpa [S1] using hu with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hstep1a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hstep2b)))
      · have : u = 2 := by simpa [S2a] using hu
        subst this; exact Or.inr (Or.inr (Or.inr (Or.inr hstep2a)))
      · have : u = 1 := by simpa [S2b] using hu
        subst this; exact Or.inr (Or.inr (Or.inr (Or.inr hstep1b)))
      · simp [S3] at hu
  refine ⟨erratum2Instance, erratum2Cost, instDecidableErratum2Adj,
    fun _ _ _ ↦ zero_le_one, fun _ _ _ _ ↦ zero_le_one, by decide,
    ⟨⟨erratum2Instance.toSimplePath ℓ₁₃ rfl,
      (erratum2Instance.isPathFeasible_toSimplePath_iff ℓ₁₃ rfl).mpr hfeas13⟩⟩,
    fun sTerm hreach hterm ↦ ?_⟩
  rcases horbit S0 sTerm hreach (Or.inl rfl) with rfl | rfl | rfl | rfl | rfl
  · simp [S0, NDSRInstance.initialAllPathsState, erratum2Instance] at hterm
  · simp [S1] at hterm
  · simp [S2a] at hterm
  · simp [S2b] at hterm
  · simp [S3]

end Erratum2Counterexample

end Papers.arxiv_2107_01101
