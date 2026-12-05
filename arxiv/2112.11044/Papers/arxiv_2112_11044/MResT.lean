module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.Soundness
import Mathlib.Data.List.Basic

/-!
# The `T`-Representation and `MRes-T` Proof System

This module formalizes Sections 5.1 and 5.2 of `arXiv:2112.11044` (`samplepaper.tex:622-793`):

- Hybrid branching-program / circuit `T`-graphs (`TGraph`), featuring leaves in `{0, 1, *}`,
  branching (`⋈`) nodes, and consistent union (`#`) nodes (Fig. 2(a), `samplepaper.tex:639-658`).
- Completeness of `T`-graphs (`tGraphRepr`), embedding `MergeMap` without `#` nodes
  (`samplepaper.tex:729-731`), so `MRes-T` belongs to the family `MRes-R`.
- Efficient (linear-time, single-DAG, representation-agnostic) conversion of any valid `MRes-R`
  proof into an `MRes-T` proof (`theorem_8`, , `samplepaper.tex:739-787`).
- Direct efficient simulation of `MRes` by `MRes-T` (`prop_mrest_simulates_mres`,
  , `samplepaper.tex:791-793`).
- Concrete verified Example 3 (`exp_mresT`, Table 2, `samplepaper.tex:694-725`).

## Main definitions

- `Papers.arxiv_2112_11044.TNode`, `Papers.arxiv_2112_11044.TGraph`: hybrid branching/circuit
  strategy graphs with `⋈` and `#` nodes.
- `Papers.arxiv_2112_11044.tGraphRepr`: complete `StrategyRepr` backed by `TGraph`.
- `Papers.arxiv_2112_11044.MResTProof`, `Papers.arxiv_2112_11044.MResTRefutation`:
  the `MRes-T` proof system.
- `Papers.arxiv_2112_11044.mresRToMResT`, `Papers.arxiv_2112_11044.mresToMResT`: linear-time
  translations into `MRes-T`.

## Main results

- `Papers.arxiv_2112_11044.hash_truth_table`: verification of the `#` truth table (Fig. 2(a)).
- `Papers.arxiv_2112_11044.theorem_8`: efficient conversion of any valid `MRes-R` refutation
  into an `MRes-T` refutation of identical length with `≤ m` DAG nodes per universal variable.
- `Papers.arxiv_2112_11044.prop_mrest_simulates_mres`: `MRes-T` efficiently simulates `MRes`.
- `Papers.arxiv_2112_11044.exp_mresT`: verified 13-line `MRes-T` refutation from Example 3.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

universe u v

/-! ### Section 5.1: `T`-Graphs and the `#` Operator -/

/-- Truth table of the `#` (`optUnion`) operator on consistent inputs (Fig. 2(a),
`samplepaper.tex:645-656`). -/
theorem hash_truth_table :
    optUnion (some true) (some true) = some true ∧
    optUnion (some false) (some false) = some false ∧
    optUnion none (some false) = some false ∧
    optUnion none (some true) = some true ∧
    optUnion (some false) none = some false ∧
    optUnion (some true) none = some true ∧
    optUnion none none = none := by
  decide

/-- A node of a `T`-graph: constant leaf `{0, 1, *}`, branching (`⋈`) node, or union (`#`) node. -/
inductive TNode (V : Type v) where
  /-- Leaf outputting `none` (`*`), `some false` (`0`), or `some true` (`1`). -/
  | leaf (val : Option Bool)
  /-- If-else (`⋈`) node: evaluates `lo` when `var = false` and `hi` when `var = true`. -/
  | ite (var : V) (lo hi : ℕ)
  /-- Consistent union (`#`) node combining `left` and `right`. -/
  | union (left right : ℕ)
  deriving DecidableEq

/-- A **`T`-graph** (`samplepaper.tex:632-637`): a finite acyclic DAG combining branching (`⋈`)
nodes and union (`#`) gates. -/
@[ext]
structure TGraph (V : Type v) where
  /-- Topologically ordered nodes (children have strictly smaller indices). -/
  nodes : List (TNode V)
  /-- Acyclicity: every child index is strictly smaller than its parent index. -/
  acyclic : ∀ i (hi : i < nodes.length), match nodes[i]'hi with
    | .leaf _ => True
    | .ite _ lo hi' => lo < i ∧ hi' < i
    | .union a b => a < i ∧ b < i
  /-- Root node index. -/
  root : ℕ
  /-- Root index lies in bounds. -/
  root_lt : root < nodes.length

namespace TGraph

variable {V : Type v}

/-- Evaluate node `i` of a `T`-graph under assignment `α`. -/
def evalNode (T : TGraph V) (i : ℕ) (hi : i < T.nodes.length) (α : V → Bool) : Option Bool :=
  match h : T.nodes[i]'hi with
  | .leaf c => c
  | .ite x lo hi' =>
    have hb : lo < i ∧ hi' < i := by
      have hac := T.acyclic i hi
      rw [h] at hac; exact hac
    if α x then evalNode T hi' (Nat.lt_trans hb.2 hi) α
    else evalNode T lo (Nat.lt_trans hb.1 hi) α
  | .union a b =>
    have hb : a < i ∧ b < i := by
      have hac := T.acyclic i hi
      rw [h] at hac; exact hac
    optUnion (evalNode T a (Nat.lt_trans hb.1 hi) α) (evalNode T b (Nat.lt_trans hb.2 hi) α)
termination_by i

/-- Evaluate a `T`-graph at its root. -/
@[expose] def eval (T : TGraph V) (α : V → Bool) : Option Bool :=
  T.evalNode T.root T.root_lt α

/-- Evaluating a leaf node of a `T`-graph returns its label. -/
theorem evalNode_leaf {T : TGraph V} {i : ℕ} {hi : i < T.nodes.length} {c : Option Bool}
    (h : T.nodes[i]'hi = .leaf c) (α : V → Bool) : T.evalNode i hi α = c := by
  rw [evalNode]
  split
  · rename_i c' h'; rw [h] at h'; cases h'; rfl
  · rename_i _ _ _ h'; rw [h] at h'; cases h'
  · rename_i _ _ h'; rw [h] at h'; cases h'

/-- Evaluating an `ite` (`⋈`) node of a `T`-graph dispatches on `α x`. -/
theorem evalNode_ite {T : TGraph V} {i : ℕ} {hi : i < T.nodes.length} {x : V} {lo hi' : ℕ}
    (h : T.nodes[i]'hi = .ite x lo hi') (hlo : lo < T.nodes.length)
    (hhi : hi' < T.nodes.length) (α : V → Bool) :
    T.evalNode i hi α = if α x then T.evalNode hi' hhi α else T.evalNode lo hlo α := by
  rw [evalNode]
  split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i x₂ lo₂ hi₂ h'; rw [h] at h'; cases h'; rfl
  · rename_i _ _ h'; rw [h] at h'; cases h'

/-- Evaluating a `union` (`#`) node of a `T`-graph applies `optUnion` to its children. -/
theorem evalNode_union {T : TGraph V} {i : ℕ} {hi : i < T.nodes.length} {a b : ℕ}
    (h : T.nodes[i]'hi = .union a b) (ha : a < T.nodes.length) (hb : b < T.nodes.length)
    (α : V → Bool) :
    T.evalNode i hi α = optUnion (T.evalNode a ha α) (T.evalNode b hb α) := by
  rw [evalNode]
  split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i _ _ _ h'; rw [h] at h'; cases h'
  · rename_i a₂ b₂ h'; rw [h] at h'; cases h'; rfl

/-- Embed a `MergeMap` into a `TGraph` (without `#` nodes), matching `samplepaper.tex:729`. -/
def ofMergeMap (M : MergeMap V) : TGraph V where
  nodes := M.nodes.map fun
    | .leaf c => .leaf c
    | .branch x lo hi' => .ite x lo hi'
  acyclic := fun i hi ↦ by
    have hi' : i < M.nodes.length := by simpa using hi
    rw [List.getElem_map]
    have hac := M.acyclic i hi'
    cases hnd : M.nodes[i]'hi' with
    | leaf _ => trivial
    | branch x lo hi₂ => rw [hnd] at hac; exact hac
  root := M.root
  root_lt := by simpa using M.root_lt

/-- `ofMergeMap` preserves node evaluation identically. -/
private theorem evalNode_ofMergeMap (M : MergeMap V) (α : V → Bool) :
    ∀ i (hi : i < M.nodes.length),
      (ofMergeMap M).evalNode i (by simpa [ofMergeMap] using hi) α = M.evalNode i hi α := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget : (ofMergeMap M).nodes[i]'(by simpa [ofMergeMap] using hi) =
        match M.nodes[i]'hi with
        | .leaf c => .leaf c
        | .branch x lo hi' => .ite x lo hi' := by
      simp [ofMergeMap]
    cases h1 : M.nodes[i]'hi with
    | leaf c =>
      rw [evalNode_leaf (by rw [hget, h1]), MergeMap.evalNode_leaf h1]
    | branch x lo hi' =>
      have hac := M.acyclic i hi
      rw [h1] at hac
      have hlo : lo < M.nodes.length := Nat.lt_trans hac.1 hi
      have hhi : hi' < M.nodes.length := Nat.lt_trans hac.2 hi
      rw [evalNode_ite (by rw [hget, h1]) (by simpa [ofMergeMap] using hlo)
          (by simpa [ofMergeMap] using hhi),
        MergeMap.evalNode_branch h1 hlo hhi, ih lo hac.1 hlo, ih hi' hac.2 hhi]

/-- `ofMergeMap` preserves strategy semantics. -/
theorem eval_ofMergeMap (M : MergeMap V) : (ofMergeMap M).eval = M.eval := by
  funext α
  exact evalNode_ofMergeMap M α M.root M.root_lt

/-- Completeness of `T`-graphs (`samplepaper.tex:729-731`): every finitely-supported strategy
function is computed by some `TGraph V` (via merge-map embedding). -/
theorem exists_of_dependsOnlyOn (S : Finset V) (f : (V → Bool) → Option Bool)
    (hf : Strategy.DependsOnlyOn f S) : ∃ T : TGraph V, T.eval = f := by
  obtain ⟨M, hM⟩ := MergeMap.exists_of_dependsOnlyOn S f hf
  exact ⟨ofMergeMap M, (eval_ofMergeMap M).trans hM⟩

end TGraph

/-- Complete strategy representation `T` backed by hybrid branching/circuit `T`-graphs. -/
@[expose] def tGraphRepr (V : Type v) : StrategyRepr.{v, v} V where
  Code := TGraph V
  eval := TGraph.eval
  complete := TGraph.exists_of_dependsOnlyOn

/-- Evaluation of `tGraphRepr` agrees with `TGraph.eval`. -/
@[simp] theorem tGraphRepr_eval {V : Type v} (T : TGraph V) :
    (tGraphRepr V).eval T = T.eval := rfl

/-- An `MRes-T` derivation is an `MRes-R` derivation instantiated with `tGraphRepr`. -/
abbrev MResTProof {V : Type v} [DecidableEq V] (Φ : PCNF V) :=
  MResRProof Φ (tGraphRepr V)

/-- An `MRes-T` refutation is an `MRes-R` refutation instantiated with `tGraphRepr`. -/
abbrev MResTRefutation {V : Type v} [DecidableEq V] (Φ : PCNF V) :=
  MResRRefutation Φ (tGraphRepr V)

/-! ### Section 5.2: Shared-DAG `MRes-T` Conversion -/

section Conversion

variable {V : Type v} [DecidableEq V]

/-- Construct the single shared `T`-node at line index `i` for universal variable `u` directly
from the derivation step `step` (without reading any input strategy representation!). -/
@[expose] def stepToTNode (Φ : PCNF V) (u : V) (i : ℕ) (step : MResStep V) : TNode V :=
  match step with
  | .axiomStep c => .leaf (PCNF.falsifyingLit c u)
  | .resStep a b x =>
    if a < i ∧ b < i then
      if Φ.ltQ x u then .ite x a b else .union a b
    else .leaf none

/-- `stepToTNode` on an axiom step produces a leaf labeled with `falsifyingLit`. -/
@[simp] theorem stepToTNode_axiomStep (Φ : PCNF V) (u : V) (i : ℕ) (c : Clause V) :
    stepToTNode Φ u i (.axiomStep c) = .leaf (PCNF.falsifyingLit c u) := rfl

/-- `stepToTNode` on a resolution step. -/
theorem stepToTNode_resStep (Φ : PCNF V) (u : V) (i a b : ℕ) (x : V) :
    stepToTNode Φ u i (.resStep a b x) =
      if a < i ∧ b < i then
        if Φ.ltQ x u then .ite x a b else .union a b
      else .leaf none := rfl

/-- `stepToTNode` on an in-bounds resolution step with `x <_Q u` produces an `ite` node. -/
theorem stepToTNode_resStep_ite {Φ : PCNF V} {u : V} {i a b : ℕ} {x : V}
    (hab : a < i ∧ b < i) (hlt : Φ.ltQ x u) :
    stepToTNode Φ u i (.resStep a b x) = .ite x a b := by
  simp [stepToTNode, hab, hlt]

/-- `stepToTNode` on an in-bounds resolution step with `¬(x <_Q u)` produces a `union` node. -/
theorem stepToTNode_resStep_union {Φ : PCNF V} {u : V} {i a b : ℕ} {x : V}
    (hab : a < i ∧ b < i) (hnot : ¬ Φ.ltQ x u) :
    stepToTNode Φ u i (.resStep a b x) = .union a b := by
  simp [stepToTNode, hab, hnot]

/-- Build the shared `m`-node `T`-DAG for universal variable `u` from a list of derivation steps
(one node per line, `O(m)` nodes total). -/
def buildStepTDAG (Φ : PCNF V) (steps : List (MResStep V)) (u : V) : List (TNode V) :=
  (List.finRange steps.length).map fun i ↦ stepToTNode Φ u i.1 (steps[i.1]'i.2)

/-- Length of `buildStepTDAG` equals `steps.length`. -/
@[simp] theorem buildStepTDAG_length (Φ : PCNF V) (steps : List (MResStep V)) (u : V) :
    (buildStepTDAG Φ steps u).length = steps.length := by
  simp [buildStepTDAG]

/-- Acyclicity of `buildStepTDAG` and all of its prefixes. -/
theorem buildStepTDAG_acyclic (Φ : PCNF V) (steps : List (MResStep V)) (u : V) :
    ∀ i (hi : i < (buildStepTDAG Φ steps u).length),
      match (buildStepTDAG Φ steps u)[i]'hi with
      | .leaf _ => True
      | .ite _ lo hi' => lo < i ∧ hi' < i
      | .union a b => a < i ∧ b < i := by
  intro i hi
  have hi' : i < steps.length := by simpa using hi
  have hget : (buildStepTDAG Φ steps u)[i]'hi = stepToTNode Φ u i (steps[i]'hi') := by
    simp [buildStepTDAG]
  rw [hget]
  cases steps[i]'hi' with
  | axiomStep c => trivial
  | resStep a b x =>
    simp only [stepToTNode]
    split_ifs with hlt hq
    · exact hlt
    · exact hlt
    · trivial

/-- The `TGraph` at line `i` extracted from the shared `m`-node proof DAG `buildStepTDAG`
(using the prefix of length `i + 1`, hence at most `i + 1 ≤ m` nodes). -/
def lineTGraph (Φ : PCNF V) (steps : List (MResStep V)) (u : V) (i : ℕ) (hi : i < steps.length) :
    TGraph V where
  nodes := (buildStepTDAG Φ steps u).take (i + 1)
  acyclic := fun j hj ↦ by
    have hjlt : j < i + 1 := by
      have := List.length_take_le (i + 1) (buildStepTDAG Φ steps u)
      omega
    have hjFull : j < (buildStepTDAG Φ steps u).length := by
      rw [buildStepTDAG_length]; omega
    rw [List.getElem_take]
    exact buildStepTDAG_acyclic Φ steps u j hjFull
  root := i
  root_lt := by
    rw [List.length_take, buildStepTDAG_length]
    exact lt_min (Nat.lt_succ_self i) hi

/-- Root index of `lineTGraph` at line `i` is `i`. -/
@[simp] theorem lineTGraph_root (Φ : PCNF V) (steps : List (MResStep V)) (u : V) (i : ℕ)
    (hi : i < steps.length) :
    (lineTGraph Φ steps u i hi).root = i := by
  simp [lineTGraph]

/-- Node count of `lineTGraph` at line `i` is `i + 1` (at most `steps.length`). -/
theorem lineTGraph_nodes_length (Φ : PCNF V) (steps : List (MResStep V)) (u : V) (i : ℕ)
    (hi : i < steps.length) :
    (lineTGraph Φ steps u i hi).nodes.length = i + 1 := by
  simp only [lineTGraph, List.length_take, buildStepTDAG_length]
  omega

/-- Node `j` of `lineTGraph Φ steps u i hi` equals `stepToTNode Φ u j (steps[j])`. -/
theorem lineTGraph_nodes_getElem (Φ : PCNF V) (steps : List (MResStep V)) (u : V) (i : ℕ)
    (hi : i < steps.length) (j : ℕ) (hj : j < (lineTGraph Φ steps u i hi).nodes.length) :
    (lineTGraph Φ steps u i hi).nodes[j]'hj =
      stepToTNode Φ u j (steps[j]'(by rw [lineTGraph_nodes_length] at hj; omega)) := by
  simp [lineTGraph, buildStepTDAG]

/-- Prefix invariance of `lineTGraph`: if two step lists agree on `0..k`, their `T`-graphs at line
`k` are identical. -/
theorem lineTGraph_prefix_eq (Φ : PCNF V) {steps₁ steps₂ : List (MResStep V)} (u : V) {k : ℕ}
    (hk₁ : k < steps₁.length) (hk₂ : k < steps₂.length)
    (hpre : ∀ j (hj : j ≤ k), steps₂[j]'(by omega) = steps₁[j]'(by omega)) :
    lineTGraph Φ steps₂ u k hk₂ = lineTGraph Φ steps₁ u k hk₁ := by
  ext1
  · apply List.ext_getElem
    · rw [lineTGraph_nodes_length, lineTGraph_nodes_length]
    · intro j h1 h2
      rw [lineTGraph_nodes_getElem, lineTGraph_nodes_getElem,
        hpre j (by rw [lineTGraph_nodes_length] at h1; omega)]
  · simp [lineTGraph_root]

/-- Evaluating node `j ≤ i` in `lineTGraph ... i` agrees with evaluating node `j` in
`lineTGraph ... j` (DAG prefix invariance). -/
theorem lineTGraph_evalNode_eq (Φ : PCNF V) (steps : List (MResStep V)) (u : V) (α : V → Bool) :
    ∀ j (hj : j < steps.length) i (hi : i < steps.length) (hji : j ≤ i),
      (lineTGraph Φ steps u i hi).evalNode j
          (by rw [lineTGraph_nodes_length]; omega) α =
        (lineTGraph Φ steps u j hj).eval α := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj i hi hji
    have hgetI : (lineTGraph Φ steps u i hi).nodes[j]'(by rw [lineTGraph_nodes_length]; omega) =
        stepToTNode Φ u j (steps[j]'hj) := by
      simp [lineTGraph, buildStepTDAG]
    have hgetJ : (lineTGraph Φ steps u j hj).nodes[j]'(lineTGraph Φ steps u j hj).root_lt =
        stepToTNode Φ u j (steps[j]'hj) := by
      simp [lineTGraph, buildStepTDAG]
    cases hnd : stepToTNode Φ u j (steps[j]'hj) with
    | leaf c =>
      rw [TGraph.evalNode_leaf (hgetI.trans hnd), TGraph.eval]
      simp only [lineTGraph_root]
      rw [TGraph.evalNode_leaf (hgetJ.trans hnd)]
    | ite x lo hi' =>
      have hac := buildStepTDAG_acyclic Φ steps u j (by rw [buildStepTDAG_length]; exact hj)
      have hgetF : (buildStepTDAG Φ steps u)[j]'(by rw [buildStepTDAG_length]; exact hj) =
          .ite x lo hi' := by
        simpa [buildStepTDAG] using hnd
      rw [hgetF] at hac
      have hloS : lo < steps.length := Nat.lt_trans hac.1 hj
      have hhiS : hi' < steps.length := Nat.lt_trans hac.2 hj
      rw [TGraph.evalNode_ite (hgetI.trans hnd) (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        TGraph.eval]
      simp only [lineTGraph_root]
      rw [TGraph.evalNode_ite (hgetJ.trans hnd) (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        ih lo hac.1 hloS i hi (by omega), ih lo hac.1 hloS j hj (by omega),
        ih hi' hac.2 hhiS i hi (by omega), ih hi' hac.2 hhiS j hj (by omega)]
    | union a b =>
      have hac := buildStepTDAG_acyclic Φ steps u j (by rw [buildStepTDAG_length]; exact hj)
      have hgetF : (buildStepTDAG Φ steps u)[j]'(by rw [buildStepTDAG_length]; exact hj) =
          .union a b := by
        simpa [buildStepTDAG] using hnd
      rw [hgetF] at hac
      have haS : a < steps.length := Nat.lt_trans hac.1 hj
      have hbS : b < steps.length := Nat.lt_trans hac.2 hj
      rw [TGraph.evalNode_union (hgetI.trans hnd) (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        TGraph.eval]
      simp only [lineTGraph_root]
      rw [TGraph.evalNode_union (hgetJ.trans hnd) (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        ih a hac.1 haS i hi (by omega), ih a hac.1 haS j hj (by omega),
        ih b hac.2 hbS i hi (by omega), ih b hac.2 hbS j hj (by omega)]

/-- Semantic evaluation of `lineTGraph` at an axiom step. -/
theorem lineTGraph_eval_axiom {Φ : PCNF V} {steps : List (MResStep V)} {u : V} {i : ℕ}
    (hi : i < steps.length) {c : Clause V} (hst : steps[i]'hi = .axiomStep c) :
    (lineTGraph Φ steps u i hi).eval = fun _ ↦ PCNF.falsifyingLit c u := by
  funext α
  rw [TGraph.eval]
  simp only [lineTGraph_root]
  have hroot : (lineTGraph Φ steps u i hi).nodes[i]'(by rw [lineTGraph_nodes_length]; omega) =
      .leaf (PCNF.falsifyingLit c u) := by
    rw [lineTGraph_nodes_getElem, hst]; rfl
  exact TGraph.evalNode_leaf hroot α

/-- Semantic evaluation of `lineTGraph` at a resolution step with `ltQ x u` (`ite`). -/
theorem lineTGraph_eval_res_ltQ {Φ : PCNF V} {steps : List (MResStep V)} {u : V} {i a b : ℕ}
    {x : V} (hi : i < steps.length) (hst : steps[i]'hi = .resStep a b x)
    (ha : a < i) (hb : b < i) (hlt : Φ.ltQ x u) :
    (lineTGraph Φ steps u i hi).eval =
      Strategy.ite x (lineTGraph Φ steps u b (Nat.lt_trans hb hi)).eval
        (lineTGraph Φ steps u a (Nat.lt_trans ha hi)).eval := by
  funext α
  rw [TGraph.eval]
  simp only [lineTGraph_root]
  have hroot : (lineTGraph Φ steps u i hi).nodes[i]'(by rw [lineTGraph_nodes_length]; omega) =
      .ite x a b := by
    rw [lineTGraph_nodes_getElem, hst]; simp [stepToTNode, ha, hb, hlt]
  rw [TGraph.evalNode_ite hroot (by rw [lineTGraph_nodes_length]; omega)
      (by rw [lineTGraph_nodes_length]; omega),
    lineTGraph_evalNode_eq Φ steps u α a (Nat.lt_trans ha hi) i hi (le_of_lt ha),
    lineTGraph_evalNode_eq Φ steps u α b (Nat.lt_trans hb hi) i hi (le_of_lt hb)]
  rfl

/-- Semantic evaluation of `lineTGraph` at a resolution step with `¬ ltQ x u` (`#`-union). -/
theorem lineTGraph_eval_res_not_ltQ {Φ : PCNF V} {steps : List (MResStep V)} {u : V} {i a b : ℕ}
    {x : V} (hi : i < steps.length) (hst : steps[i]'hi = .resStep a b x)
    (ha : a < i) (hb : b < i) (hnotlt : ¬ Φ.ltQ x u) :
    (lineTGraph Φ steps u i hi).eval =
      Strategy.union (lineTGraph Φ steps u a (Nat.lt_trans ha hi)).eval
        (lineTGraph Φ steps u b (Nat.lt_trans hb hi)).eval := by
  funext α
  rw [TGraph.eval]
  simp only [lineTGraph_root]
  have hroot : (lineTGraph Φ steps u i hi).nodes[i]'(by rw [lineTGraph_nodes_length]; omega) =
      .union a b := by
    rw [lineTGraph_nodes_getElem, hst]; simp [stepToTNode, ha, hb, hnotlt]
  rw [TGraph.evalNode_union hroot (by rw [lineTGraph_nodes_length]; omega)
      (by rw [lineTGraph_nodes_length]; omega),
    lineTGraph_evalNode_eq Φ steps u α a (Nat.lt_trans ha hi) i hi (le_of_lt ha),
    lineTGraph_evalNode_eq Φ steps u α b (Nat.lt_trans hb hi) i hi (le_of_lt hb)]
  rfl

/-- Direct linear-time conversion of a list of `(clause, step)` pairs into `MRes-T` lines. -/
def stepsToMResTLines (Φ : PCNF V) (cs : List (Clause V × MResStep V)) :
    List (MResRLine V (tGraphRepr V)) :=
  let steps := cs.map Prod.snd
  (List.finRange cs.length).map fun i ↦
    ⟨(cs[i.1]'i.2).1, fun u ↦ lineTGraph Φ steps u i.1 (by simp [steps]), (cs[i.1]'i.2).2⟩

/-- `stepsToMResTLines` preserves line count. -/
@[simp] theorem stepsToMResTLines_length (Φ : PCNF V) (cs : List (Clause V × MResStep V)) :
    (stepsToMResTLines Φ cs).length = cs.length := by
  simp [stepsToMResTLines]

/-- Indexing into `stepsToMResTLines`. -/
@[simp] theorem stepsToMResTLines_getElem (Φ : PCNF V) (cs : List (Clause V × MResStep V))
    (k : ℕ) (hk : k < (stepsToMResTLines Φ cs).length) :
    (stepsToMResTLines Φ cs)[k]'hk =
      ⟨(cs[k]'(by simpa using hk)).1,
        fun u ↦ lineTGraph Φ (cs.map Prod.snd) u k (by simpa using hk),
        (cs[k]'(by simpa using hk)).2⟩ := by
  simp [stepsToMResTLines]

/-- `stepsToMResTLines` is empty iff the input list is empty. -/
@[simp] theorem stepsToMResTLines_eq_nil_iff (Φ : PCNF V) (cs : List (Clause V × MResStep V)) :
    stepsToMResTLines Φ cs = [] ↔ cs = [] := by
  rw [← List.length_eq_zero_iff, stepsToMResTLines_length, List.length_eq_zero_iff]

/-- Convert any `MRes-R` proof into an `MRes-T` proof using only its clauses and steps
(never inspecting the source representation `R`). -/
def mresRToMResT {R : StrategyRepr.{u, v} V} (Φ : PCNF V) (lines : List (MResRLine V R)) :
    List (MResRLine V (tGraphRepr V)) :=
  stepsToMResTLines Φ (lines.map fun L ↦ (L.clause, L.step))

/-- `mresRToMResT` preserves the number of lines. -/
@[simp] theorem mresRToMResT_length {R : StrategyRepr.{u, v} V} (Φ : PCNF V)
    (lines : List (MResRLine V R)) : (mresRToMResT Φ lines).length = lines.length := by
  simp [mresRToMResT]

/-- Indexing into `mresRToMResT`: line `k` preserves clause and step and uses `lineTGraph`. -/
@[simp] theorem mresRToMResT_getElem {R : StrategyRepr.{u, v} V} (Φ : PCNF V)
    (lines : List (MResRLine V R)) (k : ℕ) (hk : k < (mresRToMResT Φ lines).length) :
    (mresRToMResT Φ lines)[k]'hk =
      ⟨(lines[k]'(by simpa using hk)).clause,
        fun u ↦ lineTGraph Φ (lines.map MResRLine.step) u k (by simpa using hk),
        (lines[k]'(by simpa using hk)).step⟩ := by
  simp [mresRToMResT, List.map_map, Function.comp_def]

/-- Every `TGraph` produced by `mresRToMResT` has at most `lines.length` nodes (`i + 1` nodes
at line `i`). -/
theorem mresRToMResT_nodeCount_le {R : StrategyRepr.{u, v} V} (Φ : PCNF V)
    (lines : List (MResRLine V R)) {i : ℕ} (hi : i < lines.length) (u : V) :
    (((mresRToMResT Φ lines)[i]'(by rw [mresRToMResT_length]; exact hi)).strategy u).nodes.length ≤
      lines.length := by
  simp only [mresRToMResT, stepsToMResTLines, List.getElem_map, List.getElem_finRange,
    lineTGraph_nodes_length, Fin.val_cast]
  omega

/-- Semantic preservation and validity of `mresRToMResT`: every converted line computes the exact
same strategy function as the input `MRes-R` line. -/
theorem mresRToMResT_valid_and_eval {R : StrategyRepr.{u, v} V} {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V R)} (hπ : MResRProof Φ R lines) :
    MResTProof Φ (mresRToMResT Φ lines) ∧
    ∀ i (hi : i < lines.length) u, Φ.isUniversal u →
      (((mresRToMResT Φ lines)[i]'(by rw [mresRToMResT_length]; exact hi)).strategy u).eval =
        R.eval ((lines[i]'hi).strategy u) := by
  set cs := lines.map fun L ↦ (L.clause, L.step)
  set steps := cs.map Prod.snd
  have hstepsLen : steps.length = lines.length := by simp [steps, cs]
  have hstepsGet : ∀ i (hi : i < lines.length),
      steps[i]'(by omega) = (lines[i]'hi).step := fun i hi ↦ by
    simp [steps, cs]
  have hcsGet : ∀ i (hi : i < lines.length),
      (mresRToMResT Φ lines)[i]'(by rw [mresRToMResT_length]; exact hi) =
        ⟨(lines[i]'hi).clause, fun u ↦ lineTGraph Φ steps u i (by omega), (lines[i]'hi).step⟩ := by
    intro i hi
    simp [mresRToMResT, stepsToMResTLines, cs, steps]
  -- Prove semantic equality `lineTGraph.eval = R.eval` by strong induction on line index `i`
  have hevalEq : ∀ i (hi : i < lines.length) u, Φ.isUniversal u →
      (lineTGraph Φ steps u i (by omega)).eval = R.eval ((lines[i]'hi).strategy u) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi u hu
      have hv := hπ i hi
      rcases hstep : (lines[i]'hi).step with c | ⟨a, b, x⟩
      · rw [mresRLineValid_axiomStep_iff hstep] at hv
        rw [hv.2.2.2.2 u hu]
        funext α
        have hroot : (lineTGraph Φ steps u i (by omega)).nodes[i]'(
            lineTGraph Φ steps u i (by omega)).root_lt = .leaf (PCNF.falsifyingLit c u) := by
          simp [lineTGraph, buildStepTDAG, hstepsGet i hi, hstep, stepToTNode]
        exact TGraph.evalNode_leaf hroot α
      · rw [mresRLineValid_resStep_iff hstep] at hv
        obtain ⟨ha, hb, hxEx, -, -, -, hStrat⟩ := hv.2.2
        have iha := ih a ha (Nat.lt_trans ha hi) u hu
        have ihb := ih b hb (Nat.lt_trans hb hi) u hu
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx hu with hlt | hgt
        · rw [(hStrat u hu).1 hlt, ← iha, ← ihb]
          funext α
          have hroot : (lineTGraph Φ steps u i (by omega)).nodes[i]'(
              lineTGraph Φ steps u i (by omega)).root_lt = .ite x a b := by
            simp [lineTGraph, buildStepTDAG, hstepsGet i hi, hstep, stepToTNode, ha, hb, hlt]
          rw [TGraph.eval]
          simp only [lineTGraph_root]
          rw [TGraph.evalNode_ite hroot (by rw [lineTGraph_nodes_length]; omega)
              (by rw [lineTGraph_nodes_length]; omega),
            lineTGraph_evalNode_eq Φ steps u α a (by omega) i (by omega) (le_of_lt ha),
            lineTGraph_evalNode_eq Φ steps u α b (by omega) i (by omega) (le_of_lt hb)]
          rfl
        · have hnotlt : ¬ Φ.ltQ x u := Nat.not_lt_of_gt hgt
          rw [((hStrat u hu).2 hgt).2, ← iha, ← ihb]
          funext α
          have hroot : (lineTGraph Φ steps u i (by omega)).nodes[i]'(
              lineTGraph Φ steps u i (by omega)).root_lt = .union a b := by
            simp [lineTGraph, buildStepTDAG, hstepsGet i hi, hstep, stepToTNode, ha, hb, hnotlt]
          rw [TGraph.eval]
          simp only [lineTGraph_root]
          rw [TGraph.evalNode_union hroot (by rw [lineTGraph_nodes_length]; omega)
              (by rw [lineTGraph_nodes_length]; omega),
            lineTGraph_evalNode_eq Φ steps u α a (by omega) i (by omega) (le_of_lt ha),
            lineTGraph_evalNode_eq Φ steps u α b (by omega) i (by omega) (le_of_lt hb)]
          rfl
  refine ⟨?_, fun i hi u hu ↦ by rw [hcsGet i hi]; exact hevalEq i hi u hu⟩
  intro i hi
  have hi₀ : i < lines.length := by simpa [mresRToMResT_length] using hi
  have hv := hπ i hi₀
  rcases hstep : (lines[i]'hi₀).step with c | ⟨a, b, x⟩
  · have hstep' : ((mresRToMResT Φ lines)[i]'hi).step = .axiomStep c := by
      rw [hcsGet i hi₀]; exact hstep
    rw [mresRLineValid_axiomStep_iff hstep] at hv
    rw [mresRLineValid_axiomStep_iff hstep', hcsGet i hi₀]
    obtain ⟨hcMem, hCeq, hStrat⟩ := hv.2.2
    refine ⟨hv.1, hv.2.1, hcMem, hCeq, fun u hu ↦ ?_⟩
    rw [tGraphRepr_eval, hevalEq i hi₀ u hu]
    exact hStrat u hu
  · have hstep' : ((mresRToMResT Φ lines)[i]'hi).step = .resStep a b x := by
      rw [hcsGet i hi₀]; exact hstep
    rw [mresRLineValid_resStep_iff hstep] at hv
    rw [mresRLineValid_resStep_iff hstep', hcsGet i hi₀]
    obtain ⟨ha, hb, hxEx, hxA, hxB, hCeq, hStrat⟩ := hv.2.2
    have ha₀ : a < lines.length := Nat.lt_trans ha hi₀
    have hb₀ : b < lines.length := Nat.lt_trans hb hi₀
    refine ⟨hv.1, hv.2.1, ha, hb, hxEx, ?_, ?_, ?_, fun u hu ↦ ?_⟩
    · rw [hcsGet a ha₀]; exact hxA
    · rw [hcsGet b hb₀]; exact hxB
    · rw [hcsGet a ha₀, hcsGet b hb₀]; exact hCeq
    · rw [hcsGet a ha₀, hcsGet b hb₀, tGraphRepr_eval, tGraphRepr_eval, tGraphRepr_eval,
        hevalEq i hi₀ u hu, hevalEq a ha₀ u hu, hevalEq b hb₀ u hu]
      exact hStrat u hu

/-- **Theorem 2 (`samplepaper.tex:739-787`)**: Any valid `MRes-R` refutation
`π` (for any complete strategy representation `R`) converts efficiently (in linear time, preserving
line count and using at most `|π|` `T`-graph nodes per universal variable, without reading `R`)
into a valid `MRes-T` refutation. -/
theorem theorem_8 {R : StrategyRepr.{u, v} V} {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V R)} (hπ : MResRRefutation Φ R lines) :
    MResTRefutation Φ (mresRToMResT Φ lines) ∧
    (mresRToMResT Φ lines).length = lines.length ∧
    (∀ i (hi : i < lines.length) u,
      (((mresRToMResT Φ lines)[i]'(by rw [mresRToMResT_length]; exact hi)).strategy u).nodes.length
        ≤ lines.length) := by
  obtain ⟨hproof, hne, hlast⟩ := hπ
  refine ⟨⟨(mresRToMResT_valid_and_eval hΦ hproof).1, ?_⟩, mresRToMResT_length Φ lines,
    fun i hi u ↦ mresRToMResT_nodeCount_le Φ lines hi u⟩
  have hne' : mresRToMResT Φ lines ≠ [] := by
    intro hnil
    have := mresRToMResT_length Φ lines
    rw [hnil, List.length_nil] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  refine ⟨hne', ?_⟩
  have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
    Nat.one_pos
  rw [List.getLast_eq_getElem hne']
  have hidx : (mresRToMResT Φ lines).length - 1 = lines.length - 1 := by simp
  simp only [hidx]
  simp only [mresRToMResT, stepsToMResTLines, List.getElem_map, List.getElem_finRange]
  simpa [List.getLast_eq_getElem hne] using hlast

/-- Direct linear-time conversion of an `MRes` proof into an `MRes-T` proof using only its clauses
and derivation steps (no merge-map union expansion). -/
def mresToMResT (Φ : PCNF V) (lines : List (MResLine V)) :
    List (MResRLine V (tGraphRepr V)) :=
  stepsToMResTLines Φ (lines.map fun L ↦ (L.clause, L.step))

/-- `mresToMResT` preserves line count. -/
@[simp] theorem mresToMResT_length (Φ : PCNF V) (lines : List (MResLine V)) :
    (mresToMResT Φ lines).length = lines.length := by
  simp [mresToMResT]

/-- **Proposition 1 (`samplepaper.tex:791-793`)**: `MRes-T`
efficiently simulates `MRes` (in linear time, preserving line count and using at most `|π|`
`T`-graph nodes per universal variable). -/
theorem prop_mrest_simulates_mres {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResLine V)} (hπ : MResRefutation Φ lines) :
    MResTRefutation Φ (mresToMResT Φ lines) ∧
    (mresToMResT Φ lines).length = lines.length ∧
    (∀ i (hi : i < lines.length) u,
      (((mresToMResT Φ lines)[i]'(by rw [mresToMResT_length]; exact hi)).strategy u).nodes.length
        ≤ lines.length) := by
  obtain ⟨hM, hlenM⟩ := theorem_3 hΦ hπ
  have hEq : mresToMResT Φ lines = mresRToMResT Φ (mresToMResM Φ lines) := by
    simp only [mresToMResT, mresRToMResT]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < lines.length := by simpa using h1
      simp only [List.getElem_map]
      have hcs := mresToMResM_clause_step Φ lines hi
      exact Prod.ext hcs.1.symm hcs.2.symm
  have h8 := theorem_8 hΦ hM
  refine ⟨hEq ▸ h8.1, by rw [hEq, h8.2.1, hlenM], fun i hi u ↦ ?_⟩
  simp only [mresToMResT, stepsToMResTLines, List.getElem_map, List.getElem_finRange,
    lineTGraph_nodes_length, Fin.val_cast]
  omega

end Conversion

/-! ### Verified Example 3 (Table 2, `samplepaper.tex:694-725`) -/

section Example3

/-- Variables for Example 3 (`samplepaper.tex:695`): `∃ x, y ∀ u ∃ a, b`. -/
inductive Eg3Var where
  /-- Existential variable `x`. -/
  | x
  /-- Existential variable `y`. -/
  | y
  /-- Universal variable `u`. -/
  | u
  /-- Existential variable `a`. -/
  | a
  /-- Existential variable `b`. -/
  | b
  deriving DecidableEq

/-- The false QBF of Example 3 (`samplepaper.tex:695`). -/
@[expose] def eg3QBF : PCNF Eg3Var where
  prefixList := [(.x, true), (.y, true), (.u, false), (.a, true), (.b, true)]
  matrix := [
    [(.x, true), (.y, false), (.u, false), (.a, true)],
    [(.x, false), (.y, false), (.a, true)],
    [(.x, false), (.y, false), (.u, false), (.a, false)],
    [(.x, true), (.y, false), (.a, false)],
    [(.x, false), (.y, true), (.u, false), (.b, true)],
    [(.x, true), (.y, true), (.u, true), (.b, true)],
    [(.y, true), (.b, false)]
  ]

/-- `eg3QBF` is well-formed. -/
theorem eg3QBF_wellFormed : eg3QBF.WellFormed := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc l hl
    simp only [eg3QBF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> decide
  · intro c hc w ⟨ht, hf⟩
    simp only [eg3QBF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w <;> simp at ht hf

/-- Concrete 13-line `(clause, step)` list for Table 2 (`samplepaper.tex:704-716`). -/
@[expose] def eg3Steps : List (Clause Eg3Var × MResStep Eg3Var) :=
  let c1 : Clause Eg3Var := [(.x, true), (.y, false), (.a, true)]
  let c2 : Clause Eg3Var := [(.x, false), (.y, false), (.a, true)]
  let c3 : Clause Eg3Var := c1.resolvent c2 .x
  let c4 : Clause Eg3Var := [(.x, false), (.y, false), (.a, false)]
  let c5 : Clause Eg3Var := [(.x, true), (.y, false), (.a, false)]
  let c6 : Clause Eg3Var := c5.resolvent c4 .x
  let c7 : Clause Eg3Var := c3.resolvent c6 .a
  let c8 : Clause Eg3Var := [(.x, false), (.y, true), (.b, true)]
  let c9 : Clause Eg3Var := [(.x, true), (.y, true), (.b, true)]
  let c10 : Clause Eg3Var := c9.resolvent c8 .x
  let c11 : Clause Eg3Var := [(.y, true), (.b, false)]
  let c12 : Clause Eg3Var := c10.resolvent c11 .b
  let c13 : Clause Eg3Var := c12.resolvent c7 .y
  [ (c1, .axiomStep [(.x, true), (.y, false), (.u, false), (.a, true)]),
    (c2, .axiomStep [(.x, false), (.y, false), (.a, true)]),
    (c3, .resStep 0 1 .x),
    (c4, .axiomStep [(.x, false), (.y, false), (.u, false), (.a, false)]),
    (c5, .axiomStep [(.x, true), (.y, false), (.a, false)]),
    (c6, .resStep 4 3 .x),
    (c7, .resStep 2 5 .a),
    (c8, .axiomStep [(.x, false), (.y, true), (.u, false), (.b, true)]),
    (c9, .axiomStep [(.x, true), (.y, true), (.u, true), (.b, true)]),
    (c10, .resStep 8 7 .x),
    (c11, .axiomStep [(.y, true), (.b, false)]),
    (c12, .resStep 9 10 .b),
    (c13, .resStep 11 6 .y) ]

/-- The 13-line `MRes-T` refutation of `eg3QBF` constructed directly from `eg3Steps`. -/
@[expose] def eg3Refutation : List (MResRLine Eg3Var (tGraphRepr Eg3Var)) :=
  stepsToMResTLines eg3QBF eg3Steps

/-- Helper: check syntactic non-tautologicality of a finite `Eg3Var` clause by decision. -/
private def checkNonTautEg3 (c : Clause Eg3Var) : Bool :=
  !([Eg3Var.x, .y, .u, .a, .b].any fun w ↦ decide ((w, true) ∈ c) && decide ((w, false) ∈ c))

private theorem nonTaut_of_checkNonTautEg3 {c : Clause Eg3Var} (h : checkNonTautEg3 c = true) :
    ClauseNonTautological c := by
  intro w ⟨ht, hf⟩
  simp only [checkNonTautEg3, Bool.not_eq_true', List.any_eq_false, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h w (by cases w <;> simp) ⟨ht, hf⟩

/-- Helper: check that every literal in an `Eg3Var` clause is existential in `eg3QBF`. -/
private def checkAllExEg3 (c : Clause Eg3Var) : Bool :=
  c.all fun l ↦ decide (eg3QBF.isExistential l.1)

private theorem allEx_of_checkAllExEg3 {c : Clause Eg3Var} (h : checkAllExEg3 c = true) :
    ∀ l ∈ c, eg3QBF.isExistential l.1 := fun l hl ↦
  of_decide_eq_true (List.all_eq_true.1 h l hl)

/-- Helper: verify `a < i ∧ b < i` for every resolution step in `eg3Steps`. -/
private def checkEg3StepLt (k : Fin eg3Steps.length) : Bool :=
  match (eg3Steps[k.1]'k.2).2 with
  | .axiomStep _ => true
  | .resStep a b _ => decide (a < k.1 ∧ b < k.1)

private theorem checkEg3StepLt_all :
    (List.finRange eg3Steps.length).all checkEg3StepLt = true := rfl

/-- Helper: concrete evaluation of the `u`-strategy in `eg3Refutation` at any line `i < 13`. -/
private theorem eg3_eval_step (i : ℕ) (hi : i < eg3Steps.length) :
    let steps := eg3Steps.map Prod.snd
    let T := lineTGraph eg3QBF steps .u i (by simpa [steps] using hi)
    match (eg3Steps[i]'hi).2 with
    | .axiomStep c => T.eval = fun _ ↦ PCNF.falsifyingLit c .u
    | .resStep a b v =>
      ∃ (ha : a < i) (hb : b < i),
        (eg3QBF.ltQ v .u →
          T.eval = Strategy.ite v
            (lineTGraph eg3QBF steps .u b (by simp [steps]; omega)).eval
            (lineTGraph eg3QBF steps .u a (by simp [steps]; omega)).eval) ∧
        (eg3QBF.ltQ .u v →
          T.eval = Strategy.union
            (lineTGraph eg3QBF steps .u a (by simp [steps]; omega)).eval
            (lineTGraph eg3QBF steps .u b (by simp [steps]; omega)).eval) := by
  intro steps T
  rcases hst : (eg3Steps[i]'hi).2 with c | ⟨a, b, v⟩
  · funext α
    have hroot : T.nodes[i]'T.root_lt = .leaf (PCNF.falsifyingLit c .u) := by
      simp [T, lineTGraph, buildStepTDAG, steps, hst, stepToTNode]
    exact TGraph.evalNode_leaf hroot α
  · have hlt : a < i ∧ b < i := by
      have hc := List.all_eq_true.1 checkEg3StepLt_all ⟨i, hi⟩ (List.mem_finRange _)
      simpa [checkEg3StepLt, hst] using hc
    refine ⟨hlt.1, hlt.2, ?_, ?_⟩
    · intro hqv
      funext α
      have hroot : T.nodes[i]'T.root_lt = .ite v a b := by
        simp [T, lineTGraph, buildStepTDAG, steps, hst, stepToTNode, hlt.1, hlt.2, hqv]
      rw [TGraph.eval]
      simp only [T, lineTGraph_root]
      rw [TGraph.evalNode_ite hroot (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        lineTGraph_evalNode_eq eg3QBF steps .u α a (by simp [steps]; omega) i
          (by simpa [steps] using hi) (le_of_lt hlt.1),
        lineTGraph_evalNode_eq eg3QBF steps .u α b (by simp [steps]; omega) i
          (by simpa [steps] using hi) (le_of_lt hlt.2)]
      rfl
    · intro hqu
      have hnotlt : ¬ eg3QBF.ltQ v .u := Nat.not_lt_of_gt hqu
      funext α
      have hroot : T.nodes[i]'T.root_lt = .union a b := by
        simp [T, lineTGraph, buildStepTDAG, steps, hst, stepToTNode, hlt.1, hlt.2, hnotlt]
      rw [TGraph.eval]
      simp only [T, lineTGraph_root]
      rw [TGraph.evalNode_union hroot (by rw [lineTGraph_nodes_length]; omega)
          (by rw [lineTGraph_nodes_length]; omega),
        lineTGraph_evalNode_eq eg3QBF steps .u α a (by simp [steps]; omega) i
          (by simpa [steps] using hi) (le_of_lt hlt.1),
        lineTGraph_evalNode_eq eg3QBF steps .u α b (by simp [steps]; omega) i
          (by simpa [steps] using hi) (le_of_lt hlt.2)]
      rfl

/-- **Example 3 (Table 2, `samplepaper.tex:694-725`)**: `eg3Refutation` is a valid
13-line `MRes-T` refutation of `eg3QBF`. -/
theorem exp_mresT : MResTRefutation eg3QBF eg3Refutation := by
  refine ⟨?_, by simp [eg3Refutation, stepsToMResTLines, eg3Steps], ?_⟩
  · intro i hi
    have hi' : i < eg3Steps.length := by simpa [eg3Refutation] using hi
    let steps := eg3Steps.map Prod.snd
    have hget : ∀ k (hk : k < eg3Steps.length),
        eg3Refutation[k]'(by simpa [eg3Refutation] using hk) =
          ⟨(eg3Steps[k]'hk).1, fun w ↦ lineTGraph eg3QBF steps w k (by simpa [steps] using hk),
            (eg3Steps[k]'hk).2⟩ := fun k hk ↦ by
      simp [eg3Refutation, stepsToMResTLines, steps]
    -- Compute the concrete `T`-strategies for lines 2, 5, 9, 10 needed at the two `#` steps (6, 11)
    have hT0 : (lineTGraph eg3QBF steps .u 0 (by simp [steps, eg3Steps])).eval =
        fun _ ↦ some true := by
      have h := eg3_eval_step 0 (by simp [eg3Steps])
      simpa [steps, eg3Steps, PCNF.falsifyingLit_eq_ite] using h
    have hT1 : (lineTGraph eg3QBF steps .u 1 (by simp [steps, eg3Steps])).eval =
        fun _ ↦ none := by
      have h := eg3_eval_step 1 (by simp [eg3Steps])
      simpa [steps, eg3Steps, PCNF.falsifyingLit_eq_ite] using h
    have hT2 : (lineTGraph eg3QBF steps .u 2 (by simp [steps, eg3Steps])).eval =
        Strategy.ite .x (fun _ ↦ none) (fun _ ↦ some true) := by
      have h := eg3_eval_step 2 (by simp [eg3Steps])
      have hs2 : (eg3Steps[2]'(by simp [eg3Steps])).2 = .resStep 0 1 .x := rfl
      rw [hs2] at h
      obtain ⟨_, _, hite, _⟩ := h
      exact (hite (by decide)).trans (by rw [hT0, hT1])
    have hT3 : (lineTGraph eg3QBF steps .u 3 (by simp [steps, eg3Steps])).eval =
        fun _ ↦ some true := by
      have h := eg3_eval_step 3 (by simp [eg3Steps])
      simpa [steps, eg3Steps, PCNF.falsifyingLit_eq_ite] using h
    have hT4 : (lineTGraph eg3QBF steps .u 4 (by simp [steps, eg3Steps])).eval =
        fun _ ↦ none := by
      have h := eg3_eval_step 4 (by simp [eg3Steps])
      simpa [steps, eg3Steps, PCNF.falsifyingLit_eq_ite] using h
    have hT5 : (lineTGraph eg3QBF steps .u 5 (by simp [steps, eg3Steps])).eval =
        Strategy.ite .x (fun _ ↦ some true) (fun _ ↦ none) := by
      have h := eg3_eval_step 5 (by simp [eg3Steps])
      have hs5 : (eg3Steps[5]'(by simp [eg3Steps])).2 = .resStep 4 3 .x := rfl
      rw [hs5] at h
      obtain ⟨_, _, hite, _⟩ := h
      exact (hite (by decide)).trans (by rw [hT3, hT4])
    have hT10 : (lineTGraph eg3QBF steps .u 10 (by simp [steps, eg3Steps])).eval =
        fun _ ↦ none := by
      have h := eg3_eval_step 10 (by simp [eg3Steps])
      simpa [steps, eg3Steps, PCNF.falsifyingLit_eq_ite] using h
    have hstepEval := eg3_eval_step i hi'
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · -- Line 0 (L1): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 0 hi']; rfl), hget 0 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 1 (L2): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 1 hi']; rfl), hget 1 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 2 (L3): res(0, 1, x)
      rw [mresRLineValid_resStep_iff (by rw [hget 2 hi']; rfl), hget 2 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 0 (by simp [eg3Steps])]; decide,
        by rw [hget 1 (by simp [eg3Steps])]; decide,
        by rw [hget 0 (by simp [eg3Steps]), hget 1 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, hite, _⟩ := hstepEval
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      rw [hget 0 (by simp [eg3Steps]), hget 1 (by simp [eg3Steps])]
      exact hite hlt
    · -- Line 3 (L4): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 3 hi']; rfl), hget 3 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 4 (L5): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 4 hi']; rfl), hget 4 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 5 (L6): res(4, 3, x)
      rw [mresRLineValid_resStep_iff (by rw [hget 5 hi']; rfl), hget 5 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 4 (by simp [eg3Steps])]; decide,
        by rw [hget 3 (by simp [eg3Steps])]; decide,
        by rw [hget 4 (by simp [eg3Steps]), hget 3 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, hite, _⟩ := hstepEval
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      rw [hget 4 (by simp [eg3Steps]), hget 3 (by simp [eg3Steps])]
      exact hite hlt
    · -- Line 6 (L7): res(2, 5, a), `#` union step
      rw [mresRLineValid_resStep_iff (by rw [hget 6 hi']; rfl), hget 6 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 2 (by simp [eg3Steps])]; decide,
        by rw [hget 5 (by simp [eg3Steps])]; decide,
        by rw [hget 2 (by simp [eg3Steps]), hget 5 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, _, hunion⟩ := hstepEval
      refine ⟨fun hlt ↦ absurd hlt (by decide), fun hgt ↦ ?_⟩
      rw [hget 2 (by simp [eg3Steps]), hget 5 (by simp [eg3Steps])]
      refine ⟨?_, hunion hgt⟩
      intro α
      simp only [tGraphRepr_eval, hT2, hT5, Strategy.ite_apply]
      cases α .x <;> simp
    · -- Line 7 (L8): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 7 hi']; rfl), hget 7 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 8 (L9): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 8 hi']; rfl), hget 8 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 9 (L10): res(8, 7, x)
      rw [mresRLineValid_resStep_iff (by rw [hget 9 hi']; rfl), hget 9 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 8 (by simp [eg3Steps])]; decide,
        by rw [hget 7 (by simp [eg3Steps])]; decide,
        by rw [hget 8 (by simp [eg3Steps]), hget 7 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, hite, _⟩ := hstepEval
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      rw [hget 8 (by simp [eg3Steps]), hget 7 (by simp [eg3Steps])]
      exact hite hlt
    · -- Line 10 (L11): axiom
      rw [mresRLineValid_axiomStep_iff (by rw [hget 10 hi']; rfl), hget 10 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by simp [eg3QBF],
        by simp [eg3Steps, eg3QBF, PCNF.existentialSubclause_eq_filter, PCNF.isExistential_iff_mem],
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simpa [eg3Steps, steps] using hstepEval
    · -- Line 11 (L12): res(9, 10, b), `#` union step with trivial `*`
      rw [mresRLineValid_resStep_iff (by rw [hget 11 hi']; rfl), hget 11 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 9 (by simp [eg3Steps])]; decide,
        by rw [hget 10 (by simp [eg3Steps])]; decide,
        by rw [hget 9 (by simp [eg3Steps]), hget 10 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, _, hunion⟩ := hstepEval
      refine ⟨fun hlt ↦ absurd hlt (by decide), fun hgt ↦ ?_⟩
      rw [hget 9 (by simp [eg3Steps]), hget 10 (by simp [eg3Steps])]
      refine ⟨?_, hunion hgt⟩
      rw [tGraphRepr_eval, tGraphRepr_eval, hT10]
      exact Strategy.consistent_const_none_right _
    · -- Line 12 (L13): res(11, 6, y), final empty clause
      rw [mresRLineValid_resStep_iff (by rw [hget 12 hi']; rfl), hget 12 hi']
      refine ⟨nonTaut_of_checkNonTautEg3 rfl, allEx_of_checkAllExEg3 rfl,
        by omega, by omega, by decide,
        by rw [hget 11 (by simp [eg3Steps])]; decide,
        by rw [hget 6 (by simp [eg3Steps])]; decide,
        by rw [hget 11 (by simp [eg3Steps]), hget 6 (by simp [eg3Steps])]; rfl,
        fun w hw ↦ ?_⟩
      cases w <;> simp [eg3QBF, PCNF.isUniversal_iff_mem] at hw
      simp only [eg3Steps, List.getElem_cons_succ, List.getElem_cons_zero] at hstepEval
      obtain ⟨_, _, hite, _⟩ := hstepEval
      refine ⟨fun hlt ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      rw [hget 11 (by simp [eg3Steps]), hget 6 (by simp [eg3Steps])]
      exact hite hlt
    · simp only [eg3Steps, List.length_cons, List.length_nil] at hi'; omega
  · rw [List.getLast_eq_getElem]
    have hlen : eg3Refutation.length = 13 := rfl
    simp only [hlen]
    rfl

end Example3

end Papers.arxiv_2112_11044
