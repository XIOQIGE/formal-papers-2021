module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manolis Pitsikalis, Alexei Lisitsa, Shan
   Luo, "Representation and Processing of Instantaneous and Durative Temporal Phenomena",
   arXiv:2108.13365, https://arxiv.org/abs/2108.13365. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2108_13365.BeforeAlgorithm
public import Papers.arxiv_2108_13365.StateAlgorithms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Stream Execution Semantics, Topological Evaluation Order, Kleene Unknown Status & Window Pruning

This module formalizes Section 4.1 (`sec:exsemantics`, Algorithm 1 `alg:querying`,
`main.tex` lines 468–680) of *Representation and Processing of
Instantaneous and Durative Temporal Phenomena* (`arXiv:2108.13365`) under standard Lean axioms,
reusing `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort` and `Cslib.Logics.Kleene.Basic`.

## Main definitions

* `Papers.arxiv_2108_13365.Program`: finite set of event, state, and dynamic definitions with
  dependency relation `Program.DependsOn` and precedence adjacency list `Program.evalAdj`
  (Section 4.1.1, lines 270, 481–484).
* `Papers.arxiv_2108_13365.Program.levelInOrder`: exact dependency-level stratification (level 0
  = input phenomena; level `k + 1` depends on at least one level-`k` phenomenon).
* `Papers.arxiv_2108_13365.Program.evalProgramInOrder`: bottom-up single-pass evaluation along a
  topological order (Algorithm 1, lines 494–502).
* `Papers.arxiv_2108_13365.TimeWindow`, `Papers.arxiv_2108_13365.EvalStatus`
  (`Cslib.Logic.Kleene.Value`), `Papers.arxiv_2108_13365.unknownBeforeII`,
  `Papers.arxiv_2108_13365.pruneWorkingMemory`: sliding windows, three-valued validity status,
  the five incomplete-interval rules (lines 671–678), and working-memory redundancy pruning
  (lines 504–506, 512, 680).

## Main results

* `Papers.arxiv_2108_13365.Program.isTopologicalOrder_evalOrder_iff` and
  `Papers.arxiv_2108_13365.Program.topologicalSort_gives_validEvalOrder`: `CslibFrontier`
  topological sort computes a valid evaluation order `n(A) < n(B) → ¬ DependsOn A B` iff `G_d` is
  acyclic (line 484).
* `Papers.arxiv_2108_13365.Program.levelInOrder_eq_zero_iff`,
  `Papers.arxiv_2108_13365.Program.levelInOrder_lt_of_dependsOn`, and
  `Papers.arxiv_2108_13365.Program.exists_dep_prev_level`: exact level-stratification properties
  (line 484).
* `Papers.arxiv_2108_13365.Program.evalProgramInOrder_satisfies`,
  `Papers.arxiv_2108_13365.Program.evalProgram_unique`, and
  `Papers.arxiv_2108_13365.Program.evalProgramInOrder_isWellFormed`: existence, uniqueness, and
  disjointness preservation of stratified model semantics for acyclic programs.
* `Papers.arxiv_2108_13365.maxRange_stream_extension_inertia`: persistence and future closure
  of `φ ↣ ψ` intervals across stream extensions (line 514).
* `Papers.arxiv_2108_13365.beforeII_end_ge_add_two` and
  `Papers.arxiv_2108_13365.beforeIP_instant_domain_discrepancy`: domain tightness for interval
  `ψ` and counterexample to `D_{t_∘} = [t + 2, ∞)` for instantaneous `ψ` (line 673).
* `Papers.arxiv_2108_13365.beforeII_pruning_soundness`: soundness of pruning redundant
  intervals in Algorithm 1 with respect to all future detections overlapping the next window.
-/

public section

namespace Papers.arxiv_2108_13365

open scoped List

universe u v w

/-! ### Section 4.1.1: Phenomenon Programs & Dependency DAG (`lines 270, 481–484`) -/

/-- A temporal phenomena definition program mapping each phenomenon symbol either to `none` (an
input phenomenon provided by the stream) or `some φ` (its defining formula). -/
@[ext]
structure Program (E : Type u) (S : Type v) (D : Type w) where
  /-- Event definitions `event e : φ.` (`none` for input events). -/
  eventBody : E → Option (InstantFormula E S)
  /-- State definitions `state s : φ.` (`none` for input states). -/
  stateBody : S → Option (StateFormula E S)
  /-- Dynamic phenomenon definitions `dynamic d : φ.` (`none` for input dynamic phenomena). -/
  dynamicBody : D → Option (DynamicFormula E S D)

namespace Program

variable {E : Type u} {S : Type v} {D : Type w}

/-- Direct list of phenomena appearing as subformulae in the definition of `p` (`[]` for inputs). -/
def depsOf (prog : Program E S D) : Phenomenon E S D → List (Phenomenon E S D)
  | .event e => (prog.eventBody e).elim [] InstantFormula.deps
  | .state s => (prog.stateBody s).elim [] StateFormula.deps
  | .dynamic d => (prog.dynamicBody d).elim [] DynamicFormula.deps

@[simp] theorem depsOf_event (prog : Program E S D) (e : E) :
    prog.depsOf (.event e) = (prog.eventBody e).elim [] InstantFormula.deps := by rfl

@[simp] theorem depsOf_state (prog : Program E S D) (s : S) :
    prog.depsOf (.state s) = (prog.stateBody s).elim [] StateFormula.deps := by rfl

@[simp] theorem depsOf_dynamic (prog : Program E S D) (d : D) :
    prog.depsOf (.dynamic d) = (prog.dynamicBody d).elim [] DynamicFormula.deps := by rfl

/-- Dependency relation `(A, B) ∈ D` of `G_d = (E, D)` (lines 270, 484): `A` directly depends on
`B` iff `B` occurs as a subformula in the definition of `A`. -/
def DependsOn (prog : Program E S D) (A B : Phenomenon E S D) : Prop :=
  B ∈ prog.depsOf A

theorem dependsOn_iff (prog : Program E S D) (A B : Phenomenon E S D) :
    prog.DependsOn A B ↔ B ∈ prog.depsOf A := by
  rfl

/-- Evaluation-precedence adjacency list over a vertex listing `vs`: edge `B → A` iff `A` depends
on `B`, so `B` must be evaluated before `A`. -/
def evalAdj [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (vs : List (Phenomenon E S D))
    (B : Phenomenon E S D) : List (Phenomenon E S D) :=
  vs.filter fun A => decide (B ∈ prog.depsOf A)

/-- `Edge (prog.evalAdj vs) B A` holds iff `A` depends on `B` (when `vs` lists all phenomena). -/
theorem edge_evalAdj_iff [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs : List (Phenomenon E S D)}
    (hvs : ∀ p, p ∈ vs) (B A : Phenomenon E S D) :
    Cslib.Algorithms.Lean.DFS.Edge (prog.evalAdj vs) B A ↔ prog.DependsOn A B := by
  simp only [Cslib.Algorithms.Lean.DFS.Edge, evalAdj, List.mem_filter, hvs A, true_and,
    decide_eq_true_eq, dependsOn_iff]

/-- A valid evaluation order `n : E → ℕ` (line 484): `n(A) < n(B) → (A, B) ∉ D`. -/
def IsValidEvalOrder (prog : Program E S D) (n : Phenomenon E S D → ℕ) : Prop :=
  ∀ A B, n A < n B → ¬ prog.DependsOn A B

private lemma transGen_swap {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen (fun x y => r y x) a b) :
    Relation.TransGen r b a := by
  induction h with
  | single hxy => exact Relation.TransGen.single hxy
  | tail _ hbc ih => exact Relation.TransGen.head hbc ih

/-- Acyclicity of the precedence graph `evalAdj vs` is equivalent to acyclicity of `DependsOn`. -/
theorem acyclic_evalAdj_iff [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs) :
    Relation.Acyclic (Cslib.Algorithms.Lean.DFS.Edge (prog.evalAdj vs)) ↔
      Relation.Acyclic prog.DependsOn := by
  have heq : Cslib.Algorithms.Lean.DFS.Edge (prog.evalAdj vs) =
      fun B A => prog.DependsOn A B := by
    funext B A
    exact propext (edge_evalAdj_iff prog hvs B A)
  rw [heq]
  constructor
  · intro h
    refine ⟨fun v hv => h.irrefl v ?_⟩
    exact transGen_swap (r := fun x y => prog.DependsOn y x) hv
  · intro h
    refine ⟨fun v hv => h.irrefl v ?_⟩
    exact transGen_swap (r := prog.DependsOn) hv

/-- **Topological Sort Characterization (Section 4.1.1, line 484)**:
`CslibFrontier`'s `topologicalSort` produces a valid topological evaluation order for `prog` if
and only if `prog.DependsOn` is acyclic. -/
theorem isTopologicalOrder_evalOrder_iff [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs) :
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs)
      (Cslib.Algorithms.Lean.DFS.topologicalSort (prog.evalAdj vs) vs) ↔
      Relation.Acyclic prog.DependsOn := by
  rw [Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff hvs,
    acyclic_evalAdj_iff prog hvs]

private lemma idxOf_lt_of_sublist_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, l.Nodup → [a, b] <+ l → l.idxOf a < l.idxOf b
  | [], _, _, _, h => by simp at h
  | x :: l, a, b, hl, h => by
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, hrl⟩
    · have ha : x ≠ a := fun hxa => hl.1 (hxa ▸ h.subset List.mem_cons_self)
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ h.subset (by simp))
      rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist_nodup hl.2 h)
    · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
      subst hxa
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ List.singleton_sublist.1 hrl)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
      exact Nat.succ_pos _

/-- Any topological order `l` of `prog.evalAdj vs` induces a numbering `n(p) = l.idxOf p` that is
both a valid evaluation order (`n(A) < n(B) → ¬ DependsOn A B`) and strictly dependency-monotone
(`DependsOn A B → n(B) < n(A)`). -/
theorem idxOf_strict_and_valid_of_isTopologicalOrder [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l) :
    (∀ A B, prog.DependsOn A B → l.idxOf B < l.idxOf A) ∧
    prog.IsValidEvalOrder (fun p => l.idxOf p) := by
  have hstrict : ∀ A B, prog.DependsOn A B → l.idxOf B < l.idxOf A := by
    intro A B hdep
    have hedge : Cslib.Algorithms.Lean.DFS.Edge (prog.evalAdj vs) B A :=
      (edge_evalAdj_iff prog hvs B A).mpr hdep
    exact idxOf_lt_of_sublist_nodup hl.nodup (hl.sublist B A hedge)
  exact ⟨hstrict, fun A B hlt hdep => lt_asymm hlt (hstrict A B hdep)⟩

/-- **Existence of Valid Evaluation Numbering from `topologicalSort`** (line 484):
if `prog.DependsOn` is acyclic, indexing into `CslibFrontier`'s `topologicalSort` gives a
computable injective valid evaluation order. -/
theorem topologicalSort_gives_validEvalOrder [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hacyc : Relation.Acyclic prog.DependsOn) :
    let l := Cslib.Algorithms.Lean.DFS.topologicalSort (prog.evalAdj vs) vs
    (∀ A B, prog.DependsOn A B → l.idxOf B < l.idxOf A) ∧
    prog.IsValidEvalOrder (fun p => l.idxOf p) := by
  have hl := (isTopologicalOrder_evalOrder_iff prog hvs).mpr hacyc
  exact idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl

/-- **Acyclicity Equivalence for Finite Programs** (line 484):
a finite phenomenon program is acyclic iff it admits a strictly dependency-decreasing evaluation
numbering `n : Phenomenon E S D → ℕ`. -/
theorem acyclic_iff_exists_strictEvalOrder
    (prog : Program E S D) {vs : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs) :
    Relation.Acyclic prog.DependsOn ↔
      ∃ n : Phenomenon E S D → ℕ, ∀ A B, prog.DependsOn A B → n B < n A := by
  classical
  constructor
  · intro hacyc
    exact ⟨fun p => (Cslib.Algorithms.Lean.DFS.topologicalSort (prog.evalAdj vs) vs).idxOf p,
      (topologicalSort_gives_validEvalOrder prog hvs hacyc).1⟩
  · rintro ⟨n, hstrict⟩
    refine ⟨fun v hv => ?_⟩
    have key : ∀ a b, Relation.TransGen prog.DependsOn a b → n b < n a := by
      intro a b hab
      induction hab with
      | single h => exact hstrict _ _ h
      | tail _ hbc ih => exact lt_trans (hstrict _ _ hbc) ih
    exact lt_irrefl _ (key v v hv)

/-! ### Exact Level Stratification Along a Topological Order (line 484) -/

/-- Compute the exact dependency level of a phenomenon by recursion along a topological order `l`:
`0` if it has no dependencies, and `1 + max_{B ∈ depsOf A} level B` otherwise. -/
def levelStep [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (lvl : Phenomenon E S D → ℕ) (A : Phenomenon E S D) :
    Phenomenon E S D → ℕ :=
  fun x =>
    if x = A then
      match prog.depsOf A with
      | [] => 0
      | d :: ds => 1 + (d :: ds).foldl (fun acc B => max acc (lvl B)) (lvl d)
    else lvl x

/-- Dependency level function computed in a single pass along a topological order `l`. -/
def levelInOrder [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (l : List (Phenomenon E S D)) : Phenomenon E S D → ℕ :=
  l.foldl (levelStep prog) (fun _ => 0)

private lemma foldl_max_spec {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc b => max acc (f b)) init ∧
    (∀ b ∈ xs, f b ≤ xs.foldl (fun acc b => max acc (f b)) init) ∧
    (xs.foldl (fun acc b => max acc (f b)) init = init ∨
      ∃ b ∈ xs, xs.foldl (fun acc b => max acc (f b)) init = f b) := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil, Or.inl rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases ih (max init (f a)) with ⟨hinit, hmem, hach⟩
    refine ⟨le_trans (le_max_left _ _) hinit, fun b hb => ?_, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hr
      · exact le_trans (le_max_right _ _) hinit
      · exact hmem b hr
    · rcases hach with heq | ⟨b, hb, heq⟩
      · rcases max_choice init (f a) with hmax | hmax
        · left; rw [heq, hmax]
        · right; exact ⟨a, List.mem_cons_self, by rw [heq, hmax]⟩
      · right; exact ⟨b, List.mem_cons_of_mem a hb, heq⟩

private lemma foldl_levelStep_unchanged [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (l : List (Phenomenon E S D)) (lvl : Phenomenon E S D → ℕ)
    {x : Phenomenon E S D} (hx : x ∉ l) :
    l.foldl (levelStep prog) lvl x = lvl x := by
  induction l generalizing lvl with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.foldl_cons, ih _ hx.2, levelStep]
    simp [hx.1]

private lemma levelInOrder_eq_formula [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    (A : Phenomenon E S D) :
    levelInOrder prog l A =
      match prog.depsOf A with
      | [] => 0
      | d :: ds =>
        1 + (d :: ds).foldl (fun acc B => max acc (levelInOrder prog l B))
          (levelInOrder prog l d) := by
  have hmemA : A ∈ l := hl.mem A
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hmemA
  have hnd : (pre ++ A :: suf).Nodup := hl.nodup
  rw [List.nodup_append] at hnd
  have hA_not_suf : A ∉ suf := (List.nodup_cons.mp hnd.2.1).1
  have hdeps_in_pre : ∀ B ∈ prog.depsOf A, B ∈ pre ∧ B ∉ A :: suf := by
    intro B hB
    have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 A B hB
    have hB_mem : B ∈ pre ++ A :: suf := hl.mem B
    have hne : B ≠ A := by
      intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
    have hnot_suf : B ∉ suf := by
      intro hBsuf
      have hsub : [A, B] <+ pre ++ A :: suf :=
        (List.Sublist.cons_cons A (List.singleton_sublist.mpr hBsuf)).trans
          (List.sublist_append_right pre (A :: suf))
      have hgt := idxOf_lt_of_sublist_nodup hl.nodup hsub
      exact lt_asymm hlt hgt
    have hB_pre : B ∈ pre := by
      rcases List.mem_append.mp hB_mem with hp | hs
      · exact hp
      · rcases List.mem_cons.mp hs with rfl | hBs
        · exact absurd rfl hne
        · exact absurd hBs hnot_suf
    exact ⟨hB_pre, by simp [hne, hnot_suf]⟩
  have hagree : ∀ B ∈ prog.depsOf A,
      pre.foldl (levelStep prog) (fun _ => 0) B =
        levelInOrder prog (pre ++ A :: suf) B := by
    intro B hB
    unfold levelInOrder
    rw [List.foldl_append]
    exact (foldl_levelStep_unchanged prog (A :: suf) _ (hdeps_in_pre B hB).2).symm
  conv_lhs =>
    unfold levelInOrder
    rw [List.foldl_append, List.foldl_cons, foldl_levelStep_unchanged prog suf _ hA_not_suf]
    simp only [levelStep, ↓reduceIte]
  cases hdeps : prog.depsOf A with
  | nil => rfl
  | cons d ds =>
    dsimp
    congr 1
    have hagree' : ∀ B ∈ d :: ds,
        pre.foldl (levelStep prog) (fun _ => 0) B =
          levelInOrder prog (pre ++ A :: suf) B :=
      fun B hB => hagree B (hdeps ▸ hB)
    have hfold : ∀ (l' : List (Phenomenon E S D)) (init1 init2 : ℕ),
        init1 = init2 →
        (∀ B ∈ l', pre.foldl (levelStep prog) (fun _ => 0) B =
          levelInOrder prog (pre ++ A :: suf) B) →
        l'.foldl (fun acc B => max acc (pre.foldl (levelStep prog) (fun _ => 0) B)) init1 =
        l'.foldl (fun acc B => max acc (levelInOrder prog (pre ++ A :: suf) B)) init2 := by
      intro l'
      induction l' with
      | nil => intro init1 init2 h _; exact h
      | cons b bs ih =>
        intro init1 init2 h hB
        simp only [List.foldl_cons]
        exact ih _ _ (by rw [h, hB b List.mem_cons_self])
          (fun x hx => hB x (List.mem_cons_of_mem b hx))
    exact hfold (d :: ds) _ _ (hagree' d List.mem_cons_self) hagree'

/-- **Level-0 Characterization (Section 4.1.1, line 484)**: a phenomenon lies in level 0 iff it
has no dependencies (i.e. it is an input phenomenon or constant-body phenomenon). -/
theorem levelInOrder_eq_zero_iff [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    (A : Phenomenon E S D) :
    levelInOrder prog l A = 0 ↔ prog.depsOf A = [] := by
  rw [levelInOrder_eq_formula prog hvs hl A]
  cases prog.depsOf A with
  | nil => simp
  | cons d ds => simp

/-- **Strict Level Monotonicity (Section 4.1.1, line 484)**: every dependency `B` of `A` lies at a
strictly lower level than `A`. -/
theorem levelInOrder_lt_of_dependsOn [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    {A B : Phenomenon E S D} (hdep : prog.DependsOn A B) :
    levelInOrder prog l B < levelInOrder prog l A := by
  rw [levelInOrder_eq_formula prog hvs hl A]
  rw [dependsOn_iff] at hdep
  cases hdeps : prog.depsOf A with
  | nil => rw [hdeps] at hdep; exact absurd hdep List.not_mem_nil
  | cons d ds =>
    rw [hdeps] at hdep
    change levelInOrder prog l B <
      1 + (d :: ds).foldl (fun acc B => max acc (levelInOrder prog l B)) (levelInOrder prog l d)
    have hle := (foldl_max_spec (levelInOrder prog l) (d :: ds) (levelInOrder prog l d)).2.1 B hdep
    rw [Nat.add_comm]
    exact Nat.lt_succ_of_le hle

/-- **Tight Previous-Level Dependency (Section 4.1.1, line 484)**: every phenomenon at level `k + 1`
has at least one direct dependency at level `k`. -/
theorem exists_dep_prev_level [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    {A : Phenomenon E S D} {k : ℕ} (hlvl : levelInOrder prog l A = k + 1) :
    ∃ B : Phenomenon E S D, prog.DependsOn A B ∧ levelInOrder prog l B = k := by
  rw [levelInOrder_eq_formula prog hvs hl A] at hlvl
  cases hdeps : prog.depsOf A with
  | nil =>
    rw [hdeps] at hlvl
    change 0 = k + 1 at hlvl
    exact absurd hlvl (Nat.succ_ne_zero k).symm
  | cons d ds =>
    rw [hdeps] at hlvl
    change 1 + (d :: ds).foldl (fun acc B => max acc (levelInOrder prog l B))
      (levelInOrder prog l d) = k + 1 at hlvl
    have hach := (foldl_max_spec (levelInOrder prog l) (d :: ds) (levelInOrder prog l d)).2.2
    rcases hach with heq | ⟨B, hB, heq⟩
    · rw [heq, Nat.add_comm] at hlvl
      refine ⟨d, ?_, Nat.succ.inj hlvl⟩
      rw [dependsOn_iff, hdeps]
      exact List.mem_cons_self
    · rw [heq, Nat.add_comm] at hlvl
      refine ⟨B, ?_, Nat.succ.inj hlvl⟩
      rw [dependsOn_iff, hdeps]
      exact hB

/-! ### Stratified Model Evaluation (Algorithm 1, lines 488–503) -/

/-- A model `M` satisfies program `prog` over input stream model `M₀` iff `M` agrees with `M₀` on
all input phenomena and evaluates every user-defined phenomenon according to its defining formula.
-/
def ModelSatisfiesProgram (M M₀ : Model E S D) (prog : Program E S D) : Prop :=
  (∀ e : E, match prog.eventBody e with
    | none => M.vInstant e = M₀.vInstant e
    | some φ => M.vInstant e = evalInstant M φ) ∧
  (∀ s : S, match prog.stateBody s with
    | none => M.vState s = M₀.vState s
    | some φ => M.vState s = evalState M φ) ∧
  (∀ d : D, match prog.dynamicBody d with
    | none => M.vDynamic d = M₀.vDynamic d
    | some φ => M.vDynamic d = evalDynamic M φ)

theorem modelSatisfiesProgram_iff (M M₀ : Model E S D) (prog : Program E S D) :
    ModelSatisfiesProgram M M₀ prog ↔
      (∀ e : E, match prog.eventBody e with
        | none => M.vInstant e = M₀.vInstant e
        | some φ => M.vInstant e = evalInstant M φ) ∧
      (∀ s : S, match prog.stateBody s with
        | none => M.vState s = M₀.vState s
        | some φ => M.vState s = evalState M φ) ∧
      (∀ d : D, match prog.dynamicBody d with
        | none => M.vDynamic d = M₀.vDynamic d
        | some φ => M.vDynamic d = evalDynamic M φ) := by
  rfl

/-- Single assertion step of Algorithm 1 (lines 497–500): evaluates phenomenon `p` in current
working-memory model `M` and asserts its detections into `M`. -/
def assertPhenomenon [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (M : Model E S D) : Phenomenon E S D → Model E S D
  | .event e =>
    match prog.eventBody e with
    | none => M
    | some φ =>
      { M with vInstant := fun e' => if e' = e then evalInstant M φ else M.vInstant e' }
  | .state s =>
    match prog.stateBody s with
    | none => M
    | some φ =>
      { M with vState := fun s' => if s' = s then evalState M φ else M.vState s' }
  | .dynamic d =>
    match prog.dynamicBody d with
    | none => M
    | some φ =>
      { M with vDynamic := fun d' => if d' = d then evalDynamic M φ else M.vDynamic d' }

/-- Single-pass bottom-up evaluation of program `prog` along an evaluation order `l`
(Algorithm 1, lines 494–502). -/
def evalProgramInOrder [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (l : List (Phenomenon E S D)) (M₀ : Model E S D) : Model E S D :=
  l.foldl (assertPhenomenon prog) M₀

/-- Agreement of two models on all phenomena in a dependency list. -/
def ModelsAgreeOn (M₁ M₂ : Model E S D) (ps : List (Phenomenon E S D)) : Prop :=
  (∀ e : E, Phenomenon.event e ∈ ps → M₁.vInstant e = M₂.vInstant e) ∧
  (∀ s : S, Phenomenon.state s ∈ ps → M₁.vState s = M₂.vState s) ∧
  (∀ d : D, Phenomenon.dynamic d ∈ ps → M₁.vDynamic d = M₂.vDynamic d)

private lemma modelsAgreeOn_append_left {M₁ M₂ : Model E S D}
    {ps₁ ps₂ : List (Phenomenon E S D)} (h : ModelsAgreeOn M₁ M₂ (ps₁ ++ ps₂)) :
    ModelsAgreeOn M₁ M₂ ps₁ :=
  ⟨fun e he => h.1 e (List.mem_append_left ps₂ he),
   fun s hs => h.2.1 s (List.mem_append_left ps₂ hs),
   fun d hd => h.2.2 d (List.mem_append_left ps₂ hd)⟩

private lemma modelsAgreeOn_append_right {M₁ M₂ : Model E S D}
    {ps₁ ps₂ : List (Phenomenon E S D)} (h : ModelsAgreeOn M₁ M₂ (ps₁ ++ ps₂)) :
    ModelsAgreeOn M₁ M₂ ps₂ :=
  ⟨fun e he => h.1 e (List.mem_append_right ps₁ he),
   fun s hs => h.2.1 s (List.mem_append_right ps₁ hs),
   fun d hd => h.2.2 d (List.mem_append_right ps₁ hd)⟩

mutual
  private lemma evalInstant_congr {M₁ M₂ : Model E S D} :
      ∀ (φ : InstantFormula E S),
        ModelsAgreeOn M₁ M₂ (φ.deps (D := D)) → evalInstant M₁ φ = evalInstant M₂ φ
    | .atom p, h => by
      simp only [InstantFormula.deps_atom] at h
      simp only [evalInstant_atom]
      exact h.1 p List.mem_cons_self
    | .neg φ, h => by
      simp only [InstantFormula.deps_neg] at h
      simp only [evalInstant_neg]
      exact congrArg compl (evalInstant_congr φ h)
    | .and φ ψ, h => by
      simp only [InstantFormula.deps_and] at h
      simp only [evalInstant_and]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .or φ ψ, h => by
      simp only [InstantFormula.deps_or] at h
      simp only [evalInstant_or]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .start φ, h => by
      simp only [InstantFormula.deps_start] at h
      simp only [evalInstant_start]
      exact congrArg startSet (evalState_congr φ h)
    | .endOf φ, h => by
      simp only [InstantFormula.deps_endOf] at h
      simp only [evalInstant_endOf]
      exact congrArg endSet (evalState_congr φ h)

  private lemma evalState_congr {M₁ M₂ : Model E S D} :
      ∀ (φ : StateFormula E S),
        ModelsAgreeOn M₁ M₂ (φ.deps (D := D)) → evalState M₁ φ = evalState M₂ φ
    | .atom p, h => by
      simp only [StateFormula.deps_atom] at h
      simp only [evalState_atom]
      exact h.2.1 p List.mem_cons_self
    | .maxRange φ ψ, h => by
      simp only [StateFormula.deps_maxRange] at h
      simp only [evalState_maxRange]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .tUnion φ ψ, h => by
      simp only [StateFormula.deps_tUnion] at h
      simp only [evalState_tUnion]
      rw [evalState_congr φ (modelsAgreeOn_append_left h),
        evalState_congr ψ (modelsAgreeOn_append_right h)]
    | .tInter φ ψ, h => by
      simp only [StateFormula.deps_tInter] at h
      simp only [evalState_tInter]
      rw [evalState_congr φ (modelsAgreeOn_append_left h),
        evalState_congr ψ (modelsAgreeOn_append_right h)]
    | .tDiff φ ψ, h => by
      simp only [StateFormula.deps_tDiff] at h
      simp only [evalState_tDiff]
      rw [evalState_congr φ (modelsAgreeOn_append_left h),
        evalState_congr ψ (modelsAgreeOn_append_right h)]
end

mutual
  private lemma evalInterval_congr {M₁ M₂ : Model E S D} :
      ∀ (φ : IntervalFormula E S D),
        ModelsAgreeOn M₁ M₂ φ.deps → evalInterval M₁ φ = evalInterval M₂ φ
    | .state φ, h => by
      simp only [IntervalFormula.deps_state] at h
      simp only [evalInterval_state]
      exact evalState_congr φ h
    | .dynamic φ, h => by
      simp only [IntervalFormula.deps_dynamic] at h
      simp only [evalInterval_dynamic]
      exact evalDynamic_congr φ h

  private lemma evalDynamic_congr {M₁ M₂ : Model E S D} :
      ∀ (φ : DynamicFormula E S D),
        ModelsAgreeOn M₁ M₂ φ.deps → evalDynamic M₁ φ = evalDynamic M₂ φ
    | .atom p, h => by
      simp only [DynamicFormula.deps_atom] at h
      simp only [evalDynamic_atom]
      exact h.2.2 p List.mem_cons_self
    | .meets φ ψ, h => by
      simp only [DynamicFormula.deps_meets] at h
      simp only [evalDynamic_meets]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .overlaps φ ψ, h => by
      simp only [DynamicFormula.deps_overlaps] at h
      simp only [evalDynamic_overlaps]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .equals φ ψ, h => by
      simp only [DynamicFormula.deps_equals] at h
      simp only [evalDynamic_equals]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .finishes (.instant φ) ψ, h => by
      simp only [DynamicFormula.deps_finishes, TemporalFormula.deps_instant] at h
      simp only [evalDynamic_finishes_instant]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .finishes (.interval φ) ψ, h => by
      simp only [DynamicFormula.deps_finishes, TemporalFormula.deps_interval] at h
      simp only [evalDynamic_finishes_interval]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .starts (.instant φ) ψ, h => by
      simp only [DynamicFormula.deps_starts, TemporalFormula.deps_instant] at h
      simp only [evalDynamic_starts_instant]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .starts (.interval φ) ψ, h => by
      simp only [DynamicFormula.deps_starts, TemporalFormula.deps_interval] at h
      simp only [evalDynamic_starts_interval]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .contains φ (.instant ψ), h => by
      simp only [DynamicFormula.deps_contains, TemporalFormula.deps_instant] at h
      simp only [evalDynamic_contains_instant]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .contains φ (.interval ψ), h => by
      simp only [DynamicFormula.deps_contains, TemporalFormula.deps_interval] at h
      simp only [evalDynamic_contains_interval]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .before (.instant φ) (.instant ψ), h => by
      simp only [DynamicFormula.deps_before, TemporalFormula.deps_instant] at h
      simp only [evalDynamic_before_pp]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .before (.instant φ) (.interval ψ), h => by
      simp only [DynamicFormula.deps_before, TemporalFormula.deps_instant,
        TemporalFormula.deps_interval] at h
      simp only [evalDynamic_before_pi]
      rw [evalInstant_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
    | .before (.interval φ) (.instant ψ), h => by
      simp only [DynamicFormula.deps_before, TemporalFormula.deps_instant,
        TemporalFormula.deps_interval] at h
      simp only [evalDynamic_before_ip]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInstant_congr ψ (modelsAgreeOn_append_right h)]
    | .before (.interval φ) (.interval ψ), h => by
      simp only [DynamicFormula.deps_before, TemporalFormula.deps_interval] at h
      simp only [evalDynamic_before_ii]
      rw [evalInterval_congr φ (modelsAgreeOn_append_left h),
        evalInterval_congr ψ (modelsAgreeOn_append_right h)]
end

private lemma assertPhenomenon_unchanged [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (M : Model E S D) (p : Phenomenon E S D) :
    (∀ e : E, p ≠ .event e → (assertPhenomenon prog M p).vInstant e = M.vInstant e) ∧
    (∀ s : S, p ≠ .state s → (assertPhenomenon prog M p).vState s = M.vState s) ∧
    (∀ d : D, p ≠ .dynamic d → (assertPhenomenon prog M p).vDynamic d = M.vDynamic d) := by
  cases p with
  | event e0 =>
    cases h : prog.eventBody e0 with
    | none => simp [assertPhenomenon, h]
    | some φ =>
      refine ⟨fun e hne => ?_, fun _ _ => by simp [assertPhenomenon, h],
        fun _ _ => by simp [assertPhenomenon, h]⟩
      simp only [assertPhenomenon, h]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (congrArg Phenomenon.event heq.symm) hne
  | state s0 =>
    cases h : prog.stateBody s0 with
    | none => simp [assertPhenomenon, h]
    | some φ =>
      refine ⟨fun _ _ => by simp [assertPhenomenon, h], fun s hne => ?_,
        fun _ _ => by simp [assertPhenomenon, h]⟩
      simp only [assertPhenomenon, h]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (congrArg Phenomenon.state heq.symm) hne
  | dynamic d0 =>
    cases h : prog.dynamicBody d0 with
    | none => simp [assertPhenomenon, h]
    | some φ =>
      refine ⟨fun _ _ => by simp [assertPhenomenon, h], fun _ _ => by simp [assertPhenomenon, h],
        fun d hne => ?_⟩
      simp only [assertPhenomenon, h]
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (congrArg Phenomenon.dynamic heq.symm) hne

private lemma foldl_assertPhenomenon_unchanged [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) (l : List (Phenomenon E S D)) (M : Model E S D) :
    (∀ e : E, Phenomenon.event e ∉ l →
      (l.foldl (assertPhenomenon prog) M).vInstant e = M.vInstant e) ∧
    (∀ s : S, Phenomenon.state s ∉ l →
      (l.foldl (assertPhenomenon prog) M).vState s = M.vState s) ∧
    (∀ d : D, Phenomenon.dynamic d ∉ l →
      (l.foldl (assertPhenomenon prog) M).vDynamic d = M.vDynamic d) := by
  induction l generalizing M with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or]
    have h1 := assertPhenomenon_unchanged prog M p
    have h2 := ih (assertPhenomenon prog M p)
    exact ⟨fun e he => (h2.1 e he.2).trans (h1.1 e (Ne.symm he.1)),
           fun s hs => (h2.2.1 s hs.2).trans (h1.2.1 s (Ne.symm hs.1)),
           fun d hd => (h2.2.2 d hd.2).trans (h1.2.2 d (Ne.symm hd.1))⟩

/-- **Soundness of Single-Pass Topological Evaluation (Algorithm 1, lines 488–502)**:
evaluating every phenomenon once in any topological order `l` of `prog.evalAdj vs` yields a model
satisfying every input and user-defined equation of `prog`. -/
theorem evalProgramInOrder_satisfies [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    (M₀ : Model E S D) :
    ModelSatisfiesProgram (evalProgramInOrder prog l M₀) M₀ prog := by
  have hdeps_not_in_suf : ∀ (pre suf : List (Phenomenon E S D)) (A : Phenomenon E S D),
      l = pre ++ A :: suf → ∀ B ∈ prog.depsOf A, B ∉ A :: suf := by
    intro pre suf A hsplit B hB hBmem
    have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 A B hB
    rw [hsplit] at hlt
    rcases List.mem_cons.mp hBmem with rfl | hBsuf
    · exact lt_irrefl _ hlt
    · have hsub : [A, B] <+ pre ++ A :: suf :=
        (List.Sublist.cons_cons A (List.singleton_sublist.mpr hBsuf)).trans
          (List.sublist_append_right pre (A :: suf))
      have hgt := idxOf_lt_of_sublist_nodup (hsplit ▸ hl.nodup) hsub
      exact lt_asymm hlt hgt
  have hagree_after : ∀ (pre suf : List (Phenomenon E S D)) (A : Phenomenon E S D),
      l = pre ++ A :: suf →
      ModelsAgreeOn (pre.foldl (assertPhenomenon prog) M₀)
        (evalProgramInOrder prog l M₀) (prog.depsOf A) := by
    intro pre suf A hsplit
    have hno := hdeps_not_in_suf pre suf A hsplit
    have hunch := foldl_assertPhenomenon_unchanged prog (A :: suf)
      (pre.foldl (assertPhenomenon prog) M₀)
    unfold evalProgramInOrder
    rw [hsplit, List.foldl_append]
    exact ⟨fun e he => (hunch.1 e (hno _ he)).symm,
           fun s hs => (hunch.2.1 s (hno _ hs)).symm,
           fun d hd => (hunch.2.2 d (hno _ hd)).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem (hl.mem (.event e))
    have hnd := hsplit ▸ hl.nodup
    rw [List.nodup_append] at hnd
    have hnot_pre : Phenomenon.event e ∉ pre := fun hp =>
      hnd.2.2 _ hp _ List.mem_cons_self rfl
    have hnot_suf : Phenomenon.event e ∉ suf := (List.nodup_cons.mp hnd.2.1).1
    have hunch_suf := foldl_assertPhenomenon_unchanged prog suf
      (assertPhenomenon prog (pre.foldl (assertPhenomenon prog) M₀) (.event e))
    have hunch_pre := foldl_assertPhenomenon_unchanged prog pre M₀
    cases hbody : prog.eventBody e with
    | none =>
      unfold evalProgramInOrder
      rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.1 e hnot_suf]
      simp only [assertPhenomenon, hbody]
      exact hunch_pre.1 e hnot_pre
    | some φ =>
      have hagr := hagree_after pre suf (.event e) hsplit
      simp only [depsOf, hbody, Option.elim_some] at hagr
      have hlhs : (evalProgramInOrder prog l M₀).vInstant e =
          evalInstant (pre.foldl (assertPhenomenon prog) M₀) φ := by
        unfold evalProgramInOrder
        rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.1 e hnot_suf]
        simp only [assertPhenomenon, hbody, ↓reduceIte]
      exact hlhs.trans (evalInstant_congr φ hagr)
  · intro s
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem (hl.mem (.state s))
    have hnd := hsplit ▸ hl.nodup
    rw [List.nodup_append] at hnd
    have hnot_pre : Phenomenon.state s ∉ pre := fun hp =>
      hnd.2.2 _ hp _ List.mem_cons_self rfl
    have hnot_suf : Phenomenon.state s ∉ suf := (List.nodup_cons.mp hnd.2.1).1
    have hunch_suf := foldl_assertPhenomenon_unchanged prog suf
      (assertPhenomenon prog (pre.foldl (assertPhenomenon prog) M₀) (.state s))
    have hunch_pre := foldl_assertPhenomenon_unchanged prog pre M₀
    cases hbody : prog.stateBody s with
    | none =>
      unfold evalProgramInOrder
      rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.2.1 s hnot_suf]
      simp only [assertPhenomenon, hbody]
      exact hunch_pre.2.1 s hnot_pre
    | some φ =>
      have hagr := hagree_after pre suf (.state s) hsplit
      simp only [depsOf, hbody, Option.elim_some] at hagr
      have hlhs : (evalProgramInOrder prog l M₀).vState s =
          evalState (pre.foldl (assertPhenomenon prog) M₀) φ := by
        unfold evalProgramInOrder
        rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.2.1 s hnot_suf]
        simp only [assertPhenomenon, hbody, ↓reduceIte]
      exact hlhs.trans (evalState_congr φ hagr)
  · intro d
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem (hl.mem (.dynamic d))
    have hnd := hsplit ▸ hl.nodup
    rw [List.nodup_append] at hnd
    have hnot_pre : Phenomenon.dynamic d ∉ pre := fun hp =>
      hnd.2.2 _ hp _ List.mem_cons_self rfl
    have hnot_suf : Phenomenon.dynamic d ∉ suf := (List.nodup_cons.mp hnd.2.1).1
    have hunch_suf := foldl_assertPhenomenon_unchanged prog suf
      (assertPhenomenon prog (pre.foldl (assertPhenomenon prog) M₀) (.dynamic d))
    have hunch_pre := foldl_assertPhenomenon_unchanged prog pre M₀
    cases hbody : prog.dynamicBody d with
    | none =>
      unfold evalProgramInOrder
      rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.2.2 d hnot_suf]
      simp only [assertPhenomenon, hbody]
      exact hunch_pre.2.2 d hnot_pre
    | some φ =>
      have hagr := hagree_after pre suf (.dynamic d) hsplit
      simp only [depsOf, hbody, Option.elim_some] at hagr
      have hlhs : (evalProgramInOrder prog l M₀).vDynamic d =
          evalDynamic (pre.foldl (assertPhenomenon prog) M₀) φ := by
        unfold evalProgramInOrder
        rw [hsplit, List.foldl_append, List.foldl_cons, hunch_suf.2.2 d hnot_suf]
        simp only [assertPhenomenon, hbody, ↓reduceIte]
      exact hlhs.trans (evalDynamic_congr φ hagr)

/-- **Uniqueness of Stratified Model Semantics**: for any finite acyclic program `prog`, the model
extending an input stream model `M₀` is unique. -/
theorem evalProgram_unique [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    {M₀ M₁ M₂ : Model E S D}
    (h1 : ModelSatisfiesProgram M₁ M₀ prog)
    (h2 : ModelSatisfiesProgram M₂ M₀ prog) :
    M₁ = M₂ := by
  have hpoint : ∀ k : ℕ, ∀ p : Phenomenon E S D, l.idxOf p = k →
      match p with
      | .event e => M₁.vInstant e = M₂.vInstant e
      | .state s => M₁.vState s = M₂.vState s
      | .dynamic d => M₁.vDynamic d = M₂.vDynamic d := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro p hp
      have hagr : ModelsAgreeOn M₁ M₂ (prog.depsOf p) := by
        refine ⟨fun e he => ?_, fun s hs => ?_, fun d hd => ?_⟩
        · have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 p (.event e) he
          exact ih _ (hp ▸ hlt) (.event e) rfl
        · have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 p (.state s) hs
          exact ih _ (hp ▸ hlt) (.state s) rfl
        · have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 p (.dynamic d) hd
          exact ih _ (hp ▸ hlt) (.dynamic d) rfl
      cases p with
      | event e =>
        have he1 := h1.1 e
        have he2 := h2.1 e
        cases hbody : prog.eventBody e with
        | none => rw [hbody] at he1 he2; exact he1.trans he2.symm
        | some φ =>
          rw [hbody] at he1 he2
          simp only [depsOf, hbody, Option.elim_some] at hagr
          exact he1.trans ((evalInstant_congr φ hagr).trans he2.symm)
      | state s =>
        have hs1 := h1.2.1 s
        have hs2 := h2.2.1 s
        cases hbody : prog.stateBody s with
        | none => rw [hbody] at hs1 hs2; exact hs1.trans hs2.symm
        | some φ =>
          rw [hbody] at hs1 hs2
          simp only [depsOf, hbody, Option.elim_some] at hagr
          exact hs1.trans ((evalState_congr φ hagr).trans hs2.symm)
      | dynamic d =>
        have hd1 := h1.2.2 d
        have hd2 := h2.2.2 d
        cases hbody : prog.dynamicBody d with
        | none => rw [hbody] at hd1 hd2; exact hd1.trans hd2.symm
        | some φ =>
          rw [hbody] at hd1 hd2
          simp only [depsOf, hbody, Option.elim_some] at hagr
          exact hd1.trans ((evalDynamic_congr φ hagr).trans hd2.symm)
  ext e t
  · have he := hpoint _ (.event e) rfl; dsimp only at he; rw [he]
  · have hs := hpoint _ (.state e) rfl; dsimp only at hs; rw [hs]
  · have hd := hpoint _ (.dynamic e) rfl; dsimp only at hd; rw [hd]

/-- **Well-Formedness Preservation**: evaluating an acyclic program over a well-formed input stream
model `M₀` yields a well-formed model (every defined state also holds on disjoint maximal
intervals). -/
theorem evalProgramInOrder_isWellFormed [DecidableEq E] [DecidableEq S] [DecidableEq D]
    (prog : Program E S D) {vs l : List (Phenomenon E S D)} (hvs : ∀ p, p ∈ vs)
    (hl : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (prog.evalAdj vs) l)
    {M₀ : Model E S D} (hM₀ : M₀.IsWellFormed) :
    (evalProgramInOrder prog l M₀).IsWellFormed := by
  have hsat := evalProgramInOrder_satisfies prog hvs hl M₀
  set M := evalProgramInOrder prog l M₀
  have hstep : ∀ k : ℕ, ∀ s : S, l.idxOf (.state s) = k → IsDisjointMaximal (M.vState s) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hs
      have hbodyS := hsat.2.1 s
      cases hbody : prog.stateBody s with
      | none =>
        rw [hbody] at hbodyS
        rw [hbodyS]
        exact (Model.isWellFormed_iff M₀).mp hM₀ s
      | some φ =>
        rw [hbody] at hbodyS
        rw [hbodyS]
        have hsub : ∀ p : S, Phenomenon.state p ∈ φ.deps (D := D) →
            IsDisjointMaximal (M.vState p) := by
          intro p hp
          have hdep : prog.DependsOn (.state s) (.state p) := by
            rw [dependsOn_iff, depsOf, hbody]
            exact hp
          have hlt := (idxOf_strict_and_valid_of_isTopologicalOrder prog hvs hl).1 _ _ hdep
          exact ih _ (hs ▸ hlt) p rfl
        cases φ with
        | atom p =>
          rw [evalState_atom]
          exact hsub p (by simp)
        | maxRange φ ψ =>
          rw [evalState_maxRange]
          exact isDisjointMaximal_maxRangeSet (evalInstant M φ) (evalInstant M ψ)
        | tUnion φ ψ =>
          rw [evalState_tUnion]
          exact isDisjointMaximal_tUnionSet (evalState M φ) (evalState M ψ)
        | tInter φ ψ =>
          rw [evalState_tInter]
          exact isDisjointMaximal_tInterSet (evalState M φ) (evalState M ψ)
        | tDiff φ ψ =>
          rw [evalState_tDiff]
          exact isDisjointMaximal_tDiffSet (evalState M φ) (evalState M ψ)
  rw [Model.isWellFormed_iff]
  exact fun s => hstep _ s rfl

end Program

/-! ### Section 4.1.2: Sliding Windows, Inertia Under Stream Extensions & Kleene Unknown Status -/

/-- A sliding temporal window `ω = (ti, tj]` of size `|ω| = tj - ti` (line 479). -/
@[ext]
structure TimeWindow where
  /-- Exclusive lower bound `t_i`. -/
  ti : ℕ
  /-- Inclusive upper bound `t_j`. -/
  tj : ℕ
  /-- Non-emptiness `t_i < t_j`. -/
  lt : ti < tj
  deriving DecidableEq

/-- Size `|ω| = t_j - t_i` of a temporal window (line 479). -/
def TimeWindow.size (ω : TimeWindow) : ℕ :=
  ω.tj - ω.ti

/-- Set of discrete instants `(t_i, t_j]` belonging to window `ω`. -/
def TimeWindow.instants (ω : TimeWindow) : Set ℕ :=
  {t : ℕ | ω.ti < t ∧ t ≤ ω.tj}

/-- Advance a temporal window by sliding step `s` (lines 488, 504). -/
def TimeWindow.slide (ω : TimeWindow) (s : ℕ) : TimeWindow :=
  ⟨ω.ti + s, ω.tj + s, Nat.add_lt_add_right ω.lt s⟩

@[simp] theorem TimeWindow.slide_size (ω : TimeWindow) (s : ℕ) :
    (ω.slide s).size = ω.size := by
  simp only [TimeWindow.slide, TimeWindow.size]
  omega

/-- **Stream-Extension Inertia Theorem (`main.tex:514`)**:
suppose `P, Q ⊆ [0, tq]` represent instantaneous events observed up to query time `tq`, and
`P', Q'` extend `P, Q` to a later query time `tq' > tq` (agreeing with `P, Q` on `[0, tq]`). Then:
1. Every closed interval `[ts, te] ∈ maxRangeSet P Q` persists unchanged in `maxRangeSet P' Q'`.
2. Every open interval `[ts, ∞) ∈ maxRangeSet P Q` either persists as `[ts, ∞) ∈ maxRangeSet P' Q'`
   or closes to a unique finite interval `[ts, te] ∈ maxRangeSet P' Q'` with `tq < te`. -/
theorem maxRange_stream_extension_inertia (P Q P' Q' : Set ℕ) (tq : ℕ)
    (hP_bnd : ∀ t ∈ P, t ≤ tq) (hQ_bnd : ∀ t ∈ Q, t ≤ tq)
    (hP_eq : ∀ t ≤ tq, t ∈ P' ↔ t ∈ P) (hQ_eq : ∀ t ≤ tq, t ∈ Q' ↔ t ∈ Q) :
    (∀ (ts te : ℕ) (h : ts < te),
      TimeInterval.finite ts te h ∈ maxRangeSet P Q →
        TimeInterval.finite ts te h ∈ maxRangeSet P' Q') ∧
    (∀ ts : ℕ,
      TimeInterval.infinite ts ∈ maxRangeSet P Q →
        TimeInterval.infinite ts ∈ maxRangeSet P' Q' ∨
        ∃ (te : ℕ) (h : ts < te), tq < te ∧ TimeInterval.finite ts te h ∈ maxRangeSet P' Q') := by
  have hprev_trans : ∀ ts : ℕ, ts ≤ tq →
      (∀ ts' : ℕ, ts' < ts → ts' ∈ P →
        ∃ te' : ℕ, ts' < te' ∧ te' < ts ∧ te' ∈ Q ∧ te' ∉ P) →
      (∀ ts' : ℕ, ts' < ts → ts' ∈ P' →
        ∃ te' : ℕ, ts' < te' ∧ te' < ts ∧ te' ∈ Q' ∧ te' ∉ P') := by
    intro ts hts hprev ts' hlt hP'
    have hP : ts' ∈ P := (hP_eq ts' (by omega)).mp hP'
    obtain ⟨te', h1, h2, hQ, hnP⟩ := hprev ts' hlt hP
    exact ⟨te', h1, h2, (hQ_eq te' (by omega)).mpr hQ,
      fun h => hnP ((hP_eq te' (by omega)).mp h)⟩
  constructor
  · intro ts te h hmem
    rw [mem_maxRangeSet_iff] at hmem ⊢
    rcases hmem with ⟨htsP, hprev, hteQ, htenP, hno⟩
    have hte_le : te ≤ tq := hQ_bnd te hteQ
    refine ⟨(hP_eq ts (by omega)).mpr htsP, hprev_trans ts (by omega) hprev,
      (hQ_eq te hte_le).mpr hteQ, fun h' => htenP ((hP_eq te hte_le).mp h'), ?_⟩
    intro te'' h1 h2 ⟨hQ', hnP'⟩
    exact hno te'' h1 h2 ⟨(hQ_eq te'' (by omega)).mp hQ',
      fun hP => hnP' ((hP_eq te'' (by omega)).mpr hP)⟩
  · intro ts hinf
    rw [mem_maxRangeSet_iff] at hinf
    rcases hinf with ⟨htsP, hprev, hno⟩
    have hts_le : ts ≤ tq := hP_bnd ts htsP
    have htsP' : ts ∈ P' := (hP_eq ts hts_le).mpr htsP
    have hprev' := hprev_trans ts hts_le hprev
    rcases maxRangeSet_inertia_dichotomy P' Q' ts htsP' hprev' with ⟨hinf', _⟩ |
      ⟨te, hlt, hfin', _, _⟩
    · exact Or.inl hinf'
    · right
      refine ⟨te, hlt, ?_, hfin'⟩
      by_contra hle
      have hte_le : te ≤ tq := not_lt.mp hle
      rw [mem_maxRangeSet_iff] at hfin'
      exact hno te hlt ⟨(hQ_eq te hte_le).mp hfin'.2.2.1,
        fun hP => hfin'.2.2.2.1 ((hP_eq te hte_le).mpr hP)⟩

/-! ### Three-Valued Evaluation Status (`Cslib.Logic.Kleene.Value`) & Unknown Rules -/

/-- Three-valued evaluation status (`true`, `false`, `unknown`, lines 516, 670–678), reusing
`Cslib.Logic.Kleene.Value`. -/
abbrev EvalStatus := Cslib.Logic.Kleene.Value

/-- Combine complete detection existence and incomplete evaluation existence into a Kleene
three-valued status (`unknown` if any incomplete evaluation exists, `true` if a complete detection
exists without incomplete ones, `false` otherwise). -/
noncomputable def statusOf (complete : Set TimeInterval)
    (incomplete : Set IncompleteInterval) : EvalStatus := by
  classical
  exact if incomplete.Nonempty then .unknown
    else if complete.Nonempty then .true
    else .false

theorem statusOf_eq_unknown_iff (complete : Set TimeInterval)
    (incomplete : Set IncompleteInterval) :
    statusOf complete incomplete = .unknown ↔ incomplete.Nonempty := by
  classical
  unfold statusOf
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩

/-- Rule 1 + Rule 4 for `before` (interval–interval, lines 673, 676): incomplete intervals
`[ts, t_∘]` produced when the last-ending finite interval(s) of `A` have no subsequent interval of
`B`, or when `A` holds on `[ts, ∞)`. -/
def unknownBeforeII (A B : Set TimeInterval) (tq : ℕ) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    (∃ (t : ℕ) (hlt : inc.ts < t),
      TimeInterval.finite inc.ts t hlt ∈ A ∧
      (∀ (ts' t' : ℕ) (h' : ts' < t'), TimeInterval.finite ts' t' h' ∈ A → t' ≤ t) ∧
      (¬ ∃ j ∈ B, t < j.ts) ∧
      inc.domain = {u : ℕ | t + 2 ≤ u}) ∨
    (TimeInterval.infinite inc.ts ∈ A ∧ inc.domain = {u : ℕ | tq + 2 ≤ u})}

/-- Rule 2 for `contains` (interval–interval, line 674): `φ` holds on `[ts, ∞)` and no interval of
`ψ` starts after `ts`, yielding `[ts, t_∘]` with `D_{t_∘} = (t_q, ∞)`. -/
def unknownContainsII (A B : Set TimeInterval) (tq : ℕ) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    TimeInterval.infinite inc.ts ∈ A ∧
    (¬ ∃ j ∈ B, inc.ts < j.ts) ∧
    inc.domain = {u : ℕ | tq < u}}

theorem mem_unknownContainsII_iff (A B : Set TimeInterval) (tq : ℕ) (inc : IncompleteInterval) :
    inc ∈ unknownContainsII A B tq ↔
      TimeInterval.infinite inc.ts ∈ A ∧
      (¬ ∃ j ∈ B, inc.ts < j.ts) ∧
      inc.domain = {u : ℕ | tq < u} := by
  rfl

/-- Rule 2 for `contains` (interval–instant, line 674): `φ` holds on `[ts, ∞)` and no instant of
`ψ` occurs after `ts`, yielding `[ts, t_∘]` with `D_{t_∘} = (t_q, ∞)`. -/
def unknownContainsIP (A : Set TimeInterval) (Q : Set ℕ) (tq : ℕ) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    TimeInterval.infinite inc.ts ∈ A ∧
    (¬ ∃ t ∈ Q, inc.ts < t) ∧
    inc.domain = {u : ℕ | tq < u}}

/-- Rule 3 for `equals` / `starts` (line 675): both `φ` and `ψ` hold on `[ts, ∞)`, yielding
`[ts, t_∘]` with `D_{t_∘} = (t_q, ∞)`. -/
def unknownOpenBoth (A B : Set TimeInterval) (tq : ℕ) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    TimeInterval.infinite inc.ts ∈ A ∧
    TimeInterval.infinite inc.ts ∈ B ∧
    inc.domain = {u : ℕ | tq < u}}

/-- Rule 4 for open left operand (line 676): `φ` holds on `[ts, ∞)`, yielding `[ts, t_∘]` with
`D_{t_∘} = [t_q + 2, ∞)`. -/
def unknownOpenLeft (A : Set TimeInterval) (tq : ℕ) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    TimeInterval.infinite inc.ts ∈ A ∧ inc.domain = {u : ℕ | tq + 2 ≤ u}}

/-- Rule 5 propagation for `before` (instant–interval, line 677): if an instant `t ∈ P` precedes an
incomplete interval `[ts_ψ, D_ψ]` of `ψ` (with `t < ts_ψ` and no intervening `P` or `ψ`), then
`[t, D_ψ]` is an incomplete interval of `φ before ψ`. -/
def propagateBeforePI (P : Set ℕ) (B : Set TimeInterval)
    (incB : Set IncompleteInterval) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    inc.ts ∈ P ∧
    ∃ ib ∈ incB,
      inc.ts < ib.ts ∧
      (¬ ∃ t' ∈ P, inc.ts < t' ∧ t' < ib.ts) ∧
      (¬ ∃ j ∈ B, inc.ts < j.ts ∧ j.ts < ib.ts) ∧
      inc.domain = ib.domain}

theorem mem_propagateBeforePI_iff (P : Set ℕ) (B : Set TimeInterval)
    (incB : Set IncompleteInterval) (inc : IncompleteInterval) :
    inc ∈ propagateBeforePI P B incB ↔
      inc.ts ∈ P ∧
      ∃ ib ∈ incB,
        inc.ts < ib.ts ∧
        (¬ ∃ t' ∈ P, inc.ts < t' ∧ t' < ib.ts) ∧
        (¬ ∃ j ∈ B, inc.ts < j.ts ∧ j.ts < ib.ts) ∧
        inc.domain = ib.domain := by
  rfl

/-- Rule 5 propagation for `before` (interval–instant, line 677): if an incomplete interval
`[ts_φ, D_φ]` of `φ` has no subsequent instant of `Q` beyond `D_φ`'s lower bound, it yields an
incomplete interval `[ts_φ, {u | ∃ d ∈ D_φ, d < u}]`. -/
def propagateBeforeIP (incA : Set IncompleteInterval) : Set IncompleteInterval :=
  {inc : IncompleteInterval |
    ∃ ia ∈ incA, inc.ts = ia.ts ∧ inc.domain = {u : ℕ | ∃ d ∈ ia.domain, d < u}}

theorem mem_propagateBeforeIP_iff (incA : Set IncompleteInterval) (inc : IncompleteInterval) :
    inc ∈ propagateBeforeIP incA ↔
      ∃ ia ∈ incA, inc.ts = ia.ts ∧ inc.domain = {u : ℕ | ∃ d ∈ ia.domain, d < u} := by
  rfl

/-- **Domain Tightness for Interval–Interval `before` (line 673)**:
for `φ, ψ ∈ Φ⁻ ∪ Φ^=`, every interval `i ∈ beforeII A B` is finite `[i.ts, te]` witnessed by some
`[i.ts, t] ∈ A` satisfying `t + 2 ≤ te`, matching `D_{t_∘} = [t + 2, ∞)`. -/
theorem beforeII_end_ge_add_two {A B : Set TimeInterval} {i : TimeInterval}
    (hi : i ∈ beforeII A B) :
    ∃ (t te : ℕ) (ht : i.ts < t),
      TimeInterval.finite i.ts t ht ∈ A ∧ i.te = te ∧ t + 2 ≤ te := by
  rw [mem_beforeII_iff] at hi
  rcases hi with ⟨te, hte, a, b, ha, hb, hab, hA, _, _, _⟩
  exact ⟨a, te, ha, hA, hte, by omega⟩

/-- **Source Discrepancy Witness 5 (`main.tex:673`)**:
when `ψ ∈ Φ^{·}` is instantaneous, `[0, 2] ∈ A` followed by `3 ∈ Q` produces `[0, 3] ∈ beforeIP A Q`
with endpoint `3`, which falls outside the literal domain `D_{t_∘} = [2 + 2, ∞)` stated on line
673 (for instantaneous `ψ`, the tight domain is `[t + 1, ∞)`). -/
theorem beforeIP_instant_domain_discrepancy :
    let A : Set TimeInterval := {TimeInterval.finite 0 2 (by decide)}
    let Q : Set ℕ := {3}
    let i03 := TimeInterval.finite 0 3 (by decide)
    i03 ∈ beforeIP A Q ∧ (3 : ℕ) ∉ {u : ℕ | 2 + 2 ≤ u} := by
  intro A Q i03
  refine ⟨?_, by simp⟩
  rw [mem_beforeIP_iff]
  refine ⟨3, rfl, 2, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · rintro ⟨ts', a', h', hmem, h1, h2⟩
    have : a' = 2 := ENat.natCast_inj.mp (congrArg TimeInterval.te hmem)
    omega
  · rintro ⟨te', hmem, h1, h2⟩
    have : te' = 3 := hmem
    omega

/-! ### Algorithm 1 (`alg:querying`, lines 504–506) Redundancy & Soundness of Pruning -/

/-- An interval overlaps the next window `(cutoff, ∞)` iff its endpoint strictly exceeds `cutoff`
(where `cutoff = t_q - |ω| + s`, lines 504, 512, 680). -/
def overlapsNextWindow (cutoff : ℕ) (i : TimeInterval) : Prop :=
  (cutoff : ℕ∞) < i.te

theorem overlapsNextWindow_iff (cutoff : ℕ) (i : TimeInterval) :
    overlapsNextWindow cutoff i ↔ (cutoff : ℕ∞) < i.te := by
  rfl

/-- Redundancy predicate at query transition cutoff `cutoff` (lines 512, 680): an interval is
redundant iff it does not overlap the next window and is not in `nonRedundant`. -/
def IsRedundantInterval (cutoff : ℕ) (nonRedundant : Set TimeInterval) (i : TimeInterval) : Prop :=
  ¬ overlapsNextWindow cutoff i ∧ i ∉ nonRedundant

/-- Working-memory pruning step of Algorithm 1 (lines 504–506): removes every element in the
expired prefix `[0, cutoff]` that is not classified as non-redundant. -/
def pruneWorkingMemory (cutoff : ℕ) (nonRedundant : Set TimeInterval)
    (wm : Set TimeInterval) : Set TimeInterval :=
  {i ∈ wm | ¬ IsRedundantInterval cutoff nonRedundant i}

theorem mem_pruneWorkingMemory_iff (cutoff : ℕ) (nonRedundant wm : Set TimeInterval)
    (i : TimeInterval) :
    i ∈ pruneWorkingMemory cutoff nonRedundant wm ↔
      i ∈ wm ∧ (overlapsNextWindow cutoff i ∨ i ∈ nonRedundant) := by
  simp only [pruneWorkingMemory, Set.mem_ofPred_eq, IsRedundantInterval, not_and_or, not_not]

/-- **Soundness of Working-Memory Pruning for `beforeII` (Algorithm 1, lines 504–506, 512, 680)**:
suppose `i₀` is a finite interval with `i₀.te = a₀` such that:
1. `i₀` is followed by a later finite interval `[ts₁, a₁] ∈ A` with `a₀ < a₁ ≤ tq`, and
2. `i₀` does not participate in any detection of `beforeII A B` overlapping `(cutoff, ∞)`.
Then for EVERY future stream extension `A' = A ∪ A_fut`, `B' = B ∪ B_fut` (where every future
interval of `B_fut` starts strictly after `tq`), removing `i₀` from `A` leaves ALL detections of
`beforeII` that overlap the next window `(cutoff, ∞)` completely unchanged. -/
theorem beforeII_pruning_soundness {A B A_fut B_fut : Set TimeInterval} {tq cutoff : ℕ}
    {i₀ : TimeInterval} {a₀ : ℕ} (ha₀ : i₀.te = a₀)
    (hlaterA : ∃ (ts₁ a₁ : ℕ) (h₁ : ts₁ < a₁),
      TimeInterval.finite ts₁ a₁ h₁ ∈ A ∧ a₀ < a₁ ∧ a₁ ≤ tq)
    (hno_overlap : ∀ (b te : ℕ) (hb : b < te),
      a₀ < b → TimeInterval.finite b te hb ∈ B →
      (¬ ∃ (ts' a' : ℕ) (h' : ts' < a'), TimeInterval.finite ts' a' h' ∈ A ∧ a₀ < a' ∧ a' < b) →
      (¬ ∃ (b' te' : ℕ) (h' : b' < te'), TimeInterval.finite b' te' h' ∈ B ∧ a₀ < b' ∧ b' < b) →
      te ≤ cutoff)
    (hBfut : ∀ j ∈ B_fut, tq < j.ts)
    {i : TimeInterval} (hov : overlapsNextWindow cutoff i) :
    i ∈ beforeII ((A \ {i₀}) ∪ A_fut) (B ∪ B_fut) ↔ i ∈ beforeII (A ∪ A_fut) (B ∪ B_fut) := by
  obtain ⟨ts₁, a₁, h₁, hi₁A, ha₀_lt_a₁, ha₁_le_tq⟩ := hlaterA
  constructor
  · intro hmem
    rw [mem_beforeII_iff] at hmem ⊢
    rcases hmem with ⟨te, hte, a, b, ha, hb, hab, hA, hB, hnoA, hnoB⟩
    have hte_gt : cutoff < te := by
      rw [overlapsNextWindow, hte] at hov
      exact ENat.natCast_lt_natCast.mp hov
    refine ⟨te, hte, a, b, ha, hb, hab, ?_, hB, ?_, hnoB⟩
    · rcases hA with ⟨hA1, _⟩ | hA2
      · exact Or.inl hA1
      · exact Or.inr hA2
    · rintro ⟨ts', a', h', hmem', h1, h2⟩
      rcases hmem' with hA' | hAf'
      · by_cases heq : TimeInterval.finite ts' a' h' = i₀
        · have ha'eq : a' = a₀ := ENat.natCast_inj.mp ((congrArg TimeInterval.te heq).trans ha₀)
          exfalso
          by_cases ha₁_lt_b : a₁ < b
          · have hne1 : TimeInterval.finite ts₁ a₁ h₁ ≠ i₀ := by
              intro h; have := ENat.natCast_inj.mp ((congrArg TimeInterval.te h).trans ha₀); omega
            exact hnoA ⟨ts₁, a₁, h₁, Or.inl ⟨hi₁A, hne1⟩, by omega, ha₁_lt_b⟩
          · have hB_in : TimeInterval.finite b te hb ∈ B := by
              rcases hB with hB1 | hB2
              · exact hB1
              · have := hBfut _ hB2; rw [TimeInterval.finite_ts] at this; omega
            have hnoA0 : ¬ ∃ (ts'' a'' : ℕ) (h'' : ts'' < a''),
                TimeInterval.finite ts'' a'' h'' ∈ A ∧ a₀ < a'' ∧ a'' < b := by
              rintro ⟨ts'', a'', h'', hmem'', h1'', h2''⟩
              have hne'' : TimeInterval.finite ts'' a'' h'' ≠ i₀ := by
                intro h
                have := ENat.natCast_inj.mp ((congrArg TimeInterval.te h).trans ha₀)
                omega
              exact hnoA ⟨ts'', a'', h'', Or.inl ⟨hmem'', hne''⟩, by omega, h2''⟩
            have hnoB0 : ¬ ∃ (b'' te'' : ℕ) (h'' : b'' < te''),
                TimeInterval.finite b'' te'' h'' ∈ B ∧ a₀ < b'' ∧ b'' < b := by
              rintro ⟨b'', te'', h'', hmem'', h1'', h2''⟩
              exact hnoB ⟨b'', te'', h'', Or.inl hmem'', by omega, h2''⟩
            have hte_le := hno_overlap b te hb (by omega) hB_in hnoA0 hnoB0
            omega
        · exact hnoA ⟨ts', a', h', Or.inl ⟨hA', heq⟩, h1, h2⟩
      · exact hnoA ⟨ts', a', h', Or.inr hAf', h1, h2⟩
  · intro hmem
    rw [mem_beforeII_iff] at hmem ⊢
    rcases hmem with ⟨te, hte, a, b, ha, hb, hab, hA, hB, hnoA, hnoB⟩
    have hte_gt : cutoff < te := by
      rw [overlapsNextWindow, hte] at hov
      exact ENat.natCast_lt_natCast.mp hov
    have hne : TimeInterval.finite i.ts a ha ≠ i₀ := by
      intro heq
      have haeq : a = a₀ := ENat.natCast_inj.mp ((congrArg TimeInterval.te heq).trans ha₀)
      by_cases ha₁_lt_b : a₁ < b
      · exact hnoA ⟨ts₁, a₁, h₁, Or.inl hi₁A, by omega, ha₁_lt_b⟩
      · have hB_in : TimeInterval.finite b te hb ∈ B := by
          rcases hB with hB1 | hB2
          · exact hB1
          · have := hBfut _ hB2; rw [TimeInterval.finite_ts] at this; omega
        have hnoA0 : ¬ ∃ (ts'' a'' : ℕ) (h'' : ts'' < a''),
            TimeInterval.finite ts'' a'' h'' ∈ A ∧ a₀ < a'' ∧ a'' < b := by
          rintro ⟨ts'', a'', h'', hmem'', h1'', h2''⟩
          exact hnoA ⟨ts'', a'', h'', Or.inl hmem'', by omega, h2''⟩
        have hnoB0 : ¬ ∃ (b'' te'' : ℕ) (h'' : b'' < te''),
            TimeInterval.finite b'' te'' h'' ∈ B ∧ a₀ < b'' ∧ b'' < b := by
          rintro ⟨b'', te'', h'', hmem'', h1'', h2''⟩
          exact hnoB ⟨b'', te'', h'', Or.inl hmem'', by omega, h2''⟩
        have hte_le := hno_overlap b te hb (by omega) hB_in hnoA0 hnoB0
        omega
    refine ⟨te, hte, a, b, ha, hb, hab, ?_, hB, ?_, hnoB⟩
    · rcases hA with hA1 | hA2
      · exact Or.inl ⟨hA1, hne⟩
      · exact Or.inr hA2
    · rintro ⟨ts', a', h', hmem', h1, h2⟩
      rcases hmem' with ⟨hA1, _⟩ | hA2
      · exact hnoA ⟨ts', a', h', Or.inl hA1, h1, h2⟩
      · exact hnoA ⟨ts', a', h', Or.inr hA2, h1, h2⟩

end Papers.arxiv_2108_13365
