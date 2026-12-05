module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibault Gauthier, "Learned Provability
   Likelihood for Tactical Search", arXiv:2109.03234, https://arxiv.org/abs/2109.03234, DOI:
   https://doi.org/10.4204/EPTCS.342.7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Topology.Defs.Basic

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tree Neural Networks and Tactical Proof-Tree Soundness (`suggest`)

Formalization of Sections 1, 3, 4.1 (tactical combinators), and 5 (`suggest`) of Thibault Gauthier,
*Learned Provability Likelihood for Tactical Search* (`arXiv:2109.03234`).

## Main definitions

- **Tactical proof trees and `suggest` (§1, §4.1, §5)**: `Tactic`, `IsSoundTactic`, `idTactic`,
  `applyTacticList`, `seqTactic`, `branchTactic`, `PartialProofTree`, `SearchTree`,
  `TacticBranch`, `maxVisitsBranch`, `selectSuggestBranch`, and `suggest`.
- **Tree Neural Networks and dataset extraction (§3, Fig. 2)**: `TreeNeuralNetwork` on
  `FirstOrder.Language.Term` and `EuclideanSpace ℝ (Fin d)`, `termOpCount`, `sigmoid`,
  `Fig2Op`, `fig2Language`, `fig2RunningTerm`, and `extractLabel`.

## Main results

- **Tactical combinator soundness (`main.tex:176-178`, `673-675`)**: `isSoundTactic_idTactic`,
  `isSoundTactic_seqTactic`, and `isSoundTactic_branchTactic`.
- **Partial proof trees and `suggest` (`main.tex:756-778`)**: `partialProofTree_sound`,
  `partialProofTree_complete_sound`, `selectSuggestBranch_mem`, `selectSuggestBranch_proved`,
  `selectSuggestBranch_maxVisits_of_unproved`, `suggest_rootGoal`, `suggest_isLocallySound`,
  `suggest_sound`, `suggest_complete_of_provedWithin`, `suggest_valid_of_provedWithin`, and
  `tactic_suggest_nonvacuity_witness`.
- **Tree Neural Network semantics and dataset extraction (`main.tex:505-595`, Fig. 2)**:
  `tnn_embedWith_var`, `tnn_embedWith_func`, `tnn_embed_const`, `tnn_embedWith_congr`,
  `tnn_eval_uniform`, `tnn_eval_mem_Icc_of_head`, `tnn_embedWith_continuous`,
  `tnn_evalWith_continuous`, `sigmoid_mem_Ioo`, `fig2_tnn_nonvacuity_witness`,
  `extractLabel_eq_some_true_iff`, `extractLabel_eq_some_false_iff`, and
  `extractLabel_eq_none_iff`.
-/

public section

namespace Papers.arxiv_2109_03234

universe u

/-! ### Section 1 & 4.1: Tactical Definitions and Combinators (`all_tac`, `>>`, `>|`) -/

/-- A HOL4-style tactic maps a goal to either failure (`none`) or a list of subgoals (`some gs`)
whose conjunction is intended to imply the input goal (`main.tex:177-178`, `478-480`). -/
public abbrev Tactic (Goal : Type u) : Type u := Goal → Option (List Goal)

/-- A tactic `t` is sound with respect to a provability/validity predicate `Valid` when, whenever
`t g = some gs` and every subgoal in `gs` is valid, the input goal `g` is valid
(`main.tex:177-178`). -/
@[expose] def IsSoundTactic {Goal : Type u} (Valid : Goal → Prop) (t : Tactic Goal) : Prop :=
  ∀ g gs, t g = some gs → (∀ g' ∈ gs, Valid g') → Valid g

/-- Identity tactic (`all_tac` in HOL4, `main.tex:773-774`), leaving the goal unchanged. -/
@[expose] def idTactic {Goal : Type u} : Tactic Goal := fun g ↦ some [g]

/-- Apply a list of tactics pairwise to a matching list of goals, flattening all resulting
subgoals (`main.tex:674`, `>|` / `THENL`). Returns `none` on length mismatch or any tactic
failure. -/
@[expose] def applyTacticList {Goal : Type u} :
    List (Tactic Goal) → List Goal → Option (List Goal)
  | [], [] => some []
  | t :: ts, g :: gs =>
      match t g, applyTacticList ts gs with
      | some sub, some rest => some (sub ++ rest)
      | _, _ => none
  | _, _ => none

/-- Sequential tactical composition `t₁ >> t₂` (`main.tex:674`, `THEN`): apply `t₁` to the goal,
then apply `t₂` uniformly to every produced subgoal. -/
@[expose] def seqTactic {Goal : Type u} (t₁ t₂ : Tactic Goal) : Tactic Goal :=
  fun g ↦
    match t₁ g with
    | none => none
    | some gs => applyTacticList (List.replicate gs.length t₂) gs

/-- Branching tactical composition `t₁ >| ts` (`main.tex:674`, `THENL`): apply `t₁` to the goal
and apply the `i`-th tactic in `ts` to the `i`-th produced subgoal. -/
@[expose] def branchTactic {Goal : Type u} (t₁ : Tactic Goal) (ts : List (Tactic Goal)) :
    Tactic Goal :=
  fun g ↦
    match t₁ g with
    | none => none
    | some gs => applyTacticList ts gs

/-- The identity tactic (`all_tac`) is sound for every validity predicate. -/
theorem isSoundTactic_idTactic {Goal : Type u} (Valid : Goal → Prop) :
    IsSoundTactic Valid (idTactic : Tactic Goal) := by
  intro g gs h hval
  simp only [idTactic, Option.some.injEq] at h
  subst h
  exact hval g (by simp)

/-- Applying a list of sound tactics pairwise to a goal list preserves validity. -/
theorem isSoundTactic_applyTacticList {Goal : Type u} (Valid : Goal → Prop) :
    ∀ (ts : List (Tactic Goal)) (gs out : List Goal),
      (∀ t ∈ ts, IsSoundTactic Valid t) →
      applyTacticList ts gs = some out →
      (∀ g' ∈ out, Valid g') →
      ∀ g ∈ gs, Valid g
  | [], [], out, _, _, _, g, hg => by
      simp at hg
  | [], _ :: _, _, _, h, _, _, _ => by
      simp [applyTacticList] at h
  | _ :: _, [], _, _, h, _, _, _ => by
      simp [applyTacticList] at h
  | t :: ts, g₀ :: gs, out, hts, happ, hout, g, hg => by
      simp only [applyTacticList] at happ
      cases ht : t g₀ with
      | none =>
          simp [ht] at happ
      | some sub =>
          cases hrest : applyTacticList ts gs with
          | none =>
              simp [ht, hrest] at happ
          | some rest =>
              simp only [ht, hrest, Option.some.injEq] at happ
              subst happ
              simp only [List.mem_cons] at hg
              rcases hg with rfl | hg'
              · exact hts t (by simp) g sub ht fun x hx ↦ hout x (List.mem_append_left rest hx)
              · exact isSoundTactic_applyTacticList Valid ts gs rest
                  (fun t' ht' ↦ hts t' (by simp [ht'])) hrest
                  (fun x hx ↦ hout x (List.mem_append_right sub hx)) g hg'

/-- Sequential tactical composition `t₁ >> t₂` preserves soundness (`main.tex:674`). -/
theorem isSoundTactic_seqTactic {Goal : Type u} {Valid : Goal → Prop} {t₁ t₂ : Tactic Goal}
    (h₁ : IsSoundTactic Valid t₁) (h₂ : IsSoundTactic Valid t₂) :
    IsSoundTactic Valid (seqTactic t₁ t₂) := by
  intro g out hseq hout
  simp only [seqTactic] at hseq
  cases ht₁ : t₁ g with
  | none =>
      simp [ht₁] at hseq
  | some gs =>
      simp only [ht₁] at hseq
      refine h₁ g gs ht₁ ?_
      refine isSoundTactic_applyTacticList Valid (List.replicate gs.length t₂) gs out ?_ hseq hout
      intro t ht
      rw [List.mem_replicate] at ht
      simpa [ht.2] using h₂

/-- Branching tactical composition `t₁ >| ts` preserves soundness (`main.tex:674`). -/
theorem isSoundTactic_branchTactic {Goal : Type u} {Valid : Goal → Prop}
    {t₁ : Tactic Goal} {ts : List (Tactic Goal)}
    (h₁ : IsSoundTactic Valid t₁) (hts : ∀ t ∈ ts, IsSoundTactic Valid t) :
    IsSoundTactic Valid (branchTactic t₁ ts) := by
  intro g out hbr hout
  simp only [branchTactic] at hbr
  cases ht₁ : t₁ g with
  | none =>
      simp [ht₁] at hbr
  | some gs =>
      simp only [ht₁] at hbr
      exact h₁ g gs ht₁ (isSoundTactic_applyTacticList Valid ts gs out hts hbr hout)

/-! ### Section 5: Partial Proof Trees and `suggest` -/

/-- A partial tactical proof tree (`main.tex:756-776`), where `openGoal g` denotes an unproven
leaf goal (corresponding to `all_tac`) and `step g children` records a tactic reduction of `g`
to subgoal proof trees `children`. -/
inductive PartialProofTree (Goal : Type u) : Type u
  | openGoal (g : Goal) : PartialProofTree Goal
  | step (g : Goal) (children : List (PartialProofTree Goal)) : PartialProofTree Goal

/-- The root goal of a partial proof tree. -/
@[expose] def PartialProofTree.rootGoal {Goal : Type u} : PartialProofTree Goal → Goal
  | .openGoal g => g
  | .step g _ => g

/-- List of remaining open (unproven) goals at the leaves of a partial proof tree. -/
@[expose] def PartialProofTree.openGoals {Goal : Type u} : PartialProofTree Goal → List Goal
  | .openGoal g => [g]
  | .step _ children => children.attach.flatMap fun ⟨c, _⟩ ↦ c.openGoals

/-- A partial proof tree is complete if it has no remaining open goals. -/
@[expose] def PartialProofTree.isComplete {Goal : Type u} (T : PartialProofTree Goal) : Prop :=
  T.openGoals = []

/-- Every internal tactic expansion in `T` is locally sound with respect to `Valid`:
the validity of the immediate child root goals implies the validity of the parent goal. -/
@[expose] def PartialProofTree.isLocallySound {Goal : Type u} (Valid : Goal → Prop) :
    PartialProofTree Goal → Prop
  | .openGoal _ => True
  | .step g children =>
      ((∀ c ∈ children, Valid c.rootGoal) → Valid g) ∧
        ∀ c ∈ children, c.isLocallySound Valid

@[simp] theorem PartialProofTree.rootGoal_openGoal {Goal : Type u} (g : Goal) :
    (PartialProofTree.openGoal g).rootGoal = g := rfl

@[simp] theorem PartialProofTree.rootGoal_step {Goal : Type u} (g : Goal)
    (children : List (PartialProofTree Goal)) :
    (PartialProofTree.step g children).rootGoal = g := rfl

@[simp] theorem PartialProofTree.openGoals_openGoal {Goal : Type u} (g : Goal) :
    (PartialProofTree.openGoal g).openGoals = [g] := by
  rw [PartialProofTree.openGoals]

private lemma flatMap_attach_eq {α β : Type*} (f : α → List β) (l : List α) :
    (l.attach.flatMap fun x ↦ f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      exact congrArg (f a ++ ·) ih

@[simp] theorem PartialProofTree.openGoals_step {Goal : Type u} (g : Goal)
    (children : List (PartialProofTree Goal)) :
    (PartialProofTree.step g children).openGoals = children.flatMap PartialProofTree.openGoals := by
  rw [PartialProofTree.openGoals]
  exact flatMap_attach_eq PartialProofTree.openGoals children

@[simp] theorem PartialProofTree.isLocallySound_openGoal {Goal : Type u} (Valid : Goal → Prop)
    (g : Goal) : (PartialProofTree.openGoal g).isLocallySound Valid := by
  rw [PartialProofTree.isLocallySound]
  trivial

theorem PartialProofTree.isLocallySound_step_iff {Goal : Type u} (Valid : Goal → Prop)
    (g : Goal) (children : List (PartialProofTree Goal)) :
    (PartialProofTree.step g children).isLocallySound Valid ↔
      ((∀ c ∈ children, Valid c.rootGoal) → Valid g) ∧
        ∀ c ∈ children, c.isLocallySound Valid := by
  rw [PartialProofTree.isLocallySound]

mutual
/-- An MCTS proof search tree stored in `searchtree_glob` (`main.tex:756-778`), consisting of a
goal, a proved flag, and explored tactic branches. -/
inductive SearchTree (Goal : Type u) : Type u
  | node (goal : Goal) (proved : Bool) (branches : List (TacticBranch Goal)) : SearchTree Goal

/-- A single explored tactic branch below a goal node, recording its visit count, proved status,
and resulting subgoal search trees. -/
inductive TacticBranch (Goal : Type u) : Type u
  | mk (visits : ℕ) (proved : Bool) (subgoals : List (SearchTree Goal)) : TacticBranch Goal
end

/-- Root goal stored in a `SearchTree`. -/
@[expose] def SearchTree.goal {Goal : Type u} : SearchTree Goal → Goal
  | .node g _ _ => g

/-- Proved status flag stored at the root of a `SearchTree`. -/
@[expose] def SearchTree.proved {Goal : Type u} : SearchTree Goal → Bool
  | .node _ p _ => p

/-- Explored tactic branches at the root of a `SearchTree`. -/
@[expose] def SearchTree.branches {Goal : Type u} : SearchTree Goal → List (TacticBranch Goal)
  | .node _ _ bs => bs

/-- Visit count of a `TacticBranch`. -/
@[expose] def TacticBranch.visits {Goal : Type u} : TacticBranch Goal → ℕ
  | .mk v _ _ => v

/-- Proved status flag of a `TacticBranch`. -/
@[expose] def TacticBranch.proved {Goal : Type u} : TacticBranch Goal → Bool
  | .mk _ p _ => p

/-- Subgoal trees produced by a `TacticBranch`. -/
@[expose] def TacticBranch.subgoals {Goal : Type u} : TacticBranch Goal → List (SearchTree Goal)
  | .mk _ _ subs => subs

/-- Helper selecting the most-visited branch from a non-empty list, breaking ties in favor of
the earlier branch. -/
@[expose] def maxVisitsBranch {Goal : Type u} :
    TacticBranch Goal → List (TacticBranch Goal) → TacticBranch Goal
  | best, [] => best
  | best, b :: bs =>
      if best.visits < b.visits then maxVisitsBranch b bs else maxVisitsBranch best bs

/-- Branch selection policy of `suggest` (`main.tex:764-766`): select the first proved tactic
branch if one exists; otherwise select the most-visited open tactic branch. -/
@[expose] def selectSuggestBranch {Goal : Type u} (bs : List (TacticBranch Goal)) :
    Option (TacticBranch Goal) :=
  match bs.find? (fun b ↦ b.proved) with
  | some b => some b
  | none =>
      match bs with
      | [] => none
      | b :: rest => some (maxVisitsBranch b rest)

/-- Depth-bounded partial proof extraction `suggest` (`main.tex:756-778`): traverses down the
search tree up to `depth` steps, picking at each goal node the branch chosen by
`selectSuggestBranch`, and leaving an `openGoal` when `depth = 0` or no branch exists. -/
@[expose] def suggest {Goal : Type u} : ℕ → SearchTree Goal → PartialProofTree Goal
  | 0, t => .openGoal t.goal
  | d + 1, .node g _ bs =>
      match selectSuggestBranch bs with
      | none => .openGoal g
      | some b => .step g (b.subgoals.map (suggest d))

/-- Local tactic soundness invariant on a `SearchTree`: every tactic branch reduces its parent
goal to subgoals whose joint validity implies the parent goal. -/
@[expose] def SearchTree.isLocallySound {Goal : Type u} (Valid : Goal → Prop) :
    SearchTree Goal → Prop
  | .node g _ bs =>
      ∀ b ∈ bs,
        match _hb : b with
        | .mk _ _ subs =>
            ((∀ s ∈ subs, Valid s.goal) → Valid g) ∧
              ∀ s ∈ subs, s.isLocallySound Valid
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem ‹b ∈ bs›
  have h2 := List.sizeOf_lt_of_mem ‹s ∈ subs›
  subst _hb
  simp only [SearchTree.node.sizeOf_spec, TacticBranch.mk.sizeOf_spec] at h1 ⊢
  omega

/-- Soundness of the `proved` flags within depth `d`: a node marked `proved` admits a `proved`
branch, and any `proved` branch has all subgoals marked `proved` with strict depth headroom. -/
@[expose] def SearchTree.provedWithin {Goal : Type u} : ℕ → SearchTree Goal → Prop
  | 0, t => t.proved = false
  | d + 1, .node _ p bs =>
      (p = true → ∃ b ∈ bs, b.proved = true) ∧
        ∀ b ∈ bs, b.proved = true → ∀ s ∈ b.subgoals, s.proved = true ∧ s.provedWithin d

/-- Soundness of partial tactical proof trees (`main.tex:177-178`, `756-776`): if every internal
tactic expansion in `T` is locally sound and every remaining open leaf goal in `T.openGoals` is
valid, then the root goal `T.rootGoal` is valid. -/
theorem partialProofTree_sound {Goal : Type u} {Valid : Goal → Prop} :
    ∀ (T : PartialProofTree Goal),
      T.isLocallySound Valid → (∀ g ∈ T.openGoals, Valid g) → Valid T.rootGoal
  | .openGoal g, _, hopen =>
      hopen g (by simp)
  | .step g children, hsound, hopen => by
      rw [PartialProofTree.isLocallySound_step_iff] at hsound
      simp only [PartialProofTree.openGoals_step, List.mem_flatMap] at hopen
      refine hsound.1 fun c hc ↦ ?_
      exact partialProofTree_sound c (hsound.2 c hc) fun leaf hleaf ↦
        hopen leaf ⟨c, hc, hleaf⟩
termination_by T => sizeOf T
decreasing_by
  have hmem := List.sizeOf_lt_of_mem hc
  simp only [PartialProofTree.step.sizeOf_spec]
  omega

/-- A complete locally sound partial proof tree proves its root goal. -/
theorem partialProofTree_complete_sound {Goal : Type u} {Valid : Goal → Prop}
    {T : PartialProofTree Goal} (hsound : T.isLocallySound Valid) (hcomp : T.isComplete) :
    Valid T.rootGoal := by
  refine partialProofTree_sound T hsound fun g hg ↦ ?_
  rw [PartialProofTree.isComplete] at hcomp
  rw [hcomp] at hg
  simp at hg

/-- `maxVisitsBranch` always returns a branch belonging to the input list. -/
theorem maxVisitsBranch_mem {Goal : Type u} :
    ∀ (best : TacticBranch Goal) (bs : List (TacticBranch Goal)),
      maxVisitsBranch best bs ∈ best :: bs
  | best, [] => by
      simp [maxVisitsBranch]
  | best, b :: bs => by
      dsimp only [maxVisitsBranch]
      split_ifs
      · exact List.mem_cons_of_mem best (maxVisitsBranch_mem b bs)
      · have hm := maxVisitsBranch_mem best bs
        simp only [List.mem_cons] at hm ⊢
        rcases hm with heq | hrest
        · left; exact heq
        · right; right; exact hrest

/-- Every branch in `best :: bs` has visit count at most `(maxVisitsBranch best bs).visits`. -/
theorem maxVisitsBranch_ge {Goal : Type u} :
    ∀ (best : TacticBranch Goal) (bs : List (TacticBranch Goal)) (b' : TacticBranch Goal),
      b' ∈ best :: bs → b'.visits ≤ (maxVisitsBranch best bs).visits
  | best, [], b', hb' => by
      simp only [List.mem_singleton] at hb'
      subst hb'
      simp [maxVisitsBranch]
  | best, b :: bs, b', hb' => by
      dsimp only [maxVisitsBranch]
      split_ifs with hlt
      · rcases List.mem_cons.mp hb' with h1 | h2
        · have hstep := maxVisitsBranch_ge b bs b (by simp)
          rw [h1]
          omega
        · exact maxVisitsBranch_ge b bs b' h2
      · rcases List.mem_cons.mp hb' with h1 | h2
        · rw [h1]
          exact maxVisitsBranch_ge best bs best (by simp)
        · rcases List.mem_cons.mp h2 with h2a | h2b
          · have hstep := maxVisitsBranch_ge best bs best (by simp)
            rw [h2a]
            omega
          · exact maxVisitsBranch_ge best bs b' (List.mem_cons_of_mem best h2b)

/-- Any branch returned by `selectSuggestBranch` belongs to the node's branch list. -/
theorem selectSuggestBranch_mem {Goal : Type u} {bs : List (TacticBranch Goal)}
    {b : TacticBranch Goal} (h : selectSuggestBranch bs = some b) : b ∈ bs := by
  dsimp only [selectSuggestBranch] at h
  cases hfind : bs.find? (fun x ↦ x.proved) with
  | some b₀ =>
      simp only [hfind, Option.some.injEq] at h
      subst h
      exact List.mem_of_find?_eq_some hfind
  | none =>
      simp only [hfind] at h
      cases bs with
      | nil => simp at h
      | cons b₀ rest =>
          simp only [Option.some.injEq] at h
          subst h
          exact maxVisitsBranch_mem b₀ rest

/-- Whenever at least one tactic branch is proved, `selectSuggestBranch` selects a proved branch
(`main.tex:764-765`). -/
theorem selectSuggestBranch_proved {Goal : Type u} {bs : List (TacticBranch Goal)}
    (h : ∃ b ∈ bs, b.proved = true) :
    ∃ b ∈ bs, selectSuggestBranch bs = some b ∧ b.proved = true := by
  rcases List.find?_isSome.mpr h with hsome
  cases hfind : bs.find? (fun x ↦ x.proved) with
  | none =>
      simp [hfind] at hsome
  | some b =>
      refine ⟨b, List.mem_of_find?_eq_some hfind, ?_, List.find?_some hfind⟩
      simp [selectSuggestBranch, hfind]

/-- When no tactic branch is proved, `selectSuggestBranch` selects a branch with maximum visit
count among all open tactic branches (`main.tex:765-766`). -/
theorem selectSuggestBranch_maxVisits_of_unproved {Goal : Type u}
    {bs : List (TacticBranch Goal)} {b : TacticBranch Goal}
    (hunp : ∀ x ∈ bs, x.proved = false) (h : selectSuggestBranch bs = some b) :
    ∀ x ∈ bs, x.visits ≤ b.visits := by
  have hfind : bs.find? (fun x ↦ x.proved) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp [hunp x hx]
  simp only [selectSuggestBranch, hfind] at h
  cases bs with
  | nil => simp at h
  | cons b₀ rest =>
      simp only [Option.some.injEq] at h
      subst h
      intro x hx
      exact maxVisitsBranch_ge b₀ rest x hx

/-- `suggest` preserves the root goal of the search tree. -/
theorem suggest_rootGoal {Goal : Type u} :
    ∀ (d : ℕ) (t : SearchTree Goal), (suggest d t).rootGoal = t.goal
  | 0, .node _ _ _ => rfl
  | d + 1, .node g _ bs => by
      dsimp only [suggest]
      cases selectSuggestBranch bs <;> rfl

/-- `suggest` always extracts a locally sound partial proof tree from a locally sound search
tree (`main.tex:767-769`). -/
theorem suggest_isLocallySound {Goal : Type u} {Valid : Goal → Prop} :
    ∀ (d : ℕ) (t : SearchTree Goal),
      t.isLocallySound Valid → (suggest d t).isLocallySound Valid
  | 0, t, _ => by
      simp [suggest]
  | d + 1, .node g p bs, hsound => by
      dsimp only [suggest]
      cases hsel : selectSuggestBranch bs with
      | none =>
          simp
      | some b =>
          have hmem : b ∈ bs := selectSuggestBranch_mem hsel
          rw [SearchTree.isLocallySound] at hsound
          have hb := hsound b hmem
          cases hb_eq : b with
          | mk v pb subs =>
              subst hb_eq
              dsimp only at hb
              rw [PartialProofTree.isLocallySound_step_iff]
              constructor
              · intro hch
                refine hb.1 fun s hs ↦ ?_
                have h := hch (suggest d s) (List.mem_map_of_mem hs)
                rwa [suggest_rootGoal] at h
              · intro c hc
                rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
                exact suggest_isLocallySound d s (hb.2 s hs)

/-- Soundness of partial proof advice extracted by `suggest` (`main.tex:767-769`): proving all
remaining open goals left by `suggest d t` proves the root goal `t.goal`. -/
theorem suggest_sound {Goal : Type u} {Valid : Goal → Prop} (d : ℕ) (t : SearchTree Goal)
    (hsound : t.isLocallySound Valid)
    (hopen : ∀ g ∈ (suggest d t).openGoals, Valid g) : Valid t.goal := by
  have h := partialProofTree_sound (suggest d t) (suggest_isLocallySound d t hsound) hopen
  rwa [suggest_rootGoal] at h

/-- If a goal is proved within `suggest_depth` `d`, then `suggest d t` extracts a complete proof
tree with no remaining open goals (`main.tex:764-766`, `777-778`). -/
theorem suggest_complete_of_provedWithin {Goal : Type u} :
    ∀ (d : ℕ) (t : SearchTree Goal),
      t.proved = true → t.provedWithin d → (suggest d t).isComplete
  | 0, t, hpt, hpw => by
      rw [SearchTree.provedWithin] at hpw
      simp [hpt] at hpw
  | d + 1, .node g p bs, hpt, hpw => by
      dsimp only [SearchTree.proved] at hpt
      rw [SearchTree.provedWithin] at hpw
      rcases selectSuggestBranch_proved (hpw.1 hpt) with ⟨b, hb_mem, hsel, hbp⟩
      simp only [PartialProofTree.isComplete, suggest, hsel, PartialProofTree.openGoals_step,
        List.flatMap_eq_nil_iff, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro s hs
      have hsub := hpw.2 b hb_mem hbp s hs
      exact suggest_complete_of_provedWithin d s hsub.1 hsub.2

/-- End-to-end soundness for proved search trees: if `t` is locally sound and proved within
depth `d`, then its root goal is valid. -/
theorem suggest_valid_of_provedWithin {Goal : Type u} {Valid : Goal → Prop}
    (d : ℕ) (t : SearchTree Goal)
    (hsound : t.isLocallySound Valid) (hpt : t.proved = true) (hpw : t.provedWithin d) :
    Valid t.goal := by
  have h := partialProofTree_complete_sound (suggest_isLocallySound d t hsound)
    (suggest_complete_of_provedWithin d t hpt hpw)
  rwa [suggest_rootGoal] at h

/-- Unconditional non-degenerate witness inhabiting `SearchTree`, `isLocallySound`,
`provedWithin`, branch selection (`selectSuggestBranch`), and complete proof extraction via
`suggest` on a multi-branch search tree over `ℕ` goals (validity `Even`). -/
theorem tactic_suggest_nonvacuity_witness :
    ∃ (t : SearchTree ℕ),
      t.goal = 4 ∧
      t.isLocallySound Even ∧
      t.proved = true ∧
      t.provedWithin 2 ∧
      (suggest 2 t).isComplete ∧
      Even t.goal := by
  let sub1 : SearchTree ℕ := .node 2 true [.mk 3 true []]
  let sub2 : SearchTree ℕ := .node 2 true [.mk 2 true []]
  let unprovedBranch : TacticBranch ℕ := .mk 10 false [.node 3 false []]
  let provedBranch : TacticBranch ℕ := .mk 4 true [sub1, sub2]
  let root : SearchTree ℕ := .node 4 true [unprovedBranch, provedBranch]
  have hsub1 : sub1.isLocallySound Even := by
    rw [SearchTree.isLocallySound]
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨fun _ ↦ ⟨1, rfl⟩, fun s hs ↦ by simp at hs⟩
  have hsub2 : sub2.isLocallySound Even := by
    rw [SearchTree.isLocallySound]
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨fun _ ↦ ⟨1, rfl⟩, fun s hs ↦ by simp at hs⟩
  have hroot : root.isLocallySound Even := by
    rw [SearchTree.isLocallySound]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨fun _ ↦ ⟨2, rfl⟩, fun s hs ↦ ?_⟩
      simp only [List.mem_singleton] at hs
      subst hs
      rw [SearchTree.isLocallySound]
      intro b' hb'
      simp at hb'
    · refine ⟨fun _ ↦ ⟨2, rfl⟩, fun s hs ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hsub1
      · exact hsub2
  have hpw1 : sub1.provedWithin 1 := by
    rw [SearchTree.provedWithin]
    refine ⟨fun _ ↦ ⟨.mk 3 true [], by simp, rfl⟩, fun b hb _ s hs ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    simp [TacticBranch.subgoals] at hs
  have hpw2 : sub2.provedWithin 1 := by
    rw [SearchTree.provedWithin]
    refine ⟨fun _ ↦ ⟨.mk 2 true [], by simp, rfl⟩, fun b hb _ s hs ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    simp [TacticBranch.subgoals] at hs
  have hpw : root.provedWithin 2 := by
    rw [SearchTree.provedWithin]
    refine ⟨fun _ ↦ ⟨provedBranch, by simp, rfl⟩, fun b hb hbp s hs ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · simp [unprovedBranch, TacticBranch.proved] at hbp
    · simp only [provedBranch, TacticBranch.subgoals, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨rfl, hpw1⟩
      · exact ⟨rfl, hpw2⟩
  exact ⟨root, rfl, hroot, rfl, hpw,
    suggest_complete_of_provedWithin 2 root rfl hpw,
    suggest_valid_of_provedWithin 2 root hroot rfl hpw⟩

/-! ### Section 3: Tree Neural Networks and Dataset Extraction (`main.tex:505-595`) -/

/-- A Tree Neural Network (TNN) for a ranked operator language `L` with embedding dimension `d`
(`main.tex:511-521`). Each operator of arity `a` acts on `a` child embeddings in
`EuclideanSpace ℝ (Fin d)` (for `a = 0`, a trainable embedding vector), and `head` maps the root
embedding to a real provability estimate. -/
structure TreeNeuralNetwork (L : FirstOrder.Language) (d : ℕ) where
  /-- Operator neural networks (`ℝ^(a × d) → ℝ^d`, and trainable vectors in `ℝ^d` for `a = 0`),
  packaged as a canonical `FirstOrder.Language.Structure` on `EuclideanSpace ℝ (Fin d)`. -/
  toStructure : L.Structure (EuclideanSpace ℝ (Fin d))
  /-- Head network mapping a goal embedding in `ℝ^d` to a scalar provability estimate. -/
  head : EuclideanSpace ℝ (Fin d) → ℝ

/-- Recursive bottom-up embedding of a term `t : L.Term α` with leaf variable assignment `v`
(`main.tex:516-518`), reusing Mathlib's `FirstOrder.Language.Term.realize`. -/
@[expose] def TreeNeuralNetwork.embedWith {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d) (v : α → EuclideanSpace ℝ (Fin d)) (t : L.Term α) :
    EuclideanSpace ℝ (Fin d) :=
  let _ := tnn.toStructure
  t.realize v

/-- Bottom-up embedding of a closed goal term `t : L.Term Empty`. -/
@[expose] def TreeNeuralNetwork.embed {L : FirstOrder.Language} {d : ℕ}
    (tnn : TreeNeuralNetwork L d) (t : L.Term Empty) : EuclideanSpace ℝ (Fin d) :=
  tnn.embedWith Empty.elim t

/-- Scalar provability estimate produced by applying `tnn.head` to the root embedding
(`main.tex:519-521`). -/
@[expose] def TreeNeuralNetwork.evalWith {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d) (v : α → EuclideanSpace ℝ (Fin d)) (t : L.Term α) : ℝ :=
  tnn.head (tnn.embedWith v t)

/-- Scalar provability estimate for a closed goal term `t : L.Term Empty`. -/
@[expose] def TreeNeuralNetwork.eval {L : FirstOrder.Language} {d : ℕ}
    (tnn : TreeNeuralNetwork L d) (t : L.Term Empty) : ℝ :=
  tnn.head (tnn.embed t)

/-- Number of operator nodes in a term `t : L.Term α` (`main.tex:585-586`, where goals with
`≥ 80` operators are filtered out). -/
@[expose] def termOpCount {L : FirstOrder.Language} {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => 1 + ∑ i, termOpCount (ts i)

/-- Positive-preference deduplication label (`main.tex:581-584`): from a list of `(goal, proved)`
observations collected from successful searches, `goal` is labeled positive (`some true`) if it
occurs at least once as proved, negative (`some false`) if it occurs only unproven, and `none`
if it does not occur. -/
@[expose] def extractLabel {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) : Option Bool :=
  if obs.any (fun p ↦ p.1 == g && p.2) then some true
  else if obs.any (fun p ↦ p.1 == g) then some false
  else none

/-- Variable leaf evaluation equation for `TreeNeuralNetwork.embedWith`. -/
@[simp] theorem tnn_embedWith_var {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d) (v : α → EuclideanSpace ℝ (Fin d)) (x : α) :
    tnn.embedWith v (.var x) = v x := rfl

/-- Structural recursion equation for `TreeNeuralNetwork.embedWith` (`main.tex:516-518`):
an operator of arity `a` combines the embeddings of its `a` child subtrees. -/
@[simp] theorem tnn_embedWith_func {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d) (v : α → EuclideanSpace ℝ (Fin d)) {a : ℕ}
    (f : L.Functions a) (ts : Fin a → L.Term α) :
    tnn.embedWith v (.func f ts) =
      @FirstOrder.Language.Structure.funMap L _ tnn.toStructure a f
        (fun i ↦ tnn.embedWith v (ts i)) := by
  dsimp only [TreeNeuralNetwork.embedWith]
  let _ := tnn.toStructure
  exact FirstOrder.Language.Term.realize_func v f ts

/-- Nullary operators (`a = 0`) act as constant trainable embeddings in `ℝ^d`
(`main.tex:513-516`). -/
theorem tnn_embed_const {L : FirstOrder.Language} {d : ℕ}
    (tnn : TreeNeuralNetwork L d) (c : L.Functions 0) :
    tnn.embed (.func c Fin.elim0) =
      @FirstOrder.Language.Structure.funMap L _ tnn.toStructure 0 c Fin.elim0 := by
  dsimp only [TreeNeuralNetwork.embed]
  rw [tnn_embedWith_func]
  congr 1
  ext i
  exact Fin.elim0 i

/-- Structural compositionality / congruence: replacing child subtrees with subtrees having
identical embeddings preserves both the parent embedding and the TNN provability estimate. -/
theorem tnn_embedWith_congr {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d) (v : α → EuclideanSpace ℝ (Fin d)) {a : ℕ}
    (f : L.Functions a) {ts₁ ts₂ : Fin a → L.Term α}
    (h : ∀ i : Fin a, tnn.embedWith v (ts₁ i) = tnn.embedWith v (ts₂ i)) :
    tnn.embedWith v (.func f ts₁) = tnn.embedWith v (.func f ts₂) ∧
      tnn.evalWith v (.func f ts₁) = tnn.evalWith v (.func f ts₂) := by
  have hem : tnn.embedWith v (.func f ts₁) = tnn.embedWith v (.func f ts₂) := by
    simp only [tnn_embedWith_func]
    congr 1
    funext i
    exact h i
  exact ⟨hem, congrArg tnn.head hem⟩

/-- The uniform baseline value function (`main.tex:574-575`) assigns reward `1` to every goal
independently of its tree structure. -/
theorem tnn_eval_uniform {L : FirstOrder.Language} {d : ℕ}
    (tnn : TreeNeuralNetwork L d) (hunif : ∀ x, tnn.head x = 1) (t : L.Term Empty) :
    tnn.eval t = 1 :=
  hunif (tnn.embed t)

/-- If the head network maps into `[0, 1]`, every goal receives a provability estimate in
`[0, 1]`. -/
theorem tnn_eval_mem_Icc_of_head {L : FirstOrder.Language} {d : ℕ}
    (tnn : TreeNeuralNetwork L d) (hhead : ∀ x, tnn.head x ∈ Set.Icc (0 : ℝ) 1)
    (t : L.Term Empty) :
    tnn.eval t ∈ Set.Icc (0 : ℝ) 1 :=
  hhead (tnn.embed t)

/-- If every operator network in `tnn` is continuous, then the bottom-up term embedding
`v ↦ tnn.embedWith v t` is continuous in the leaf embeddings. -/
theorem tnn_embedWith_continuous {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d)
    (hcont : ∀ (a : ℕ) (f : L.Functions a),
      Continuous (@FirstOrder.Language.Structure.funMap L _ tnn.toStructure a f)) :
    ∀ t : L.Term α, Continuous (fun v : α → EuclideanSpace ℝ (Fin d) ↦ tnn.embedWith v t)
  | .var x =>
      continuous_apply x
  | .func f ts => by
      have harg : Continuous (fun (v : α → EuclideanSpace ℝ (Fin d)) (i : Fin _) ↦
          tnn.embedWith v (ts i)) :=
        continuous_pi fun i ↦ tnn_embedWith_continuous tnn hcont (ts i)
      have hfun : (fun v : α → EuclideanSpace ℝ (Fin d) ↦ tnn.embedWith v (.func f ts)) =
          (@FirstOrder.Language.Structure.funMap L _ tnn.toStructure _ f) ∘
            (fun (v : α → EuclideanSpace ℝ (Fin d)) (i : Fin _) ↦ tnn.embedWith v (ts i)) := by
        funext v
        exact tnn_embedWith_func tnn v f ts
      rw [hfun]
      exact (hcont _ f).comp harg

/-- If every operator network and the head network are continuous, then the TNN provability
estimator `v ↦ tnn.evalWith v t` is continuous. -/
theorem tnn_evalWith_continuous {L : FirstOrder.Language} {d : ℕ} {α : Type*}
    (tnn : TreeNeuralNetwork L d)
    (hcont : ∀ (a : ℕ) (f : L.Functions a),
      Continuous (@FirstOrder.Language.Structure.funMap L _ tnn.toStructure a f))
    (hhead : Continuous tnn.head) (t : L.Term α) :
    Continuous (fun v : α → EuclideanSpace ℝ (Fin d) ↦ tnn.evalWith v t) :=
  hhead.comp (tnn_embedWith_continuous tnn hcont t)

/-- Logistic sigmoid activation `σ(x) = (1 + exp(-x))⁻¹`, mapping real head outputs into
`(0, 1)`. -/
@[expose] noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- The logistic sigmoid strictly maps every real number into `(0, 1)`. -/
theorem sigmoid_mem_Ioo (x : ℝ) : sigmoid x ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [sigmoid]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 1 < 1 + Real.exp (-x) := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩

/-- Ranked HOL4 operator symbols appearing in the Figure 2 running example
`2 × SUM (n + 1) I = n × (n + 1)` (`main.tex:525-570`). -/
inductive Fig2Op : ℕ → Type
  | constN : Fig2Op 0
  | constOne : Fig2Op 0
  | constTwo : Fig2Op 0
  | constId : Fig2Op 0
  | addOp : Fig2Op 2
  | mulOp : Fig2Op 2
  | sumOp : Fig2Op 2
  | eqOp : Fig2Op 2

/-- First-order operator signature for Figure 2 (`main.tex:525-570`). -/
@[expose] def fig2Language : FirstOrder.Language where
  Functions := Fig2Op
  Relations := fun _ ↦ Empty

/-- The closed goal term `2 × SUM (n + 1) I = n × (n + 1)` represented as a term in
`fig2Language` (`main.tex:525-570`). -/
@[expose] def fig2RunningTerm : fig2Language.Term Empty :=
  let tN : fig2Language.Term Empty := .func Fig2Op.constN Fin.elim0
  let t1 : fig2Language.Term Empty := .func Fig2Op.constOne Fin.elim0
  let t2 : fig2Language.Term Empty := .func Fig2Op.constTwo Fin.elim0
  let tI : fig2Language.Term Empty := .func Fig2Op.constId Fin.elim0
  let tN1 : fig2Language.Term Empty := .func Fig2Op.addOp ![tN, t1]
  let tSum : fig2Language.Term Empty := .func Fig2Op.sumOp ![tN1, tI]
  let tLhs : fig2Language.Term Empty := .func Fig2Op.mulOp ![t2, tSum]
  let tRhs : fig2Language.Term Empty := .func Fig2Op.mulOp ![tN, tN1]
  .func Fig2Op.eqOp ![tLhs, tRhs]

/-- Concrete Figure 2 TNN witness with embedding dimension `d = 16` (`main.tex:587`), continuous
operator networks on `EuclideanSpace ℝ (Fin 16)`, sigmoid head mapping into `(0, 1)`, and
operator count `13 < 80` (`main.tex:585-586`). -/
theorem fig2_tnn_nonvacuity_witness :
    ∃ (tnn : TreeNeuralNetwork fig2Language 16),
      termOpCount fig2RunningTerm = 13 ∧
      termOpCount fig2RunningTerm < 80 ∧
      (∀ (a : ℕ) (f : fig2Language.Functions a),
        Continuous (@FirstOrder.Language.Structure.funMap fig2Language _ tnn.toStructure a f)) ∧
      tnn.eval fig2RunningTerm ∈ Set.Ioo (0 : ℝ) 1 := by
  let struct16 : fig2Language.Structure (EuclideanSpace ℝ (Fin 16)) :=
    { funMap := fun {a} f xs ↦
        match a, f with
        | 0, Fig2Op.constN => 0
        | 0, Fig2Op.constOne => 0
        | 0, Fig2Op.constTwo => 0
        | 0, Fig2Op.constId => 0
        | 2, Fig2Op.addOp => xs 0 + xs 1
        | 2, Fig2Op.mulOp => xs 0 + xs 1
        | 2, Fig2Op.sumOp => xs 0 + xs 1
        | 2, Fig2Op.eqOp => xs 0 - xs 1
      RelMap := fun r _ ↦ Empty.elim r }
  let tnn : TreeNeuralNetwork fig2Language 16 :=
    { toStructure := struct16
      head := fun v ↦ sigmoid (v 0) }
  have hcount : termOpCount fig2RunningTerm = 13 := by
    simp [fig2RunningTerm, termOpCount, Fin.sum_univ_two]
  have hcont : ∀ (a : ℕ) (f : fig2Language.Functions a),
      Continuous (@FirstOrder.Language.Structure.funMap fig2Language _ tnn.toStructure a f) := by
    intro a f
    cases f with
    | constN => exact continuous_const
    | constOne => exact continuous_const
    | constTwo => exact continuous_const
    | constId => exact continuous_const
    | addOp => exact (continuous_apply 0).add (continuous_apply 1)
    | mulOp => exact (continuous_apply 0).add (continuous_apply 1)
    | sumOp => exact (continuous_apply 0).add (continuous_apply 1)
    | eqOp => exact (continuous_apply 0).sub (continuous_apply 1)
  refine ⟨tnn, hcount, by omega, hcont, ?_⟩
  exact sigmoid_mem_Ioo _

private lemma any_pos_iff {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) :
    obs.any (fun p ↦ p.1 == g && p.2) = true ↔ (g, true) ∈ obs := by
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨⟨g', b⟩, hmem, hb⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact hmem
  · intro h
    exact List.any_eq_true.mpr ⟨(g, true), h, by simp⟩

private lemma any_goal_iff {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) :
    obs.any (fun p ↦ p.1 == g) = true ↔ ∃ b : Bool, (g, b) ∈ obs := by
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨⟨g', b⟩, hmem, hb⟩
    simp only [beq_iff_eq] at hb
    subst hb
    exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩
    exact List.any_eq_true.mpr ⟨(g, b), hmem, by simp⟩

/-- Positive-preference deduplication (`main.tex:581-584`): a goal receives a positive label iff
it was observed proved in at least one collected proof attempt. -/
theorem extractLabel_eq_some_true_iff {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) :
    extractLabel obs g = some true ↔ (g, true) ∈ obs := by
  rw [← any_pos_iff]
  dsimp only [extractLabel]
  split_ifs <;> simp_all

/-- Positive-preference deduplication (`main.tex:581-584`): a goal receives a negative label iff
it was observed unproven and never observed proved. -/
theorem extractLabel_eq_some_false_iff {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) :
    extractLabel obs g = some false ↔ (g, false) ∈ obs ∧ (g, true) ∉ obs := by
  dsimp only [extractLabel]
  split_ifs with hpos hneg
  · have ht := (any_pos_iff obs g).mp hpos
    simp [ht]
  · have hnt : (g, true) ∉ obs := mt (any_pos_iff obs g).mpr hpos
    rcases (any_goal_iff obs g).mp hneg with ⟨b, hb⟩
    cases b with
    | false => simp [hb, hnt]
    | true => exact (hnt hb).elim
  · simp only [false_iff, not_and]
    intro hf _
    exact hneg ((any_goal_iff obs g).mpr ⟨false, hf⟩)

/-- A goal receives no dataset entry iff it never appears in `obs`. -/
theorem extractLabel_eq_none_iff {Goal : Type u} [DecidableEq Goal]
    (obs : List (Goal × Bool)) (g : Goal) :
    extractLabel obs g = none ↔ ∀ b : Bool, (g, b) ∉ obs := by
  dsimp only [extractLabel]
  split_ifs with hpos hneg
  · have ht := (any_pos_iff obs g).mp hpos
    simp only [false_iff, not_forall, not_not]
    exact ⟨true, ht⟩
  · rcases (any_goal_iff obs g).mp hneg with ⟨b, hb⟩
    simp only [false_iff, not_forall, not_not]
    exact ⟨b, hb⟩
  · simp only [true_iff]
    intro b hb
    exact hneg ((any_goal_iff obs g).mpr ⟨b, hb⟩)

end Papers.arxiv_2109_03234

end
