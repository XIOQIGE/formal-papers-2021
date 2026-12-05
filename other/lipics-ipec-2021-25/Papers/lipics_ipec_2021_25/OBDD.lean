module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Ordered Binary Decision Diagrams and Residual Subfunction Characterization

This module formalizes Ordered Binary Decision Diagrams (OBDDs) on top of
`Cslib.BranchingPrograms.BranchingProgram` and proves both directions of Wegener's characterization
of OBDD size in terms of satisfiable residual Boolean functions (Definition 2 and Proposition 3
of the source paper), together with the essential-variable lower bound.

## Main definitions

* `Papers.«lipics-ipec-2021-25».OBDD`: a deterministic branching program ordered along a variable
  permutation `π : Fin (Fintype.card V) ≃ V`.
* `Papers.«lipics-ipec-2021-25».obddSize`: the minimum number of nodes of an OBDD computing a
  Boolean function `f : (V → Bool) → Bool`.
* `Papers.«lipics-ipec-2021-25».prefixSet`: the prefix `{π 0, ..., π (k - 1)}` of a variable
  ordering `π`.
* `Papers.«lipics-ipec-2021-25».residualFn`, `Papers.«lipics-ipec-2021-25».satResiduals`:
  residual Boolean functions induced by extendable partial assignments on a variable subset `U`.

## Main results

* `Papers.«lipics-ipec-2021-25».obddSize_ge_of_forall_perm`: lower bound (Proposition 3, part 1).
* `Papers.«lipics-ipec-2021-25».obddSize_le_of_exists_perm`: upper bound (Proposition 3, part 2).
* `Papers.«lipics-ipec-2021-25».card_essential_le_obddSize`: every essential variable must be
  queried by at least one node.
-/

public section

namespace Papers.lipics_ipec_2021_25

open Cslib.BranchingPrograms

section StepInspection

variable {ι α : Type*}

/-- Extract the action (`Step`) at node `v` of a topological sequence of branching-program nodes. -/
@[expose] def nodesStepAt :
    {n : ℕ} → BranchingProgram.Nodes ι α n → (v : Fin n) →
      BranchingProgram.Step ι α (Fin v.val)
  | _, .empty, v => v.elim0
  | _, .node P s, v => Fin.lastCases (motive := fun w => BranchingProgram.Step ι α (Fin w.val))
      s (fun w => nodesStepAt P w) v

@[simp] theorem nodesStepAt_node_last {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (s : BranchingProgram.Step ι α (Fin n)) :
    nodesStepAt (P.node s) (Fin.last n) = s := by
  simp [nodesStepAt]

@[simp] theorem nodesStepAt_node_castSucc {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (s : BranchingProgram.Step ι α (Fin n)) (v : Fin n) :
    nodesStepAt (P.node s) v.castSucc = nodesStepAt P v := by
  simp [nodesStepAt]

/-- Evaluation at a sink node identified by `nodesStepAt`. -/
theorem nodes_eval_of_stepAt_sink {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (x : ι → α) {v : Fin n} {b : Bool} (hv : nodesStepAt P v = .sink b) :
    P.eval x v = b := by
  induction P with
  | empty => exact v.elim0
  | node P s ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStepAt_node_last] at hv
      subst hv
      exact BranchingProgram.Nodes.eval_node_last_sink P b x
    | cast w =>
      rw [nodesStepAt_node_castSucc] at hv
      rw [BranchingProgram.Nodes.eval_node_castSucc]
      exact ih hv

/-- Evaluation at a branch node identified by `nodesStepAt`. -/
theorem nodes_eval_of_stepAt_branch {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (x : ι → α) {v : Fin n} {i : ι} {next : α → Fin v.val}
    (hv : nodesStepAt P v = .branch i next) :
    P.eval x v = P.eval x ((next (x i)).castLE v.isLt.le) := by
  induction P with
  | empty => exact v.elim0
  | node P s ih =>
    induction v using Fin.lastCases with
    | last =>
      rw [nodesStepAt_node_last] at hv
      subst hv
      rw [BranchingProgram.Nodes.eval_node_last_branch]
      exact (BranchingProgram.Nodes.eval_node_castSucc P (.branch i next) x (next (x i))).symm
    | cast w =>
      rw [nodesStepAt_node_castSucc] at hv
      rw [BranchingProgram.Nodes.eval_node_castSucc, ih hv]
      exact (BranchingProgram.Nodes.eval_node_castSucc P s x ((next (x i)).castLE w.isLt.le)).symm

/-- `nodesStepAt` of `BranchingProgram.Nodes.ofFn f` recovers `f`. -/
theorem nodesStepAt_ofFn :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k))
      (k : ℕ) (hk : k < n),
      nodesStepAt (BranchingProgram.Nodes.ofFn f) ⟨k, hk⟩ = f k hk
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · change nodesStepAt (BranchingProgram.Nodes.ofFn f) (⟨k, hlt⟩ : Fin n).castSucc = f k hk
      rw [BranchingProgram.Nodes.ofFn, nodesStepAt_node_castSucc]
      exact nodesStepAt_ofFn (fun j hj => f j (Nat.lt_succ_of_lt hj)) k hlt
    · change nodesStepAt (BranchingProgram.Nodes.ofFn f) (Fin.last k) = f k hk
      rw [BranchingProgram.Nodes.ofFn, nodesStepAt_node_last]

end StepInspection

section OBDDDef

variable {V : Type*}

/-- A topological sequence of Boolean branching-program nodes is ordered with respect to
`ord : V → ℕ` if every edge between two query nodes strictly increases `ord` of the queried
variable. Because `ord` strictly increases along every directed path of query nodes, this
simultaneously enforces both the read-once and ordered properties. -/
@[expose] def NodesOrdered (ord : V → ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) : Prop :=
  ∀ (v : Fin n) (x : V) (next : Bool → Fin v.val),
    nodesStepAt P v = .branch x next →
    ∀ (b : Bool) (y : V) (next' : Bool → Fin (next b).val),
      nodesStepAt P ((next b).castLE v.isLt.le) = .branch y next' →
      ord x < ord y

/-- An Ordered Binary Decision Diagram (OBDD) over finite variable set `V`: a deterministic
Boolean branching program whose query nodes strictly respect a variable permutation
`perm : Fin (Fintype.card V) ≃ V`. -/
structure OBDD (V : Type*) [Fintype V] where
  /-- The underlying deterministic branching program. -/
  bp : BranchingProgram V Bool
  /-- The linear variable ordering. -/
  perm : Fin (Fintype.card V) ≃ V
  /-- Every edge between non-sink nodes strictly follows `perm`. -/
  ordered : NodesOrdered (fun v => (perm.symm v).val) bp.nodes

namespace OBDD

/-- The size (number of vertices) of an OBDD. -/
@[expose] def size [Fintype V] (Z : OBDD V) : ℕ := Z.bp.size

/-- The Boolean function computed by an OBDD. -/
@[expose] def eval [Fintype V] (Z : OBDD V) (x : V → Bool) : Bool := Z.bp.eval x

/-- Constant OBDD with a single sink node. -/
@[expose] def const [Fintype V] (b : Bool) (π : Fin (Fintype.card V) ≃ V) : OBDD V where
  bp := BranchingProgram.const V Bool b
  perm := π
  ordered v x next hv := by
    have h0 : v = Fin.last 0 := Fin.eq_zero v
    subst h0
    change nodesStepAt (BranchingProgram.Nodes.empty.node (.sink b)) (Fin.last 0) = _ at hv
    rw [nodesStepAt_node_last] at hv
    cases hv

@[simp] theorem eval_const [Fintype V] (b : Bool) (π : Fin (Fintype.card V) ≃ V) (x : V → Bool) :
    (OBDD.const b π).eval x = b :=
  BranchingProgram.eval_const b x

@[simp] theorem size_const [Fintype V] (b : Bool) (π : Fin (Fintype.card V) ≃ V) :
    (OBDD.const b π).size = 1 :=
  rfl

end OBDD

/-- The minimum size of an OBDD computing a Boolean function `f : (V → Bool) → Bool`. -/
noncomputable def obddSize [Fintype V] (f : (V → Bool) → Bool) : ℕ :=
  sInf { m : ℕ | ∃ Z : OBDD V, Z.size = m ∧ Z.eval = f }

/-- The prefix of the first `k` variables under a permutation `π : Fin (Fintype.card V) ≃ V`. -/
def prefixSet [Fintype V] (π : Fin (Fintype.card V) ≃ V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => (π.symm v).val < k

@[simp] theorem mem_prefixSet [Fintype V] {π : Fin (Fintype.card V) ≃ V} {k : ℕ} {v : V} :
    v ∈ prefixSet π k ↔ (π.symm v).val < k := by
  simp [prefixSet]

theorem prefixSet_zero [Fintype V] (π : Fin (Fintype.card V) ≃ V) : prefixSet π 0 = ∅ := by
  ext v
  simp [prefixSet]

theorem prefixSet_card [Fintype V] (π : Fin (Fintype.card V) ≃ V) :
    prefixSet π (Fintype.card V) = Finset.univ := by
  ext v
  simp [prefixSet]

/-- Merge a partial assignment `a` on `U` with a completion `b` outside `U`. -/
@[expose] def mergeAssign [DecidableEq V] (U : Finset V) (a b : V → Bool) : V → Bool :=
  fun v => if v ∈ U then a v else b v

@[simp] theorem mergeAssign_of_mem [DecidableEq V] {U : Finset V} {a b : V → Bool} {v : V}
    (hv : v ∈ U) : mergeAssign U a b v = a v := by
  simp [mergeAssign, hv]

@[simp] theorem mergeAssign_of_notMem [DecidableEq V] {U : Finset V} {a b : V → Bool} {v : V}
    (hv : v ∉ U) : mergeAssign U a b v = b v := by
  simp [mergeAssign, hv]

/-- A partial assignment `a` on `U` is extendable for `f` if some completion makes `f` true. -/
@[expose] def IsExtendable [DecidableEq V] (f : (V → Bool) → Bool) (U : Finset V) (a : V → Bool) :
    Prop :=
  ∃ b : V → Bool, f (mergeAssign U a b) = true

theorem isExtendable_iff [DecidableEq V] {f : (V → Bool) → Bool} {U : Finset V} {a : V → Bool} :
    IsExtendable f U a ↔ ∃ b : V → Bool, f (mergeAssign U a b) = true :=
  Iff.rfl

/-- The residual Boolean function of `f` obtained by fixing variables in `U` according to `a`. -/
@[expose] def residualFn [DecidableEq V] (f : (V → Bool) → Bool) (U : Finset V) (a : V → Bool) :
    (V → Bool) → Bool :=
  fun b => f (mergeAssign U a b)

@[simp] theorem residualFn_apply [DecidableEq V] (f : (V → Bool) → Bool) (U : Finset V)
    (a b : V → Bool) : residualFn f U a b = f (mergeAssign U a b) :=
  rfl

/-- The set `BF_f(U)` of all residual Boolean functions `f|_a` for extendable assignments `a`
on `U`. -/
noncomputable def satResiduals [Fintype V] [DecidableEq V] (f : (V → Bool) → Bool) (U : Finset V) :
    Finset ((V → Bool) → Bool) := by
  classical
  exact (Finset.univ.filter (IsExtendable f U)).image (residualFn f U)

theorem mem_satResiduals [Fintype V] [DecidableEq V] {f : (V → Bool) → Bool} {U : Finset V}
    {g : (V → Bool) → Bool} :
    g ∈ satResiduals f U ↔ ∃ a : V → Bool, IsExtendable f U a ∧ residualFn f U a = g := by
  classical
  simp [satResiduals]

/-- A residual function depends only on the values of `a` on `U`. -/
theorem residualFn_congr [DecidableEq V] {f : (V → Bool) → Bool} {U : Finset V}
    {a₁ a₂ : V → Bool} (h : ∀ v ∈ U, a₁ v = a₂ v) :
    residualFn f U a₁ = residualFn f U a₂ := by
  funext b
  simp only [residualFn]
  congr 1
  funext v
  simp only [mergeAssign]
  by_cases hv : v ∈ U
  · simp [hv, h v hv]
  · simp [hv]

/-- Evaluating a residual function depends only on values outside `U`. -/
theorem residualFn_eval_congr [DecidableEq V] {f : (V → Bool) → Bool} {U : Finset V}
    {a b₁ b₂ : V → Bool} (h : ∀ v, v ∉ U → b₁ v = b₂ v) :
    residualFn f U a b₁ = residualFn f U a b₂ := by
  simp only [residualFn]
  congr 1
  funext v
  simp only [mergeAssign]
  by_cases hv : v ∈ U
  · simp [hv]
  · simp [hv, h v hv]

end OBDDDef

section LowerBound

variable {V : Type*}

/-- Trace an assignment `a` on the prefix `{v | ord v < k}` starting from node `v` until reaching
either a sink or a query node whose variable has `ord ≥ k`. -/
private def tracePrefix (ord : V → ℕ) (k : ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (a : V → Bool) (v : Fin n) : Fin n :=
  match nodesStepAt P v with
  | .sink _ => v
  | .branch x next =>
    if ord x < k then
      tracePrefix ord k P a ((next (a x)).castLE v.isLt.le)
    else v
termination_by v.val
decreasing_by
  exact (next (a x)).isLt

private theorem tracePrefix_sink (ord : V → ℕ) (k : ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (a : V → Bool) {v : Fin n} {b : Bool}
    (hv : nodesStepAt P v = .sink b) :
    tracePrefix ord k P a v = v := by
  rw [tracePrefix, hv]

private theorem tracePrefix_branch_lt (ord : V → ℕ) (k : ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (a : V → Bool) {v : Fin n} {x : V}
    {next : Bool → Fin v.val} (hv : nodesStepAt P v = .branch x next) (hx : ord x < k) :
    tracePrefix ord k P a v = tracePrefix ord k P a ((next (a x)).castLE v.isLt.le) := by
  rw [tracePrefix, hv]
  simp [hx]

private theorem tracePrefix_branch_ge (ord : V → ℕ) (k : ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (a : V → Bool) {v : Fin n} {x : V}
    {next : Bool → Fin v.val} (hv : nodesStepAt P v = .branch x next) (hx : ¬ ord x < k) :
    tracePrefix ord k P a v = v := by
  rw [tracePrefix, hv]
  simp [hx]

/-- The node reached by `tracePrefix` is either a sink or queries a variable with `ord ≥ k`. -/
private theorem tracePrefix_stopped (ord : V → ℕ) (k : ℕ) {n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) (a : V → Bool) (v : Fin n) :
    ∀ x next, nodesStepAt P (tracePrefix ord k P a v) = .branch x next → k ≤ ord x := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    cases hstep : nodesStepAt P v with
    | sink b =>
      rw [tracePrefix_sink ord k P a hstep, hstep]
      intro x next h
      cases h
    | branch x next =>
      by_cases hx : ord x < k
      · rw [tracePrefix_branch_lt ord k P a hstep hx]
        exact ih _ (hv ▸ (next (a x)).isLt) _ rfl
      · rw [tracePrefix_branch_ge ord k P a hstep hx, hstep]
        intro x' next' h
        injection h with hxx
        subst hxx
        omega

/-- Evaluation from a node whose queried variable (if any) has `ord ≥ k` depends only on
variables with `ord ≥ k`. -/
private theorem eval_eq_of_ge_ord {ord : V → ℕ} {k n : ℕ}
    {P : BranchingProgram.Nodes V Bool n} (hord : NodesOrdered ord P)
    {x₁ x₂ : V → Bool} (hagree : ∀ v, k ≤ ord v → x₁ v = x₂ v)
    (v : Fin n) (hv : ∀ u next, nodesStepAt P v = .branch u next → k ≤ ord u) :
    P.eval x₁ v = P.eval x₂ v := by
  induction hm : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    cases hstep : nodesStepAt P v with
    | sink b =>
      rw [nodes_eval_of_stepAt_sink P x₁ hstep, nodes_eval_of_stepAt_sink P x₂ hstep]
    | branch u next =>
      have hu : k ≤ ord u := hv u next hstep
      rw [nodes_eval_of_stepAt_branch P x₁ hstep, nodes_eval_of_stepAt_branch P x₂ hstep]
      rw [hagree u hu]
      refine ih _ (hm ▸ (next (x₂ u)).isLt) _ ?_ rfl
      intro y next' hy
      have hlt := hord v u next hstep (x₂ u) y next' hy
      omega

/-- Following `tracePrefix` preserves evaluation on any completion agreeing on `{v | ord v < k}`. -/
private theorem eval_eq_eval_tracePrefix {ord : V → ℕ} {k n : ℕ}
    (P : BranchingProgram.Nodes V Bool n) {a x : V → Bool}
    (hagree : ∀ v, ord v < k → x v = a v) (v : Fin n) :
    P.eval x v = P.eval x (tracePrefix ord k P a v) := by
  induction hm : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    cases hstep : nodesStepAt P v with
    | sink b =>
      rw [tracePrefix_sink ord k P a hstep]
    | branch u next =>
      by_cases hu : ord u < k
      · rw [tracePrefix_branch_lt ord k P a hstep hu,
          nodes_eval_of_stepAt_branch P x hstep, hagree u hu]
        exact ih _ (hm ▸ (next (a u)).isLt) _ rfl
      · rw [tracePrefix_branch_ge ord k P a hstep hu]

/-- For any OBDD `Z` and any prefix `U_k` of its variable ordering, the number of distinct
satisfiable residual functions at `U_k` is at most `Z.size`. -/
theorem card_satResiduals_le_size [Fintype V] [DecidableEq V] (Z : OBDD V) (k : ℕ) :
    (satResiduals Z.eval (prefixSet Z.perm k)).card ≤ Z.size := by
  classical
  let ord : V → ℕ := fun v => (Z.perm.symm v).val
  let U : Finset V := prefixSet Z.perm k
  let witness : ((V → Bool) → Bool) → (V → Bool) := fun g =>
    if h : g ∈ satResiduals Z.eval U then (mem_satResiduals.mp h).choose else fun _ => false
  let φ : ((V → Bool) → Bool) → Fin Z.bp.size := fun g =>
    tracePrefix ord k Z.bp.nodes (witness g) Z.bp.start
  have hinj : Set.InjOn φ (satResiduals Z.eval U : Set ((V → Bool) → Bool)) := by
    intro g₁ hg₁ g₂ hg₂ hφ
    have hw₁ : residualFn Z.eval U (witness g₁) = g₁ := by
      have : witness g₁ = (mem_satResiduals.mp hg₁).choose := dite_eq_left hg₁
      rw [this]
      exact (mem_satResiduals.mp hg₁).choose_spec.2
    have hw₂ : residualFn Z.eval U (witness g₂) = g₂ := by
      have : witness g₂ = (mem_satResiduals.mp hg₂).choose := dite_eq_left hg₂
      rw [this]
      exact (mem_satResiduals.mp hg₂).choose_spec.2
    rw [← hw₁, ← hw₂]
    funext b
    simp only [residualFn, OBDD.eval, BranchingProgram.eval]
    have h1 : Z.bp.nodes.eval (mergeAssign U (witness g₁) b) Z.bp.start =
        Z.bp.nodes.eval (mergeAssign U (witness g₁) b) (φ g₁) := by
      refine eval_eq_eval_tracePrefix Z.bp.nodes (fun v hv => ?_) Z.bp.start
      have hvU : v ∈ U := mem_prefixSet.mpr hv
      simp [mergeAssign, hvU]
    have h2 : Z.bp.nodes.eval (mergeAssign U (witness g₂) b) Z.bp.start =
        Z.bp.nodes.eval (mergeAssign U (witness g₂) b) (φ g₂) := by
      refine eval_eq_eval_tracePrefix Z.bp.nodes (fun v hv => ?_) Z.bp.start
      have hvU : v ∈ U := mem_prefixSet.mpr hv
      simp [mergeAssign, hvU]
    rw [h1, h2, ← hφ]
    refine eval_eq_of_ge_ord Z.ordered (fun v hv => ?_) (φ g₁)
      (tracePrefix_stopped ord k Z.bp.nodes (witness g₁) Z.bp.start)
    have hvU : v ∉ U := by
      rw [mem_prefixSet]
      omega
    simp [mergeAssign, hvU]
  calc
    (satResiduals Z.eval U).card
        = ((satResiduals Z.eval U).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin Z.bp.size)).card := Finset.card_le_univ _
    _ = Z.size := by simp [OBDD.size]

end LowerBound

section UpperBound

variable {V : Type*}

/-- Extract the queried variable of a `BranchingProgram.Step`, or `none` for a sink. -/
private def stepQueriedVar {ι α Node : Type*} : BranchingProgram.Step ι α Node → Option ι
  | .sink _ => none
  | .branch i _ => some i

/-- Construct a layered OBDD for `f` along variable ordering `π` whose non-sink nodes at layer `k`
(`0 ≤ k < n`) are indexed by the satisfiable residual functions `satResiduals f (prefixSet π k)`,
plus two sink nodes (`false` and `true`). -/
theorem exists_obdd_of_satResiduals_bound [Fintype V] [DecidableEq V] (f : (V → Bool) → Bool)
    (π : Fin (Fintype.card V) ≃ V) :
    ∃ Z : OBDD V, Z.eval = f ∧ Z.perm = π ∧
      Z.size ≤ 2 + ∑ k : Fin (Fintype.card V),
        (satResiduals f (prefixSet π k.val)).card := by
  classical
  let n := Fintype.card V
  let L : ℕ → Finset ((V → Bool) → Bool) := fun k => satResiduals f (prefixSet π k)
  let Node := Sum Bool (Σ k : Fin n, { g : (V → Bool) → Bool // g ∈ L k.val })
  let rank : Node → ℕ
    | .inl _ => 0
    | .inr ⟨k, _⟩ => n - k.val
  have hcard : Fintype.card Node =
      2 + ∑ k : Fin n, (L k.val).card := by
    simp [Node, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
  let linOrd : LinearOrder Node :=
    LinearOrder.lift' (fun v => toLex (rank v, Fintype.equivFin Node v)) fun _ _ h =>
      (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)
  let e : Node ≃ Fin (Fintype.card Node) :=
    let _ := linOrd
    (monoEquivOfFin Node rfl).symm.toEquiv
  have he_lt : ∀ (u v : Node), rank u < rank v → (e u).val < (e v).val := by
    intro u v huv
    let _ := linOrd
    have hlt : u < v := Prod.Lex.toLex_lt_toLex.mpr (Or.inl huv)
    exact (monoEquivOfFin Node rfl).symm.strictMono hlt
  let nextNode : (k : Fin n) → { g : (V → Bool) → Bool // g ∈ L k.val } → Bool → Node :=
    fun k g b =>
      let g' : (V → Bool) → Bool := fun c => g.1 (Function.update c (π k) b)
      if hlt : k.val + 1 < n then
        if hmem : g' ∈ L (k.val + 1) then
          .inr ⟨⟨k.val + 1, hlt⟩, ⟨g', hmem⟩⟩
        else
          .inl false
      else
        .inl (g' (fun _ => false))
  have hnext_rank : ∀ (k : Fin n) (g : { g // g ∈ L k.val }) (b : Bool),
      rank (nextNode k g b) < rank (.inr ⟨k, g⟩) := by
    intro k g b
    dsimp only [nextNode]
    split_ifs with hlt hmem
    · dsimp only [rank]
      omega
    · dsimp only [rank]
      omega
    · dsimp only [rank]
      omega
  let stepFn : (m : ℕ) → m < Fintype.card Node → BranchingProgram.Step V Bool (Fin m) :=
    fun m hm =>
      match hnode : e.symm ⟨m, hm⟩ with
      | .inl b => .sink b
      | .inr ⟨k, g⟩ =>
        .branch (π k) fun b =>
          ⟨(e (nextNode k g b)).val, by
            have hlt := he_lt (nextNode k g b) (.inr ⟨k, g⟩) (hnext_rank k g b)
            have heq : e (e.symm ⟨m, hm⟩) = ⟨m, hm⟩ := e.apply_symm_apply ⟨m, hm⟩
            rw [hnode] at heq
            have hval : (e (.inr ⟨k, g⟩)).val = m := congrArg Fin.val heq
            omega⟩
  let nodes : BranchingProgram.Nodes V Bool (Fintype.card Node) :=
    BranchingProgram.Nodes.ofFn stepFn
  have hstep_inl : ∀ b : Bool, nodesStepAt nodes (e (.inl b)) = .sink b := by
    intro b
    have hst : nodesStepAt nodes (e (.inl b)) = stepFn (e (.inl b)).val (e (.inl b)).isLt :=
      nodesStepAt_ofFn stepFn (e (.inl b)).val (e (.inl b)).isLt
    rw [hst]
    dsimp only [stepFn]
    have hsym : e.symm ⟨(e (.inl b)).val, (e (.inl b)).isLt⟩ = .inl b := by
      rw [Fin.eta, e.symm_apply_apply]
    split <;> rename_i h
    · rw [hsym] at h
      injection h with hb
      subst hb
      rfl
    · rw [hsym] at h
      cases h
  have hstep_inr : ∀ (k : Fin n) (g : { g // g ∈ L k.val }),
      ∃ next : Bool → Fin (e (.inr ⟨k, g⟩)).val,
        nodesStepAt nodes (e (.inr ⟨k, g⟩)) = .branch (π k) next ∧
        ∀ b, ((next b).castLE (e (.inr ⟨k, g⟩)).isLt.le) = e (nextNode k g b) := by
    intro k g
    have hst : nodesStepAt nodes (e (.inr ⟨k, g⟩)) =
        stepFn (e (.inr ⟨k, g⟩)).val (e (.inr ⟨k, g⟩)).isLt :=
      nodesStepAt_ofFn stepFn (e (.inr ⟨k, g⟩)).val (e (.inr ⟨k, g⟩)).isLt
    have hsym : e.symm ⟨(e (.inr ⟨k, g⟩)).val, (e (.inr ⟨k, g⟩)).isLt⟩ = .inr ⟨k, g⟩ := by
      rw [Fin.eta, e.symm_apply_apply]
    refine ⟨fun b => ⟨(e (nextNode k g b)).val,
      he_lt (nextNode k g b) (.inr ⟨k, g⟩) (hnext_rank k g b)⟩, ?_, fun b => Fin.ext rfl⟩
    rw [hst]
    dsimp only [stepFn]
    split <;> rename_i h
    · rw [hsym] at h
      cases h
    · rw [hsym] at h
      cases h
      rfl
  have hordered : NodesOrdered (fun v => (π.symm v).val) nodes := by
    intro v x next hv b y next' hy
    obtain ⟨u, rfl⟩ : ∃ u : Node, e u = v := ⟨e.symm v, e.apply_symm_apply v⟩
    cases u with
    | inl b₀ =>
      rw [hstep_inl b₀] at hv
      cases hv
    | inr kg =>
      rcases kg with ⟨k, g⟩
      obtain ⟨next₀, hst₀, hcast₀⟩ := hstep_inr k g
      rw [hst₀] at hv
      injection hv with hx hnext
      subst hx
      subst hnext
      have hqy : stepQueriedVar (nodesStepAt nodes (e (nextNode k g b))) = some y := by
        rw [← hcast₀ b, hy]
        rfl
      dsimp only [nextNode] at hqy
      by_cases hlt : k.val + 1 < n
      · rw [dite_eq_left hlt] at hqy
        by_cases hmem : (fun c => g.1 (Function.update c (π k) b)) ∈ L (k.val + 1)
        · rw [dite_eq_left hmem] at hqy
          obtain ⟨next₁, hst₁, _⟩ := hstep_inr ⟨k.val + 1, hlt⟩ ⟨_, hmem⟩
          rw [hst₁] at hqy
          simp only [stepQueriedVar, Option.some.injEq] at hqy
          subst hqy
          simp only [Equiv.symm_apply_apply]
          omega
        · rw [dite_eq_right hmem] at hqy
          rw [hstep_inl false] at hqy
          cases hqy
      · rw [dite_eq_right hlt] at hqy
        rw [hstep_inl _] at hqy
        cases hqy
  have hrestrict_res : ∀ (k : Fin n) (a : V → Bool) (b : Bool),
      (fun c => residualFn f (prefixSet π k.val) a (Function.update c (π k) b)) =
        residualFn f (prefixSet π (k.val + 1)) (Function.update a (π k) b) := by
    intro k a b
    funext c
    simp only [residualFn]
    congr 1
    funext v
    simp only [mergeAssign]
    by_cases hv : v = π k
    · subst hv
      have h1 : π k ∉ prefixSet π k.val := by simp [prefixSet]
      have h2 : π k ∈ prefixSet π (k.val + 1) := by simp [prefixSet]
      simp [h1, h2]
    · have hiff : v ∈ prefixSet π (k.val + 1) ↔ v ∈ prefixSet π k.val := by
        simp only [mem_prefixSet]
        have hne : (π.symm v).val ≠ k.val := fun heq =>
          hv (by rw [← π.apply_symm_apply v]; congr 1; exact Fin.ext heq)
        omega
      by_cases hmem : v ∈ prefixSet π k.val
      · simp [hmem, hiff.mpr hmem, Function.update_of_ne hv]
      · simp [hmem, mt hiff.mp hmem, Function.update_of_ne hv]
  have heval_node : ∀ (m : ℕ) (k : Fin n) (g : { g // g ∈ L k.val }) (x : V → Bool),
      n - k.val = m → nodes.eval x (e (.inr ⟨k, g⟩)) = g.1 x := by
    intro m
    induction m with
    | zero =>
      intro k _ _ hm
      omega
    | succ m ih =>
      intro k g x hm
      obtain ⟨next₀, hst₀, hcast₀⟩ := hstep_inr k g
      rw [nodes_eval_of_stepAt_branch nodes x hst₀, hcast₀ (x (π k))]
      obtain ⟨a, _, ha⟩ := mem_satResiduals.mp g.2
      have hupd : Function.update x (π k) (x (π k)) = x := Function.update_eq_self (π k) x
      dsimp only [nextNode]
      split_ifs with hlt hmem
      · rw [ih ⟨k.val + 1, hlt⟩ ⟨_, hmem⟩ x (by dsimp; omega)]
        simp
      · rw [nodes_eval_of_stepAt_sink nodes x (hstep_inl false)]
        symm
        by_contra htrue
        have htrue' : g.1 x = true := by
          cases hg : g.1 x <;> simp_all
        have hres : (fun c => g.1 (Function.update c (π k) (x (π k)))) =
            residualFn f (prefixSet π (k.val + 1)) (Function.update a (π k) (x (π k))) := by
          rw [← ha]
          exact hrestrict_res k a (x (π k))
        have hext : IsExtendable f (prefixSet π (k.val + 1)) (Function.update a (π k) (x (π k))) :=
          ⟨x, by
            have := congrFun hres x
            simpa [residualFn, hupd, htrue'] using this.symm⟩
        exact hmem (mem_satResiduals.mpr ⟨_, hext, hres.symm⟩)
      · rw [nodes_eval_of_stepAt_sink nodes x (hstep_inl _)]
        have hres : (fun c => g.1 (Function.update c (π k) (x (π k)))) =
            residualFn f (prefixSet π (k.val + 1)) (Function.update a (π k) (x (π k))) := by
          rw [← ha]
          exact hrestrict_res k a (x (π k))
        have hk1 : k.val + 1 = n := by omega
        have h1 := congrFun hres (fun _ => false)
        have h2 := congrFun hres x
        have hconst : residualFn f (prefixSet π (k.val + 1)) (Function.update a (π k) (x (π k)))
            (fun _ => false) =
            residualFn f (prefixSet π (k.val + 1)) (Function.update a (π k) (x (π k))) x := by
          refine residualFn_eval_congr fun v hv => ?_
          rw [hk1, prefixSet_card] at hv
          exact absurd (Finset.mem_univ v) hv
        rw [h1, hconst, ← h2]
        simp
  have hmerge0 : ∀ a b : V → Bool, mergeAssign (∅ : Finset V) a b = b := by
    intro a b
    funext v
    simp [mergeAssign]
  by_cases hsat : ∃ x : V → Bool, f x = true
  · by_cases hn0 : n = 0
    · obtain ⟨x₀, hx₀⟩ := hsat
      refine ⟨OBDD.const true π, ?_, rfl, by simp; omega⟩
      funext x
      have hx : x = x₀ := funext fun v =>
        (Fintype.card_eq_zero_iff.mp hn0).elim v
      simp [hx, hx₀]
    · have hk0 : 0 < n := Nat.pos_of_ne_zero hn0
      have hf0 : f ∈ L 0 := by
        rw [mem_satResiduals]
        refine ⟨fun _ => false, ?_, ?_⟩
        · obtain ⟨x₀, hx₀⟩ := hsat
          exact ⟨x₀, by simpa [prefixSet_zero, hmerge0] using hx₀⟩
        · funext b
          simp [residualFn, prefixSet_zero, hmerge0]
      refine ⟨⟨⟨nodes, e (.inr ⟨⟨0, hk0⟩, ⟨f, hf0⟩⟩)⟩, π, hordered⟩, ?_, rfl, ?_⟩
      · funext x
        exact heval_node n ⟨0, hk0⟩ ⟨f, hf0⟩ x (Nat.sub_zero n)
      · simp only [OBDD.size, hcard, L]
        exact le_rfl
  · refine ⟨OBDD.const false π, ?_, rfl, by simp; omega⟩
    funext x
    cases hfx : f x
    · simp
    · exact absurd ⟨x, hfx⟩ hsat

/-- **Proposition 3, part 1 (Wegener Theorem 3.1.4, lower bound)**:
if every variable ordering `π` admits a prefix `U_k` with at least `m` distinct satisfiable
residual functions, then every OBDD computing `f` has size at least `m`. -/
theorem obddSize_ge_of_forall_perm [Fintype V] [DecidableEq V] {f : (V → Bool) → Bool} {m : ℕ}
    (h : ∀ π : Fin (Fintype.card V) ≃ V, ∃ k ≤ Fintype.card V,
      m ≤ (satResiduals f (prefixSet π k)).card) :
    m ≤ obddSize f := by
  have hne : { s : ℕ | ∃ Z : OBDD V, Z.size = s ∧ Z.eval = f }.Nonempty := by
    obtain ⟨Z, hZ, _, _⟩ := exists_obdd_of_satResiduals_bound f (Fintype.equivFin V).symm
    exact ⟨Z.size, Z, rfl, hZ⟩
  refine le_csInf hne ?_
  rintro s ⟨Z, rfl, rfl⟩
  obtain ⟨k, _, hk⟩ := h Z.perm
  exact hk.trans (card_satResiduals_le_size Z k)

/-- **Proposition 3, part 2 (Wegener Theorem 3.1.4, upper bound)**:
if some variable ordering `π` has at most `m` distinct satisfiable residual functions at every
prefix `U_k`, then `obddSize f ≤ |V| * m + 2`. -/
theorem obddSize_le_of_exists_perm [Fintype V] [DecidableEq V] {f : (V → Bool) → Bool} {m : ℕ}
    (h : ∃ π : Fin (Fintype.card V) ≃ V, ∀ k ≤ Fintype.card V,
      (satResiduals f (prefixSet π k)).card ≤ m) :
    obddSize f ≤ Fintype.card V * m + 2 := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨Z, hZeval, _, hZsize⟩ := exists_obdd_of_satResiduals_bound f π
  have hle : obddSize f ≤ Z.size := csInf_le (OrderBot.bddBelow _) ⟨Z, rfl, hZeval⟩
  have hsum : ∑ k : Fin (Fintype.card V), (satResiduals f (prefixSet π k.val)).card ≤
      Fintype.card V * m := by
    calc
      ∑ k : Fin (Fintype.card V), (satResiduals f (prefixSet π k.val)).card
          ≤ ∑ _k : Fin (Fintype.card V), m :=
            Finset.sum_le_sum fun k _ => hπ k.val k.isLt.le
      _ = Fintype.card V * m := by simp
  omega

/-- Constant functions have OBDD size at most `1`. -/
theorem obddSize_const_le_one [Fintype V] (b : Bool) :
    obddSize (fun _ : V → Bool => b) ≤ 1 := by
  let Z := OBDD.const b (Fintype.equivFin V).symm
  have hle : obddSize (fun _ : V → Bool => b) ≤ Z.size :=
    csInf_le (OrderBot.bddBelow _) ⟨Z, rfl, funext fun _ => rfl⟩
  simpa [Z] using hle

end UpperBound

section EssentialVariables

variable {V : Type*}

/-- A variable `v` is essential for `f` if flipping `v` changes the output on some input. -/
@[expose] def IsEssential [DecidableEq V] (f : (V → Bool) → Bool) (v : V) : Prop :=
  ∃ x : V → Bool, f (Function.update x v true) ≠ f (Function.update x v false)

/-- If two inputs agree on every variable queried by any node of `P`, then `P` evaluates to the
same output on both inputs. -/
private theorem nodes_eval_eq_of_queried {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    {x y : V → Bool}
    (hagree : ∀ (u : Fin n) (w : V) (next : Bool → Fin u.val),
      nodesStepAt P u = .branch w next → x w = y w)
    (v : Fin n) : P.eval x v = P.eval y v := by
  induction hm : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    cases hstep : nodesStepAt P v with
    | sink b =>
      rw [nodes_eval_of_stepAt_sink P x hstep, nodes_eval_of_stepAt_sink P y hstep]
    | branch w next =>
      rw [nodes_eval_of_stepAt_branch P x hstep, nodes_eval_of_stepAt_branch P y hstep,
        hagree v w next hstep]
      exact ih _ (hm ▸ (next (y w)).isLt) _ rfl

/-- Every essential variable of `f` must be queried by at least one node of any branching program
computing `f`. -/
theorem exists_node_querying_of_isEssential [DecidableEq V] (P : BranchingProgram V Bool) {v : V}
    (hv : IsEssential P.eval v) :
    ∃ (u : Fin P.size) (next : Bool → Fin u.val), nodesStepAt P.nodes u = .branch v next := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x, hx⟩ := hv
  apply hx
  refine nodes_eval_eq_of_queried P.nodes (fun u w next hstep => ?_) P.start
  have hne : w ≠ v := fun heq => hnone u next (heq ▸ hstep)
  simp [Function.update_of_ne hne]

/-- **Essential-variable lower bound**: the OBDD size of `f` is at least the number of essential
variables of `f`. -/
theorem card_essential_le_obddSize [Fintype V] [DecidableEq V] (f : (V → Bool) → Bool)
    (S : Finset V) (hS : ∀ v ∈ S, IsEssential f v) :
    S.card ≤ obddSize f := by
  classical
  have hne : { m : ℕ | ∃ Z : OBDD V, Z.size = m ∧ Z.eval = f }.Nonempty := by
    obtain ⟨Z, hZ, _, _⟩ := exists_obdd_of_satResiduals_bound f (Fintype.equivFin V).symm
    exact ⟨Z.size, Z, rfl, hZ⟩
  refine le_csInf hne ?_
  rintro m ⟨Z, rfl, rfl⟩
  let pick : V → Fin Z.bp.size := fun v =>
    if h : IsEssential Z.bp.eval v then
      (exists_node_querying_of_isEssential Z.bp h).choose
    else Z.bp.start
  have hinj : Set.InjOn pick (S : Set V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h₁ : IsEssential Z.bp.eval v₁ := hS v₁ hv₁
    have h₂ : IsEssential Z.bp.eval v₂ := hS v₂ hv₂
    have hp₁ : pick v₁ = (exists_node_querying_of_isEssential Z.bp h₁).choose := dite_eq_left h₁
    have hp₂ : pick v₂ = (exists_node_querying_of_isEssential Z.bp h₂).choose := dite_eq_left h₂
    rw [hp₁, hp₂] at heq
    obtain ⟨next₁, hst₁⟩ := (exists_node_querying_of_isEssential Z.bp h₁).choose_spec
    obtain ⟨next₂, hst₂⟩ := (exists_node_querying_of_isEssential Z.bp h₂).choose_spec
    have hq₁ : stepQueriedVar (nodesStepAt Z.bp.nodes
        (exists_node_querying_of_isEssential Z.bp h₁).choose) = some v₁ := by
      rw [hst₁]; rfl
    have hq₂ : stepQueriedVar (nodesStepAt Z.bp.nodes
        (exists_node_querying_of_isEssential Z.bp h₂).choose) = some v₂ := by
      rw [hst₂]; rfl
    rw [heq, hq₂] at hq₁
    exact Option.some.inj hq₁.symm
  calc
    S.card = (S.image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin Z.bp.size)).card := Finset.card_le_univ _
    _ = Z.size := by simp [OBDD.size]

end EssentialVariables

end Papers.lipics_ipec_2021_25
