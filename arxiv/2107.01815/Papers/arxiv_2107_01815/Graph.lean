module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brae J. Webb, Mark Utting, Ian J. Hayes, "A
   Formal Semantics of the GraalVM Intermediate Representation", arXiv:2107.01815,
   https://arxiv.org/abs/2107.01815, DOI: https://doi.org/10.1007/978-3-030-88885-5_8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finmap

/-!
# GraalVM Intermediate Representation Graph Model

Formalizes the sea-of-nodes graph representation of the GraalVM Intermediate Representation (IR)
from Section 3 (`\labelsect{graph_model}`) of Webb, Utting, and Hayes (arXiv:2107.01815).

## Main declarations

- `Papers.arxiv_2107_01815.ID`, `INPUT`, `SUCC`, `Signature`: node identifier and method signature
  type aliases.
- `Papers.arxiv_2107_01815.Value`, `valToBool`, `intvalNeg?`, `intvalAdd?`, `intvalMul?`,
  `intvalSlt?`: IR runtime values and fixed-width 32-bit twos-complement integer operations.
- `Papers.arxiv_2107_01815.IRNode`, `inputsOf`, `successorsOf`: inductive representation of
  GraalVM IR nodes (data-flow, control-flow, and interprocedural nodes) and generic edge accessors.
- `Papers.arxiv_2107_01815.IRGraph`, `Program`, `kind`, `ids`, `inputs`, `succ`, `inputEdges`,
  `usages`, `successorEdges`, `predecessors`, `insertNode`, `replaceNode`, `ofList`: finite
  partial-map graph model and totalized lookup/neighborhood functions.
- `Papers.arxiv_2107_01815.WfStart`, `WfEnds`, `WfPhis`, `WfClosed`, `WfGraph`: graph
  well-formedness invariants (`\labelfig{graphinvar}`).

## Source correspondence

- `\labelfig{IRNode}`, `\includesnippet{isbinary}`, `\includesnippet{inputs_of}`,
  `\includesnippet{graphdefnostamp}`, `\includesnippet{wf_start_def}`,
  `\includesnippet{wf_ends_def}`, `\includesnippet{wf_phis_def}`,
  `\includesnippet{wf_closed_def}`, `\includesnippet{wf_graph_def}`,
  `\includesnippet{programdef}`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-- Node identifier in a GraalVM IR graph. -/
abbrev ID : Type := Nat

/-- Input-edge target identifier. -/
abbrev INPUT : Type := ID

/-- Control-flow successor-edge target identifier. -/
abbrev SUCC : Type := ID

/-- Method signature uniquely identifying a method (class, name, and parameter types). -/
abbrev Signature : Type := String

/-- Runtime value manipulated by GraalVM IR expressions and heap operations. -/
inductive Value : Type
  /-- Uninitialized or undefined value. -/
  | undefVal : Value
  /-- Fixed-width 32-bit signed twos-complement integer value. -/
  | intVal32 (val : BitVec 32) : Value
  /-- Object reference (`none` for `null`, `some r` for allocated object `r`). -/
  | objRef (ref : Option Nat) : Value
  deriving Repr, DecidableEq, Inhabited

/-- Converts an IR value to a boolean for branching (`0` and `null` are `false`). -/
def valToBool : Value → Bool
  | .intVal32 v => v != 0#32
  | .objRef (.some _) => true
  | _ => false

@[simp]
lemma valToBool_intVal32 (v : BitVec 32) :
    valToBool (.intVal32 v) = (v != 0#32) := rfl

@[simp]
lemma valToBool_undefVal : valToBool .undefVal = false := rfl

@[simp]
lemma valToBool_objRef (r : Option Nat) :
    valToBool (.objRef r) = r.isSome := by
  cases r <;> rfl

/-- Twos-complement negation of a 32-bit integer value. -/
def intvalNeg? : Value → Option Value
  | .intVal32 a => some (.intVal32 (-a))
  | _ => none

/-- Twos-complement wrapping addition of two 32-bit integer values. -/
def intvalAdd? : Value → Value → Option Value
  | .intVal32 a, .intVal32 b => some (.intVal32 (a + b))
  | _, _ => none

/-- Twos-complement wrapping multiplication of two 32-bit integer values. -/
def intvalMul? : Value → Value → Option Value
  | .intVal32 a, .intVal32 b => some (.intVal32 (a * b))
  | _, _ => none

/-- Signed 32-bit integer less-than comparison returning `1` (`true`) or `0` (`false`). -/
def intvalSlt? : Value → Value → Option Value
  | .intVal32 a, .intVal32 b =>
      some (.intVal32 (if a.slt b then 1#32 else 0#32))
  | _, _ => none

@[simp]
lemma intvalNeg?_intVal32 (a : BitVec 32) :
    intvalNeg? (.intVal32 a) = some (.intVal32 (-a)) := rfl

@[simp]
lemma intvalAdd?_intVal32 (a b : BitVec 32) :
    intvalAdd? (.intVal32 a) (.intVal32 b) = some (.intVal32 (a + b)) := rfl

@[simp]
lemma intvalMul?_intVal32 (a b : BitVec 32) :
    intvalMul? (.intVal32 a) (.intVal32 b) = some (.intVal32 (a * b)) := rfl

@[simp]
lemma intvalSlt?_intVal32 (a b : BitVec 32) :
    intvalSlt? (.intVal32 a) (.intVal32 b) =
      some (.intVal32 (if a.slt b then 1#32 else 0#32)) := rfl

/-- GraalVM IR node variants (data-flow, control-flow, and interprocedural nodes). -/
inductive IRNode : Type
  /-- Sentinel representing an absent or unmapped node identifier. -/
  | noNode : IRNode
  /-- Constant data-flow node holding a literal `Value`. -/
  | constantNode (irConst : Value) : IRNode
  /-- Formal method parameter node indexed by 0-based position `irIndex`. -/
  | parameterNode (irIndex : Nat) : IRNode
  /-- SSA $\phi$-node selecting among `irValues` according to predecessor into `irMerge`. -/
  | valuePhiNode (irNid : ID) (irValues : List INPUT) (irMerge : INPUT) : IRNode
  /-- Value proxy pinned to a control-flow point `irProxyPoint` (e.g. a `LoopExitNode`). -/
  | proxyNode (irValue : INPUT) (irProxyPoint : INPUT) : IRNode
  /-- Unary integer negation node. -/
  | negateNode (irValue : INPUT) : IRNode
  /-- Binary integer addition node. -/
  | addNode (irX : INPUT) (irY : INPUT) : IRNode
  /-- Binary integer multiplication node. -/
  | mulNode (irX : INPUT) (irY : INPUT) : IRNode
  /-- Signed integer less-than comparison node. -/
  | integerLessThanNode (irX : INPUT) (irY : INPUT) : IRNode
  /-- Conditional expression node `(irCondition ? irTrueVal : irFalseVal)`. -/
  | conditionalNode (irCondition : INPUT) (irTrueVal : INPUT) (irFalseVal : INPUT) : IRNode
  /-- Method entry node with control-flow successor `irNext`. -/
  | startNode (irNext : SUCC) : IRNode
  /-- Conditional branch node testing `irCondition` with `irTrueSuccessor` and
  `irFalseSuccessor`. -/
  | ifNode (irCondition : INPUT) (irTrueSuccessor : SUCC) (irFalseSuccessor : SUCC) : IRNode
  /-- Basic-block begin node with successor `irNext`. -/
  | beginNode (irNext : SUCC) : IRNode
  /-- Basic-block end node connecting to a `MergeNode`. -/
  | endNode : IRNode
  /-- Loop header merge node with incoming ends `irEnds` and successor `irNext`. -/
  | loopBeginNode (irEnds : List INPUT) (irNext : SUCC) : IRNode
  /-- Loop back-edge end node referencing its `irLoopBegin`. -/
  | loopEndNode (irLoopBegin : INPUT) : IRNode
  /-- Loop exit control node referencing its `irLoopBegin` and successor `irNext`. -/
  | loopExitNode (irLoopBegin : INPUT) (irNext : SUCC) : IRNode
  /-- Control-flow merge node with incoming ends `irEnds` and successor `irNext`. -/
  | mergeNode (irEnds : List INPUT) (irNext : SUCC) : IRNode
  /-- Object allocation node with identifier `irNid`, class `irInstanceClass`, and `irNext`. -/
  | newInstanceNode (irNid : ID) (irInstanceClass : String) (irNext : SUCC) : IRNode
  /-- Field read node (`irObjectOpt = none` for static fields) with successor `irNext`. -/
  | loadFieldNode (irNid : ID) (irField : String) (irObjectOpt : Option INPUT)
      (irNext : SUCC) : IRNode
  /-- Field write node (`irObjectOpt = none` for static fields) with successor `irNext`. -/
  | storeFieldNode (irNid : ID) (irField : String) (irValue : INPUT)
      (irObjectOpt : Option INPUT) (irNext : SUCC) : IRNode
  /-- Sequential forwarding node transitioning directly to `irNext`. -/
  | refNode (irNext : SUCC) : IRNode
  /-- Method return node with optional return expression `irResultOpt`. -/
  | returnNode (irResultOpt : Option INPUT) : IRNode
  /-- Regular method invocation node calling `irCallTarget` with normal successor `irNext`. -/
  | invokeNode (irNid : ID) (irCallTarget : INPUT) (irNext : SUCC) : IRNode
  /-- Exception-capable method invocation node with normal `irNext` and `irExceptionEdge`. -/
  | invokeWithExceptionNode (irNid : ID) (irCallTarget : INPUT) (irNext : SUCC)
      (irExceptionEdge : SUCC) : IRNode
  /-- Target signature and actual argument list for an invocation node. -/
  | methodCallTargetNode (irTargetMethod : Signature) (irArguments : List INPUT) : IRNode
  /-- Exception-unwinding exit node returning thrown exception reference `irException`. -/
  | unwindNode (irException : INPUT) : IRNode
  deriving Repr, DecidableEq, Inhabited

/-- Whether an `IRNode` is a binary arithmetic operator (`AddNode` or `MulNode`). -/
def isBinaryArithmeticNode : IRNode → Bool
  | .addNode _ _ | .mulNode _ _ => true
  | _ => false

/-- Whether an `IRNode` is a sequential control-flow node transitioning unconditionally to its
sole successor (`StartNode`, `BeginNode`, `LoopBeginNode`, `LoopExitNode`, `MergeNode`,
`RefNode`). -/
def isSequentialNode : IRNode → Bool
  | .startNode _ | .beginNode _ | .loopBeginNode _ _ | .loopExitNode _ _
  | .mergeNode _ _ | .refNode _ => true
  | _ => false

/-- Whether an `IRNode` is an `AbstractEndNode` (`EndNode` or `LoopEndNode`). -/
def isAbstractEndNode : IRNode → Bool
  | .endNode | .loopEndNode _ => true
  | _ => false

/-- Whether an `IRNode` is an `AbstractMergeNode` (`MergeNode` or `LoopBeginNode`). -/
def isAbstractMergeNode : IRNode → Bool
  | .mergeNode _ _ | .loopBeginNode _ _ => true
  | _ => false

/-- Whether an `IRNode` is a $\phi$-node (`ValuePhiNode`). -/
def isPhiNode : IRNode → Bool
  | .valuePhiNode _ _ _ => true
  | _ => false

/-- Whether an `IRNode` is an invocation node (`InvokeNode` or `InvokeWithExceptionNode`). -/
def isInvoke : IRNode → Bool
  | .invokeNode _ _ _ | .invokeWithExceptionNode _ _ _ _ => true
  | _ => false

/-- Whether an `IRNode` is a `ConstantNode`. -/
def isConstantNode : IRNode → Bool
  | .constantNode _ => true
  | _ => false

/-- Whether an `IRNode` is a `StartNode`. -/
def isStartNode : IRNode → Bool
  | .startNode _ => true
  | _ => false

/-- List of value input IDs of a `ValuePhiNode` (empty for non-$\phi$ nodes). -/
def irValues : IRNode → List INPUT
  | .valuePhiNode _ vals _ => vals
  | _ => []

/-- Associated merge node ID of a `ValuePhiNode` (`0` for non-$\phi$ nodes). -/
def irMerge : IRNode → INPUT
  | .valuePhiNode _ _ merge => merge
  | _ => 0

/-- List of incoming end node IDs of a `MergeNode` or `LoopBeginNode`. -/
def irEnds : IRNode → List INPUT
  | .mergeNode ends _ => ends
  | .loopBeginNode ends _ => ends
  | _ => []

/-- Call-target node ID of an `InvokeNode` or `InvokeWithExceptionNode`. -/
def irCallTarget? : IRNode → Option INPUT
  | .invokeNode _ ct _ => some ct
  | .invokeWithExceptionNode _ ct _ _ => some ct
  | _ => none

/-- Stored self-ID `irNid` for nodes carrying an explicit node identifier field. -/
def irNid? : IRNode → Option ID
  | .valuePhiNode nid _ _ => some nid
  | .newInstanceNode nid _ _ => some nid
  | .loadFieldNode nid _ _ _ => some nid
  | .storeFieldNode nid _ _ _ _ => some nid
  | .invokeNode nid _ _ => some nid
  | .invokeWithExceptionNode nid _ _ _ => some nid
  | _ => none

@[simp]
lemma irNid?_valuePhiNode (nid : ID) (vals : List INPUT) (m : INPUT) :
    irNid? (.valuePhiNode nid vals m) = some nid := rfl

/-- Generic accessor returning the list of all data-input node IDs of an `IRNode`. -/
def inputsOf : IRNode → List INPUT
  | .noNode => []
  | .constantNode _ => []
  | .parameterNode _ => []
  | .valuePhiNode _ values merge => merge :: values
  | .proxyNode val pt => [val, pt]
  | .negateNode val => [val]
  | .addNode x y => [x, y]
  | .mulNode x y => [x, y]
  | .integerLessThanNode x y => [x, y]
  | .conditionalNode c t f => [c, t, f]
  | .startNode _ => []
  | .ifNode cond _ _ => [cond]
  | .beginNode _ => []
  | .endNode => []
  | .loopBeginNode ends _ => ends
  | .loopEndNode loopBegin => [loopBegin]
  | .loopExitNode loopBegin _ => [loopBegin]
  | .mergeNode ends _ => ends
  | .newInstanceNode _ _ _ => []
  | .loadFieldNode _ _ objOpt _ => objOpt.toList
  | .storeFieldNode _ _ val objOpt _ => val :: objOpt.toList
  | .refNode _ => []
  | .returnNode resOpt => resOpt.toList
  | .invokeNode _ ct _ => [ct]
  | .invokeWithExceptionNode _ ct _ _ => [ct]
  | .methodCallTargetNode _ args => args
  | .unwindNode exc => [exc]

/-- Generic accessor returning the list of all control-flow successor IDs of an `IRNode`. -/
def successorsOf : IRNode → List SUCC
  | .noNode => []
  | .constantNode _ => []
  | .parameterNode _ => []
  | .valuePhiNode _ _ _ => []
  | .proxyNode _ _ => []
  | .negateNode _ => []
  | .addNode _ _ => []
  | .mulNode _ _ => []
  | .integerLessThanNode _ _ => []
  | .conditionalNode _ _ _ => []
  | .startNode next => [next]
  | .ifNode _ tb fb => [tb, fb]
  | .beginNode next => [next]
  | .endNode => []
  | .loopBeginNode _ next => [next]
  | .loopEndNode _ => []
  | .loopExitNode _ next => [next]
  | .mergeNode _ next => [next]
  | .newInstanceNode _ _ next => [next]
  | .loadFieldNode _ _ _ next => [next]
  | .storeFieldNode _ _ _ _ next => [next]
  | .refNode next => [next]
  | .returnNode _ => []
  | .invokeNode _ _ next => [next]
  | .invokeWithExceptionNode _ _ next ex => [next, ex]
  | .methodCallTargetNode _ _ => []
  | .unwindNode _ => []

@[simp] lemma inputsOf_constantNode (c : Value) : inputsOf (.constantNode c) = [] := rfl
@[simp] lemma inputsOf_parameterNode (i : Nat) : inputsOf (.parameterNode i) = [] := rfl
@[simp] lemma inputsOf_valuePhiNode (nid : ID) (vals : List INPUT) (m : INPUT) :
    inputsOf (.valuePhiNode nid vals m) = m :: vals := rfl
@[simp] lemma inputsOf_proxyNode (val pt : INPUT) :
    inputsOf (.proxyNode val pt) = [val, pt] := rfl
@[simp] lemma inputsOf_negateNode (val : INPUT) : inputsOf (.negateNode val) = [val] := rfl
@[simp] lemma inputsOf_addNode (x y : INPUT) : inputsOf (.addNode x y) = [x, y] := rfl
@[simp] lemma inputsOf_mulNode (x y : INPUT) : inputsOf (.mulNode x y) = [x, y] := rfl
@[simp] lemma inputsOf_integerLessThanNode (x y : INPUT) :
    inputsOf (.integerLessThanNode x y) = [x, y] := rfl
@[simp] lemma inputsOf_conditionalNode (c t f : INPUT) :
    inputsOf (.conditionalNode c t f) = [c, t, f] := rfl
@[simp] lemma inputsOf_ifNode (c : INPUT) (tb fb : SUCC) :
    inputsOf (.ifNode c tb fb) = [c] := rfl
@[simp] lemma inputsOf_mergeNode (ends : List INPUT) (next : SUCC) :
    inputsOf (.mergeNode ends next) = ends := rfl
@[simp] lemma inputsOf_loopBeginNode (ends : List INPUT) (next : SUCC) :
    inputsOf (.loopBeginNode ends next) = ends := rfl
@[simp] lemma inputsOf_refNode (next : SUCC) : inputsOf (.refNode next) = [] := rfl
@[simp] lemma successorsOf_ifNode (c : INPUT) (tb fb : SUCC) :
    successorsOf (.ifNode c tb fb) = [tb, fb] := rfl
@[simp] lemma successorsOf_refNode (next : SUCC) : successorsOf (.refNode next) = [next] := rfl
@[simp] lemma successorsOf_startNode (next : SUCC) :
    successorsOf (.startNode next) = [next] := rfl
@[simp] lemma successorsOf_beginNode (next : SUCC) :
    successorsOf (.beginNode next) = [next] := rfl
@[simp] lemma successorsOf_loopBeginNode (ends : List INPUT) (next : SUCC) :
    successorsOf (.loopBeginNode ends next) = [next] := rfl
@[simp] lemma successorsOf_loopExitNode (lb : INPUT) (next : SUCC) :
    successorsOf (.loopExitNode lb next) = [next] := rfl
@[simp] lemma successorsOf_mergeNode (ends : List INPUT) (next : SUCC) :
    successorsOf (.mergeNode ends next) = [next] := rfl
@[simp] lemma successorsOf_invokeNode (nid : ID) (ct : INPUT) (next : SUCC) :
    successorsOf (.invokeNode nid ct next) = [next] := rfl
@[simp] lemma successorsOf_invokeWithExceptionNode (nid : ID) (ct : INPUT) (next ex : SUCC) :
    successorsOf (.invokeWithExceptionNode nid ct next ex) = [next, ex] := rfl

/-- Finite partial map from node identifiers `ID` to `IRNode`, representing a single method's IR
graph. -/
abbrev IRGraph : Type := Finmap (fun _ : ID => IRNode)

/-- Program mapping method signatures to their IR graphs. -/
abbrev Program : Type := Signature → Option IRGraph

/-- The empty IR graph. -/
def emptyGraph : IRGraph := ∅

/-- Inserts or overwrites the node at `nid` in an `IRGraph`. -/
def insertNode (nid : ID) (node : IRNode) (g : IRGraph) : IRGraph :=
  g.insert nid node

/-- Replaces the node at `nid` in `g` with `node`. -/
def replaceNode (nid : ID) (node : IRNode) (g : IRGraph) : IRGraph :=
  g.insert nid node

/-- Constructs an `IRGraph` from an association list of `(nid, node)` pairs. -/
def ofList (xs : List (ID × IRNode)) : IRGraph :=
  (xs.map fun p => (⟨p.1, p.2⟩ : Sigma fun _ : ID => IRNode)).toFinmap

/-- Totalized node lookup `g⟨⟨nid⟩⟩` returning `IRNode.noNode` when `nid` is absent. -/
def kind (g : IRGraph) (nid : ID) : IRNode :=
  (g.lookup nid).getD .noNode

/-- Node-kind lookup notation `g⟨⟨nid⟩⟩` expanding to `kind g nid`. -/
scoped notation:max g "⟨⟨" nid "⟩⟩" => kind g nid

/-- Finite set of active node identifiers in `g` (mapped to a node other than `NoNode`). -/
def ids (g : IRGraph) : Finset ID :=
  g.keys.filter fun nid => g.lookup nid != some .noNode

/-- Finite set of data-input node IDs referenced by node `nid` in `g`. -/
def inputs (g : IRGraph) (nid : ID) : Finset ID :=
  (inputsOf (kind g nid)).toFinset

/-- Finite set of control-flow successor IDs referenced by node `nid` in `g`. -/
def succ (g : IRGraph) (nid : ID) : Finset ID :=
  (successorsOf (kind g nid)).toFinset

/-- Finite set of directed input edges `(src, dst)` where `dst ∈ inputs g src`. -/
def inputEdges (g : IRGraph) : Finset (ID × ID) :=
  (ids g).biUnion fun i => (inputs g i).map ⟨fun j => (i, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- Finite set of active nodes in `g` that take `nid` as a data input. -/
def usages (g : IRGraph) (nid : ID) : Finset ID :=
  (ids g).filter fun j => (j, nid) ∈ inputEdges g

/-- Finite set of directed control-flow successor edges `(src, dst)` where `dst ∈ succ g src`. -/
def successorEdges (g : IRGraph) : Finset (ID × ID) :=
  (ids g).biUnion fun i => (succ g i).map ⟨fun j => (i, j), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- Finite set of active nodes in `g` having `nid` as a control-flow successor. -/
def predecessors (g : IRGraph) (nid : ID) : Finset ID :=
  (ids g).filter fun j => (j, nid) ∈ successorEdges g

lemma kind_def (g : IRGraph) (nid : ID) : kind g nid = (g.lookup nid).getD .noNode := rfl

lemma replaceNode_def (nid : ID) (node : IRNode) (g : IRGraph) :
    replaceNode nid node g = g.insert nid node := rfl

@[simp]
lemma kind_replaceNode_eq (g : IRGraph) (nid : ID) (node : IRNode) :
    kind (replaceNode nid node g) nid = node := by
  simp [kind_def, replaceNode_def]

@[simp]
lemma kind_replaceNode_ne (g : IRGraph) {nid u : ID} (node : IRNode) (h : u ≠ nid) :
    kind (replaceNode nid node g) u = kind g u := by
  simp [kind_def, replaceNode_def, Finmap.lookup_insert_of_ne g h]

@[simp]
lemma kind_insertNode_eq (g : IRGraph) (nid : ID) (node : IRNode) :
    kind (insertNode nid node g) nid = node := by
  simp [kind_def, insertNode]

@[simp]
lemma kind_insertNode_ne (g : IRGraph) {nid u : ID} (node : IRNode) (h : u ≠ nid) :
    kind (insertNode nid node g) u = kind g u := by
  simp [kind_def, insertNode, Finmap.lookup_insert_of_ne g h]

lemma mem_ids_iff {g : IRGraph} {nid : ID} :
    nid ∈ ids g ↔ nid ∈ g.keys ∧ g.lookup nid ≠ some .noNode := by
  simp [ids]

lemma kind_ne_noNode_of_mem_ids {g : IRGraph} {nid : ID} (h : nid ∈ ids g) :
    kind g nid ≠ .noNode := by
  rcases mem_ids_iff.mp h with ⟨hk, hne⟩
  obtain ⟨v, hv⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hk)
  rw [kind_def, hv]
  intro heq
  apply hne
  rw [hv]
  exact congrArg some heq

lemma mem_ids_of_kind_ne_noNode {g : IRGraph} {nid : ID} (h : kind g nid ≠ .noNode) :
    nid ∈ ids g := by
  rw [mem_ids_iff]
  cases hlu : g.lookup nid with
  | none =>
    exfalso
    apply h
    simp [kind_def, hlu]
  | some v =>
    refine ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlu), ?_⟩
    intro heq
    apply h
    have hv : v = .noNode := Option.some.inj heq
    simp [kind_def, hlu, hv]

@[simp]
lemma mem_ids_iff_kind_ne {g : IRGraph} {nid : ID} :
    nid ∈ ids g ↔ kind g nid ≠ .noNode :=
  ⟨kind_ne_noNode_of_mem_ids, mem_ids_of_kind_ne_noNode⟩

@[simp]
lemma mem_inputs_iff {g : IRGraph} {nid x : ID} :
    x ∈ inputs g nid ↔ x ∈ inputsOf (kind g nid) := by
  simp [inputs]

@[simp]
lemma mem_succ_iff {g : IRGraph} {nid x : ID} :
    x ∈ succ g nid ↔ x ∈ successorsOf (kind g nid) := by
  simp [succ]

@[simp]
lemma mem_inputEdges_iff {g : IRGraph} {i j : ID} :
    (i, j) ∈ inputEdges g ↔ i ∈ ids g ∧ j ∈ inputs g i := by
  simp only [inputEdges, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases hab
    exact ⟨ha, hb⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, hj, rfl⟩

@[simp]
lemma mem_usages_iff {g : IRGraph} {nid j : ID} :
    j ∈ usages g nid ↔ j ∈ ids g ∧ nid ∈ inputs g j := by
  simp [usages]

@[simp]
lemma mem_successorEdges_iff {g : IRGraph} {i j : ID} :
    (i, j) ∈ successorEdges g ↔ i ∈ ids g ∧ j ∈ succ g i := by
  simp only [successorEdges, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases hab
    exact ⟨ha, hb⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, hi, j, hj, rfl⟩

@[simp]
lemma mem_predecessors_iff {g : IRGraph} {nid j : ID} :
    j ∈ predecessors g nid ↔ j ∈ ids g ∧ nid ∈ succ g j := by
  simp [predecessors]

lemma mem_ids_replaceNode_ne {g : IRGraph} {nid u : ID} (node : IRNode) (h : u ≠ nid) :
    u ∈ ids (replaceNode nid node g) ↔ u ∈ ids g := by
  simp [mem_ids_iff_kind_ne, h]

lemma mem_ids_replaceNode_eq {g : IRGraph} {nid : ID} {node : IRNode} (h : node ≠ .noNode) :
    nid ∈ ids (replaceNode nid node g) := by
  simp [mem_ids_iff_kind_ne, h]

/-- Well-formedness of the entry node: `0 ∈ ids g` and node `0` is a `StartNode`. -/
def WfStart (g : IRGraph) : Prop :=
  0 ∈ ids g ∧ isStartNode (kind g 0) = true

/-- Well-formedness of abstract end nodes: every `EndNode` or `LoopEndNode` has at least one
usage. -/
def WfEnds (g : IRGraph) : Prop :=
  ∀ n ∈ ids g, isAbstractEndNode (kind g n) = true → 0 < (usages g n).card

/-- Well-formedness of $\phi$-nodes: every `ValuePhiNode`'s value list has the same length as its
associated merge node's `irEnds` list. -/
def WfPhis (g : IRGraph) : Prop :=
  ∀ n ∈ ids g, isPhiNode (kind g n) = true →
    (irValues (kind g n)).length = (irEnds (kind g (irMerge (kind g n)))).length

/-- Edge-closure invariant: every active node's inputs and successors are active nodes in `g`, and
no active node is `NoNode`. -/
def WfClosed (g : IRGraph) : Prop :=
  ∀ n ∈ ids g, inputs g n ⊆ ids g ∧ succ g n ⊆ ids g ∧ kind g n ≠ .noNode

/-- Combined graph well-formedness invariant (`WfStart ∧ WfClosed ∧ WfPhis ∧ WfEnds`). -/
def WfGraph (g : IRGraph) : Prop :=
  WfStart g ∧ WfClosed g ∧ WfPhis g ∧ WfEnds g

lemma wfStart_def (g : IRGraph) :
    WfStart g = (0 ∈ ids g ∧ isStartNode (kind g 0) = true) := rfl

lemma wfEnds_def (g : IRGraph) :
    WfEnds g = (∀ n ∈ ids g, isAbstractEndNode (kind g n) = true → 0 < (usages g n).card) := rfl

lemma wfPhis_def (g : IRGraph) :
    WfPhis g = (∀ n ∈ ids g, isPhiNode (kind g n) = true →
      (irValues (kind g n)).length = (irEnds (kind g (irMerge (kind g n)))).length) := rfl

lemma wfClosed_def (g : IRGraph) :
    WfClosed g = (∀ n ∈ ids g, inputs g n ⊆ ids g ∧ succ g n ⊆ ids g ∧ kind g n ≠ .noNode) := rfl

lemma wfGraph_def (g : IRGraph) :
    WfGraph g = (WfStart g ∧ WfClosed g ∧ WfPhis g ∧ WfEnds g) := rfl

lemma mem_ids_of_mem_inputs {g : IRGraph} (hc : WfClosed g) {n x : ID}
    (hn : n ∈ ids g) (hx : x ∈ inputsOf (kind g n)) : x ∈ ids g :=
  (hc n hn).1 (mem_inputs_iff.mpr hx)

lemma mem_ids_of_mem_succ {g : IRGraph} (hc : WfClosed g) {n x : ID}
    (hn : n ∈ ids g) (hx : x ∈ successorsOf (kind g n)) : x ∈ ids g :=
  (hc n hn).2.1 (mem_succ_iff.mpr hx)

end Papers.arxiv_2107_01815
