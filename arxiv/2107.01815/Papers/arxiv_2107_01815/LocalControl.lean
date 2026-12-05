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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation
public import Papers.arxiv_2107_01815.DataFlow

/-!
# GraalVM IR Local Control-Flow Semantics

Formalizes the heap model and small-step local control-flow operational semantics for a single
method in the GraalVM IR from Section 5 (`\labelsect{local_control_flow}`) of Webb, Utting, and
Hayes (arXiv:2107.01815).

## Main declarations

- `Papers.arxiv_2107_01815.ObjRef`, `Heap`, `Free`, `DynamicHeap`, `hLoadField`,
  `hStoreField`, `hNewInst`: dynamic heap representation (`\labelfig{heapdef}`).
- `Papers.arxiv_2107_01815.phiList`, `phiInputs?`, `setPhis`, `anyUsage`: $\phi$-node
  resolution helpers for merge transitions.
- `Papers.arxiv_2107_01815.LocalConfig`, `LocalStep`, `LocalStepStar`: small-step local
  control-flow transition relation `[g, p] ⊢ (nid, m, h) → (nid', m', h')` and its reflexive
  transitive closure (`\labelfig{control_semantics}`).
- `Papers.arxiv_2107_01815.localStep_deterministic`: determinism of local control-flow steps.

## Source correspondence

- `\labelfig{heapdef}`, `\includesnippet{heapdef}`, `\labelfig{control_semantics}`,
  `\includesnippet{StepSemantics}`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-- Object reference in the heap (`none` for `null` / static fields, `some n` for object `n`). -/
abbrev ObjRef : Type := Option Nat

/-- Heap mapping object references and field names to runtime values. -/
abbrev Heap : Type := ObjRef → String → Value

/-- Next unallocated object identifier. -/
abbrev Free : Type := Nat

/-- Dynamic heap pairing a field map with the next free object identifier. -/
abbrev DynamicHeap : Type := Heap × Free

/-- Empty heap mapping all object/field pairs to `Value.undefVal`. -/
def emptyHeap : Heap := fun _ _ => .undefVal

/-- Empty dynamic heap starting allocation at object index `0`. -/
def emptyDynamicHeap : DynamicHeap := (emptyHeap, 0)

/-- Reads field `f` of object reference `r` from `dh`. -/
def hLoadField (r : ObjRef) (f : String) (dh : DynamicHeap) : Value :=
  dh.1 r f

/-- Updates field `f` of object reference `r` to `v` in `dh`. -/
def hStoreField (r : ObjRef) (f : String) (v : Value) (dh : DynamicHeap) : DynamicHeap :=
  (Function.update dh.1 r (Function.update (dh.1 r) f v), dh.2)

/-- Allocates a fresh object reference `ObjRef (some n)` and increments the free counter. -/
def hNewInst (dh : DynamicHeap) : DynamicHeap × Value :=
  ((dh.1, dh.2 + 1), .objRef (.some dh.2))

@[simp]
lemma hLoadField_def (r : ObjRef) (f : String) (dh : DynamicHeap) :
    hLoadField r f dh = dh.1 r f := rfl

@[simp]
lemma hNewInst_fst (dh : DynamicHeap) :
    (hNewInst dh).1 = (dh.1, dh.2 + 1) := rfl

@[simp]
lemma hNewInst_snd (dh : DynamicHeap) :
    (hNewInst dh).2 = .objRef (.some dh.2) := rfl

/-- Canonical sorted list of $\phi$-node IDs in `g` associated with merge node `merge`. -/
def phiList (g : IRGraph) (merge : ID) : List ID :=
  ((ids g).filter fun n => isPhiNode (kind g n) && irMerge (kind g n) == merge).sort (· ≤ ·)

lemma phiList_def (g : IRGraph) (merge : ID) :
    phiList g merge =
      ((ids g).filter fun n => isPhiNode (kind g n) && irMerge (kind g n) == merge).sort (· ≤ ·) :=
  rfl

/-- Extracts the `i`-th input expression ID from each $\phi$-node in `phis`. -/
def phiInputs? (g : IRGraph) (i : Nat) (phis : List ID) : Option (List INPUT) :=
  phis.mapM fun pid => (irValues (kind g pid))[i]?

/-- Key updated in `MapState` when writing a $\phi$-node's value (its stored `irNid`). -/
def phiKey (g : IRGraph) (pid : ID) : ID :=
  (irNid? (kind g pid)).getD pid

lemma phiKey_def (g : IRGraph) (pid : ID) :
    phiKey g pid = (irNid? (kind g pid)).getD pid := rfl

/-- Simultaneously writes `vs` into `m` for the $\phi$-nodes `phis`. -/
def setPhis (g : IRGraph) : List ID → List Value → MapState → MapState
  | [], _, m => m
  | _, [], m => m
  | pid :: pids, v :: vs, m =>
      Function.update (setPhis g pids vs m) (phiKey g pid) v

@[simp]
lemma setPhis_nil_left (g : IRGraph) (vs : List Value) (m : MapState) :
    setPhis g [] vs m = m := rfl

@[simp]
lemma setPhis_nil_right (g : IRGraph) (pids : List ID) (m : MapState) :
    setPhis g pids [] m = m := by
  cases pids <;> rfl

@[simp]
lemma setPhis_cons (g : IRGraph) (pid : ID) (pids : List ID) (v : Value) (vs : List Value)
    (m : MapState) :
    setPhis g (pid :: pids) (v :: vs) m =
      Function.update (setPhis g pids vs m) (phiKey g pid) v := rfl

/-- Deterministic selection of a usage of `nid` in `g`. -/
def anyUsage (g : IRGraph) (nid : ID) : Option ID :=
  ((usages g nid).sort (· ≤ ·)).head?

lemma anyUsage_def (g : IRGraph) (nid : ID) :
    anyUsage g nid = ((usages g nid).sort (· ≤ ·)).head? := rfl

/-- Any node identifier returned by `anyUsage g nid` belongs to `usages g nid`. -/
lemma mem_usages_of_anyUsage_eq_some {g : IRGraph} {nid merge : ID}
    (h : anyUsage g nid = some merge) : merge ∈ usages g nid := by
  have hmem : merge ∈ (usages g nid).sort (· ≤ ·) := List.mem_of_head? h
  exact (Finset.mem_sort (· ≤ ·)).mp hmem

/-- Local execution configuration `(nid, m, h)` for a single method. -/
abbrev LocalConfig : Type := ID × MapState × DynamicHeap

/-- Small-step local control-flow operational semantics `[g, p] ⊢ (nid, m, h) → (nid', m', h')`,
covering sequential, branch, merge/$\phi$, allocation, and instance/static field accesses. -/
inductive LocalStep (g : IRGraph) (p : Params) : LocalConfig → LocalConfig → Prop
  /-- Sequential control-flow node transitions unconditionally to its sole successor. -/
  | seq {nid nid' : ID} {m : MapState} {h : DynamicHeap} :
      isSequentialNode (g⟨⟨nid⟩⟩) = true →
      (successorsOf (g⟨⟨nid⟩⟩)).head? = some nid' →
      LocalStep g p (nid, m, h) (nid', m, h)
  /-- `IfNode` evaluates `cond` and branches to `tb` or `fb` via `valToBool`. -/
  | branch {nid nid' : ID} {cond : INPUT} {tb fb : SUCC}
      {m : MapState} {h : DynamicHeap} {val : Value} :
      g⟨⟨nid⟩⟩ = .ifNode cond tb fb →
      Eval g m p (g⟨⟨cond⟩⟩) val →
      nid' = (if valToBool val then tb else fb) →
      LocalStep g p (nid, m, h) (nid', m, h)
  /-- `AbstractEndNode` resolves its merge node, evaluates incoming $\phi$ inputs, updates
  `m`, and steps to `merge`. -/
  | endNode {nid merge i : ID} {inps : List INPUT} {vs : List Value}
      {m m' : MapState} {h : DynamicHeap} :
      isAbstractEndNode (g⟨⟨nid⟩⟩) = true →
      anyUsage g nid = some merge →
      isAbstractMergeNode (g⟨⟨merge⟩⟩) = true →
      (inputsOf (g⟨⟨merge⟩⟩)).idxOf? nid = some i →
      phiInputs? g i (phiList g merge) = some inps →
      EvalAll g m p inps vs →
      (phiList g merge).length = vs.length →
      m' = setPhis g (phiList g merge) vs m →
      LocalStep g p (nid, m, h) (merge, m', h)
  /-- `NewInstanceNode` allocates a fresh object in `h` and records its reference in `m`. -/
  | newInst {nid : ID} {cls : String} {next : SUCC}
      {m m' : MapState} {h h' : DynamicHeap} {ref : Value} :
      g⟨⟨nid⟩⟩ = .newInstanceNode nid cls next →
      hNewInst h = (h', ref) →
      m' = Function.update m nid ref →
      LocalStep g p (nid, m, h) (next, m', h')
  /-- Instance `LoadFieldNode` evaluates `obj`, loads field `f` from `h`, and stores in `m`. -/
  | loadField {nid obj : ID} {f : String} {next : SUCC}
      {ref : ObjRef} {v : Value} {m m' : MapState} {h : DynamicHeap} :
      g⟨⟨nid⟩⟩ = .loadFieldNode nid f (.some obj) next →
      Eval g m p (g⟨⟨obj⟩⟩) (.objRef ref) →
      hLoadField ref f h = v →
      m' = Function.update m nid v →
      LocalStep g p (nid, m, h) (next, m', h)
  /-- Static `LoadFieldNode` loads static field `f` from `h` (with `none`) and stores in `m`. -/
  | loadStaticField {nid : ID} {f : String} {next : SUCC}
      {v : Value} {m m' : MapState} {h : DynamicHeap} :
      g⟨⟨nid⟩⟩ = .loadFieldNode nid f none next →
      hLoadField none f h = v →
      m' = Function.update m nid v →
      LocalStep g p (nid, m, h) (next, m', h)
  /-- Instance `StoreFieldNode` evaluates `newval` and `obj`, writes `h`, and updates `m`. -/
  | storeField {nid newval obj : ID} {f : String} {next : SUCC}
      {val : Value} {ref : ObjRef} {m m' : MapState} {h h' : DynamicHeap} :
      g⟨⟨nid⟩⟩ = .storeFieldNode nid f newval (.some obj) next →
      Eval g m p (g⟨⟨newval⟩⟩) val →
      Eval g m p (g⟨⟨obj⟩⟩) (.objRef ref) →
      hStoreField ref f val h = h' →
      m' = Function.update m nid val →
      LocalStep g p (nid, m, h) (next, m', h')
  /-- Static `StoreFieldNode` evaluates `newval`, writes static field `f`, and updates `m`. -/
  | storeStaticField {nid newval : ID} {f : String} {next : SUCC}
      {val : Value} {m m' : MapState} {h h' : DynamicHeap} :
      g⟨⟨nid⟩⟩ = .storeFieldNode nid f newval none next →
      Eval g m p (g⟨⟨newval⟩⟩) val →
      hStoreField none f val h = h' →
      m' = Function.update m nid val →
      LocalStep g p (nid, m, h) (next, m', h')

/-- Multi-step local control-flow execution. -/
abbrev LocalStepStar (g : IRGraph) (p : Params) : LocalConfig → LocalConfig → Prop :=
  Relation.ReflTransGen (LocalStep g p)

private lemma not_isSeq_of_ifNode {c : INPUT} {tb fb : SUCC} :
    isSequentialNode (.ifNode c tb fb) = false := rfl

private lemma not_isSeq_of_endNode : isSequentialNode .endNode = false := rfl

private lemma not_isSeq_of_loopEndNode {lb : INPUT} :
    isSequentialNode (.loopEndNode lb) = false := rfl

private lemma not_isSeq_of_newInst {nid : ID} {cls : String} {next : SUCC} :
    isSequentialNode (.newInstanceNode nid cls next) = false := rfl

private lemma not_isSeq_of_load {nid : ID} {f : String} {o : Option INPUT} {next : SUCC} :
    isSequentialNode (.loadFieldNode nid f o next) = false := rfl

private lemma not_isSeq_of_store {nid : ID} {f : String} {v : INPUT} {o : Option INPUT}
    {next : SUCC} : isSequentialNode (.storeFieldNode nid f v o next) = false := rfl

private lemma not_isEnd_of_seq {node : IRNode} (h : isSequentialNode node = true) :
    isAbstractEndNode node = false := by
  cases node <;> first | exact rfl | cases h

private lemma not_isEnd_of_ifNode {c : INPUT} {tb fb : SUCC} :
    isAbstractEndNode (.ifNode c tb fb) = false := rfl

private lemma not_isEnd_of_newInst {nid : ID} {cls : String} {next : SUCC} :
    isAbstractEndNode (.newInstanceNode nid cls next) = false := rfl

private lemma not_isEnd_of_load {nid : ID} {f : String} {o : Option INPUT} {next : SUCC} :
    isAbstractEndNode (.loadFieldNode nid f o next) = false := rfl

private lemma not_isEnd_of_store {nid : ID} {f : String} {v : INPUT} {o : Option INPUT}
    {next : SUCC} : isAbstractEndNode (.storeFieldNode nid f v o next) = false := rfl

/-- Local small-step execution is deterministic. -/
theorem localStep_deterministic {g : IRGraph} {p : Params} {cfg cfg₁ cfg₂ : LocalConfig}
    (h₁ : LocalStep g p cfg cfg₁) (h₂ : LocalStep g p cfg cfg₂) : cfg₁ = cfg₂ := by
  cases h₁ with
  | seq hseq hsuc =>
    cases h₂ with
    | seq _ hsuc' =>
      rw [hsuc] at hsuc'
      exact Prod.ext (Option.some.inj hsuc') rfl
    | branch hk => rw [hk, not_isSeq_of_ifNode] at hseq; cases hseq
    | endNode hend => rw [not_isEnd_of_seq hseq] at hend; cases hend
    | newInst hk => rw [hk, not_isSeq_of_newInst] at hseq; cases hseq
    | loadField hk => rw [hk, not_isSeq_of_load] at hseq; cases hseq
    | loadStaticField hk => rw [hk, not_isSeq_of_load] at hseq; cases hseq
    | storeField hk => rw [hk, not_isSeq_of_store] at hseq; cases hseq
    | storeStaticField hk => rw [hk, not_isSeq_of_store] at hseq; cases hseq
  | branch hk hcond hnid' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_ifNode] at hseq; cases hseq
    | branch hk' hcond' hnid'' =>
      rw [hk] at hk'
      cases hk'
      have hval := eval_deterministic hcond hcond'
      rw [hnid', hnid'', hval]
    | endNode hend => rw [hk, not_isEnd_of_ifNode] at hend; cases hend
    | newInst hk' => rw [hk] at hk'; cases hk'
    | loadField hk' => rw [hk] at hk'; cases hk'
    | loadStaticField hk' => rw [hk] at hk'; cases hk'
    | storeField hk' => rw [hk] at hk'; cases hk'
    | storeStaticField hk' => rw [hk] at hk'; cases hk'
  | endNode hend hu hmrg hidx hinps hevall _ hm' =>
    cases h₂ with
    | seq hseq => rw [not_isEnd_of_seq hseq] at hend; cases hend
    | branch hk => rw [hk, not_isEnd_of_ifNode] at hend; cases hend
    | endNode _ hu' _ hidx' hinps' hevall' _ hm'' =>
      rw [hu] at hu'
      cases hu'
      rw [hidx] at hidx'
      cases hidx'
      rw [hinps] at hinps'
      cases hinps'
      have hvs := evalAll_deterministic hevall hevall'
      rw [hm', hm'', hvs]
    | newInst hk => rw [hk, not_isEnd_of_newInst] at hend; cases hend
    | loadField hk => rw [hk, not_isEnd_of_load] at hend; cases hend
    | loadStaticField hk => rw [hk, not_isEnd_of_load] at hend; cases hend
    | storeField hk => rw [hk, not_isEnd_of_store] at hend; cases hend
    | storeStaticField hk => rw [hk, not_isEnd_of_store] at hend; cases hend
  | newInst hk hnew hm' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_newInst] at hseq; cases hseq
    | branch hk' => rw [hk] at hk'; cases hk'
    | endNode hend => rw [hk, not_isEnd_of_newInst] at hend; cases hend
    | newInst hk' hnew' hm'' =>
      rw [hk] at hk'
      cases hk'
      rw [hnew] at hnew'
      cases hnew'
      rw [hm', hm'']
    | loadField hk' => rw [hk] at hk'; cases hk'
    | loadStaticField hk' => rw [hk] at hk'; cases hk'
    | storeField hk' => rw [hk] at hk'; cases hk'
    | storeStaticField hk' => rw [hk] at hk'; cases hk'
  | loadField hk hobj hl hm' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_load] at hseq; cases hseq
    | branch hk' => rw [hk] at hk'; cases hk'
    | endNode hend => rw [hk, not_isEnd_of_load] at hend; cases hend
    | newInst hk' => rw [hk] at hk'; cases hk'
    | loadField hk' hobj' hl' hm'' =>
      rw [hk] at hk'
      cases hk'
      have href := eval_deterministic hobj hobj'
      cases href
      rw [hm', hm'', ← hl, ← hl']
    | loadStaticField hk' => rw [hk] at hk'; cases hk'
    | storeField hk' => rw [hk] at hk'; cases hk'
    | storeStaticField hk' => rw [hk] at hk'; cases hk'
  | loadStaticField hk hl hm' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_load] at hseq; cases hseq
    | branch hk' => rw [hk] at hk'; cases hk'
    | endNode hend => rw [hk, not_isEnd_of_load] at hend; cases hend
    | newInst hk' => rw [hk] at hk'; cases hk'
    | loadField hk' => rw [hk] at hk'; cases hk'
    | loadStaticField hk' hl' hm'' =>
      rw [hk] at hk'
      cases hk'
      rw [hm', hm'', ← hl, ← hl']
    | storeField hk' => rw [hk] at hk'; cases hk'
    | storeStaticField hk' => rw [hk] at hk'; cases hk'
  | storeField hk hnv hobj hst hm' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_store] at hseq; cases hseq
    | branch hk' => rw [hk] at hk'; cases hk'
    | endNode hend => rw [hk, not_isEnd_of_store] at hend; cases hend
    | newInst hk' => rw [hk] at hk'; cases hk'
    | loadField hk' => rw [hk] at hk'; cases hk'
    | loadStaticField hk' => rw [hk] at hk'; cases hk'
    | storeField hk' hnv' hobj' hst' hm'' =>
      rw [hk] at hk'
      cases hk'
      have hval := eval_deterministic hnv hnv'
      have href := eval_deterministic hobj hobj'
      cases hval
      cases href
      rw [← hst, ← hst', hm', hm'']
    | storeStaticField hk' => rw [hk] at hk'; cases hk'
  | storeStaticField hk hnv hst hm' =>
    cases h₂ with
    | seq hseq => rw [hk, not_isSeq_of_store] at hseq; cases hseq
    | branch hk' => rw [hk] at hk'; cases hk'
    | endNode hend => rw [hk, not_isEnd_of_store] at hend; cases hend
    | newInst hk' => rw [hk] at hk'; cases hk'
    | loadField hk' => rw [hk] at hk'; cases hk'
    | loadStaticField hk' => rw [hk] at hk'; cases hk'
    | storeField hk' => rw [hk] at hk'; cases hk'
    | storeStaticField hk' hnv' hst' hm'' =>
      rw [hk] at hk'
      cases hk'
      have hval := eval_deterministic hnv hnv'
      cases hval
      rw [← hst, ← hst', hm', hm'']

private lemma usages_replaceNode_eq_of_not_mem {g : IRGraph} {nid u : ID} {after : IRNode}
    (h_orig : u ∉ inputsOf (g⟨⟨nid⟩⟩)) (h_after : u ∉ inputsOf after) :
    usages (replaceNode nid after g) u = usages g u := by
  ext j
  simp only [mem_usages_iff, mem_inputs_iff]
  by_cases hjn : j = nid
  · subst hjn
    simp [h_orig, h_after]
  · simp [hjn]

private lemma phiList_replaceNode_of_not_phi {g : IRGraph} {nid merge : ID} {after : IRNode}
    (h_orig : isPhiNode (g⟨⟨nid⟩⟩) = false) (h_after : isPhiNode after = false) :
    phiList (replaceNode nid after g) merge = phiList g merge := by
  have hset :
      ((ids (replaceNode nid after g)).filter
          (fun n => isPhiNode ((replaceNode nid after g)⟨⟨n⟩⟩) &&
            (irMerge ((replaceNode nid after g)⟨⟨n⟩⟩) == merge))) =
        ((ids g).filter fun n => isPhiNode (g⟨⟨n⟩⟩) && (irMerge (g⟨⟨n⟩⟩) == merge)) := by
    ext n
    simp only [Finset.mem_filter, mem_ids_iff_kind_ne]
    by_cases hnn : n = nid
    · subst hnn
      simp [h_orig, h_after]
    · simp [hnn]
  exact congrArg (fun s : Finset ID => s.sort (· ≤ ·)) hset

private lemma phiInputs?_replaceNode_of_not_phi {g : IRGraph} {nid merge i : ID} {after : IRNode}
    (h_orig : isPhiNode (g⟨⟨nid⟩⟩) = false) (h_after : isPhiNode after = false) :
    phiInputs? (replaceNode nid after g) i (phiList (replaceNode nid after g) merge) =
      phiInputs? g i (phiList g merge) := by
  rw [phiList_replaceNode_of_not_phi h_orig h_after]
  simp only [phiInputs?]
  have hsub : ∀ pid ∈ phiList g merge,
      irValues ((replaceNode nid after g)⟨⟨pid⟩⟩) = irValues (g⟨⟨pid⟩⟩) := by
    intro pid hpid
    have hmem := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hpid)).2
    simp only [Bool.and_eq_true] at hmem
    have hne : pid ≠ nid := by
      rintro rfl
      rw [h_orig] at hmem
      cases hmem.1
    rw [kind_replaceNode_ne g after hne]
  clear h_after
  generalize phiList g merge = phis at hsub ⊢
  induction phis with
  | nil => rfl
  | cons pid pids ih =>
    simp only [List.mapM_cons]
    rw [hsub pid (by simp)]
    cases (irValues (g⟨⟨pid⟩⟩))[i]? with
    | none => rfl
    | some inp =>
      dsimp only [bind, Option.bind]
      rw [ih (fun q hq => hsub q (by simp [hq]))]

private lemma setPhis_replaceNode_of_not_phi {g : IRGraph} {nid merge : ID} {after : IRNode}
    (h_orig : isPhiNode (g⟨⟨nid⟩⟩) = false) (vs : List Value) (m : MapState) :
    setPhis (replaceNode nid after g) (phiList g merge) vs m =
      setPhis g (phiList g merge) vs m := by
  have hsub : ∀ pid ∈ phiList g merge,
      phiKey (replaceNode nid after g) pid = phiKey g pid := by
    intro pid hpid
    have hmem := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hpid)).2
    simp only [Bool.and_eq_true] at hmem
    have hne : pid ≠ nid := by
      rintro rfl
      rw [h_orig] at hmem
      cases hmem.1
    simp [phiKey, hne]
  generalize phiList g merge = phis at hsub ⊢
  induction phis generalizing vs with
  | nil => rfl
  | cons pid pids ih =>
    cases vs with
    | nil => rfl
    | cons v vs' =>
      simp only [setPhis]
      rw [hsub pid (by simp), ih vs' (fun q hq => hsub q (by simp [hq]))]

private lemma eval_kind_replaceNode_nonData_iff {g : IRGraph} {nid : ID} {after : IRNode}
    (h_before : ∀ m p v, ¬ Eval g m p (g⟨⟨nid⟩⟩) v)
    (h_after : ∀ g' m p v, ¬ Eval g' m p after v)
    (m : MapState) (p : Params) (x : ID) (v : Value) :
    Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨x⟩⟩) v ↔
      Eval g m p (g⟨⟨x⟩⟩) v := by
  by_cases hxn : x = nid
  · subst hxn
    constructor
    · intro hx; rw [kind_replaceNode_eq] at hx; exact (h_after _ m p v hx).elim
    · intro hx; exact (h_before m p v hx).elim
  · rw [kind_replaceNode_ne g after hxn]
    exact eval_replaceNode_nonData_iff h_before h_after m p

/-- Local control-flow steps from any node `u ≠ nid` are preserved identically when replacing a
non-data-flow, non-merge, non-$\phi$ node `nid` with `after` (provided no `AbstractEndNode` is a
data input to `nid` or `after`). -/
theorem localStep_replaceNode_ne_iff {g : IRGraph} {nid u : ID} {after : IRNode}
    (hne : u ≠ nid)
    (h_before_eval : ∀ m p v, ¬ Eval g m p (g⟨⟨nid⟩⟩) v)
    (h_after_eval : ∀ g' m p v, ¬ Eval g' m p after v)
    (h_before_mrg : isAbstractMergeNode (g⟨⟨nid⟩⟩) = false)
    (h_after_mrg : isAbstractMergeNode after = false)
    (h_before_phi : isPhiNode (g⟨⟨nid⟩⟩) = false)
    (h_after_phi : isPhiNode after = false)
    (h_end_inp_before : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf (g⟨⟨nid⟩⟩))
    (h_end_inp_after : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf after)
    {p : Params} {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig} :
    LocalStep (replaceNode nid after g) p (u, m, h) cfg' ↔ LocalStep g p (u, m, h) cfg' := by
  let g' := replaceNode nid after g
  have hku : g'⟨⟨u⟩⟩ = g⟨⟨u⟩⟩ := kind_replaceNode_ne g after hne
  have hevk : ∀ m₀ x v, Eval g' m₀ p (g'⟨⟨x⟩⟩) v ↔ Eval g m₀ p (g⟨⟨x⟩⟩) v :=
    fun m₀ x v => eval_kind_replaceNode_nonData_iff h_before_eval h_after_eval m₀ p x v
  have heva : ∀ m₀ nids vs, EvalAll g' m₀ p nids vs ↔ EvalAll g m₀ p nids vs :=
    fun m₀ _ _ => evalAll_replaceNode_nonData_iff h_before_eval h_after_eval m₀ p
  have end_usages_eq : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → usages g' e = usages g e :=
    fun e he => usages_replaceNode_eq_of_not_mem (h_end_inp_before e he) (h_end_inp_after e he)
  constructor
  · intro hs
    cases hs with
    | seq hseq hsuc =>
      rw [hku] at hseq hsuc
      exact .seq hseq hsuc
    | branch hk hcnd hnid' =>
      rw [hku] at hk
      exact .branch hk ((hevk m _ _).mp hcnd) hnid'
    | @endNode _ merge i inps vs _ m' _ hend hu hmrg hidx hinps hevall hlen hm' =>
      rw [hku] at hend
      have hu' : anyUsage g u = some merge := by
        rwa [anyUsage, end_usages_eq u hend] at hu
      have hmne : merge ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq, h_after_mrg] at hmrg
        cases hmrg
      have hmrg' : isAbstractMergeNode (g⟨⟨merge⟩⟩) = true := by
        rwa [kind_replaceNode_ne g after hmne] at hmrg
      have hidx' : (inputsOf (g⟨⟨merge⟩⟩)).idxOf? u = some i := by
        rwa [kind_replaceNode_ne g after hmne] at hidx
      have hphi_eq := phiList_replaceNode_of_not_phi (g := g) (merge := merge)
        h_before_phi h_after_phi
      have hinps' : phiInputs? g i (phiList g merge) = some inps := by
        rwa [phiInputs?_replaceNode_of_not_phi h_before_phi h_after_phi] at hinps
      have hevall' : EvalAll g m p inps vs := (heva m inps vs).mp hevall
      have hlen' : (phiList g merge).length = vs.length := by
        rwa [hphi_eq] at hlen
      have hm'' : m' = setPhis g (phiList g merge) vs m := by
        rw [hm', hphi_eq, setPhis_replaceNode_of_not_phi h_before_phi]
      exact .endNode hend hu' hmrg' hidx' hinps' hevall' hlen' hm''
    | newInst hk hnew hm' =>
      rw [hku] at hk
      exact .newInst hk hnew hm'
    | loadField hk hobj hl hm' =>
      rw [hku] at hk
      exact .loadField hk ((hevk m _ _).mp hobj) hl hm'
    | loadStaticField hk hl hm' =>
      rw [hku] at hk
      exact .loadStaticField hk hl hm'
    | storeField hk hnv hobj hst hm' =>
      rw [hku] at hk
      exact .storeField hk ((hevk m _ _).mp hnv) ((hevk m _ _).mp hobj) hst hm'
    | storeStaticField hk hnv hst hm' =>
      rw [hku] at hk
      exact .storeStaticField hk ((hevk m _ _).mp hnv) hst hm'
  · intro hs
    cases hs with
    | seq hseq hsuc =>
      rw [← hku] at hseq hsuc
      exact .seq hseq hsuc
    | branch hk hcnd hnid' =>
      rw [← hku] at hk
      exact .branch hk ((hevk m _ _).mpr hcnd) hnid'
    | @endNode _ merge i inps vs _ m' _ hend hu hmrg hidx hinps hevall hlen hm' =>
      have hu' : anyUsage g' u = some merge := by
        rwa [anyUsage, ← end_usages_eq u hend] at hu
      have hmne : merge ≠ nid := by
        rintro rfl
        rw [h_before_mrg] at hmrg
        cases hmrg
      have hmrg' : isAbstractMergeNode (g'⟨⟨merge⟩⟩) = true := by
        rwa [kind_replaceNode_ne g after hmne]
      have hidx' : (inputsOf (g'⟨⟨merge⟩⟩)).idxOf? u = some i := by
        rwa [kind_replaceNode_ne g after hmne]
      have hphi_eq := phiList_replaceNode_of_not_phi (g := g) (merge := merge)
        h_before_phi h_after_phi
      have hinps' : phiInputs? g' i (phiList g' merge) = some inps := by
        rwa [phiInputs?_replaceNode_of_not_phi h_before_phi h_after_phi]
      have hevall' : EvalAll g' m p inps vs := (heva m inps vs).mpr hevall
      have hlen' : (phiList g' merge).length = vs.length := by
        rwa [hphi_eq]
      have hm'' : m' = setPhis g' (phiList g' merge) vs m := by
        rw [hm', hphi_eq, setPhis_replaceNode_of_not_phi h_before_phi]
      exact .endNode (by rwa [hku]) hu' hmrg' hidx' hinps' hevall' hlen' hm''
    | newInst hk hnew hm' =>
      rw [← hku] at hk
      exact .newInst hk hnew hm'
    | loadField hk hobj hl hm' =>
      rw [← hku] at hk
      exact .loadField hk ((hevk m _ _).mpr hobj) hl hm'
    | loadStaticField hk hl hm' =>
      rw [← hku] at hk
      exact .loadStaticField hk hl hm'
    | storeField hk hnv hobj hst hm' =>
      rw [← hku] at hk
      exact .storeField hk ((hevk m _ _).mpr hnv) ((hevk m _ _).mpr hobj) hst hm'
    | storeStaticField hk hnv hst hm' =>
      rw [← hku] at hk
      exact .storeStaticField hk ((hevk m _ _).mpr hnv) hst hm'

end Papers.arxiv_2107_01815
