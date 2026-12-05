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

public import Papers.arxiv_2107_01815.Graph

/-!
# GraalVM IR Data-Flow Semantics

Formalizes the big-step operational semantics for side-effect-free expressions in the GraalVM IR
from Section 4 (`\labelsect{data_flow}`) and the data-flow canonicalization soundness theorem from
Section 8 (`\labelsect{optimization}`) of Webb, Utting, and Hayes (arXiv:2107.01815).

## Main declarations

- `Papers.arxiv_2107_01815.MapState`, `emptyMapState`, `Params`: method state mapping node IDs
  to values and formal parameter value lists.
- `Papers.arxiv_2107_01815.Eval`: big-step expression evaluation `[g, m, p] ⊢ node ↦ v`
  (`\includesnippet{ExpressionSemantics}`).
- `Papers.arxiv_2107_01815.EvalAll`: big-step expression list evaluation `[g, m, p] ⊢ nids ⟼ vs`
  (`\includesnippet{EvalAll}`).
- `Papers.arxiv_2107_01815.eval_deterministic`, `evalAll_deterministic`: determinism of
  expression evaluation.
- `Papers.arxiv_2107_01815.eval_dataflow_canon`, `dataFlowInputsOf`, `DataFlowReaches`,
  `DataFlowAcyclicAt`, `eval_replaceNode_of_not_reaches`, `eval_input_replaceNode_of_acyclic`:
  correctness of data-flow node canonicalization preserving local node semantics across
  closed/acyclic graphs.

## Source correspondence

- `\labelfig{data_semantics}`, `\includesnippet{ExpressionSemantics}`,
  `\includesnippet{EvalAll}`, and Section 8 (`\labelsect{optimization}`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-- Method state mapping side-effecting control-flow/$\phi$-node IDs to their latest `Value`. -/
abbrev MapState : Type := ID → Value

/-- Empty initial method state mapping all node IDs to `Value.undefVal`. -/
def emptyMapState : MapState := fun _ => .undefVal

/-- Actual parameter value list passed to a method invocation. -/
abbrev Params : Type := List Value

/-- Big-step operational semantics `[g, m, p] ⊢ node ↦ v` for GraalVM IR data-flow nodes. -/
inductive Eval (g : IRGraph) (m : MapState) (p : Params) : IRNode → Value → Prop
  /-- `ConstantNode c` evaluates directly to `c`. -/
  | const (c : Value) : Eval g m p (.constantNode c) c
  /-- `ParameterNode i` evaluates to the `i`-th parameter `p[i]` when `i < p.length`. -/
  | param {i : Nat} (hi : i < p.length) : Eval g m p (.parameterNode i) p[i]
  /-- `ValuePhiNode nid _ _` reads its current value `m nid` from the method state. -/
  | phi (nid : ID) (vals : List INPUT) (merge : INPUT) :
      Eval g m p (.valuePhiNode nid vals merge) (m nid)
  /-- `ProxyNode val pt` evaluates to the value of `val`. -/
  | proxy {val pt : INPUT} {v : Value} :
      Eval g m p (g⟨⟨val⟩⟩) v → Eval g m p (.proxyNode val pt) v
  /-- `NegateNode x` negates the 32-bit integer value of `x`. -/
  | negate {x : INPUT} {v res : Value} :
      Eval g m p (g⟨⟨x⟩⟩) v → intvalNeg? v = some res → Eval g m p (.negateNode x) res
  /-- `AddNode x y` adds the 32-bit integer values of `x` and `y` with twos-complement wrap. -/
  | add {x y : INPUT} {v₁ v₂ res : Value} :
      Eval g m p (g⟨⟨x⟩⟩) v₁ → Eval g m p (g⟨⟨y⟩⟩) v₂ → intvalAdd? v₁ v₂ = some res →
      Eval g m p (.addNode x y) res
  /-- `MulNode x y` multiplies the 32-bit integer values of `x` and `y` with wrap. -/
  | mul {x y : INPUT} {v₁ v₂ res : Value} :
      Eval g m p (g⟨⟨x⟩⟩) v₁ → Eval g m p (g⟨⟨y⟩⟩) v₂ → intvalMul? v₁ v₂ = some res →
      Eval g m p (.mulNode x y) res
  /-- `IntegerLessThanNode x y` computes signed 32-bit `<` returning `1` or `0`. -/
  | ilt {x y : INPUT} {v₁ v₂ res : Value} :
      Eval g m p (g⟨⟨x⟩⟩) v₁ → Eval g m p (g⟨⟨y⟩⟩) v₂ → intvalSlt? v₁ v₂ = some res →
      Eval g m p (.integerLessThanNode x y) res
  /-- `ConditionalNode c t f` evaluates `c`, then evaluates the selected branch `t` or `f`. -/
  | cond {c t f : INPUT} {vc v : Value} :
      Eval g m p (g⟨⟨c⟩⟩) vc →
      Eval g m p (g⟨⟨if valToBool vc then t else f⟩⟩) v →
      Eval g m p (.conditionalNode c t f) v
  /-- `InvokeNode nid _ _` reads its stored return value `m nid` from the method state. -/
  | invoke (nid : ID) (ct : INPUT) (next : SUCC) :
      Eval g m p (.invokeNode nid ct next) (m nid)
  /-- `InvokeWithExceptionNode nid _ _ _` reads its stored value `m nid`. -/
  | invokeWithException (nid : ID) (ct : INPUT) (next ex : SUCC) :
      Eval g m p (.invokeWithExceptionNode nid ct next ex) (m nid)
  /-- `NewInstanceNode nid _ _` reads its allocated reference `m nid` from the method state. -/
  | newInstance (nid : ID) (cls : String) (next : SUCC) :
      Eval g m p (.newInstanceNode nid cls next) (m nid)
  /-- `LoadFieldNode nid _ _ _` reads its loaded field value `m nid` from the method state. -/
  | loadField (nid : ID) (fld : String) (objOpt : Option INPUT) (next : SUCC) :
      Eval g m p (.loadFieldNode nid fld objOpt next) (m nid)

/-- Big-step evaluation of a list of node IDs `[g, m, p] ⊢ nids ⟼ vs`. -/
inductive EvalAll (g : IRGraph) (m : MapState) (p : Params) : List INPUT → List Value → Prop
  | nil : EvalAll g m p [] []
  | cons {nid : ID} {nids : List INPUT} {v : Value} {vs : List Value} :
      Eval g m p (g⟨⟨nid⟩⟩) v → EvalAll g m p nids vs → EvalAll g m p (nid :: nids) (v :: vs)

@[simp]
lemma eval_constantNode_iff {g : IRGraph} {m : MapState} {p : Params} {c v : Value} :
    Eval g m p (.constantNode c) v ↔ v = c := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .const _

@[simp]
lemma eval_parameterNode_iff {g : IRGraph} {m : MapState} {p : Params} {i : Nat} {v : Value} :
    Eval g m p (.parameterNode i) v ↔ ∃ hi : i < p.length, v = p[i] := by
  constructor
  · intro h
    cases h with
    | param hi => exact ⟨hi, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact .param hi

@[simp]
lemma eval_valuePhiNode_iff {g : IRGraph} {m : MapState} {p : Params}
    {nid : ID} {vals : List INPUT} {merge : INPUT} {v : Value} :
    Eval g m p (.valuePhiNode nid vals merge) v ↔ v = m nid := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .phi nid vals merge

@[simp]
lemma eval_noNode_iff {g : IRGraph} {m : MapState} {p : Params} {v : Value} :
    ¬ Eval g m p .noNode v := by
  intro h; cases h

@[simp]
lemma eval_ifNode_iff {g : IRGraph} {m : MapState} {p : Params}
    {c : INPUT} {tb fb : SUCC} {v : Value} :
    ¬ Eval g m p (.ifNode c tb fb) v := by
  intro h; cases h

@[simp]
lemma eval_refNode_iff {g : IRGraph} {m : MapState} {p : Params} {next : SUCC} {v : Value} :
    ¬ Eval g m p (.refNode next) v := by
  intro h; cases h

@[simp]
lemma evalAll_nil_iff {g : IRGraph} {m : MapState} {p : Params} {vs : List Value} :
    EvalAll g m p [] vs ↔ vs = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

@[simp]
lemma evalAll_cons_iff {g : IRGraph} {m : MapState} {p : Params}
    {nid : INPUT} {nids : List INPUT} {vs : List Value} :
    EvalAll g m p (nid :: nids) vs ↔
      ∃ v vs', vs = v :: vs' ∧ Eval g m p (g⟨⟨nid⟩⟩) v ∧ EvalAll g m p nids vs' := by
  constructor
  · intro h
    cases h with
    | cons hv hvs => exact ⟨_, _, rfl, hv, hvs⟩
  · rintro ⟨v, vs', rfl, hv, hvs⟩
    exact .cons hv hvs

/-- Big-step expression evaluation is deterministic. -/
theorem eval_deterministic {g : IRGraph} {m : MapState} {p : Params}
    {node : IRNode} {v₁ v₂ : Value}
    (h₁ : Eval g m p node v₁) (h₂ : Eval g m p node v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | const c => cases h₂; rfl
  | param hi => cases h₂; rfl
  | phi => cases h₂; rfl
  | proxy _ ih =>
    cases h₂ with
    | proxy hx => exact ih hx
  | negate _ hneg ih =>
    cases h₂ with
    | negate hx hneg' =>
      rw [ih hx] at hneg
      rw [hneg] at hneg'
      exact Option.some.inj hneg'
  | add _ _ hadd ih₁ ih₂ =>
    cases h₂ with
    | add hx hy hadd' =>
      rw [ih₁ hx, ih₂ hy] at hadd
      rw [hadd] at hadd'
      exact Option.some.inj hadd'
  | mul _ _ hmul ih₁ ih₂ =>
    cases h₂ with
    | mul hx hy hmul' =>
      rw [ih₁ hx, ih₂ hy] at hmul
      rw [hmul] at hmul'
      exact Option.some.inj hmul'
  | ilt _ _ hilt ih₁ ih₂ =>
    cases h₂ with
    | ilt hx hy hilt' =>
      rw [ih₁ hx, ih₂ hy] at hilt
      rw [hilt] at hilt'
      exact Option.some.inj hilt'
  | cond _ _ ihc ihb =>
    cases h₂ with
    | cond hc' hb' =>
      have hvc := ihc hc'
      rw [hvc] at ihb
      exact ihb hb'
  | invoke => cases h₂; rfl
  | invokeWithException => cases h₂; rfl
  | newInstance => cases h₂; rfl
  | loadField => cases h₂; rfl

/-- Big-step list evaluation is deterministic. -/
theorem evalAll_deterministic {g : IRGraph} {m : MapState} {p : Params}
    {nids : List INPUT} {vs₁ vs₂ : List Value}
    (h₁ : EvalAll g m p nids vs₁) (h₂ : EvalAll g m p nids vs₂) : vs₁ = vs₂ := by
  induction h₁ generalizing vs₂ with
  | nil => cases h₂; rfl
  | cons hv _ ih =>
    cases h₂ with
    | cons hv' hvs' =>
      rw [eval_deterministic hv hv', ih hvs']

private lemma eval_dataflow_fwd {g₁ g₂ : IRGraph} {nid : ID} {m : MapState} {p : Params}
    (hc : WfClosed g₁)
    (h_eq : ∀ u ∈ ids g₁, u ≠ nid → g₂⟨⟨u⟩⟩ = g₁⟨⟨u⟩⟩)
    (h_nid : ∀ v, Eval g₁ m p (g₁⟨⟨nid⟩⟩) v → Eval g₂ m p (g₂⟨⟨nid⟩⟩) v) :
    ∀ node v, Eval g₁ m p node v → ∀ u ∈ ids g₁, node = g₁⟨⟨u⟩⟩ → Eval g₂ m p (g₂⟨⟨u⟩⟩) v := by
  intro node v hv
  induction hv with
  | const c =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .const c)
    · rw [h_eq u hu hun, ← hnode]; exact .const c
  | param hi =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .param hi)
    · rw [h_eq u hu hun, ← hnode]; exact .param hi
  | phi nid' vals merge =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .phi nid' vals merge)
    · rw [h_eq u hu hun, ← hnode]; exact .phi nid' vals merge
  | @proxy val pt v' hx ih =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .proxy hx)
    · rw [h_eq u hu hun, ← hnode]
      refine .proxy (ih _ (mem_ids_of_mem_inputs hc hu ?_) rfl)
      rw [← hnode, inputsOf_proxyNode]; simp
  | @negate x v' res hx hneg ih =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .negate hx hneg)
    · rw [h_eq u hu hun, ← hnode]
      refine .negate (ih _ (mem_ids_of_mem_inputs hc hu ?_) rfl) hneg
      rw [← hnode, inputsOf_negateNode]; simp
  | @add x y v₁ v₂ res hx hy hadd ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .add hx hy hadd)
    · rw [h_eq u hu hun, ← hnode]
      refine .add
        (ihx _ (mem_ids_of_mem_inputs hc hu (by rw [← hnode, inputsOf_addNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu (by rw [← hnode, inputsOf_addNode]; simp)) rfl) hadd
  | @mul x y v₁ v₂ res hx hy hmul ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .mul hx hy hmul)
    · rw [h_eq u hu hun, ← hnode]
      refine .mul
        (ihx _ (mem_ids_of_mem_inputs hc hu (by rw [← hnode, inputsOf_mulNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu (by rw [← hnode, inputsOf_mulNode]; simp)) rfl) hmul
  | @ilt x y v₁ v₂ res hx hy hilt ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .ilt hx hy hilt)
    · rw [h_eq u hu hun, ← hnode]
      refine .ilt
        (ihx _ (mem_ids_of_mem_inputs hc hu
          (by rw [← hnode, inputsOf_integerLessThanNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu
          (by rw [← hnode, inputsOf_integerLessThanNode]; simp)) rfl) hilt
  | @cond c t f vc v' hcnd hb ihc ihb =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .cond hcnd hb)
    · rw [h_eq u hu hun, ← hnode]
      refine .cond
        (ihc _ (mem_ids_of_mem_inputs hc hu
          (by rw [← hnode, inputsOf_conditionalNode]; simp)) rfl)
        (ihb _ (mem_ids_of_mem_inputs hc hu ?_) rfl)
      rw [← hnode, inputsOf_conditionalNode]
      cases valToBool vc <;> simp
  | invoke nid' ct next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .invoke nid' ct next)
    · rw [h_eq u hu hun, ← hnode]; exact .invoke nid' ct next
  | invokeWithException nid' ct next ex =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .invokeWithException nid' ct next ex)
    · rw [h_eq u hu hun, ← hnode]; exact .invokeWithException nid' ct next ex
  | newInstance nid' cls next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .newInstance nid' cls next)
    · rw [h_eq u hu hun, ← hnode]; exact .newInstance nid' cls next
  | loadField nid' fld objOpt next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .loadField nid' fld objOpt next)
    · rw [h_eq u hu hun, ← hnode]; exact .loadField nid' fld objOpt next

private lemma eval_dataflow_bwd {g₁ g₂ : IRGraph} {nid : ID} {m : MapState} {p : Params}
    (hc : WfClosed g₁)
    (h_eq : ∀ u ∈ ids g₁, u ≠ nid → g₂⟨⟨u⟩⟩ = g₁⟨⟨u⟩⟩)
    (h_nid : ∀ v, Eval g₂ m p (g₂⟨⟨nid⟩⟩) v → Eval g₁ m p (g₁⟨⟨nid⟩⟩) v) :
    ∀ node v, Eval g₂ m p node v → ∀ u ∈ ids g₁, node = g₂⟨⟨u⟩⟩ → Eval g₁ m p (g₁⟨⟨u⟩⟩) v := by
  intro node v hv
  induction hv with
  | const c =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .const c)
    · rw [← h_eq u hu hun, ← hnode]; exact .const c
  | param hi =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .param hi)
    · rw [← h_eq u hu hun, ← hnode]; exact .param hi
  | phi nid' vals merge =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .phi nid' vals merge)
    · rw [← h_eq u hu hun, ← hnode]; exact .phi nid' vals merge
  | @proxy val pt v' hx ih =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .proxy hx)
    · have hnd : g₁⟨⟨u⟩⟩ = .proxyNode val pt := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      exact .proxy
        (ih _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_proxyNode]; simp)) rfl)
  | @negate x v' res hx hneg ih =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .negate hx hneg)
    · have hnd : g₁⟨⟨u⟩⟩ = .negateNode x := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      exact .negate
        (ih _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_negateNode]; simp)) rfl) hneg
  | @add x y v₁ v₂ res hx hy hadd ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .add hx hy hadd)
    · have hnd : g₁⟨⟨u⟩⟩ = .addNode x y := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      exact .add
        (ihx _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_addNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_addNode]; simp)) rfl) hadd
  | @mul x y v₁ v₂ res hx hy hmul ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .mul hx hy hmul)
    · have hnd : g₁⟨⟨u⟩⟩ = .mulNode x y := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      exact .mul
        (ihx _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_mulNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu (by rw [hnd, inputsOf_mulNode]; simp)) rfl) hmul
  | @ilt x y v₁ v₂ res hx hy hilt ihx ihy =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .ilt hx hy hilt)
    · have hnd : g₁⟨⟨u⟩⟩ = .integerLessThanNode x y := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      exact .ilt
        (ihx _ (mem_ids_of_mem_inputs hc hu
          (by rw [hnd, inputsOf_integerLessThanNode]; simp)) rfl)
        (ihy _ (mem_ids_of_mem_inputs hc hu
          (by rw [hnd, inputsOf_integerLessThanNode]; simp)) rfl) hilt
  | @cond c t f vc v' hcnd hb ihc ihb =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .cond hcnd hb)
    · have hnd : g₁⟨⟨u⟩⟩ = .conditionalNode c t f := (h_eq u hu hun).symm.trans hnode.symm
      rw [hnd]
      refine .cond
        (ihc _ (mem_ids_of_mem_inputs hc hu
          (by rw [hnd, inputsOf_conditionalNode]; simp)) rfl)
        (ihb _ (mem_ids_of_mem_inputs hc hu ?_) rfl)
      rw [hnd, inputsOf_conditionalNode]
      cases valToBool vc <;> simp
  | invoke nid' ct next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .invoke nid' ct next)
    · rw [← h_eq u hu hun, ← hnode]; exact .invoke nid' ct next
  | invokeWithException nid' ct next ex =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .invokeWithException nid' ct next ex)
    · rw [← h_eq u hu hun, ← hnode]; exact .invokeWithException nid' ct next ex
  | newInstance nid' cls next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .newInstance nid' cls next)
    · rw [← h_eq u hu hun, ← hnode]; exact .newInstance nid' cls next
  | loadField nid' fld objOpt next =>
    intro u hu hnode
    by_cases hun : u = nid
    · subst hun; exact h_nid _ (hnode ▸ .loadField nid' fld objOpt next)
    · rw [← h_eq u hu hun, ← hnode]; exact .loadField nid' fld objOpt next

/-- Pointwise soundness of data-flow node canonicalization for a fixed method state `m` and
parameter list `p`: if `g₁` is edge-closed, `g₂` agrees with `g₁` on all original nodes except
`nid`, and evaluating `g₁⟨⟨nid⟩⟩` in `g₁` at `(m, p)` agrees with `g₂⟨⟨nid⟩⟩` in `g₂` at
`(m, p)`, then every node `u ∈ ids g₁` evaluates identically in `g₁` and `g₂` at `(m, p)`. -/
theorem eval_dataflow_canon_at {g₁ g₂ : IRGraph} {nid : ID}
    (hc : WfClosed g₁)
    (h_eq : ∀ u ∈ ids g₁, u ≠ nid → g₂⟨⟨u⟩⟩ = g₁⟨⟨u⟩⟩)
    {m : MapState} {p : Params}
    (h_nid : ∀ v, Eval g₁ m p (g₁⟨⟨nid⟩⟩) v ↔ Eval g₂ m p (g₂⟨⟨nid⟩⟩) v)
    {u : ID} (hu : u ∈ ids g₁) (v : Value) :
    Eval g₁ m p (g₁⟨⟨u⟩⟩) v ↔ Eval g₂ m p (g₂⟨⟨u⟩⟩) v := by
  constructor
  · intro hv
    exact eval_dataflow_fwd hc h_eq (fun v' => (h_nid v').mp) _ v hv u hu rfl
  · intro hv
    exact eval_dataflow_bwd hc h_eq (fun v' => (h_nid v').mpr) _ v hv u hu rfl

/-- Soundness of data-flow node canonicalization: if `g₁` is edge-closed, `g₂` agrees with `g₁`
on all original nodes except `nid`, and evaluating `g₁⟨⟨nid⟩⟩` in `g₁` is equivalent to evaluating
`g₂⟨⟨nid⟩⟩` in `g₂`, then evaluating any node `u ∈ ids g₁` gives identical results in `g₁` and
`g₂`. -/
theorem eval_dataflow_canon {g₁ g₂ : IRGraph} {nid : ID}
    (hc : WfClosed g₁)
    (h_eq : ∀ u ∈ ids g₁, u ≠ nid → g₂⟨⟨u⟩⟩ = g₁⟨⟨u⟩⟩)
    (h_nid : ∀ m p v, Eval g₁ m p (g₁⟨⟨nid⟩⟩) v ↔ Eval g₂ m p (g₂⟨⟨nid⟩⟩) v)
    (m : MapState) (p : Params) {u : ID} (hu : u ∈ ids g₁) (v : Value) :
    Eval g₁ m p (g₁⟨⟨u⟩⟩) v ↔ Eval g₂ m p (g₂⟨⟨u⟩⟩) v :=
  eval_dataflow_canon_at hc h_eq (h_nid m p) hu v

/-- Direct sub-expression input IDs recursively traversed by `Eval` (zero inputs for leaf nodes
such as `ConstantNode`, `ParameterNode`, `ValuePhiNode`, `InvokeNode`, `NewInstanceNode`, and
`LoadFieldNode`, and excluding the control-flow anchor of `ProxyNode`). -/
def dataFlowInputsOf : IRNode → List INPUT
  | .proxyNode val _ => [val]
  | .negateNode val => [val]
  | .addNode x y => [x, y]
  | .mulNode x y => [x, y]
  | .integerLessThanNode x y => [x, y]
  | .conditionalNode c t f => [c, t, f]
  | _ => []

@[simp] lemma dataFlowInputsOf_constantNode (c : Value) :
    dataFlowInputsOf (.constantNode c) = [] := rfl
@[simp] lemma dataFlowInputsOf_parameterNode (i : Nat) :
    dataFlowInputsOf (.parameterNode i) = [] := rfl
@[simp] lemma dataFlowInputsOf_valuePhiNode (nid : ID) (vals : List INPUT) (m : INPUT) :
    dataFlowInputsOf (.valuePhiNode nid vals m) = [] := rfl
@[simp] lemma dataFlowInputsOf_proxyNode (val pt : INPUT) :
    dataFlowInputsOf (.proxyNode val pt) = [val] := rfl
@[simp] lemma dataFlowInputsOf_negateNode (val : INPUT) :
    dataFlowInputsOf (.negateNode val) = [val] := rfl
@[simp] lemma dataFlowInputsOf_addNode (x y : INPUT) :
    dataFlowInputsOf (.addNode x y) = [x, y] := rfl
@[simp] lemma dataFlowInputsOf_mulNode (x y : INPUT) :
    dataFlowInputsOf (.mulNode x y) = [x, y] := rfl
@[simp] lemma dataFlowInputsOf_integerLessThanNode (x y : INPUT) :
    dataFlowInputsOf (.integerLessThanNode x y) = [x, y] := rfl
@[simp] lemma dataFlowInputsOf_conditionalNode (c t f : INPUT) :
    dataFlowInputsOf (.conditionalNode c t f) = [c, t, f] := rfl

lemma dataFlowInputsOf_subset_inputsOf {nd : IRNode} {x : ID}
    (hx : x ∈ dataFlowInputsOf nd) : x ∈ inputsOf nd := by
  cases nd with
  | proxyNode val pt =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_proxyNode]
    simp [hx]
  | negateNode val =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_negateNode]
    simp [hx]
  | addNode a b =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_addNode]
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hx
  | mulNode a b =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_mulNode]
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hx
  | integerLessThanNode a b =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_integerLessThanNode]
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hx
  | conditionalNode c t f =>
    simp only [dataFlowInputsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inputsOf_conditionalNode]
    simpa [List.mem_cons, List.not_mem_nil, or_false] using hx
  | _ => simp [dataFlowInputsOf] at hx

/-- Pure data-flow sub-expression reachability: `DataFlowReaches g src dst` holds when `dst` is
reachable from `src` along zero or more recursive `Eval` operator edges (`dataFlowInputsOf`),
stopping at leaf nodes such as `ValuePhiNode`, `InvokeNode`, and `LoadFieldNode`. -/
inductive DataFlowReaches (g : IRGraph) : ID → ID → Prop
  | refl (u : ID) : DataFlowReaches g u u
  | step {u w z : ID} :
      w ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) → DataFlowReaches g w z → DataFlowReaches g u z

/-- Acyclicity of `nid` relative to its pure data-flow inputs (`nid` is not reachable from any
entry of `dataFlowInputsOf (g⟨⟨nid⟩⟩)` along `dataFlowInputsOf` edges in `g`). -/
def DataFlowAcyclicAt (g : IRGraph) (nid : ID) : Prop :=
  ∀ x ∈ dataFlowInputsOf (g⟨⟨nid⟩⟩), ¬ DataFlowReaches g x nid

lemma dataFlowAcyclicAt_def (g : IRGraph) (nid : ID) :
    DataFlowAcyclicAt g nid = (∀ x ∈ dataFlowInputsOf (g⟨⟨nid⟩⟩), ¬ DataFlowReaches g x nid) :=
  rfl

lemma dataFlowReaches_trans {g : IRGraph} {u w z : ID}
    (h₁ : DataFlowReaches g u w) (h₂ : DataFlowReaches g w z) :
    DataFlowReaches g u z := by
  induction h₁ with
  | refl _ => exact h₂
  | step hmem _ ih => exact .step hmem (ih h₂)

private lemma eval_replaceNode_of_not_reaches_aux {g : IRGraph} {nid : ID} {after : IRNode}
    {m : MapState} {p : Params} :
    (∀ node v, Eval g m p node v → ∀ u, node = g⟨⟨u⟩⟩ → ¬ DataFlowReaches g u nid →
      Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨u⟩⟩) v) ∧
    (∀ node v, Eval (replaceNode nid after g) m p node v →
      ∀ u, node = (replaceNode nid after g)⟨⟨u⟩⟩ → ¬ DataFlowReaches g u nid →
      Eval g m p (g⟨⟨u⟩⟩) v) := by
  constructor
  · intro node v hv
    induction hv with
    | const c =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .const c
    | param hi =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .param hi
    | phi n vals merge =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .phi n vals merge
    | @proxy val pt v' _ ih =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmem : val ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hnr' : ¬ DataFlowReaches g val nid := fun hr => hnr (.step hmem hr)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .proxy (ih val rfl hnr')
    | @negate x v' res _ hneg ih =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmem : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hnr' : ¬ DataFlowReaches g x nid := fun hr => hnr (.step hmem hr)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .negate (ih x rfl hnr') hneg
    | @add x y v₁ v₂ res _ _ hadd ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .add
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hadd
    | @mul x y v₁ v₂ res _ _ hmul ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .mul
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hmul
    | @ilt x y v₁ v₂ res _ _ hilt ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .ilt
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hilt
    | @cond c t f vc v' _ _ ihc ihb =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      have hmc : c ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmb : (if valToBool vc then t else f) ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by
        rw [← hnd, dataFlowInputsOf_conditionalNode]
        cases valToBool vc <;> simp
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .cond
        (ihc c rfl fun hr => hnr (.step hmc hr))
        (ihb _ rfl fun hr => hnr (.step hmb hr))
    | invoke n ct next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .invoke n ct next
    | invokeWithException n ct next ex =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .invokeWithException n ct next ex
    | newInstance n cls next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .newInstance n cls next
    | loadField n fld objOpt next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun, ← hnd]
      exact .loadField n fld objOpt next
  · intro node v hv
    induction hv with
    | const c =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .const c
    | param hi =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .param hi
    | phi n vals merge =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .phi n vals merge
    | @proxy val pt v' _ ih =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmem : val ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [← hnd]
      exact .proxy (ih val rfl fun hr => hnr (.step hmem hr))
    | @negate x v' res _ hneg ih =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmem : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [← hnd]
      exact .negate (ih x rfl fun hr => hnr (.step hmem hr)) hneg
    | @add x y v₁ v₂ res _ _ hadd ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [← hnd]
      exact .add
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hadd
    | @mul x y v₁ v₂ res _ _ hmul ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [← hnd]
      exact .mul
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hmul
    | @ilt x y v₁ v₂ res _ _ hilt ihx ihy =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmx : x ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmy : y ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      rw [← hnd]
      exact .ilt
        (ihx x rfl fun hr => hnr (.step hmx hr))
        (ihy y rfl fun hr => hnr (.step hmy hr)) hilt
    | @cond c t f vc v' _ _ ihc ihb =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      have hmc : c ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by rw [← hnd]; simp
      have hmb : (if valToBool vc then t else f) ∈ dataFlowInputsOf (g⟨⟨u⟩⟩) := by
        rw [← hnd, dataFlowInputsOf_conditionalNode]
        cases valToBool vc <;> simp
      rw [← hnd]
      exact .cond
        (ihc c rfl fun hr => hnr (.step hmc hr))
        (ihb _ rfl fun hr => hnr (.step hmb hr))
    | invoke n ct next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .invoke n ct next
    | invokeWithException n ct next ex =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .invokeWithException n ct next ex
    | newInstance n cls next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .newInstance n cls next
    | loadField n fld objOpt next =>
      intro u hnd hnr
      have hun : u ≠ nid := fun h => hnr (h ▸ .refl _)
      rw [kind_replaceNode_ne g after hun] at hnd
      rw [← hnd]
      exact .loadField n fld objOpt next

/-- Any node `u` that does not data-flow reach `nid` in `g` evaluates identically in `g` and
`replaceNode nid after g`, regardless of `after`. -/
theorem eval_replaceNode_of_not_reaches {g : IRGraph} {nid u : ID} {after : IRNode}
    (hnr : ¬ DataFlowReaches g u nid) (m : MapState) (p : Params) (v : Value) :
    Eval g m p (g⟨⟨u⟩⟩) v ↔
      Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨u⟩⟩) v := by
  have haux := eval_replaceNode_of_not_reaches_aux (g := g) (nid := nid) (after := after)
    (m := m) (p := p)
  exact ⟨fun hv => haux.1 _ v hv u rfl hnr, fun hv => haux.2 _ v hv u rfl hnr⟩

/-- When `nid` is data-flow acyclic (`DataFlowAcyclicAt g nid`), every data-flow input
`x ∈ dataFlowInputsOf (g⟨⟨nid⟩⟩)` evaluates identically in `g` and `replaceNode nid after g`. -/
theorem eval_input_replaceNode_of_acyclic {g : IRGraph} {nid x : ID} {after : IRNode}
    (hacyc : DataFlowAcyclicAt g nid) (hx : x ∈ dataFlowInputsOf (g⟨⟨nid⟩⟩))
    (m : MapState) (p : Params) (v : Value) :
    Eval g m p (g⟨⟨x⟩⟩) v ↔
      Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨x⟩⟩) v :=
  eval_replaceNode_of_not_reaches (hacyc x hx) m p v

/-- Variant of `eval_dataflow_canon` for `EvalAll` over a list of node IDs in `ids g₁`. -/
theorem evalAll_dataflow_canon {g₁ g₂ : IRGraph} {nid : ID}
    (hc : WfClosed g₁)
    (h_eq : ∀ u ∈ ids g₁, u ≠ nid → g₂⟨⟨u⟩⟩ = g₁⟨⟨u⟩⟩)
    (h_nid : ∀ m p v, Eval g₁ m p (g₁⟨⟨nid⟩⟩) v ↔ Eval g₂ m p (g₂⟨⟨nid⟩⟩) v)
    (m : MapState) (p : Params) {nids : List INPUT} (hnids : ∀ u ∈ nids, u ∈ ids g₁)
    (vs : List Value) :
    EvalAll g₁ m p nids vs ↔ EvalAll g₂ m p nids vs := by
  induction nids generalizing vs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ ids g₁ := hnids x (by simp)
    have hxs : ∀ u ∈ xs, u ∈ ids g₁ := fun u hu => hnids u (by simp [hu])
    simp only [evalAll_cons_iff]
    constructor
    · rintro ⟨v, vs', rfl, hv, hvs⟩
      exact ⟨v, vs', rfl,
        (eval_dataflow_canon hc h_eq h_nid m p hx v).mp hv,
        (ih hxs vs').mp hvs⟩
    · rintro ⟨v, vs', rfl, hv, hvs⟩
      exact ⟨v, vs', rfl,
        (eval_dataflow_canon hc h_eq h_nid m p hx v).mpr hv,
        (ih hxs vs').mpr hvs⟩

/-- Replacing a non-data-flow node (one with no `Eval` derivation) with another non-data-flow
node preserves all `Eval` derivations identically. -/
theorem eval_replaceNode_nonData_iff {g : IRGraph} {nid : ID} {after : IRNode}
    (h_before : ∀ m p v, ¬ Eval g m p (g⟨⟨nid⟩⟩) v)
    (h_after : ∀ g' m p v, ¬ Eval g' m p after v)
    (m : MapState) (p : Params) {node : IRNode} {v : Value} :
    Eval (replaceNode nid after g) m p node v ↔ Eval g m p node v := by
  constructor
  · intro hv
    induction hv with
    | const c => exact .const c
    | param hi => exact .param hi
    | phi n vals merge => exact .phi n vals merge
    | @proxy val pt v' hx ih =>
      have hne : val ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hx
        exact h_after _ m p v' hx
      rw [kind_replaceNode_ne g after hne] at ih
      exact .proxy ih
    | @negate x v' res hx hneg ih =>
      have hne : x ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hx
        exact h_after _ m p v' hx
      rw [kind_replaceNode_ne g after hne] at ih
      exact .negate ih hneg
    | @add x y v₁ v₂ res hx hy hadd ihx ihy =>
      have hnx : x ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hx
        exact h_after _ m p v₁ hx
      have hny : y ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hy
        exact h_after _ m p v₂ hy
      rw [kind_replaceNode_ne g after hnx] at ihx
      rw [kind_replaceNode_ne g after hny] at ihy
      exact .add ihx ihy hadd
    | @mul x y v₁ v₂ res hx hy hmul ihx ihy =>
      have hnx : x ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hx
        exact h_after _ m p v₁ hx
      have hny : y ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hy
        exact h_after _ m p v₂ hy
      rw [kind_replaceNode_ne g after hnx] at ihx
      rw [kind_replaceNode_ne g after hny] at ihy
      exact .mul ihx ihy hmul
    | @ilt x y v₁ v₂ res hx hy hilt ihx ihy =>
      have hnx : x ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hx
        exact h_after _ m p v₁ hx
      have hny : y ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hy
        exact h_after _ m p v₂ hy
      rw [kind_replaceNode_ne g after hnx] at ihx
      rw [kind_replaceNode_ne g after hny] at ihy
      exact .ilt ihx ihy hilt
    | @cond c t f vc v' hcnd hb ihc ihb =>
      have hnc : c ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hcnd
        exact h_after _ m p vc hcnd
      have hnb : (if valToBool vc then t else f) ≠ nid := by
        intro heq
        rw [heq, kind_replaceNode_eq] at hb
        exact h_after _ m p v' hb
      rw [kind_replaceNode_ne g after hnc] at ihc
      rw [kind_replaceNode_ne g after hnb] at ihb
      exact .cond ihc ihb
    | invoke n ct next => exact .invoke n ct next
    | invokeWithException n ct next ex => exact .invokeWithException n ct next ex
    | newInstance n cls next => exact .newInstance n cls next
    | loadField n fld objOpt next => exact .loadField n fld objOpt next
  · intro hv
    induction hv with
    | const c => exact .const c
    | param hi => exact .param hi
    | phi n vals merge => exact .phi n vals merge
    | @proxy val pt v' hx ih =>
      have hne : val ≠ nid := by rintro rfl; exact h_before m p v' hx
      exact .proxy (by rwa [kind_replaceNode_ne g after hne])
    | @negate x v' res hx hneg ih =>
      have hne : x ≠ nid := by rintro rfl; exact h_before m p v' hx
      exact .negate (by rwa [kind_replaceNode_ne g after hne]) hneg
    | @add x y v₁ v₂ res hx hy hadd ihx ihy =>
      have hnx : x ≠ nid := by rintro rfl; exact h_before m p v₁ hx
      have hny : y ≠ nid := by rintro rfl; exact h_before m p v₂ hy
      exact .add
        (by rwa [kind_replaceNode_ne g after hnx])
        (by rwa [kind_replaceNode_ne g after hny]) hadd
    | @mul x y v₁ v₂ res hx hy hmul ihx ihy =>
      have hnx : x ≠ nid := by rintro rfl; exact h_before m p v₁ hx
      have hny : y ≠ nid := by rintro rfl; exact h_before m p v₂ hy
      exact .mul
        (by rwa [kind_replaceNode_ne g after hnx])
        (by rwa [kind_replaceNode_ne g after hny]) hmul
    | @ilt x y v₁ v₂ res hx hy hilt ihx ihy =>
      have hnx : x ≠ nid := by rintro rfl; exact h_before m p v₁ hx
      have hny : y ≠ nid := by rintro rfl; exact h_before m p v₂ hy
      exact .ilt
        (by rwa [kind_replaceNode_ne g after hnx])
        (by rwa [kind_replaceNode_ne g after hny]) hilt
    | @cond c t f vc v' hcnd hb ihc ihb =>
      have hnc : c ≠ nid := by rintro rfl; exact h_before m p vc hcnd
      have hnb : (if valToBool vc then t else f) ≠ nid := by
        intro heq; rw [heq] at hb; exact h_before m p v' hb
      exact .cond
        (by rwa [kind_replaceNode_ne g after hnc])
        (by rwa [kind_replaceNode_ne g after hnb])
    | invoke n ct next => exact .invoke n ct next
    | invokeWithException n ct next ex => exact .invokeWithException n ct next ex
    | newInstance n cls next => exact .newInstance n cls next
    | loadField n fld objOpt next => exact .loadField n fld objOpt next

/-- Replacing a non-data-flow node with another non-data-flow node preserves `EvalAll`
identically. -/
theorem evalAll_replaceNode_nonData_iff {g : IRGraph} {nid : ID} {after : IRNode}
    (h_before : ∀ m p v, ¬ Eval g m p (g⟨⟨nid⟩⟩) v)
    (h_after : ∀ g' m p v, ¬ Eval g' m p after v)
    (m : MapState) (p : Params) {nids : List INPUT} {vs : List Value} :
    EvalAll (replaceNode nid after g) m p nids vs ↔ EvalAll g m p nids vs := by
  induction nids generalizing vs with
  | nil => simp
  | cons x xs ih =>
    simp only [evalAll_cons_iff]
    constructor
    · rintro ⟨v, vs', rfl, hv, hvs⟩
      have hnx : x ≠ nid := by
        rintro rfl
        rw [kind_replaceNode_eq] at hv
        exact h_after _ m p v hv
      rw [kind_replaceNode_ne g after hnx] at hv
      exact ⟨v, vs', rfl, (eval_replaceNode_nonData_iff h_before h_after m p).mp hv,
        ih.mp hvs⟩
    · rintro ⟨v, vs', rfl, hv, hvs⟩
      have hnx : x ≠ nid := by
        rintro rfl
        exact h_before m p v hv
      refine ⟨v, vs', rfl, ?_, ih.mpr hvs⟩
      rw [kind_replaceNode_ne g after hnx]
      exact (eval_replaceNode_nonData_iff h_before h_after m p).mpr hv

end Papers.arxiv_2107_01815
