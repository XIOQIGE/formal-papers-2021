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

public import Papers.arxiv_2107_01815.LocalControl

/-!
# GraalVM IR Global Control-Flow Semantics

Formalizes the interprocedural small-step operational semantics for method invocations, returns,
and exception unwinding from Section 6 (`\labelsect{global_control_flow}`) of Webb, Utting, and
Hayes (arXiv:2107.01815).

## Main declarations

- `Papers.arxiv_2107_01815.StackFrame`, `GlobalConfig`: call-stack frames `(g, nid, m, p)` and
  global configurations `(stk, h)`.
- `Papers.arxiv_2107_01815.TopStep`, `TopStepStar`: interprocedural small-step transition
  `P ⊢ (stk, h) ⟶ (stk', h')` (`\labelfig{interprocedural_semantics}`) and its reflexive
  transitive closure.
- `Papers.arxiv_2107_01815.topStep_deterministic`: determinism of global small-step execution.
- `Papers.arxiv_2107_01815.topStepStar_lift`, `topStepStar_invoke_return`,
  `topStepStar_invoke_unwind`: lifting local executions and composing call/return and
  call/exception-unwind executions.

## Source correspondence

- `\labelfig{interprocedural_semantics}`, `\includesnippet{TopStepSemantics}`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-- Call-stack frame `(g, nid, m, p)` for a single active method invocation. -/
abbrev StackFrame : Type := IRGraph × ID × MapState × Params

/-- Global interprocedural configuration pairing a call stack with the dynamic heap. -/
abbrev GlobalConfig : Type := List StackFrame × DynamicHeap

/-- Small-step global control-flow operational semantics `P ⊢ (stk, h) ⟶ (stk', h')`. -/
inductive TopStep (P : Program) : GlobalConfig → GlobalConfig → Prop
  /-- Promotes a local control-flow step on the top stack frame. -/
  | lift {g : IRGraph} {nid nid' : ID} {m m' : MapState} {p : Params}
      {stk : List StackFrame} {h h' : DynamicHeap} :
      LocalStep g p (nid, m, h) (nid', m', h') →
      TopStep P ((g, nid, m, p) :: stk, h) ((g, nid', m', p) :: stk, h')
  /-- Method invocation pushes a fresh callee frame starting at node `0` with `emptyMapState`. -/
  | invoke {g targetGraph : IRGraph} {nid callTarget : ID} {targetMethod : Signature}
      {args : List INPUT} {m : MapState} {p p' : Params} {stk : List StackFrame}
      {h : DynamicHeap} :
      isInvoke (g⟨⟨nid⟩⟩) = true →
      irCallTarget? (g⟨⟨nid⟩⟩) = some callTarget →
      g⟨⟨callTarget⟩⟩ = .methodCallTargetNode targetMethod args →
      P targetMethod = some targetGraph →
      EvalAll g m p args p' →
      TopStep P ((g, nid, m, p) :: stk, h)
        ((targetGraph, 0, emptyMapState, p') :: (g, nid, m, p) :: stk, h)
  /-- Value-returning `ReturnNode` pops the callee frame and writes the return value into the
  caller's method state at `cnid`. -/
  | ret {g cg : IRGraph} {nid expr cnid cnid' : ID} {m cm cm' : MapState}
      {p cp : Params} {stk : List StackFrame} {h : DynamicHeap} {v : Value} :
      g⟨⟨nid⟩⟩ = .returnNode (.some expr) →
      Eval g m p (g⟨⟨expr⟩⟩) v →
      cm' = Function.update cm cnid v →
      (successorsOf (cg⟨⟨cnid⟩⟩)).head? = some cnid' →
      TopStep P ((g, nid, m, p) :: (cg, cnid, cm, cp) :: stk, h)
        ((cg, cnid', cm', cp) :: stk, h)
  /-- Exception-throwing `UnwindNode` pops the callee frame, stores the exception value at
  `cnid` in the caller's method state, and jumps to `exEdge`. -/
  | unwind {g cg : IRGraph} {nid exc cnid uw ct next exEdge : ID}
      {m cm cm' : MapState} {p cp : Params} {stk : List StackFrame}
      {h : DynamicHeap} {e : Value} :
      g⟨⟨nid⟩⟩ = .unwindNode exc →
      Eval g m p (g⟨⟨exc⟩⟩) e →
      cg⟨⟨cnid⟩⟩ = .invokeWithExceptionNode uw ct next exEdge →
      cm' = Function.update cm cnid e →
      TopStep P ((g, nid, m, p) :: (cg, cnid, cm, cp) :: stk, h)
        ((cg, exEdge, cm', cp) :: stk, h)

/-- Multi-step global control-flow execution. -/
abbrev TopStepStar (P : Program) : GlobalConfig → GlobalConfig → Prop :=
  Relation.ReflTransGen (TopStep P)

private lemma not_localStep_of_isInvoke {g : IRGraph} {p : Params} {nid : ID}
    {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig}
    (hi : isInvoke (g⟨⟨nid⟩⟩) = true) (hl : LocalStep g p (nid, m, h) cfg') : False := by
  cases hl with
  | seq hseq =>
    cases hnd : g⟨⟨nid⟩⟩ <;> rw [hnd] at hi hseq <;> cases hseq <;> cases hi
  | branch hk => rw [hk] at hi; cases hi
  | endNode hend =>
    cases hnd : g⟨⟨nid⟩⟩ <;> rw [hnd] at hi hend <;> cases hend <;> cases hi
  | newInst hk => rw [hk] at hi; cases hi
  | loadField hk => rw [hk] at hi; cases hi
  | loadStaticField hk => rw [hk] at hi; cases hi
  | storeField hk => rw [hk] at hi; cases hi
  | storeStaticField hk => rw [hk] at hi; cases hi

private lemma not_localStep_of_returnNode {g : IRGraph} {p : Params} {nid : ID}
    {ro : Option INPUT} {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig}
    (hr : g⟨⟨nid⟩⟩ = .returnNode ro) (hl : LocalStep g p (nid, m, h) cfg') : False := by
  cases hl with
  | seq hseq => rw [hr] at hseq; cases hseq
  | branch hk => rw [hr] at hk; cases hk
  | endNode hend => rw [hr] at hend; cases hend
  | newInst hk => rw [hr] at hk; cases hk
  | loadField hk => rw [hr] at hk; cases hk
  | loadStaticField hk => rw [hr] at hk; cases hk
  | storeField hk => rw [hr] at hk; cases hk
  | storeStaticField hk => rw [hr] at hk; cases hk

private lemma not_localStep_of_unwindNode {g : IRGraph} {p : Params} {nid exc : ID}
    {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig}
    (hu : g⟨⟨nid⟩⟩ = .unwindNode exc) (hl : LocalStep g p (nid, m, h) cfg') : False := by
  cases hl with
  | seq hseq => rw [hu] at hseq; cases hseq
  | branch hk => rw [hu] at hk; cases hk
  | endNode hend => rw [hu] at hend; cases hend
  | newInst hk => rw [hu] at hk; cases hk
  | loadField hk => rw [hu] at hk; cases hk
  | loadStaticField hk => rw [hu] at hk; cases hk
  | storeField hk => rw [hu] at hk; cases hk
  | storeStaticField hk => rw [hu] at hk; cases hk

/-- Global small-step execution is deterministic. -/
theorem topStep_deterministic {P : Program} {cfg cfg₁ cfg₂ : GlobalConfig}
    (h₁ : TopStep P cfg cfg₁) (h₂ : TopStep P cfg cfg₂) : cfg₁ = cfg₂ := by
  cases h₁ with
  | lift hl₁ =>
    cases h₂ with
    | lift hl₂ =>
      have heq := localStep_deterministic hl₁ hl₂
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
    | invoke hi => exact (not_localStep_of_isInvoke hi hl₁).elim
    | ret hr => exact (not_localStep_of_returnNode hr hl₁).elim
    | unwind hu => exact (not_localStep_of_unwindNode hu hl₁).elim
  | invoke hi₁ hct₁ hmct₁ hp₁ heva₁ =>
    cases h₂ with
    | lift hl₂ => exact (not_localStep_of_isInvoke hi₁ hl₂).elim
    | invoke _ hct₂ hmct₂ hp₂ heva₂ =>
      rw [hct₁] at hct₂
      cases hct₂
      rw [hmct₁] at hmct₂
      cases hmct₂
      rw [hp₁] at hp₂
      cases hp₂
      have hp' := evalAll_deterministic heva₁ heva₂
      subst hp'
      rfl
    | ret hr => rw [hr] at hi₁; cases hi₁
    | unwind hu => rw [hu] at hi₁; cases hi₁
  | ret hr₁ hev₁ hcm₁ hsuc₁ =>
    cases h₂ with
    | lift hl₂ => exact (not_localStep_of_returnNode hr₁ hl₂).elim
    | invoke hi => rw [hr₁] at hi; cases hi
    | ret hr₂ hev₂ hcm₂ hsuc₂ =>
      rw [hr₁] at hr₂
      cases hr₂
      have hv := eval_deterministic hev₁ hev₂
      rw [hsuc₁] at hsuc₂
      cases hsuc₂
      rw [hcm₁, hcm₂, hv]
    | unwind hu => rw [hr₁] at hu; cases hu
  | unwind hu₁ hev₁ hinv₁ hcm₁ =>
    cases h₂ with
    | lift hl₂ => exact (not_localStep_of_unwindNode hu₁ hl₂).elim
    | invoke hi => rw [hu₁] at hi; cases hi
    | ret hr => rw [hu₁] at hr; cases hr
    | unwind hu₂ hev₂ hinv₂ hcm₂ =>
      rw [hu₁] at hu₂
      cases hu₂
      rw [hinv₁] at hinv₂
      cases hinv₂
      have he := eval_deterministic hev₁ hev₂
      rw [hcm₁, hcm₂, he]

/-- Lifts a multi-step local execution to a multi-step global execution on top of `stk`. -/
theorem topStepStar_lift {P : Program} {g : IRGraph} {p : Params}
    {cfg₁ cfg₂ : LocalConfig} {stk : List StackFrame}
    (h : LocalStepStar g p cfg₁ cfg₂) :
    TopStepStar P ((g, cfg₁.1, cfg₁.2.1, p) :: stk, cfg₁.2.2)
      ((g, cfg₂.1, cfg₂.2.1, p) :: stk, cfg₂.2.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.lift hstep)

/-- End-to-end call-and-return composition lemma for `TopStepStar`. -/
theorem topStepStar_invoke_return {P : Program}
    {cg targetGraph : IRGraph} {cnid callTarget cnid' retNid expr : ID}
    {targetMethod : Signature} {args : List INPUT}
    {cm mRet : MapState} {cp p' : Params} {stk : List StackFrame}
    {h hRet : DynamicHeap} {v : Value}
    (hi : isInvoke (cg⟨⟨cnid⟩⟩) = true)
    (hct : irCallTarget? (cg⟨⟨cnid⟩⟩) = some callTarget)
    (hmct : cg⟨⟨callTarget⟩⟩ = .methodCallTargetNode targetMethod args)
    (hp : P targetMethod = some targetGraph)
    (heva : EvalAll cg cm cp args p')
    (hbody : LocalStepStar targetGraph p' (0, emptyMapState, h) (retNid, mRet, hRet))
    (hret : targetGraph⟨⟨retNid⟩⟩ = .returnNode (.some expr))
    (hev : Eval targetGraph mRet p' (targetGraph⟨⟨expr⟩⟩) v)
    (hsuc : (successorsOf (cg⟨⟨cnid⟩⟩)).head? = some cnid') :
    TopStepStar P ((cg, cnid, cm, cp) :: stk, h)
      ((cg, cnid', Function.update cm cnid v, cp) :: stk, hRet) := by
  refine Relation.ReflTransGen.head (.invoke hi hct hmct hp heva) ?_
  refine (topStepStar_lift hbody).tail ?_
  exact .ret hret hev rfl hsuc

/-- End-to-end call-and-exception-unwind composition lemma for `TopStepStar`. -/
theorem topStepStar_invoke_unwind {P : Program}
    {cg targetGraph : IRGraph} {cnid uw callTarget next exEdge unNid exc : ID}
    {targetMethod : Signature} {args : List INPUT}
    {cm mUn : MapState} {cp p' : Params} {stk : List StackFrame}
    {h hUn : DynamicHeap} {e : Value}
    (hinv : cg⟨⟨cnid⟩⟩ = .invokeWithExceptionNode uw callTarget next exEdge)
    (hmct : cg⟨⟨callTarget⟩⟩ = .methodCallTargetNode targetMethod args)
    (hp : P targetMethod = some targetGraph)
    (heva : EvalAll cg cm cp args p')
    (hbody : LocalStepStar targetGraph p' (0, emptyMapState, h) (unNid, mUn, hUn))
    (hun : targetGraph⟨⟨unNid⟩⟩ = .unwindNode exc)
    (hev : Eval targetGraph mUn p' (targetGraph⟨⟨exc⟩⟩) e) :
    TopStepStar P ((cg, cnid, cm, cp) :: stk, h)
      ((cg, exEdge, Function.update cm cnid e, cp) :: stk, hUn) := by
  have hi : isInvoke (cg⟨⟨cnid⟩⟩) = true := by rw [hinv]; rfl
  have hct : irCallTarget? (cg⟨⟨cnid⟩⟩) = some callTarget := by rw [hinv]; rfl
  refine Relation.ReflTransGen.head (.invoke hi hct hmct hp heva) ?_
  refine (topStepStar_lift hbody).tail ?_
  exact .unwind hun hev hinv rfl

end Papers.arxiv_2107_01815
