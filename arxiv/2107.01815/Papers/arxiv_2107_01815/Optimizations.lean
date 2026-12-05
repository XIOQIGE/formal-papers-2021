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

public import PaperLib.Logic.Bisimulation.Defs
public import Papers.arxiv_2107_01815.GlobalControl

/-!
# GraalVM IR Local Optimization Proofs

Formalizes the local canonicalization rules and semantic preservation theorems from Section 8
(`\labelsect{optimization}`) of Webb, Utting, and Hayes (arXiv:2107.01815), together with an
extended `AddNode` canonicalization example (`CanonicalizeAdd`) adapted from the unprinted
`AddNodeRules` snippet in `snippets.tex`.

## Main declarations

- `Papers.arxiv_2107_01815.CanonicalizeIf`: canonicalization rules for `IfNode`
  (`\labelfig{canonical_if_rules}`, `\includesnippet{CanonicalizeIfNodeRules}`).
- `Papers.arxiv_2107_01815.CanonicalizeConditional`: canonicalization rules for conditional
  expressions (`(c ? v1 : v2)`), and `canonicalizeConditional_sound`.
- `Papers.arxiv_2107_01815.CanonicalizeAdd`, `canonicalizeAdd_sound`: additional `AddNode`
  constant-folding and zero-identity canonicalization pass adapted from unprinted `snippets.tex`
  snippets (`AddNodeRules`) using `ProxyNode`.
- `Papers.arxiv_2107_01815.canonicalizeIf_localStep_fwd`, `canonicalizeIf_localStepStar_fwd`,
  `canonicalizeIf_topStepStar_fwd`: unconditional forward semantic preservation across all three
  `CanonicalizeIf` rules.
- `Papers.arxiv_2107_01815.canonicalizeIf_const_strongBisim`,
  `canonicalizeIf_const_localStepStar_iff`, `canonicalizeIf_const_topStepStar_iff`: unconditional
  strong bisimulation and local/global multi-step semantic equivalence for constant-condition
  `IfNode` canonicalization.
- `Papers.arxiv_2107_01815.canonicalizeIf_step_iff`, `canonicalizeIf_localStep_iff`,
  `canonicalizeIf_strongBisim`, `canonicalizeIf_localStepStar_iff`,
  `canonicalizeIf_topStepStar_iff`, `canonicalizeIf_const_global_strongBisim`,
  `canonicalizeIf_global_strongBisim`: one-step, local/global strong bisimulation
  (`SetRel.StrongBisim`), and local/interprocedural multi-step semantic equivalences scoped to
  reachable evaluable configurations.

## Source correspondence

- Section 8 (`\labelsect{optimization}`), `\labelfig{canonical_if_rules}`,
  `\includesnippet{CanonicalizeIfNodeRules}`, and (supplementary) `\Snip{AddNodeRules}`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-! ### 1. Data-flow canonicalization rules and soundness -/

/-- Canonicalization rules for Java conditional expressions `(c ? t : f)` represented as
`ConditionalNode c t f`. -/
inductive CanonicalizeConditional (g : IRGraph) : IRNode → IRNode → Prop
  /-- A conditional whose condition is a truthy constant reduces to `ProxyNode t c`. -/
  | constTrue {c t f : INPUT} {cv : Value} :
      g⟨⟨c⟩⟩ = .constantNode cv →
      valToBool cv = true →
      CanonicalizeConditional g (.conditionalNode c t f) (.proxyNode t c)
  /-- A conditional whose condition is a falsy constant reduces to `ProxyNode f c`. -/
  | constFalse {c t f : INPUT} {cv : Value} :
      g⟨⟨c⟩⟩ = .constantNode cv →
      valToBool cv = false →
      CanonicalizeConditional g (.conditionalNode c t f) (.proxyNode f c)
  /-- A conditional with identical branches reduces to `ProxyNode t c`. -/
  | sameBranch {c t : INPUT} :
      CanonicalizeConditional g (.conditionalNode c t t) (.proxyNode t c)

/-- Additional canonicalization rules for `AddNode x y` (constant folding and 32-bit integer
zero-identity elimination via `ProxyNode`, adapted from a supplementary `AddNode` snippet). -/
inductive CanonicalizeAdd (g : IRGraph) : IRNode → IRNode → Prop
  /-- Two constant operands fold to a single `ConstantNode` under `intvalAdd?`. -/
  | constFold {x y : INPUT} {c₁ c₂ val : Value} :
      g⟨⟨x⟩⟩ = .constantNode c₁ →
      g⟨⟨y⟩⟩ = .constantNode c₂ →
      intvalAdd? c₁ c₂ = some val →
      CanonicalizeAdd g (.addNode x y) (.constantNode val)
  /-- Left identity `0 + y = y` on 32-bit integers reduces to `ProxyNode y x`. -/
  | zeroLeft {x y : INPUT} :
      g⟨⟨x⟩⟩ = .constantNode (.intVal32 0#32) →
      CanonicalizeAdd g (.addNode x y) (.proxyNode y x)
  /-- Right identity `x + 0 = x` on 32-bit integers reduces to `ProxyNode x y`. -/
  | zeroRight {x y : INPUT} :
      g⟨⟨y⟩⟩ = .constantNode (.intVal32 0#32) →
      CanonicalizeAdd g (.addNode x y) (.proxyNode x y)

private lemma eval_canonicalizeConditional_node_iff {g g' : IRGraph} {nid : ID}
    {before after : IRNode}
    (hacyc : DataFlowAcyclicAt g nid)
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hg' : g' = replaceNode nid after g)
    (hcanon : CanonicalizeConditional g before after)
    {m : MapState} {p : Params}
    (hcond : ∀ c t f, before = .conditionalNode c t f → ∃ vc, Eval g m p (g⟨⟨c⟩⟩) vc)
    (v : Value) :
    Eval g m p (g⟨⟨nid⟩⟩) v ↔ Eval g' m p (g'⟨⟨nid⟩⟩) v := by
  subst hg'
  have h_inp : ∀ x ∈ dataFlowInputsOf before, ∀ v',
      Eval g m p (g⟨⟨x⟩⟩) v' ↔
        Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨x⟩⟩) v' :=
    fun x hx v' => eval_input_replaceNode_of_acyclic hacyc (hbefore ▸ hx) m p v'
  rw [hbefore, kind_replaceNode_eq]
  cases hcanon with
  | @constTrue c t f cv hc htrue =>
    have hct := h_inp t (by rw [dataFlowInputsOf_conditionalNode]; simp) v
    constructor
    · intro hv
      cases hv with
      | cond hcv hbr =>
        rw [hc, eval_constantNode_iff] at hcv
        subst hcv
        rw [htrue] at hbr
        exact .proxy (hct.mp hbr)
    · intro hv
      cases hv with
      | proxy hbr =>
        refine .cond (hc ▸ Eval.const _) ?_
        rw [htrue]
        exact hct.mpr hbr
  | @constFalse c t f cv hc hfalse =>
    have hcf := h_inp f (by rw [dataFlowInputsOf_conditionalNode]; simp) v
    constructor
    · intro hv
      cases hv with
      | cond hcv hbr =>
        rw [hc, eval_constantNode_iff] at hcv
        subst hcv
        rw [hfalse] at hbr
        exact .proxy (hcf.mp hbr)
    · intro hv
      cases hv with
      | proxy hbr =>
        refine .cond (hc ▸ Eval.const _) ?_
        rw [hfalse]
        exact hcf.mpr hbr
  | @sameBranch c t =>
    have hct := h_inp t (by rw [dataFlowInputsOf_conditionalNode]; simp) v
    constructor
    · intro hv
      cases hv with
      | @cond _ _ _ vc _ _ hbr =>
        have hbr' : Eval g m p (g⟨⟨t⟩⟩) v := by
          cases hbool : valToBool vc <;> simp_all
        exact .proxy (hct.mp hbr')
    · intro hv
      cases hv with
      | proxy hbr =>
        obtain ⟨vc, hcv⟩ := hcond c t t rfl
        refine .cond hcv ?_
        have hbr' : Eval g m p (g⟨⟨t⟩⟩) v := hct.mpr hbr
        cases valToBool vc <;> exact hbr'

/-- Soundness of `CanonicalizeConditional`: assuming `g` is edge-closed, data-flow acyclic at
`nid`, and the condition node evaluates in `g` at `(m, p)` (needed when eliminating `sameBranch`),
every node `u ∈ ids g` evaluates identically in `g` and `replaceNode nid after g`. -/
theorem canonicalizeConditional_sound {g : IRGraph} {nid : ID} {before after : IRNode}
    (hc : WfClosed g)
    (hacyc : DataFlowAcyclicAt g nid)
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeConditional g before after)
    {m : MapState} {p : Params}
    (hcond : ∀ c t f, before = .conditionalNode c t f → ∃ vc, Eval g m p (g⟨⟨c⟩⟩) vc)
    {u : ID} (hu : u ∈ ids g) (v : Value) :
    Eval g m p (g⟨⟨u⟩⟩) v ↔
      Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨u⟩⟩) v :=
  eval_dataflow_canon_at hc
    (fun _ _ hne => kind_replaceNode_ne g after hne)
    (fun v' => eval_canonicalizeConditional_node_iff hacyc hbefore rfl hcanon hcond v')
    hu v

/-- Soundness of `CanonicalizeAdd`: assuming `g` is edge-closed, data-flow acyclic at `nid`, and
any evaluable non-constant operand evaluates to a 32-bit integer, every node `u ∈ ids g` evaluates
identically in `g` and `replaceNode nid after g`. -/
theorem canonicalizeAdd_sound {g : IRGraph} {nid : ID} {before after : IRNode}
    (hc : WfClosed g)
    (hacyc : DataFlowAcyclicAt g nid)
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeAdd g before after)
    {m : MapState} {p : Params}
    (h_int32 : ∀ x y, before = .addNode x y →
      ((∃ v₁, Eval g m p (g⟨⟨x⟩⟩) v₁) → ∃ n₁, Eval g m p (g⟨⟨x⟩⟩) (.intVal32 n₁)) ∧
      ((∃ v₂, Eval g m p (g⟨⟨y⟩⟩) v₂) → ∃ n₂, Eval g m p (g⟨⟨y⟩⟩) (.intVal32 n₂)))
    {u : ID} (hu : u ∈ ids g) (v : Value) :
    Eval g m p (g⟨⟨u⟩⟩) v ↔
      Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨u⟩⟩) v := by
  refine eval_dataflow_canon_at hc
    (fun _ _ hne => kind_replaceNode_ne g after hne) ?_ hu v
  intro v'
  have h_inp : ∀ x ∈ dataFlowInputsOf before, ∀ w,
      Eval g m p (g⟨⟨x⟩⟩) w ↔
        Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨x⟩⟩) w :=
    fun x hx w => eval_input_replaceNode_of_acyclic hacyc (hbefore ▸ hx) m p w
  rw [hbefore, kind_replaceNode_eq]
  cases hcanon with
  | @constFold x y c₁ c₂ val hx hy hadd =>
    constructor
    · intro hv
      cases hv with
      | add hvx hvy hadd' =>
        rw [hx, eval_constantNode_iff] at hvx
        rw [hy, eval_constantNode_iff] at hvy
        subst hvx hvy
        rw [hadd] at hadd'
        cases hadd'
        exact .const _
    · intro hv
      rw [eval_constantNode_iff] at hv
      subst hv
      exact .add (hx ▸ Eval.const c₁) (hy ▸ Eval.const c₂) hadd
  | @zeroLeft x y hx =>
    have hy := h_inp y (by rw [dataFlowInputsOf_addNode]; simp) v'
    constructor
    · intro hv
      cases hv with
      | add hvx hvy hadd =>
        rw [hx, eval_constantNode_iff] at hvx
        subst hvx
        rcases (h_int32 x y rfl).2 ⟨_, hvy⟩ with ⟨n₂, hvy'⟩
        have heq := eval_deterministic hvy hvy'
        subst heq
        rw [intvalAdd?_intVal32] at hadd
        cases hadd
        have hy' := h_inp y (by rw [dataFlowInputsOf_addNode]; simp) (.intVal32 n₂)
        rw [BitVec.zero_add]
        exact .proxy (hy'.mp hvy')
    · intro hv
      cases hv with
      | proxy hvy =>
        have hvy' := hy.mpr hvy
        rcases (h_int32 x y rfl).2 ⟨_, hvy'⟩ with ⟨n₂, hvy''⟩
        have heq := eval_deterministic hvy' hvy''
        subst heq
        refine .add (hx ▸ Eval.const (.intVal32 0#32)) hvy'' ?_
        rw [intvalAdd?_intVal32, BitVec.zero_add]
  | @zeroRight x y hy =>
    have hx := h_inp x (by rw [dataFlowInputsOf_addNode]; simp) v'
    constructor
    · intro hv
      cases hv with
      | add hvx hvy hadd =>
        rw [hy, eval_constantNode_iff] at hvy
        subst hvy
        rcases (h_int32 x y rfl).1 ⟨_, hvx⟩ with ⟨n₁, hvx'⟩
        have heq := eval_deterministic hvx hvx'
        subst heq
        rw [intvalAdd?_intVal32] at hadd
        cases hadd
        have hx' := h_inp x (by rw [dataFlowInputsOf_addNode]; simp) (.intVal32 n₁)
        rw [BitVec.add_zero]
        exact .proxy (hx'.mp hvx')
    · intro hv
      cases hv with
      | proxy hvx =>
        have hvx' := hx.mpr hvx
        rcases (h_int32 x y rfl).1 ⟨_, hvx'⟩ with ⟨n₁, hvx''⟩
        have heq := eval_deterministic hvx' hvx''
        subst heq
        refine .add hvx'' (hy ▸ Eval.const (.intVal32 0#32)) ?_
        rw [intvalAdd?_intVal32, BitVec.add_zero]

/-! ### 2. Control-flow `IfNode` canonicalization rules -/

/-- Canonicalization rules for `IfNode`. -/
inductive CanonicalizeIf (g : IRGraph) : IRNode → IRNode → Prop
  /-- An `IfNode` with a truthy constant condition reduces to `RefNode tb`. -/
  | constTrue {cond : INPUT} {tb fb : SUCC} {condv : Value} :
      g⟨⟨cond⟩⟩ = .constantNode condv →
      valToBool condv = true →
      CanonicalizeIf g (.ifNode cond tb fb) (.refNode tb)
  /-- An `IfNode` with a falsy constant condition reduces to `RefNode fb`. -/
  | constFalse {cond : INPUT} {tb fb : SUCC} {condv : Value} :
      g⟨⟨cond⟩⟩ = .constantNode condv →
      valToBool condv = false →
      CanonicalizeIf g (.ifNode cond tb fb) (.refNode fb)
  /-- An `IfNode` with identical true and false branches reduces to `RefNode tb`. -/
  | sameSucc {cond : INPUT} {tb fb : SUCC} :
      isConstantNode (g⟨⟨cond⟩⟩) = false →
      tb = fb →
      CanonicalizeIf g (.ifNode cond tb fb) (.refNode tb)

/-- Tagged single-method local transition system over `IRGraph × LocalConfig` for applying
`SetRel.StrongBisim`. -/
def localLTS (p : Params) : Unit → SetRel (IRGraph × LocalConfig) (IRGraph × LocalConfig) :=
  fun _ => {pair | pair.1.1 = pair.2.1 ∧ LocalStep pair.1.1 p pair.1.2 pair.2.2}

lemma localLTS_def (p : Params) :
    localLTS p =
      fun _ => {pair | pair.1.1 = pair.2.1 ∧ LocalStep pair.1.1 p pair.1.2 pair.2.2} := rfl

/-- Tagged interprocedural transition system over `Program × GlobalConfig` for applying
`SetRel.StrongBisim` across caller/callee stacks. -/
def globalLTS : Unit → SetRel (Program × GlobalConfig) (Program × GlobalConfig) :=
  fun _ => {pair | pair.1.1 = pair.2.1 ∧ TopStep pair.1.1 pair.1.2 pair.2.2}

lemma globalLTS_def :
    globalLTS =
      fun _ => {pair | pair.1.1 = pair.2.1 ∧ TopStep pair.1.1 pair.1.2 pair.2.2} := rfl

/-- Program-level substitution replacing `g` with `g'` across all method signatures. -/
def substProgram (P : Program) (g g' : IRGraph) : Program :=
  fun s => (P s).map fun gr => if gr = g then g' else gr

lemma substProgram_def (P : Program) (g g' : IRGraph) :
    substProgram P g g' = fun s => (P s).map fun gr => if gr = g then g' else gr := rfl

/-- Call-stack substitution replacing `g` with `g'` across all stack frames. -/
def substStack (g g' : IRGraph) (stk : List StackFrame) : List StackFrame :=
  stk.map fun f => (if f.1 = g then g' else f.1, f.2)

@[simp]
lemma substStack_nil (g g' : IRGraph) : substStack g g' [] = [] := rfl

@[simp]
lemma substStack_cons (g g' : IRGraph) (f : StackFrame) (stk : List StackFrame) :
    substStack g g' (f :: stk) =
      (if f.1 = g then g' else f.1, f.2) :: substStack g g' stk := rfl

/-- Invariant on a global configuration's call stack: every strict tail frame sits at an
invocation node (`isInvoke`). -/
def ValidCallerTail : List StackFrame → Prop
  | [] => True
  | _ :: tail => ∀ f ∈ tail, isInvoke (f.1⟨⟨f.2.1⟩⟩) = true

lemma validCallerTail_nil : ValidCallerTail [] = True := rfl

lemma validCallerTail_cons (f : StackFrame) (tail : List StackFrame) :
    ValidCallerTail (f :: tail) = (∀ f' ∈ tail, isInvoke (f'.1⟨⟨f'.2.1⟩⟩) = true) := rfl

private lemma canonicalizeIf_nonData_before {g : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after) :
    ∀ m p v, ¬ Eval g m p (g⟨⟨nid⟩⟩) v := by
  intro m p v hv
  rw [hbefore] at hv
  cases hcanon <;> exact eval_ifNode_iff hv

private lemma canonicalizeIf_nonData_after {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after) :
    ∀ g' m p v, ¬ Eval g' m p after v := by
  intro g' m p v hv
  cases hcanon <;> exact eval_refNode_iff hv

private lemma canonicalizeIf_not_mrg_before {g : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after) :
    isAbstractMergeNode (g⟨⟨nid⟩⟩) = false := by
  rw [hbefore]
  cases hcanon <;> rfl

private lemma canonicalizeIf_not_mrg_after {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after) :
    isAbstractMergeNode after = false := by
  cases hcanon <;> rfl

private lemma canonicalizeIf_not_phi_before {g : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after) :
    isPhiNode (g⟨⟨nid⟩⟩) = false := by
  rw [hbefore]
  cases hcanon <;> rfl

private lemma canonicalizeIf_not_phi_after {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after) :
    isPhiNode after = false := by
  cases hcanon <;> rfl

private lemma canonicalizeIf_not_end_inp_after {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after) :
    ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf after := by
  intro e _ he
  cases hcanon <;> cases he

private lemma canonicalizeIf_not_end_inp_of_eval {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after)
    (hcond_any : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m p val, Eval g m p (g⟨⟨cond⟩⟩) val) :
    ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before := by
  intro e he hin
  cases hcanon with
  | @constTrue cond tb fb condv hc _ =>
    rw [inputsOf_ifNode] at hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    subst hin
    rw [hc] at he
    cases he
  | @constFalse cond tb fb condv hc _ =>
    rw [inputsOf_ifNode] at hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    subst hin
    rw [hc] at he
    cases he
  | @sameSucc cond tb fb hnc _ =>
    rw [inputsOf_ifNode] at hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    subst hin
    obtain ⟨m, p, val, hev⟩ := hcond_any e tb fb rfl hnc
    cases hend : g⟨⟨e⟩⟩ <;> rw [hend] at he hev <;> first | (cases he; done) | cases hev

private lemma canonicalizeIf_not_end_inp_of_cfg {g : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {Inv : LocalConfig → Prop}
    (hcanon : CanonicalizeIf g before after)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m hd, Inv (nid, m, hd))
    (hcond : ∀ cond tb fb m hd, Inv (nid, m, hd) → before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val) :
    ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before := by
  refine canonicalizeIf_not_end_inp_of_eval hcanon fun cond tb fb hif hnc => ?_
  obtain ⟨m, hd, hcfg⟩ := h_inv_ex cond tb fb hif hnc
  obtain ⟨val, hev⟩ := hcond cond tb fb m hd hcfg hif hnc
  exact ⟨m, p, val, hev⟩

private lemma canonicalizeIf_const_not_end_inp {g : IRGraph} {before after : IRNode}
    (hcanon : CanonicalizeIf g before after)
    (hconst : ∀ cond tb fb, before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = true) :
    ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before := by
  refine canonicalizeIf_not_end_inp_of_eval hcanon fun cond tb fb hif hnc => ?_
  have hct := hconst cond tb fb hif
  rw [hct] at hnc
  cases hnc

private lemma canonicalizeIf_eval_kind_replaceNode_iff {g : IRGraph} {nid : ID}
    {before after : IRNode} (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after) (m : MapState) (p : Params) (x : ID) (v : Value) :
    Eval (replaceNode nid after g) m p ((replaceNode nid after g)⟨⟨x⟩⟩) v ↔
      Eval g m p (g⟨⟨x⟩⟩) v := by
  have hnb := canonicalizeIf_nonData_before hbefore hcanon
  have hna := canonicalizeIf_nonData_after hcanon
  by_cases hxn : x = nid
  · subst hxn
    constructor
    · intro hx; rw [kind_replaceNode_eq] at hx; exact (hna _ m p v hx).elim
    · intro hx; exact (hnb m p v hx).elim
  · rw [kind_replaceNode_ne g after hxn]
    exact eval_replaceNode_nonData_iff hnb hna m p

/-- One-step local forward simulation at `nid` for `CanonicalizeIf`: any transition of the
unoptimized `IfNode` in `g` is matched unconditionally by a `RefNode` transition in
`replaceNode nid after g` (requiring zero condition-evaluation hypotheses even in `sameSucc`). -/
theorem canonicalizeIf_step_fwd {g g' : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hs : LocalStep g p (nid, m, h) cfg') :
    LocalStep g' p (nid, m, h) cfg' := by
  subst hg'
  cases hcanon with
  | @constTrue cond tb fb condv hc htrue =>
    cases hs with
    | seq hseq => rw [hbefore] at hseq; cases hseq
    | branch hk hcnd hnid' =>
      rw [hbefore] at hk
      cases hk
      rw [hc, eval_constantNode_iff] at hcnd
      subst hcnd
      rw [htrue] at hnid'
      simp only [ite_true] at hnid'
      subst hnid'
      refine .seq (by rw [kind_replaceNode_eq]; rfl) ?_
      rw [kind_replaceNode_eq, successorsOf_refNode]
      rfl
    | endNode hend => rw [hbefore] at hend; cases hend
    | newInst hk => rw [hbefore] at hk; cases hk
    | loadField hk => rw [hbefore] at hk; cases hk
    | loadStaticField hk => rw [hbefore] at hk; cases hk
    | storeField hk => rw [hbefore] at hk; cases hk
    | storeStaticField hk => rw [hbefore] at hk; cases hk
  | @constFalse cond tb fb condv hc hfalse =>
    cases hs with
    | seq hseq => rw [hbefore] at hseq; cases hseq
    | branch hk hcnd hnid' =>
      rw [hbefore] at hk
      cases hk
      rw [hc, eval_constantNode_iff] at hcnd
      subst hcnd
      rw [hfalse] at hnid'
      simp only [Bool.false_eq_true, ↓reduceIte] at hnid'
      subst hnid'
      refine .seq (by rw [kind_replaceNode_eq]; rfl) ?_
      rw [kind_replaceNode_eq, successorsOf_refNode]
      rfl
    | endNode hend => rw [hbefore] at hend; cases hend
    | newInst hk => rw [hbefore] at hk; cases hk
    | loadField hk => rw [hbefore] at hk; cases hk
    | loadStaticField hk => rw [hbefore] at hk; cases hk
    | storeField hk => rw [hbefore] at hk; cases hk
    | storeStaticField hk => rw [hbefore] at hk; cases hk
  | @sameSucc cond tb fb hnc htb =>
    subst htb
    cases hs with
    | seq hseq => rw [hbefore] at hseq; cases hseq
    | @branch _ nid' _ _ _ _ _ val hk _ hnid' =>
      rw [hbefore] at hk
      cases hk
      have hself : nid' = tb := by rw [hnid']; cases valToBool val <;> rfl
      subst hself
      refine .seq (by rw [kind_replaceNode_eq]; rfl) ?_
      rw [kind_replaceNode_eq, successorsOf_refNode]
      rfl
    | endNode hend => rw [hbefore] at hend; cases hend
    | newInst hk => rw [hbefore] at hk; cases hk
    | loadField hk => rw [hbefore] at hk; cases hk
    | loadStaticField hk => rw [hbefore] at hk; cases hk
    | storeField hk => rw [hbefore] at hk; cases hk
    | storeStaticField hk => rw [hbefore] at hk; cases hk

private lemma canonicalizeIf_localStep_ne_iff {g : IRGraph} {nid u : ID} {before after : IRNode}
    (hne : u ≠ nid)
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    {p : Params} {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig} :
    LocalStep (replaceNode nid after g) p (u, m, h) cfg' ↔ LocalStep g p (u, m, h) cfg' :=
  localStep_replaceNode_ne_iff hne
    (canonicalizeIf_nonData_before hbefore hcanon)
    (canonicalizeIf_nonData_after hcanon)
    (canonicalizeIf_not_mrg_before hbefore hcanon)
    (canonicalizeIf_not_mrg_after hcanon)
    (canonicalizeIf_not_phi_before hbefore hcanon)
    (canonicalizeIf_not_phi_after hcanon)
    (fun e he => by rw [hbefore]; exact h_end e he)
    (canonicalizeIf_not_end_inp_after hcanon)

/-- Unconditional one-step local forward preservation across all three `CanonicalizeIf` rules when
no `AbstractEndNode` sits as `before`'s condition input (`h_end`). -/
theorem canonicalizeIf_localStep_fwd {g g' : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {cfg cfg' : LocalConfig}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    (hs : LocalStep g p cfg cfg') :
    LocalStep g' p cfg cfg' := by
  rcases cfg with ⟨u, m, h⟩
  by_cases hun : u = nid
  · subst hun
    exact canonicalizeIf_step_fwd hbefore hcanon hg' hs
  · subst hg'
    exact (canonicalizeIf_localStep_ne_iff hun hbefore hcanon h_end).mpr hs

/-- Unconditional multi-step local forward preservation across all three `CanonicalizeIf` rules. -/
theorem canonicalizeIf_localStepStar_fwd {g g' : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {cfg₁ cfg₂ : LocalConfig}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    (hs : LocalStepStar g p cfg₁ cfg₂) :
    LocalStepStar g' p cfg₁ cfg₂ := by
  induction hs with
  | refl => exact .refl
  | tail _ step ih =>
    exact ih.tail (canonicalizeIf_localStep_fwd hbefore hcanon hg' h_end step)

/-- One-step local semantic equivalence at `nid` for `CanonicalizeIf` when `before`'s condition is
evaluable (for `sameSucc`, matching the local step premise at `(nid, m, h)`). -/
theorem canonicalizeIf_step_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {m : MapState} {h : DynamicHeap} {cfg' : LocalConfig}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hcond : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val) :
    LocalStep g p (nid, m, h) cfg' ↔ LocalStep g' p (nid, m, h) cfg' := by
  constructor
  · exact canonicalizeIf_step_fwd hbefore hcanon hg'
  · subst hg'
    cases hcanon with
    | @constTrue cond tb fb condv hc htrue =>
      intro hs
      cases hs with
      | seq _ hsuc =>
        rw [kind_replaceNode_eq, successorsOf_refNode] at hsuc
        cases hsuc
        refine .branch hbefore (hc ▸ Eval.const condv) ?_
        simp [htrue]
      | branch hk => rw [kind_replaceNode_eq] at hk; cases hk
      | endNode hend => rw [kind_replaceNode_eq] at hend; cases hend
      | newInst hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk
    | @constFalse cond tb fb condv hc hfalse =>
      intro hs
      cases hs with
      | seq _ hsuc =>
        rw [kind_replaceNode_eq, successorsOf_refNode] at hsuc
        cases hsuc
        refine .branch hbefore (hc ▸ Eval.const condv) ?_
        simp [hfalse]
      | branch hk => rw [kind_replaceNode_eq] at hk; cases hk
      | endNode hend => rw [kind_replaceNode_eq] at hend; cases hend
      | newInst hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk
    | @sameSucc cond tb fb hnc htb =>
      subst htb
      intro hs
      cases hs with
      | seq _ hsuc =>
        rw [kind_replaceNode_eq, successorsOf_refNode] at hsuc
        cases hsuc
        obtain ⟨val, hval⟩ := hcond cond tb tb rfl hnc
        refine .branch hbefore hval ?_
        cases valToBool val <;> rfl
      | branch hk => rw [kind_replaceNode_eq] at hk; cases hk
      | endNode hend => rw [kind_replaceNode_eq] at hend; cases hend
      | newInst hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | loadStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeField hk => rw [kind_replaceNode_eq] at hk; cases hk
      | storeStaticField hk => rw [kind_replaceNode_eq] at hk; cases hk

/-- Across all configurations `cfg` satisfying an invariant `Inv`, `CanonicalizeIf` preserves
one-step local transitions identically provided `g⟨⟨cond⟩⟩` evaluates when `Inv (nid, m, hd)` holds
and `sameSucc` applies. -/
theorem canonicalizeIf_localStep_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    {p : Params} {Inv : LocalConfig → Prop}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m hd, Inv (nid, m, hd))
    (hcond : ∀ cond tb fb m hd, Inv (nid, m, hd) → before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    {cfg cfg' : LocalConfig} (hinv : Inv cfg) :
    LocalStep g p cfg cfg' ↔ LocalStep g' p cfg cfg' := by
  have h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before :=
    canonicalizeIf_not_end_inp_of_cfg hcanon h_inv_ex hcond
  rcases cfg with ⟨u, m, h⟩
  by_cases hun : u = nid
  · subst hun
    exact canonicalizeIf_step_iff hbefore hcanon hg' fun cond tb fb hif hnc =>
      hcond cond tb fb m h hinv hif hnc
  · subst hg'
    symm
    exact canonicalizeIf_localStep_ne_iff hun hbefore hcanon h_end

/-- Strong bisimilarity (`SetRel.StrongBisim`) of local executions under `CanonicalizeIf` along
any step-closed invariant `Inv` where non-constant `sameSucc` conditions evaluate at `nid`. -/
theorem canonicalizeIf_strongBisim {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    {p : Params} {Inv : LocalConfig → Prop}
    (h_inv_closed : ∀ cfg₁ cfg₂, Inv cfg₁ → LocalStep g p cfg₁ cfg₂ → Inv cfg₂)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m hd, Inv (nid, m, hd))
    (hcond : ∀ cond tb fb m hd, Inv (nid, m, hd) → before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    {cfg : LocalConfig} (hinv : Inv cfg) :
    SetRel.StrongBisim (localLTS p) (g, cfg) (g', cfg) := by
  let R : SetRel (IRGraph × LocalConfig) (IRGraph × LocalConfig) :=
    {pair | pair.1.2 = pair.2.2 ∧ Inv pair.1.2 ∧
      ((pair.1.1 = g ∧ pair.2.1 = g') ∨ (pair.1.1 = g' ∧ pair.2.1 = g))}
  refine ⟨R, ⟨{ symm := ?_ }, ?_⟩, rfl, hinv, Or.inl ⟨rfl, rfl⟩ ⟩
  · rintro ⟨g₁, c₁⟩ ⟨g₂, c₂⟩ hmem
    rcases hmem with ⟨hc, hinv₁, hg12⟩
    dsimp only at hc hinv₁ hg12
    refine ⟨hc.symm, hc ▸ hinv₁, ?_⟩
    rcases hg12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rintro ⟨g₁, c₁⟩ ⟨g₂, c₂⟩ ⟨hc, hinv₁, hg12⟩ _ ⟨g₁', c₁'⟩ hstep
    rcases hstep with ⟨hgstep, hloc⟩
    dsimp only at hc hinv₁ hg12 hgstep hloc
    subst hc hgstep
    have heqv : LocalStep g p c₁ c₁' ↔ LocalStep g' p c₁ c₁' :=
      canonicalizeIf_localStep_iff hbefore hcanon hg' h_inv_ex hcond hinv₁
    rcases hg12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hloc
      have hloc' := heqv.mp hloc
      have hinv' : Inv c₁' := h_inv_closed c₁ c₁' hinv₁ hloc
      rw [h2]
      exact ⟨(g', c₁'), ⟨rfl, hloc'⟩, rfl, hinv', Or.inl ⟨h1, rfl⟩ ⟩
    · rw [h1] at hloc
      have hloc' := heqv.mpr hloc
      have hinv' : Inv c₁' := h_inv_closed c₁ c₁' hinv₁ hloc'
      rw [h2]
      exact ⟨(g, c₁'), ⟨rfl, hloc'⟩, rfl, hinv', Or.inr ⟨h1, rfl⟩ ⟩

/-- Multi-step local execution equivalence under `CanonicalizeIf` along any step-closed invariant
`Inv` where non-constant `sameSucc` conditions evaluate when reached at `nid`. -/
theorem canonicalizeIf_localStepStar_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    {p : Params} {Inv : LocalConfig → Prop}
    (h_inv_closed : ∀ cfg₁ cfg₂, Inv cfg₁ → LocalStep g p cfg₁ cfg₂ → Inv cfg₂)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m hd, Inv (nid, m, hd))
    (hcond : ∀ cond tb fb m hd, Inv (nid, m, hd) → before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    {cfg₁ cfg₂ : LocalConfig} (hinv₁ : Inv cfg₁) :
    LocalStepStar g p cfg₁ cfg₂ ↔ LocalStepStar g' p cfg₁ cfg₂ := by
  have hstep : ∀ c₁ c₂, Inv c₁ → (LocalStep g p c₁ c₂ ↔ LocalStep g' p c₁ c₂) :=
    fun c₁ c₂ hc₁ => canonicalizeIf_localStep_iff hbefore hcanon hg' h_inv_ex hcond hc₁
  constructor
  · intro h
    suffices hs : ∀ c, LocalStepStar g p cfg₁ c → Inv c ∧ LocalStepStar g' p cfg₁ c from
      (hs cfg₂ h).2
    intro c hc
    induction hc with
    | refl => exact ⟨hinv₁, .refl⟩
    | tail hmid hs' ih =>
      rcases ih with ⟨hinv_mid, ih'⟩
      exact ⟨h_inv_closed _ _ hinv_mid hs', ih'.tail ((hstep _ _ hinv_mid).mp hs')⟩
  · intro h
    suffices hs : ∀ c, LocalStepStar g' p cfg₁ c → Inv c ∧ LocalStepStar g p cfg₁ c from
      (hs cfg₂ h).2
    intro c hc
    induction hc with
    | refl => exact ⟨hinv₁, .refl⟩
    | tail hmid hs' ih =>
      rcases ih with ⟨hinv_mid, ih'⟩
      have hloc := (hstep _ _ hinv_mid).mpr hs'
      exact ⟨h_inv_closed _ _ hinv_mid hloc, ih'.tail hloc⟩

/-- Unconditional strong bisimilarity of local executions for the constant-condition
`CanonicalizeIf` rules (`constTrue` and `constFalse`). -/
theorem canonicalizeIf_const_strongBisim {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hconst : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = true)
    (p : Params) (cfg : LocalConfig) :
    SetRel.StrongBisim (localLTS p) (g, cfg) (g', cfg) := by
  refine canonicalizeIf_strongBisim hbefore hcanon hg' (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨cfg.2.1, cfg.2.2, trivial⟩) ?_ trivial
  intro cond tb fb _ _ _ hif hnc
  have hct := hconst cond tb fb hif
  rw [hct] at hnc
  cases hnc

/-- Unconditional multi-step local execution equivalence for the constant-condition
`CanonicalizeIf` rules (`constTrue` and `constFalse`). -/
theorem canonicalizeIf_const_localStepStar_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hconst : ∀ cond tb fb, before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = true)
    {p : Params} {cfg₁ cfg₂ : LocalConfig} :
    LocalStepStar g p cfg₁ cfg₂ ↔ LocalStepStar g' p cfg₁ cfg₂ := by
  refine canonicalizeIf_localStepStar_iff hbefore hcanon hg' (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨cfg₁.2.1, cfg₁.2.2, trivial⟩) ?_ trivial
  intro cond tb fb _ _ _ hif hnc
  have hct := hconst cond tb fb hif
  rw [hct] at hnc
  cases hnc

private lemma eval_substGraph_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (m : MapState) (p : Params)
    (x : ID) (v : Value) :
    Eval (if fg = g then g' else fg) m p ((if fg = g then g' else fg)⟨⟨x⟩⟩) v ↔
      Eval fg m p (fg⟨⟨x⟩⟩) v := by
  split_ifs with h
  · subst h
    rw [hg']
    exact canonicalizeIf_eval_kind_replaceNode_iff hbefore hcanon m p x v
  · rfl

private lemma evalAll_substGraph_iff {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (m : MapState) (p : Params)
    (args : List INPUT) (vs : List Value) :
    EvalAll (if fg = g then g' else fg) m p args vs ↔ EvalAll fg m p args vs := by
  split_ifs with h
  · subst h
    rw [hg']
    exact evalAll_replaceNode_nonData_iff
      (canonicalizeIf_nonData_before hbefore hcanon)
      (canonicalizeIf_nonData_after hcanon) m p
  · rfl

private lemma isInvoke_substGraph {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (u : ID) :
    isInvoke ((if fg = g then g' else fg)⟨⟨u⟩⟩) = isInvoke (fg⟨⟨u⟩⟩) := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      cases hcanon <;> rfl
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma irCallTarget?_substGraph {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (u : ID) :
    irCallTarget? ((if fg = g then g' else fg)⟨⟨u⟩⟩) = irCallTarget? (fg⟨⟨u⟩⟩) := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      cases hcanon <;> rfl
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma methodCallTargetNode_substGraph {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (u : ID) (sig : Signature)
    (args : List INPUT) :
    (if fg = g then g' else fg)⟨⟨u⟩⟩ = .methodCallTargetNode sig args ↔
      fg⟨⟨u⟩⟩ = .methodCallTargetNode sig args := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      constructor <;> intro hm <;> cases hcanon <;> cases hm
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma returnNode_substGraph {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (u : ID) (ro : Option INPUT) :
    (if fg = g then g' else fg)⟨⟨u⟩⟩ = .returnNode ro ↔ fg⟨⟨u⟩⟩ = .returnNode ro := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      constructor <;> intro hr <;> cases hcanon <;> cases hr
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma unwindNode_substGraph {g g' : IRGraph} {nid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g) (fg : IRGraph) (u exc : ID) :
    (if fg = g then g' else fg)⟨⟨u⟩⟩ = .unwindNode exc ↔ fg⟨⟨u⟩⟩ = .unwindNode exc := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      constructor <;> intro hu <;> cases hcanon <;> cases hu
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma invokeWithException_substGraph {g g' : IRGraph} {nid : ID}
    {before after : IRNode} (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after) (hg' : g' = replaceNode nid after g)
    (fg : IRGraph) (u a b c d : ID) :
    (if fg = g then g' else fg)⟨⟨u⟩⟩ = .invokeWithExceptionNode a b c d ↔
      fg⟨⟨u⟩⟩ = .invokeWithExceptionNode a b c d := by
  split_ifs with h
  · subst h
    rw [hg']
    by_cases hun : u = nid
    · subst hun
      rw [kind_replaceNode_eq, hbefore]
      constructor <;> intro hi <;> cases hcanon <;> cases hi
    · rw [kind_replaceNode_ne fg after hun]
  · rfl

private lemma ne_nid_of_isInvoke {g : IRGraph} {nid cnid : ID} {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before) (hcanon : CanonicalizeIf g before after)
    (hi : isInvoke (g⟨⟨cnid⟩⟩) = true) : cnid ≠ nid := by
  rintro rfl
  rw [hbefore] at hi
  cases hcanon <;> cases hi

private lemma validCallerTail_preserved {P : Program} {cfg₁ cfg₂ : GlobalConfig}
    (hvalid : ValidCallerTail cfg₁.1) (hstep : TopStep P cfg₁ cfg₂) :
    ValidCallerTail cfg₂.1 := by
  cases hstep with
  | lift => exact hvalid
  | @invoke g _ nid _ _ _ _ _ _ stk _ hi =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hi
    · exact hvalid f hf
  | @ret _ _ _ _ _ _ _ _ _ _ _ stk =>
    cases stk with
    | nil => simp [ValidCallerTail]
    | cons _ _ => exact fun f hf => hvalid f (List.mem_cons_of_mem _ hf)
  | @unwind _ _ _ _ _ _ _ _ _ _ _ _ _ _ stk =>
    cases stk with
    | nil => simp [ValidCallerTail]
    | cons _ _ => exact fun f hf => hvalid f (List.mem_cons_of_mem _ hf)

private lemma stk_no_g'_preserved {P : Program} {g' : IRGraph} {cfg₁ cfg₂ : GlobalConfig}
    (hP_no_g' : ∀ s, P s ≠ some g')
    (hstk₁ : ∀ f ∈ cfg₁.1, f.1 ≠ g') (hstep : TopStep P cfg₁ cfg₂) :
    ∀ f ∈ cfg₂.1, f.1 ≠ g' := by
  cases hstep with
  | @lift fg nid _ m _ p stk h h' =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hstk₁ (fg, nid, m, p) (by simp)
    · exact hstk₁ f (List.mem_cons_of_mem _ hf)
  | @invoke fg tg nid _ targetMethod _ m p _ stk =>
    rename_i hi hct hmct hp heva
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact fun heq => hP_no_g' targetMethod (heq ▸ hp)
    · exact hstk₁ (fg, nid, m, p) (by simp)
    · exact hstk₁ f (List.mem_cons_of_mem _ hf)
  | @ret fg cg nid _ cnid _ m cm _ p cp stk =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hstk₁ (cg, cnid, cm, cp) (by simp)
    · exact hstk₁ f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  | @unwind fg cg nid _ cnid _ _ _ _ m cm _ p cp stk =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hstk₁ (cg, cnid, cm, cp) (by simp)
    · exact hstk₁ f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))

private lemma canonicalizeIf_topStep_fwd_step {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    {cfg₁ cfg₂ : GlobalConfig}
    (hvalid₁ : ValidCallerTail cfg₁.1)
    (hs : TopStep P cfg₁ cfg₂) :
    TopStep (substProgram P g g') (substStack g g' cfg₁.1, cfg₁.2)
      (substStack g g' cfg₂.1, cfg₂.2) := by
  cases hs with
  | @lift fg u u' m m' p stk h h' hloc =>
    simp only [substStack_cons]
    refine .lift ?_
    split_ifs with hfg
    · subst hfg
      exact canonicalizeIf_localStep_fwd hbefore hcanon hg' h_end hloc
    · exact hloc
  | @invoke fg tg u ct sig args m p p' stk h hi hct hmct hP heva =>
    simp only [substStack_cons]
    have hi' : isInvoke ((if fg = g then g' else fg)⟨⟨u⟩⟩) = true := by
      rwa [isInvoke_substGraph hbefore hcanon hg' fg u]
    have hct' : irCallTarget? ((if fg = g then g' else fg)⟨⟨u⟩⟩) = some ct := by
      rwa [irCallTarget?_substGraph hbefore hcanon hg' fg u]
    have hmct' : (if fg = g then g' else fg)⟨⟨ct⟩⟩ = .methodCallTargetNode sig args := by
      rwa [methodCallTargetNode_substGraph hbefore hcanon hg' fg ct sig args]
    have hP' : substProgram P g g' sig = some (if tg = g then g' else tg) := by
      simp [substProgram, hP]
    have heva' : EvalAll (if fg = g then g' else fg) m p args p' :=
      (evalAll_substGraph_iff hbefore hcanon hg' fg m p args p').mpr heva
    exact .invoke hi' hct' hmct' hP' heva'
  | @ret fg cg u expr cnid cnid' m cm cm' p cp stk h v hr hev hcm hsuc =>
    simp only [substStack_cons]
    have hr' : (if fg = g then g' else fg)⟨⟨u⟩⟩ = .returnNode (.some expr) := by
      rwa [returnNode_substGraph hbefore hcanon hg' fg u (.some expr)]
    have hev' : Eval (if fg = g then g' else fg) m p
        ((if fg = g then g' else fg)⟨⟨expr⟩⟩) v :=
      (eval_substGraph_iff hbefore hcanon hg' fg m p expr v).mpr hev
    have hinv : isInvoke (cg⟨⟨cnid⟩⟩) = true := hvalid₁ (cg, cnid, cm, cp) (by simp)
    have hsuc' : (successorsOf ((if cg = g then g' else cg)⟨⟨cnid⟩⟩)).head? = some cnid' := by
      split_ifs with hcg
      · subst hcg
        rw [hg', kind_replaceNode_ne cg after (ne_nid_of_isInvoke hbefore hcanon hinv)]
        exact hsuc
      · exact hsuc
    exact .ret hr' hev' hcm hsuc'
  | @unwind fg cg u exc cnid uw ct next exEdge m cm cm' p cp stk h e hu hev hinv hcm =>
    simp only [substStack_cons]
    have hu' : (if fg = g then g' else fg)⟨⟨u⟩⟩ = .unwindNode exc := by
      rwa [unwindNode_substGraph hbefore hcanon hg' fg u exc]
    have hev' : Eval (if fg = g then g' else fg) m p
        ((if fg = g then g' else fg)⟨⟨exc⟩⟩) e :=
      (eval_substGraph_iff hbefore hcanon hg' fg m p exc e).mpr hev
    have hinv' : (if cg = g then g' else cg)⟨⟨cnid⟩⟩ =
        .invokeWithExceptionNode uw ct next exEdge := by
      rwa [invokeWithException_substGraph hbefore hcanon hg' cg cnid uw ct next exEdge]
    exact .unwind hu' hev' hinv' hcm

/-- Unconditional multi-step interprocedural forward preservation for `CanonicalizeIf`: any valid
execution in `P` is preserved in `substProgram P g g'` without requiring condition evaluation on
`sameSucc`. -/
theorem canonicalizeIf_topStepStar_fwd {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    {cfg₁ cfg₂ : GlobalConfig}
    (hvalid₁ : ValidCallerTail cfg₁.1)
    (hs : TopStepStar P cfg₁ cfg₂) :
    TopStepStar (substProgram P g g')
      (substStack g g' cfg₁.1, cfg₁.2)
      (substStack g g' cfg₂.1, cfg₂.2) := by
  suffices hsuff :
      ∀ c, TopStepStar P cfg₁ c →
        ValidCallerTail c.1 ∧
        TopStepStar (substProgram P g g')
          (substStack g g' cfg₁.1, cfg₁.2)
          (substStack g g' c.1, c.2) from
    (hsuff cfg₂ hs).2
  intro c hc
  induction hc with
  | refl => exact ⟨hvalid₁, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hv_mid, ih_star⟩
    exact ⟨validCallerTail_preserved hv_mid hstep,
      ih_star.tail (canonicalizeIf_topStep_fwd_step hbefore hcanon hg' h_end hv_mid hstep)⟩

private lemma canonicalizeIf_topStep_bwd_step_aux {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode} {Inv : GlobalConfig → Prop}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    (hcond : ∀ cond tb fb m p stk hd, Inv ((g, nid, m, p) :: stk, hd) →
      before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = false →
      ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    {src cfg₂' : GlobalConfig} (hs : TopStep (substProgram P g g') src cfg₂') :
    ∀ {cfg₁ : GlobalConfig}, Inv cfg₁ → ValidCallerTail cfg₁.1 →
      src = (substStack g g' cfg₁.1, cfg₁.2) →
      ∃ cfg₂ : GlobalConfig, TopStep P cfg₁ cfg₂ ∧
        cfg₂' = (substStack g g' cfg₂.1, cfg₂.2) := by
  cases hs with
  | @lift sg' u u' m m' p tail' h h' hloc =>
    rintro ⟨stk₁, h₁⟩ hinv₁ _ hsrc
    rw [Prod.ext_iff] at hsrc
    rcases hsrc with ⟨hstk, hh⟩
    dsimp only at hstk hh
    subst hh
    cases stk₁ with
    | nil => simp [substStack] at hstk
    | cons f₁ tl₁ =>
      simp only [substStack_cons, List.cons.injEq] at hstk
      rcases hstk with ⟨hf₁, rfl⟩
      rcases f₁ with ⟨fg, u₀, m₀, p₀⟩
      simp only [Prod.ext_iff] at hf₁
      rcases hf₁ with ⟨hfg', rfl, rfl, rfl⟩
      have hloc' : LocalStep fg p (u, m, h) (u', m', h') := by
        subst hfg'
        split_ifs at hloc with hfg
        · subst hfg
          by_cases hun : u = nid
          · subst hun
            exact (canonicalizeIf_step_iff hbefore hcanon hg' fun cond tb fb hif hnc =>
              hcond cond tb fb m p tl₁ h hinv₁ hif hnc).mpr hloc
          · rw [hg'] at hloc
            exact (canonicalizeIf_localStep_ne_iff hun hbefore hcanon h_end).mp hloc
        · exact hloc
      refine ⟨((fg, u', m', p) :: tl₁, h'), .lift hloc', ?_⟩
      simp [substStack_cons, hfg']
  | @invoke sg' tg' u ct sig args m p p' tail' h hi hct hmct hP' heva =>
    rintro ⟨stk₁, h₁⟩ _ _ hsrc
    rw [Prod.ext_iff] at hsrc
    rcases hsrc with ⟨hstk, hh⟩
    dsimp only at hstk hh
    subst hh
    cases stk₁ with
    | nil => simp [substStack] at hstk
    | cons f₁ tl₁ =>
      simp only [substStack_cons, List.cons.injEq] at hstk
      rcases hstk with ⟨hf₁, rfl⟩
      rcases f₁ with ⟨fg, u₀, m₀, p₀⟩
      simp only [Prod.ext_iff] at hf₁
      rcases hf₁ with ⟨hfg', rfl, rfl, rfl⟩
      cases hPs : P sig with
      | none => simp [substProgram, hPs] at hP'
      | some tg =>
        simp only [substProgram, hPs, Option.map_some, Option.some.injEq] at hP'
        subst hP' hfg'
        have hi' : isInvoke (fg⟨⟨u⟩⟩) = true := by
          rwa [← isInvoke_substGraph hbefore hcanon hg' fg u]
        have hct' : irCallTarget? (fg⟨⟨u⟩⟩) = some ct := by
          rwa [← irCallTarget?_substGraph hbefore hcanon hg' fg u]
        have hmct' : fg⟨⟨ct⟩⟩ = .methodCallTargetNode sig args := by
          rwa [← methodCallTargetNode_substGraph hbefore hcanon hg' fg ct sig args]
        have heva' : EvalAll fg m p args p' :=
          (evalAll_substGraph_iff hbefore hcanon hg' fg m p args p').mp heva
        refine ⟨((tg, 0, emptyMapState, p') :: (fg, u, m, p) :: tl₁, h),
          .invoke hi' hct' hmct' hPs heva', ?_⟩
        simp [substStack_cons]
  | @ret sg' cg' u expr cnid cnid' m cm cm' p cp tail' h v hr hev hcm hsuc =>
    rintro ⟨stk₁, h₁⟩ _ hvalid₁ hsrc
    rw [Prod.ext_iff] at hsrc
    rcases hsrc with ⟨hstk, hh⟩
    dsimp only at hstk hh
    subst hh
    cases stk₁ with
    | nil => simp [substStack] at hstk
    | cons f₁ stk₁' =>
      cases stk₁' with
      | nil => simp [substStack] at hstk
      | cons f₂ tl₁ =>
        simp only [substStack_cons, List.cons.injEq] at hstk
        rcases hstk with ⟨hf₁, hf₂, rfl⟩
        rcases f₁ with ⟨fg, u₀, m₀, p₀⟩
        rcases f₂ with ⟨cg, cnid₀, cm₀, cp₀⟩
        simp only [Prod.ext_iff] at hf₁ hf₂
        rcases hf₁ with ⟨hfg', rfl, rfl, rfl⟩
        rcases hf₂ with ⟨hcg', rfl, rfl, rfl⟩
        subst hfg' hcg'
        have hr' : fg⟨⟨u⟩⟩ = .returnNode (.some expr) := by
          rwa [← returnNode_substGraph hbefore hcanon hg' fg u (.some expr)]
        have hev' : Eval fg m p (fg⟨⟨expr⟩⟩) v :=
          (eval_substGraph_iff hbefore hcanon hg' fg m p expr v).mp hev
        have hinv : isInvoke (cg⟨⟨cnid⟩⟩) = true := hvalid₁ (cg, cnid, cm, cp) (by simp)
        have hsuc' : (successorsOf (cg⟨⟨cnid⟩⟩)).head? = some cnid' := by
          split_ifs at hsuc with hcg
          · subst hcg
            rwa [hg', kind_replaceNode_ne cg after (ne_nid_of_isInvoke hbefore hcanon hinv)]
              at hsuc
          · exact hsuc
        refine ⟨((cg, cnid', cm', cp) :: tl₁, h), .ret hr' hev' hcm hsuc', ?_⟩
        simp [substStack_cons]
  | @unwind sg' cg' u exc cnid uw ct next exEdge m cm cm' p cp tail' h e hu hev hinv hcm =>
    rintro ⟨stk₁, h₁⟩ _ _ hsrc
    rw [Prod.ext_iff] at hsrc
    rcases hsrc with ⟨hstk, hh⟩
    dsimp only at hstk hh
    subst hh
    cases stk₁ with
    | nil => simp [substStack] at hstk
    | cons f₁ stk₁' =>
      cases stk₁' with
      | nil => simp [substStack] at hstk
      | cons f₂ tl₁ =>
        simp only [substStack_cons, List.cons.injEq] at hstk
        rcases hstk with ⟨hf₁, hf₂, rfl⟩
        rcases f₁ with ⟨fg, u₀, m₀, p₀⟩
        rcases f₂ with ⟨cg, cnid₀, cm₀, cp₀⟩
        simp only [Prod.ext_iff] at hf₁ hf₂
        rcases hf₁ with ⟨hfg', rfl, rfl, rfl⟩
        rcases hf₂ with ⟨hcg', rfl, rfl, rfl⟩
        subst hfg' hcg'
        have hu' : fg⟨⟨u⟩⟩ = .unwindNode exc := by
          rwa [← unwindNode_substGraph hbefore hcanon hg' fg u exc]
        have hev' : Eval fg m p (fg⟨⟨exc⟩⟩) e :=
          (eval_substGraph_iff hbefore hcanon hg' fg m p exc e).mp hev
        have hinv' : cg⟨⟨cnid⟩⟩ = .invokeWithExceptionNode uw ct next exEdge := by
          rwa [← invokeWithException_substGraph hbefore hcanon hg' cg cnid uw ct next exEdge]
        refine ⟨((cg, exEdge, cm', cp) :: tl₁, h), .unwind hu' hev' hinv' hcm, ?_⟩
        simp [substStack_cons]

private lemma canonicalizeIf_topStep_bwd_step {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode} {Inv : GlobalConfig → Prop}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_end : ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before)
    (hcond : ∀ cond tb fb m p stk hd, Inv ((g, nid, m, p) :: stk, hd) →
      before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = false →
      ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    {cfg₁ cfg₂' : GlobalConfig}
    (hinv₁ : Inv cfg₁)
    (hvalid₁ : ValidCallerTail cfg₁.1)
    (hs : TopStep (substProgram P g g') (substStack g g' cfg₁.1, cfg₁.2) cfg₂') :
    ∃ cfg₂ : GlobalConfig, TopStep P cfg₁ cfg₂ ∧
      cfg₂' = (substStack g g' cfg₂.1, cfg₂.2) :=
  canonicalizeIf_topStep_bwd_step_aux hbefore hcanon hg' h_end hcond hs hinv₁ hvalid₁ rfl

private lemma substStack_inj {g g' : IRGraph} {s₁ s₂ : List StackFrame}
    (hs₁ : ∀ f ∈ s₁, f.1 ≠ g') (hs₂ : ∀ f ∈ s₂, f.1 ≠ g')
    (heq : substStack g g' s₁ = substStack g g' s₂) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons _ _ => simp [substStack] at heq
  | cons f₁ tl₁ ih =>
    cases s₂ with
    | nil => simp [substStack] at heq
    | cons f₂ tl₂ =>
      simp only [substStack_cons, List.cons.injEq] at heq
      rcases heq with ⟨hf, htl⟩
      rcases f₁ with ⟨g₁, r₁⟩
      rcases f₂ with ⟨g₂, r₂⟩
      simp only [Prod.ext_iff] at hf
      rcases hf with ⟨hg12, hr12⟩
      have hg_eq : g₁ = g₂ := by
        split_ifs at hg12 with h1 h2
        · exact h1.trans h2.symm
        · exact (hs₂ ⟨g₂, r₂⟩ (by simp) hg12.symm).elim
        · exact (hs₁ ⟨g₁, r₁⟩ (by simp) hg12).elim
        · exact hg12
      have hr_eq : r₁ = r₂ := by
        rcases r₁ with ⟨a₁, b₁, c₁⟩
        rcases r₂ with ⟨a₂, b₂, c₂⟩
        rcases hr12 with ⟨rfl, rfl, rfl⟩
        rfl
      congr 1
      · exact Prod.ext hg_eq hr_eq
      · exact ih (fun f hf => hs₁ f (List.mem_cons_of_mem _ hf))
          (fun f hf => hs₂ f (List.mem_cons_of_mem _ hf)) htl

private lemma canonicalizeIf_top_not_end_inp {g : IRGraph} {nid : ID} {before after : IRNode}
    {Inv : GlobalConfig → Prop}
    (hcanon : CanonicalizeIf g before after)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m p stk hd, Inv ((g, nid, m, p) :: stk, hd))
    (hcond : ∀ cond tb fb m p stk hd, Inv ((g, nid, m, p) :: stk, hd) →
      before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = false →
      ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val) :
    ∀ e, isAbstractEndNode (g⟨⟨e⟩⟩) = true → e ∉ inputsOf before := by
  refine canonicalizeIf_not_end_inp_of_eval hcanon fun cond tb fb hif hnc => ?_
  obtain ⟨m, p, stk, hd, hinv⟩ := h_inv_ex cond tb fb hif hnc
  obtain ⟨val, hev⟩ := hcond cond tb fb m p stk hd hinv hif hnc
  exact ⟨m, p, val, hev⟩

/-- Strong bisimilarity (`SetRel.StrongBisim`) of interprocedural executions on `globalLTS` under
`CanonicalizeIf` along any step-closed invariant `Inv` where non-constant `sameSucc` conditions
evaluate at node `nid`. -/
theorem canonicalizeIf_global_strongBisim {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode} {Inv : GlobalConfig → Prop}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_inv_closed : ∀ cfg₁ cfg₂, Inv cfg₁ → TopStep P cfg₁ cfg₂ → Inv cfg₂)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m p stk hd, Inv ((g, nid, m, p) :: stk, hd))
    (hcond : ∀ cond tb fb m p stk hd, Inv ((g, nid, m, p) :: stk, hd) →
      before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = false →
      ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    (hP_no_g' : ∀ s, P s ≠ some g')
    {cfg : GlobalConfig} (hinv : Inv cfg) (hvalid : ValidCallerTail cfg.1)
    (hstk : ∀ f ∈ cfg.1, f.1 ≠ g') :
    SetRel.StrongBisim globalLTS
      (P, cfg) (substProgram P g g', (substStack g g' cfg.1, cfg.2)) := by
  have h_end := canonicalizeIf_top_not_end_inp (nid := nid) hcanon h_inv_ex hcond
  let P' := substProgram P g g'
  let R : SetRel (Program × GlobalConfig) (Program × GlobalConfig) :=
    {pair | ∃ c : GlobalConfig, Inv c ∧ ValidCallerTail c.1 ∧ (∀ f ∈ c.1, f.1 ≠ g') ∧
      ((pair.1 = (P, c) ∧ pair.2 = (P', (substStack g g' c.1, c.2))) ∨
       (pair.1 = (P', (substStack g g' c.1, c.2)) ∧ pair.2 = (P, c)))}
  refine ⟨R, ⟨{ symm := ?_ }, ?_⟩, cfg, hinv, hvalid, hstk, Or.inl ⟨rfl, rfl⟩ ⟩
  · rintro ⟨P₁, c₁⟩ ⟨P₂, c₂⟩ ⟨c, hc, hv, hs, hord⟩
    refine ⟨c, hc, hv, hs, ?_⟩
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · rintro ⟨P₁, c₁⟩ ⟨P₂, c₂⟩ ⟨c, hc, hv, hstkc, hord⟩ _ ⟨P₁', c₁'⟩ hstep
    rcases hstep with ⟨hPeq, htop⟩
    dsimp only at hPeq htop
    subst hPeq
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      have htop' := canonicalizeIf_topStep_fwd_step hbefore hcanon hg' h_end hv htop
      refine ⟨(P', (substStack g g' c₁'.1, c₁'.2)), ⟨rfl, htop'⟩, c₁',
        h_inv_closed _ _ hc htop, validCallerTail_preserved hv htop,
        stk_no_g'_preserved hP_no_g' hstkc htop, Or.inl ⟨rfl, rfl⟩ ⟩
    · simp only [Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      obtain ⟨cnext, hstep_orig, hceqn⟩ :=
        canonicalizeIf_topStep_bwd_step hbefore hcanon hg' h_end hcond hc hv htop
      refine ⟨(P₂, cnext), ⟨rfl, hstep_orig⟩, cnext,
        h_inv_closed _ _ hc hstep_orig, validCallerTail_preserved hv hstep_orig,
        stk_no_g'_preserved hP_no_g' hstkc hstep_orig, Or.inr ⟨Prod.ext rfl hceqn, rfl⟩ ⟩

/-- Multi-step interprocedural equivalence for `CanonicalizeIf`: along any step-closed invariant
`Inv` on which non-constant `sameSucc` conditions evaluate when reached at `nid`, replacing `g` by
`g'` in `P` and throughout the call stack preserves reachability under `TopStepStar` in both
directions (when `P`, `cfg₁.1`, and `cfg₂.1` do not already contain `g'`). -/
theorem canonicalizeIf_topStepStar_iff {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode} {Inv : GlobalConfig → Prop}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (h_inv_closed : ∀ cfg₁ cfg₂, Inv cfg₁ → TopStep P cfg₁ cfg₂ → Inv cfg₂)
    (h_inv_ex : ∀ cond tb fb, before = .ifNode cond tb fb →
      isConstantNode (g⟨⟨cond⟩⟩) = false → ∃ m p stk hd, Inv ((g, nid, m, p) :: stk, hd))
    (hcond : ∀ cond tb fb m p stk hd, Inv ((g, nid, m, p) :: stk, hd) →
      before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = false →
      ∃ val, Eval g m p (g⟨⟨cond⟩⟩) val)
    (hP_no_g' : ∀ s, P s ≠ some g')
    {cfg₁ : GlobalConfig}
    (hinv₁ : Inv cfg₁)
    (hvalid₁ : ValidCallerTail cfg₁.1)
    (hstk₁ : ∀ f ∈ cfg₁.1, f.1 ≠ g')
    {cfg₂ : GlobalConfig}
    (hstk₂ : ∀ f ∈ cfg₂.1, f.1 ≠ g') :
    TopStepStar P cfg₁ cfg₂ ↔
      TopStepStar (substProgram P g g')
        (substStack g g' cfg₁.1, cfg₁.2)
        (substStack g g' cfg₂.1, cfg₂.2) := by
  have h_end := canonicalizeIf_top_not_end_inp (nid := nid) hcanon h_inv_ex hcond
  constructor
  · exact canonicalizeIf_topStepStar_fwd hbefore hcanon hg' h_end hvalid₁
  · intro h
    suffices hsuff :
        ∀ c', TopStepStar (substProgram P g g')
            (substStack g g' cfg₁.1, cfg₁.2) c' →
          ∃ c, TopStepStar P cfg₁ c ∧ c' = (substStack g g' c.1, c.2) ∧
            Inv c ∧ ValidCallerTail c.1 ∧ (∀ f ∈ c.1, f.1 ≠ g') by
      obtain ⟨c, hPc, hc_eq, _, _, hstk_c⟩ := hsuff (substStack g g' cfg₂.1, cfg₂.2) h
      rw [Prod.ext_iff] at hc_eq
      rcases hc_eq with ⟨hstkeq, hheq⟩
      have hc1 : c.1 = cfg₂.1 := substStack_inj hstk_c hstk₂ hstkeq.symm
      have hce : c = cfg₂ := Prod.ext hc1 hheq.symm
      rwa [← hce]
    intro c' hc'
    induction hc' with
    | refl => exact ⟨cfg₁, .refl, rfl, hinv₁, hvalid₁, hstk₁⟩
    | tail _ hstep ih =>
      rcases ih with ⟨c_mid, hP_mid, hc_mid_eq, hinv_mid, hv_mid, hstk_mid⟩
      rw [hc_mid_eq] at hstep
      obtain ⟨c_next, hstep_next, hc_next_eq⟩ :=
        canonicalizeIf_topStep_bwd_step hbefore hcanon hg' h_end hcond hinv_mid hv_mid hstep
      exact ⟨c_next, hP_mid.tail hstep_next, hc_next_eq,
        h_inv_closed _ _ hinv_mid hstep_next,
        validCallerTail_preserved hv_mid hstep_next,
        stk_no_g'_preserved hP_no_g' hstk_mid hstep_next⟩

/-- Unconditional strong bisimilarity (`SetRel.StrongBisim`) of interprocedural executions on
`globalLTS` for constant-condition `CanonicalizeIf` rules (`constTrue` and `constFalse`). -/
theorem canonicalizeIf_const_global_strongBisim {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hconst : ∀ cond tb fb, before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = true)
    (hP_no_g' : ∀ s, P s ≠ some g')
    {cfg : GlobalConfig} (hvalid : ValidCallerTail cfg.1) (hstk : ∀ f ∈ cfg.1, f.1 ≠ g') :
    SetRel.StrongBisim globalLTS
      (P, cfg) (substProgram P g g', (substStack g g' cfg.1, cfg.2)) := by
  refine canonicalizeIf_global_strongBisim hbefore hcanon hg' (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) ?_ ?_ hP_no_g' trivial hvalid hstk
  · intro cond tb fb hif hnc
    have hct := hconst cond tb fb hif
    rw [hct] at hnc
    cases hnc
  · intro cond tb fb _ _ _ _ _ hif hnc
    have hct := hconst cond tb fb hif
    rw [hct] at hnc
    cases hnc

/-- Unconditional multi-step interprocedural equivalence for constant-condition `CanonicalizeIf`
rules (`constTrue` and `constFalse`). -/
theorem canonicalizeIf_const_topStepStar_iff {P : Program} {g g' : IRGraph} {nid : ID}
    {before after : IRNode}
    (hbefore : g⟨⟨nid⟩⟩ = before)
    (hcanon : CanonicalizeIf g before after)
    (hg' : g' = replaceNode nid after g)
    (hconst : ∀ cond tb fb, before = .ifNode cond tb fb → isConstantNode (g⟨⟨cond⟩⟩) = true)
    (hP_no_g' : ∀ s, P s ≠ some g')
    {cfg₁ : GlobalConfig}
    (hvalid₁ : ValidCallerTail cfg₁.1)
    (hstk₁ : ∀ f ∈ cfg₁.1, f.1 ≠ g')
    {cfg₂ : GlobalConfig}
    (hstk₂ : ∀ f ∈ cfg₂.1, f.1 ≠ g') :
    TopStepStar P cfg₁ cfg₂ ↔
      TopStepStar (substProgram P g g')
        (substStack g g' cfg₁.1, cfg₁.2)
        (substStack g g' cfg₂.1, cfg₂.2) := by
  refine canonicalizeIf_topStepStar_iff hbefore hcanon hg' (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) ?_ ?_ hP_no_g' trivial hvalid₁ hstk₁ hstk₂
  · intro cond tb fb hif hnc
    have hct := hconst cond tb fb hif
    rw [hct] at hnc
    cases hnc
  · intro cond tb fb _ _ _ _ _ hif hnc
    have hct := hconst cond tb fb hif
    rw [hct] at hnc
    cases hnc

end Papers.arxiv_2107_01815
