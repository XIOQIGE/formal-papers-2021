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

public import Papers.arxiv_2107_01815.Optimizations

/-!
# GraalVM IR Concrete Examples and Intended-Domain Witnesses

Constructs concrete, non-degenerate GraalVM IR programs from the paper and verifies non-vacuity and
sharpness of the operational semantics and optimization theorems:

- **Factorial IR graph (`factGraph`)**: faithfully encodes the running factorial example from
  Section 5 (`\labelfig{graph1}`, lines 123–194 of `inductive_semantics.tex`), proves `WfGraph
  factGraph`, and executes `LocalStepStar` to compute $n!$ on concrete integer inputs (e.g.
  $4! = 24$ and $0! = 1$).
- **Intended-domain optimization witnesses**: concrete, non-degenerate instantiations of
  `CanonicalizeConditional`, `CanonicalizeAdd`, `CanonicalizeIf` (Rules 1–3), `ValidCallerTail`,
  and interprocedural `TopStepStar` equivalence (including `InvokeNode` / `ReturnNode` and
  `InvokeWithExceptionNode` / `UnwindNode`).
- **Sharpness witness**: demonstrates that Rule 3 (`CanonicalizeIf.sameSucc`) requires the
  condition expression to evaluate in `g` — without condition evaluation, a stuck `IfNode`
  canonicalizes to a stepping `RefNode`.

## Main declarations

- `Papers.arxiv_2107_01815.factGraph`: GraalVM IR graph of `fact(int n)` (`\labelfig{graph1}`).
- `Papers.arxiv_2107_01815.factGraph_wf`: proof of `WfGraph factGraph`.
- `Papers.arxiv_2107_01815.factGraph_exec_4`, `factGraph_exec_0`: full local executions of
  `factGraph` yielding $4! = 24$ and $0! = 1$.
- `Papers.arxiv_2107_01815.example_canonicalizeConditional_sound`: concrete application of
  `canonicalizeConditional_sound`.
- `Papers.arxiv_2107_01815.example_canonicalizeAdd_sound`,
  `example_canonicalizeAdd_loopPhi_sound`: concrete applications of `canonicalizeAdd_sound`
  (including loop-$\phi$ expressions).
- `Papers.arxiv_2107_01815.example_canonicalizeIf_const_topStepStar`,
  `example_topStepStar_invoke_unwind`, `example_canonicalizeIf_sameSucc_localStepStar`,
  `example_canonicalizeIf_sameSucc_topStepStar`, `example_canonicalizeIf_loadField_reachable`:
  concrete interprocedural, reachable-state, and same-successor optimization witnesses.
- `Papers.arxiv_2107_01815.example_canonicalizeIf_sameSucc_unstuck_counterexample`: sharpness
  witness showing why `sameSucc` requires condition evaluation.

## Source correspondence

- `\labelfig{graph1}` (`fact(int n)`), Section 5 (`inductive_semantics.tex`), Section 6
  (`TopStepSemantics`), Section 8 (`\labelsect{optimization}`, `\labelfig{canonical_if_rules}`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01815

/-! ### 1. General small-graph well-formedness & $\phi$-helper infrastructure -/

private lemma wfStart_of_kind0 {g : IRGraph} {next : ID} (hk0 : g⟨⟨0⟩⟩ = .startNode next) :
    WfStart g := by
  rw [wfStart_def]
  refine ⟨mem_ids_iff_kind_ne.mpr (by rw [hk0]; simp), by rw [hk0]; rfl⟩

private lemma wfEnds_of_bounded {g : IRGraph} {N : Nat}
    (hb : ∀ n ∈ ids g, n < N)
    (he : ∀ n, n < N → n ∈ ids g → isAbstractEndNode (g⟨⟨n⟩⟩) = true →
      ∃ j < N, j ∈ ids g ∧ n ∈ inputs g j) : WfEnds g := by
  rw [wfEnds_def]
  intro n hn hend
  obtain ⟨j, _, hj, hnj⟩ := he n (hb n hn) hn hend
  exact Finset.card_pos.mpr ⟨j, mem_usages_iff.mpr ⟨hj, hnj⟩ ⟩

private lemma wfClosed_of_bounded {g : IRGraph} {N : Nat}
    (hb : ∀ n ∈ ids g, n < N)
    (hc : ∀ n : Fin N, g⟨⟨n.1⟩⟩ ≠ .noNode →
      (∀ x ∈ inputsOf (g⟨⟨n.1⟩⟩), g⟨⟨x⟩⟩ ≠ .noNode) ∧
      (∀ s ∈ successorsOf (g⟨⟨n.1⟩⟩), g⟨⟨s⟩⟩ ≠ .noNode)) : WfClosed g := by
  rw [wfClosed_def]
  intro n hn
  have hne : g⟨⟨n⟩⟩ ≠ .noNode := mem_ids_iff_kind_ne.mp hn
  obtain ⟨hi, hs⟩ := hc ⟨n, hb n hn⟩ hne
  refine ⟨?_, ?_, hne⟩
  · intro x hx
    exact mem_ids_iff_kind_ne.mpr (hi x (mem_inputs_iff.mp hx))
  · intro s hsx
    exact mem_ids_iff_kind_ne.mpr (hs s (mem_succ_iff.mp hsx))

private lemma wfPhis_of_bounded {g : IRGraph} {N : Nat}
    (hb : ∀ n ∈ ids g, n < N)
    (hp : ∀ n : Fin N, g⟨⟨n.1⟩⟩ ≠ .noNode → isPhiNode (g⟨⟨n.1⟩⟩) = true →
      (irValues (g⟨⟨n.1⟩⟩)).length = (irEnds (kind g (irMerge (kind g n.1)))).length) :
    WfPhis g := by
  rw [wfPhis_def]
  intro n hn
  exact hp ⟨n, hb n hn⟩ (mem_ids_iff_kind_ne.mp hn)

private lemma mem_keys_dedupKeys_subset {α : Type*} {β : α → Type*} [DecidableEq α]
    {a : α} {l : List (Sigma β)} (h : a ∈ (List.dedupKeys l).keys) : a ∈ l.keys := by
  induction l with
  | nil => simp [List.dedupKeys] at h
  | cons x xs ih =>
    rw [List.dedupKeys.eq_def] at h
    rw [List.foldr_cons, List.mem_keys_kinsert] at h
    rcases h with rfl | h'
    · exact List.mem_keys.mpr ⟨x.2, by simp⟩
    · rw [← List.dedupKeys.eq_def] at h'
      obtain ⟨v, hv⟩ := List.mem_keys.mp (ih h')
      exact List.mem_keys.mpr ⟨v, List.mem_cons_of_mem x hv⟩

private lemma mem_ids_ofList_lt {xs : List (ID × IRNode)} {N : Nat}
    (hxs : ∀ p ∈ xs, p.1 < N) {n : ID} (hn : n ∈ ids (ofList xs)) : n < N := by
  obtain ⟨hk, _⟩ := mem_ids_iff.mp hn
  have hmem :
      n ∈ (xs.map fun p : ID × IRNode =>
        (⟨p.1, p.2⟩ : Sigma fun _ : ID => IRNode)).toAList.toFinmap :=
    Finmap.mem_keys.mp hk
  rw [Finmap.mem_toFinmap, AList.mem_keys] at hmem
  have hkeys : n ∈ (List.map (fun p : ID × IRNode =>
      (⟨p.1, p.2⟩ : Sigma fun _ : ID => IRNode)) xs).keys :=
    mem_keys_dedupKeys_subset hmem
  rw [List.mem_keys] at hkeys
  obtain ⟨v, hv⟩ := hkeys
  rw [List.mem_map] at hv
  obtain ⟨kv, hkv, heq⟩ := hv
  have hfst : kv.1 = n := congrArg Sigma.fst heq
  rw [← hfst]
  exact hxs kv hkv

private lemma wfPhis_of_no_phi {g : IRGraph} {N : Nat}
    (hb : ∀ n ∈ ids g, n < N)
    (hp : ∀ n : Fin N, isPhiNode (g⟨⟨n.1⟩⟩) = false) : WfPhis g :=
  wfPhis_of_bounded hb fun n _ hphi => by rw [hp n] at hphi; cases hphi

private lemma wfEnds_of_no_end {g : IRGraph} {N : Nat}
    (hb : ∀ n ∈ ids g, n < N)
    (he : ∀ n : Fin N, isAbstractEndNode (g⟨⟨n.1⟩⟩) = false) : WfEnds g :=
  wfEnds_of_bounded hb fun n hn _ hend => by rw [he ⟨n, hn⟩] at hend; cases hend

private lemma anyUsage_singleton {g : IRGraph} {nid u : ID} (hu : usages g nid = {u}) :
    anyUsage g nid = some u := by
  rw [anyUsage_def, hu]
  simp

private lemma finset_two_eq_sort (a b : Nat) (hab : a < b) :
    ({a, b} : Finset Nat).sort (· ≤ ·) = [a, b] := by
  have hsub :
      ∀ l : List Nat, l.SortedLT → (∀ x, x ∈ l ↔ x = a ∨ x = b) → l = [a, b] := by
    intro l hsort hl
    have ha : a ∈ l := (hl a).mpr (Or.inl rfl)
    have hb : b ∈ l := (hl b).mpr (Or.inr rfl)
    cases l with
    | nil => cases ha
    | cons x l₁ =>
      have hp1 := List.pairwise_cons.mp hsort.pairwise
      have hx : x = a := by
        rcases (hl x).mp (by simp) with rfl | hxb
        · rfl
        · have hxa : x < a := hp1.1 a (by
            rcases List.mem_cons.mp ha with hax | ha'
            · omega
            · exact ha')
          omega
      cases l₁ with
      | nil =>
        have hbx : b = x := by
          rcases List.mem_singleton.mp hb with hbe
          exact hbe
        omega
      | cons y l₂ =>
        have hp2 := List.pairwise_cons.mp hp1.2
        have hxy : x < y := hp1.1 y (by simp)
        have hy : y = b := by
          rcases (hl y).mp (by simp) with hya | rfl
          · omega
          · rfl
        cases l₂ with
        | nil => simp [hx, hy]
        | cons z zs =>
          have h1 : x < z := hp1.1 z (by simp)
          have h2 : y < z := hp2.1 z (by simp)
          have hz : z = a ∨ z = b := (hl z).mp (by simp)
          omega
  refine hsub _ (Finset.sortedLT_sort ({a, b} : Finset Nat)) ?_
  intro x
  simp [Finset.mem_sort]

/-! ### 2. Factorial IR graph (`\labelfig{graph1}`) and execution -/

/-- GraalVM IR graph encoding the iterative integer factorial method `fact(int n)`:
- Node `0`: `StartNode 5`
- Node `1`: `ParameterNode 0` (`n`)
- Node `2`: `ConstantNode 1` (loop-test threshold `1 < n`)
- Node `3`: `ConstantNode 1` (initial `result = 1`)
- Node `5`: `EndNode` (loop entry)
- Node `6`: `LoopBeginNode [5, 21] 9`
- Node `7`: `ValuePhiNode 7 [1, 20] 6` (`n`)
- Node `8`: `ValuePhiNode 8 [3, 18] 6` (`result`)
- Node `9`: `IfNode 11 12 14` (guard `1 < n`, i.e. `n > 1`)
- Node `11`: `IntegerLessThanNode 2 7`
- Node `12`: `BeginNode 21` (loop body)
- Node `14`: `LoopExitNode 6 16`
- Node `15`: `ProxyNode 8 14` (`result` after loop exit)
- Node `16`: `ReturnNode (some 15)`
- Node `18`: `MulNode 8 7` (`result * n`)
- Node `19`: `ConstantNode (-1)`
- Node `20`: `AddNode 7 19` (`n - 1`)
- Node `21`: `LoopEndNode 6`. -/
def factGraph : IRGraph :=
  ofList
    [ (0, .startNode 5)
    , (1, .parameterNode 0)
    , (2, .constantNode (.intVal32 1#32))
    , (3, .constantNode (.intVal32 1#32))
    , (5, .endNode)
    , (6, .loopBeginNode [5, 21] 9)
    , (7, .valuePhiNode 7 [1, 20] 6)
    , (8, .valuePhiNode 8 [3, 18] 6)
    , (9, .ifNode 11 12 14)
    , (11, .integerLessThanNode 2 7)
    , (12, .beginNode 21)
    , (14, .loopExitNode 6 16)
    , (15, .proxyNode 8 14)
    , (16, .returnNode (.some 15))
    , (18, .mulNode 8 7)
    , (19, .constantNode (.intVal32 (-1#32)))
    , (20, .addNode 7 19)
    , (21, .loopEndNode 6) ]

private lemma factGraph_bound {n : ID} (hn : n ∈ ids factGraph) : n < 22 := by
  refine mem_ids_ofList_lt (xs := [
    (0, .startNode 5), (1, .parameterNode 0), (2, .constantNode (.intVal32 1#32)),
    (3, .constantNode (.intVal32 1#32)), (5, .endNode), (6, .loopBeginNode [5, 21] 9),
    (7, .valuePhiNode 7 [1, 20] 6), (8, .valuePhiNode 8 [3, 18] 6),
    (9, .ifNode 11 12 14), (11, .integerLessThanNode 2 7), (12, .beginNode 21),
    (14, .loopExitNode 6 16), (15, .proxyNode 8 14), (16, .returnNode (.some 15)),
    (18, .mulNode 8 7), (19, .constantNode (.intVal32 (-1#32))),
    (20, .addNode 7 19), (21, .loopEndNode 6) ]) ?_ hn
  decide

private theorem factGraph_closed : WfClosed factGraph :=
  wfClosed_of_bounded (fun _ => factGraph_bound) (by decide)

private theorem factGraph_start : WfStart factGraph :=
  wfStart_of_kind0 (by decide : factGraph⟨⟨0⟩⟩ = .startNode 5)

private theorem factGraph_phis : WfPhis factGraph :=
  wfPhis_of_bounded (fun _ => factGraph_bound) (by decide)

private lemma factGraph_end_case {n : ID} (hn : n < 22)
    (hend : isAbstractEndNode (factGraph⟨⟨n⟩⟩) = true) :
    n = 5 ∨ n = 21 := by
  have hfin : ∀ k : Fin 22, isAbstractEndNode (factGraph⟨⟨k.1⟩⟩) = true →
      k.1 = 5 ∨ k.1 = 21 := by decide
  exact hfin ⟨n, hn⟩ hend

private theorem factGraph_ends : WfEnds factGraph := by
  refine wfEnds_of_bounded (fun _ => factGraph_bound) fun n hn hmem hend => ?_
  rcases factGraph_end_case hn hend with rfl | rfl
  · exact ⟨6, by decide, mem_ids_iff_kind_ne.mpr (by decide), by decide⟩
  · exact ⟨6, by decide, mem_ids_iff_kind_ne.mpr (by decide), by decide⟩

/-- The factorial IR graph satisfies the full well-formedness invariant `WfGraph factGraph`. -/
theorem factGraph_wf : WfGraph factGraph :=
  ⟨factGraph_start, factGraph_closed, factGraph_phis, factGraph_ends⟩

private lemma factGraph_phiList6 : phiList factGraph 6 = [7, 8] := by
  have hfin : ∀ k : Fin 22,
      (isPhiNode (factGraph⟨⟨k.1⟩⟩) && (irMerge (factGraph⟨⟨k.1⟩⟩ ) == 6)) = true →
      k.1 = 7 ∨ k.1 = 8 := by decide
  have hset :
      ((ids factGraph).filter fun n =>
          isPhiNode (factGraph⟨⟨n⟩⟩) && (irMerge (factGraph⟨⟨n⟩⟩ ) == 6)) = {7, 8} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hcond⟩
      exact hfin ⟨n, factGraph_bound hn⟩ hcond
    · rintro (rfl | rfl)
      · exact ⟨mem_ids_iff_kind_ne.mpr (by decide), by decide⟩
      · exact ⟨mem_ids_iff_kind_ne.mpr (by decide), by decide⟩
  rw [phiList_def, hset]
  exact finset_two_eq_sort 7 8 (by decide)

private lemma factGraph_anyUsage_5 : anyUsage factGraph 5 = some 6 := by
  have hfin : ∀ k : Fin 22, 5 ∈ inputs factGraph k.1 → k.1 = 6 := by decide
  refine anyUsage_singleton ?_
  ext j
  simp only [mem_usages_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, h5⟩
    exact hfin ⟨j, factGraph_bound hj⟩ h5
  · rintro rfl
    exact ⟨mem_ids_iff_kind_ne.mpr (by decide), by decide⟩

private lemma factGraph_anyUsage_21 : anyUsage factGraph 21 = some 6 := by
  have hfin : ∀ k : Fin 22, 21 ∈ inputs factGraph k.1 → k.1 = 6 := by decide
  refine anyUsage_singleton ?_
  ext j
  simp only [mem_usages_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, h21⟩
    exact hfin ⟨j, factGraph_bound hj⟩ h21
  · rintro rfl
    exact ⟨mem_ids_iff_kind_ne.mpr (by decide), by decide⟩

private lemma factGraph_phiInputs0 :
    phiInputs? factGraph 0 (phiList factGraph 6) = some [1, 3] := by
  rw [factGraph_phiList6]
  decide

private lemma factGraph_phiInputs1 :
    phiInputs? factGraph 1 (phiList factGraph 6) = some [20, 18] := by
  rw [factGraph_phiList6]
  decide

private lemma factGraph_kind_eval_lt {n : BitVec 32} (h1 : (1#32 : BitVec 32).slt n = true)
    (m : MapState) (hn : m 7 = .intVal32 n) (p : Params) :
    Eval factGraph m p (factGraph⟨⟨11⟩⟩) (.intVal32 1#32) := by
  have hk11 : factGraph⟨⟨11⟩⟩ = .integerLessThanNode 2 7 := by decide
  have hk2 : factGraph⟨⟨2⟩⟩ = .constantNode (.intVal32 1#32) := by decide
  have hk7 : factGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by decide
  have ev2 : Eval factGraph m p (factGraph⟨⟨2⟩⟩) (.intVal32 1#32) := by
    rw [hk2]; exact .const _
  have ev7 : Eval factGraph m p (factGraph⟨⟨7⟩⟩) (.intVal32 n) := by
    rw [hk7, ← hn]; exact .phi 7 [1, 20] 6
  rw [hk11]
  refine .ilt ev2 ev7 ?_
  simp [h1]

private lemma factGraph_kind_eval_ge {n : BitVec 32} (h1 : (1#32 : BitVec 32).slt n = false)
    (m : MapState) (hn : m 7 = .intVal32 n) (p : Params) :
    Eval factGraph m p (factGraph⟨⟨11⟩⟩) (.intVal32 0#32) := by
  have hk11 : factGraph⟨⟨11⟩⟩ = .integerLessThanNode 2 7 := by decide
  have hk2 : factGraph⟨⟨2⟩⟩ = .constantNode (.intVal32 1#32) := by decide
  have hk7 : factGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by decide
  have ev2 : Eval factGraph m p (factGraph⟨⟨2⟩⟩) (.intVal32 1#32) := by
    rw [hk2]; exact .const _
  have ev7 : Eval factGraph m p (factGraph⟨⟨7⟩⟩) (.intVal32 n) := by
    rw [hk7, ← hn]; exact .phi 7 [1, 20] 6
  rw [hk11]
  refine .ilt ev2 ev7 ?_
  simp [h1]

private lemma factGraph_setPhis_7 (m : MapState) (v₁ v₂ : Value) :
    setPhis factGraph (phiList factGraph 6) [v₁, v₂] m 7 = v₁ := by
  have hk7 : factGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by decide
  rw [factGraph_phiList6, setPhis_cons, phiKey_def, hk7, irNid?_valuePhiNode]
  simp [Function.update]

private lemma factGraph_setPhis_8 (m : MapState) (v₁ v₂ : Value) :
    setPhis factGraph (phiList factGraph 6) [v₁, v₂] m 8 = v₂ := by
  have hk7 : factGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by decide
  have hk8 : factGraph⟨⟨8⟩⟩ = .valuePhiNode 8 [3, 18] 6 := by decide
  rw [factGraph_phiList6, setPhis_cons, setPhis_cons, phiKey_def, phiKey_def, hk7, hk8]
  simp [Function.update]

private lemma factGraph_end5_step (n : BitVec 32) (m : MapState) (h : DynamicHeap) :
    ∃ m₁, LocalStep factGraph [.intVal32 n] (5, m, h) (6, m₁, h) ∧
      m₁ 7 = .intVal32 n ∧ m₁ 8 = .intVal32 1#32 := by
  have hend : isAbstractEndNode (factGraph⟨⟨5⟩⟩) = true := by decide
  have hu := factGraph_anyUsage_5
  have hmrg : isAbstractMergeNode (factGraph⟨⟨6⟩⟩) = true := by decide
  have hidx : (inputsOf (factGraph⟨⟨6⟩⟩)).idxOf? 5 = some 0 := by decide
  have hinps := factGraph_phiInputs0
  have hphis := factGraph_phiList6
  have hlen : (phiList factGraph 6).length = [Value.intVal32 n, .intVal32 1#32].length := by
    rw [hphis]; rfl
  have hk1 : factGraph⟨⟨1⟩⟩ = .parameterNode 0 := by decide
  have hk3 : factGraph⟨⟨3⟩⟩ = .constantNode (.intVal32 1#32) := by decide
  have ev1 : Eval factGraph m [.intVal32 n] (factGraph⟨⟨1⟩⟩) (.intVal32 n) := by
    rw [hk1]
    exact .param (p := [Value.intVal32 n]) (i := 0) Nat.zero_lt_one
  have ev3 : Eval factGraph m [.intVal32 n] (factGraph⟨⟨3⟩⟩) (.intVal32 1#32) := by
    rw [hk3]; exact .const _
  have hevall : EvalAll factGraph m [.intVal32 n] [1, 3]
      [.intVal32 n, .intVal32 1#32] :=
    .cons ev1 (.cons ev3 .nil)
  let m₁ := setPhis factGraph (phiList factGraph 6) [.intVal32 n, .intVal32 1#32] m
  exact ⟨m₁, .endNode hend hu hmrg hidx hinps hevall hlen rfl,
    factGraph_setPhis_7 m _ _, factGraph_setPhis_8 m _ _⟩

private lemma factGraph_loopEnd21_step {n r : BitVec 32} (m : MapState)
    (hn : m 7 = .intVal32 n) (hr : m 8 = .intVal32 r) (p : Params) (h : DynamicHeap) :
    ∃ m₁, LocalStep factGraph p (21, m, h) (6, m₁, h) ∧
      m₁ 7 = .intVal32 (n + (-1#32)) ∧ m₁ 8 = .intVal32 (r * n) := by
  have hend : isAbstractEndNode (factGraph⟨⟨21⟩⟩) = true := by decide
  have hu := factGraph_anyUsage_21
  have hmrg : isAbstractMergeNode (factGraph⟨⟨6⟩⟩) = true := by decide
  have hidx : (inputsOf (factGraph⟨⟨6⟩⟩)).idxOf? 21 = some 1 := by decide
  have hinps := factGraph_phiInputs1
  have hphis := factGraph_phiList6
  have hlen : (phiList factGraph 6).length =
      [Value.intVal32 (n + (-1#32)), .intVal32 (r * n)].length := by
    rw [hphis]; rfl
  have hk7 : factGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by decide
  have hk8 : factGraph⟨⟨8⟩⟩ = .valuePhiNode 8 [3, 18] 6 := by decide
  have hk18 : factGraph⟨⟨18⟩⟩ = .mulNode 8 7 := by decide
  have hk19 : factGraph⟨⟨19⟩⟩ = .constantNode (.intVal32 (-1#32)) := by decide
  have hk20 : factGraph⟨⟨20⟩⟩ = .addNode 7 19 := by decide
  have ev7 : Eval factGraph m p (factGraph⟨⟨7⟩⟩) (.intVal32 n) := by
    rw [hk7, ← hn]; exact .phi 7 [1, 20] 6
  have ev8 : Eval factGraph m p (factGraph⟨⟨8⟩⟩) (.intVal32 r) := by
    rw [hk8, ← hr]; exact .phi 8 [3, 18] 6
  have ev19 : Eval factGraph m p (factGraph⟨⟨19⟩⟩) (.intVal32 (-1#32)) := by
    rw [hk19]; exact .const _
  have ev20 : Eval factGraph m p (factGraph⟨⟨20⟩⟩) (.intVal32 (n + (-1#32))) := by
    rw [hk20]; exact .add ev7 ev19 rfl
  have ev18 : Eval factGraph m p (factGraph⟨⟨18⟩⟩) (.intVal32 (r * n)) := by
    rw [hk18]; exact .mul ev8 ev7 rfl
  have hevall : EvalAll factGraph m p [20, 18]
      [.intVal32 (n + (-1#32)), .intVal32 (r * n)] :=
    .cons ev20 (.cons ev18 .nil)
  let m₁ := setPhis factGraph (phiList factGraph 6)
    [.intVal32 (n + (-1#32)), .intVal32 (r * n)] m
  exact ⟨m₁, .endNode hend hu hmrg hidx hinps hevall hlen rfl,
    factGraph_setPhis_7 m _ _, factGraph_setPhis_8 m _ _⟩

private lemma factGraph_iter_step {n r : BitVec 32} (hlt : (1#32 : BitVec 32).slt n = true)
    (m : MapState) (hn : m 7 = .intVal32 n) (hr : m 8 = .intVal32 r) (p : Params)
    (h : DynamicHeap) :
    ∃ m₁, LocalStepStar factGraph p (6, m, h) (6, m₁, h) ∧
      m₁ 7 = .intVal32 (n + (-1#32)) ∧ m₁ 8 = .intVal32 (r * n) := by
  have hk9 : factGraph⟨⟨9⟩⟩ = .ifNode 11 12 14 := by decide
  have hs6 : LocalStep factGraph p (6, m, h) (9, m, h) :=
    .seq (by decide) (by decide)
  have hs9 : LocalStep factGraph p (9, m, h) (12, m, h) := by
    refine .branch hk9 (factGraph_kind_eval_lt hlt m hn p) ?_
    simp
  have hs12 : LocalStep factGraph p (12, m, h) (21, m, h) :=
    .seq (by decide) (by decide)
  obtain ⟨m₁, hs21, hn₁, hr₁⟩ := factGraph_loopEnd21_step m hn hr p h
  refine ⟨m₁, ?_, hn₁, hr₁⟩
  exact (((Relation.ReflTransGen.single hs6).tail hs9).tail hs12).tail hs21

private lemma factGraph_exit_step {n : BitVec 32} (hle : (1#32 : BitVec 32).slt n = false)
    (m : MapState) (hn : m 7 = .intVal32 n) (p : Params) (h : DynamicHeap) :
    LocalStepStar factGraph p (6, m, h) (16, m, h) := by
  have hk9 : factGraph⟨⟨9⟩⟩ = .ifNode 11 12 14 := by decide
  have hs6 : LocalStep factGraph p (6, m, h) (9, m, h) :=
    .seq (by decide) (by decide)
  have hs9 : LocalStep factGraph p (9, m, h) (14, m, h) := by
    refine .branch hk9 (factGraph_kind_eval_ge hle m hn p) ?_
    simp
  have hs14 : LocalStep factGraph p (14, m, h) (16, m, h) :=
    .seq (by decide) (by decide)
  exact ((Relation.ReflTransGen.single hs6).tail hs9).tail hs14

/-- Executing `factGraph` on parameter `4` terminates at `ReturnNode 16` with proxy value `24`. -/
theorem factGraph_exec_4 (h : DynamicHeap) :
    ∃ mRet, LocalStepStar factGraph [.intVal32 4#32] (0, emptyMapState, h) (16, mRet, h) ∧
      Eval factGraph mRet [.intVal32 4#32] (factGraph⟨⟨15⟩⟩) (.intVal32 24#32) := by
  have hs0 : LocalStep factGraph [.intVal32 4#32] (0, emptyMapState, h) (5, emptyMapState, h) :=
    .seq (by decide) (by decide)
  obtain ⟨m₁, hs5, hn₁, hr₁⟩ := factGraph_end5_step 4#32 emptyMapState h
  obtain ⟨m₂, hit4, hn₂, hr₂⟩ := factGraph_iter_step (by decide) m₁ hn₁ hr₁ [.intVal32 4#32] h
  obtain ⟨m₃, hit3, hn₃, hr₃⟩ := factGraph_iter_step (by decide) m₂ hn₂ hr₂ [.intVal32 4#32] h
  obtain ⟨m₄, hit2, hn₄, hr₄⟩ := factGraph_iter_step (by decide) m₃ hn₃ hr₃ [.intVal32 4#32] h
  have hexit := factGraph_exit_step (by decide) m₄ hn₄ [.intVal32 4#32] h
  have hk15 : factGraph⟨⟨15⟩⟩ = .proxyNode 8 14 := by decide
  have hk8 : factGraph⟨⟨8⟩⟩ = .valuePhiNode 8 [3, 18] 6 := by decide
  have hr4v : m₄ 8 = .intVal32 24#32 := hr₄
  refine ⟨m₄, (((Relation.ReflTransGen.single hs0).tail hs5).trans hit4).trans
    ((hit3.trans hit2).trans hexit), ?_⟩
  rw [hk15]
  refine .proxy ?_
  rw [hk8, ← hr4v]
  exact .phi 8 [3, 18] 6

/-- Executing `factGraph` on parameter `0` bypasses the loop and returns `1`. -/
theorem factGraph_exec_0 (h : DynamicHeap) :
    ∃ mRet, LocalStepStar factGraph [.intVal32 0#32] (0, emptyMapState, h) (16, mRet, h) ∧
      Eval factGraph mRet [.intVal32 0#32] (factGraph⟨⟨15⟩⟩) (.intVal32 1#32) := by
  have hs0 : LocalStep factGraph [.intVal32 0#32] (0, emptyMapState, h) (5, emptyMapState, h) :=
    .seq (by decide) (by decide)
  obtain ⟨m₁, hs5, hn₁, hr₁⟩ := factGraph_end5_step 0#32 emptyMapState h
  have hexit := factGraph_exit_step (by decide) m₁ hn₁ [.intVal32 0#32] h
  have hk15 : factGraph⟨⟨15⟩⟩ = .proxyNode 8 14 := by decide
  have hk8 : factGraph⟨⟨8⟩⟩ = .valuePhiNode 8 [3, 18] 6 := by decide
  refine ⟨m₁, ((Relation.ReflTransGen.single hs0).tail hs5).trans hexit, ?_⟩
  rw [hk15]
  refine .proxy ?_
  rw [hk8, ← hr₁]
  exact .phi 8 [3, 18] 6

/-! ### 3. Concrete optimization witnesses and sharpness counterexample -/

/-- Example graph demonstrating `(true ? p(0) : p(1))` canonicalization to `p(0)`. -/
def condOptGraph : IRGraph :=
  ofList
    [ (0, .startNode 5)
    , (1, .constantNode (.intVal32 1#32))
    , (2, .parameterNode 0)
    , (3, .parameterNode 1)
    , (4, .conditionalNode 1 2 3)
    , (5, .returnNode (.some 4)) ]

private lemma condOptGraph_bound {n : ID} (hn : n ∈ ids condOptGraph) : n < 6 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 5), (1, .constantNode (.intVal32 1#32)), (2, .parameterNode 0),
    (3, .parameterNode 1), (4, .conditionalNode 1 2 3), (5, .returnNode (.some 4)) ])
    (by decide) hn

private theorem condOptGraph_closed : WfClosed condOptGraph :=
  wfClosed_of_bounded (fun _ => condOptGraph_bound) (by decide)

private lemma condOptGraph_acyclic4 : DataFlowAcyclicAt condOptGraph 4 := by
  intro x hx hr
  have hk4 : condOptGraph⟨⟨4⟩⟩ = .conditionalNode 1 2 3 := by decide
  rw [hk4, dataFlowInputsOf_conditionalNode] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> cases hr with
  | step hw _ =>
    first
    | (have hk : condOptGraph⟨⟨1⟩⟩ = .constantNode (.intVal32 1#32) := by decide;
       rw [hk, dataFlowInputsOf_constantNode] at hw; cases hw)
    | (have hk : condOptGraph⟨⟨2⟩⟩ = .parameterNode 0 := by decide;
       rw [hk, dataFlowInputsOf_parameterNode] at hw; cases hw)
    | (have hk : condOptGraph⟨⟨3⟩⟩ = .parameterNode 1 := by decide;
       rw [hk, dataFlowInputsOf_parameterNode] at hw; cases hw)

/-- Concrete non-vacuous application of `canonicalizeConditional_sound` on `condOptGraph`. -/
theorem example_canonicalizeConditional_sound (m : MapState) (p : Params) (v : Value) :
    Eval condOptGraph m p (condOptGraph⟨⟨4⟩⟩) v ↔
      Eval (replaceNode 4 (.proxyNode 2 1) condOptGraph) m p
        ((replaceNode 4 (.proxyNode 2 1) condOptGraph)⟨⟨4⟩⟩) v := by
  have hbefore : condOptGraph⟨⟨4⟩⟩ = .conditionalNode 1 2 3 := by decide
  have hk1 : condOptGraph⟨⟨1⟩⟩ = .constantNode (.intVal32 1#32) := by decide
  have hcanon : CanonicalizeConditional condOptGraph (.conditionalNode 1 2 3) (.proxyNode 2 1) :=
    .constTrue hk1 rfl
  refine canonicalizeConditional_sound condOptGraph_closed condOptGraph_acyclic4 hbefore hcanon
    ?_ (mem_ids_iff_kind_ne.mpr (by decide)) v
  intro c t f heq
  cases heq
  exact ⟨.intVal32 1#32, hk1 ▸ .const _⟩

/-- Example graph demonstrating `AddNode` zero-identity canonicalization `0 + p(0) → p(0)`. -/
def addOptGraph : IRGraph :=
  ofList
    [ (0, .startNode 4)
    , (1, .constantNode (.intVal32 0#32))
    , (2, .parameterNode 0)
    , (3, .addNode 1 2)
    , (4, .returnNode (.some 3)) ]

private lemma addOptGraph_bound {n : ID} (hn : n ∈ ids addOptGraph) : n < 5 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 4), (1, .constantNode (.intVal32 0#32)), (2, .parameterNode 0),
    (3, .addNode 1 2), (4, .returnNode (.some 3)) ]) (by decide) hn

private theorem addOptGraph_closed : WfClosed addOptGraph :=
  wfClosed_of_bounded (fun _ => addOptGraph_bound) (by decide)

private lemma addOptGraph_acyclic3 : DataFlowAcyclicAt addOptGraph 3 := by
  intro x hx hr
  have hk3 : addOptGraph⟨⟨3⟩⟩ = .addNode 1 2 := by decide
  rw [hk3, dataFlowInputsOf_addNode] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> cases hr with
  | step hw _ =>
    first
    | (have hk : addOptGraph⟨⟨1⟩⟩ = .constantNode (.intVal32 0#32) := by decide;
       rw [hk, dataFlowInputsOf_constantNode] at hw; cases hw)
    | (have hk : addOptGraph⟨⟨2⟩⟩ = .parameterNode 0 := by decide;
       rw [hk, dataFlowInputsOf_parameterNode] at hw; cases hw)

/-- Concrete non-vacuous application of `canonicalizeAdd_sound` on `addOptGraph` with a 32-bit
integer parameter. -/
theorem example_canonicalizeAdd_sound (m : MapState) (n : BitVec 32) (v : Value) :
    Eval addOptGraph m [.intVal32 n] (addOptGraph⟨⟨3⟩⟩) v ↔
      Eval (replaceNode 3 (.proxyNode 2 1) addOptGraph) m [.intVal32 n]
        ((replaceNode 3 (.proxyNode 2 1) addOptGraph)⟨⟨3⟩⟩) v := by
  have hbefore : addOptGraph⟨⟨3⟩⟩ = .addNode 1 2 := by decide
  have hk1 : addOptGraph⟨⟨1⟩⟩ = .constantNode (.intVal32 0#32) := by decide
  have hk2 : addOptGraph⟨⟨2⟩⟩ = .parameterNode 0 := by decide
  have hcanon : CanonicalizeAdd addOptGraph (.addNode 1 2) (.proxyNode 2 1) :=
    .zeroLeft hk1
  refine canonicalizeAdd_sound addOptGraph_closed addOptGraph_acyclic3 hbefore hcanon ?_
    (mem_ids_iff_kind_ne.mpr (by decide)) v
  intro x y heq
  cases heq
  refine ⟨?_, ?_⟩
  · intro _; exact ⟨0#32, hk1 ▸ .const _⟩
  · intro _
    exact ⟨n, by rw [hk2]; exact .param (p := [Value.intVal32 n]) (i := 0) Nat.zero_lt_one⟩

/-- Loop graph derived from `factGraph` by setting node `19` to constant `0#32`, creating a
`ValuePhiNode 7 ↔ AddNode 20` syntactic loop cycle whose pure data-flow DAG remains acyclic at
node `20`. -/
def loopAddGraph : IRGraph :=
  replaceNode 19 (.constantNode (.intVal32 0#32)) factGraph

private lemma loopAddGraph_closed : WfClosed loopAddGraph := by
  rw [wfClosed_def]
  intro n hn
  have h19 : (19 : ID) ∈ ids loopAddGraph :=
    mem_ids_replaceNode_eq (by intro h; cases h)
  by_cases hn19 : n = 19
  · subst hn19
    have hk : loopAddGraph⟨⟨19⟩⟩ = .constantNode (.intVal32 0#32) := by
      rw [loopAddGraph, kind_replaceNode_eq]
    refine ⟨?_, ?_, by rw [hk]; intro h; cases h⟩
    · intro x hx; rw [mem_inputs_iff, hk, inputsOf_constantNode] at hx; cases hx
    · intro s hs
      rw [mem_succ_iff, hk] at hs
      cases hs
  · have hk : loopAddGraph⟨⟨n⟩⟩ = factGraph⟨⟨n⟩⟩ := by
      rw [loopAddGraph, kind_replaceNode_ne factGraph _ hn19]
    have hnf : n ∈ ids factGraph := (mem_ids_replaceNode_ne _ hn19).mp hn
    have hc := (wfClosed_def factGraph).mp factGraph_closed n hnf
    refine ⟨?_, ?_, by rw [hk]; exact hc.2.2⟩
    · intro x hx
      rw [mem_inputs_iff, hk, ← mem_inputs_iff] at hx
      have hxf := hc.1 hx
      by_cases hx19 : x = 19
      · exact hx19 ▸ h19
      · exact (mem_ids_replaceNode_ne _ hx19).mpr hxf
    · intro s hs
      rw [mem_succ_iff, hk, ← mem_succ_iff] at hs
      have hsf := hc.2.1 hs
      by_cases hs19 : s = 19
      · exact hs19 ▸ h19
      · exact (mem_ids_replaceNode_ne _ hs19).mpr hsf

private lemma loopAddGraph_acyclic20 : DataFlowAcyclicAt loopAddGraph 20 := by
  intro x hx hr
  have hk20 : loopAddGraph⟨⟨20⟩⟩ = .addNode 7 19 := by
    rw [loopAddGraph, kind_replaceNode_ne factGraph _ (by decide : (20 : ID) ≠ 19)]
    decide
  rw [hk20, dataFlowInputsOf_addNode] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> cases hr with
  | step hw _ =>
    first
    | (have hk7 : loopAddGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by
         rw [loopAddGraph, kind_replaceNode_ne factGraph _ (by decide : (7 : ID) ≠ 19)]
         decide
       rw [hk7, dataFlowInputsOf_valuePhiNode] at hw; cases hw)
    | (have hk19 : loopAddGraph⟨⟨19⟩⟩ = .constantNode (.intVal32 0#32) := by
         rw [loopAddGraph, kind_replaceNode_eq]
       rw [hk19, dataFlowInputsOf_constantNode] at hw; cases hw)

/-- Concrete loop-$\phi$ canonicalization witness on `loopAddGraph`: although `ValuePhiNode 7`
references `AddNode 20` on the loop back-edge, `DataFlowAcyclicAt loopAddGraph 20` holds and
`canonicalizeAdd_sound` validates rewriting `AddNode 7 19` to `ProxyNode 7 19`. -/
theorem example_canonicalizeAdd_loopPhi_sound (m : MapState) (k : BitVec 32)
    (hm7 : m 7 = .intVal32 k) (p : Params) (v : Value) :
    Eval loopAddGraph m p (loopAddGraph⟨⟨20⟩⟩) v ↔
      Eval (replaceNode 20 (.proxyNode 7 19) loopAddGraph) m p
        ((replaceNode 20 (.proxyNode 7 19) loopAddGraph)⟨⟨20⟩⟩) v := by
  have hk20 : loopAddGraph⟨⟨20⟩⟩ = .addNode 7 19 := by
    rw [loopAddGraph, kind_replaceNode_ne factGraph _ (by decide : (20 : ID) ≠ 19)]
    decide
  have hk19 : loopAddGraph⟨⟨19⟩⟩ = .constantNode (.intVal32 0#32) := by
    rw [loopAddGraph, kind_replaceNode_eq]
  have hk7 : loopAddGraph⟨⟨7⟩⟩ = .valuePhiNode 7 [1, 20] 6 := by
    rw [loopAddGraph, kind_replaceNode_ne factGraph _ (by decide : (7 : ID) ≠ 19)]
    decide
  have hcanon : CanonicalizeAdd loopAddGraph (.addNode 7 19) (.proxyNode 7 19) :=
    .zeroRight hk19
  have hmem20 : (20 : ID) ∈ ids loopAddGraph := by
    rw [mem_ids_iff_kind_ne, hk20]
    intro h; cases h
  refine canonicalizeAdd_sound loopAddGraph_closed loopAddGraph_acyclic20 hk20 hcanon ?_
    hmem20 v
  intro x y heq
  cases heq
  refine ⟨?_, ?_⟩
  · intro _; exact ⟨k, by rw [hk7, ← hm7]; exact .phi 7 [1, 20] 6⟩
  · intro _; exact ⟨0#32, hk19 ▸ .const _⟩

/-- Well-formed callee IR graph with constant-condition `IfNode` returning `42` or `99`. -/
def calleeBranchGraph : IRGraph :=
  ofList
    [ (0, .startNode 2)
    , (1, .constantNode (.intVal32 1#32))
    , (2, .ifNode 1 5 6)
    , (3, .constantNode (.intVal32 42#32))
    , (4, .constantNode (.intVal32 99#32))
    , (5, .returnNode (.some 3))
    , (6, .returnNode (.some 4)) ]

private lemma calleeBranchGraph_bound {n : ID} (hn : n ∈ ids calleeBranchGraph) : n < 7 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 2), (1, .constantNode (.intVal32 1#32)), (2, .ifNode 1 5 6),
    (3, .constantNode (.intVal32 42#32)), (4, .constantNode (.intVal32 99#32)),
    (5, .returnNode (.some 3)), (6, .returnNode (.some 4)) ]) (by decide) hn

private theorem calleeBranchGraph_wf : WfGraph calleeBranchGraph :=
  ⟨wfStart_of_kind0 (by decide : calleeBranchGraph⟨⟨0⟩⟩ = .startNode 2),
    wfClosed_of_bounded (fun _ => calleeBranchGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => calleeBranchGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => calleeBranchGraph_bound) (by decide)⟩

/-- Caller IR graph invoking `"callee"` via `InvokeNode 1` and returning the result. -/
def callerInvokeGraph : IRGraph :=
  ofList
    [ (0, .startNode 1)
    , (1, .invokeNode 1 2 3)
    , (2, .methodCallTargetNode "callee" [])
    , (3, .returnNode (.some 1)) ]

private lemma callerInvokeGraph_bound {n : ID} (hn : n ∈ ids callerInvokeGraph) : n < 4 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 1), (1, .invokeNode 1 2 3), (2, .methodCallTargetNode "callee" []),
    (3, .returnNode (.some 1)) ]) (by decide) hn

private theorem callerInvokeGraph_wf : WfGraph callerInvokeGraph :=
  ⟨wfStart_of_kind0 (by decide : callerInvokeGraph⟨⟨0⟩⟩ = .startNode 1),
    wfClosed_of_bounded (fun _ => callerInvokeGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => callerInvokeGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => callerInvokeGraph_bound) (by decide)⟩

/-- Program mapping `"main"` and `"callee"` to their IR graphs. -/
def callExampleProgram : Program
  | "main" => some callerInvokeGraph
  | "callee" => some calleeBranchGraph
  | _ => none

/-- Concrete interprocedural `TopStepStar` execution and optimization equivalence under
`canonicalizeIf_const_topStepStar_iff` across call/return stack frames. -/
theorem example_canonicalizeIf_const_topStepStar (h : DynamicHeap) :
    let g' := replaceNode 2 (.refNode 5) calleeBranchGraph
    let P' := substProgram callExampleProgram calleeBranchGraph g'
    WfGraph callerInvokeGraph ∧ WfGraph calleeBranchGraph ∧
    TopStepStar P'
      ([(callerInvokeGraph, 0, emptyMapState, [])], h)
      ([(callerInvokeGraph, 3, Function.update emptyMapState 1 (.intVal32 42#32), [])], h) := by
  have hk2 : calleeBranchGraph⟨⟨2⟩⟩ = .ifNode 1 5 6 := by decide
  have hk1 : calleeBranchGraph⟨⟨1⟩⟩ = .constantNode (.intVal32 1#32) := by decide
  have hcanon : CanonicalizeIf calleeBranchGraph (.ifNode 1 5 6) (.refNode 5) :=
    .constTrue hk1 rfl
  have hne : callerInvokeGraph ≠ replaceNode 2 (.refNode 5) calleeBranchGraph := by
    intro heq
    have h0 := congrArg (fun gr => gr⟨⟨0⟩⟩) heq
    have hcaller0 : callerInvokeGraph⟨⟨0⟩⟩ = .startNode 1 := by decide
    have hcal0 : (replaceNode 2 (.refNode 5) calleeBranchGraph)⟨⟨0⟩⟩ = .startNode 2 := by
      rw [kind_replaceNode_ne _ _ (by decide)]; decide
    rw [hcaller0, hcal0] at h0
    cases h0
  have hneCal : calleeBranchGraph ≠ replaceNode 2 (.refNode 5) calleeBranchGraph := by
    intro heq
    have h2 := congrArg (fun gr => gr⟨⟨2⟩⟩) heq
    have hrep2 : (replaceNode 2 (.refNode 5) calleeBranchGraph)⟨⟨2⟩⟩ = .refNode 5 :=
      kind_replaceNode_eq _ _ _
    rw [hk2, hrep2] at h2
    cases h2
  have hP_no_g' : ∀ s,
      callExampleProgram s ≠ some (replaceNode 2 (.refNode 5) calleeBranchGraph) := by
    intro s hsome
    unfold callExampleProgram at hsome
    split at hsome
    · exact hne (Option.some.inj hsome)
    · exact hneCal (Option.some.inj hsome)
    · cases hsome
  let cfg₁ : GlobalConfig := ([(callerInvokeGraph, 0, emptyMapState, [])], h)
  let cfg₂ : GlobalConfig :=
    ([(callerInvokeGraph, 3, Function.update emptyMapState 1 (.intVal32 42#32), [])], h)
  have hvalid₁ : ValidCallerTail cfg₁.1 := by
    intro f hf; cases hf
  have hstk₁ : ∀ f ∈ cfg₁.1, f.1 ≠ replaceNode 2 (.refNode 5) calleeBranchGraph := by
    intro f hf
    simp only [cfg₁, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hne
  have hstk₂ : ∀ f ∈ cfg₂.1, f.1 ≠ replaceNode 2 (.refNode 5) calleeBranchGraph := by
    intro f hf
    simp only [cfg₂, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hne
  have hcaller_ne_cal : callerInvokeGraph ≠ calleeBranchGraph := by
    intro heq
    have h0 := congrArg (fun gr => gr⟨⟨0⟩⟩) heq
    have hc0 : callerInvokeGraph⟨⟨0⟩⟩ = .startNode 1 := by decide
    have hk0 : calleeBranchGraph⟨⟨0⟩⟩ = .startNode 2 := by decide
    rw [hc0, hk0] at h0
    cases h0
  have ev1 : Eval calleeBranchGraph emptyMapState [] (calleeBranchGraph⟨⟨1⟩⟩)
      (.intVal32 1#32) := by
    rw [hk1]; exact .const _
  have hbody : LocalStepStar calleeBranchGraph [] (0, emptyMapState, h) (5, emptyMapState, h) := by
    have hs0 : LocalStep calleeBranchGraph [] (0, emptyMapState, h) (2, emptyMapState, h) :=
      .seq (by decide) (by decide)
    have hs2 : LocalStep calleeBranchGraph [] (2, emptyMapState, h) (5, emptyMapState, h) :=
      .branch hk2 ev1 rfl
    exact (Relation.ReflTransGen.single hs0).tail hs2
  have hstepStar : TopStepStar callExampleProgram cfg₁ cfg₂ := by
    have hsMain :
        TopStep callExampleProgram cfg₁
          ([(callerInvokeGraph, 1, emptyMapState, [])], h) :=
      .lift (.seq (by decide) (by decide))
    have hinv : isInvoke (callerInvokeGraph⟨⟨1⟩⟩) = true := by decide
    have hct : irCallTarget? (callerInvokeGraph⟨⟨1⟩⟩) = some 2 := by decide
    have hmct : callerInvokeGraph⟨⟨2⟩⟩ = .methodCallTargetNode "callee" [] := by decide
    have hret5 : calleeBranchGraph⟨⟨5⟩⟩ = .returnNode (.some 3) := by decide
    have hk3 : calleeBranchGraph⟨⟨3⟩⟩ = .constantNode (.intVal32 42#32) := by decide
    have ev3 : Eval calleeBranchGraph emptyMapState [] (calleeBranchGraph⟨⟨3⟩⟩)
        (.intVal32 42#32) := by
      rw [hk3]; exact .const _
    have hsuc : (successorsOf (callerInvokeGraph⟨⟨1⟩⟩)).head? = some 3 := by decide
    refine Relation.ReflTransGen.head hsMain ?_
    exact topStepStar_invoke_return hinv hct hmct rfl .nil hbody hret5 ev3 hsuc
  have hequiv := canonicalizeIf_const_topStepStar_iff
    (P := callExampleProgram) (g := calleeBranchGraph)
    (g' := replaceNode 2 (.refNode 5) calleeBranchGraph)
    hk2 hcanon rfl (fun cond tb fb hif => by cases hif; decide)
    hP_no_g' (cfg₁ := cfg₁) hvalid₁ hstk₁ (cfg₂ := cfg₂) hstk₂
  have hsubst1 :
      substStack calleeBranchGraph
        (replaceNode 2 (.refNode 5) calleeBranchGraph) cfg₁.1 = cfg₁.1 := by
    simp [cfg₁, hcaller_ne_cal]
  have hsubst2 :
      substStack calleeBranchGraph
        (replaceNode 2 (.refNode 5) calleeBranchGraph) cfg₂.1 = cfg₂.1 := by
    simp [cfg₂, hcaller_ne_cal]
  refine ⟨callerInvokeGraph_wf, calleeBranchGraph_wf, ?_⟩
  have hgoal := hequiv.mp hstepStar
  rw [hsubst1, hsubst2] at hgoal
  exact hgoal

/-- Callee IR graph exercising `InvokeWithExceptionNode` and `UnwindNode` semantics. -/
def throwingCalleeGraph : IRGraph :=
  ofList
    [ (0, .startNode 2)
    , (1, .constantNode (.objRef (.some 7)))
    , (2, .unwindNode 1) ]

private lemma throwingCalleeGraph_bound {n : ID} (hn : n ∈ ids throwingCalleeGraph) : n < 3 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 2), (1, .constantNode (.objRef (.some 7))), (2, .unwindNode 1) ]) (by decide) hn

private theorem throwingCalleeGraph_wf : WfGraph throwingCalleeGraph :=
  ⟨wfStart_of_kind0 (by decide : throwingCalleeGraph⟨⟨0⟩⟩ = .startNode 2),
    wfClosed_of_bounded (fun _ => throwingCalleeGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => throwingCalleeGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => throwingCalleeGraph_bound) (by decide)⟩

/-- Caller IR graph invoking `"thrower"` via `InvokeWithExceptionNode` with handler edge `4`. -/
def callerCatchGraph : IRGraph :=
  ofList
    [ (0, .startNode 1)
    , (1, .invokeWithExceptionNode 1 2 3 4)
    , (2, .methodCallTargetNode "thrower" [])
    , (3, .returnNode (.some 1))
    , (4, .returnNode (.some 1)) ]

private lemma callerCatchGraph_bound {n : ID} (hn : n ∈ ids callerCatchGraph) : n < 5 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 1), (1, .invokeWithExceptionNode 1 2 3 4),
    (2, .methodCallTargetNode "thrower" []), (3, .returnNode (.some 1)),
    (4, .returnNode (.some 1)) ]) (by decide) hn

private theorem callerCatchGraph_wf : WfGraph callerCatchGraph :=
  ⟨wfStart_of_kind0 (by decide : callerCatchGraph⟨⟨0⟩⟩ = .startNode 1),
    wfClosed_of_bounded (fun _ => callerCatchGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => callerCatchGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => callerCatchGraph_bound) (by decide)⟩

/-- Program pairing `callerCatchGraph` with `throwingCalleeGraph`. -/
def unwindExampleProgram : Program
  | "callerCatch" => some callerCatchGraph
  | "thrower" => some throwingCalleeGraph
  | _ => none

/-- Concrete interprocedural exception-unwinding witness via `topStepStar_invoke_unwind`. -/
theorem example_topStepStar_invoke_unwind (h : DynamicHeap) :
    WfGraph callerCatchGraph ∧ WfGraph throwingCalleeGraph ∧
    TopStepStar unwindExampleProgram
      ([(callerCatchGraph, 1, emptyMapState, [])], h)
      ([(callerCatchGraph, 4, Function.update emptyMapState 1 (.objRef (.some 7)), [])], h) := by
  have hinv : callerCatchGraph⟨⟨1⟩⟩ = .invokeWithExceptionNode 1 2 3 4 := by decide
  have hmct : callerCatchGraph⟨⟨2⟩⟩ = .methodCallTargetNode "thrower" [] := by decide
  have hbody : LocalStepStar throwingCalleeGraph [] (0, emptyMapState, h) (2, emptyMapState, h) :=
    Relation.ReflTransGen.single (.seq (by decide) (by decide))
  have hun : throwingCalleeGraph⟨⟨2⟩⟩ = .unwindNode 1 := by decide
  have hk1 : throwingCalleeGraph⟨⟨1⟩⟩ = .constantNode (.objRef (.some 7)) := by decide
  have ev1 : Eval throwingCalleeGraph emptyMapState [] (throwingCalleeGraph⟨⟨1⟩⟩)
      (.objRef (.some 7)) := by
    rw [hk1]; exact .const _
  exact ⟨callerCatchGraph_wf, throwingCalleeGraph_wf,
    topStepStar_invoke_unwind hinv hmct rfl .nil hbody hun ev1⟩

/-- Well-formed IR graph exercising `CanonicalizeIf.sameSucc` with non-constant condition `p(0)`. -/
def sameSuccGraph : IRGraph :=
  ofList
    [ (0, .startNode 2)
    , (1, .parameterNode 0)
    , (2, .ifNode 1 3 3)
    , (3, .returnNode (.some 1)) ]

private lemma sameSuccGraph_bound {n : ID} (hn : n ∈ ids sameSuccGraph) : n < 4 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 2), (1, .parameterNode 0), (2, .ifNode 1 3 3),
    (3, .returnNode (.some 1)) ]) (by decide) hn

private theorem sameSuccGraph_wf : WfGraph sameSuccGraph :=
  ⟨wfStart_of_kind0 (by decide : sameSuccGraph⟨⟨0⟩⟩ = .startNode 2),
    wfClosed_of_bounded (fun _ => sameSuccGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => sameSuccGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => sameSuccGraph_bound) (by decide)⟩

/-- Concrete `LocalStepStar` equivalence witness for `CanonicalizeIf.sameSucc` when parameter `0`
is supplied. -/
theorem example_canonicalizeIf_sameSucc_localStepStar (v : Value) (m : MapState) (h : DynamicHeap) :
    WfGraph sameSuccGraph ∧
    (LocalStepStar sameSuccGraph [v] (0, m, h) (3, m, h) ↔
      LocalStepStar (replaceNode 2 (.refNode 3) sameSuccGraph) [v] (0, m, h) (3, m, h)) := by
  have hk2 : sameSuccGraph⟨⟨2⟩⟩ = .ifNode 1 3 3 := by decide
  have hnc : isConstantNode (sameSuccGraph⟨⟨1⟩⟩) = false := by decide
  have hcanon : CanonicalizeIf sameSuccGraph (.ifNode 1 3 3) (.refNode 3) :=
    .sameSucc hnc rfl
  refine ⟨sameSuccGraph_wf, canonicalizeIf_localStepStar_iff hk2 hcanon rfl (Inv := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨m, h, trivial⟩) ?_ trivial⟩
  intro cond tb fb _ _ _ hif _
  cases hif
  have hk1 : sameSuccGraph⟨⟨1⟩⟩ = .parameterNode 0 := by decide
  exact ⟨v, by rw [hk1]; exact .param (p := [v]) (i := 0) Nat.zero_lt_one⟩

/-- Concrete interprocedural `TopStepStar` equivalence witness for `CanonicalizeIf.sameSucc` via
`canonicalizeIf_topStepStar_iff`, scoping the parameter arity to valid invocations of
`sameSuccGraph`. -/
theorem example_canonicalizeIf_sameSucc_topStepStar (v : Value) (h : DynamicHeap) :
    let P : Program := fun s => if s = "same" then some sameSuccGraph else none
    let g' := replaceNode 2 (.refNode 3) sameSuccGraph
    TopStepStar P ([(sameSuccGraph, 0, emptyMapState, [v])], h)
      ([(sameSuccGraph, 3, emptyMapState, [v])], h) ↔
    TopStepStar (substProgram P sameSuccGraph g')
      ([(g', 0, emptyMapState, [v])], h) ([(g', 3, emptyMapState, [v])], h) := by
  let P : Program := fun s => if s = "same" then some sameSuccGraph else none
  let g' := replaceNode 2 (.refNode 3) sameSuccGraph
  have hk2 : sameSuccGraph⟨⟨2⟩⟩ = .ifNode 1 3 3 := by decide
  have hnc : isConstantNode (sameSuccGraph⟨⟨1⟩⟩) = false := by decide
  have hcanon : CanonicalizeIf sameSuccGraph (.ifNode 1 3 3) (.refNode 3) :=
    .sameSucc hnc rfl
  have hne : sameSuccGraph ≠ g' := by
    intro heq
    have h2 := congrArg (fun gr => gr⟨⟨2⟩⟩) heq
    have hrep : g'⟨⟨2⟩⟩ = .refNode 3 := kind_replaceNode_eq _ _ _
    rw [hk2, hrep] at h2
    cases h2
  have hP_no_g' : ∀ s, P s ≠ some g' := by
    intro s hsome
    dsimp only [P] at hsome
    split at hsome
    · exact hne (Option.some.inj hsome)
    · cases hsome
  let Inv : GlobalConfig → Prop := fun cfg =>
    ∃ u m hd, cfg = ([(sameSuccGraph, u, m, [v])], hd)
  have h_closed : ∀ c₁ c₂, Inv c₁ → TopStep P c₁ c₂ → Inv c₂ := by
    rintro _ _ ⟨u, m, hd, rfl⟩ hs
    cases hs with
    | lift => exact ⟨_, _, _, rfl⟩
    | invoke hi =>
      have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
        have hlt : u < 4 := by
          have hmem : u ∈ ids sameSuccGraph := by
            rw [mem_ids_iff_kind_ne]
            intro hno
            rw [hno] at hi
            cases hi
          exact sameSuccGraph_bound hmem
        rcases u with _ | _ | _ | _ | u
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 u))
      rcases hu with rfl | rfl | rfl | rfl
      · have hk0 : isInvoke (sameSuccGraph⟨⟨0⟩⟩) = false := by decide
        rw [hk0] at hi; cases hi
      · have hk1 : isInvoke (sameSuccGraph⟨⟨1⟩⟩) = false := by decide
        rw [hk1] at hi; cases hi
      · have hk2' : isInvoke (sameSuccGraph⟨⟨2⟩⟩) = false := by decide
        rw [hk2'] at hi; cases hi
      · have hk3 : isInvoke (sameSuccGraph⟨⟨3⟩⟩) = false := by decide
        rw [hk3] at hi; cases hi
  have heqv := canonicalizeIf_topStepStar_iff (P := P) (g := sameSuccGraph) (g' := g')
    (Inv := Inv) hk2 hcanon rfl h_closed
    (fun _ _ _ _ _ => ⟨emptyMapState, [v], [], h, 2, emptyMapState, h, rfl⟩)
    (by
      rintro cond tb fb m p stk hd ⟨u, m₀, hd₀, heq⟩ hif _
      cases hif
      rw [Prod.mk.injEq] at heq
      rcases heq with ⟨hstk, _⟩
      simp only [List.cons.injEq, Prod.mk.injEq] at hstk
      rcases hstk with ⟨ ⟨_, _, _, rfl⟩, _ ⟩
      have hk1 : sameSuccGraph⟨⟨1⟩⟩ = .parameterNode 0 := by decide
      exact ⟨v, by rw [hk1]; exact .param (p := [v]) (i := 0) Nat.zero_lt_one⟩)
    hP_no_g'
    (cfg₁ := ([(sameSuccGraph, 0, emptyMapState, [v])], h))
    ⟨0, emptyMapState, h, rfl⟩
    (fun f hf => by cases hf)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact hne)
    (cfg₂ := ([(sameSuccGraph, 3, emptyMapState, [v])], h))
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact hne)
  simpa [substStack_cons, substStack_nil, g'] using heqv

/-- Well-formed `IfNode` graph whose `sameSucc` condition reads an uninitialized static
`LoadFieldNode` until the preceding sequential load step executes, demonstrating why `Inv` only
requires condition evaluation at node `3` along reachable states. -/
def loadFieldSameSuccGraph : IRGraph :=
  ofList
    [ (0, .startNode 2)
    , (1, .constantNode (.intVal32 10#32))
    , (2, .loadFieldNode 2 "f" none 3)
    , (3, .ifNode 4 5 5)
    , (4, .integerLessThanNode 1 2)
    , (5, .returnNode (.some 2)) ]

private lemma loadFieldSameSuccGraph_bound {n : ID} (hn : n ∈ ids loadFieldSameSuccGraph) : n < 6 :=
  mem_ids_ofList_lt (xs := [
    (0, .startNode 2), (1, .constantNode (.intVal32 10#32)),
    (2, .loadFieldNode 2 "f" none 3), (3, .ifNode 4 5 5),
    (4, .integerLessThanNode 1 2), (5, .returnNode (.some 2)) ]) (by decide) hn

private theorem loadFieldSameSuccGraph_wf : WfGraph loadFieldSameSuccGraph :=
  ⟨wfStart_of_kind0 (by decide : loadFieldSameSuccGraph⟨⟨0⟩⟩ = .startNode 2),
    wfClosed_of_bounded (fun _ => loadFieldSameSuccGraph_bound) (by decide),
    wfPhis_of_no_phi (fun _ => loadFieldSameSuccGraph_bound) (by decide),
    wfEnds_of_no_end (fun _ => loadFieldSameSuccGraph_bound) (by decide)⟩

/-- Concrete `LocalStepStar` equivalence for `CanonicalizeIf.sameSucc` along reachable states of
`loadFieldSameSuccGraph` (starting at entry with arbitrary heap where `h.1 none "f"` is
an `intVal32`), where `emptyMapState` at unreachable node `3` fails `Eval`. -/
theorem example_canonicalizeIf_loadField_reachable (k : BitVec 32) (h : DynamicHeap)
    (hf : h.1 none "f" = .intVal32 k) :
    WfGraph loadFieldSameSuccGraph ∧
    (LocalStepStar loadFieldSameSuccGraph [] (0, emptyMapState, h)
        (5, Function.update emptyMapState 2 (.intVal32 k), h) ↔
      LocalStepStar (replaceNode 3 (.refNode 5) loadFieldSameSuccGraph) []
        (0, emptyMapState, h) (5, Function.update emptyMapState 2 (.intVal32 k), h)) := by
  let g := loadFieldSameSuccGraph
  have hk3 : g⟨⟨3⟩⟩ = .ifNode 4 5 5 := by decide
  have hnc : isConstantNode (g⟨⟨4⟩⟩) = false := by decide
  have hcanon : CanonicalizeIf g (.ifNode 4 5 5) (.refNode 5) := .sameSucc hnc rfl
  let Inv : LocalConfig → Prop := fun c =>
    c = (0, emptyMapState, h) ∨ c = (2, emptyMapState, h) ∨
      c = (3, Function.update emptyMapState 2 (.intVal32 k), h) ∨
      c = (5, Function.update emptyMapState 2 (.intVal32 k), h)
  have h_closed : ∀ c₁ c₂, Inv c₁ → LocalStep g [] c₁ c₂ → Inv c₂ := by
    rintro c₁ c₂ (rfl | rfl | rfl | rfl) hs
    · have h0 : g⟨⟨0⟩⟩ = .startNode 2 := by decide
      cases hs with
      | seq _ hsuc =>
        have hs0 : (successorsOf (g⟨⟨0⟩⟩)).head? = some 2 := by decide
        rw [hs0] at hsuc; cases hsuc; exact Or.inr (Or.inl rfl)
      | branch hk => rw [h0] at hk; cases hk
      | endNode he =>
        have hne0 : isAbstractEndNode (g⟨⟨0⟩⟩) = false := by decide
        rw [hne0] at he; cases he
      | newInst hk => rw [h0] at hk; cases hk
      | loadField hk => rw [h0] at hk; cases hk
      | loadStaticField hk => rw [h0] at hk; cases hk
      | storeField hk => rw [h0] at hk; cases hk
      | storeStaticField hk => rw [h0] at hk; cases hk
    · have h2 : g⟨⟨2⟩⟩ = .loadFieldNode 2 "f" none 3 := by decide
      cases hs with
      | seq hseq =>
        have hns2 : isSequentialNode (g⟨⟨2⟩⟩) = false := by decide
        rw [hns2] at hseq; cases hseq
      | branch hk => rw [h2] at hk; cases hk
      | endNode he =>
        have hne2 : isAbstractEndNode (g⟨⟨2⟩⟩) = false := by decide
        rw [hne2] at he; cases he
      | newInst hk => rw [h2] at hk; cases hk
      | loadField hk => rw [h2] at hk; cases hk
      | loadStaticField hk hl hm' =>
        rw [h2] at hk; cases hk
        rw [hm', ← hl, hLoadField_def, hf]
        exact Or.inr (Or.inr (Or.inl rfl))
      | storeField hk => rw [h2] at hk; cases hk
      | storeStaticField hk => rw [h2] at hk; cases hk
    · cases hs with
      | seq hseq =>
        have hns3 : isSequentialNode (g⟨⟨3⟩⟩) = false := by decide
        rw [hns3] at hseq; cases hseq
      | branch hk _ hnid' =>
        rw [hk3] at hk; cases hk
        rename_i cval _
        have htb : (if valToBool cval = true then (5 : ID) else 5) = 5 := by
          cases valToBool cval <;> rfl
        rw [hnid', htb]
        exact Or.inr (Or.inr (Or.inr rfl))
      | endNode he =>
        have hne3 : isAbstractEndNode (g⟨⟨3⟩⟩) = false := by decide
        rw [hne3] at he; cases he
      | newInst hk => rw [hk3] at hk; cases hk
      | loadField hk => rw [hk3] at hk; cases hk
      | loadStaticField hk => rw [hk3] at hk; cases hk
      | storeField hk => rw [hk3] at hk; cases hk
      | storeStaticField hk => rw [hk3] at hk; cases hk
    · have h5 : g⟨⟨5⟩⟩ = .returnNode (.some 2) := by decide
      cases hs with
      | seq hseq =>
        have hns5 : isSequentialNode (g⟨⟨5⟩⟩) = false := by decide
        rw [hns5] at hseq; cases hseq
      | branch hk => rw [h5] at hk; cases hk
      | endNode he =>
        have hne5 : isAbstractEndNode (g⟨⟨5⟩⟩) = false := by decide
        rw [hne5] at he; cases he
      | newInst hk => rw [h5] at hk; cases hk
      | loadField hk => rw [h5] at hk; cases hk
      | loadStaticField hk => rw [h5] at hk; cases hk
      | storeField hk => rw [h5] at hk; cases hk
      | storeStaticField hk => rw [h5] at hk; cases hk
  refine ⟨loadFieldSameSuccGraph_wf,
    canonicalizeIf_localStepStar_iff hk3 hcanon rfl (Inv := Inv) h_closed
      (fun _ _ _ _ _ =>
        ⟨Function.update emptyMapState 2 (.intVal32 k), h,
          Or.inr (Or.inr (Or.inl rfl))⟩) ?_ (Or.inl rfl)⟩
  rintro cond tb fb m₀ hd₀ hinv hif _
  cases hif
  rcases hinv with h0 | h2 | h3 | h5
  · rw [Prod.ext_iff] at h0; exfalso; exact (by decide : (3 : ID) ≠ 0) h0.1
  · rw [Prod.ext_iff] at h2; exfalso; exact (by decide : (3 : ID) ≠ 2) h2.1
  · rw [Prod.ext_iff] at h3
    rcases h3 with ⟨_, hmhd⟩
    rw [Prod.ext_iff] at hmhd
    rcases hmhd with ⟨rfl, _⟩
    have hk4 : g⟨⟨4⟩⟩ = .integerLessThanNode 1 2 := by decide
    have hk1 : g⟨⟨1⟩⟩ = .constantNode (.intVal32 10#32) := by decide
    have hk2 : g⟨⟨2⟩⟩ = .loadFieldNode 2 "f" none 3 := by decide
    have hload : Eval g (Function.update emptyMapState 2 (.intVal32 k)) []
        (g⟨⟨2⟩⟩) (.intVal32 k) := by
      rw [hk2]
      convert Eval.loadField 2 "f" none 3 using 1
      simp [Function.update]
    refine ⟨if (10#32).slt k then .intVal32 1#32 else .intVal32 0#32, ?_⟩
    rw [hk4]
    refine .ilt (by rw [hk1]; exact .const _) hload ?_
    rw [intvalSlt?_intVal32, Option.some.injEq]
    cases (10#32).slt k <;> rfl
  · rw [Prod.ext_iff] at h5; exfalso; exact (by decide : (3 : ID) ≠ 5) h5.1

/-- Sharpness witness for `CanonicalizeIf.sameSucc`: when the condition is an unevaluable node
(such as `.parameterNode 0` with empty parameter list `[]`), `CanonicalizeIf.sameSucc` still fires
syntactically and maps a stuck `IfNode` configuration to a stepping `RefNode` configuration, showing
why `canonicalizeIf_step_iff` and `canonicalizeIf_localStepStar_iff` require the condition to
evaluate in `sameSucc`. -/
theorem example_canonicalizeIf_sameSucc_unstuck_counterexample (m : MapState) (h : DynamicHeap) :
    let g := sameSuccGraph
    let g' := replaceNode 2 (.refNode 3) sameSuccGraph
    g⟨⟨2⟩⟩ = .ifNode 1 3 3 ∧
      CanonicalizeIf g (.ifNode 1 3 3) (.refNode 3) ∧
      (¬ ∃ cfg', LocalStep g [] (2, m, h) cfg') ∧
      LocalStep g' [] (2, m, h) (3, m, h) := by
  have hk2 : sameSuccGraph⟨⟨2⟩⟩ = .ifNode 1 3 3 := by decide
  have hnc : isConstantNode (sameSuccGraph⟨⟨1⟩⟩) = false := by decide
  have hcanon : CanonicalizeIf sameSuccGraph (.ifNode 1 3 3) (.refNode 3) :=
    .sameSucc hnc rfl
  refine ⟨hk2, hcanon, ?_, ?_⟩
  · rintro ⟨cfg', hstep⟩
    cases hstep with
    | seq hseq => rw [hk2] at hseq; cases hseq
    | branch hk hcnd =>
      rw [hk2] at hk
      cases hk
      have hk1 : sameSuccGraph⟨⟨1⟩⟩ = .parameterNode 0 := by decide
      rw [hk1, eval_parameterNode_iff] at hcnd
      rcases hcnd with ⟨hlt, _⟩
      simp at hlt
    | endNode hend => rw [hk2] at hend; cases hend
    | newInst hk => rw [hk2] at hk; cases hk
    | loadField hk => rw [hk2] at hk; cases hk
    | loadStaticField hk => rw [hk2] at hk; cases hk
    | storeField hk => rw [hk2] at hk; cases hk
    | storeStaticField hk => rw [hk2] at hk; cases hk
  · refine .seq (by rw [kind_replaceNode_eq]; rfl) ?_
    rw [kind_replaceNode_eq, successorsOf_refNode]
    rfl

end Papers.arxiv_2107_01815
