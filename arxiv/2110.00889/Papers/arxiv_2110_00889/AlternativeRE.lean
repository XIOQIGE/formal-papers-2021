module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Computability.Halting
public import Mathlib.Data.Rat.Denumerable
public import Papers.arxiv_2110_00889.Undecidability

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Alternative Non-Interventional Reverse Engineering Definitions and Undecidability

This file formalizes Appendix B (``, Definitions 7–8 and
Theorems 4–5) of Gurushankar and Grover (`arXiv:2110.00889v1`) under standard Lean axioms:

1. **Single-Node Reverse Engineering (Definition 7 and Theorem 4)**: Defines `IsNodeEverActivated`
   and `IsNodeEverActivatedBroadcast`, proves undecidability both over arbitrary multi-node total
   `EncodedNatCircuit` systems and arbitrary nodes `i : Fin e.numNodes`
   (`not_exists_computable_singleNodeRE_encodedCircuit_agent`,
   `not_exists_computable_singleNodeREBroadcast_encodedCircuit_agent`, with classical non-vacuity
   witness `exists_noncomputable_singleNodeRE_encodedCircuit_agent`) and over 1-node total codes
   (`not_exists_computable_singleNodeRE_agent`,
   `not_exists_computable_singleNodeREBroadcast_agent`).
2. **$(k, f)$-Approximate Reverse Engineering over $\mathbb{Q}$ (Definition 8 and Theorem 5)**:
   Defines `IsKApproximation` (with `1 ≤ k` guard, `not_isKApproximation_zero`),
   `CompCircuit.ComputesKApproximation`, multi-node `EncodedRatCircuit`, `IsTotalRatNodeCode`,
   and `ratCircuitOfCode`; using `hf : Computable f`, constructs `compileApproxEncodedRatCircuit`
   and `compileApproxCode`, proving undecidability for every computable `f : ℚ → ℚ` and `1 ≤ k`
   both over arbitrary multi-node total `EncodedRatCircuit` systems
   (`not_exists_computable_approxRE_encodedCircuit_agent`, with classical non-vacuity witness
   `exists_noncomputable_approxRE_encodedCircuit_agent`) and over 1-node total codes
   (`not_exists_computable_approxRE_agent`, witnessed on `f = id`, `k = 2` in
   `not_exists_computable_approxRE_agent_id_two`, plus classical non-vacuity witness
   `exists_noncomputable_approxRE_agent`), together with the sign-cancellation counterexample
   `paperApproxREProofCircuit_sign_counterexample` against the literal $k f(x) + 1$ proof
   construction.

## Main declarations

* `IsNodeEverActivated`, `IsNodeEverActivatedBroadcast`,
  `isNodeEverActivated_compileCodeToEncodedCircuit_iff`,
  `isNodeEverActivatedBroadcast_compileCodeToEncodedCircuit_iff`,
  `not_exists_computable_singleNodeRE_encodedCircuit_agent`,
  `not_exists_computable_singleNodeREBroadcast_encodedCircuit_agent`,
  `exists_noncomputable_singleNodeRE_encodedCircuit_agent`.
* `singleNodeActivationCircuit`, `primrec₂_singleNodeActivationCircuit_nodeFun`,
  `IsTotalNatNodeCode`, `natCircuitOfCode`, `compileActivationNodeCode`,
  `computable_compileActivationNodeCode`, `not_computablePred_singleNodeRE`,
  `not_exists_computable_singleNodeRE_agent`, `not_exists_computable_singleNodeREBroadcast_agent`.
* `IsKApproximation`, `not_isKApproximation_zero`, `CompCircuit.ComputesKApproximation`,
  `EncodedRatCircuit`, `EncodedRatCircuit.IsTotal`, `EncodedRatCircuit.toCompCircuit`,
  `compileApproxEncodedRatCircuit`, `not_exists_computable_approxRE_encodedCircuit_agent`,
  `exists_noncomputable_approxRE_encodedCircuit_agent`, `approxRECompCircuit`,
  `IsTotalRatNodeCode`, `ratCircuitOfCode`, `computable₂_approxRECompCircuit_nodeFun`,
  `compileApproxCode`, `computable_compileApproxCode`, `not_exists_computable_approxRE_agent`,
  `not_exists_computable_approxRE_agent_id_two`, `exists_noncomputable_approxRE_agent`,
  `paperApproxREProofCircuit`, `paperApproxREProofCircuit_sign_counterexample`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Appendix B, Definition 7 (``, line 675):
    `IsNodeEverActivated`, `IsNodeEverActivatedBroadcast`.
  * Appendix B, Theorem 4 (lines 679–690):
    `not_exists_computable_singleNodeRE_encodedCircuit_agent`,
    `not_exists_computable_singleNodeREBroadcast_encodedCircuit_agent`,
    `singleNodeActivationCircuit`, `compileActivationNodeCode`, `not_computablePred_singleNodeRE`,
    `not_exists_computable_singleNodeRE_agent`.
  * Appendix B, Definition 8 (line 694): `IsKApproximation`, `not_isKApproximation_zero`,
    `CompCircuit.ComputesKApproximation`.
  * Appendix B, Theorem 5 (lines 701–709): `approxRECompCircuit`, `ratCircuitOfCode`,
    `compileApproxCode`, `not_exists_computable_approxRE_agent`,
    `paperApproxREProofCircuit_sign_counterexample`.

## Formalization notes

* Appendix B, Definition 8 (`ITCS_Submission.tex:694`): states $k \in \mathbb{N}$ without requiring
  $1 \le k$, leaving $1 / k$ undefined at $k = 0$; `IsKApproximation` and
  `not_exists_computable_approxRE_agent` require `1 ≤ k`
  (see `Papers/arxiv_2110_00889/README.md` `## Formalization Notes`).
* Appendix B, Theorem 5 proof (`ITCS_Submission.tex:706`): the construction setting the output to
  $k f(x) + 1$ when $M$ accepts $x$ fails when $f(x) < 0$, witnessed by
  `paperApproxREProofCircuit_sign_counterexample`; `approxRECompCircuit` uses `(k : ℚ) * |f x| + 1`
  to restore the proof for all computable $f : \mathbb{Q} \to \mathbb{Q}$ and $1 \le k$.
-/

public section

namespace Papers.arxiv_2110_00889

open Computability

private lemma computablePred_of_bool_alt {α : Type*} [Primcodable α] {p : α → Prop}
    {b : α → Bool} (hb : Computable b) (hiff : ∀ a, b a = true ↔ p a) : ComputablePred p :=
  ComputablePred.computable_iff.mpr ⟨b, hb, funext fun a ↦ propext (hiff a).symm⟩

/-! ### Single-Node Reverse Engineering and Its Undecidability -/

/-- Node `i` of `C : CompCircuit V S` is ever activated if there exist an infinite input stream
`inp` and a time instant `t` at which node `i` stores a nonzero value. -/
def IsNodeEverActivated {V S : Type*} [Zero S] (C : CompCircuit V S) (i : V) : Prop :=
  ∃ (inp : ℕ → V → S) (t : ℕ), C.stateAt inp t i ≠ 0
theorem isNodeEverActivated_def {V S : Type*} [Zero S] (C : CompCircuit V S) (i : V) :
    IsNodeEverActivated C i = (∃ (inp : ℕ → V → S) (t : ℕ), C.stateAt inp t i ≠ 0) := by rfl
@[grind =] theorem isNodeEverActivated_iff {V S : Type*} [Zero S] (C : CompCircuit V S)
    (i : V) : IsNodeEverActivated C i ↔ ∃ (inp : ℕ → V → S) (t : ℕ), C.stateAt inp t i ≠ 0 := by rfl

/-- Node `i` of `C` is ever activated by a broadcast input word if there exists `w : List S` after
which node `i` stores a nonzero value. -/
def IsNodeEverActivatedBroadcast {V S : Type*} [Zero S] (C : CompCircuit V S) (i : V) : Prop :=
  ∃ w : List S, C.runBroadcast w i ≠ 0
theorem isNodeEverActivatedBroadcast_def {V S : Type*} [Zero S] (C : CompCircuit V S) (i : V) :
    IsNodeEverActivatedBroadcast C i = (∃ w : List S, C.runBroadcast w i ≠ 0) := by rfl
@[grind =] theorem isNodeEverActivatedBroadcast_iff {V S : Type*} [Zero S]
    (C : CompCircuit V S) (i : V) :
    IsNodeEverActivatedBroadcast C i ↔ ∃ w : List S, C.runBroadcast w i ≠ 0 := by rfl

private lemma exists_stateAt_eq_runBroadcast {V S : Type*} [Zero S] (C : CompCircuit V S)
    (w : List S) : ∃ (inp : ℕ → V → S) (t : ℕ), C.stateAt inp t = C.runBroadcast w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ _ ↦ 0, 0, (C.stateAt_zero _).trans C.runBroadcast_nil.symm⟩
  | append_singleton l a ih =>
    obtain ⟨inp, t, ht⟩ := ih
    let inp' : ℕ → V → S := fun k v ↦ if k = t then a else inp k v
    refine ⟨inp', t + 1, ?_⟩
    have hprev : C.stateAt inp' t = C.stateAt inp t :=
      C.stateAt_congr_of_lt t fun k hk ↦ by ext v; simp [inp', Nat.ne_of_lt hk]
    have hlast : inp' t = fun _ ↦ a := by ext v; simp [inp']
    rw [C.stateAt_succ, hprev, ht, hlast, ← C.stepBroadcast_eq_stepPerNode_const,
      C.runBroadcast_append_singleton]

/-- Activation by a finite broadcast input word implies activation under an infinite per-node input
stream under standard Lean axioms. -/
theorem isNodeEverActivated_of_isNodeEverActivatedBroadcast {V S : Type*} [Zero S]
    {C : CompCircuit V S} {i : V} (h : IsNodeEverActivatedBroadcast C i) :
    IsNodeEverActivated C i := by
  rcases h with ⟨w, hw⟩; obtain ⟨inp, t, ht⟩ := exists_stateAt_eq_runBroadcast C w
  exact ⟨inp, t, ht.symm ▸ hw⟩

private lemma runBroadcast_eq_stateAt_zeroPadded {V S : Type*} [Zero S] (C : CompCircuit V S)
    (w : List S) :
    C.runBroadcast w = C.stateAt (fun s _ ↦ w.getD s 0) w.length := by
  suffices ∀ (k : ℕ), k ≤ w.length →
      C.runBroadcast (w.take k) = C.stateAt (fun s _ ↦ w.getD s 0) k by
    simpa [List.take_length] using this w.length (le_refl _)
  intro k hk
  induction k with
  | zero => rw [List.take_zero, C.runBroadcast_nil, C.stateAt_zero]
  | succ k ih =>
    have hk_lt : k < w.length := hk
    have hget : w[k]? = some w[k] := List.getElem?_eq_getElem hk_lt
    rw [List.take_add_one, hget, Option.toList_some, C.runBroadcast_append_singleton,
      ih (Nat.le_of_succ_le hk), C.stateAt_succ, C.stepBroadcast_eq_stepPerNode_const]
    have hgetD : w.getD k 0 = w[k] := by simp [List.getD_eq_getElem?_getD, hget]
    rw [hgetD]

/-- Output node `2` of the compiled 3-node circuit `compileCodeToEncodedCircuit c` is ever
activated under a finite broadcast input word iff `c` accepts at least one input under standard
Lean axioms. -/
theorem isNodeEverActivatedBroadcast_compileCodeToEncodedCircuit_iff (c : Nat.Partrec.Code) :
    IsNodeEverActivatedBroadcast
        ((compileCodeToEncodedCircuit c).toCompCircuit (isTotal_compileCodeToEncodedCircuit c))
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ ↔
      ∃ x : ℕ, x ∈ codeAcceptedLanguage c := by
  constructor
  · intro h
    obtain ⟨inp, t, ht⟩ := isNodeEverActivated_of_isNodeEverActivatedBroadcast h
    rw [stateAt_compileCodeToEncodedCircuit c inp t] at ht
    have hnz : (codeToCompCircuit c).HasNonzeroAt
        (fun s j ↦ inp s ⟨j.1, (numNodes_compileCodeToEncodedCircuit c).symm ▸ j.2⟩) 2 :=
      (CompCircuit.hasNonzeroAt_iff _ _ _).mpr ⟨t, ht⟩
    rw [codeToCompCircuit_hasNonzeroAt_two_iff] at hnz
    exact ⟨inp 0 ⟨1, by rw [numNodes_compileCodeToEncodedCircuit]; decide⟩,
      (mem_codeAcceptedLanguage_iff _ _).mpr hnz⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ((mem_codeAcceptedLanguage_iff _ _).mp hx)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    have hk1 : y ∈ c.evaln (k + 1) x := Nat.Partrec.Code.evaln_mono (Nat.le_add_right k 1) hk
    let w : List ℕ := x :: List.replicate (k + 1) 0
    refine ⟨w, ?_⟩
    rw [runBroadcast_eq_stateAt_zeroPadded]
    have hlen : w.length = k + 2 := by simp [w]
    rw [hlen, stateAt_compileCodeToEncodedCircuit c (fun s _ ↦ w.getD s 0) (k + 2)]
    change (codeToCompCircuit c).stateAt (fun s _ ↦ w.getD s 0) (k + 2) 2 ≠ 0
    rw [codeToCompCircuit_stateAt_two_add_two]
    have hw0 : w.getD 0 0 = x := rfl
    rw [hw0, Option.mem_def.mp hk1]
    exact Nat.succ_ne_zero y

/-- Output node `2` of the compiled 3-node circuit `compileCodeToEncodedCircuit c` is ever
activated under some input stream iff `c` accepts at least one input under standard Lean axioms. -/
theorem isNodeEverActivated_compileCodeToEncodedCircuit_iff (c : Nat.Partrec.Code) :
    IsNodeEverActivated
        ((compileCodeToEncodedCircuit c).toCompCircuit (isTotal_compileCodeToEncodedCircuit c))
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ ↔
      ∃ x : ℕ, x ∈ codeAcceptedLanguage c := by
  constructor
  · rintro ⟨inp, t, ht⟩
    rw [stateAt_compileCodeToEncodedCircuit c inp t] at ht
    have hnz : (codeToCompCircuit c).HasNonzeroAt
        (fun s j ↦ inp s ⟨j.1, (numNodes_compileCodeToEncodedCircuit c).symm ▸ j.2⟩) 2 :=
      (CompCircuit.hasNonzeroAt_iff _ _ _).mpr ⟨t, ht⟩
    rw [codeToCompCircuit_hasNonzeroAt_two_iff] at hnz
    exact ⟨inp 0 ⟨1, by rw [numNodes_compileCodeToEncodedCircuit]; decide⟩,
      (mem_codeAcceptedLanguage_iff _ _).mpr hnz⟩
  · intro h
    exact isNodeEverActivated_of_isNodeEverActivatedBroadcast
      ((isNodeEverActivatedBroadcast_compileCodeToEncodedCircuit_iff c).2 h)

/-- General multi-node undecidability of Single-Node Reverse Engineering (Appendix B, Theorem 4):
there is no computable decision procedure `A : EncodedNatCircuit × ℕ → Bool` that, given an
arbitrary total encoded computational system `e` over `ℕ` and an arbitrary node
`i : Fin e.numNodes`, outputs whether node `i` is ever activated under standard Lean axioms. -/
theorem not_exists_computable_singleNodeRE_encodedCircuit_agent :
    ¬ ∃ A : EncodedNatCircuit × ℕ → Bool, Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (i : Fin e.numNodes),
        (A (e, i.1) = true ↔ IsNodeEverActivated (e.toCompCircuit he) i) := by
  rintro ⟨A, hA, hspec⟩
  have hcomp : Computable fun c : Nat.Partrec.Code ↦ A (compileCodeToEncodedCircuit c, 2) :=
    hA.comp (computable_compileCodeToEncodedCircuit.pair (Computable.const 2))
  have hpred : ComputablePred fun c : Nat.Partrec.Code ↦
      IsNodeEverActivated
        ((compileCodeToEncodedCircuit c).toCompCircuit (isTotal_compileCodeToEncodedCircuit c))
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ :=
    computablePred_of_bool_alt hcomp fun c ↦
      hspec (compileCodeToEncodedCircuit c) (isTotal_compileCodeToEncodedCircuit c)
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩
  have hempty : ComputablePred fun c : Nat.Partrec.Code ↦
      codeAcceptedLanguage c ∈ ({∅} : Set (Set ℕ)) :=
    hpred.not.of_eq fun c ↦ by
      rw [Set.mem_singleton_iff, isNodeEverActivated_compileCodeToEncodedCircuit_iff,
        Set.eq_empty_iff_forall_notMem, not_exists]
  exact rice_undecidable_of_isNontrivialLanguageSet isNontrivialLanguageSet_singleton_empty hempty

/-- General multi-node undecidability of broadcast Single-Node Reverse Engineering across arbitrary
total `EncodedNatCircuit` systems and arbitrary nodes `i : Fin e.numNodes` under standard Lean
axioms. -/
theorem not_exists_computable_singleNodeREBroadcast_encodedCircuit_agent :
    ¬ ∃ A : EncodedNatCircuit × ℕ → Bool, Computable A ∧
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (i : Fin e.numNodes),
        (A (e, i.1) = true ↔ IsNodeEverActivatedBroadcast (e.toCompCircuit he) i) := by
  rintro ⟨A, hA, hspec⟩
  have hcomp : Computable fun c : Nat.Partrec.Code ↦ A (compileCodeToEncodedCircuit c, 2) :=
    hA.comp (computable_compileCodeToEncodedCircuit.pair (Computable.const 2))
  have hpred : ComputablePred fun c : Nat.Partrec.Code ↦
      IsNodeEverActivatedBroadcast
        ((compileCodeToEncodedCircuit c).toCompCircuit (isTotal_compileCodeToEncodedCircuit c))
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩ :=
    computablePred_of_bool_alt hcomp fun c ↦
      hspec (compileCodeToEncodedCircuit c) (isTotal_compileCodeToEncodedCircuit c)
        ⟨2, two_lt_numNodes_compileCodeToEncodedCircuit c⟩
  have hempty : ComputablePred fun c : Nat.Partrec.Code ↦
      codeAcceptedLanguage c ∈ ({∅} : Set (Set ℕ)) :=
    hpred.not.of_eq fun c ↦ by
      rw [Set.mem_singleton_iff, isNodeEverActivatedBroadcast_compileCodeToEncodedCircuit_iff,
        Set.eq_empty_iff_forall_notMem, not_exists]
  exact rice_undecidable_of_isNontrivialLanguageSet isNontrivialLanguageSet_singleton_empty hempty

/-- Non-vacuity witness for Appendix B Theorem 4 showing `Computable A` is genuinely indispensable:
without computability, a classical oracle `A : EncodedNatCircuit × ℕ → Bool` decides
`IsNodeEverActivated` across all total `EncodedNatCircuit`s and nodes `i : Fin e.numNodes`. -/
theorem exists_noncomputable_singleNodeRE_encodedCircuit_agent :
    ∃ A : EncodedNatCircuit × ℕ → Bool,
      ∀ (e : EncodedNatCircuit) (he : e.IsTotal) (i : Fin e.numNodes),
        (A (e, i.1) = true ↔ IsNodeEverActivated (e.toCompCircuit he) i) := by
  classical
  refine ⟨fun p ↦ decide (∃ (he : p.1.IsTotal) (hi : p.2 < p.1.numNodes),
    IsNodeEverActivated (p.1.toCompCircuit he) ⟨p.2, hi⟩), ?_⟩
  intro e he i
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨he, i.2, h⟩⟩

/-- 1-node computational circuit over `ℕ` associated with `c : Nat.Partrec.Code`: on external input
`d : ℕ` encoding `(x, s) = d.unpair`, node `()` outputs `1` if `c.evaln s x` halts and `0`
otherwise. -/
def singleNodeActivationCircuit (c : Nat.Partrec.Code) : CompCircuit Unit ℕ where
  graph := Digraph.emptyDigraph Unit
  init _ := 0
  nodeFun _ _ d := if (Nat.Partrec.Code.evaln d.unpair.2 c d.unpair.1).isSome then 1 else 0
  locality _ _ _ _ _ := rfl
  outputNodes := Set.univ

/-- The node transition function of `singleNodeActivationCircuit c` is `Primrec₂`. -/
theorem primrec₂_singleNodeActivationCircuit_nodeFun (c : Nat.Partrec.Code) :
    Primrec₂ (fun (s : ℕ) (d : ℕ) ↦
      (singleNodeActivationCircuit c).nodeFun () (fun _ ↦ s) d) := by
  have hevaln : _root_.Primrec fun p : ℕ × ℕ ↦
      (Nat.Partrec.Code.evaln p.2.unpair.2 c p.2.unpair.1).isSome :=
    _root_.Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp
      (((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)).pair
        (_root_.Primrec.const c)).pair
        (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)))
  exact (_root_.Primrec.cond hevaln (_root_.Primrec.const 1)
    (_root_.Primrec.const 0)).of_eq fun ⟨_, d⟩ ↦ by
    dsimp only [singleNodeActivationCircuit]
    cases (Nat.Partrec.Code.evaln d.unpair.2 c d.unpair.1).isSome <;> rfl

private lemma exists_mem_codeAcceptedLanguage_of_isNodeEverActivated {c : Nat.Partrec.Code}
    (h : IsNodeEverActivated (singleNodeActivationCircuit c) ()) :
    ∃ x : ℕ, x ∈ codeAcceptedLanguage c := by
  rcases h with ⟨inp, _ | t, ht⟩
  · rw [CompCircuit.stateAt_zero] at ht; exact (ht rfl).elim
  · rw [CompCircuit.stateAt_succ, CompCircuit.stepPerNode_apply] at ht
    dsimp only [singleNodeActivationCircuit] at ht
    cases heq : (Nat.Partrec.Code.evaln (inp t ()).unpair.2 c (inp t ()).unpair.1).isSome with
    | false => rw [heq] at ht; exact (ht rfl).elim
    | true =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 heq
      exact ⟨(inp t ()).unpair.1, (mem_codeAcceptedLanguage_iff _ _).mpr
        (Part.dom_iff_mem.2 ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)⟩

/-- Node `()` of `singleNodeActivationCircuit c` is ever activated by a broadcast word iff `c`
accepts at least one input under standard Lean axioms. -/
theorem isNodeEverActivatedBroadcast_singleNodeActivationCircuit_iff (c : Nat.Partrec.Code) :
    IsNodeEverActivatedBroadcast (singleNodeActivationCircuit c) () ↔
      ∃ x : ℕ, x ∈ codeAcceptedLanguage c := by
  refine ⟨fun h ↦ exists_mem_codeAcceptedLanguage_of_isNodeEverActivated
    (isNodeEverActivated_of_isNodeEverActivatedBroadcast h), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ((mem_codeAcceptedLanguage_iff _ _).mp hx)
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hy
  refine ⟨[Nat.pair x s], ?_⟩
  rw [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply]
  have his : (Nat.Partrec.Code.evaln s c x).isSome = true := Option.isSome_iff_exists.2 ⟨y, hs⟩
  dsimp only [singleNodeActivationCircuit]; rw [Nat.unpair_pair, his]; decide

/-- Node `()` of `singleNodeActivationCircuit c` is ever activated iff `c` accepts at least one
input under standard Lean axioms. -/
theorem isNodeEverActivated_singleNodeActivationCircuit_iff (c : Nat.Partrec.Code) :
    IsNodeEverActivated (singleNodeActivationCircuit c) () ↔
      ∃ x : ℕ, x ∈ codeAcceptedLanguage c :=
  ⟨exists_mem_codeAcceptedLanguage_of_isNodeEverActivated, fun h ↦
    isNodeEverActivated_of_isNodeEverActivatedBroadcast
      ((isNodeEverActivatedBroadcast_singleNodeActivationCircuit_iff c).2 h)⟩

/-- Undecidability of single-node activation reverse engineering over `singleNodeActivationCircuit`
under standard Lean axioms. -/
theorem not_computablePred_singleNodeRE :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦
      IsNodeEverActivated (singleNodeActivationCircuit c) ()) := by
  intro hcomp
  have hempty : ComputablePred (fun c : Nat.Partrec.Code ↦
      codeAcceptedLanguage c ∈ ({∅} : Set (Set ℕ))) :=
    hcomp.not.of_eq fun c ↦ by
      rw [Set.mem_singleton_iff, isNodeEverActivated_singleNodeActivationCircuit_iff,
        Set.eq_empty_iff_forall_notMem, not_exists]
  exact rice_undecidable_of_isNontrivialLanguageSet isNontrivialLanguageSet_singleton_empty hempty

/-- Undecidability of single-node activation reverse engineering under finite broadcast input words
under standard Lean axioms. -/
theorem not_computablePred_singleNodeREBroadcast :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦
      IsNodeEverActivatedBroadcast (singleNodeActivationCircuit c) ()) := by
  intro hcomp
  have hempty : ComputablePred (fun c : Nat.Partrec.Code ↦
      codeAcceptedLanguage c ∈ ({∅} : Set (Set ℕ))) :=
    hcomp.not.of_eq fun c ↦ by
      rw [Set.mem_singleton_iff, isNodeEverActivatedBroadcast_singleNodeActivationCircuit_iff,
        Set.eq_empty_iff_forall_notMem, not_exists]
  exact rice_undecidable_of_isNontrivialLanguageSet isNontrivialLanguageSet_singleton_empty hempty

/-- Predicate asserting that `γ : Nat.Partrec.Code` defines a total 1-node transition function over
`ℕ` on encoded `(state, input)` pairs. -/
def IsTotalNatNodeCode (γ : Nat.Partrec.Code) : Prop :=
  ∀ st d : ℕ, (γ.eval (Encodable.encode (st, d))).Dom
theorem isTotalNatNodeCode_def (γ : Nat.Partrec.Code) :
    IsTotalNatNodeCode γ = ∀ st d : ℕ, (γ.eval (Encodable.encode (st, d))).Dom := by rfl
/-- Every total natural-number node code halts on `Encodable.encode (st, d)`. -/
theorem IsTotalNatNodeCode.dom {γ : Nat.Partrec.Code} (hγ : IsTotalNatNodeCode γ) (st d : ℕ) :
    (γ.eval (Encodable.encode (st, d))).Dom := hγ st d

/-- The 1-node computational circuit over `ℕ` whose node transition function is computed by a total
code `γ : Nat.Partrec.Code`. -/
noncomputable def natCircuitOfCode (γ : Nat.Partrec.Code) (hγ : IsTotalNatNodeCode γ) :
    CompCircuit Unit ℕ where
  graph := Digraph.emptyDigraph Unit
  init _ := 0
  nodeFun _ st d := (γ.eval (Encodable.encode (st (), d))).get (hγ.dom (st ()) d)
  locality _ s₁ s₂ _ h := by have hs : s₁ () = s₂ () := h () (Or.inr rfl); simp only [hs]
  outputNodes := Set.univ

private def rawActivationEval (m : ℕ) : ℕ :=
  let c := Denumerable.ofNat Nat.Partrec.Code m.unpair.1
  let d := m.unpair.2.unpair.2
  if (Nat.Partrec.Code.evaln d.unpair.2 c d.unpair.1).isSome then 1 else 0

private lemma partrec_rawActivationEval :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawActivationEval m)) := by
  have hc : _root_.Primrec fun m : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code m.unpair.1 :=
    (_root_.Primrec.ofNat Nat.Partrec.Code).comp (_root_.Primrec.fst.comp _root_.Primrec.unpair)
  have hd : _root_.Primrec fun m : ℕ ↦ m.unpair.2.unpair.2 :=
    _root_.Primrec.snd.comp (_root_.Primrec.unpair.comp
      (_root_.Primrec.snd.comp _root_.Primrec.unpair))
  have hevaln : _root_.Primrec fun m : ℕ ↦
      (Nat.Partrec.Code.evaln (m.unpair.2.unpair.2).unpair.2
        (Denumerable.ofNat Nat.Partrec.Code m.unpair.1)
        (m.unpair.2.unpair.2).unpair.1).isSome :=
    _root_.Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp
      ((((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp hd)).pair hc)).pair
        (_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp hd)))
  have hprim : _root_.Primrec rawActivationEval :=
    (_root_.Primrec.cond hevaln (_root_.Primrec.const 1) (_root_.Primrec.const 0)).of_eq fun m ↦ by
      dsimp only [rawActivationEval]
      cases (Nat.Partrec.Code.evaln m.unpair.2.unpair.2.unpair.2
        (Denumerable.ofNat Nat.Partrec.Code m.unpair.1)
        m.unpair.2.unpair.2.unpair.1).isSome <;> rfl
  exact Partrec.nat_iff.mp hprim.to_comp

/-- Compiler mapping any `c : Nat.Partrec.Code` via `Nat.Partrec.Code.curry` to a total code
evaluating `(singleNodeActivationCircuit c).nodeFun ()` on encoded `(st, d) : ℕ × ℕ`. -/
noncomputable def compileActivationNodeCode (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  (Classical.choose (Nat.Partrec.Code.exists_code.mp partrec_rawActivationEval)).curry
    (Encodable.encode c)

/-- `compileActivationNodeCode` is primitive recursive. -/
theorem primrec_compileActivationNodeCode : Primrec compileActivationNodeCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.encode

/-- `compileActivationNodeCode` is computable. -/
theorem computable_compileActivationNodeCode : Computable compileActivationNodeCode :=
  primrec_compileActivationNodeCode.to_comp

/-- Evaluating `compileActivationNodeCode c` on `Encodable.encode (st, d)` halts with the exact
output of `(singleNodeActivationCircuit c).nodeFun ()` under standard Lean axioms. -/
theorem eval_compileActivationNodeCode (c : Nat.Partrec.Code) (st d : ℕ) :
    (compileActivationNodeCode c).eval (Encodable.encode (st, d)) =
      Part.some ((singleNodeActivationCircuit c).nodeFun () (fun _ ↦ st) d) := by
  have hc₀ := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp partrec_rawActivationEval)
  rw [compileActivationNodeCode, Nat.Partrec.Code.eval_curry, hc₀]
  have henc : Encodable.encode (st, d) = Nat.pair st d := rfl
  simp [rawActivationEval, singleNodeActivationCircuit, henc]

/-- Every compiled node code `compileActivationNodeCode c` is total over `ℕ × ℕ`. -/
theorem isTotalNatNodeCode_compileActivationNodeCode (c : Nat.Partrec.Code) :
    IsTotalNatNodeCode (compileActivationNodeCode c) := fun st d ↦ by
  rw [eval_compileActivationNodeCode]; trivial

/-- The 1-node circuit induced by `compileActivationNodeCode c` is identical to
`singleNodeActivationCircuit c` under standard Lean axioms. -/
@[simp] theorem natCircuitOfCode_compileActivationNodeCode (c : Nat.Partrec.Code) :
    natCircuitOfCode (compileActivationNodeCode c)
      (isTotalNatNodeCode_compileActivationNodeCode c) = singleNodeActivationCircuit c := by
  ext
  · rfl
  · rfl
  · rename_i i st d; cases i
    change ((compileActivationNodeCode c).eval (Encodable.encode (st (), d))).get
      ((isTotalNatNodeCode_compileActivationNodeCode c).dom (st ()) d) =
      (singleNodeActivationCircuit c).nodeFun () st d
    apply Part.get_eq_of_mem; rw [eval_compileActivationNodeCode]; exact Part.mem_some _
  · rfl

/-- Source-code level undecidability of single-node activation reverse engineering: there does not
exist a computable decision procedure `A : Nat.Partrec.Code → Bool` deciding `IsNodeEverActivated`
across all total 1-node circuits over `ℕ` under standard Lean axioms. -/
theorem not_exists_computable_singleNodeRE_agent :
    ¬ ∃ A : Nat.Partrec.Code → Bool, Computable A ∧
      ∀ (γ : Nat.Partrec.Code) (hγ : IsTotalNatNodeCode γ),
        (A γ = true ↔ IsNodeEverActivated (natCircuitOfCode γ hγ) ()) := by
  rintro ⟨A, hA, hspec⟩
  refine not_computablePred_singleNodeRE
    (computablePred_of_bool_alt (hA.comp computable_compileActivationNodeCode) fun c ↦ ?_)
  rw [hspec (compileActivationNodeCode c) (isTotalNatNodeCode_compileActivationNodeCode c),
    natCircuitOfCode_compileActivationNodeCode]

/-- Source-code level undecidability of broadcast single-node activation reverse engineering across
all total 1-node circuits over `ℕ` under standard Lean axioms. -/
theorem not_exists_computable_singleNodeREBroadcast_agent :
    ¬ ∃ A : Nat.Partrec.Code → Bool, Computable A ∧
      ∀ (γ : Nat.Partrec.Code) (hγ : IsTotalNatNodeCode γ),
        (A γ = true ↔ IsNodeEverActivatedBroadcast (natCircuitOfCode γ hγ) ()) := by
  rintro ⟨A, hA, hspec⟩
  refine not_computablePred_singleNodeREBroadcast
    (computablePred_of_bool_alt (hA.comp computable_compileActivationNodeCode) fun c ↦ ?_)
  rw [hspec (compileActivationNodeCode c) (isTotalNatNodeCode_compileActivationNodeCode c),
    natCircuitOfCode_compileActivationNodeCode]

/-! ### $(k, f)$-Approximate Reverse Engineering Over $\mathbb{Q}$ and Its Undecidability -/

/-- A function `g : ℚ → ℚ` is a `k`-approximation of `f : ℚ → ℚ` if `1 ≤ k` and
`(1 / k) * |f x| ≤ |g x| ≤ k * |f x|` holds for every `x : ℚ`. -/
def IsKApproximation (k : ℕ) (f g : ℚ → ℚ) : Prop :=
  1 ≤ k ∧ ∀ x : ℚ, (1 / (k : ℚ)) * |f x| ≤ |g x| ∧ |g x| ≤ (k : ℚ) * |f x|
theorem isKApproximation_def (k : ℕ) (f g : ℚ → ℚ) :
  IsKApproximation k f g =
    (1 ≤ k ∧ ∀ x : ℚ, (1 / (k : ℚ)) * |f x| ≤ |g x| ∧ |g x| ≤ (k : ℚ) * |f x|) := by rfl
@[grind =] theorem isKApproximation_iff (k : ℕ) (f g : ℚ → ℚ) :
    IsKApproximation k f g ↔
      1 ≤ k ∧ ∀ x : ℚ, (1 / (k : ℚ)) * |f x| ≤ |g x| ∧ |g x| ≤ (k : ℚ) * |f x| := by rfl

/-- Zero scaling (`k = 0`) is never a valid `k`-approximation for any `f g : ℚ → ℚ`. -/
theorem not_isKApproximation_zero (f g : ℚ → ℚ) : ¬ IsKApproximation 0 f g := by
  simp [isKApproximation_iff]

/-- For every `1 ≤ k`, every function `f : ℚ → ℚ` is a `k`-approximation of itself. -/
theorem isKApproximation_self_of_pos {k : ℕ} (hk : 1 ≤ k) (f : ℚ → ℚ) :
    IsKApproximation k f f := by
  refine ⟨hk, fun x ↦ ?_⟩
  have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hkpos : (0 : ℚ) < (k : ℚ) := zero_lt_one.trans_le hkQ
  have hupper : |f x| ≤ (k : ℚ) * |f x| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hkQ (abs_nonneg (f x))
  refine ⟨?_, hupper⟩
  have hle : (1 / (k : ℚ)) * |f x| ≤ (1 / (k : ℚ)) * ((k : ℚ) * |f x|) :=
    mul_le_mul_of_nonneg_left hupper (div_nonneg zero_le_one (le_of_lt hkpos))
  rwa [← mul_assoc, one_div_mul_cancel (ne_of_gt hkpos), one_mul] at hle

/-- A computational circuit `C : CompCircuit V ℚ` with output node `o` computes a `k`-approximation
of `f : ℚ → ℚ` if `fun x ↦ C.runBroadcast [x] o` is a `k`-approximation of `f`. -/
def CompCircuit.ComputesKApproximation {V : Type*} (C : CompCircuit V ℚ) (o : V) (k : ℕ)
    (f : ℚ → ℚ) : Prop :=
  IsKApproximation k f (fun x : ℚ ↦ C.runBroadcast [x] o)
theorem CompCircuit.computesKApproximation_def {V : Type*} (C : CompCircuit V ℚ) (o : V) (k : ℕ)
    (f : ℚ → ℚ) :
    C.ComputesKApproximation o k f =
      IsKApproximation k f (fun x : ℚ ↦ C.runBroadcast [x] o) := by rfl
@[simp, grind =] theorem CompCircuit.computesKApproximation_iff {V : Type*} (C : CompCircuit V ℚ)
    (o : V) (k : ℕ) (f : ℚ → ℚ) :
    C.ComputesKApproximation o k f ↔
      IsKApproximation k f (fun x : ℚ ↦ C.runBroadcast [x] o) := by rfl

/-- 1-node rational circuit $\mathcal{C}_M$ over $\mathbb{Q}$ decoding `(Denumerable.eqv ℚ x).unpair
= (m, s)` and outputting `k * |f x| + 1` if `c` halts on `m` in `s` steps, and `f x` otherwise. -/
def approxRECompCircuit (f : ℚ → ℚ) (k : ℕ) (c : Nat.Partrec.Code) : CompCircuit Unit ℚ where
  graph := Digraph.emptyDigraph Unit
  init _ := 0
  nodeFun _ _ x :=
    if (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
        (Denumerable.eqv ℚ x).unpair.1).isSome then (k : ℚ) * |f x| + 1 else f x
  locality _ _ _ _ _ := rfl
  outputNodes := Set.univ

@[simp, grind =] theorem approxRECompCircuit_runBroadcast_singleton (f : ℚ → ℚ) (k : ℕ)
    (c : Nat.Partrec.Code) (x : ℚ) :
    (approxRECompCircuit f k c).runBroadcast [x] () =
      if (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
          (Denumerable.eqv ℚ x).unpair.1).isSome then (k : ℚ) * |f x| + 1 else f x := by
  rw [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply]; rfl

/-- For `1 ≤ k`, `approxRECompCircuit f k c` computes a `k`-approximation of `f` iff
`codeAcceptedLanguage c = ∅` under standard Lean axioms. -/
theorem computesKApproximation_approxRECompCircuit_iff {f : ℚ → ℚ} {k : ℕ} (hk : 1 ≤ k)
    (c : Nat.Partrec.Code) :
    (approxRECompCircuit f k c).ComputesKApproximation () k f ↔ codeAcceptedLanguage c = ∅ := by
  constructor
  · intro happrox
    rw [Set.eq_empty_iff_forall_notMem]; intro m hm
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 ((mem_codeAcceptedLanguage_iff _ _).mp hm)
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    let x : ℚ := (Denumerable.eqv ℚ).symm (Nat.pair m s)
    have henc : Denumerable.eqv ℚ x = Nat.pair m s :=
      (Denumerable.eqv ℚ).apply_symm_apply (Nat.pair m s)
    have his : (Nat.Partrec.Code.evaln s c m).isSome = true := Option.isSome_iff_exists.2 ⟨y, hs⟩
    have hx := (happrox.2 x).2; dsimp only at hx
    rw [approxRECompCircuit_runBroadcast_singleton, henc, Nat.unpair_pair, his] at hx
    simp only [↓reduceIte] at hx
    exact not_le_of_gt (lt_add_one ((k : ℚ) * |f x|))
      ((le_abs_self ((k : ℚ) * |f x| + 1)).trans hx)
  · intro hempty
    refine ⟨hk, fun x ↦ ?_⟩
    have hnone : (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
        (Denumerable.eqv ℚ x).unpair.1).isSome = false := by
      cases heq : (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
          (Denumerable.eqv ℚ x).unpair.1).isSome with
      | false => rfl
      | true =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 heq
        have hmem : (Denumerable.eqv ℚ x).unpair.1 ∈ codeAcceptedLanguage c :=
          (mem_codeAcceptedLanguage_iff _ _).mpr
            (Part.dom_iff_mem.2 ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
        rw [hempty] at hmem; exact (Set.notMem_empty _ hmem).elim
    dsimp only; rw [approxRECompCircuit_runBroadcast_singleton, hnone]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (isKApproximation_self_of_pos hk f).2 x

/-- Family-level undecidability of whether `approxRECompCircuit f k c` computes a `k`-approximation
of `f` for `1 ≤ k` under standard Lean axioms. -/
theorem not_computablePred_approxRE (f : ℚ → ℚ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code ↦
      (approxRECompCircuit f k c).ComputesKApproximation () k f) := by
  intro hcomp
  have hempty : ComputablePred (fun c : Nat.Partrec.Code ↦
      codeAcceptedLanguage c ∈ ({∅} : Set (Set ℕ))) :=
    hcomp.of_eq fun _ ↦ by
      rw [Set.mem_singleton_iff, computesKApproximation_approxRECompCircuit_iff hk]
  exact rice_undecidable_of_isNontrivialLanguageSet isNontrivialLanguageSet_singleton_empty hempty

/-- Predicate asserting that `γ : Nat.Partrec.Code` defines a total rational node function on all
encoded inputs `Encodable.encode x` for `x : ℚ`. -/
def IsTotalRatNodeCode (γ : Nat.Partrec.Code) : Prop :=
  ∀ x : ℚ, (γ.eval (Encodable.encode x)).Dom
theorem isTotalRatNodeCode_def (γ : Nat.Partrec.Code) :
    IsTotalRatNodeCode γ = ∀ x : ℚ, (γ.eval (Encodable.encode x)).Dom := by rfl
/-- Every total rational node code halts on `Encodable.encode x`. -/
theorem IsTotalRatNodeCode.dom {γ : Nat.Partrec.Code} (hγ : IsTotalRatNodeCode γ) (x : ℚ) :
    (γ.eval (Encodable.encode x)).Dom := hγ x

/-- The 1-node computational circuit over `ℚ` induced by a total rational node code `γ`, whose
single node on input `x : ℚ` outputs `Denumerable.ofNat ℚ ((γ.eval (Encodable.encode x)).get
(hγ.dom x))`. -/
noncomputable def ratCircuitOfCode (γ : Nat.Partrec.Code) (hγ : IsTotalRatNodeCode γ) :
    CompCircuit Unit ℚ where
  graph := Digraph.emptyDigraph Unit
  init _ := 0
  nodeFun _ _ x := Denumerable.ofNat ℚ ((γ.eval (Encodable.encode x)).get (hγ.dom x))
  locality _ _ _ _ _ := rfl
  outputNodes := Set.univ

@[simp, grind =] theorem ratCircuitOfCode_runBroadcast_singleton (γ : Nat.Partrec.Code)
    (hγ : IsTotalRatNodeCode γ) (x : ℚ) :
    (ratCircuitOfCode γ hγ).runBroadcast [x] () =
      Denumerable.ofNat ℚ ((γ.eval (Encodable.encode x)).get (hγ.dom x)) := by
  rw [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply]; rfl

/-- When `f : ℚ → ℚ` is computable (`hf : Computable f`), the node transition map `(c, x) ↦
(approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x` is `Computable₂` under standard Lean
axioms. -/
theorem computable₂_approxRECompCircuit_nodeFun {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Computable₂ (fun (c : Nat.Partrec.Code) (x : ℚ) ↦
      (approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x) := by
  have henc : Computable fun p : Nat.Partrec.Code × ℚ ↦ Denumerable.eqv ℚ p.2 :=
    (Computable.encode (α := ℚ)).comp Computable.snd
  have hunp : Computable fun p : Nat.Partrec.Code × ℚ ↦ (Denumerable.eqv ℚ p.2).unpair :=
    Computable.unpair.comp henc
  have hcond : Computable fun p : Nat.Partrec.Code × ℚ ↦
      (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ p.2).unpair.2 p.1
        (Denumerable.eqv ℚ p.2).unpair.1).isSome :=
    _root_.Primrec.option_isSome.to_comp.comp <| Nat.Partrec.Code.primrec_evaln.to_comp.comp
      (((Computable.snd.comp hunp).pair Computable.fst).pair (Computable.fst.comp hunp))
  have hfx : Computable fun p : Nat.Partrec.Code × ℚ ↦ f p.2 := hf.comp Computable.snd
  have htrue : Computable fun p : Nat.Partrec.Code × ℚ ↦ (k : ℚ) * |f p.2| + 1 :=
    computable_rat_add.comp
      (computable_rat_mul.comp (Computable.const (k : ℚ)) (computable_rat_abs.comp hfx))
      (Computable.const (1 : ℚ))
  refine (Computable.cond hcond htrue hfx).to₂.of_eq fun ⟨c, x⟩ ↦ ?_
  dsimp only [approxRECompCircuit]
  cases (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
    (Denumerable.eqv ℚ x).unpair.1).isSome <;> rfl

private def decodeRatEncodable (n : ℕ) : ℚ :=
  Rat.divInt (Denumerable.ofNat ℤ n.unpair.1) (n.unpair.2 : ℤ)

private lemma decodeRatEncodable_encode (x : ℚ) :
    decodeRatEncodable (Encodable.encode x) = x := by
  have henc : Encodable.encode x = Nat.pair (@Encodable.encode ℤ Int.encodable x.num) x.den := rfl
  have hint : Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable x.num) = x.num :=
    Equiv.intEquivNat.symm_apply_apply x.num
  rw [decodeRatEncodable, henc, Nat.unpair_pair, hint, Rat.num_divInt_den]

private lemma computable_decodeRatEncodable : Computable decodeRatEncodable :=
  computable_divInt.comp
    ((_root_.Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

private def rawApproxEval (f : ℚ → ℚ) (k : ℕ) (m : ℕ) : ℕ :=
  Denumerable.eqv ℚ ((approxRECompCircuit f k
    (Denumerable.ofNat Nat.Partrec.Code m.unpair.1)).nodeFun () (fun _ ↦ 0)
    (decodeRatEncodable m.unpair.2))

private lemma partrec_rawApproxEval {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawApproxEval f k m)) := by
  have hc : Computable fun m : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code m.unpair.1 :=
    (Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair)
  have hx : Computable fun m : ℕ ↦ decodeRatEncodable m.unpair.2 :=
    computable_decodeRatEncodable.comp (Computable.snd.comp Computable.unpair)
  exact Partrec.nat_iff.mp <| (Computable.encode (α := ℚ)).comp
    ((computable₂_approxRECompCircuit_nodeFun hf k).comp hc hx)

/-- Computable compiler mapping any `c : Nat.Partrec.Code` to a total rational node-function code
evaluating `approxRECompCircuit f k c` when `f : ℚ → ℚ` is computable. -/
noncomputable def compileApproxCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  (Classical.choose (Nat.Partrec.Code.exists_code.mp (partrec_rawApproxEval hf k))).curry
    (Encodable.encode c)

/-- `compileApproxCode hf k` is computable under standard Lean axioms. -/
theorem computable_compileApproxCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Computable (compileApproxCode hf k) :=
  (Nat.Partrec.Code.primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.encode).to_comp

/-- Evaluating `compileApproxCode hf k c` on `Encodable.encode x` halts with the `Denumerable.eqv ℚ`
code of `(approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x` under standard Lean axioms. -/
@[simp] theorem eval_compileApproxCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) (x : ℚ) :
    (compileApproxCode hf k c).eval (Encodable.encode x) =
      Part.some (Denumerable.eqv ℚ ((approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x)) := by
  have hc₀ := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp (partrec_rawApproxEval hf k))
  rw [compileApproxCode, Nat.Partrec.Code.eval_curry, hc₀]
  simp [rawApproxEval, decodeRatEncodable_encode]

/-- For every `c`, `compileApproxCode hf k c` is a total rational node-function code under standard
Lean axioms. -/
theorem isTotalRatNodeCode_compileApproxCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) : IsTotalRatNodeCode (compileApproxCode hf k c) := fun x ↦ by
  rw [eval_compileApproxCode]; trivial

/-- Single-symbol broadcast execution of `ratCircuitOfCode (compileApproxCode hf k c)` agrees
identically with `approxRECompCircuit f k c` on every rational input `x : ℚ` under standard Lean
axioms. -/
theorem ratCircuitOfCode_compileApproxCode_runBroadcast_singleton {f : ℚ → ℚ}
    (hf : Computable f) (k : ℕ) (c : Nat.Partrec.Code) (x : ℚ) :
    (ratCircuitOfCode (compileApproxCode hf k c)
      (isTotalRatNodeCode_compileApproxCode hf k c)).runBroadcast [x] () =
      (approxRECompCircuit f k c).runBroadcast [x] () := by
  rw [ratCircuitOfCode_runBroadcast_singleton, approxRECompCircuit_runBroadcast_singleton]
  have hget : ((compileApproxCode hf k c).eval (Encodable.encode x)).get
      ((isTotalRatNodeCode_compileApproxCode hf k c).dom x) =
      Denumerable.eqv ℚ ((approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x) := by
    apply Part.get_eq_of_mem; rw [eval_compileApproxCode]; exact Part.mem_some _
  rw [hget]; exact (Denumerable.eqv ℚ).symm_apply_apply _

/-- Undecidability of $(k, f)$-approximate reverse engineering over $\mathbb{Q}$: for every
computable function `f : ℚ → ℚ` (`hf : Computable f`) and every `1 ≤ k`, there does not exist a
computable decision procedure `A : Nat.Partrec.Code → Bool` deciding whether `ratCircuitOfCode γ hγ`
computes a `k`-approximation of `f` across all total rational node-function codes `γ` under standard
Lean axioms. -/
theorem not_exists_computable_approxRE_agent {f : ℚ → ℚ} (hf : Computable f)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ A : Nat.Partrec.Code → Bool, Computable A ∧
      ∀ (γ : Nat.Partrec.Code) (hγ : IsTotalRatNodeCode γ),
        (A γ = true ↔ (ratCircuitOfCode γ hγ).ComputesKApproximation () k f) := by
  rintro ⟨A, hA, hspec⟩
  refine not_computablePred_approxRE f hk
    (computablePred_of_bool_alt (hA.comp (computable_compileApproxCode hf k)) fun c ↦ ?_)
  rw [hspec (compileApproxCode hf k c) (isTotalRatNodeCode_compileApproxCode hf k c)]
  simp only [CompCircuit.computesKApproximation_iff, isKApproximation_iff,
    ratCircuitOfCode_compileApproxCode_runBroadcast_singleton]

/-- Concrete non-vacuity corollary: $(2, \mathrm{id})$-approximate reverse engineering over `ℚ` is
undecidable under standard Lean axioms. -/
theorem not_exists_computable_approxRE_agent_id_two :
    ¬ ∃ A : Nat.Partrec.Code → Bool, Computable A ∧
      ∀ (γ : Nat.Partrec.Code) (hγ : IsTotalRatNodeCode γ),
        (A γ = true ↔ (ratCircuitOfCode γ hγ).ComputesKApproximation () 2 id) :=
  not_exists_computable_approxRE_agent Computable.id (by decide)

/-- Non-vacuity witness for Appendix B Theorem 5 showing `Computable A` is genuinely indispensable:
without computability, a classical oracle `A : Nat.Partrec.Code → Bool` decides
`ComputesKApproximation` across all total rational node codes `γ`. -/
theorem exists_noncomputable_approxRE_agent (f : ℚ → ℚ) (k : ℕ) :
    ∃ A : Nat.Partrec.Code → Bool,
      ∀ (γ : Nat.Partrec.Code) (hγ : IsTotalRatNodeCode γ),
        (A γ = true ↔ (ratCircuitOfCode γ hγ).ComputesKApproximation () k f) := by
  classical
  refine ⟨fun γ ↦ decide (∃ hγ : IsTotalRatNodeCode γ,
    (ratCircuitOfCode γ hγ).ComputesKApproximation () k f), ?_⟩
  intro γ hγ
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hγ, h⟩⟩

/-- Syntactic source-code description of a finite-node computational system over `ℚ`
(Definition 1, `ITCS_Submission.tex:329`), specifying `numNodes` (`V = Fin numNodes`), directed
edge list `edges`, initial rational values `initVals`, designated output node indices `outputs`,
and partial-recursive node transition codes `nodeCodes` evaluated on
`Encodable.encode (inNeighborStates, d)`. -/
@[ext]
structure EncodedRatCircuit where
  /-- Number of nodes $|\mathcal{V}|$ of the computational system (`V = Fin numNodes`). -/
  numNodes : ℕ
  /-- Directed edges `(u, v) ∈ edges` representing `u → v`. -/
  edges : List (ℕ × ℕ)
  /-- Initial stored rational values at time `t = 0` (defaulting to `0` out of bounds). -/
  initVals : List ℚ
  /-- Designated output node indices. -/
  outputs : List ℕ
  /-- Partial-recursive node transition codes evaluated on `encode (inNeighborStates, d)`. -/
  nodeCodes : List Nat.Partrec.Code

/-- Explicit equivalence between `EncodedRatCircuit` and nested product types for `Primcodable`. -/
def encodedRatCircuitEquiv :
    EncodedRatCircuit ≃
      ℕ × List (ℕ × ℕ) × List ℚ × List ℕ × List Nat.Partrec.Code where
  toFun e := (e.numNodes, e.edges, e.initVals, e.outputs, e.nodeCodes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableEncodedRatCircuit : Primcodable EncodedRatCircuit :=
  Primcodable.ofEquiv _ encodedRatCircuitEquiv

namespace EncodedRatCircuit

/-- Underlying directed graph on `Fin e.numNodes` with `Adj u v ↔ (u.1, v.1) ∈ e.edges`. -/
def graph (e : EncodedRatCircuit) : Digraph (Fin e.numNodes) where
  Adj u v := (u.1, v.1) ∈ e.edges

/-- Totality predicate asserting that every node's partial-recursive transition code in `e` halts
on all encoded `(inNeighborStates, d)` pairs for `d : ℚ`. -/
def IsTotal (e : EncodedRatCircuit) : Prop :=
  ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℚ),
    ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom

theorem isTotal_def (e : EncodedRatCircuit) :
    e.IsTotal =
      ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℚ),
        ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom :=
  by rfl

@[grind =] theorem isTotal_iff (e : EncodedRatCircuit) :
    e.IsTotal ↔
      ∀ (i : Fin e.numNodes) (nbrs : List (ℕ × ℕ)) (d : ℚ),
        ((e.nodeCodes.getD i.1 Nat.Partrec.Code.zero).eval (Encodable.encode (nbrs, d))).Dom :=
  by rfl

/-- Realizes a total `EncodedRatCircuit` source code as a `CompCircuit (Fin e.numNodes) ℚ`. -/
noncomputable def toCompCircuit (e : EncodedRatCircuit) (he : e.IsTotal) :
    CompCircuit (Fin e.numNodes) ℚ where
  graph := e.graph
  init u := e.initVals.getD u.1 0
  nodeFun u st d :=
    Denumerable.ofNat ℚ
      (((e.nodeCodes.getD u.1 Nat.Partrec.Code.zero).eval
        (Encodable.encode (encodedInNeighborStates e.graph u st, d))).get
        (he u (encodedInNeighborStates e.graph u st) d))
  locality u s₁ s₂ _ h := by
    have hnbr : encodedInNeighborStates e.graph u s₁ = encodedInNeighborStates e.graph u s₂ :=
      encodedInNeighborStates_congr e.graph u h
    simp only [hnbr]
  outputNodes := {u | u.1 ∈ e.outputs}

@[simp, grind =] theorem toCompCircuit_graph (e : EncodedRatCircuit) (he : e.IsTotal) :
    (e.toCompCircuit he).graph = e.graph := by rfl

end EncodedRatCircuit

private def rawApproxNbrEval (f : ℚ → ℚ) (k : ℕ) (m : ℕ) : ℕ :=
  Denumerable.eqv ℚ ((approxRECompCircuit f k
    (Denumerable.ofNat Nat.Partrec.Code m.unpair.1)).nodeFun () (fun _ ↦ 0)
    (decodeRatEncodable m.unpair.2.unpair.2))

private lemma partrec_rawApproxNbrEval {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Nat.Partrec (fun m : ℕ ↦ Part.some (rawApproxNbrEval f k m)) := by
  have hc : Computable fun m : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code m.unpair.1 :=
    (Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair)
  have hx : Computable fun m : ℕ ↦ decodeRatEncodable m.unpair.2.unpair.2 :=
    computable_decodeRatEncodable.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
  exact Partrec.nat_iff.mp <| (Computable.encode (α := ℚ)).comp
    ((computable₂_approxRECompCircuit_nodeFun hf k).comp hc hx)

private noncomputable def compileApproxNbrCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) : Nat.Partrec.Code :=
  (Classical.choose (Nat.Partrec.Code.exists_code.mp (partrec_rawApproxNbrEval hf k))).curry
    (Encodable.encode c)

private lemma primrec_compileApproxNbrCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Primrec (compileApproxNbrCode hf k) :=
  Nat.Partrec.Code.primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.encode

private lemma eval_compileApproxNbrCode {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) (nbrs : List (ℕ × ℕ)) (d : ℚ) :
    (compileApproxNbrCode hf k c).eval (Encodable.encode (nbrs, d)) =
      Part.some (Denumerable.eqv ℚ ((approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) d)) := by
  have hc₀ :=
    Classical.choose_spec (Nat.Partrec.Code.exists_code.mp (partrec_rawApproxNbrEval hf k))
  have henc : Encodable.encode (nbrs, d) =
      Nat.pair (Encodable.encode nbrs) (Encodable.encode d) := rfl
  rw [compileApproxNbrCode, Nat.Partrec.Code.eval_curry, hc₀]
  simp [rawApproxNbrEval, henc, decodeRatEncodable_encode]

/-- Computable compiler mapping any `c : Nat.Partrec.Code` to a 1-node `EncodedRatCircuit`
source code realizing `approxRECompCircuit f k c` when `f : ℚ → ℚ` is computable. -/
noncomputable def compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) : EncodedRatCircuit where
  numNodes := 1
  edges := []
  initVals := [0]
  outputs := [0]
  nodeCodes := [compileApproxNbrCode hf k c]

@[simp, grind =] theorem numNodes_compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f)
    (k : ℕ) (c : Nat.Partrec.Code) :
    (compileApproxEncodedRatCircuit hf k c).numNodes = 1 := by rfl

theorem zero_lt_numNodes_compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f)
    (k : ℕ) (c : Nat.Partrec.Code) :
    0 < (compileApproxEncodedRatCircuit hf k c).numNodes := by
  rw [numNodes_compileApproxEncodedRatCircuit]
  decide

/-- `compileApproxEncodedRatCircuit hf k` is primitive recursive. -/
theorem primrec_compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Primrec (compileApproxEncodedRatCircuit hf k) := by
  have hcodes : _root_.Primrec fun c : Nat.Partrec.Code ↦ [compileApproxNbrCode hf k c] :=
    _root_.Primrec.list_cons.comp (primrec_compileApproxNbrCode hf k)
      (_root_.Primrec.const ([] : List Nat.Partrec.Code))
  have htuple : _root_.Primrec fun c : Nat.Partrec.Code ↦
      ((1 : ℕ), ([] : List (ℕ × ℕ)), ([0] : List ℚ), ([0] : List ℕ),
        [compileApproxNbrCode hf k c]) :=
    (_root_.Primrec.const 1).pair <|
      (_root_.Primrec.const ([] : List (ℕ × ℕ))).pair <|
        (_root_.Primrec.const ([0] : List ℚ)).pair <|
          (_root_.Primrec.const ([0] : List ℕ)).pair hcodes
  have hsymm : _root_.Primrec encodedRatCircuitEquiv.symm :=
    _root_.Primrec.encode_iff.mp _root_.Primrec.encode
  exact (hsymm.comp htuple).of_eq fun _ ↦ rfl

/-- `compileApproxEncodedRatCircuit hf k` is computable under standard Lean axioms. -/
theorem computable_compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f) (k : ℕ) :
    Computable (compileApproxEncodedRatCircuit hf k) :=
  (primrec_compileApproxEncodedRatCircuit hf k).to_comp

/-- For every `c`, `compileApproxEncodedRatCircuit hf k c` is total over `ℚ`. -/
theorem isTotal_compileApproxEncodedRatCircuit {f : ℚ → ℚ} (hf : Computable f) (k : ℕ)
    (c : Nat.Partrec.Code) : (compileApproxEncodedRatCircuit hf k c).IsTotal := by
  intro i nbrs d
  have hi : i.1 < 1 := (numNodes_compileApproxEncodedRatCircuit hf k c) ▸ i.2
  rcases i with ⟨_ | k', _⟩
  · change ((compileApproxNbrCode hf k c).eval (Encodable.encode (nbrs, d))).Dom
    rw [eval_compileApproxNbrCode]; trivial
  · simp only at hi; omega

/-- Single-symbol broadcast execution of `compileApproxEncodedRatCircuit hf k c` at its unique
output node `0` coincides identically with `approxRECompCircuit f k c` on every `x : ℚ` under
standard Lean axioms. -/
theorem compileApproxEncodedRatCircuit_runBroadcast_singleton {f : ℚ → ℚ} (hf : Computable f)
    (k : ℕ) (c : Nat.Partrec.Code) (x : ℚ) :
    ((compileApproxEncodedRatCircuit hf k c).toCompCircuit
      (isTotal_compileApproxEncodedRatCircuit hf k c)).runBroadcast [x]
        ⟨0, zero_lt_numNodes_compileApproxEncodedRatCircuit hf k c⟩ =
      (approxRECompCircuit f k c).runBroadcast [x] () := by
  rw [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply,
    approxRECompCircuit_runBroadcast_singleton]
  have hget : (((compileApproxEncodedRatCircuit hf k c).nodeCodes.getD 0
      Nat.Partrec.Code.zero).eval
      (Encodable.encode (encodedInNeighborStates
        (compileApproxEncodedRatCircuit hf k c).graph
        ⟨0, zero_lt_numNodes_compileApproxEncodedRatCircuit hf k c⟩
        ((compileApproxEncodedRatCircuit hf k c).toCompCircuit
          (isTotal_compileApproxEncodedRatCircuit hf k c)).init, x))).get
      (isTotal_compileApproxEncodedRatCircuit hf k c
        ⟨0, zero_lt_numNodes_compileApproxEncodedRatCircuit hf k c⟩ _ x) =
      Denumerable.eqv ℚ ((approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x) := by
    apply Part.get_eq_of_mem
    rw [show (compileApproxEncodedRatCircuit hf k c).nodeCodes.getD 0 Nat.Partrec.Code.zero =
      compileApproxNbrCode hf k c from rfl, eval_compileApproxNbrCode]
    exact Part.mem_some _
  change Denumerable.ofNat ℚ _ = (approxRECompCircuit f k c).nodeFun () (fun _ ↦ 0) x
  rw [hget]
  exact (Denumerable.eqv ℚ).symm_apply_apply _

/-- General multi-node undecidability of $(k, f)$-Approximate Reverse Engineering (Appendix B,
Theorem 5): for every computable function `f : ℚ → ℚ` (`hf : Computable f`) and every `1 ≤ k`,
there is no computable decision procedure `A : EncodedRatCircuit → Bool` that, given an arbitrary
total multi-node rational circuit `e` with single designated output node `o`, decides whether
`e` computes a `k`-approximation of `f` under standard Lean axioms. -/
theorem not_exists_computable_approxRE_encodedCircuit_agent {f : ℚ → ℚ} (hf : Computable f)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ A : EncodedRatCircuit → Bool, Computable A ∧
      ∀ (e : EncodedRatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        (A e = true ↔ (e.toCompCircuit he).ComputesKApproximation o k f) := by
  rintro ⟨A, hA, hspec⟩
  refine not_computablePred_approxRE f hk
    (computablePred_of_bool_alt (hA.comp (computable_compileApproxEncodedRatCircuit hf k))
      fun c ↦ ?_)
  rw [hspec (compileApproxEncodedRatCircuit hf k c)
    (isTotal_compileApproxEncodedRatCircuit hf k c)
    ⟨0, zero_lt_numNodes_compileApproxEncodedRatCircuit hf k c⟩ rfl]
  simp only [CompCircuit.computesKApproximation_iff, isKApproximation_iff,
    compileApproxEncodedRatCircuit_runBroadcast_singleton]

/-- Non-vacuity witness for multi-node Theorem 5 showing `Computable A` is genuinely
indispensable: without computability, a classical oracle `A : EncodedRatCircuit → Bool` decides
`ComputesKApproximation` across all total multi-node rational circuits `e`. -/
theorem exists_noncomputable_approxRE_encodedCircuit_agent (f : ℚ → ℚ) (k : ℕ) :
    ∃ A : EncodedRatCircuit → Bool,
      ∀ (e : EncodedRatCircuit) (he : e.IsTotal) (o : Fin e.numNodes),
        e.outputs = [o.1] →
        (A e = true ↔ (e.toCompCircuit he).ComputesKApproximation o k f) := by
  classical
  refine ⟨fun e ↦ decide (∃ (he : e.IsTotal) (o : Fin e.numNodes),
    e.outputs = [o.1] ∧ (e.toCompCircuit he).ComputesKApproximation o k f), ?_⟩
  intro e he o ho
  simp only [decide_eq_true_eq]
  refine ⟨?_, fun h ↦ ⟨he, o, ho, h⟩⟩
  rintro ⟨he', o', ho', happrox⟩
  have ho_eq : o' = o := Fin.ext (List.cons.inj (ho'.symm.trans ho)).1
  subst ho_eq
  exact happrox

/-- Literal circuit from the proof of Theorem 5 (`ITCS_Submission.tex:706`), which outputs
`k * f x + 1` (without taking `|f x|`) when `c` accepts `(Denumerable.eqv ℚ x).unpair.1` in
`(Denumerable.eqv ℚ x).unpair.2` steps, and `f x` otherwise. -/
def paperApproxREProofCircuit (f : ℚ → ℚ) (k : ℕ) (c : Nat.Partrec.Code) : CompCircuit Unit ℚ where
  graph := Digraph.emptyDigraph Unit
  init _ := 0
  nodeFun _ _ x :=
    if (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 c
        (Denumerable.eqv ℚ x).unpair.1).isSome then (k : ℚ) * f x + 1 else f x
  locality _ _ _ _ _ := rfl
  outputNodes := Set.univ

/-- Compiling counterexample directly against `paperApproxREProofCircuit`: for the constant
computable negative function `f := fun _ ↦ (-1 / 2 : ℚ)`, scaling factor `k = 1`, and the
always-halting code `c = Nat.Partrec.Code.zero` (whose accepted language `Set.univ` is nonempty),
`paperApproxREProofCircuit` outputs either `1 * (-1 / 2) + 1 = 1 / 2` or `-1 / 2` on every input,
so `|(paperApproxREProofCircuit f 1 c).runBroadcast [x] ()| = 1 / 2 = |f x|` identically, and the
literal construction still satisfies `ComputesKApproximation () 1 f` despite `codeAcceptedLanguage c
≠ ∅` (and likewise for `f = id, k = 2`, at `x = -1`, `|2 * (-1) + 1| = 1 ∈ [1 / 2, 2]`). -/
theorem paperApproxREProofCircuit_sign_counterexample :
    let f : ℚ → ℚ := fun _ ↦ (-1 / 2 : ℚ)
    let c : Nat.Partrec.Code := Nat.Partrec.Code.zero
    Computable f ∧
      codeAcceptedLanguage c ≠ ∅ ∧
      (paperApproxREProofCircuit f 1 c).ComputesKApproximation () 1 f ∧
      ((1 / (2 : ℚ)) * |id (-1 : ℚ)| ≤ |(2 : ℚ) * id (-1 : ℚ) + 1| ∧
        |(2 : ℚ) * id (-1 : ℚ) + 1| ≤ (2 : ℚ) * |id (-1 : ℚ)|) := by
  dsimp only
  refine ⟨Computable.const _, ?_, ⟨by decide, fun x ↦ ?_⟩, by norm_num⟩
  · rw [codeAcceptedLanguage_zero]
    exact Set.Nonempty.ne_empty ⟨0, Set.mem_univ 0⟩
  · dsimp only [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply,
      paperApproxREProofCircuit]
    cases h : (Nat.Partrec.Code.evaln (Denumerable.eqv ℚ x).unpair.2 Nat.Partrec.Code.zero
        (Denumerable.eqv ℚ x).unpair.1).isSome <;> norm_num [h]

end Papers.arxiv_2110_00889
