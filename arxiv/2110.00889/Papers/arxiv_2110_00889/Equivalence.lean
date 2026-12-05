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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Halting
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2110_00889.Defs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Computational Power of Computational Circuits

This file formalizes the computational equivalence and separation results for discrete-time
computational systems $\mathcal{C}$ from Section 4 and Appendix A of Gurushankar and Grover
(`arXiv:2110.00889v1`) across three regimes under standard Lean axioms:

1. **Finite alphabet $|\mathcal{S}| < \infty$**: Any `C : CompCircuit V S` over finite `V` and `S`
   is simulated by `CompCircuit.toDFA` and `CompCircuit.toBroadcastDFA` with regular languages
   (`CompCircuit.isRegular_toDFA_accepts`, `CompCircuit.isRegular_toBroadcastDFA_accepts`), and any
   `M : DFA Sigma Q` is simulated by `dfaToCompCircuit M` (`dfaToCompCircuit_accepts_iff`),
   witnessed on `parityDFA` (`parityDFA_simulation_nonvacuous`).
2. **Countably infinite alphabet $|\mathcal{S}| = \aleph_0$ and computable node functions**:
   Rational $\sigma$-processor networks (`SigmaProcessorNet`, `saturatedLinearSigmoid`,
   instantiated in `SigmaProcessorNet.saturatedSigmoidUnitNet`) embed into complete-digraph
   circuits both via per-node inputs (`SigmaProcessorNet.toCompCircuit_runPerNode_eq_run`) and via
   a net-independent binary-input broadcast encoding (`bitPairToRat`, `decodeBitPair`,
   `SigmaProcessorNet.toBinaryBroadcastCompCircuit_runBroadcast_eq_run`); any finite $n$-node
   circuit `CompCircuit (Fin n) S` with computable list-encoded node transitions has computable
   finite-string broadcast runs (`CompCircuit.computable_runBroadcast_fin`), `Computable₂`
   trajectories (`CompCircuit.computable₂_stateAtBroadcast_fin`), and `Partrec` first-nonzero
   output on zero-padded finite input strings
   (`CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin`,
   `CompCircuit.partrec_firstNonzeroOutputAt_fin`); and Turing completeness is proved directly on
   `S = ℕ` (without axiomatizing Siegelmann–Sontag) by simulating every `c : Nat.Partrec.Code` via
   the 3-node latched circuit `codeToCompCircuit c`
   (`map_pred_codeToCompCircuit_firstNonzeroOutputAt`,
   `map_pred_codeToCompCircuit_firstNonzeroOutputAt_singleton`,
   `map_pred_codeToCompCircuit_firstNonzeroOutputAt_const`, `codeIntervenedLanguage_empty`).
3. **Uncomputable node functions and super-Turing capability**: `haltingOracleNodeCircuit` has an
   uncomputable I/O map (`not_computable_haltingOracleNodeCircuit_io`,
   `not_partrec_haltingOracleNodeCircuit_io`).

## Main declarations

* `CompCircuit.toDFA`, `CompCircuit.toBroadcastDFA`, `CompCircuit.isRegular_toDFA_accepts`,
  `CompCircuit.isRegular_toBroadcastDFA_accepts`.
* `DFASymbol`, `dfaToCompGraph`, `dfaToCompCircuit`,
  `dfaToCompCircuit_runBroadcast_append_singleton`, `dfaToCompCircuit_runBroadcast_fin_blank_none`,
  `dfaToCompCircuit_accepts_iff`, `parityDFA`, `parityDFA_simulation_nonvacuous`.
* `saturatedLinearSigmoid`, `SigmaProcessorNet`, `SigmaProcessorNet.toCompCircuit`,
  `SigmaProcessorNet.toCompCircuit_runPerNode_eq_run`, `bitPairToRat`, `decodeBitPair`,
  `SigmaProcessorNet.toBinaryBroadcastCompCircuit`,
  `SigmaProcessorNet.toBinaryBroadcastCompCircuit_runBroadcast_eq_run`,
  `SigmaProcessorNet.saturatedSigmoidUnitNet`,
  `SigmaProcessorNet.saturatedSigmoidUnitNet_runPerNode_nonvacuous`.
* `CompCircuit.computable_runBroadcast_fin`,
  `CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin`,
  `CompCircuit.computable₂_ofFn_stateAtBroadcast_fin`,
  `CompCircuit.computable₂_stateAtBroadcast_fin`, `CompCircuit.partrec_firstNonzeroOutputAt_fin`.
* `codeToCompCircuit`, `primrec₂_codeToCompCircuit_nodeFun`,
  `computable₂_codeToCompCircuit_nodeFun`, `computable₂_codeToCompCircuit_nodeFun_list`,
  `codeToCompCircuit_firstNonzeroOutputAt_two`, `map_pred_codeToCompCircuit_firstNonzeroOutputAt`,
  `map_pred_codeToCompCircuit_firstNonzeroOutputAt_singleton`,
  `map_pred_codeToCompCircuit_firstNonzeroOutputAt_const`, `codeIntervenedLanguage`,
  `codeIntervenedLanguage_empty`, `codeIntervenedLanguage_of_card_eq_zero`.
* `singleNodeFuncCircuit`, `haltingOracleFun`, `haltingOracleNodeCircuit`,
  `not_computable_haltingOracleNodeCircuit_io`, `not_partrec_haltingOracleNodeCircuit_io`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 4, Theorem 1(1) (``, lines 423, 430–436): `CompCircuit.toDFA`,
    `CompCircuit.toBroadcastDFA`, `CompCircuit.mem_toDFA_accepts_iff`,
    `CompCircuit.isRegular_toDFA_accepts`, `dfaToCompCircuit_accepts_iff`.
  * Appendix A (`\section{Proof of Theorem~\ref{thm:equivalence}.1}`, lines 640–668): `DFASymbol`,
    `dfaToCompGraph`, `dfaToCompInit`, `dfaToCompNodeFun`, `dfaToCompCircuit`,
    `dfaToCompCircuit_runBroadcast_append_singleton`,
    `dfaToCompCircuit_runBroadcast_fin_blank_none`, `dfaToCompCircuit_accepts_iff`.
  * Section 4, Theorem 1(2) (``, lines 325, 424, 438–441):
    `saturatedLinearSigmoid`, `SigmaProcessorNet`,
    `SigmaProcessorNet.toCompCircuit_runPerNode_eq_run`,
    `SigmaProcessorNet.toBinaryBroadcastCompCircuit_runBroadcast_eq_run`,
    `CompCircuit.computable_runBroadcast_fin`,
    `CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin`,
    `CompCircuit.computable₂_stateAtBroadcast_fin`, `CompCircuit.partrec_firstNonzeroOutputAt_fin`,
    `codeToCompCircuit`, `map_pred_codeToCompCircuit_firstNonzeroOutputAt`,
    `map_pred_codeToCompCircuit_firstNonzeroOutputAt_singleton`,
    `map_pred_codeToCompCircuit_firstNonzeroOutputAt_const`, `codeIntervenedLanguage_empty`,
    `codeIntervenedLanguage_of_card_eq_zero`.
  * Section 4, Theorem 1(3) (``, lines 425, 443): `singleNodeFuncCircuit`,
    `haltingOracleNodeCircuit`, `not_computable_haltingOracleNodeCircuit_io`,
    `not_partrec_haltingOracleNodeCircuit_io`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-! ### Simulating a Finite-Alphabet `CompCircuit` by a `DFA` -/

namespace CompCircuit

variable {V S : Type*}

/-- Deterministic finite automaton simulating `C : CompCircuit V S` under per-node input vectors
`inp : V → S`, with state space `V → S`, initial state `C.init`, transition `C.stepPerNode`, and
accepting states `{s | s o = acceptVal}` at designated output node `o`. -/
def toDFA (C : CompCircuit V S) (o : V) (acceptVal : S) : DFA (V → S) (V → S) where
  step := C.stepPerNode
  start := C.init
  accept := {s : V → S | s o = acceptVal}

@[simp, grind =] theorem toDFA_step (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toDFA o acceptVal).step = C.stepPerNode := by rfl
@[simp, grind =] theorem toDFA_start (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toDFA o acceptVal).start = C.init := by rfl
@[simp, grind =] theorem toDFA_accept (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toDFA o acceptVal).accept = {s : V → S | s o = acceptVal} := by rfl
@[simp, grind =] theorem toDFA_eval (C : CompCircuit V S) (o : V) (acceptVal : S)
    (w : List (V → S)) : (C.toDFA o acceptVal).eval w = C.runPerNode w := (C.runPerNode_def w).symm

/-- `C.toDFA o acceptVal` accepts `w` iff node `o` of `C` stores `acceptVal` after processing
`w`. -/
@[simp, grind =] theorem mem_toDFA_accepts_iff (C : CompCircuit V S) (o : V) (acceptVal : S)
    (w : List (V → S)) : w ∈ (C.toDFA o acceptVal).accepts ↔ C.runPerNode w o = acceptVal := by
  simp [DFA.mem_accepts]

/-- When `V` and `S` are finite, `(C.toDFA o acceptVal).accepts` is regular under standard Lean
axioms. -/
theorem isRegular_toDFA_accepts [Finite V] [Finite S] (C : CompCircuit V S) (o : V)
    (acceptVal : S) : (C.toDFA o acceptVal).accepts.IsRegular := by
  cases nonempty_fintype V; cases nonempty_fintype S; classical
  exact Language.isRegular_iff.mpr ⟨V → S, inferInstance, C.toDFA o acceptVal, rfl⟩

/-- Deterministic finite automaton simulating `C : CompCircuit V S` under broadcast input symbols
`d : S`, with state space `V → S`, initial state `C.init`, transition `C.stepBroadcast`, and
accepting states `{s | s o = acceptVal}` at designated output node `o`. -/
def toBroadcastDFA (C : CompCircuit V S) (o : V) (acceptVal : S) : DFA S (V → S) where
  step := C.stepBroadcast
  start := C.init
  accept := {s : V → S | s o = acceptVal}

@[simp, grind =] theorem toBroadcastDFA_step (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toBroadcastDFA o acceptVal).step = C.stepBroadcast := by rfl
@[simp, grind =] theorem toBroadcastDFA_start (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toBroadcastDFA o acceptVal).start = C.init := by rfl
@[simp, grind =] theorem toBroadcastDFA_accept (C : CompCircuit V S) (o : V) (acceptVal : S) :
    (C.toBroadcastDFA o acceptVal).accept = {s : V → S | s o = acceptVal} := by rfl
@[simp, grind =] theorem toBroadcastDFA_eval (C : CompCircuit V S) (o : V) (acceptVal : S)
    (w : List S) : (C.toBroadcastDFA o acceptVal).eval w = C.runBroadcast w :=
  (C.runBroadcast_def w).symm

/-- `C.toBroadcastDFA o acceptVal` accepts `w` iff node `o` of `C` stores `acceptVal` after
processing `w`. -/
@[simp, grind =] theorem mem_toBroadcastDFA_accepts_iff (C : CompCircuit V S) (o : V)
    (acceptVal : S) (w : List S) :
    w ∈ (C.toBroadcastDFA o acceptVal).accepts ↔ C.runBroadcast w o = acceptVal := by
  simp [DFA.mem_accepts]

/-- When `V` and `S` are finite, `(C.toBroadcastDFA o acceptVal).accepts` is regular under standard
Lean axioms. -/
theorem isRegular_toBroadcastDFA_accepts [Finite V] [Finite S] (C : CompCircuit V S) (o : V)
    (acceptVal : S) : (C.toBroadcastDFA o acceptVal).accepts.IsRegular := by
  cases nonempty_fintype V; cases nonempty_fintype S; classical
  exact Language.isRegular_iff.mpr ⟨V → S, inferInstance, C.toBroadcastDFA o acceptVal, rfl⟩

end CompCircuit

/-! ### Simulating a `DFA` by a Finite-Alphabet `CompCircuit` -/

/-- Augmented node alphabet $\mathcal{S} = \Sigma \cup \{\mathrm{start}, \mathrm{fin},
\mathrm{blank}, 0, 1\}$ used to simulate a deterministic finite automaton over `Sigma`. -/
inductive DFASymbol (Sigma : Type*)
  /-- An input symbol $d \in \Sigma$. -/
  | sym (d : Sigma)
  /-- Initial marker stored at the start state node $s_0$ at time $t = 0$. -/
  | start
  /-- End-of-input marker broadcast after the input string has been read. -/
  | fin
  /-- Blank marker stored at all inactive state nodes. -/
  | blank
  /-- Rejecting output value $0$ emitted by the output node $o$. -/
  | zero
  /-- Accepting output value $1$ emitted by the output node $o$. -/
  | one
  deriving DecidableEq

namespace DFASymbol

variable {Sigma : Type*}

/-- The zero symbol of `DFASymbol Sigma` is `.zero`. -/
instance instZero : Zero (DFASymbol Sigma) := ⟨.zero⟩
@[simp, grind =] theorem zero_def : (0 : DFASymbol Sigma) = .zero := by rfl

/-- Explicit equivalence between `DFASymbol Sigma` and `Sigma ⊕ Fin 5`. -/
def equivSumFin5 (Sigma : Type*) : DFASymbol Sigma ≃ Sigma ⊕ Fin 5 where
  toFun
    | .sym d => .inl d | .start => .inr 0 | .fin => .inr 1
    | .blank => .inr 2 | .zero => .inr 3 | .one => .inr 4
  invFun
    | .inl d => .sym d | .inr ⟨0, _⟩ => .start | .inr ⟨1, _⟩ => .fin
    | .inr ⟨2, _⟩ => .blank | .inr ⟨3, _⟩ => .zero | .inr ⟨_ + 4, _⟩ => .one
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with d | ⟨_ | _ | _ | _ | _ | i, hi⟩ <;> first | rfl | omega

/-- `DFASymbol Sigma` is finite whenever `Sigma` is finite. -/
instance instFintype [Fintype Sigma] : Fintype (DFASymbol Sigma) :=
  Fintype.ofEquiv (Sigma ⊕ Fin 5) (equivSumFin5 Sigma).symm

/-- Cardinality of `DFASymbol Sigma` over a finite alphabet `Sigma`. -/
@[simp] theorem card_dfaSymbol [Fintype Sigma] :
    Fintype.card (DFASymbol Sigma) = Fintype.card Sigma + 5 := by
  rw [Fintype.card_congr (equivSumFin5 Sigma), Fintype.card_sum, Fintype.card_fin]

end DFASymbol

section DFAToCompCircuit

variable {Sigma Q : Type*}

/-- Directed graph on `Option Q` (`some q` for state nodes and `none` for output node $o$)
underlying the computational circuit simulating `M : DFA Sigma Q`. -/
def dfaToCompGraph (M : DFA Sigma Q) : Digraph (Option Q) where
  Adj
    | some s, some t => (∃ d : Sigma, M.step s d = t) ∨ s = t
    | some s, none => s ∈ M.accept
    | none, none => True
    | none, some _ => False

@[simp, grind =] theorem dfaToCompGraph_adj_some_some (M : DFA Sigma Q) (s t : Q) :
    (dfaToCompGraph M).Adj (some s) (some t) ↔ (∃ d : Sigma, M.step s d = t) ∨ s = t := by rfl
@[simp, grind =] theorem dfaToCompGraph_adj_some_none (M : DFA Sigma Q) (s : Q) :
    (dfaToCompGraph M).Adj (some s) none ↔ s ∈ M.accept := by rfl

/-- Every node in `dfaToCompGraph M` has a self-loop. -/
theorem dfaToCompGraph_adj_refl (M : DFA Sigma Q) (v : Option Q) :
    (dfaToCompGraph M).Adj v v := by cases v with | none => trivial | some _ => exact Or.inr rfl

/-- Initial state of `dfaToCompCircuit M`: `some M.start` stores `.start`, and all other nodes store
`.blank`. -/
def dfaToCompInit [DecidableEq Q] (M : DFA Sigma Q) : Option Q → DFASymbol Sigma
  | some q => if q = M.start then .start else .blank
  | none => .blank

@[simp, grind =] theorem dfaToCompInit_some [DecidableEq Q] (M : DFA Sigma Q) (q : Q) :
    dfaToCompInit M (some q) = if q = M.start then .start else .blank := by rfl
@[simp, grind =] theorem dfaToCompInit_none [DecidableEq Q] (M : DFA Sigma Q) :
    dfaToCompInit M none = .blank := by rfl

/-- Node transition function of the computational circuit simulating `M : DFA Sigma Q`:
* Each state node `some s` outputs `d` if `s = M.start` and its stored value is `.start`, or if some
  predecessor state `j` stores `.sym a` with `M.step j a = s`; otherwise `.blank`.
* Output node `none` outputs `.one` if some `j ∈ M.accept` stores `.fin`, and `.zero` otherwise. -/
noncomputable def dfaToCompNodeFun (M : DFA Sigma Q) :
    Option Q → (Option Q → DFASymbol Sigma) → DFASymbol Sigma → DFASymbol Sigma
  | some s, st, d => by
    classical
    exact if st (some s) = .start ∧ s = M.start then d
      else if ∃ j : Q, ∃ a : Sigma, st (some j) = .sym a ∧ M.step j a = s then d else .blank
  | none, st, _ => by
    classical
    exact if ∃ j : Q, j ∈ M.accept ∧ st (some j) = .fin then .one else .zero

private lemma dfaToCompNodeFun_some (M : DFA Sigma Q) (s : Q) (st : Option Q → DFASymbol Sigma)
    (d : DFASymbol Sigma) : dfaToCompNodeFun M (some s) st d = by
      classical
      exact if st (some s) = .start ∧ s = M.start then d
        else if ∃ j : Q, ∃ a : Sigma, st (some j) = .sym a ∧ M.step j a = s then d
        else .blank := by rfl

private lemma dfaToCompNodeFun_none (M : DFA Sigma Q) (st : Option Q → DFASymbol Sigma)
    (d : DFASymbol Sigma) : dfaToCompNodeFun M none st d = by
      classical
      exact if ∃ j : Q, j ∈ M.accept ∧ st (some j) = .fin then .one else .zero := by rfl

/-- Graph-locality of `dfaToCompNodeFun M` with respect to `dfaToCompGraph M` under standard Lean
axioms. -/
theorem dfaToCompNodeFun_locality (M : DFA Sigma Q) (i : Option Q)
    (s₁ s₂ : Option Q → DFASymbol Sigma) (d : DFASymbol Sigma)
    (h : ∀ j, (dfaToCompGraph M).Adj j i ∨ j = i → s₁ j = s₂ j) :
    dfaToCompNodeFun M i s₁ d = dfaToCompNodeFun M i s₂ d := by
  classical
  cases i with
  | some s =>
    have hs : s₁ (some s) = s₂ (some s) := h (some s) (Or.inr rfl)
    have hex : (∃ j : Q, ∃ a : Sigma, s₁ (some j) = .sym a ∧ M.step j a = s) ↔
        (∃ j : Q, ∃ a : Sigma, s₂ (some j) = .sym a ∧ M.step j a = s) :=
      exists_congr fun j ↦ exists_congr fun a ↦ and_congr_left fun hstep ↦ by
        rw [h (some j) (Or.inl (Or.inl ⟨a, hstep⟩))]
    simp only [dfaToCompNodeFun_some, hs, hex]
  | none =>
    have hex : (∃ j : Q, j ∈ M.accept ∧ s₁ (some j) = .fin) ↔
        (∃ j : Q, j ∈ M.accept ∧ s₂ (some j) = .fin) :=
      exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [h (some j) (Or.inl hj)]
    simp only [dfaToCompNodeFun_none, hex]

/-- Computational circuit simulating `M : DFA Sigma Q` over `Option Q` and `DFASymbol Sigma` with
designated output node `none`. -/
noncomputable def dfaToCompCircuit [DecidableEq Q] (M : DFA Sigma Q) :
    CompCircuit (Option Q) (DFASymbol Sigma) where
  graph := dfaToCompGraph M
  init := dfaToCompInit M
  nodeFun := dfaToCompNodeFun M
  locality := dfaToCompNodeFun_locality M
  outputNodes := {none}

@[simp, grind =] theorem dfaToCompCircuit_graph [DecidableEq Q] (M : DFA Sigma Q) :
    (dfaToCompCircuit M).graph = dfaToCompGraph M := by rfl
@[simp, grind =] theorem dfaToCompCircuit_init [DecidableEq Q] (M : DFA Sigma Q) :
    (dfaToCompCircuit M).init = dfaToCompInit M := by rfl
@[simp, grind =] theorem dfaToCompCircuit_nodeFun [DecidableEq Q] (M : DFA Sigma Q) :
    (dfaToCompCircuit M).nodeFun = dfaToCompNodeFun M := by rfl
@[simp, grind =] theorem dfaToCompCircuit_outputNodes [DecidableEq Q] (M : DFA Sigma Q) :
    (dfaToCompCircuit M).outputNodes = {none} := by rfl

private lemma dfaToCompCircuit_stepBroadcast_init_some [DecidableEq Q] (M : DFA Sigma Q)
    (d : DFASymbol Sigma) (s : Q) :
    (dfaToCompCircuit M).stepBroadcast (dfaToCompCircuit M).init d (some s) =
      if s = M.start then d else .blank := by
  classical
  simp only [CompCircuit.stepBroadcast_apply, dfaToCompCircuit_nodeFun, dfaToCompCircuit_init,
    dfaToCompNodeFun_some, dfaToCompInit_some]
  have hno_sym : ¬ ∃ j : Q, ∃ a : Sigma,
      (if j = M.start then DFASymbol.start else .blank) = .sym a ∧ M.step j a = s := by
    rintro ⟨j, a, hj, -⟩; split_ifs at hj
  by_cases hs : s = M.start <;> simp [hs, hno_sym]

private lemma dfaToCompCircuit_stepBroadcast_some_of_active [DecidableEq Q] (M : DFA Sigma Q)
    {st : Option Q → DFASymbol Sigma} {q : Q} {a : Sigma}
    (hst : ∀ s : Q, st (some s) = if s = q then .sym a else .blank) (d : DFASymbol Sigma) (s : Q) :
    (dfaToCompCircuit M).stepBroadcast st d (some s) = if s = M.step q a then d else .blank := by
  classical
  simp only [CompCircuit.stepBroadcast_apply, dfaToCompCircuit_nodeFun, dfaToCompNodeFun_some]
  have hnot_start : ¬ (st (some s) = .start ∧ s = M.start) := by
    rw [hst s]; rintro ⟨h1, -⟩; split_ifs at h1
  have hex_iff :
      (∃ j : Q, ∃ a' : Sigma, st (some j) = .sym a' ∧ M.step j a' = s) ↔ s = M.step q a := by
    refine ⟨?_, fun hs ↦ ⟨q, a, by simp [hst q], hs.symm⟩⟩
    rintro ⟨j, a', hj, hstep⟩; rw [hst j] at hj
    by_cases hjq : j = q
    · subst hjq; simp only [↓reduceIte, DFASymbol.sym.injEq] at hj; subst hj; exact hstep.symm
    · simp [hjq] at hj
  simp [hnot_start, hex_iff]

private lemma dfaToCompCircuit_stepBroadcast_none_of_fin [DecidableEq Q] (M : DFA Sigma Q)
    {st : Option Q → DFASymbol Sigma} {q : Q} [Decidable (q ∈ M.accept)]
    (hst : ∀ s : Q, st (some s) = if s = q then .fin else .blank) (d : DFASymbol Sigma) :
    (dfaToCompCircuit M).stepBroadcast st d none =
      if q ∈ M.accept then DFASymbol.one else DFASymbol.zero := by
  classical
  simp only [CompCircuit.stepBroadcast_apply, dfaToCompCircuit_nodeFun, dfaToCompNodeFun_none]
  have hex_iff : (∃ j : Q, j ∈ M.accept ∧ st (some j) = .fin) ↔ q ∈ M.accept := by
    refine ⟨?_, fun hq ↦ ⟨q, hq, by simp [hst q]⟩⟩
    rintro ⟨j, hj, hfin⟩; rw [hst j] at hfin
    by_cases hjq : j = q
    · rwa [← hjq]
    · simp [hjq] at hfin
  by_cases hq : q ∈ M.accept <;> simp [hex_iff, hq]

/-- Multi-step active-state invariant of `dfaToCompCircuit M`: after feeding `w.map DFASymbol.sym`
followed by `d`, node `some (M.eval w)` stores `d` and every other `some s` stores `.blank` under
standard Lean axioms. -/
theorem dfaToCompCircuit_runBroadcast_append_singleton [DecidableEq Q] (M : DFA Sigma Q)
    (w : List Sigma) (d : DFASymbol Sigma) (s : Q) :
    (dfaToCompCircuit M).runBroadcast (w.map DFASymbol.sym ++ [d]) (some s) =
      if s = M.eval w then d else .blank := by
  induction w using List.reverseRecOn generalizing d s with
  | nil =>
    rw [List.map_nil, List.nil_append, CompCircuit.runBroadcast_singleton]
    exact dfaToCompCircuit_stepBroadcast_init_some M d s
  | append_singleton w a ih =>
    rw [List.map_append, List.map_singleton, List.append_assoc,
      ← List.singleton_append, ← List.append_assoc, CompCircuit.runBroadcast_append_singleton,
      DFA.eval_append_singleton]
    exact dfaToCompCircuit_stepBroadcast_some_of_active M (fun q ↦ ih (.sym a) q) d s

/-- After feeding `w.map DFASymbol.sym ++ [.fin]`, node `some (M.eval w)` stores `.fin` and every
other `some s` stores `.blank`. -/
theorem dfaToCompCircuit_runBroadcast_fin_some [DecidableEq Q] (M : DFA Sigma Q) (w : List Sigma)
    (s : Q) : (dfaToCompCircuit M).runBroadcast (w.map DFASymbol.sym ++ [.fin]) (some s) =
      if s = M.eval w then .fin else .blank :=
  dfaToCompCircuit_runBroadcast_append_singleton M w .fin s

/-- After feeding `w.map DFASymbol.sym ++ [.fin, .blank]`, output node `none` of
`dfaToCompCircuit M` stores `.one` if `w ∈ M.accepts` and `.zero` otherwise under standard Lean
axioms. -/
theorem dfaToCompCircuit_runBroadcast_fin_blank_none [DecidableEq Q] (M : DFA Sigma Q)
    (w : List Sigma) [Decidable (w ∈ M.accepts)] :
    (dfaToCompCircuit M).runBroadcast (w.map DFASymbol.sym ++ [.fin, .blank]) none =
      if w ∈ M.accepts then DFASymbol.one else DFASymbol.zero := by
  classical
  have happ : w.map DFASymbol.sym ++ [DFASymbol.fin, .blank] =
      (w.map DFASymbol.sym ++ [.fin]) ++ [.blank] := by simp
  rw [happ, CompCircuit.runBroadcast_append_singleton,
    dfaToCompCircuit_stepBroadcast_none_of_fin M (dfaToCompCircuit_runBroadcast_fin_some M w)
      .blank, ← DFA.mem_accepts]
  by_cases hw : w ∈ M.accepts <;> simp [hw]

/-- Output node `none` of `dfaToCompCircuit M` outputs `.one` after processing
`w.map DFASymbol.sym ++ [.fin, .blank]` iff `M` accepts `w` under standard Lean axioms. -/
@[grind =] theorem dfaToCompCircuit_accepts_iff [DecidableEq Q] (M : DFA Sigma Q) (w : List Sigma) :
    (dfaToCompCircuit M).runBroadcast (w.map DFASymbol.sym ++ [.fin, .blank]) none = .one ↔
      w ∈ M.accepts := by
  classical
  rw [dfaToCompCircuit_runBroadcast_fin_blank_none]; split_ifs with h <;> simp [h]

/-- Concrete 2-state parity deterministic finite automaton over `Bool` accepting binary words with
an odd number of `true` symbols. -/
def parityDFA : DFA Bool Bool where
  step q b := bne q b
  start := false
  accept := {true}

/-- Non-vacuity witness on `parityDFA`: `[true, false, true, true]` is accepted (`none` outputs
`.one`), whereas `[true, true]` is rejected (`none` outputs `.zero`). -/
theorem parityDFA_simulation_nonvacuous :
    [true, false, true, true] ∈ parityDFA.accepts ∧
    (dfaToCompCircuit parityDFA).runBroadcast
      ([true, false, true, true].map DFASymbol.sym ++ [.fin, .blank]) none = .one ∧
    [true, true] ∉ parityDFA.accepts ∧
    (dfaToCompCircuit parityDFA).runBroadcast
      ([true, true].map DFASymbol.sym ++ [.fin, .blank]) none = .zero := by
  have hodd : [true, false, true, true] ∈ parityDFA.accepts := by
    change parityDFA.eval [true, false, true, true] = true; decide
  have heven : [true, true] ∉ parityDFA.accepts := by
    change parityDFA.eval [true, true] ≠ true; decide
  refine ⟨hodd, (dfaToCompCircuit_accepts_iff parityDFA _).mpr hodd, heven, ?_⟩
  classical
  rw [dfaToCompCircuit_runBroadcast_fin_blank_none]
  exact ite_eq_right_iff.mpr fun h ↦ (heven h).elim

end DFAToCompCircuit

/-! ### Siegelmann–Sontag $\sigma$-Processor Networks & Multi-Node Turing Equivalence -/

/-- Saturated linear sigmoid activation $\sigma : \mathbb{Q} \to \mathbb{Q}$ defined by
$\sigma(x) = \max(0, \min(1, x))$. -/
def saturatedLinearSigmoid (x : ℚ) : ℚ := max 0 (min 1 x)
theorem saturatedLinearSigmoid_def (x : ℚ) : saturatedLinearSigmoid x = max 0 (min 1 x) := by rfl

@[simp, grind =] theorem saturatedLinearSigmoid_of_le_zero {x : ℚ} (hx : x ≤ 0) :
    saturatedLinearSigmoid x = 0 := by
  rw [saturatedLinearSigmoid, min_eq_right (hx.trans zero_le_one), max_eq_left hx]
@[simp, grind =] theorem saturatedLinearSigmoid_of_ge_one {x : ℚ} (hx : 1 ≤ x) :
    saturatedLinearSigmoid x = 1 := by
  rw [saturatedLinearSigmoid, min_eq_left hx, max_eq_right zero_le_one]
@[simp, grind =] theorem saturatedLinearSigmoid_of_mem_Icc {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    saturatedLinearSigmoid x = x := by
  rw [saturatedLinearSigmoid, min_eq_right hx1, max_eq_right hx0]

/-- `saturatedLinearSigmoid` is nonnegative on all rational inputs. -/
theorem saturatedLinearSigmoid_nonneg (x : ℚ) : 0 ≤ saturatedLinearSigmoid x :=
  le_max_left 0 (min 1 x)
/-- `saturatedLinearSigmoid` is bounded above by `1` on all rational inputs. -/
theorem saturatedLinearSigmoid_le_one (x : ℚ) : saturatedLinearSigmoid x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 x)

/-- Rational $\sigma$-processor network $\mathcal{N}_\sigma$ on $N$ processors, specified by weight
matrix $A \in \mathbb{Q}^{N \times N}$, input weights $b, b' \in \mathbb{Q}^N$, bias
$c \in \mathbb{Q}^N$, and activation $\sigma : \mathbb{Q} \to \mathbb{Q}$. -/
@[ext]
structure SigmaProcessorNet (N : ℕ) where
  /-- Recurrent weight matrix $A \in \mathbb{Q}^{N \times N}$. -/
  A : Fin N → Fin N → ℚ
  /-- Data input weight vector $b \in \mathbb{Q}^N$. -/
  b : Fin N → ℚ
  /-- Validation input weight vector $b' \in \mathbb{Q}^N$. -/
  b' : Fin N → ℚ
  /-- Bias vector $c \in \mathbb{Q}^N$. -/
  c : Fin N → ℚ
  /-- Scalar activation function $\sigma : \mathbb{Q} \to \mathbb{Q}$. -/
  sigma : ℚ → ℚ

namespace SigmaProcessorNet

variable {N : ℕ}

/-- One synchronous update step of a $\sigma$-processor network upon receiving `(d, v) : ℚ × ℚ`. -/
def step (net : SigmaProcessorNet N) (x : Fin N → ℚ) (dv : ℚ × ℚ) : Fin N → ℚ :=
  fun i ↦ net.sigma ((∑ j : Fin N, net.A i j * x j) + dv.1 * net.b i + dv.2 * net.b' i + net.c i)
@[simp, grind =] theorem step_apply (net : SigmaProcessorNet N) (x : Fin N → ℚ) (dv : ℚ × ℚ)
    (i : Fin N) : net.step x dv i =
      net.sigma ((∑ j : Fin N, net.A i j * x j) + dv.1 * net.b i + dv.2 * net.b' i + net.c i) :=
  by rfl

/-- Multi-step execution of a $\sigma$-processor network from `x₀` across `w : List (ℚ × ℚ)`. -/
def run (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ) (w : List (ℚ × ℚ)) : Fin N → ℚ :=
  w.foldl net.step x₀
theorem run_def (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ) (w : List (ℚ × ℚ)) :
    net.run x₀ w = w.foldl net.step x₀ := by rfl
@[simp, grind =] theorem run_nil (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ) :
    net.run x₀ [] = x₀ := by rfl
@[simp, grind =] theorem run_singleton (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ) (dv : ℚ × ℚ) :
    net.run x₀ [dv] = net.step x₀ dv := by rfl
@[simp, grind =] theorem run_append (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (w₁ w₂ : List (ℚ × ℚ)) : net.run x₀ (w₁ ++ w₂) = w₂.foldl net.step (net.run x₀ w₁) :=
  List.foldl_append

/-- Per-node external input encoding mapping `(d, v) : ℚ × ℚ` to $i \mapsto d b_i + v b'_i$. -/
def encodeInput (net : SigmaProcessorNet N) (dv : ℚ × ℚ) : Fin N → ℚ :=
  fun i ↦ dv.1 * net.b i + dv.2 * net.b' i
@[simp, grind =] theorem encodeInput_apply (net : SigmaProcessorNet N) (dv : ℚ × ℚ) (i : Fin N) :
    net.encodeInput dv i = dv.1 * net.b i + dv.2 * net.b' i := by rfl

/-- Computational circuit on `Digraph.completeDigraph (Fin N)` over `ℚ` simulating `net` from `x₀`
with designated output nodes `outSet`. -/
def toCompCircuit (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) : CompCircuit (Fin N) ℚ where
  graph := Digraph.completeDigraph (Fin N)
  init := x₀
  nodeFun := fun i st inp_i ↦ net.sigma ((∑ j : Fin N, net.A i j * st j) + inp_i + net.c i)
  locality := fun _ _ _ _ h ↦ by
    congr 1; congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j (Or.inl trivial)]
  outputNodes := outSet

@[simp, grind =] theorem toCompCircuit_graph (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) :
    (net.toCompCircuit x₀ outSet).graph = Digraph.completeDigraph (Fin N) := by rfl
@[simp, grind =] theorem toCompCircuit_init (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) : (net.toCompCircuit x₀ outSet).init = x₀ := by rfl
@[simp, grind =] theorem toCompCircuit_outputNodes (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) : (net.toCompCircuit x₀ outSet).outputNodes = outSet := by rfl

/-- One per-node step of `net.toCompCircuit x₀ outSet` under `net.encodeInput dv` equals
`net.step`. -/
@[simp, grind =] theorem toCompCircuit_stepPerNode (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) (x : Fin N → ℚ) (dv : ℚ × ℚ) :
    (net.toCompCircuit x₀ outSet).stepPerNode x (net.encodeInput dv) = net.step x dv := by
  ext i; rw [CompCircuit.stepPerNode_apply]; simp [toCompCircuit, encodeInput, step, add_assoc]

private lemma foldl_toCompCircuit_stepPerNode_map (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) (w : List (ℚ × ℚ)) (st : Fin N → ℚ) :
    (w.map net.encodeInput).foldl (net.toCompCircuit x₀ outSet).stepPerNode st =
      w.foldl net.step st := by
  induction w generalizing st with
  | nil => rfl
  | cons dv w ih =>
    simp only [List.map_cons, List.foldl_cons, toCompCircuit_stepPerNode]; exact ih (net.step st dv)

/-- Running `net.toCompCircuit x₀ outSet` on `w.map net.encodeInput` produces `net.run x₀ w` under
standard Lean axioms. -/
@[simp, grind =] theorem toCompCircuit_runPerNode_eq_run (net : SigmaProcessorNet N)
    (x₀ : Fin N → ℚ) (outSet : Set (Fin N)) (w : List (ℚ × ℚ)) :
    (net.toCompCircuit x₀ outSet).runPerNode (w.map net.encodeInput) = net.run x₀ w := by
  rw [CompCircuit.runPerNode_def, toCompCircuit_init, run_def]
  exact net.foldl_toCompCircuit_stepPerNode_map x₀ outSet w x₀

/-- Concrete 1-node Siegelmann–Sontag `SigmaProcessorNet` using `saturatedLinearSigmoid` (identity
recurrent weight `1`, data weight `1`, validation weight `0`, bias `0`). -/
def saturatedSigmoidUnitNet : SigmaProcessorNet 1 where
  A := fun _ _ ↦ 1
  b := fun _ ↦ 1
  b' := fun _ ↦ 0
  c := fun _ ↦ 0
  sigma := saturatedLinearSigmoid

/-- Net-independent rational encoding of binary Siegelmann–Sontag data and validation bits
`(d, v) : Bool × Bool` as a single broadcast alphabet symbol in `{0, 1, 2, 3} ⊆ ℚ`. -/
def bitPairToRat (dv : Bool × Bool) : ℚ :=
  (if dv.1 then 1 else 0) + 2 * (if dv.2 then 1 else 0)

/-- Elementary decoder recovering `(d, v) ∈ {0, 1}² ⊆ ℚ × ℚ` from `bitPairToRat (d, v)`. -/
def decodeBitPair (q : ℚ) : ℚ × ℚ :=
  (if q = 1 ∨ q = 3 then 1 else 0, if q = 2 ∨ q = 3 then 1 else 0)

@[simp, grind =] theorem decodeBitPair_bitPairToRat (dv : Bool × Bool) :
    decodeBitPair (bitPairToRat dv) = (if dv.1 then 1 else 0, if dv.2 then 1 else 0) := by
  rcases dv with ⟨_ | _, _ | _⟩ <;> simp [bitPairToRat, decodeBitPair]
  norm_num

/-- Broadcast computational circuit on `Digraph.completeDigraph (Fin N)` over `ℚ` simulating `net`
on binary data/validation bit streams `(d, v) : Bool × Bool`, decoding `(d, v)` and computing
`d * net.b i + v * net.b' i` strictly inside each node's transition function `nodeFun i`. -/
def toBinaryBroadcastCompCircuit (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ)
    (outSet : Set (Fin N)) : CompCircuit (Fin N) ℚ where
  graph := Digraph.completeDigraph (Fin N)
  init := x₀
  nodeFun := fun i st inp ↦
    let dv := decodeBitPair inp
    net.sigma ((∑ j : Fin N, net.A i j * st j) + dv.1 * net.b i + dv.2 * net.b' i + net.c i)
  locality := fun i st₁ st₂ inp h ↦ by
    have hsum : (∑ j : Fin N, net.A i j * st₁ j) = ∑ j : Fin N, net.A i j * st₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [h j (Or.inl trivial)]
    dsimp only
    rw [hsum]
  outputNodes := outSet

@[simp, grind =] theorem toBinaryBroadcastCompCircuit_init (net : SigmaProcessorNet N)
    (x₀ : Fin N → ℚ) (outSet : Set (Fin N)) :
    (net.toBinaryBroadcastCompCircuit x₀ outSet).init = x₀ := by rfl

@[simp, grind =] theorem toBinaryBroadcastCompCircuit_stepBroadcast (net : SigmaProcessorNet N)
    (x₀ : Fin N → ℚ) (outSet : Set (Fin N)) (x : Fin N → ℚ) (dv : Bool × Bool) :
    (net.toBinaryBroadcastCompCircuit x₀ outSet).stepBroadcast x (bitPairToRat dv) =
      net.step x (if dv.1 then 1 else 0, if dv.2 then 1 else 0) := by
  ext i
  rw [CompCircuit.stepBroadcast_apply]
  simp [toBinaryBroadcastCompCircuit, step]

private lemma foldl_toBinaryBroadcastCompCircuit_stepBroadcast (net : SigmaProcessorNet N)
    (x₀ : Fin N → ℚ) (outSet : Set (Fin N)) (w : List (Bool × Bool)) (st : Fin N → ℚ) :
    (w.map bitPairToRat).foldl (net.toBinaryBroadcastCompCircuit x₀ outSet).stepBroadcast st =
      (w.map fun dv ↦ ((if dv.1 then (1 : ℚ) else 0), (if dv.2 then (1 : ℚ) else 0))).foldl
        net.step st := by
  induction w generalizing st with
  | nil => rfl
  | cons dv w ih =>
    simp only [List.map_cons, List.foldl_cons, toBinaryBroadcastCompCircuit_stepBroadcast]
    exact ih _

/-- Running `net.toBinaryBroadcastCompCircuit x₀ outSet` on the net-independent broadcast stream
`w.map bitPairToRat` equals `net.run x₀` on the corresponding `{0, 1}`-valued `(d, v)` stream
under standard Lean axioms. -/
@[simp, grind =] theorem toBinaryBroadcastCompCircuit_runBroadcast_eq_run
    (net : SigmaProcessorNet N) (x₀ : Fin N → ℚ) (outSet : Set (Fin N))
    (w : List (Bool × Bool)) :
    (net.toBinaryBroadcastCompCircuit x₀ outSet).runBroadcast (w.map bitPairToRat) =
      net.run x₀
        (w.map fun dv ↦ ((if dv.1 then (1 : ℚ) else 0), (if dv.2 then (1 : ℚ) else 0))) := by
  rw [CompCircuit.runBroadcast_def, toBinaryBroadcastCompCircuit_init, run_def]
  exact net.foldl_toBinaryBroadcastCompCircuit_stepBroadcast x₀ outSet w x₀

/-- Non-vacuity check for `SigmaProcessorNet` instantiated on `saturatedLinearSigmoid`:
both `saturatedSigmoidUnitNet.toCompCircuit` and the net-independent broadcast circuit
`saturatedSigmoidUnitNet.toBinaryBroadcastCompCircuit` agree identically with
`saturatedSigmoidUnitNet.run`. -/
theorem saturatedSigmoidUnitNet_runPerNode_nonvacuous :
    (saturatedSigmoidUnitNet.toCompCircuit (fun _ ↦ 0) Set.univ).runPerNode
        ([(1 / 2, 0), (1, 0)].map saturatedSigmoidUnitNet.encodeInput) 0 = 1 ∧
      (saturatedSigmoidUnitNet.toCompCircuit (fun _ ↦ 0) Set.univ).runPerNode
        ([(-1 / 2, 0)].map saturatedSigmoidUnitNet.encodeInput) 0 = 0 ∧
      (saturatedSigmoidUnitNet.toBinaryBroadcastCompCircuit (fun _ ↦ 0) Set.univ).runBroadcast
        ([(true, false), (false, false)].map bitPairToRat) 0 = 1 := by
  rw [SigmaProcessorNet.toCompCircuit_runPerNode_eq_run,
    SigmaProcessorNet.toCompCircuit_runPerNode_eq_run,
    SigmaProcessorNet.toBinaryBroadcastCompCircuit_runBroadcast_eq_run]
  refine ⟨?_, ?_, ?_⟩
  · simp [SigmaProcessorNet.run, SigmaProcessorNet.step, saturatedSigmoidUnitNet]
    norm_num
  · simp [SigmaProcessorNet.run, SigmaProcessorNet.step, saturatedSigmoidUnitNet]
    norm_num
  · simp [SigmaProcessorNet.run, SigmaProcessorNet.step, saturatedSigmoidUnitNet]

end SigmaProcessorNet

/-! ### Forward and Reverse Turing Simulation for Finite-Node Circuits -/

namespace CompCircuit

variable {S : Type*}

private lemma computable_list_getD [Primcodable S] (k : ℕ) (d : S) :
    Computable (fun l : List S ↦ l.getD k d) :=
  (Computable.option_getD (Computable.list_getElem?.comp Computable.id (Computable.const k))
    (Computable.const d)).of_eq fun _ ↦ List.getD_eq_getElem?_getD.symm

private lemma computable_decide_ne_zero [Primcodable S] [Zero S] [DecidableEq S] :
    Computable (fun s : S ↦ decide (s ≠ 0)) := by
  have hneq : PrimrecPred fun s : S ↦ Encodable.encode s ≠ Encodable.encode (0 : S) :=
    (PrimrecRel.comp Primrec.eq Primrec.encode
      (_root_.Primrec.const (Encodable.encode (0 : S)))).not
  exact (PrimrecPred.decide hneq).to_comp.of_eq fun s ↦ by simp [Encodable.encode_inj]

/-- Forward Turing simulation on finite-length broadcast input strings `w : List S`: for any finite
$n$-node circuit `C : CompCircuit (Fin n) S` whose node transitions on list-encoded states are
`Computable₂`, `w ↦ C.runBroadcast w o` is `Computable` at every node `o : Fin n` under standard
Lean axioms. -/
theorem computable_runBroadcast_fin {n : ℕ} [Primcodable S] (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d))
    (o : Fin n) : Computable (fun w : List S ↦ C.runBroadcast w o) := by
  let stepList : List S → S → List S := fun l d ↦
    List.ofFn fun i : Fin n ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d
  have hstep : Computable₂ stepList := Computable.list_ofFn hcomp
  let stepOpt : List S × (ℕ × List S) → List S := fun q ↦
    Option.casesOn q.1[q.2.1]? q.2.2 (stepList q.2.2)
  have hget? : Computable fun q : List S × (ℕ × List S) ↦ q.1[q.2.1]? :=
    Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hstepOpt : Computable stepOpt :=
    Computable.option_casesOn hget? (Computable.snd.comp Computable.snd)
      (hstep.comp ((Computable.snd.comp Computable.snd).comp Computable.fst) Computable.snd).to₂
  have hrec : Computable fun w : List S ↦
      Nat.rec (motive := fun _ ↦ List S) (List.ofFn C.init)
        (fun k IH ↦ Option.casesOn w[k]? IH (stepList IH)) w.length :=
    Computable.nat_rec Primrec.list_length.to_comp (Computable.const (List.ofFn C.init))
      hstepOpt.to₂
  have htake : ∀ (w : List S) (t : ℕ),
      Nat.rec (motive := fun _ ↦ List S) (List.ofFn C.init)
        (fun k IH ↦ Option.casesOn w[k]? IH (stepList IH)) t =
        List.ofFn (C.runBroadcast (w.take t)) := by
    intro w t
    induction t with
    | zero => rw [List.take_zero, C.runBroadcast_nil]; rfl
    | succ t ih =>
      dsimp only at ih ⊢
      rw [ih, List.take_add_one]
      cases hwt : w[t]? with
      | none => simp
      | some d =>
        simp only [Option.toList_some, C.runBroadcast_append_singleton]
        refine congrArg List.ofFn (funext fun i ↦ ?_)
        rw [C.stepBroadcast_apply]
        exact congrArg (fun st ↦ C.nodeFun i st d)
          (funext fun j ↦ by simp [List.getD_eq_getElem?_getD])
  exact ((computable_list_getD o.1 (C.init o)).comp hrec).of_eq fun w ↦ by
    dsimp only
    rw [htake w w.length, List.take_length]
    simp [List.getD_eq_getElem?_getD]

/-- Forward Turing simulation of time-indexed states under zero-padded finite-length input strings
`w : List S` (`fun s _ ↦ w.getD s 0`): `(w, t) ↦ C.stateAt (fun s _ ↦ w.getD s 0) t o` is
`Computable₂` at every node `o : Fin n` under standard Lean axioms. -/
theorem computable₂_stateAt_zeroPadded_fin {n : ℕ} [Primcodable S] [Zero S]
    (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d))
    (o : Fin n) :
    Computable₂ (fun (w : List S) (t : ℕ) ↦ C.stateAt (fun s _ ↦ w.getD s 0) t o) := by
  let stepList : List S → S → List S := fun l d ↦
    List.ofFn fun i : Fin n ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d
  have hstep : Computable₂ stepList := Computable.list_ofFn hcomp
  have hget0 : Computable fun q : (List S × ℕ) × (ℕ × List S) ↦ q.1.1.getD q.2.1 0 :=
    (Computable.option_getD
      (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.const 0)).of_eq fun _ ↦ List.getD_eq_getElem?_getD.symm
  have hrec : Computable fun p : List S × ℕ ↦
      Nat.rec (motive := fun _ ↦ List S) (List.ofFn C.init)
        (fun k IH ↦ stepList IH (p.1.getD k 0)) p.2 :=
    Computable.nat_rec Computable.snd (Computable.const (List.ofFn C.init))
      (hstep.comp (Computable.snd.comp Computable.snd) hget0).to₂
  have heq : ∀ (w : List S) (t : ℕ),
      Nat.rec (motive := fun _ ↦ List S) (List.ofFn C.init)
        (fun k IH ↦ stepList IH (w.getD k 0)) t =
        List.ofFn (C.stateAt (fun s _ ↦ w.getD s 0) t) := by
    intro w t
    induction t with
    | zero => rw [C.stateAt_zero]; rfl
    | succ t ih =>
      dsimp only at ih ⊢
      rw [ih, C.stateAt_succ]
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      rw [C.stepPerNode_apply]
      exact congrArg (fun st ↦ C.nodeFun i st (w.getD t 0))
        (funext fun j ↦ by simp [List.getD_eq_getElem?_getD])
  exact ((computable_list_getD o.1 (C.init o)).comp hrec).to₂.of_eq fun ⟨w, t⟩ ↦ by
    dsimp only
    rw [heq w t]
    simp [List.getD_eq_getElem?_getD]

/-- Forward partial-recursive simulation on zero-padded finite-length input strings `w : List S`
(`fun t _ ↦ w.getD t 0`): when every node transition of `C : CompCircuit (Fin n) S` is
`Computable₂` on list-encoded states, `w ↦ C.firstNonzeroOutputAt (fun t _ ↦ w.getD t 0) o` is
`Partrec` at every node `o : Fin n` under standard Lean axioms. -/
theorem partrec_firstNonzeroOutputAt_zeroPadded_fin {n : ℕ} [Primcodable S] [Zero S]
    (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d))
    (o : Fin n) :
    Partrec (fun w : List S ↦ C.firstNonzeroOutputAt (fun t _ ↦ w.getD t 0) o) := by
  classical
  have hst : Computable fun p : List S × ℕ ↦ C.stateAt (fun s _ ↦ p.1.getD s 0) p.2 o :=
    C.computable₂_stateAt_zeroPadded_fin hcomp o
  have hne : Computable (fun s : S ↦ decide (s ≠ 0)) := computable_decide_ne_zero
  let f : List S → ℕ → Option S := fun w t ↦
    cond (decide (C.stateAt (fun s _ ↦ w.getD s 0) t o ≠ 0))
      (some (C.stateAt (fun s _ ↦ w.getD s 0) t o)) none
  have hf : Computable₂ f :=
    (Computable.cond (hne.comp hst) (Computable.option_some.comp hst) (Computable.const none)).to₂
  refine (Partrec.rfindOpt hf).of_eq fun w ↦ Part.ext fun s ↦ ?_
  rw [C.mem_firstNonzeroOutputAt_iff, Nat.rfindOpt, Part.mem_bind_iff]
  constructor
  · rintro ⟨t, ht, hval⟩
    obtain ⟨ht_true, ht_min⟩ := (Nat.mem_rfind (p := fun m ↦ (f w m).isSome)).mp ht
    have hval' : f w t = some s := Option.mem_def.mp (Part.mem_coe.mp hval)
    have ht_true' : (f w t).isSome = true := ht_true.snd
    have hne_t : C.stateAt (fun r _ ↦ w.getD r 0) t o ≠ 0 := fun h0 ↦ by
      dsimp only [f] at ht_true'
      rw [decide_eq_false (not_not.mpr h0)] at ht_true'
      cases ht_true'
    refine ⟨t, hne_t, fun t' ht' ↦ ?_, ?_⟩
    · have hfalse : (f w t').isSome = false := (ht_min ht').snd
      by_contra hne'
      dsimp only [f] at hfalse
      rw [decide_eq_true hne'] at hfalse
      cases hfalse
    · dsimp only [f] at hval'
      rw [decide_eq_true hne_t] at hval'
      exact Option.some.inj hval'
  · rintro ⟨t, hne_t, ht_min, rfl⟩
    refine ⟨t, (Nat.mem_rfind (p := fun m ↦ (f w m).isSome)).mpr ⟨?_, ?_⟩, ?_⟩
    · refine ⟨trivial, ?_⟩
      change (f w t).isSome = true
      dsimp only [f]
      rw [decide_eq_true hne_t]
      rfl
    · intro t' ht'
      refine ⟨trivial, ?_⟩
      change (f w t').isSome = false
      dsimp only [f]
      rw [decide_eq_false (not_not.mpr (ht_min t' ht'))]
      rfl
    · rw [Part.mem_coe, Option.mem_def]
      dsimp only [f]
      rw [decide_eq_true hne_t]
      rfl

/-- Forward Turing simulation for any finite $n$-node circuit `C : CompCircuit (Fin n) S`: if each
node's transition on list-encoded states is `Computable₂`, then `(x, t) ↦ List.ofFn
(C.stateAtBroadcast (fun _ ↦ x) t)` is `Computable₂` under standard Lean axioms. -/
theorem computable₂_ofFn_stateAtBroadcast_fin {n : ℕ} [Primcodable S] (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d)) :
    Computable₂ (fun (x : S) (t : ℕ) ↦ List.ofFn (C.stateAtBroadcast (fun _ ↦ x) t)) := by
  let stepList : List S → S → List S := fun l d ↦
    List.ofFn fun i : Fin n ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d
  have hstep : Computable₂ stepList := Computable.list_ofFn hcomp
  have hrec : Computable fun p : S × ℕ ↦
      Nat.rec (motive := fun _ ↦ List S) (List.ofFn C.init) (fun _ IH ↦ stepList IH p.1) p.2 :=
    Computable.nat_rec Computable.snd (Computable.const (List.ofFn C.init))
      (hstep.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.fst)).to₂
  refine hrec.to₂.of_eq fun ⟨x, t⟩ ↦ ?_
  dsimp only
  induction t with
  | zero => rw [C.stateAtBroadcast_zero]; rfl
  | succ t ih =>
    dsimp only at ih ⊢; rw [ih, C.stateAtBroadcast_succ]
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    rw [C.stepBroadcast_apply]
    exact congrArg (fun st ↦ C.nodeFun i st x) (funext fun j ↦ by simp [List.getD_eq_getElem?_getD])

/-- Forward Turing simulation at node `o` of any finite $n$-node circuit `CompCircuit (Fin n) S`:
when every node transition is `Computable₂` on list-encoded states, `(x, t) ↦
C.stateAtBroadcast (fun _ ↦ x) t o` is `Computable₂` under standard Lean axioms. -/
theorem computable₂_stateAtBroadcast_fin {n : ℕ} [Primcodable S] (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d))
    (o : Fin n) : Computable₂ (fun (x : S) (t : ℕ) ↦ C.stateAtBroadcast (fun _ ↦ x) t o) := by
  have hlist : Computable fun p : S × ℕ ↦ List.ofFn (C.stateAtBroadcast (fun _ ↦ p.1) p.2) :=
    C.computable₂_ofFn_stateAtBroadcast_fin hcomp
  exact ((computable_list_getD o.1 (C.init o)).comp hlist).to₂.of_eq fun ⟨x, t⟩ ↦ by
    simp [List.getD_eq_getElem?_getD]

/-- Forward partial-recursive simulation for any finite $n$-node circuit `CompCircuit (Fin n) S`:
when every node transition is `Computable₂` on list-encoded states and nonzeroness in `S` is
computable, `x ↦ C.firstNonzeroOutputAt (fun _ _ ↦ x) o` is `Partrec` at every node `o : Fin n`
under standard Lean axioms. -/
theorem partrec_firstNonzeroOutputAt_fin {n : ℕ} [Primcodable S] [Zero S] [DecidableEq S]
    (C : CompCircuit (Fin n) S)
    (hcomp : ∀ i : Fin n,
      Computable₂ (fun (l : List S) (d : S) ↦ C.nodeFun i (fun j ↦ l.getD j.1 (C.init j)) d))
    (hne : Computable (fun s : S ↦ decide (s ≠ 0))) (o : Fin n) :
    Partrec (fun x : S ↦ C.firstNonzeroOutputAt (fun _ _ ↦ x) o) := by
  have hst : Computable fun p : S × ℕ ↦ C.stateAt (fun _ _ ↦ p.1) p.2 o :=
    (C.computable₂_stateAtBroadcast_fin hcomp o).of_eq fun ⟨x, t⟩ ↦
      congrFun (congrFun (C.stateAtBroadcast_def (fun _ ↦ x)) t) o
  let f : S → ℕ → Option S := fun x t ↦
    cond (decide (C.stateAt (fun _ _ ↦ x) t o ≠ 0)) (some (C.stateAt (fun _ _ ↦ x) t o)) none
  have hf : Computable₂ f :=
    (Computable.cond (hne.comp hst) (Computable.option_some.comp hst) (Computable.const none)).to₂
  refine (Partrec.rfindOpt hf).of_eq fun x ↦ Part.ext fun s ↦ ?_
  rw [C.mem_firstNonzeroOutputAt_iff, Nat.rfindOpt, Part.mem_bind_iff]
  constructor
  · rintro ⟨t, ht, hval⟩
    obtain ⟨ht_true, ht_min⟩ := (Nat.mem_rfind (p := fun m ↦ (f x m).isSome)).mp ht
    have hval' : f x t = some s := Option.mem_def.mp (Part.mem_coe.mp hval)
    have ht_true' : (f x t).isSome = true := ht_true.snd
    have hne_t : C.stateAt (fun _ _ ↦ x) t o ≠ 0 := fun h0 ↦ by simp [f, h0] at ht_true'
    refine ⟨t, hne_t, fun t' ht' ↦ ?_, by simpa [f, hne_t] using hval'⟩
    have hfalse : (f x t').isSome = false := (ht_min ht').snd
    by_contra hne'; simp [f, hne'] at hfalse
  · rintro ⟨t, hne_t, ht_min, rfl⟩
    refine ⟨t, (Nat.mem_rfind (p := fun m ↦ (f x m).isSome)).mpr ⟨?_, ?_⟩, ?_⟩
    · exact ⟨trivial, by simp [f, hne_t]⟩
    · intro t' ht'; exact ⟨trivial, by simp [f, ht_min t' ht']⟩
    · rw [Part.mem_coe, Option.mem_def]; simp [f, hne_t]

/-- Single-node transition map `(st, d) ↦ C.nodeFun () (fun _ ↦ st) d` of a 1-node circuit
`C : CompCircuit Unit S`. -/
def singleNodeStep (C : CompCircuit Unit S) (st d : S) : S := C.nodeFun () (fun _ ↦ st) d
theorem singleNodeStep_def (C : CompCircuit Unit S) (st d : S) :
    C.singleNodeStep st d = C.nodeFun () (fun _ ↦ st) d := by rfl

private def unitToFin1Circuit (C : CompCircuit Unit S) : CompCircuit (Fin 1) S where
  graph := ⟨fun _ _ ↦ C.graph.Adj () ()⟩
  init := fun _ ↦ C.init ()
  nodeFun := fun _ st d ↦ C.nodeFun () (fun _ ↦ st 0) d
  locality := fun i s₁ s₂ _ h ↦ by
    have h0 : s₁ 0 = s₂ 0 := h 0 (Or.inr (Subsingleton.elim 0 i)); simp only [h0]
  outputNodes := {0}

private lemma unitToFin1Circuit_stateAt_eq (C : CompCircuit Unit S) (x : S) (t : ℕ) :
    C.unitToFin1Circuit.stateAt (fun _ _ ↦ x) t 0 = C.stateAt (fun _ _ ↦ x) t () := by
  induction t with
  | zero => rw [C.unitToFin1Circuit.stateAt_zero, C.stateAt_zero]; rfl
  | succ t ih =>
    rw [C.unitToFin1Circuit.stateAt_succ, C.stateAt_succ, C.unitToFin1Circuit.stepPerNode_apply,
      C.stepPerNode_apply]
    have hst : (fun _ : Unit ↦ C.stateAt (fun _ _ ↦ x) t ()) = C.stateAt (fun _ _ ↦ x) t :=
      funext fun () ↦ rfl
    change C.nodeFun () (fun _ ↦ C.unitToFin1Circuit.stateAt (fun _ _ ↦ x) t 0) x = _
    rw [ih, hst]

private lemma computable₂_unitToFin1Circuit_nodeFun [Primcodable S] (C : CompCircuit Unit S)
    (hcomp : Computable₂ C.singleNodeStep) (i : Fin 1) :
    Computable₂ (fun (l : List S) (d : S) ↦
      C.unitToFin1Circuit.nodeFun i (fun j ↦ l.getD j.1 (C.unitToFin1Circuit.init j)) d) :=
  (hcomp.comp ((computable_list_getD 0 (C.init ())).comp Computable.fst) Computable.snd).to₂

/-- Multi-step state trajectory of a computable 1-node circuit `CompCircuit Unit S` is
`Computable₂` under standard Lean axioms. -/
theorem computable₂_stateAtBroadcast_unit [Primcodable S] (C : CompCircuit Unit S)
    (hcomp : Computable₂ C.singleNodeStep) :
    Computable₂ (fun (x : S) (t : ℕ) ↦ C.stateAtBroadcast (fun _ ↦ x) t ()) := by
  refine (C.unitToFin1Circuit.computable₂_stateAtBroadcast_fin
    (C.computable₂_unitToFin1Circuit_nodeFun hcomp) 0).of_eq fun ⟨x, t⟩ ↦ ?_
  dsimp only; rw [C.unitToFin1Circuit.stateAtBroadcast_def, C.stateAtBroadcast_def]
  exact C.unitToFin1Circuit_stateAt_eq x t

/-- First-nonzero output map of a computable 1-node circuit `CompCircuit Unit S` is `Partrec` under
standard Lean axioms. -/
theorem partrec_firstNonzeroOutputAt_unit [Primcodable S] [Zero S] [DecidableEq S]
    (C : CompCircuit Unit S) (hcomp : Computable₂ C.singleNodeStep)
    (hne : Computable (fun s : S ↦ decide (s ≠ 0))) :
    Partrec (fun x : S ↦ C.firstNonzeroOutputAt (fun _ _ ↦ x) ()) := by
  refine (C.unitToFin1Circuit.partrec_firstNonzeroOutputAt_fin
    (C.computable₂_unitToFin1Circuit_nodeFun hcomp) hne 0).of_eq fun x ↦ Part.ext fun s ↦ ?_
  simp only [C.unitToFin1Circuit.mem_firstNonzeroOutputAt_iff, C.mem_firstNonzeroOutputAt_iff,
    C.unitToFin1Circuit_stateAt_eq x]

end CompCircuit

/-- Canonical 3-node input-latched computational circuit over `ℕ` on `Fin 3` simulating
`c : Nat.Partrec.Code`:
* Node `0` is a step counter (`st 0 + 1`, so `st t 0 = t`).
* Node `1` is an input latch (`if st 0 = 0 then d else st 1`, latching `inp 0 1` at `t = 0` and
  holding it across all `t ≥ 1`).
* Designated output node `2` evaluates `if st 0 = 0 then 0 else Option.casesOn (c.evaln (st 0)
  (st 1)) 0 (· + 1)`. -/
def codeToCompCircuit (c : Nat.Partrec.Code) : CompCircuit (Fin 3) ℕ where
  graph := Digraph.completeDigraph (Fin 3)
  init := fun _ ↦ 0
  nodeFun i st d :=
    if i = 0 then st 0 + 1
    else if i = 1 then (if st 0 = 0 then d else st 1)
    else if st 0 = 0 then 0 else Option.casesOn (c.evaln (st 0) (st 1)) 0 (· + 1)
  locality _ s₁ s₂ _ h := by
    have h0 : s₁ 0 = s₂ 0 := h 0 (Or.inl trivial)
    have h1 : s₁ 1 = s₂ 1 := h 1 (Or.inl trivial)
    dsimp only
    rw [h0, h1]
  outputNodes := {2}

@[simp, grind =] theorem codeToCompCircuit_graph (c : Nat.Partrec.Code) :
    (codeToCompCircuit c).graph = Digraph.completeDigraph (Fin 3) := by rfl
@[simp, grind =] theorem codeToCompCircuit_init (c : Nat.Partrec.Code) (i : Fin 3) :
    (codeToCompCircuit c).init i = 0 := by rfl
@[simp, grind =] theorem codeToCompCircuit_outputNodes (c : Nat.Partrec.Code) :
    (codeToCompCircuit c).outputNodes = {2} := by rfl
@[simp, grind =] theorem codeToCompCircuit_nodeFun_zero (c : Nat.Partrec.Code) (st : Fin 3 → ℕ)
    (d : ℕ) : (codeToCompCircuit c).nodeFun 0 st d = st 0 + 1 := by rfl
@[simp, grind =] theorem codeToCompCircuit_nodeFun_one (c : Nat.Partrec.Code) (st : Fin 3 → ℕ)
    (d : ℕ) :
    (codeToCompCircuit c).nodeFun 1 st d = if st 0 = 0 then d else st 1 := by rfl
@[simp, grind =] theorem codeToCompCircuit_nodeFun_two (c : Nat.Partrec.Code) (st : Fin 3 → ℕ)
    (d : ℕ) :
    (codeToCompCircuit c).nodeFun 2 st d =
      if st 0 = 0 then 0 else Option.casesOn (c.evaln (st 0) (st 1)) 0 (· + 1) := by rfl

/-- Every node transition function of `codeToCompCircuit c` is primitive recursive (`Primrec₂`) on
triple-encoded states `(st 0, st 1, st 2) : ℕ × ℕ × ℕ` under standard Lean axioms. -/
theorem primrec₂_codeToCompCircuit_nodeFun (c : Nat.Partrec.Code) (i : Fin 3) :
    Primrec₂ (fun (st : ℕ × ℕ × ℕ) (d : ℕ) ↦
      (codeToCompCircuit c).nodeFun i
        (fun j : Fin 3 ↦ if j = 0 then st.1 else if j = 1 then st.2.1 else st.2.2) d) := by
  have hst0 : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hst1 : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hzero : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦ decide (p.1.1 = 0) :=
    PrimrecPred.decide (PrimrecRel.comp Primrec.eq hst0 (_root_.Primrec.const 0))
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact (_root_.Primrec.succ.comp hst0).to₂
  · refine (Primrec.cond hzero Primrec.snd hst1).to₂.of_eq fun st d ↦ ?_
    change cond (decide (st.1 = 0)) d st.2.1 = if st.1 = 0 then d else st.2.1
    by_cases h : st.1 = 0 <;> simp [h]
  · have hevaln : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦ c.evaln p.1.1 p.1.2.1 :=
      Nat.Partrec.Code.primrec_evaln.comp ((hst0.pair (_root_.Primrec.const c)).pair hst1)
    have hcase : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ) (c.evaln p.1.1 p.1.2.1) 0 (· + 1) :=
      Primrec.option_casesOn hevaln (_root_.Primrec.const 0)
        (_root_.Primrec.succ.comp Primrec.snd).to₂
    refine (Primrec.cond hzero (_root_.Primrec.const 0) hcase).to₂.of_eq fun st d ↦ ?_
    change cond (decide (st.1 = 0)) 0
      (Option.casesOn (motive := fun _ ↦ ℕ) (c.evaln st.1 st.2.1) 0 (· + 1)) =
      if st.1 = 0 then 0
      else Option.casesOn (motive := fun _ ↦ ℕ) (c.evaln st.1 st.2.1) 0 (· + 1)
    by_cases h : st.1 = 0 <;> simp [h]
  · omega

/-- Every node transition function of `codeToCompCircuit c` is `Computable₂` on triple-encoded
states `(st 0, st 1, st 2) : ℕ × ℕ × ℕ`. -/
theorem computable₂_codeToCompCircuit_nodeFun (c : Nat.Partrec.Code) (i : Fin 3) :
    Computable₂ (fun (st : ℕ × ℕ × ℕ) (d : ℕ) ↦
      (codeToCompCircuit c).nodeFun i
        (fun j : Fin 3 ↦ if j = 0 then st.1 else if j = 1 then st.2.1 else st.2.2) d) :=
  (primrec₂_codeToCompCircuit_nodeFun c i).to_comp

/-- Every node transition function of `codeToCompCircuit c` is `Computable₂` on list-encoded states
`l : List ℕ`, matching the hypothesis of `CompCircuit.computable_runBroadcast_fin` and
`CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin`. -/
theorem computable₂_codeToCompCircuit_nodeFun_list (c : Nat.Partrec.Code) (i : Fin 3) :
    Computable₂ (fun (l : List ℕ) (d : ℕ) ↦
      (codeToCompCircuit c).nodeFun i (fun j ↦ l.getD j.1 ((codeToCompCircuit c).init j)) d) := by
  have hg : ∀ k : ℕ, Computable (fun l : List ℕ ↦ l.getD k 0) := fun k ↦
    (Computable.option_getD (Computable.list_getElem?.comp Computable.id (Computable.const k))
      (Computable.const 0)).of_eq fun _ ↦ List.getD_eq_getElem?_getD.symm
  have htriple : Computable fun l : List ℕ ↦ (l.getD 0 0, l.getD 1 0, l.getD 2 0) :=
    (hg 0).pair ((hg 1).pair (hg 2))
  refine ((computable₂_codeToCompCircuit_nodeFun c i).comp
    (htriple.comp Computable.fst) Computable.snd).to₂.of_eq fun ⟨l, d⟩ ↦ ?_
  refine congrArg (fun st ↦ (codeToCompCircuit c).nodeFun i st d) (funext fun j ↦ ?_)
  rcases j with ⟨_ | _ | _ | k, hk⟩ <;> first | rfl | omega

/-- At discrete time step `t`, step-counter node `0` of `codeToCompCircuit c` stores `t`. -/
@[simp, grind =] theorem codeToCompCircuit_stateAt_zero_node (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) (t : ℕ) : (codeToCompCircuit c).stateAt inp t 0 = t := by
  induction t with
  | zero => rw [CompCircuit.stateAt_zero, codeToCompCircuit_init]
  | succ t ih => simp [CompCircuit.stateAt_succ, ih]

/-- For every `t : ℕ`, at discrete time step `t + 1` the input-latch node `1` of
`codeToCompCircuit c` holds the initial external input `inp 0 1` received at `t = 0`. -/
@[simp, grind =] theorem codeToCompCircuit_stateAt_one_succ (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) (t : ℕ) : (codeToCompCircuit c).stateAt inp (t + 1) 1 = inp 0 1 := by
  induction t with
  | zero => simp [CompCircuit.stateAt_succ]
  | succ t ih =>
    rw [CompCircuit.stateAt_succ, CompCircuit.stepPerNode_apply, codeToCompCircuit_nodeFun_one,
      codeToCompCircuit_stateAt_zero_node, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte]

@[simp, grind =] theorem codeToCompCircuit_stateAt_two_zero (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) : (codeToCompCircuit c).stateAt inp 0 2 = 0 := by
  rw [CompCircuit.stateAt_zero, codeToCompCircuit_init]

@[simp, grind =] theorem codeToCompCircuit_stateAt_two_one (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) : (codeToCompCircuit c).stateAt inp 1 2 = 0 := by
  simp [CompCircuit.stateAt_succ]

/-- At discrete time step `k + 2`, designated output node `2` of `codeToCompCircuit c` stores
`y + 1` if `c.evaln (k + 1) (inp 0 1) = some y`, and `0` otherwise. -/
@[simp, grind =] theorem codeToCompCircuit_stateAt_two_add_two (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) (k : ℕ) : (codeToCompCircuit c).stateAt inp (k + 2) 2 =
      Option.casesOn (c.evaln (k + 1) (inp 0 1)) 0 (· + 1) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, CompCircuit.stateAt_succ, CompCircuit.stepPerNode_apply,
    codeToCompCircuit_nodeFun_two, codeToCompCircuit_stateAt_zero_node,
    codeToCompCircuit_stateAt_one_succ]
  simp only [Nat.succ_ne_zero, ↓reduceIte]

/-- Output node `2` of `codeToCompCircuit c` transmits a nonzero value at some time step under
stream `inp` iff `(c.eval (inp 0 1)).Dom` holds under standard Lean axioms. -/
theorem codeToCompCircuit_hasNonzeroAt_two_iff (c : Nat.Partrec.Code) (inp : ℕ → Fin 3 → ℕ) :
    (codeToCompCircuit c).HasNonzeroAt inp 2 ↔ (c.eval (inp 0 1)).Dom := by
  rw [CompCircuit.hasNonzeroAt_iff, Part.dom_iff_mem]
  constructor
  · rintro ⟨_ | _ | k, ht⟩
    · rw [codeToCompCircuit_stateAt_two_zero] at ht; exact (ht rfl).elim
    · rw [codeToCompCircuit_stateAt_two_one] at ht; exact (ht rfl).elim
    · simp only [codeToCompCircuit_stateAt_two_add_two] at ht
      cases he : c.evaln (k + 1) (inp 0 1) with
      | none => rw [he] at ht; exact (ht rfl).elim
      | some y => exact ⟨y, Nat.Partrec.Code.evaln_sound he⟩
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    have hk1 : y ∈ c.evaln (k + 1) (inp 0 1) :=
      Nat.Partrec.Code.evaln_mono (Nat.le_add_right k 1) hk
    refine ⟨k + 2, ?_⟩
    rw [codeToCompCircuit_stateAt_two_add_two, Option.mem_def.mp hk1]
    exact Nat.succ_ne_zero y

/-- A value `z` belongs to the first nonzero output of `codeToCompCircuit c` at node `2` under any
input stream `inp` iff `z = y + 1` for `y ∈ c.eval (inp 0 1)` under standard Lean axioms. -/
theorem mem_codeToCompCircuit_firstNonzeroOutputAt_two_iff (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) (z : ℕ) :
    z ∈ (codeToCompCircuit c).firstNonzeroOutputAt inp 2 ↔
      ∃ y ∈ c.eval (inp 0 1), y + 1 = z := by
  rw [CompCircuit.mem_firstNonzeroOutputAt_iff]
  constructor
  · rintro ⟨_ | _ | k, hne, _, rfl⟩
    · rw [codeToCompCircuit_stateAt_two_zero] at hne; exact (hne rfl).elim
    · rw [codeToCompCircuit_stateAt_two_one] at hne; exact (hne rfl).elim
    · simp only [codeToCompCircuit_stateAt_two_add_two] at hne ⊢
      cases he : c.evaln (k + 1) (inp 0 1) with
      | none => rw [he] at hne; exact (hne rfl).elim
      | some y => exact ⟨y, Nat.Partrec.Code.evaln_sound he, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hex : ∃ k : ℕ, (c.evaln (k + 1) (inp 0 1)).isSome := by
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hk1 := Nat.Partrec.Code.evaln_mono (Nat.le_add_right k 1) hk
      exact ⟨k, by rw [Option.mem_def.mp hk1]; rfl⟩
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    cases Part.mem_unique (Nat.Partrec.Code.evaln_sound hy₀) hy
    refine ⟨Nat.find hex + 2, by simp [hy₀], ?_, by simp [hy₀]⟩
    rintro (_ | _ | m) ht'
    · exact codeToCompCircuit_stateAt_two_zero c _
    · exact codeToCompCircuit_stateAt_two_one c _
    · have hm : m < Nat.find hex := by omega
      have hnot : ¬ (c.evaln (m + 1) (inp 0 1)).isSome := Nat.find_min hex hm
      cases hme : c.evaln (m + 1) (inp 0 1) with
      | none => simp [hme]
      | some _ => rw [hme] at hnot; exact (hnot rfl).elim

/-- First nonzero transmission at node `2` of `codeToCompCircuit c` under any stream `inp` equals
`(c.eval (inp 0 1)).map (· + 1)` under standard Lean axioms. -/
@[simp] theorem codeToCompCircuit_firstNonzeroOutputAt_two (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℕ) :
    (codeToCompCircuit c).firstNonzeroOutputAt inp 2 = (c.eval (inp 0 1)).map (· + 1) := by
  ext z
  rw [mem_codeToCompCircuit_firstNonzeroOutputAt_two_iff, Part.mem_map_iff]

/-- For any input stream `inp : ℕ → Fin 3 → ℕ` with `inp 0 1 = x`, applying `Nat.pred` to the first
nonzero output of `codeToCompCircuit c` at node `2` recovers `c.eval x` identically under standard
Lean axioms. -/
theorem map_pred_codeToCompCircuit_firstNonzeroOutputAt (c : Nat.Partrec.Code)
    {inp : ℕ → Fin 3 → ℕ} {x : ℕ} (hx : inp 0 1 = x) :
    ((codeToCompCircuit c).firstNonzeroOutputAt inp 2).map Nat.pred = c.eval x := by
  rw [codeToCompCircuit_firstNonzeroOutputAt_two, hx, Part.map_map]
  exact Part.map_id' (fun _ ↦ rfl) (c.eval x)

/-- Reverse Turing simulation on zero-padded 1-symbol finite input strings `[x]`
(`fun t _ ↦ [x].getD t 0`): `((codeToCompCircuit c).firstNonzeroOutputAt (fun t _ ↦ [x].getD t 0)
2).map Nat.pred = c.eval x` under standard Lean axioms. -/
theorem map_pred_codeToCompCircuit_firstNonzeroOutputAt_singleton (c : Nat.Partrec.Code) (x : ℕ) :
    ((codeToCompCircuit c).firstNonzeroOutputAt (fun t _ ↦ [x].getD t 0) 2).map Nat.pred =
      c.eval x :=
  map_pred_codeToCompCircuit_firstNonzeroOutputAt c rfl

/-- Reverse Turing simulation on constant input streams (`fun _ _ ↦ x`):
`((codeToCompCircuit c).firstNonzeroOutputAt (fun _ _ ↦ x) 2).map Nat.pred = c.eval x` under
standard Lean axioms. -/
theorem map_pred_codeToCompCircuit_firstNonzeroOutputAt_const (c : Nat.Partrec.Code) (x : ℕ) :
    ((codeToCompCircuit c).firstNonzeroOutputAt (fun _ _ ↦ x) 2).map Nat.pred = c.eval x :=
  map_pred_codeToCompCircuit_firstNonzeroOutputAt c rfl

/-- Acceptance language of `codeToCompCircuit c` under intervention plan `Z`, consisting of all
inputs `x : ℕ` for which designated output node `2` ever transmits a nonzero symbol under the
zero-padded finite-string input `fun s _ ↦ [x].getD s 0`. -/
def codeIntervenedLanguage (c : Nat.Partrec.Code)
    (Z : InterventionPlan (codeToCompCircuit c).graph ℕ) : Set ℕ :=
  {x : ℕ | ∃ t : ℕ, (codeToCompCircuit c).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t 2 ≠ 0}
theorem codeIntervenedLanguage_def (c : Nat.Partrec.Code)
    (Z : InterventionPlan (codeToCompCircuit c).graph ℕ) :
    codeIntervenedLanguage c Z =
      {x : ℕ | ∃ t : ℕ,
        (codeToCompCircuit c).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t 2 ≠ 0} := by rfl
@[simp, grind =] theorem mem_codeIntervenedLanguage_iff (c : Nat.Partrec.Code)
    (Z : InterventionPlan (codeToCompCircuit c).graph ℕ) (x : ℕ) :
    x ∈ codeIntervenedLanguage c Z ↔
      ∃ t : ℕ, (codeToCompCircuit c).stateAtIntervened Z (fun s _ ↦ [x].getD s 0) t 2 ≠ 0 := by rfl

/-- Under any zero-cardinality intervention plan `Z`, `codeIntervenedLanguage c Z` coincides with
the halting domain `{x : ℕ | (c.eval x).Dom}` under standard Lean axioms. -/
theorem codeIntervenedLanguage_of_card_eq_zero (c : Nat.Partrec.Code)
    {Z : InterventionPlan (codeToCompCircuit c).graph ℕ} (hZ : Z.card = 0) :
    codeIntervenedLanguage c Z = {x : ℕ | (c.eval x).Dom} := by
  ext x
  simp only [mem_codeIntervenedLanguage_iff,
    (codeToCompCircuit c).stateAtIntervened_of_card_eq_zero hZ, Set.mem_ofPred_eq,
    ← CompCircuit.hasNonzeroAt_iff, codeToCompCircuit_hasNonzeroAt_two_iff, List.getD_cons_zero]

@[simp, grind =] theorem codeIntervenedLanguage_empty (c : Nat.Partrec.Code) :
    codeIntervenedLanguage c ∅ = {x : ℕ | (c.eval x).Dom} :=
  codeIntervenedLanguage_of_card_eq_zero c InterventionPlan.card_empty

/-- Canonical 3-node input-latched computational circuit over `ℚ` on `Fin 3` simulating
`c : Nat.Partrec.Code` on rational inputs (Theorem 1(2) for $\mathcal{S} = \mathbb{Q}$):
* Node `0` is a step counter (`st 0 + 1`, so `st t 0 = (t : ℚ)`).
* Node `1` is an input latch (`if st 0 = 0 then d else st 1`, latching `inp 0 1` at `t = 0`).
* Designated output node `2` evaluates `if st 0 = 0 then 0 else Option.casesOn
  (c.evaln (st 0).num.natAbs (Denumerable.eqv ℚ (st 1))) 0 (fun y ↦ ((y + 1 : ℕ) : ℚ))`. -/
def codeToRatCompCircuit (c : Nat.Partrec.Code) : CompCircuit (Fin 3) ℚ where
  graph := Digraph.completeDigraph (Fin 3)
  init := fun _ ↦ 0
  nodeFun i st d :=
    if i = 0 then st 0 + 1
    else if i = 1 then (if st 0 = 0 then d else st 1)
    else if st 0 = 0 then 0
    else Option.casesOn (c.evaln (st 0).num.natAbs (Denumerable.eqv ℚ (st 1))) 0
      (fun y ↦ ((y + 1 : ℕ) : ℚ))
  locality _ s₁ s₂ _ h := by
    have h0 : s₁ 0 = s₂ 0 := h 0 (Or.inl trivial)
    have h1 : s₁ 1 = s₂ 1 := h 1 (Or.inl trivial)
    dsimp only
    rw [h0, h1]
  outputNodes := {2}

@[simp, grind =] theorem codeToRatCompCircuit_graph (c : Nat.Partrec.Code) :
    (codeToRatCompCircuit c).graph = Digraph.completeDigraph (Fin 3) := by rfl
@[simp, grind =] theorem codeToRatCompCircuit_init (c : Nat.Partrec.Code) (i : Fin 3) :
    (codeToRatCompCircuit c).init i = 0 := by rfl
@[simp, grind =] theorem codeToRatCompCircuit_outputNodes (c : Nat.Partrec.Code) :
    (codeToRatCompCircuit c).outputNodes = {2} := by rfl
@[simp, grind =] theorem codeToRatCompCircuit_nodeFun_zero (c : Nat.Partrec.Code) (st : Fin 3 → ℚ)
    (d : ℚ) : (codeToRatCompCircuit c).nodeFun 0 st d = st 0 + 1 := by rfl
@[simp, grind =] theorem codeToRatCompCircuit_nodeFun_one (c : Nat.Partrec.Code) (st : Fin 3 → ℚ)
    (d : ℚ) :
    (codeToRatCompCircuit c).nodeFun 1 st d = if st 0 = 0 then d else st 1 := by rfl
@[simp, grind =] theorem codeToRatCompCircuit_nodeFun_two (c : Nat.Partrec.Code) (st : Fin 3 → ℚ)
    (d : ℚ) :
    (codeToRatCompCircuit c).nodeFun 2 st d =
      if st 0 = 0 then 0
      else Option.casesOn (c.evaln (st 0).num.natAbs (Denumerable.eqv ℚ (st 1))) 0
        (fun y ↦ ((y + 1 : ℕ) : ℚ)) := by rfl

/-- Every node transition function of `codeToRatCompCircuit c` is `Computable₂` on list-encoded
states `l : List ℚ`, matching `CompCircuit.computable_runBroadcast_fin` and
`CompCircuit.partrec_firstNonzeroOutputAt_zeroPadded_fin` over `ℚ`. -/
theorem computable₂_codeToRatCompCircuit_nodeFun_list (c : Nat.Partrec.Code) (i : Fin 3) :
    Computable₂ (fun (l : List ℚ) (d : ℚ) ↦
      (codeToRatCompCircuit c).nodeFun i
        (fun j ↦ l.getD j.1 ((codeToRatCompCircuit c).init j)) d) := by
  have hg : ∀ k : ℕ, Computable (fun l : List ℚ ↦ l.getD k 0) := fun k ↦
    (Computable.option_getD (Computable.list_getElem?.comp Computable.id (Computable.const k))
      (Computable.const 0)).of_eq fun _ ↦ List.getD_eq_getElem?_getD.symm
  have hst0 : Computable fun p : List ℚ × ℚ ↦ p.1.getD 0 0 := (hg 0).comp Computable.fst
  have hst1 : Computable fun p : List ℚ × ℚ ↦ p.1.getD 1 0 := (hg 1).comp Computable.fst
  have hzero : Computable fun p : List ℚ × ℚ ↦ decide (p.1.getD 0 0 = 0) :=
    (PrimrecPred.decide Primrec.eq).to_comp.comp (hst0.pair (Computable.const 0))
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · refine (Computability.computable_rat_add.comp hst0 (Computable.const 1)).to₂.of_eq
      fun ⟨l, d⟩ ↦ ?_
    change l.getD 0 ((codeToRatCompCircuit c).init 0) + 1 = _
    rfl
  · refine (Computable.cond hzero Computable.snd hst1).to₂.of_eq fun ⟨l, d⟩ ↦ ?_
    change cond (decide (l.getD 0 0 = 0)) d (l.getD 1 0) =
      if l.getD 0 ((codeToRatCompCircuit c).init 0) = 0 then d
      else l.getD 1 ((codeToRatCompCircuit c).init 1)
    by_cases h : l.getD 0 0 = 0 <;> simp [codeToRatCompCircuit]
  · have hsteps : Computable fun p : List ℚ × ℚ ↦ (p.1.getD 0 0).num.natAbs :=
      Computability.primrec_int_natAbs.to_comp.comp (Computability.computable_rat_num.comp hst0)
    have henc : Computable fun p : List ℚ × ℚ ↦ Denumerable.eqv ℚ (p.1.getD 1 0) :=
      (Computable.encode (α := ℚ)).comp hst1
    have hevaln : Computable fun p : List ℚ × ℚ ↦
        c.evaln (p.1.getD 0 0).num.natAbs (Denumerable.eqv ℚ (p.1.getD 1 0)) :=
      Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hsteps.pair (Computable.const c)).pair henc)
    have hsome : Computable₂ (fun (_ : List ℚ × ℚ) (y : ℕ) ↦ ((y + 1 : ℕ) : ℚ)) :=
      (Computability.computable_rat_ofNat.comp
        (_root_.Primrec.succ.to_comp.comp Computable.snd)).to₂
    have hcase : Computable fun p : List ℚ × ℚ ↦
        Option.casesOn (motive := fun _ ↦ ℚ)
          (c.evaln (p.1.getD 0 0).num.natAbs (Denumerable.eqv ℚ (p.1.getD 1 0))) 0
          (fun y ↦ ((y + 1 : ℕ) : ℚ)) :=
      Computable.option_casesOn hevaln (Computable.const 0) hsome
    refine (Computable.cond hzero (Computable.const 0) hcase).to₂.of_eq fun ⟨l, d⟩ ↦ ?_
    change cond (decide (l.getD 0 0 = 0)) 0
      (Option.casesOn (motive := fun _ ↦ ℚ)
        (c.evaln (l.getD 0 0).num.natAbs (Denumerable.eqv ℚ (l.getD 1 0))) 0
        (fun y ↦ ((y + 1 : ℕ) : ℚ))) =
      if l.getD 0 ((codeToRatCompCircuit c).init 0) = 0 then 0
      else Option.casesOn (motive := fun _ ↦ ℚ)
        (c.evaln (l.getD 0 ((codeToRatCompCircuit c).init 0)).num.natAbs
          (Denumerable.eqv ℚ (l.getD 1 ((codeToRatCompCircuit c).init 1)))) 0
        (fun y ↦ ((y + 1 : ℕ) : ℚ))
    by_cases h : l.getD 0 0 = 0 <;> simp [codeToRatCompCircuit]
  · omega

@[simp, grind =] theorem codeToRatCompCircuit_stateAt_zero_node (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) (t : ℕ) : (codeToRatCompCircuit c).stateAt inp t 0 = (t : ℚ) := by
  induction t with
  | zero => rw [CompCircuit.stateAt_zero, codeToRatCompCircuit_init]; rfl
  | succ t ih => simp [CompCircuit.stateAt_succ, ih]

@[simp, grind =] theorem codeToRatCompCircuit_stateAt_one_succ (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) (t : ℕ) : (codeToRatCompCircuit c).stateAt inp (t + 1) 1 = inp 0 1 := by
  induction t with
  | zero => simp [CompCircuit.stateAt_succ]
  | succ t ih =>
    rw [CompCircuit.stateAt_succ, CompCircuit.stepPerNode_apply, codeToRatCompCircuit_nodeFun_one,
      codeToRatCompCircuit_stateAt_zero_node, ih]
    have hne : (t : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
    simp [hne]

@[simp, grind =] theorem codeToRatCompCircuit_stateAt_two_zero (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) : (codeToRatCompCircuit c).stateAt inp 0 2 = 0 := by
  rw [CompCircuit.stateAt_zero, codeToRatCompCircuit_init]

@[simp, grind =] theorem codeToRatCompCircuit_stateAt_two_one (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) : (codeToRatCompCircuit c).stateAt inp 1 2 = 0 := by
  simp [CompCircuit.stateAt_succ]

/-- At discrete time step `k + 2`, designated output node `2` of `codeToRatCompCircuit c` stores
`((y + 1 : ℕ) : ℚ)` if `c.evaln (k + 1) (Denumerable.eqv ℚ (inp 0 1)) = some y`, and `0`
otherwise. -/
@[simp, grind =] theorem codeToRatCompCircuit_stateAt_two_add_two (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) (k : ℕ) : (codeToRatCompCircuit c).stateAt inp (k + 2) 2 =
      Option.casesOn (c.evaln (k + 1) (Denumerable.eqv ℚ (inp 0 1))) 0
        (fun y ↦ ((y + 1 : ℕ) : ℚ)) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, CompCircuit.stateAt_succ, CompCircuit.stepPerNode_apply,
    codeToRatCompCircuit_nodeFun_two, codeToRatCompCircuit_stateAt_zero_node,
    codeToRatCompCircuit_stateAt_one_succ, Rat.num_natCast, Int.natAbs_natCast]
  have hne : (k : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp [hne]

/-- A value `z : ℚ` belongs to the first nonzero output of `codeToRatCompCircuit c` at node `2`
under any input stream `inp` iff `z = ((y + 1 : ℕ) : ℚ)` for `y ∈ c.eval (Denumerable.eqv ℚ
(inp 0 1))` under standard Lean axioms. -/
theorem mem_codeToRatCompCircuit_firstNonzeroOutputAt_two_iff (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) (z : ℚ) :
    z ∈ (codeToRatCompCircuit c).firstNonzeroOutputAt inp 2 ↔
      ∃ y ∈ c.eval (Denumerable.eqv ℚ (inp 0 1)), ((y + 1 : ℕ) : ℚ) = z := by
  rw [CompCircuit.mem_firstNonzeroOutputAt_iff]
  constructor
  · rintro ⟨_ | _ | k, hne, _, rfl⟩
    · rw [codeToRatCompCircuit_stateAt_two_zero] at hne; exact (hne rfl).elim
    · rw [codeToRatCompCircuit_stateAt_two_one] at hne; exact (hne rfl).elim
    · simp only [codeToRatCompCircuit_stateAt_two_add_two] at hne ⊢
      cases he : c.evaln (k + 1) (Denumerable.eqv ℚ (inp 0 1)) with
      | none => rw [he] at hne; exact (hne rfl).elim
      | some y => exact ⟨y, Nat.Partrec.Code.evaln_sound he, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hex : ∃ k : ℕ, (c.evaln (k + 1) (Denumerable.eqv ℚ (inp 0 1))).isSome := by
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hk1 := Nat.Partrec.Code.evaln_mono (Nat.le_add_right k 1) hk
      exact ⟨k, by rw [Option.mem_def.mp hk1]; rfl⟩
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    cases Part.mem_unique (Nat.Partrec.Code.evaln_sound hy₀) hy
    refine ⟨Nat.find hex + 2, ?_, ?_, by simp [hy₀]⟩
    · simp only [codeToRatCompCircuit_stateAt_two_add_two, hy₀]
      exact_mod_cast Nat.succ_ne_zero y
    · rintro (_ | _ | m) ht'
      · exact codeToRatCompCircuit_stateAt_two_zero c _
      · exact codeToRatCompCircuit_stateAt_two_one c _
      · have hm : m < Nat.find hex := by omega
        have hnot : ¬ (c.evaln (m + 1) (Denumerable.eqv ℚ (inp 0 1))).isSome :=
          Nat.find_min hex hm
        cases hme : c.evaln (m + 1) (Denumerable.eqv ℚ (inp 0 1)) with
        | none => simp [hme]
        | some _ => rw [hme] at hnot; exact (hnot rfl).elim

/-- First nonzero transmission at node `2` of `codeToRatCompCircuit c` under any stream `inp`
equals `(c.eval (Denumerable.eqv ℚ (inp 0 1))).map (fun y ↦ ((y + 1 : ℕ) : ℚ))` under standard
Lean axioms. -/
@[simp] theorem codeToRatCompCircuit_firstNonzeroOutputAt_two (c : Nat.Partrec.Code)
    (inp : ℕ → Fin 3 → ℚ) :
    (codeToRatCompCircuit c).firstNonzeroOutputAt inp 2 =
      (c.eval (Denumerable.eqv ℚ (inp 0 1))).map (fun y ↦ ((y + 1 : ℕ) : ℚ)) := by
  ext z
  rw [mem_codeToRatCompCircuit_firstNonzeroOutputAt_two_iff, Part.mem_map_iff]

/-- Reverse Turing simulation over `ℚ` on zero-padded 1-symbol finite input strings `[x]`
(`fun t _ ↦ [x].getD t 0`): decoding the first nonzero rational output of `codeToRatCompCircuit c`
at node `2` recovers `(c.eval (Denumerable.eqv ℚ x)).map (Denumerable.ofNat ℚ)` identically under
standard Lean axioms. -/
theorem map_decode_codeToRatCompCircuit_firstNonzeroOutputAt_singleton (c : Nat.Partrec.Code)
    (x : ℚ) :
    ((codeToRatCompCircuit c).firstNonzeroOutputAt (fun t _ ↦ [x].getD t 0) 2).map
        (fun q : ℚ ↦ Denumerable.ofNat ℚ (q.num.natAbs - 1)) =
      (c.eval (Denumerable.eqv ℚ x)).map (Denumerable.ofNat ℚ) := by
  rw [codeToRatCompCircuit_firstNonzeroOutputAt_two, List.getD_cons_zero, Part.map_map]
  congr 1

/-! ### Super-Turing Capability with an Uncomputable Node Function -/

/-- A 1-node computational circuit over `ℕ` whose node transition outputs `g d` on input `d : ℕ`. -/
def singleNodeFuncCircuit (g : ℕ → ℕ) : CompCircuit Unit ℕ where
  graph := Digraph.completeDigraph Unit
  init := fun _ ↦ 0
  nodeFun := fun _ _ d ↦ g d
  locality := fun _ _ _ _ _ ↦ rfl
  outputNodes := Set.univ

@[simp, grind =] theorem singleNodeFuncCircuit_init (g : ℕ → ℕ) (u : Unit) :
    (singleNodeFuncCircuit g).init u = 0 := by rfl
@[simp, grind =] theorem singleNodeFuncCircuit_nodeFun (g : ℕ → ℕ) (u : Unit) (st : Unit → ℕ)
    (d : ℕ) : (singleNodeFuncCircuit g).nodeFun u st d = g d := by rfl
@[simp, grind =] theorem singleNodeFuncCircuit_runBroadcast_singleton (g : ℕ → ℕ) (x : ℕ) :
    (singleNodeFuncCircuit g).runBroadcast [x] () = g x := by
  rw [CompCircuit.runBroadcast_singleton, CompCircuit.stepBroadcast_apply,
    singleNodeFuncCircuit_nodeFun]
@[simp, grind =] theorem singleNodeFuncCircuit_stateAtBroadcast_one (g : ℕ → ℕ) (inp : ℕ → ℕ) :
    (singleNodeFuncCircuit g).stateAtBroadcast inp 1 () = g (inp 0) := by
  rw [CompCircuit.stateAtBroadcast_succ, CompCircuit.stepBroadcast_apply,
    singleNodeFuncCircuit_nodeFun]

/-- If $g : \mathbb{N} \to \mathbb{N}$ is uncomputable, then the single-step broadcast I/O map of
`singleNodeFuncCircuit g` is uncomputable under standard Lean axioms. -/
theorem not_computable_singleNodeFuncCircuit_io_of_not_computable {g : ℕ → ℕ}
    (hg : ¬ Computable g) :
    ¬ Computable (fun x : ℕ ↦ (singleNodeFuncCircuit g).runBroadcast [x] ()) := by
  simpa only [singleNodeFuncCircuit_runBroadcast_singleton] using hg

/-- Halting indicator function $g : \mathbb{N} \to \mathbb{N}$ returning `1` if the $c$-th partial
recursive code halts on input `0`, and `0` otherwise. -/
noncomputable def haltingOracleFun (c : ℕ) : ℕ := by
  classical exact if ((Denumerable.ofNat Nat.Partrec.Code c).eval 0).Dom then 1 else 0
@[simp, grind =] theorem haltingOracleFun_encode_eq_one_iff (code : Nat.Partrec.Code) :
    haltingOracleFun (Encodable.encode code) = 1 ↔ (code.eval 0).Dom := by
  classical simp [haltingOracleFun]

/-- `haltingOracleFun` is uncomputable under standard Lean axioms. -/
theorem not_computable_haltingOracleFun : ¬ Computable haltingOracleFun := by
  intro hcomp; apply ComputablePred.halting_problem 0
  obtain ⟨hdec_eq, heq1⟩ : PrimrecPred fun n : ℕ ↦ n = 1 :=
    PrimrecRel.comp Primrec.eq Primrec.id (_root_.Primrec.const 1)
  have hdec : Computable fun code : Nat.Partrec.Code ↦
      @decide (haltingOracleFun (Encodable.encode code) = 1) (hdec_eq _) :=
    heq1.to_comp.comp (hcomp.comp (Computable.encode (α := Nat.Partrec.Code)))
  classical
  exact ⟨inferInstance, hdec.of_eq fun code ↦ by simp [haltingOracleFun_encode_eq_one_iff]⟩

/-- The 1-node computational circuit over $\mathbb{N}$ whose node computes `haltingOracleFun`,
witnessing super-Turing capability when node functions may be uncomputable. -/
noncomputable def haltingOracleNodeCircuit : CompCircuit Unit ℕ :=
  singleNodeFuncCircuit haltingOracleFun
@[simp, grind =] theorem haltingOracleNodeCircuit_runBroadcast_singleton (x : ℕ) :
    haltingOracleNodeCircuit.runBroadcast [x] () = haltingOracleFun x :=
  singleNodeFuncCircuit_runBroadcast_singleton haltingOracleFun x

/-- The single-step broadcast input-output function of `haltingOracleNodeCircuit` is not computable
by any Turing machine under standard Lean axioms. -/
theorem not_computable_haltingOracleNodeCircuit_io :
    ¬ Computable (fun x : ℕ ↦ haltingOracleNodeCircuit.runBroadcast [x] ()) :=
  not_computable_singleNodeFuncCircuit_io_of_not_computable not_computable_haltingOracleFun

/-- The partial function induced by the single-step broadcast input-output map of
`haltingOracleNodeCircuit` is not `Nat.Partrec` under standard Lean axioms. -/
theorem not_partrec_haltingOracleNodeCircuit_io :
    ¬ Nat.Partrec (fun x : ℕ ↦ Part.some (haltingOracleNodeCircuit.runBroadcast [x] ())) :=
  fun h ↦ not_computable_haltingOracleNodeCircuit_io (Partrec.nat_iff.mpr h)

end Papers.arxiv_2110_00889
