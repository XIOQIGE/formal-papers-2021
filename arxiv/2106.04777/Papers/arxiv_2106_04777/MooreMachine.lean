module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everton R. Lira, Heverton B. de Macêdo,
   Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira, "A reversible system based on hybrid
   toggle radius-4 cellular automata and its application as a block cipher", arXiv:2106.04777,
   https://arxiv.org/abs/2106.04777, DOI: https://doi.org/10.1007/s11047-023-09941-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2106_04777.Defs
import CslibFrontier.Foundations.Combinatorics.Multidigraph.BEST
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_04777.Reversibility

/-!
# Formal Analysis: Moore Machine, De Bruijn Graph Isomorphism, and Hamiltonian Circuits

Formalizes Section 5 (`\label{sec:formal}`, `main.tex:523-546`) of Lira, de Macêdo, Lima, Alt,
and Oliveira (`arXiv:2106.04777`):

* Modeling HCA backward evolution as a Moore machine (`MooreMachine`, extending `Cslib.Automata.DA`)
  over input alphabet `Σ₁ = Bool` and output alphabet `Σ₂ = Option Bool` (`{0, 1, ε}`), with
  transient border prefix states `s_i` and cyclic main-rule states `q_i`.
* Exact reproduction of the Rule 30 / Rule 15 backward trace on `{0100101}` producing `{0110101}`
  along `(s_0, s_2, s_5, q_6, q_1, q_6, q_1, q_2)` (`main.tex:539`).
* Graph isomorphism between the cyclic main-rule transition digraph `backwardMainDigraph r φ`
  and the binary de Bruijn digraph `deBruijnDigraph (2 * r + 1)` for every radius `r` and
  every left-toggle rule `φ`.
* Exact 2-in / 2-out regularity (even total vertex degree `4`, `main.tex:545`).
* Existence of directed Hamiltonian cycles in `deBruijnDigraph n` for every `n ≥ 1` (via the BEST
  theorem `Cslib.Multidigraph.natCard_isEulerianCircuit`) and hence in `backwardMainDigraph r φ`
  for every `r` and every left-toggle rule `φ` (including radius-4 HCA rules).
* Exact count of 2 directed Hamiltonian cycles (starting at `q_0`) for every `r = 1` toggle rule,
  and explicit verification of the two Rule 30 circuits from `main.tex:545`.

## Main definitions

* `Papers.arxiv_2106_04777.MooreMachine`: deterministic Moore machine extending
  `Cslib.Automata.DA`.
* `Papers.arxiv_2106_04777.hcaBackwardMoore`: backward HCA Moore machine for radius `r`.
* `Papers.arxiv_2106_04777.deBruijnDigraph`: binary de Bruijn digraph on `BitString n`.
* `Papers.arxiv_2106_04777.backwardMainDigraph`: cyclic transition digraph on `q_i` states.
* `Papers.arxiv_2106_04777.IsDirectedHamiltonianCycle`: directed Hamiltonian cycle predicate.

## Main results

* `Papers.arxiv_2106_04777.hcaBackwardMoore_computes_backwardLeftOrder`: the backward Moore
  machine computes `backwardLeftOrder` step-for-step.
* `Papers.arxiv_2106_04777.rule30_rule15_example_trace` and `rule30_rule15_example_preimage`.
* `Papers.arxiv_2106_04777.backwardMainDigraph_iso_deBruijn`: isomorphism with `B(2, 2r + 1)`.
* `Papers.arxiv_2106_04777.backwardMainDigraph_even_totalDegree`: every vertex has even degree 4.
* `Papers.arxiv_2106_04777.deBruijnDigraph_exists_hamiltonianCycle` and
  `backwardMainDigraph_exists_hamiltonianCycle`.
* `Papers.arxiv_2106_04777.backwardMainDigraph_r1_card_hamiltonianCycles`: exactly 2 circuits
  for every `r = 1` left-toggle rule (`main.tex:545`).
* `Papers.arxiv_2106_04777.rule30_hamiltonianCycles`: exact match to the two Rule 30 circuits.
-/

public section

namespace Papers.arxiv_2106_04777

open Cslib Cslib.Automata

/-! ### Bit-String Slice Helpers -/

/-- Drop the last bit of a `(m + 1)`-bit string (non-dependent `Fin.init`). -/
@[expose] def initBits {m : ℕ} (u : BitString (m + 1)) : BitString m :=
  fun i => u i.castSucc

/-- Drop the first bit of a `(m + 1)`-bit string (non-dependent `Fin.tail`). -/
@[expose] def tailBits {m : ℕ} (u : BitString (m + 1)) : BitString m :=
  fun i => u i.succ

@[simp] theorem initBits_snoc {m : ℕ} (u : BitString m) (b : Bool) :
    initBits (Fin.snoc u b) = u := by
  funext i; simp [initBits]

@[simp] theorem tailBits_cons {m : ℕ} (b : Bool) (u : BitString m) :
    tailBits (Fin.cons b u) = u := by
  funext i; simp [tailBits]

theorem cons_head_tailBits {m : ℕ} (u : BitString (m + 1)) :
    Fin.cons (u 0) (tailBits u) = u :=
  Fin.cons_self_tail u

theorem snoc_initBits_last {m : ℕ} (u : BitString (m + 1)) :
    Fin.snoc (initBits u) (u (Fin.last m)) = u :=
  Fin.snoc_init_self u

/-! ### Moore Machines Extending `Cslib.Automata.DA` -/

/-- A Moore machine extends a deterministic automaton `Cslib.Automata.DA` with a state-dependent
output function `output : State → Output` (Section 5, `main.tex:526`). -/
@[ext]
structure MooreMachine (State Input Output : Type*) extends DA State Input where
  /-- Output associated with each state (`λ : Q → Σ₂`). -/
  output : State → Output

namespace MooreMachine

variable {State Input Output : Type*}

/-- Recursive state trace `(q, q₁, …, q_k)` visited when reading `xs` from state `q`. -/
@[expose] def traceFrom (M : MooreMachine State Input Output) :
    State → List Input → List State
  | q, [] => [q]
  | q, x :: xs => q :: traceFrom M (M.tr q x) xs

/-- State trace `(q₀, q₁, …, q_k)` visited when reading input list `xs` from `M.start`. -/
@[expose] def stateTrace (M : MooreMachine State Input Output) (xs : List Input) : List State :=
  M.traceFrom M.start xs

/-- Output emitted after processing each nonempty prefix of `xs` (length = `xs.length`). -/
@[expose] def stepOutputs (M : MooreMachine State Input Output) (xs : List Input) : List Output :=
  (M.stateTrace xs).tail.map M.output

@[simp] theorem traceFrom_nil (M : MooreMachine State Input Output) (q : State) :
    M.traceFrom q [] = [q] := rfl

@[simp] theorem traceFrom_cons (M : MooreMachine State Input Output) (q : State)
    (x : Input) (xs : List Input) :
    M.traceFrom q (x :: xs) = q :: M.traceFrom (M.tr q x) xs := rfl

@[simp] theorem stateTrace_nil (M : MooreMachine State Input Output) :
    M.stateTrace [] = [M.start] := rfl

@[simp] theorem length_traceFrom (M : MooreMachine State Input Output)
    (q : State) (xs : List Input) :
    (M.traceFrom q xs).length = xs.length + 1 := by
  induction xs generalizing q with
  | nil => rfl
  | cons a as ih => simp [ih]

@[simp] theorem length_stateTrace (M : MooreMachine State Input Output) (xs : List Input) :
    (M.stateTrace xs).length = xs.length + 1 :=
  M.length_traceFrom M.start xs

theorem getElem_traceFrom (M : MooreMachine State Input Output)
    (q : State) (xs : List Input) (i : ℕ) (hi : i < xs.length + 1) :
    (M.traceFrom q xs)[i]'(by rw [length_traceFrom]; exact hi) =
      M.mtr q (xs.take i) := by
  induction i generalizing q xs with
  | zero =>
    cases xs <;> simp [FLTS.mtr]
  | succ k ih =>
    cases xs with
    | nil => simp at hi
    | cons a as =>
      simp only [traceFrom_cons, List.getElem_cons_succ, List.take_succ_cons, FLTS.mtr,
        List.foldl_cons]
      exact ih (M.tr q a) as (by simp at hi; omega)

theorem getElem_stateTrace (M : MooreMachine State Input Output) (xs : List Input)
    (i : ℕ) (hi : i < xs.length + 1) :
    (M.stateTrace xs)[i]'(by rw [length_stateTrace]; exact hi) =
      M.mtr M.start (xs.take i) :=
  M.getElem_traceFrom M.start xs i hi

end MooreMachine

/-! ### Backward HCA Moore Machine (Section 5, `main.tex:526-541`) -/

/-- State space of the backward HCA Moore machine for radius `r`:
* `prefixState len bits` (`s_i` states): transient prefix states after reading `len ≤ 2r` border
  input bits (stored oldest-first as `bits : BitString len.val`).
* `mainState q` (`q_i` states): cyclic main-rule states indexed by `q : BitString (2 * r + 1)`,
  where `q 0` is the current input bit and `tailBits q` holds the `2 * r` most recently computed
  pre-image bits. -/
inductive BackwardMooreState (r : ℕ) : Type
  /-- Transient prefix state after reading `len ≤ 2r` border bits. -/
  | prefixState (len : Fin (2 * r + 1)) (bits : BitString len.val)
  /-- Cyclic main-rule state `q_i` storing `(inputBit, prevPreimageBits)`. -/
  | mainState (q : BitString (2 * r + 1))
  deriving DecidableEq

/-- Transition function of the cyclic main-rule component `q_i` for a left-toggle rule `φm`:
on input `w'`, shifts in `w'` at position `0` and the newly computed pre-image bit `φm q` at
position `1`, dropping the oldest bit `q (2r)` (`main.tex:526, 539`). -/
@[expose] def mainStep {r : ℕ} (φm : CARule r)
    (q : BitString (2 * r + 1)) (w' : Bool) : BitString (2 * r + 1) :=
  Fin.cons w' (initBits (Fin.cons (φm q) (tailBits q)))

/-- Backward HCA Moore machine for radius `r` with left-toggle main rule `φm` and border rule
`φb` (Section 5, `main.tex:526, 539`). -/
@[expose] def hcaBackwardMoore (r : ℕ) (φm φb : CARule r) :
    MooreMachine (BackwardMooreState r) Bool (Option Bool) where
  start := .prefixState ⟨0, Nat.succ_pos _⟩ (fun i => Fin.elim0 i)
  tr
    | .prefixState len bits, b =>
      if h : len.val < 2 * r then
        .prefixState ⟨len.val + 1, by omega⟩ (Fin.snoc bits b)
      else
        let borderPre : BitString (2 * r) := fun j =>
          φb (fun _ => bits ⟨2 * r - 1 - j.val, by omega⟩)
        .mainState (Fin.cons b borderPre)
    | .mainState q, b => .mainState (mainStep φm q b)
  output
    | .prefixState len bits =>
      if h : len.val = 0 then
        none
      else
        some (φb (fun _ => bits ⟨len.val - 1, by omega⟩))
    | .mainState q => some (φm q)

/-- Cyclic-descending input tape for left-toggle backward evolution:
entry `t` (`0 ≤ t < N`) is `s[(2r - 1 - t) mod N]` (matching `main.tex:539`). -/
@[expose] def backwardInputTape (r N : ℕ) [NeZero N] (s : BitString N) : List Bool :=
  List.ofFn (fun t : Fin N => s (modIdx (2 * (r : ℤ) - 1 - (t : ℤ))))

private theorem hcaBackwardMoore_mtr_spec {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) :
    ∀ t : ℕ, t ≤ N →
      (h : t ≤ 2 * r) →
      (hcaBackwardMoore r φm φb).mtr (hcaBackwardMoore r φm φb).start
        ((backwardInputTape r N s).take t) =
        .prefixState ⟨t, by omega⟩
          (fun j => s (modIdx (2 * (r : ℤ) - 1 - (j : ℤ)))) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    simp only [List.take_zero, FLTS.mtr_nil_eq, hcaBackwardMoore]
    congr 1
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    intro hkN hkr
    have hlt : k < (backwardInputTape r N s).length := by
      simp only [backwardInputTape, List.length_ofFn]; omega
    rw [List.take_succ_eq_append_getElem hlt, FLTS.mtr_append_eq,
      ih (by omega) (by omega)]
    simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil, hcaBackwardMoore]
    have hklt : k < 2 * r := by omega
    simp only [hklt, ↓reduceDIte]
    congr 1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last, backwardInputTape, List.getElem_ofFn, Fin.val_last]
    · intro j'
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]

private theorem hcaBackwardMoore_mtr_main {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) :
    ∀ t : ℕ, 2 * r < t → t ≤ N →
      (hcaBackwardMoore r φm φb).mtr (hcaBackwardMoore r φm φb).start
        ((backwardInputTape r N s).take t) =
        .mainState (Fin.cons (s (modIdx (2 * (r : ℤ) - 1 - ((t - 1 : ℕ) : ℤ))))
          (fun j : Fin (2 * r) => backwardLeftOrder r N φm φb s (t - 2 - j.val))) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ k ih =>
    intro hkr hkN
    have hlt : k < (backwardInputTape r N s).length := by
      simp only [backwardInputTape, List.length_ofFn]; omega
    rw [List.take_succ_eq_append_getElem hlt, FLTS.mtr_append_eq]
    by_cases heq : k = 2 * r
    · subst heq
      rw [hcaBackwardMoore_mtr_spec φm φb s (2 * r) (by omega) (le_refl _)]
      simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil, hcaBackwardMoore,
        lt_self_iff_false, ↓reduceDIte]
      congr 1
      funext idx
      refine Fin.cases ?_ ?_ idx
      · simp only [Fin.cons_zero, backwardInputTape, List.getElem_ofFn, Nat.add_sub_cancel]
      · intro j
        simp only [Fin.cons_succ]
        have hjlt : 2 * r - 1 - j.val < 2 * r := by omega
        have heq_idx : 2 * r + 1 - 2 - j.val = 2 * r - 1 - j.val := by omega
        rw [heq_idx, backwardLeftOrder_lt φm φb s hjlt]
    · have hkgt : 2 * r < k := by omega
      rw [ih hkgt (by omega)]
      simp only [FLTS.mtr, List.foldl_cons, List.foldl_nil, hcaBackwardMoore, mainStep]
      congr 1
      funext idx
      refine Fin.cases ?_ ?_ idx
      · simp only [Fin.cons_zero, backwardInputTape, List.getElem_ofFn, Nat.add_sub_cancel]
      · intro j
        simp only [Fin.cons_succ, initBits]
        cases hj0 : j.val with
        | zero =>
          have hj_eq : j.castSucc = 0 := by ext; simp [hj0]
          rw [hj_eq, Fin.cons_zero]
          have hsub : k + 1 - 2 - 0 = k - 1 := by omega
          have hnotlt : ¬ (k - 1 < 2 * r) := by omega
          rw [hsub, backwardLeftOrder_ge φm φb s hnotlt]
          congr 1
          funext c
          refine Fin.cases ?_ ?_ c
          · simp
          · intro c'
            simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
            congr 1; omega
        | succ m =>
          have hm : m < 2 * r := by omega
          have hj_eq : j.castSucc = Fin.succ ⟨m, hm⟩ := by ext; simp [hj0]
          rw [hj_eq, Fin.cons_succ, tailBits_cons]
          congr 1; dsimp only; omega

/-- The backward HCA Moore machine computes `backwardLeftOrder` bit-for-bit on the cyclic
descending input tape (`main.tex:526, 539`). -/
theorem hcaBackwardMoore_computes_backwardLeftOrder {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) (t : ℕ) (ht : t < N) :
    (hcaBackwardMoore r φm φb).output
      ((hcaBackwardMoore r φm φb).mtr (hcaBackwardMoore r φm φb).start
        ((backwardInputTape r N s).take (t + 1))) =
      some (backwardLeftOrder r N φm φb s t) := by
  by_cases hlt : t < 2 * r
  · rw [hcaBackwardMoore_mtr_spec φm φb s (t + 1) (by omega) (by omega)]
    simp only [hcaBackwardMoore, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [backwardLeftOrder_lt φm φb s hlt]
  · rw [hcaBackwardMoore_mtr_main φm φb s (t + 1) (by omega) (by omega)]
    simp only [hcaBackwardMoore, Nat.add_sub_cancel]
    rw [backwardLeftOrder_ge φm φb s hlt]
    congr 2
    funext c
    refine Fin.cases ?_ ?_ c
    · simp
    · intro c'
      simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      congr 1; omega

/-! ### Rule 30 + Rule 15 Worked Example (`main.tex:539`) -/

/-- State numbering for `r = 1` matching Figure 10 (right) and `main.tex:539`:
transient prefix states `s_0, …, s_6` (heap index `2^len - 1 + val`) and cyclic states
`q_0, …, q_7` (`msbEquivFin 3 q`). -/
@[expose] def mooreStateLabel : BackwardMooreState 1 → Fin 7 ⊕ Fin 8
  | .prefixState len bits =>
    Sum.inl ⟨(2 ^ len.val - 1) + (msbEquivFin len.val bits : ℕ), by
      have hbit := (msbEquivFin len.val bits).isLt
      rcases len with ⟨l, hl⟩
      rcases l with _ | _ | _ | l
      · simp
      · simp at hbit ⊢; omega
      · simp at hbit ⊢; omega
      · omega⟩
  | .mainState q => Sum.inr (msbEquivFin 3 q)

/-- Exact verification of the backward Moore machine state trace in Section 5 (`main.tex:539`):
for Rule 30 (`{01111000}`), contour Rule 15 (`{11110000}`), and 7-bit input `{0100101}`, the
machine visits `(s_0, s_2, s_5, q_6, q_1, q_6, q_1, q_2)`. -/
theorem rule30_rule15_example_trace :
    let s : BitString 7 := ![false, true, false, false, true, false, true]
    let M := hcaBackwardMoore 1 rule30 rule15
    (M.stateTrace (backwardInputTape 1 7 s)).map mooreStateLabel =
      [Sum.inl 0, Sum.inl 2, Sum.inl 5,
       Sum.inr 6, Sum.inr 1, Sum.inr 6, Sum.inr 1, Sum.inr 2] := by
  decide

/-- Exact verification of the computed pre-image in Section 5 (`main.tex:539`):
for Rule 30, contour Rule 15, and input `{0100101}`, the unique pre-image is `{0110101}` and its
forward evolution recovers `{0100101}`. -/
theorem rule30_rule15_example_preimage :
    let s : BitString 7 := ![false, true, false, false, true, false, true]
    let p : BitString 7 := ![false, true, true, false, true, false, true]
    backwardStep .left 1 rule30 rule15 s = p ∧ forwardStep 1 rule30 rule15 p = s := by
  intro s p
  have hfwd : forwardStep 1 rule30 rule15 p = s := by decide
  refine ⟨?_, hfwd⟩
  rw [← hfwd]
  exact backwardStep_forwardStep (by decide : 2 * 1 ≤ 7)
    (isToggle_left_iff.mpr isLeftToggle_rule30) isBorderRule_left_rule15 p

/-! ### Binary De Bruijn Digraph and Main-Rule Transition Digraph -/

/-- Binary de Bruijn digraph `B(2, n)` on `BitString n` (right-shift orientation matching the
backward Moore machine): `u → v` iff `initBits u = tailBits v` (i.e., `v = Fin.cons b (initBits u)`
for some `b : Bool`). -/
@[expose] def deBruijnDigraph : (n : ℕ) → Digraph (BitString n)
  | 0 => ⟨fun _ _ => True⟩
  | _ + 1 => ⟨fun u v => initBits u = tailBits v⟩

instance (n : ℕ) : DecidableRel (deBruijnDigraph n).Adj :=
  match n with
  | 0 => inferInstanceAs (DecidableRel fun _ _ => True)
  | _ + 1 => inferInstanceAs (DecidableRel fun u v => initBits u = tailBits v)

/-- Cyclic main-rule transition digraph `G_φ` on the `2^(2r+1)` states `q_i` (`BitString (2r+1)`)
of the backward Moore machine for a radius-`r` rule `φ` (Section 5, `main.tex:541-545`). -/
@[expose] def backwardMainDigraph (r : ℕ) (φ : CARule r) : Digraph (BitString (2 * r + 1)) where
  Adj q q' := ∃ w' : Bool, mainStep φ q w' = q'

instance {r : ℕ} (φ : CARule r) : DecidableRel (backwardMainDigraph r φ).Adj :=
  inferInstanceAs (DecidableRel fun q q' => ∃ w' : Bool, mainStep φ q w' = q')

/-- The involutive state relabeling `Ψ_φ(w, y₁, …, y₂ᵣ) = (φ(w, y₁, …, y₂ᵣ), y₁, …, y₂ᵣ)`
conjugating the backward Moore transition graph `G_φ` to the de Bruijn digraph `B(2, 2r + 1)`. -/
@[expose] def stateRelabel {r : ℕ} (φ : CARule r) (q : BitString (2 * r + 1)) :
    BitString (2 * r + 1) :=
  Fin.cons (φ q) (tailBits q)

theorem stateRelabel_involutive {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ)
    (q : BitString (2 * r + 1)) :
    stateRelabel φ (stateRelabel φ q) = q := by
  have h1 : φ (Fin.cons (φ q) (tailBits q)) = q 0 := by
    have hq := hφ.involutive (q 0) (tailBits q)
    rwa [cons_head_tailBits] at hq
  simp only [stateRelabel, tailBits_cons, h1]
  exact cons_head_tailBits q

/-- Bijection `Ψ_φ : BitString (2 * r + 1) ≃ BitString (2 * r + 1)` for any left-toggle rule `φ`. -/
@[expose] def stateRelabelEquiv {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ) :
    Equiv.Perm (BitString (2 * r + 1)) where
  toFun := stateRelabel φ
  invFun := stateRelabel φ
  left_inv := stateRelabel_involutive hφ
  right_inv := stateRelabel_involutive hφ

/-- **De Bruijn Isomorphism Theorem** (Section 5, `main.tex:541-545`): for every radius `r` and
every left-toggle rule `φ`, the involution `Ψ_φ` is a digraph isomorphism between the backward
Moore cyclic graph `backwardMainDigraph r φ` and the binary de Bruijn digraph
`deBruijnDigraph (2 * r + 1)`. -/
theorem backwardMainDigraph_iso_deBruijn {r : ℕ} {φ : CARule r}
    (q q' : BitString (2 * r + 1)) :
    (backwardMainDigraph r φ).Adj q q' ↔
      (deBruijnDigraph (2 * r + 1)).Adj (stateRelabel φ q) (stateRelabel φ q') := by
  constructor
  · rintro ⟨w', rfl⟩
    change initBits (Fin.cons (φ q) (tailBits q)) =
      tailBits (Fin.cons (φ (mainStep φ q w')) (tailBits (mainStep φ q w')))
    simp only [tailBits_cons, mainStep]
  · intro hadj
    change initBits (Fin.cons (φ q) (tailBits q)) =
      tailBits (Fin.cons (φ q') (tailBits q')) at hadj
    simp only [tailBits_cons] at hadj
    refine ⟨q' 0, ?_⟩
    rw [mainStep, hadj, cons_head_tailBits]

/-! ### Even Vertex Degree (`out-degree = in-degree = 2`, Total Degree `4`) -/

/-- Out-degree of vertex `v` in a finite decidable digraph `G`. -/
@[expose] def digraphOutDegree {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w).card

/-- In-degree of vertex `v` in a finite decidable digraph `G`. -/
@[expose] def digraphInDegree {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj u v).card

/-- Every vertex in `deBruijnDigraph (m + 1)` has out-degree 2. -/
theorem deBruijnDigraph_outDegree (m : ℕ) (u : BitString (m + 1)) :
    digraphOutDegree (deBruijnDigraph (m + 1)) u = 2 := by
  have hset : Finset.univ.filter (fun v : BitString (m + 1) =>
      (deBruijnDigraph (m + 1)).Adj u v) =
      {Fin.cons false (initBits u), Fin.cons true (initBits u)} := by
    ext v
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    change initBits u = tailBits v ↔ _
    constructor
    · intro h
      cases hv0 : v 0
      · left; rw [← cons_head_tailBits v, hv0, ← h]
      · right; rw [← cons_head_tailBits v, hv0, ← h]
    · rintro (rfl | rfl) <;> simp
  rw [digraphOutDegree, hset, Finset.card_pair]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Every vertex in `deBruijnDigraph (m + 1)` has in-degree 2. -/
theorem deBruijnDigraph_inDegree (m : ℕ) (v : BitString (m + 1)) :
    digraphInDegree (deBruijnDigraph (m + 1)) v = 2 := by
  have hset : Finset.univ.filter (fun u : BitString (m + 1) =>
      (deBruijnDigraph (m + 1)).Adj u v) =
      {Fin.snoc (tailBits v) false, Fin.snoc (tailBits v) true} := by
    ext u
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    change initBits u = tailBits v ↔ _
    constructor
    · intro h
      cases hul : u (Fin.last m)
      · left; rw [← snoc_initBits_last u, hul, h]
      · right; rw [← snoc_initBits_last u, hul, h]
    · rintro (rfl | rfl) <;> simp
  rw [digraphInDegree, hset, Finset.card_pair]
  intro h
  have hl := congrFun h (Fin.last m)
  simp at hl

/-- Every vertex of `backwardMainDigraph r φ` has out-degree 2 (Section 5, `main.tex:545`). -/
theorem backwardMainDigraph_outDegree {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ)
    (q : BitString (2 * r + 1)) :
    digraphOutDegree (backwardMainDigraph r φ) q = 2 := by
  rw [digraphOutDegree]
  have heq : (Finset.univ.filter fun w => (backwardMainDigraph r φ).Adj q w).card =
      (Finset.univ.filter fun w =>
        (deBruijnDigraph (2 * r + 1)).Adj (stateRelabel φ q) w).card := by
    refine Finset.card_bij (fun w _ => stateRelabel φ w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, (backwardMainDigraph_iso_deBruijn q w).mp hw.2⟩
    · intro a _ b _ h
      exact (stateRelabelEquiv hφ).injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨stateRelabel φ w, ?_, stateRelabel_involutive hφ w⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [backwardMainDigraph_iso_deBruijn, stateRelabel_involutive hφ]
      exact hw.2
  rw [heq]
  exact deBruijnDigraph_outDegree (2 * r) (stateRelabel φ q)

/-- Every vertex of `backwardMainDigraph r φ` has in-degree 2 (Section 5, `main.tex:545`). -/
theorem backwardMainDigraph_inDegree {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ)
    (q : BitString (2 * r + 1)) :
    digraphInDegree (backwardMainDigraph r φ) q = 2 := by
  rw [digraphInDegree]
  have heq : (Finset.univ.filter fun u => (backwardMainDigraph r φ).Adj u q).card =
      (Finset.univ.filter fun u =>
        (deBruijnDigraph (2 * r + 1)).Adj u (stateRelabel φ q)).card := by
    refine Finset.card_bij (fun u _ => stateRelabel φ u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, (backwardMainDigraph_iso_deBruijn u q).mp hu.2⟩
    · intro a _ b _ h
      exact (stateRelabelEquiv hφ).injective h
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨stateRelabel φ u, ?_, stateRelabel_involutive hφ u⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [backwardMainDigraph_iso_deBruijn, stateRelabel_involutive hφ]
      exact hu.2
  rw [heq]
  exact deBruijnDigraph_inDegree (2 * r) (stateRelabel φ q)

/-- Total vertex degree `outDegree + inDegree` in `backwardMainDigraph r φ` is `4` (even),
formalizing `main.tex:545` ("the vertex degree is even"). -/
theorem backwardMainDigraph_even_totalDegree {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ)
    (q : BitString (2 * r + 1)) :
    Even (digraphOutDegree (backwardMainDigraph r φ) q +
      digraphInDegree (backwardMainDigraph r φ) q) := by
  rw [backwardMainDigraph_outDegree hφ, backwardMainDigraph_inDegree hφ]
  exact ⟨2, rfl⟩

/-! ### Directed Hamiltonian Cycles via the BEST Theorem -/

/-- A directed Hamiltonian cycle of a digraph `G` on an `n`-element vertex set: a bijection
`c : Fin n → V` such that `G.Adj (c i) (c ((i + 1) mod n))` for every `i`. -/
def IsDirectedHamiltonianCycle {V : Type*} {n : ℕ} [NeZero n]
    (G : Digraph V) (c : Fin n → V) : Prop :=
  Function.Bijective c ∧ ∀ i : Fin n, G.Adj (c i) (c (modIdx ((i : ℤ) + 1)))

theorem IsDirectedHamiltonianCycle.bijective {V : Type*} {n : ℕ} [NeZero n]
    {G : Digraph V} {c : Fin n → V} (hc : IsDirectedHamiltonianCycle G c) :
    Function.Bijective c := hc.1

theorem IsDirectedHamiltonianCycle.adj {V : Type*} {n : ℕ} [NeZero n]
    {G : Digraph V} {c : Fin n → V} (hc : IsDirectedHamiltonianCycle G c) (i : Fin n) :
    G.Adj (c i) (c (modIdx ((i : ℤ) + 1))) := hc.2 i

/-- Multidigraph source map `dbSrc e = tailBits e` on `B(2, m)` whose line digraph is
`deBruijnDigraph (m + 1)`. -/
private def dbSrc (m : ℕ) (e : BitString (m + 1)) : BitString m := tailBits e

/-- Multidigraph target map `dbTgt e = initBits e` on `B(2, m)`. -/
private def dbTgt (m : ℕ) (e : BitString (m + 1)) : BitString m := initBits e

private theorem dbSrc_card (m : ℕ) (v : BitString m) :
    (Finset.univ.filter fun e : BitString (m + 1) => dbSrc m e = v).card = 2 := by
  have hset : Finset.univ.filter (fun e : BitString (m + 1) => dbSrc m e = v) =
      {Fin.cons false v, Fin.cons true v} := by
    ext e
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    change tailBits e = v ↔ _
    constructor
    · intro h
      cases he0 : e 0
      · left; rw [← cons_head_tailBits e, he0, h]
      · right; rw [← cons_head_tailBits e, he0, h]
    · rintro (rfl | rfl) <;> simp
  rw [hset, Finset.card_pair]
  intro h
  have h0 := congrFun h 0
  simp at h0

private theorem dbTgt_card (m : ℕ) (v : BitString m) :
    (Finset.univ.filter fun e : BitString (m + 1) => dbTgt m e = v).card = 2 := by
  have hset : Finset.univ.filter (fun e : BitString (m + 1) => dbTgt m e = v) =
      {Fin.snoc v false, Fin.snoc v true} := by
    ext e
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    change initBits e = v ↔ _
    constructor
    · intro h
      cases hel : e (Fin.last m)
      · left; rw [← snoc_initBits_last e, hel, h]
      · right; rw [← snoc_initBits_last e, hel, h]
    · rintro (rfl | rfl) <;> simp
  rw [hset, Finset.card_pair]
  intro h
  have hl := congrFun h (Fin.last m)
  simp at hl

private def zeroShiftStep (m : ℕ) (v : BitString m) : BitString m :=
  initBits (Fin.cons false v)

private theorem zeroShiftStep_iterate_eq_false (m : ℕ) :
    ∀ k : ℕ, ∀ (v : BitString m) (i : Fin m), i.val < k →
      (zeroShiftStep m)^[k] v i = false := by
  intro k
  induction k with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro v i hi
    rw [Function.iterate_succ_apply']
    cases hi0 : i.val with
    | zero =>
      have hi_eq : i.castSucc = 0 := by ext; simp [hi0]
      simp only [zeroShiftStep, initBits, hi_eq, Fin.cons_zero]
    | succ j =>
      have hj : j < m := by omega
      have hi_eq : i.castSucc = Fin.succ ⟨j, hj⟩ := by ext; simp [hi0]
      simp only [zeroShiftStep, initBits, hi_eq, Fin.cons_succ]
      exact ih v ⟨j, hj⟩ (by dsimp only; omega)

private theorem zeroShiftStep_iterate_m (m : ℕ) (v : BitString m) :
    (zeroShiftStep m)^[m] v = fun _ => false := by
  funext i
  exact zeroShiftStep_iterate_eq_false m m v i i.isLt

/-- Explicit spanning in-arborescence of `B(2, m)` rooted at `0^m`: every vertex `v ≠ 0^m`
takes the arc shifting in `false`. -/
private def dbZeroArborescence (m : ℕ) :
    { f : { v : BitString m // v ≠ fun _ => false } → BitString (m + 1) //
      Cslib.Multidigraph.IsInArborescence (dbSrc m) (dbTgt m) (fun _ => false) f } :=
  ⟨fun v => Fin.cons false v.1,
    { src_eq := fun v => by simp [dbSrc]
      reachable := fun v => by
        have hreach := Cslib.Multidigraph.reflTransGen_of_iterate_eq
          (r := (fun _ : Fin m => false)) (p := zeroShiftStep m) (zeroShiftStep_iterate_m m v)
        have hlift : ∀ w,
            Relation.ReflTransGen (fun u w => u ≠ (fun _ => false) ∧ zeroShiftStep m u = w) v w →
            Relation.ReflTransGen
              (fun a b => ∃ h : a ≠ (fun _ => false), dbTgt m (Fin.cons false a) = b) v w := by
          intro w hw
          induction hw with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih => exact ih.tail ⟨hstep.1, hstep.2⟩
        exact hlift _ hreach }⟩

private theorem eulerian_list_length {m : ℕ} {e₀ : BitString (m + 1)}
    {l : List (BitString (m + 1))}
    (hl : Cslib.Multidigraph.IsEulerianCircuit (dbSrc m) (dbTgt m) e₀ l) :
    l.length = 2 ^ (m + 1) := by
  have hperm : l.toFinset = Finset.univ := by
    ext e
    simp [hl.mem e]
  rw [← List.toFinset_card_of_nodup hl.nodup, hperm, Finset.card_univ, BitString.card]

private theorem hamiltonian_of_eulerian {m : ℕ} {e₀ : BitString (m + 1)}
    {l : List (BitString (m + 1))}
    (hl : Cslib.Multidigraph.IsEulerianCircuit (dbSrc m) (dbTgt m) e₀ l) :
    let hlen := eulerian_list_length hl
    let c : Fin (2 ^ (m + 1)) → BitString (m + 1) := fun i => l[i.val]'(by omega)
    IsDirectedHamiltonianCycle (deBruijnDigraph (m + 1)) c ∧ c 0 = e₀ := by
  have hlen : l.length = 2 ^ (m + 1) := eulerian_list_length hl
  have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
  let c : Fin (2 ^ (m + 1)) → BitString (m + 1) := fun i => l[i.val]'(by omega)
  have hne : l ≠ [] := fun h => by
    rw [h] at hlen; simp only [List.length_nil] at hlen; omega
  have hc0 : c 0 = e₀ := by
    have hh := hl.head
    rw [List.head?_eq_some_head hne] at hh
    have hhead := Option.some.inj hh
    simpa [c, List.head_eq_getElem_zero] using hhead
  have hbij : Function.Bijective c := by
    constructor
    · intro i j hij
      have hidx : i.val = j.val := (hl.nodup.getElem_inj_iff).mp hij
      exact Fin.ext hidx
    · intro x
      obtain ⟨idx, hidx, hx⟩ := List.getElem_of_mem (hl.mem x)
      exact ⟨⟨idx, by omega⟩, hx⟩
  have hadj : ∀ i : Fin (2 ^ (m + 1)),
      (deBruijnDigraph (m + 1)).Adj (c i) (c (modIdx ((i : ℤ) + 1))) := by
    intro i
    by_cases hlast : i.val + 1 < 2 ^ (m + 1)
    · have hnext : modIdx (N := 2 ^ (m + 1)) ((i : ℤ) + 1) = ⟨i.val + 1, hlast⟩ := by
        rw [show (i : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ) by push_cast; rfl]
        exact modIdx_nat_lt hlast
      rw [hnext]
      exact List.isChain_iff_getElem.mp hl.isChain i.val (by omega)
    · have hi_eq : i.val = 2 ^ (m + 1) - 1 := by omega
      have hnext : modIdx (N := 2 ^ (m + 1)) ((i : ℤ) + 1) = 0 := by
        rw [show (i : ℤ) + 1 = ((2 ^ (m + 1) : ℕ) : ℤ) by omega]
        ext
        rw [modIdx_natCast, Nat.mod_self, Fin.val_zero]
      rw [hnext, hc0]
      have hgetLast : l.getLast? = some (c i) := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        congr 1
        simp only [c, hi_eq, hlen]
      exact hl.getLast (c i) hgetLast
  exact ⟨⟨hbij, hadj⟩, hc0⟩

/-- Equivalence between directed Hamiltonian cycles of `B(2, m + 1)` starting at `e₀` and
Eulerian circuits of `B(2, m)` starting at `e₀`. -/
private def hamiltonianEquivEulerian (m : ℕ) (e₀ : BitString (m + 1)) :
    { c : Fin (2 ^ (m + 1)) → BitString (m + 1) //
      IsDirectedHamiltonianCycle (deBruijnDigraph (m + 1)) c ∧ c 0 = e₀ } ≃
    { l : List (BitString (m + 1)) //
      Cslib.Multidigraph.IsEulerianCircuit (dbSrc m) (dbTgt m) e₀ l } where
  toFun c :=
    ⟨List.ofFn c.1,
      { nodup := List.nodup_ofFn.mpr c.2.1.1.injective
        mem := fun e => by
          obtain ⟨i, rfl⟩ := c.2.1.1.surjective e
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        head := by
          have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
          rw [List.head?_eq_getElem?]
          simp only [List.getElem?_ofFn, hpos, ↓reduceDIte]
          congr 1
          exact c.2.2
        isChain := by
          rw [List.isChain_iff_getElem]
          intro i hi
          rw [List.length_ofFn] at hi
          simp only [List.getElem_ofFn]
          have hstep := c.2.1.2 ⟨i, by omega⟩
          have hnext : modIdx (N := 2 ^ (m + 1)) ((⟨i, by omega⟩ : Fin (2 ^ (m + 1))) + 1) =
              ⟨i + 1, by omega⟩ := by
            rw [show ((⟨i, by omega⟩ : Fin (2 ^ (m + 1))) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by
              push_cast; rfl]
            exact modIdx_nat_lt (by omega)
          rw [hnext] at hstep
          exact hstep
        getLast := by
          intro e he
          have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
          have hne : List.ofFn c.1 ≠ [] := by
            intro h; have := congrArg List.length h; simp at this
          rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem] at he
          have heq : c.1 ⟨2 ^ (m + 1) - 1, by omega⟩ = e := by
            have := Option.some.inj he
            simpa only [List.length_ofFn, List.getElem_ofFn] using this
          rw [← heq]
          have hstep := c.2.1.2 ⟨2 ^ (m + 1) - 1, by omega⟩
          have hnext : modIdx (N := 2 ^ (m + 1))
              ((⟨2 ^ (m + 1) - 1, by omega⟩ : Fin (2 ^ (m + 1))) + 1) = 0 := by
            have hadd : ((⟨2 ^ (m + 1) - 1, by omega⟩ : Fin (2 ^ (m + 1))) : ℤ) + 1 =
                ((2 ^ (m + 1) : ℕ) : ℤ) := by
              change ((2 ^ (m + 1) - 1 : ℕ) : ℤ) + 1 = ((2 ^ (m + 1) : ℕ) : ℤ)
              omega
            rw [hadd]
            ext
            rw [modIdx_natCast, Nat.mod_self, Fin.val_zero]
          rw [hnext, c.2.2] at hstep
          exact hstep }⟩
  invFun l :=
    ⟨fun i => l.1[i.val]'(by rw [eulerian_list_length l.2]; exact i.isLt),
      hamiltonian_of_eulerian l.2⟩
  left_inv c := by
    ext i
    simp
  right_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [eulerian_list_length l.2]
    · intro i h1 h2
      simp

/-- **De Bruijn Hamiltonian Cycle Existence Theorem**: for every `n ≥ 1`, the binary de Bruijn
digraph `deBruijnDigraph n` admits a directed Hamiltonian cycle starting at `0^n` (proved via the
BEST theorem `Cslib.Multidigraph.natCard_isEulerianCircuit`). -/
theorem deBruijnDigraph_exists_hamiltonianCycle (m : ℕ) :
    ∃ c : Fin (2 ^ (m + 1)) → BitString (m + 1),
      IsDirectedHamiltonianCycle (deBruijnDigraph (m + 1)) c ∧
      c 0 = fun _ => false := by
  let e₀ : BitString (m + 1) := fun _ => false
  have hbal : ∀ v : BitString m,
      (Finset.univ.filter fun e => dbSrc m e = v).card =
      (Finset.univ.filter fun e => dbTgt m e = v).card := fun v => by
    rw [dbSrc_card, dbTgt_card]
  have hpos : ∀ v : BitString m, ∃ e, dbSrc m e = v := fun v => ⟨Fin.cons false v, by simp [dbSrc]⟩
  have hbest := Cslib.Multidigraph.natCard_isEulerianCircuit (dbSrc m) (dbTgt m) hbal hpos e₀
  have hprod : ∏ v : BitString m, ((Finset.univ.filter fun e => dbSrc m e = v).card - 1).factorial =
      1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    rw [dbSrc_card]
    rfl
  rw [hprod, mul_one] at hbest
  have harb_pos : 0 < Nat.card { f : { v // v ≠ dbSrc m e₀ } → BitString (m + 1) //
      Cslib.Multidigraph.IsInArborescence (dbSrc m) (dbTgt m) (dbSrc m e₀) f } := by
    have hsrc0 : dbSrc m e₀ = fun _ => false := rfl
    rw [hsrc0]
    have : Nonempty { f : { v : BitString m // v ≠ fun _ => false } → BitString (m + 1) //
        Cslib.Multidigraph.IsInArborescence (dbSrc m) (dbTgt m) (fun _ => false) f } :=
      ⟨dbZeroArborescence m⟩
    exact Nat.card_pos
  have heul_pos : 0 < Nat.card { l : List (BitString (m + 1)) //
      Cslib.Multidigraph.IsEulerianCircuit (dbSrc m) (dbTgt m) e₀ l } := by
    rw [hbest]; exact harb_pos
  have hne : Nonempty { l : List (BitString (m + 1)) //
      Cslib.Multidigraph.IsEulerianCircuit (dbSrc m) (dbTgt m) e₀ l } :=
    (Nat.card_pos_iff.mp heul_pos).1
  obtain ⟨l, hl⟩ := hne
  exact ⟨((hamiltonianEquivEulerian m e₀).symm ⟨l, hl⟩).1,
    ((hamiltonianEquivEulerian m e₀).symm ⟨l, hl⟩).2⟩

/-- Transporting a directed Hamiltonian cycle along `stateRelabelEquiv`. -/
private def hamiltonianCycleEquiv {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ) :
    { c : Fin (2 ^ (2 * r + 1)) → BitString (2 * r + 1) //
      IsDirectedHamiltonianCycle (backwardMainDigraph r φ) c ∧
      c 0 = fun _ => false } ≃
    { c : Fin (2 ^ (2 * r + 1)) → BitString (2 * r + 1) //
      IsDirectedHamiltonianCycle (deBruijnDigraph (2 * r + 1)) c ∧
      c 0 = stateRelabel φ (fun _ => false) } where
  toFun c :=
    ⟨fun i => stateRelabel φ (c.1 i),
      ⟨⟨(stateRelabelEquiv hφ).bijective.comp c.2.1.1,
        fun i => (backwardMainDigraph_iso_deBruijn _ _).mp (c.2.1.2 i)⟩,
        congrArg (stateRelabel φ) c.2.2⟩⟩
  invFun c :=
    ⟨fun i => stateRelabel φ (c.1 i),
      ⟨⟨(stateRelabelEquiv hφ).bijective.comp c.2.1.1,
        fun i => (backwardMainDigraph_iso_deBruijn _ _).mpr (by
          rw [stateRelabel_involutive hφ, stateRelabel_involutive hφ]
          exact c.2.1.2 i)⟩,
        by dsimp only; rw [c.2.2, stateRelabel_involutive hφ]⟩⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    exact stateRelabel_involutive hφ (c.1 i)
  right_inv c := by
    apply Subtype.ext
    funext i
    exact stateRelabel_involutive hφ (c.1 i)

/-- **Hamiltonian Circuit Existence for All Toggle Rules** (Section 5, `main.tex:545`): for every
radius `r` (including radius-4 HCA with 512 states) and every left-toggle rule `φ`, the backward
Moore cyclic graph `backwardMainDigraph r φ` has a directed Hamiltonian cycle starting at `q_0`. -/
theorem backwardMainDigraph_exists_hamiltonianCycle {r : ℕ} {φ : CARule r} (hφ : IsLeftToggle φ) :
    ∃ c : Fin (2 ^ (2 * r + 1)) → BitString (2 * r + 1),
      IsDirectedHamiltonianCycle (backwardMainDigraph r φ) c ∧
      c 0 = fun _ => false := by
  obtain ⟨c₀, hc₀, hstart⟩ := deBruijnDigraph_exists_hamiltonianCycle (2 * r)
  let e₁ : BitString (2 * r + 1) := stateRelabel φ (fun _ => false)
  let l₀ := hamiltonianEquivEulerian (2 * r) (fun _ => false) ⟨c₀, hc₀, hstart⟩
  let l₁ := Cslib.Multidigraph.IsEulerianCircuit.equivRotate
    (src := dbSrc (2 * r)) (tgt := dbTgt (2 * r)) (fun _ => false) e₁ l₀
  let c₁ := (hamiltonianEquivEulerian (2 * r) e₁).symm l₁
  let c₂ := (hamiltonianCycleEquiv hφ).symm c₁
  exact ⟨c₂.1, c₂.2⟩

/-- Specialization to HCA (`r = 4`, 512 cyclic states): every left-toggle radius-4 HCA main rule
derived from a key `K` has a directed Hamiltonian cycle in `backwardMainDigraph 4`. -/
theorem hca_backwardMainDigraph_exists_hamiltonianCycle (K : BitString 257)
    (hdir : keyDirection (r := hcaRadius) K = .left) :
    ∃ c : Fin 512 → BitString 9,
      IsDirectedHamiltonianCycle (backwardMainDigraph hcaRadius (createRuleMain (r := hcaRadius) K))
        c ∧
      c 0 = fun _ => false := by
  have htog : IsLeftToggle (createRuleMain (r := hcaRadius) K) := by
    have h := createRuleMain_isToggle (r := hcaRadius) K
    rw [hdir] at h
    exact isToggle_left_iff.mp h
  exact backwardMainDigraph_exists_hamiltonianCycle htog

/-! ### Exact Count of 2 Hamiltonian Circuits for `r = 1` and Rule 30 (`main.tex:545`) -/

private theorem card_arborescences_db2 :
    Nat.card { f : { v : BitString 2 // v ≠ fun _ => false } → BitString 3 //
      Cslib.Multidigraph.IsInArborescence (dbSrc 2) (dbTgt 2) (fun _ => false) f } = 2 := by
  let r₀ : BitString 2 := fun _ => false
  let v01 : { v : BitString 2 // v ≠ r₀ } :=
    ⟨![false, true], by intro h; have := congrFun h 1; simp [r₀] at this⟩
  let v10 : { v : BitString 2 // v ≠ r₀ } :=
    ⟨![true, false], by intro h; have := congrFun h 0; simp [r₀] at this⟩
  let v11 : { v : BitString 2 // v ≠ r₀ } :=
    ⟨![true, true], by intro h; have := congrFun h 0; simp [r₀] at this⟩
  have h01_ne_10 : v01 ≠ v10 := fun h => by
    have := congrFun (congrArg Subtype.val h) 0; simp [v01, v10] at this
  have h11_ne_10 : v11 ≠ v10 := fun h => by
    have := congrFun (congrArg Subtype.val h) 1; simp [v11, v10] at this
  let f₀ : { v : BitString 2 // v ≠ r₀ } → BitString 3 := fun v => Fin.cons false v.1
  let f₁ : { v : BitString 2 // v ≠ r₀ } → BitString 3 := fun v =>
    if v = v10 then ![true, true, false] else Fin.cons false v.1
  have hf₀ : Cslib.Multidigraph.IsInArborescence (dbSrc 2) (dbTgt 2) r₀ f₀ :=
    (dbZeroArborescence 2).2
  have hf₁ : Cslib.Multidigraph.IsInArborescence (dbSrc 2) (dbTgt 2) r₀ f₁ := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · by_cases hv : v = v10
      · subst hv; decide
      · simp [f₁, hv, dbSrc]
    · have hv_cases : v = r₀ ∨ v = v01.1 ∨ v = v10.1 ∨ v = v11.1 := by
        cases hv0 : v 0 <;> cases hv1 : v 1
        · left; funext i; fin_cases i <;> simp [r₀, hv0, hv1]
        · right; left; funext i; fin_cases i <;> simp [v01, hv0, hv1]
        · right; right; left; funext i; fin_cases i <;> simp [v10, hv0, hv1]
        · right; right; right; funext i; fin_cases i <;> simp [v11, hv0, hv1]
      have hstep01 : dbTgt 2 (f₁ v01) = r₀ := by
        simp only [f₁, h01_ne_10, ↓reduceIte]; decide
      have hstep11 : dbTgt 2 (f₁ v11) = v01.1 := by
        simp only [f₁, h11_ne_10, ↓reduceIte]; decide
      have hstep10 : dbTgt 2 (f₁ v10) = v11.1 := by
        simp only [f₁, ↓reduceIte]; decide
      have h01 : Relation.ReflTransGen
          (fun a b => ∃ h : a ≠ r₀, dbTgt 2 (f₁ ⟨a, h⟩) = b) v01.1 r₀ :=
        Relation.ReflTransGen.single ⟨v01.2, hstep01⟩
      have h11 : Relation.ReflTransGen
          (fun a b => ∃ h : a ≠ r₀, dbTgt 2 (f₁ ⟨a, h⟩) = b) v11.1 r₀ :=
        Relation.ReflTransGen.head ⟨v11.2, hstep11⟩ h01
      have h10 : Relation.ReflTransGen
          (fun a b => ∃ h : a ≠ r₀, dbTgt 2 (f₁ ⟨a, h⟩) = b) v10.1 r₀ :=
        Relation.ReflTransGen.head ⟨v10.2, hstep10⟩ h11
      rcases hv_cases with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact h01
      · exact h10
      · exact h11
  let e : Bool ≃ { f : { v : BitString 2 // v ≠ r₀ } → BitString 3 //
      Cslib.Multidigraph.IsInArborescence (dbSrc 2) (dbTgt 2) r₀ f } :=
    { toFun := fun b => if b then ⟨f₁, hf₁⟩ else ⟨f₀, hf₀⟩
      invFun := fun g => (g.1 v10) 0
      left_inv := fun b => by
        cases b
        · simp [f₀]
        · simp [f₁]
      right_inv := by
        intro ⟨g, hg⟩
        have hsrc_v : ∀ v : { v : BitString 2 // v ≠ r₀ }, g v = Fin.cons (g v 0) v.1 := fun v => by
          rw [← cons_head_tailBits (g v), ← hg.src_eq v]; rfl
        have h11_bit : g v11 0 = false := by
          cases htrue : g v11 0
          · rfl
          · exfalso
            have hg11 : g v11 = ![true, true, true] := by
              rw [hsrc_v v11, htrue]; decide
            have hstep11 : dbTgt 2 (g v11) = v11.1 := by rw [hg11]; decide
            have htrap : ∀ w, Relation.ReflTransGen
                (fun a b => ∃ h : a ≠ r₀, dbTgt 2 (g ⟨a, h⟩) = b) v11.1 w → w = v11.1 := by
              intro w hw
              induction hw with
              | refl => rfl
              | tail _ hstep ih =>
                subst ih
                obtain ⟨_, hdb⟩ := hstep
                rw [← hdb]
                exact hstep11
            exact v11.2 (htrap r₀ (hg.reachable v11.1)).symm
        have h01_bit : g v01 0 = false := by
          cases htrue : g v01 0
          · rfl
          · exfalso
            have hg01 : g v01 = ![true, false, true] := by
              rw [hsrc_v v01, htrue]; decide
            have hstep01 : dbTgt 2 (g v01) = v10.1 := by rw [hg01]; decide
            have hg11 : g v11 = ![false, true, true] := by
              rw [hsrc_v v11, h11_bit]; decide
            have hstep11 : dbTgt 2 (g v11) = v01.1 := by rw [hg11]; decide
            have hstep10 : dbTgt 2 (g v10) = v01.1 ∨ dbTgt 2 (g v10) = v11.1 := by
              rw [hsrc_v v10]
              cases g v10 0
              · left; decide
              · right; decide
            have htrap : ∀ w, Relation.ReflTransGen
                (fun a b => ∃ h : a ≠ r₀, dbTgt 2 (g ⟨a, h⟩) = b) v01.1 w →
                w = v01.1 ∨ w = v10.1 ∨ w = v11.1 := by
              intro w hw
              induction hw with
              | refl => exact Or.inl rfl
              | tail _ hstep ih =>
                obtain ⟨_, hdb⟩ := hstep
                rcases ih with rfl | rfl | rfl
                · right; left; rw [← hdb, hstep01]
                · rcases hstep10 with h1 | h2
                  · left; rw [← hdb, h1]
                  · right; right; rw [← hdb, h2]
                · left; rw [← hdb, hstep11]
            rcases htrap r₀ (hg.reachable v01.1) with h1 | h2 | h3
            · exact v01.2 h1.symm
            · exact v10.2 h2.symm
            · exact v11.2 h3.symm
        apply Subtype.ext
        dsimp only
        by_cases h10 : g v10 0 = true
        · simp only [h10, ↓reduceIte]
          funext v
          have hv_eq : v = v01 ∨ v = v10 ∨ v = v11 := by
            cases hv0 : v.1 0 <;> cases hv1 : v.1 1
            · exfalso; apply v.2; funext i; fin_cases i <;> simp [r₀, hv0, hv1]
            · left; apply Subtype.ext; funext i; fin_cases i <;> simp [v01, hv0, hv1]
            · right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v10, hv0, hv1]
            · right; right; apply Subtype.ext; funext i; fin_cases i <;> simp [v11, hv0, hv1]
          rcases hv_eq with rfl | rfl | rfl
          · simp only [f₁, h01_ne_10, ↓reduceIte]; rw [hsrc_v v01, h01_bit]
          · simp only [f₁, ↓reduceIte]; rw [hsrc_v v10, h10]; decide
          · simp only [f₁, h11_ne_10, ↓reduceIte]; rw [hsrc_v v11, h11_bit]
        · have h10f : g v10 0 = false := Bool.eq_false_iff.mpr h10
          simp only [h10f, Bool.false_eq_true, ↓reduceIte]
          funext v
          have hv_eq : v = v01 ∨ v = v10 ∨ v = v11 := by
            cases hv0 : v.1 0 <;> cases hv1 : v.1 1
            · exfalso; apply v.2; funext i; fin_cases i <;> simp [r₀, hv0, hv1]
            · left; apply Subtype.ext; funext i; fin_cases i <;> simp [v01, hv0, hv1]
            · right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [v10, hv0, hv1]
            · right; right; apply Subtype.ext; funext i; fin_cases i <;> simp [v11, hv0, hv1]
          rcases hv_eq with rfl | rfl | rfl
          · rw [hsrc_v v01, h01_bit]
          · rw [hsrc_v v10, h10f]
          · rw [hsrc_v v11, h11_bit] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Exact 2-Hamiltonian-Circuit Theorem for `r = 1`** (Section 5, `main.tex:545`): for every
radius-1 left-toggle rule `φ`, the cyclic backward Moore graph `backwardMainDigraph 1 φ` has
**exactly 2** directed Hamiltonian cycles starting at `q_0 = 000`. -/
theorem backwardMainDigraph_r1_card_hamiltonianCycles {φ : CARule 1} (hφ : IsLeftToggle φ) :
    Nat.card { c : Fin 8 → BitString 3 //
      IsDirectedHamiltonianCycle (backwardMainDigraph 1 φ) c ∧
      c 0 = fun _ => false } = 2 := by
  let e₀ : BitString 3 := fun _ => false
  let e₁ : BitString 3 := stateRelabel φ e₀
  change Nat.card { c : Fin (2 ^ (2 * 1 + 1)) → BitString (2 * 1 + 1) //
    IsDirectedHamiltonianCycle (backwardMainDigraph 1 φ) c ∧
    c 0 = fun _ => false } = 2
  rw [Nat.card_congr (hamiltonianCycleEquiv hφ)]
  rw [Nat.card_congr (hamiltonianEquivEulerian 2 e₁)]
  rw [Cslib.Multidigraph.natCard_isEulerianCircuit_eq (dbSrc 2) (dbTgt 2) e₁ e₀]
  have hbal : ∀ v : BitString 2,
      (Finset.univ.filter fun e => dbSrc 2 e = v).card =
      (Finset.univ.filter fun e => dbTgt 2 e = v).card := fun v => by
    rw [dbSrc_card, dbTgt_card]
  have hpos : ∀ v : BitString 2, ∃ e, dbSrc 2 e = v := fun v => ⟨Fin.cons false v, by simp [dbSrc]⟩
  rw [Cslib.Multidigraph.natCard_isEulerianCircuit (dbSrc 2) (dbTgt 2) hbal hpos e₀]
  have hprod : ∏ v : BitString 2, ((Finset.univ.filter fun e => dbSrc 2 e = v).card - 1).factorial =
      1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    rw [dbSrc_card]; rfl
  rw [hprod, mul_one]
  exact card_arborescences_db2

/-- First Hamiltonian circuit of Rule 30 (`main.tex:545`):
`(q_0, q_4, q_6, q_1, q_2, q_3, q_7, q_5, q_0)`. -/
@[expose] def rule30Circuit1 : Fin 8 → BitString 3 :=
  fun i => (msbEquivFin 3).symm (![0, 4, 6, 1, 2, 3, 7, 5] i)

/-- Second Hamiltonian circuit of Rule 30 (`main.tex:545`):
`(q_0, q_4, q_2, q_3, q_7, q_1, q_6, q_5, q_0)`. -/
@[expose] def rule30Circuit2 : Fin 8 → BitString 3 :=
  fun i => (msbEquivFin 3).symm (![0, 4, 2, 3, 7, 1, 6, 5] i)

/-- **Rule 30 Hamiltonian Circuits Verification** (Section 5, `main.tex:545`):
`(q_0, q_4, q_6, q_1, q_2, q_3, q_7, q_5, q_0)` and
`(q_0, q_4, q_2, q_3, q_7, q_1, q_6, q_5, q_0)` are distinct directed Hamiltonian cycles of
`backwardMainDigraph 1 rule30` starting at `q_0`, and together they exhaust all 2 such circuits. -/
theorem rule30_hamiltonianCycles :
    IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) rule30Circuit1 ∧
    IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) rule30Circuit2 ∧
    rule30Circuit1 0 = (fun _ => false) ∧
    rule30Circuit2 0 = (fun _ => false) ∧
    rule30Circuit1 ≠ rule30Circuit2 ∧
    ∀ c : Fin 8 → BitString 3,
      IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) c →
      c 0 = (fun _ => false) →
      c = rule30Circuit1 ∨ c = rule30Circuit2 := by
  have hc1_start : rule30Circuit1 0 = fun _ => false := by decide
  have hc2_start : rule30Circuit2 0 = fun _ => false := by decide
  have hne : rule30Circuit1 ≠ rule30Circuit2 := by
    intro h
    have h2 := congrFun h 2
    exact absurd h2 (by decide)
  have hc1_bij : Function.Bijective rule30Circuit1 := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hc1_adj : ∀ i : Fin 8,
      (backwardMainDigraph 1 rule30).Adj (rule30Circuit1 i)
        (rule30Circuit1 (modIdx ((i : ℤ) + 1))) := by
    intro i
    fin_cases i <;> decide
  have hc2_bij : Function.Bijective rule30Circuit2 := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hc2_adj : ∀ i : Fin 8,
      (backwardMainDigraph 1 rule30).Adj (rule30Circuit2 i)
        (rule30Circuit2 (modIdx ((i : ℤ) + 1))) := by
    intro i
    fin_cases i <;> decide
  have hc1 : IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) rule30Circuit1 :=
    ⟨hc1_bij, hc1_adj⟩
  have hc2 : IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) rule30Circuit2 :=
    ⟨hc2_bij, hc2_adj⟩
  refine ⟨hc1, hc2, hc1_start, hc2_start, hne, ?_⟩
  intro c hc hstart
  let S := { x : Fin 8 → BitString 3 //
    IsDirectedHamiltonianCycle (backwardMainDigraph 1 rule30) x ∧
    x 0 = fun _ => false }
  have hcard : Nat.card S = 2 := backwardMainDigraph_r1_card_hamiltonianCycles isLeftToggle_rule30
  have : Finite S := Finite.of_injective Subtype.val Subtype.val_injective
  classical
  let : Fintype S := Fintype.ofFinite S
  have hfcard : Fintype.card S = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard
  let x1 : S := ⟨rule30Circuit1, hc1, hc1_start⟩
  let x2 : S := ⟨rule30Circuit2, hc2, hc2_start⟩
  let xc : S := ⟨c, hc, hstart⟩
  have hxne : x1 ≠ x2 := fun h => hne (congrArg Subtype.val h)
  have hsub : ({x1, x2} : Finset S) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hxne, hfcard]
  have hmem : xc ∈ ({x1, x2} : Finset S) := by rw [hsub]; exact Finset.mem_univ xc
  rcases Finset.mem_insert.mp hmem with h | h
  · left; exact congrArg Subtype.val h
  · right; exact congrArg Subtype.val (Finset.mem_singleton.mp h)

end Papers.arxiv_2106_04777
