module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
import Mathlib.Tactic.FinCases

/-!
# Linear-Overhead Framed-Input Compiler for Probabilistic Multi-Tape Turing Machines

This module compiles any closed fair-coin `MultiTapePTM k Bool State` into a deterministic
`MultiTapeTM (k + 2) Bool (PTMFramedState State)` that receives `frame w ++ r` on its read-only
input tape, unframes `w` onto a virtual input tape in `3 * |w| + 4` steps (leaving the input head
positioned at `r[0]`), and then simulates `M` step-for-step reading one coin per transition from
`r` without scanning beyond the consumed prefix.

## Main definitions

* `Papers.lipics_icalp_2021_94.PTMFramedState`: finite control states for the compiled machine.
* `Papers.lipics_icalp_2021_94.ptmToFramedTM`: the deterministic framed-input compiler.
* `Papers.lipics_icalp_2021_94.ptmToFramedDesc`, `ptmToFramedCode`: universal description and
  binary encoding of `ptmToFramedTM M`.

## Main results

* `Papers.lipics_icalp_2021_94.runFrom_ptmToFramedTM`: exact output and halting agreement with
  `M.runClosedConfigFromCoins` in `3 * |w| + 4 + t` steps.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Control states for `ptmToFramedTM`: unframe `w` onto virtual input tape `k` with left sentinel
on tape `k + 1`, then simulate `M` reading coins one bit per step from the outer input tape. -/
inductive PTMFramedState (State : Type)
  | goLeft
  | mark
  | readTag
  | copyBit
  | rewind
  | sim (q : State)
  deriving DecidableEq

instance instFintypePTMFramedState {State : Type} [Fintype State] :
    Fintype (PTMFramedState State) :=
  Fintype.ofEquiv (Fin 5 ⊕ State)
    { toFun := fun s => match s with
        | Sum.inl ⟨0, _⟩ => .goLeft
        | Sum.inl ⟨1, _⟩ => .mark
        | Sum.inl ⟨2, _⟩ => .readTag
        | Sum.inl ⟨3, _⟩ => .copyBit
        | Sum.inl ⟨4, _⟩ => .rewind
        | Sum.inr q => .sim q
      invFun := fun s => match s with
        | .goLeft => Sum.inl ⟨0, by omega⟩
        | .mark => Sum.inl ⟨1, by omega⟩
        | .readTag => Sum.inl ⟨2, by omega⟩
        | .copyBit => Sum.inl ⟨3, by omega⟩
        | .rewind => Sum.inl ⟨4, by omega⟩
        | .sim q => Sum.inr q
      left_inv := fun s => by
        rcases s with i | q
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Helper: apply work-tape updates only on tapes `k` (virtual input) and `k + 1` (left flag). -/
private def vipFlagActs (k : ℕ) (a0 a1 : Option (Option Bool) × SignType) :
    Fin (k + 2) → Option (Option Bool) × SignType :=
  Fin.append (fun _ : Fin k => (none, (0 : SignType))) ![a0, a1]

/-- Deterministic multi-tape Turing machine that on input `frame w ++ r` unframes `w` in
`3 * |w| + 4` steps and then simulates `M` on input `w` using successive bits of `r` as coins,
consuming one coin per step and halting immediately when `M` halts. -/
def ptmToFramedTM {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State) :
    MultiTapeTM (k + 2) Bool (PTMFramedState State) :=
  MultiTapeTM.ofTr .goLeft fun st inp work =>
    match st with
    | .goLeft =>
      { inputTape := 0
        workTapes := vipFlagActs k (none, 0) (none, -1)
        output := none
        state := some .mark }
    | .mark =>
      { inputTape := 0
        workTapes := vipFlagActs k (none, 0) (some (some true), 1)
        output := none
        state := some .readTag }
    | .readTag =>
      match inp with
      | some true =>
        { inputTape := 1
          workTapes := vipFlagActs k (none, 0) (none, 0)
          output := none
          state := some .copyBit }
      | _ =>
        { inputTape := 1
          workTapes := vipFlagActs k (none, -1) (none, -1)
          output := none
          state := some .rewind }
    | .copyBit =>
      { inputTape := 1
        workTapes := vipFlagActs k (some inp, 1) (none, 1)
        output := none
        state := some .readTag }
    | .rewind =>
      match work (Fin.natAdd k 1) with
      | some _ =>
        { inputTape := 0
          workTapes := vipFlagActs k (none, 1) (none, 1)
          output := none
          state := some (.sim M.initial) }
      | none =>
        { inputTape := 0
          workTapes := vipFlagActs k (none, -1) (none, -1)
          output := none
          state := some .rewind }
    | .sim q =>
      let bit := inp.getD false
      let act := MultiTapeMachine.Action.emptyOracleEquiv
        (M.tr q (work (Fin.natAdd k 0)) (fun i => work (i.castAdd 2)) Empty.elim bit)
      let m := clampMove (work (Fin.natAdd k 0)) (work (Fin.natAdd k 1)) act.inputTape
      { inputTape := 1
        workTapes := Fin.append act.workTapes (fun _ : Fin 2 => (none, m))
        output := act.output
        state := act.state.map PTMFramedState.sim }

/-- Configuration of `ptmToFramedTM M` during simulation of `M` at coin offset `j`. -/
private def ptmSimCfg {k : ℕ} {State : Type} {w r : List Bool}
    (cfg : MultiTapeMachine.Config k Bool State Empty w) (j : ℕ)
    (hj : 2 * w.length + 2 + j < (frame w ++ r).length + 2) :
    Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) where
  state := cfg.tapes.state.map PTMFramedState.sim
  inputPos := ⟨2 * w.length + 2 + j, hj⟩
  workTapes := Fin.append cfg.tapes.workTapes
    ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
  workTapePos := Fin.append cfg.tapes.workTapePos
    (fun _ : Fin 2 => (cfg.tapes.inputPos.val : ℤ) - 1)
  output := cfg.tapes.output

private lemma runFrom_succ_step {k : ℕ} {State : Type} {inp : List Bool}
    (tm : MultiTapeTM k Bool State) (c : Cfg k Bool State inp) (s : ℕ) :
    tm.runFrom c (s + 1) = tm.runFrom (tm.step c) s := by
  have h : s + 1 = 1 + s := by omega
  rw [h, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]

private lemma ptmToFramedTM_setup_copy {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (w r : List Bool) (n : ℕ) (hn : n ≤ w.length) :
    let outer := frame w ++ r
    let flagTape : ℤ → Option Bool := Function.update (fun _ => none) (-1) (some true)
    let cfgOf (i : ℕ) (hi : i ≤ w.length) :
        Cfg (k + 2) Bool (PTMFramedState State) outer :=
      { state := some .readTag
        inputPos := ⟨1 + 2 * i, by
          simp only [outer, List.length_append, length_frame]; omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
          ![tapeOfList (w.take i), flagTape]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (i : ℤ))
        output := [] }
    (ptmToFramedTM M).runFrom (cfgOf 0 (Nat.zero_le _)) (2 * n) = cfgOf n hn := by
  dsimp only
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi : i < w.length := by omega
    conv_lhs => rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add, ih (by omega),
      MultiTapeTM.runFrom_one, MultiTapeTM.runFrom_one]
    have hframe_get : ∀ (u : List Bool) (m : ℕ) (hm : m < u.length),
        (frame u)[2 * m]? = some true ∧ (frame u)[2 * m + 1]? = some u[m] := by
      intro u
      induction u with
      | nil => intro m hm; simp at hm
      | cons b u ihu =>
        intro m hm
        cases m with
        | zero => simp [frame_cons]
        | succ m =>
          simp only [frame_cons, show 2 * (m + 1) = 2 * m + 2 by omega, List.getElem?_cons_succ]
          exact ihu m (by simpa using hm)
    have hfl_len : (frame w).length = 2 * w.length + 1 := length_frame w
    have hlen_app : (frame w ++ r).length = 2 * w.length + 1 + r.length := by
      simp [List.length_append, hfl_len]
    have hget1 : (frame w ++ r)[2 * i]? = some true := by
      rw [List.getElem?_append_left (by omega)]
      exact (hframe_get w i hi).1
    have hget2 : (frame w ++ r)[2 * i + 1]? = some w[i] := by
      rw [List.getElem?_append_left (by omega)]
      exact (hframe_get w i hi).2
    have hsym1 : (Cfg.inputSymbol
        { state := some .readTag
          inputPos := ⟨1 + 2 * i, by omega⟩
          workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
            ![tapeOfList (w.take i), Function.update (fun _ => none) (-1) (some true)]
          workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (i : ℤ))
          output := [] : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) }) =
        some true := by
      rw [inputSymbolInner (input := frame w ++ r) (2 * i) (by simp only) (by omega)]
      have h1 : (frame w ++ r)[2 * i]'(by omega) = true := by
        have := List.getElem?_eq_getElem (l := frame w ++ r) (i := 2 * i) (by omega)
        rw [hget1] at this
        exact Option.some.inj this.symm
      rw [h1]
    have hstep1 : (ptmToFramedTM M).step
        ({ state := some .readTag
           inputPos := ⟨1 + 2 * i, by omega⟩
           workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
             ![tapeOfList (w.take i), Function.update (fun _ => none) (-1) (some true)]
           workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (i : ℤ))
           output := [] } : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r)) =
        { state := some .copyBit
          inputPos := ⟨1 + 2 * i + 1, by omega⟩
          workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
            ![tapeOfList (w.take i), Function.update (fun _ => none) (-1) (some true)]
          workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (i : ℤ))
          output := [] } := by
      rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr, hsym1]
      dsimp only [Action.apply, vipFlagActs]
      congr 1
      · apply Fin.ext
        change (moveInputPos (⟨1 + 2 * i, by omega⟩ : Fin ((frame w ++ r).length + 2)) .pos).val = _
        rw [moveInputPos_pos_of_ne_right _ (by dsimp only; omega)]
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
    rw [hstep1]
    have hsym2 : (Cfg.inputSymbol
        { state := some .copyBit
          inputPos := ⟨1 + 2 * i + 1, by omega⟩
          workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
            ![tapeOfList (w.take i), Function.update (fun _ => none) (-1) (some true)]
          workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (i : ℤ))
          output := [] : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) }) =
        some w[i] := by
      rw [inputSymbolInner (input := frame w ++ r) (2 * i + 1) (by dsimp; omega) (by omega)]
      have h2 : (frame w ++ r)[2 * i + 1]'(by omega) = w[i] := by
        have := List.getElem?_eq_getElem (l := frame w ++ r) (i := 2 * i + 1) (by omega)
        rw [hget2] at this
        exact Option.some.inj this.symm
      rw [h2]
    rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr, hsym2]
    dsimp only [Action.apply, vipFlagActs]
    congr 1
    · apply Fin.ext
      change (moveInputPos (⟨1 + 2 * i + 1, by omega⟩ : Fin ((frame w ++ r).length + 2)) .pos).val =
        _
      rw [moveInputPos_pos_of_ne_right _ (by dsimp only; omega)]
      dsimp only; omega
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b
        · simp only [Fin.append_right]
          change Function.update (tapeOfList (w.take i)) (i : ℤ) (some w[i]) =
            tapeOfList (w.take (i + 1))
          rw [List.take_succ_eq_append_getElem hi, tapeOfList_append_single,
            List.length_take_of_le hi.le]
        · simp [Fin.append_right]
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b <;> simp [Fin.append_right]

private lemma ptmToFramedTM_setup_rewind {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (w r : List Bool) (d : ℕ) :
    let outer := frame w ++ r
    let flagTape : ℤ → Option Bool := Function.update (fun _ => none) (-1) (some true)
    let cfgAt (pos : ℤ) : Cfg (k + 2) Bool (PTMFramedState State) outer :=
      { state := some .rewind
        inputPos := ⟨2 * w.length + 2, by
          simp only [outer, List.length_append, length_frame]; omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none) ![tapeOfList w, flagTape]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => pos)
        output := [] }
    (ptmToFramedTM M).runFrom (cfgAt ((d : ℤ) - 1)) d = cfgAt (-1) := by
  dsimp only
  induction d with
  | zero =>
    simp only [Int.natCast_zero, zero_sub]
    rfl
  | succ d ih =>
    have hlen_app : (frame w ++ r).length = 2 * w.length + 1 + r.length := by
      simp [List.length_append, length_frame]
    rw [runFrom_succ_step]
    have hstep : (ptmToFramedTM M).step
        ({ state := some .rewind
           inputPos := ⟨2 * w.length + 2, by omega⟩
           workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
             ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
           workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ))
             (fun _ : Fin 2 => ((d + 1 : ℕ) : ℤ) - 1)
           output := [] } : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r)) =
        { state := some .rewind
          inputPos := ⟨2 * w.length + 2, by omega⟩
          workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
            ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
          workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ))
            (fun _ : Fin 2 => (d : ℤ) - 1)
          output := [] } := by
      have hflag : Cfg.workTapeSymbols
          { state := some .rewind
            inputPos := ⟨2 * w.length + 2, by omega⟩
            workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
              ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
            workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ))
              (fun _ : Fin 2 => ((d + 1 : ℕ) : ℤ) - 1)
            output := [] : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) }
          (Fin.natAdd k 1) = none := by
        simp only [Cfg.workTapeSymbols, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_zero,
          Function.update_apply]
        exact ite_eq_right (by omega)
      rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr, hflag]
      dsimp only [Action.apply, vipFlagActs]
      congr 1
      · simp
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right] <;> omega
    rw [hstep, ih]

/-- Setup phase of `ptmToFramedTM M`: after `3 * w.length + 4` steps on `frame w ++ r`, the
machine enters `ptmSimCfg (M.initialConfig w) 0`. -/
private theorem runFrom_ptmToFramedTM_setup {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (w r : List Bool) :
    (ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame w ++ r)) (3 * w.length + 4) =
      ptmSimCfg (M.initialConfig w) 0 (by simp [List.length_append, length_frame]; omega) := by
  have hfl : (frame w).length = 2 * w.length + 1 := length_frame w
  have hlen_app : (frame w ++ r).length = 2 * w.length + 1 + r.length := by
    simp [List.length_append, hfl]
  conv_lhs => rw [show 3 * w.length + 4 = 2 + 2 * w.length + 1 + w.length + 1 by omega]
  rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_add,
    MultiTapeTM.runFrom_add]
  have hp1 : (ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame w ++ r)) 2 =
      { state := some .readTag
        inputPos := ⟨1 + 2 * 0, by omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
          ![tapeOfList (w.take 0), Function.update (fun _ => none) (-1) (some true)]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => ((0 : ℕ) : ℤ))
        output := [] } := by
    change (ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame w ++ r)) (1 + 1) = _
    rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one, MultiTapeTM.runFrom_one]
    have hs1 : (ptmToFramedTM M).step ((ptmToFramedTM M).initCfg (frame w ++ r)) =
        { state := some .mark
          inputPos := 1
          workTapes := fun _ => fun _ => none
          workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) ![0, -1]
          output := [] } := by
      rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr]
      change Action.apply _ (Cfg.init .goLeft (frame w ++ r)) = _
      dsimp only [Cfg.init, Action.apply, vipFlagActs]
      congr 1
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
      · funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
    rw [hs1, MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr]
    dsimp only [Action.apply, vipFlagActs]
    congr 1
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b
        · simp [Fin.append_right]
        · simp [Fin.append_right]
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b <;> simp [Fin.append_right]
  rw [hp1]
  have hp2 := ptmToFramedTM_setup_copy M w r w.length le_rfl
  dsimp only at hp2
  rw [hp2, List.take_length]
  rw [MultiTapeTM.runFrom_one]
  have hfalse : (frame w ++ r)[2 * w.length]? = some false := by
    rw [List.getElem?_append_left (by omega)]
    unfold frame
    have hlen_fm : (w.flatMap fun b => [true, b]).length = 2 * w.length := by
      induction w with
      | nil => rfl
      | cons b u ih => simp [List.flatMap_cons]; omega
    rw [List.getElem?_append_right (by omega)]
    simp [hlen_fm]
  have hsym3 : Cfg.inputSymbol
      { state := some .readTag
        inputPos := ⟨1 + 2 * w.length, by omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
          ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (w.length : ℤ))
        output := [] : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) } =
      some false := by
    rw [inputSymbolInner (input := frame w ++ r) (2 * w.length) (by simp only) (by omega)]
    have hval : (frame w ++ r)[2 * w.length]'(by omega) = false := by
      have := List.getElem?_eq_getElem (l := frame w ++ r) (i := 2 * w.length) (by omega)
      rw [hfalse] at this
      exact Option.some.inj this.symm
    rw [hval]
  have hp3 : (ptmToFramedTM M).step
      ({ state := some .readTag
         inputPos := ⟨1 + 2 * w.length, by omega⟩
         workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
           ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
         workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (w.length : ℤ))
         output := [] } : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r)) =
      { state := some .rewind
        inputPos := ⟨2 * w.length + 2, by omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
          ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (w.length : ℤ) - 1)
        output := [] } := by
    rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr, hsym3]
    dsimp only [Action.apply, vipFlagActs]
    congr 1
    · apply Fin.ext
      change (moveInputPos (⟨1 + 2 * w.length, by omega⟩ : Fin ((frame w ++ r).length + 2))
        .pos).val = _
      rw [moveInputPos_pos_of_ne_right _ (by dsimp only; omega)]
      dsimp only; omega
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b <;> simp [Fin.append_right]
    · funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · fin_cases b <;> simp [Fin.append_right] <;> omega
  rw [MultiTapeTM.runFrom_one, hp3]
  have hp4 := ptmToFramedTM_setup_rewind M w r w.length
  dsimp only at hp4
  rw [hp4]
  have hflag5 : Cfg.workTapeSymbols
      { state := some .rewind
        inputPos := ⟨2 * w.length + 2, by omega⟩
        workTapes := Fin.append (fun _ : Fin k => fun _ : ℤ => none)
          ![tapeOfList w, Function.update (fun _ => none) (-1) (some true)]
        workTapePos := Fin.append (fun _ : Fin k => (0 : ℤ)) (fun _ : Fin 2 => (-1 : ℤ))
        output := [] : Cfg (k + 2) Bool (PTMFramedState State) (frame w ++ r) }
      (Fin.natAdd k 1) = some true := by
    simp [Cfg.workTapeSymbols]
  rw [MultiTapeTM.step_of_state rfl, ptmToFramedTM, MultiTapeTM.tr_ofTr, hflag5]
  dsimp only [Action.apply, vipFlagActs, ptmSimCfg, MultiTapeMachine.initialConfig, Cfg.init]
  congr 1
  · simp
  · funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simp [Fin.append_left]
    · fin_cases b <;> simp [Fin.append_right]
  · funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simp [Fin.append_left]
    · fin_cases b <;> simp [Fin.append_right]

/-- One simulation step of `ptmToFramedTM M` matches `(M.withCoin r[j]).step`. -/
private theorem step_ptmToFramedTM_sim {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    {w r : List Bool} (cfg : MultiTapeMachine.Config k Bool State Empty w)
    (j : ℕ) (hj : j < r.length) :
    let hbound1 : 2 * w.length + 2 + j < (frame w ++ r).length + 2 := by
      simp [List.length_append, length_frame]; omega
    let hbound2 : 2 * w.length + 2 + (j + 1) < (frame w ++ r).length + 2 := by
      simp [List.length_append, length_frame]; omega
    (ptmToFramedTM M).step (ptmSimCfg cfg j hbound1) =
      if cfg.tapes.state.isNone then ptmSimCfg cfg j hbound1
      else ptmSimCfg ((M.withCoin r[j]).step cfg) (j + 1) hbound2 := by
  dsimp only
  have hfl : (frame w).length = 2 * w.length + 1 := length_frame w
  have hlen_app : (frame w ++ r).length = 2 * w.length + 1 + r.length := by
    simp [List.length_append, hfl]
  have hb1 : 2 * w.length + 2 + j < (frame w ++ r).length + 2 := by omega
  cases hst : cfg.tapes.state with
  | none =>
    simp only [Option.isNone_none, ite_true]
    exact MultiTapeTM.step_of_halt (by simp [ptmSimCfg, hst])
  | some q =>
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
    have hsym_in : (ptmSimCfg cfg j hb1).inputSymbol = some r[j] := by
      rw [inputSymbolInner (2 * w.length + 1 + j) (by dsimp only [ptmSimCfg]; omega) (by omega)]
      congr 1
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have hsym_vip : (ptmSimCfg cfg j hb1).workTapeSymbols (Fin.natAdd k 0) =
        cfg.tapes.inputSymbol := by
      have h := inCfg_workTapeSymbols_vip (mark := true) (outerInput := frame w ++ r) cfg.tapes
      exact h
    have hsym_flag : (ptmSimCfg cfg j hb1).workTapeSymbols (Fin.natAdd k 1) =
        if cfg.tapes.inputPos.val = 0 then some true else none := by
      have h := inCfg_workTapeSymbols_flag (mark := true) (outerInput := frame w ++ r) cfg.tapes
      exact h
    have hsym_work : (fun i : Fin k =>
        (ptmSimCfg cfg j hb1).workTapeSymbols (i.castAdd 2)) = cfg.tapes.workTapeSymbols := by
      funext i; simp [ptmSimCfg, Cfg.workTapeSymbols]
    have hans : cfg.answerSymbols = Empty.elim := funext fun e => e.elim
    rw [MultiTapeTM.step_of_state (q := .sim q) (by simp [ptmSimCfg, hst]),
      ptmToFramedTM, MultiTapeTM.tr_ofTr, hsym_in, hsym_vip, hsym_flag, hsym_work]
    dsimp only [Option.getD_some, MultiTapeMachine.step, MultiTapePTM.withCoin]
    rw [hst, hans]
    cases htr : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols Empty.elim r[j] with
    | query o _ => exact o.elim
    | step action qsym amove =>
      simp only [htr]
      rw [MultiTapeMachine.Action.emptyOracleEquiv_step]
      dsimp only [Action.apply, MultiTapeMachine.Config.step, ptmSimCfg]
      congr 1
      · apply Fin.ext
        change (moveInputPos (⟨2 * w.length + 2 + j, hb1⟩ : Fin ((frame w ++ r).length + 2))
          .pos).val = _
        rw [moveInputPos_pos_of_ne_right _ (by dsimp only; omega)]
        dsimp only; omega
      · funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right]
      · funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · simp [Fin.append_left]
        · fin_cases b <;> simp [Fin.append_right,
            val_moveInputPos_sub_one_eq_clampMove true cfg.tapes action.inputTape]

/-- Exact simulation of `M.runClosedConfigFromCoins` by `ptmToFramedTM M` on `frame w ++ r`. -/
theorem runFrom_ptmToFramedTM {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (w r : List Bool) {t : ℕ} (ht : t ≤ r.length) :
    ((ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame w ++ r))
        (3 * w.length + 4 + t)).output = M.runClosedCoins (r.take t) w ∧
    ((ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg (frame w ++ r))
        (3 * w.length + 4 + t)).state.isNone =
      (M.runClosedConfigFromCoins (r.take t) (M.initialConfig w)).tapes.state.isNone := by
  rw [MultiTapeTM.runFrom_add, runFrom_ptmToFramedTM_setup]
  have hgen : ∀ (steps j : ℕ) (cfg : MultiTapeMachine.Config k Bool State Empty w)
      (hj : j + steps ≤ r.length),
      let hb : 2 * w.length + 2 + j < (frame w ++ r).length + 2 := by
        simp [List.length_append, length_frame]; omega
      ((ptmToFramedTM M).runFrom (ptmSimCfg cfg j hb) steps).output =
        (M.runClosedConfigFromCoins ((r.drop j).take steps) cfg).tapes.output ∧
      ((ptmToFramedTM M).runFrom (ptmSimCfg cfg j hb) steps).state.isNone =
        (M.runClosedConfigFromCoins ((r.drop j).take steps) cfg).tapes.state.isNone := by
    intro steps
    induction steps with
    | zero =>
      intro j cfg _
      change (ptmSimCfg cfg j _).output = _ ∧ (ptmSimCfg cfg j _).state.isNone = _
      simp [ptmSimCfg, MultiTapePTM.runClosedConfigFromCoins]
    | succ s ih =>
      intro j cfg hj
      dsimp only
      have hj_lt : j < r.length := by omega
      have htake_succ : (r.drop j).take (s + 1) = r[j] :: (r.drop (j + 1)).take s := by
        rw [List.drop_eq_getElem_cons hj_lt, List.take_succ_cons]
      rw [runFrom_succ_step, step_ptmToFramedTM_sim M cfg j hj_lt, htake_succ]
      change _ ∧ _
      cases hst : cfg.tapes.state with
      | none =>
        simp only [Option.isNone_none, ite_true]
        have hb_j : 2 * w.length + 2 + j < (frame w ++ r).length + 2 := by
          simp [List.length_append, length_frame]; omega
        have hfix : (ptmToFramedTM M).runFrom (ptmSimCfg (r := r) cfg j hb_j) s =
            ptmSimCfg (r := r) cfg j hb_j :=
          MultiTapeTM.runFrom_eq_of_halt _ _ (Nat.zero_le s) (by simp [ptmSimCfg, hst]; rfl)
        have hptm_fix : ∀ coins, M.runClosedConfigFromCoins coins cfg = cfg := by
          intro coins
          induction coins with
          | nil => rfl
          | cons b cs ihc =>
            simp only [MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons]
            have hstep0 : (M.withCoin b).step cfg = cfg := by
              simp [MultiTapeMachine.step, hst]
            rw [hstep0]
            exact ihc
        rw [hfix, hptm_fix]
        simp [ptmSimCfg, hst]
      | some q =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false,
          MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons]
        exact ih (j + 1) ((M.withCoin r[j]).step cfg) (by omega)
  simpa [MultiTapePTM.runClosedCoins] using hgen t 0 (M.initialConfig w) (by omega)

/-- Canonical `Universal.Desc` of `ptmToFramedTM M`. -/
@[expose] noncomputable def ptmToFramedDesc {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) : Desc :=
  desc ((Fintype.equivFin (PTMFramedState State)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩)
    eBit (ptmToFramedTM M)

/-- Binary encoding `eDesc (ptmToFramedDesc M)`. -/
@[expose] noncomputable def ptmToFramedCode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) : List Bool :=
  eDesc (ptmToFramedDesc M)

/-- `ptmToFramedCode M` is the binary encoding of `ptmToFramedDesc M`. -/
theorem ptmToFramedCode_eq_eDesc {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) : ptmToFramedCode M = eDesc (ptmToFramedDesc M) := rfl

/-- Universal simulation of `ptmToFramedDesc M` agrees with `ptmToFramedTM M`. -/
theorem simulate_ptmToFramedDesc {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (w : List Bool) (t : ℕ) :
    Universal.simulate (ptmToFramedDesc M) (w.map eBit) t =
      (((ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg w) t).output.map eBit,
        ((ptmToFramedTM M).runFrom ((ptmToFramedTM M).initCfg w) t).state.isNone) := by
  unfold ptmToFramedDesc
  exact simulate_desc _ eBit (ptmToFramedTM M) w t

end Papers.lipics_icalp_2021_94
