module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_35.Defs
public import CslibFrontier.Computability.Complexity.Classes.PP.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Complexity.Classes.SharpP.Probability
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Fin

/-!
# Explicit Clock Bound for Lemma 9 (Section 4.2)

This module formalizes the second sentence of **Lemma 9** in Dal Lago, Kahle, and Oitavem
(MFCS 2021): given a deterministic multi-tape Turing machine `M_G` computing a boolean-valued
function `G(p, z, x̄)` in time `t_G(|p| + |z| + ∑ |x_i|)`, we construct a fair-coin probabilistic
Turing machine `M_F` deciding `F_ε(z, x̄) = TR[⊞](G)(ε, z, x̄; )` by strict majority within the
explicit clock `6 * |z| + t_G(|z| + ∑ |x_i|) + 1`.

## Construction overview

On input `encPair encBits (encPi encBits) (z, x̄) = frame z ++ rest`:
1. The `BRANCH` phase scans `frame z` on the read-only input tape, sampling `|z|` fair coins `p`
   and writing `frame p` onto an extra work tape `Fin.last k`, then rewinds to cell `0` (taking
   `1` step when `z = ε` and `4 * |z| + 3 ≤ 6 * |z| + 1` steps when `z ≠ ε`, independent of `x̄`).
2. The `sim` phase executes `M_G` step-for-step with zero slowdown: for virtual input positions in
   `frame p` it reads from work tape `Fin.last k`, and for positions past `frame p` it reads from
   the real input tape shifted by `-1` (since `frame p ++ [false] ++ rest` agrees with
   `frame z ++ rest` shifted by one cell from the terminating `false` of `frame z` onward).

## Main results

* `lemma9_clock`: explicit `c * |z| + t_G(|z| + ∑ |x_i|) + 1` clock bound (`c = 6`) for
  `F_ε(z, x̄) = TR[⊞](G)(ε, z, x̄; )`.
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine

private theorem length_frame_clock (w : Word) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [frame]; omega

private theorem length_flatMap_pair (l : List Bool) :
    (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem eval_runClosedConfigFrom_add {k : ℕ} {State : Type}
    (m : MultiTapePTM k Bool State) {inp : List Bool}
    (t₁ t₂ : ℕ) (cfg : Config k Bool State Empty inp) :
    ProbComp.eval (m.runClosedConfigFrom (t₁ + t₂) cfg) =
      (ProbComp.eval (m.runClosedConfigFrom t₁ cfg)).bind fun mid =>
        ProbComp.eval (m.runClosedConfigFrom t₂ mid) := by
  unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
  rw [MultiTapeMachine.runConfigFrom_add, ProbComp.eval_bind]

/-- Control states for the `BRANCH` + `M_G` probabilistic machine of Lemma 9. -/
private inductive BranchPhase (State : Type)
  | scanTagStart
  | scanBit
  | scanTag
  | rewind
  | sim (q : State) (side : Bool)
  deriving DecidableEq

private instance instFiniteBranchPhase {State : Type} [Finite State] :
    Finite (BranchPhase State) := by
  let f : Option (Option (Option (Option (State × Bool)))) → BranchPhase State
    | none => .scanTagStart
    | some none => .scanBit
    | some (some none) => .scanTag
    | some (some (some none)) => .rewind
    | some (some (some (some (q, b)))) => .sim q b
  refine Finite.of_surjective f fun x => ?_
  cases x with
  | scanTagStart => exact ⟨none, rfl⟩
  | scanBit => exact ⟨some none, rfl⟩
  | scanTag => exact ⟨some (some none), rfl⟩
  | rewind => exact ⟨some (some (some none)), rfl⟩
  | sim q b => exact ⟨some (some (some (some (q, b)))), rfl⟩

private def onlyLastAction (k : ℕ) (w : Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases w (fun _ => (none, 0))

private def simWorkAction {k : ℕ} {State : Type}
    (act : Action k Bool State) (dPref : SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases (none, dPref) act.workTapes

private noncomputable def branchAction {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) :
    BranchPhase State → Option Bool → (Fin (k + 1) → Option Bool) → Bool →
      Action (k + 1) Bool (BranchPhase State)
  | .scanTagStart, some true, _, _ =>
      { inputTape := 1, workTapes := onlyLastAction k (some (some true), 1),
        output := none, state := some .scanBit }
  | .scanTagStart, some false, _, _ =>
      { inputTape := -1, workTapes := onlyLastAction k (some (some false), 0),
        output := none, state := some (.sim tm.q₀ false) }
  | .scanTagStart, none, _, _ =>
      { inputTape := 0, workTapes := onlyLastAction k (none, 0), output := none, state := none }
  | .scanBit, some _, _, coin =>
      { inputTape := 1, workTapes := onlyLastAction k (some (some coin), 1),
        output := none, state := some .scanTag }
  | .scanBit, none, _, _ =>
      { inputTape := 0, workTapes := onlyLastAction k (none, 0), output := none, state := none }
  | .scanTag, some true, _, _ =>
      { inputTape := 1, workTapes := onlyLastAction k (some (some true), 1),
        output := none, state := some .scanBit }
  | .scanTag, some false, _, _ =>
      { inputTape := -1, workTapes := onlyLastAction k (some (some false), 0),
        output := none, state := some .rewind }
  | .scanTag, none, _, _ =>
      { inputTape := 0, workTapes := onlyLastAction k (none, 0), output := none, state := none }
  | .rewind, _, work, _ =>
      match work (Fin.last k) with
      | some _ =>
          { inputTape := -1, workTapes := onlyLastAction k (none, -1),
            output := none, state := some .rewind }
      | none =>
          { inputTape := 0, workTapes := onlyLastAction k (none, 1),
            output := none, state := some (.sim tm.q₀ false) }
  | .sim q side, inpSym, work, _ =>
      let workG : Fin k → Option Bool := fun i => work i.castSucc
      match work (Fin.last k) with
      | some b =>
          let act := tm.tr q (some b) workG
          let d := act.inputTape
          let nextSide : Bool := decide (d = 1)
          { inputTape := d, workTapes := simWorkAction act d, output := act.output,
            state := act.state.map (fun q' => .sim q' nextSide) }
      | none =>
          if side = false then
            let act := tm.tr q none workG
            let dPref : SignType := if act.inputTape = 1 then 1 else 0
            { inputTape := 0, workTapes := simWorkAction act dPref, output := act.output,
              state := act.state.map (fun q' => .sim q' false) }
          else
            let act := tm.tr q inpSym workG
            let d : SignType := if inpSym.isNone && decide (act.inputTape = 1) then 0
              else act.inputTape
            { inputTape := d, workTapes := simWorkAction act d, output := act.output,
              state := act.state.map (fun q' => .sim q' true) }

private noncomputable def branchAndRun {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) :
    MultiTapePTM (k + 1) Bool (BranchPhase State) where
  initial := .scanTagStart
  tr ph inpSym work _ coin := .step (branchAction tm ph inpSym work coin) Empty.elim Empty.elim

private theorem eval_branchAndRun_succ {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {inp : List Bool} (t : ℕ) (cfg : Config (k + 1) Bool (BranchPhase State) Empty inp)
    {ph : BranchPhase State} (hst : cfg.tapes.state = some ph) :
    ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (t + 1) cfg) =
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun coin =>
        ProbComp.eval ((branchAndRun tm).runClosedConfigFrom t
          (cfg.step (branchAction tm ph cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols coin)
            Empty.elim Empty.elim)) := by
  unfold MultiTapePTM.runClosedConfigFrom MultiTapePTM.runConfigFrom
  rw [MultiTapeMachine.runConfigFrom]
  simp only [hst, branchAndRun, bind_map_left, ProbComp.eval_bind]

/-- Prefix work-tape contents storing `pre` at indices `0, ..., pre.length - 1`. -/
private def prefixBuf (pre : List Bool) (pos : ℤ) : Option Bool :=
  if h : 0 ≤ pos ∧ pos.toNat < pre.length then some pre[pos.toNat] else none

private theorem prefixBuf_nil : prefixBuf [] = fun _ => none := by
  funext pos; simp [prefixBuf]

private theorem prefixBuf_update_append (pre : List Bool) (b : Bool) :
    Function.update (prefixBuf pre) (pre.length : ℤ) (some b) = prefixBuf (pre ++ [b]) := by
  funext pos
  by_cases hpos : pos = (pre.length : ℤ)
  · subst hpos
    simp [prefixBuf]
  · rw [Function.update_of_ne hpos]
    unfold prefixBuf
    by_cases h1 : 0 ≤ pos ∧ pos.toNat < pre.length
    · have h2 : 0 ≤ pos ∧ pos.toNat < (pre ++ [b]).length :=
        ⟨h1.1, by simp; omega⟩
      simp only [h1.1, h1.2, h2.2, and_self, ↓reduceDIte]
      rw [List.getElem_append_left h1.2]
    · have h2 : ¬ (0 ≤ pos ∧ pos.toNat < (pre ++ [b]).length) := by
        intro ⟨h0, hlt⟩
        simp only [List.length_append, List.length_singleton] at hlt
        have heq : pos.toNat = pre.length := by omega
        exact hpos (by omega)
      simp only [h1, h2, ↓reduceDIte]

private theorem prefixBuf_update_append_at (pre : List Bool) (pos : ℤ) (b : Bool)
    (hpos : pos = (pre.length : ℤ)) :
    Function.update (prefixBuf pre) pos (some b) = prefixBuf (pre ++ [b]) := by
  subst hpos
  exact prefixBuf_update_append pre b

private theorem prefixBuf_getElem {pre : List Bool} {n : ℕ} (hn : n < pre.length) :
    prefixBuf pre (n : ℤ) = some pre[n] := by
  simp [prefixBuf, hn]

private theorem prefixBuf_neg {pre : List Bool} {pos : ℤ} (hpos : pos < 0) :
    prefixBuf pre pos = none := by
  have : ¬ (0 ≤ pos ∧ pos.toNat < pre.length) := by omega
  simp [prefixBuf, this]

private theorem prefixBuf_ge {pre : List Bool} {pos : ℤ} (hpos : (pre.length : ℤ) ≤ pos) :
    prefixBuf pre pos = none := by
  have : ¬ (0 ≤ pos ∧ pos.toNat < pre.length) := by omega
  simp [prefixBuf, this]

/-- Configuration during the `BRANCH` / `rewind` phase of `branchAndRun tm`. -/
private def branchCfg {k : ℕ} (State : Type) (inp : List Bool)
    (st : Option (BranchPhase State)) (inpIdx : ℕ) (hinp : inpIdx < inp.length + 2)
    (pre : List Bool) (prefPos : ℤ) :
    Config (k + 1) Bool (BranchPhase State) Empty inp where
  tapes :=
    { state := st
      inputPos := ⟨inpIdx, hinp⟩
      workTapes := Fin.lastCases (prefixBuf pre) (fun _ _ => none)
      workTapePos := Fin.lastCases prefPos (fun _ => 0)
      output := [] }

private theorem workTapes_onlyLastAction {k : ℕ} (pre : List Bool) (prefPos : ℤ)
    (w : Option (Option Bool) × SignType) :
    (fun i : Fin (k + 1) =>
      match (onlyLastAction k w i).1 with
      | none => Fin.lastCases (prefixBuf pre) (fun _ _ => none) i
      | some sym => Function.update (Fin.lastCases (prefixBuf pre) (fun _ _ => none) i)
          (Fin.lastCases prefPos (fun _ => 0) i) sym) =
    Fin.lastCases
      (match w.1 with
       | none => prefixBuf pre
       | some sym => Function.update (prefixBuf pre) prefPos sym)
      (fun _ _ => none) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [onlyLastAction]
  · simp [onlyLastAction]

private theorem workTapePos_onlyLastAction {k : ℕ} (prefPos : ℤ)
    (w : Option (Option Bool) × SignType) :
    (fun i : Fin (k + 1) =>
      Fin.lastCases prefPos (fun _ => 0) i + ((onlyLastAction k w i).2.cast : ℤ)) =
    Fin.lastCases (prefPos + (w.2.cast : ℤ)) (fun _ => 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [onlyLastAction]
  · simp [onlyLastAction]

private theorem val_moveInputPos_zero {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p 0).val = p.val := by
  simp [moveInputPos_zero]

private theorem val_moveInputPos_neg {n : ℕ} (p : Fin (n + 2)) :
    (moveInputPos p (-1)).val = p.val - 1 := by
  have htoNat : ((p.val : ℤ) + ((-1 : SignType).cast : ℤ)).toNat = p.val - 1 := by
    simp; omega
  have hlt : p.val - 1 < n + 2 := by have := p.isLt; omega
  simp only [moveInputPos, htoNat, hlt, ↓reduceDIte]

private theorem val_moveInputPos_pos_of_lt {n : ℕ} (p : Fin (n + 2)) (h : p.val < n + 1) :
    (moveInputPos p 1).val = p.val + 1 := by
  have htoNat : ((p.val : ℤ) + ((1 : SignType).cast : ℤ)).toNat = p.val + 1 := by
    simp
  have hlt : p.val + 1 < n + 2 := by omega
  simp only [moveInputPos, htoNat, hlt, ↓reduceDIte]

private theorem val_moveInputPos_pos_of_eq {n : ℕ} (p : Fin (n + 2)) (h : p.val = n + 1) :
    (moveInputPos p 1).val = n + 1 := by
  have htoNat : ((p.val : ℤ) + ((1 : SignType).cast : ℤ)).toNat = n + 2 := by
    simp [h]; omega
  have hnotlt : ¬ (n + 2 < n + 2) := by omega
  simp only [moveInputPos, htoNat, hnotlt, ↓reduceDIte]

private theorem branchCfg_step_onlyLast {k : ℕ} {State : Type} {inp : List Bool}
    {st st' : Option (BranchPhase State)} {i i' : ℕ}
    {hi : i < inp.length + 2} {hi' : i' < inp.length + 2}
    {pre pre' : List Bool} {pos pos' : ℤ}
    {dInp : SignType} {w : Option (Option Bool) × SignType}
    (hInp : (moveInputPos (⟨i, hi⟩ : Fin (inp.length + 2)) dInp).val = i')
    (hTape : (match w.1 with
      | none => prefixBuf pre
      | some sym => Function.update (prefixBuf pre) pos sym) = prefixBuf pre')
    (hPos : pos + (w.2.cast : ℤ) = pos') :
    (branchCfg (k := k) State inp st i hi pre pos).step
      { inputTape := dInp, workTapes := onlyLastAction k w, output := none, state := st' }
      Empty.elim Empty.elim =
    branchCfg State inp st' i' hi' pre' pos' := by
  simp only [Config.step, Action.apply, branchCfg]
  refine congrArg₂ Config.mk ?_ (funext fun e => e.elim)
  refine Cfg.ext rfl (Fin.ext hInp) ?_ ?_ (by simp)
  · dsimp only
    funext j
    refine Fin.lastCases ?_ (fun _ => by simp [onlyLastAction]) j
    simp only [onlyLastAction, Fin.lastCases_last]
    cases hw : w.1 with
    | none => simpa [hw] using hTape
    | some sym =>
      have hTape' : Function.update (prefixBuf pre) pos sym = prefixBuf pre' := by
        simpa [hw] using hTape
      funext z
      simpa [Function.update] using congrFun hTape' z
  · dsimp only
    rw [workTapePos_onlyLastAction, hPos]

/-- Simulation relation between `branchAndRun tm` on `frame z ++ rest` and `tm` on
`frame p ++ [false] ++ rest` (where `p.length = z.length`). -/
private structure SimRel {k : ℕ} {State : Type} (z p rest : List Bool)
    (cfg : Config (k + 1) Bool (BranchPhase State) Empty (frame z ++ rest))
    (c : Cfg k Bool State (frame p ++ [false] ++ rest)) : Prop where
  output_eq : cfg.tapes.output = c.output
  workTapes_eq : ∀ i : Fin k, cfg.tapes.workTapes i.castSucc = c.workTapes i
  workTapePos_eq : ∀ i : Fin k, cfg.tapes.workTapePos i.castSucc = c.workTapePos i
  prefTape_eq : cfg.tapes.workTapes (Fin.last k) = prefixBuf (frame p)
  prefPos_eq : cfg.tapes.workTapePos (Fin.last k) = (c.inputPos.val : ℤ) - 1
  inputPos_eq : cfg.tapes.inputPos.val = c.inputPos.val - 1
  state_rel : match c.state with
    | none => cfg.tapes.state = none
    | some q => ∃ side : Bool, cfg.tapes.state = some (.sim q side) ∧
        (c.inputPos.val = 0 → side = false) ∧
        ((frame p).length + 1 ≤ c.inputPos.val → side = true)

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem inputSymbol_eq_of_simRel {k : ℕ} {State : Type} {z p rest : List Bool}
    (hlen : p.length = z.length)
    {cfg : Config (k + 1) Bool (BranchPhase State) Empty (frame z ++ rest)}
    {c : Cfg k Bool State (frame p ++ [false] ++ rest)}
    (hrel : SimRel z p rest cfg c)
    (hge : (frame p).length + 1 ≤ c.inputPos.val) :
    cfg.tapes.inputSymbol = c.inputSymbol := by
  have hLz : (frame z).length = 2 * z.length + 1 := length_frame_clock z
  have hLp : (frame p).length = 2 * p.length + 1 := length_frame_clock p
  have hL : (frame p).length = (frame z).length := by omega
  have hLenInp : (frame p ++ [false] ++ rest).length = (frame z ++ rest).length + 1 := by
    simp [hL]; omega
  rcases Nat.lt_or_ge c.inputPos.val ((frame p ++ [false] ++ rest).length + 1) with hlt | hbd
  · have hidx_c : c.inputPos.val - 1 < (frame p ++ [false] ++ rest).length := by omega
    have hidx_cfg : cfg.tapes.inputPos.val - 1 < (frame z ++ rest).length := by
      rw [hrel.inputPos_eq]; omega
    have hsym_c : c.inputSymbol = some (frame p ++ [false] ++ rest)[c.inputPos.val - 1] :=
      inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hidx_c
    have hsym_cfg : cfg.tapes.inputSymbol = some (frame z ++ rest)[cfg.tapes.inputPos.val - 1] :=
      inputSymbolInner (cfg := cfg.tapes) (cfg.tapes.inputPos.val - 1)
        (by rw [hrel.inputPos_eq]; omega) hidx_cfg
    rw [hsym_cfg, hsym_c]
    congr 1
    have hidx2 : c.inputPos.val - 2 < (frame z ++ rest).length := by omega
    have hget_cfg : (frame z ++ rest)[cfg.tapes.inputPos.val - 1] =
        (frame z ++ rest)[c.inputPos.val - 2] :=
      getElem_eq_of_eq hidx_cfg hidx2 (by rw [hrel.inputPos_eq]; omega)
    rw [hget_cfg]
    by_cases hEq : c.inputPos.val = (frame p).length + 1
    · have h1 : (frame p ++ [false] ++ rest)[c.inputPos.val - 1] = false := by
        rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_right (by omega)]
        simp [hEq]
      have h2 : (frame z ++ rest)[c.inputPos.val - 2] = false := by
        rw [List.getElem_append_left (by omega)]
        have hlast : (frame z)[(frame z).length - 1]'(by omega) = false := by
          simp only [frame, List.length_append, List.length_singleton, Nat.add_sub_cancel]
          rw [List.getElem_append_right le_rfl]
          simp
        exact (getElem_eq_of_eq (by omega) (by omega) (by omega)).trans hlast
      rw [h1, h2]
    · have hgt : (frame p).length + 1 < c.inputPos.val := by omega
      have hLenZ : (frame z ++ rest).length = (frame z).length + rest.length := List.length_append
      have hLenP : (frame p ++ [false] ++ rest).length = (frame p).length + 1 + rest.length := by
        simp; omega
      have h1 : (frame p ++ [false] ++ rest)[c.inputPos.val - 1] =
          rest[c.inputPos.val - 1 - ((frame p).length + 1)]'(by omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        simp
      have h2 : (frame z ++ rest)[c.inputPos.val - 2] =
          rest[c.inputPos.val - 2 - (frame z).length]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
      rw [h1, h2]
      exact getElem_eq_of_eq (by omega) (by omega) (by omega)
  · have hce : c.inputPos.val = (frame p ++ [false] ++ rest).length + 1 := by
      have := c.inputPos.isLt; omega
    have hcfge : cfg.tapes.inputPos.val = (frame z ++ rest).length + 1 := by
      rw [hrel.inputPos_eq, hce, hLenInp]; omega
    rw [inputSymbol_eq_none_of_boundary (Or.inr hcfge),
      inputSymbol_eq_none_of_boundary (Or.inr hce)]

private theorem simRel_step {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {z p rest : List Bool} (hlen : p.length = z.length)
    {cfg : Config (k + 1) Bool (BranchPhase State) Empty (frame z ++ rest)}
    {c : Cfg k Bool State (frame p ++ [false] ++ rest)}
    (hrel : SimRel z p rest cfg c) {q : State} (hq : c.state = some q) (coin : Bool) :
    ∃ (side : Bool), cfg.tapes.state = some (.sim q side) ∧
      SimRel z p rest
        (cfg.step (branchAction tm (.sim q side) cfg.tapes.inputSymbol
          cfg.tapes.workTapeSymbols coin) Empty.elim Empty.elim)
        (tm.step c) := by
  have hst := hrel.state_rel
  rw [hq] at hst
  obtain ⟨side, hcfgSt, hside0, hsideHi⟩ := hst
  refine ⟨side, hcfgSt, ?_⟩
  have hLpos : 0 < (frame p).length := by rw [length_frame_clock]; omega
  have hLenInp : (frame p ++ [false] ++ rest).length = (frame z ++ rest).length + 1 := by
    simp [hlen]; omega
  have hworkG : (fun i : Fin k => cfg.tapes.workTapeSymbols i.castSucc) = c.workTapeSymbols := by
    funext i
    simp [Cfg.workTapeSymbols, hrel.workTapes_eq i, hrel.workTapePos_eq i]
  have hprefSym : cfg.tapes.workTapeSymbols (Fin.last k) =
      prefixBuf (frame p) ((c.inputPos.val : ℤ) - 1) := by
    simp [Cfg.workTapeSymbols, hrel.prefTape_eq, hrel.prefPos_eq]
  have hStepFrom : ∀ (act : Action k Bool State) (dInp dPref : SignType) (nextSide : Bool),
      act = tm.tr q c.inputSymbol c.workTapeSymbols →
      (moveInputPos cfg.tapes.inputPos dInp).val = (moveInputPos c.inputPos act.inputTape).val - 1 →
      ((c.inputPos.val : ℤ) - 1) + (dPref.cast : ℤ) =
        ((moveInputPos c.inputPos act.inputTape).val : ℤ) - 1 →
      ((moveInputPos c.inputPos act.inputTape).val = 0 → nextSide = false) →
      ((frame p).length + 1 ≤ (moveInputPos c.inputPos act.inputTape).val → nextSide = true) →
      SimRel z p rest
        (cfg.step
          (Action.mk dInp (simWorkAction act dPref) act.output
            (act.state.map (fun q' => .sim q' nextSide)))
          Empty.elim Empty.elim)
        (tm.step c) := by
    intro act dInp dPref nextSide hact hdInp hdPref hn0 hnHi
    rw [MultiTapeTM.step_of_state hq, ← hact]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Config.step, Action.apply, hrel.output_eq]
    · intro i
      simp [Config.step, Action.apply, simWorkAction, hrel.workTapes_eq i, hrel.workTapePos_eq i]
    · intro i
      simp [Config.step, Action.apply, simWorkAction, hrel.workTapePos_eq i]
    · simp [Config.step, Action.apply, simWorkAction, hrel.prefTape_eq]
    · simp only [Config.step, Action.apply, simWorkAction, Fin.lastCases_last, hrel.prefPos_eq]
      exact hdPref
    · simp only [Config.step, Action.apply]
      exact hdInp
    · simp only [Config.step, Action.apply]
      cases hst' : act.state with
      | none => rfl
      | some q' => exact ⟨nextSide, rfl, hn0, hnHi⟩
  rcases Nat.eq_zero_or_pos c.inputPos.val with h0 | hpos
  · have hsideF : side = false := hside0 h0
    have hprefNone : cfg.tapes.workTapeSymbols (Fin.last k) = none := by
      rw [hprefSym, h0]; exact prefixBuf_neg (by omega)
    have hsymC : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inl h0)
    simp only [branchAction, hprefNone, hsideF, ↓reduceIte, hworkG]
    set act := tm.tr q none c.workTapeSymbols
    have hactEq : act = tm.tr q c.inputSymbol c.workTapeSymbols := by rw [hsymC]
    cases hd : act.inputTape with
    | zero =>
      have hmvC : (moveInputPos c.inputPos act.inputTape).val = 0 := by
        rw [hd]; exact (val_moveInputPos_zero _).trans h0
      refine hStepFrom act 0 0 false hactEq ?_ ?_ (fun _ => rfl) ?_
      · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq, h0]
      · rw [hmvC, h0]; simp
      · intro h; rw [hmvC] at h; omega
    | neg =>
      have hmvC : (moveInputPos c.inputPos act.inputTape).val = 0 := by
        rw [hd]; exact (val_moveInputPos_neg _).trans (by omega)
      refine hStepFrom act 0 0 false hactEq ?_ ?_ (fun _ => rfl) ?_
      · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq, h0]
      · rw [hmvC, h0]; simp
      · intro h; rw [hmvC] at h; omega
    | pos =>
      have hmvC : (moveInputPos c.inputPos act.inputTape).val = 1 := by
        rw [hd]
        exact (val_moveInputPos_pos_of_lt _ (by omega)).trans (by omega)
      refine hStepFrom act 0 1 false hactEq ?_ ?_ (fun _ => rfl) ?_
      · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq, h0]
      · rw [hmvC, h0]; simp
      · intro h; rw [hmvC] at h; omega
  · rcases le_or_gt c.inputPos.val (frame p).length with hmid | hhi
    · have hidx : c.inputPos.val - 1 < (frame p).length := by omega
      have hprefSome : cfg.tapes.workTapeSymbols (Fin.last k) =
          some (frame p)[c.inputPos.val - 1] := by
        rw [hprefSym]
        have hcast : ((c.inputPos.val : ℤ) - 1) = ((c.inputPos.val - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        exact prefixBuf_getElem hidx
      have hsymC : c.inputSymbol = some (frame p)[c.inputPos.val - 1] := by
        have hidx' : c.inputPos.val - 1 < (frame p ++ [false] ++ rest).length := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) hidx',
          List.getElem_append_left
            (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left hidx]
      simp only [branchAction, hprefSome, hworkG]
      set act := tm.tr q (some (frame p)[c.inputPos.val - 1]) c.workTapeSymbols
      have hactEq : act = tm.tr q c.inputSymbol c.workTapeSymbols := by rw [hsymC]
      cases hd : act.inputTape with
      | zero =>
        have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val := by
          rw [hd]; exact val_moveInputPos_zero _
        refine hStepFrom act 0 0 false hactEq ?_ ?_ (fun _ => rfl) ?_
        · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq]
        · rw [hmvC]; simp
        · intro h; rw [hmvC] at h; omega
      | neg =>
        have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val - 1 := by
          rw [hd]; exact val_moveInputPos_neg _
        have hmvCfg : (moveInputPos cfg.tapes.inputPos (-1)).val = c.inputPos.val - 1 - 1 := by
          rw [val_moveInputPos_neg, hrel.inputPos_eq]
        refine hStepFrom act (-1) (-1) false hactEq ?_ ?_ (fun _ => rfl) ?_
        · rw [hmvCfg, hmvC]
        · rw [hmvC]; simp; omega
        · intro h; rw [hmvC] at h; omega
      | pos =>
        have hltC : c.inputPos.val < (frame p ++ [false] ++ rest).length + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        have hltCfg : cfg.tapes.inputPos.val < (frame z ++ rest).length + 1 := by
          rw [hrel.inputPos_eq]; omega
        have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val + 1 := by
          rw [hd]; exact val_moveInputPos_pos_of_lt _ hltC
        have hmvCfg : (moveInputPos cfg.tapes.inputPos 1).val = c.inputPos.val := by
          rw [val_moveInputPos_pos_of_lt _ hltCfg, hrel.inputPos_eq]; omega
        refine hStepFrom act 1 1 true hactEq ?_ ?_ ?_ (fun _ => rfl)
        · rw [hmvCfg, hmvC]; omega
        · rw [hmvC]; simp
        · intro h; rw [hmvC] at h; omega
    · have hsideT : side = true := hsideHi hhi
      have hprefNone : cfg.tapes.workTapeSymbols (Fin.last k) = none := by
        rw [hprefSym]; exact prefixBuf_ge (by omega)
      have hsymEq : cfg.tapes.inputSymbol = c.inputSymbol :=
        inputSymbol_eq_of_simRel hlen hrel hhi
      simp only [branchAction, hprefNone, hsideT, Bool.true_eq_false, ↓reduceIte, hworkG]
      set act := tm.tr q cfg.tapes.inputSymbol c.workTapeSymbols
      have hactEq : act = tm.tr q c.inputSymbol c.workTapeSymbols := by simp [act, hsymEq]
      cases hd : act.inputTape with
      | zero =>
        simp only [show decide ((SignType.zero : SignType) = 1) = false from rfl, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val := by
          rw [hd]; exact val_moveInputPos_zero _
        refine hStepFrom act 0 0 true hactEq ?_ ?_ ?_ (fun _ => rfl)
        · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq]
        · rw [hmvC]; simp
        · intro h; rw [hmvC] at h; omega
      | neg =>
        simp only [show decide ((SignType.neg : SignType) = 1) = false from rfl, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val - 1 := by
          rw [hd]; exact val_moveInputPos_neg _
        have hmvCfg : (moveInputPos cfg.tapes.inputPos (-1)).val = c.inputPos.val - 1 - 1 := by
          rw [val_moveInputPos_neg, hrel.inputPos_eq]
        refine hStepFrom act (-1) (-1) true hactEq ?_ ?_ ?_ (fun _ => rfl)
        · rw [hmvCfg, hmvC]
        · rw [hmvC]; simp; omega
        · intro h; rw [hmvC] at h; omega
      | pos =>
        simp only [show decide ((SignType.pos : SignType) = 1) = true from rfl, Bool.and_true]
        by_cases hbd : cfg.tapes.inputSymbol.isNone
        · simp only [hbd, ↓reduceIte]
          have hnone : cfg.tapes.inputSymbol = none := Option.isNone_iff_eq_none.mp hbd
          have hcfge : cfg.tapes.inputPos.val = (frame z ++ rest).length + 1 := by
            by_contra hne
            have hlt : cfg.tapes.inputPos.val - 1 < (frame z ++ rest).length := by
              have := cfg.tapes.inputPos.isLt; rw [hrel.inputPos_eq] at *; omega
            have hsome := inputSymbolInner (cfg := cfg.tapes) (cfg.tapes.inputPos.val - 1)
              (by rw [hrel.inputPos_eq]; omega) hlt
            rw [hnone] at hsome; cases hsome
          have hce : c.inputPos.val = (frame p ++ [false] ++ rest).length + 1 := by
            rw [hrel.inputPos_eq] at hcfge; omega
          have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val := by
            rw [hd]; exact (val_moveInputPos_pos_of_eq _ hce).trans hce.symm
          refine hStepFrom act 0 0 true hactEq ?_ ?_ ?_ (fun _ => rfl)
          · rw [hmvC, val_moveInputPos_zero, hrel.inputPos_eq]
          · rw [hmvC]; simp
          · intro h; rw [hmvC] at h; omega
        · simp only [hbd]
          have hcfglt : cfg.tapes.inputPos.val < (frame z ++ rest).length + 1 := by
            by_contra hge
            have hcfge : cfg.tapes.inputPos.val = (frame z ++ rest).length + 1 := by
              have := cfg.tapes.inputPos.isLt; omega
            have hnone := inputSymbol_eq_none_of_boundary (cfg := cfg.tapes) (Or.inr hcfge)
            rw [hnone] at hbd; exact hbd rfl
          have hclt : c.inputPos.val < (frame p ++ [false] ++ rest).length + 1 := by
            rw [hrel.inputPos_eq] at hcfglt; omega
          have hmvC : (moveInputPos c.inputPos act.inputTape).val = c.inputPos.val + 1 := by
            rw [hd]; exact val_moveInputPos_pos_of_lt _ hclt
          have hmvCfg : (moveInputPos cfg.tapes.inputPos 1).val = c.inputPos.val := by
            rw [val_moveInputPos_pos_of_lt _ hcfglt, hrel.inputPos_eq]; omega
          refine hStepFrom act 1 1 true hactEq ?_ ?_ ?_ (fun _ => rfl)
          · rw [hmvCfg, hmvC]; omega
          · rw [hmvC]; simp
          · intro h; rw [hmvC] at h; omega

private theorem eval_branchAndRun_sim {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    {z p rest : List Bool} (hlen : p.length = z.length) :
    ∀ (t : ℕ)
      (cfg : Config (k + 1) Bool (BranchPhase State) Empty (frame z ++ rest))
      (c : Cfg k Bool State (frame p ++ [false] ++ rest)),
      SimRel z p rest cfg c →
      ∃ cfg', ProbComp.eval ((branchAndRun tm).runClosedConfigFrom t cfg) = PMF.pure cfg' ∧
        SimRel z p rest cfg' (tm.runFrom c t) := by
  intro t
  induction t with
  | zero =>
    intro cfg c hrel
    exact ⟨cfg, by simp [MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom], hrel⟩
  | succ t ih =>
    intro cfg c hrel
    cases hst : c.state with
    | none =>
      have hcfgNone : cfg.tapes.state = none := by
        have := hrel.state_rel; rwa [hst] at this
      have hrunC : tm.runFrom c (t + 1) = c :=
        Function.iterate_fixed (MultiTapeTM.step_of_halt hst) _
      rw [hrunC]
      refine ⟨cfg, ?_, hrel⟩
      rw [MultiTapePTM.runClosedConfigFrom, MultiTapePTM.runConfigFrom,
        MultiTapeMachine.runConfigFrom_halted _ _ _ _ _ hcfgNone]
      rfl
    | some q =>
      obtain ⟨side, hcfgSt, hstepRel⟩ := simRel_step tm hlen hrel hst false
      have hstepAny : ∀ coin : Bool,
          cfg.step (branchAction tm (.sim q side) cfg.tapes.inputSymbol
            cfg.tapes.workTapeSymbols coin) Empty.elim Empty.elim =
          cfg.step (branchAction tm (.sim q side) cfg.tapes.inputSymbol
            cfg.tapes.workTapeSymbols false) Empty.elim Empty.elim := fun _ => rfl
      set cfg1 := cfg.step (branchAction tm (.sim q side) cfg.tapes.inputSymbol
        cfg.tapes.workTapeSymbols false) Empty.elim Empty.elim
      obtain ⟨cfg', hEval', hrel'⟩ := ih cfg1 (tm.step c) hstepRel
      refine ⟨cfg', ?_, by simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hrel'⟩
      rw [eval_branchAndRun_succ tm t cfg hcfgSt]
      simp only [hstepAny, PMF.bind_const, hEval']

private theorem eval_branchAndRun_rewind {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (inp : List Bool) (p : List Bool) (hp : (frame p).length ≤ inp.length) :
    ∀ (j : ℕ) (hj : j < (frame p).length),
      ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (j + 2)
        (branchCfg State inp (some .rewind) j (by omega) (frame p) (j : ℤ))) =
      PMF.pure (branchCfg State inp (some (.sim tm.q₀ false)) 0 (by omega) (frame p) 0) := by
  intro j
  induction j with
  | zero =>
    intro hj
    let c0 := branchCfg (k := k) State inp (some .rewind) 0 (by omega) (frame p) 0
    let cNeg := branchCfg (k := k) State inp (some .rewind) 0 (by omega) (frame p) (-1)
    have hsym0 : c0.tapes.workTapeSymbols (Fin.last k) = some (frame p)[0] := by
      simp only [c0, Cfg.workTapeSymbols, branchCfg, Fin.lastCases_last]
      simpa using prefixBuf_getElem hj
    have hstep1 : ∀ coin : Bool,
        c0.step (branchAction tm .rewind c0.tapes.inputSymbol c0.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim = cNeg := by
      intro coin
      dsimp only [branchAction]
      rw [hsym0]
      exact branchCfg_step_onlyLast (by simp [moveInputPos]) rfl (by simp)
    have hsymNeg : cNeg.tapes.workTapeSymbols (Fin.last k) = none := by
      simp only [cNeg, Cfg.workTapeSymbols, branchCfg, Fin.lastCases_last]
      exact prefixBuf_neg (by omega)
    have hstep2 : ∀ coin : Bool,
        cNeg.step (branchAction tm .rewind cNeg.tapes.inputSymbol cNeg.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim =
        branchCfg (k := k) State inp (some (.sim tm.q₀ false)) 0 (by omega) (frame p) 0 := by
      intro coin
      dsimp only [branchAction]
      rw [hsymNeg]
      exact branchCfg_step_onlyLast (by simp [moveInputPos]) rfl (by simp)
    change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (1 + 1) c0) = _
    rw [eval_branchAndRun_succ tm 1 c0 rfl]
    simp only [hstep1, PMF.bind_const]
    rw [eval_branchAndRun_succ tm 0 cNeg rfl]
    simp only [hstep2, PMF.bind_const]
    rfl
  | succ j ih =>
    intro hj
    let cj := branchCfg (k := k) State inp (some .rewind) (j + 1) (by omega)
      (frame p) ((j + 1 : ℕ) : ℤ)
    have hsym : cj.tapes.workTapeSymbols (Fin.last k) = some (frame p)[j + 1] := by
      simp only [cj, Cfg.workTapeSymbols, branchCfg, Fin.lastCases_last]
      exact prefixBuf_getElem hj
    have hstep : ∀ coin : Bool,
        cj.step (branchAction tm .rewind cj.tapes.inputSymbol cj.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim =
        branchCfg (k := k) State inp (some .rewind) j (by omega) (frame p) (j : ℤ) := by
      intro coin
      dsimp only [branchAction]
      rw [hsym]
      refine branchCfg_step_onlyLast ?_ rfl (by simp)
      exact (val_moveInputPos_neg _).trans (by simp)
    change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom ((j + 2) + 1) cj) = _
    rw [eval_branchAndRun_succ tm (j + 2) cj rfl]
    simp only [hstep, PMF.bind_const]
    exact ih (by omega)

/-- Scanning a remaining suffix `w` of `frame z` from `.scanTag` samples `w.length` fair bits,
appends their framed encoding onto `prefixBuf`, and lands in `.rewind` at
`2 * (preZ.length + w.length)`. -/
private theorem eval_branchAndRun_scanTag {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (inp rest : List Bool) :
    ∀ (w : List Bool) (preZ preP : List Bool)
      (hin : inp = preZ.flatMap (fun b => [true, b]) ++ frame w ++ rest),
      ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (2 * w.length + 1)
        (branchCfg State inp (some .scanTag) (2 * preZ.length + 1)
          (by subst hin; simp; omega)
          (preP.flatMap fun b => [true, b]) (2 * preP.length : ℤ))) =
      (BitString.uniformList w.length).map fun suf =>
        branchCfg State inp (some .rewind) (2 * (preZ.length + w.length))
          (by subst hin; simp; omega)
          (frame (preP ++ suf)) (2 * (preP.length + w.length) : ℤ) := by
  intro w
  induction w with
  | nil =>
    intro preZ preP hin
    have hflatZ : (preZ.flatMap fun b => [true, b]).length = 2 * preZ.length :=
      length_flatMap_pair preZ
    have hflatP : (preP.flatMap fun b => [true, b]).length = 2 * preP.length :=
      length_flatMap_pair preP
    have hlt : 2 * preZ.length < inp.length := by
      subst hin; simp [hflatZ, frame]
    have hget : inp[2 * preZ.length] = false := by
      subst hin
      have h1 : (preZ.flatMap (fun b => [true, b]) ++ frame [] ++ rest)[2 * preZ.length]'(by
          simp [hflatZ, frame]) =
          (preZ.flatMap (fun b => [true, b]) ++ (frame [] ++ rest))[2 * preZ.length]'(by
          simp [hflatZ, frame]) := by
        simp only [List.append_assoc]
      rw [h1, List.getElem_append_right (by omega)]
      simp [hflatZ, frame]
    let c0 := branchCfg (k := k) State inp (some .scanTag) (2 * preZ.length + 1)
      (by omega) (preP.flatMap fun b => [true, b]) (2 * preP.length : ℤ)
    have hsym : c0.tapes.inputSymbol = some false := by
      rw [inputSymbolInner (cfg := c0.tapes) (2 * preZ.length) (by simp [c0, branchCfg]; omega) hlt,
        hget]
    have hstep : ∀ coin : Bool,
        c0.step (branchAction tm .scanTag c0.tapes.inputSymbol c0.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim =
        branchCfg (k := k) State inp (some .rewind) (2 * preZ.length) (by omega)
          (frame preP) (2 * preP.length : ℤ) := by
      intro coin
      dsimp only [branchAction]
      rw [hsym]
      refine branchCfg_step_onlyLast ?_ ?_ (by simp)
      · exact (val_moveInputPos_neg _).trans (by simp)
      · exact prefixBuf_update_append_at _ _ false (by rw [hflatP]; push_cast; rfl)
    simp only [List.length_nil, Nat.mul_zero, zero_add, add_zero, BitString.uniformList_zero,
      PMF.pure_map, List.append_nil]
    change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (0 + 1) c0) = _
    rw [eval_branchAndRun_succ tm 0 c0 rfl]
    simp only [hstep, PMF.bind_const]
    rfl
  | cons b w ih =>
    intro preZ preP hin
    have hflatZ : (preZ.flatMap fun b => [true, b]).length = 2 * preZ.length :=
      length_flatMap_pair preZ
    have hflatP : (preP.flatMap fun b => [true, b]).length = 2 * preP.length :=
      length_flatMap_pair preP
    have hlt1 : 2 * preZ.length < inp.length := by subst hin; simp [hflatZ]
    have hlt2 : 2 * preZ.length + 1 < inp.length := by subst hin; simp [hflatZ]
    have hget1 : inp[2 * preZ.length] = true := by
      subst hin
      have h1 : (preZ.flatMap (fun b => [true, b]) ++ frame (b :: w) ++ rest)[2 * preZ.length]'(by
          simp [hflatZ]) =
          (preZ.flatMap (fun b => [true, b]) ++ (frame (b :: w) ++ rest))[2 * preZ.length]'(by
          simp [hflatZ]) := by
        simp only [List.append_assoc]
      rw [h1, List.getElem_append_right (by omega)]
      simp [hflatZ, frame]
    have hget2 : inp[2 * preZ.length + 1] = b := by
      subst hin
      have h1 : (preZ.flatMap (fun b => [true, b]) ++ frame (b :: w) ++
          rest)[2 * preZ.length + 1]'(by simp [hflatZ]) =
          (preZ.flatMap (fun b => [true, b]) ++
            (frame (b :: w) ++ rest))[2 * preZ.length + 1]'(by simp [hflatZ]) := by
        simp only [List.append_assoc]
      rw [h1, List.getElem_append_right (by omega)]
      simp [hflatZ, frame]
    let c0 := branchCfg (k := k) State inp (some .scanTag) (2 * preZ.length + 1)
      (by omega) (preP.flatMap fun b => [true, b]) (2 * preP.length : ℤ)
    let c1 := branchCfg (k := k) State inp (some .scanBit) (2 * preZ.length + 2)
      (by omega) ((preP.flatMap fun b => [true, b]) ++ [true]) ((2 * preP.length + 1 : ℕ) : ℤ)
    have hsym1 : c0.tapes.inputSymbol = some true := by
      rw [inputSymbolInner (cfg := c0.tapes) (2 * preZ.length) (by simp [c0, branchCfg]; omega)
        hlt1, hget1]
    have hstep1 : ∀ coin : Bool,
        c0.step (branchAction tm .scanTag c0.tapes.inputSymbol c0.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim = c1 := by
      intro coin
      dsimp only [branchAction]
      rw [hsym1]
      refine branchCfg_step_onlyLast ?_ ?_ (by simp)
      · exact (val_moveInputPos_pos_of_lt _ (by dsimp only; omega)).trans (by simp)
      · exact prefixBuf_update_append_at _ _ true (by rw [hflatP]; push_cast; rfl)
    have hsym2 : c1.tapes.inputSymbol = some b := by
      rw [inputSymbolInner (cfg := c1.tapes) (2 * preZ.length + 1) (by simp [c1, branchCfg]; omega)
        hlt2, hget2]
    have hstep2 : ∀ coin : Bool,
        c1.step (branchAction tm .scanBit c1.tapes.inputSymbol c1.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim =
        branchCfg (k := k) State inp (some .scanTag) (2 * (preZ ++ [b]).length + 1)
          (by simp; omega)
          ((preP ++ [coin]).flatMap fun b => [true, b]) (2 * (preP ++ [coin]).length : ℤ) := by
      intro coin
      dsimp only [branchAction]
      rw [hsym2]
      refine branchCfg_step_onlyLast ?_ ?_ (by simp; omega)
      · exact (val_moveInputPos_pos_of_lt _ (by dsimp only; omega)).trans (by simp; omega)
      · have hflat' : (preP ++ [coin]).flatMap (fun b => [true, b]) =
            ((preP.flatMap fun b => [true, b]) ++ [true]) ++ [coin] := by
          simp [List.flatMap_append]
        rw [hflat']
        exact prefixBuf_update_append_at _ _ coin (by simp [hflatP])
    have hin' : inp = (preZ ++ [b]).flatMap (fun b => [true, b]) ++ frame w ++ rest := by
      subst hin; simp [List.flatMap_append, frame]
    have hrunEq :
        (branchAndRun tm).runClosedConfigFrom (2 * (b :: w).length + 1) c0 =
        (branchAndRun tm).runClosedConfigFrom (((2 * w.length + 1) + 1) + 1) c0 := by
      congr 1
    change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (2 * (b :: w).length + 1) c0) = _
    rw [hrunEq, eval_branchAndRun_succ tm ((2 * w.length + 1) + 1) c0 rfl]
    simp only [hstep1, PMF.bind_const]
    rw [eval_branchAndRun_succ tm (2 * w.length + 1) c1 rfl]
    simp only [hstep2, ProbComp.eval_uniform]
    have hih : ∀ coin : Bool,
        ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (2 * w.length + 1)
          (branchCfg State inp (some .scanTag) (2 * (preZ ++ [b]).length + 1)
            (by simp; omega)
            ((preP ++ [coin]).flatMap fun b => [true, b]) (2 * (preP ++ [coin]).length : ℤ))) =
        (BitString.uniformList w.length).map fun suf =>
          branchCfg State inp (some .rewind) (2 * (preZ.length + (b :: w).length))
            (by subst hin; simp [hflatZ]; omega)
            (frame (preP ++ coin :: suf)) (2 * (preP.length + (b :: w).length) : ℤ) := by
      intro coin
      refine (ih (preZ ++ [b]) (preP ++ [coin]) hin').trans ?_
      refine congrArg (fun g => (BitString.uniformList w.length).map g) (funext fun suf => ?_)
      simp only [branchCfg]
      refine congrArg₂ Config.mk ?_ rfl
      refine Cfg.ext rfl (Fin.ext (by simp; omega)) ?_ ?_ rfl
      · dsimp only
        funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp [List.append_assoc]
      · dsimp only
        funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp; omega
    simp only [hih, List.length_cons, BitString.uniformList_succ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]

/-- Phase 1 (`BRANCH` + `rewind`) from the initial configuration on `frame z ++ rest`. -/
private theorem eval_branchAndRun_phase1 {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (z rest : List Bool) :
    let inp := frame z ++ rest
    let t1 := if z = [] then 1 else 4 * z.length + 3
    ProbComp.eval ((branchAndRun tm).runClosedConfigFrom t1
        ((branchAndRun tm).initialConfig inp)) =
      (BitString.uniformList z.length).map fun p =>
        branchCfg State inp (some (.sim tm.q₀ false)) 0 (by omega) (frame p) 0 := by
  intro inp t1
  have hInit : (branchAndRun tm).initialConfig inp =
      branchCfg State inp (some .scanTagStart) 1 (by omega) [] 0 := by
    simp only [MultiTapeMachine.initialConfig, Cfg.init, branchAndRun, branchCfg]
    congr 1
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i
      refine Fin.lastCases ?_ (fun _ => ?_) i
      · simp [prefixBuf_nil]
      · simp
    · funext i
      refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
  rw [hInit]
  cases z with
  | nil =>
    have ht1 : t1 = 1 := rfl
    rw [ht1]
    have hlt : 0 < inp.length := by simp [inp, frame]
    have hget : inp[0] = false := by simp [inp, frame]
    let c0 := branchCfg (k := k) State inp (some .scanTagStart) 1 (by omega) [] 0
    have hsym : c0.tapes.inputSymbol = some false := by
      rw [inputSymbolInner (cfg := c0.tapes) 0 (by simp [c0, branchCfg]) hlt, hget]
    have hstep : ∀ coin : Bool,
        c0.step (branchAction tm .scanTagStart c0.tapes.inputSymbol c0.tapes.workTapeSymbols coin)
          Empty.elim Empty.elim =
        branchCfg (k := k) State inp (some (.sim tm.q₀ false)) 0 (by omega) (frame []) 0 := by
      intro coin
      dsimp only [branchAction]
      rw [hsym]
      exact branchCfg_step_onlyLast (by simp [moveInputPos])
        (prefixBuf_update_append_at [] 0 false rfl) (by simp)
    simp only [List.length_nil, BitString.uniformList_zero, PMF.pure_map]
    change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (0 + 1) c0) = _
    rw [eval_branchAndRun_succ tm 0 c0 rfl]
    simp only [hstep, PMF.bind_const]
    rfl
  | cons b z' =>
    have ht1 : t1 = (2 * (b :: z').length + 1) + (2 * (b :: z').length + 2) := by
      simp [t1]; omega
    rw [ht1, eval_runClosedConfigFrom_add]
    have hInpLen : inp.length = 2 * (b :: z').length + 1 + rest.length := by
      simp [inp]; omega
    have hScan : ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (2 * (b :: z').length + 1)
        (branchCfg State inp (some .scanTagStart) 1 (by omega) [] 0)) =
      (BitString.uniformList (b :: z').length).map fun p =>
        branchCfg State inp (some .rewind) (2 * (b :: z').length)
          (by omega) (frame p) (2 * (b :: z').length : ℤ) := by
      have hlt1 : 0 < inp.length := by omega
      have hlt2 : 1 < inp.length := by simp at hInpLen; omega
      have hget1 : inp[0] = true := by simp [inp, frame]
      have hget2 : inp[1] = b := by simp [inp, frame]
      let c0 := branchCfg (k := k) State inp (some .scanTagStart) 1 (by omega) [] 0
      let c1 := branchCfg (k := k) State inp (some .scanBit) 2 (by omega) [true] 1
      have hsym1 : c0.tapes.inputSymbol = some true := by
        rw [inputSymbolInner (cfg := c0.tapes) 0 (by simp [c0, branchCfg]) hlt1, hget1]
      have hstep1 : ∀ coin : Bool,
          c0.step (branchAction tm .scanTagStart c0.tapes.inputSymbol c0.tapes.workTapeSymbols coin)
            Empty.elim Empty.elim = c1 := by
        intro coin
        dsimp only [branchAction]
        rw [hsym1]
        exact branchCfg_step_onlyLast (by simp [moveInputPos, show 2 < inp.length + 2 by omega])
          (prefixBuf_update_append_at [] 0 true rfl) (by simp)
      have hsym2 : c1.tapes.inputSymbol = some b := by
        rw [inputSymbolInner (cfg := c1.tapes) 1 (by simp [c1, branchCfg]) hlt2, hget2]
      have hstep2 : ∀ coin : Bool,
          c1.step (branchAction tm .scanBit c1.tapes.inputSymbol c1.tapes.workTapeSymbols coin)
            Empty.elim Empty.elim =
          branchCfg (k := k) State inp (some .scanTag) 3 (by simp at hInpLen; omega)
            (([coin] : List Bool).flatMap fun c => [true, c]) 2 := by
        intro coin
        dsimp only [branchAction]
        rw [hsym2]
        exact branchCfg_step_onlyLast
          (by simp [moveInputPos, show 3 < inp.length + 2 by simp at hInpLen; omega])
          (prefixBuf_update_append_at [true] 1 coin rfl) (by simp)
      have hsteps : 2 * (b :: z').length + 1 = ((2 * z'.length + 1) + 1) + 1 := by simp; omega
      conv_lhs => rw [hsteps]
      change ProbComp.eval ((branchAndRun tm).runClosedConfigFrom
        (((2 * z'.length + 1) + 1) + 1) c0) = _
      rw [eval_branchAndRun_succ tm ((2 * z'.length + 1) + 1) c0 rfl]
      simp only [hstep1, PMF.bind_const]
      rw [eval_branchAndRun_succ tm (2 * z'.length + 1) c1 rfl]
      simp only [hstep2, ProbComp.eval_uniform]
      have hin' : inp = ([b] : List Bool).flatMap (fun c => [true, c]) ++ frame z' ++ rest := by
        simp [inp, frame]
      have hih : ∀ coin : Bool,
          ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (2 * z'.length + 1)
            (branchCfg State inp (some .scanTag) 3 (by simp at hInpLen; omega)
              (([coin] : List Bool).flatMap fun c => [true, c]) 2)) =
          (BitString.uniformList z'.length).map fun suf =>
            branchCfg State inp (some .rewind) (2 * (b :: z').length) (by omega)
              (frame (coin :: suf)) (2 * (b :: z').length : ℤ) := by
        intro coin
        refine (eval_branchAndRun_scanTag tm inp rest z' [b] [coin] hin').trans ?_
        refine congrArg (fun g => (BitString.uniformList z'.length).map g) (funext fun suf => ?_)
        simp only [branchCfg]
        refine congrArg₂ Config.mk ?_ rfl
        refine Cfg.ext rfl (Fin.ext (by simp; omega)) rfl ?_ rfl
        dsimp only
        funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp; omega
      simp only [hih, List.length_cons, BitString.uniformList_succ, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    rw [hScan, PMF.bind_map, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    have hplen : p.length = (b :: z').length := BitString.mem_support_uniformList_iff.mp hp
    have hfp : (frame p).length ≤ inp.length := by
      simp [inp, hplen]; omega
    have hj : 2 * (b :: z').length < (frame p).length := by
      simp [hplen]
    simpa [Function.comp_def] using
      eval_branchAndRun_rewind tm inp p hfp (2 * (b :: z').length) hj

private theorem simRel_init {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (z p rest : List Bool) :
    SimRel z p rest
      (branchCfg State (frame z ++ rest) (some (.sim tm.q₀ false)) 0 (by omega) (frame p) 0)
      (tm.initCfg (frame p ++ [false] ++ rest)) := by
  have h1val : ((1 : Fin ((frame p ++ [false] ++ rest).length + 2)) : ℕ) = 1 := by
    simp only [Fin.val_one']
    exact Nat.mod_eq_of_lt (by simp)
  refine ⟨rfl, fun i => by simp [branchCfg, MultiTapeNTM.initCfg, Cfg.init],
    fun i => by simp [branchCfg, MultiTapeNTM.initCfg, Cfg.init],
    by simp [branchCfg], by simp [branchCfg, MultiTapeNTM.initCfg, Cfg.init],
    by simp [branchCfg, MultiTapeNTM.initCfg, Cfg.init], ?_⟩
  simp only [MultiTapeNTM.initCfg, Cfg.init, branchCfg, h1val]
  refine ⟨false, rfl, fun h => by omega, fun h => ?_⟩
  rw [length_frame_clock] at h
  omega

/-- **Lemma 9 (explicit clock bound)**: if a boolean-valued `G : SortedFun (m + 2) 0` is computed
by a deterministic multi-tape Turing machine `tm` in time `tG (|p| + |z| + ∑ |x_i|)`, then there
exists a fair-coin `MultiTapePTM` deciding `F_ε(z, x̄) = TR[⊞](G)(ε, z, x̄; )` by strict majority
within the explicit clock `6 * |z| + tG (|z| + ∑ |x_i|) + 1` (Section 4.2). -/
theorem lemma9_clock {m k : ℕ} {State : Type} [Finite State]
    {G : SortedFun (m + 2) 0} (hBool : IsBooleanValued G)
    (tm : MultiTapeTM k Bool State) {tG : ℕ → ℕ} {sG : Word × Word × (Fin m → Word) → ℕ}
    (htm : tm.ComputesFunInTimeAndSpace
      (encPair encBits (encPair encBits (encPi encBits))) encBits
      (fun u => G (Fin.cons u.1 (Fin.cons u.2.1 u.2.2)) ![])
      (fun u => tG (u.1.length + u.2.1.length + ∑ i : Fin m, (u.2.2 i).length)) sG) :
    ∃ (c k' : ℕ) (State' : Type) (_ : Finite State') (machine : MultiTapePTM k' Bool State'),
      machine.DecidesByMajorityInTime (encPair encBits (encPi encBits))
        {u : Word × (Fin m → Word) |
          treeRecBoxplus G (Fin.cons [] (Fin.cons u.1 u.2)) ![] = [true]}
        (fun u => c * u.1.length + tG (u.1.length + ∑ i : Fin m, (u.2 i).length) + 1) := by
  refine ⟨6, k + 1, BranchPhase State, inferInstance, branchAndRun tm, fun ⟨z, x⟩ => ?_⟩
  let rest : List Bool := encPi encBits x
  have hInp : encPair encBits (encPi encBits) (z, x) = frame z ++ rest := rfl
  let t1 : ℕ := if z = [] then 1 else 4 * z.length + 3
  let T0 : ℕ := tG (z.length + ∑ i : Fin m, (x i).length)
  have ht1Le : t1 ≤ 6 * z.length + 1 := by
    cases hz : z with
    | nil => simp [t1, hz]
    | cons _ _ => simp [t1, hz]; omega
  have hTotalLe : t1 + T0 ≤ 6 * z.length + T0 + 1 := by omega
  have hRunSim : ∀ p : Word, p.length = z.length →
      ∃ cfg', ProbComp.eval ((branchAndRun tm).runClosedConfigFrom T0
          (branchCfg State (frame z ++ rest) (some (.sim tm.q₀ false)) 0 (by omega)
            (frame p) 0)) =
        PMF.pure cfg' ∧
        cfg'.tapes.state = none ∧
        cfg'.tapes.output = G (Fin.cons p (Fin.cons [] x)) ![] := by
    intro p hplen
    obtain ⟨cfg', hEval, hrel⟩ := eval_branchAndRun_sim tm hplen T0
      (branchCfg State (frame z ++ rest) (some (.sim tm.q₀ false)) 0 (by omega) (frame p) 0)
      (tm.initCfg (frame p ++ [false] ++ rest)) (simRel_init tm z p rest)
    have hVinp : encPair encBits (encPair encBits (encPi encBits)) (p, ([], x)) =
        frame p ++ [false] ++ rest := by
      simp [encPair_apply, frame, rest]
    have hSumEq : p.length + ([] : Word).length + ∑ i : Fin m, (x i).length =
        z.length + ∑ i : Fin m, (x i).length := by
      simp [hplen]
    have htmArg := htm (p, ([], x))
    dsimp only at htmArg
    rw [hVinp, hSumEq, encBits_apply] at htmArg
    have hHaltC : (tm.runFrom (tm.initCfg (frame p ++ [false] ++ rest)) T0).state = none :=
      MultiTapeTM.runsInTime_iff_halted.mp htmArg.2.1
    obtain ⟨uStep, huHalt, huOut⟩ := htmArg.1
    have hRunEq : tm.runFrom (tm.initCfg (frame p ++ [false] ++ rest)) T0 =
        tm.runFrom (tm.initCfg (frame p ++ [false] ++ rest)) uStep := by
      rcases le_total uStep T0 with hle | hle
      · exact tm.runFrom_eq_of_halt _ hle huHalt
      · exact (tm.runFrom_eq_of_halt _ hle hHaltC).symm
    have hCfgHalt : cfg'.tapes.state = none := by
      have := hrel.state_rel; rwa [hHaltC] at this
    have hCfgOut : cfg'.tapes.output = G (Fin.cons p (Fin.cons [] x)) ![] := by
      rw [hrel.output_eq, hRunEq, huOut]
    exact ⟨cfg', hEval, hCfgHalt, hCfgOut⟩
  have hHaltBase : ∀ final ∈ (ProbComp.eval ((branchAndRun tm).runClosedConfigFrom (t1 + T0)
      ((branchAndRun tm).initialConfig (frame z ++ rest)))).support,
      final.tapes.state = none := by
    intro final hfinal
    rw [eval_runClosedConfigFrom_add, eval_branchAndRun_phase1 tm z rest,
      PMF.bind_map, PMF.mem_support_bind_iff] at hfinal
    obtain ⟨p, hp, hfin⟩ := hfinal
    have hplen : p.length = z.length := BitString.mem_support_uniformList_iff.mp hp
    obtain ⟨cfg', hEval', hHalt', -⟩ := hRunSim p hplen
    simp only [Function.comp_def, hEval', PMF.mem_support_pure_iff] at hfin
    rw [hfin]; exact hHalt'
  have hOutBase : ProbComp.eval ((branchAndRun tm).runClosed (t1 + T0) (frame z ++ rest)) =
      (BitString.uniformList z.length).map fun p => G (Fin.cons p (Fin.cons [] x)) ![] := by
    rw [MultiTapePTM.runClosed_eq_map, ProbComp.eval_map, eval_runClosedConfigFrom_add,
      eval_branchAndRun_phase1 tm z rest, PMF.map_bind, PMF.bind_map, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    have hplen : p.length = z.length := BitString.mem_support_uniformList_iff.mp hp
    obtain ⟨cfg', hEval', -, hOut'⟩ := hRunSim p hplen
    simp only [Function.comp_def, hEval', PMF.pure_map, hOut']
  rw [hInp]
  refine ⟨?_, ?_⟩
  · intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_eq_of_halted _ _ hTotalLe hHaltBase] at hfinal
    exact hHaltBase final hfinal
  · rw [MultiTapePTM.eval_runClosed_eq_of_halted _ _ hTotalLe hHaltBase, hOutBase]
    have hProbEq : ((BitString.uniformList z.length).map
        fun p => G (Fin.cons p (Fin.cons [] x)) ![]) [true] =
        ((BitString.uniformList z.length).map
          fun p => lastBit (G (Fin.cons p (Fin.cons [] x)) ![])) true := by
      simp only [PMF.map_apply]
      refine tsum_congr fun p => ?_
      rcases hBool (Fin.cons p (Fin.cons [] x)) ![] with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hProbEq]
    have hHalf : (1 / 2 : ENNReal) < ((BitString.uniformList z.length).map
        fun p => lastBit (G (Fin.cons p (Fin.cons [] x)) ![])) true ↔
        2 ^ z.length < 2 * acceptCount
          (fun w : (Fin m → Word) × Word => lastBit (G (Fin.cons w.2 (Fin.cons [] w.1)) ![]))
          x z.length := by
      have hne : ((BitString.uniformList z.length).map
          fun p => lastBit (G (Fin.cons p (Fin.cons [] x)) ![])) true ≠ ⊤ :=
        PMF.apply_ne_top _ _
      rw [← not_iff_not, not_lt, not_lt,
        Cslib.Complexity.acceptCount_le_half_iff (V := fun w : (Fin m → Word) × Word =>
          lastBit (G (Fin.cons w.2 (Fin.cons [] w.1)) ![])) (a := x) (n := z.length),
        ← ENNReal.toReal_le_toReal hne (by simp)]
      simp
    rw [hHalf]
    change treeRecBoxplus G (Fin.cons [] (Fin.cons z x)) ![] = [true] ↔ _
    by_cases hz : z = []
    · rw [hz, treeRecBoxplus_nil]
      simp only [List.length_nil, pow_zero]
      have hAcc0 : acceptCount
          (fun w : (Fin m → Word) × Word => lastBit (G (Fin.cons w.2 (Fin.cons [] w.1)) ![]))
          x 0 = if lastBit (G (Fin.cons [] (Fin.cons [] x)) ![]) = true then 1 else 0 := by
        unfold acceptCount
        have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim f Fin.elim0
        rw [huniv, Finset.filter_singleton]
        simp only [List.ofFn_zero]
        split_ifs <;> simp
      rw [hAcc0]
      rcases hBool (Fin.cons [] (Fin.cons [] x)) ![] with h0 | h1
      · simp [h0]
      · simp [h1]
    · rw [treeRecBoxplus_nil_eq G x hz]
      split_ifs with hlt
      · exact ⟨fun _ => hlt, fun _ => rfl⟩
      · exact ⟨(fun h => by cases h), fun h => absurd h hlt⟩

end Papers.lipics_mfcs_2021_35
