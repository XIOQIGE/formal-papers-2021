module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.BatchLookup
public import CslibFrontier.Computability.WordRAM.ListOutput

import Papers.arxiv_2112_14980.WordRAM.Streaming
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Certified Output-Batch Emitters for Axis-Parallel Square Enumeration

## Main definitions

* `emitStage0Prog`: emits verified right-squares and deduplicated left-squares into `outBuf`.
* `emitStage1Prog`: emits verified upward squares from long-column horizontal pairs into `outBuf`.

## Main results

* `emitStage0Prog_spec`, `emitStage0Prog_realizesBounded`
* `emitStage1Prog_spec`, `emitStage1Prog_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem sq_emit_disj {a n b m x : ℕ} (h : a + n ≤ b ∨ b + m ≤ a) (hx : x < n) :
    a + x < b ∨ b + m ≤ a + x := by omega

private theorem validHistory_write_single {w : ℕ} {s : Memory.State} {a v : ℕ}
    (ha : a < s.frontier) (hv : Fits w v) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.write a v)) :=
  validHistory_write_bind ha hv (validHistory_pure w _ _)

private theorem writeFour_slice {mem : ℕ → ℕ} {base cnt a b c d : ℕ} {pre : List ℕ}
    (hpre : List.ofFn (fun i : Fin (4 * cnt) ↦ mem (base + i.1)) = pre) :
    let mem' := Function.update (Function.update (Function.update (Function.update mem
      (base + 4 * cnt) a) (base + 4 * cnt + 1) b) (base + 4 * cnt + 2) c) (base + 4 * cnt + 3) d
    List.ofFn (fun i : Fin (4 * (cnt + 1)) ↦ mem' (base + i.1)) = pre ++ [a, b, c, d] := by
  intro mem'
  have hlen : pre.length = 4 * cnt := by rw [← hpre, List.length_ofFn]
  apply List.ext_getElem (by simp [hlen])
  intro idx h1 h2
  rw [List.getElem_ofFn]
  simp only [List.length_ofFn] at h1
  by_cases hlt : idx < 4 * cnt
  · rw [List.getElem_append_left (by omega)]
    have hpre_i : pre[idx]'(by omega) = mem (base + idx) := by
      have hopt := congrArg (fun l ↦ l[idx]?) hpre
      rw [List.getElem?_eq_getElem (by omega : idx < pre.length),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt)] at hopt
      exact (Option.some.inj hopt).symm.trans (List.getElem_ofFn _)
    rw [hpre_i]
    simp only [mem', Function.update_of_ne (by omega : base + idx ≠ base + 4 * cnt + 3),
      Function.update_of_ne (by omega : base + idx ≠ base + 4 * cnt + 2),
      Function.update_of_ne (by omega : base + idx ≠ base + 4 * cnt + 1),
      Function.update_of_ne (by omega : base + idx ≠ base + 4 * cnt)]
  · rw [List.getElem_append_right (by omega)]
    have hcase : idx = 4 * cnt ∨ idx = 4 * cnt + 1 ∨ idx = 4 * cnt + 2 ∨ idx = 4 * cnt + 3 := by
      omega
    rcases hcase with rfl | rfl | rfl | rfl
    · have h0 : 4 * cnt - pre.length = 0 := by omega
      simp only [h0, List.getElem_cons_zero]
      simp [mem']
    · have h0 : 4 * cnt + 1 - pre.length = 1 := by omega
      simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero]
      simp [mem', ← Nat.add_assoc]
    · have h0 : 4 * cnt + 2 - pre.length = 2 := by omega
      simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero]
      simp [mem', ← Nat.add_assoc]
    · have h0 : 4 * cnt + 3 - pre.length = 3 := by omega
      simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero]
      simp [mem', ← Nat.add_assoc]

/-! ### Conditional 4-Word Emit Helpers -/

private structure EmitQuadArgs where
  outBuf : ℕ
  cnt : ℕ
  a : ℕ
  b : ℕ
  ms : ℕ
  md : ℕ

private def EmitQuadArgs.equiv : EmitQuadArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun x := (((((x.outBuf, x.cnt), x.a), x.b), x.ms), x.md)
  invFun := fun (((((o, c), a), b), ms), md) ↦ ⟨o, c, a, b, ms, md⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instWordEncodingEmitQuadArgs : WordEncoding EmitQuadArgs :=
  .ofEquiv EmitQuadArgs.equiv

private def emitQuadIfPosProg (args : EmitQuadArgs) : Memory.Prog ℕ :=
  if 0 < args.ms then
    if 0 < args.md then do
      Memory.write (args.outBuf + 1 + 4 * args.cnt) args.a
      Memory.write (args.outBuf + 1 + 4 * args.cnt + 1) args.b
      Memory.write (args.outBuf + 1 + 4 * args.cnt + 2) (args.ms - 1)
      Memory.write (args.outBuf + 1 + 4 * args.cnt + 3) (args.md - 1)
      pure (args.cnt + 1)
    else pure args.cnt
  else pure args.cnt

private theorem emitQuadIfPosProg_spec {w : ℕ} (args : EmitQuadArgs) {s : Memory.State}
    {len : ℕ} (hlen : 4 * args.cnt + 4 < len) (hfr : args.outBuf + len ≤ s.frontier)
    (ha : Fits w args.a) (hb : Fits w args.b) (hms : Fits w args.ms) (hmd : Fits w args.md)
    {pre : List ℕ}
    (hpre : List.ofFn (fun i : Fin (4 * args.cnt) ↦ s.mem (args.outBuf + 1 + i.1)) = pre) :
    let res := (Memory.spec 0).clientResult s (emitQuadIfPosProg args)
    let s' := (Memory.spec 0).clientState s (emitQuadIfPosProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emitQuadIfPosProg args)) ∧
    ModifiesRange args.outBuf len s s' ∧
    res ≤ args.cnt + 1 ∧
    List.ofFn (fun i : Fin (4 * res) ↦ s'.mem (args.outBuf + 1 + i.1)) =
      pre ++ (if 0 < args.ms ∧ 0 < args.md then
        [args.a, args.b, args.ms - 1, args.md - 1] else []) ∧
    memoryCost (emitQuadIfPosProg args) s ≤ 4 := by
  dsimp only
  by_cases h1 : 0 < args.ms
  · by_cases h2 : 0 < args.md
    · unfold emitQuadIfPosProg
      simp only [h1, h2, ↓reduceIte]
      have hres_eq : (Memory.spec 0).clientResult s (do
          Memory.write (args.outBuf + 1 + 4 * args.cnt) args.a
          Memory.write (args.outBuf + 1 + 4 * args.cnt + 1) args.b
          Memory.write (args.outBuf + 1 + 4 * args.cnt + 2) (args.ms - 1)
          Memory.write (args.outBuf + 1 + 4 * args.cnt + 3) (args.md - 1)
          pure (args.cnt + 1)) = args.cnt + 1 := by
        rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      refine ⟨?_, ?_, by rw [hres_eq], ?_, ?_⟩
      · refine validHistory_write_bind (by omega) ha ?_
        refine validHistory_write_bind (by dsimp only; omega) hb ?_
        refine validHistory_write_bind (by dsimp only; omega) (hms.of_le (Nat.sub_le _ 1)) ?_
        exact validHistory_write_bind (by dsimp only; omega) (hmd.of_le (Nat.sub_le _ 1))
          (validHistory_pure w _ _)
      · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, fun x hx ↦ ?_⟩
        simp only [Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 3),
          Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 2),
          Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 1),
          Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt)]
      · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, StateTransitionSpec.clientState_pure]
        simp only [hres_eq, and_self, ↓reduceIte]
        exact writeFour_slice hpre
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
    · unfold emitQuadIfPosProg
      simp only [h1, h2, ↓reduceIte, and_false, List.append_nil]
      refine ⟨validHistory_pure w s _,
        by rw [StateTransitionSpec.clientState_pure]; exact ModifiesRange.refl _ _ _,
        by rw [StateTransitionSpec.clientResult_pure]; omega, ?_, by simp [memoryCost_pure]⟩
      rw [StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult s (pure args.cnt) = args.cnt := by
        rw [StateTransitionSpec.clientResult_pure]
      simpa only [hres, Fin.val_cast] using hpre
  · unfold emitQuadIfPosProg
    simp only [h1, ↓reduceIte, false_and, List.append_nil]
    refine ⟨validHistory_pure w s _,
      by rw [StateTransitionSpec.clientState_pure]; exact ModifiesRange.refl _ _ _,
      by rw [StateTransitionSpec.clientResult_pure]; omega, ?_, by simp [memoryCost_pure]⟩
    rw [StateTransitionSpec.clientState_pure]
    have hres : (Memory.spec 0).clientResult s (pure args.cnt) = args.cnt := by
      rw [StateTransitionSpec.clientResult_pure]
    simpa only [hres, Fin.val_cast] using hpre

private theorem emitQuadIfPosProg_bounds (args : EmitQuadArgs) (s : Memory.State) {len : ℕ}
    (hlen : 4 * args.cnt + 4 < len) :
    (Memory.spec 0).clientResult s (emitQuadIfPosProg args) ≤ args.cnt + 1 ∧
    ModifiesRange args.outBuf len s ((Memory.spec 0).clientState s (emitQuadIfPosProg args)) := by
  unfold emitQuadIfPosProg
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, StateTransitionSpec.clientResult_pure,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, StateTransitionSpec.clientState_pure]
    refine ⟨le_rfl, rfl, fun x hx ↦ ?_⟩
    simp only [Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 3),
      Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 2),
      Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 1),
      Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt)]
  · simp only [StateTransitionSpec.clientResult_pure]
    exact ⟨by omega, ModifiesRange.refl _ _ _⟩
  · simp only [StateTransitionSpec.clientResult_pure]
    exact ⟨by omega, ModifiesRange.refl _ _ _⟩

private theorem emitQuadIfPosProg_realizesBounded :
    RealizesBounded .exact emitQuadIfPosProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w 4 ∧ Fits w (args.outBuf + 4 * args.cnt + 5))
      (fun _ _ ↦ 0) := by
  unfold emitQuadIfPosProg
  realize
  all_goals
    obtain ⟨_, hoF⟩ := h
    first | exact hoF.of_le (by omega) | omega

private structure EmitLeftArgs where
  outBuf : ℕ
  isShort : ℕ
  cnt : ℕ
  a : ℕ
  b : ℕ
  md : ℕ
  ms : ℕ

private def EmitLeftArgs.equiv : EmitLeftArgs ≃ (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun x := ((((((x.outBuf, x.isShort), x.cnt), x.a), x.b), x.md), x.ms)
  invFun := fun ((((((o, isS), c), a), b), md), ms) ↦ ⟨o, isS, c, a, b, md, ms⟩
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instWordEncodingEmitLeftArgs : WordEncoding EmitLeftArgs :=
  .ofEquiv EmitLeftArgs.equiv

private def emitLeftIfLongProg (args : EmitLeftArgs) : Memory.Prog ℕ :=
  if 0 < args.md then
    if 0 < args.ms then do
      let fl ← Memory.read (args.isShort + (args.md - 1))
      if fl = 0 then do
        Memory.write (args.outBuf + 1 + 4 * args.cnt) (args.md - 1)
        Memory.write (args.outBuf + 1 + 4 * args.cnt + 1) (args.ms - 1)
        Memory.write (args.outBuf + 1 + 4 * args.cnt + 2) args.a
        Memory.write (args.outBuf + 1 + 4 * args.cnt + 3) args.b
        pure (args.cnt + 1)
      else pure args.cnt
    else pure args.cnt
  else pure args.cnt

private theorem emitLeftIfLongProg_spec {w : ℕ} (args : EmitLeftArgs) {s : Memory.State}
    {n len : ℕ} (hlen : 4 * args.cnt + 4 < len) (hfr : args.outBuf + len ≤ s.frontier)
    (his_fr : args.isShort + n ≤ s.frontier) (hmd_le : args.md ≤ n)
    (ha : Fits w args.a) (hb : Fits w args.b) (hmd : Fits w args.md) (hms : Fits w args.ms)
    {pre : List ℕ}
    (hpre : List.ofFn (fun i : Fin (4 * args.cnt) ↦ s.mem (args.outBuf + 1 + i.1)) = pre) :
    let res := (Memory.spec 0).clientResult s (emitLeftIfLongProg args)
    let s' := (Memory.spec 0).clientState s (emitLeftIfLongProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emitLeftIfLongProg args)) ∧
    ModifiesRange args.outBuf len s s' ∧
    res ≤ args.cnt + 1 ∧
    List.ofFn (fun i : Fin (4 * res) ↦ s'.mem (args.outBuf + 1 + i.1)) =
      pre ++ (if 0 < args.md ∧ 0 < args.ms ∧ s.mem (args.isShort + (args.md - 1)) = 0 then
        [args.md - 1, args.ms - 1, args.a, args.b] else []) ∧
    memoryCost (emitLeftIfLongProg args) s ≤ 5 := by
  dsimp only
  by_cases h1 : 0 < args.md
  · by_cases h2 : 0 < args.ms
    · by_cases hfl : s.mem (args.isShort + (args.md - 1)) = 0
      · have h123 : 0 < args.md ∧ 0 < args.ms ∧ s.mem (args.isShort + (args.md - 1)) = 0 :=
          ⟨h1, h2, hfl⟩
        unfold emitLeftIfLongProg
        simp only [h1, h2, h123, ↓reduceIte]
        have hres_eq : (Memory.spec 0).clientResult s (do
            let fl ← Memory.read (args.isShort + (args.md - 1))
            if fl = 0 then do
              Memory.write (args.outBuf + 1 + 4 * args.cnt) (args.md - 1)
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 1) (args.ms - 1)
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 2) args.a
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 3) args.b
              pure (args.cnt + 1)
            else pure args.cnt) = args.cnt + 1 := by
          rw [clientResult_bind_read]; simp only [hfl, ↓reduceIte]
          rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        refine ⟨?_, ?_, by rw [hres_eq], ?_, ?_⟩
        · refine validHistory_read_bind (by omega) ?_
          simp only [hfl, ↓reduceIte]
          refine validHistory_write_bind (by omega) (hmd.of_le (Nat.sub_le _ 1)) ?_
          refine validHistory_write_bind (by dsimp only; omega) (hms.of_le (Nat.sub_le _ 1)) ?_
          refine validHistory_write_bind (by dsimp only; omega) ha ?_
          exact validHistory_write_bind (by dsimp only; omega) hb (validHistory_pure w _ _)
        · rw [clientState_bind_read]; simp only [hfl, ↓reduceIte]
          rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, StateTransitionSpec.clientState_pure]
          refine ⟨rfl, fun x hx ↦ ?_⟩
          simp only [Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 3),
            Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 2),
            Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 1),
            Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt)]
        · rw [clientState_bind_read]; simp only [hfl, ↓reduceIte]
          rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp only [hres_eq]
          exact writeFour_slice hpre
        · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          simp only [hfl, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_pure]
      · unfold emitLeftIfLongProg
        simp only [h1, h2, hfl, ↓reduceIte, and_false, List.append_nil]
        have hres_eq : (Memory.spec 0).clientResult s (do
            let fl ← Memory.read (args.isShort + (args.md - 1))
            if fl = 0 then do
              Memory.write (args.outBuf + 1 + 4 * args.cnt) (args.md - 1)
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 1) (args.ms - 1)
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 2) args.a
              Memory.write (args.outBuf + 1 + 4 * args.cnt + 3) args.b
              pure (args.cnt + 1)
            else pure args.cnt) = args.cnt := by
          rw [clientResult_bind_read]; simp only [hfl, ↓reduceIte,
            StateTransitionSpec.clientResult_pure]
        refine ⟨validHistory_read_bind (by omega)
            (by simp only [hfl, ↓reduceIte]; exact validHistory_pure w s _),
          by rw [clientState_bind_read]; simp only [hfl, ↓reduceIte]
             rw [StateTransitionSpec.clientState_pure]; exact ModifiesRange.refl _ _ _,
          by rw [hres_eq]; omega,
          by rw [clientState_bind_read]; simp only [hfl, ↓reduceIte]
             rw [StateTransitionSpec.clientState_pure]
             simpa only [hres_eq, Fin.val_cast] using hpre,
          by rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
             simp only [hfl, ↓reduceIte, memoryCost_pure]; omega⟩
    · unfold emitLeftIfLongProg
      simp only [h1, h2, ↓reduceIte, false_and, and_false, List.append_nil]
      refine ⟨validHistory_pure w s _,
        by rw [StateTransitionSpec.clientState_pure]; exact ModifiesRange.refl _ _ _,
        by rw [StateTransitionSpec.clientResult_pure]; omega, ?_, by simp [memoryCost_pure]⟩
      rw [StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult s (pure args.cnt) = args.cnt := by
        rw [StateTransitionSpec.clientResult_pure]
      simpa only [hres, Fin.val_cast] using hpre
  · unfold emitLeftIfLongProg
    simp only [h1, ↓reduceIte, false_and, List.append_nil]
    refine ⟨validHistory_pure w s _,
      by rw [StateTransitionSpec.clientState_pure]; exact ModifiesRange.refl _ _ _,
      by rw [StateTransitionSpec.clientResult_pure]; omega, ?_, by simp [memoryCost_pure]⟩
    rw [StateTransitionSpec.clientState_pure]
    have hres : (Memory.spec 0).clientResult s (pure args.cnt) = args.cnt := by
      rw [StateTransitionSpec.clientResult_pure]
    simpa only [hres, Fin.val_cast] using hpre

private theorem emitLeftIfLongProg_bounds (args : EmitLeftArgs) (s : Memory.State) {len : ℕ}
    (hlen : 4 * args.cnt + 4 < len) :
    (Memory.spec 0).clientResult s (emitLeftIfLongProg args) ≤ args.cnt + 1 ∧
    ModifiesRange args.outBuf len s ((Memory.spec 0).clientState s (emitLeftIfLongProg args)) := by
  unfold emitLeftIfLongProg
  split_ifs
  · rw [clientResult_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, StateTransitionSpec.clientResult_pure,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, StateTransitionSpec.clientState_pure]
      refine ⟨le_rfl, rfl, fun x hx ↦ ?_⟩
      simp only [Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 3),
        Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 2),
        Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt + 1),
        Function.update_of_ne (by omega : x ≠ args.outBuf + 1 + 4 * args.cnt)]
    · simp only [StateTransitionSpec.clientResult_pure]
      exact ⟨by omega, ModifiesRange.refl _ _ _⟩
  · simp only [StateTransitionSpec.clientResult_pure]
    exact ⟨by omega, ModifiesRange.refl _ _ _⟩
  · simp only [StateTransitionSpec.clientResult_pure]
    exact ⟨by omega, ModifiesRange.refl _ _ _⟩

private theorem emitLeftIfLongProg_realizesBounded :
    RealizesBounded .exact emitLeftIfLongProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦
        Fits w 4 ∧
        Fits w (args.outBuf + 4 * args.cnt + 5) ∧
        Fits w (args.isShort + args.md))
      (fun _ _ ↦ 0) := by
  unfold emitLeftIfLongProg
  realize
  all_goals
    obtain ⟨_, hoF, hisF⟩ := h
    first | exact hoF.of_le (by omega) | exact hisF.of_le (by omega) | omega

/-! ### Stage 0 Output Emission (`emitStage0Prog`) -/

/-- Arguments for `emitStage0Prog`. -/
structure EmitStage0Args where
  /-- Lower vertical-pair endpoint index buffer. -/ qA : ℕ
  /-- Upper vertical-pair endpoint index buffer. -/ qB : ℕ
  /-- Sum-diagonal match results buffer (`2 * q`). -/ matchS : ℕ
  /-- Difference-diagonal match results buffer (`2 * q`). -/ matchD : ℕ
  /-- Short-column indicator array (`n`). -/ isShort : ℕ
  /-- Batch output buffer base address. -/ outBuf : ℕ
  /-- Number of input points `n`. -/ n : ℕ
  /-- Number of candidate pairs `q`. -/ q : ℕ

/-- Word-encoding equivalence for `EmitStage0Args`. -/
@[expose] def EmitStage0Args.equiv :
    EmitStage0Args ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.qA, a.qB), a.matchS), a.matchD), a.isShort), a.outBuf), a.n), a.q)
  invFun := fun (((((((a, b), ms), md), isS), o), n), q) ↦ ⟨a, b, ms, md, isS, o, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding EmitStage0Args := .ofEquiv EmitStage0Args.equiv

private def emitStage0Step (env : EmitStage0Args × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let t := env.2.1
  let cnt := env.2.2
  let a ← Memory.read (env.1.qA + t)
  let b ← Memory.read (env.1.qB + t)
  let ms0 ← Memory.read (env.1.matchS + 2 * t)
  let md0 ← Memory.read (env.1.matchD + 2 * t)
  let cnt1 ← emitQuadIfPosProg ⟨env.1.outBuf, cnt, a, b, ms0, md0⟩
  let ms1 ← Memory.read (env.1.matchS + 2 * t + 1)
  let md1 ← Memory.read (env.1.matchD + 2 * t + 1)
  let cnt2 ← emitLeftIfLongProg ⟨env.1.outBuf, env.1.isShort, cnt1, a, b, md1, ms1⟩
  pure (t + 1, cnt2)

/-- Emit verified right-squares and deduplicated left-squares from Stage 0 matches into `outBuf`. -/
def emitStage0Prog (args : EmitStage0Args) : Memory.Prog Unit := do
  let st ← iterate emitStage0Step args args.q (0, 0)
  Memory.write args.outBuf (4 * st.2)

/-- Pure mathematical list of 4-word tuples emitted for pair index `t` in Stage 0. -/
@[expose] def stage0PairOut (qA qB matchS matchD isShort : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (if 0 < matchS (2 * t) ∧ 0 < matchD (2 * t) then
    [qA t, qB t, matchS (2 * t) - 1, matchD (2 * t) - 1]
  else []) ++
  (if 0 < matchD (2 * t + 1) ∧ 0 < matchS (2 * t + 1) ∧ isShort (matchD (2 * t + 1) - 1) = 0 then
    [matchD (2 * t + 1) - 1, matchS (2 * t + 1) - 1, qA t, qB t]
  else [])

theorem stage0PairOut_eq (qA qB matchS matchD isShort : ℕ → ℕ) (t : ℕ) :
    stage0PairOut qA qB matchS matchD isShort t =
      (if 0 < matchS (2 * t) ∧ 0 < matchD (2 * t) then
        [qA t, qB t, matchS (2 * t) - 1, matchD (2 * t) - 1]
      else []) ++
      (if 0 < matchD (2 * t + 1) ∧ 0 < matchS (2 * t + 1) ∧
          isShort (matchD (2 * t + 1) - 1) = 0 then
        [matchD (2 * t + 1) - 1, matchS (2 * t + 1) - 1, qA t, qB t]
      else []) := rfl

/-- Pure mathematical output batch emitted by `emitStage0Prog`. -/
@[expose] def stage0BatchOut (qA qB matchS matchD isShort : ℕ → ℕ) (q : ℕ) : List ℕ :=
  (List.range q).flatMap (stage0PairOut qA qB matchS matchD isShort)

theorem stage0BatchOut_eq_flatMap (qA qB matchS matchD isShort : ℕ → ℕ) (q : ℕ) :
    stage0BatchOut qA qB matchS matchD isShort q =
      (List.range q).flatMap (stage0PairOut qA qB matchS matchD isShort) := rfl

/-- Layout preconditions for `emitStage0Prog`. -/
@[expose] def EmitStage0Valid (args : EmitStage0Args) (s : Memory.State) : Prop :=
  args.qA + args.q ≤ s.frontier ∧
  args.qB + args.q ≤ s.frontier ∧
  args.matchS + 2 * args.q ≤ s.frontier ∧
  args.matchD + 2 * args.q ≤ s.frontier ∧
  args.isShort + args.n ≤ s.frontier ∧
  args.outBuf + (8 * args.q + 1) ≤ s.frontier ∧
  (args.qA + args.q ≤ args.outBuf ∨ args.outBuf + (8 * args.q + 1) ≤ args.qA) ∧
  (args.qB + args.q ≤ args.outBuf ∨ args.outBuf + (8 * args.q + 1) ≤ args.qB) ∧
  (args.matchS + 2 * args.q ≤ args.outBuf ∨ args.outBuf + (8 * args.q + 1) ≤ args.matchS) ∧
  (args.matchD + 2 * args.q ≤ args.outBuf ∨ args.outBuf + (8 * args.q + 1) ≤ args.matchD) ∧
  (args.isShort + args.n ≤ args.outBuf ∨ args.outBuf + (8 * args.q + 1) ≤ args.isShort) ∧
  (∀ k < 2 * args.q, s.mem (args.matchD + k) ≤ args.n)

theorem emitStage0Prog_spec {w : ℕ} (args : EmitStage0Args) {s : Memory.State}
    (hv : EmitStage0Valid args s) (hwf : Memory.WellFormed w s) (h8q : Fits w (8 * args.q)) :
    let qAF := fun i ↦ s.mem (args.qA + i)
    let qBF := fun i ↦ s.mem (args.qB + i)
    let msF := fun i ↦ s.mem (args.matchS + i)
    let mdF := fun i ↦ s.mem (args.matchD + i)
    let isF := fun i ↦ s.mem (args.isShort + i)
    let s' := (Memory.spec 0).clientState s (emitStage0Prog args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emitStage0Prog args)) ∧
    ModifiesRange args.outBuf (8 * args.q + 1) s s' ∧
    outputList s'.mem args.outBuf = stage0BatchOut qAF qBF msF mdF isF args.q ∧
    memoryCost (emitStage0Prog args) s ≤ 17 * args.q + 1 := by
  intro qAF qBF msF mdF isF
  obtain ⟨hqa_fr, hqb_fr, hms_fr, hmd_fr, his_fr, ho_fr,
    hqao, hqbo, hmso, hmdo, hiso, hmd_le⟩ := hv
  have hloop : ∀ k t₀ cnt t, t₀ + k = args.q → cnt ≤ 2 * t₀ →
      ModifiesRange args.outBuf (8 * args.q + 1) s t →
      List.ofFn (fun i : Fin (4 * cnt) ↦ t.mem (args.outBuf + 1 + i.1)) =
        stage0BatchOut qAF qBF msF mdF isF t₀ →
      let res := (Memory.spec 0).clientResult t (iterate emitStage0Step args k (t₀, cnt))
      let t' := (Memory.spec 0).clientState t (iterate emitStage0Step args k (t₀, cnt))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate emitStage0Step args k (t₀, cnt))) ∧
      ModifiesRange args.outBuf (8 * args.q + 1) s t' ∧
      res.2 ≤ 2 * args.q ∧
      List.ofFn (fun i : Fin (4 * res.2) ↦ t'.mem (args.outBuf + 1 + i.1)) =
        stage0BatchOut qAF qBF msF mdF isF args.q ∧
      memoryCost (iterate emitStage0Step args k (t₀, cnt)) t ≤ 17 * k := by
    intro k
    induction k with
    | zero =>
      intro t₀ cnt t htk hcnt hmod hpre
      have htq : t₀ = args.q := by omega
      subst htq
      exact ⟨validHistory_pure w t _, hmod, hcnt, hpre, by simp [iterate]⟩
    | succ k ih =>
      intro t₀ cnt t htk hcnt hmod hpre
      have ht₀ : t₀ < args.q := by omega
      have ha_eq : t.mem (args.qA + t₀) = qAF t₀ := hmod.2 _ (sq_emit_disj hqao ht₀)
      have hb_eq : t.mem (args.qB + t₀) = qBF t₀ := hmod.2 _ (sq_emit_disj hqbo ht₀)
      have hms0_eq : t.mem (args.matchS + 2 * t₀) = msF (2 * t₀) :=
        hmod.2 _ (sq_emit_disj hmso (by omega))
      have hmd0_eq : t.mem (args.matchD + 2 * t₀) = mdF (2 * t₀) :=
        hmod.2 _ (sq_emit_disj hmdo (by omega))
      let qArgs : EmitQuadArgs := ⟨args.outBuf, cnt, qAF t₀, qBF t₀, msF (2 * t₀), mdF (2 * t₀)⟩
      obtain ⟨hvq, hmq, hcq, hpre1, hcostq⟩ :=
        emitQuadIfPosProg_spec (w := w) qArgs (len := 8 * args.q + 1) (by dsimp only [qArgs]; omega)
          (by rw [hmod.1]; exact ho_fr) (hwf.2 _) (hwf.2 _) (hwf.2 _) (hwf.2 _) hpre
      let c1 := (Memory.spec 0).clientResult t (emitQuadIfPosProg qArgs)
      let t1 := (Memory.spec 0).clientState t (emitQuadIfPosProg qArgs)
      have hcq' : c1 ≤ cnt + 1 := hcq
      have hmod1 : ModifiesRange args.outBuf (8 * args.q + 1) s t1 := hmod.trans hmq
      have hms1_eq : t1.mem (args.matchS + 2 * t₀ + 1) = msF (2 * t₀ + 1) := by
        rw [show args.matchS + 2 * t₀ + 1 = args.matchS + (2 * t₀ + 1) by omega]
        exact hmod1.2 _ (sq_emit_disj hmso (by omega))
      have hmd1_eq : t1.mem (args.matchD + 2 * t₀ + 1) = mdF (2 * t₀ + 1) := by
        rw [show args.matchD + 2 * t₀ + 1 = args.matchD + (2 * t₀ + 1) by omega]
        exact hmod1.2 _ (sq_emit_disj hmdo (by omega))
      let lArgs : EmitLeftArgs :=
        ⟨args.outBuf, args.isShort, c1, qAF t₀, qBF t₀, mdF (2 * t₀ + 1), msF (2 * t₀ + 1)⟩
      obtain ⟨hvl, hml, hcl, hpre2, hcostl⟩ :=
        emitLeftIfLongProg_spec (w := w) lArgs (n := args.n) (len := 8 * args.q + 1)
          (by dsimp only [lArgs]; omega) (by rw [hmod1.1]; exact ho_fr)
          (by rw [hmod1.1]; exact his_fr) (hmd_le (2 * t₀ + 1) (by omega))
          (hwf.2 _) (hwf.2 _) (hwf.2 _) (hwf.2 _) hpre1
      let c2 := (Memory.spec 0).clientResult t1 (emitLeftIfLongProg lArgs)
      let t2 := (Memory.spec 0).clientState t1 (emitLeftIfLongProg lArgs)
      have hcl' : c2 ≤ c1 + 1 := hcl
      have hmod2 : ModifiesRange args.outBuf (8 * args.q + 1) s t2 := hmod1.trans hml
      have hpre2' : List.ofFn (fun i : Fin (4 * c2) ↦ t2.mem (args.outBuf + 1 + i.1)) =
          stage0BatchOut qAF qBF msF mdF isF (t₀ + 1) := by
        rw [hpre2]
        have his_eq : 0 < mdF (2 * t₀ + 1) →
            t1.mem (args.isShort + (mdF (2 * t₀ + 1) - 1)) = isF (mdF (2 * t₀ + 1) - 1) := by
          intro hpos
          have hlt : mdF (2 * t₀ + 1) ≤ args.n := hmd_le (2 * t₀ + 1) (by omega)
          exact hmod1.2 _ (sq_emit_disj hiso (by omega))
        have hcond_eq :
            (0 < mdF (2 * t₀ + 1) ∧ 0 < msF (2 * t₀ + 1) ∧
              t1.mem (args.isShort + (mdF (2 * t₀ + 1) - 1)) = 0) ↔
            (0 < mdF (2 * t₀ + 1) ∧ 0 < msF (2 * t₀ + 1) ∧ isF (mdF (2 * t₀ + 1) - 1) = 0) :=
          ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [his_eq h1] at h3⟩,
           fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rwa [his_eq h1]⟩⟩
        dsimp only [qArgs, lArgs]
        rw [if_congr hcond_eq rfl rfl]
        simp only [stage0BatchOut, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, stage0PairOut, List.append_assoc]
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitStage0Step (args, (t₀, cnt)))) := by
        unfold emitStage0Step; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [ha_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hb_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hms0_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hmd0_eq]
        refine validHistory_bind_step hvq ?_
        rw [clientState_width, clientResult_width]
        refine validHistory_read_bind (by rw [hmod1.1]; omega) ?_
        rw [hms1_eq]
        refine validHistory_read_bind (by rw [hmod1.1]; omega) ?_
        rw [hmd1_eq]
        exact validHistory_bind_step hvl (validHistory_pure w _ _)
      have hstep_st : (Memory.spec 0).clientState t (emitStage0Step (args, (t₀, cnt))) = t2 := by
        unfold emitStage0Step; dsimp only
        rw [clientState_bind_read, ha_eq, clientState_bind_read, hb_eq,
          clientState_bind_read, hms0_eq, clientState_bind_read, hmd0_eq,
          StateTransitionSpec.clientState_bind]
        change (Memory.spec 0).clientState t1 _ = t2
        rw [clientState_bind_read, hms1_eq, clientState_bind_read, hmd1_eq,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hstep_res : (Memory.spec 0).clientResult t (emitStage0Step (args, (t₀, cnt))) =
          (t₀ + 1, c2) := by
        unfold emitStage0Step; dsimp only
        rw [clientResult_bind_read, ha_eq, clientResult_bind_read, hb_eq,
          clientResult_bind_read, hms0_eq, clientResult_bind_read, hmd0_eq,
          StateTransitionSpec.clientResult_bind]
        change (Memory.spec 0).clientResult t1 _ = (t₀ + 1, c2)
        rw [clientResult_bind_read, hms1_eq, clientResult_bind_read, hmd1_eq,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      obtain ⟨hv2, hm2, hc2, hpre_end, hcost2⟩ :=
        ih (t₀ + 1) c2 t2 (by omega) (by omega) hmod2 hpre2'
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by
            rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
        by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hc2,
        by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
           exact hpre_end, ?_⟩
      rw [show iterate emitStage0Step args (k + 1) (t₀, cnt) =
          (emitStage0Step (args, (t₀, cnt))).bind (iterate emitStage0Step args k) from rfl,
        memoryCost_bind, hstep_res, hstep_st]
      have hcw : memoryCost (emitStage0Step (args, (t₀, cnt))) t ≤ 17 := by
        unfold emitStage0Step; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ha_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hb_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hms0_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hmd0_eq,
          memoryCost_bind']
        change 1 + (1 + (1 + (1 + (memoryCost (emitQuadIfPosProg qArgs) t + _)))) ≤ 17
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hms1_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hmd1_eq,
          memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hcq_c : memoryCost (emitQuadIfPosProg qArgs) t ≤ 4 := hcostq
        have hcl_c : memoryCost (emitLeftIfLongProg lArgs) t1 ≤ 5 := hcostl
        change 1 + (1 + (1 + (1 + (memoryCost (emitQuadIfPosProg qArgs) t +
          (1 + (1 + memoryCost (emitLeftIfLongProg lArgs) t1)))))) ≤ 17
        omega
      omega
  obtain ⟨hv_l, hmod_l, hcnt_l, hpre_l, hc_l⟩ :=
    hloop args.q 0 0 s (by omega) le_rfl (ModifiesRange.refl _ _ _) (by simp [stage0BatchOut])
  let st := (Memory.spec 0).clientResult s (iterate emitStage0Step args args.q (0, 0))
  let s1 := (Memory.spec 0).clientState s (iterate emitStage0Step args args.q (0, 0))
  have hst_all : (Memory.spec 0).clientState s (emitStage0Prog args) =
      ⟨Function.update s1.mem args.outBuf (4 * st.2), s1.frontier⟩ := by
    unfold emitStage0Prog; rw [StateTransitionSpec.clientState_bind, clientState_write]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold emitStage0Prog
    refine validHistory_bind_step hv_l ?_
    rw [clientState_width, clientResult_width]
    exact validHistory_write_single (by rw [hmod_l.1]; omega) (h8q.of_le (by omega))
  · rw [hst_all]
    exact hmod_l.trans (ModifiesRange.write (by omega) (by omega))
  · rw [hst_all, ← hpre_l]
    unfold outputList
    dsimp only
    rw [Function.update_self]
    apply List.ext_getElem
      (by simp only [List.length_map, List.length_range, List.length_ofFn]; rfl)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Function.update_of_ne (by omega : args.outBuf + 1 + i ≠ args.outBuf)]
    rfl
  · unfold emitStage0Prog
    rw [memoryCost_bind', memoryCost_write]
    omega

theorem emitStage0Prog_realizesBounded :
    RealizesBounded .exact emitStage0Prog WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 4 ∧
        Fits w (args.qA + args.q) ∧
        Fits w (args.qB + args.q) ∧
        Fits w (args.matchS + 2 * args.q) ∧
        Fits w (args.matchD + 2 * args.q) ∧
        Fits w (args.isShort + args.n) ∧
        Fits w (args.outBuf + (8 * args.q + 1)) ∧
        EmitStage0Valid args s)
      (fun _ _ ↦ 0) := by
  have hq := emitQuadIfPosProg_realizesBounded
  have hl := emitLeftIfLongProg_realizesBounded
  unfold emitStage0Prog
  realize
  · obtain ⟨h4, hqaF, hqbF, hmsF, hmdF, hisF, hoF, hev⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, hmdo, _, hmd_le⟩ := hev
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st t ↦ st.1 + k = d.q ∧ st.2 ≤ 2 * st.1 ∧
        ModifiesRange d.outBuf (8 * d.q + 1) s t)
      (fun k st t ⟨hik, hcnt, hmod⟩ ↦ ?_)
      ⟨by omega, le_rfl, ModifiesRange.refl _ _ _⟩
    have hi : st.1 < d.q := by omega
    have hq_b := emitQuadIfPosProg_bounds (len := 8 * d.q + 1)
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩ t (by dsimp only; omega)
    have hq_b1 : (Memory.spec 0).clientResult t (emitQuadIfPosProg
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩) ≤ st.2 + 1 := hq_b.1
    let c1 := (Memory.spec 0).clientResult t (emitQuadIfPosProg
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩)
    let t1 := (Memory.spec 0).clientState t (emitQuadIfPosProg
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩)
    have hmod1 : ModifiesRange d.outBuf (8 * d.q + 1) s t1 := hmod.trans hq_b.2
    have hmd1_le : ((Memory.spec 0).clientState t (emitQuadIfPosProg
        ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
         t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩)).mem
        (d.matchD + 2 * st.1 + 1) ≤ d.n := by
      rw [show d.matchD + 2 * st.1 + 1 = d.matchD + (2 * st.1 + 1) by omega,
        hmod1.2 _ (sq_emit_disj hmdo (by omega))]
      exact hmd_le (2 * st.1 + 1) (by omega)
    have hl_b := emitLeftIfLongProg_bounds (len := 8 * d.q + 1)
      ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t1.mem (d.matchD + 2 * st.1 + 1), t1.mem (d.matchS + 2 * st.1 + 1)⟩ t1
      (by dsimp only; omega)
    have hl_b1 : (Memory.spec 0).clientResult t1 (emitLeftIfLongProg
      ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t1.mem (d.matchD + 2 * st.1 + 1), t1.mem (d.matchS + 2 * st.1 + 1)⟩) ≤ c1 + 1 := hl_b.1
    dsimp only [emitStage0Step]
    refine ⟨?_, ?_, ?_, ?_⟩
    · repeat (first | constructor | exact h4 | exact hqaF.of_le (by omega) |
        exact hqbF.of_le (by omega) | exact hmsF.of_le (by omega) |
        exact hmdF.of_le (by omega) | exact hisF.of_le (by omega) | exact hoF.of_le (by omega))
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        clientResult_bind_read, clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
      dsimp only; omega
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        clientResult_bind_read, clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
      dsimp only
      change (Memory.spec 0).clientResult t1 (emitLeftIfLongProg
        ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
         t1.mem (d.matchD + 2 * st.1 + 1), t1.mem (d.matchS + 2 * st.1 + 1)⟩) ≤ 2 * (st.1 + 1)
      omega
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, StateTransitionSpec.clientState_bind,
        clientState_bind_read, clientState_bind_read, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]
      exact hmod1.trans hl_b.2
  · obtain ⟨_, _, _, _, _, _, hoF, _⟩ := h
    have hcnt_b : ((Memory.spec 0).clientResult s
        (iterate emitStage0Step d d.q (0, 0))).2 ≤ 2 * d.q := by
      have hst : ∀ k t₀ cnt t, t₀ + k = d.q → cnt ≤ 2 * t₀ →
          ((Memory.spec 0).clientResult t (iterate emitStage0Step d k (t₀, cnt))).2 ≤ 2 * d.q := by
        intro k; induction k with
        | zero =>
          intro t₀ cnt t htk hc
          simp [iterate, StateTransitionSpec.clientResult_pure]; omega
        | succ k ih =>
          intro t₀ cnt t htk hc
          rw [clientResult_iterate_succ]
          have hq_b := emitQuadIfPosProg_bounds (len := 8 * d.q + 1)
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩ t (by dsimp only; omega)
          have hq_b1 : (Memory.spec 0).clientResult t (emitQuadIfPosProg
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩) ≤ cnt + 1 := hq_b.1
          let c1 := (Memory.spec 0).clientResult t (emitQuadIfPosProg
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩)
          let t1 := (Memory.spec 0).clientState t (emitQuadIfPosProg
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩)
          have hl_b := emitLeftIfLongProg_bounds (len := 8 * d.q + 1)
            ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t1.mem (d.matchD + 2 * t₀ + 1), t1.mem (d.matchS + 2 * t₀ + 1)⟩ t1
            (by dsimp only; omega)
          have hl_b1 : (Memory.spec 0).clientResult t1 (emitLeftIfLongProg
            ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t1.mem (d.matchD + 2 * t₀ + 1), t1.mem (d.matchS + 2 * t₀ + 1)⟩) ≤ c1 + 1 := hl_b.1
          have hres : (Memory.spec 0).clientResult t (emitStage0Step (d, (t₀, cnt))) =
              (t₀ + 1, (Memory.spec 0).clientResult t1 (emitLeftIfLongProg
                ⟨d.outBuf, d.isShort, c1, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
                 t1.mem (d.matchD + 2 * t₀ + 1), t1.mem (d.matchS + 2 * t₀ + 1)⟩)) := by
            unfold emitStage0Step; dsimp only
            rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, StateTransitionSpec.clientResult_bind]
            change (Memory.spec 0).clientResult t1 _ = _
            rw [clientResult_bind_read, clientResult_bind_read,
              StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
          rw [hres]
          exact ih (t₀ + 1) _ _ (by omega) (by omega)
      exact hst d.q 0 0 s (by omega) le_rfl
    exact hoF.of_le (by omega)
  · exact h.1

/-! ### Stage 1 Output Emission (`emitStage1Prog`) -/

/-- Arguments for `emitStage1Prog`. -/
structure EmitStage1Args where
  /-- Left horizontal-pair endpoint index buffer. -/ qA : ℕ
  /-- Right horizontal-pair endpoint index buffer. -/ qB : ℕ
  /-- Sum-diagonal match results buffer (`2 * q`). -/ matchS : ℕ
  /-- Difference-diagonal match results buffer (`2 * q`). -/ matchD : ℕ
  /-- Batch output buffer base address. -/ outBuf : ℕ
  /-- Number of candidate pairs `q`. -/ q : ℕ

/-- Word-encoding equivalence for `EmitStage1Args`. -/
@[expose] def EmitStage1Args.equiv :
    EmitStage1Args ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.qA, a.qB), a.matchS), a.matchD), a.outBuf), a.q)
  invFun := fun (((((a, b), ms), md), o), q) ↦ ⟨a, b, ms, md, o, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding EmitStage1Args := .ofEquiv EmitStage1Args.equiv

private def emitStage1Step (env : EmitStage1Args × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let t := env.2.1
  let cnt := env.2.2
  let bl ← Memory.read (env.1.qA + t)
  let br ← Memory.read (env.1.qB + t)
  let ms0 ← Memory.read (env.1.matchS + 2 * t)
  let md0 ← Memory.read (env.1.matchD + 2 * t)
  let cnt1 ← emitQuadIfPosProg ⟨env.1.outBuf, cnt, bl, br, ms0, md0⟩
  pure (t + 1, cnt1)

/-- Emit verified upward squares from Stage 1 long-column horizontal pairs into `outBuf`. -/
def emitStage1Prog (args : EmitStage1Args) : Memory.Prog Unit := do
  let st ← iterate emitStage1Step args args.q (0, 0)
  Memory.write args.outBuf (4 * st.2)

/-- Pure mathematical 4-word output tuple emitted for pair index `t` in Stage 1. -/
@[expose] def stage1PairOut (qA qB matchS matchD : ℕ → ℕ) (t : ℕ) : List ℕ :=
  if 0 < matchS (2 * t) ∧ 0 < matchD (2 * t) then
    [qA t, qB t, matchS (2 * t) - 1, matchD (2 * t) - 1]
  else []

theorem stage1PairOut_eq (qA qB matchS matchD : ℕ → ℕ) (t : ℕ) :
    stage1PairOut qA qB matchS matchD t =
      if 0 < matchS (2 * t) ∧ 0 < matchD (2 * t) then
        [qA t, qB t, matchS (2 * t) - 1, matchD (2 * t) - 1]
      else [] := rfl

/-- Pure mathematical output batch emitted by `emitStage1Prog`. -/
@[expose] def stage1BatchOut (qA qB matchS matchD : ℕ → ℕ) (q : ℕ) : List ℕ :=
  (List.range q).flatMap (stage1PairOut qA qB matchS matchD)

theorem stage1BatchOut_eq_flatMap (qA qB matchS matchD : ℕ → ℕ) (q : ℕ) :
    stage1BatchOut qA qB matchS matchD q =
      (List.range q).flatMap (stage1PairOut qA qB matchS matchD) := rfl

/-- Layout preconditions for `emitStage1Prog`. -/
@[expose] def EmitStage1Valid (args : EmitStage1Args) (s : Memory.State) : Prop :=
  args.qA + args.q ≤ s.frontier ∧
  args.qB + args.q ≤ s.frontier ∧
  args.matchS + 2 * args.q ≤ s.frontier ∧
  args.matchD + 2 * args.q ≤ s.frontier ∧
  args.outBuf + (4 * args.q + 1) ≤ s.frontier ∧
  (args.qA + args.q ≤ args.outBuf ∨ args.outBuf + (4 * args.q + 1) ≤ args.qA) ∧
  (args.qB + args.q ≤ args.outBuf ∨ args.outBuf + (4 * args.q + 1) ≤ args.qB) ∧
  (args.matchS + 2 * args.q ≤ args.outBuf ∨ args.outBuf + (4 * args.q + 1) ≤ args.matchS) ∧
  (args.matchD + 2 * args.q ≤ args.outBuf ∨ args.outBuf + (4 * args.q + 1) ≤ args.matchD)

theorem emitStage1Prog_spec {w : ℕ} (args : EmitStage1Args) {s : Memory.State}
    (hv : EmitStage1Valid args s) (hwf : Memory.WellFormed w s) (h4q : Fits w (4 * args.q)) :
    let qAF := fun i ↦ s.mem (args.qA + i)
    let qBF := fun i ↦ s.mem (args.qB + i)
    let msF := fun i ↦ s.mem (args.matchS + i)
    let mdF := fun i ↦ s.mem (args.matchD + i)
    let s' := (Memory.spec 0).clientState s (emitStage1Prog args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emitStage1Prog args)) ∧
    ModifiesRange args.outBuf (4 * args.q + 1) s s' ∧
    outputList s'.mem args.outBuf = stage1BatchOut qAF qBF msF mdF args.q ∧
    memoryCost (emitStage1Prog args) s ≤ 8 * args.q + 1 := by
  intro qAF qBF msF mdF
  obtain ⟨hqa_fr, hqb_fr, hms_fr, hmd_fr, ho_fr, hqao, hqbo, hmso, hmdo⟩ := hv
  have hloop : ∀ k t₀ cnt t, t₀ + k = args.q → cnt ≤ t₀ →
      ModifiesRange args.outBuf (4 * args.q + 1) s t →
      List.ofFn (fun i : Fin (4 * cnt) ↦ t.mem (args.outBuf + 1 + i.1)) =
        stage1BatchOut qAF qBF msF mdF t₀ →
      let res := (Memory.spec 0).clientResult t (iterate emitStage1Step args k (t₀, cnt))
      let t' := (Memory.spec 0).clientState t (iterate emitStage1Step args k (t₀, cnt))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate emitStage1Step args k (t₀, cnt))) ∧
      ModifiesRange args.outBuf (4 * args.q + 1) s t' ∧
      res.2 ≤ args.q ∧
      List.ofFn (fun i : Fin (4 * res.2) ↦ t'.mem (args.outBuf + 1 + i.1)) =
        stage1BatchOut qAF qBF msF mdF args.q ∧
      memoryCost (iterate emitStage1Step args k (t₀, cnt)) t ≤ 8 * k := by
    intro k
    induction k with
    | zero =>
      intro t₀ cnt t htk hc hmod hpre
      have htq : t₀ = args.q := by omega
      subst htq
      exact ⟨validHistory_pure w t _, hmod, hc, hpre, by simp [iterate]⟩
    | succ k ih =>
      intro t₀ cnt t htk hc hmod hpre
      have ht₀ : t₀ < args.q := by omega
      have ha_eq : t.mem (args.qA + t₀) = qAF t₀ := hmod.2 _ (sq_emit_disj hqao ht₀)
      have hb_eq : t.mem (args.qB + t₀) = qBF t₀ := hmod.2 _ (sq_emit_disj hqbo ht₀)
      have hms_eq : t.mem (args.matchS + 2 * t₀) = msF (2 * t₀) :=
        hmod.2 _ (sq_emit_disj hmso (by omega))
      have hmd_eq : t.mem (args.matchD + 2 * t₀) = mdF (2 * t₀) :=
        hmod.2 _ (sq_emit_disj hmdo (by omega))
      let qArgs : EmitQuadArgs := ⟨args.outBuf, cnt, qAF t₀, qBF t₀, msF (2 * t₀), mdF (2 * t₀)⟩
      obtain ⟨hvq, hmq, hcq, hpre1, hcostq⟩ :=
        emitQuadIfPosProg_spec (w := w) qArgs (len := 4 * args.q + 1) (by dsimp only [qArgs]; omega)
          (by rw [hmod.1]; exact ho_fr) (hwf.2 _) (hwf.2 _) (hwf.2 _) (hwf.2 _) hpre
      let c1 := (Memory.spec 0).clientResult t (emitQuadIfPosProg qArgs)
      let t1 := (Memory.spec 0).clientState t (emitQuadIfPosProg qArgs)
      have hcq' : c1 ≤ cnt + 1 := hcq
      have hpre1' : List.ofFn (fun i : Fin (4 * c1) ↦ t1.mem (args.outBuf + 1 + i.1)) =
          stage1BatchOut qAF qBF msF mdF (t₀ + 1) := by
        rw [hpre1]
        simp [stage1BatchOut, List.range_succ, List.flatMap_append, stage1PairOut, qArgs]
      have hstep_val : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitStage1Step (args, (t₀, cnt)))) := by
        unfold emitStage1Step; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [ha_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hb_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hms_eq]
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hmd_eq]
        exact validHistory_bind_step hvq (validHistory_pure w _ _)
      have hstep_st : (Memory.spec 0).clientState t (emitStage1Step (args, (t₀, cnt))) = t1 := by
        unfold emitStage1Step; dsimp only
        rw [clientState_bind_read, ha_eq, clientState_bind_read, hb_eq,
          clientState_bind_read, hms_eq, clientState_bind_read, hmd_eq,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hstep_res : (Memory.spec 0).clientResult t (emitStage1Step (args, (t₀, cnt))) =
          (t₀ + 1, c1) := by
        unfold emitStage1Step; dsimp only
        rw [clientResult_bind_read, ha_eq, clientResult_bind_read, hb_eq,
          clientResult_bind_read, hms_eq, clientResult_bind_read, hmd_eq,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      obtain ⟨hv2, hm2, hc2, hpre2, hcost2⟩ :=
        ih (t₀ + 1) c1 t1 (by omega) (by omega) (hmod.trans hmq) hpre1'
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hstep_val, by
            rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
        by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
        by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hc2,
        by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
           exact hpre2, ?_⟩
      rw [show iterate emitStage1Step args (k + 1) (t₀, cnt) =
          (emitStage1Step (args, (t₀, cnt))).bind (iterate emitStage1Step args k) from rfl,
        memoryCost_bind, hstep_res, hstep_st]
      have hcw : memoryCost (emitStage1Step (args, (t₀, cnt))) t ≤ 8 := by
        unfold emitStage1Step; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ha_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hb_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hms_eq,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hmd_eq,
          memoryCost_bind', memoryCost_pure, Nat.add_zero]
        change 1 + (1 + (1 + (1 + memoryCost (emitQuadIfPosProg qArgs) t))) ≤ 8
        omega
      omega
  obtain ⟨hv_l, hmod_l, hcnt_l, hpre_l, hc_l⟩ :=
    hloop args.q 0 0 s (by omega) le_rfl (ModifiesRange.refl _ _ _) (by simp [stage1BatchOut])
  let st := (Memory.spec 0).clientResult s (iterate emitStage1Step args args.q (0, 0))
  let s1 := (Memory.spec 0).clientState s (iterate emitStage1Step args args.q (0, 0))
  have hst_all : (Memory.spec 0).clientState s (emitStage1Prog args) =
      ⟨Function.update s1.mem args.outBuf (4 * st.2), s1.frontier⟩ := by
    unfold emitStage1Prog; rw [StateTransitionSpec.clientState_bind, clientState_write]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold emitStage1Prog
    refine validHistory_bind_step hv_l ?_
    rw [clientState_width, clientResult_width]
    exact validHistory_write_single (by rw [hmod_l.1]; omega) (h4q.of_le (by omega))
  · rw [hst_all]
    exact hmod_l.trans (ModifiesRange.write (by omega) (by omega))
  · rw [hst_all, ← hpre_l]
    unfold outputList
    dsimp only
    rw [Function.update_self]
    apply List.ext_getElem
      (by simp only [List.length_map, List.length_range, List.length_ofFn]; rfl)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Function.update_of_ne (by omega : args.outBuf + 1 + i ≠ args.outBuf)]
    rfl
  · unfold emitStage1Prog
    rw [memoryCost_bind', memoryCost_write]
    omega

theorem emitStage1Prog_realizesBounded :
    RealizesBounded .exact emitStage1Prog WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦
        Fits w 4 ∧
        Fits w (args.qA + args.q) ∧
        Fits w (args.qB + args.q) ∧
        Fits w (args.matchS + 2 * args.q) ∧
        Fits w (args.matchD + 2 * args.q) ∧
        Fits w (args.outBuf + (4 * args.q + 1)))
      (fun _ _ ↦ 0) := by
  have hq := emitQuadIfPosProg_realizesBounded
  unfold emitStage1Prog
  realize
  · obtain ⟨h4, hqaF, hqbF, hmsF, hmdF, hoF⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st _ ↦ st.1 + k = d.q ∧ st.2 ≤ st.1)
      (fun k st t ⟨hik, hc⟩ ↦ ?_)
      ⟨by omega, le_rfl⟩
    have hq_b := emitQuadIfPosProg_bounds (len := 4 * d.q + 1)
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩ t (by dsimp only; omega)
    have hq_b1 : (Memory.spec 0).clientResult t (emitQuadIfPosProg
      ⟨d.outBuf, st.2, t.mem (d.qA + st.1), t.mem (d.qB + st.1),
       t.mem (d.matchS + 2 * st.1), t.mem (d.matchD + 2 * st.1)⟩) ≤ st.2 + 1 := hq_b.1
    dsimp only [emitStage1Step]
    refine ⟨?_, ?_, ?_⟩
    · repeat (first | constructor | exact h4 | exact hqaF.of_le (by omega) |
        exact hqbF.of_le (by omega) | exact hmsF.of_le (by omega) |
        exact hmdF.of_le (by omega) | exact hoF.of_le (by omega))
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
      dsimp only; omega
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
      dsimp only; omega
  · obtain ⟨_, _, _, _, _, hoF⟩ := h
    have hcnt_b : ((Memory.spec 0).clientResult s
        (iterate emitStage1Step d d.q (0, 0))).2 ≤ d.q := by
      have hst : ∀ k t₀ cnt t, t₀ + k = d.q → cnt ≤ t₀ →
          ((Memory.spec 0).clientResult t (iterate emitStage1Step d k (t₀, cnt))).2 ≤ d.q := by
        intro k; induction k with
        | zero =>
          intro t₀ cnt t htk hc
          simp [iterate, StateTransitionSpec.clientResult_pure]; omega
        | succ k ih =>
          intro t₀ cnt t htk hc
          rw [clientResult_iterate_succ]
          have hq_b := emitQuadIfPosProg_bounds (len := 4 * d.q + 1)
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩ t (by dsimp only; omega)
          have hq_b1 : (Memory.spec 0).clientResult t (emitQuadIfPosProg
            ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
             t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩) ≤ cnt + 1 := hq_b.1
          have hres : (Memory.spec 0).clientResult t (emitStage1Step (d, (t₀, cnt))) =
              (t₀ + 1, (Memory.spec 0).clientResult t (emitQuadIfPosProg
                ⟨d.outBuf, cnt, t.mem (d.qA + t₀), t.mem (d.qB + t₀),
                 t.mem (d.matchS + 2 * t₀), t.mem (d.matchD + 2 * t₀)⟩)) := by
            unfold emitStage1Step; dsimp only
            rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_pure]
          rw [hres]
          exact ih (t₀ + 1) _ _ (by omega) (by omega)
      exact hst d.q 0 0 s (by omega) le_rfl
    exact hoF.of_le (by omega)
  · exact h.1

end Papers.arxiv_2112_14980
