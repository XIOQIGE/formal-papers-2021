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

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternPrecomp
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Batch Candidate Filtering and Tuple Emission

This module implements and certifies `emitPatBatchProg` for the `d ≥ 2` nested-flat enumerator
(Theorem 3.2, `main.tex:294–296`): filters the `q` matched candidate tuples in `patMatch 0 .. s - 1`
by checking that every pattern point matched and `p₁` is not heavy at any stage `m > stage`, then
writes the surviving `s`-tuples into the batch output buffer `patOut b d e n`.

## Main definitions

* `checkAllMatchedProg`, `checkNoHigherHeavyProg`, `copyMatchedTupleProg`, `emitPatBatchProg`.
* `EmitPatBatchPre`, `patEmitPasses`, `emittedPatTuples`.

## Main results

* `emitPatBatchProg_spec`, `emitPatBatchProg_realizesBounded`.
* `chunkList_ofFn`: chunking identity for `List.ofFn`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Batch Candidate Filter & Tuple Emission (`emitPatBatchProg`) -/

/-- Arguments for `checkAllMatchedProg`. -/
structure PatEmitIdxArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Candidate pair index `t < q`. -/ t : ℕ

/-- Word-encoding equivalence for `PatEmitIdxArgs`. -/
@[expose] def PatEmitIdxArgs.equiv : PatEmitIdxArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.b, a.n), a.t)
  invFun := fun ((b, n), t) ↦ ⟨b, n, t⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatEmitIdxArgs := .ofEquiv PatEmitIdxArgs.equiv

private def checkAllMatchedStep (d e : ℕ) (env : PatEmitIdxArgs × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read 0
  let a := env.1
  let m := env.2.1
  let ok := env.2.2
  let v ← Memory.read (patMatch a.b d e a.n m + a.t)
  if v = 0 then pure (m + 1, 0) else pure (m + 1, ok)

/-- Returns `1` iff every pattern-point match slot `0 .. patCardOf d e - 1` at pair `t` is
nonzero, leaving memory unchanged. -/
def checkAllMatchedProg (d e : ℕ) (args : PatEmitIdxArgs) : Memory.Prog ℕ := do
  let res ← iterate (checkAllMatchedStep d e) args (patCardOf d e) (0, 1)
  pure res.2

theorem checkAllMatchedProg_spec {w d e : ℕ} (args : PatEmitIdxArgs) {s : Memory.State}
    (ht : args.t < args.n) (hfr0 : 0 < s.frontier) (hfr : args.b + patAllocSz d e args.n ≤
      s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkAllMatchedProg d e args)) ∧
    (Memory.spec 0).clientState s (checkAllMatchedProg d e args) = s ∧
    (Memory.spec 0).clientResult s (checkAllMatchedProg d e args) =
      (if ∀ m < patCardOf d e, s.mem (patMatch args.b d e args.n m + args.t) ≠ 0 then 1 else 0) ∧
    memoryCost (checkAllMatchedProg d e args) s ≤ 2 * patCardOf d e := by
  have hloop : ∀ k m₀ ok, m₀ + k = patCardOf d e → (ok = 0 ∨ ok = 1) →
      (ok = 1 ↔ ∀ m < m₀, s.mem (patMatch args.b d e args.n m + args.t) ≠ 0) →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate (checkAllMatchedStep d e) args k (m₀, ok))) ∧
      (Memory.spec 0).clientState s (iterate (checkAllMatchedStep d e) args k (m₀, ok)) = s ∧
      ((Memory.spec 0).clientResult s (iterate (checkAllMatchedStep d e) args k (m₀, ok))).2 =
        (if ∀ m < patCardOf d e, s.mem (patMatch args.b d e args.n m + args.t) ≠ 0 then 1 else 0) ∧
      memoryCost (iterate (checkAllMatchedStep d e) args k (m₀, ok)) s ≤ 2 * k := by
    intro k; induction k with
    | zero =>
      intro m₀ ok hm hok01 hok_iff
      have hm_eq : m₀ = patCardOf d e := by omega
      subst hm_eq
      refine ⟨validHistory_pure w s _, rfl, ?_, by simp [iterate]⟩
      dsimp only [iterate, StateTransitionSpec.clientResult_pure]
      split_ifs with hall
      · exact hok_iff.mpr hall
      · rcases hok01 with rfl | rfl
        · rfl
        · exact (hall (hok_iff.mp rfl)).elim
    | succ k ih =>
      intro m₀ ok hm hok01 hok_iff
      have hm_end := patMatch_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
        (m := m₀) (by omega)
      let ok' := if s.mem (patMatch args.b d e args.n m₀ + args.t) = 0 then 0 else ok
      have hok'_iff : ok' = 1 ↔
        ∀ m < m₀ + 1, s.mem (patMatch args.b d e args.n m + args.t) ≠ 0 := by
        dsimp only [ok']; split_ifs with hv
        · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd hv (h m₀ (by omega))⟩
        · rw [hok_iff]
          constructor
          · intro h m hm1
            rcases eq_or_lt_of_le (show m ≤ m₀ by omega) with rfl | hlt
            · exact hv
            · exact h m hlt
          · intro h m hm1; exact h m (by omega)
      have hv1 : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (checkAllMatchedStep d e (args, (m₀, ok)))) := by
        unfold checkAllMatchedStep; dsimp only
        refine validHistory_read_bind hfr0 (validHistory_read_bind (by omega) ?_)
        split_ifs <;> exact validHistory_pure w _ _
      have hst1 : (Memory.spec 0).clientState s (checkAllMatchedStep d e (args, (m₀, ok))) = s := by
        unfold checkAllMatchedStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rfl
      have hres1 : (Memory.spec 0).clientResult s (checkAllMatchedStep d e (args, (m₀, ok))) =
          (m₀ + 1, ok') := by
        unfold checkAllMatchedStep; dsimp only [ok']
        rw [clientResult_bind_read, clientResult_bind_read]; split_ifs <;> rfl
      have hc1 : memoryCost (checkAllMatchedStep d e (args, (m₀, ok))) s = 2 := by
        unfold checkAllMatchedStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        have : memoryCost (if s.mem (patMatch args.b d e args.n m₀ + args.t) = 0
          then pure (m₀ + 1, 0) else pure (m₀ + 1, ok)) s = 0 := by split_ifs <;> rfl
        rw [this]
      obtain ⟨hv2, hst2, hres2, hc2⟩ := ih (m₀ + 1) ok' (by omega)
        (by dsimp only [ok']; split_ifs <;> [exact Or.inl rfl; exact hok01]) hok'_iff
      refine ⟨(validHistory_bind w _ _ s).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hst2,
        by rw [clientResult_iterate_succ, hres1, hst1]; exact hres2, ?_⟩
      rw [show iterate (checkAllMatchedStep d e) args (k + 1) (m₀, ok) =
          (checkAllMatchedStep d e (args, (m₀, ok))).bind
            (iterate (checkAllMatchedStep d e) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hst, hres, hc⟩ := hloop (patCardOf d e) 0 1 (by omega) (Or.inr rfl)
    (by simp)
  unfold checkAllMatchedProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, hst]; rfl,
    by rw [StateTransitionSpec.clientResult_bind, hst, StateTransitionSpec.clientResult_pure]
       exact hres,
    by rw [memoryCost_bind', hst, memoryCost_pure, Nat.add_zero]; exact hc⟩

/-- Named precondition for `checkAllMatchedProg_realizesBounded`. -/
@[expose] def CheckAllMatchedPre (d e w : ℕ) (args : PatEmitIdxArgs) (_ : Memory.State) : Prop :=
  args.t < args.n ∧ Fits w (args.b + patAllocSz d e args.n)

theorem checkAllMatchedProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (checkAllMatchedProg dim e) WordEncoding.encode WordEncoding.encode
      (CheckAllMatchedPre dim e) (fun _ _ ↦ 0) := by
  unfold checkAllMatchedProg
  realize
  all_goals first
    | exact h.2.of_le (by simp only [patAllocSz_size]; omega)
    | (obtain ⟨ht, hfit⟩ := h
       refine iterationSafe_of_stepInv _ _ w _
         (fun k st _ ↦ st.1 + k = patCardOf dim e)
         (fun k st _ hmk ↦ ?_) (by omega)
       have hm_end := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n)
         (m := st.1) (by omega)
       have h2d := two_mul_le_patNumFuncs dim e
       dsimp only [checkAllMatchedStep]
       refine ⟨?_, ?_⟩
       · repeat' apply And.intro
         all_goals first
           | exact hfit.of_le (by simp only [patMatch_addr, patAllocSz_size] at *; omega)
           | (split_ifs <;> exact hfit.of_le (by simp only [patAllocSz_size]; omega))
       · rw [clientResult_bind_read, clientResult_bind_read]
         split_ifs <;> rw [StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega)

/-- Arguments for `checkNoHigherHeavyProg`. -/
structure PatHigherHeavyArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Current stage `k ∈ [1, d]`. -/ stage : ℕ
  /-- Candidate point index `p₁ < n`. -/ p1 : ℕ

/-- Word-encoding equivalence for `PatHigherHeavyArgs`. -/
@[expose] def PatHigherHeavyArgs.equiv : PatHigherHeavyArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.b, a.n), a.stage), a.p1)
  invFun := fun (((b, n), st), p1) ↦ ⟨b, n, st, p1⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatHigherHeavyArgs := .ofEquiv PatHigherHeavyArgs.equiv

private def checkNoHigherHeavyStep (d e : ℕ) (env : PatHigherHeavyArgs × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read 0
  let a := env.1
  let k0 := env.2.1
  let ok := env.2.2
  let h ← Memory.read (patIsHeavy a.b d e a.n k0 + a.p1)
  if h = 0 then pure (k0 + 1, ok) else pure (k0 + 1, 0)

/-- Returns `1` iff `patIsHeavy b d e n k0 [p1] = 0` for every `k0 ∈ [stage, d)`. -/
def checkNoHigherHeavyProg (d e : ℕ) (args : PatHigherHeavyArgs) : Memory.Prog ℕ := do
  let res ← iterate (checkNoHigherHeavyStep d e) args (d - args.stage) (args.stage, 1)
  pure res.2

theorem checkNoHigherHeavyProg_spec {w d e : ℕ} (args : PatHigherHeavyArgs) {s : Memory.State}
    (hstd : args.stage ≤ d) (hp1 : args.p1 < args.n) (hfr0 : 0 < s.frontier)
    (hfr : args.b + patAllocSz d e args.n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (checkNoHigherHeavyProg d e args)) ∧
    (Memory.spec 0).clientState s (checkNoHigherHeavyProg d e args) = s ∧
    (Memory.spec 0).clientResult s (checkNoHigherHeavyProg d e args) =
      (if ∀ k0, args.stage ≤ k0 → k0 < d →
          s.mem (patIsHeavy args.b d e args.n k0 + args.p1) = 0 then 1 else 0) ∧
    memoryCost (checkNoHigherHeavyProg d e args) s ≤ 2 * (d - args.stage) := by
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hloop : ∀ k k0 ok, args.stage ≤ k0 → k0 + k = d → (ok = 0 ∨ ok = 1) →
      (ok = 1 ↔ ∀ j, args.stage ≤ j → j < k0 →
        s.mem (patIsHeavy args.b d e args.n j + args.p1) = 0) →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate (checkNoHigherHeavyStep d e) args k (k0, ok))) ∧
      (Memory.spec 0).clientState s (iterate (checkNoHigherHeavyStep d e) args k (k0, ok)) = s ∧
      ((Memory.spec 0).clientResult s (iterate (checkNoHigherHeavyStep d e) args k (k0, ok))).2 =
        (if ∀ j, args.stage ≤ j → j < d →
            s.mem (patIsHeavy args.b d e args.n j + args.p1) = 0 then 1 else 0) ∧
      memoryCost (iterate (checkNoHigherHeavyStep d e) args k (k0, ok)) s ≤ 2 * k := by
    intro k; induction k with
    | zero =>
      intro k0 ok _ hk hok01 hok_iff
      have hkd : k0 = d := by omega
      subst hkd
      refine ⟨validHistory_pure w s _, rfl, ?_, by simp [iterate]⟩
      dsimp only [iterate, StateTransitionSpec.clientResult_pure]
      split_ifs with hall
      · exact hok_iff.mpr hall
      · rcases hok01 with rfl | rfl
        · rfl
        · exact (hall (hok_iff.mp rfl)).elim
    | succ k ih =>
      intro k0 ok hsk0 hk hok01 hok_iff
      have hih_end : patIsHeavy args.b d e args.n k0 + args.n ≤ args.b + patAllocSz d e args.n := by
        have hmul : (k0 + 1) * args.n ≤ d * args.n := Nat.mul_le_mul_right args.n (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        simp only [patIsHeavy_addr, patAllocSz_size]; omega
      let ok' := if s.mem (patIsHeavy args.b d e args.n k0 + args.p1) = 0 then ok else 0
      have hok'_iff : ok' = 1 ↔ ∀ j, args.stage ≤ j → j < k0 + 1 →
          s.mem (patIsHeavy args.b d e args.n j + args.p1) = 0 := by
        dsimp only [ok']; split_ifs with hz
        · rw [hok_iff]
          constructor
          · intro h j hj1 hj2
            rcases eq_or_lt_of_le (show j ≤ k0 by omega) with rfl | hlt
            · exact hz
            · exact h j hj1 hlt
          · intro h j hj1 hj2; exact h j hj1 (by omega)
        · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd (h k0 hsk0 (by omega)) hz⟩
      have hv1 : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (checkNoHigherHeavyStep d e (args, (k0, ok)))) := by
        unfold checkNoHigherHeavyStep; dsimp only
        refine validHistory_read_bind hfr0 (validHistory_read_bind (by omega) ?_)
        split_ifs <;> exact validHistory_pure w _ _
      have hst1 : (Memory.spec 0).clientState s (checkNoHigherHeavyStep d e (args, (k0, ok))) =
        s := by
        unfold checkNoHigherHeavyStep; dsimp only
        rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rfl
      have hres1 : (Memory.spec 0).clientResult s (checkNoHigherHeavyStep d e (args, (k0, ok))) =
          (k0 + 1, ok') := by
        unfold checkNoHigherHeavyStep; dsimp only [ok']
        rw [clientResult_bind_read, clientResult_bind_read]; split_ifs <;> rfl
      have hc1 : memoryCost (checkNoHigherHeavyStep d e (args, (k0, ok))) s = 2 := by
        unfold checkNoHigherHeavyStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        have : memoryCost (if s.mem (patIsHeavy args.b d e args.n k0 + args.p1) = 0
          then pure (k0 + 1, ok) else pure (k0 + 1, 0)) s = 0 := by split_ifs <;> rfl
        rw [this]
      obtain ⟨hv2, hst2, hres2, hc2⟩ := ih (k0 + 1) ok' (by omega) (by omega)
        (by dsimp only [ok']; split_ifs <;> [exact hok01; exact Or.inl rfl]) hok'_iff
      refine ⟨(validHistory_bind w _ _ s).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hst2,
        by rw [clientResult_iterate_succ, hres1, hst1]; exact hres2, ?_⟩
      rw [show iterate (checkNoHigherHeavyStep d e) args (k + 1) (k0, ok) =
          (checkNoHigherHeavyStep d e (args, (k0, ok))).bind
            (iterate (checkNoHigherHeavyStep d e) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hst, hres, hc⟩ := hloop (d - args.stage) args.stage 1 le_rfl (by omega) (Or.inr rfl)
    ⟨fun _ _ h1 h2 ↦ by omega, fun _ ↦ rfl⟩
  unfold checkNoHigherHeavyProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, hst]; rfl,
    by rw [StateTransitionSpec.clientResult_bind, hst, StateTransitionSpec.clientResult_pure]
       exact hres,
    by rw [memoryCost_bind', hst, memoryCost_pure, Nat.add_zero]; exact hc⟩

/-- Named precondition for `checkNoHigherHeavyProg_realizesBounded`. -/
@[expose] def CheckNoHigherHeavyPre (d e w : ℕ) (args : PatHigherHeavyArgs) (_ : Memory.State) :
    Prop :=
  args.stage ≤ d ∧ args.p1 < args.n ∧ Fits w (args.b + patAllocSz d e args.n)

theorem checkNoHigherHeavyProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (checkNoHigherHeavyProg dim e) WordEncoding.encode WordEncoding.encode
      (CheckNoHigherHeavyPre dim e) (fun _ _ ↦ 0) := by
  unfold checkNoHigherHeavyProg
  realize
  all_goals first
    | exact h.1
    | (have h2d := two_mul_le_patNumFuncs dim e
       exact h.2.2.of_le (by simp only [patAllocSz_size]; omega))
    | (obtain ⟨hstd, hp1, hfit⟩ := h
       have h2d := two_mul_le_patNumFuncs dim e
       refine iterationSafe_of_stepInv _ _ w _
         (fun k st _ ↦ st.1 + k = dim)
         (fun k st _ hk ↦ ?_) (by omega)
       have hih_end : patIsHeavy d.b dim e d.n st.1 + d.n ≤ d.b + patAllocSz dim e d.n := by
         have hmul : (st.1 + 1) * d.n ≤ dim * d.n := Nat.mul_le_mul_right d.n (by omega)
         rw [Nat.add_mul, one_mul] at hmul
         simp only [patIsHeavy_addr, patAllocSz_size]; omega
       dsimp only [checkNoHigherHeavyStep]
       refine ⟨?_, ?_⟩
       · repeat' apply And.intro
         all_goals first
           | exact hfit.of_le (by simp only [patIsHeavy_addr, patAllocSz_size] at *; omega)
           | (split_ifs <;> exact hfit.of_le (by simp only [patAllocSz_size]; omega))
       · rw [clientResult_bind_read, clientResult_bind_read]
         split_ifs <;> rw [StateTransitionSpec.clientResult_pure] <;> dsimp only <;> omega)

/-- Arguments for `copyMatchedTupleProg`. -/
structure PatCopyTupleArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Candidate pair index `t < q`. -/ t : ℕ
  /-- Number of tuples already emitted. -/ outCnt : ℕ

/-- Word-encoding equivalence for `PatCopyTupleArgs`. -/
@[expose] def PatCopyTupleArgs.equiv : PatCopyTupleArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.b, a.n), a.t), a.outCnt)
  invFun := fun (((b, n), t), oc) ↦ ⟨b, n, t, oc⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatCopyTupleArgs := .ofEquiv PatCopyTupleArgs.equiv

private def copyMatchedTupleStep (d e : ℕ) (env : PatCopyTupleArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let a := env.1
  let m := env.2
  let v ← Memory.read (patMatch a.b d e a.n m + a.t)
  Memory.write (patOut a.b d e a.n + 1 + patCardOf d e * a.outCnt + m) (v - 1)
  pure (m + 1)

/-- Copy the `patCardOf d e`-tuple `(patMatch m [t] - 1)` into output slot `outCnt`. -/
def copyMatchedTupleProg (d e : ℕ) (args : PatCopyTupleArgs) : Memory.Prog Unit := do
  let _ ← iterate (copyMatchedTupleStep d e) args (patCardOf d e) 0
  pure ()

theorem copyMatchedTupleProg_spec {w d e : ℕ} (args : PatCopyTupleArgs) {s : Memory.State}
    (ht : args.t < args.n) (hoc : args.outCnt < args.n)
    (hfr0 : 0 < s.frontier) (hfr : args.b + patAllocSz d e args.n ≤ s.frontier)
    (hwf : Memory.WellFormed w s) :
    let s' := (Memory.spec 0).clientState s (copyMatchedTupleProg d e args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyMatchedTupleProg d e args)) ∧
    ModifiesRange (patOut args.b d e args.n + 1 +
      patCardOf d e * args.outCnt) (patCardOf d e) s s' ∧
    (∀ m < patCardOf d e,
      s'.mem (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m) =
        s.mem (patMatch args.b d e args.n m + args.t) - 1) ∧
    memoryCost (copyMatchedTupleProg d e args) s ≤ 3 * patCardOf d e := by
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hoc_le : patCardOf d e * args.outCnt + patCardOf d e ≤ patCardOf d e * args.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hoc
  have hloop : ∀ k m₀ u, m₀ + k = patCardOf d e →
      ModifiesRange (patOut args.b d e args.n + 1 +
        patCardOf d e * args.outCnt) (patCardOf d e) s u →
      (∀ m < m₀, u.mem (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m) =
        s.mem (patMatch args.b d e args.n m + args.t) - 1) →
      let u' := (Memory.spec 0).clientState u (iterate (copyMatchedTupleStep d e) args k m₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate (copyMatchedTupleStep d e) args k m₀)) ∧
      ModifiesRange (patOut args.b d e args.n + 1 +
        patCardOf d e * args.outCnt) (patCardOf d e) s u' ∧
      (∀ m < patCardOf d e,
        u'.mem (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m) =
          s.mem (patMatch args.b d e args.n m + args.t) - 1) ∧
      memoryCost (iterate (copyMatchedTupleStep d e) args k m₀) u ≤ 3 * k := by
    intro k; induction k with
    | zero =>
      intro m₀ u hm hmod hd
      exact ⟨validHistory_pure w u _, hmod, fun m h ↦ hd m (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro m₀ u hm hmod hd
      have hm_lt_out : patMatch args.b d e args.n m₀ + args.n ≤ patOut args.b d e args.n := by
        have hmul : (m₀ + 1) * args.n ≤ patCardOf d e * args.n :=
          Nat.mul_le_mul_right args.n (by omega)
        rw [Nat.add_mul, one_mul] at hmul; simp only [patMatch_addr]; omega
      have hu_m : u.mem (patMatch args.b d e args.n m₀ + args.t) =
          s.mem (patMatch args.b d e args.n m₀ + args.t) := hmod.2 _ (Or.inl (by omega))
      let u₁ : Memory.State :=
        ⟨Function.update u.mem (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m₀)
          (s.mem (patMatch args.b d e args.n m₀ + args.t) - 1), u.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (copyMatchedTupleStep d e (args, m₀))) := by
        unfold copyMatchedTupleStep; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; exact hfr0)
          (validHistory_read_bind (by rw [hmod.1]; omega) ?_)
        rw [hu_m]
        exact validHistory_write_bind (by rw [hmod.1]; omega)
          ((hwf.2 _).of_le (Nat.sub_le _ 1)) (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (copyMatchedTupleStep d e (args, m₀)) = u₁ := by
        unfold copyMatchedTupleStep; dsimp only [u₁]
        rw [clientState_bind_read, clientState_bind_read, hu_m, clientState_bind_write]; rfl
      have hres1 : (Memory.spec 0).clientResult u (copyMatchedTupleStep d e (args, m₀)) =
        m₀ + 1 := by
        unfold copyMatchedTupleStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write]; rfl
      have hc1 : memoryCost (copyMatchedTupleStep d e (args, m₀)) u = 3 := by
        unfold copyMatchedTupleStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hmod1 : ModifiesRange (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt)
          (patCardOf d e) s u₁ := hmod.trans (ModifiesRange.write (by omega) (by omega))
      have hd1 : ∀ m < m₀ + 1,
          u₁.mem (patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m) =
            s.mem (patMatch args.b d e args.n m + args.t) - 1 := fun m hm1 ↦ by
        by_cases heq : m = m₀
        · subst heq; simp [u₁]
        · simp only [u₁, Function.update_of_ne (by omega :
            patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m ≠
              patOut args.b d e args.n + 1 + patCardOf d e * args.outCnt + m₀)]
          exact hd m (by omega)
      obtain ⟨hv2, hmod2, hd2, hc2⟩ := ih (m₀ + 1) u₁ (by omega) hmod1 hd1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hmod2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate (copyMatchedTupleStep d e) args (k + 1) m₀ =
          (copyMatchedTupleStep d e (args, m₀)).bind
            (iterate (copyMatchedTupleStep d e) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hmod, hd, hc⟩ :=
    hloop (patCardOf d e) 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold copyMatchedTupleProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hmod,
    by intro m hm; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hd m hm,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

/-- Named precondition for `copyMatchedTupleProg_realizesBounded`. -/
@[expose] def CopyMatchedTuplePre (d e w : ℕ) (args : PatCopyTupleArgs) (s : Memory.State) : Prop :=
  args.t < args.n ∧ args.outCnt < args.n ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ m < patCardOf d e, 1 ≤ s.mem (patMatch args.b d e args.n m + args.t))

theorem copyMatchedTupleProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (copyMatchedTupleProg dim e) WordEncoding.encode WordEncoding.encode
      (CopyMatchedTuplePre dim e) (fun _ _ ↦ 0) := by
  unfold copyMatchedTupleProg
  realize
  all_goals first
    | exact h.2.2.1.of_le (by simp only [patAllocSz_size]; omega)
    | (obtain ⟨ht, hoc, hfit, hge1⟩ := h
       have hout := patOut_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n)
       have hoc_le : patCardOf dim e * d.outCnt + patCardOf dim e ≤ patCardOf dim e * d.n := by
         rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hoc
       have h2d := two_mul_le_patNumFuncs dim e
       refine iterationSafe_of_stepInv _ _ w _
         (fun k m u ↦ m + k = patCardOf dim e ∧
           ModifiesRange (patOut d.b dim e d.n + 1 + patCardOf dim e * d.outCnt)
             (patCardOf dim e) s u)
         (fun k m u ⟨hmk, hmod⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
       have hm_lt_out : patMatch d.b dim e d.n m + d.n ≤ patOut d.b dim e d.n := by
         have hmul : (m + 1) * d.n ≤ patCardOf dim e * d.n := Nat.mul_le_mul_right d.n (by omega)
         rw [Nat.add_mul, one_mul] at hmul; simp only [patMatch_addr]; omega
       have hu_m : u.mem (patMatch d.b dim e d.n m + d.t) =
           s.mem (patMatch d.b dim e d.n m + d.t) := hmod.2 _ (Or.inl (by omega))
       dsimp only [copyMatchedTupleStep]
       refine ⟨?_, ?_, ?_⟩
       · repeat' apply And.intro
         all_goals first
           | (rw [hu_m]; exact hge1 m (by omega))
           | exact hfit.of_le (by
               simp only [patMatch_addr, patAllocSz_size] at *; omega)
       · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
           StateTransitionSpec.clientResult_pure]; omega
       · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
           StateTransitionSpec.clientState_pure]
         exact hmod.trans (ModifiesRange.write (by omega) (by omega)))

private def emitPatBatchStep (d e : ℕ) (env : PatBatchStageArgs × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read 0
  let a := env.1
  let t := env.2.1
  let outCnt := env.2.2
  let ok1 ← checkAllMatchedProg d e ⟨a.b, a.n, t⟩
  if ok1 = 1 then
    let m1 ← Memory.read (patMatch a.b d e a.n 1 + t)
    let ok2 ← checkNoHigherHeavyProg d e ⟨a.b, a.n, a.stage, m1 - 1⟩
    if ok2 = 1 then
      copyMatchedTupleProg d e ⟨a.b, a.n, t, outCnt⟩
      pure (t + 1, outCnt + 1)
    else
      pure (t + 1, outCnt)
  else
    pure (t + 1, outCnt)

/-- Filter and emit all valid matched `patCardOf d e`-tuples from a Stage-`stage` batch of size `q`
into `patOut b d e n`, writing the total word count `patCardOf d e * outCnt` at `patOut b d e n`. -/
def emitPatBatchProg (d e : ℕ) (args : PatBatchStageArgs) : Memory.Prog Unit := do
  let res ← iterate (emitPatBatchStep d e) args args.q (0, 0)
  Memory.write (patOut args.b d e args.n) (patCardOf d e * res.2)

/-- Pure predicate deciding whether candidate pair `t` is emitted by `emitPatBatchProg`. -/
@[expose] def patEmitPasses (d e b n stage : ℕ) (s : Memory.State) (t : ℕ) : Prop :=
  (∀ m < patCardOf d e, s.mem (patMatch b d e n m + t) ≠ 0) ∧
  (∀ k0, stage ≤ k0 → k0 < d →
    s.mem (patIsHeavy b d e n k0 + (s.mem (patMatch b d e n 1 + t) - 1)) = 0)

/-- Pure list of emitted `patCardOf d e`-tuples (as `List ℕ` of point indices) for `t < q`. -/
@[expose] noncomputable def emittedPatTuples (d e b n stage q : ℕ) (s : Memory.State) :
    List (List ℕ) := by
  classical
  exact (List.range q).flatMap (fun t ↦
    if patEmitPasses d e b n stage s t then
      [List.ofFn (fun m : Fin (patCardOf d e) ↦ s.mem (patMatch b d e n m.1 + t) - 1)]
    else [])

theorem emittedPatTuples_eq (d e b n stage q : ℕ) (s : Memory.State) :
    emittedPatTuples d e b n stage q s = by
      classical
      exact (List.range q).flatMap (fun t ↦
        if patEmitPasses d e b n stage s t then
          [List.ofFn (fun m : Fin (patCardOf d e) ↦ s.mem (patMatch b d e n m.1 + t) - 1)]
        else []) := rfl

/-- Chunking identity for `List.ofFn` on blocks of length `s > 0`. -/
theorem chunkList_ofFn {s : ℕ} (hs : 0 < s) (f : ℕ → ℕ) (k : ℕ) :
    chunkList s (List.ofFn (fun t : Fin (s * k) ↦ f t.1)) =
      List.ofFn (fun u : Fin k ↦ List.ofFn (fun m : Fin s ↦ f (s * u.1 + m.1))) := by
  induction k generalizing f with
  | zero => simp [chunkList_nil]
  | succ k ih =>
    have hne : List.ofFn (fun t : Fin (s * (k + 1)) ↦ f t.1) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    rw [chunkList_take_drop hs hne,
      show (List.ofFn (fun t : Fin (s * (k + 1)) ↦ f t.1)).take s =
          List.ofFn (fun m : Fin s ↦ f (s * 0 + m.1)) by
        apply List.ext_getElem
          (by simp only [List.length_take, List.length_ofFn]; rw [Nat.mul_succ]; omega)
        intro m hm1 _; simp,
      show (List.ofFn (fun t : Fin (s * (k + 1)) ↦ f t.1)).drop s =
          List.ofFn (fun t : Fin (s * k) ↦ f (s + t.1)) by
        apply List.ext_getElem (by simp [Nat.mul_succ]); intro m hm1 _; simp,
      ih (fun t ↦ f (s + t))]
    apply List.ext_getElem (by simp); intro u hu1 _
    cases u with
    | zero => simp
    | succ u =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      apply List.ext_getElem (by simp); intro m hm1 _; simp only [List.getElem_ofFn]; congr 1; ring

theorem emitPatBatchProg_spec {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchStageArgs)
    {s : Memory.State} (hstd : args.stage ≤ d) (hq : args.q ≤ args.n)
    (hfr0 : 0 < s.frontier) (hfr : args.b + patAllocSz d e args.n ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hm1_le : ∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n) :
    let s' := (Memory.spec 0).clientState s (emitPatBatchProg d e args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (emitPatBatchProg d e args)) ∧
    ModifiesRange (patOut args.b d e args.n) (patCardOf d e * args.n + 1) s s' ∧
    patCardOf d e ∣ (outputList s'.mem (patOut args.b d e args.n)).length ∧
    chunkList (patCardOf d e) (outputList s'.mem (patOut args.b d e args.n)) =
      emittedPatTuples d e args.b args.n args.stage args.q s ∧
    memoryCost (emitPatBatchProg d e args) s ≤
      (5 * patCardOf d e + 2 * d + 2) * args.q + 1 := by
  classical
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hs_pos : 0 < patCardOf d e := by simp only [patCardOf_val]; omega
  have hloop : ∀ k t₀ oc u, t₀ + k = args.q → oc ≤ t₀ →
      Memory.WellFormed w u →
      ModifiesRange (patOut args.b d e args.n) (patCardOf d e * args.n + 1) s u →
      List.ofFn (fun idx : Fin oc ↦ List.ofFn (fun m : Fin (patCardOf d e) ↦
        u.mem (patOut args.b d e args.n + 1 + patCardOf d e * idx.1 + m.1))) =
        emittedPatTuples d e args.b args.n args.stage t₀ s →
      let res := (Memory.spec 0).clientResult u (iterate (emitPatBatchStep d e) args k (t₀, oc))
      let u' := (Memory.spec 0).clientState u (iterate (emitPatBatchStep d e) args k (t₀, oc))
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate (emitPatBatchStep d e) args k (t₀, oc))) ∧
      res.2 ≤ args.q ∧
      ModifiesRange (patOut args.b d e args.n) (patCardOf d e * args.n + 1) s u' ∧
      List.ofFn (fun idx : Fin res.2 ↦ List.ofFn (fun m : Fin (patCardOf d e) ↦
        u'.mem (patOut args.b d e args.n + 1 + patCardOf d e * idx.1 + m.1))) =
        emittedPatTuples d e args.b args.n args.stage args.q s ∧
      memoryCost (iterate (emitPatBatchStep d e) args k (t₀, oc)) u ≤
        k * (5 * patCardOf d e + 2 * d + 2) := by
    intro k; induction k with
    | zero =>
      intro t₀ oc u htk hoc _ hmod hdec
      have htq : t₀ = args.q := by omega
      subst htq
      exact ⟨validHistory_pure w u _, hoc, hmod, hdec, by simp [iterate]⟩
    | succ k ih =>
      intro t₀ oc u htk hoc hwf_u hmod hdec
      have ht_lt : t₀ < args.n := by omega
      have hu_m : ∀ m < patCardOf d e, u.mem (patMatch args.b d e args.n m + t₀) =
          s.mem (patMatch args.b d e args.n m + t₀) := fun m hm ↦ by
        apply hmod.2; left
        have hmul : (m + 1) * args.n ≤ patCardOf d e * args.n := Nat.mul_le_mul_right args.n hm
        rw [Nat.add_mul, one_mul] at hmul; simp only [patMatch_addr]; omega
      have hu_ih : ∀ k0 < d, ∀ p < args.n, u.mem (patIsHeavy args.b d e args.n k0 + p) =
          s.mem (patIsHeavy args.b d e args.n k0 + p) := fun k0 hk0 p hp ↦ by
        apply hmod.2; left
        have hmul : (k0 + 1) * args.n ≤ d * args.n := Nat.mul_le_mul_right args.n hk0
        rw [Nat.add_mul, one_mul] at hmul
        simp only [patOut_addr, patIsHeavy_addr]; omega
      obtain ⟨hv_am, hst_am, hres_am, hc_am⟩ := checkAllMatchedProg_spec (w := w) (d := d) (e := e)
        ⟨args.b, args.n, t₀⟩ ht_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
      dsimp only at hres_am
      have hall_iff : (∀ m < patCardOf d e, u.mem (patMatch args.b d e args.n m + t₀) ≠ 0) ↔
          (∀ m < patCardOf d e, s.mem (patMatch args.b d e args.n m + t₀) ≠ 0) :=
        ⟨fun h m hm ↦ by rw [← hu_m m hm]; exact h m hm,
          fun h m hm ↦ by rw [hu_m m hm]; exact h m hm⟩
      have hrange_step : emittedPatTuples d e args.b args.n args.stage (t₀ + 1) s =
          emittedPatTuples d e args.b args.n args.stage t₀ s ++
            (if patEmitPasses d e args.b args.n args.stage s t₀ then
              [List.ofFn (fun m : Fin (patCardOf d e) ↦ s.mem (patMatch args.b d e args.n m.1 +
                t₀) - 1)]
            else []) := by
        unfold emittedPatTuples; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hall : ∀ m < patCardOf d e, s.mem (patMatch args.b d e args.n m + t₀) ≠ 0
      · have hres_am1 : (Memory.spec 0).clientResult u
            (checkAllMatchedProg d e ⟨args.b, args.n, t₀⟩) = 1 := by
          rw [hres_am, ite_eq_left_iff]; exact fun h ↦ absurd (hall_iff.mpr hall) h
        have hm1_u : u.mem (patMatch args.b d e args.n 1 + t₀) =
            s.mem (patMatch args.b d e args.n 1 + t₀) :=
          hu_m 1 (by simp only [patCardOf_val]; omega)
        have hm1_pos : 0 < s.mem (patMatch args.b d e args.n 1 + t₀) :=
          Nat.pos_of_ne_zero (hall 1 (by simp only [patCardOf_val]; omega))
        have hp1_lt : s.mem (patMatch args.b d e args.n 1 + t₀) - 1 < args.n := by
          have := hm1_le t₀ (by omega); omega
        obtain ⟨hv_hh, hst_hh, hres_hh, hc_hh⟩ := checkNoHigherHeavyProg_spec (w := w) (d := d)
          (e := e) ⟨args.b, args.n, args.stage, s.mem (patMatch args.b d e args.n 1 + t₀) - 1⟩
          hstd hp1_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
        dsimp only at hres_hh
        have hhh_iff : (∀ k0, args.stage ≤ k0 → k0 < d →
              u.mem (patIsHeavy args.b d e args.n k0 +
                (s.mem (patMatch args.b d e args.n 1 + t₀) - 1)) = 0) ↔
            (∀ k0, args.stage ≤ k0 → k0 < d →
              s.mem (patIsHeavy args.b d e args.n k0 +
                (s.mem (patMatch args.b d e args.n 1 + t₀) - 1)) = 0) :=
          ⟨fun h k0 h1 h2 ↦ by rw [← hu_ih k0 h2 _ hp1_lt]; exact h k0 h1 h2,
            fun h k0 h1 h2 ↦ by rw [hu_ih k0 h2 _ hp1_lt]; exact h k0 h1 h2⟩
        by_cases hhh : ∀ k0, args.stage ≤ k0 → k0 < d →
            s.mem (patIsHeavy args.b d e args.n k0 +
              (s.mem (patMatch args.b d e args.n 1 + t₀) - 1)) = 0
        · have hres_hh1 : (Memory.spec 0).clientResult u (checkNoHigherHeavyProg d e
              ⟨args.b, args.n, args.stage,
                s.mem (patMatch args.b d e args.n 1 + t₀) - 1⟩) = 1 := by
            rw [hres_hh, ite_eq_left_iff]; exact fun h ↦ absurd (hhh_iff.mpr hhh) h
          obtain ⟨hv_cp, hmod_cp, hcp_v, hc_cp⟩ := copyMatchedTupleProg_spec (w := w) (d := d)
            (e := e) ⟨args.b, args.n, t₀, oc⟩ (by dsimp only; exact ht_lt) (by dsimp only; omega)
            (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr) hwf_u
          dsimp only at hmod_cp hcp_v hc_cp
          let u₁ := (Memory.spec 0).clientState u (copyMatchedTupleProg d e ⟨args.b, args.n, t₀,
            oc⟩)
          have hwf1 : Memory.WellFormed w u₁ := wellFormed_clientState _ hwf_u hv_cp
          have hv1 : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u (emitPatBatchStep d e (args, (t₀, oc)))) := by
            unfold emitPatBatchStep; dsimp only
            refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
            refine validHistory_bind_step hv_am ?_
            rw [clientState_width, clientResult_width, hst_am, hres_am1]
            simp only [↓reduceIte]
            have hm1_end := patMatch_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
              (m := 1) (by simp only [patCardOf_val]; omega)
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [hm1_u]
            refine validHistory_bind_step hv_hh ?_
            rw [clientState_width, clientResult_width, hst_hh, hres_hh1]
            simp only [↓reduceIte]
            exact validHistory_bind_step hv_cp (validHistory_pure w _ _)
          have hst1 : (Memory.spec 0).clientState u (emitPatBatchStep d e (args, (t₀, oc))) =
            u₁ := by
            unfold emitPatBatchStep; dsimp only [u₁]
            rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_am, hres_am1]
            simp only [↓reduceIte]
            rw [clientState_bind_read, hm1_u, StateTransitionSpec.clientState_bind, hst_hh,
              hres_hh1]
            simp only [↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
          have hres1 : (Memory.spec 0).clientResult u (emitPatBatchStep d e (args, (t₀, oc))) =
              (t₀ + 1, oc + 1) := by
            unfold emitPatBatchStep; dsimp only
            rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_am, hres_am1]
            simp only [↓reduceIte]
            rw [clientResult_bind_read, hm1_u, StateTransitionSpec.clientResult_bind, hst_hh,
              hres_hh1]
            simp only [↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
          have hc1 : memoryCost (emitPatBatchStep d e (args, (t₀, oc))) u ≤
              5 * patCardOf d e + 2 * d + 2 := by
            unfold emitPatBatchStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', hst_am, hres_am1]
            simp only [↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hm1_u,
              memoryCost_bind', hst_hh, hres_hh1]
            simp only [↓reduceIte]
            rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
            omega
          have hoc_le : patCardOf d e * oc + patCardOf d e ≤ patCardOf d e * args.n := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          have hmod1 : ModifiesRange (patOut args.b d e args.n) (patCardOf d e * args.n + 1) s u₁ :=
            hmod.trans ⟨hmod_cp.1, fun a ha ↦ hmod_cp.2 a (by omega)⟩
          have hdec1 : List.ofFn (fun idx : Fin (oc + 1) ↦ List.ofFn (fun m : Fin (patCardOf d e) ↦
              u₁.mem (patOut args.b d e args.n + 1 + patCardOf d e * idx.1 + m.1))) =
              emittedPatTuples d e args.b args.n args.stage (t₀ + 1) s := by
            rw [hrange_step, ← hdec]
            have hpass : patEmitPasses d e args.b args.n args.stage s t₀ := ⟨hall, hhh⟩
            simp only [hpass, ↓reduceIte]
            apply List.ext_getElem (by simp); intro idx hidx1 _
            have hidx_lt : idx < oc + 1 := by simpa using hidx1
            by_cases hlt_oc : idx < oc
            · rw [List.getElem_append_left (by simpa using hlt_oc)]; simp only [List.getElem_ofFn]
              apply List.ext_getElem (by simp); intro m hm1 _
              have hm_lt : m < patCardOf d e := by simpa using hm1
              simp only [List.getElem_ofFn]
              have hmul : patCardOf d e * idx + m < patCardOf d e * oc := by
                have := Nat.mul_le_mul_left (patCardOf d e) (show idx + 1 ≤ oc from hlt_oc)
                rw [Nat.mul_succ] at this; omega
              exact hmod_cp.2 _ (Or.inl (by omega))
            · have hidx_eq : idx = oc := by omega
              subst hidx_eq; rw [List.getElem_append_right (by simp)]
              simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
              apply List.ext_getElem (by simp); intro m hm1 _
              have hm_lt : m < patCardOf d e := by simpa using hm1
              simp only [List.getElem_ofFn]; rw [hcp_v m hm_lt, hu_m m hm_lt]
          obtain ⟨hv2, hoc2, hmod2, hdec2, hc2⟩ := ih (t₀ + 1) (oc + 1) u₁ (by omega) (by omega)
            hwf1 hmod1 hdec1
          refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
              rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hoc2,
            by rw [clientState_iterate_succ, hres1, hst1]; exact hmod2,
            by rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]; exact hdec2,
            ?_⟩
          rw [show iterate (emitPatBatchStep d e) args (k + 1) (t₀, oc) =
              (emitPatBatchStep d e (args, (t₀, oc))).bind
                (iterate (emitPatBatchStep d e) args k) from rfl,
            memoryCost_bind, hres1, hst1]
          have : (k + 1) * (5 * patCardOf d e + 2 * d + 2) =
              k * (5 * patCardOf d e + 2 * d + 2) + (5 * patCardOf d e + 2 * d + 2) := by ring
          omega
        · have hres_hh0 : (Memory.spec 0).clientResult u (checkNoHigherHeavyProg d e
              ⟨args.b, args.n, args.stage,
                s.mem (patMatch args.b d e args.n 1 + t₀) - 1⟩) = 0 := by
            rw [hres_hh, ite_eq_right_iff]; exact fun h ↦ absurd (hhh_iff.mp h) hhh
          have hv1 : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u (emitPatBatchStep d e (args, (t₀, oc)))) := by
            unfold emitPatBatchStep; dsimp only
            refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
            refine validHistory_bind_step hv_am ?_
            rw [clientState_width, clientResult_width, hst_am, hres_am1]; simp only [↓reduceIte]
            have hm1_end := patMatch_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
              (m := 1) (by simp only [patCardOf_val]; omega)
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [hm1_u]
            refine validHistory_bind_step hv_hh ?_
            rw [clientState_width, clientResult_width, hst_hh, hres_hh0]
            simp only [zero_ne_one, ↓reduceIte]; exact validHistory_pure w _ _
          have hst1 : (Memory.spec 0).clientState u (emitPatBatchStep d e (args, (t₀, oc))) =
            u := by
            unfold emitPatBatchStep; dsimp only
            rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_am, hres_am1]
            simp only [↓reduceIte]
            rw [clientState_bind_read, hm1_u, StateTransitionSpec.clientState_bind, hst_hh,
              hres_hh0]
            simp only [zero_ne_one, ↓reduceIte]; rfl
          have hres1 : (Memory.spec 0).clientResult u (emitPatBatchStep d e (args, (t₀, oc))) =
              (t₀ + 1, oc) := by
            unfold emitPatBatchStep; dsimp only
            rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_am, hres_am1]
            simp only [↓reduceIte]
            rw [clientResult_bind_read, hm1_u, StateTransitionSpec.clientResult_bind, hst_hh,
              hres_hh0]
            simp only [zero_ne_one, ↓reduceIte]; rfl
          have hc1 : memoryCost (emitPatBatchStep d e (args, (t₀, oc))) u ≤
              5 * patCardOf d e + 2 * d + 2 := by
            unfold emitPatBatchStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read,
              memoryCost_bind', hst_am, hres_am1]; simp only [↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hm1_u,
              memoryCost_bind', hst_hh, hres_hh0]
            simp only [zero_ne_one, ↓reduceIte, memoryCost_pure]; omega
          have hdec1 : List.ofFn (fun idx : Fin oc ↦ List.ofFn (fun m : Fin (patCardOf d e) ↦
              u.mem (patOut args.b d e args.n + 1 + patCardOf d e * idx.1 + m.1))) =
              emittedPatTuples d e args.b args.n args.stage (t₀ + 1) s := by
            rw [hrange_step]; simp only [show ¬ patEmitPasses d e args.b args.n args.stage s t₀ from
              fun h ↦ hhh h.2, ↓reduceIte, List.append_nil]; exact hdec
          obtain ⟨hv2, hoc2, hmod2, hdec2, hc2⟩ := ih (t₀ + 1) oc u (by omega) (by omega)
            hwf_u hmod hdec1
          refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
              rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
            by rw [clientResult_iterate_succ, hres1, hst1]; exact hoc2,
            by rw [clientState_iterate_succ, hres1, hst1]; exact hmod2,
            by rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]; exact hdec2,
            ?_⟩
          rw [show iterate (emitPatBatchStep d e) args (k + 1) (t₀, oc) =
              (emitPatBatchStep d e (args, (t₀, oc))).bind
                (iterate (emitPatBatchStep d e) args k) from rfl,
            memoryCost_bind, hres1, hst1]
          have : (k + 1) * (5 * patCardOf d e + 2 * d + 2) =
              k * (5 * patCardOf d e + 2 * d + 2) + (5 * patCardOf d e + 2 * d + 2) := by ring
          omega
      · have hres_am0 : (Memory.spec 0).clientResult u
            (checkAllMatchedProg d e ⟨args.b, args.n, t₀⟩) = 0 := by
          rw [hres_am, ite_eq_right_iff]; exact fun h ↦ absurd (hall_iff.mp h) hall
        have hv1 : (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (emitPatBatchStep d e (args, (t₀, oc)))) := by
          unfold emitPatBatchStep; dsimp only
          refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
          refine validHistory_bind_step hv_am ?_
          rw [clientState_width, clientResult_width, hst_am, hres_am0]
          simp only [zero_ne_one, ↓reduceIte]; exact validHistory_pure w _ _
        have hst1 : (Memory.spec 0).clientState u (emitPatBatchStep d e (args, (t₀, oc))) = u := by
          unfold emitPatBatchStep; dsimp only
          rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_am, hres_am0]
          simp only [zero_ne_one, ↓reduceIte]; rfl
        have hres1 : (Memory.spec 0).clientResult u (emitPatBatchStep d e (args, (t₀, oc))) =
            (t₀ + 1, oc) := by
          unfold emitPatBatchStep; dsimp only
          rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_am, hres_am0]
          simp only [zero_ne_one, ↓reduceIte]; rfl
        have hc1 : memoryCost (emitPatBatchStep d e (args, (t₀, oc))) u ≤
            5 * patCardOf d e + 2 * d + 2 := by
          unfold emitPatBatchStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read,
            memoryCost_bind', hst_am, hres_am0]
          simp only [zero_ne_one, ↓reduceIte, memoryCost_pure]; omega
        have hdec1 : List.ofFn (fun idx : Fin oc ↦ List.ofFn (fun m : Fin (patCardOf d e) ↦
            u.mem (patOut args.b d e args.n + 1 + patCardOf d e * idx.1 + m.1))) =
            emittedPatTuples d e args.b args.n args.stage (t₀ + 1) s := by
          rw [hrange_step]; simp only [show ¬ patEmitPasses d e args.b args.n args.stage s t₀ from
            fun h ↦ hall h.1, ↓reduceIte, List.append_nil]; exact hdec
        obtain ⟨hv2, hoc2, hmod2, hdec2, hc2⟩ := ih (t₀ + 1) oc u (by omega) (by omega)
          hwf_u hmod hdec1
        refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
            rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
          by rw [clientResult_iterate_succ, hres1, hst1]; exact hoc2,
          by rw [clientState_iterate_succ, hres1, hst1]; exact hmod2,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hres1, hst1]; exact hdec2,
          ?_⟩
        rw [show iterate (emitPatBatchStep d e) args (k + 1) (t₀, oc) =
            (emitPatBatchStep d e (args, (t₀, oc))).bind
              (iterate (emitPatBatchStep d e) args k) from rfl,
          memoryCost_bind, hres1, hst1]
        have : (k + 1) * (5 * patCardOf d e + 2 * d + 2) =
            k * (5 * patCardOf d e + 2 * d + 2) + (5 * patCardOf d e + 2 * d + 2) := by ring
        omega
  obtain ⟨hv, hoc_le, hmod, hdec, hc⟩ :=
    hloop args.q 0 0 s (by omega) le_rfl hwf (ModifiesRange.refl _ _ _) (by simp [emittedPatTuples])
  let res := (Memory.spec 0).clientResult s (iterate (emitPatBatchStep d e) args args.q (0, 0))
  let s₁ := (Memory.spec 0).clientState s (iterate (emitPatBatchStep d e) args args.q (0, 0))
  let s₂ : Memory.State :=
    ⟨Function.update s₁.mem (patOut args.b d e args.n) (patCardOf d e * res.2), s₁.frontier⟩
  have hmul_le : patCardOf d e * res.2 ≤ patCardOf d e * args.n :=
    Nat.mul_le_mul_left _ (le_trans hoc_le hq)
  have hst_all : (Memory.spec 0).clientState s (emitPatBatchProg d e args) = s₂ := by
    unfold emitPatBatchProg; rw [StateTransitionSpec.clientState_bind, clientState_write]
  have hout_eq : outputList s₂.mem (patOut args.b d e args.n) =
      List.ofFn (fun t : Fin (patCardOf d e * res.2) ↦ s₁.mem (patOut args.b d e args.n + 1 +
        t.1)) := by
    unfold outputList; simp only [s₂, Function.update_self]
    apply List.ext_getElem (by simp); intro t ht1 _
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Function.update_of_ne (by omega : patOut args.b d e args.n + 1 + t ≠
        patOut args.b d e args.n)]
  refine ⟨?_, by rw [hst_all]; exact hmod.trans (ModifiesRange.write (by omega) (by omega)),
    by rw [hst_all, hout_eq, List.length_ofFn]; exact dvd_mul_right _ _, ?_, ?_⟩
  · unfold emitPatBatchProg
    refine validHistory_bind_step hv ?_; rw [clientState_width, clientResult_width]
    exact validHistory_write (by rw [hmod.1]; omega)
      (hfit.of_le (by dsimp only [res] at hmul_le; omega))
  · rw [hst_all, hout_eq,
      chunkList_ofFn hs_pos (f := fun t ↦ s₁.mem (patOut args.b d e args.n + 1 + t)), ← hdec]
    apply List.ext_getElem (by simp only [List.length_ofFn]; rfl); intro idx hidx1 _
    simp only [List.getElem_ofFn]; apply List.ext_getElem (by simp); intro m hm1 _
    simp only [List.getElem_ofFn]; congr 1; omega
  · unfold emitPatBatchProg
    rw [memoryCost_bind', memoryCost_write]
    have : args.q * (5 * patCardOf d e + 2 * d + 2) = (5 * patCardOf d e + 2 * d + 2) * args.q :=
      Nat.mul_comm _ _
    omega

/-- Named precondition for `emitPatBatchProg_realizesBounded`. -/
@[expose] def EmitPatBatchPre (d e w : ℕ) (args : PatBatchStageArgs) (s : Memory.State) : Prop :=
  2 ≤ d ∧ args.stage ≤ d ∧ args.q ≤ args.n ∧
  0 < s.frontier ∧ args.b + patAllocSz d e args.n ≤ s.frontier ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n)

private theorem emitPatBatchStep_result {d e : ℕ} (args : PatBatchStageArgs) (st : ℕ × ℕ)
    {u : Memory.State}
    (hst_am : (Memory.spec 0).clientState u (checkAllMatchedProg d e ⟨args.b, args.n, st.1⟩) = u) :
    (Memory.spec 0).clientResult u (emitPatBatchStep d e (args, st)) = (st.1 + 1, st.2) ∨
      (Memory.spec 0).clientResult u (emitPatBatchStep d e (args, st)) =
        (st.1 + 1, st.2 + 1) := by
  unfold emitPatBatchStep; dsimp only
  rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_am]
  split_ifs
  · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind]
    split_ifs
    · right; rw [StateTransitionSpec.clientResult_bind]; rfl
    · left; rfl
  · left; rfl

theorem emitPatBatchProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (emitPatBatchProg dim e) WordEncoding.encode WordEncoding.encode
      (EmitPatBatchPre dim e) (fun _ _ ↦ 0) := by
  have ham := checkAllMatchedProg_realizesBounded dim e
  have hhh := checkNoHigherHeavyProg_realizesBounded dim e
  have hcp := copyMatchedTupleProg_realizesBounded dim e
  unfold emitPatBatchProg
  realize
  · obtain ⟨hd2, hstd, hq, hfr0, hfr, hfit, hm1_le⟩ := h
    have hout := patOut_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n)
    have h2d := two_mul_le_patNumFuncs dim e
    refine iterationSafe_of_stepInv _ _ w _
      (fun k st u ↦ st.1 + k = d.q ∧ st.2 ≤ st.1 ∧
        ModifiesRange (patOut d.b dim e d.n) (patCardOf dim e * d.n + 1) s u ∧
        Memory.WellFormed w u)
      (fun k st u ⟨htk, hoc, hmod, hwfu⟩ ↦ ?_)
      ⟨by omega, le_rfl, ModifiesRange.refl _ _ _, hmem⟩
    have ht_lt : st.1 < d.n := by omega
    have hu_m : ∀ m < patCardOf dim e, u.mem (patMatch d.b dim e d.n m + st.1) =
        s.mem (patMatch d.b dim e d.n m + st.1) := fun m hm ↦ by
      apply hmod.2; left
      have hmul : (m + 1) * d.n ≤ patCardOf dim e * d.n := Nat.mul_le_mul_right d.n hm
      rw [Nat.add_mul, one_mul] at hmul; simp only [patMatch_addr]; omega
    obtain ⟨_, hst_am, hres_am, _⟩ := checkAllMatchedProg_spec (w := w) (d := dim) (e := e)
      ⟨d.b, d.n, st.1⟩ ht_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
    dsimp only at hst_am hres_am
    have hm1_end := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) (m := 1)
      (by simp only [patCardOf_val]; omega)
    have hres_step := emitPatBatchStep_result d st hst_am
    dsimp only [emitPatBatchStep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨ht_lt, hfit⟩, hfit.of_le (by simp only [patAllocSz_size]; omega), ?_⟩
      split_ifs with h1 h2
      · have hall_u : ∀ m < patCardOf dim e, u.mem (patMatch d.b dim e d.n m + st.1) ≠ 0 := by
          rw [hres_am] at h1; by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at h1; omega
        have hm1_pos : 1 ≤ u.mem (patMatch d.b dim e d.n 1 + st.1) :=
          Nat.pos_of_ne_zero (hall_u 1 (by simp only [patCardOf_val]; omega))
        have hp1_lt : u.mem (patMatch d.b dim e d.n 1 + st.1) - 1 < d.n := by
          rw [hu_m 1 (by simp only [patCardOf_val]; omega)]; have := hm1_le st.1 (by omega); omega
        obtain ⟨_, hst_hh, _, _⟩ := checkNoHigherHeavyProg_spec (w := w) (d := dim) (e := e)
          ⟨d.b, d.n, d.stage, u.mem (patMatch d.b dim e d.n 1 + st.1) - 1⟩
          hstd hp1_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
        dsimp only at hst_hh
        rw [hst_am, hst_hh]
        repeat' apply And.intro
        all_goals first
          | exact hm1_pos
          | exact hstd
          | exact hp1_lt
          | exact ht_lt
          | exact hfit
          | (dsimp only; omega)
          | exact fun m hm ↦ Nat.pos_of_ne_zero (hall_u m hm)
          | exact hfit.of_le (by simp only [patMatch_addr, patAllocSz_size] at *; omega)
      · have hall_u : ∀ m < patCardOf dim e, u.mem (patMatch d.b dim e d.n m + st.1) ≠ 0 := by
          rw [hres_am] at h1; by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at h1; omega
        have hm1_pos : 1 ≤ u.mem (patMatch d.b dim e d.n 1 + st.1) :=
          Nat.pos_of_ne_zero (hall_u 1 (by simp only [patCardOf_val]; omega))
        have hp1_lt : u.mem (patMatch d.b dim e d.n 1 + st.1) - 1 < d.n := by
          rw [hu_m 1 (by simp only [patCardOf_val]; omega)]; have := hm1_le st.1 (by omega); omega
        rw [hst_am]
        repeat' apply And.intro
        all_goals first
          | exact hm1_pos
          | exact hstd
          | exact hp1_lt
          | exact hfit
          | exact hfit.of_le (by simp only [patMatch_addr, patAllocSz_size] at *; omega)
      · exact hfit.of_le (by simp only [patAllocSz_size]; omega)
    · rcases hres_step with hr | hr <;> (change ((Memory.spec 0).clientResult u
        (emitPatBatchStep dim e (d, st))).1 + k = d.q; rw [hr]; omega)
    · rcases hres_step with hr | hr <;> (change ((Memory.spec 0).clientResult u
        (emitPatBatchStep dim e (d, st))).2 ≤ ((Memory.spec 0).clientResult u
        (emitPatBatchStep dim e (d, st))).1; rw [hr]; omega)
    · rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_am]
      split_ifs with h1
      · have hall_u : ∀ m < patCardOf dim e, u.mem (patMatch d.b dim e d.n m + st.1) ≠ 0 := by
          rw [hres_am] at h1; by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at h1; omega
        have hp1_lt : u.mem (patMatch d.b dim e d.n 1 + st.1) - 1 < d.n := by
          rw [hu_m 1 (by simp only [patCardOf_val]; omega)]; have := hm1_le st.1 (by omega); omega
        obtain ⟨_, hst_hh, _, _⟩ := checkNoHigherHeavyProg_spec (w := w) (d := dim) (e := e)
          ⟨d.b, d.n, d.stage, u.mem (patMatch d.b dim e d.n 1 + st.1) - 1⟩
          hstd hp1_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
        dsimp only at hst_hh
        rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_hh]
        split_ifs with h2
        · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
          obtain ⟨hv_cp, hmod_cp, _, _⟩ := copyMatchedTupleProg_spec (w := w) (d := dim) (e := e)
            ⟨d.b, d.n, st.1, st.2⟩ (by dsimp only; exact ht_lt) (by dsimp only; omega)
            (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr) hwfu
          dsimp only at hmod_cp
          have hoc_le : patCardOf dim e * st.2 + patCardOf dim e ≤ patCardOf dim e * d.n := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          exact ⟨hmod.trans ⟨hmod_cp.1, fun a ha ↦ hmod_cp.2 a (by omega)⟩,
            wellFormed_clientState _ hwfu hv_cp⟩
        · exact ⟨hmod, hwfu⟩
      · exact ⟨hmod, hwfu⟩
  all_goals
    obtain ⟨hd2, hstd, hq, hfr0, hfr, hfit, hm1_le⟩ := h
    have hout := patOut_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n)
    have h2d := two_mul_le_patNumFuncs dim e
    first
    | exact hfit.of_le (by simp only [patOut_addr, patAllocSz_size] at *; omega)
    | (have hcnt_le : ((Memory.spec 0).clientResult s
           (iterate (emitPatBatchStep dim e) d d.q (0, 0))).2 ≤ d.q := by
         have hinv : ∀ k t₀ oc u, t₀ + k = d.q → oc ≤ t₀ →
             Memory.WellFormed w u →
             ModifiesRange (patOut d.b dim e d.n) (patCardOf dim e * d.n + 1) s u →
             ((Memory.spec 0).clientResult u (iterate (emitPatBatchStep dim e) d k (t₀, oc))).2 ≤
               d.q := by
           intro k; induction k with
           | zero =>
             intro _ _ _ h1 h2 _ _
             simp only [iterate, StateTransitionSpec.clientResult_pure]; omega
           | succ k ih =>
             intro t₀ oc u htk hoc hwfu hmod
             rw [clientResult_iterate_succ]
             obtain ⟨_, hst_am, _, _⟩ := checkAllMatchedProg_spec (w := w) (d := dim) (e := e)
               ⟨d.b, d.n, t₀⟩ (by dsimp only; omega) (by rw [hmod.1]; exact hfr0)
               (by rw [hmod.1]; exact hfr)
             dsimp only at hst_am
             have hr_step := emitPatBatchStep_result d (t₀, oc) hst_am
             have hstep_ok : Memory.WellFormed w
                   ((Memory.spec 0).clientState u (emitPatBatchStep dim e (d, (t₀, oc)))) ∧
                 ModifiesRange (patOut d.b dim e d.n) (patCardOf dim e * d.n + 1) s
                   ((Memory.spec 0).clientState u (emitPatBatchStep dim e (d, (t₀, oc)))) := by
               unfold emitPatBatchStep; dsimp only
               rw [clientState_bind_read, StateTransitionSpec.clientState_bind, hst_am]
               split_ifs with h1
               · rw [clientState_bind_read, StateTransitionSpec.clientState_bind]
                 have hu_m1 : u.mem (patMatch d.b dim e d.n 1 + t₀) =
                     s.mem (patMatch d.b dim e d.n 1 + t₀) := by
                   apply hmod.2; left
                   have hmul : 2 * d.n ≤ patCardOf dim e * d.n :=
                     Nat.mul_le_mul_right d.n (by simp only [patCardOf_val]; omega)
                   simp only [patMatch_addr]; omega
                 have hp1_lt : u.mem (patMatch d.b dim e d.n 1 + t₀) - 1 < d.n := by
                   rw [hu_m1]; have := hm1_le t₀ (by omega); omega
                 obtain ⟨_, hst_hh, _, _⟩ :=
                   checkNoHigherHeavyProg_spec (w := w) (d := dim) (e := e)
                     ⟨d.b, d.n, d.stage, u.mem (patMatch d.b dim e d.n 1 + t₀) - 1⟩
                     hstd hp1_lt (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr)
                 dsimp only at hst_hh; rw [hst_hh]
                 split_ifs
                 · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                   obtain ⟨hv_cp, hmod_cp, _, _⟩ := copyMatchedTupleProg_spec (w := w) (d := dim)
                     (e := e) ⟨d.b, d.n, t₀, oc⟩ (by dsimp only; omega) (by dsimp only; omega)
                     (by rw [hmod.1]; exact hfr0) (by rw [hmod.1]; exact hfr) hwfu
                   dsimp only at hmod_cp
                   have hoc_le :
                       patCardOf dim e * oc + patCardOf dim e ≤ patCardOf dim e * d.n := by
                     rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
                   exact ⟨wellFormed_clientState _ hwfu hv_cp,
                     hmod.trans ⟨hmod_cp.1, fun a ha ↦ hmod_cp.2 a (by omega)⟩⟩
                 · exact ⟨hwfu, hmod⟩
               · exact ⟨hwfu, hmod⟩
             rcases hr_step with hr | hr <;>
               (rw [hr]; exact ih (t₀ + 1) _ _ (by omega) (by omega) hstep_ok.1 hstep_ok.2)
         exact hinv d.q 0 0 s (by omega) le_rfl hmem (ModifiesRange.refl _ _ _)
       have hmul : patCardOf dim e *
           ((Memory.spec 0).clientResult s (iterate (emitPatBatchStep dim e) d d.q (0, 0))).2 ≤
           patCardOf dim e * d.n := Nat.mul_le_mul_left _ (le_trans hcnt_le hq)
       exact hfit.of_le (by simp only [patOut_addr, patAllocSz_size] at *; omega))

end Papers.arxiv_2112_14980
