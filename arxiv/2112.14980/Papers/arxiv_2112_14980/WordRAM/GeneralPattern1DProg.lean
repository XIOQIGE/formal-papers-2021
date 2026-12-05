module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern1DGeom
public import Papers.arxiv_2112_14980.WordRAM.MergeSort
public import Papers.arxiv_2112_14980.WordRAM.PointEncoding
public import Papers.arxiv_2112_14980.WordRAM.Streaming
public import Papers.arxiv_2112_14980.WordRAM.SquaresStage1

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Word-RAM Sub-Programs (`d = 1`)

This module supplies all `RealizesBounded`-certified Word-RAM initialization and monotone
multi-pointer sweep programs used by `GeneralPattern1DSweep.lean` and `GeneralPattern1D.lean` to
prove the `d = 1` case of Theorem 3.2 (`main.tex:99–101, 294–296`).

## Main definitions

* `writeConstListProg`, `fillConstProg`, `emit1DTupleProg`: reusable constant-list write,
  constant-fill, and `s`-tuple emission primitives on `Memory.Prog`.
* `Pat1DCursor`, `pat1DSweepStep`, `pat1DInitProg`, `pat1DStepProg`: deterministic Word-RAM
  initialization (`mergeSortProg`) and monotone multi-pointer sweep programs.

## Main results

* `writeConstListProg_spec`, `fillConstProg_spec`, `emit1DTupleProg_spec`,
  `pat1DInitProg_realizesBounded`, `pat1DStepProg_realizesBounded`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Word-RAM Memory Layout and Helper Sub-Programs for 1D Enumeration -/

/-- Sorted-order buffer offset for 1D scaled-copy enumeration. -/
abbrev p1dOrd (b : ℕ) : ℕ := b
/-- Merge-sort scratch buffer offset for 1D scaled-copy enumeration. -/
abbrev p1dTmp (b n : ℕ) : ℕ := b + n
/-- Pattern-offset table buffer address for 1D scaled-copy enumeration. -/
abbrev p1dOffs (b n : ℕ) : ℕ := b + 2 * n
/-- Sweep-pointer buffer address for 1D scaled-copy enumeration. -/
abbrev p1dPtrs (b s n : ℕ) : ℕ := b + 2 * n + s
/-- Batch output buffer address for 1D scaled-copy enumeration. -/
abbrev p1dOut (b s n : ℕ) : ℕ := b + 2 * n + 2 * s
/-- Total allocated scratch size for 1D scaled-copy enumeration. -/
abbrev p1dAllocSz (s n : ℕ) : ℕ := (s + 2) * n + 3 * s + 4

theorem p1dOrd_addr (b : ℕ) : p1dOrd b = b := rfl
theorem p1dTmp_addr (b n : ℕ) : p1dTmp b n = b + n := rfl
theorem p1dOffs_addr (b n : ℕ) : p1dOffs b n = b + 2 * n := rfl
theorem p1dPtrs_addr (b s n : ℕ) : p1dPtrs b s n = b + 2 * n + s := rfl
theorem p1dOut_addr (b s n : ℕ) : p1dOut b s n = b + 2 * n + 2 * s := rfl
theorem p1dAllocSz_size (s n : ℕ) : p1dAllocSz s n = (s + 2) * n + 3 * s + 4 := rfl

/-- Cursor for `d = 1` streaming enumeration. -/
structure Pat1DCursor where
  /-- Termination flag (`1` when done). -/ done : ℕ
  /-- Output buffer base address. -/ outBuf : ℕ
  /-- Workspace base address. -/ base : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Current left-endpoint index `i`. -/ idxI : ℕ

/-- Word-encoding equivalence for `Pat1DCursor`. -/
@[expose] def Pat1DCursor.equiv : Pat1DCursor ≃ (((ℕ × ℕ) × ℕ) × ℕ) × ℕ where
  toFun c := ((((c.done, c.outBuf), c.base), c.n), c.idxI)
  invFun := fun ((((d, o), b), n), i) ↦ ⟨d, o, b, n, i⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding Pat1DCursor := .ofEquiv Pat1DCursor.equiv

theorem pat1DCursor_width : WordEncoding.width Pat1DCursor = 5 := rfl

theorem pat1DCursor_encode_zero (c : Pat1DCursor) :
    WordEncoding.encode c ⟨0, by decide⟩ = c.done := rfl

theorem pat1DCursor_encode_one (c : Pat1DCursor) :
    WordEncoding.encode c ⟨1, by decide⟩ = c.outBuf := rfl

/-- Write a compile-time constant list of words `vs` into contiguous memory starting at `dst`. -/
@[expose] def writeConstListProg : List ℕ → ℕ → Memory.Prog Unit
  | [], _ => pure ()
  | v :: vs, dst => do
    Memory.write dst v
    writeConstListProg vs (dst + 1)

theorem writeConstListProg_spec {w : ℕ} (vs : List ℕ) :
    ∀ dst (s : Memory.State),
      dst + vs.length ≤ s.frontier →
      (∀ v ∈ vs, Fits w v) →
      let s' := (Memory.spec 0).clientState s (writeConstListProg vs dst)
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (writeConstListProg vs dst)) ∧
      ModifiesRange dst vs.length s s' ∧
      (∀ i (hi : i < vs.length), s'.mem (dst + i) = vs[i]) ∧
      memoryCost (writeConstListProg vs dst) s ≤ vs.length := by
  induction vs with
  | nil =>
    intro dst s _ _
    exact ⟨validHistory_pure w s (), ModifiesRange.refl _ _ _, fun _ h ↦ by simp at h,
      by simp [writeConstListProg, memoryCost_pure]⟩
  | cons v vs ih =>
    intro dst s hfr hvF
    let s1 : Memory.State := ⟨Function.update s.mem dst v, s.frontier⟩
    obtain ⟨hv2, hm2, hval2, hc2⟩ := ih (dst + 1) s1 (by dsimp only [s1]; simp at hfr; omega)
      (fun u hu ↦ hvF u (by simp [hu]))
    have hm1 : ModifiesRange dst (v :: vs).length s s1 :=
      ModifiesRange.write (by omega) (by simp)
    have hm2' : ModifiesRange dst (v :: vs).length s1
        ((Memory.spec 0).clientState s1 (writeConstListProg vs (dst + 1))) :=
      ⟨hm2.1, fun a ha ↦ hm2.2 a (by simp at ha; omega)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold writeConstListProg
      exact validHistory_write_bind (by simp at hfr; omega) (hvF v (by simp)) hv2
    · unfold writeConstListProg
      rw [clientState_bind_write]
      exact hm1.trans hm2'
    · intro i hi
      unfold writeConstListProg
      rw [clientState_bind_write]
      cases i with
      | zero =>
        change ((Memory.spec 0).clientState s1 (writeConstListProg vs (dst + 1))).mem dst = v
        rw [hm2.2 dst (Or.inl (by omega))]
        simp [s1]
      | succ i =>
        have hi' : i < vs.length := by simp at hi; omega
        rw [show dst + (i + 1) = (dst + 1) + i by omega]
        exact hval2 i hi'
    · unfold writeConstListProg
      rw [memoryCost_bind', memoryCost_write, clientState_write]
      change 1 + memoryCost (writeConstListProg vs (dst + 1)) s1 ≤ (v :: vs).length
      simp only [List.length_cons]
      omega

theorem writeConstListProg_realizesBounded (vs : List ℕ) :
    RealizesBounded .exact (writeConstListProg vs) WordEncoding.encode WordEncoding.encode
      (fun w dst _ ↦ Fits w (dst + vs.length) ∧ ∀ v ∈ vs, Fits w v) (fun _ _ ↦ 0) := by
  induction vs with
  | nil =>
    dsimp only [writeConstListProg]
    realize
  | cons v vs ih =>
    dsimp only [writeConstListProg]
    realize
    all_goals
      obtain ⟨hdF, hvF⟩ := h
      first
      | exact hdF.of_le (by simp only [List.length_cons]; omega)
      | exact hvF v (by simp)
      | (intro u hu; exact hvF u (by simp [hu]))

/-- Fill `dst[0..len)` with a constant value `val`. -/
structure FillConstArgs where
  /-- Destination array base address. -/
  dst : ℕ
  /-- Number of words to fill. -/
  len : ℕ
  /-- Constant value written to each word. -/
  val : ℕ

/-- Word-encoding equivalence for `FillConstArgs`. -/
@[expose] def FillConstArgs.equiv : FillConstArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.dst, a.len), a.val)
  invFun := fun ((d, l), v) ↦ ⟨d, l, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding FillConstArgs := .ofEquiv FillConstArgs.equiv

/-- Single iteration step of `fillConstProg`, writing `val` to `dst + idx`. -/
@[expose] def fillConstStep (env : FillConstArgs × ℕ) : Memory.Prog ℕ := do
  Memory.write (env.1.dst + env.2) env.1.val
  pure (env.2 + 1)

/-- Word-RAM program filling `args.dst[0..args.len)` with `args.val`. -/
@[expose] def fillConstProg (args : FillConstArgs) : Memory.Prog Unit := do
  let _ ← iterate fillConstStep args args.len 0
  pure ()

theorem fillConstProg_spec {w : ℕ} (args : FillConstArgs) {s : Memory.State}
    (hfr : args.dst + args.len ≤ s.frontier) (hvF : Fits w args.val) :
    let s' := (Memory.spec 0).clientState s (fillConstProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (fillConstProg args)) ∧
    ModifiesRange args.dst args.len s s' ∧
    (∀ k < args.len, s'.mem (args.dst + k) = args.val) ∧
    memoryCost (fillConstProg args) s ≤ args.len := by
  have hloop : ∀ k i₀ t, i₀ + k = args.len →
      ModifiesRange args.dst args.len s t →
      (∀ j < i₀, t.mem (args.dst + j) = args.val) →
      let t' := (Memory.spec 0).clientState t (iterate fillConstStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate fillConstStep args k i₀)) ∧
      ModifiesRange args.dst args.len s t' ∧
      (∀ j < args.len, t'.mem (args.dst + j) = args.val) ∧
      memoryCost (iterate fillConstStep args k i₀) t ≤ k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik hmod hpre
      exact ⟨validHistory_pure w t _, hmod, fun j hj ↦ hpre j (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hmod hpre
      let t1 : Memory.State := ⟨Function.update t.mem (args.dst + i₀) args.val, t.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (fillConstStep (args, i₀))) :=
        validHistory_write_bind (by dsimp only; rw [hmod.1]; omega) hvF (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState t (fillConstStep (args, i₀)) = t1 := by
        unfold fillConstStep
        rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult t (fillConstStep (args, i₀)) = i₀ + 1 := by
        unfold fillConstStep
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      have hm1 : ModifiesRange args.dst args.len t t1 :=
        ModifiesRange.write (by omega) (by omega)
      have hpre1 : ∀ j < i₀ + 1, t1.mem (args.dst + j) = args.val := fun j hj ↦ by
        by_cases hji : j = i₀
        · subst hji; simp [t1]
        · simp only [t1, Function.update_of_ne (by omega : args.dst + j ≠ args.dst + i₀)]
          exact hpre j (by omega)
      obtain ⟨hv2, hm2, hval2, hc2⟩ := ih (i₀ + 1) t1 (by omega) (hmod.trans hm1) hpre1
      refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hval2, ?_⟩
      rw [show iterate fillConstStep args (k + 1) i₀ =
          (fillConstStep (args, i₀)).bind (iterate fillConstStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hc1 : memoryCost (fillConstStep (args, i₀)) t = 1 := by
        unfold fillConstStep; rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv, hm, hval, hc⟩ := hloop args.len 0 s (by omega) (ModifiesRange.refl _ _ _)
    (fun _ h ↦ by omega)
  unfold fillConstProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro k hk; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hval k hk,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

theorem fillConstProg_realizesBounded :
    RealizesBounded .exact fillConstProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (args.dst + args.len) ∧ Fits w args.len ∧ Fits w 1)
      (fun _ _ ↦ 0) := by
  unfold fillConstProg
  realize
  obtain ⟨hdF, hlF, h1⟩ := h
  refine iterationSafe_of_stepInv _ _ w _ (fun k i _ ↦ i + k = d.len)
    (fun k i t hi ↦ ?_) (by omega)
  dsimp only [fillConstStep]
  refine ⟨⟨hdF.of_le (by omega), hlF.of_le (by omega)⟩, ?_⟩
  rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega

/-- Emit an `s`-tuple `[ord[i], ord[ptrs[1]], …, ord[ptrs[s-2]], ord[j]]` into
`outBuf + 1 + s * outCnt`. -/
structure Emit1DArgs where
  /-- Sorted point-index array base address. -/
  ord : ℕ
  /-- Interior pointer array base address. -/
  ptrs : ℕ
  /-- Length-prefixed output batch buffer base address. -/
  outBuf : ℕ
  /-- Pattern cardinality `s = Q.card`. -/
  s : ℕ
  /-- Number of tuples already written into `outBuf`. -/
  outCnt : ℕ
  /-- Left-endpoint sorted index `i`. -/
  idxI : ℕ
  /-- Right-endpoint sorted index `j`. -/
  idxJ : ℕ

/-- Word-encoding equivalence for `Emit1DArgs`. -/
@[expose] def Emit1DArgs.equiv : Emit1DArgs ≃ (((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((((a.ord, a.ptrs), a.outBuf), a.s), a.outCnt), a.idxI), a.idxJ)
  invFun := fun ((((((o, p), ob), s), oc), i), j) ↦ ⟨o, p, ob, s, oc, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding Emit1DArgs := .ofEquiv Emit1DArgs.equiv

/-- Single coordinate-emission step of `emit1DTupleProg` at position `k`. -/
@[expose] def emit1DStep (env : Emit1DArgs × ℕ) : Memory.Prog ℕ := do
  let a := env.1
  let k := env.2
  let vI ← Memory.read (a.ord + a.idxI)
  if k = 0 then
    Memory.write (a.outBuf + 1 + a.s * a.outCnt + k) vI
    pure (k + 1)
  else if k + 1 = a.s then
    let v ← Memory.read (a.ord + a.idxJ)
    Memory.write (a.outBuf + 1 + a.s * a.outCnt + k) v
    pure (k + 1)
  else
    let pos ← Memory.read (a.ptrs + k)
    let v ← Memory.read (a.ord + pos)
    Memory.write (a.outBuf + 1 + a.s * a.outCnt + k) v
    pure (k + 1)

/-- Word-RAM program emitting one `s`-tuple of point indices for 1D pattern matching. -/
@[expose] def emit1DTupleProg (args : Emit1DArgs) : Memory.Prog Unit := do
  let _ ← iterate emit1DStep args args.s 0
  pure ()

theorem emit1DTupleProg_spec {w : ℕ} (args : Emit1DArgs) {s : Memory.State} {n : ℕ}
    (hs : 2 ≤ args.s) (hord_fr : args.ord + n ≤ s.frontier)
    (hptrs_fr : args.ptrs + args.s ≤ s.frontier)
    (hout_fr : args.outBuf + 1 + args.s * (args.outCnt + 1) ≤ s.frontier)
    (hdo : args.ord + n ≤ args.outBuf ∨ args.outBuf + 1 + args.s * (args.outCnt + 1) ≤ args.ord)
    (hdp : args.ptrs + args.s ≤ args.outBuf ∨
      args.outBuf + 1 + args.s * (args.outCnt + 1) ≤ args.ptrs)
    (hi : args.idxI < n) (hj : args.idxJ < n)
    (hptrs_lt : ∀ k, 1 ≤ k → k + 1 < args.s → s.mem (args.ptrs + k) < n)
    (hwf : Memory.WellFormed w s) :
    let baseDst := args.outBuf + 1 + args.s * args.outCnt
    let s' := (Memory.spec 0).clientState s (emit1DTupleProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emit1DTupleProg args)) ∧
    ModifiesRange baseDst args.s s s' ∧
    (∀ k < args.s, s'.mem (baseDst + k) =
      s.mem (args.ord + if k = 0 then args.idxI else if k + 1 = args.s then args.idxJ
        else s.mem (args.ptrs + k))) ∧
    memoryCost (emit1DTupleProg args) s ≤ 4 * args.s := by
  let baseDst := args.outBuf + 1 + args.s * args.outCnt
  have hbase_le : baseDst + args.s ≤ args.outBuf + 1 + args.s * (args.outCnt + 1) := by
    dsimp only [baseDst]; rw [Nat.mul_succ]; omega
  have hloop : ∀ rem k t, k + rem = args.s →
      ModifiesRange baseDst args.s s t →
      (∀ m < k, t.mem (baseDst + m) =
        s.mem (args.ord + if m = 0 then args.idxI else if m + 1 = args.s then args.idxJ
          else s.mem (args.ptrs + m))) →
      let t' := (Memory.spec 0).clientState t (iterate emit1DStep args rem k)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate emit1DStep args rem k)) ∧
      ModifiesRange baseDst args.s s t' ∧
      (∀ m < args.s, t'.mem (baseDst + m) =
        s.mem (args.ord + if m = 0 then args.idxI else if m + 1 = args.s then args.idxJ
          else s.mem (args.ptrs + m))) ∧
      memoryCost (iterate emit1DStep args rem k) t ≤ 4 * rem := by
    intro rem
    induction rem with
    | zero =>
      intro k t hkr hmod hpre
      exact ⟨validHistory_pure w t _, hmod, fun m hm ↦ hpre m (by omega), by simp [iterate]⟩
    | succ rem ih =>
      intro k t hkr hmod hpre
      have hk : k < args.s := by omega
      let pos := if k = 0 then args.idxI else if k + 1 = args.s then args.idxJ
        else s.mem (args.ptrs + k)
      have hpos_lt : pos < n := by
        dsimp only [pos]; split_ifs with h1 h2
        · exact hi
        · exact hj
        · exact hptrs_lt k (by omega) (by omega)
      have hptrs_t : k ≠ 0 → k + 1 ≠ args.s → t.mem (args.ptrs + k) = s.mem (args.ptrs + k) :=
        fun _ _ ↦ hmod.2 _ (by dsimp only [baseDst]; omega)
      have hord_t : t.mem (args.ord + pos) = s.mem (args.ord + pos) :=
        hmod.2 _ (by dsimp only [baseDst]; omega)
      have hordI_t : t.mem (args.ord + args.idxI) = s.mem (args.ord + args.idxI) :=
        hmod.2 _ (by dsimp only [baseDst]; omega)
      let t1 : Memory.State := ⟨Function.update t.mem (baseDst + k) (s.mem (args.ord + pos)),
        t.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emit1DStep (args, k))) := by
        unfold emit1DStep; dsimp only
        refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
        rw [hordI_t]
        split_ifs with h1 h2
        · exact validHistory_write_bind (by rw [hmod.1]; omega)
            (hwf.2 (args.ord + args.idxI)) (validHistory_pure w _ _)
        · have hord' : t.mem (args.ord + args.idxJ) = s.mem (args.ord + args.idxJ) := by
            simpa only [pos, h1, h2, ↓reduceIte] using hord_t
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hord']
          exact validHistory_write_bind (by rw [hmod.1]; omega)
            (hwf.2 (args.ord + args.idxJ)) (validHistory_pure w _ _)
        · have hpt := hptrs_t h1 h2
          have hord' : t.mem (args.ord + s.mem (args.ptrs + k)) =
              s.mem (args.ord + s.mem (args.ptrs + k)) := by
            simpa only [pos, h1, h2, ↓reduceIte] using hord_t
          have hplt : s.mem (args.ptrs + k) < n := hptrs_lt k (by omega) (by omega)
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hpt]
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hord']
          exact validHistory_write_bind (by rw [hmod.1]; omega)
            (hwf.2 (args.ord + s.mem (args.ptrs + k))) (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState t (emit1DStep (args, k)) = t1 := by
        unfold emit1DStep; dsimp only
        rw [clientState_bind_read, hordI_t]
        split_ifs with h1 h2
        · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp only [t1, pos, baseDst, h1, ↓reduceIte]
        · rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp only [t1, pos, baseDst, h1, h2, ↓reduceIte]
          rw [show t.mem (args.ord + args.idxJ) = s.mem (args.ord + args.idxJ) by
            simpa only [pos, h1, h2, ↓reduceIte] using hord_t]
        · rw [clientState_bind_read, hptrs_t h1 h2, clientState_bind_read,
            clientState_bind_write, StateTransitionSpec.clientState_pure]
          simp only [t1, pos, baseDst, h1, h2, ↓reduceIte]
          rw [show t.mem (args.ord + s.mem (args.ptrs + k)) =
            s.mem (args.ord + s.mem (args.ptrs + k)) by
              simpa only [pos, h1, h2, ↓reduceIte] using hord_t]
      have hres1 : (Memory.spec 0).clientResult t (emit1DStep (args, k)) = k + 1 := by
        unfold emit1DStep; dsimp only
        rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
        · rw [clientResult_bind_read, clientResult_bind_write,
          StateTransitionSpec.clientResult_pure]
        · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
            StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (emit1DStep (args, k)) t ≤ 4 := by
        unfold emit1DStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;>
          simp only [memoryCost_bind', memoryCost_read, clientResult_read,
            memoryCost_write, memoryCost_pure] <;>
          omega
      have hm1 : ModifiesRange baseDst args.s t t1 := ModifiesRange.write (by omega) (by omega)
      have hpre1 : ∀ m < k + 1, t1.mem (baseDst + m) =
          s.mem (args.ord + if m = 0 then args.idxI else if m + 1 = args.s then args.idxJ
            else s.mem (args.ptrs + m)) := fun m hm ↦ by
        by_cases hmk : m = k
        · subst hmk; simp [t1, pos]
        · simp only [t1, Function.update_of_ne (by omega : baseDst + m ≠ baseDst + k)]
          exact hpre m (by omega)
      obtain ⟨hv2, hm2, hval2, hc2⟩ := ih (k + 1) t1 (by omega) (hmod.trans hm1) hpre1
      refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hval2, ?_⟩
      rw [show iterate emit1DStep args (rem + 1) k =
          (emit1DStep (args, k)).bind (iterate emit1DStep args rem) from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hm, hval, hc⟩ := hloop args.s 0 s (by omega) (ModifiesRange.refl _ _ _)
    (fun _ h ↦ by omega)
  unfold emit1DTupleProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro k hk; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hval k hk,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

theorem emit1DTupleProg_realizesBounded :
    RealizesBounded .exact emit1DTupleProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        2 ≤ args.s ∧
        Fits w (args.ptrs + args.s) ∧
        Fits w (args.outBuf + 1 + args.s * (args.outCnt + 1)) ∧
        Fits w (args.ord + args.idxI) ∧
        Fits w (args.ord + args.idxJ) ∧
        (∀ k, 1 ≤ k → k + 1 < args.s → Fits w (args.ord + s.mem (args.ptrs + k))) ∧
        (args.ptrs + args.s ≤ args.outBuf ∨
          args.outBuf + 1 + args.s * (args.outCnt + 1) ≤ args.ptrs))
      (fun _ _ ↦ 0) := by
  unfold emit1DTupleProg
  realize
  obtain ⟨hs, hpF, hoF, hiF, hjF, hordpF, hdp⟩ := h
  let baseDst := d.outBuf + 1 + d.s * d.outCnt
  have hbase_le : baseDst + d.s ≤ d.outBuf + 1 + d.s * (d.outCnt + 1) := by
    dsimp only [baseDst]; rw [Nat.mul_succ]; omega
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem k t ↦ k + rem = d.s ∧ ModifiesRange baseDst d.s s t)
    (fun rem k t ⟨hkr, hmod⟩ ↦ ?_) ⟨by omega, ModifiesRange.refl _ _ _⟩
  have hptrs_t : k ≠ 0 → k + 1 ≠ d.s → t.mem (d.ptrs + k) = s.mem (d.ptrs + k) :=
    fun _ _ ↦ hmod.2 _ (by dsimp only [baseDst]; omega)
  dsimp only [emit1DStep]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hiF, ?_⟩
    split_ifs with h1 h2
    · repeat' apply And.intro
      all_goals first
        | exact hpF.of_le (by omega)
        | exact hoF.of_le (by dsimp only [baseDst] at hbase_le ⊢; omega)
    · repeat' apply And.intro
      all_goals first
        | exact hjF | exact hpF.of_le (by omega)
        | exact hoF.of_le (by dsimp only [baseDst] at hbase_le ⊢; omega)
    · repeat' apply And.intro
      all_goals first
        | exact hpF.of_le (by omega)
        | (rw [hptrs_t h1 h2]; exact hordpF k (by omega) (by omega))
        | exact hoF.of_le (by dsimp only [baseDst] at hbase_le ⊢; omega)
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega
    · rw [clientResult_bind_read, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]; omega
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]; omega
  · rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hmod.trans (ModifiesRange.write (by omega) (by omega))
    · rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
      exact hmod.trans (ModifiesRange.write (by omega) (by omega))
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
        StateTransitionSpec.clientState_pure]
      exact hmod.trans (ModifiesRange.write (by omega) (by omega))

/-! ### Monotone Multi-Pointer Batch Sweep (`pat1DSweepStep`, `pat1DInitProg`, `pat1DStepProg`) -/

/-- Environment for one monotone multi-pointer sweep batch (fixed left endpoint `idxI`). -/
structure Pat1DSweepEnv where
  /-- Sorted point-index array base address. -/
  ord : ℕ
  /-- Pattern integer-offset array base address. -/
  offsBuf : ℕ
  /-- Interior monotone pointer array base address. -/
  ptrs : ℕ
  /-- Length-prefixed output batch buffer base address. -/
  outBuf : ℕ
  /-- Pattern cardinality `s = Q.card`. -/
  s : ℕ
  /-- Pattern integer span `offs[s - 1]`. -/
  span : ℕ
  /-- Number of input points `n`. -/
  n : ℕ
  /-- Fixed left-endpoint sorted index `i`. -/
  idxI : ℕ
  /-- Signed-encoded coordinate `x[ord[i]]`. -/
  xI : ℕ

/-- Word-encoding equivalence for `Pat1DSweepEnv`. -/
@[expose] def Pat1DSweepEnv.equiv :
    Pat1DSweepEnv ≃ (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((((((a.ord, a.offsBuf), a.ptrs), a.outBuf), a.s), a.span), a.n), a.idxI), a.xI)
  invFun := fun ((((((((o, ob), p), out), s), sp), n), i), xI) ↦ ⟨o, ob, p, out, s, sp, n, i, xI⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding Pat1DSweepEnv := .ofEquiv Pat1DSweepEnv.equiv

/-- Single amortized-`O(1)` step of the monotone multi-pointer 1D sweep.
State tuple is `((j, m), (ok, outCnt))`. -/
@[expose] def pat1DSweepStep (env : Pat1DSweepEnv × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let a := env.1
  let j := env.2.1.1
  let m := env.2.1.2
  let ok := env.2.2.1
  let outCnt := env.2.2.2
  if a.n ≤ j then
    pure ((j, m), (ok, outCnt))
  else if m + 1 < a.s then
    let p ← Memory.read (a.ptrs + m)
    if p < a.n then
      let ordP ← Memory.read (a.ord + p)
      let xP ← Memory.read (2 + ordP)
      let ordJ ← Memory.read (a.ord + j)
      let xJ ← Memory.read (2 + ordJ)
      let dP ← signedSubProg (xP, a.xI)
      let dJ ← signedSubProg (xJ, a.xI)
      let offM ← Memory.read (a.offsBuf + m)
      if a.span * (dP / 2) < offM * (dJ / 2) then
        Memory.write (a.ptrs + m) (p + 1)
        pure ((j, m), (ok, outCnt))
      else if a.span * (dP / 2) = offM * (dJ / 2) then
        pure ((j, m + 1), (ok, outCnt))
      else
        pure ((j, m + 1), (0, outCnt))
    else
      pure ((j, m + 1), (0, outCnt))
  else if ok = 1 then
    emit1DTupleProg ⟨a.ord, a.ptrs, a.outBuf, a.s, outCnt, a.idxI, j⟩
    pure ((j + 1, 1), (1, outCnt + 1))
  else
    pure ((j + 1, 1), (1, outCnt))

/-- One-time `O_Q(n log n)`-time, `O_Q(n)`-space initialization for 1D scaled-copy enumeration. -/
@[expose] def pat1DInitProg (offs : List ℕ) (_ : Unit) : Memory.Prog Pat1DCursor := do
  let n ← Memory.read 1
  let s := offs.length
  let base ← Memory.alloc (p1dAllocSz s n)
  if n < 2 then
    Memory.write (p1dOut base s n) 0
    pure ⟨1, p1dOut base s n, base, n, 0⟩
  else
    initIotaProg ⟨p1dOrd base, n⟩
    mergeSortProg ⟨2, p1dOrd base, p1dTmp base n, n⟩
    writeConstListProg offs (p1dOffs base n)
    Memory.write (p1dOut base s n) 0
    pure ⟨0, p1dOut base s n, base, n, 0⟩

/-- Full `2 * s * n`-step 1D sweep loop for a fixed environment `env`. -/
@[expose] def pat1DSweepProg (env : Pat1DSweepEnv) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  iterate pat1DSweepStep env (2 * env.s * env.n) ((env.idxI + 1, 1), (1, 0))

/-- Single `O_Q(n)`-time batch step for 1D scaled-copy enumeration (fixed `c.idxI`). -/
@[expose] def pat1DStepProg (s span : ℕ) (c : Pat1DCursor) : Memory.Prog Pat1DCursor := do
  let b := c.base
  let n := c.n
  let i := c.idxI
  let ordI ← Memory.read (p1dOrd b + i)
  let xI ← Memory.read (2 + ordI)
  fillConstProg ⟨p1dPtrs b s n, s, i⟩
  let env : Pat1DSweepEnv :=
    ⟨p1dOrd b, p1dOffs b n, p1dPtrs b s n, p1dOut b s n, s, span, n, i, xI⟩
  let st ← pat1DSweepProg env
  Memory.write (p1dOut b s n) (s * st.2.2)
  if i + 1 < n then
    pure ⟨0, p1dOut b s n, b, n, i + 1⟩
  else
    pure ⟨1, p1dOut b s n, b, n, i + 1⟩

theorem pat1DSweepStep_eq (env : Pat1DSweepEnv × ((ℕ × ℕ) × (ℕ × ℕ))) :
    pat1DSweepStep env = (do
      let a := env.1
      let j := env.2.1.1
      let m := env.2.1.2
      let ok := env.2.2.1
      let outCnt := env.2.2.2
      if a.n ≤ j then
        pure ((j, m), (ok, outCnt))
      else if m + 1 < a.s then
        let p ← Memory.read (a.ptrs + m)
        if p < a.n then
          let ordP ← Memory.read (a.ord + p)
          let xP ← Memory.read (2 + ordP)
          let ordJ ← Memory.read (a.ord + j)
          let xJ ← Memory.read (2 + ordJ)
          let dP ← signedSubProg (xP, a.xI)
          let dJ ← signedSubProg (xJ, a.xI)
          let offM ← Memory.read (a.offsBuf + m)
          if a.span * (dP / 2) < offM * (dJ / 2) then
            Memory.write (a.ptrs + m) (p + 1)
            pure ((j, m), (ok, outCnt))
          else if a.span * (dP / 2) = offM * (dJ / 2) then
            pure ((j, m + 1), (ok, outCnt))
          else
            pure ((j, m + 1), (0, outCnt))
        else
          pure ((j, m + 1), (0, outCnt))
      else if ok = 1 then
        emit1DTupleProg ⟨a.ord, a.ptrs, a.outBuf, a.s, outCnt, a.idxI, j⟩
        pure ((j + 1, 1), (1, outCnt + 1))
      else
        pure ((j + 1, 1), (1, outCnt))) := rfl

theorem pat1DInitProg_eq (offs : List ℕ) :
    pat1DInitProg offs () = (do
      let n ← Memory.read 1
      let s := offs.length
      let base ← Memory.alloc (p1dAllocSz s n)
      if n < 2 then
        Memory.write (p1dOut base s n) 0
        pure ⟨1, p1dOut base s n, base, n, 0⟩
      else
        initIotaProg ⟨p1dOrd base, n⟩
        mergeSortProg ⟨2, p1dOrd base, p1dTmp base n, n⟩
        writeConstListProg offs (p1dOffs base n)
        Memory.write (p1dOut base s n) 0
        pure ⟨0, p1dOut base s n, base, n, 0⟩) := rfl

theorem pat1DSweepProg_eq (env : Pat1DSweepEnv) :
    pat1DSweepProg env =
      iterate pat1DSweepStep env (2 * env.s * env.n) ((env.idxI + 1, 1), (1, 0)) := rfl

theorem pat1DStepProg_eq (s span : ℕ) (c : Pat1DCursor) :
    pat1DStepProg s span c = (do
      let b := c.base
      let n := c.n
      let i := c.idxI
      let ordI ← Memory.read (p1dOrd b + i)
      let xI ← Memory.read (2 + ordI)
      fillConstProg ⟨p1dPtrs b s n, s, i⟩
      let env : Pat1DSweepEnv :=
        ⟨p1dOrd b, p1dOffs b n, p1dPtrs b s n, p1dOut b s n, s, span, n, i, xI⟩
      let st ← pat1DSweepProg env
      Memory.write (p1dOut b s n) (s * st.2.2)
      if i + 1 < n then
        pure ⟨0, p1dOut b s n, b, n, i + 1⟩
      else
        pure ⟨1, p1dOut b s n, b, n, i + 1⟩) := rfl

/-! ### Safety Preconditions and `RealizesBounded` Certificates -/

/-- Structural Word-RAM safety precondition for `pat1DInitProg`. -/
@[expose] def Pat1DInitSafe (offs : List ℕ) (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  let n := s.mem 1
  let slen := offs.length
  2 + n ≤ s.frontier ∧
  Fits w (s.frontier + p1dAllocSz slen n + 40) ∧
  Fits w (3 * n + 2) ∧
  (∀ v ∈ offs, Fits w v)

/-- Structural Word-RAM safety precondition for `pat1DStepProg`. -/
@[expose] def Pat1DStepSafe (s span : ℕ) (w : ℕ) (c : Pat1DCursor) (st : Memory.State) : Prop :=
  let b := c.base
  let n := c.n
  2 ≤ s ∧ 2 ≤ n ∧ c.idxI < n ∧
  2 + n ≤ b ∧
  b + p1dAllocSz s n ≤ st.frontier ∧
  Fits w (b + p1dAllocSz s n + 40) ∧
  Fits w (2 * s * n + 2) ∧
  (∀ k < n, st.mem (p1dOrd b + k) < n) ∧
  (∀ m < s, st.mem (p1dOffs b n + m) ≤ span) ∧
  (∀ p < n, st.mem (2 + p) ≠ 1) ∧
  (∀ p < n, ∀ q < n,
    Fits w (st.mem (2 + p) + st.mem (2 + q) + 3) ∧
    Fits w (span * (st.mem (2 + p) + st.mem (2 + q) + 3) + 2))

theorem signed_encode_ne_one (x : ℤ) : Signed.encode x ≠ 1 := by
  unfold Signed.encode; split_ifs <;> omega

theorem exists_signed_encode_of_ne_one {u : ℕ} (hu : u ≠ 1) : ∃ x : ℤ, Signed.encode x = u := by
  refine ⟨if u % 2 = 0 then (u / 2 : ℕ) else -((u / 2 : ℕ) : ℤ), ?_⟩
  by_cases h0 : u % 2 = 0
  · simp only [h0, ↓reduceIte, Signed.encode]; split_ifs <;> omega
  · simp only [h0, ↓reduceIte, Signed.encode]
    have hpos : 0 < u / 2 := by omega
    have hneg : -((u / 2 : ℕ) : ℤ) < 0 := by omega
    simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega

private theorem signedSubProg_state_and_le {u v : ℕ} (hu : u ≠ 1) (hv : v ≠ 1) (t : Memory.State) :
    (Memory.spec 0).clientState t (signedSubProg (u, v)) = t ∧
    (Memory.spec 0).clientResult t (signedSubProg (u, v)) ≤ u + v + 3 := by
  obtain ⟨x, rfl⟩ := exists_signed_encode_of_ne_one hu
  obtain ⟨y, rfl⟩ := exists_signed_encode_of_ne_one hv
  obtain ⟨_, hst, hres, _⟩ := signedSubProg_spec (w := 0) x y t
  refine ⟨hst, ?_⟩
  rw [hres]; unfold Signed.encode; split_ifs <;> omega

theorem pat1DInitProg_realizesBounded (offs : List ℕ) :
    RealizesBounded .exact (pat1DInitProg offs) WordEncoding.encode WordEncoding.encode
      (Pat1DInitSafe offs) (fun _ _ ↦ 0) := by
  have hio := initIotaProg_realizesBounded
  have hms := mergeSortProg_realizesBounded
  have hwc := writeConstListProg_realizesBounded offs
  unfold pat1DInitProg
  realize
  all_goals
    obtain ⟨hfr_in, hfit, h3n, hvF⟩ := h
    first
    | (dsimp only [p1dOrd, p1dTmp, p1dOffs, p1dPtrs, p1dOut, p1dAllocSz] at hfit ⊢
       exact hfit.of_le (by nlinarith))
    | exact hvF
    | (let n := s.mem 1
       let b := s.frontier
       let s1 : Memory.State :=
         ⟨clear s.mem b (p1dAllocSz offs.length n), b + p1dAllocSz offs.length n⟩
       obtain ⟨_, hm_io, hio_v, _⟩ := initIotaProg_spec (w := w) (s := s1) ⟨p1dOrd b, n⟩
         (by dsimp only [s1, p1dOrd, p1dAllocSz]; nlinarith)
         (hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith))
       refine ⟨by rw [hm_io.1]; dsimp only [s1, p1dAllocSz]; nlinarith,
         by rw [hm_io.1]; dsimp only [s1, p1dOrd, p1dAllocSz]; nlinarith,
         by rw [hm_io.1]; dsimp only [s1, p1dTmp, p1dAllocSz]; nlinarith,
         Or.inl (by dsimp only [p1dOrd, p1dTmp]; omega),
         fun i hi ↦ by
           dsimp only at hi ⊢; rw [hio_v i hi, hm_io.1]; dsimp only [s1, p1dAllocSz]; nlinarith,
         fun i hi ↦ Or.inl (by dsimp only at hi ⊢; rw [hio_v i hi]; dsimp only [p1dOrd, b]; omega),
         fun i hi ↦ Or.inl (by dsimp only at hi ⊢; rw [hio_v i hi]; dsimp only [p1dTmp, b]; omega)⟩)

private theorem pat1DSweepStep_realizesBounded :
    RealizesBounded .exact pat1DSweepStep WordEncoding.encode WordEncoding.encode
      (fun w env st ↦
        let a := env.1; let j := env.2.1.1; let m := env.2.1.2; let outCnt := env.2.2.2
        2 ≤ a.s ∧ 2 ≤ a.n ∧ a.idxI < a.n ∧
        j ≤ a.n ∧ 1 ≤ m ∧ m < a.s ∧ outCnt ≤ j ∧ a.xI ≠ 1 ∧
        Fits w (a.ord + a.n) ∧ Fits w (a.offsBuf + a.s) ∧ Fits w (a.ptrs + a.s) ∧
        Fits w (a.outBuf + 1 + a.s * (a.n + 1)) ∧ Fits w (2 + a.n) ∧
        (a.ptrs + a.s ≤ a.outBuf ∨ a.outBuf + 1 + a.s * (a.n + 1) ≤ a.ptrs) ∧
        (∀ k < a.n, st.mem (a.ord + k) < a.n) ∧
        (∀ k < a.s, st.mem (a.ptrs + k) ≤ a.n) ∧
        (∀ k < a.s, st.mem (a.offsBuf + k) ≤ a.span) ∧
        (∀ p < a.n, st.mem (2 + p) ≠ 1) ∧
        (∀ p < a.n, Fits w (st.mem (2 + p) + a.xI + 3) ∧
          Fits w (a.span * (st.mem (2 + p) + a.xI + 3) + 2)))
      (fun _ _ ↦ 0) := by
  have hsub := signedSubProg_realizesBounded
  have hem := emit1DTupleProg_realizesBounded
  unfold pat1DSweepStep
  realize
  all_goals
    obtain ⟨hs, hn, hi, hj, hm1, hms, hoc, hxI1, hordF, hoffF, hptrF, houtF, h2nF, hdp,
      hord_lt, hptr_le, hoff_le, hx1, hxF⟩ := h
    have hout_le : d.1.outBuf + 1 + d.1.s * (d.2.2.2 + 1) ≤
        d.1.outBuf + 1 + d.1.s * (d.1.n + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) 1)) _
    first
    | omega
    | exact hptrF.of_le (by omega)
    | exact hoffF.of_le (by omega)
    | exact hordF.of_le (by omega)
    | exact houtF.of_le (by omega)
    | (have hp := hptr_le d.2.1.2 (by omega)
       have hordp := hord_lt (s.mem (d.1.ptrs + d.2.1.2)) (by omega)
       exact h2nF.of_le (by omega))
    | (have hordj := hord_lt d.2.1.1 (by omega)
       exact h2nF.of_le (by omega))
    | (have hordp := hord_lt (s.mem (d.1.ptrs + d.2.1.2)) (by omega)
       exact (hxF _ hordp).1.of_le (by omega))
    | (have hordj := hord_lt d.2.1.1 (by omega)
       exact (hxF _ hordj).1.of_le (by omega))
    | (have hordp := hord_lt (s.mem (d.1.ptrs + d.2.1.2)) (by omega)
       have hdP_le := (signedSubProg_state_and_le (hx1 _ hordp) hxI1 s).2
       have hmul := Nat.mul_le_mul_left d.1.span ((Nat.div_le_self _ 2).trans hdP_le)
       exact (hxF _ hordp).2.of_le (by omega))
    | (have hordp := hord_lt (s.mem (d.1.ptrs + d.2.1.2)) (by omega)
       have hordj := hord_lt d.2.1.1 (by omega)
       have hoff := hoff_le d.2.1.2 (by omega)
       have hstP := (signedSubProg_state_and_le (hx1 _ hordp) hxI1 s).1
       have hstJ := (signedSubProg_state_and_le (hx1 _ hordj) hxI1 s).1
       have hdJ_le := (signedSubProg_state_and_le (hx1 _ hordj) hxI1 s).2
       rw [hstP, hstJ]
       have h1 : s.mem (d.1.offsBuf + d.2.1.2) *
           ((Memory.spec 0).clientResult s
             (signedSubProg (s.mem (2 + s.mem (d.1.ord + d.2.1.1)), d.1.xI)) / 2) ≤
           d.1.span * (s.mem (2 + s.mem (d.1.ord + d.2.1.1)) + d.1.xI + 3) :=
         Nat.mul_le_mul hoff ((Nat.div_le_self _ 2).trans hdJ_le)
       exact (hxF _ hordj).2.of_le (by omega))
    | (intro k hk1 hk2
       have := hptr_le k (by omega)
       exact hordF.of_le (by omega))

private theorem pat1DSweepStep_bounds (env : Pat1DSweepEnv)
    (st : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State)
    (hs : 2 ≤ env.s) (_hn : 2 ≤ env.n) (_hi : env.idxI < env.n)
    (hj : st.1.1 ≤ env.n) (hm1 : 1 ≤ st.1.2) (hms : st.1.2 < env.s) (hoc : st.2.2 ≤ st.1.1)
    (hxI1 : env.xI ≠ 1)
    (hord_lt : ∀ k < env.n, s.mem (env.ord + k) < env.n)
    (hx1 : ∀ p < env.n, s.mem (2 + p) ≠ 1)
    (hptr_le : ∀ k < env.s, s.mem (env.ptrs + k) ≤ env.n)
    (hdisj : env.ptrs + env.s ≤ env.outBuf ∨
      env.outBuf + 1 + env.s * (env.n + 1) ≤ env.ptrs) :
    let res := (Memory.spec 0).clientResult s (pat1DSweepStep (env, st))
    let s' := (Memory.spec 0).clientState s (pat1DSweepStep (env, st))
    res.1.1 ≤ env.n ∧ 1 ≤ res.1.2 ∧ res.1.2 < env.s ∧ res.2.2 ≤ res.1.1 ∧
    ModifiesTwoRanges env.ptrs env.s env.outBuf (env.s * (env.n + 1) + 1) s s' ∧
    (∀ k < env.s, s'.mem (env.ptrs + k) ≤ env.n) := by
  have hem_mod : ∀ (args : Emit1DArgs) (t : Memory.State), args.s = env.s →
      args.outBuf = env.outBuf → args.outCnt ≤ env.n →
      ModifiesRange env.outBuf (env.s * (env.n + 1) + 1) t
        ((Memory.spec 0).clientState t (emit1DTupleProg args)) := by
    intro args t has hao hac
    have hloop : ∀ rem k u, k + rem = args.s →
        ModifiesRange env.outBuf (env.s * (env.n + 1) + 1) t u →
        ModifiesRange env.outBuf (env.s * (env.n + 1) + 1) t
          ((Memory.spec 0).clientState u (iterate emit1DStep args rem k)) := by
      intro rem; induction rem with
      | zero => intro k u _ hm; exact hm
      | succ rem ih =>
        intro k u hkr hm
        rw [clientState_iterate_succ]
        have hmul : args.s * args.outCnt + k < env.s * (env.n + 1) := by
          rw [has, Nat.mul_succ]
          have := Nat.mul_le_mul_left env.s hac; omega
        have hstep : ModifiesRange env.outBuf (env.s * (env.n + 1) + 1) u
            ((Memory.spec 0).clientState u (emit1DStep (args, k))) := by
          unfold emit1DStep; dsimp only
          rw [clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
            exact ModifiesRange.write (by rw [hao]; omega) (by rw [hao]; omega)
          · rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
            exact ModifiesRange.write (by rw [hao]; omega) (by rw [hao]; omega)
          · rw [clientState_bind_read, clientState_bind_read, clientState_bind_write,
              StateTransitionSpec.clientState_pure]
            exact ModifiesRange.write (by rw [hao]; omega) (by rw [hao]; omega)
        have hres_k : (Memory.spec 0).clientResult u (emit1DStep (args, k)) = k + 1 := by
          unfold emit1DStep; dsimp only
          rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
          · rw [clientResult_bind_read, clientResult_bind_write,
              StateTransitionSpec.clientResult_pure]
          · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
              StateTransitionSpec.clientResult_pure]
        rw [hres_k]
        exact ih (k + 1) _ (by omega) (hm.trans hstep)
    unfold emit1DTupleProg
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hloop args.s 0 t (by omega) (ModifiesRange.refl _ _ _)
  dsimp only
  by_cases hj_ge : env.n ≤ st.1.1
  · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) = st := by
      unfold pat1DSweepStep; simp only [hj_ge, ↓reduceIte]; rfl
    have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) = s := by
      unfold pat1DSweepStep; simp only [hj_ge, ↓reduceIte]; rfl
    rw [hres, hst]
    exact ⟨hj, hm1, hms, hoc, (ModifiesRange.refl _ _ _).toTwoLeft, hptr_le⟩
  · by_cases hm_lt : st.1.2 + 1 < env.s
    · by_cases hp_lt : s.mem (env.ptrs + st.1.2) < env.n
      · have hordp := hord_lt (s.mem (env.ptrs + st.1.2)) hp_lt
        have hordj := hord_lt st.1.1 (by omega)
        have hstP := (signedSubProg_state_and_le (hx1 _ hordp) hxI1 s).1
        have hstJ := (signedSubProg_state_and_le (hx1 _ hordj) hxI1 s).1
        let dP := (Memory.spec 0).clientResult s
          (signedSubProg (s.mem (2 + s.mem (env.ord + s.mem (env.ptrs + st.1.2))), env.xI))
        let dJ := (Memory.spec 0).clientResult s
          (signedSubProg (s.mem (2 + s.mem (env.ord + st.1.1)), env.xI))
        let offM := s.mem (env.offsBuf + st.1.2)
        by_cases hlt_c : env.span * (dP / 2) < offM * (dJ / 2)
        · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) = st := by
            unfold pat1DSweepStep; dsimp only
            simp only [hj_ge, hm_lt, ↓reduceIte]
            rw [clientResult_bind_read]
            simp only [hp_lt, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, StateTransitionSpec.clientResult_bind, hstP,
              StateTransitionSpec.clientResult_bind, hstJ, clientResult_bind_read]
            simp only [hlt_c, ↓reduceIte, dP, dJ, offM]
            rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
          have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) =
              ⟨Function.update s.mem (env.ptrs + st.1.2) (s.mem (env.ptrs + st.1.2) + 1),
                s.frontier⟩ := by
            unfold pat1DSweepStep; dsimp only
            simp only [hj_ge, hm_lt, ↓reduceIte]
            rw [clientState_bind_read]
            simp only [hp_lt, ↓reduceIte]
            rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
              clientState_bind_read, StateTransitionSpec.clientState_bind, hstP,
              StateTransitionSpec.clientState_bind, hstJ, clientState_bind_read]
            simp only [hlt_c, ↓reduceIte, dP, dJ, offM]
            rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
          rw [hres, hst]
          refine ⟨hj, hm1, hms, hoc,
            (ModifiesRange.write (by omega) (by omega)).toTwoLeft, fun k hk ↦ ?_⟩
          by_cases hkm : k = st.1.2
          · subst hkm; simp; omega
          · simp only [Function.update_of_ne (by omega : env.ptrs + k ≠ env.ptrs + st.1.2)]
            exact hptr_le k hk
        · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) =
              ((st.1.1, st.1.2 + 1),
                (if env.span * (dP / 2) = offM * (dJ / 2) then st.2.1 else 0, st.2.2)) := by
            unfold pat1DSweepStep; dsimp only
            simp only [hj_ge, hm_lt, ↓reduceIte]
            rw [clientResult_bind_read]
            simp only [hp_lt, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, StateTransitionSpec.clientResult_bind, hstP,
              StateTransitionSpec.clientResult_bind, hstJ, clientResult_bind_read]
            simp only [hlt_c, ↓reduceIte, dP, dJ, offM]
            split_ifs <;> rfl
          have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) = s := by
            unfold pat1DSweepStep; dsimp only
            simp only [hj_ge, hm_lt, ↓reduceIte]
            rw [clientState_bind_read]
            simp only [hp_lt, ↓reduceIte]
            rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
              clientState_bind_read, StateTransitionSpec.clientState_bind, hstP,
              StateTransitionSpec.clientState_bind, hstJ, clientState_bind_read]
            simp only [hlt_c, ↓reduceIte, dP, dJ, offM]
            split_ifs <;> rfl
          rw [hres, hst]
          exact ⟨hj, by dsimp only; omega, by dsimp only; omega, hoc,
            (ModifiesRange.refl _ _ _).toTwoLeft, hptr_le⟩
      · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) =
            ((st.1.1, st.1.2 + 1), (0, st.2.2)) := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, ↓reduceIte]
          rw [clientResult_bind_read]
          simp only [hp_lt, ↓reduceIte]; rfl
        have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) = s := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, ↓reduceIte]
          rw [clientState_bind_read]
          simp only [hp_lt, ↓reduceIte]; rfl
        rw [hres, hst]
        exact ⟨hj, by dsimp only; omega, by dsimp only; omega, hoc,
          (ModifiesRange.refl _ _ _).toTwoLeft, hptr_le⟩
    · by_cases hok1 : st.2.1 = 1
      · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) =
            ((st.1.1 + 1, 1), (1, st.2.2 + 1)) := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, hok1, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind]; rfl
        have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) =
            (Memory.spec 0).clientState s
              (emit1DTupleProg ⟨env.ord, env.ptrs, env.outBuf, env.s, st.2.2, env.idxI,
                st.1.1⟩) := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, hok1, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind]; rfl
        rw [hres, hst]
        have hm := hem_mod ⟨env.ord, env.ptrs, env.outBuf, env.s, st.2.2, env.idxI, st.1.1⟩ s
          rfl rfl (by dsimp only; omega)
        refine ⟨by dsimp only; omega, le_rfl, by dsimp only; omega, by dsimp only; omega,
          hm.toTwoRight, fun k hk ↦ ?_⟩
        rw [hm.2 _ (by
          rcases hdisj with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact hptr_le k hk
      · have hres : (Memory.spec 0).clientResult s (pat1DSweepStep (env, st)) =
            ((st.1.1 + 1, 1), (1, st.2.2)) := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, hok1, ↓reduceIte]; rfl
        have hst : (Memory.spec 0).clientState s (pat1DSweepStep (env, st)) = s := by
          unfold pat1DSweepStep; dsimp only
          simp only [hj_ge, hm_lt, hok1, ↓reduceIte]; rfl
        rw [hres, hst]
        exact ⟨by dsimp only; omega, le_rfl, by dsimp only; omega, by dsimp only; omega,
          (ModifiesRange.refl _ _ _).toTwoLeft, hptr_le⟩

private def Pat1DSweepPre (w : ℕ) (env : Pat1DSweepEnv) (s : Memory.State) : Prop :=
  2 ≤ env.s ∧ 2 ≤ env.n ∧ env.idxI < env.n ∧ env.xI ≠ 1 ∧
  Fits w (2 * env.s * env.n + 2) ∧
  Fits w (env.ord + env.n) ∧ Fits w (env.offsBuf + env.s) ∧
  Fits w (env.ptrs + env.s) ∧ Fits w (env.outBuf + 1 + env.s * (env.n + 1)) ∧
  Fits w (2 + env.n) ∧
  (env.ptrs + env.s ≤ env.outBuf ∨ env.outBuf + 1 + env.s * (env.n + 1) ≤ env.ptrs) ∧
  (env.ord + env.n ≤ env.ptrs ∨ env.ptrs + env.s ≤ env.ord) ∧
  (env.ord + env.n ≤ env.outBuf ∨ env.outBuf + 1 + env.s * (env.n + 1) ≤ env.ord) ∧
  (env.offsBuf + env.s ≤ env.ptrs ∨ env.ptrs + env.s ≤ env.offsBuf) ∧
  (env.offsBuf + env.s ≤ env.outBuf ∨ env.outBuf + 1 + env.s * (env.n + 1) ≤ env.offsBuf) ∧
  2 + env.n ≤ env.ptrs ∧ 2 + env.n ≤ env.outBuf ∧
  (∀ k < env.n, s.mem (env.ord + k) < env.n) ∧
  (∀ k < env.s, s.mem (env.ptrs + k) ≤ env.n) ∧
  (∀ k < env.s, s.mem (env.offsBuf + k) ≤ env.span) ∧
  (∀ p < env.n, s.mem (2 + p) ≠ 1) ∧
  (∀ p < env.n, Fits w (s.mem (2 + p) + env.xI + 3) ∧
    Fits w (env.span * (s.mem (2 + p) + env.xI + 3) + 2))

private theorem pat1DSweepProg_realizesBounded :
    RealizesBounded .exact pat1DSweepProg WordEncoding.encode WordEncoding.encode
      Pat1DSweepPre (fun env _ ↦ 2 * env.s * env.n) := by
  have hsw := pat1DSweepStep_realizesBounded
  unfold pat1DSweepProg
  realize
  · exact h.2.2.2.2.1.of_le (by have := h.1; have := h.2.1; have := h.2.2.1; nlinarith)
  · exact h.2.2.2.2.1.of_le (by have := h.1; have := h.2.1; have := h.2.2.1; nlinarith)
  · exact h.2.2.2.2.1.of_le (by have := h.1; have := h.2.1; have := h.2.2.1; nlinarith)
  · exact h.2.2.2.2.1.of_le (by have := h.1; have := h.2.1; have := h.2.2.1; nlinarith)
  · exact h.2.2.2.2.1.of_le (by have := h.1; have := h.2.1; have := h.2.2.1; nlinarith)
  · obtain ⟨hs, hn, hi, hxI1, _, hordF, hoffF, hptrF, houtF, h2nF, hdp, hdo1, hdo2, hof1, hof2,
      hin1, hin2, hord_lt, hptr_le0, hoff_le, hx1, hxF⟩ := h
    refine iterationSafe_of_stepInv _ _ w _
      (fun _ st t ↦ st.1.1 ≤ d.n ∧ 1 ≤ st.1.2 ∧ st.1.2 < d.s ∧ st.2.2 ≤ st.1.1 ∧
        ModifiesTwoRanges d.ptrs d.s d.outBuf (d.s * (d.n + 1) + 1) s t ∧
        (∀ k < d.s, t.mem (d.ptrs + k) ≤ d.n))
      (fun _ st t ⟨hj, hm1, hms, hoc, hmod, hptr_le⟩ ↦ ?_)
      ⟨by dsimp only; omega, le_rfl, by dsimp only; omega, Nat.zero_le _,
        (ModifiesRange.refl _ _ _).toTwoLeft, hptr_le0⟩
    have ht_ord : ∀ k < d.n, t.mem (d.ord + k) = s.mem (d.ord + k) := fun k hk ↦
      hmod.2 _ (by rcases hdo1 with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hdo2 with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have ht_off : ∀ k < d.s, t.mem (d.offsBuf + k) = s.mem (d.offsBuf + k) := fun k hk ↦
      hmod.2 _ (by rcases hof1 with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases hof2 with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have ht_in : ∀ p < d.n, t.mem (2 + p) = s.mem (2 + p) := fun p hp ↦
      hmod.2 _ (Or.inl (by omega)) (Or.inl (by omega))
    have hbd := pat1DSweepStep_bounds d st t hs hn hi hj hm1 hms hoc hxI1
      (fun k hk ↦ by rw [ht_ord k hk]; exact hord_lt k hk)
      (fun p hp ↦ by rw [ht_in p hp]; exact hx1 p hp) hptr_le hdp
    refine ⟨⟨hs, hn, hi, hj, hm1, hms, hoc, hxI1, hordF, hoffF, hptrF, houtF, h2nF, hdp,
      fun k hk ↦ by rw [ht_ord k hk]; exact hord_lt k hk, hptr_le,
      fun k hk ↦ by rw [ht_off k hk]; exact hoff_le k hk,
      fun p hp ↦ by rw [ht_in p hp]; exact hx1 p hp,
      fun p hp ↦ by rw [ht_in p hp]; exact hxF p hp⟩,
      hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hmod.trans hbd.2.2.2.2.1, hbd.2.2.2.2.2⟩
  · exact (iterationWork_zero _ _ _ _ _).le

theorem pat1DStepProg_realizesBounded (slen span : ℕ) :
    RealizesBounded .exact (pat1DStepProg slen span) WordEncoding.encode WordEncoding.encode
      (Pat1DStepSafe slen span) (fun c _ ↦ 2 * slen * c.n) := by
  have hfc := fillConstProg_realizesBounded
  have hswp := pat1DSweepProg_realizesBounded
  unfold pat1DStepProg
  realize
  all_goals
    obtain ⟨hs, hn, hi, hb2, hfr, hfit, h2sn, hord_lt, hoff_le, hx1, hxF⟩ := h
    try
      guard_target = Fits _ _
      first
      | (dsimp only [p1dOrd, p1dOffs, p1dPtrs, p1dOut, p1dAllocSz] at hfit ⊢
         exact hfit.of_le (by nlinarith))
      | (have hordI := hord_lt d.idxI hi
         exact hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith))
      | exact (hxF 0 (by omega) 0 (by omega)).2.of_le (by nlinarith)
  · let b := d.base; let n := d.n; let i := d.idxI
    obtain ⟨_, hm_fc, hfc_v, _⟩ := fillConstProg_spec (w := w) (s := s) ⟨p1dPtrs b slen n, slen, i⟩
      (by dsimp only [p1dPtrs, p1dAllocSz] at hfr ⊢; nlinarith)
      (hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith))
    dsimp only at hm_fc hfc_v
    refine ⟨hs, hn, hi, hx1 _ (hord_lt i hi), h2sn,
      hfit.of_le (by dsimp only [p1dOrd, p1dAllocSz]; nlinarith),
      hfit.of_le (by dsimp only [p1dOffs, p1dAllocSz]; nlinarith),
      hfit.of_le (by dsimp only [p1dPtrs, p1dAllocSz]; nlinarith),
      hfit.of_le (by dsimp only [p1dOut, p1dAllocSz, b, n] at hfit ⊢; nlinarith),
      hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith),
      Or.inl (by dsimp only [p1dPtrs, p1dOut]; omega),
      Or.inl (by dsimp only [p1dOrd, p1dPtrs]; omega),
      Or.inl (by dsimp only [p1dOrd, p1dOut]; omega),
      Or.inl (by dsimp only [p1dOffs, p1dPtrs]; omega),
      Or.inl (by dsimp only [p1dOffs, p1dOut]; omega),
      by dsimp only [p1dPtrs]; omega,
      by dsimp only [p1dOut]; omega,
      fun k hk ↦ by
        dsimp only at hk ⊢
        rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dOrd, p1dPtrs, b, n]; omega))]; exact hord_lt k hk,
      fun k hk ↦ by dsimp only at hk ⊢; rw [hfc_v k hk]; omega,
      fun k hk ↦ by
        dsimp only at hk ⊢
        rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dOffs, p1dPtrs, b, n]; omega))]; exact hoff_le k hk,
      fun p hp ↦ by
        dsimp only at hp ⊢
        rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dPtrs, b, n]; omega))]; exact hx1 p hp,
      fun p hp ↦ by
        dsimp only at hp ⊢
        rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dPtrs, b, n]; omega))]
        exact hxF p hp _ (hord_lt i hi)⟩
  · let b := d.base; let n := d.n; let i := d.idxI
    let xI := s.mem (2 + s.mem (p1dOrd b + i))
    let env : Pat1DSweepEnv :=
      ⟨p1dOrd b, p1dOffs b n, p1dPtrs b slen n, p1dOut b slen n, slen, span, n, i, xI⟩
    obtain ⟨_, hm_fc, hfc_v, _⟩ := fillConstProg_spec (w := w) (s := s) ⟨p1dPtrs b slen n, slen, i⟩
      (by dsimp only [p1dPtrs, p1dAllocSz] at hfr ⊢; nlinarith)
      (hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith))
    dsimp only at hm_fc hfc_v
    let s1 := (Memory.spec 0).clientState s (fillConstProg ⟨p1dPtrs b slen n, slen, i⟩)
    have hs1_ord : ∀ k < n, s1.mem (p1dOrd b + k) < n := fun k hk ↦ by
      rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dOrd, p1dPtrs, b, n]; omega))]; exact hord_lt k hk
    have hs1_x1 : ∀ p < n, s1.mem (2 + p) ≠ 1 := fun p hp ↦ by
      rw [hm_fc.2 _ (Or.inl (by dsimp only [p1dPtrs, b, n]; omega))]; exact hx1 p hp
    have hcnt_le : ∀ k st t, st.1.1 ≤ n → 1 ≤ st.1.2 → st.1.2 < slen → st.2.2 ≤ st.1.1 →
        ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n) (slen * (n + 1) + 1) s1 t →
        (∀ m < slen, t.mem (p1dPtrs b slen n + m) ≤ n) →
        ((Memory.spec 0).clientResult t (iterate pat1DSweepStep env k st)).2.2 ≤ n := by
      intro k; induction k with
      | zero => intro st t _ _ _ hoc _ _; simp [iterate,
        StateTransitionSpec.clientResult_pure]; omega
      | succ k ih =>
        intro st t hj hm1 hms hoc hmod hptr_le
        rw [clientResult_iterate_succ]
        have hbd := pat1DSweepStep_bounds env st t hs hn hi hj hm1 hms hoc (hx1 _ (hord_lt i hi))
          (fun u hu ↦ by
            dsimp only [env, n] at hu ⊢
            rw [hmod.2 _ (Or.inl (by dsimp only [p1dOrd, p1dPtrs, b, n]; omega))
              (Or.inl (by dsimp only [p1dOrd, p1dOut, b, n]; omega))]
            exact hs1_ord u hu)
          (fun p hp ↦ by
            dsimp only [env, n] at hp ⊢
            rw [hmod.2 _ (Or.inl (by dsimp only [p1dPtrs, b, n]; omega))
              (Or.inl (by dsimp only [p1dOut, b, n]; omega))]
            exact hs1_x1 p hp)
          hptr_le (Or.inl (by dsimp only [env, p1dPtrs, p1dOut]; omega))
        exact ih _ _ hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2.1 (hmod.trans hbd.2.2.2.2.1) hbd.2.2.2.2.2
    have hle : ((Memory.spec 0).clientResult s1 (pat1DSweepProg env)).2.2 ≤ n := by
      unfold pat1DSweepProg
      exact hcnt_le (2 * slen * n) ((i + 1, 1), (1, 0)) s1 (by dsimp only; omega) le_rfl
        (by dsimp only; omega) (Nat.zero_le _) (ModifiesRange.refl _ _ _).toTwoLeft
        (fun m hm ↦ by rw [hfc_v m hm]; omega)
    have hmul := Nat.mul_le_mul_left slen hle
    exact hfit.of_le (by dsimp only [p1dAllocSz]; nlinarith)

end Papers.arxiv_2112_14980
