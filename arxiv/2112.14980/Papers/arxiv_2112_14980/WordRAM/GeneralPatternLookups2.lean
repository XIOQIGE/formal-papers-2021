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

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternLookups

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Simplex-Vertex and Extra-Point Batched Lookups

This module provides the remaining `d`-key batched lookups for the `d ≥ 2` nested-flat enumerator
(Theorem 3.2, `main.tex:294–296`):
* `lookupPivotProg`: unified `d`-key lookup where key `j = pivot` uses functional `pivotFunc` from
  match slot `srcPivot` and each `j ≠ pivot` uses functional `baseFunc + j` from match slot `0`.
* `lookupSimplexVertsProg`: resolves simplex vertices `p₂, …, p_d` into match slots `2 .. d`.
* `lookupExtrasProg`: resolves extra pattern points `extras[0 .. e - 1]` into match slots
  `d + 1 .. d + e`.

## Main definitions

* `PatPreserveExceptRange`: memory-preservation invariant allowing writes only to scratch regions
  and match slots `[lo, hi)`.
* `lookupPivotProg`, `lookupSimplexVertsProg`, `lookupExtrasProg`: batched lookup programs.
* `LookupPivotPre`, `LookupSimplexVertsPre`, `LookupExtrasPre`: named preconditions for
  `RealizesBounded`.

## Main results

* `lookupPivotProg_spec`, `lookupPivotProg_realizesBounded`.
* `lookupSimplexVertsProg_spec`, `lookupSimplexVertsProg_realizesBounded`.
* `lookupExtrasProg_spec`, `lookupExtrasProg_realizesBounded`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Match-Range Preservation Helper -/

/-- State preservation outside scratch regions and match slots `[lo, hi)`. -/
@[expose] def PatPreserveExceptRange (b d e n lo hi : ℕ) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a < patLblBase b n, s'.mem a = s.mem a) ∧
  (∀ l < patNumFuncs d e, ∀ p < n, s'.mem (patLbl b n l + p) = s.mem (patLbl b n l + p)) ∧
  (∀ a, patIsHeavyBase b d e n ≤ a → a < patArr b d e n → s'.mem a = s.mem a) ∧
  (∀ m < patCardOf d e, (m < lo ∨ hi ≤ m) → ∀ t < n,
    s'.mem (patMatch b d e n m + t) = s.mem (patMatch b d e n m + t)) ∧
  (∀ a, patOut b d e n ≤ a → s'.mem a = s.mem a)

theorem PatPreserveExceptRange.refl (b d e n lo hi : ℕ) (s : Memory.State) :
    PatPreserveExceptRange b d e n lo hi s s :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem PatPreserveExceptRange.trans {b d e n lo hi : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h1 : PatPreserveExceptRange b d e n lo hi s₁ s₂)
    (h2 : PatPreserveExceptRange b d e n lo hi s₂ s₃) :
    PatPreserveExceptRange b d e n lo hi s₁ s₃ :=
  ⟨h2.1.trans h1.1,
    fun a ha ↦ (h2.2.1 a ha).trans (h1.2.1 a ha),
    fun l hl p hp ↦ (h2.2.2.1 l hl p hp).trans (h1.2.2.1 l hl p hp),
    fun a h1a h2a ↦ (h2.2.2.2.1 a h1a h2a).trans (h1.2.2.2.1 a h1a h2a),
    fun m hm hrg t ht ↦ (h2.2.2.2.2.1 m hm hrg t ht).trans (h1.2.2.2.2.1 m hm hrg t ht),
    fun a ha ↦ (h2.2.2.2.2.2 a ha).trans (h1.2.2.2.2.2 a ha)⟩

theorem PatPreserveExceptRange.mono {b d e n lo₁ hi₁ lo₂ hi₂ : ℕ} {s₁ s₂ : Memory.State}
    (h : PatPreserveExceptRange b d e n lo₁ hi₁ s₁ s₂) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    PatPreserveExceptRange b d e n lo₂ hi₂ s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun m hm hrg t ht ↦ h.2.2.2.2.1 m hm (by omega) t ht, h.2.2.2.2.2⟩

theorem PatPreserveExcept.toRange {b d e n m : ℕ} {s₁ s₂ : Memory.State}
    (h : PatPreserveExcept b d e n m s₁ s₂) :
    PatPreserveExceptRange b d e n m (m + 1) s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun m' hm' hrg t ht ↦ h.2.2.2.2.1 m' hm' (by omega) t ht, h.2.2.2.2.2⟩

theorem PatPreserveExceptRange.preserves_lblsBounded {b d e n lo hi : ℕ} {s s' : Memory.State}
    (hp : PatPreserveExceptRange b d e n lo hi s s') (hlb : PatLblsBounded b d e n s) :
    PatLblsBounded b d e n s' :=
  ⟨by rw [hp.1]; exact hlb.1, by rw [hp.1]; exact hlb.2.1,
    fun l hl p hpn ↦ by rw [hp.2.2.1 l hl p hpn]; exact hlb.2.2 l hl p hpn⟩

/-! ### Unified Pivot-Match `d`-Key Batched Lookup (`lookupPivotProg`) -/

/-- Functional index for key `j < d` in `lookupPivotProg`. -/
@[expose] def pivotKeyFunc (baseFunc pivotFunc pivot j : ℕ) : ℕ :=
  if j = pivot then pivotFunc else baseFunc + j

theorem pivotKeyFunc_eq (baseFunc pivotFunc pivot j : ℕ) :
    pivotKeyFunc baseFunc pivotFunc pivot j = if j = pivot then pivotFunc else baseFunc + j := rfl

/-- Source match slot for key `j < d` in `lookupPivotProg`. -/
@[expose] def pivotSrcSlot (pivot srcPivot j : ℕ) : ℕ :=
  if j = pivot then srcPivot else 0

theorem pivotSrcSlot_eq (pivot srcPivot j : ℕ) :
    pivotSrcSlot pivot srcPivot j = if j = pivot then srcPivot else 0 := rfl

private def prepPivotKeyStep (d e baseFunc pivotFunc pivot srcPivot : ℕ)
    (env : PatBatchArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let a := env.1
  let j := env.2
  if j = pivot then
    let lbl := patLbl a.b a.n pivotFunc
    Memory.write (patKeyPtrs a.b d e a.n + j) lbl
    fillQueryFromMatchProg ⟨patMatch a.b d e a.n srcPivot, lbl, a.n, a.q⟩
    pure (j + 1)
  else
    let lbl := patLbl a.b a.n (baseFunc + j)
    Memory.write (patKeyPtrs a.b d e a.n + j) lbl
    fillQueryFromMatchProg ⟨patMatch a.b d e a.n 0, lbl, a.n, a.q⟩
    pure (j + 1)

/-- Unified `d`-key batched lookup from match slots `0` and `srcPivot` into `outSlot`. -/
def lookupPivotProg (d e baseFunc pivotFunc pivot srcPivot outSlot : ℕ)
    (args : PatBatchArgs) : Memory.Prog Unit := do
  let _ ← iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0
  lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
    patKeyPtrs args.b d e args.n, patMatch args.b d e args.n outSlot, d, args.n, args.q⟩

/-- Static well-formedness of a `lookupPivotProg` parameter tuple. -/
@[expose] def PivotParamsValid (d e baseFunc pivotFunc pivot srcPivot outSlot : ℕ) : Prop :=
  2 ≤ d ∧
  baseFunc + d ≤ patNumFuncs d e ∧
  pivotFunc < patNumFuncs d e ∧
  (∀ j < d, j ≠ pivot → baseFunc + j ≠ pivotFunc) ∧
  srcPivot < patCardOf d e ∧
  outSlot < patCardOf d e ∧
  pivot < d

private theorem prepPivot_spec {w d e baseFunc pivotFunc pivot srcPivot outSlot : ℕ}
    (hpv : PivotParamsValid d e baseFunc pivotFunc pivot srcPivot outSlot)
    (args : PatBatchArgs) {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hm0 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n)
    (hms : ∀ t < args.q, s.mem (patMatch args.b d e args.n srcPivot + t) ≤ args.n) :
    let s₁ := (Memory.spec 0).clientState s
      (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0)) ∧
    PatPreserveAll args.b d e args.n s s₁ ∧
    (∀ c < d,
      let l := pivotKeyFunc baseFunc pivotFunc pivot c
      let src := pivotSrcSlot pivot srcPivot c
      s₁.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n l ∧
      ∀ t < args.q, s₁.mem (patLbl args.b args.n l + (args.n + t)) =
        if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
        else s.mem (patLbl args.b args.n l + (s.mem (patMatch args.b d e args.n src + t) - 1))) ∧
    memoryCost (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0) s ≤
      d * (3 * args.q + 2) := by
  obtain ⟨hd2, hbf, hpf, hne_pf, hsp_lt, _⟩ := hpv
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hfr := hlb.2.1
  have hfunc_lt : ∀ c < d, pivotKeyFunc baseFunc pivotFunc pivot c < patNumFuncs d e :=
    fun c hc ↦ by
    dsimp only [pivotKeyFunc]; split_ifs <;> omega
  have hfunc_inj : ∀ c₁ < d, ∀ c₂ < d, c₁ ≠ c₂ →
      pivotKeyFunc baseFunc pivotFunc pivot c₁ ≠ pivotKeyFunc baseFunc pivotFunc pivot c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [pivotKeyFunc]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hne
    · exact (hne_pf c₂ hc₂ h2).symm
    · exact hne_pf c₁ hc₁ h1
    · omega
  have hloop : ∀ k j₀ u, j₀ + k = d →
      PatPreserveAll args.b d e args.n s u →
      Memory.WellFormed w u →
      (∀ c < j₀,
        let l := pivotKeyFunc baseFunc pivotFunc pivot c
        let src := pivotSrcSlot pivot srcPivot c
        u.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n l ∧
        ∀ t < args.q, u.mem (patLbl args.b args.n l + (args.n + t)) =
          if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
          else s.mem (patLbl args.b args.n l + (s.mem (patMatch args.b d e args.n src + t) - 1))) →
      let u' := (Memory.spec 0).clientState u
        (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args k j₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u
          (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args k j₀)) ∧
      PatPreserveAll args.b d e args.n s u' ∧
      (∀ c < d,
        let l := pivotKeyFunc baseFunc pivotFunc pivot c
        let src := pivotSrcSlot pivot srcPivot c
        u'.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n l ∧
        ∀ t < args.q, u'.mem (patLbl args.b args.n l + (args.n + t)) =
          if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
          else s.mem (patLbl args.b args.n l + (s.mem (patMatch args.b d e args.n src + t) - 1))) ∧
      memoryCost (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args k j₀) u ≤
        k * (3 * args.q + 2) := by
    intro k; induction k with
    | zero =>
      intro j₀ u hj hp _ hd
      exact ⟨validHistory_pure w u _, hp, fun c hc ↦ hd c (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro j₀ u hj hp hwf_u hd
      let l := pivotKeyFunc baseFunc pivotFunc pivot j₀
      let src := pivotSrcSlot pivot srcPivot j₀
      have hl_lt : l < patNumFuncs d e := hfunc_lt j₀ (by omega)
      have hsrc_lt : src < patCardOf d e := by
        dsimp only [src, pivotSrcSlot]; split_ifs
        · exact hsp_lt
        · simp only [patCardOf_val]; omega
      have hlbl_le : patLbl args.b args.n l + 2 * args.n ≤ args.b + patAllocSz d e args.n := by
        have h1 := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n) hl_lt
        have h2 : patIsHeavyBase args.b d e args.n ≤ args.b + patAllocSz d e args.n := by
          simp only [patIsHeavyBase_addr, patAllocSz_size]; omega
        omega
      have hkp_in : patKeyPtrs args.b d e args.n + j₀ < u.frontier := by
        rw [hp.1]
        have : patKeyPtrs args.b d e args.n + d ≤ args.b + patAllocSz d e args.n := by
          simp only [patKeyPtrs_addr, patAllocSz_size]; omega
        omega
      let u₀ : Memory.State :=
        ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + j₀) (patLbl args.b args.n l),
          u.frontier⟩
      have hp0 : PatPreserveAll args.b d e args.n u u₀ :=
        PatPreserveAll.ofWriteKeyPtr (b := args.b) (d := d) (e := e) (n := args.n) (by omega)
      have hu0_wf : Memory.WellFormed w u₀ := by
        refine ⟨hwf_u.1, fun a ↦ ?_⟩
        by_cases ha : a = patKeyPtrs args.b d e args.n + j₀
        · subst ha; simp only [u₀, Function.update_self]; exact hfit.of_le (by omega)
        · simp only [u₀, Function.update_of_ne ha]; exact hwf_u.2 a
      have hfr_u0 : u₀.frontier = s.frontier := (hp.trans hp0).1
      have hsrc_u0 : ∀ t < args.q, u₀.mem (patMatch args.b d e args.n src + t) =
          s.mem (patMatch args.b d e args.n src + t) := fun t ht ↦
        (hp.trans hp0).2.2.2.2.1 src hsrc_lt t (by omega)
      have hsrc_le : ∀ t < args.q, u₀.mem (patMatch args.b d e args.n src + t) ≤ args.n :=
        fun t ht ↦ by
          rw [hsrc_u0 t ht]; dsimp only [src, pivotSrcSlot]
          split_ifs
          · exact hms t ht
          · exact hm0 t ht
      have hsrc_end : patMatch args.b d e args.n src + args.q ≤ args.b + patAllocSz d e args.n := by
        have := patMatch_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n) hsrc_lt
        omega
      have hdisj : patLbl args.b args.n l + (args.n + args.q) ≤ patMatch args.b d e args.n src := by
        have := patLbl_end_le_patMatch (b := args.b) (d := d) (e := e) (n := args.n) (m := src)
          hl_lt
        omega
      obtain ⟨hv_f, hm_f, hval_f, hc_f⟩ := fillQueryFromMatchProg_spec (w := w) (s := u₀)
        ⟨patMatch args.b d e args.n src, patLbl args.b args.n l, args.n, args.q⟩
        (by dsimp only; rw [hfr_u0]; omega) (by dsimp only; rw [hfr_u0]; omega)
        (Or.inr (by dsimp only; exact hdisj)) hsrc_le hu0_wf
      dsimp only at hm_f hval_f hc_f
      let u₁ := (Memory.spec 0).clientState u₀
        (fillQueryFromMatchProg ⟨patMatch args.b d e args.n src, patLbl args.b args.n l,
          args.n, args.q⟩)
      have hwf1 : Memory.WellFormed w u₁ := wellFormed_clientState _ hu0_wf hv_f
      have hp1 : PatPreserveAll args.b d e args.n s u₁ :=
        (hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl_lt hq hm_f)
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u
            (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot (args, j₀))) := by
        unfold prepPivotKeyStep; dsimp only
        refine validHistory_read_bind (by rw [hp.1]; exact hlb.1) ?_
        by_cases hjp : j₀ = pivot
        · simp only [hjp, ↓reduceIte]
          have hl_eq : l = pivotFunc := by dsimp only [l, pivotKeyFunc]; simp [hjp]
          have hs_eq : src = srcPivot := by dsimp only [src, pivotSrcSlot]; simp [hjp]
          refine validHistory_write_bind (by simpa only [hjp] using hkp_in)
            (hfit.of_le (by rw [← hl_eq]; omega)) ?_
          let u₀' : Memory.State :=
            ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + pivot)
              (patLbl args.b args.n pivotFunc), u.frontier⟩
          have hv_f' : (Memory.spec w).ValidHistory u₀'
              ((Memory.spec w).clientHistory u₀'
                (fillQueryFromMatchProg ⟨patMatch args.b d e args.n srcPivot,
                  patLbl args.b args.n pivotFunc, args.n, args.q⟩)) := by
            simpa only [u₀', u₀, hjp, hl_eq, hs_eq] using hv_f
          exact validHistory_bind_step hv_f' (validHistory_pure w _ _)
        · simp only [hjp, ↓reduceIte]
          have hl_eq : l = baseFunc + j₀ := by dsimp only [l, pivotKeyFunc]; simp [hjp]
          have hs_eq : src = 0 := by dsimp only [src, pivotSrcSlot]; simp [hjp]
          refine validHistory_write_bind hkp_in (hfit.of_le (by rw [← hl_eq]; omega)) ?_
          let u₀' : Memory.State :=
            ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + j₀)
              (patLbl args.b args.n (baseFunc + j₀)), u.frontier⟩
          have hv_f' : (Memory.spec w).ValidHistory u₀'
              ((Memory.spec w).clientHistory u₀'
                (fillQueryFromMatchProg ⟨patMatch args.b d e args.n 0,
                  patLbl args.b args.n (baseFunc + j₀), args.n, args.q⟩)) := by
            simpa only [u₀', u₀, hl_eq, hs_eq] using hv_f
          exact validHistory_bind_step hv_f' (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u
          (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot (args, j₀)) = u₁ := by
        unfold prepPivotKeyStep; dsimp only [u₁, u₀]
        rw [clientState_bind_read]
        by_cases hjp : j₀ = pivot
        · simp only [hjp, ↓reduceIte, l, src, pivotKeyFunc, pivotSrcSlot]
          rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
            StateTransitionSpec.clientState_pure]
        · simp only [hjp, ↓reduceIte, l, src, pivotKeyFunc, pivotSrcSlot]
          rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
            StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult u
          (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot (args, j₀)) = j₀ + 1 := by
        unfold prepPivotKeyStep; dsimp only
        rw [clientResult_bind_read]
        split_ifs <;>
          rw [clientResult_bind_write, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost
          (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot (args, j₀)) u ≤
            3 * args.q + 2 := by
        unfold prepPivotKeyStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read]
        by_cases hjp : j₀ = pivot
        · simp only [hjp, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
            memoryCost_pure, Nat.add_zero]
          have hl_eq : l = pivotFunc := by dsimp only [l, pivotKeyFunc]; simp [hjp]
          have hs_eq : src = srcPivot := by dsimp only [src, pivotSrcSlot]; simp [hjp]
          have hc_f' : memoryCost (fillQueryFromMatchProg ⟨patMatch args.b d e args.n srcPivot,
              patLbl args.b args.n pivotFunc, args.n, args.q⟩)
              ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + pivot)
                (patLbl args.b args.n pivotFunc), u.frontier⟩ ≤ 3 * args.q := by
            simpa only [u₀, hjp, hl_eq, hs_eq] using hc_f
          omega
        · simp only [hjp, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
            memoryCost_pure, Nat.add_zero]
          have hl_eq : l = baseFunc + j₀ := by dsimp only [l, pivotKeyFunc]; simp [hjp]
          have hs_eq : src = 0 := by dsimp only [src, pivotSrcSlot]; simp [hjp]
          have hc_f' : memoryCost (fillQueryFromMatchProg ⟨patMatch args.b d e args.n 0,
              patLbl args.b args.n (baseFunc + j₀), args.n, args.q⟩)
              ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + j₀)
                (patLbl args.b args.n (baseFunc + j₀)), u.frontier⟩ ≤ 3 * args.q := by
            simpa only [u₀, hl_eq, hs_eq] using hc_f
          omega
      have hd1 : ∀ c < j₀ + 1,
          let lc := pivotKeyFunc baseFunc pivotFunc pivot c
          let srcc := pivotSrcSlot pivot srcPivot c
          u₁.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n lc ∧
          ∀ t < args.q, u₁.mem (patLbl args.b args.n lc + (args.n + t)) =
            if s.mem (patMatch args.b d e args.n srcc + t) = 0 then 0
            else s.mem (patLbl args.b args.n lc +
              (s.mem (patMatch args.b d e args.n srcc + t) - 1)) := by
        intro c hc
        have hkp_ge : patIsHeavyBase args.b d e args.n ≤ patKeyPtrs args.b d e args.n := by
          simp only [patIsHeavyBase_addr, patKeyPtrs_addr]; omega
        have hlbl_end := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n)
          hl_lt
        rcases eq_or_lt_of_le (show c ≤ j₀ by omega) with rfl | hlt
        · refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [hm_f.2 _ (Or.inr (by omega))]
            simp only [u₀, Function.update_self, l]
          · rw [hval_f t ht, hsrc_u0 t ht]
            split_ifs with hz
            · rfl
            · have hlt_m : s.mem (patMatch args.b d e args.n src + t) - 1 < args.n := by
                have := hsrc_le t ht; rw [hsrc_u0 t ht] at this; omega
              exact (hp.trans hp0).2.2.1 l hl_lt _ hlt_m
        · have hne_l : pivotKeyFunc baseFunc pivotFunc pivot c ≠ l :=
            hfunc_inj c (by omega) j₀ (by omega) (by omega)
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [hm_f.2 _ (Or.inr (by omega))]
            simp only [u₀, Function.update_of_ne (by omega :
              patKeyPtrs args.b d e args.n + c ≠ patKeyPtrs args.b d e args.n + j₀)]
            exact (hd c hlt).1
          · rw [hm_f.2 _ (by
              rcases patLbl_disjoint (b := args.b) (n := args.n) hne_l with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
            have hle_c := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n)
              (hfunc_lt c (by omega))
            simp only [u₀, Function.update_of_ne (by omega :
              patLbl args.b args.n (pivotKeyFunc baseFunc pivotFunc pivot c) + (args.n + t) ≠
                patKeyPtrs args.b d e args.n + j₀)]
            exact (hd c hlt).2 t ht
      obtain ⟨hv2, hp2, hd2, hc2⟩ := ih (j₀ + 1) u₁ (by omega) hp1 hwf1 hd1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args (k + 1) j₀ =
          (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot (args, j₀)).bind
            (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hmul : (k + 1) * (3 * args.q + 2) = k * (3 * args.q + 2) + (3 * args.q + 2) := by ring
      omega
  exact hloop d 0 s (by omega) (PatPreserveAll.refl _ _ _ _ _) hwf (fun _ h ↦ by omega)

private theorem prepPivot_lookupDValid {w d e baseFunc pivotFunc pivot srcPivot outSlot : ℕ}
    (hpv : PivotParamsValid d e baseFunc pivotFunc pivot srcPivot outSlot)
    (args : PatBatchArgs) {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hm0 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n)
    (hms : ∀ t < args.q, s.mem (patMatch args.b d e args.n srcPivot + t) ≤ args.n) :
    LookupDValid ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n outSlot, d, args.n, args.q⟩
      ((Memory.spec 0).clientState s
        (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0)) := by
  obtain ⟨_, hp1, hk1, _⟩ := prepPivot_spec hpv args hq hlb hwf hfit hm0 hms
  obtain ⟨_, hbf, hpf, _, _, hout_lt, _⟩ := hpv
  refine mk_lookupDValid hq hout_lt (by rw [hp1.1]; exact hlb.2.1) ?_
  intro c hc
  have hl_lt : pivotKeyFunc baseFunc pivotFunc pivot c < patNumFuncs d e := by
    dsimp only [pivotKeyFunc]; split_ifs <;> omega
  refine ⟨pivotKeyFunc baseFunc pivotFunc pivot c, hl_lt, (hk1 c hc).1, fun x hx ↦ ?_⟩
  by_cases hxn : x < args.n
  · rw [hp1.2.2.1 _ hl_lt x hxn]; exact hlb.2.2 _ hl_lt x hxn
  · have ht : x - args.n < args.q := by omega
    rw [show x = args.n + (x - args.n) by omega, (hk1 c hc).2 _ ht]
    split_ifs with hz
    · omega
    · apply hlb.2.2 _ hl_lt
      have : s.mem (patMatch args.b d e args.n (pivotSrcSlot pivot srcPivot c) + (x - args.n)) ≤
          args.n := by
        dsimp only [pivotSrcSlot]; split_ifs
        · exact hms _ ht
        · exact hm0 _ ht
      omega

/-- Full specification of `lookupPivotProg`. -/
theorem lookupPivotProg_spec {w d e baseFunc pivotFunc pivot srcPivot outSlot : ℕ}
    (hpv : PivotParamsValid d e baseFunc pivotFunc pivot srcPivot outSlot)
    (args : PatBatchArgs) {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hm0 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n)
    (hms : ∀ t < args.q, s.mem (patMatch args.b d e args.n srcPivot + t) ≤ args.n) :
    let s' := (Memory.spec 0).clientState s
      (lookupPivotProg d e baseFunc pivotFunc pivot srcPivot outSlot args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (lookupPivotProg d e baseFunc pivotFunc pivot srcPivot outSlot args)) ∧
    PatPreserveExcept args.b d e args.n outSlot s s' ∧
    (∀ t < args.q,
      s'.mem (patMatch args.b d e args.n outSlot + t) ≤ args.n ∧
      (s'.mem (patMatch args.b d e args.n outSlot + t) = 0 →
        ∀ p < args.n, ¬ ∀ c < d,
          let l := pivotKeyFunc baseFunc pivotFunc pivot c
          let src := pivotSrcSlot pivot srcPivot c
          s.mem (patLbl args.b args.n l + p) =
            if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
            else s.mem (patLbl args.b args.n l +
              (s.mem (patMatch args.b d e args.n src + t) - 1))) ∧
      (∀ p, s'.mem (patMatch args.b d e args.n outSlot + t) = p + 1 →
        p < args.n ∧ ∀ c < d,
          let l := pivotKeyFunc baseFunc pivotFunc pivot c
          let src := pivotSrcSlot pivot srcPivot c
          s.mem (patLbl args.b args.n l + p) =
            if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
            else s.mem (patLbl args.b args.n l +
              (s.mem (patMatch args.b d e args.n src + t) - 1)))) ∧
    memoryCost (lookupPivotProg d e baseFunc pivotFunc pivot srcPivot outSlot args) s ≤
      (35 * d + 6) * args.n + 3 * d := by
  obtain ⟨hv1, hp1, hk1, hc1⟩ := prepPivot_spec hpv args hq hlb hwf hfit hm0 hms
  let s₁ := (Memory.spec 0).clientState s
    (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
  have hldv := prepPivot_lookupDValid hpv args hq hlb hwf hfit hm0 hms
  have h2n_fit : Fits w (args.n + args.q) := hfit.of_le (by
    have := two_mul_le_patAllocSz d e args.n; omega)
  obtain ⟨hv2, hfr2, hmem2, hres2, hc2⟩ := lookupDProg_spec (w := w) (s := s₁)
    ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n outSlot, d, args.n, args.q⟩
    hldv hwf1 h2n_fit
  dsimp only at hfr2 hmem2 hres2 hc2
  unfold lookupPivotProg
  refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
    by rw [StateTransitionSpec.clientState_bind]
       exact hp1.transExcept (lookupD_preserveExcept hq hpv.2.2.2.2.2.1 hfr2 hmem2), ?_, ?_⟩
  · intro t ht
    rw [StateTransitionSpec.clientState_bind]
    have hkeq : ∀ p < args.n, ∀ c < d,
        (s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + (args.n + t)) =
          s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + p)) ↔
        (s.mem (patLbl args.b args.n (pivotKeyFunc baseFunc pivotFunc pivot c) + p) =
          if s.mem (patMatch args.b d e args.n (pivotSrcSlot pivot srcPivot c) + t) = 0 then 0
          else s.mem (patLbl args.b args.n (pivotKeyFunc baseFunc pivotFunc pivot c) +
            (s.mem (patMatch args.b d e args.n (pivotSrcSlot pivot srcPivot c) + t) - 1))) := by
      intro p hp c hc
      have hl_lt : pivotKeyFunc baseFunc pivotFunc pivot c < patNumFuncs d e := by
        obtain ⟨_, hbf, hpf, _⟩ := hpv; dsimp only [pivotKeyFunc]; split_ifs <;> omega
      rw [(hk1 c hc).1, (hk1 c hc).2 t ht, hp1.2.2.1 _ hl_lt p hp, eq_comm]
    obtain ⟨h0, h1⟩ := hres2 t ht
    have hle : ((Memory.spec 0).clientState s₁
        (lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
          patKeyPtrs args.b d e args.n, patMatch args.b d e args.n outSlot, d, args.n,
          args.q⟩)).mem (patMatch args.b d e args.n outSlot + t) ≤ args.n := by
      cases hval : ((Memory.spec 0).clientState s₁
          (lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n,
            patCnt args.b d e args.n, patKeyPtrs args.b d e args.n,
            patMatch args.b d e args.n outSlot, d, args.n, args.q⟩)).mem
          (patMatch args.b d e args.n outSlot + t) with
      | zero => exact Nat.zero_le _
      | succ p => exact (h1 p hval).1
    exact ⟨hle, fun hz p hp hall ↦ h0 hz p hp (fun c hc ↦ (hkeq p hp c hc).mpr (hall c hc)),
      fun p hp ↦ ⟨(h1 p hp).1, fun c hc ↦ (hkeq p (h1 p hp).1 c hc).mp ((h1 p hp).2 c hc)⟩⟩
  · rw [memoryCost_bind']
    change memoryCost
        (iterate (prepPivotKeyStep d e baseFunc pivotFunc pivot srcPivot) args d 0) s +
      memoryCost (lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n,
        patCnt args.b d e args.n, patKeyPtrs args.b d e args.n,
        patMatch args.b d e args.n outSlot, d, args.n, args.q⟩) s₁ ≤ _
    have hmul1 : d * (3 * args.q + 2) ≤ 3 * d * args.n + 2 * d := by nlinarith
    have hmul2 : (14 * d + 3) * args.q ≤ (14 * d + 3) * args.n := Nat.mul_le_mul_left _ hq
    nlinarith

/-- Named precondition for `lookupPivotProg_realizesBounded`. -/
@[expose] def LookupPivotPre (d e baseFunc pivotFunc pivot srcPivot outSlot w : ℕ)
    (args : PatBatchArgs) (s : Memory.State) : Prop :=
  PivotParamsValid d e baseFunc pivotFunc pivot srcPivot outSlot ∧
  args.q ≤ args.n ∧
  PatLblsBounded args.b d e args.n s ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n srcPivot + t) ≤ args.n)

theorem lookupPivotProg_realizesBounded (dim e baseFunc pivotFunc pivot srcPivot outSlot : ℕ) :
    RealizesBounded .exact
      (lookupPivotProg dim e baseFunc pivotFunc pivot srcPivot outSlot)
      WordEncoding.encode WordEncoding.encode
      (LookupPivotPre dim e baseFunc pivotFunc pivot srcPivot outSlot)
      (fun _ _ ↦ 0) := by
  have hfm := fillQueryFromMatchProg_realizesBounded
  have hld := lookupDProg_realizesBounded
  unfold lookupPivotProg
  realize
  · have h2d := two_mul_le_patNumFuncs dim e
    exact h.2.2.2.1.of_le (by simp only [patAllocSz_size]; omega)
  · obtain ⟨hpv, hq, hlb, hfit, hm0, hms⟩ := h
    obtain ⟨hd2, hbf, hpf, _, hsp_lt, hout_lt, hpiv_lt⟩ := hpv
    have hfr := hlb.2.1
    refine iterationSafe_of_stepInv _ _ w _
      (fun k j u ↦ j + k = dim ∧ PatPreserveAll d.b dim e d.n s u ∧ Memory.WellFormed w u)
      (fun k j u ⟨hjk, hp, hwfu⟩ ↦ ?_) ⟨by omega, PatPreserveAll.refl _ _ _ _ _, hmem⟩
    have hl_le : ∀ l < patNumFuncs dim e, patLbl d.b d.n l + 2 * d.n ≤
        d.b + patAllocSz dim e d.n := fun l hl ↦ by
      have h1 := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl
      have h2 : patIsHeavyBase d.b dim e d.n ≤ d.b + patAllocSz dim e d.n := by
        simp only [patIsHeavyBase_addr, patAllocSz_size]; omega
      omega
    have hkp_end : patKeyPtrs d.b dim e d.n + dim ≤ d.b + patAllocSz dim e d.n := by
      simp only [patKeyPtrs_addr, patAllocSz_size]; omega
    have hm0_end : patMatch d.b dim e d.n 0 + d.q ≤ d.b + patAllocSz dim e d.n := by
      have := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) (m := 0)
        (by simp only [patCardOf_val]; omega)
      omega
    have hms_end : patMatch d.b dim e d.n srcPivot + d.q ≤ d.b + patAllocSz dim e d.n := by
      have := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) hsp_lt
      omega
    have hbf_lt : baseFunc + j < patNumFuncs dim e := by omega
    have hstep_b : ∀ (l src : ℕ) (hl : l < patNumFuncs dim e) (hsrc : src < patCardOf dim e)
        (hm_le : ∀ t < d.q, s.mem (patMatch d.b dim e d.n src + t) ≤ d.n),
        let u₀ : Memory.State :=
          ⟨Function.update u.mem (patKeyPtrs d.b dim e d.n + j) (patLbl d.b d.n l),
            u.frontier⟩
        PatPreserveAll d.b dim e d.n s
          ((Memory.spec 0).clientState u₀
            (fillQueryFromMatchProg ⟨patMatch d.b dim e d.n src, patLbl d.b d.n l,
              d.n, d.q⟩)) ∧
        Memory.WellFormed w
          ((Memory.spec 0).clientState u₀
            (fillQueryFromMatchProg ⟨patMatch d.b dim e d.n src, patLbl d.b d.n l,
              d.n, d.q⟩)) := by
      intro l src hl hsrc hm_le u₀
      have hp0 : PatPreserveAll d.b dim e d.n u u₀ :=
        PatPreserveAll.ofWriteKeyPtr (b := d.b) (d := dim) (e := e) (n := d.n) (by omega)
      have hwf0 : Memory.WellFormed w u₀ := by
        refine ⟨hwfu.1, fun a ↦ ?_⟩
        by_cases ha : a = patKeyPtrs d.b dim e d.n + j
        · subst ha; simp only [u₀, Function.update_self]
          exact hfit.of_le (by have := hl_le l hl; omega)
        · simp only [u₀, Function.update_of_ne ha]; exact hwfu.2 a
      have hsrc_e := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) hsrc
      have hdisj := patLbl_end_le_patMatch (b := d.b) (d := dim) (e := e) (n := d.n) (m := src) hl
      obtain ⟨hv_f, hm_f, _, _⟩ := fillQueryFromMatchProg_spec (w := w) (s := u₀)
        ⟨patMatch d.b dim e d.n src, patLbl d.b d.n l, d.n, d.q⟩
        (by dsimp only; rw [(hp.trans hp0).1]; omega)
        (by dsimp only; rw [(hp.trans hp0).1]; have := hl_le l hl; omega)
        (Or.inr (by dsimp only; omega))
        (fun t ht ↦ by
          dsimp only at ht ⊢; rw [(hp.trans hp0).2.2.2.2.1 src hsrc t (by omega)]; exact hm_le t ht)
        hwf0
      exact ⟨(hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl hq hm_f),
        wellFormed_clientState _ hwf0 hv_f⟩
    have h2d := two_mul_le_patNumFuncs dim e
    dsimp only [prepPivotKeyStep]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with hjp
      · have hdisj := patLbl_end_le_patMatch (b := d.b) (d := dim) (e := e) (n := d.n)
          (m := srcPivot) hpf
        have hlbl_pf := hl_le _ hpf
        repeat' apply And.intro
        all_goals first
          | omega
          | exact hfit.of_le (by
              simp only [patKeyPtrs_addr, patMatch_addr, patLbl_addr, patAllocSz_size] at *; omega)
          | (intro t ht
             have hp0 := PatPreserveAll.ofWriteKeyPtr (b := d.b) (d := dim) (e := e)
               (n := d.n) (v := patLbl d.b d.n pivotFunc) (s := u) (by omega : j < dim)
             have := (hp.trans hp0).2.2.2.2.1 srcPivot hsp_lt t (by omega)
             dsimp only at this; rw [this]; exact hms t ht)
      · have hdisj := patLbl_end_le_patMatch (b := d.b) (d := dim) (e := e) (n := d.n)
          (m := 0) hbf_lt
        have hlbl_bf := hl_le _ hbf_lt
        repeat' apply And.intro
        all_goals first
          | omega
          | exact hfit.of_le (by
              simp only [patKeyPtrs_addr, patMatch_addr, patLbl_addr, patAllocSz_size] at *; omega)
          | (intro t ht
             have hp0 := PatPreserveAll.ofWriteKeyPtr (b := d.b) (d := dim) (e := e)
               (n := d.n) (v := patLbl d.b d.n (baseFunc + j)) (s := u)
               (by omega : j < dim)
             have := (hp.trans hp0).2.2.2.2.1 0 (by simp only [patCardOf_val]; omega) t
               (by omega)
             dsimp only at this; rw [this]; exact hm0 t ht)
    · rw [clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure] <;> omega
    · rw [clientState_bind_read]
      split_ifs with hjp
      · rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        exact hstep_b pivotFunc srcPivot hpf hsp_lt hms
      · rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        exact hstep_b (baseFunc + j) 0 hbf_lt (by simp only [patCardOf_val]; omega) hm0
  all_goals first
    | exact prepPivot_lookupDValid h.1 d h.2.1 h.2.2.1 hmem h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    | (have hq := h.2.1
       have hout_lt := h.1.2.2.2.2.2.1
       have h2d := two_mul_le_patNumFuncs dim e
       have ho := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) hout_lt
       exact h.2.2.2.1.of_le (by
         simp only [patAllocSz_size, patMatch_addr, patKeyPtrs_addr, patCnt_addr,
           patTmp2_addr, patArr_addr] at *
         omega))

/-! ### Simplex Vertices (`v = 1, …, d - 1`) Batched Lookup (`lookupSimplexVertsProg`) -/

/-- Resolve simplex vertices `1 .. k` (match slots `2 .. k + 1`). -/
def lookupSimplexVertsAux (d e : ℕ) : ℕ → PatBatchArgs → Memory.Prog Unit
  | 0, _ => pure ()
  | k + 1, args => do
      lookupSimplexVertsAux d e k args
      lookupPivotProg d e 0 (2 * d - 1) (k + 1) 1 (k + 2) args

/-- Resolve all remaining simplex vertices `v = 1, …, d - 1` into match slots `2 .. d`. -/
@[expose] def lookupSimplexVertsProg (d e : ℕ) (args : PatBatchArgs) : Memory.Prog Unit :=
  lookupSimplexVertsAux d e (d - 1) args

theorem lookupSimplexVertsProg_eq (d e : ℕ) (args : PatBatchArgs) :
    lookupSimplexVertsProg d e args = lookupSimplexVertsAux d e (d - 1) args := rfl

theorem lookupSimplexVertsAux_spec {w d e : ℕ} (hd2 : 2 ≤ d) :
    ∀ k, k ≤ d - 1 → ∀ (args : PatBatchArgs) {s : Memory.State},
      args.q ≤ args.n →
      PatLblsBounded args.b d e args.n s →
      Memory.WellFormed w s →
      Fits w (args.b + patAllocSz d e args.n) →
      (∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n) →
      (∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n) →
      let s' := (Memory.spec 0).clientState s (lookupSimplexVertsAux d e k args)
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (lookupSimplexVertsAux d e k args)) ∧
      PatPreserveExceptRange args.b d e args.n 2 (k + 2) s s' ∧
      (∀ v, 1 ≤ v → v ≤ k → ∀ t < args.q,
        s'.mem (patMatch args.b d e args.n (v + 1) + t) ≤ args.n ∧
        (s'.mem (patMatch args.b d e args.n (v + 1) + t) = 0 →
          ∀ p < args.n, ¬ ∀ c < d,
            let l := pivotKeyFunc 0 (2 * d - 1) v c
            let src := pivotSrcSlot v 1 c
            s.mem (patLbl args.b args.n l + p) =
              if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
              else s.mem (patLbl args.b args.n l +
                (s.mem (patMatch args.b d e args.n src + t) - 1))) ∧
        (∀ p, s'.mem (patMatch args.b d e args.n (v + 1) + t) = p + 1 →
          p < args.n ∧ ∀ c < d,
            let l := pivotKeyFunc 0 (2 * d - 1) v c
            let src := pivotSrcSlot v 1 c
            s.mem (patLbl args.b args.n l + p) =
              if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
              else s.mem (patLbl args.b args.n l +
                (s.mem (patMatch args.b d e args.n src + t) - 1)))) ∧
      memoryCost (lookupSimplexVertsAux d e k args) s ≤ k * ((35 * d + 6) * args.n + 3 * d) := by
  intro k; induction k with
  | zero =>
    intro _ args s _ _ _ _ _ _
    exact ⟨validHistory_pure w s _, PatPreserveExceptRange.refl _ _ _ _ _ _ _,
      fun _ h1 h2 ↦ by omega, by simp [lookupSimplexVertsAux]⟩
  | succ k ih =>
    intro hk args s hq hlb hwf hfit hm0 hm1
    obtain ⟨hv1, hp1, hres1, hc1⟩ := ih (by omega) args hq hlb hwf hfit hm0 hm1
    let s₁ := (Memory.spec 0).clientState s (lookupSimplexVertsAux d e k args)
    have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
    have hlb1 : PatLblsBounded args.b d e args.n s₁ := hp1.preserves_lblsBounded hlb
    have hs1_m0 : ∀ t < args.q, s₁.mem (patMatch args.b d e args.n 0 + t) =
        s.mem (patMatch args.b d e args.n 0 + t) := fun t ht ↦
      hp1.2.2.2.2.1 0 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)
    have hs1_m1 : ∀ t < args.q, s₁.mem (patMatch args.b d e args.n 1 + t) =
        s.mem (patMatch args.b d e args.n 1 + t) := fun t ht ↦
      hp1.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)
    have hpv : PivotParamsValid d e 0 (2 * d - 1) (k + 1) 1 (k + 2) :=
      ⟨hd2, by have := two_mul_le_patNumFuncs d e; omega,
        by have := two_mul_le_patNumFuncs d e; omega,
        fun j hj _ ↦ by omega, by simp only [patCardOf_val]; omega,
        by simp only [patCardOf_val]; omega, by omega⟩
    obtain ⟨hv2, hp2, hres2, hc2⟩ := lookupPivotProg_spec hpv args (s := s₁) hq hlb1 hwf1 hfit
      (fun t ht ↦ by rw [hs1_m0 t ht]; exact hm0 t ht)
      (fun t ht ↦ by rw [hs1_m1 t ht]; exact hm1 t ht)
    unfold lookupSimplexVertsAux
    refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
      by rw [StateTransitionSpec.clientState_bind]
         exact (hp1.mono le_rfl (by omega)).trans (hp2.toRange.mono (by omega) le_rfl), ?_, ?_⟩
    · intro v hv1' hvk t ht
      rw [StateTransitionSpec.clientState_bind]
      rcases eq_or_lt_of_le hvk with rfl | hlt
      · obtain ⟨hle, h0, h1⟩ := hres2 t ht
        have hkeq : ∀ p < args.n, ∀ c < d,
            (s₁.mem (patLbl args.b args.n (pivotKeyFunc 0 (2 * d - 1) (k + 1) c) + p) =
              if s₁.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) = 0 then 0
              else s₁.mem (patLbl args.b args.n (pivotKeyFunc 0 (2 * d - 1) (k + 1) c) +
                (s₁.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) - 1))) ↔
            (s.mem (patLbl args.b args.n (pivotKeyFunc 0 (2 * d - 1) (k + 1) c) + p) =
              if s.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) = 0 then 0
              else s.mem (patLbl args.b args.n (pivotKeyFunc 0 (2 * d - 1) (k + 1) c) +
                (s.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) - 1))) := by
          intro p hp c hc
          have hl_lt : pivotKeyFunc 0 (2 * d - 1) (k + 1) c < patNumFuncs d e := by
            have := two_mul_le_patNumFuncs d e; dsimp only [pivotKeyFunc]; split_ifs <;> omega
          have hsrc_eq : s₁.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) =
              s.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) := by
            dsimp only [pivotSrcSlot]; split_ifs
            · exact hs1_m1 t ht
            · exact hs1_m0 t ht
          have hsrc_le : s.mem (patMatch args.b d e args.n (pivotSrcSlot (k + 1) 1 c) + t) ≤
              args.n := by
            dsimp only [pivotSrcSlot]; split_ifs
            · exact hm1 t ht
            · exact hm0 t ht
          rw [hp1.2.2.1 _ hl_lt p hp, hsrc_eq]
          split_ifs with hz
          · rfl
          · rw [hp1.2.2.1 _ hl_lt _ (by omega)]
        exact ⟨hle, fun hz p hp hall ↦ h0 hz p hp (fun c hc ↦ (hkeq p hp c hc).mpr (hall c hc)),
          fun p hp ↦ let ⟨hp_lt, hall⟩ := h1 p hp
            ⟨hp_lt, fun c hc ↦ (hkeq p hp_lt c hc).mp (hall c hc)⟩⟩
      · have hpres : ((Memory.spec 0).clientState s₁
            (lookupPivotProg d e 0 (2 * d - 1) (k + 1) 1 (k + 2) args)).mem
            (patMatch args.b d e args.n (v + 1) + t) =
            s₁.mem (patMatch args.b d e args.n (v + 1) + t) :=
          hp2.2.2.2.2.1 (v + 1) (by simp only [patCardOf_val]; omega) (by omega) t (by omega)
        rw [hpres]; exact hres1 v hv1' (by omega) t ht
    · rw [memoryCost_bind']
      change memoryCost (lookupSimplexVertsAux d e k args) s +
        memoryCost (lookupPivotProg d e 0 (2 * d - 1) (k + 1) 1 (k + 2) args) s₁ ≤ _
      have : (k + 1) * ((35 * d + 6) * args.n + 3 * d) =
          k * ((35 * d + 6) * args.n + 3 * d) + ((35 * d + 6) * args.n + 3 * d) := by ring
      omega

/-- Named precondition for `lookupSimplexVertsProg_realizesBounded`. -/
@[expose] def LookupSimplexVertsPre (d e w : ℕ) (args : PatBatchArgs) (s : Memory.State) : Prop :=
  2 ≤ d ∧ args.q ≤ args.n ∧
  PatLblsBounded args.b d e args.n s ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n 0 + t) ≤ args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n)

private theorem lookupSimplexVertsAux_realizesBounded (dim e : ℕ) :
    ∀ k, k ≤ dim - 1 →
      RealizesBounded .exact (lookupSimplexVertsAux dim e k)
        WordEncoding.encode WordEncoding.encode (LookupSimplexVertsPre dim e) (fun _ _ ↦ 0) := by
  intro k; induction k with
  | zero =>
    intro _
    rw [show lookupSimplexVertsAux dim e 0 = fun _ ↦ pure () from funext fun _ ↦ rfl]
    realize
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hpiv := lookupPivotProg_realizesBounded dim e 0 (2 * dim - 1) (k + 1) 1 (k + 2)
    rw [show lookupSimplexVertsAux dim e (k + 1) = fun args ↦ do
        lookupSimplexVertsAux dim e k args
        lookupPivotProg dim e 0 (2 * dim - 1) (k + 1) 1 (k + 2) args from funext fun _ ↦ rfl]
    realize
    · exact h
    · obtain ⟨hd2, hq, hlb, hfit, hm0, hm1⟩ := h
      obtain ⟨_, hp1, _, _⟩ :=
        lookupSimplexVertsAux_spec hd2 k (by omega) d hq hlb hmem hfit hm0 hm1
      refine ⟨⟨hd2, by have := two_mul_le_patNumFuncs dim e; omega,
          by have := two_mul_le_patNumFuncs dim e; omega, fun j hj _ ↦ by omega,
          by simp only [patCardOf_val]; omega, by simp only [patCardOf_val]; omega, by omega⟩,
        hq, hp1.preserves_lblsBounded hlb, hfit, ?_, ?_⟩
      · intro t ht
        rw [hp1.2.2.2.2.1 0 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)]
        exact hm0 t ht
      · intro t ht
        rw [hp1.2.2.2.2.1 1 (by simp only [patCardOf_val]; omega) (Or.inl (by omega)) t (by omega)]
        exact hm1 t ht

theorem lookupSimplexVertsProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (lookupSimplexVertsProg dim e)
      WordEncoding.encode WordEncoding.encode (LookupSimplexVertsPre dim e) (fun _ _ ↦ 0) :=
  lookupSimplexVertsAux_realizesBounded dim e (dim - 1) le_rfl

/-! ### Extra Pattern Points (`idx = 0, …, e - 1`) Batched Lookup (`lookupExtrasProg`) -/

/-- Resolve extra pattern points from `extraAR` starting at index `idx` (match slots
`d + 1 + idx .. d + idx + extraAR.length`). -/
def lookupExtrasAux (d e : ℕ) : ℕ → List (ℕ × ℕ) → PatBatchArgs → Memory.Prog Unit
  | _, [], _ => pure ()
  | idx, (a, r) :: rest, args => do
      lookupPivotProg d e (2 * d + idx * d) (2 * d + idx * d + r) r (a + 1) (d + 1 + idx) args
      lookupExtrasAux d e (idx + 1) rest args

/-- Resolve all `e` extra pattern points into match slots `d + 1 .. d + e`. -/
@[expose] def lookupExtrasProg (d e : ℕ) (extraAR : List (ℕ × ℕ)) (args : PatBatchArgs) :
    Memory.Prog Unit :=
  lookupExtrasAux d e 0 extraAR args

theorem lookupExtrasProg_eq (d e : ℕ) (extraAR : List (ℕ × ℕ)) (args : PatBatchArgs) :
    lookupExtrasProg d e extraAR args = lookupExtrasAux d e 0 extraAR args := rfl

/-- Static validity of the compile-time `(a, r)` pair list for extra pattern points. -/
@[expose] def ExtraARValid (d : ℕ) (extraAR : List (ℕ × ℕ)) : Prop :=
  ∀ ar ∈ extraAR, ar.1 < 2 ∧ ar.2 < d ∧ ar.1 ≠ ar.2

theorem lookupExtrasAux_spec {w d e : ℕ} (hd2 : 2 ≤ d) :
    ∀ (rest : List (ℕ × ℕ)) (idx : ℕ),
      idx + rest.length ≤ e →
      ExtraARValid d rest →
      ∀ (args : PatBatchArgs) {s : Memory.State},
        args.q ≤ args.n →
        PatLblsBounded args.b d e args.n s →
        Memory.WellFormed w s →
        Fits w (args.b + patAllocSz d e args.n) →
        (∀ m < 3, ∀ t < args.q, s.mem (patMatch args.b d e args.n m + t) ≤ args.n) →
        let s' := (Memory.spec 0).clientState s (lookupExtrasAux d e idx rest args)
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (lookupExtrasAux d e idx rest args)) ∧
        PatPreserveExceptRange args.b d e args.n (d + 1 + idx) (d + 1 + idx + rest.length) s s' ∧
        (∀ (j : ℕ) (hj : j < rest.length), ∀ t < args.q,
          let a := (rest[j]'hj).1
          let r := (rest[j]'hj).2
          let baseF := 2 * d + (idx + j) * d
          s'.mem (patMatch args.b d e args.n (d + 1 + idx + j) + t) ≤ args.n ∧
          (s'.mem (patMatch args.b d e args.n (d + 1 + idx + j) + t) = 0 →
            ∀ p < args.n, ¬ ∀ c < d,
              let src := pivotSrcSlot r (a + 1) c
              s.mem (patLbl args.b args.n (baseF + c) + p) =
                if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
                else s.mem (patLbl args.b args.n (baseF + c) +
                  (s.mem (patMatch args.b d e args.n src + t) - 1))) ∧
          (∀ p, s'.mem (patMatch args.b d e args.n (d + 1 + idx + j) + t) = p + 1 →
            p < args.n ∧ ∀ c < d,
              let src := pivotSrcSlot r (a + 1) c
              s.mem (patLbl args.b args.n (baseF + c) + p) =
                if s.mem (patMatch args.b d e args.n src + t) = 0 then 0
                else s.mem (patLbl args.b args.n (baseF + c) +
                  (s.mem (patMatch args.b d e args.n src + t) - 1)))) ∧
        memoryCost (lookupExtrasAux d e idx rest args) s ≤
          rest.length * ((35 * d + 6) * args.n + 3 * d) := by
  intro rest; induction rest with
  | nil =>
    intro idx _ _ args s _ _ _ _ _
    exact ⟨validHistory_pure w s _, PatPreserveExceptRange.refl _ _ _ _ _ _ _,
      fun _ hj ↦ by simp at hj, by simp [lookupExtrasAux]⟩
  | cons ar rest ih =>
    intro idx hle hvalid args s hq hlb hwf hfit hm012
    rcases ar with ⟨a, r⟩
    have har : a < 2 ∧ r < d ∧ a ≠ r := hvalid (a, r) (by simp)
    have hrest_v : ExtraARValid d rest := fun x hx ↦ hvalid x (by simp [hx])
    have hpv : PivotParamsValid d e (2 * d + idx * d) (2 * d + idx * d + r) r (a + 1)
        (d + 1 + idx) := by
      have hmul : (idx + 1) * d ≤ e * d := Nat.mul_le_mul_right d (by simp at hle; omega)
      refine ⟨hd2, by simp only [patNumFuncs_val]; nlinarith,
        by simp only [patNumFuncs_val]; nlinarith, fun j hj hne ↦ by omega,
        by simp only [patCardOf_val]; omega,
        by simp only [patCardOf_val]; simp at hle; omega, har.2.1⟩
    obtain ⟨hv1, hp1, hres1, hc1⟩ := lookupPivotProg_spec hpv args (s := s) hq hlb hwf hfit
      (hm012 0 (by omega)) (hm012 (a + 1) (by omega))
    let s₁ := (Memory.spec 0).clientState s
      (lookupPivotProg d e (2 * d + idx * d) (2 * d + idx * d + r) r (a + 1) (d + 1 + idx) args)
    have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
    have hlb1 : PatLblsBounded args.b d e args.n s₁ := hp1.preserves_lblsBounded hlb
    have hs1_m : ∀ m < 3, ∀ t < args.q, s₁.mem (patMatch args.b d e args.n m + t) =
        s.mem (patMatch args.b d e args.n m + t) := fun m hm t ht ↦
      hp1.2.2.2.2.1 m (by simp only [patCardOf_val]; omega) (by omega) t (by omega)
    obtain ⟨hv2, hp2, hres2, hc2⟩ := ih (idx + 1) (by simp at hle; omega) hrest_v args (s := s₁)
      hq hlb1 hwf1 hfit (fun m hm t ht ↦ by rw [hs1_m m hm t ht]; exact hm012 m hm t ht)
    unfold lookupExtrasAux
    refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
      by rw [StateTransitionSpec.clientState_bind]
         exact (hp1.toRange.mono le_rfl (by simp)).trans
           (hp2.mono (by omega) (by simp; omega)), ?_, ?_⟩
    · intro j hj t ht
      rw [StateTransitionSpec.clientState_bind]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have hpres : ((Memory.spec 0).clientState s₁ (lookupExtrasAux d e (idx + 1) rest args)).mem
            (patMatch args.b d e args.n (d + 1 + idx) + t) =
            s₁.mem (patMatch args.b d e args.n (d + 1 + idx) + t) :=
          hp2.2.2.2.2.1 (d + 1 + idx) (by simp only [patCardOf_val]; simp at hle; omega)
            (Or.inl (by omega)) t (by omega)
        rw [hpres]
        have hkf : ∀ c, pivotKeyFunc (2 * d + idx * d) (2 * d + idx * d + r) r c =
            2 * d + idx * d + c := fun c ↦ by
          dsimp only [pivotKeyFunc]; split_ifs with hcr
          · subst hcr; rfl
          · rfl
        simpa only [hkf] using hres1 t ht
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj' : j < rest.length := by simpa using hj
        have hidx_eq : d + 1 + idx + (j + 1) = d + 1 + (idx + 1) + j := by omega
        have hbase_eq : 2 * d + (idx + (j + 1)) * d = 2 * d + (idx + 1 + j) * d := by ring
        rw [hidx_eq, hbase_eq]
        obtain ⟨hle', h0, h1⟩ := hres2 j hj' t ht
        have har' := hrest_v (rest[j]'hj') (List.getElem_mem hj')
        have hkeq : ∀ p < args.n, ∀ c < d,
            (s₁.mem (patLbl args.b args.n (2 * d + (idx + 1 + j) * d + c) + p) =
              if s₁.mem (patMatch args.b d e args.n
                  (pivotSrcSlot (rest[j]'hj').2 ((rest[j]'hj').1 + 1) c) + t) = 0 then 0
              else s₁.mem (patLbl args.b args.n (2 * d + (idx + 1 + j) * d + c) +
                (s₁.mem (patMatch args.b d e args.n
                  (pivotSrcSlot (rest[j]'hj').2 ((rest[j]'hj').1 + 1) c) + t) - 1))) ↔
            (s.mem (patLbl args.b args.n (2 * d + (idx + 1 + j) * d + c) + p) =
              if s.mem (patMatch args.b d e args.n
                  (pivotSrcSlot (rest[j]'hj').2 ((rest[j]'hj').1 + 1) c) + t) = 0 then 0
              else s.mem (patLbl args.b args.n (2 * d + (idx + 1 + j) * d + c) +
                (s.mem (patMatch args.b d e args.n
                  (pivotSrcSlot (rest[j]'hj').2 ((rest[j]'hj').1 + 1) c) + t) - 1))) := by
          intro p hp c hc
          have hmul : (idx + 1 + j + 1) * d ≤ e * d :=
            Nat.mul_le_mul_right d (by simp at hle; omega)
          have hl_lt : 2 * d + (idx + 1 + j) * d + c < patNumFuncs d e := by
            simp only [patNumFuncs_val]; nlinarith
          have hsrc_lt3 : pivotSrcSlot (rest[j]'hj').2 ((rest[j]'hj').1 + 1) c < 3 := by
            dsimp only [pivotSrcSlot]; split_ifs <;> omega
          rw [hp1.2.2.1 _ hl_lt p hp, hs1_m _ hsrc_lt3 t ht]
          split_ifs with hz
          · rfl
          · have hsrc_le := hm012 _ hsrc_lt3 t ht
            rw [hp1.2.2.1 _ hl_lt _ (by omega)]
        exact ⟨hle', fun hz p hp hall ↦ h0 hz p hp (fun c hc ↦ (hkeq p hp c hc).mpr (hall c hc)),
          fun p hp ↦ let ⟨hp_lt, hall⟩ := h1 p hp
            ⟨hp_lt, fun c hc ↦ (hkeq p hp_lt c hc).mp (hall c hc)⟩⟩
    · rw [memoryCost_bind']
      change memoryCost (lookupPivotProg d e (2 * d + idx * d) (2 * d + idx * d + r) r (a + 1)
          (d + 1 + idx) args) s +
        memoryCost (lookupExtrasAux d e (idx + 1) rest args) s₁ ≤ _
      simp only [List.length_cons]
      have : (rest.length + 1) * ((35 * d + 6) * args.n + 3 * d) =
          rest.length * ((35 * d + 6) * args.n + 3 * d) + ((35 * d + 6) * args.n + 3 * d) := by ring
      omega

/-- Named precondition for `lookupExtrasProg_realizesBounded`. -/
@[expose] def LookupExtrasPre (d e w : ℕ) (args : PatBatchArgs) (s : Memory.State) : Prop :=
  2 ≤ d ∧ args.q ≤ args.n ∧
  PatLblsBounded args.b d e args.n s ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ m < 3, ∀ t < args.q, s.mem (patMatch args.b d e args.n m + t) ≤ args.n)

private theorem lookupExtrasAux_realizesBounded (dim e : ℕ) :
    ∀ (rest : List (ℕ × ℕ)) (idx : ℕ),
      idx + rest.length ≤ e →
      ExtraARValid dim rest →
      RealizesBounded .exact (lookupExtrasAux dim e idx rest)
        WordEncoding.encode WordEncoding.encode (LookupExtrasPre dim e) (fun _ _ ↦ 0) := by
  intro rest; induction rest with
  | nil =>
    intro idx _ _
    rw [show lookupExtrasAux dim e idx [] = fun _ ↦ pure () from funext fun _ ↦ rfl]
    realize
  | cons ar rest ih =>
    intro idx hle hvalid
    rcases ar with ⟨a, r⟩
    have har : a < 2 ∧ r < dim ∧ a ≠ r := hvalid (a, r) (by simp)
    have hrest_v : ExtraARValid dim rest := fun x hx ↦ hvalid x (by simp [hx])
    have hpiv := lookupPivotProg_realizesBounded dim e (2 * dim + idx * dim)
      (2 * dim + idx * dim + r) r (a + 1) (dim + 1 + idx)
    have hnxt := ih (idx + 1) (by simp at hle; omega) hrest_v
    rw [show lookupExtrasAux dim e idx ((a, r) :: rest) = fun args ↦ do
        lookupPivotProg dim e (2 * dim + idx * dim) (2 * dim + idx * dim + r) r (a + 1)
          (dim + 1 + idx) args
        lookupExtrasAux dim e (idx + 1) rest args from funext fun _ ↦ rfl]
    realize
    · obtain ⟨hd2, hq, hlb, hfit, hm012⟩ := h
      have hmul : (idx + 1) * dim ≤ e * dim := Nat.mul_le_mul_right dim (by simp at hle; omega)
      rw [Nat.add_mul, one_mul] at hmul
      have hnf : patNumFuncs dim e = 2 * dim + e * dim := by simp only [patNumFuncs_val]; ring
      exact ⟨⟨hd2, by omega, by omega, fun j hj hne ↦ by omega,
          by simp only [patCardOf_val]; omega,
        by simp only [patCardOf_val]; simp at hle; omega, har.2.1⟩,
        hq, hlb, hfit, hm012 0 (by omega), hm012 (a + 1) (by omega)⟩
    · obtain ⟨hd2, hq, hlb, hfit, hm012⟩ := h
      have hmul : (idx + 1) * dim ≤ e * dim := Nat.mul_le_mul_right dim (by simp at hle; omega)
      rw [Nat.add_mul, one_mul] at hmul
      have hnf : patNumFuncs dim e = 2 * dim + e * dim := by simp only [patNumFuncs_val]; ring
      have hpv : PivotParamsValid dim e (2 * dim + idx * dim) (2 * dim + idx * dim + r) r (a + 1)
          (dim + 1 + idx) :=
        ⟨hd2, by omega, by omega, fun j hj hne ↦ by omega,
          by simp only [patCardOf_val]; omega,
        by simp only [patCardOf_val]; simp at hle; omega, har.2.1⟩
      obtain ⟨_, hp1, _, _⟩ := lookupPivotProg_spec hpv d hq hlb hmem hfit
        (hm012 0 (by omega)) (hm012 (a + 1) (by omega))
      refine ⟨hd2, hq, hp1.preserves_lblsBounded hlb, hfit, fun m hm t ht ↦ ?_⟩
      rw [hp1.2.2.2.2.1 m (by simp only [patCardOf_val]; omega) (by omega) t (by omega)]
      exact hm012 m hm t ht

theorem lookupExtrasProg_realizesBounded (dim e : ℕ) (extraAR : List (ℕ × ℕ))
    (hlen : extraAR.length ≤ e) (hvalid : ExtraARValid dim extraAR) :
    RealizesBounded .exact (lookupExtrasProg dim e extraAR)
      WordEncoding.encode WordEncoding.encode (LookupExtrasPre dim e) (fun _ _ ↦ 0) :=
  lookupExtrasAux_realizesBounded dim e extraAR 0 (by omega) hvalid

end Papers.arxiv_2112_14980
