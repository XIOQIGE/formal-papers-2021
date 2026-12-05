module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Khan, "Optimal Construction of
   Hierarchical Overlap Graphs", arXiv:2102.02873, https://arxiv.org/abs/2102.02873. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02873.WordRAMMarkHPop
public import Papers.arxiv_2102_02873.WordRAMBuildL
import Mathlib.Data.List.Infix
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Optimal `ℋ(P)` Marking (`markHOptProg`, `\label{alg:optHOG}`)

This module implements Phase 3 of the Word-RAM Hierarchical Overlap Graph construction:
iterative DFS execution of repaired Algorithm 3 (`markHOptProg`), certified by `realize` and
proven bit-for-bit equivalent to `markHOpt (trieWithRevChildren T) (lMemList T)` in at most
`18 * n + 29 * ‖P‖ + 3` memory operations (`O(‖P‖)` time and space, alphabet-independent).

## Main definitions

* `Papers.«arxiv-2102.02873».trieWithRevChildren`: valid `ACTrieRep α` whose child lists equal
  `revAdjList T.numStates T.parent` (matching the linked-list child order built in Phase 1).
* `Papers.«arxiv-2102.02873».DfsMarkState`: 3-word iterative DFS state `(sp, calSLen, sFree)`.
* `Papers.«arxiv-2102.02873».markHOptProg`, `MarkHOptSafe`: Word-RAM `Memory.Prog` and safety
  predicate for repaired Algorithm 3.

## Main results

* `Papers.«arxiv-2102.02873».trieWithRevChildren_valid`: `trieWithRevChildren T` preserves
  `ACTrieRep.Valid P`.
* `Papers.«arxiv-2102.02873».markHOptProg_realizes`: `Realizes .exact` certificate with zero
  residual work.
* `Papers.«arxiv-2102.02873».markHOptProg_spec`: exact `inH[u] = 1 ↔ T.str u ∈ hogVertices P`
  correctness and `≤ 18 * n + 29 * totalLen P + 3` memory-operation bound.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Child-list order matching Phase 1 (`trieWithRevChildren`) -/

/-- Replace the child-list order of `T` with `revAdjList T.numStates T.parent`, matching the
descending linked lists built by `buildRevAdjProg`. -/
abbrev trieWithRevChildren {α : Type*} (T : ACTrieRep α) : ACTrieRep α :=
  { T with children := revAdjList T.numStates T.parent }

theorem trieWithRevChildren_valid {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    (trieWithRevChildren T).Valid P where
  str_root := hT.str_root
  str_inj := hT.str_inj
  str_isNode := hT.str_isNode
  str_surj := hT.str_surj
  depth_eq := hT.depth_eq
  parent_root := hT.parent_root
  str_parent := hT.str_parent
  children_nodup u := revAdjList_nodup T.numStates T.parent u
  mem_children_iff u c := by
    change c ∈ revAdjList T.numStates T.parent u ↔ c ≠ T.root ∧ T.parent c = u
    rw [mem_revAdjList_iff]
    constructor
    · rintro ⟨hpos, hp⟩
      exact ⟨fun h => by rw [h] at hpos; exact Nat.lt_irrefl 0 hpos, hp⟩
    · rintro ⟨hne, hp⟩
      refine ⟨Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0), hp⟩
  str_fail := hT.str_fail
  isPat_iff := hT.isPat_iff

/-! ## Word-RAM iterative DFS for repaired Algorithm 3 -/

/-- Loop state for the iterative DFS in `markHOptProg`. -/
structure DfsMarkState where
  /-- Current DFS stack height (`sp > 0` while traversing). -/
  sp : ℕ
  /-- Current length of candidate list `𝒮`. -/
  calSLen : ℕ
  /-- Next free slot in stack arena `sNode`/`sPrev`. -/
  sFree : ℕ

/-- Faithful 3-word encoding of `DfsMarkState`. -/
word_enc_structure encDfsMarkState : DfsMarkState where
  sp : wordWords, calSLen : wordWords, sFree : wordWords

/-- Registered `WordEncoding` for `DfsMarkState`. -/
instance : WordEncoding DfsMarkState := ⟨3, encDfsMarkState⟩

private def dfsMarkStep (arg : MarkEnv × DfsMarkState) : Memory.Prog DfsMarkState := do
  let e := arg.1
  let st := arg.2
  let sp1 := st.sp - 1
  let c ← Memory.read (bDfsCur e.n + sp1)
  if 0 < c then do
    let nxt ← Memory.read (bCNext e.n + c)
    let pat ← Memory.read (bIsPat e.n + c)
    let lPtr ← Memory.read (bLHead e.n + c)
    let cHead ← Memory.read (bCHead e.n + c)
    Memory.write (bDfsCur e.n + sp1) nxt
    Memory.write (bDfsNode e.n + st.sp) c
    Memory.write (bDfsCur e.n + st.sp) cHead
    if pat = 0 then do
      let pr ← pushListProg ⟨e.n, e.m, c, lPtr, st.calSLen, st.sFree⟩
      pure ⟨st.sp + 1, pr.calSLen, pr.sFree⟩
    else do
      let k0 ← drainCalSProg ⟨e.n, e.m, st.calSLen⟩
      let pr ← pushListProg ⟨e.n, e.m, c, lPtr, k0, st.sFree⟩
      pure ⟨st.sp + 1, pr.calSLen, pr.sFree⟩
  else do
    let u ← Memory.read (bDfsNode e.n + sp1)
    if 0 < u then do
      let lPtr ← Memory.read (bLHead e.n + u)
      let pr ← popListProg ⟨e.n, e.m, lPtr, st.calSLen⟩
      pure ⟨sp1, pr.calSLen, st.sFree⟩
    else
      pure ⟨sp1, st.calSLen, st.sFree⟩

private abbrev DfsMarkStepSafe (w : ℕ) (arg : MarkEnv × DfsMarkState)
    (s : Memory.State) : Prop :=
  let e := arg.1
  let st := arg.2
  let sp1 := st.sp - 1
  let c := s.mem (bDfsCur e.n + sp1)
  0 < st.sp ∧ Fits w 17 ∧ Fits w (bDfsCur e.n + sp1) ∧
    (0 < c →
      let nxt := s.mem (bCNext e.n + c)
      let pat := s.mem (bIsPat e.n + c)
      let lPtr := s.mem (bLHead e.n + c)
      let cHead := s.mem (bCHead e.n + c)
      let s₁ : Memory.State :=
        ⟨Function.update (Function.update (Function.update s.mem
          (bDfsCur e.n + sp1) nxt) (bDfsNode e.n + st.sp) c) (bDfsCur e.n + st.sp) cHead,
          s.frontier⟩
      Fits w (bCNext e.n + c) ∧ Fits w (bIsPat e.n + c) ∧ Fits w (bLHead e.n + c) ∧
        Fits w (bCHead e.n + c) ∧ Fits w (bDfsNode e.n + st.sp) ∧ Fits w (bDfsCur e.n + st.sp) ∧
        Fits w (st.sp + 1) ∧
        (pat = 0 → PushListSafe w ⟨e.n, e.m, c, lPtr, st.calSLen, st.sFree⟩ s₁) ∧
        (pat ≠ 0 →
          DrainCalSSafe w ⟨e.n, e.m, st.calSLen⟩ s₁ ∧
            PushListSafe w
              ⟨e.n, e.m, c, lPtr,
                (Memory.spec 0).clientResult s₁ (drainCalSProg ⟨e.n, e.m, st.calSLen⟩), st.sFree⟩
              ((Memory.spec 0).clientState s₁ (drainCalSProg ⟨e.n, e.m, st.calSLen⟩)))) ∧
    (¬(0 < c) →
      let u := s.mem (bDfsNode e.n + sp1)
      Fits w (bDfsNode e.n + sp1) ∧
        (0 < u → Fits w (bLHead e.n + u) ∧
          PopListSafe w ⟨e.n, e.m, s.mem (bLHead e.n + u), st.calSLen⟩ s))

private theorem one_le_memoryCost_dfsMarkStep (arg : MarkEnv × DfsMarkState)
    (s : Memory.State) : 1 ≤ memoryCost (dfsMarkStep arg) s := by
  unfold dfsMarkStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem dfsMarkStep_realizes :
    Realizes .exact dfsMarkStep (appendWords encMarkEnv encDfsMarkState) encDfsMarkState
      DfsMarkStepSafe (fun _ _ => 0) := by
  unfold dfsMarkStep
  realize [drainCalSProg_realizes, pushListProg_realizes, popListProg_realizes]
  all_goals
    rcases h with ⟨hpos, h17, h1, hgt, hle⟩
    first
      | exact hpos
      | exact h17.of_le (by omega)
      | exact h1
      | (have hc := hgt (by omega); rcases hc with ⟨_, _, _, _, _, _, _, h0, hne⟩
         first
           | assumption
           | exact h0 (by assumption)
           | exact (hne (by assumption)).1
           | exact (hne (by assumption)).2)
      | (have hc := hle (by omega); rcases hc with ⟨hu1, hu2⟩
         first
           | exact hu1
           | exact (hu2 (by omega)).1
           | exact (hu2 (by omega)).2)

/-- Phase 3 Word-RAM program implementing repaired Algorithm 3 (`\label{alg:optHOG}`):
initializes `bInH`, initializes the root DFS frame, and executes the iterative DFS loop. -/
def markHOptProg (e : MarkEnv) : Memory.Prog DfsMarkState := do
  let _ ← initInHProg e.n
  let c0 ← Memory.read (bCHead e.n + 0)
  Memory.write (bDfsNode e.n + 0) 0
  Memory.write (bDfsCur e.n + 0) c0
  boundedWhile (fun _ (st : DfsMarkState) => 0 < st.sp) dfsMarkStep e (2 * e.n) ⟨1, 0, 1⟩

/-- Safety predicate for `markHOptProg`. -/
def MarkHOptSafe (w : ℕ) (e : MarkEnv) (s : Memory.State) : Prop :=
  let s_init := (Memory.spec 0).clientState s (initInHProg e.n)
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s_init.mem (bDfsNode e.n + 0) 0)
      (bDfsCur e.n + 0) (s_init.mem (bCHead e.n + 0)), s_init.frontier⟩
  InitInHSafe w e.n s ∧ Fits w 17 ∧ Fits w (bCHead e.n + 0) ∧ Fits w (bDfsNode e.n + 0) ∧
    Fits w (bDfsCur e.n + 0) ∧
    whileSafe (fun _ (st : DfsMarkState) => 0 < st.sp) dfsMarkStep DfsMarkStepSafe w e
      (2 * e.n) ⟨1, 0, 1⟩ s₁

/-- `realize` certificate for `markHOptProg`. -/
theorem markHOptProg_realizes :
    Realizes .exact markHOptProg encMarkEnv encDfsMarkState MarkHOptSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact markHOptProg encMarkEnv encDfsMarkState MarkHOptSafe
      (fun e s =>
        let s_init := (Memory.spec 0).clientState s (initInHProg e.n)
        let s₁ : Memory.State :=
          ⟨Function.update (Function.update s_init.mem (bDfsNode e.n + 0) 0)
            (bDfsCur e.n + 0) (s_init.mem (bCHead e.n + 0)), s_init.frontier⟩
        whileWork (fun _ (st : DfsMarkState) => 0 < st.sp) dfsMarkStep (fun _ _ => 0) e
          (2 * e.n) ⟨1, 0, 1⟩ s₁) := by
    unfold markHOptProg
    realize [initInHProg_realizes, dfsMarkStep_realizes]
    all_goals
      rcases h with ⟨hinit, h17, h1, h2, h3, h4⟩
      first
        | exact hinit
        | exact h17.of_le (by omega)
        | exact h1
        | exact h2
        | exact h3
        | (intro _
           refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h4
           intro _ _ _ hs
           exact hs)
  refine hraw.mono_mul 1 fun e s => ?_
  dsimp only
  let s_init := (Memory.spec 0).clientState s (initInHProg e.n)
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s_init.mem (bDfsNode e.n + 0) 0)
      (bDfsCur e.n + 0) (s_init.mem (bCHead e.n + 0)), s_init.frontier⟩
  have hw := whileWork_zero_le (guard := fun _ (st : DfsMarkState) => 0 < st.sp)
    (body := dfsMarkStep) one_le_memoryCost_dfsMarkStep e (2 * e.n) ⟨1, 0, 1⟩ s₁
  have hmc_eq : memoryCost (markHOptProg e) s =
      memoryCost (initInHProg e.n) s + 3 +
        memoryCost (boundedWhile (fun _ (st : DfsMarkState) => 0 < st.sp) dfsMarkStep e
          (2 * e.n) ⟨1, 0, 1⟩) s₁ := by
    unfold markHOptProg
    rw [memoryCost_bind']
    change memoryCost (initInHProg e.n) s +
      (1 + (1 + (1 + memoryCost (boundedWhile (fun _ (st : DfsMarkState) => 0 < st.sp)
        dfsMarkStep e (2 * e.n) ⟨1, 0, 1⟩) s₁))) = _
    omega
  change whileWork (fun _ (st : DfsMarkState) => 0 < st.sp) dfsMarkStep (fun _ _ => 0) e
    (2 * e.n) ⟨1, 0, 1⟩ s₁ ≤ 1 * memoryCost (markHOptProg e) s + 1
  omega

/-! ## Helper monotonicity lemmas for `calSPops` -/

private theorem OptMem.with_steps {n m sFree k : ℕ} {st : OptState n} {s : Memory.State}
    (h : OptMem n m sFree st s) : OptMem n m sFree { st with steps := k } s :=
  ⟨h.sFree_pos, h.sFree_le, h.calS_nodup, h.inS_iff, h.inH_eq, h.inS_eq, h.calS_mem, h.stk_mem⟩

/-! ## Exact specification of `markHOptProg` -/

/-- Single DFS enter step of `dfsMarkStep` on child `c`: advances the parent cursor, pushes `c`
onto the DFS stack, drains `calS` if `c` is a pattern node, and pushes `c` onto its suffix
stacks `L(c)`. -/
private theorem dfsMarkStep_enter_spec {α : Type*} {T : ACTrieRep α}
    {w m lBound : ℕ} (hlbd : lBound ≤ m)
    (c : Fin T.numStates) (hc_ne : c ≠ (trieWithRevChildren T).root) (hc_pos : 0 < c.val)
    (sp₀ cs_sFree : ℕ) (hsp1_lt : sp₀ + 1 < T.numStates)
    (st : OptState T.numStates) (s : Memory.State)
    (hcur_c : s.mem (bDfsCur T.numStates + sp₀) = c.val)
    (hnext_lt : s.mem (bCNext T.numStates + c.val) < T.numStates)
    (hhead_lt : s.mem (bCHead T.numStates + c.val) < T.numStates)
    (hpat_c : s.mem (bIsPat T.numStates + c.val) =
      if (trieWithRevChildren T).isPat c then 1 else 0)
    (hlmem_c : ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lBound s.mem
      (s.mem (bLHead T.numStates + c.val)) (lMemList T c))
    (hopt : OptMem T.numStates m cs_sFree st s)
    (hcap_c : cs_sFree + (lMemList T c).length ≤ m)
    (hfr : wsEnd T.numStates m ≤ s.frontier)
    (hfit_ws : Fits w (wsEnd T.numStates m + 1)) :
    let n := T.numStates
    let Tm := trieWithRevChildren T
    let e : MarkEnv := ⟨n, m⟩
    let st_enter := optStep Tm (lMemList T) st (.enter c)
    DfsMarkStepSafe w (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))) ∧
      memoryCost (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) s ≤
        8 + 5 * (st_enter.calSPops - st.calSPops) + 9 * (lMemList T c).length ∧
      (Memory.spec 0).clientResult s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) =
        ⟨sp₀ + 2, st_enter.calS.length, cs_sFree + (lMemList T c).length⟩ ∧
      let s₁ := (Memory.spec 0).clientState s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))
      s₁.frontier = s.frontier ∧
      (∀ z, ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
        z = bDfsCur n + sp₀ ∨ z = bDfsNode n + (sp₀ + 1) ∨
        z = bDfsCur n + (sp₀ + 1) ∨
        (bSNode n m ≤ z ∧ z < bSPrev n m + m)) → s₁.mem z = s.mem z) ∧
      s₁.mem (bDfsCur n + sp₀) = s.mem (bCNext n + c.val) ∧
      s₁.mem (bDfsNode n + (sp₀ + 1)) = c.val ∧
      s₁.mem (bDfsCur n + (sp₀ + 1)) = s.mem (bCHead n + c.val) ∧
      OptMem n m (cs_sFree + (lMemList T c).length) st_enter s₁ := by
  intro n Tm e st_enter
  have _ : n = T.numStates := rfl
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_node_addrs T.numStates
  have _ := layout_arena_addrs T.numStates m
  have hfr_e : 3 + 17 * n + 4 * m ≤ s.frontier := hfr
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit_ws
  have hnext_lt' : s.mem (bCNext n + c.val) < n := hnext_lt
  have hhead_lt' : s.mem (bCHead n + c.val) < n := hhead_lt
  let s_pre : Memory.State :=
    ⟨Function.update (Function.update (Function.update s.mem
      (bDfsCur n + sp₀) (s.mem (bCNext n + c.val)))
      (bDfsNode n + (sp₀ + 1)) c.val)
      (bDfsCur n + (sp₀ + 1)) (s.mem (bCHead n + c.val)), s.frontier⟩
  have hs_pre_unch : ∀ z, z ≠ bDfsCur n + sp₀ → z ≠ bDfsNode n + (sp₀ + 1) →
      z ≠ bDfsCur n + (sp₀ + 1) → s_pre.mem z = s.mem z := by
    intro z h1 h2 h3
    simp only [s_pre, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  have hopt_pre : OptMem n m cs_sFree st s_pre :=
    hopt.mono_of_eq fun z hz => hs_pre_unch z
      (by rcases hz with h | h <;> omega)
      (by rcases hz with h | h <;> omega)
      (by rcases hz with h | h <;> omega)
  have hlmem_pre : ArenaListMem (bLPat n) (bLNext n m) lBound s_pre.mem
      (s.mem (bLHead n + c.val)) (lMemList T c) :=
    hlmem_c.mono_of_eq le_rfl
      (fun q _ hq => hs_pre_unch _
        (by omega)
        (by omega)
        (by omega))
      (fun q _ hq => hs_pre_unch _
        (by omega)
        (by omega)
        (by omega))
  have hfr_pre : wsEnd n m ≤ s_pre.frontier := hfr
  have hst_enter_eq : st_enter =
      { optPushList c (lMemList T c) (if Tm.isPat c then optDrainCalS st else st) with
        steps := (optPushList c (lMemList T c)
          (if Tm.isPat c then optDrainCalS st else st)).steps + 1 } :=
    optStep_enter_ne_root Tm (lMemList T) st hc_ne
  by_cases hpc : Tm.isPat c = true
  · have hpat1 : s.mem (bIsPat n + c.val) = 1 := by rw [hpat_c, hpc]; rfl
    obtain ⟨hdr_safe, hdr_v, hdr_mc, hdr_res, hdr_fr, hdr_mod, hdr_opt⟩ :=
      drainCalSProg_spec st s_pre hopt_pre hfr_pre hfit_ws
    set s_dr := (Memory.spec 0).clientState s_pre (drainCalSProg ⟨n, m, st.calS.length⟩)
    have hlmem_dr : ArenaListMem (bLPat n) (bLNext n m) lBound s_dr.mem
        (s.mem (bLHead n + c.val)) (lMemList T c) :=
      hlmem_pre.mono_of_eq le_rfl
        (fun q _ hq => hdr_mod _ (by omega))
        (fun q _ hq => hdr_mod _ (by omega))
    have hdr_cal : (optDrainCalS st).calS.length = 0 := by
      rw [optDrainCalS_calS]; rfl
    obtain ⟨hpu_safe, hpu_v, hpu_mc, hpu_res, hpu_fr, hpu_mod, hpu_opt⟩ :=
      pushListProg_spec c (lMemList T c) (s.mem (bLHead n + c.val)) (optDrainCalS st) s_dr
        hlbd hlmem_dr hdr_opt hcap_c (hdr_fr.symm ▸ hfr_pre) hfit_ws
    rw [hdr_cal] at hpu_safe hpu_v hpu_mc hpu_res hpu_fr hpu_mod hpu_opt
    have hsafe1 : DfsMarkStepSafe w (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩) s := by
      dsimp only [DfsMarkStepSafe, e]
      rw [Nat.add_sub_cancel, hcur_c, hpat1]
      refine ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
        hfit_e.of_le (by omega),
        fun _ => ⟨hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by omega),
          hfit_e.of_le (by omega),
          hfit_e.of_le (by omega),
          fun h => absurd h Nat.one_ne_zero,
          fun _ => ⟨hdr_safe, by rw [hdr_res]; exact hpu_safe⟩⟩,
        fun h => absurd hc_pos h⟩
    have hv1 : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))) := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel]
      refine validHistory_read_bind (by omega) ?_
      rw [hcur_c, ite_eq_left hc_pos]
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_write_bind (by omega)
        (hfit_e.of_le (by omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega)
        (hfit_e.of_le (by have := c.isLt; omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega)
        (hfit_e.of_le (by omega)) ?_
      rw [hpat1, ite_eq_right Nat.one_ne_zero]
      refine validHistory_bind_step hdr_v ?_
      rw [hdr_res]
      exact validHistory_bind_step hpu_v (validHistory_pure w _ _)
    have hmc1 : memoryCost (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) s ≤
        8 + 5 * (st_enter.calSPops - st.calSPops) + 9 * (lMemList T c).length := by
      have hpops : st_enter.calSPops - st.calSPops = st.calS.length := by
        rw [hst_enter_eq]
        dsimp only
        rw [ite_eq_left hpc, optPushList_calSPops, optDrainCalS_calSPops]
        omega
      rw [hpops]
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
        clientState_read, hcur_c, ite_eq_left hc_pos]
      change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        memoryCost (if s.mem (bIsPat n + c.val) = 0 then _ else _) s_pre))))))) ≤ _
      rw [hpat1, ite_eq_right Nat.one_ne_zero, memoryCost_bind', hdr_res,
        memoryCost_bind', memoryCost_pure]
      change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (memoryCost (drainCalSProg ⟨T.numStates, m, st.calS.length⟩) s_pre +
          (memoryCost (pushListProg
            ⟨T.numStates, m, c.val, s.mem (bLHead n + c.val), 0, cs_sFree⟩)
            s_dr + 0))))))))) ≤ _
      omega
    set s₁ := (Memory.spec 0).clientState s_dr
      (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val), 0, cs_sFree⟩)
    have hs₁_eq : (Memory.spec 0).clientState s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) = s₁ := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, clientState_bind_read, hcur_c, ite_eq_left hc_pos,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, hpat1, ite_eq_right Nat.one_ne_zero, clientState_bind,
        hdr_res, clientState_bind]
      rfl
    have hres1 : (Memory.spec 0).clientResult s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) =
        ⟨sp₀ + 2, st_enter.calS.length, cs_sFree + (lMemList T c).length⟩ := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, clientResult_bind_read, hcur_c, ite_eq_left hc_pos,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, hpat1, ite_eq_right Nat.one_ne_zero, clientResult_bind,
        hdr_res, clientResult_bind]
      change DfsMarkState.mk (sp₀ + 2)
        ((Memory.spec 0).clientResult s_dr
          (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val), 0, cs_sFree⟩)).calSLen
        ((Memory.spec 0).clientResult s_dr
          (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val), 0, cs_sFree⟩)).sFree = _
      rw [hpu_res, hst_enter_eq]
      simp [hpc]
    have hs₁_dfs_eq : ∀ z, bDfsNode n ≤ z → z < bDfsMark n → s₁.mem z = s_pre.mem z := by
      intro z hz1 hz2
      rw [hpu_mod z
            (by
                omega),
        hdr_mod z (by omega)]
    refine ⟨hsafe1, hv1, hmc1, hres1, by rw [hs₁_eq]; exact hpu_fr.trans hdr_fr,
      fun z hz => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs₁_eq, hpu_mod z (by
          rintro (h | h | h)
          · exact hz (Or.inl (by omega))
          · exact hz (Or.inr (Or.inr (Or.inr (Or.inr
              (by omega)))))
          · exact hz (Or.inr (Or.inr (Or.inr (Or.inr
              (by omega)))))),
        hdr_mod z (by
          rintro (h | h)
          · exact hz (Or.inl (by omega))
          · exact hz (Or.inl (by omega)))]
      exact hs_pre_unch z
        (fun h => hz (Or.inr (Or.inl h)))
        (fun h => hz (Or.inr (Or.inr (Or.inl h))))
        (fun h => hz (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsCur n + sp₀)
        (by omega)
        (by omega)]
      simp only [s_pre]
      have h1 : bDfsCur n + sp₀ ≠ bDfsCur n + (sp₀ + 1) := by omega
      have h2 : bDfsCur n + sp₀ ≠ bDfsNode n + (sp₀ + 1) := by
        omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsNode n + (sp₀ + 1))
        (by omega)
        (by omega)]
      simp only [s_pre]
      have h1 : bDfsNode n + (sp₀ + 1) ≠ bDfsCur n + (sp₀ + 1) := by
        omega
      rw [Function.update_of_ne h1, Function.update_self]
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsCur n + (sp₀ + 1))
        (by omega)
        (by omega)]
      simp [s_pre]
    · rw [hs₁_eq, hst_enter_eq, ite_eq_left hpc]
      exact hpu_opt.with_steps
  · have hpcf : Tm.isPat c = false := Bool.eq_false_iff.mpr hpc
    have hpat0 : s.mem (bIsPat n + c.val) = 0 := by rw [hpat_c, hpcf]; rfl
    obtain ⟨hpu_safe, hpu_v, hpu_mc, hpu_res, hpu_fr, hpu_mod, hpu_opt⟩ :=
      pushListProg_spec c (lMemList T c) (s.mem (bLHead n + c.val)) st s_pre
        hlbd hlmem_pre hopt_pre hcap_c hfr_pre hfit_ws
    have hsafe1 : DfsMarkStepSafe w (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩) s := by
      dsimp only [DfsMarkStepSafe, e]
      rw [Nat.add_sub_cancel, hcur_c, hpat0]
      exact ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
        hfit_e.of_le (by omega),
        fun _ => ⟨hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by have := c.isLt; omega),
          hfit_e.of_le (by omega),
          hfit_e.of_le (by omega),
          hfit_e.of_le (by omega),
          fun _ => hpu_safe, fun h => absurd rfl h⟩,
        fun h => absurd hc_pos h⟩
    have hv1 : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))) := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel]
      refine validHistory_read_bind (by omega) ?_
      rw [hcur_c, ite_eq_left hc_pos]
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_read_bind (by have := c.isLt; omega) ?_
      refine validHistory_write_bind (by omega)
        (hfit_e.of_le (by omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega)
        (hfit_e.of_le (by have := c.isLt; omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega)
        (hfit_e.of_le (by omega)) ?_
      rw [hpat0, ite_eq_left rfl]
      exact validHistory_bind_step hpu_v (validHistory_pure w _ _)
    have hmc1 : memoryCost (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) s ≤
        8 + 5 * (st_enter.calSPops - st.calSPops) + 9 * (lMemList T c).length := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
        clientState_read, hcur_c, ite_eq_left hc_pos]
      change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        memoryCost (if s.mem (bIsPat n + c.val) = 0 then _ else _) s_pre))))))) ≤ _
      rw [hpat0, ite_eq_left rfl, memoryCost_bind', memoryCost_pure]
      change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
        (memoryCost (pushListProg
          ⟨T.numStates, m, c.val, s.mem (bLHead n + c.val), st.calS.length, cs_sFree⟩)
          s_pre + 0)))))))) ≤ _
      omega
    set s₁ := (Memory.spec 0).clientState s_pre
      (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val), st.calS.length, cs_sFree⟩)
    have hs₁_eq : (Memory.spec 0).clientState s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) = s₁ := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, clientState_bind_read, hcur_c, ite_eq_left hc_pos,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_read, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, hpat0, ite_eq_left rfl, clientState_bind]
      rfl
    have hres1 : (Memory.spec 0).clientResult s
        (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) =
        ⟨sp₀ + 2, st_enter.calS.length, cs_sFree + (lMemList T c).length⟩ := by
      unfold dfsMarkStep
      dsimp only [e]
      rw [Nat.add_sub_cancel, clientResult_bind_read, hcur_c, ite_eq_left hc_pos,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, hpat0, ite_eq_left rfl, clientResult_bind]
      change DfsMarkState.mk (sp₀ + 2)
        ((Memory.spec 0).clientResult s_pre
          (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val),
            st.calS.length, cs_sFree⟩)).calSLen
        ((Memory.spec 0).clientResult s_pre
          (pushListProg ⟨n, m, c.val, s.mem (bLHead n + c.val),
            st.calS.length, cs_sFree⟩)).sFree = _
      rw [hpu_res, hst_enter_eq]
      simp [hpcf]
    have hs₁_dfs_eq : ∀ z, bDfsNode n ≤ z → z < bDfsMark n → s₁.mem z = s_pre.mem z := by
      intro z hz1 hz2
      exact hpu_mod z
        (by
            omega)
    refine ⟨hsafe1, hv1, hmc1, hres1, by rw [hs₁_eq]; exact hpu_fr,
      fun z hz => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs₁_eq, hpu_mod z (by
          rintro (h | h | h)
          · exact hz (Or.inl (by omega))
          · exact hz (Or.inr (Or.inr (Or.inr (Or.inr
              (by omega)))))
          · exact hz (Or.inr (Or.inr (Or.inr (Or.inr
              (by omega))))))]
      exact hs_pre_unch z
        (fun h => hz (Or.inr (Or.inl h)))
        (fun h => hz (Or.inr (Or.inr (Or.inl h))))
        (fun h => hz (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsCur n + sp₀)
        (by omega)
        (by omega)]
      simp only [s_pre]
      have h1 : bDfsCur n + sp₀ ≠ bDfsCur n + (sp₀ + 1) := by omega
      have h2 : bDfsCur n + sp₀ ≠ bDfsNode n + (sp₀ + 1) := by
        omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsNode n + (sp₀ + 1))
        (by omega)
        (by omega)]
      simp only [s_pre]
      have h1 : bDfsNode n + (sp₀ + 1) ≠ bDfsCur n + (sp₀ + 1) := by
        omega
      rw [Function.update_of_ne h1, Function.update_self]
    · rw [hs₁_eq, hs₁_dfs_eq (bDfsCur n + (sp₀ + 1))
        (by omega)
        (by omega)]
      simp [s_pre]
    · rw [hs₁_eq, hst_enter_eq, hpcf, ite_eq_right Bool.false_ne_true]
      exact hpu_opt.with_steps

/-- Subtree DFS induction step for `markHOptProg`: executes the remaining children `cs` of `u`
and the exit of `u` via `dfsMarkStep`, matching `optStep` over the DFS tour. -/
private theorem markHOpt_dfs_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {w m lBound fr : ℕ}
    (hm : totalLen P + 1 ≤ m) (hlbd : lBound ≤ m) (hfr : wsEnd T.numStates m ≤ fr)
    (hfit : Fits w (fr + 1)) :
    let n := T.numStates
    let Tm := trieWithRevChildren T
    let e : MarkEnv := ⟨n, m⟩
    let sub : Fin n → Finset (Fin n) := fun x =>
      Finset.univ.filter (fun v => Tm.str x <+: Tm.str v)
    let sumL : Finset (Fin n) → ℕ := fun S => ∑ v ∈ S, (lMemList T v).length
    ∀ k (u : Fin n) (sp₀ sFree : ℕ) (cs : List (Fin n))
      (st : OptState n) (s : Memory.State),
      n - Tm.depth u ≤ k → sp₀ ≤ Tm.depth u →
      cs.Nodup → (∀ c ∈ cs, c ∈ Tm.children u) →
      sFree + sumL (cs.toFinset.biUnion sub) ≤ m →
      s.frontier = fr →
      (∀ x : Fin n, s.mem (bIsPat n + x.val) = if Tm.isPat x then 1 else 0) →
      (∀ x : Fin n, AdjListMem (bCNext n) s.mem (s.mem (bCHead n + x.val)) (Tm.children x)) →
      (∀ x : Fin n,
        ArenaListMem (bLPat n) (bLNext n m) lBound s.mem (s.mem (bLHead n + x.val))
          (lMemList T x)) →
      s.mem (bDfsNode n + sp₀) = u.val →
      AdjListMem (bCNext n) s.mem (s.mem (bDfsCur n + sp₀)) cs →
      OptMem n m sFree st s →
      ∃ s',
        let evs := cs.flatMap (dfsTourFrom Tm (k - 1)) ++ [DFSEvent.exit u]
        let st' := evs.foldl (optStep Tm (lMemList T)) st
        let steps := 2 * (∑ c ∈ cs.toFinset, (sub c).card) + 1
        let sFree' := sFree + sumL (cs.toFinset.biUnion sub)
        let cost := 8 * steps + 5 * (st'.calSPops - st.calSPops) +
          19 * sumL (cs.toFinset.biUnion sub) +
          (if u = Tm.root then 0 else 10 * (lMemList T u).length)
        BoundedWhilePrefix (fun _ (ds : DfsMarkState) => 0 < ds.sp) dfsMarkStep DfsMarkStepSafe w e
          steps ⟨sp₀ + 1, st.calS.length, sFree⟩ s ⟨sp₀, st'.calS.length, sFree'⟩ s' cost ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
          (bDfsNode n + sp₀ ≤ z ∧ z < bDfsNode n + n) ∨
          (bDfsCur n + sp₀ ≤ z ∧ z < bDfsCur n + n) ∨
          (bSNode n m ≤ z ∧ z < bSPrev n m + m)) → s'.mem z = s.mem z) ∧
        OptMem n m sFree' st' s' := by
  intro n Tm e sub sumL k
  let hn : 0 < n := T.numStates_pos
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have hTm : Tm.Valid P := trieWithRevChildren_valid hT
  have hL0 := suffixListValid_lMemList hT
  have hL : SuffixListValid Tm (lMemList T) :=
    { root_empty := hL0.root_empty, nodup := hL0.nodup, mem_iff := hL0.mem_iff }
  have hsumL_all : sumL Finset.univ ≤ totalLen P := sum_length_suffixLists_le hTm hL
  have hfr_e : 3 + 17 * n + 4 * m ≤ fr := hfr
  have hfit_ws : Fits w (wsEnd T.numStates m + 1) := hfit.of_le (by omega)
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit_ws
  induction k with
    | zero =>
      intro u _ _ _ _ _ hku _ _ _ _ _ _ _ _ _ _ _
      have : Tm.depth u < n := hTm.depth_lt_numStates u
      omega
    | succ k ih =>
      intro u sp₀ cs_sFree cs
      induction cs generalizing cs_sFree with
      | nil =>
        intro st s _ hsp _ _ _ hsfr _ _ hlmem_s hnode_u hcur hopt
        have hsp_lt : sp₀ < n := lt_of_le_of_lt hsp (hTm.depth_lt_numStates u)
        generalize hcur_eq : s.mem (bDfsCur n + sp₀) = ptr at hcur
        cases hcur with
        | nil =>
          have hcur0 : s.mem (bDfsCur n + sp₀) = 0 := hcur_eq
          by_cases hu0 : u = Tm.root
          · have huval : u.val = 0 := by rw [hu0]; rfl
            have hnode0 : s.mem (bDfsNode n + sp₀) = 0 := by rw [hnode_u, huval]
            have hsafe1 : DfsMarkStepSafe w (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩) s := by
              dsimp only [DfsMarkStepSafe, e]
              rw [Nat.add_sub_cancel, hcur0, hnode0]
              exact ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
                hfit_e.of_le (by omega),
                fun h => absurd h (Nat.lt_irrefl 0),
                fun _ => ⟨hfit_e.of_le (by omega),
                  fun h => absurd h (Nat.lt_irrefl 0)⟩⟩
            have hv1 : (Memory.spec w).ValidHistory s
                ((Memory.spec w).clientHistory s
                  (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))) := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel]
              refine validHistory_read_bind (by omega) ?_
              rw [hcur0, ite_eq_right (Nat.lt_irrefl 0)]
              refine validHistory_read_bind (by omega) ?_
              rw [hnode0, ite_eq_right (Nat.lt_irrefl 0)]
              exact validHistory_pure w _ _
            have hmc1 :
                memoryCost (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) s ≤ 8 := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
                clientState_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                hnode0, ite_eq_right (Nat.lt_irrefl 0), memoryCost_pure]
              omega
            have hst1 : (Memory.spec 0).clientState s
                (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) = s := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, clientState_bind_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                clientState_bind_read, hnode0, ite_eq_right (Nat.lt_irrefl 0)]
              rfl
            have hres1 : (Memory.spec 0).clientResult s
                (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) =
                ⟨sp₀, st.calS.length, cs_sFree⟩ := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, clientResult_bind_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                clientResult_bind_read, hnode0, ite_eq_right (Nat.lt_irrefl 0)]
              rfl
            have hp1 := BoundedWhilePrefix.step (guard := fun _ (ds : DfsMarkState) => 0 < ds.sp)
              (body := dfsMarkStep) (safe := DfsMarkStepSafe) (w := w) (d := e)
              (Nat.succ_pos sp₀) hsafe1 hv1 hmc1
            rw [hst1, hres1] at hp1
            refine ⟨s, ?_, rfl, fun _ _ => rfl, ?_⟩
            · simpa only [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                hu0, optStep_exit_root, ↓reduceIte, List.toFinset_nil, Finset.sum_empty,
                Finset.biUnion_empty, sumL, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one,
                Nat.sub_self] using hp1
            · simpa only [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                hu0, optStep_exit_root, List.toFinset_nil, Finset.biUnion_empty, sumL,
                Finset.sum_empty, Nat.add_zero] using hopt.with_steps (k := st.steps + 1)
          · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h0 => hu0 (Fin.ext h0)
            have hllen : (lMemList T u).length ≤ m := by
              have h1 : (lMemList T u).length ≤ sumL Finset.univ :=
                Finset.single_le_sum (f := fun v => (lMemList T v).length)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
              omega
            obtain ⟨hpop_safe, hpop_v, hpop_mc, hpop_res, hpop_fr, hpop_mod, hpop_opt⟩ :=
              popListProg_spec (lMemList T u) (s.mem (bLHead n + u.val)) st s hlbd hllen
                (hlmem_s u) hopt (by rw [hsfr]; exact hfr) hfit_ws
            have hsafe1 : DfsMarkStepSafe w (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩) s := by
              dsimp only [DfsMarkStepSafe, e]
              rw [Nat.add_sub_cancel, hcur0, hnode_u]
              exact ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
                hfit_e.of_le (by omega),
                fun h => absurd h (Nat.lt_irrefl 0),
                fun _ => ⟨hfit_e.of_le (by omega),
                  fun _ => ⟨hfit_e.of_le (by have := u.isLt; omega),
                    hpop_safe⟩⟩⟩
            have hv1 : (Memory.spec w).ValidHistory s
                ((Memory.spec w).clientHistory s
                  (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))) := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel]
              refine validHistory_read_bind (by omega) ?_
              rw [hcur0, ite_eq_right (Nat.lt_irrefl 0)]
              refine validHistory_read_bind (by omega) ?_
              rw [hnode_u, ite_eq_left hupos]
              refine validHistory_read_bind (by have := u.isLt; omega) ?_
              exact validHistory_bind_step hpop_v (validHistory_pure w _ _)
            have hmc1 : memoryCost (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) s ≤
                8 + 10 * (lMemList T u).length := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
                clientState_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                hnode_u, ite_eq_left hupos, memoryCost_bind', memoryCost_read, clientResult_read,
                clientState_read, memoryCost_bind', memoryCost_pure]
              have hpop_mc' :
                  memoryCost (popListProg ⟨n, m, s.mem (bLHead n + u.val), st.calS.length⟩) s ≤
                    10 * (lMemList T u).length := hpop_mc
              omega
            set s₁ := (Memory.spec 0).clientState s
              (popListProg ⟨n, m, s.mem (bLHead n + u.val), st.calS.length⟩)
            have hst1 : (Memory.spec 0).clientState s
                (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) = s₁ := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, clientState_bind_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                clientState_bind_read, hnode_u, ite_eq_left hupos, clientState_bind_read,
                clientState_bind]
              rfl
            have hres1 : (Memory.spec 0).clientResult s
                (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩)) =
                ⟨sp₀, (optPopList (lMemList T u) st).calS.length, cs_sFree⟩ := by
              unfold dfsMarkStep
              dsimp only [e]
              rw [Nat.add_sub_cancel, clientResult_bind_read, hcur0, ite_eq_right (Nat.lt_irrefl 0),
                clientResult_bind_read, hnode_u, ite_eq_left hupos, clientResult_bind_read,
                clientResult_bind]
              change DfsMarkState.mk sp₀ ((Memory.spec 0).clientResult s
                (popListProg ⟨n, m, s.mem (bLHead n + u.val), st.calS.length⟩)).calSLen cs_sFree = _
              rw [hpop_res]
            have hp1 := BoundedWhilePrefix.step (guard := fun _ (ds : DfsMarkState) => 0 < ds.sp)
              (body := dfsMarkStep) (safe := DfsMarkStepSafe) (w := w) (d := e)
              (Nat.succ_pos sp₀) hsafe1 hv1 hmc1
            rw [hst1, hres1] at hp1
            refine ⟨s₁, ?_, hpop_fr, fun z hz => ?_, ?_⟩
            · simpa only [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                optStep_exit_ne_root Tm (lMemList T) st hu0, hu0, ↓reduceIte, optPopList_calSPops,
                List.toFinset_nil, Finset.sum_empty, Finset.biUnion_empty, sumL, Nat.mul_zero,
                Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.sub_self] using hp1
            · refine hpop_mod z ?_
              change ¬(bSHead n ≤ z ∧ z < bInH n)
              exact fun h => hz (Or.inl (by omega))
            · simpa only [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                optStep_exit_ne_root Tm (lMemList T) st hu0, List.toFinset_nil,
                Finset.biUnion_empty, sumL, Finset.sum_empty, Nat.add_zero] using
                hpop_opt.with_steps (k := (optPopList (lMemList T u) st).steps + 1)
      | cons c cs ihcs =>
        intro st s hku hsp hnd hmem hcap hsfr hpat_s hch_s hlmem_s hnode_u hcur hopt
        rw [List.nodup_cons] at hnd
        have hc_mem : c ∈ Tm.children u := hmem c List.mem_cons_self
        have hc_spec := (hTm.mem_children_iff u c).mp hc_mem
        have hc_ne : c ≠ Tm.root := hc_spec.1
        have hc_dep : Tm.depth c = Tm.depth u + 1 := hTm.depth_child hc_mem
        have hsp_lt : sp₀ < n := lt_of_le_of_lt hsp (hTm.depth_lt_numStates u)
        have hsp1_le : sp₀ + 1 ≤ Tm.depth c := by omega
        have hsp1_lt : sp₀ + 1 < n := lt_of_le_of_lt hsp1_le (hTm.depth_lt_numStates c)
        have hcnot : c ∉ cs.toFinset := by simpa using hnd.1
        obtain ⟨hpart_u, hdisj_u, _⟩ := subtree_partition hTm u
        obtain ⟨hpart_c, hdisj_c, hc_not_bi⟩ := subtree_partition hTm c
        have hdisj_c_cs : Disjoint (sub c) (cs.toFinset.biUnion sub) := by
          rw [Finset.disjoint_biUnion_right]
          intro c' hc'
          have hne_cc' : c ≠ c' := fun h => hcnot (h ▸ hc')
          exact hdisj_u (List.mem_toFinset.mpr hc_mem)
            (List.mem_toFinset.mpr (hmem c' (List.mem_cons_of_mem c (List.mem_toFinset.mp hc'))))
            hne_cc'
        have hsumL_split : sumL ((c :: cs).toFinset.biUnion sub) =
            (lMemList T c).length + sumL ((Tm.children c).toFinset.biUnion sub) +
              sumL (cs.toFinset.biUnion sub) := by
          dsimp only [sumL]
          rw [List.toFinset_cons, Finset.biUnion_insert, Finset.sum_union hdisj_c_cs]
          have hc_eq : ∑ v ∈ sub c, (lMemList T v).length =
              (lMemList T c).length + ∑ v ∈ (Tm.children c).toFinset.biUnion sub,
                (lMemList T v).length := by
            change ∑ v ∈ Finset.univ.filter (fun v => Tm.str c <+: Tm.str v), _ = _
            rw [hpart_c, Finset.sum_insert hc_not_bi]
          rw [hc_eq]
        have hcard_c : (sub c).card = 1 + ∑ x ∈ (Tm.children c).toFinset, (sub x).card := by
          change (Finset.univ.filter (fun v => Tm.str c <+: Tm.str v)).card = _
          rw [hpart_c, Finset.card_insert_of_notMem hc_not_bi, Finset.card_biUnion hdisj_c]
          exact Nat.add_comm _ 1
        generalize hcur_eq : s.mem (bDfsCur n + sp₀) = ptr at hcur
        cases hcur with
        | cons hc_pos hrest =>
          have hcur_c : s.mem (bDfsCur n + sp₀) = c.val := hcur_eq
          have hnext_lt : s.mem (bCNext n + c.val) < n := hrest.lt_n hn
          have hhead_lt : s.mem (bCHead n + c.val) < n := (hch_s c).lt_n hn
          have hpat_c : s.mem (bIsPat n + c.val) = if Tm.isPat c then 1 else 0 := hpat_s c
          set st_enter := optStep Tm (lMemList T) st (.enter c)
          obtain ⟨hsafe1, hv1, hmc1, hres1, hfr1, hmod10,
              hcur1_u, hnode1_c, hcur1_c, hopt1⟩ :=
            dfsMarkStep_enter_spec hlbd c hc_ne hc_pos sp₀ cs_sFree hsp1_lt st s
              hcur_c hnext_lt hhead_lt hpat_c (hlmem_s c) hopt (by omega)
              (by rw [← hsfr] at hfr; exact hfr) hfit_ws
          set s₁ := (Memory.spec 0).clientState s
            (dfsMarkStep (e, ⟨sp₀ + 1, st.calS.length, cs_sFree⟩))
          have hmod1 : ∀ z, ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
              z = bDfsCur n + sp₀ ∨ z = bDfsNode n + (sp₀ + 1) ∨
              z = bDfsCur n + (sp₀ + 1) ∨
              (bSNode n m ≤ z ∧ z < bSPrev n m + m)) → s₁.mem z = s.mem z := hmod10
          have hp1 := BoundedWhilePrefix.step (guard := fun _ (ds : DfsMarkState) => 0 < ds.sp)
            (body := dfsMarkStep) (safe := DfsMarkStepSafe) (w := w) (d := e)
            (Nat.succ_pos sp₀) hsafe1 hv1 hmc1
          rw [hres1] at hp1
          have hpat1 : ∀ x : Fin n, s₁.mem (bIsPat n + x.val) = if Tm.isPat x then 1 else 0 := by
            intro x
            rw [hmod1 (bIsPat n + x.val) (by
              have := x.isLt; omega)]
            exact hpat_s x
          have hch1 : ∀ x : Fin n,
              AdjListMem (bCNext n) s₁.mem (s₁.mem (bCHead n + x.val)) (Tm.children x) := by
            intro x
            rw [hmod1 (bCHead n + x.val) (by
              have := x.isLt; omega)]
            exact (hch_s x).mono_of_eq fun y _ => hmod1 (bCNext n + y.val) (by
              have : y.val < n := y.isLt; omega)
          have hlmem1 : ∀ x : Fin n,
              ArenaListMem (bLPat n) (bLNext n m) lBound s₁.mem (s₁.mem (bLHead n + x.val))
                (lMemList T x) := by
            intro x
            rw [hmod1 (bLHead n + x.val) (by
              have := x.isLt; omega)]
            exact (hlmem_s x).mono_of_eq le_rfl
              (fun q _ hq => hmod1 (bLPat n + q)
                (by omega))
              (fun q _ hq => hmod1 (bLNext n m + q)
                (by omega))
          have hcur1_c_adj : AdjListMem (bCNext n) s₁.mem (s₁.mem (bDfsCur n + (sp₀ + 1)))
              (Tm.children c) := by
            rw [hcur1_c]
            exact (hch_s c).mono_of_eq fun y _ => hmod1 (bCNext n + y.val) (by
              have : y.val < n := y.isLt; omega)
          obtain ⟨s₂, hp2, hfr2, hmod2, hopt2⟩ :=
            ih c (sp₀ + 1) (cs_sFree + (lMemList T c).length) (Tm.children c) st_enter s₁
              (by omega) hsp1_le (hTm.children_nodup c) (fun _ h => h) (by omega)
              (hfr1.trans hsfr) hpat1 hch1 hlmem1 hnode1_c hcur1_c_adj hopt1
          set evs_c := (Tm.children c).flatMap (dfsTourFrom Tm (k - 1)) ++ [DFSEvent.exit c]
          set st_c := evs_c.foldl (optStep Tm (lMemList T)) st_enter
          have hst_c_eq : st_c = (dfsTourFrom Tm k c).foldl (optStep Tm (lMemList T)) st := by
            have hkpos : 0 < k := by have : Tm.depth c < n := hTm.depth_lt_numStates c; omega
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, dfsTourFrom_succ, List.foldl_cons]
          have hpat2 : ∀ x : Fin n, s₂.mem (bIsPat n + x.val) = if Tm.isPat x then 1 else 0 := by
            intro x
            rw [hmod2 (bIsPat n + x.val) (by
              have := x.isLt; omega)]
            exact hpat1 x
          have hch2 : ∀ x : Fin n,
              AdjListMem (bCNext n) s₂.mem (s₂.mem (bCHead n + x.val)) (Tm.children x) := by
            intro x
            rw [hmod2 (bCHead n + x.val) (by
              have := x.isLt; omega)]
            exact (hch1 x).mono_of_eq fun y _ => hmod2 (bCNext n + y.val) (by
              have : y.val < n := y.isLt; omega)
          have hlmem2 : ∀ x : Fin n,
              ArenaListMem (bLPat n) (bLNext n m) lBound s₂.mem (s₂.mem (bLHead n + x.val))
                (lMemList T x) := by
            intro x
            rw [hmod2 (bLHead n + x.val) (by
              have := x.isLt; omega)]
            exact (hlmem1 x).mono_of_eq le_rfl
              (fun q _ hq => hmod2 (bLPat n + q)
                (by omega))
              (fun q _ hq => hmod2 (bLNext n m + q)
                (by omega))
          have hnode2_u : s₂.mem (bDfsNode n + sp₀) = u.val := by
            rw [hmod2 (bDfsNode n + sp₀)
                (by omega),
              hmod1 (bDfsNode n + sp₀)
                (by omega), hnode_u]
          have hcur2_cs : AdjListMem (bCNext n) s₂.mem (s₂.mem (bDfsCur n + sp₀)) cs := by
            rw [hmod2 (bDfsCur n + sp₀)
                (by omega), hcur1_u]
            exact hrest.mono_of_eq fun y _ => by
              rw [hmod2 (bCNext n + y.val) (by
                    have := y.isLt; omega),
                hmod1 (bCNext n + y.val) (by
                    have := y.isLt; omega)]
          obtain ⟨s₃, hp3, hfr3, hmod3, hopt3⟩ :=
            ihcs (cs_sFree + (lMemList T c).length + sumL ((Tm.children c).toFinset.biUnion sub))
              st_c s₂ hku hsp hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem c hx))
              (by omega) (hfr2.trans (hfr1.trans hsfr)) hpat2 hch2 hlmem2 hnode2_u hcur2_cs hopt2
          have hcomp := (hp1.trans hp2).trans hp3
          have hsteps_eq :
              1 + (2 * (∑ x ∈ (Tm.children c).toFinset, (sub x).card) + 1) +
                (2 * (∑ x ∈ cs.toFinset, (sub x).card) + 1) =
              2 * (∑ x ∈ (c :: cs).toFinset, (sub x).card) + 1 := by
            rw [List.toFinset_cons, Finset.sum_insert hcnot]
            omega
          have hsf_eq :
              cs_sFree + (lMemList T c).length + sumL ((Tm.children c).toFinset.biUnion sub) +
                sumL (cs.toFinset.biUnion sub) =
              cs_sFree + sumL ((c :: cs).toFinset.biUnion sub) := by
            omega
          have hst_final_eq :
              (cs.flatMap (dfsTourFrom Tm k) ++ [DFSEvent.exit u]).foldl (optStep Tm (lMemList T))
                st_c =
              ((c :: cs).flatMap (dfsTourFrom Tm k) ++ [DFSEvent.exit u]).foldl
                (optStep Tm (lMemList T)) st := by
            conv_rhs => rw [List.flatMap_cons, List.append_assoc, List.foldl_append]
            rw [← hst_c_eq]
          have hpops1 : st.calSPops ≤ st_enter.calSPops :=
            optStep_calSPops_le Tm (lMemList T) st (.enter c)
          have hpops2 : st_enter.calSPops ≤ st_c.calSPops :=
            foldl_optStep_calSPops_le Tm (lMemList T) evs_c st_enter
          have hpops3 : st_c.calSPops ≤
              ((cs.flatMap (dfsTourFrom Tm k) ++ [DFSEvent.exit u]).foldl
                (optStep Tm (lMemList T)) st_c).calSPops :=
            foldl_optStep_calSPops_le Tm (lMemList T) _ st_c
          have hcost_eq :
              (8 + 5 * (st_enter.calSPops - st.calSPops) + 9 * (lMemList T c).length) +
                (8 * (2 * (∑ x ∈ (Tm.children c).toFinset, (sub x).card) + 1) +
                  5 * (st_c.calSPops - st_enter.calSPops) +
                  19 * sumL ((Tm.children c).toFinset.biUnion sub) +
                  if c = Tm.root then 0 else 10 * (lMemList T c).length) +
                (8 * (2 * (∑ x ∈ cs.toFinset, (sub x).card) + 1) +
                  5 * (((cs.flatMap (dfsTourFrom Tm k) ++ [DFSEvent.exit u]).foldl
                    (optStep Tm (lMemList T)) st_c).calSPops - st_c.calSPops) +
                  19 * sumL (cs.toFinset.biUnion sub) +
                  if u = Tm.root then 0 else 10 * (lMemList T u).length) =
              8 * (2 * (∑ x ∈ (c :: cs).toFinset, (sub x).card) + 1) +
                5 * ((((c :: cs).flatMap (dfsTourFrom Tm k) ++ [DFSEvent.exit u]).foldl
                  (optStep Tm (lMemList T)) st).calSPops - st.calSPops) +
                19 * sumL ((c :: cs).toFinset.biUnion sub) +
                if u = Tm.root then 0 else 10 * (lMemList T u).length := by
            rw [ite_eq_right hc_ne, ← hst_final_eq, ← hsteps_eq, hsumL_split]
            omega
          simp only [Nat.add_sub_cancel] at hcomp hopt3 ⊢
          rw [hcost_eq, hsteps_eq, hsf_eq, hst_final_eq] at hcomp
          rw [hsf_eq, hst_final_eq] at hopt3
          refine ⟨s₃, hcomp, hfr3.trans (hfr2.trans hfr1), fun z hz => ?_, hopt3⟩
          have hz2 : ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
              (bDfsNode n + (sp₀ + 1) ≤ z ∧ z < bDfsNode n + n) ∨
              (bDfsCur n + (sp₀ + 1) ≤ z ∧ z < bDfsCur n + n) ∨
              (bSNode n m ≤ z ∧ z < bSPrev n m + m)) := by
            rintro (h1 | h2 | h3 | h4)
            · exact hz (Or.inl h1)
            · exact hz (Or.inr (Or.inl (by omega)))
            · exact hz (Or.inr (Or.inr (Or.inl (by omega))))
            · exact hz (Or.inr (Or.inr (Or.inr h4)))
          have hz1 : ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
              z = bDfsCur n + sp₀ ∨ z = bDfsNode n + (sp₀ + 1) ∨
              z = bDfsCur n + (sp₀ + 1) ∨
              (bSNode n m ≤ z ∧ z < bSPrev n m + m)) := by
            rintro (h1 | h2 | h3 | h4 | h5)
            · exact hz (Or.inl h1)
            · exact hz (Or.inr (Or.inr (Or.inl (by omega))))
            · exact hz (Or.inr (Or.inl (by omega)))
            · exact hz (Or.inr (Or.inr (Or.inl (by omega))))
            · exact hz (Or.inr (Or.inr (Or.inr h5)))
          exact (hmod3 z hz).trans ((hmod2 z hz2).trans (hmod1 z hz1))

/-- Exact specification of `markHOptProg`: starting from valid `isPat`, `cHead`/`cNext` (prefix-tree
children), `lHead`/`lPat`/`lNext` (suffix lists `lMemList T`), and zero-initialized `sHead`/`inS`,
marks `bInH[u] = 1 ↔ T.str u ∈ hogVertices P` in at most `18 * n + 29 * totalLen P + 3` memory
operations, leaving `parent`, `fail`, `isPat`, `cHead`, `cNext`, `lHead`, `lPat`, `lNext`,
`fHead`, `fNext`, `hogPar`, and `hogFail` untouched. -/
theorem markHOptProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) (hne : ∀ p ∈ P, p ≠ [])
    {w m lBound : ℕ} (hm : totalLen P + 1 ≤ m) (hlbd : lBound ≤ m) (s₀ : Memory.State)
    (hisPat : ∀ u : Fin T.numStates,
      s₀.mem (bIsPat T.numStates + u.val) = if T.isPat u then 1 else 0)
    (hch : ∀ u : Fin T.numStates,
      AdjListMem (bCNext T.numStates) s₀.mem (s₀.mem (bCHead T.numStates + u.val))
        (revAdjList T.numStates T.parent u))
    (hlmem : ∀ u : Fin T.numStates,
      ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lBound s₀.mem
        (s₀.mem (bLHead T.numStates + u.val)) (lMemList T u))
    (hshead0 : ∀ u : Fin T.numStates, s₀.mem (bSHead T.numStates + u.val) = 0)
    (hinS0 : ∀ u : Fin T.numStates, s₀.mem (bInS T.numStates + u.val) = 0)
    (hfr : wsEnd T.numStates m ≤ s₀.frontier)
    (hfit : Fits w (s₀.frontier + 1)) :
    let e : MarkEnv := ⟨T.numStates, m⟩
    let p := markHOptProg e
    let s' := (Memory.spec 0).clientState s₀ p
    let resOpt := markHOpt (trieWithRevChildren T) (lMemList T)
    MarkHOptSafe w e s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 18 * T.numStates + 29 * totalLen P + 3 ∧
      s'.frontier = s₀.frontier ∧
      (∀ z, ¬((bSHead T.numStates ≤ z ∧ z < bDfsMark T.numStates) ∨
        (bSNode T.numStates m ≤ z ∧ z < bSPrev T.numStates m + m)) → s'.mem z = s₀.mem z) ∧
      (∀ u : Fin T.numStates, s'.mem (bInH T.numStates + u.val) = if resOpt.inH u then 1 else 0) ∧
      (∀ u : Fin T.numStates, s'.mem (bInH T.numStates + u.val) = 1 ↔ T.str u ∈ hogVertices P) := by
  let n := T.numStates
  let hn : 0 < n := T.numStates_pos
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_node_addrs T.numStates
  have _ := layout_arena_addrs T.numStates m
  let Tm := trieWithRevChildren T
  have hTm : Tm.Valid P := trieWithRevChildren_valid hT
  have hL0 := suffixListValid_lMemList hT
  have hL : SuffixListValid Tm (lMemList T) :=
    { root_empty := hL0.root_empty, nodup := hL0.nodup, mem_iff := hL0.mem_iff }
  let e : MarkEnv := ⟨n, m⟩
  have hfr_e : 3 + 17 * n + 4 * m ≤ s₀.frontier := hfr
  have hfit_ws : Fits w (wsEnd T.numStates m + 1) := hfit.of_le (by omega)
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit_ws
  let sub : Fin n → Finset (Fin n) := fun x =>
    Finset.univ.filter (fun v => Tm.str x <+: Tm.str v)
  let sumL : Finset (Fin n) → ℕ := fun S => ∑ v ∈ S, (lMemList T v).length
  have hsumL_all : sumL Finset.univ ≤ totalLen P := sum_length_suffixLists_le hTm hL
  -- Assemble Phase 3: `initInHProg` + root frame setup + root DFS call
  obtain ⟨hinit_safe, hinit_v, hinit_mc, hinit_fr, hinit_mod0, hinit_inH⟩ :=
    initInHProg_spec T s₀ hisPat (by change bInH n + n ≤ s₀.frontier; omega) hfit
  set s_init := (Memory.spec 0).clientState s₀ (initInHProg n)
  have hinit_mod : ∀ a, ¬(bInH n ≤ a ∧ a < bInH n + n) → s_init.mem a = s₀.mem a := hinit_mod0
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s_init.mem (bDfsNode n + 0) 0)
      (bDfsCur n + 0) (s_init.mem (bCHead n + 0)), s_init.frontier⟩
  have hs₁_unch : ∀ z, z ≠ bDfsNode n + 0 → z ≠ bDfsCur n + 0 → s₁.mem z = s_init.mem z := by
    intro z h1 h2
    simp only [s₁, Function.update_of_ne h2, Function.update_of_ne h1]
  have hpat_1 : ∀ x : Fin n, s₁.mem (bIsPat n + x.val) = if Tm.isPat x then 1 else 0 := by
    intro x
    rw [hs₁_unch _ (by have := x.isLt; omega)
        (by have := x.isLt; omega),
      hinit_mod _ (by have := x.isLt; omega)]
    exact hisPat x
  have hch_1 : ∀ x : Fin n,
      AdjListMem (bCNext n) s₁.mem (s₁.mem (bCHead n + x.val)) (Tm.children x) := by
    intro x
    rw [hs₁_unch _ (by have := x.isLt; omega)
        (by have := x.isLt; omega),
      hinit_mod _ (by have := x.isLt; omega)]
    exact (hch x).mono_of_eq fun y _ => by
      rw [hs₁_unch _ (by have := y.isLt; omega)
          (by have := y.isLt; omega),
        hinit_mod _ (by have := y.isLt; omega)]
  have hlmem_1 : ∀ x : Fin n,
      ArenaListMem (bLPat n) (bLNext n m) lBound s₁.mem (s₁.mem (bLHead n + x.val))
        (lMemList T x) := by
    intro x
    rw [hs₁_unch _ (by have := x.isLt; omega)
        (by have := x.isLt; omega),
      hinit_mod _ (by have := x.isLt; omega)]
    exact (hlmem x).mono_of_eq le_rfl
      (fun q _ hq => by
        rw [hs₁_unch _ (by omega)
            (by omega),
          hinit_mod _ (by omega)])
      (fun q _ hq => by
        rw [hs₁_unch _ (by omega)
            (by omega),
          hinit_mod _ (by omega)])
  have hnode_root : s₁.mem (bDfsNode n + 0) = Tm.root.val := by
    rw [ACTrieRep.root_val]
    simp only [s₁]
    have hne_nc : bDfsNode n + 0 ≠ bDfsCur n + 0 := by omega
    rw [Function.update_of_ne hne_nc, Function.update_self]
  have hcur_root : AdjListMem (bCNext n) s₁.mem (s₁.mem (bDfsCur n + 0)) (Tm.children Tm.root) := by
    have hval : s₁.mem (bDfsCur n + 0) = s₀.mem (bCHead n + 0) := by
      simp only [s₁, Function.update_self]
      exact hinit_mod _ (by omega)
    rw [hval]
    exact (hch Tm.root).mono_of_eq fun y _ => by
      rw [hs₁_unch _ (by have := y.isLt; omega)
          (by have := y.isLt; omega),
        hinit_mod _ (by have := y.isLt; omega)]
  set st_root_enter := optStep Tm (lMemList T) (OptState.init Tm) (.enter Tm.root)
  have hst_root_enter_eq : st_root_enter = { OptState.init Tm with steps := 1 } :=
    optStep_enter_root_init Tm (lMemList T)
  have hopt_1 : OptMem n m 1 st_root_enter s₁ := by
    rw [hst_root_enter_eq]
    refine ⟨Nat.one_pos, by omega,
      by rw [OptState.init_calS]; exact List.nodup_nil,
      fun x => by rw [OptState.init_inS, OptState.init_calS]; simp,
      fun u => ?_, fun x => ?_,
      by rw [OptState.init_calS]; exact CalSMem.nil _ _, fun x => ?_⟩
    · rw [hs₁_unch _ (by have := u.isLt; omega)
        (by have := u.isLt; omega)]
      exact hinit_inH u
    · rw [hs₁_unch _ (by have := x.isLt; omega)
          (by have := x.isLt; omega),
        hinit_mod _ (by have := x.isLt; omega), hinS0 x, OptState.init_inS]
      rfl
    · rw [hs₁_unch _ (by have := x.isLt; omega)
          (by have := x.isLt; omega),
        hinit_mod _ (by have := x.isLt; omega), hshead0 x, OptState.init_sufStacks]
      exact .nil
  have hsumL_sub_le : sumL ((Tm.children Tm.root).toFinset.biUnion sub) ≤ totalLen P :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hsumL_all
  obtain ⟨s₂, hp_root, hfr2, hmod20, hopt2⟩ :=
    markHOpt_dfs_spec hT hm hlbd hfr hfit n Tm.root 0 1 (Tm.children Tm.root) st_root_enter s₁
      (by rw [hTm.depth_root]; omega) (Nat.zero_le _) (hTm.children_nodup Tm.root)
      (fun _ h => h) (by change 1 + sumL ((Tm.children Tm.root).toFinset.biUnion sub) ≤ m; omega)
      hinit_fr hpat_1 hch_1 hlmem_1 hnode_root hcur_root hopt_1
  have hmod2 : ∀ z, ¬((bSHead n ≤ z ∧ z < bDfsNode n) ∨
      (bDfsNode n + 0 ≤ z ∧ z < bDfsNode n + n) ∨
      (bDfsCur n + 0 ≤ z ∧ z < bDfsCur n + n) ∨
      (bSNode n m ≤ z ∧ z < bSPrev n m + m)) → s₂.mem z = s₁.mem z := hmod20
  obtain ⟨hpart_r, hdisj_r, hr_not_bi⟩ := subtree_partition hTm Tm.root
  have hsub_root : sub Tm.root = Finset.univ := by
    ext v; simp [sub, hTm.str_root]
  have hsum_root : ∑ c ∈ (Tm.children Tm.root).toFinset, (sub c).card = n - 1 := by
    have h1 : (sub Tm.root).card = 1 + ∑ c ∈ (Tm.children Tm.root).toFinset, (sub c).card := by
      change (Finset.univ.filter (fun v => Tm.str Tm.root <+: Tm.str v)).card = _
      rw [hpart_r, Finset.card_insert_of_notMem hr_not_bi, Finset.card_biUnion hdisj_r]
      exact Nat.add_comm _ 1
    rw [hsub_root, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hst_mark_eq :
      ((Tm.children Tm.root).flatMap (dfsTourFrom Tm (n - 1)) ++ [DFSEvent.exit Tm.root]).foldl
        (optStep Tm (lMemList T)) st_root_enter =
      markHOpt Tm (lMemList T) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [markHOpt_eq_foldl]
    change _ = (dfsTourFrom Tm n Tm.root).foldl (optStep Tm (lMemList T)) (OptState.init Tm)
    conv_rhs => rw [hn_eq, dfsTourFrom_succ, List.foldl_cons]
  rw [hst_mark_eq] at hp_root hopt2
  have hsteps_le : 2 * (∑ c ∈ (Tm.children Tm.root).toFinset, (sub c).card) + 1 ≤ 2 * n := by
    omega
  obtain ⟨_, hst_bw, hws_bw, hv_bw, hmc_bw⟩ := hp_root.finish (fuel := 2 * n) (by simp) hsteps_le
  have hcal_root : st_root_enter.calS.length = 0 := by rw [hst_root_enter_eq]; rfl
  simp only [Nat.zero_add, hcal_root] at hst_bw hws_bw hv_bw hmc_bw
  have hmark_corr := markHOpt_correct_and_linear hTm hL hne
  have hs_prog : (Memory.spec 0).clientState s₀ (markHOptProg e) = s₂ := by
    unfold markHOptProg
    dsimp only [e]
    rw [clientState_bind, clientState_bind_read, clientState_bind_write, clientState_bind_write]
    exact hst_bw
  have hchead0_lt : s_init.mem (bCHead n + 0) < n := by
    rw [hinit_mod _ (by omega)]
    exact (hch Tm.root).lt_n hn
  have hfr_init : wsEnd n m ≤ s_init.frontier := hinit_fr.symm ▸ hfr
  have hsafe_all : MarkHOptSafe w e s₀ := by
    dsimp only [MarkHOptSafe, e]
    exact ⟨hinit_safe, hfit_e.of_le (by omega),
      hfit_e.of_le (by omega),
      hfit_e.of_le (by omega),
      hfit_e.of_le (by omega), hws_bw⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (markHOptProg e)) := by
    unfold markHOptProg
    dsimp only [e]
    refine validHistory_bind_step hinit_v ?_
    refine validHistory_read_bind
      (by change bCHead n + 0 < s_init.frontier; omega) ?_
    refine validHistory_write_bind
      (by change bDfsNode n + 0 < s_init.frontier
          omega) (fits_zero w) ?_
    refine validHistory_write_bind
      (by change bDfsCur n + 0 < s_init.frontier; omega)
      (hfit_e.of_le (by change s_init.mem (bCHead n + 0) ≤ _; omega)) ?_
    exact hv_bw
  have hmc_all : memoryCost (markHOptProg e) s₀ ≤ 18 * n + 29 * totalLen P + 3 := by
    unfold markHOptProg
    dsimp only [e]
    rw [memoryCost_bind']
    change memoryCost (initInHProg n) s₀ +
      (1 + (1 + (1 + memoryCost (boundedWhile (fun _ (ds : DfsMarkState) => 0 < ds.sp)
        dfsMarkStep e (2 * n) ⟨1, 0, 1⟩) s₁))) ≤ _
    have hpops_le : (markHOpt Tm (lMemList T)).calSPops ≤ 2 * totalLen P := hmark_corr.2.2.1
    have hpops_root : st_root_enter.calSPops = 0 := by rw [hst_root_enter_eq]; rfl
    have hinit_mc' : memoryCost (initInHProg n) s₀ ≤ 2 * n := hinit_mc
    have hmc_bw' :
        memoryCost (boundedWhile (fun _ (ds : DfsMarkState) => 0 < ds.sp)
          dfsMarkStep e (2 * n) ⟨1, 0, 1⟩) s₁ ≤
        8 * (2 * (n - 1) + 1) + 5 * (markHOpt Tm (lMemList T)).calSPops +
          19 * sumL ((Tm.children Tm.root).toFinset.biUnion sub) := by
      have hmc_bw0 :
          memoryCost (boundedWhile (fun _ (ds : DfsMarkState) => 0 < ds.sp)
            dfsMarkStep e (2 * n) ⟨1, 0, 1⟩) s₁ ≤
          8 * (2 * (∑ c ∈ (Tm.children Tm.root).toFinset, (sub c).card) + 1) +
            5 * ((markHOpt Tm (lMemList T)).calSPops - st_root_enter.calSPops) +
            19 * sumL ((Tm.children Tm.root).toFinset.biUnion sub) +
            (if Tm.root = Tm.root then 0 else 10 * (lMemList T Tm.root).length) := hmc_bw
      simp only [↓reduceIte, hpops_root, Nat.sub_zero, Nat.add_zero] at hmc_bw0
      rw [← hsum_root]
      exact hmc_bw0
    omega
  refine ⟨hsafe_all, hv_all, hmc_all, by rw [hs_prog]; exact hfr2.trans hinit_fr,
    fun z hz => ?_, fun u => ?_, fun u => ?_⟩
  · change ¬((bSHead n ≤ z ∧ z < bDfsMark n) ∨
      (bSNode n m ≤ z ∧ z < bSPrev n m + m)) at hz
    rw [hs_prog, hmod2 z (by
        rintro (h1 | h2 | h3 | h4)
        · exact hz (Or.inl (by omega))
        · exact hz (Or.inl (by omega))
        · exact hz (Or.inl (by omega))
        · exact hz (Or.inr h4)),
      hs₁_unch z (fun h => hz (Or.inl (by omega)))
        (fun h => hz (Or.inl (by omega))),
      hinit_mod z (fun h => hz (Or.inl (by omega)))]
  · rw [hs_prog]
    exact hopt2.inH_eq u
  · rw [hs_prog, hopt2.inH_eq u, ← hmark_corr.1 u]
    cases (markHOpt Tm (lMemList T)).inH u <;> simp

end Papers.arxiv_2102_02873
