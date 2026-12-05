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

public import Papers.arxiv_2102_02873.WordRAMMarkHSteps
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Stack-Pop Subroutine for Optimal `ℋ(P)` Marking (`popListProg`)

This module implements and certifies Subroutine 4 (`popListProg`) of repaired Algorithm 3
(`\label{alg:optHOG}`, `main.tex:324-331`): on exiting a non-root node `v`, pops `v` from `S_x`
for every `x ∈ ℒ_v` and inserts `x` into `𝒮` whenever the newly exposed top is unmarked and
`inS[x] = 0`, simulating `optPopList` bit-for-bit in `≤ 10 * |ℒ_v|` memory operations.

## Main definitions

* `Papers.«arxiv-2102.02873».popListProg`, `PopListSafe`: Word-RAM `Memory.Prog` and safety
  predicate for stack popping along `ℒ_v`.

## Main results

* `Papers.«arxiv-2102.02873».popListProg_realizes`: `Realizes .exact` certificate with zero
  residual work.
* `Papers.«arxiv-2102.02873».popListProg_spec`: exact bit-for-bit simulation of `optPopList`
  in `≤ 10 * xs.length` memory operations.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure

private def popListStep (arg : MarkEnv × PopState) : Memory.Prog PopState := do
  let e := arg.1
  let st := arg.2
  let x ← Memory.read (bLPat e.n + st.ptr)
  let nxt ← Memory.read (bLNext e.n e.m + st.ptr)
  let oldH ← Memory.read (bSHead e.n + x)
  if 0 < oldH then do
    let newH ← Memory.read (bSPrev e.n e.m + oldH)
    if 0 < newH then do
      let top ← Memory.read (bSNode e.n e.m + newH)
      let inH ← Memory.read (bInH e.n + top)
      let inS ← Memory.read (bInS e.n + x)
      Memory.write (bSHead e.n + x) newH
      if inH = 0 then
        if inS = 0 then do
          Memory.write (bInS e.n + x) 1
          Memory.write (bCalS e.n + st.calSLen) x
          pure ⟨nxt, st.calSLen + 1⟩
        else pure ⟨nxt, st.calSLen⟩
      else pure ⟨nxt, st.calSLen⟩
    else do
      Memory.write (bSHead e.n + x) newH
      pure ⟨nxt, st.calSLen⟩
  else
    pure ⟨nxt, st.calSLen⟩

private abbrev PopListStepSafe (w : ℕ) (arg : MarkEnv × PopState) (s : Memory.State) : Prop :=
  let e := arg.1
  let st := arg.2
  let x := s.mem (bLPat e.n + st.ptr)
  let oldH := s.mem (bSHead e.n + x)
  let newH := s.mem (bSPrev e.n e.m + oldH)
  let top := s.mem (bSNode e.n e.m + newH)
  Fits w 17 ∧ Fits w (bLPat e.n + st.ptr) ∧ Fits w (bLNext e.n e.m + st.ptr) ∧
    Fits w (bSHead e.n + x) ∧
    (0 < oldH → Fits w (bSPrev e.n e.m + oldH) ∧
      (0 < newH → Fits w (bSNode e.n e.m + newH) ∧ Fits w (bInH e.n + top) ∧
        Fits w (bInS e.n + x) ∧
        (s.mem (bInH e.n + top) = 0 → s.mem (bInS e.n + x) = 0 →
          Fits w (bCalS e.n + st.calSLen) ∧ Fits w (st.calSLen + 1))))

private theorem one_le_memoryCost_popListStep (arg : MarkEnv × PopState) (s : Memory.State) :
    1 ≤ memoryCost (popListStep arg) s := by
  unfold popListStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem popListStep_realizes :
    Realizes .exact popListStep (appendWords encMarkEnv encPopState) encPopState
      PopListStepSafe (fun _ _ => 0) := by
  unfold popListStep
  realize
  all_goals
    rcases h with ⟨h17, h1, h2, h3, h4⟩
    first
      | exact h17.of_le (by omega)
      | exact h1
      | exact h2
      | exact h3
      | (have ho := h4 (by omega); exact ho.1)
      | (have ho := h4 (by omega); have hn := ho.2 (by omega); exact hn.1)
      | (have ho := h4 (by omega); have hn := ho.2 (by omega); exact hn.2.1)
      | (have ho := h4 (by omega); have hn := ho.2 (by omega); exact hn.2.2.1)
      | (have ho := h4 (by omega); have hn := ho.2 (by omega)
         have hc := hn.2.2.2 (by assumption) (by assumption); exact hc.1)
      | (have ho := h4 (by omega); have hn := ho.2 (by omega)
         have hc := hn.2.2.2 (by assumption) (by assumption); exact hc.2)

/-- Pop one entry from `S_x` for every `x` in the `ℒ`-list starting at `a.ptr0`, re-adding `x`
to `𝒮` when the newly exposed top is unmarked and `inS[x] = 0`. -/
def popListProg (a : PopArgs) : Memory.Prog PopState :=
  boundedWhile (fun _ (st : PopState) => 0 < st.ptr) popListStep
    ⟨a.n, a.m⟩ a.m ⟨a.ptr0, a.calSLen0⟩

/-- Safety predicate for `popListProg`. -/
def PopListSafe (w : ℕ) (a : PopArgs) (s : Memory.State) : Prop :=
  whileSafe (fun _ (st : PopState) => 0 < st.ptr) popListStep PopListStepSafe w
    ⟨a.n, a.m⟩ a.m ⟨a.ptr0, a.calSLen0⟩ s

/-- `realize` certificate for `popListProg`. -/
theorem popListProg_realizes :
    Realizes .exact popListProg encPopArgs encPopState PopListSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact popListProg encPopArgs encPopState PopListSafe
      (fun a s =>
        whileWork (fun _ (st : PopState) => 0 < st.ptr) popListStep (fun _ _ => 0)
          ⟨a.n, a.m⟩ a.m ⟨a.ptr0, a.calSLen0⟩ s) := by
    unfold popListProg
    realize [popListStep_realizes]
    intro _
    refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h
    intro _ _ _ hs
    exact hs
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := whileWork_zero_le (guard := fun _ (st : PopState) => 0 < st.ptr)
    (body := popListStep) one_le_memoryCost_popListStep
    ⟨a.n, a.m⟩ a.m ⟨a.ptr0, a.calSLen0⟩ s
  unfold popListProg
  omega

/-- Exact specification of `popListProg`: simulates `optPopList xs st₀` bit-for-bit in at most
`10 * xs.length` memory operations, modifying only `[bSHead n, bInH n)`. -/
theorem popListProg_spec {w n m lBound sFree : ℕ}
    (xs : List (Fin n)) (ptr0 : ℕ) (st₀ : OptState n) (s₀ : Memory.State)
    (hlbd : lBound ≤ m) (hlen : xs.length ≤ m)
    (hxs : ArenaListMem (bLPat n) (bLNext n m) lBound s₀.mem ptr0 xs)
    (hmem₀ : OptMem n m sFree st₀ s₀)
    (hfr : wsEnd n m ≤ s₀.frontier)
    (hfit : Fits w (wsEnd n m + 1)) :
    let a : PopArgs := ⟨n, m, ptr0, st₀.calS.length⟩
    let p := popListProg a
    let s' := (Memory.spec 0).clientState s₀ p
    let st' := optPopList xs st₀
    PopListSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 10 * xs.length ∧
      (Memory.spec 0).clientResult s₀ p = ⟨0, st'.calS.length⟩ ∧
      s'.frontier = s₀.frontier ∧
      (∀ z, ¬(bSHead n ≤ z ∧ z < bInH n) → s'.mem z = s₀.mem z) ∧
      OptMem n m sFree st' s' := by
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have hfr_e : 3 + 17 * n + 4 * m ≤ s₀.frontier := hfr
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit
  have hprefix : ∀ (ys : List (Fin n)) (ptr : ℕ) (st : OptState n) (s : Memory.State),
      ArenaListMem (bLPat n) (bLNext n m) lBound s.mem ptr ys →
      OptMem n m sFree st s →
      s.frontier = s₀.frontier →
      ∃ s',
        BoundedWhilePrefix (fun _ (ps : PopState) => 0 < ps.ptr) popListStep PopListStepSafe w
          ⟨n, m⟩ ys.length ⟨ptr, st.calS.length⟩ s
          ⟨0, (optPopList ys st).calS.length⟩ s' (10 * ys.length) ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬(bSHead n ≤ z ∧ z < bInH n) → s'.mem z = s.mem z) ∧
        OptMem n m sFree (optPopList ys st) s' := by
    intro ys
    induction ys with
    | nil =>
      intro ptr st s hys hmem _
      cases hys with
      | nil =>
        exact ⟨s, BoundedWhilePrefix.refl _ s, rfl, fun _ _ => rfl, hmem⟩
    | cons x₀ rest ih =>
      intro ptr st s hys hmem hsfr
      cases hys with
      | cons hp hplt hxval hrest =>
        have hstk_x := hmem.stk_mem x₀
        have hsFree_pos := hmem.sFree_pos
        have hsFree_le := hmem.sFree_le
        have hcal_le := hmem.calS_length_le
        set st₁ := optPopStep st x₀
        set s₁ := (Memory.spec 0).clientState s
          (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩))
        have hmc_step : memoryCost (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) s ≤ 10 := by
          unfold popListStep
          dsimp only
          change 1 + (1 + (1 + memoryCost (if 0 < _ then _ else _) _)) ≤ 10
          split_ifs
          · change 1 + (1 + (1 + (1 + memoryCost (if 0 < _ then _ else _) _))) ≤ 10
            split_ifs
            · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
                memoryCost (if _ = 0 then _ else _) _))))))) ≤ 10
              split_ifs
              · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) ≤ 10; omega
              · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) ≤ 10; omega
              · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) ≤ 10; omega
            · change 1 + (1 + (1 + (1 + (1 + 0)))) ≤ 10; omega
          · change 1 + (1 + (1 + 0)) ≤ 10; omega
        have hstep :
            PopListStepSafe w (⟨n, m⟩, ⟨ptr, st.calS.length⟩) s ∧
            (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩))) ∧
            memoryCost (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) s ≤ 10 ∧
            (Memory.spec 0).clientResult s (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) =
              ⟨s.mem (bLNext n m + ptr), st₁.calS.length⟩ ∧
            s₁.frontier = s.frontier ∧
            (∀ z, ¬(bSHead n ≤ z ∧ z < bInH n) → s₁.mem z = s.mem z) ∧
            OptMem n m sFree st₁ s₁ := by
          generalize hold_eq : s.mem (bSHead n + x₀.val) = oldH at hstk_x
          generalize hstx_eq : st.sufStacks x₀ = stk at hstk_x
          cases hstk_x with
          | nil =>
            have hold0 : s.mem (bSHead n + x₀.val) = 0 := hold_eq
            have hsafe : PopListStepSafe w (⟨n, m⟩, ⟨ptr, st.calS.length⟩) s := by
              dsimp only [PopListStepSafe]
              rw [hxval, hold0]
              exact ⟨hfit_e.of_le (by omega),
                hfit_e.of_le (by omega),
                hfit_e.of_le (by omega),
                hfit_e.of_le (by have := x₀.isLt; omega),
                fun h => absurd h (Nat.lt_irrefl 0)⟩
            have hv : (Memory.spec w).ValidHistory s
                ((Memory.spec w).clientHistory s
                  (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩))) := by
              unfold popListStep
              dsimp only
              refine validHistory_read_bind (by omega) ?_
              rw [hxval]
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
              rw [hold0, ite_eq_right (Nat.lt_irrefl 0)]
              exact validHistory_pure w _ _
            have hst_eq : s₁ = s := by
              unfold s₁ popListStep
              dsimp only
              rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                hold0, ite_eq_right (Nat.lt_irrefl 0)]
              rfl
            have hres : (Memory.spec 0).clientResult s
                (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) =
                ⟨s.mem (bLNext n m + ptr), st₁.calS.length⟩ := by
              unfold popListStep
              dsimp only
              rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                hold0, ite_eq_right (Nat.lt_irrefl 0)]
              have hst_tail : (st.sufStacks x₀).tail = [] := by rw [hstx_eq]; rfl
              have hcal_eq : st₁.calS.length = st.calS.length := by
                rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
              rw [hcal_eq]; rfl
            refine ⟨hsafe, hv, hmc_step, hres, by rw [hst_eq], fun _ _ => by rw [hst_eq], ?_⟩
            rw [hst_eq]
            have hst_tail : (st.sufStacks x₀).tail = [] := by rw [hstx_eq]; rfl
            refine ⟨hsFree_pos, hsFree_le,
              by rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                 exact hmem.calS_nodup,
              fun x => by
                rw [show st₁.inS = st.inS from (optPopStep_of_tail_nil hst_tail).2,
                  show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                exact hmem.inS_iff x,
              fun u => by rw [show st₁.inH = st.inH from optPopStep_inH st x₀]; exact hmem.inH_eq u,
              fun x => by
                rw [show st₁.inS = st.inS from (optPopStep_of_tail_nil hst_tail).2]
                exact hmem.inS_eq x,
              by rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                 exact hmem.calS_mem,
              fun x => ?_⟩
            rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (st.sufStacks x₀).tail from
              optPopStep_sufStacks st x₀, hst_tail]
            by_cases hxx : x = x₀
            · subst hxx; simp only [Function.update_self]; rw [← hstx_eq]; exact hmem.stk_mem x
            · rw [Function.update_of_ne hxx]; exact hmem.stk_mem x
          | cons hold_pos hold_lt htop_pop htail_mem =>
            rename_i popped_v tail_stk
            have hold_pos' : 0 < s.mem (bSHead n + x₀.val) := hold_eq ▸ hold_pos
            have hold_lt' : s.mem (bSHead n + x₀.val) < sFree := hold_eq ▸ hold_lt
            have htail_mem' : ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem
                (s.mem (bSPrev n m + s.mem (bSHead n + x₀.val))) tail_stk :=
              hold_eq ▸ htail_mem
            generalize hnew_eq : s.mem (bSPrev n m + s.mem (bSHead n + x₀.val)) = newH at htail_mem'
            cases htail_mem' with
            | nil =>
              have hnew0 : s.mem (bSPrev n m + s.mem (bSHead n + x₀.val)) = 0 := hnew_eq
              have hst_tail : (st.sufStacks x₀).tail = [] := by rw [hstx_eq]; rfl
              have hsafe : PopListStepSafe w (⟨n, m⟩, ⟨ptr, st.calS.length⟩) s := by
                dsimp only [PopListStepSafe]
                rw [hxval, hnew0]
                exact ⟨hfit_e.of_le (by omega),
                  hfit_e.of_le (by omega),
                  hfit_e.of_le (by omega),
                  hfit_e.of_le (by have := x₀.isLt; omega),
                  fun _ => ⟨hfit_e.of_le (by omega),
                    fun h => absurd h (Nat.lt_irrefl 0)⟩⟩
              have hv : (Memory.spec w).ValidHistory s
                  ((Memory.spec w).clientHistory s
                    (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩))) := by
                unfold popListStep
                dsimp only
                refine validHistory_read_bind (by omega) ?_
                rw [hxval]
                refine validHistory_read_bind (by omega) ?_
                refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
                rw [ite_eq_left hold_pos']
                refine validHistory_read_bind (by omega) ?_
                rw [hnew0, ite_eq_right (Nat.lt_irrefl 0)]
                exact validHistory_write_bind (by have := x₀.isLt; omega)
                  (fits_zero w) (validHistory_pure w _ _)
              have hst_eq : s₁ = ⟨Function.update s.mem (bSHead n + x₀.val) 0, s.frontier⟩ := by
                unfold s₁ popListStep
                dsimp only
                rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                  ite_eq_left hold_pos', clientState_bind_read, hnew0,
                  ite_eq_right (Nat.lt_irrefl 0), clientState_bind_write]
                rfl
              have hres : (Memory.spec 0).clientResult s
                  (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) =
                  ⟨s.mem (bLNext n m + ptr), st₁.calS.length⟩ := by
                unfold popListStep
                dsimp only
                rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                  ite_eq_left hold_pos', clientResult_bind_read, hnew0,
                  ite_eq_right (Nat.lt_irrefl 0), clientResult_bind_write]
                have hcal_eq : st₁.calS.length = st.calS.length := by
                  rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                rw [hcal_eq]; rfl
              refine ⟨hsafe, hv, hmc_step, hres, by rw [hst_eq], fun z hz => ?_, ?_⟩
              · rw [hst_eq]; dsimp only
                exact Function.update_of_ne
                  (by have := x₀.isLt; omega) _ _
              · refine ⟨hsFree_pos, hsFree_le,
                  by rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                     exact hmem.calS_nodup,
                  fun x => by
                    rw [show st₁.inS = st.inS from (optPopStep_of_tail_nil hst_tail).2,
                      show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                    exact hmem.inS_iff x,
                  fun u => ?_, fun x => ?_, ?_, fun x => ?_⟩
                · rw [hst_eq]; dsimp only
                  rw [Function.update_of_ne
                    (by have := u.isLt; have := x₀.isLt; omega),
                    show st₁.inH = st.inH from optPopStep_inH st x₀]
                  exact hmem.inH_eq u
                · rw [hst_eq]; dsimp only
                  rw [Function.update_of_ne
                    (by have := x.isLt; have := x₀.isLt; omega),
                    show st₁.inS = st.inS from (optPopStep_of_tail_nil hst_tail).2]
                  exact hmem.inS_eq x
                · rw [show st₁.calS = st.calS from (optPopStep_of_tail_nil hst_tail).1]
                  exact hmem.calS_mem.mono_of_eq fun i hi => by
                    rw [hst_eq]; dsimp only
                    rw [Function.update_of_ne
                      (by have := x₀.isLt; omega)]
                · rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (st.sufStacks x₀).tail
                    from optPopStep_sufStacks st x₀, hst_tail]
                  by_cases hxx : x = x₀
                  · subst hxx
                    rw [Function.update_self, hst_eq]; dsimp only
                    rw [Function.update_self]
                    exact .nil
                  · rw [Function.update_of_ne hxx, hst_eq]; dsimp only
                    rw [Function.update_of_ne (fun heq => hxx (Fin.ext (by omega)))]
                    exact (hmem.stk_mem x).mono_of_eq le_rfl
                      (fun q _ hq => Function.update_of_ne
                        (by have := x₀.isLt; omega) _ _)
                      (fun q _ hq => Function.update_of_ne
                        (by have := x₀.isLt; omega) _ _)
            | cons hnew_pos hnew_lt htop_val htail2 =>
              rename_i top tail_rest
              have hnew_pos' : 0 < s.mem (bSPrev n m + s.mem (bSHead n + x₀.val)) :=
                hnew_eq ▸ hnew_pos
              have hnew_lt' : s.mem (bSPrev n m + s.mem (bSHead n + x₀.val)) < sFree :=
                hnew_eq ▸ hnew_lt
              have htop_val' : s.mem (bSNode n m +
                  s.mem (bSPrev n m + s.mem (bSHead n + x₀.val))) = top.val := hnew_eq ▸ htop_val
              have hst_tail : (st.sufStacks x₀).tail = top :: tail_rest := by rw [hstx_eq]; rfl
              have hinH_top : s.mem (bInH n + top.val) = if st.inH top then 1 else 0 :=
                hmem.inH_eq top
              have hinS_x0 : s.mem (bInS n + x₀.val) = if st.inS x₀ then 1 else 0 :=
                hmem.inS_eq x₀
              have hsafe : PopListStepSafe w (⟨n, m⟩, ⟨ptr, st.calS.length⟩) s := by
                dsimp only [PopListStepSafe]
                rw [hxval, htop_val']
                exact ⟨hfit_e.of_le (by omega),
                  hfit_e.of_le (by omega),
                  hfit_e.of_le (by omega),
                  hfit_e.of_le (by have := x₀.isLt; omega),
                  fun _ => ⟨hfit_e.of_le (by omega),
                    fun _ => ⟨hfit_e.of_le (by omega),
                      hfit_e.of_le (by have := top.isLt; omega),
                      hfit_e.of_le (by have := x₀.isLt; omega),
                      fun _ _ => ⟨hfit_e.of_le (by omega),
                        hfit_e.of_le (by omega)⟩⟩⟩⟩
              have hv : (Memory.spec w).ValidHistory s
                  ((Memory.spec w).clientHistory s
                    (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩))) := by
                unfold popListStep
                dsimp only
                refine validHistory_read_bind (by omega) ?_
                rw [hxval]
                refine validHistory_read_bind (by omega) ?_
                refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
                rw [ite_eq_left hold_pos']
                refine validHistory_read_bind (by omega) ?_
                rw [ite_eq_left hnew_pos']
                refine validHistory_read_bind (by omega) ?_
                rw [htop_val']
                refine validHistory_read_bind (by have := top.isLt; omega) ?_
                refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
                refine validHistory_write_bind (by have := x₀.isLt; omega)
                  (hfit_e.of_le (by omega)) ?_
                split_ifs
                · refine validHistory_write_bind (by dsimp only; have := x₀.isLt; omega)
                    (hfit_e.of_le (by omega)) ?_
                  exact validHistory_write_bind (by dsimp only; omega)
                    (hfit_e.of_le (by have := x₀.isLt; omega)) (validHistory_pure w _ _)
                · exact validHistory_pure w _ _
                · exact validHistory_pure w _ _
              by_cases hcond : st.inH top = false ∧ st.inS x₀ = false
              · have hh0 : s.mem (bInH n + top.val) = 0 := by rw [hinH_top, hcond.1]; rfl
                have hs0 : s.mem (bInS n + x₀.val) = 0 := by rw [hinS_x0, hcond.2]; rfl
                have hnotmem : x₀ ∉ st.calS := fun hm => by
                  have := (hmem.inS_iff x₀).mpr hm
                  rw [hcond.2] at this; cases this
                have hlt_c : st.calS.length < n := by
                  have hsub : st.calS.toFinset ⊂ Finset.univ := by
                    rw [Finset.ssubset_iff_subset_ne]
                    exact ⟨Finset.subset_univ _, fun heq =>
                      hnotmem (List.mem_toFinset.mp (heq ▸ Finset.mem_univ x₀))⟩
                  have hlt := Finset.card_lt_card hsub
                  rwa [List.toFinset_card_of_nodup hmem.calS_nodup, Finset.card_univ,
                    Fintype.card_fin] at hlt
                have hst_eq : s₁ =
                    ⟨Function.update (Function.update (Function.update s.mem
                      (bSHead n + x₀.val) newH) (bInS n + x₀.val) 1)
                      (bCalS n + st.calS.length) x₀.val, s.frontier⟩ := by
                  unfold s₁ popListStep
                  dsimp only
                  rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                    ite_eq_left hold_pos', clientState_bind_read, ite_eq_left hnew_pos',
                    clientState_bind_read, htop_val', clientState_bind_read, hh0,
                    clientState_bind_read, hs0, clientState_bind_write, hnew_eq]
                  simp only [↓reduceIte]
                  rfl
                have hres : (Memory.spec 0).clientResult s
                    (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) =
                    ⟨s.mem (bLNext n m + ptr), st₁.calS.length⟩ := by
                  unfold popListStep
                  dsimp only
                  rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                    ite_eq_left hold_pos', clientResult_bind_read, ite_eq_left hnew_pos',
                    clientResult_bind_read, htop_val', clientResult_bind_read, hh0,
                    clientResult_bind_read, hs0, clientResult_bind_write]
                  simp only [↓reduceIte, st₁,
                    (optPopStep_of_tail_cons_push hst_tail hcond.1 hcond.2).1, List.length_cons]
                  rfl
                refine ⟨hsafe, hv, hmc_step, hres, by rw [hst_eq], fun z hz => ?_, ?_⟩
                · rw [hst_eq]; dsimp only
                  have h1 : z ≠ bCalS n + st.calS.length := by
                    omega
                  have h2 : z ≠ bInS n + x₀.val := by
                    have := x₀.isLt; omega
                  have h3 : z ≠ bSHead n + x₀.val := by
                    have := x₀.isLt; omega
                  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
                · have hbase_stk : ∀ (p : ℕ) (zs : List (Fin n)),
                      ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem p zs →
                      ArenaListMem (bSNode n m) (bSPrev n m) sFree s₁.mem p zs :=
                    fun p zs hzs => hzs.mono_of_eq le_rfl
                      (fun q _ hq => by
                        rw [hst_eq]; dsimp only
                        have h1 : bSNode n m + q ≠ bCalS n + st.calS.length := by
                          omega
                        have h2 : bSNode n m + q ≠ bInS n + x₀.val := by
                          have := x₀.isLt; omega
                        have h3 : bSNode n m + q ≠ bSHead n + x₀.val := by
                          have := x₀.isLt; omega
                        rw [Function.update_of_ne h1, Function.update_of_ne h2,
                          Function.update_of_ne h3])
                      (fun q _ hq => by
                        rw [hst_eq]; dsimp only
                        have h1 : bSPrev n m + q ≠ bCalS n + st.calS.length := by
                          omega
                        have h2 : bSPrev n m + q ≠ bInS n + x₀.val := by
                          have := x₀.isLt; omega
                        have h3 : bSPrev n m + q ≠ bSHead n + x₀.val := by
                          have := x₀.isLt; omega
                        rw [Function.update_of_ne h1, Function.update_of_ne h2,
                          Function.update_of_ne h3])
                  have hpush := optPopStep_of_tail_cons_push hst_tail hcond.1 hcond.2
                  refine ⟨hsFree_pos, hsFree_le,
                    by rw [show st₁.calS = x₀ :: st.calS from hpush.1]
                       exact List.nodup_cons.mpr ⟨hnotmem, hmem.calS_nodup⟩,
                    fun x => ?_, fun u => ?_, fun x => ?_, ?_, fun x => ?_⟩
                  · rw [show st₁.inS = Function.update st.inS x₀ true from hpush.2,
                      show st₁.calS = x₀ :: st.calS from hpush.1]
                    by_cases hxx : x = x₀
                    · subst hxx; simp
                    · simp [hxx, hmem.inS_iff]
                  · rw [hst_eq]; dsimp only
                    have h1 : bInH n + u.val ≠ bCalS n + st.calS.length := by
                      have := u.isLt; omega
                    have h2 : bInH n + u.val ≠ bInS n + x₀.val := by
                      have := u.isLt; have := x₀.isLt; omega
                    have h3 : bInH n + u.val ≠ bSHead n + x₀.val := by
                      have := u.isLt; have := x₀.isLt; omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2,
                      Function.update_of_ne h3, show st₁.inH = st.inH from optPopStep_inH st x₀]
                    exact hmem.inH_eq u
                  · rw [hst_eq]; dsimp only
                    have h1 : bInS n + x.val ≠ bCalS n + st.calS.length := by
                      have := x.isLt; omega
                    rw [Function.update_of_ne h1,
                      show st₁.inS = Function.update st.inS x₀ true from hpush.2]
                    by_cases hxx : x = x₀
                    · subst hxx; simp
                    · have h2 : bInS n + x.val ≠ bInS n + x₀.val := by
                        intro heq; exact hxx (Fin.ext (by omega))
                      have h3 : bInS n + x.val ≠ bSHead n + x₀.val := by
                        have := x.isLt; have := x₀.isLt; omega
                      rw [Function.update_of_ne h2, Function.update_of_ne h3,
                        Function.update_of_ne hxx]
                      exact hmem.inS_eq x
                  · rw [show st₁.calS = x₀ :: st.calS from hpush.1, hst_eq]
                    dsimp only
                    have hpre : CalSMem n
                        (Function.update (Function.update s.mem (bSHead n + x₀.val) newH)
                          (bInS n + x₀.val) 1) st.calS :=
                      hmem.calS_mem.mono_of_eq fun i hi => by
                        have h2 : bCalS n + i ≠ bInS n + x₀.val := by
                          have := x₀.isLt; omega
                        have h3 : bCalS n + i ≠ bSHead n + x₀.val := by
                          have := x₀.isLt; omega
                        rw [Function.update_of_ne h2, Function.update_of_ne h3]
                    exact hpre.cons_update
                  · rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (st.sufStacks x₀).tail
                      from optPopStep_sufStacks st x₀, hst_tail]
                    by_cases hxx : x = x₀
                    · subst hxx
                      rw [Function.update_self, hst_eq]; dsimp only
                      have h1 : bSHead n + x.val ≠ bCalS n + st.calS.length := by
                        have := x.isLt; omega
                      have h2 : bSHead n + x.val ≠ bInS n + x.val := by
                        have := x.isLt; omega
                      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
                      have hmem_new : ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem
                          newH (top :: tail_rest) :=
                        .cons hnew_pos hnew_lt htop_val htail2
                      simpa only [hst_eq] using hbase_stk newH (top :: tail_rest) hmem_new
                    · rw [Function.update_of_ne hxx, hst_eq]; dsimp only
                      have h1 : bSHead n + x.val ≠ bCalS n + st.calS.length := by
                        have := x.isLt; omega
                      have h2 : bSHead n + x.val ≠ bInS n + x₀.val := by
                        have := x.isLt; have := x₀.isLt; omega
                      have h3 : bSHead n + x.val ≠ bSHead n + x₀.val := by
                        intro heq; exact hxx (Fin.ext (by omega))
                      rw [Function.update_of_ne h1, Function.update_of_ne h2,
                        Function.update_of_ne h3]
                      simpa only [hst_eq] using hbase_stk _ _ (hmem.stk_mem x)
              · have hcond_bool : (!st.inH top && !st.inS x₀) = false := by
                  cases hh : st.inH top <;> cases hs : st.inS x₀ <;> simp_all
                have hbr_false : ¬(s.mem (bInH n + top.val) = 0 ∧ s.mem (bInS n + x₀.val) = 0) := by
                  rintro ⟨hh0, hs0⟩
                  rw [hinH_top] at hh0; rw [hinS_x0] at hs0
                  cases h1 : st.inH top <;> cases h2 : st.inS x₀ <;> simp_all
                have hst_eq :
                    s₁ = ⟨Function.update s.mem (bSHead n + x₀.val) newH, s.frontier⟩ := by
                  unfold s₁ popListStep
                  dsimp only
                  rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                    ite_eq_left hold_pos', clientState_bind_read, ite_eq_left hnew_pos',
                    clientState_bind_read, htop_val', clientState_bind_read,
                    clientState_bind_read, clientState_bind_write, hnew_eq]
                  by_cases hh0 : s.mem (bInH n + top.val) = 0
                  · have hsne : s.mem (bInS n + x₀.val) ≠ 0 := fun hs0 => hbr_false ⟨hh0, hs0⟩
                    simp only [hh0, ↓reduceIte, hsne]
                    rfl
                  · simp only [hh0, ↓reduceIte]
                    rfl
                have hres : (Memory.spec 0).clientResult s
                    (popListStep (⟨n, m⟩, ⟨ptr, st.calS.length⟩)) =
                    ⟨s.mem (bLNext n m + ptr), st₁.calS.length⟩ := by
                  unfold popListStep
                  dsimp only
                  rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                    ite_eq_left hold_pos', clientResult_bind_read, ite_eq_left hnew_pos',
                    clientResult_bind_read, htop_val', clientResult_bind_read,
                    clientResult_bind_read, clientResult_bind_write]
                  have hkeep := optPopStep_of_tail_cons_keep hst_tail hcond_bool
                  have hcal_eq : st₁.calS.length = st.calS.length := by
                    rw [show st₁.calS = st.calS from hkeep.1]
                  rw [hcal_eq]
                  by_cases hh0 : s.mem (bInH n + top.val) = 0
                  · have hsne : s.mem (bInS n + x₀.val) ≠ 0 := fun hs0 => hbr_false ⟨hh0, hs0⟩
                    simp only [hh0, ↓reduceIte, hsne]
                    rfl
                  · simp only [hh0, ↓reduceIte]
                    rfl
                refine ⟨hsafe, hv, hmc_step, hres, by rw [hst_eq], fun z hz => ?_, ?_⟩
                · rw [hst_eq]; dsimp only
                  exact Function.update_of_ne
                    (by have := x₀.isLt; omega) _ _
                · have hbase_stk : ∀ (p : ℕ) (zs : List (Fin n)),
                      ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem p zs →
                      ArenaListMem (bSNode n m) (bSPrev n m) sFree s₁.mem p zs :=
                    fun p zs hzs => hzs.mono_of_eq le_rfl
                      (fun q _ hq => by
                        rw [hst_eq]; dsimp only
                        rw [Function.update_of_ne
                          (by have := x₀.isLt; omega)])
                      (fun q _ hq => by
                        rw [hst_eq]; dsimp only
                        rw [Function.update_of_ne
                          (by have := x₀.isLt; omega)])
                  have hkeep := optPopStep_of_tail_cons_keep hst_tail hcond_bool
                  refine ⟨hsFree_pos, hsFree_le,
                    by rw [show st₁.calS = st.calS from hkeep.1]; exact hmem.calS_nodup,
                    fun x => by
                      rw [show st₁.inS = st.inS from hkeep.2, show st₁.calS = st.calS from hkeep.1]
                      exact hmem.inS_iff x,
                    fun u => ?_, fun x => ?_, ?_, fun x => ?_⟩
                  · rw [hst_eq]; dsimp only
                    rw [Function.update_of_ne
                      (by have := u.isLt; have := x₀.isLt; omega),
                      show st₁.inH = st.inH from optPopStep_inH st x₀]
                    exact hmem.inH_eq u
                  · rw [hst_eq]; dsimp only
                    rw [Function.update_of_ne
                      (by have := x.isLt; have := x₀.isLt; omega),
                      show st₁.inS = st.inS from hkeep.2]
                    exact hmem.inS_eq x
                  · rw [show st₁.calS = st.calS from hkeep.1]
                    exact hmem.calS_mem.mono_of_eq fun i hi => by
                      rw [hst_eq]; dsimp only
                      rw [Function.update_of_ne
                        (by have := x₀.isLt; omega)]
                  · rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (st.sufStacks x₀).tail
                      from optPopStep_sufStacks st x₀, hst_tail]
                    by_cases hxx : x = x₀
                    · subst hxx
                      rw [Function.update_self, hst_eq]; dsimp only
                      rw [Function.update_self]
                      have hmem_new : ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem
                          newH (top :: tail_rest) :=
                        .cons hnew_pos hnew_lt htop_val htail2
                      simpa only [hst_eq] using hbase_stk newH (top :: tail_rest) hmem_new
                    · rw [Function.update_of_ne hxx, hst_eq]; dsimp only
                      rw [Function.update_of_ne (fun heq => hxx (Fin.ext (by omega)))]
                      simpa only [hst_eq] using hbase_stk _ _ (hmem.stk_mem x)
        obtain ⟨hsafe1, hv1, hmc1, hres1, hfr1, hmod1, hmem1⟩ := hstep
        have hp1 := BoundedWhilePrefix.step (guard := fun _ (ps : PopState) => 0 < ps.ptr)
          (body := popListStep) (safe := PopListStepSafe) (w := w) (d := ⟨n, m⟩)
          hp hsafe1 hv1 hmc1
        rw [hres1] at hp1
        have hrest1 : ArenaListMem (bLPat n) (bLNext n m) lBound s₁.mem
            (s.mem (bLNext n m + ptr)) rest :=
          hrest.mono_of_eq le_rfl
            (fun q _ hq => hmod1 (bLPat n + q)
              (by omega))
            (fun q _ hq => hmod1 (bLNext n m + q)
              (by omega))
        obtain ⟨s₂, hp2, hfr2, hmod2, hmem2⟩ :=
          ih (s.mem (bLNext n m + ptr)) st₁ s₁ hrest1 hmem1 (hfr1.trans hsfr)
        have hcomp := hp1.trans hp2
        have ht_eq : 1 + rest.length = (x₀ :: rest).length := by simp; omega
        have hc_eq : 10 + 10 * rest.length = 10 * (x₀ :: rest).length := by simp; omega
        have hopt_eq : optPopList rest st₁ = optPopList (x₀ :: rest) st := rfl
        rw [ht_eq, hc_eq, hopt_eq] at hcomp
        rw [hopt_eq] at hmem2
        exact ⟨s₂, hcomp, hfr2.trans hfr1, fun z hz => (hmod2 z hz).trans (hmod1 z hz), hmem2⟩
  obtain ⟨s', hp, hfr', hmod', hmem'⟩ := hprefix xs ptr0 st₀ s₀ hxs hmem₀ rfl
  obtain ⟨hres, hst, hws, hv, hmc⟩ := hp.finish (fuel := m) (Nat.lt_irrefl 0) hlen
  refine ⟨hws, hv, hmc, hres, ?_, ?_, ?_⟩
  · dsimp only [popListProg]; rw [hst]; exact hfr'
  · intro z hz; dsimp only [popListProg]; rw [hst]; exact hmod' z hz
  · dsimp only [popListProg]; rw [hst]; exact hmem'

end Papers.arxiv_2102_02873
