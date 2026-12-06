module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.WordRAMAnnotate

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Yokoi Proposal Step (`yokoiDAStep`, Section 3.1)

Implements one proposal step of hospital-proposing Deferred Acceptance on `I \ B` (with capacities
`I.lower` and early abort when any deficient hospital exhausts its preference list) as a
`Memory.Prog (ℕ × ℕ)` subroutine, reusing `HRLQInstance.HospDAInv` from `YokoiAndAlgorithm.lean`.

## Main definitions

- `Papers.arxiv_2110_15559.extractMatching`: decodes `matchRes[0 .. m-1]` into a
  `ManyToOneMatching m n`.
- `Papers.arxiv_2110_15559.deletedEdgeSet`: the `Finset (Fin m × Fin n)` of acceptable edges
  marked with `deleted[e] > 0`.
- `Papers.arxiv_2110_15559.yokoiDAStep`: one proposal step of Yokoi's Deferred Acceptance.
- `Papers.arxiv_2110_15559.DAStateInv`: loop invariant maintained by `yokoiDAStep`.
- `Papers.arxiv_2110_15559.daRemEdges`: potential function measuring remaining hospital-CSR edges.

## Main results

- `Papers.arxiv_2110_15559.memoryCost_yokoiDAStep_le`: `O(1)` (`≤ 19`) memory cost per step.
- `Papers.arxiv_2110_15559.yokoiDAStep_spec`: preservation of `DAStateInv` and strict decrease of
  the termination rank `if sp = 0 then 0 else daRemEdges I s + 1`.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-! ### 1. Matching & Deleted-Edge Decoding and Program Definition -/

/-- Decode the resident matching stored at `matchResBase m n E .. matchResBase m n E + m - 1`
(entries `< n` denote matched hospitals; `≥ n` denotes unmatched). -/
@[expose] def extractMatching {m n : ℕ} (E : ℕ) (s : Memory.State) : ManyToOneMatching m n where
  hospital r :=
    let h := s.mem (matchResBase m n E + r.1)
    if hh : h < n then some ⟨h, hh⟩ else none

/-- The subset `B ⊆ I.edges` of acceptable edges currently marked deleted (`deleted[e] > 0`). -/
@[expose] def deletedEdgeSet {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State) :
    Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦
    ∃ (_ : p.1 ∈ I.hospPref p.2),
      0 < s.mem (deletedBase m n I.edges.card +
        (hospOffVal I p.2.1 + (I.hospPref p.2).idxOf p.1))


/-- Projection lemma for `extractMatching`: avoids cross-file unfolding. -/
theorem extractMatching_hospital {m n : ℕ} (E : ℕ) (s : Memory.State) (r : Fin m) :
    (extractMatching (m := m) (n := n) E s).hospital r =
      let h := s.mem (matchResBase m n E + r.1)
      if hh : h < n then some ⟨h, hh⟩ else none := rfl

/-- Membership characterization for `deletedEdgeSet`: avoids cross-file unfolding. -/
theorem mem_deletedEdgeSet {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (p : Fin m × Fin n) :
    p ∈ deletedEdgeSet I s ↔
      ∃ (_ : p.1 ∈ I.hospPref p.2),
        0 < s.mem (deletedBase m n I.edges.card +
          (hospOffVal I p.2.1 + (I.hospPref p.2).idxOf p.1)) := by
  simp [deletedEdgeSet]

/-- One proposal step of hospital-proposing Deferred Acceptance with early abort. -/
@[expose] def yokoiDAStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((m, n), E), (sp, _)) => do
    let sp1 := sp - 1
    let h ← Memory.read (stackBase m n E + sp1)
    let p ← Memory.read (ptrBase m n E + h)
    let eEnd ← Memory.read (hospOffBase m n E + h + 1)
    if p = eEnd then
      pure (0, 0)
    else
      Memory.write (ptrBase m n E + h) (p + 1)
      let del ← Memory.read (deletedBase m n E + p)
      if 0 < del then
        Memory.write (stackBase m n E + sp1) h
        pure (sp1 + 1, 1)
      else
        let r ← Memory.read (hospAdjBase m n E + p)
        let rk ← Memory.read (edgeResRankBase m n E + p)
        let curRk ← Memory.read (matchRankBase m n E + r)
        if rk < curRk then
          let oldH ← Memory.read (matchResBase m n E + r)
          let hh ← Memory.read (heldBase m n E + h)
          let lh ← Memory.read (lowersBase + h)
          Memory.write (matchResBase m n E + r) h
          Memory.write (matchRankBase m n E + r) rk
          Memory.write (heldBase m n E + h) (hh + 1)
          let sp2 ←
            if hh + 1 < lh then
              Memory.write (stackBase m n E + sp1) h
              pure (sp1 + 1)
            else
              pure sp1
          if oldH < n then
            let ho ← Memory.read (heldBase m n E + oldH)
            let lo ← Memory.read (lowersBase + oldH)
            Memory.write (heldBase m n E + oldH) (ho - 1)
            if ho = lo then
              Memory.write (stackBase m n E + sp2) oldH
              pure (sp2 + 1, 1)
            else
              pure (sp2, 1)
          else
            pure (sp2, 1)
        else
          Memory.write (stackBase m n E + sp1) h
          pure (sp1 + 1, 1)


/-! ### 2. Loop Invariant and Correctness Proof -/

/-- Exact memory invariant maintained throughout `yokoiDAProg`. -/
structure DAStateInv {m n : ℕ} (I : HRLQInstance m n) (s₀ : Memory.State)
    (sp ok : ℕ) (s : Memory.State) : Prop where
  /-- All cells below `matchResBase` are untouched (input, ranks, `deleted`, `choice`). -/
  pres_below : ∀ a < matchResBase m n I.edges.card, s.mem a = s₀.mem a
  /-- Frontier is preserved. -/
  frontier_eq : s.frontier = s₀.frontier
  /-- `ok ∈ {0, 1}`. -/
  ok_le : ok ≤ 1
  /-- Stack size `sp ≤ n`. -/
  sp_le : sp ≤ n
  /-- Every hospital pointer stays within its CSR slice `[hospOffVal h, hospOffVal (h+1)]`. -/
  ptr_bounds : ∀ h : Fin n,
    hospOffVal I h.1 ≤ s.mem (ptrBase m n I.edges.card + h.1) ∧
    s.mem (ptrBase m n I.edges.card + h.1) ≤ hospOffVal I (h.1 + 1)
  /-- `matchRes[r] ≤ n` for all `r < m`. -/
  matchRes_le : ∀ r : Fin m, s.mem (matchResBase m n I.edges.card + r.1) ≤ n
  /-- `matchRank[r]` equals `I.resRank r (M.hospital r)` if matched, or `E + 1` if unmatched. -/
  matchRank_eq : ∀ r : Fin m,
    s.mem (matchRankBase m n I.edges.card + r.1) =
      match (extractMatching I.edges.card s).hospital r with
      | some h => I.resRank r (some h)
      | none => I.edges.card + 1
  /-- `held[h]` equals `(M.residents h).card`. -/
  held_eq : ∀ h : Fin n,
    s.mem (heldBase m n I.edges.card + h.1) =
      ((extractMatching (m := m) (n := n) I.edges.card s).residents h).card
  /-- Abstract hospital-proposing DA invariant holds for `M = extractMatching E s` and `ptr`. -/
  hospInv : I.HospDAInv (deletedEdgeSet I s₀) (extractMatching I.edges.card s)
    (fun h ↦ s.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1)
  /-- When `ok = 1`, `stack[0 .. sp - 1]` contains each deficient hospital `< n` once. -/
  stack_ok : ok = 1 →
    (∀ i < sp, s.mem (stackBase m n I.edges.card + i) < n) ∧
    (∀ i < sp, ∀ j < sp,
      s.mem (stackBase m n I.edges.card + i) = s.mem (stackBase m n I.edges.card + j) → i = j) ∧
    (∀ h : Fin n,
      (∃ i < sp, s.mem (stackBase m n I.edges.card + i) = h.1) ↔
        ((extractMatching (m := m) (n := n) I.edges.card s).residents h).card < I.lower h)
  /-- When `ok = 0`, `sp = 0` and some hospital exhausted its preference list while deficient. -/
  abort_ok : ok = 0 → sp = 0 ∧
    ∃ h₀ : Fin n,
      s.mem (ptrBase m n I.edges.card + h₀.1) = hospOffVal I (h₀.1 + 1) ∧
      ((extractMatching (m := m) (n := n) I.edges.card s).residents h₀).card < I.lower h₀

/-- Potential function: total remaining unexplored hospital-CSR edges
`∑ h, (hospOffVal (h + 1) - ptr[h])`. -/
@[expose] def daRemEdges {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State) : ℕ :=
  ∑ h : Fin n, (hospOffVal I (h.1 + 1) - s.mem (ptrBase m n I.edges.card + h.1))

/-- Internal helper `daRemEdges_le` for the split verification module. -/
lemma daRemEdges_le {m n : ℕ} (I : HRLQInstance m n) {s₀ s : Memory.State} {sp ok : ℕ}
    (hI : DAStateInv I s₀ sp ok s) : daRemEdges I s ≤ I.edges.card := by
  unfold daRemEdges
  calc ∑ h : Fin n, (hospOffVal I (h.1 + 1) - s.mem (ptrBase m n I.edges.card + h.1))
      ≤ ∑ h : Fin n, (I.hospPref h).length := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hb := hI.ptr_bounds h
        have hs := hospOffVal_succ I h
        omega
    _ = I.edges.card := I.card_edges_eq_sum_hospPref.symm

/-- Core 5-array linear layout chain for DA scratch arrays, keeping `omega` certificates tiny. -/
private structure HRLQDAOrder (m n E : ℕ) : Prop where
  lo_le : lowersBase + n ≤ matchResBase m n E
  mr_eq : matchResBase m n E + m = matchRankBase m n E
  mk_eq : matchRankBase m n E + m = ptrBase m n E
  pt_eq : ptrBase m n E + n = heldBase m n E
  hd_eq : heldBase m n E + n = stackBase m n E

private lemma hrlqDAOrder (m n E : ℕ) : HRLQDAOrder m n E := by
  obtain ⟨h_lo, _, _, h_in, h_ie, h_de, h_ch, h_mr, _, _, _, _, _, _⟩ := hrlqDALayout m n E
  exact ⟨by omega, rfl, rfl, rfl, rfl⟩

private lemma daState_annotated {m n : ℕ} (I : HRLQInstance m n) {s₀ s : Memory.State} {sp ok : ℕ}
    (hA : Annotated I s₀) (hI : DAStateInv I s₀ sp ok s) : Annotated I s := by
  obtain ⟨_, _, _, _, h_ie, h_de, h_ch, h_mr, _, _, _, _, _, _⟩ := hrlqDALayout m n I.edges.card
  have hL : InputLoaded I s := hA.loaded.of_agree_lt fun a ha ↦ hI.pres_below a (by omega)
  exact ⟨hL, fun h j hj ↦ by
    have heE : hospOffVal I h.1 + j < I.edges.card := by
      have h1 := hospOffVal_succ I h
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
      rw [hospOffVal_last] at h2; omega
    rw [hI.pres_below _ (by omega)]
    exact hA.edge_resRank h j hj⟩

private lemma daRemEdges_inc_ptr {m n : ℕ} (I : HRLQInstance m n) {s s' : Memory.State}
    (h : Fin n) (hp_lt : s.mem (ptrBase m n I.edges.card + h.1) < hospOffVal I (h.1 + 1))
    (hp_inc : s'.mem (ptrBase m n I.edges.card + h.1) =
      s.mem (ptrBase m n I.edges.card + h.1) + 1)
    (hp_other : ∀ h' : Fin n, h' ≠ h →
      s'.mem (ptrBase m n I.edges.card + h'.1) = s.mem (ptrBase m n I.edges.card + h'.1)) :
    daRemEdges I s' + 1 = daRemEdges I s := by
  unfold daRemEdges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ h)]
  have hsum_eq : ∑ x ∈ Finset.univ.erase h,
      (hospOffVal I (x.1 + 1) - s'.mem (ptrBase m n I.edges.card + x.1)) =
      ∑ x ∈ Finset.univ.erase h,
        (hospOffVal I (x.1 + 1) - s.mem (ptrBase m n I.edges.card + x.1)) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hp_other x (Finset.ne_of_mem_erase hx)]
  rw [hsum_eq, hp_inc]
  omega

private lemma memoryCost_ite_le_max {α : Type} {c : Prop} [Decidable c]
    {p q : Memory.Prog α} {s : Memory.State} {k1 k2 : ℕ}
    (h1 : memoryCost p s ≤ k1) (h2 : memoryCost q s ≤ k2) :
    memoryCost (if c then p else q) s ≤ max k1 k2 := by
  split_ifs <;> omega

/-- Internal helper `memoryCost_yokoiDAStep_le` for the split verification module. -/
lemma memoryCost_yokoiDAStep_le (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (yokoiDAStep d) s ≤ 19 := by
  rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨sp, ok⟩⟩
  unfold yokoiDAStep
  refine le_trans (memoryCost_bind_le (memoryCost_read _ s).le fun h t1 ↦
    memoryCost_bind_le (memoryCost_read _ t1).le fun p t2 ↦
      memoryCost_bind_le (memoryCost_read _ t2).le fun eEnd t3 ↦
        memoryCost_ite_le_max (memoryCost_pure _ t3).le
          (memoryCost_bind_le (memoryCost_write _ _ t3).le fun _ t4 ↦
            memoryCost_bind_le (memoryCost_read _ t4).le fun del t5 ↦
              memoryCost_ite_le_max
                (memoryCost_bind_le (memoryCost_write _ _ t5).le fun _ t6 ↦
                  (memoryCost_pure _ t6).le)
                (memoryCost_bind_le (memoryCost_read _ t5).le fun r t6 ↦
                  memoryCost_bind_le (memoryCost_read _ t6).le fun rk t7 ↦
                    memoryCost_bind_le (memoryCost_read _ t7).le fun curRk t8 ↦
                      memoryCost_ite_le_max
                        (memoryCost_bind_le (memoryCost_read _ t8).le fun oldH t9 ↦
                          memoryCost_bind_le (memoryCost_read _ t9).le fun hh t10 ↦
                            memoryCost_bind_le (memoryCost_read _ t10).le fun lh t11 ↦
                              memoryCost_bind_le (memoryCost_write _ _ t11).le fun _ t12 ↦
                                memoryCost_bind_le (memoryCost_write _ _ t12).le fun _ t13 ↦
                                  memoryCost_bind_le (memoryCost_write _ _ t13).le fun _ t14 ↦
                                    have hjp : ∀ sp2 u, memoryCost (if oldH < n then do
                                        let ho ← Memory.read (heldBase m n E + oldH)
                                        let lo ← Memory.read (lowersBase + oldH)
                                        Memory.write (heldBase m n E + oldH) (ho - 1)
                                        if ho = lo then do
                                          Memory.write (stackBase m n E + sp2) oldH
                                          pure (sp2 + 1, 1)
                                        else pure (sp2, 1)
                                      else pure (sp2, 1)) u ≤
                                        max (1 + (1 + (1 + max (1 + 0) 0))) 0 :=
                                      fun sp2 u ↦
                                        memoryCost_ite_le_max
                                          (memoryCost_bind_le (memoryCost_read _ u).le fun ho u1 ↦
                                            memoryCost_bind_le (memoryCost_read _ u1).le fun lo u2 ↦
                                              memoryCost_bind_le (memoryCost_write _ _ u2).le
                                                fun _ u3 ↦
                                                memoryCost_ite_le_max
                                                  (memoryCost_bind_le (memoryCost_write _ _ u3).le
                                                    fun _ u4 ↦ (memoryCost_pure _ u4).le)
                                                  (memoryCost_pure _ u3).le)
                                          (memoryCost_pure _ u).le
                                    memoryCost_ite_le_max
                                      (memoryCost_bind_le (memoryCost_write _ _ t14).le fun _ t15 ↦
                                        memoryCost_bind_le (memoryCost_pure _ t15).le fun sp2 t16 ↦
                                          hjp sp2 t16)
                                      (memoryCost_bind_le (memoryCost_pure _ t14).le fun sp2 t15 ↦
                                        hjp sp2 t15))
                        (memoryCost_bind_le (memoryCost_write _ _ t8).le fun _ t9 ↦
                          (memoryCost_pure _ t9).le)))) (by decide)

private lemma yokoiDAStep_eval_abort {m n E sp ok : ℕ} (s : Memory.State)
    (h_end : s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) =
      s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1)) :
    (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok))) = (0, 0) ∧
    (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok))) = s := by
  unfold yokoiDAStep
  constructor <;> (
    first
    | rw [clientResult_bind, clientResult_read, clientState_read, clientResult_bind,
        clientResult_read, clientState_read, clientResult_bind, clientResult_read, clientState_read]
    | rw [clientState_bind, clientResult_read, clientState_read, clientState_bind,
        clientResult_read, clientState_read, clientState_bind, clientResult_read, clientState_read]
    simp only [h_end, ↓reduceIte, client_simps])

private lemma yokoiDAStep_eval_deleted {m n E sp ok : ℕ} (s : Memory.State)
    (h_end : s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
      s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1))
    (h_del : 0 < Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (deletedBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))))) :
    let h := s.mem (stackBase m n E + (sp - 1))
    let p := s.mem (ptrBase m n E + h)
    (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok))) = (sp - 1 + 1, 1) ∧
    (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok))) =
      { s with mem := (Function.update (Function.update s.mem (ptrBase m n E + h) (p + 1))
          (stackBase m n E + (sp - 1)) h) } := by
  unfold yokoiDAStep
  constructor <;> (
    first
    | rw [clientResult_bind, clientResult_read, clientState_read, clientResult_bind,
        clientResult_read, clientState_read, clientResult_bind, clientResult_read, clientState_read]
    | rw [clientState_bind, clientResult_read, clientState_read, clientState_bind,
        clientResult_read, clientState_read, clientState_bind, clientResult_read, clientState_read]
    simp only [h_end, ↓reduceIte]
    first
    | rw [clientResult_bind, clientState_write, clientResult_bind, clientResult_read,
        clientState_read]
    | rw [clientState_bind, clientState_write, clientState_bind, clientResult_read,
        clientState_read]
    simp only [h_del, ↓reduceIte, client_simps])

private lemma yokoiDAStep_eval_reject {m n E sp ok r rk curRk : ℕ} (s : Memory.State)
    (h_end : s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
      s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1))
    (h_del : ¬ 0 < Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (deletedBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))))
    (hr : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (hospAdjBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))) = r)
    (hrk : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (edgeResRankBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))) = rk)
    (hcur : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (matchRankBase m n E + r) = curRk)
    (hrej : ¬ rk < curRk) :
    let h := s.mem (stackBase m n E + (sp - 1))
    let p := s.mem (ptrBase m n E + h)
    (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok))) = (sp - 1 + 1, 1) ∧
    (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok))) =
      { s with mem := (Function.update (Function.update s.mem (ptrBase m n E + h) (p + 1))
          (stackBase m n E + (sp - 1)) h) } := by
  unfold yokoiDAStep
  constructor <;> (
    first
    | rw [clientResult_bind, clientResult_read, clientState_read, clientResult_bind,
        clientResult_read, clientState_read, clientResult_bind, clientResult_read, clientState_read]
    | rw [clientState_bind, clientResult_read, clientState_read, clientState_bind,
        clientResult_read, clientState_read, clientState_bind, clientResult_read, clientState_read]
    simp only [h_end, ↓reduceIte]
    first
    | rw [clientResult_bind, clientState_write, clientResult_bind, clientResult_read,
        clientState_read]
    | rw [clientState_bind, clientState_write, clientState_bind, clientResult_read,
        clientState_read]
    simp only [h_del, ↓reduceIte]
    first
    | rw [clientResult_bind, clientResult_read, clientState_read, clientResult_bind,
        clientResult_read, clientState_read, clientResult_bind, clientResult_read, clientState_read]
    | rw [clientState_bind, clientResult_read, clientState_read, clientState_bind,
        clientResult_read, clientState_read, clientState_bind, clientResult_read, clientState_read]
    simp only [hr, hrk, hcur, hrej, ↓reduceIte, client_simps])

private lemma yokoiDAStep_eval_accept {m n E sp ok r rk curRk oldH hh lh : ℕ} (s : Memory.State)
    (h_end : s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
      s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1))
    (h_del : ¬ 0 < Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (deletedBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))))
    (hr : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (hospAdjBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))) = r)
    (hrk : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (edgeResRankBase m n E + s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))) = rk)
    (hcur : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (matchRankBase m n E + r) = curRk)
    (hacc : rk < curRk)
    (hold : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (matchResBase m n E + r) = oldH)
    (hhh : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (heldBase m n E + s.mem (stackBase m n E + (sp - 1))) = hh)
    (hlh : Function.update s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1)))
      (s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) + 1)
      (lowersBase + s.mem (stackBase m n E + (sp - 1))) = lh) :
    let h := s.mem (stackBase m n E + (sp - 1))
    let p := s.mem (ptrBase m n E + h)
    let mem1 := Function.update s.mem (ptrBase m n E + h) (p + 1)
    let mem2 := Function.update (Function.update (Function.update mem1
      (matchResBase m n E + r) h) (matchRankBase m n E + r) rk) (heldBase m n E + h) (hh + 1)
    let sp2 := if hh + 1 < lh then sp - 1 + 1 else sp - 1
    let mem3 := if hh + 1 < lh then Function.update mem2 (stackBase m n E + (sp - 1)) h else mem2
    let tail : Memory.Prog (ℕ × ℕ) :=
      if oldH < n then do
        let ho ← Memory.read (heldBase m n E + oldH)
        let lo ← Memory.read (lowersBase + oldH)
        Memory.write (heldBase m n E + oldH) (ho - 1)
        if ho = lo then do
          Memory.write (stackBase m n E + sp2) oldH
          pure (sp2 + 1, 1)
        else pure (sp2, 1)
      else pure (sp2, 1)
    (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok))) =
      (Memory.spec 0).clientResult { s with mem := mem3 } tail ∧
    (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok))) =
      (Memory.spec 0).clientState { s with mem := mem3 } tail := by
  unfold yokoiDAStep
  constructor <;> (
    try rw [clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read]
    try rw [clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read]
    simp only [h_end, ↓reduceIte]
    try rw [clientResult_bind, clientState_write, clientResult_bind, clientResult_read,
      clientState_read]
    try rw [clientState_bind, clientState_write, clientState_bind, clientResult_read,
      clientState_read]
    simp only [h_del, ↓reduceIte]
    try rw [clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read]
    try rw [clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read]
    simp only [hr, hrk, hcur, hacc, ↓reduceIte]
    try rw [clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read,
      clientResult_bind, clientResult_read, clientState_read]
    try rw [clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read,
      clientState_bind, clientResult_read, clientState_read]
    simp only [hold, hhh, hlh]
    try rw [clientResult_bind, clientState_write, clientResult_bind, clientState_write,
      clientResult_bind, clientState_write]
    try rw [clientState_bind, clientState_write, clientState_bind, clientState_write,
      clientState_bind, clientState_write]
    by_cases hlt : hh + 1 < lh
    · simp only [hlt, ↓reduceIte]
      first
      | rw [clientResult_bind, clientState_write, clientResult_bind, clientResult_pure,
          clientState_pure]
      | rw [clientState_bind, clientState_write, clientState_bind, clientResult_pure,
          clientState_pure]
    · simp only [hlt, ↓reduceIte]
      first
      | rw [clientResult_bind, clientResult_pure, clientState_pure]
      | rw [clientState_bind, clientResult_pure, clientState_pure])

/-- Internal accept-branch helper for `yokoiDAStep_spec`. -/
private lemma yokoiDAStep_spec_accept {m n : ℕ} (I : HRLQInstance m n) {s₀ s : Memory.State}
    (hA : Annotated I s₀) {sp ok : ℕ} (hI : DAStateInv I s₀ sp ok s) (hsp : 0 < sp)
    (hp_end : s.mem (ptrBase m n I.edges.card + s.mem (stackBase m n I.edges.card + (sp - 1))) ≠
      hospOffVal I (s.mem (stackBase m n I.edges.card + (sp - 1)) + 1))
    (hdel : ¬ 0 < s.mem (deletedBase m n I.edges.card +
      s.mem (ptrBase m n I.edges.card + s.mem (stackBase m n I.edges.card + (sp - 1)))))
    (hacc_r : s.mem (edgeResRankBase m n I.edges.card +
      s.mem (ptrBase m n I.edges.card + s.mem (stackBase m n I.edges.card + (sp - 1)))) <
      s.mem (matchRankBase m n I.edges.card +
        s.mem (hospAdjBase m n I.edges.card +
          s.mem (ptrBase m n I.edges.card + s.mem (stackBase m n I.edges.card + (sp - 1)))))) :
    let E := I.edges.card
    let res := (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok)))
    let s' := (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok)))
    DAStateInv I s₀ res.1 res.2 s' ∧
    (if res.1 = 0 then 0 else daRemEdges I s' + 1) < daRemEdges I s + 1 := by
  set E := I.edges.card
  obtain ⟨hB_lo, hB_mr, hB_mk, hB_pt, hB_hd⟩ := hrlqDAOrder m n E
  have hB_mrE : matchResBase m n I.edges.card = matchResBase m n E := rfl
  have hok1 : ok = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI.ok_le with h0 | h1
    · exfalso; have := (hI.abort_ok h0).1; omega
    · exact h1
  obtain ⟨hst_lt, hst_inj, hst_iff⟩ := hI.stack_ok hok1
  have hA_s : Annotated I s := daState_annotated I hA hI
  have hL : InputLoaded I s := hA_s.loaded
  set sp1 := sp - 1
  have hsp1_lt : sp1 < sp := by omega
  have hh_lt : s.mem (stackBase m n E + sp1) < n := hst_lt sp1 hsp1_lt
  let h : Fin n := ⟨s.mem (stackBase m n E + sp1), hh_lt⟩
  have hh_def : ((extractMatching E s).residents h).card < I.lower h :=
    (hst_iff h).1 ⟨sp1, hsp1_lt, rfl⟩
  set p := s.mem (ptrBase m n E + h.1)
  have hp_b := hI.ptr_bounds h
  have heEnd : s.mem (hospOffBase m n E + h.1 + 1) = hospOffVal I (h.1 + 1) := by
    simpa [Nat.add_assoc] using hL.mem_hospOff (h.1 + 1) (Nat.add_one_le_iff.2 h.2)
  have hrem_dec : ∀ (s' : Memory.State), p < hospOffVal I (h.1 + 1) →
      s'.mem (ptrBase m n E + h.1) = p + 1 →
      (∀ h' : Fin n, h' ≠ h → s'.mem (ptrBase m n E + h'.1) = s.mem (ptrBase m n E + h'.1)) →
      daRemEdges I s' + 1 = daRemEdges I s :=
    fun _ ↦ daRemEdges_inc_ptr I h
  change p ≠ hospOffVal I (h.1 + 1) at hp_end
  change ¬ 0 < s.mem (deletedBase m n E + p) at hdel
  have hp_lt : p < hospOffVal I (h.1 + 1) := lt_of_le_of_ne hp_b.2 hp_end
  have hj : p - hospOffVal I h.1 < (I.hospPref h).length := by
    have := hospOffVal_succ I h; dsimp only [E, p] at hp_b hp_lt ⊢; omega
  have hp_eq : hospOffVal I h.1 + (p - hospOffVal I h.1) = p := by
    dsimp only [E, p] at hp_b ⊢; omega
  have hpE : p < E := by
    have h1 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
    rw [hospOffVal_last] at h1; omega
  let r : Fin m := (I.hospPref h)[p - hospOffVal I h.1]'hj
  have hr_idx : (I.hospPref h).idxOf r = p - hospOffVal I h.1 := by
    have hget : (I.hospPref h)[p - hospOffVal I h.1]'hj = r := rfl
    rw [← hget, List.Nodup.idxOf_getElem (I.hospPref_nodup h)]
  have hLay : hospAdjBase m n E + E ≤ ptrBase m n E ∧
      edgeResRankBase m n E + E ≤ ptrBase m n E ∧
      deletedBase m n E + E ≤ matchResBase m n E ∧
      matchResBase m n E ≤ ptrBase m n E ∧
      matchRankBase m n E + m = ptrBase m n E := by
    have hL := hrlqDALayout m n E
    have := hL.hospAdj_eq; have := hL.inputEnd_eq; have := hL.inputEnd_le_err
    have := hL.deleted_eq; have := hL.choice_eq; have := hL.matchRes_eq
    have := hL.matchRank_eq; have := hL.ptr_eq; omega
  have hdel_eq : s.mem (deletedBase m n E + p) = s₀.mem (deletedBase m n E + p) :=
    hI.pres_below _ (by have := hLay.2.2.1; dsimp only [E] at *; omega)
  have hdel_mem : (r, h) ∈ deletedEdgeSet I s₀ ↔ 0 < s.mem (deletedBase m n E + p) := by
    unfold deletedEdgeSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_idx, hp_eq, hdel_eq]
    exact ⟨fun ⟨_, hpos⟩ ↦ hpos, fun hpos ↦ ⟨List.getElem_mem hj, hpos⟩⟩
  -- Branch 2: edge `p` is deleted (`0 < deleted[p]`).
  have hnot_del : (r, h) ∉ deletedEdgeSet I s₀ := fun hm ↦ hdel (hdel_mem.1 hm)
  have hdel' : ¬ 0 < (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (deletedBase m n E +
    p) := by
    rw [Function.update_of_ne (by have := hLay.2.2.1; have := hLay.2.2.2.1; omega)]
    exact hdel
  have hread_r : (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (hospAdjBase m n E + p) =
    r.1 := by
    rw [Function.update_of_ne (by have := hLay.1; omega)]
    simpa [r, hp_eq, Nat.add_assoc] using hL.mem_hospAdj h (p - hospOffVal I h.1) hj
  have hread_rk : (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (edgeResRankBase m n E +
    p) =
      I.resRank r (some h) := by
    rw [Function.update_of_ne (by have := hLay.2.1; omega)]
    simpa [r, hp_eq] using hA_s.edge_resRank h (p - hospOffVal I h.1) hj
  have hread_curRk : (Function.update s.mem (ptrBase m n E + h.1) (p +
    1)) (matchRankBase m n E + r.1) =
      s.mem (matchRankBase m n E + r.1) := by
    rw [Function.update_of_ne (by have := hLay.2.2.2.2; omega)]
  have hrk_lt_E : I.resRank r (some h) < E + 1 := by
    have hr_acc : h ∈ I.resPref r := (I.mem_resPref_iff r h).2 (List.getElem_mem hj)
    have hlen_le : (I.resPref r).length ≤ E := by
      dsimp only [E]
      rw [I.card_edges_eq_sum_resPref]
      exact Finset.single_le_sum (f := fun r' : Fin m ↦ (I.resPref r').length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hlt := List.idxOf_lt_length_of_mem hr_acc
    rw [ManyToOneInstance.resRank_some]
    omega
  -- Compare `I.resRank r (some h)` with `curRk = s.mem (matchRankBase + r)`.
  have hacc_r : I.resRank r (some h) < s.mem (matchRankBase m n E + r.1) := by
    have hr_s : s.mem (hospAdjBase m n E + p) = r.1 := by
      simpa [r, hp_eq, Nat.add_assoc] using hL.mem_hospAdj h (p - hospOffVal I h.1) hj
    have hrk_s : s.mem (edgeResRankBase m n E + p) = I.resRank r (some h) := by
      simpa [r, hp_eq] using hA_s.edge_resRank h (p - hospOffVal I h.1) hj
    change s.mem (edgeResRankBase m n E + p) <
      s.mem (matchRankBase m n E + s.mem (hospAdjBase m n E + p)) at hacc_r
    rwa [hr_s, hrk_s] at hacc_r
  -- First note `oldH ≠ h`: if `r` was matched to `h`, then `curRk = I.resRank r (some h)`,
  -- contradicting `hacc_r`!
  set oldH := s.mem (matchResBase m n E + r.1)
  have holdH_le : oldH ≤ n := hI.matchRes_le r
  have holdH_ne_h : oldH ≠ h.1 := by
    intro hEq
    have hMr : (extractMatching E s).hospital r = some h := by
      unfold extractMatching; simp [oldH, hEq, h.2]
    have := hI.matchRank_eq r
    rw [hMr] at this
    dsimp only [E] at this hacc_r
    omega
  set hh := s.mem (heldBase m n E + h.1)
  have hhh_eq : hh = ((extractMatching E s).residents h).card := hI.held_eq h
  have hread_lh : s.mem (lowersBase + h.1) = I.lower h := hL.mem_lowers h
  -- Compute the updated state `mem_mid` after updating `ptr[h]`, `matchRes[r]`,
  -- `matchRank[r]`, `held[h]`.
  let mem1 := Function.update s.mem (ptrBase m n E + h.1) (p + 1)
  let mem2 := Function.update (Function.update (Function.update mem1
    (matchResBase m n E + r.1) h.1) (matchRankBase m n E + r.1) (I.resRank r (some h)))
    (heldBase m n E + h.1) (hh + 1)
  -- Key facts on `extractMatching` after updating `matchRes[r] := h`:
  let M_old := extractMatching (m := m) (n := n) E s
  let M_new : ManyToOneMatching m n := ⟨Function.update M_old.hospital r (some h)⟩
  have hMr_not_h : M_old.hospital r ≠ some h := by
    intro hMr
    have := hI.matchRank_eq r
    dsimp only [M_old] at hMr
    rw [hMr] at this
    dsimp only [E] at this hacc_r
    omega
  have hres_h_new : M_new.residents h = insert r (M_old.residents h) := by
    ext r'
    simp only [ManyToOneMatching.mem_residents, Finset.mem_insert, M_new]
    by_cases hEq : r' = r
    · subst hEq; simp
    · simp [hEq]
  have hcard_h_new : (M_new.residents h).card = (M_old.residents h).card + 1 := by
    rw [hres_h_new, Finset.card_insert_of_notMem (by
      rw [ManyToOneMatching.mem_residents]; exact hMr_not_h)]
  have hcard_other_new : ∀ h' : Fin n, h' ≠ h →
      (M_new.residents h').card =
        if M_old.hospital r = some h' then (M_old.residents h').card - 1
        else (M_old.residents h').card := by
    intro h' hne
    by_cases hMr' : M_old.hospital r = some h'
    · have hEq : M_new.residents h' = (M_old.residents h').erase r := by
        ext r'
        simp only [ManyToOneMatching.mem_residents, Finset.mem_erase, M_new]
        by_cases hr' : r' = r
        · subst hr'; simp [hne.symm]
        · simp [hr']
      simp only [hMr', ↓reduceIte]
      rw [hEq, Finset.card_erase_of_mem (ManyToOneMatching.mem_residents.2 hMr')]
    · have hEq : M_new.residents h' = M_old.residents h' := by
        ext r'
        simp only [ManyToOneMatching.mem_residents, M_new]
        by_cases hr' : r' = r
        · subst hr'; simp [hne.symm, hMr']
        · simp [Function.update_of_ne hr']
      simp only [hMr', ↓reduceIte]
      exact congrArg Finset.card hEq
  -- Helper: `M_new` satisfies `HospDAInv` with updated `ptr[h] := p + 1`!
  have hHospInv_new : I.HospDAInv (deletedEdgeSet I s₀) M_new
      (Function.update (fun h' ↦ s.mem (ptrBase m n E + h'.1) - hospOffVal I h'.1) h
        (p + 1 - hospOffVal I h.1)) := by
    refine
      { ir := fun r' h' hMr' ↦ ?_
        cap := fun h' ↦ ?_
        ptr_le := fun h' ↦ ?_
        held_lt_ptr := fun h' r' hMr' ↦ ?_
        proposed_le := fun h' r' hr' hnotB hrk ↦ ?_ }
    · simp only [M_new] at hMr'
      by_cases hr' : r' = r
      · subst hr'
        rw [Function.update_self] at hMr'
        obtain rfl := Option.some.inj hMr'
        have hr_hosp : r ∈ I.hospPref h := List.getElem_mem hj
        have hh_res : h ∈ I.resPref r := (I.mem_resPref_iff r h).2 hr_hosp
        exact ⟨List.mem_filter.2 ⟨hh_res, decide_eq_true hnot_del⟩,
          List.mem_filter.2 ⟨hr_hosp, decide_eq_true hnot_del⟩⟩
      · rw [Function.update_of_ne hr'] at hMr'
        exact hI.hospInv.ir r' h' hMr'
    · by_cases hEq : h' = h
      · subst hEq; rw [hcard_h_new]; dsimp only [M_old]; omega
      · rw [hcard_other_new h' hEq]
        have hc := hI.hospInv.cap h'
        dsimp only [M_old, E] at hc ⊢
        split_ifs <;> omega
    · by_cases hEq : h' = h
      · subst hEq; simp only [Function.update_self]; have := hospOffVal_succ I h; omega
      · rw [Function.update_of_ne hEq]; exact hI.hospInv.ptr_le h'
    · simp only [M_new] at hMr'
      by_cases hr' : r' = r
      · subst hr'
        rw [Function.update_self] at hMr'
        obtain rfl := Option.some.inj hMr'
        simp only [Function.update_self]
        rw [ManyToOneInstance.hospRank, hr_idx]; omega
      · rw [Function.update_of_ne hr'] at hMr'
        have hold := hI.hospInv.held_lt_ptr h' r' hMr'
        by_cases hEq : h' = h
        · subst hEq; simp only [Function.update_self]; dsimp only [E, p] at hold ⊢; omega
        · rw [Function.update_of_ne hEq]; exact hold
    · -- `r'` strictly improved if `r' = r`, stayed same otherwise!
      have hle_M : I.resRank r' (M_new.hospital r') ≤ I.resRank r' (M_old.hospital r') := by
        simp only [M_new]
        by_cases hr_eq : r' = r
        · subst hr_eq
          rw [Function.update_self]
          have hmk := hI.matchRank_eq r
          cases hMold : M_old.hospital r with
          | none => exact I.resRank_le_resRank_none r (some h)
          | some h_old =>
            dsimp only [M_old] at hMold
            rw [hMold] at hmk
            dsimp only at hmk
            dsimp only [E] at hacc_r
            omega
        · rw [Function.update_of_ne hr_eq]
      by_cases hEq : h' = h
      · subst hEq
        simp only [Function.update_self] at hrk
        by_cases hr_eq : r' = r
        · subst hr_eq; simp [M_new]
        · have hrk_ne : I.hospRank h r' ≠ p - hospOffVal I h.1 := by
            intro hEq'; rw [← hr_idx] at hEq'
            exact hr_eq ((List.idxOf_inj hr').1 hEq')
          exact hle_M.trans (hI.hospInv.proposed_le h r' hr' hnotB (by
            dsimp only [E, p] at hrk hrk_ne ⊢; omega))
      · rw [Function.update_of_ne hEq] at hrk
        exact hle_M.trans (hI.hospInv.proposed_le h' r' hr' hnotB hrk)
  -- Now evaluate the exact two-stage stack update (`sp2` for `h`, then `oldH < n`).
  -- Keep the proof concise by factoring out the final memory `mem_final` and final stack size
  -- `sp_final`!
  have hstep_res :
      let stepProg := yokoiDAStep (((m, n), E), (sp, ok))
      let res := (Memory.spec 0).clientResult s stepProg
      let s' := (Memory.spec 0).clientState s stepProg
      res.2 = 1 ∧
      s'.frontier = s.frontier ∧
      (∀ a < matchResBase m n E, s'.mem a = s.mem a) ∧
      (∀ r' : Fin m, s'.mem (matchResBase m n E + r'.1) =
        if r' = r then h.1 else s.mem (matchResBase m n E + r'.1)) ∧
      (∀ r' : Fin m, s'.mem (matchRankBase m n E + r'.1) =
        if r' = r then I.resRank r (some h) else s.mem (matchRankBase m n E + r'.1)) ∧
      (∀ h' : Fin n, s'.mem (ptrBase m n E + h'.1) =
        if h' = h then p + 1 else s.mem (ptrBase m n E + h'.1)) ∧
      (∀ h' : Fin n, s'.mem (heldBase m n E + h'.1) = (M_new.residents h').card) ∧
      (res.1 ≤ n ∧
        (∀ i < res.1, s'.mem (stackBase m n E + i) < n) ∧
        (∀ i < res.1, ∀ j < res.1,
          s'.mem (stackBase m n E + i) = s'.mem (stackBase m n E + j) → i = j) ∧
        (∀ h' : Fin n,
          (∃ i < res.1, s'.mem (stackBase m n E + i) = h'.1) ↔
            (M_new.residents h').card < I.lower h')) := by
    -- Core array properties of `mem2` (shared across all 3 `oldH` / `ho = lo` sub-branches).
    have hmem2_pres : ∀ a < matchResBase m n E, mem2 a = s.mem a := fun a ha ↦ by
      simp only [mem2, mem1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hmem2_matchRes : ∀ r' : Fin m, mem2 (matchResBase m n E + r'.1) =
        if r' = r then h.1 else s.mem (matchResBase m n E + r'.1) := fun r' ↦ by
      simp only [mem2, mem1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hEq : r' = r
      · subst hEq; simp
      · have hne' : r'.1 ≠ r.1 := fun heq ↦ hEq (Fin.ext heq)
        simp [hEq, Function.update_of_ne (show matchResBase m n E + r'.1 ≠
          matchResBase m n E + r.1 by omega),
          Function.update_of_ne (show matchResBase m n E + r'.1 ≠
            ptrBase m n E + h.1 by omega)]
    have hmem2_matchRank : ∀ r' : Fin m, mem2 (matchRankBase m n E + r'.1) =
        if r' = r then I.resRank r (some h) else s.mem (matchRankBase m n E + r'.1) := fun r' ↦ by
      simp only [mem2, mem1]
      rw [Function.update_of_ne (by omega)]
      by_cases hEq : r' = r
      · subst hEq; simp
      · have hne' : r'.1 ≠ r.1 := fun heq ↦ hEq (Fin.ext heq)
        simp [hEq, Function.update_of_ne (show matchRankBase m n E + r'.1 ≠
          matchRankBase m n E + r.1 by omega),
          Function.update_of_ne (show matchRankBase m n E + r'.1 ≠
            matchResBase m n E + r.1 by omega),
          Function.update_of_ne (show matchRankBase m n E + r'.1 ≠
            ptrBase m n E + h.1 by omega)]
    have hmem2_ptr : ∀ h' : Fin n, mem2 (ptrBase m n E + h'.1) =
        if h' = h then p + 1 else s.mem (ptrBase m n E + h'.1) := fun h' ↦ by
      simp only [mem2, mem1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      by_cases hEq : h' = h
      · subst hEq; simp
      · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
        simp [hEq, Function.update_of_ne (show ptrBase m n E + h'.1 ≠
          ptrBase m n E + h.1 by omega)]
    -- Auxiliary lemma for adding a fresh hospital `x < n` onto a distinct stack of size `sz`.
    have hpush_lemma : ∀ (M_t : ManyToOneMatching m n) (baseMem : ℕ → ℕ) (sz : ℕ) (x : Fin n),
        (∀ i < sz, baseMem (stackBase m n E + i) < n) →
        (∀ i < sz, ∀ j < sz, baseMem (stackBase m n E + i) = baseMem (stackBase m n E + j) →
          i = j) →
        (∀ i < sz, baseMem (stackBase m n E + i) ≠ x.1) →
        let newMem := Function.update baseMem (stackBase m n E + sz) x.1
        sz + 1 ≤ n ∧
        (∀ i < sz + 1, newMem (stackBase m n E + i) < n) ∧
        (∀ i < sz + 1, ∀ j < sz + 1,
          newMem (stackBase m n E + i) = newMem (stackBase m n E + j) → i = j) ∧
        (∀ h' : Fin n, (∃ i < sz + 1, newMem (stackBase m n E + i) = h'.1) ↔
          h' = x ∨ ∃ i < sz, baseMem (stackBase m n E + i) = h'.1) := by
      intro _ baseMem sz x hlt_b hinj_b hnot_x
      let newMem := Function.update baseMem (stackBase m n E + sz) x.1
      have hlt_n : ∀ i < sz + 1, newMem (stackBase m n E + i) < n := by
        intro i hi
        by_cases hEq : i = sz
        · subst hEq; simp [newMem, x.2]
        · simp [newMem, Function.update_of_ne (show stackBase m n E + i ≠
          stackBase m n E + sz by omega),
            hlt_b i (by omega)]
      have hinj_n : ∀ i < sz + 1, ∀ j < sz + 1,
          newMem (stackBase m n E + i) = newMem (stackBase m n E + j) → i = j := by
        intro i hi j hj hEq
        by_cases hi' : i = sz <;> by_cases hj' : j = sz
        · omega
        · subst i
          simp only [newMem, Function.update_self,
            Function.update_of_ne (show stackBase m n E + j ≠
              stackBase m n E + sz by omega)] at hEq
          exact absurd hEq.symm (hnot_x j (by omega))
        · subst j
          simp only [newMem, Function.update_self,
            Function.update_of_ne (show stackBase m n E + i ≠
              stackBase m n E + sz by omega)] at hEq
          exact absurd hEq (hnot_x i (by omega))
        · simp only [newMem,
            Function.update_of_ne (show stackBase m n E + i ≠
              stackBase m n E + sz by omega),
            Function.update_of_ne (show stackBase m n E + j ≠
              stackBase m n E + sz by omega)] at hEq
          exact hinj_b i (by omega) j (by omega) hEq
      have hsz_le : sz + 1 ≤ n := by
        let f : Fin (sz + 1) → Fin n :=
          fun i ↦ ⟨newMem (stackBase m n E + i.1), hlt_n i.1 i.2⟩
        have hf : Function.Injective f := fun i j hEq ↦
          Fin.ext (hinj_n i.1 i.2 j.1 j.2 (congrArg Fin.val hEq))
        simpa using Fintype.card_le_of_injective f hf
      refine ⟨hsz_le, hlt_n, hinj_n, fun h' ↦ ?_⟩
      constructor
      · rintro ⟨i, hi, hEq⟩
        by_cases hi' : i = sz
        · subst i; simp at hEq; exact Or.inl (Fin.ext hEq.symm)
        · simp only [Function.update_of_ne (show stackBase m n E + i ≠
            stackBase m n E + sz by omega)] at hEq
          exact Or.inr ⟨i, by omega, hEq⟩
      · rintro (rfl | ⟨i, hi, hEq⟩)
        · exact ⟨sz, Nat.lt_succ_self sz, by simp⟩
        · exact ⟨i, by omega, by
            simp [Function.update_of_ne (show stackBase m n E + i ≠
              stackBase m n E + sz by omega), hEq]⟩
    -- After popping `h` from `stack[0 .. sp - 1]`, `stack[0 .. sp1 - 1]` has every deficient
    -- hospital OTHER than `h`!
    have hst1_lt : ∀ i < sp1, mem2 (stackBase m n E + i) < n := fun i hi ↦ by
      simp only [mem2, mem1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hst_lt i (by omega)
    have hst1_inj : ∀ i < sp1, ∀ j < sp1,
        mem2 (stackBase m n E + i) = mem2 (stackBase m n E + j) → i = j :=
          fun i hi j hj hEq ↦ by
      simp only [mem2, mem1] at hEq
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
      exact hst_inj i (by omega) j (by omega) hEq
    have hst1_not_h : ∀ i < sp1, mem2 (stackBase m n E + i) ≠ h.1 := fun i hi hEq ↦ by
      simp only [mem2, mem1] at hEq
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
      have := hst_inj i (by omega) sp1 hsp1_lt hEq
      omega
    have hst1_iff : ∀ h' : Fin n,
        (∃ i < sp1, mem2 (stackBase m n E + i) = h'.1) ↔
          h' ≠ h ∧ (M_old.residents h').card < I.lower h' := by
      intro h'
      have hmem_eq : ∀ i < sp1, mem2 (stackBase m n E + i) = s.mem (stackBase m n E + i) :=
        fun i _ ↦ by
        simp only [mem2, mem1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      constructor
      · rintro ⟨i, hi, hEq⟩
        refine ⟨fun hEq' ↦ hst1_not_h i hi (hEq.trans (congrArg Fin.val hEq')),
          (hst_iff h').1 ⟨i, by omega, (hmem_eq i hi).symm.trans hEq⟩⟩
      · rintro ⟨hne, hdef⟩
        obtain ⟨i, hi, hEq⟩ := (hst_iff h').2 hdef
        have hi_ne : i ≠ sp1 := by
          intro hEq'; subst hEq'; exact hne (Fin.ext hEq.symm)
        exact ⟨i, by omega, (hmem_eq i (by omega)).trans hEq⟩
    -- Now evaluate `yokoiDAStep` via `yokoiDAStep_eval_accept` (no exponential expansion!).
    have hread_oldH : mem1 (matchResBase m n E + r.1) = oldH := by
      simp [mem1, Function.update_of_ne (show matchResBase m n E + r.1 ≠
        ptrBase m n E + h.1 by omega), oldH]
    have hread_hh : mem1 (heldBase m n E + h.1) = hh := by
      simp [mem1, Function.update_of_ne (show heldBase m n E + h.1 ≠
        ptrBase m n E + h.1 by omega), hh]
    have hread_lh' : mem1 (lowersBase + h.1) = I.lower h := by
      simp [mem1, Function.update_of_ne (show lowersBase + h.1 ≠
        ptrBase m n E + h.1 by omega), hread_lh]
    have heval := yokoiDAStep_eval_accept (ok := ok) s
      (show s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
        s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1) by
          change p ≠ s.mem (hospOffBase m n E + h.1 + 1); rwa [heEnd])
      hdel' hread_r hread_rk hread_curRk hacc_r hread_oldH hread_hh hread_lh'
    -- Define `(sp2, mem3)` after optional push of `h`.
    let sp2 := if hh + 1 < I.lower h then sp1 + 1 else sp1
    let mem3 := if hh + 1 < I.lower h then Function.update mem2 (stackBase m n E +
      sp1) h.1 else mem2
    have hst2 : sp2 ≤ n ∧ (∀ i < sp2, mem3 (stackBase m n E + i) < n) ∧
        (∀ i < sp2, ∀ j < sp2, mem3 (stackBase m n E + i) = mem3 (stackBase m n E + j) →
          i = j) ∧
        (∀ h' : Fin n, (∃ i < sp2, mem3 (stackBase m n E + i) = h'.1) ↔
          (h' = h ∧ hh + 1 < I.lower h) ∨ (h' ≠ h ∧
            (M_old.residents h').card < I.lower h')) := by
      by_cases hhh_lt : hh + 1 < I.lower h
      · simp only [sp2, mem3, hhh_lt, ↓reduceIte]
        obtain ⟨hsz, hlt3, hinj3, hiff3⟩ :=
          hpush_lemma M_new mem2 sp1 h hst1_lt hst1_inj hst1_not_h
        refine ⟨hsz, hlt3, hinj3, fun h' ↦ ?_⟩
        rw [hiff3 h', hst1_iff h']
        simp
      · simp only [sp2, mem3, hhh_lt, ↓reduceIte]
        have hsp_le := hI.sp_le
        refine ⟨by omega, hst1_lt, hst1_inj, fun h' ↦ ?_⟩
        rw [hst1_iff h']
        simp
    have hmem3_nonstack : ∀ a < stackBase m n E, mem3 a = mem2 a := fun a ha ↦ by
      simp only [mem3]; split_ifs
      · exact Function.update_of_ne (by omega) _ _
      · rfl
    have hmem3_eq : (if hh + 1 < I.lower h then
        Function.update
          (Function.update (Function.update (Function.update
            (Function.update s.mem (ptrBase m n E + h.1) (p + 1))
            (matchResBase m n E + r.1) h.1)
            (matchRankBase m n E + r.1) (I.resRank r (some h)))
            (heldBase m n E + h.1) (hh + 1))
          (stackBase m n E + (sp - 1)) h.1
      else
        Function.update (Function.update (Function.update
          (Function.update s.mem (ptrBase m n E + h.1) (p + 1))
          (matchResBase m n E + r.1) h.1)
          (matchRankBase m n E + r.1) (I.resRank r (some h)))
          (heldBase m n E + h.1) (hh + 1)) = mem3 := rfl
    have hsp2_eq : (if hh + 1 < I.lower h then sp - 1 + 1 else sp - 1) = sp2 := rfl
    dsimp only at heval
    change _ ∧ _
    rw [heval.1, heval.2, hmem3_eq, hsp2_eq]
    by_cases hold_lt : oldH < n
    · -- Resident `r` was previously matched to `oldHf : Fin n` (`oldHf ≠ h`).
      let oldHf : Fin n := ⟨oldH, hold_lt⟩
      have holdHf_ne : oldHf ≠ h := fun hEq ↦ holdH_ne_h (congrArg Fin.val hEq)
      have hMold_r : M_old.hospital r = some oldHf := by
        unfold M_old extractMatching; simp [oldH, hold_lt, oldHf]
      have hho_mem : mem3 (heldBase m n E + oldH) = (M_old.residents oldHf).card := by
        rw [hmem3_nonstack _ (by omega)]
        simp only [mem2, mem1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.held_eq oldHf
      have hlo_mem : mem3 (lowersBase + oldH) = I.lower oldHf := by
        rw [hmem3_nonstack _ (by omega)]
        simp only [mem2, mem1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hL.mem_lowers oldHf
      have hho_pos : 0 < (M_old.residents oldHf).card :=
        Finset.card_pos.2 ⟨r, ManyToOneMatching.mem_residents.2 hMold_r⟩
      have hho_le : (M_old.residents oldHf).card ≤ I.lower oldHf := hI.hospInv.cap oldHf
      let mem4 := Function.update mem3 (heldBase m n E +
        oldH) ((M_old.residents oldHf).card - 1)
      have hmem4_eq : Function.update mem3 (heldBase m n E + oldH)
          ((M_old.residents oldHf).card - 1) = mem4 := rfl
      have hheld4 : ∀ h' : Fin n, mem4 (heldBase m n E + h'.1) =
        (M_new.residents h').card := by
        intro h'
        by_cases hEq : h' = oldHf
        · subst hEq
          simp only [mem4, oldHf, Function.update_self]
          rw [hcard_other_new oldHf holdHf_ne]
          simp only [hMold_r, ↓reduceIte]; rfl
        · have hne' : h'.1 ≠ oldH := fun heq ↦ hEq (Fin.ext heq)
          simp only [mem4, Function.update_of_ne (show heldBase m n E + h'.1 ≠
            heldBase m n E + oldH by omega)]
          rw [hmem3_nonstack _ (by omega)]
          by_cases hEqh : h' = h
          · subst hEqh
            simp only [mem2, Function.update_self, hhh_eq, hcard_h_new, M_old]
          · have hneh : h'.1 ≠ h.1 := fun heq ↦ hEqh (Fin.ext heq)
            simp only [mem2, mem1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hI.held_eq h', hcard_other_new h' hEqh]
            have hne_m : M_old.hospital r ≠ some h' := by
              rw [hMold_r]; intro heq; exact hEq (Option.some.inj heq).symm
            simp only [hne_m, ↓reduceIte, M_old]; rfl
      simp only [hold_lt, ↓reduceIte, client_simps, hho_mem, hlo_mem]
      rw [hmem4_eq]
      by_cases hfull_old : (M_old.residents oldHf).card = I.lower oldHf
      · -- `oldHf` was full (not on `stack[0 .. sp2 - 1]`) and drops below `I.lower oldHf`,
        -- so we push `oldHf` onto `stack`!
        simp only [hfull_old, ↓reduceIte, client_simps]
        have hnot_old : ∀ i < sp2, mem4 (stackBase m n E + i) ≠ oldH := by
          intro i hi hEq
          have hEq' : mem3 (stackBase m n E + i) = oldH := by
            simpa [mem4, Function.update_of_ne (show stackBase m n E + i ≠
              heldBase m n E + oldH by omega)] using hEq
          have hiff := (hst2.2.2.2 oldHf).1 ⟨i, hi, hEq'⟩
          rcases hiff with ⟨hEq2, _⟩ | ⟨_, hlt2⟩
          · exact holdHf_ne hEq2
          · omega
        have hst4_lt : ∀ i < sp2, mem4 (stackBase m n E + i) < n := fun i hi ↦ by
          simp only [mem4, Function.update_of_ne (show stackBase m n E + i ≠
            heldBase m n E + oldH by omega)]
          exact hst2.2.1 i hi
        have hst4_inj : ∀ i < sp2, ∀ j < sp2,
            mem4 (stackBase m n E + i) = mem4 (stackBase m n E + j) → i = j :=
              fun i hi j hj hEq ↦ by
          simp only [mem4, Function.update_of_ne (show stackBase m n E + i ≠
            heldBase m n E + oldH by omega),
            Function.update_of_ne (show stackBase m n E + j ≠
              heldBase m n E + oldH by omega)] at hEq
          exact hst2.2.2.1 i hi j hj hEq
        obtain ⟨hsz, hlt5, hinj5, hiff5⟩ :=
          hpush_lemma M_new mem4 sp2 oldHf hst4_lt hst4_inj hnot_old
        refine ⟨trivial, trivial, fun a ha ↦ ?_, fun r' ↦ ?_, fun r' ↦ ?_, fun h' ↦ ?_,
          fun h' ↦ ?_, hsz, hlt5, hinj5, fun h' ↦ ?_⟩
        · rw [Function.update_of_ne (by omega)]
          simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_pres a ha
        · rw [Function.update_of_ne (by omega)]
          simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_matchRes r'
        · rw [Function.update_of_ne (by omega)]
          simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_matchRank r'
        · rw [Function.update_of_ne (by omega)]
          simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_ptr h'
        · rw [Function.update_of_ne (by omega)]
          exact hheld4 h'
        · rw [hiff5 h']
          have hiff4 : (∃ i < sp2, mem4 (stackBase m n E + i) = h'.1) ↔
              (h' = h ∧ hh + 1 < I.lower h) ∨ (h' ≠ h ∧
                (M_old.residents h').card < I.lower h') := by
            rw [← hst2.2.2.2 h']
            exact exists_congr fun i ↦ and_congr_right fun _ ↦ by
              simp [mem4, Function.update_of_ne (show stackBase m n E + i ≠
                heldBase m n E + oldH by omega)]
          rw [hiff4]
          by_cases hEqo : h' = oldHf
          · subst hEqo
            rw [hcard_other_new oldHf holdHf_ne]
            simp only [hMold_r, ↓reduceIte, true_or, true_iff]; omega
          · by_cases hEqh : h' = h
            · subst hEqh
              rw [hcard_h_new, hhh_eq]
              simp [hEqo, M_old]
            · rw [hcard_other_new h' hEqh]
              have hne_m : M_old.hospital r ≠ some h' := by
                rw [hMold_r]; intro heq; exact hEqo (Option.some.inj heq).symm
              simp [hne_m, hEqo, hEqh]
      · -- `oldHf` was ALREADY deficient (hence ALREADY on `stack[0 .. sp2 - 1]`)!
        simp only [hfull_old, ↓reduceIte, client_simps]
        refine ⟨trivial, trivial, fun a ha ↦ ?_, fun r' ↦ ?_, fun r' ↦ ?_, fun h' ↦ ?_, hheld4,
          hst2.1, fun i hi ↦ ?_, fun i hi j hj hEq ↦ ?_, fun h' ↦ ?_⟩
        · simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_pres a ha
        · simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_matchRes r'
        · simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_matchRank r'
        · simp only [mem4]; rw [Function.update_of_ne (by omega), hmem3_nonstack _ (by omega)]
          exact hmem2_ptr h'
        · simp only [mem4, Function.update_of_ne (show stackBase m n E + i ≠
          heldBase m n E + oldH by omega)]
          exact hst2.2.1 i hi
        · simp only [mem4, Function.update_of_ne (show stackBase m n E + i ≠
          heldBase m n E + oldH by omega),
            Function.update_of_ne (show stackBase m n E + j ≠
              heldBase m n E + oldH by omega)] at hEq
          exact hst2.2.2.1 i hi j hj hEq
        · have hiff4 : (∃ i < sp2, mem4 (stackBase m n E + i) = h'.1) ↔
              (h' = h ∧ hh + 1 < I.lower h) ∨ (h' ≠ h ∧
                (M_old.residents h').card < I.lower h') := by
            rw [← hst2.2.2.2 h']
            exact exists_congr fun i ↦ and_congr_right fun _ ↦ by
              simp [mem4, Function.update_of_ne (show stackBase m n E + i ≠
                heldBase m n E + oldH by omega)]
          rw [hiff4]
          by_cases hEqo : h' = oldHf
          · subst hEqo
            rw [hcard_other_new oldHf holdHf_ne]
            simp only [hMold_r, ↓reduceIte]
            have hlt_o : (M_old.residents oldHf).card < I.lower oldHf := by omega
            simp [holdHf_ne, hlt_o]; omega
          · by_cases hEqh : h' = h
            · subst hEqh; rw [hcard_h_new, hhh_eq]; simp [M_old]
            · rw [hcard_other_new h' hEqh]
              have hne_m : M_old.hospital r ≠ some h' := by
                rw [hMold_r]; intro heq; exact hEqo (Option.some.inj heq).symm
              simp [hne_m, hEqh]
    · -- Resident `r` was previously unmatched (`oldH = n`).
      have hMold_none : M_old.hospital r = none := by
        unfold M_old extractMatching; simp [oldH, hold_lt]
      simp only [hold_lt, ↓reduceIte, client_simps]
      refine ⟨trivial, trivial, fun a ha ↦ ?_, fun r' ↦ ?_, fun r' ↦ ?_, fun h' ↦ ?_,
        fun h' ↦ ?_, hst2.1, hst2.2.1, hst2.2.2.1, fun h' ↦ ?_⟩
      · rw [hmem3_nonstack _ (by omega)]; exact hmem2_pres a ha
      · rw [hmem3_nonstack _ (by omega)]; exact hmem2_matchRes r'
      · rw [hmem3_nonstack _ (by omega)]; exact hmem2_matchRank r'
      · rw [hmem3_nonstack _ (by omega)]; exact hmem2_ptr h'
      · rw [hmem3_nonstack _ (by omega)]
        by_cases hEq : h' = h
        · subst hEq; simp only [mem2, Function.update_self, hhh_eq, hcard_h_new, M_old]
        · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
          simp only [mem2, mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), hI.held_eq h',
            hcard_other_new h' hEq]
          simp [hMold_none, M_old]; rfl
      · rw [hst2.2.2.2 h']
        by_cases hEqh : h' = h
        · subst hEqh; rw [hcard_h_new, hhh_eq]; simp [M_old]
        · rw [hcard_other_new h' hEqh]; simp [hMold_none, hEqh]
  -- Finish Branch 3 using `hstep_res` and `hHospInv_new`!
  obtain ⟨hres2, hfr', hpres', hmatch', hrank', hptr', hheld', hsp', hst_lt', hst_inj',
    hst_iff'⟩ := hstep_res
  dsimp only
  set s' := (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok)))
  set res := (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok)))
  have hM_s' : extractMatching E s' = M_new := by
    ext r'
    unfold extractMatching
    dsimp only
    rw [hmatch' r']
    by_cases hEq : r' = r
    · subst hEq; simp [M_new, h.2]
    · simp [M_new, hEq, M_old, extractMatching]
  have hptr_fn : (fun h' : Fin n ↦ s'.mem (ptrBase m n E + h'.1) - hospOffVal I h'.1) =
      Function.update (fun h' : Fin n ↦ s.mem (ptrBase m n E + h'.1) - hospOffVal I h'.1) h
        (p + 1 - hospOffVal I h.1) := by
    funext h'
    rw [hptr' h']
    by_cases hEq : h' = h
    · subst hEq; simp
    · simp [hEq]
  have hrem : daRemEdges I s' + 1 = daRemEdges I s :=
    hrem_dec s' hp_lt (by simpa using hptr' h) (fun h' hne ↦ by simpa [hne] using hptr' h')
  refine ⟨?_, by split_ifs <;> omega⟩
  refine
    { pres_below := fun a ha ↦ (hpres' a ha).trans (hI.pres_below a ha)
      frontier_eq := hfr'.trans hI.frontier_eq
      ok_le := by omega
      sp_le := hsp'
      ptr_bounds := fun h' ↦ by
        rw [hptr' h']
        by_cases hEq : h' = h
        · subst hEq; simp; dsimp only [E, p] at hp_b hp_lt ⊢; omega
        · simp only [hEq, ↓reduceIte]; exact hI.ptr_bounds h'
      matchRes_le := fun r' ↦ by
        rw [hmatch' r']
        by_cases hEq : r' = r
        · subst hEq; simp
        · simp only [hEq, ↓reduceIte]; exact hI.matchRes_le r'
      matchRank_eq := fun r' ↦ by
        rw [hM_s', hrank' r']
        by_cases hEq : r' = r
        · subst hEq; simp [M_new]
        · simp only [hEq, ↓reduceIte, M_new, Function.update_of_ne hEq]
          exact hI.matchRank_eq r'
      held_eq := fun h' ↦ by rw [hM_s', hheld' h']
      hospInv := by rw [hM_s', hptr_fn]; exact hHospInv_new
      stack_ok := fun _ ↦ by rw [hM_s']; exact ⟨hst_lt', hst_inj', hst_iff'⟩
      abort_ok := fun h0 ↦ absurd (h0.symm.trans hres2) (by decide) }

/-- Shared invariant step for Branches 2 (deleted edge) and 4 (rejected proposal): advances `ptr[h]`
by 1, rewrites `stack[sp - 1] := h` (leaving the stack and matching unchanged), and preserves
`DAStateInv`. -/
private lemma daStateInv_advance_ptr_keep_stack {m n : ℕ} (I : HRLQInstance m n)
    {s₀ s : Memory.State} {sp ok : ℕ} (hI : DAStateInv I s₀ sp ok s) (hsp : 0 < sp)
    (hok1 : ok = 1) (h : Fin n)
    (hh_eq : h.1 = s.mem (stackBase m n I.edges.card + (sp - 1)))
    (hp_lt : s.mem (ptrBase m n I.edges.card + h.1) < hospOffVal I (h.1 + 1))
    (hj : s.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1 < (I.hospPref h).length)
    (hprop_r :
      let r : Fin m := (I.hospPref h)[s.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1]'hj
      (r, h) ∉ deletedEdgeSet I s₀ →
        I.resRank r ((extractMatching (m := m) (n := n) I.edges.card s).hospital r) ≤
          I.resRank r (some h)) :
    let mem' := Function.update
      (Function.update s.mem (ptrBase m n I.edges.card + h.1)
        (s.mem (ptrBase m n I.edges.card + h.1) + 1))
      (stackBase m n I.edges.card + (sp - 1)) h.1
    DAStateInv I s₀ (sp - 1 + 1) 1 { s with mem := mem' } ∧
    (if sp - 1 + 1 = 0 then 0 else daRemEdges I { s with mem := mem' } + 1) <
      daRemEdges I s + 1 := by
  obtain ⟨_, hB_mr, hB_mk, hB_pt, hB_hd⟩ := hrlqDAOrder m n I.edges.card
  obtain ⟨hst_lt, hst_inj, hst_iff⟩ := hI.stack_ok hok1
  have hsp_le := hI.sp_le
  have hp_b := hI.ptr_bounds h
  let p := s.mem (ptrBase m n I.edges.card + h.1)
  let r : Fin m := (I.hospPref h)[p - hospOffVal I h.1]'hj
  have hr_idx : (I.hospPref h).idxOf r = p - hospOffVal I h.1 := by
    have hget : (I.hospPref h)[p - hospOffVal I h.1]'hj = r := rfl
    rw [← hget, List.Nodup.idxOf_getElem (I.hospPref_nodup h)]
  let mem' := Function.update (Function.update s.mem (ptrBase m n I.edges.card + h.1) (p + 1))
    (stackBase m n I.edges.card + (sp - 1)) h.1
  have hM_eq : extractMatching (m := m) (n := n) I.edges.card { s with mem := mem' } =
      extractMatching (m := m) (n := n) I.edges.card s := by
    ext r'
    unfold extractMatching
    simp only [mem', Function.update_of_ne (show matchResBase m n I.edges.card + r'.1 ≠
      stackBase m n I.edges.card + (sp - 1) by omega),
      Function.update_of_ne (show matchResBase m n I.edges.card + r'.1 ≠
        ptrBase m n I.edges.card + h.1 by omega)]
  have hrem : daRemEdges I { s with mem := mem' } + 1 = daRemEdges I s := by
    refine daRemEdges_inc_ptr I h hp_lt ?_ fun h' hne ↦ ?_
    · simp [mem', p, Function.update_of_ne (show ptrBase m n I.edges.card + h.1 ≠
        stackBase m n I.edges.card + (sp - 1) by omega)]
    · have hne' : h'.1 ≠ h.1 := fun heq ↦ hne (Fin.ext heq)
      simp [mem', Function.update_of_ne (show ptrBase m n I.edges.card + h'.1 ≠
        stackBase m n I.edges.card + (sp - 1) by omega),
        Function.update_of_ne (show ptrBase m n I.edges.card + h'.1 ≠
          ptrBase m n I.edges.card + h.1 by omega)]
  change DAStateInv I s₀ (sp - 1 + 1) 1 { s with mem := mem' } ∧
    (if sp - 1 + 1 = 0 then 0 else daRemEdges I { s with mem := mem' } + 1) <
      daRemEdges I s + 1
  refine ⟨?_, by split_ifs <;> omega⟩
  refine
    { pres_below := fun a ha ↦ by
        simp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.pres_below a ha
      frontier_eq := hI.frontier_eq
      ok_le := le_rfl
      sp_le := by omega
      ptr_bounds := fun h' ↦ by
        simp only [mem']
        rw [Function.update_of_ne (by omega)]
        by_cases hEq : h' = h
        · subst h'; simp only [Function.update_self]; dsimp only [p] at *; omega
        · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
          rw [Function.update_of_ne (by omega)]
          exact hI.ptr_bounds h'
      matchRes_le := fun r' ↦ by
        simp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.matchRes_le r'
      matchRank_eq := fun r' ↦ by
        rw [hM_eq]
        simp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.matchRank_eq r'
      held_eq := fun h' ↦ by
        rw [hM_eq]
        simp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hI.held_eq h'
      hospInv := by
        rw [hM_eq]
        refine
          { ir := hI.hospInv.ir
            cap := hI.hospInv.cap
            ptr_le := fun h' ↦ by
              simp only [mem']
              rw [Function.update_of_ne (by omega)]
              by_cases hEq : h' = h
              · subst h'; simp only [Function.update_self]
                have := hospOffVal_succ I h; dsimp only [p] at *; omega
              · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
                rw [Function.update_of_ne (by omega)]
                exact hI.hospInv.ptr_le h'
            held_lt_ptr := fun h' r' hMr' ↦ by
              simp only [mem']
              rw [Function.update_of_ne (by omega)]
              have hold := hI.hospInv.held_lt_ptr h' r' hMr'
              by_cases hEq : h' = h
              · subst h'; simp only [Function.update_self]; dsimp only [p] at *; omega
              · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
                rw [Function.update_of_ne (by omega)]; exact hold
            proposed_le := fun h' r' hr' hnotB hrk ↦ by
              simp only [mem'] at hrk
              rw [Function.update_of_ne (by omega)] at hrk
              by_cases hEq : h' = h
              · subst h'
                simp only [Function.update_self] at hrk
                by_cases hr_eq : r' = r
                · subst r'; exact hprop_r hnotB
                · have hrk_ne : I.hospRank h r' ≠ p - hospOffVal I h.1 := by
                    intro hEq'; rw [← hr_idx] at hEq'
                    exact hr_eq ((List.idxOf_inj hr').1 hEq')
                  have hlt_old : I.hospRank h r' < p - hospOffVal I h.1 := by
                    dsimp only [p] at *; omega
                  exact hI.hospInv.proposed_le h r' hr' hnotB hlt_old
              · have hne' : h'.1 ≠ h.1 := fun heq ↦ hEq (Fin.ext heq)
                rw [Function.update_of_ne (by omega)] at hrk
                exact hI.hospInv.proposed_le h' r' hr' hnotB hrk }
      stack_ok := fun _ ↦ by
        rw [hM_eq]
        have hst_same : ∀ i < sp - 1 + 1, mem' (stackBase m n I.edges.card + i) =
            s.mem (stackBase m n I.edges.card + i) := by
          intro i hi
          simp only [mem']
          by_cases hEq : i = sp - 1
          · subst i; simp only [Function.update_self, hh_eq]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        refine ⟨fun i hi ↦ by dsimp only; rw [hst_same i hi]; exact hst_lt i (by omega),
          fun i hi j hj hEq ↦ by
            dsimp only at hEq
            rw [hst_same i hi, hst_same j hj] at hEq
            exact hst_inj i (by omega) j (by omega) hEq,
          fun h' ↦ by
            rw [← hst_iff h']
            exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, by omega, by dsimp only at hEq; rwa [← hst_same i hi]⟩,
              fun ⟨i, hi, hEq⟩ ↦ ⟨i, by omega, by dsimp only; rwa [hst_same i (by omega)]⟩⟩⟩
      abort_ok := fun h0 ↦ absurd h0 (by decide) }

/-- Internal helper `yokoiDAStep_spec` for the split verification module. -/
lemma yokoiDAStep_spec {m n : ℕ} (I : HRLQInstance m n) {s₀ s : Memory.State}
    (hA : Annotated I s₀) {sp ok : ℕ} (hI : DAStateInv I s₀ sp ok s) (hsp : 0 < sp) :
    let E := I.edges.card
    let res := (Memory.spec 0).clientResult s (yokoiDAStep (((m, n), E), (sp, ok)))
    let s' := (Memory.spec 0).clientState s (yokoiDAStep (((m, n), E), (sp, ok)))
    DAStateInv I s₀ res.1 res.2 s' ∧
    (if res.1 = 0 then 0 else daRemEdges I s' + 1) < daRemEdges I s + 1 := by
  set E := I.edges.card
  obtain ⟨hB_lo, hB_mr, hB_mk, hB_pt, hB_hd⟩ := hrlqDAOrder m n E
  have hB_mrE : matchResBase m n I.edges.card = matchResBase m n E := rfl
  have hok1 : ok = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI.ok_le with h0 | h1
    · exfalso; have := (hI.abort_ok h0).1; omega
    · exact h1
  obtain ⟨hst_lt, hst_inj, hst_iff⟩ := hI.stack_ok hok1
  have hA_s : Annotated I s := daState_annotated I hA hI
  have hL : InputLoaded I s := hA_s.loaded
  set sp1 := sp - 1
  have hsp1_lt : sp1 < sp := by omega
  have hh_lt : s.mem (stackBase m n E + sp1) < n := hst_lt sp1 hsp1_lt
  let h : Fin n := ⟨s.mem (stackBase m n E + sp1), hh_lt⟩
  have hh_def : ((extractMatching E s).residents h).card < I.lower h :=
    (hst_iff h).1 ⟨sp1, hsp1_lt, rfl⟩
  set p := s.mem (ptrBase m n E + h.1)
  have hp_b := hI.ptr_bounds h
  have heEnd : s.mem (hospOffBase m n E + h.1 + 1) = hospOffVal I (h.1 + 1) := by
    simpa [Nat.add_assoc] using hL.mem_hospOff (h.1 + 1) (Nat.add_one_le_iff.2 h.2)
  have hrem_dec : ∀ (s' : Memory.State), p < hospOffVal I (h.1 + 1) →
      s'.mem (ptrBase m n E + h.1) = p + 1 →
      (∀ h' : Fin n, h' ≠ h → s'.mem (ptrBase m n E + h'.1) = s.mem (ptrBase m n E + h'.1)) →
      daRemEdges I s' + 1 = daRemEdges I s :=
    fun _ ↦ daRemEdges_inc_ptr I h
  by_cases hp_end : p = hospOffVal I (h.1 + 1)
  · -- Branch 1: `p = eEnd` → early abort!
    have heval := yokoiDAStep_eval_abort (ok := ok) s
      (show s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) =
        s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1) by
          change p = s.mem (hospOffBase m n E + h.1 + 1); rwa [heEnd])
    dsimp only
    rw [heval.1, heval.2]
    refine ⟨?_, by simp⟩
    exact
      { pres_below := hI.pres_below
        frontier_eq := hI.frontier_eq
        ok_le := Nat.zero_le 1
        sp_le := Nat.zero_le n
        ptr_bounds := hI.ptr_bounds
        matchRes_le := hI.matchRes_le
        matchRank_eq := hI.matchRank_eq
        held_eq := hI.held_eq
        hospInv := hI.hospInv
        stack_ok := fun h0 ↦ absurd h0 (by decide)
        abort_ok := fun _ ↦ ⟨rfl, h, hp_end, hh_def⟩ }
  · -- `p < hospOffVal I (h.1 + 1)`: edge `j = p - hospOffVal I h.1 < (I.hospPref h).length`.
    have hp_lt : p < hospOffVal I (h.1 + 1) := lt_of_le_of_ne hp_b.2 hp_end
    have hj : p - hospOffVal I h.1 < (I.hospPref h).length := by
      have := hospOffVal_succ I h; dsimp only [E, p] at hp_b hp_lt ⊢; omega
    have hp_eq : hospOffVal I h.1 + (p - hospOffVal I h.1) = p := by
      dsimp only [E, p] at hp_b ⊢; omega
    have hpE : p < E := by
      have h1 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
      rw [hospOffVal_last] at h1; omega
    let r : Fin m := (I.hospPref h)[p - hospOffVal I h.1]'hj
    have hr_idx : (I.hospPref h).idxOf r = p - hospOffVal I h.1 := by
      have hget : (I.hospPref h)[p - hospOffVal I h.1]'hj = r := rfl
      rw [← hget, List.Nodup.idxOf_getElem (I.hospPref_nodup h)]
    have hLay : hospAdjBase m n E + E ≤ ptrBase m n E ∧
        edgeResRankBase m n E + E ≤ ptrBase m n E ∧
        deletedBase m n E + E ≤ matchResBase m n E ∧
        matchResBase m n E ≤ ptrBase m n E ∧
        matchRankBase m n E + m = ptrBase m n E := by
      have hL := hrlqDALayout m n E
      have := hL.hospAdj_eq; have := hL.inputEnd_eq; have := hL.inputEnd_le_err
      have := hL.deleted_eq; have := hL.choice_eq; have := hL.matchRes_eq
      have := hL.matchRank_eq; have := hL.ptr_eq; omega
    have hdel_eq : s.mem (deletedBase m n E + p) = s₀.mem (deletedBase m n E + p) :=
      hI.pres_below _ (by have := hLay.2.2.1; dsimp only [E] at *; omega)
    have hdel_mem : (r, h) ∈ deletedEdgeSet I s₀ ↔ 0 < s.mem (deletedBase m n E + p) := by
      unfold deletedEdgeSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_idx, hp_eq, hdel_eq]
      exact ⟨fun ⟨_, hpos⟩ ↦ hpos, fun hpos ↦ ⟨List.getElem_mem hj, hpos⟩⟩
    -- Branch 2: edge `p` is deleted (`0 < deleted[p]`).
    by_cases hdel : 0 < s.mem (deletedBase m n E + p)
    · have hdel' : 0 < (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (deletedBase m n E +
      p) := by
        rw [Function.update_of_ne (by have := hLay.2.2.1; have := hLay.2.2.2.1; omega)]
        exact hdel
      have heval := yokoiDAStep_eval_deleted (ok := ok) s
        (show s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
          s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1) by
            change p ≠ s.mem (hospOffBase m n E + h.1 + 1); rwa [heEnd])
        hdel'
      dsimp only
      rw [heval.1, heval.2]
      exact daStateInv_advance_ptr_keep_stack I hI hsp hok1 h rfl hp_lt hj
        (fun hnotB ↦ absurd (hdel_mem.2 hdel) hnotB)
    · -- Edge `p = (r, h)` is NOT deleted!
      have hnot_del : (r, h) ∉ deletedEdgeSet I s₀ := fun hm ↦ hdel (hdel_mem.1 hm)
      have hdel' : ¬ 0 < (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (deletedBase m n E +
        p) := by
        rw [Function.update_of_ne (by have := hLay.2.2.1; have := hLay.2.2.2.1; omega)]
        exact hdel
      have hread_r : (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (hospAdjBase m n E + p) =
        r.1 := by
        rw [Function.update_of_ne (by have := hLay.1; omega)]
        simpa [r, hp_eq, Nat.add_assoc] using hL.mem_hospAdj h (p - hospOffVal I h.1) hj
      have hread_rk : (Function.update s.mem (ptrBase m n E + h.1) (p + 1)) (edgeResRankBase m n E +
        p) =
          I.resRank r (some h) := by
        rw [Function.update_of_ne (by have := hLay.2.1; omega)]
        simpa [r, hp_eq] using hA_s.edge_resRank h (p - hospOffVal I h.1) hj
      have hread_curRk : (Function.update s.mem (ptrBase m n E + h.1) (p +
        1)) (matchRankBase m n E + r.1) =
          s.mem (matchRankBase m n E + r.1) := by
        rw [Function.update_of_ne (by have := hLay.2.2.2.2; omega)]
      have hrk_lt_E : I.resRank r (some h) < E + 1 := by
        have hr_acc : h ∈ I.resPref r := (I.mem_resPref_iff r h).2 (List.getElem_mem hj)
        have hlen_le : (I.resPref r).length ≤ E := by
          dsimp only [E]
          rw [I.card_edges_eq_sum_resPref]
          exact Finset.single_le_sum (f := fun r' : Fin m ↦ (I.resPref r').length)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        have hlt := List.idxOf_lt_length_of_mem hr_acc
        rw [ManyToOneInstance.resRank_some]
        omega
      -- Compare `I.resRank r (some h)` with `curRk = s.mem (matchRankBase + r)`.
      by_cases hacc_r : I.resRank r (some h) < s.mem (matchRankBase m n E + r.1)
      · -- Branch 3: resident `r` ACCEPTS hospital `h`!
        have hacc_raw : s.mem (edgeResRankBase m n E + p) <
            s.mem (matchRankBase m n E + s.mem (hospAdjBase m n E + p)) := by
          have hr_s : s.mem (hospAdjBase m n E + p) = r.1 := by
            simpa [r, hp_eq, Nat.add_assoc] using hL.mem_hospAdj h (p - hospOffVal I h.1) hj
          have hrk_s : s.mem (edgeResRankBase m n E + p) = I.resRank r (some h) := by
            simpa [r, hp_eq] using hA_s.edge_resRank h (p - hospOffVal I h.1) hj
          rwa [hr_s, hrk_s]
        exact yokoiDAStep_spec_accept I hA hI hsp hp_end hdel hacc_raw
      · -- Branch 4: resident `r` REJECTS hospital `h` (`curRk ≤ I.resRank r (some h)`).
        have heval := yokoiDAStep_eval_reject (ok := ok) s
          (show s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) ≠
            s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1) by
              change p ≠ s.mem (hospOffBase m n E + h.1 + 1); rwa [heEnd])
          hdel' hread_r hread_rk hread_curRk hacc_r
        have hres_le_h : I.resRank r ((extractMatching (m := m) (n := n) E s).hospital r) ≤
            I.resRank r (some h) := by
          have hmk := hI.matchRank_eq r
          cases hMr : (extractMatching (m := m) (n := n) E s).hospital r with
          | none =>
            rw [hMr] at hmk; dsimp only at hmk
            have hmk' : s.mem (matchRankBase m n E + r.1) = E + 1 := hmk
            rw [hmk'] at hacc_r
            exact absurd hrk_lt_E hacc_r
          | some h_old =>
            rw [hMr] at hmk; dsimp only at hmk; dsimp only [E] at hacc_r; omega
        dsimp only
        rw [heval.1, heval.2]
        exact daStateInv_advance_ptr_keep_stack I hI hsp hok1 h rfl hp_lt hj (fun _ ↦ hres_le_h)

end Papers.arxiv_2110_15559
