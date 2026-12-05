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

public import Papers.arxiv_2102_02873.WordRAMLayout
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Subroutines for Optimal `ℋ(P)` Marking (`\label{alg:optHOG}`)

This module implements and certifies the first three inner Word-RAM subroutines of repaired
Algorithm 3 (`\label{alg:optHOG}`, `main.tex:287-362`):

1. `initInHProg`: initializes `inH[u] := 1` iff `u = 0 ∨ isPat[u] ≠ 0` (`≤ 2 * n` ops).
2. `drainCalSProg`: drains the candidate stack list `𝒮` at a pattern node (`≤ 5 * |𝒮|` ops),
   simulating `optDrainCalS` bit-for-bit.
3. `pushListProg`: pushes `v` onto `S_x` for every `x ∈ ℒ_v`, adding `x` to `𝒮` if `inS[x] = 0`
   (`≤ 9 * |ℒ_v|` ops), simulating `optPushList` bit-for-bit.

Subroutine 4 (`popListProg`) lives in `WordRAMMarkHPop.lean`.

## Main definitions

* `Papers.«arxiv-2102.02873».CalSMem`, `OptMem`: memory representation invariant relating
  `OptState n` to the workspace arrays `bInH`, `bInS`, `bCalS`, `bSHead`, `bSNode`, `bSPrev`.
* `Papers.«arxiv-2102.02873».MarkEnv`, `DrainArgs`, `PushEnv`, `PushState`, `PushArgs`,
  `PopState`, `PopArgs`: word-encoded argument and loop-state structures.
* `Papers.«arxiv-2102.02873».initInHProg`, `drainCalSProg`, `pushListProg`: `Memory.Prog`
  subroutines and their safety predicates.

## Main results

* `Papers.«arxiv-2102.02873».initInHProg_realizes`, `initInHProg_spec`
* `Papers.«arxiv-2102.02873».drainCalSProg_realizes`, `drainCalSProg_spec`
* `Papers.«arxiv-2102.02873».pushListProg_realizes`, `pushListProg_spec`
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Word-RAM memory invariant for `OptState` -/

/-- Array-backed stack representation of `xs : List (Fin n)` inside `bCalS[0..xs.length)`:
`mem (bCalS n + i)` holds `(xs.reverse)[i].val`, so the head of `xs` sits at index
`xs.length - 1`. -/
def CalSMem (n : ℕ) (mem : ℕ → ℕ) (xs : List (Fin n)) : Prop :=
  ∀ i (hi : i < xs.length), mem (bCalS n + i) = (xs.reverse[i]'(by simpa using hi)).val

theorem CalSMem.nil (n : ℕ) (mem : ℕ → ℕ) : CalSMem n mem [] :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem CalSMem.mono_of_eq {n : ℕ} {mem₁ mem₂ : ℕ → ℕ} {xs : List (Fin n)}
    (h : CalSMem n mem₁ xs) (heq : ∀ i < xs.length, mem₂ (bCalS n + i) = mem₁ (bCalS n + i)) :
    CalSMem n mem₂ xs := by
  intro i hi
  rw [heq i hi]
  exact h i hi

theorem CalSMem.head_eq {n : ℕ} {mem : ℕ → ℕ} {x : Fin n} {rest : List (Fin n)}
    (h : CalSMem n mem (x :: rest)) :
    mem (bCalS n + rest.length) = x.val := by
  have h1 := h rest.length (by simp)
  simpa [List.reverse_cons] using h1

theorem CalSMem.tail {n : ℕ} {mem : ℕ → ℕ} {x : Fin n} {rest : List (Fin n)}
    (h : CalSMem n mem (x :: rest)) :
    CalSMem n mem rest := by
  intro i hi
  have h1 := h i (Nat.lt_succ_of_lt hi)
  have hget : (x :: rest).reverse[i]'(by simpa using Nat.lt_succ_of_lt hi) =
      rest.reverse[i]'(by simpa using hi) := by
    simp only [List.reverse_cons]
    rw [List.getElem_append_left (by simpa using hi)]
  simpa only [hget] using h1

theorem CalSMem.cons_update {n : ℕ} {mem : ℕ → ℕ} {x : Fin n} {xs : List (Fin n)}
    (h : CalSMem n mem xs) :
    CalSMem n (Function.update mem (bCalS n + xs.length) x.val) (x :: xs) := by
  intro i hi
  simp only [List.length_cons] at hi
  by_cases hil : i < xs.length
  · have hne : bCalS n + i ≠ bCalS n + xs.length := by omega
    rw [Function.update_of_ne hne, h i hil]
    have hget : (x :: xs).reverse[i]'(by simpa using hi) =
        xs.reverse[i]'(by simpa using hil) := by
      simp only [List.reverse_cons]
      rw [List.getElem_append_left (by simpa using hil)]
    rw [hget]
  · have hieq : i = xs.length := by omega
    subst hieq
    rw [Function.update_self]
    simp [List.reverse_cons]

/-- Exact memory representation of `st : OptState n` inside the workspace arrays `bInH`, `bInS`,
`bCalS`, `bSHead`, `bSNode`, and `bSPrev` with stack-arena allocator cursor `sFree`. -/
structure OptMem (n m sFree : ℕ) (st : OptState n) (s : Memory.State) : Prop where
  /-- Stack arena cursor is strictly positive (`0` is NIL). -/
  sFree_pos : 0 < sFree
  /-- Stack arena cursor fits inside capacity `m`. -/
  sFree_le : sFree ≤ m
  /-- Candidate list `𝒮` has no duplicates. -/
  calS_nodup : st.calS.Nodup
  /-- Membership bitmap `inS` matches `st.calS`. -/
  inS_iff : ∀ x : Fin n, st.inS x = true ↔ x ∈ st.calS
  /-- `bInH[u]` stores `st.inH u`. -/
  inH_eq : ∀ u : Fin n, s.mem (bInH n + u.val) = if st.inH u then 1 else 0
  /-- `bInS[x]` stores `st.inS x`. -/
  inS_eq : ∀ x : Fin n, s.mem (bInS n + x.val) = if st.inS x then 1 else 0
  /-- `bCalS[0..st.calS.length)` stores `st.calS.reverse`. -/
  calS_mem : CalSMem n s.mem st.calS
  /-- `bSHead[x]` heads the arena-backed linked list of `st.sufStacks x`. -/
  stk_mem : ∀ x : Fin n,
    ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem (s.mem (bSHead n + x.val)) (st.sufStacks x)

theorem OptMem.calS_length_le {n m sFree : ℕ} {st : OptState n} {s : Memory.State}
    (h : OptMem n m sFree st s) : st.calS.length ≤ n := by
  have h1 : st.calS.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup h.calS_nodup, Fintype.card_fin] at h1
  exact h1

theorem OptMem.mono_of_eq {n m sFree : ℕ} {st : OptState n} {s₁ s₂ : Memory.State}
    (h : OptMem n m sFree st s₁)
    (heq : ∀ a, (bSHead n ≤ a ∧ a < bInH n + n) ∨
      (bSNode n m ≤ a ∧ a < bSPrev n m + m) → s₂.mem a = s₁.mem a) :
    OptMem n m sFree st s₂ where
  sFree_pos := h.sFree_pos
  sFree_le := h.sFree_le
  calS_nodup := h.calS_nodup
  inS_iff := h.inS_iff
  inH_eq u := by
    have _ := layout_node_addrs n
    rw [heq (bInH n + u.val) (Or.inl (by have := u.isLt; omega))]
    exact h.inH_eq u
  inS_eq x := by
    have _ := layout_node_addrs n
    rw [heq (bInS n + x.val) (Or.inl (by have := x.isLt; omega))]
    exact h.inS_eq x
  calS_mem := h.calS_mem.mono_of_eq fun i hi =>
    heq (bCalS n + i)
      (Or.inl (by have _ := layout_node_addrs n; have := h.calS_length_le; omega))
  stk_mem x := by
    have _ := layout_node_addrs n
    have _ := layout_arena_addrs n m
    rw [heq (bSHead n + x.val) (Or.inl (by have := x.isLt; omega))]
    exact (h.stk_mem x).mono_of_eq le_rfl
      (fun q _ hq => heq (bSNode n m + q)
        (Or.inr (by have := h.sFree_le; omega)))
      (fun q _ hq => heq (bSPrev n m + q)
        (Or.inr (by have := h.sFree_le; omega)))

/-! ## Word-encoded environments and states -/

/-- Shared `(n, m)` workspace dimensions for Algorithm 3 subroutines. -/
structure MarkEnv where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Arena capacity `m = totLen + 1`. -/
  m : ℕ

/-- Faithful 2-word encoding of `MarkEnv`. -/
word_enc_structure encMarkEnv : MarkEnv where
  n : wordWords, m : wordWords

/-- Registered `WordEncoding` for `MarkEnv`. -/
instance : WordEncoding MarkEnv := ⟨2, encMarkEnv⟩

/-- Arguments for `drainCalSProg`. -/
structure DrainArgs where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Arena capacity `m`. -/
  m : ℕ
  /-- Initial length `calSLen0` of `𝒮`. -/
  calSLen0 : ℕ

/-- Faithful 3-word encoding of `DrainArgs`. -/
word_enc_structure encDrainArgs : DrainArgs where
  n : wordWords, m : wordWords, calSLen0 : wordWords

/-- Registered `WordEncoding` for `DrainArgs`. -/
instance : WordEncoding DrainArgs := ⟨3, encDrainArgs⟩

/-- Environment for `pushListProg`. -/
structure PushEnv where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Arena capacity `m`. -/
  m : ℕ
  /-- Trie node `v` being pushed onto `S_x` for `x ∈ ℒ_v`. -/
  v : ℕ

/-- Faithful 3-word encoding of `PushEnv`. -/
word_enc_structure encPushEnv : PushEnv where
  n : wordWords, m : wordWords, v : wordWords

/-- Registered `WordEncoding` for `PushEnv`. -/
instance : WordEncoding PushEnv := ⟨3, encPushEnv⟩

/-- Loop state for `pushListProg`. -/
structure PushState where
  /-- Current arena pointer into `ℒ_v` (`0` = NIL). -/
  ptr : ℕ
  /-- Current length of `𝒮`. -/
  calSLen : ℕ
  /-- Next free slot in stack arena `sNode`/`sPrev`. -/
  sFree : ℕ

/-- Faithful 3-word encoding of `PushState`. -/
word_enc_structure encPushState : PushState where
  ptr : wordWords, calSLen : wordWords, sFree : wordWords

/-- Registered `WordEncoding` for `PushState`. -/
instance : WordEncoding PushState := ⟨3, encPushState⟩

/-- Arguments for `pushListProg`. -/
structure PushArgs where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Arena capacity `m`. -/
  m : ℕ
  /-- Trie node `v` being pushed. -/
  v : ℕ
  /-- Initial head pointer `lHead[v]`. -/
  ptr0 : ℕ
  /-- Initial length of `𝒮`. -/
  calSLen0 : ℕ
  /-- Initial stack arena cursor `sFree0`. -/
  sFree0 : ℕ

/-- Faithful 6-word encoding of `PushArgs`. -/
word_enc_structure encPushArgs : PushArgs where
  n : wordWords, m : wordWords, v : wordWords,
  ptr0 : wordWords, calSLen0 : wordWords, sFree0 : wordWords

/-- Registered `WordEncoding` for `PushArgs`. -/
instance : WordEncoding PushArgs := ⟨6, encPushArgs⟩

/-- Loop state for `popListProg`. -/
structure PopState where
  /-- Current arena pointer into `ℒ_v` (`0` = NIL). -/
  ptr : ℕ
  /-- Current length of `𝒮`. -/
  calSLen : ℕ

/-- Faithful 2-word encoding of `PopState`. -/
word_enc_structure encPopState : PopState where
  ptr : wordWords, calSLen : wordWords

/-- Registered `WordEncoding` for `PopState`. -/
instance : WordEncoding PopState := ⟨2, encPopState⟩

/-- Arguments for `popListProg`. -/
structure PopArgs where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Arena capacity `m`. -/
  m : ℕ
  /-- Initial head pointer `lHead[v]`. -/
  ptr0 : ℕ
  /-- Initial length of `𝒮`. -/
  calSLen0 : ℕ

/-- Faithful 4-word encoding of `PopArgs`. -/
word_enc_structure encPopArgs : PopArgs where
  n : wordWords, m : wordWords, ptr0 : wordWords, calSLen0 : wordWords

/-- Registered `WordEncoding` for `PopArgs`. -/
instance : WordEncoding PopArgs := ⟨4, encPopArgs⟩

/-! ## Subroutine 1: `initInHProg` -/

private def initInHStep (arg : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := arg.1
  let u := arg.2
  let flag ← Memory.read (bIsPat n + u)
  if u = 0 then do
    Memory.write (bInH n + u) 1
    pure (u + 1)
  else if flag = 0 then do
    Memory.write (bInH n + u) 0
    pure (u + 1)
  else do
    Memory.write (bInH n + u) 1
    pure (u + 1)

private abbrev InitInHStepSafe (w : ℕ) (arg : ℕ × ℕ) (_ : Memory.State) : Prop :=
  let n := arg.1
  let u := arg.2
  Fits w 9 ∧ Fits w (bIsPat n + u) ∧ Fits w (bInH n + u) ∧ Fits w (u + 1)

private theorem initInHStep_realizes :
    Realizes .exact initInHStep (appendWords wordWords wordWords) wordWords
      InitInHStepSafe (fun _ _ => 0) := by
  unfold initInHStep
  realize
  all_goals
    rcases h with ⟨h9, h1, h2, h3⟩
    first
      | exact h9.of_le (by omega)
      | exact h1
      | exact h2
      | exact h3

/-- Initialize `inH[u] := 1` iff `u = 0 ∨ isPat[u] ≠ 0` for all `u < n`. -/
def initInHProg (n : ℕ) : Memory.Prog ℕ :=
  iterate initInHStep n n 0

/-- Safety predicate for `initInHProg`. -/
def InitInHSafe (w : ℕ) (n : ℕ) (s : Memory.State) : Prop :=
  iterationSafe initInHStep InitInHStepSafe w n n 0 s

/-- `realize` certificate for `initInHProg`. -/
theorem initInHProg_realizes :
    Realizes .exact initInHProg wordWords wordWords InitInHSafe (fun _ _ => 0) := by
  unfold initInHProg
  realize [initInHStep_realizes]
  exact h

/-- Specification of `initInHProg`: initializes `bInH[0..n)` to `(OptState.init T).inH` in
`2 * n` memory operations, touching only `[bInH n, bInH n + n)`. -/
theorem initInHProg_spec {α : Type*} (T : ACTrieRep α) {w : ℕ} (s₀ : Memory.State)
    (hisPat : ∀ u : Fin T.numStates,
      s₀.mem (bIsPat T.numStates + u.val) = if T.isPat u then 1 else 0)
    (hfr : bInH T.numStates + T.numStates ≤ s₀.frontier)
    (hfit : Fits w (s₀.frontier + 1)) :
    let p := initInHProg T.numStates
    let s' := (Memory.spec 0).clientState s₀ p
    InitInHSafe w T.numStates s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * T.numStates ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(bInH T.numStates ≤ a ∧ a < bInH T.numStates + T.numStates) → s'.mem a = s₀.mem a) ∧
      (∀ u : Fin T.numStates,
        s'.mem (bInH T.numStates + u.val) = if (OptState.init T).inH u then 1 else 0) := by
  let n := T.numStates
  have _ := layout_node_addrs n
  let mod : ℕ → Prop := fun a => bInH n ≤ a ∧ a < bInH n + n
  have hfr_e : 3 + 9 * n + n ≤ s₀.frontier := hfr
  have hn : 0 < n := T.numStates_pos
  let inv : ℕ → ℕ → Memory.State → Prop := fun k u s =>
    u = k ∧ s.frontier = s₀.frontier ∧
      (∀ v : Fin n, s.mem (bIsPat n + v.val) = if T.isPat v then 1 else 0) ∧
      (∀ v : Fin n, v.val < k →
        s.mem (bInH n + v.val) = if (OptState.init T).inH v then 1 else 0)
  have hit := iterate_spec initInHStep InitInHStepSafe w n 2 n inv mod
    (fun k hk u s ⟨hu, hsfr, hpat_s, hinH_s⟩ => by
      subst u
      set v : Fin n := ⟨k, hk⟩
      have hread : s.mem (bIsPat n + k) = if T.isPat v then 1 else 0 := hpat_s v
      have hsafe : InitInHStepSafe w (n, k) s := by
        dsimp only [InitInHStepSafe]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      have hval_bit :
          (if k = 0 then (1 : ℕ) else if s.mem (bIsPat n + k) = 0 then 0 else 1) =
            if (OptState.init T).inH v then 1 else 0 := by
        rw [hread, OptState.init_inH]
        by_cases hk0 : k = 0
        · have hv0 : v = T.root := Fin.ext (by rw [ACTrieRep.root_val]; exact hk0)
          simp [hk0, hv0]
        · have hv0 : v ≠ T.root := fun h =>
            hk0 (by rw [← ACTrieRep.root_val]; exact congrArg Fin.val h)
          by_cases hp : T.isPat v = true
          · simp [hk0, hp]
          · have hpf : T.isPat v = false := Bool.eq_false_iff.mpr hp
            simp [hk0, hv0, hpf]
      have hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (initInHStep (n, k))) := by
        unfold initInHStep
        dsimp only
        refine validHistory_read_bind (by omega) ?_
        split_ifs
        · exact validHistory_write_bind (by omega)
            (hfit.of_le (by omega)) (validHistory_pure w _ _)
        · exact validHistory_write_bind (by omega)
            (fits_zero w) (validHistory_pure w _ _)
        · exact validHistory_write_bind (by omega)
            (hfit.of_le (by omega)) (validHistory_pure w _ _)
      have hmc : memoryCost (initInHStep (n, k)) s ≤ 2 := by
        unfold initInHStep
        dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;>
          · change 1 + (1 + 0) ≤ 2; omega
      have hst : (Memory.spec 0).clientState s (initInHStep (n, k)) =
          ⟨Function.update s.mem (bInH n + k) (if (OptState.init T).inH v then 1 else 0),
            s.frontier⟩ := by
        unfold initInHStep
        dsimp only
        rw [clientState_bind_read, ← hval_bit]
        split_ifs <;> rfl
      have hres : (Memory.spec 0).clientResult s (initInHStep (n, k)) = k + 1 := by
        unfold initInHStep
        dsimp only
        rw [clientResult_bind_read]
        split_ifs <;> rfl
      refine ⟨hsafe, hv, hmc, by rw [hst], fun a ha => ?_, ?_⟩
      · rw [hst]; dsimp only
        simp only [mod] at ha
        exact Function.update_of_ne (by omega) _ _
      · rw [hst, hres]
        refine ⟨rfl, hsfr, fun x => ?_, fun x hx => ?_⟩
        · dsimp only
          have hne : bIsPat n + x.val ≠ bInH n + k := by
            have := x.isLt; omega
          rw [Function.update_of_ne hne]
          exact hpat_s x
        · dsimp only
          by_cases hxk : x.val = k
          · have hxv : x = v := Fin.ext hxk
            subst hxv
            simp only [v, Function.update_self]
          · have hne : bInH n + x.val ≠ bInH n + k := by omega
            rw [Function.update_of_ne hne]
            exact hinH_s x (by omega))
    0 s₀ ⟨rfl, rfl, hisPat, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, _, hinH'⟩ := hit
  exact ⟨hsafe, hv, hmc, hfr', hmod, fun u => hinH' u u.isLt⟩

/-! ## Subroutine 2: `drainCalSProg` (`optDrainCalS`) -/

private def drainCalSStep (arg : MarkEnv × ℕ) : Memory.Prog ℕ := do
  let e := arg.1
  let k := arg.2
  let k1 := k - 1
  let x ← Memory.read (bCalS e.n + k1)
  let h ← Memory.read (bSHead e.n + x)
  if 0 < h then do
    let top ← Memory.read (bSNode e.n e.m + h)
    Memory.write (bInS e.n + x) 0
    Memory.write (bInH e.n + top) 1
    pure k1
  else do
    Memory.write (bInS e.n + x) 0
    pure k1

private abbrev DrainCalSStepSafe (w : ℕ) (arg : MarkEnv × ℕ) (s : Memory.State) : Prop :=
  let e := arg.1
  let k := arg.2
  let x := s.mem (bCalS e.n + (k - 1))
  let h := s.mem (bSHead e.n + x)
  0 < k ∧ Fits w 17 ∧ Fits w (bCalS e.n + (k - 1)) ∧ Fits w (bSHead e.n + x) ∧
    Fits w (bInS e.n + x) ∧
    (0 < h → Fits w (bSNode e.n e.m + h) ∧ Fits w (bInH e.n + s.mem (bSNode e.n e.m + h)))

private theorem one_le_memoryCost_drainCalSStep (arg : MarkEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (drainCalSStep arg) s := by
  unfold drainCalSStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem drainCalSStep_realizes :
    Realizes .exact drainCalSStep (appendWords encMarkEnv wordWords) wordWords
      DrainCalSStepSafe (fun _ _ => 0) := by
  unfold drainCalSStep
  realize
  all_goals
    rcases h with ⟨hpos, h17, h1, h2, h3, h4⟩
    first
      | exact hpos
      | exact h17.of_le (by omega)
      | exact h1
      | exact h2
      | exact h3
      | (have hc := h4 (by omega); exact hc.1)
      | (have hc := h4 (by omega); exact hc.2)

/-- Drain the candidate list `𝒮` (`bCalS[0..a.calSLen0)`), marking the top of each nonempty
`S_x` in `bInH` and clearing `bInS[x]`. -/
def drainCalSProg (a : DrainArgs) : Memory.Prog ℕ :=
  boundedWhile (fun _ (k : ℕ) => 0 < k) drainCalSStep ⟨a.n, a.m⟩ a.n a.calSLen0

/-- Safety predicate for `drainCalSProg`. -/
def DrainCalSSafe (w : ℕ) (a : DrainArgs) (s : Memory.State) : Prop :=
  whileSafe (fun _ (k : ℕ) => 0 < k) drainCalSStep DrainCalSStepSafe w ⟨a.n, a.m⟩ a.n a.calSLen0 s

/-- `realize` certificate for `drainCalSProg`. -/
theorem drainCalSProg_realizes :
    Realizes .exact drainCalSProg encDrainArgs wordWords DrainCalSSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact drainCalSProg encDrainArgs wordWords DrainCalSSafe
      (fun a s =>
        whileWork (fun _ (k : ℕ) => 0 < k) drainCalSStep (fun _ _ => 0)
          ⟨a.n, a.m⟩ a.n a.calSLen0 s) := by
    unfold drainCalSProg
    realize [drainCalSStep_realizes]
    intro _
    refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h
    intro _ _ _ hs
    exact hs
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := whileWork_zero_le (guard := fun _ (k : ℕ) => 0 < k) (body := drainCalSStep)
    one_le_memoryCost_drainCalSStep ⟨a.n, a.m⟩ a.n a.calSLen0 s
  unfold drainCalSProg
  omega

/-- Exact specification of `drainCalSProg`: simulates `optDrainCalS` bit-for-bit in at most
`5 * st.calS.length` memory operations, modifying only `bInS[0..n)` and `bInH[0..n)`. -/
theorem drainCalSProg_spec {w n m sFree : ℕ} (st₀ : OptState n)
    (s₀ : Memory.State) (hmem₀ : OptMem n m sFree st₀ s₀)
    (hfr : wsEnd n m ≤ s₀.frontier)
    (hfit : Fits w (wsEnd n m + 1)) :
    let a : DrainArgs := ⟨n, m, st₀.calS.length⟩
    let p := drainCalSProg a
    let s' := (Memory.spec 0).clientState s₀ p
    DrainCalSSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 5 * st₀.calS.length ∧
      (Memory.spec 0).clientResult s₀ p = 0 ∧
      s'.frontier = s₀.frontier ∧
      (∀ z, ¬((bInS n ≤ z ∧ z < bInS n + n) ∨ (bInH n ≤ z ∧ z < bInH n + n)) →
        s'.mem z = s₀.mem z) ∧
      OptMem n m sFree (optDrainCalS st₀) s' := by
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have hfr_e : 3 + 17 * n + 4 * m ≤ s₀.frontier := hfr
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit
  have hprefix : ∀ (xs : List (Fin n)) (st : OptState n) (s : Memory.State),
      xs.Nodup → st.calS = [] →
      (∀ x : Fin n, st.inS x = true ↔ x ∈ xs) →
      s.frontier = s₀.frontier →
      (∀ u : Fin n, s.mem (bInH n + u.val) = if st.inH u then 1 else 0) →
      (∀ x : Fin n, s.mem (bInS n + x.val) = if st.inS x then 1 else 0) →
      CalSMem n s.mem xs →
      (∀ x : Fin n,
        ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem (s.mem (bSHead n + x.val))
          (st.sufStacks x)) →
      ∃ s',
        BoundedWhilePrefix (fun _ (k : ℕ) => 0 < k) drainCalSStep DrainCalSStepSafe w ⟨n, m⟩
          xs.length xs.length s 0 s' (5 * xs.length) ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬((bInS n ≤ z ∧ z < bInS n + n) ∨ (bInH n ≤ z ∧ z < bInH n + n)) →
          s'.mem z = s.mem z) ∧
        OptMem n m sFree (xs.foldl optDrainStep st) s' := by
    intro xs
    induction xs with
    | nil =>
      intro st s _ hcal hinS _ hinH_s hinS_s _ hstk_s
      refine ⟨s, BoundedWhilePrefix.refl 0 s, rfl, fun _ _ => rfl, ?_⟩
      dsimp only [List.foldl_nil]
      refine ⟨hmem₀.sFree_pos, hmem₀.sFree_le, by rw [hcal]; exact List.nodup_nil,
        fun x => by rw [hcal]; exact hinS x, hinH_s, hinS_s, by rw [hcal]; exact .nil _ _, hstk_s⟩
    | cons x₀ rest ih =>
      intro st s hnd hcal hinS hsfr hinH_s hinS_s hcalM hstk_s
      rw [List.nodup_cons] at hnd
      have hlen_le : (x₀ :: rest).length ≤ n := by
        have h1 : (x₀ :: rest).toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr hnd), Fintype.card_fin] at h1
        exact h1
      have hread_x : s.mem (bCalS n + rest.length) = x₀.val := hcalM.head_eq
      have hstk_x := hstk_s x₀
      have hsFree_pos := hmem₀.sFree_pos
      have hsFree_le := hmem₀.sFree_le
      have hstep :
          DrainCalSStepSafe w (⟨n, m⟩, rest.length + 1) s ∧
            (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (drainCalSStep (⟨n, m⟩, rest.length + 1))) ∧
            memoryCost (drainCalSStep (⟨n, m⟩, rest.length + 1)) s ≤ 5 ∧
            (Memory.spec 0).clientResult s (drainCalSStep (⟨n, m⟩, rest.length + 1)) = rest.length ∧
            let s₁ := (Memory.spec 0).clientState s (drainCalSStep (⟨n, m⟩, rest.length + 1))
            s₁.frontier = s.frontier ∧
            (∀ z, ¬((bInS n ≤ z ∧ z < bInS n + n) ∨ (bInH n ≤ z ∧ z < bInH n + n)) →
              s₁.mem z = s.mem z) ∧
            (∀ u : Fin n, s₁.mem (bInH n + u.val) = if (optDrainStep st x₀).inH u then 1 else 0) ∧
            (∀ x : Fin n,
              s₁.mem (bInS n + x.val) = if (optDrainStep st x₀).inS x then 1 else 0) := by
        generalize hh_eq : s.mem (bSHead n + x₀.val) = hptr at hstk_x
        generalize hstx_eq : st.sufStacks x₀ = stk at hstk_x
        cases hstk_x with
        | nil =>
          have hh0 : s.mem (bSHead n + x₀.val) = 0 := hh_eq
          have hsafe : DrainCalSStepSafe w (⟨n, m⟩, rest.length + 1) s := by
            dsimp only [DrainCalSStepSafe]
            rw [Nat.add_sub_cancel, hread_x, hh0]
            simp only [List.length_cons] at hlen_le
            exact ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
              hfit_e.of_le (by omega),
              hfit_e.of_le (by have := x₀.isLt; omega),
              hfit_e.of_le (by have := x₀.isLt; omega),
              fun h => absurd h (Nat.lt_irrefl 0)⟩
          have hv : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (drainCalSStep (⟨n, m⟩, rest.length + 1))) := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel]
            simp only [List.length_cons] at hlen_le
            refine validHistory_read_bind (by omega) ?_
            rw [hread_x]
            refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
            rw [hh0, ite_eq_right (Nat.lt_irrefl 0)]
            exact validHistory_write_bind (by have := x₀.isLt; omega)
              (fits_zero w) (validHistory_pure w _ _)
          have hmc : memoryCost (drainCalSStep (⟨n, m⟩, rest.length + 1)) s ≤ 5 := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, hread_x, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, hh0, ite_eq_right (Nat.lt_irrefl 0), memoryCost_bind',
              memoryCost_write, memoryCost_pure]
            omega
          have hres : (Memory.spec 0).clientResult s
              (drainCalSStep (⟨n, m⟩, rest.length + 1)) = rest.length := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, clientResult_bind_read, hread_x, clientResult_bind_read,
              hh0, ite_eq_right (Nat.lt_irrefl 0)]
            rfl
          have hst : (Memory.spec 0).clientState s (drainCalSStep (⟨n, m⟩, rest.length + 1)) =
              ⟨Function.update s.mem (bInS n + x₀.val) 0, s.frontier⟩ := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, clientState_bind_read, hread_x, clientState_bind_read,
              hh0, ite_eq_right (Nat.lt_irrefl 0), clientState_bind_write]
            rfl
          refine ⟨hsafe, hv, hmc, hres, by rw [hst], fun z hz => ?_, fun u => ?_, fun x => ?_⟩
          · rw [hst]; dsimp only
            exact Function.update_of_ne (by have := x₀.isLt; omega) _ _
          · rw [hst]; dsimp only
            have hne : bInH n + u.val ≠ bInS n + x₀.val := by
              have := u.isLt; have := x₀.isLt; omega
            rw [Function.update_of_ne hne, hinH_s u, optDrainStep_inH_of_nil hstx_eq]
          · rw [hst]; dsimp only
            rw [optDrainStep_inS]
            by_cases hxx : x = x₀
            · subst hxx
              simp
            · have hne : bInS n + x.val ≠ bInS n + x₀.val := by
                intro heq; exact hxx (Fin.ext (by omega))
              rw [Function.update_of_ne hne, hinS_s x, Function.update_of_ne hxx]
        | cons hpos hlt htop hrest_stk =>
          rename_i top rest_stk
          have hh_pos : 0 < s.mem (bSHead n + x₀.val) := hh_eq ▸ hpos
          have hh_lt : s.mem (bSHead n + x₀.val) < sFree := hh_eq ▸ hlt
          have hread_top : s.mem (bSNode n m + s.mem (bSHead n + x₀.val)) = top.val :=
            hh_eq ▸ htop
          have hsafe : DrainCalSStepSafe w (⟨n, m⟩, rest.length + 1) s := by
            dsimp only [DrainCalSStepSafe]
            rw [Nat.add_sub_cancel, hread_x]
            simp only [List.length_cons] at hlen_le
            refine ⟨Nat.succ_pos _, hfit_e.of_le (by omega),
              hfit_e.of_le (by omega),
              hfit_e.of_le (by have := x₀.isLt; omega),
              hfit_e.of_le (by have := x₀.isLt; omega),
              fun _ => ⟨hfit_e.of_le (by omega), ?_⟩⟩
            rw [hread_top]
            exact hfit_e.of_le (by have := top.isLt; omega)
          have hv : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (drainCalSStep (⟨n, m⟩, rest.length + 1))) := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel]
            simp only [List.length_cons] at hlen_le
            refine validHistory_read_bind (by omega) ?_
            rw [hread_x]
            refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
            rw [ite_eq_left hh_pos]
            refine validHistory_read_bind (by omega) ?_
            rw [hread_top]
            refine validHistory_write_bind (by have := x₀.isLt; omega)
              (fits_zero w) ?_
            exact validHistory_write_bind (by dsimp only; have := top.isLt; omega)
              (hfit_e.of_le (by omega)) (validHistory_pure w _ _)
          have hmc : memoryCost (drainCalSStep (⟨n, m⟩, rest.length + 1)) s ≤ 5 := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, hread_x, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, ite_eq_left hh_pos]
            change 1 + (1 + (1 + (1 + (1 + 0)))) ≤ 5
            omega
          have hres : (Memory.spec 0).clientResult s
              (drainCalSStep (⟨n, m⟩, rest.length + 1)) = rest.length := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, clientResult_bind_read, hread_x, clientResult_bind_read,
              ite_eq_left hh_pos]
            rfl
          have hst : (Memory.spec 0).clientState s (drainCalSStep (⟨n, m⟩, rest.length + 1)) =
              ⟨Function.update (Function.update s.mem (bInS n + x₀.val) 0)
                (bInH n + top.val) 1, s.frontier⟩ := by
            unfold drainCalSStep
            dsimp only
            rw [Nat.add_sub_cancel, clientState_bind_read, hread_x, clientState_bind_read,
              ite_eq_left hh_pos, clientState_bind_read, hread_top, clientState_bind_write,
              clientState_bind_write]
            rfl
          refine ⟨hsafe, hv, hmc, hres, by rw [hst], fun z hz => ?_, fun u => ?_, fun x => ?_⟩
          · rw [hst]; dsimp only
            have h1 : z ≠ bInH n + top.val := by have := top.isLt; omega
            have h2 : z ≠ bInS n + x₀.val := by have := x₀.isLt; omega
            rw [Function.update_of_ne h1, Function.update_of_ne h2]
          · rw [hst]; dsimp only
            rw [optDrainStep_inH_of_cons hstx_eq]
            by_cases hut : u = top
            · subst hut
              simp
            · have h1 : bInH n + u.val ≠ bInH n + top.val := by
                intro heq; exact hut (Fin.ext (by omega))
              have h2 : bInH n + u.val ≠ bInS n + x₀.val := by
                have := u.isLt; have := x₀.isLt; omega
              rw [Function.update_of_ne h1, Function.update_of_ne h2, hinH_s u,
                Function.update_of_ne hut]
          · rw [hst]; dsimp only
            rw [optDrainStep_inS]
            have h1 : bInS n + x.val ≠ bInH n + top.val := by
              have := x.isLt; have := top.isLt; omega
            rw [Function.update_of_ne h1]
            by_cases hxx : x = x₀
            · subst hxx
              simp
            · have h2 : bInS n + x.val ≠ bInS n + x₀.val := by
                intro heq; exact hxx (Fin.ext (by omega))
              rw [Function.update_of_ne h2, hinS_s x, Function.update_of_ne hxx]
      obtain ⟨hsafe1, hv1, hmc1, hres1, hfr1, hmod1, hinH1, hinS1⟩ := hstep
      set s₁ := (Memory.spec 0).clientState s (drainCalSStep (⟨n, m⟩, rest.length + 1))
      have hp1 := BoundedWhilePrefix.step (guard := fun _ (k : ℕ) => 0 < k)
        (body := drainCalSStep) (safe := DrainCalSStepSafe) (w := w) (d := ⟨n, m⟩)
        (Nat.succ_pos rest.length) hsafe1 hv1 hmc1
      rw [hres1] at hp1
      have hinS_step : ∀ x : Fin n, (optDrainStep st x₀).inS x = true ↔ x ∈ rest := by
        intro x
        rw [optDrainStep_inS]
        by_cases hxx : x = x₀
        · subst hxx; simp [hnd.1]
        · simp [hxx, hinS x]
      have hcalM1 : CalSMem n s₁.mem rest :=
        hcalM.tail.mono_of_eq fun i hi =>
          hmod1 (bCalS n + i)
            (by simp only [List.length_cons] at hlen_le; omega)
      have hstk1 : ∀ x : Fin n,
          ArenaListMem (bSNode n m) (bSPrev n m) sFree s₁.mem
            (s₁.mem (bSHead n + x.val)) ((optDrainStep st x₀).sufStacks x) := by
        intro x
        rw [hmod1 (bSHead n + x.val)
          (by have := x.isLt; omega)]
        exact (hstk_s x).mono_of_eq le_rfl
          (fun q _ hq => hmod1 (bSNode n m + q) (by omega))
          (fun q _ hq => hmod1 (bSPrev n m + q) (by omega))
      obtain ⟨s₂, hp2, hfr2, hmod2, hopt2⟩ :=
        ih (optDrainStep st x₀) s₁ hnd.2 hcal hinS_step (hfr1.trans hsfr) hinH1 hinS1 hcalM1 hstk1
      have hcomp := hp1.trans hp2
      have ht_eq : 1 + rest.length = (x₀ :: rest).length := by simp; omega
      have hc_eq : 5 + 5 * rest.length = 5 * (x₀ :: rest).length := by simp; omega
      rw [ht_eq, hc_eq] at hcomp
      refine ⟨s₂, hcomp, hfr2.trans hfr1, fun z hz => (hmod2 z hz).trans (hmod1 z hz), ?_⟩
      simpa only [List.foldl_cons] using hopt2
  obtain ⟨s', hp, hfr', hmod', hopt'⟩ :=
    hprefix st₀.calS { st₀ with calS := [] } s₀ hmem₀.calS_nodup rfl hmem₀.inS_iff rfl
      hmem₀.inH_eq hmem₀.inS_eq hmem₀.calS_mem hmem₀.stk_mem
  obtain ⟨hres, hst, hws, hv, hmc⟩ :=
    hp.finish (fuel := n) (Nat.lt_irrefl 0) hmem₀.calS_length_le
  refine ⟨hws, hv, hmc, hres, ?_, ?_, ?_⟩
  · dsimp only [drainCalSProg]; rw [hst]; exact hfr'
  · intro z hz; dsimp only [drainCalSProg]; rw [hst]; exact hmod' z hz
  · dsimp only [drainCalSProg]; rw [hst]; exact hopt'

/-! ## Subroutine 3: `pushListProg` (`optPushList`) -/

private def pushListStep (arg : PushEnv × PushState) : Memory.Prog PushState := do
  let e := arg.1
  let st := arg.2
  let x ← Memory.read (bLPat e.n + st.ptr)
  let nxt ← Memory.read (bLNext e.n e.m + st.ptr)
  let oldH ← Memory.read (bSHead e.n + x)
  let inS ← Memory.read (bInS e.n + x)
  Memory.write (bSNode e.n e.m + st.sFree) e.v
  Memory.write (bSPrev e.n e.m + st.sFree) oldH
  Memory.write (bSHead e.n + x) st.sFree
  if inS = 0 then do
    Memory.write (bInS e.n + x) 1
    Memory.write (bCalS e.n + st.calSLen) x
    pure ⟨nxt, st.calSLen + 1, st.sFree + 1⟩
  else
    pure ⟨nxt, st.calSLen, st.sFree + 1⟩

private abbrev PushListStepSafe (w : ℕ) (arg : PushEnv × PushState) (s : Memory.State) : Prop :=
  let e := arg.1
  let st := arg.2
  let x := s.mem (bLPat e.n + st.ptr)
  Fits w 17 ∧ Fits w (bLPat e.n + st.ptr) ∧ Fits w (bLNext e.n e.m + st.ptr) ∧
    Fits w (bSHead e.n + x) ∧ Fits w (bInS e.n + x) ∧
    Fits w (bSNode e.n e.m + st.sFree) ∧ Fits w (bSPrev e.n e.m + st.sFree) ∧
    Fits w (st.sFree + 1) ∧
    (s.mem (bInS e.n + x) = 0 → Fits w (bCalS e.n + st.calSLen) ∧ Fits w (st.calSLen + 1))

private theorem one_le_memoryCost_pushListStep (arg : PushEnv × PushState) (s : Memory.State) :
    1 ≤ memoryCost (pushListStep arg) s := by
  unfold pushListStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem pushListStep_realizes :
    Realizes .exact pushListStep (appendWords encPushEnv encPushState) encPushState
      PushListStepSafe (fun _ _ => 0) := by
  unfold pushListStep
  realize
  all_goals
    rcases h with ⟨h17, h1, h2, h3, h4, h5, h6, h7, h8⟩
    first
      | exact h17.of_le (by omega)
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | exact h6
      | exact h7
      | (have hc := h8 (by assumption); exact hc.1)
      | (have hc := h8 (by assumption); exact hc.2)

/-- Push `a.v` onto `S_x` for every `x` in the `ℒ`-list starting at `a.ptr0`, updating `𝒮`. -/
def pushListProg (a : PushArgs) : Memory.Prog PushState :=
  boundedWhile (fun _ (st : PushState) => 0 < st.ptr) pushListStep
    ⟨a.n, a.m, a.v⟩ a.m ⟨a.ptr0, a.calSLen0, a.sFree0⟩

/-- Safety predicate for `pushListProg`. -/
def PushListSafe (w : ℕ) (a : PushArgs) (s : Memory.State) : Prop :=
  whileSafe (fun _ (st : PushState) => 0 < st.ptr) pushListStep PushListStepSafe w
    ⟨a.n, a.m, a.v⟩ a.m ⟨a.ptr0, a.calSLen0, a.sFree0⟩ s

/-- `realize` certificate for `pushListProg`. -/
theorem pushListProg_realizes :
    Realizes .exact pushListProg encPushArgs encPushState PushListSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact pushListProg encPushArgs encPushState PushListSafe
      (fun a s =>
        whileWork (fun _ (st : PushState) => 0 < st.ptr) pushListStep (fun _ _ => 0)
          ⟨a.n, a.m, a.v⟩ a.m ⟨a.ptr0, a.calSLen0, a.sFree0⟩ s) := by
    unfold pushListProg
    realize [pushListStep_realizes]
    intro _
    refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h
    intro _ _ _ hs
    exact hs
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := whileWork_zero_le (guard := fun _ (st : PushState) => 0 < st.ptr)
    (body := pushListStep) one_le_memoryCost_pushListStep
    ⟨a.n, a.m, a.v⟩ a.m ⟨a.ptr0, a.calSLen0, a.sFree0⟩ s
  unfold pushListProg
  omega

/-- Exact specification of `pushListProg`: simulates `optPushList v xs st₀` bit-for-bit in at
most `9 * xs.length` memory operations, advancing `sFree` by `xs.length` and modifying only
`bSHead[0..n)`, `bCalS[0..n)`, `bInS[0..n)`, `bSNode[sFree0..sFree0+xs.length)`, and
`bSPrev[sFree0..sFree0+xs.length)`. -/
theorem pushListProg_spec {w n m lBound sFree₀ : ℕ} (v : Fin n)
    (xs : List (Fin n)) (ptr0 : ℕ) (st₀ : OptState n) (s₀ : Memory.State)
    (hlbd : lBound ≤ m)
    (hxs : ArenaListMem (bLPat n) (bLNext n m) lBound s₀.mem ptr0 xs)
    (hmem₀ : OptMem n m sFree₀ st₀ s₀)
    (hsFree_cap : sFree₀ + xs.length ≤ m)
    (hfr : wsEnd n m ≤ s₀.frontier)
    (hfit : Fits w (wsEnd n m + 1)) :
    let a : PushArgs := ⟨n, m, v.val, ptr0, st₀.calS.length, sFree₀⟩
    let p := pushListProg a
    let s' := (Memory.spec 0).clientState s₀ p
    let st' := optPushList v xs st₀
    PushListSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 9 * xs.length ∧
      (Memory.spec 0).clientResult s₀ p = ⟨0, st'.calS.length, sFree₀ + xs.length⟩ ∧
      s'.frontier = s₀.frontier ∧
      (∀ z, ¬((bSHead n ≤ z ∧ z < bInH n) ∨
        (bSNode n m + sFree₀ ≤ z ∧ z < bSNode n m + sFree₀ + xs.length) ∨
        (bSPrev n m + sFree₀ ≤ z ∧ z < bSPrev n m + sFree₀ + xs.length)) →
        s'.mem z = s₀.mem z) ∧
      OptMem n m (sFree₀ + xs.length) st' s' := by
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have hfr_e : 3 + 17 * n + 4 * m ≤ s₀.frontier := hfr
  have hfit_e : Fits w (3 + 17 * n + 4 * m + 1) := hfit
  have hprefix : ∀ (ys : List (Fin n)) (ptr sFree : ℕ) (st : OptState n) (s : Memory.State),
      ArenaListMem (bLPat n) (bLNext n m) lBound s.mem ptr ys →
      OptMem n m sFree st s →
      sFree + ys.length ≤ m →
      s.frontier = s₀.frontier →
      ∃ s',
        BoundedWhilePrefix (fun _ (ps : PushState) => 0 < ps.ptr) pushListStep PushListStepSafe w
          ⟨n, m, v.val⟩ ys.length ⟨ptr, st.calS.length, sFree⟩ s
          ⟨0, (optPushList v ys st).calS.length, sFree + ys.length⟩ s' (9 * ys.length) ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬((bSHead n ≤ z ∧ z < bInH n) ∨
          (bSNode n m + sFree ≤ z ∧ z < bSNode n m + sFree + ys.length) ∨
          (bSPrev n m + sFree ≤ z ∧ z < bSPrev n m + sFree + ys.length)) →
          s'.mem z = s.mem z) ∧
        OptMem n m (sFree + ys.length) (optPushList v ys st) s' := by
    intro ys
    induction ys with
    | nil =>
      intro ptr sFree st s hys hmem _ _
      cases hys with
      | nil =>
        exact ⟨s, BoundedWhilePrefix.refl _ s, rfl, fun _ _ => rfl, hmem⟩
    | cons x₀ rest ih =>
      intro ptr sFree st s hys hmem hcap hsfr
      cases hys with
      | cons hp hplt hxval hrest =>
        have hcap1 : sFree < m := by simp only [List.length_cons] at hcap; omega
        have holdH_lt : s.mem (bSHead n + x₀.val) < sFree :=
          (hmem.stk_mem x₀).lt_bound hmem.sFree_pos
        have hinS_read : s.mem (bInS n + x₀.val) = if st.inS x₀ then 1 else 0 := hmem.inS_eq x₀
        have hcal_le : st.calS.length ≤ n := hmem.calS_length_le
        have hsafe1 : PushListStepSafe w (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩) s := by
          dsimp only [PushListStepSafe]
          rw [hxval]
          refine ⟨hfit_e.of_le (by omega),
            hfit_e.of_le (by omega),
            hfit_e.of_le (by omega),
            hfit_e.of_le (by have := x₀.isLt; omega),
            hfit_e.of_le (by have := x₀.isLt; omega),
            hfit_e.of_le (by omega),
            hfit_e.of_le (by omega),
            hfit_e.of_le (by omega), fun _ => ⟨?_, ?_⟩⟩
          · exact hfit_e.of_le (by omega)
          · exact hfit_e.of_le (by omega)
        have hv1 : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s
              (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩))) := by
          unfold pushListStep
          dsimp only
          refine validHistory_read_bind (by omega) ?_
          rw [hxval]
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
          refine validHistory_read_bind (by have := x₀.isLt; omega) ?_
          refine validHistory_write_bind (by omega)
            (hfit_e.of_le (by have := v.isLt; omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega)
            (hfit_e.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; have := x₀.isLt; omega)
            (hfit_e.of_le (by omega)) ?_
          split_ifs
          · refine validHistory_write_bind (by dsimp only; have := x₀.isLt; omega)
              (hfit_e.of_le (by omega)) ?_
            exact validHistory_write_bind (by dsimp only; omega)
              (hfit_e.of_le (by have := x₀.isLt; omega)) (validHistory_pure w _ _)
          · exact validHistory_pure w _ _
        have hmc1 : memoryCost
            (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩)) s ≤ 9 := by
          unfold pushListStep
          dsimp only
          change 1 + (1 + (1 + (1 + (1 + (1 + (1 +
            memoryCost (if _ = 0 then _ else _) _)))))) ≤ 9
          split_ifs
          · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) ≤ 9; omega
          · change 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) ≤ 9; omega
        set st₁ := optPushStep v st x₀
        set s₁ := (Memory.spec 0).clientState s
          (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩))
        have hres_and_mem :
            (Memory.spec 0).clientResult s
              (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩)) =
              ⟨s.mem (bLNext n m + ptr), st₁.calS.length, sFree + 1⟩ ∧
            s₁.frontier = s.frontier ∧
            (∀ z, ¬((bSHead n ≤ z ∧ z < bInH n) ∨ z = bSNode n m + sFree ∨
              z = bSPrev n m + sFree) → s₁.mem z = s.mem z) ∧
            OptMem n m (sFree + 1) st₁ s₁ := by
          by_cases hin : st.inS x₀ = true
          · have hin1 : s.mem (bInS n + x₀.val) = 1 := by rw [hinS_read, hin]; rfl
            have hs₁_eq : s₁ =
                ⟨Function.update (Function.update (Function.update s.mem
                  (bSNode n m + sFree) v.val) (bSPrev n m + sFree) (s.mem (bSHead n + x₀.val)))
                  (bSHead n + x₀.val) sFree, s.frontier⟩ := by
              unfold s₁ pushListStep
              dsimp only
              rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                clientState_bind_read, hin1, clientState_bind_write, clientState_bind_write,
                clientState_bind_write]
              simp only [Nat.one_ne_zero, ↓reduceIte]
              rfl
            have hres1 : (Memory.spec 0).clientResult s
                (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩)) =
                ⟨s.mem (bLNext n m + ptr), st₁.calS.length, sFree + 1⟩ := by
              unfold pushListStep
              dsimp only
              rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                clientResult_bind_read, hin1, clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write]
              simp only [Nat.one_ne_zero, ↓reduceIte, st₁, (optPushStep_of_inS hin).1]
              rfl
            refine ⟨hres1, by rw [hs₁_eq], fun z hz => ?_, ?_⟩
            · rw [hs₁_eq]; dsimp only
              have h1 : z ≠ bSHead n + x₀.val := by
                have := x₀.isLt; omega
              rw [Function.update_of_ne h1,
                Function.update_of_ne (fun heq => hz (Or.inr (Or.inr heq))),
                Function.update_of_ne (fun heq => hz (Or.inr (Or.inl heq)))]
            · have hbase_stk : ∀ (p : ℕ) (zs : List (Fin n)),
                  ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem p zs →
                  ArenaListMem (bSNode n m) (bSPrev n m) (sFree + 1) s₁.mem p zs :=
                fun p zs hzs => hzs.mono_of_eq (Nat.le_succ sFree)
                  (fun q _ hq => by
                    rw [hs₁_eq]; dsimp only
                    have h1 : bSNode n m + q ≠ bSHead n + x₀.val := by
                      have := x₀.isLt; omega
                    have h2 : bSNode n m + q ≠ bSPrev n m + sFree := by
                      omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2,
                      Function.update_of_ne (by omega)])
                  (fun q _ hq => by
                    rw [hs₁_eq]; dsimp only
                    have h1 : bSPrev n m + q ≠ bSHead n + x₀.val := by
                      have := x₀.isLt; omega
                    have h2 : bSPrev n m + q ≠ bSPrev n m + sFree := by omega
                    have h3 : bSPrev n m + q ≠ bSNode n m + sFree := by
                      omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2,
                      Function.update_of_ne h3])
              refine ⟨Nat.succ_pos _, by omega,
                by
                  rw [show st₁.calS = st.calS from (optPushStep_of_inS hin).1]
                  exact hmem.calS_nodup,
                fun x => by
                  rw [show st₁.inS = st.inS from (optPushStep_of_inS hin).2,
                    show st₁.calS = st.calS from (optPushStep_of_inS hin).1]
                  exact hmem.inS_iff x,
                fun u => ?_, fun x => ?_, ?_, fun x => ?_⟩
              · rw [hs₁_eq]; dsimp only
                have h1 : bInH n + u.val ≠ bSHead n + x₀.val := by
                  have := u.isLt; have := x₀.isLt; omega
                have h2 : bInH n + u.val ≠ bSPrev n m + sFree := by
                  have := u.isLt; omega
                have h3 : bInH n + u.val ≠ bSNode n m + sFree := by
                  have := u.isLt; omega
                rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
                  show st₁.inH = st.inH from optPushStep_inH v st x₀]
                exact hmem.inH_eq u
              · rw [hs₁_eq]; dsimp only
                have h1 : bInS n + x.val ≠ bSHead n + x₀.val := by
                  have := x.isLt; have := x₀.isLt; omega
                have h2 : bInS n + x.val ≠ bSPrev n m + sFree := by
                  have := x.isLt; omega
                have h3 : bInS n + x.val ≠ bSNode n m + sFree := by
                  have := x.isLt; omega
                rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
                  show st₁.inS = st.inS from (optPushStep_of_inS hin).2]
                exact hmem.inS_eq x
              · rw [show st₁.calS = st.calS from (optPushStep_of_inS hin).1]
                exact hmem.calS_mem.mono_of_eq fun i hi => by
                  rw [hs₁_eq]; dsimp only
                  have h1 : bCalS n + i ≠ bSHead n + x₀.val := by
                    have := x₀.isLt; omega
                  have h2 : bCalS n + i ≠ bSPrev n m + sFree := by
                    omega
                  have h3 : bCalS n + i ≠ bSNode n m + sFree := by
                    omega
                  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
              · rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (v :: st.sufStacks x₀) from
                  optPushStep_sufStacks v st x₀]
                by_cases hxx : x = x₀
                · subst hxx
                  rw [Function.update_self, hs₁_eq]; dsimp only
                  rw [Function.update_self]
                  refine .cons hmem.sFree_pos (Nat.lt_succ_self sFree) ?_ ?_
                  · have h1 : bSNode n m + sFree ≠ bSHead n + x.val := by
                      have := x.isLt; omega
                    have h2 : bSNode n m + sFree ≠ bSPrev n m + sFree := by
                      omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
                  · have h1 : bSPrev n m + sFree ≠ bSHead n + x.val := by
                      have := x.isLt; omega
                    rw [Function.update_of_ne h1, Function.update_self]
                    simpa only [hs₁_eq] using hbase_stk _ _ (hmem.stk_mem x)
                · rw [Function.update_of_ne hxx, hs₁_eq]; dsimp only
                  have h1 : bSHead n + x.val ≠ bSHead n + x₀.val := by
                    intro heq; exact hxx (Fin.ext (by omega))
                  have h2 : bSHead n + x.val ≠ bSPrev n m + sFree := by
                    have := x.isLt; omega
                  have h3 : bSHead n + x.val ≠ bSNode n m + sFree := by
                    have := x.isLt; omega
                  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
                  simpa only [hs₁_eq] using hbase_stk _ _ (hmem.stk_mem x)
          · have hinf : st.inS x₀ = false := Bool.eq_false_iff.mpr hin
            have hin0 : s.mem (bInS n + x₀.val) = 0 := by rw [hinS_read, hinf]; rfl
            have hnotmem : x₀ ∉ st.calS := fun hm => hin ((hmem.inS_iff x₀).mpr hm)
            have hs₁_eq : s₁ =
                ⟨Function.update (Function.update (Function.update (Function.update
                  (Function.update s.mem (bSNode n m + sFree) v.val)
                  (bSPrev n m + sFree) (s.mem (bSHead n + x₀.val)))
                  (bSHead n + x₀.val) sFree) (bInS n + x₀.val) 1)
                  (bCalS n + st.calS.length) x₀.val, s.frontier⟩ := by
              unfold s₁ pushListStep
              dsimp only
              rw [clientState_bind_read, hxval, clientState_bind_read, clientState_bind_read,
                clientState_bind_read, hin0, clientState_bind_write, clientState_bind_write,
                clientState_bind_write]
              simp only [↓reduceIte]
              rfl
            have hres1 : (Memory.spec 0).clientResult s
                (pushListStep (⟨n, m, v.val⟩, ⟨ptr, st.calS.length, sFree⟩)) =
                ⟨s.mem (bLNext n m + ptr), st₁.calS.length, sFree + 1⟩ := by
              unfold pushListStep
              dsimp only
              rw [clientResult_bind_read, hxval, clientResult_bind_read, clientResult_bind_read,
                clientResult_bind_read, hin0, clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write]
              simp only [↓reduceIte, clientResult_bind_write, st₁, (optPushStep_of_not_inS hinf).1,
                List.length_cons]
              rfl
            have hlt_c : st.calS.length < n := by
              have hsub : st.calS.toFinset ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                exact ⟨Finset.subset_univ _, fun heq =>
                  hnotmem (List.mem_toFinset.mp (heq ▸ Finset.mem_univ x₀))⟩
              have hlt := Finset.card_lt_card hsub
              rwa [List.toFinset_card_of_nodup hmem.calS_nodup, Finset.card_univ,
                Fintype.card_fin] at hlt
            refine ⟨hres1, by rw [hs₁_eq], fun z hz => ?_, ?_⟩
            · rw [hs₁_eq]; dsimp only
              have h1 : z ≠ bCalS n + st.calS.length := by
                omega
              have h2 : z ≠ bInS n + x₀.val := by
                have := x₀.isLt; omega
              have h3 : z ≠ bSHead n + x₀.val := by
                have := x₀.isLt; omega
              rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
                Function.update_of_ne (fun heq => hz (Or.inr (Or.inr heq))),
                Function.update_of_ne (fun heq => hz (Or.inr (Or.inl heq)))]
            · have hbase_stk : ∀ (p : ℕ) (zs : List (Fin n)),
                  ArenaListMem (bSNode n m) (bSPrev n m) sFree s.mem p zs →
                  ArenaListMem (bSNode n m) (bSPrev n m) (sFree + 1) s₁.mem p zs :=
                fun p zs hzs => hzs.mono_of_eq (Nat.le_succ sFree)
                  (fun q _ hq => by
                    rw [hs₁_eq]; dsimp only
                    have h1 : bSNode n m + q ≠ bCalS n + st.calS.length := by
                      omega
                    have h2 : bSNode n m + q ≠ bInS n + x₀.val := by
                      have := x₀.isLt; omega
                    have h3 : bSNode n m + q ≠ bSHead n + x₀.val := by
                      have := x₀.isLt; omega
                    have h4 : bSNode n m + q ≠ bSPrev n m + sFree := by
                      omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2,
                      Function.update_of_ne h3, Function.update_of_ne h4,
                      Function.update_of_ne (by omega)])
                  (fun q _ hq => by
                    rw [hs₁_eq]; dsimp only
                    have h1 : bSPrev n m + q ≠ bCalS n + st.calS.length := by
                      omega
                    have h2 : bSPrev n m + q ≠ bInS n + x₀.val := by
                      have := x₀.isLt; omega
                    have h3 : bSPrev n m + q ≠ bSHead n + x₀.val := by
                      have := x₀.isLt; omega
                    have h4 : bSPrev n m + q ≠ bSPrev n m + sFree := by omega
                    have h5 : bSPrev n m + q ≠ bSNode n m + sFree := by
                      omega
                    rw [Function.update_of_ne h1, Function.update_of_ne h2,
                      Function.update_of_ne h3, Function.update_of_ne h4,
                      Function.update_of_ne h5])
              refine ⟨Nat.succ_pos _, by omega,
                by rw [show st₁.calS = x₀ :: st.calS from (optPushStep_of_not_inS hinf).1]
                   exact List.nodup_cons.mpr ⟨hnotmem, hmem.calS_nodup⟩,
                fun x => ?_, fun u => ?_, fun x => ?_, ?_, fun x => ?_⟩
              · rw [show st₁.inS = Function.update st.inS x₀ true from
                    (optPushStep_of_not_inS hinf).2,
                  show st₁.calS = x₀ :: st.calS from (optPushStep_of_not_inS hinf).1]
                by_cases hxx : x = x₀
                · subst hxx; simp
                · simp [hxx, hmem.inS_iff]
              · rw [hs₁_eq]; dsimp only
                have h1 : bInH n + u.val ≠ bCalS n + st.calS.length := by
                  have := u.isLt; omega
                have h2 : bInH n + u.val ≠ bInS n + x₀.val := by
                  have := u.isLt; have := x₀.isLt; omega
                have h3 : bInH n + u.val ≠ bSHead n + x₀.val := by
                  have := u.isLt; have := x₀.isLt; omega
                have h4 : bInH n + u.val ≠ bSPrev n m + sFree := by
                  have := u.isLt; omega
                have h5 : bInH n + u.val ≠ bSNode n m + sFree := by
                  have := u.isLt; omega
                rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
                  Function.update_of_ne h4, Function.update_of_ne h5,
                  show st₁.inH = st.inH from optPushStep_inH v st x₀]
                exact hmem.inH_eq u
              · rw [hs₁_eq]; dsimp only
                have h1 : bInS n + x.val ≠ bCalS n + st.calS.length := by
                  have := x.isLt; omega
                rw [Function.update_of_ne h1,
                  show st₁.inS = Function.update st.inS x₀ true from
                    (optPushStep_of_not_inS hinf).2]
                by_cases hxx : x = x₀
                · subst hxx; simp
                · have h2 : bInS n + x.val ≠ bInS n + x₀.val := by
                    intro heq; exact hxx (Fin.ext (by omega))
                  have h3 : bInS n + x.val ≠ bSHead n + x₀.val := by
                    have := x.isLt; have := x₀.isLt; omega
                  have h4 : bInS n + x.val ≠ bSPrev n m + sFree := by
                    have := x.isLt; omega
                  have h5 : bInS n + x.val ≠ bSNode n m + sFree := by
                    have := x.isLt; omega
                  rw [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
                    Function.update_of_ne h5, Function.update_of_ne hxx]
                  exact hmem.inS_eq x
              · rw [show st₁.calS = x₀ :: st.calS from (optPushStep_of_not_inS hinf).1, hs₁_eq]
                dsimp only
                have hpre : CalSMem n
                    (Function.update (Function.update (Function.update (Function.update s.mem
                      (bSNode n m + sFree) v.val)
                      (bSPrev n m + sFree) (s.mem (bSHead n + x₀.val)))
                      (bSHead n + x₀.val) sFree) (bInS n + x₀.val) 1) st.calS :=
                  hmem.calS_mem.mono_of_eq fun i hi => by
                    have h2 : bCalS n + i ≠ bInS n + x₀.val := by
                      have := x₀.isLt; omega
                    have h3 : bCalS n + i ≠ bSHead n + x₀.val := by
                      have := x₀.isLt; omega
                    have h4 : bCalS n + i ≠ bSPrev n m + sFree := by
                      omega
                    have h5 : bCalS n + i ≠ bSNode n m + sFree := by
                      omega
                    rw [Function.update_of_ne h2, Function.update_of_ne h3,
                      Function.update_of_ne h4, Function.update_of_ne h5]
                exact hpre.cons_update
              · rw [show st₁.sufStacks = Function.update st.sufStacks x₀ (v :: st.sufStacks x₀) from
                  optPushStep_sufStacks v st x₀]
                by_cases hxx : x = x₀
                · subst hxx
                  rw [Function.update_self, hs₁_eq]; dsimp only
                  have h1 : bSHead n + x.val ≠ bCalS n + st.calS.length := by
                    have := x.isLt; omega
                  have h2 : bSHead n + x.val ≠ bInS n + x.val := by
                    have := x.isLt; omega
                  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
                  refine .cons hmem.sFree_pos (Nat.lt_succ_self sFree) ?_ ?_
                  · have hn1 : bSNode n m + sFree ≠ bCalS n + st.calS.length := by
                      omega
                    have hn2 : bSNode n m + sFree ≠ bInS n + x.val := by
                      have := x.isLt; omega
                    have hn3 : bSNode n m + sFree ≠ bSHead n + x.val := by
                      have := x.isLt; omega
                    have hn4 : bSNode n m + sFree ≠ bSPrev n m + sFree := by
                      omega
                    rw [Function.update_of_ne hn1, Function.update_of_ne hn2,
                      Function.update_of_ne hn3, Function.update_of_ne hn4, Function.update_self]
                  · have hp1 : bSPrev n m + sFree ≠ bCalS n + st.calS.length := by
                      omega
                    have hp2 : bSPrev n m + sFree ≠ bInS n + x.val := by
                      have := x.isLt; omega
                    have hp3 : bSPrev n m + sFree ≠ bSHead n + x.val := by
                      have := x.isLt; omega
                    rw [Function.update_of_ne hp1, Function.update_of_ne hp2,
                      Function.update_of_ne hp3, Function.update_self]
                    simpa only [hs₁_eq] using hbase_stk _ _ (hmem.stk_mem x)
                · rw [Function.update_of_ne hxx, hs₁_eq]; dsimp only
                  have h1 : bSHead n + x.val ≠ bCalS n + st.calS.length := by
                    have := x.isLt; omega
                  have h2 : bSHead n + x.val ≠ bInS n + x₀.val := by
                    have := x.isLt; have := x₀.isLt; omega
                  have h3 : bSHead n + x.val ≠ bSHead n + x₀.val := by
                    intro heq; exact hxx (Fin.ext (by omega))
                  have h4 : bSHead n + x.val ≠ bSPrev n m + sFree := by
                    have := x.isLt; omega
                  have h5 : bSHead n + x.val ≠ bSNode n m + sFree := by
                    have := x.isLt; omega
                  rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
                    Function.update_of_ne h4, Function.update_of_ne h5]
                  simpa only [hs₁_eq] using hbase_stk _ _ (hmem.stk_mem x)
        obtain ⟨hres1, hfr1, hmod1, hmem1⟩ := hres_and_mem
        have hp1 := BoundedWhilePrefix.step (guard := fun _ (ps : PushState) => 0 < ps.ptr)
          (body := pushListStep) (safe := PushListStepSafe) (w := w) (d := ⟨n, m, v.val⟩)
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
          ih (s.mem (bLNext n m + ptr)) (sFree + 1) st₁ s₁ hrest1 hmem1
            (by simp only [List.length_cons] at hcap; omega) (hfr1.trans hsfr)
        have hcomp := hp1.trans hp2
        have ht_eq : 1 + rest.length = (x₀ :: rest).length := by simp; omega
        have hc_eq : 9 + 9 * rest.length = 9 * (x₀ :: rest).length := by simp; omega
        have hsf_eq : sFree + 1 + rest.length = sFree + (x₀ :: rest).length := by simp; omega
        have hopt_eq : optPushList v rest st₁ = optPushList v (x₀ :: rest) st := rfl
        rw [ht_eq, hc_eq, hsf_eq, hopt_eq] at hcomp
        rw [hsf_eq, hopt_eq] at hmem2
        refine ⟨s₂, hcomp, hfr2.trans hfr1, fun z hz => ?_, hmem2⟩
        have hz2 : ¬((bSHead n ≤ z ∧ z < bInH n) ∨
            (bSNode n m + (sFree + 1) ≤ z ∧ z < bSNode n m + (sFree + 1) + rest.length) ∨
            (bSPrev n m + (sFree + 1) ≤ z ∧ z < bSPrev n m + (sFree + 1) + rest.length)) := by
          simp only [List.length_cons] at hz; omega
        have hz1 : ¬((bSHead n ≤ z ∧ z < bInH n) ∨ z = bSNode n m + sFree ∨
            z = bSPrev n m + sFree) := by
          simp only [List.length_cons] at hz; omega
        exact (hmod2 z hz2).trans (hmod1 z hz1)
  obtain ⟨s', hp, hfr', hmod', hmem'⟩ := hprefix xs ptr0 sFree₀ st₀ s₀ hxs hmem₀ hsFree_cap rfl
  obtain ⟨hres, hst, hws, hv, hmc⟩ := hp.finish (fuel := m) (Nat.lt_irrefl 0) (by omega)
  refine ⟨hws, hv, hmc, hres, ?_, ?_, ?_⟩
  · dsimp only [pushListProg]; rw [hst]; exact hfr'
  · intro z hz; dsimp only [pushListProg]; rw [hst]; exact hmod' z hz
  · dsimp only [pushListProg]; rw [hst]; exact hmem'

end Papers.arxiv_2102_02873
