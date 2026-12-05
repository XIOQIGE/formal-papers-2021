module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xie Xie, "A Neat Linked Queue with the Rear
   Blank Node", arXiv:2105.08116, https://arxiv.org/abs/2105.08116. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08116.RearBlankQueue
import Mathlib.Data.List.Nodup

/-!
# Section 5: Exact Step-Count Optimality Lower Bounds

Formal lower-bound proofs establishing Xie Xie's Section 5 minimality claim
(`arXiv:2105.08116`, `main.tex:191-196`): in the memory-safe straight-line pointer-machine
model (`LinkInstr`), any valid rear-blank-node `dequeue` requires at least `3` instructions and
any valid rear-blank-node `enqueue` requires at least `4` instructions, matching
`blankDequeueProg` (`length = 3`) and `blankEnqueueProg` (`length = 4`) exactly.

## Main results

- `dequeue_step_lower_bound`: every memory-safe straight-line `LinkInstr` program correctly
  dequeuing all valid non-empty rear-blank-node queues satisfies `3 ≤ prog.length`.
- `enqueue_step_lower_bound`: every memory-safe straight-line `LinkInstr` program correctly
  enqueuing onto all valid rear-blank-node queues satisfies `4 ≤ prog.length`.
- `blankQueue_steps_exact_optimal`: combined exact optimality theorem showing `blankDequeueProg`
  achieves the exact minimum `3` and `blankEnqueueProg` achieves the exact minimum `4`.
-/

public section

namespace Papers.arxiv_2105_08116

universe u

private theorem execInstr_live_preserved_of_ne_free {α : Type u} (item : Option α)
    (initNode : LNode α) (st st' : LinkMachineState α) (i : LinkInstr)
    (hstep : execInstr item initNode st i = some st')
    (hnotfree : ∀ r, i ≠ .freeReg r) {p : ℕ} (hp : st.heap.Live p) :
    st'.heap.Live p := by
  cases i with
  | allocTo dst =>
    rw [execInstr_allocTo, Option.some.injEq] at hstep
    subst hstep
    exact (LinkedHeap.live_alloc_iff _ _ _).mpr (.inl hp)
  | freeReg r => exact False.elim (hnotfree r rfl)
  | copyPtr dst src =>
    rw [execInstr_copyPtr, Option.some.injEq] at hstep
    subst hstep
    exact hp
  | loadNext dst src =>
    obtain ⟨_, _, rfl⟩ := (execInstr_loadNext_eq_some ..).mp hstep
    exact hp
  | storeData dst =>
    obtain ⟨_, _, _, rfl⟩ := (execInstr_storeData_eq_some ..).mp hstep
    exact (LinkedHeap.live_writeData_iff _ _ _ _).mpr hp
  | storeNext dst src =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNext_eq_some ..).mp hstep
    exact (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hp
  | storeNextNull dst =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep
    exact (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hp

private theorem execInstr_regs_eq_of_free {α : Type u} (item : Option α)
    (initNode : LNode α) (st st' : LinkMachineState α) (r : PtrReg)
    (hstep : execInstr item initNode st (.freeReg r) = some st') :
    st'.regs = st.regs ∧ st'.heap = st.heap.free (st.regs r) := by
  obtain ⟨_, rfl⟩ := (execInstr_freeReg_eq_some ..).mp hstep
  exact ⟨rfl, rfl⟩

private theorem dequeue_two_step_contra {h2 : LinkedHeap ℕ} {st₁ st₂ : LinkMachineState ℕ}
    {i₁ i₂ : LinkInstr}
    (hnf : h2.nextFresh = 3)
    (hlive0 : h2.Live 0) (hsucc2 : h2.succPtr 2 = none) (hmem3 : h2.mem 3 = none)
    (hstep₁ : execInstr none ⟨none, none⟩ ⟨h2, mkRegs 0 2 3⟩ i₁ = some st₁)
    (hstep₂ : execInstr none ⟨none, none⟩ st₁ i₂ = some st₂)
    (hleft_final : st₂.regs .left = 1) (hfreed : ¬ st₂.heap.Live 0) : False := by
  by_cases h2free : ∃ r₂, i₂ = .freeReg r₂
  · rcases h2free with ⟨r₂, rfl⟩
    obtain ⟨hregs₂, hheap₂⟩ := execInstr_regs_eq_of_free _ _ _ _ r₂ hstep₂
    rw [hregs₂] at hleft_final
    cases i₁ with
    | freeReg r₁ =>
      obtain ⟨hregs₁, _⟩ := execInstr_regs_eq_of_free _ _ _ _ r₁ hstep₁
      rw [hregs₁] at hleft_final
      simp at hleft_final
    | allocTo dst =>
      rw [execInstr_allocTo, Option.some.injEq] at hstep₁
      subst hstep₁
      cases dst <;> simp [hnf] at hleft_final
    | copyPtr dst src =>
      rw [execInstr_copyPtr, Option.some.injEq] at hstep₁
      subst hstep₁
      cases dst <;> cases src <;> simp at hleft_final
    | storeData dst =>
      obtain ⟨_, hnone, _, _⟩ := (execInstr_storeData_eq_some ..).mp hstep₁
      cases hnone
    | storeNext dst src =>
      obtain ⟨_, rfl⟩ := (execInstr_storeNext_eq_some ..).mp hstep₁
      simp at hleft_final
    | storeNextNull dst =>
      obtain ⟨_, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep₁
      simp at hleft_final
    | loadNext dst src =>
      obtain ⟨nxt, _, rfl⟩ := (execInstr_loadNext_eq_some ..).mp hstep₁
      cases dst with
      | right => simp at hleft_final
      | tmp => simp at hleft_final
      | left =>
        have hne0 : Function.update (mkRegs 0 2 3) .left nxt r₂ ≠ 0 := by
          simp only [Function.update_self] at hleft_final
          subst hleft_final
          cases r₂ <;> simp
        rw [hheap₂] at hfreed
        exact hfreed ((LinkedHeap.live_free_iff _ _ _).mpr ⟨hlive0, hne0.symm⟩)
  · push Not at h2free
    have hnotlive₁ : ¬ st₁.heap.Live 0 := fun hlive₁ ↦
      hfreed (execInstr_live_preserved_of_ne_free _ _ _ _ _ hstep₂ h2free hlive₁)
    cases i₁ with
    | freeReg r₁ =>
      obtain ⟨hregs₁, hheap₁⟩ := execInstr_regs_eq_of_free _ _ _ _ r₁ hstep₁
      have hr₁ : r₁ = .left := by
        cases r₁ with
        | left => rfl
        | right =>
          exfalso
          exact hnotlive₁ (by
            rw [hheap₁]
            exact (LinkedHeap.live_free_iff _ _ _).mpr ⟨hlive0, by simp⟩)
        | tmp =>
          exfalso
          exact hnotlive₁ (by
            rw [hheap₁]
            exact (LinkedHeap.live_free_iff _ _ _).mpr ⟨hlive0, by simp⟩)
      subst hr₁
      have hs0 : st₁.heap.succPtr 0 = none := by
        rw [hheap₁]; simpa using LinkedHeap.succPtr_free_self h2 0
      have hs2 : st₁.heap.succPtr 2 = none := by
        rw [hheap₁, LinkedHeap.succPtr_free_ne _ (by simp)]; exact hsucc2
      have hs3 : st₁.heap.succPtr 3 = none := by
        rw [hheap₁, LinkedHeap.succPtr_free_ne _ (by simp)]
        exact LinkedHeap.succPtr_of_mem_eq_none hmem3
      have hnf₁ : st₁.heap.nextFresh = 3 := by rw [hheap₁]; simp [hnf]
      cases i₂ with
      | allocTo dst =>
        rw [execInstr_allocTo, Option.some.injEq] at hstep₂
        subst hstep₂
        rw [hregs₁] at hleft_final
        cases dst <;> simp [hnf₁] at hleft_final
      | freeReg r₂ => exact h2free r₂ rfl
      | copyPtr dst src =>
        rw [execInstr_copyPtr, Option.some.injEq] at hstep₂
        subst hstep₂
        rw [hregs₁] at hleft_final
        cases dst <;> cases src <;> simp at hleft_final
      | loadNext dst src =>
        obtain ⟨nxt, hsucc, _⟩ := (execInstr_loadNext_eq_some ..).mp hstep₂
        rw [hregs₁] at hsucc
        cases src with
        | left => simp [hs0] at hsucc
        | right => simp [hs2] at hsucc
        | tmp => simp [hs3] at hsucc
      | storeData dst =>
        obtain ⟨_, hnone, _, _⟩ := (execInstr_storeData_eq_some ..).mp hstep₂
        cases hnone
      | storeNext dst src =>
        obtain ⟨_, rfl⟩ := (execInstr_storeNext_eq_some ..).mp hstep₂
        rw [hregs₁] at hleft_final
        simp at hleft_final
      | storeNextNull dst =>
        obtain ⟨_, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep₂
        rw [hregs₁] at hleft_final
        simp at hleft_final
    | _ =>
      exact hnotlive₁
        (execInstr_live_preserved_of_ne_free _ _ _ _ _ hstep₁ (by intro r; simp) hlive0)

/-- **Exact 3-step optimality lower bound for `dequeue`** (Section 5, `main.tex:194, 196`):
any memory-safe straight-line program `prog : List LinkInstr` that correctly dequeues every valid
non-empty `BlankQueueInv` state (advancing `left` to `old_left->next` and freeing `old_left`, for
any initial scratch register `t₀`) must execute at least `3` instructions. -/
theorem dequeue_step_lower_bound {prog : List LinkInstr}
    (hspec : ∀ (q : BlankQueueState ℕ) (x : ℕ) (xs : List ℕ) (t₀ : ℕ),
      BlankQueueInv q (x :: xs) →
      ∃ st', execProg none (⟨none, none⟩ : LNode ℕ) prog ⟨q.heap, mkRegs q.left q.right t₀⟩ =
          some st' ∧
        q.heap.succPtr q.left = some (st'.regs .left) ∧
        ¬ st'.heap.Live q.left) :
    3 ≤ prog.length := by
  let h2 : LinkedHeap ℕ :=
    { mem := fun p ↦ match p with
        | 0 => some ⟨some 0, some 1⟩
        | 1 => some ⟨some 1, some 2⟩
        | 2 => some ⟨none, none⟩
        | _ => none
      nextFresh := 3 }
  let q2 : BlankQueueState ℕ := { heap := h2, left := 0, right := 2 }
  have hwf2 : h2.WellFormed := (LinkedHeap.wellFormed_iff h2).mpr (fun p hp ↦ by
    dsimp only [h2] at hp
    match p with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | n + 3 => rfl)
  have hq2_live0 : h2.Live 0 := LinkedHeap.live_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl
  have hq2_live1 : h2.Live 1 := LinkedHeap.live_of_mem_eq_some (n := ⟨some 1, some 2⟩) rfl
  have hq2_live2 : h2.Live 2 := LinkedHeap.live_of_mem_eq_some (n := ⟨none, none⟩) rfl
  have hq2_succ0 : h2.succPtr 0 = some 1 :=
    LinkedHeap.succPtr_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl
  have hq2_succ1 : h2.succPtr 1 = some 2 :=
    LinkedHeap.succPtr_of_mem_eq_some (n := ⟨some 1, some 2⟩) rfl
  have hq2_succ2 : h2.succPtr 2 = none :=
    LinkedHeap.succPtr_of_mem_eq_some (n := ⟨none, none⟩) rfl
  have hq2_mem3 : h2.mem 3 = none := rfl
  have hinv2 : BlankQueueInv q2 [0, 1] := by
    rw [blankQueueInv_iff]
    refine ⟨hwf2, [0, 1], ⟨⟨.cons hq2_live0 hq2_succ0 (.cons hq2_live1 hq2_succ1 (.nil 2)),
      by decide, by decide, hq2_live2⟩,
      HasElements.cons (LinkedHeap.readData_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl)
        (HasElements.cons (LinkedHeap.readData_of_mem_eq_some (n := ⟨some 1, some 2⟩) rfl)
          (hasElements_nil h2))⟩, ?_⟩
    intro p
    rw [LinkedHeap.live_iff]
    match p with
    | 0 => simp [q2, h2]
    | 1 => simp [q2, h2]
    | 2 => simp [q2, h2]
    | n + 3 => simp [q2, h2]
  have hq2_nf : h2.nextFresh = 3 := rfl
  obtain ⟨st', hexec, hnext, hfreed⟩ := hspec q2 0 [1] 3 hinv2
  dsimp only [q2] at hexec hnext hfreed
  rw [hq2_succ0, Option.some.injEq] at hnext
  have hleft_final : st'.regs .left = 1 := hnext.symm
  cases prog with
  | nil =>
    rw [execProg_nil, Option.some.injEq] at hexec
    subst hexec
    simp at hleft_final
  | cons i₁ rest =>
    cases rest with
    | nil =>
      simp only [execProg_cons, execProg_nil, Option.bind_eq_some_iff] at hexec
      rcases hexec with ⟨st₁, hstep₁, hdone⟩
      simp only [Option.some.injEq] at hdone
      subst hdone
      cases i₁ with
      | freeReg r =>
        obtain ⟨hregs, _⟩ := execInstr_regs_eq_of_free _ _ _ _ r hstep₁
        rw [hregs] at hleft_final
        simp at hleft_final
      | _ =>
        exact False.elim (hfreed
          (execInstr_live_preserved_of_ne_free _ _ _ _ _ hstep₁ (by intro r; simp) hq2_live0))
    | cons i₂ rest₂ =>
      cases rest₂ with
      | cons _ _ => simp
      | nil =>
        exfalso
        simp only [execProg_cons, execProg_nil, Option.bind_eq_some_iff] at hexec
        rcases hexec with ⟨st₁, hstep₁, st₂, hstep₂, hdone⟩
        simp only [Option.some.injEq] at hdone
        subst hdone
        exact dequeue_two_step_contra hq2_nf hq2_live0 hq2_succ2 hq2_mem3
          hstep₁ hstep₂ hleft_final hfreed

private theorem execInstr_preserves_nextFresh_of_ne_alloc {α : Type u} (item : Option α)
    (initNode : LNode α) (st st' : LinkMachineState α) (i : LinkInstr)
    (hstep : execInstr item initNode st i = some st')
    (hnotalloc : ∀ r, i ≠ .allocTo r) :
    st'.heap.nextFresh = st.heap.nextFresh ∧
      ∀ p, st'.heap.Live p → st.heap.Live p := by
  cases i with
  | allocTo r => exact False.elim (hnotalloc r rfl)
  | freeReg r =>
    obtain ⟨_, hheap⟩ := execInstr_regs_eq_of_free _ _ _ _ r hstep
    rw [hheap]
    exact ⟨LinkedHeap.free_nextFresh _ _, fun p hp ↦ ((LinkedHeap.live_free_iff _ _ _).mp hp).1⟩
  | copyPtr dst src =>
    rw [execInstr_copyPtr, Option.some.injEq] at hstep
    subst hstep
    exact ⟨rfl, fun _ hp ↦ hp⟩
  | loadNext dst src =>
    obtain ⟨_, _, rfl⟩ := (execInstr_loadNext_eq_some ..).mp hstep
    exact ⟨rfl, fun _ hp ↦ hp⟩
  | storeData dst =>
    obtain ⟨_, _, _, rfl⟩ := (execInstr_storeData_eq_some ..).mp hstep
    exact ⟨LinkedHeap.writeData_nextFresh _ _ _,
      fun p hp ↦ (LinkedHeap.live_writeData_iff _ _ _ _).mp hp⟩
  | storeNext dst src =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNext_eq_some ..).mp hstep
    exact ⟨LinkedHeap.writeNext_nextFresh _ _ _,
      fun p hp ↦ (LinkedHeap.live_writeNext_iff _ _ _ _).mp hp⟩
  | storeNextNull dst =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep
    exact ⟨LinkedHeap.writeNext_nextFresh _ _ _,
      fun p hp ↦ (LinkedHeap.live_writeNext_iff _ _ _ _).mp hp⟩

private theorem execInstr_preserves_readData_of_ne_storeData {α : Type u} (item : Option α)
    (st st' : LinkMachineState α) (i : LinkInstr)
    (hstep : execInstr item (⟨none, none⟩ : LNode α) st i = some st')
    (hnotstore : ∀ r, i ≠ .storeData r) {p : ℕ} {x : α}
    (hdata : st'.heap.readData p = some x) :
    st.heap.readData p = some x := by
  cases i with
  | allocTo dst =>
    rw [execInstr_allocTo, Option.some.injEq] at hstep
    subst hstep
    by_cases hp : p = st.heap.nextFresh
    · subst hp; rw [LinkedHeap.readData_alloc_self] at hdata; cases hdata
    · rwa [LinkedHeap.readData_alloc_ne _ _ hp] at hdata
  | freeReg r =>
    obtain ⟨_, hheap⟩ := execInstr_regs_eq_of_free _ _ _ _ r hstep
    rw [hheap] at hdata
    by_cases hp : p = st.regs r
    · subst hp; rw [LinkedHeap.readData_free_self] at hdata; cases hdata
    · rwa [LinkedHeap.readData_free_ne _ hp] at hdata
  | copyPtr dst src =>
    rw [execInstr_copyPtr, Option.some.injEq] at hstep; subst hstep; exact hdata
  | loadNext dst src =>
    obtain ⟨_, _, rfl⟩ := (execInstr_loadNext_eq_some ..).mp hstep; exact hdata
  | storeData dst => exact False.elim (hnotstore dst rfl)
  | storeNext dst src =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNext_eq_some ..).mp hstep
    rwa [LinkedHeap.readData_writeNext] at hdata
  | storeNextNull dst =>
    obtain ⟨_, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep
    rwa [LinkedHeap.readData_writeNext] at hdata

private theorem execInstr_preserves_succPtr_of_ne_storeNext {α : Type u} (item : Option α)
    (st st' : LinkMachineState α) (i : LinkInstr)
    (hstep : execInstr item (⟨none, none⟩ : LNode α) st i = some st')
    (hnotlink : ∀ d s, i ≠ .storeNext d s) {p q : ℕ}
    (hsucc : st'.heap.succPtr p = some q) :
    st.heap.succPtr p = some q := by
  cases i with
  | allocTo dst =>
    rw [execInstr_allocTo, Option.some.injEq] at hstep
    subst hstep
    by_cases hp : p = st.heap.nextFresh
    · subst hp; rw [LinkedHeap.succPtr_alloc_self] at hsucc; cases hsucc
    · rwa [LinkedHeap.succPtr_alloc_ne _ _ hp] at hsucc
  | freeReg r =>
    obtain ⟨_, hheap⟩ := execInstr_regs_eq_of_free _ _ _ _ r hstep
    rw [hheap] at hsucc
    by_cases hp : p = st.regs r
    · subst hp; rw [LinkedHeap.succPtr_free_self] at hsucc; cases hsucc
    · rwa [LinkedHeap.succPtr_free_ne _ hp] at hsucc
  | copyPtr dst src =>
    rw [execInstr_copyPtr, Option.some.injEq] at hstep; subst hstep; exact hsucc
  | loadNext dst src =>
    obtain ⟨_, _, rfl⟩ := (execInstr_loadNext_eq_some ..).mp hstep; exact hsucc
  | storeData dst =>
    obtain ⟨_, _, _, rfl⟩ := (execInstr_storeData_eq_some ..).mp hstep
    rwa [LinkedHeap.succPtr_writeData] at hsucc
  | storeNext dst src => exact False.elim (hnotlink dst src rfl)
  | storeNextNull dst =>
    obtain ⟨hlive, rfl⟩ := (execInstr_storeNextNull_eq_some ..).mp hstep
    by_cases hp : p = st.regs dst
    · subst hp; rw [LinkedHeap.succPtr_writeNext_self hlive] at hsucc; cases hsucc
    · rwa [LinkedHeap.succPtr_writeNext_ne _ _ hp] at hsucc

private theorem execProg_no_alloc {α : Type u} (item : Option α) (initNode : LNode α)
    {prog : List LinkInstr} (hno : ∀ i ∈ prog, ∀ r, i ≠ .allocTo r)
    {st st' : LinkMachineState α} (hexec : execProg item initNode prog st = some st') :
    st'.heap.nextFresh = st.heap.nextFresh ∧ ∀ p, st'.heap.Live p → st.heap.Live p := by
  induction prog generalizing st with
  | nil =>
    rw [execProg_nil, Option.some.injEq] at hexec
    subst hexec
    exact ⟨rfl, fun _ hp ↦ hp⟩
  | cons i rest ih =>
    rw [execProg_cons, Option.bind_eq_some_iff] at hexec
    rcases hexec with ⟨st₁, hstep, hrest⟩
    have h1 := execInstr_preserves_nextFresh_of_ne_alloc item initNode st st₁ i hstep
      (hno i (List.mem_cons_self ..))
    have h2 := ih (fun j hj ↦ hno j (List.mem_cons_of_mem _ hj)) hrest
    exact ⟨h2.1.trans h1.1, fun p hp ↦ h1.2 p (h2.2 p hp)⟩

private theorem execProg_no_storeData {α : Type u} (item : Option α)
    {prog : List LinkInstr} (hno : ∀ i ∈ prog, ∀ r, i ≠ .storeData r)
    {st st' : LinkMachineState α}
    (hexec : execProg item (⟨none, none⟩ : LNode α) prog st = some st')
    {p : ℕ} {x : α} (hdata : st'.heap.readData p = some x) :
    st.heap.readData p = some x := by
  induction prog generalizing st with
  | nil =>
    rw [execProg_nil, Option.some.injEq] at hexec
    subst hexec
    exact hdata
  | cons i rest ih =>
    rw [execProg_cons, Option.bind_eq_some_iff] at hexec
    rcases hexec with ⟨st₁, hstep, hrest⟩
    have h1 := ih (fun j hj ↦ hno j (List.mem_cons_of_mem _ hj)) hrest
    exact execInstr_preserves_readData_of_ne_storeData item st st₁ i hstep
      (hno i (List.mem_cons_self ..)) h1

private theorem execProg_no_storeNext {α : Type u} (item : Option α)
    {prog : List LinkInstr} (hno : ∀ i ∈ prog, ∀ d s, i ≠ .storeNext d s)
    {st st' : LinkMachineState α}
    (hexec : execProg item (⟨none, none⟩ : LNode α) prog st = some st')
    {p q : ℕ} (hsucc : st'.heap.succPtr p = some q) :
    st.heap.succPtr p = some q := by
  induction prog generalizing st with
  | nil =>
    rw [execProg_nil, Option.some.injEq] at hexec
    subst hexec
    exact hsucc
  | cons i rest ih =>
    rw [execProg_cons, Option.bind_eq_some_iff] at hexec
    rcases hexec with ⟨st₁, hstep, hrest⟩
    have h1 := ih (fun j hj ↦ hno j (List.mem_cons_of_mem _ hj)) hrest
    exact execInstr_preserves_succPtr_of_ne_storeNext item st st₁ i hstep
      (hno i (List.mem_cons_self ..)) h1

private theorem exec_storeData_props {st st' : LinkMachineState ℕ} {rd : PtrReg}
    (h : execInstr (some 1) ⟨none, none⟩ st (.storeData rd) = some st') :
    st'.regs = st.regs ∧ st'.heap.nextFresh = st.heap.nextFresh ∧
      (∀ p, st'.heap.Live p ↔ st.heap.Live p) ∧
      (∀ p, st'.heap.succPtr p = st.heap.succPtr p) ∧
      (∀ p, st'.heap.readData p = some 0 → st.heap.readData p = some 0) := by
  obtain ⟨x, hx, hlive, rfl⟩ := (execInstr_storeData_eq_some ..).mp h
  simp only [Option.some.injEq] at hx
  subst hx
  refine ⟨rfl, LinkedHeap.writeData_nextFresh _ _ _,
    fun p ↦ LinkedHeap.live_writeData_iff _ _ _ _,
    fun p ↦ LinkedHeap.succPtr_writeData _ _ _ _, ?_⟩
  intro p hp
  by_cases hpe : p = st.regs rd
  · subst hpe
    rw [LinkedHeap.readData_writeData_self hlive] at hp
    cases hp
  · rwa [LinkedHeap.readData_writeData_ne _ _ hpe] at hp

private theorem exec_storeNext_props {st st' : LinkMachineState ℕ} {dl sl : PtrReg}
    (h : execInstr (some 1) ⟨none, none⟩ st (.storeNext dl sl) = some st') :
    st'.regs = st.regs ∧ st'.heap.nextFresh = st.heap.nextFresh ∧
      (∀ p, st'.heap.Live p ↔ st.heap.Live p) ∧
      (∀ p, st'.heap.readData p = st.heap.readData p) ∧
      st'.heap.succPtr (st.regs dl) = some (st.regs sl) ∧
      (∀ p, p ≠ st.regs dl → st'.heap.succPtr p = st.heap.succPtr p) := by
  obtain ⟨hlive, rfl⟩ := (execInstr_storeNext_eq_some ..).mp h
  exact ⟨rfl, LinkedHeap.writeNext_nextFresh _ _ _,
    fun p ↦ LinkedHeap.live_writeNext_iff _ _ _ _,
    fun p ↦ LinkedHeap.readData_writeNext _ _ _ _,
    LinkedHeap.succPtr_writeNext_self hlive _,
    fun p hp ↦ LinkedHeap.succPtr_writeNext_ne _ _ hp⟩

private theorem exec_allocTo_props {st st' : LinkMachineState ℕ} {ra : PtrReg}
    (h : execInstr (some 1) ⟨none, none⟩ st (.allocTo ra) = some st') :
    st'.regs = Function.update st.regs ra st.heap.nextFresh ∧
      st'.heap.nextFresh = st.heap.nextFresh + 1 ∧
      (∀ p, st'.heap.Live p ↔ st.heap.Live p ∨ p = st.heap.nextFresh) ∧
      (∀ p, st'.heap.readData p = some 0 → st.heap.readData p = some 0) ∧
      st'.heap.succPtr st.heap.nextFresh = none ∧
      (∀ p, p ≠ st.heap.nextFresh → st'.heap.succPtr p = st.heap.succPtr p) := by
  rw [execInstr_allocTo, Option.some.injEq] at h
  subst h
  refine ⟨by simp, LinkedHeap.alloc_nextFresh _ _,
    fun p ↦ LinkedHeap.live_alloc_iff _ _ _, ?_,
    LinkedHeap.succPtr_alloc_self _ _,
    fun p hp ↦ LinkedHeap.succPtr_alloc_ne _ _ hp⟩
  intro p hp
  by_cases hpe : p = st.heap.nextFresh
  · subst hpe
    rw [LinkedHeap.readData_alloc_self] at hp
    cases hp
  · rwa [LinkedHeap.readData_alloc_ne _ _ hpe] at hp

private theorem three_step_perm_props {h₀ : LinkedHeap ℕ} {regs₀ : PtrReg → ℕ}
    {ra rd dl sl : PtrReg} {i₁ i₂ i₃ : LinkInstr} {st' : LinkMachineState ℕ}
    (hnf : h₀.nextFresh = 2)
    (hlive₀ : ∀ p, h₀.Live p ↔ p = 0 ∨ p = 1)
    (hdata₀ : ∀ p, h₀.readData p = some 0 → p = 0)
    (hsucc₀ : ∀ p q, h₀.succPtr p = some q → p = 0 ∧ q = 1)
    (hperm :
      (i₁ = .allocTo ra ∧ i₂ = .storeData rd ∧ i₃ = .storeNext dl sl) ∨
      (i₁ = .allocTo ra ∧ i₂ = .storeNext dl sl ∧ i₃ = .storeData rd) ∨
      (i₁ = .storeData rd ∧ i₂ = .allocTo ra ∧ i₃ = .storeNext dl sl) ∨
      (i₁ = .storeData rd ∧ i₂ = .storeNext dl sl ∧ i₃ = .allocTo ra) ∨
      (i₁ = .storeNext dl sl ∧ i₂ = .allocTo ra ∧ i₃ = .storeData rd) ∨
      (i₁ = .storeNext dl sl ∧ i₂ = .storeData rd ∧ i₃ = .allocTo ra))
    (hexec : execProg (some 1) ⟨none, none⟩ [i₁, i₂, i₃] ⟨h₀, regs₀⟩ = some st') :
    st'.regs = Function.update regs₀ ra 2 ∧
      (∀ p, st'.heap.Live p → p = 0 ∨ p = 1 ∨ p = 2) ∧
      (∀ p, st'.heap.readData p = some 0 → p = 0) ∧
      ∃ r, (r = regs₀ ∨ r = Function.update regs₀ ra 2) ∧
        ∀ p q, st'.heap.succPtr p = some q →
          (p = r dl ∧ q = r sl) ∨ (p = 0 ∧ q = 1) := by
  simp only [execProg_cons, execProg_nil, Option.bind_eq_some_iff] at hexec
  rcases hexec with ⟨st₁, h1, st₂, h2, st₃, h3, hdone⟩
  simp only [Option.some.injEq] at hdone
  subst hdone
  rcases hperm with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨hr1, _, hl1, hd1, hs1n, hs1⟩ := exec_allocTo_props h1
    obtain ⟨hr2, _, hl2, hs2, hd2⟩ := exec_storeData_props h2
    obtain ⟨hr3, _, hl3, hd3, hs3a, hs3⟩ := exec_storeNext_props h3
    rw [hnf] at hr1 hl1 hs1n hs1
    refine ⟨hr3.trans (hr2.trans hr1),
      fun p hp ↦ by have := (hl1 p).mp ((hl2 p).mp ((hl3 p).mp hp)); rw [hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p (hd2 p (hd3 p ▸ hp))),
      Function.update regs₀ ra 2, .inr rfl, ?_⟩
    intro p q hpq
    by_cases hpa : p = st₂.regs dl
    · subst hpa
      rw [hs3a, Option.some.injEq] at hpq
      exact .inl ⟨by rw [hr2, hr1], by rw [← hpq, hr2, hr1]⟩
    · rw [hs3 p hpa, hs2] at hpq
      by_cases hp2 : p = 2
      · subst hp2; rw [hs1n] at hpq; cases hpq
      · rw [hs1 p hp2] at hpq; exact .inr (hsucc₀ p q hpq)
  · obtain ⟨hr1, _, hl1, hd1, hs1n, hs1⟩ := exec_allocTo_props h1
    obtain ⟨hr2, _, hl2, hd2, hs2a, hs2⟩ := exec_storeNext_props h2
    obtain ⟨hr3, _, hl3, hs3, hd3⟩ := exec_storeData_props h3
    rw [hnf] at hr1 hl1 hs1n hs1
    refine ⟨hr3.trans (hr2.trans hr1),
      fun p hp ↦ by have := (hl1 p).mp ((hl2 p).mp ((hl3 p).mp hp)); rw [hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p (hd2 p ▸ hd3 p hp)),
      Function.update regs₀ ra 2, .inr rfl, ?_⟩
    intro p q hpq
    rw [hs3] at hpq
    by_cases hpa : p = st₁.regs dl
    · subst hpa
      rw [hs2a, Option.some.injEq] at hpq
      exact .inl ⟨by rw [hr1], by rw [← hpq, hr1]⟩
    · rw [hs2 p hpa] at hpq
      by_cases hp2 : p = 2
      · subst hp2; rw [hs1n] at hpq; cases hpq
      · rw [hs1 p hp2] at hpq; exact .inr (hsucc₀ p q hpq)
  · obtain ⟨hr1, hnf1, hl1, hs1, hd1⟩ := exec_storeData_props h1
    obtain ⟨hr2, _, hl2, hd2, hs2n, hs2⟩ := exec_allocTo_props h2
    obtain ⟨hr3, _, hl3, hd3, hs3a, hs3⟩ := exec_storeNext_props h3
    rw [hnf1, hnf] at hr2 hl2 hs2n hs2
    refine ⟨hr3.trans (hr2.trans (hr1 ▸ rfl)),
      fun p hp ↦ by have := (hl2 p).mp ((hl3 p).mp hp); rw [hl1, hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p (hd2 p (hd3 p ▸ hp))),
      Function.update regs₀ ra 2, .inr rfl, ?_⟩
    intro p q hpq
    by_cases hpa : p = st₂.regs dl
    · subst hpa
      rw [hs3a, Option.some.injEq] at hpq
      exact .inl ⟨by rw [hr2, hr1], by rw [← hpq, hr2, hr1]⟩
    · rw [hs3 p hpa] at hpq
      by_cases hp2 : p = 2
      · subst hp2; rw [hs2n] at hpq; cases hpq
      · rw [hs2 p hp2, hs1] at hpq; exact .inr (hsucc₀ p q hpq)
  · obtain ⟨hr1, hnf1, hl1, hs1, hd1⟩ := exec_storeData_props h1
    obtain ⟨hr2, hnf2, hl2, hd2, hs2a, hs2⟩ := exec_storeNext_props h2
    obtain ⟨hr3, _, hl3, hd3, hs3n, hs3⟩ := exec_allocTo_props h3
    rw [hnf2, hnf1, hnf] at hr3 hl3 hs3n hs3
    refine ⟨hr3.trans (by rw [hr2, hr1]),
      fun p hp ↦ by have := (hl3 p).mp hp; rw [hl2, hl1, hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p (hd2 p ▸ hd3 p hp)),
      regs₀, .inl rfl, ?_⟩
    intro p q hpq
    by_cases hp2 : p = 2
    · subst hp2; rw [hs3n] at hpq; cases hpq
    · rw [hs3 p hp2] at hpq
      by_cases hpa : p = st₁.regs dl
      · subst hpa
        rw [hs2a, Option.some.injEq] at hpq
        exact .inl ⟨by rw [hr1], by rw [← hpq, hr1]⟩
      · rw [hs2 p hpa, hs1] at hpq; exact .inr (hsucc₀ p q hpq)
  · obtain ⟨hr1, hnf1, hl1, hd1, hs1a, hs1⟩ := exec_storeNext_props h1
    obtain ⟨hr2, _, hl2, hd2, hs2n, hs2⟩ := exec_allocTo_props h2
    obtain ⟨hr3, _, hl3, hs3, hd3⟩ := exec_storeData_props h3
    rw [hnf1, hnf] at hr2 hl2 hs2n hs2
    refine ⟨hr3.trans (hr2.trans (hr1 ▸ rfl)),
      fun p hp ↦ by have := (hl2 p).mp ((hl3 p).mp hp); rw [hl1, hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p ▸ hd2 p (hd3 p hp)),
      regs₀, .inl rfl, ?_⟩
    intro p q hpq
    rw [hs3] at hpq
    by_cases hp2 : p = 2
    · subst hp2; rw [hs2n] at hpq; cases hpq
    · rw [hs2 p hp2] at hpq
      by_cases hpa : p = regs₀ dl
      · subst hpa
        rw [hs1a, Option.some.injEq] at hpq
        exact .inl ⟨rfl, hpq.symm⟩
      · rw [hs1 p hpa] at hpq; exact .inr (hsucc₀ p q hpq)
  · obtain ⟨hr1, hnf1, hl1, hd1, hs1a, hs1⟩ := exec_storeNext_props h1
    obtain ⟨hr2, hnf2, hl2, hs2, hd2⟩ := exec_storeData_props h2
    obtain ⟨hr3, _, hl3, hd3, hs3n, hs3⟩ := exec_allocTo_props h3
    rw [hnf2, hnf1, hnf] at hr3 hl3 hs3n hs3
    refine ⟨hr3.trans (by rw [hr2, hr1]),
      fun p hp ↦ by have := (hl3 p).mp hp; rw [hl2, hl1, hlive₀] at this; tauto,
      fun p hp ↦ hdata₀ p (hd1 p ▸ hd2 p (hd3 p hp)),
      regs₀, .inl rfl, ?_⟩
    intro p q hpq
    by_cases hp2 : p = 2
    · subst hp2; rw [hs3n] at hpq; cases hpq
    · rw [hs3 p hp2, hs2] at hpq
      by_cases hpa : p = regs₀ dl
      · subst hpa
        rw [hs1a, Option.some.injEq] at hpq
        exact .inl ⟨rfl, hpq.symm⟩
      · rw [hs1 p hpa] at hpq; exact .inr (hsucc₀ p q hpq)

private theorem not_three_distinct_in_pair {α : Type*} {a b c x y : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ [x, y]) (hb : b ∈ [x, y]) (hc : c ∈ [x, y]) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2 <;> simp_all

private theorem mem_triple_perm {α : Type*} {a b c i₁ i₂ i₃ : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ [i₁, i₂, i₃]) (hb : b ∈ [i₁, i₂, i₃]) (hc : c ∈ [i₁, i₂, i₃]) :
    (i₁ = a ∧ i₂ = b ∧ i₃ = c) ∨
    (i₁ = a ∧ i₂ = c ∧ i₃ = b) ∨
    (i₁ = b ∧ i₂ = a ∧ i₃ = c) ∨
    (i₁ = b ∧ i₂ = c ∧ i₃ = a) ∨
    (i₁ = c ∧ i₂ = a ∧ i₃ = b) ∨
    (i₁ = c ∧ i₂ = b ∧ i₃ = a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with h1 | h1 | h1 <;>
    rcases hc with h2 | h2 | h2 <;>
    simp_all

/-- **Exact 4-step optimality lower bound for `enqueue`** (Section 5, `main.tex:193, 196`):
any memory-safe straight-line program `prog : List LinkInstr` that correctly enqueues `item` onto
every valid `BlankQueueInv` state (producing a valid `BlankQueueInv` state for `xs ++ [item]` for
any initial scratch register `t₀` and arbitrary uninitialized `initNode`) must execute at least
`4` instructions. -/
theorem enqueue_step_lower_bound {prog : List LinkInstr}
    (hspec : ∀ (q : BlankQueueState ℕ) (xs : List ℕ) (item t₀ : ℕ) (initNode : LNode ℕ),
      BlankQueueInv q xs →
      ∃ st', execProg (some item) initNode prog ⟨q.heap, mkRegs q.left q.right t₀⟩ = some st' ∧
        BlankQueueInv ⟨st'.heap, st'.regs .left, st'.regs .right⟩ (xs ++ [item])) :
    4 ≤ prog.length := by
  let h1 : LinkedHeap ℕ :=
    { mem := fun p ↦ match p with
        | 0 => some ⟨some 0, some 1⟩
        | 1 => some ⟨none, none⟩
        | _ => none
      nextFresh := 2 }
  let q1 : BlankQueueState ℕ := { heap := h1, left := 0, right := 1 }
  have hwf1 : h1.WellFormed := (LinkedHeap.wellFormed_iff h1).mpr (fun p hp ↦ by
    dsimp only [h1] at hp
    match p with
    | 0 => omega
    | 1 => omega
    | n + 2 => rfl)
  have hq1_live0 : h1.Live 0 := LinkedHeap.live_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl
  have hq1_live1 : h1.Live 1 := LinkedHeap.live_of_mem_eq_some (n := ⟨none, none⟩) rfl
  have hq1_succ0 : h1.succPtr 0 = some 1 :=
    LinkedHeap.succPtr_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl
  have hq1_nf : h1.nextFresh = 2 := rfl
  have hq1_live : ∀ p, h1.Live p ↔ p = 0 ∨ p = 1 := by
    intro p
    rw [LinkedHeap.live_iff]
    match p with
    | 0 => simp [h1]
    | 1 => simp [h1]
    | n + 2 => simp [h1]
  have hq1_data0 : ∀ p, h1.readData p = some 0 → p = 0 := by
    intro p hp
    match p with
    | 0 => rfl
    | 1 =>
      rw [LinkedHeap.readData_of_mem_eq_some (n := ⟨none, none⟩) rfl] at hp
      cases hp
    | n + 2 =>
      rw [LinkedHeap.readData_of_mem_eq_none (p := n + 2) rfl] at hp
      cases hp
  have hq1_data1 : ∀ p, h1.readData p ≠ some 1 := by
    intro p hp
    match p with
    | 0 =>
      rw [LinkedHeap.readData_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl] at hp
      cases hp
    | 1 =>
      rw [LinkedHeap.readData_of_mem_eq_some (n := ⟨none, none⟩) rfl] at hp
      cases hp
    | n + 2 =>
      rw [LinkedHeap.readData_of_mem_eq_none (p := n + 2) rfl] at hp
      cases hp
  have hq1_succ : ∀ p q, h1.succPtr p = some q → p = 0 ∧ q = 1 := by
    intro p q hpq
    match p with
    | 0 =>
      rw [hq1_succ0, Option.some.injEq] at hpq
      exact ⟨rfl, hpq.symm⟩
    | 1 =>
      rw [LinkedHeap.succPtr_of_mem_eq_some (n := ⟨none, none⟩) rfl] at hpq
      cases hpq
    | n + 2 =>
      rw [LinkedHeap.succPtr_of_mem_eq_none (p := n + 2) rfl] at hpq
      cases hpq
  have hinv1 : BlankQueueInv q1 [0] := by
    rw [blankQueueInv_iff]
    refine ⟨hwf1, [0], ⟨⟨.cons hq1_live0 hq1_succ0 (.nil 1),
      by decide, by decide, hq1_live1⟩,
      HasElements.cons (LinkedHeap.readData_of_mem_eq_some (n := ⟨some 0, some 1⟩) rfl)
        (hasElements_nil h1)⟩, ?_⟩
    intro p
    simpa [q1] using hq1_live p
  obtain ⟨st', hexec, hinv'⟩ := hspec q1 [0] 1 99 ⟨none, none⟩ hinv1
  dsimp only [q1] at hexec
  rcases blankQueueInv_iff.mp hinv' with ⟨_, addrs', hi', _⟩
  dsimp only at hi'
  obtain ⟨p0, rest1, hdata0, he1, rfl⟩ := hasElements_cons_right_iff.mp hi'.elems
  obtain ⟨p1, rest2, hdata1, he2, rfl⟩ := hasElements_cons_right_iff.mp he1
  have hrest2 : rest2 = [] := hasElements_nil_right_iff.mp he2
  subst hrest2
  rcases hi'.interval with ⟨hch', hnd', hnr', hrl'⟩
  have hchain_props :
      st'.heap.Live p0 ∧ st'.heap.Live p1 ∧
      st'.heap.succPtr p0 = some p1 ∧ st'.heap.succPtr p1 = some (st'.regs .right) := by
    generalize hl_eq : st'.regs .left = l0 at hch'
    generalize hr_eq : st'.regs .right = r0 at hch'
    cases hch' with
    | @cons _ qA _ _ hp0 hsucc0 hch1 =>
      cases hch1 with
      | @cons _ qB _ _ hp1 hsucc1 hch2 =>
        cases hch2 with
        | nil =>
          subst hr_eq
          exact ⟨hp0, hp1, hsucc0, hsucc1⟩
  rcases hchain_props with ⟨hp0, hp1, hsucc0, hsucc1⟩
  have hp0_ne_p1 : p0 ≠ p1 := by
    have := (List.nodup_cons.mp hnd').1
    simpa using this
  have hp0_ne_r' : p0 ≠ st'.regs .right :=
    fun heq ↦ hnr' (heq ▸ List.mem_cons_self ..)
  have hp1_ne_r' : p1 ≠ st'.regs .right :=
    fun heq ↦ hnr' (heq ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hex_alloc : ∃ i ∈ prog, ∃ r, i = .allocTo r := by
    by_contra hno
    push Not at hno
    have hsub := (execProg_no_alloc _ _ hno hexec).2
    have h0 := (hq1_live p0).mp (hsub p0 hp0)
    have h1 := (hq1_live p1).mp (hsub p1 hp1)
    have h2 := (hq1_live (st'.regs .right)).mp (hsub _ hrl')
    omega
  have hex_data : ∃ i ∈ prog, ∃ r, i = .storeData r := by
    by_contra hno
    push Not at hno
    exact hq1_data1 p1 (execProg_no_storeData _ hno hexec hdata1)
  have hex_link : ∃ i ∈ prog, ∃ d s, i = .storeNext d s := by
    by_contra hno
    push Not at hno
    have h0 := (hq1_succ p0 p1 (execProg_no_storeNext _ hno hexec hsucc0)).1
    have h1 := (hq1_succ p1 _ (execProg_no_storeNext _ hno hexec hsucc1)).1
    exact hp0_ne_p1 (h0.trans h1.symm)
  by_contra hlt
  have hlen_le : prog.length ≤ 3 := by omega
  rcases hex_alloc with ⟨_, hia, ra, rfl⟩
  rcases hex_data with ⟨_, hid, rd, rfl⟩
  rcases hex_link with ⟨_, hil, dl, sl, rfl⟩
  cases prog with
  | nil => cases hia
  | cons i₁ l1 =>
    cases l1 with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hia hid
      exact absurd (hia.trans hid.symm) (by simp)
    | cons i₂ l2 =>
      cases l2 with
      | nil =>
        exact not_three_distinct_in_pair (by simp) (by simp) (by simp) hia hid hil
      | cons i₃ l3 =>
        cases l3 with
        | cons _ _ => simp at hlen_le
        | nil =>
          have hperm := mem_triple_perm (by simp) (by simp) (by simp) hia hid hil
          obtain ⟨hregs', hlive', hd0', r, hr_cases, hsucc'⟩ :=
            three_step_perm_props hq1_nf hq1_live hq1_data0 hq1_succ hperm hexec
          have hp0_eq : p0 = 0 := hd0' p0 hdata0
          subst hp0_eq
          have hp1_mem : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 := hlive' p1 hp1
          have hr'_mem : st'.regs .right = 0 ∨ st'.regs .right = 1 ∨ st'.regs .right = 2 :=
            hlive' _ hrl'
          cases ra with
          | right =>
            have hr'_eq : st'.regs .right = 2 := by rw [hregs']; simp
            have hp1_eq : p1 = 1 := by omega
            subst hp1_eq
            rw [hr'_eq] at hsucc1
            rcases hsucc' 1 2 hsucc1 with ⟨hdl, hsl⟩ | ⟨h01, _⟩
            · rcases hr_cases with rfl | rfl <;>
                cases dl <;> cases sl <;> simp at hdl hsl
            · omega
          | left | tmp =>
            have hr'_eq : st'.regs .right = 1 := by rw [hregs']; simp
            have hp1_eq : p1 = 2 := by omega
            subst hp1_eq
            rw [hr'_eq] at hsucc1
            rcases hsucc' 0 2 hsucc0 with ⟨hdl0, _⟩ | ⟨_, h21⟩
            · rcases hsucc' 2 1 hsucc1 with ⟨hdl2, _⟩ | ⟨h20, _⟩ <;> omega
            · omega

/-- Combined Section 5 exact optimality theorem (`main.tex:191-196`): `blankDequeueProg` achieves
the exact minimum length `3` and `blankEnqueueProg` achieves the exact minimum length `4`. -/
theorem blankQueue_steps_exact_optimal :
    blankDequeueProg.length = 3 ∧
      blankEnqueueProg.length = 4 ∧
      (∀ prog : List LinkInstr,
        (∀ (q : BlankQueueState ℕ) (x : ℕ) (xs : List ℕ) (t₀ : ℕ),
          BlankQueueInv q (x :: xs) →
          ∃ st', execProg none (⟨none, none⟩ : LNode ℕ) prog ⟨q.heap, mkRegs q.left q.right t₀⟩ =
              some st' ∧
            q.heap.succPtr q.left = some (st'.regs .left) ∧
            ¬ st'.heap.Live q.left) →
        blankDequeueProg.length ≤ prog.length) ∧
      (∀ prog : List LinkInstr,
        (∀ (q : BlankQueueState ℕ) (xs : List ℕ) (item t₀ : ℕ) (initNode : LNode ℕ),
          BlankQueueInv q xs →
          ∃ st', execProg (some item) initNode prog ⟨q.heap, mkRegs q.left q.right t₀⟩ = some st' ∧
            BlankQueueInv ⟨st'.heap, st'.regs .left, st'.regs .right⟩ (xs ++ [item])) →
        blankEnqueueProg.length ≤ prog.length) :=
  ⟨blankDequeueProg_length, blankEnqueueProg_length,
    fun _ h ↦ blankDequeueProg_length ▸ dequeue_step_lower_bound h,
    fun _ h ↦ blankEnqueueProg_length ▸ enqueue_step_lower_bound h⟩

end Papers.arxiv_2105_08116
