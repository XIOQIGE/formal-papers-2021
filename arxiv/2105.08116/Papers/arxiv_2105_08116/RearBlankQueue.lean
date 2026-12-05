module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xie Xie, "A Neat Linked Queue with the Rear
   Blank Node", arXiv:2105.08116, https://arxiv.org/abs/2105.08116. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08116.Defs
import Mathlib.Data.List.Nodup

/-!
# Section 5: Linked Queue with the Rear Blank Node

Formalization of the rear-blank-node singly linked queue $[\texttt{left}, \texttt{right})$
from Xie Xie, *"A Neat Linked Queue with the Rear Blank Node"* (`arXiv:2105.08116`, Sections 4–5,
`main.tex:146-215`, Eq. (3), Figures `rear_blank_node` and `empty_queue`).

## Main definitions

- `BlankQueueState`: singly linked heap with `left` (front) and `right` (rear blank node).
- `BlankQueueInv`: half-open data interval `[left, right)` with exact live footprint
  `addrs ∪ {right}`, unconstrained rear blank node, and zero `NULL` pointers along `[left, right)`.
- `blankInit`, `blankIsEmpty`, `blankEnqueue`, `blankDequeue`: branch-free operations matching
  Section 5 (`main.tex:169-186`).
- `PtrReg`, `LinkInstr`, `LinkMachineState`, `execInstr`, `execProg`: small-step memory-safe
  straight-line pointer-machine operational semantics.
- `blankDequeueProg` (3 steps) and `blankEnqueueProg` (4 steps): exact straight-line programs.
- `blankMachineSpec`, `blankQueueRefinement`, `blankQueue_worstCase_steps`:
  `Cslib.DataStructure.Refinement` and zero-potential worst-case step-count bound (`4` structural
  steps for `enqueue`, `3` structural steps for `dequeue`).

## Main results

- `blankInit_inv`, `blankEnqueue_inv`, `blankDequeue_inv`, `blankQueue_singleton_to_empty`,
  `blankQueue_noNull_on_active`: correctness, memory safety, brand-new-blank-node property,
  uniform singleton-to-empty handling without touching `right`, and arbitrary uninitialized new
  node contents (proving `p->next = NULL` is unnecessary).
- `exec_blankDequeueProg`, `exec_blankEnqueueProg`: straight-line pointer-machine realization.
- `blankQueue_example_012`: concrete witness reproducing Figures `rear_blank_node` and
  `empty_queue`.
-/

public section

namespace Papers.arxiv_2105_08116

open Cslib.DataStructure
open Cslib.DataStructure.Queue

universe u

/-- State of the singly linked queue with a rear blank node (Section 4–5, `main.tex:147-161`,
Figure `rear_blank_node`): `left` points to the front element (or `right` if empty), and `right`
points to the rear blank node. -/
@[ext]
structure BlankQueueState (α : Type u) where
  /-- Underlying pointer-addressed heap of `LNode α` cells. -/
  heap : LinkedHeap α
  /-- Pointer `left` to the front of the queue (equals `right` iff empty). -/
  left : ℕ
  /-- Pointer `right` to the rear blank node (always live, stores no queue element). -/
  right : ℕ

/-- Representation invariant of the rear-blank-node queue `[left, right)` storing `xs`:
the heap is well-formed, `[left, right)` forms a half-open data interval storing `xs` on nodes
`addrs`, and the live addresses in `heap` are precisely `addrs ∪ {right}` (zero memory leaks). -/
def BlankQueueInv {α : Type u} (q : BlankQueueState α) (xs : List α) : Prop :=
  q.heap.WellFormed ∧
    ∃ addrs, IsDataInterval q.heap q.left q.right addrs xs ∧
      ∀ p, q.heap.Live p ↔ p ∈ addrs ∨ p = q.right

/-- Characterization of `BlankQueueInv`. -/
theorem blankQueueInv_iff {α : Type u} {q : BlankQueueState α} {xs : List α} :
    BlankQueueInv q xs ↔
      q.heap.WellFormed ∧
        ∃ addrs, IsDataInterval q.heap q.left q.right addrs xs ∧
          ∀ p, q.heap.Live p ↔ p ∈ addrs ∨ p = q.right :=
  Iff.rfl

/-- Computable sequence abstraction for a rear-blank-node queue. -/
def readBlankSeq {α : Type u} (q : BlankQueueState α) : List α :=
  readInterval q.heap q.left q.right

/-- Initialize an empty rear-blank-node queue `[right, right)` with an arbitrary initial blank
node `initNode` (Eq. (3), Figure `empty_queue`, `main.tex:198-214`). -/
def blankInit {α : Type u} (initNode : LNode α := ⟨none, none⟩) : BlankQueueState α :=
  let res := (LinkedHeap.empty : LinkedHeap α).alloc initNode
  { heap := res.1, left := res.2, right := res.2 }

/-- Emptiness test for the rear-blank-node queue: `left == right` (Eq. (3), `main.tex:198-201`). -/
def blankIsEmpty {α : Type u} (q : BlankQueueState α) : Bool :=
  decide (q.left = q.right)

/-- Section 5 `enqueue` (`main.tex:179-186`):
1. `right->data = item;`
2. `p = new lnode<T>;` (with arbitrary uninitialized contents `initNode`, no `p->next = NULL`)
3. `right->next = p;`
4. `right = p;` -/
def blankEnqueue {α : Type u} (q : BlankQueueState α) (item : α)
    (initNode : LNode α := ⟨none, none⟩) : BlankQueueState α :=
  let h₁ := q.heap.writeData q.right item
  let res := h₁.alloc initNode
  let h₂ := res.1.writeNext q.right (some res.2)
  { heap := h₂, left := q.left, right := res.2 }

/-- Section 5 `dequeue` (`main.tex:169-175`), branch-free and independent of `right`:
1. `p = left;`
2. `left = left->next;`
3. `delete p;`
Returns the new state together with the dequeued front element (read before freeing `p`). -/
def blankDequeue {α : Type u} (q : BlankQueueState α) : BlankQueueState α × Option α :=
  match q.heap.succPtr q.left with
  | none => (q, none)
  | some nxt =>
    let val := q.heap.readData q.left
    let h' := q.heap.free q.left
    ({ heap := h', left := nxt, right := q.right }, val)

/-- `readBlankSeq` recovers the exact sequence `xs` under `BlankQueueInv`. -/
theorem readBlankSeq_eq_of_inv {α : Type u} {q : BlankQueueState α} {xs : List α}
    (hinv : BlankQueueInv q xs) :
    readBlankSeq q = xs := by
  rcases hinv with ⟨hwf, _, hi, _⟩
  exact readInterval_eq_of_isDataInterval hwf hi

/-- Equation (3) (`main.tex:198-201`): `left = right` iff the queue is empty. -/
theorem blankIsEmpty_iff {α : Type u} {q : BlankQueueState α} {xs : List α}
    (hinv : BlankQueueInv q xs) :
    blankIsEmpty q = true ↔ xs = [] := by
  rcases hinv with ⟨_, _, hi, _⟩
  simp [blankIsEmpty, hi.eq_iff_nil]

/-- No `NULL` pointer appears on any active node in `[left, right)` (`main.tex:148-149`). -/
theorem blankQueue_noNull_on_active {α : Type u} {q : BlankQueueState α} {xs : List α}
    (hinv : BlankQueueInv q xs) :
    ∀ p, q.heap.Live p → p ≠ q.right → (q.heap.succPtr p).isSome := by
  rcases hinv with ⟨_, addrs, hi, hlive⟩
  intro p hp hne
  have hmem : p ∈ addrs := by
    rcases (hlive p).mp hp with hm | rfl
    · exact hm
    · exact False.elim (hne rfl)
  exact hi.interval.chain.succPtr_isSome_mem p hmem

/-- The freshly initialized empty queue `[right, right)` satisfies `BlankQueueInv` for any
initial blank node `initNode` (Figure `empty_queue`, `main.tex:198-214`). -/
theorem blankInit_inv {α : Type u} (initNode : LNode α := ⟨none, none⟩) :
    BlankQueueInv (blankInit initNode) ([] : List α) := by
  unfold blankInit
  refine ⟨LinkedHeap.wellFormed_alloc LinkedHeap.wellFormed_empty initNode, [],
    ⟨isPointerInterval_self (LinkedHeap.live_alloc_self _ _), hasElements_nil _⟩, ?_⟩
  intro p
  simp [LinkedHeap.live_alloc_iff, LinkedHeap.not_live_empty]

/-- Correctness, memory safety, and brand-new-blank-node property of Section 5 `blankEnqueue`
(`main.tex:165, 179-186`): holds for EVERY arbitrary initial node `initNode : LNode α` (proving
`p->next = NULL` is unnecessary), preserves `left`, and installs a strictly fresh `right`. -/
theorem blankEnqueue_inv {α : Type u} {q : BlankQueueState α} {xs : List α}
    (hinv : BlankQueueInv q xs) (item : α) (initNode : LNode α := ⟨none, none⟩) :
    let q' := blankEnqueue q item initNode
    q'.left = q.left ∧
      q'.right = q.heap.nextFresh ∧
      ¬ q.heap.Live q'.right ∧
      BlankQueueInv q' (xs ++ [item]) := by
  rcases hinv with ⟨hwf, addrs, hi, hlive⟩
  obtain ⟨hpNew_eq, _, _, hwf₃, hi₃⟩ :=
    isDataInterval_enqueue_extend hwf hi item initNode
  dsimp only [blankEnqueue]
  refine ⟨rfl, hpNew_eq, hpNew_eq ▸ LinkedHeap.not_live_nextFresh hwf, hwf₃,
    addrs ++ [q.right], hi₃, ?_⟩
  intro p
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff, LinkedHeap.live_writeData_iff,
    LinkedHeap.writeData_nextFresh, hlive, hpNew_eq, List.mem_append, List.mem_singleton]

/-- Correctness and memory safety of Section 5 `blankDequeue` (`main.tex:169-175`):
uniformly handles both singleton and multi-element queues with zero branches, leaves `right`
completely untouched, frees `q.left`, and returns the front element `x`. -/
theorem blankDequeue_inv {α : Type u} {q : BlankQueueState α} {x : α} {xs : List α}
    (hinv : BlankQueueInv q (x :: xs)) :
    let res := blankDequeue q
    res.2 = some x ∧
      res.1.right = q.right ∧
      ¬ res.1.heap.Live q.left ∧
      BlankQueueInv res.1 xs := by
  rcases hinv with ⟨hwf, addrs, hi, hlive⟩
  obtain ⟨p, rest, _, _, rfl⟩ := hasElements_cons_right_iff.mp hi.elems
  obtain ⟨rfl, hne_right, hdata, nxt, hsucc, hi'⟩ := isDataInterval_dequeue_step hi
  have hnot_rest : q.left ∉ rest := (List.nodup_cons.mp hi.interval.nodup).1
  dsimp only [blankDequeue]
  rw [hsucc]
  refine ⟨hdata, rfl, LinkedHeap.not_live_free_self q.heap q.left,
    LinkedHeap.wellFormed_free hwf q.left, rest, hi', ?_⟩
  intro u
  rw [LinkedHeap.live_free_iff, hlive, List.mem_cons]
  constructor
  · rintro ⟨(rfl | hm) | rfl, hne⟩
    · exact False.elim (hne rfl)
    · exact .inl hm
    · exact .inr rfl
  · rintro (hm | rfl)
    · exact ⟨.inl (.inr hm), fun heq ↦ hnot_rest (heq ▸ hm)⟩
    · exact ⟨.inr rfl, hne_right.symm⟩

/-- Boundary transition theorem (`main.tex:189, 198-202`): dequeuing a singleton queue `[e, right)`
uniformly yields `[right, right)` with `right` live and unchanged and zero boundary checks. -/
theorem blankQueue_singleton_to_empty {α : Type u} {q : BlankQueueState α} {x : α}
    (hinv : BlankQueueInv q [x]) :
    let q' := (blankDequeue q).1
    q'.left = q.right ∧ q'.right = q.right ∧ q'.heap.Live q.right ∧ BlankQueueInv q' [] := by
  obtain ⟨_, hright, _, hinv'⟩ := blankDequeue_inv hinv
  have hnil : (blankDequeue q).1.left = (blankDequeue q).1.right := by
    rcases hinv' with ⟨_, _, hi', _⟩
    exact hi'.eq_iff_nil.mpr rfl
  have hlive : (blankDequeue q).1.heap.Live q.right := by
    rcases hinv' with ⟨_, _, hi', _⟩
    exact hright ▸ hi'.interval.right_live
  exact ⟨hnil.trans hright, hright, hlive, hinv'⟩

/-! ### Operational Pointer-Machine Semantics (`main.tex:169-196`) -/

/-- Pointer registers available to straight-line singly linked queue operations:
persistent queue pointers `left`, `right`, and a local temporary pointer `tmp` (`p`). -/
inductive PtrReg where
  /-- Persistent front pointer `left`. -/
  | left
  /-- Persistent rear blank pointer `right`. -/
  | right
  /-- Local scratch pointer register `p`. -/
  | tmp
  deriving DecidableEq

/-- Primitive straight-line instructions for singly linked pointer-heap programs (Section 5,
`main.tex:169-196`). -/
inductive LinkInstr where
  /-- Allocate a fresh node into register `dst` (`dst = new lnode<T>`). -/
  | allocTo (dst : PtrReg)
  /-- Free the node pointed to by `r` (`delete r`). -/
  | freeReg (r : PtrReg)
  /-- Copy pointer register `src` into `dst` (`dst = src`). -/
  | copyPtr (dst src : PtrReg)
  /-- Follow the `next` field of `src` into `dst` (`dst = src->next`). -/
  | loadNext (dst src : PtrReg)
  /-- Store the operation's `item` parameter into `dst->data` (`dst->data = item`). -/
  | storeData (dst : PtrReg)
  /-- Link `dst->next = src`. -/
  | storeNext (dst src : PtrReg)
  /-- Set `dst->next = NULL`. -/
  | storeNextNull (dst : PtrReg)
  deriving DecidableEq

/-- Machine configuration consisting of a pointer heap and register file `PtrReg → ℕ`. -/
@[ext]
structure LinkMachineState (α : Type u) where
  /-- Current heap. -/
  heap : LinkedHeap α
  /-- Register file mapping `left`, `right`, `tmp` to addresses. -/
  regs : PtrReg → ℕ

/-- Construct a register file with specified `left`, `right`, and initial scratch `tmp`. -/
@[expose] def mkRegs (l r t : ℕ) : PtrReg → ℕ
  | .left => l
  | .right => r
  | .tmp => t

/-- Evaluating `mkRegs l r t` at `.left` yields `l`. -/
@[simp] theorem mkRegs_left (l r t : ℕ) : mkRegs l r t .left = l := rfl

/-- Evaluating `mkRegs l r t` at `.right` yields `r`. -/
@[simp] theorem mkRegs_right (l r t : ℕ) : mkRegs l r t .right = r := rfl

/-- Evaluating `mkRegs l r t` at `.tmp` yields `t`. -/
@[simp] theorem mkRegs_tmp (l r t : ℕ) : mkRegs l r t .tmp = t := rfl

/-- Memory-safe small-step semantics of a single `LinkInstr`. Returns `none` on any memory-safety
violation (dereferencing/writing/freeing an unallocated address, loading `NULL`, or storing
missing `item`). -/
@[expose] def execInstr {α : Type u} (item : Option α) (initNode : LNode α)
    (st : LinkMachineState α) : LinkInstr → Option (LinkMachineState α)
  | .allocTo dst =>
    let res := st.heap.alloc initNode
    some { heap := res.1, regs := Function.update st.regs dst res.2 }
  | .freeReg r =>
    match st.heap.mem (st.regs r) with
    | none => none
    | some _ => some { st with heap := st.heap.free (st.regs r) }
  | .copyPtr dst src =>
    some { st with regs := Function.update st.regs dst (st.regs src) }
  | .loadNext dst src =>
    match st.heap.succPtr (st.regs src) with
    | none => none
    | some nxt => some { st with regs := Function.update st.regs dst nxt }
  | .storeData dst =>
    match item, st.heap.mem (st.regs dst) with
    | some x, some _ => some { st with heap := st.heap.writeData (st.regs dst) x }
    | _, _ => none
  | .storeNext dst src =>
    match st.heap.mem (st.regs dst) with
    | none => none
    | some _ => some { st with heap := st.heap.writeNext (st.regs dst) (some (st.regs src)) }
  | .storeNextNull dst =>
    match st.heap.mem (st.regs dst) with
    | none => none
    | some _ => some { st with heap := st.heap.writeNext (st.regs dst) none }

/-- Semantics equation for `LinkInstr.allocTo`. -/
theorem execInstr_allocTo {α : Type u} (item : Option α) (initNode : LNode α)
    (st : LinkMachineState α) (dst : PtrReg) :
    execInstr item initNode st (.allocTo dst) =
      some { heap := (st.heap.alloc initNode).1
             regs := Function.update st.regs dst (st.heap.alloc initNode).2 } := rfl

/-- Semantics equation for `LinkInstr.copyPtr`. -/
theorem execInstr_copyPtr {α : Type u} (item : Option α) (initNode : LNode α)
    (st : LinkMachineState α) (dst src : PtrReg) :
    execInstr item initNode st (.copyPtr dst src) =
      some { st with regs := Function.update st.regs dst (st.regs src) } := rfl

/-- Characterization of successful `LinkInstr.freeReg` execution. -/
theorem execInstr_freeReg_eq_some {α : Type u} (item : Option α) (initNode : LNode α)
    (st st' : LinkMachineState α) (r : PtrReg) :
    execInstr item initNode st (.freeReg r) = some st' ↔
      st.heap.Live (st.regs r) ∧ st' = { st with heap := st.heap.free (st.regs r) } := by
  simp only [execInstr]
  cases h : st.heap.mem (st.regs r) with
  | none =>
    simp [LinkedHeap.live_iff, h]
  | some n =>
    simp [LinkedHeap.live_iff, h, eq_comm]

/-- Characterization of successful `LinkInstr.loadNext` execution. -/
theorem execInstr_loadNext_eq_some {α : Type u} (item : Option α) (initNode : LNode α)
    (st st' : LinkMachineState α) (dst src : PtrReg) :
    execInstr item initNode st (.loadNext dst src) = some st' ↔
      ∃ nxt, st.heap.succPtr (st.regs src) = some nxt ∧
        st' = { st with regs := Function.update st.regs dst nxt } := by
  simp only [execInstr]
  cases h : st.heap.succPtr (st.regs src) with
  | none => simp
  | some nxt => simp [eq_comm]

/-- Characterization of successful `LinkInstr.storeData` execution. -/
theorem execInstr_storeData_eq_some {α : Type u} (item : Option α) (initNode : LNode α)
    (st st' : LinkMachineState α) (dst : PtrReg) :
    execInstr item initNode st (.storeData dst) = some st' ↔
      ∃ x, item = some x ∧ st.heap.Live (st.regs dst) ∧
        st' = { st with heap := st.heap.writeData (st.regs dst) x } := by
  simp only [execInstr]
  cases item with
  | none => simp
  | some x =>
    cases h : st.heap.mem (st.regs dst) with
    | none => simp [LinkedHeap.live_iff, h]
    | some n => simp [LinkedHeap.live_iff, h, eq_comm]

/-- Characterization of successful `LinkInstr.storeNext` execution. -/
theorem execInstr_storeNext_eq_some {α : Type u} (item : Option α) (initNode : LNode α)
    (st st' : LinkMachineState α) (dst src : PtrReg) :
    execInstr item initNode st (.storeNext dst src) = some st' ↔
      st.heap.Live (st.regs dst) ∧
        st' = { st with heap := st.heap.writeNext (st.regs dst) (some (st.regs src)) } := by
  simp only [execInstr]
  cases h : st.heap.mem (st.regs dst) with
  | none => simp [LinkedHeap.live_iff, h]
  | some n => simp [LinkedHeap.live_iff, h, eq_comm]

/-- Characterization of successful `LinkInstr.storeNextNull` execution. -/
theorem execInstr_storeNextNull_eq_some {α : Type u} (item : Option α) (initNode : LNode α)
    (st st' : LinkMachineState α) (dst : PtrReg) :
    execInstr item initNode st (.storeNextNull dst) = some st' ↔
      st.heap.Live (st.regs dst) ∧
        st' = { st with heap := st.heap.writeNext (st.regs dst) none } := by
  simp only [execInstr]
  cases h : st.heap.mem (st.regs dst) with
  | none => simp [LinkedHeap.live_iff, h]
  | some n => simp [LinkedHeap.live_iff, h, eq_comm]

/-- Execute a straight-line list of `LinkInstr` instructions sequentially. -/
@[expose] def execProg {α : Type u} (item : Option α) (initNode : LNode α) :
    List LinkInstr → LinkMachineState α → Option (LinkMachineState α)
  | [], st => some st
  | i :: is, st => (execInstr item initNode st i).bind (execProg item initNode is)

/-- Executing the empty instruction list leaves the machine state unchanged. -/
@[simp] theorem execProg_nil {α : Type u} (item : Option α) (initNode : LNode α)
    (st : LinkMachineState α) :
    execProg item initNode [] st = some st := rfl

/-- Executing a nonempty instruction list steps the head instruction and continues on the tail. -/
@[simp] theorem execProg_cons {α : Type u} (item : Option α) (initNode : LNode α)
    (i : LinkInstr) (is : List LinkInstr) (st : LinkMachineState α) :
    execProg item initNode (i :: is) st =
      (execInstr item initNode st i).bind (execProg item initNode is) := rfl

/-- Exact 3-step straight-line program for Section 5 `void dequeue()` (`main.tex:169-175`):
`p = left; left = left->next; delete p;`. -/
def blankDequeueProg : List LinkInstr :=
  [.copyPtr .tmp .left, .loadNext .left .left, .freeReg .tmp]

/-- Exact 4-step straight-line program for Section 5 `void enqueue(const T& item)`
(`main.tex:179-186`): `right->data = item; p = new lnode<T>; right->next = p; right = p;`. -/
def blankEnqueueProg : List LinkInstr :=
  [.storeData .right, .allocTo .tmp, .storeNext .right .tmp, .copyPtr .right .tmp]

/-- `blankDequeueProg` has exact length 3. -/
theorem blankDequeueProg_length : blankDequeueProg.length = 3 := by
  simp [blankDequeueProg]

/-- `blankEnqueueProg` has exact length 4. -/
theorem blankEnqueueProg_length : blankEnqueueProg.length = 4 := by
  simp [blankEnqueueProg]

/-- Executing `blankDequeueProg` on any non-empty `BlankQueueInv` state succeeds safely for any
initial `tmp` register and realizes `blankDequeue`. -/
theorem exec_blankDequeueProg {α : Type u} {q : BlankQueueState α} {x : α} {xs : List α}
    (hinv : BlankQueueInv q (x :: xs)) (t₀ : ℕ) (initNode : LNode α) :
    ∃ regs',
      execProg none initNode blankDequeueProg ⟨q.heap, mkRegs q.left q.right t₀⟩ =
        some ⟨(blankDequeue q).1.heap, regs'⟩ ∧
      regs' .left = (blankDequeue q).1.left ∧
      regs' .right = (blankDequeue q).1.right := by
  rcases hinv with ⟨_, addrs, hi, _⟩
  obtain ⟨p, rest, _, _, rfl⟩ := hasElements_cons_right_iff.mp hi.elems
  obtain ⟨rfl, _, _, nxt, hsucc, _⟩ := isDataInterval_dequeue_step hi
  have hlive : q.heap.Live q.left := hi.interval.chain.live_mem q.left (List.mem_cons_self ..)
  obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hlive
  refine ⟨Function.update (Function.update (mkRegs q.left q.right t₀) .tmp q.left) .left nxt,
    ?_, by simp [blankDequeue, hsucc], by simp [blankDequeue, hsucc, mkRegs]⟩
  simp [blankDequeueProg, execProg, execInstr, mkRegs, hsucc, hn, blankDequeue]

/-- Executing `blankEnqueueProg` on any `BlankQueueInv` state succeeds safely for any `item`,
arbitrary initial `tmp` register, and arbitrary uninitialized `initNode`, realizing
`blankEnqueue`. -/
theorem exec_blankEnqueueProg {α : Type u} {q : BlankQueueState α} {xs : List α}
    (hinv : BlankQueueInv q xs) (item : α) (t₀ : ℕ) (initNode : LNode α) :
    ∃ regs',
      execProg (some item) initNode blankEnqueueProg ⟨q.heap, mkRegs q.left q.right t₀⟩ =
        some ⟨(blankEnqueue q item initNode).heap, regs'⟩ ∧
      regs' .left = (blankEnqueue q item initNode).left ∧
      regs' .right = (blankEnqueue q item initNode).right := by
  rcases hinv with ⟨hwf, _, hi, _⟩
  obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hi.interval.right_live
  have hr_ne_fresh : q.right ≠ q.heap.nextFresh := fun heq ↦
    LinkedHeap.not_live_nextFresh hwf (heq ▸ hi.interval.right_live)
  have hmem₁ : (q.heap.writeData q.right item).mem q.right = some { n with data := some item } :=
    LinkedHeap.writeData_mem_self_of_eq hn item
  have hmem₂ : ((q.heap.writeData q.right item).alloc initNode).1.mem q.right =
      some { n with data := some item } := by
    rw [LinkedHeap.alloc_mem_ne _ _ (by rw [LinkedHeap.writeData_nextFresh]; exact hr_ne_fresh)]
    exact hmem₁
  refine ⟨Function.update
      (Function.update (mkRegs q.left q.right t₀) .tmp
        ((q.heap.writeData q.right item).alloc initNode).2)
      .right ((q.heap.writeData q.right item).alloc initNode).2, ?_,
    by simp [blankEnqueue, mkRegs], by simp [blankEnqueue]⟩
  simp [blankEnqueueProg, execProg, execInstr, mkRegs, hn, hmem₂, blankEnqueue]

/-! ### `Cslib.DataStructure.Refinement` and Worst-Case Step Bounds for Section 5 -/

/-- Atomic lower-level `StateTransitionSpec` operations for the Section 5 rear-blank-node queue,
charging 1 unit per structural pointer/heap instruction (`LinkInstr`) and 0 for front-value
query. -/
inductive BlankMachineOp (α : Type) where
  /-- Execute a single straight-line pointer-heap instruction with optional payload `item`. -/
  | instr (item : Option α) (initNode : LNode α) (i : LinkInstr)
  /-- Read the front element at `left->data` (returns `Option α`). -/
  | readFront
  deriving DecidableEq

/-- Transition function of `BlankMachineOp α` on `LinkMachineState α`. -/
@[expose] def blankMachineStep {α : Type} (st : LinkMachineState α) :
    (o : BlankMachineOp α) → LinkMachineState α × (match o with
      | .instr _ _ _ => Unit
      | .readFront => Option α)
  | .instr item initNode i =>
    match execInstr item initNode st i with
    | some st' => (st', ())
    | none => (st, ())
  | .readFront => (st, st.heap.readData (st.regs .left))

/-- Memory-safety admissibility predicate of `BlankMachineOp α`. -/
@[expose] def blankMachineValid {α : Type} (st : LinkMachineState α) : BlankMachineOp α → Prop
  | .instr item initNode i => (execInstr item initNode st i).isSome
  | .readFront => st.heap.Live (st.regs .left)

/-- Deterministic memory-safe pointer-machine `StateTransitionSpec` for Section 5. -/
abbrev blankMachineSpec (α : Type) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := LinkMachineState α)
    (Op := BlankMachineOp α)
    (Result := fun
      | .instr _ _ _ => Unit
      | .readFront => Option α)
    blankMachineStep blankMachineValid

/-- Section 5 queue methods compiled directly to `blankEnqueueProg` (4 steps) and
`readFront` + `blankDequeueProg` (3 structural pointer/heap steps) over `blankMachineSpec α`. -/
@[expose] def blankQueueMethods (α : Type) (initNode : LNode α := ⟨none, none⟩) :
    Methods (stlQueueSpec α) (blankMachineSpec α)
  | .enqueue x =>
    .liftBind (.instr (some x) initNode (.storeData .right)) fun _ ↦
    .liftBind (.instr (some x) initNode (.allocTo .tmp)) fun _ ↦
    .liftBind (.instr (some x) initNode (.storeNext .right .tmp)) fun _ ↦
    .liftBind (.instr (some x) initNode (.copyPtr .right .tmp)) fun _ ↦
    .pure ()
  | .dequeue =>
    .liftBind .readFront fun val ↦
    .liftBind (.instr none initNode (.copyPtr .tmp .left)) fun _ ↦
    .liftBind (.instr none initNode (.loadNext .left .left)) fun _ ↦
    .liftBind (.instr none initNode (.freeReg .tmp)) fun _ ↦
    .pure val

/-- Unit charge per structural pointer/heap instruction (`readFront` is a value query, `0`
structural heap/pointer updates; each `LinkInstr` costs `1`). -/
@[expose] def blankStructuralCharge {α : Type} (_ : LinkMachineState α) : BlankMachineOp α → ℕ
  | .instr _ _ _ => 1
  | .readFront => 0

private theorem blankQueue_enqueue_run {α : Type} {st : LinkMachineState α} {xs : List α}
    (hinv : BlankQueueInv ⟨st.heap, st.regs .left, st.regs .right⟩ xs)
    (x : α) (initNode : LNode α) :
    let q' := blankEnqueue ⟨st.heap, st.regs .left, st.regs .right⟩ x initNode
    (blankMachineSpec α).ValidHistory st
        ((blankMachineSpec α).clientHistory st (blankQueueMethods α initNode (.enqueue x))) ∧
      (blankMachineSpec α).clientResult st (blankQueueMethods α initNode (.enqueue x)) = () ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode (.enqueue x))).heap =
        q'.heap ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode (.enqueue x))).regs .left =
        q'.left ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode (.enqueue x))).regs
          .right = q'.right := by
  rcases hinv with ⟨hwf, _, hi, _⟩
  dsimp only at hwf hi
  obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hi.interval.right_live
  have hr_ne_fresh : st.regs .right ≠ st.heap.nextFresh := fun heq ↦
    LinkedHeap.not_live_nextFresh hwf (heq ▸ hi.interval.right_live)
  have hmem₁ : (st.heap.writeData (st.regs .right) x).mem (st.regs .right) =
      some { n with data := some x } :=
    LinkedHeap.writeData_mem_self_of_eq hn x
  have hmem₂ : ((st.heap.writeData (st.regs .right) x).alloc initNode).1.mem
      (st.regs .right) = some { n with data := some x } := by
    rw [LinkedHeap.alloc_mem_ne _ _
      (by rw [LinkedHeap.writeData_nextFresh]; exact hr_ne_fresh)]
    exact hmem₁
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp [blankQueueMethods, StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
      StateTransitionSpec.stepFn, blankMachineStep, blankMachineValid, execInstr, hn, hmem₂]
  · simp [blankQueueMethods, StateTransitionSpec.clientState, StateTransitionSpec.stepFn,
      blankMachineStep, execInstr, hn, hmem₂, blankEnqueue]
  · simp [blankQueueMethods, StateTransitionSpec.clientState, StateTransitionSpec.stepFn,
      blankMachineStep, execInstr, hn, hmem₂, blankEnqueue]
  · simp [blankQueueMethods, StateTransitionSpec.clientState, StateTransitionSpec.stepFn,
      blankMachineStep, execInstr, hn, hmem₂, blankEnqueue]

private theorem blankQueue_dequeue_run {α : Type} {st : LinkMachineState α} {y : α} {ys : List α}
    (hinv : BlankQueueInv ⟨st.heap, st.regs .left, st.regs .right⟩ (y :: ys))
    (initNode : LNode α) :
    let res := blankDequeue ⟨st.heap, st.regs .left, st.regs .right⟩
    (blankMachineSpec α).ValidHistory st
        ((blankMachineSpec α).clientHistory st (blankQueueMethods α initNode .dequeue)) ∧
      (blankMachineSpec α).clientResult st (blankQueueMethods α initNode .dequeue) = res.2 ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode .dequeue)).heap =
        res.1.heap ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode .dequeue)).regs .left =
        res.1.left ∧
      ((blankMachineSpec α).clientState st (blankQueueMethods α initNode .dequeue)).regs .right =
        res.1.right := by
  rcases hinv with ⟨_, addrs, hi, _⟩
  dsimp only at hi
  obtain ⟨p, rest, _, _, rfl⟩ := hasElements_cons_right_iff.mp hi.elems
  obtain ⟨hp, _, _, nxt, hsucc, _⟩ := isDataInterval_dequeue_step hi
  have hlive : st.heap.Live (st.regs .left) := by
    rw [← hp]
    exact hi.interval.chain.live_mem p (List.mem_cons_self ..)
  obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hlive
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [blankQueueMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient_liftBind, StateTransitionSpec.runClient_pure,
      StateTransitionSpec.ValidHistory, StateTransitionSpec.stepFn, blankMachineStep,
      blankMachineValid, execInstr, hlive, hsucc, hn, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, reduceCtorEq, Option.isSome_some, and_self]
  · simp only [blankQueueMethods, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_liftBind, StateTransitionSpec.runClient_pure,
      StateTransitionSpec.stepFn, blankMachineStep, execInstr, hsucc, hn, blankDequeue,
      Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, reduceCtorEq]
  · simp only [blankQueueMethods, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_liftBind, StateTransitionSpec.runClient_pure,
      StateTransitionSpec.stepFn, blankMachineStep, execInstr, hsucc, hn, blankDequeue,
      Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, reduceCtorEq]
  · simp only [blankQueueMethods, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_liftBind, StateTransitionSpec.runClient_pure,
      StateTransitionSpec.stepFn, blankMachineStep, execInstr, hsucc, hn, blankDequeue,
      Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, reduceCtorEq]
  · simp only [blankQueueMethods, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_liftBind, StateTransitionSpec.runClient_pure,
      StateTransitionSpec.stepFn, blankMachineStep, execInstr, hsucc, hn, blankDequeue,
      Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, reduceCtorEq]

/-- Exact `Cslib.DataStructure.Refinement` showing that the Section 5 straight-line pointer
programs (`blankEnqueueProg`, `blankDequeueProg`) safely realize `stlQueueSpec α` for any
uninitialized `initNode`. -/
def blankQueueRefinement (α : Type) (initNode : LNode α := ⟨none, none⟩) :
    Refinement (stlQueueSpec α) (blankMachineSpec α) :=
  Refinement.ofFn
    (methods := blankQueueMethods α initNode)
    (inv := fun st ↦ ∃ xs, BlankQueueInv ⟨st.heap, st.regs .left, st.regs .right⟩ xs)
    (abs := fun st ↦ readInterval st.heap (st.regs .left) (st.regs .right))
    (valid := by
      intro st o ⟨xs, hinv⟩ hvalid
      have habs : readInterval st.heap (st.regs .left) (st.regs .right) = xs :=
        readBlankSeq_eq_of_inv hinv
      cases o with
      | enqueue x => exact (blankQueue_enqueue_run hinv x initNode).1
      | dequeue =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys => exact (blankQueue_dequeue_run hinv initNode).1)
    (correct := by
      intro st o ⟨xs, hinv⟩ hvalid
      have habs : readInterval st.heap (st.regs .left) (st.regs .right) = xs :=
        readBlankSeq_eq_of_inv hinv
      cases o with
      | enqueue x =>
        obtain ⟨_, hres, hheap, hl, hr⟩ := blankQueue_enqueue_run hinv x initNode
        have hinv' := (blankEnqueue_inv hinv x initNode).2.2.2
        have habs' := readBlankSeq_eq_of_inv hinv'
        have hst : BlankQueueState.mk
            ((blankMachineSpec α).clientState st (blankQueueMethods α initNode (.enqueue x))).heap
            (((blankMachineSpec α).clientState st
              (blankQueueMethods α initNode (.enqueue x))).regs .left)
            (((blankMachineSpec α).clientState st
              (blankQueueMethods α initNode (.enqueue x))).regs .right) =
            blankEnqueue ⟨st.heap, st.regs .left, st.regs .right⟩ x initNode := by
          ext <;> simp [hheap, hl, hr]
        refine ⟨?_, xs ++ [x], hst ▸ hinv'⟩
        change (readInterval st.heap (st.regs .left) (st.regs .right) ++ [x], ()) =
          (readInterval _ _ _, _)
        rw [habs, hres, hheap, hl, hr]
        exact congrArg (fun l ↦ (l, ())) habs'.symm
      | dequeue =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨_, hres, hheap, hl, hr⟩ := blankQueue_dequeue_run hinv initNode
          obtain ⟨hval, _, _, hinv'⟩ := blankDequeue_inv hinv
          have habs' := readBlankSeq_eq_of_inv hinv'
          have hst : BlankQueueState.mk
              ((blankMachineSpec α).clientState st (blankQueueMethods α initNode .dequeue)).heap
              (((blankMachineSpec α).clientState st
                (blankQueueMethods α initNode .dequeue)).regs .left)
              (((blankMachineSpec α).clientState st
                (blankQueueMethods α initNode .dequeue)).regs .right) =
              (blankDequeue ⟨st.heap, st.regs .left, st.regs .right⟩).1 := by
            ext <;> simp [hheap, hl, hr]
          refine ⟨?_, ys, hst ▸ hinv'⟩
          change ((readInterval st.heap (st.regs .left) (st.regs .right)).tail,
              (readInterval st.heap (st.regs .left) (st.regs .right)).head?) =
            (readInterval _ _ _, _)
          rw [habs, hres, hval, hheap, hl, hr]
          exact congrArg (fun l ↦ (l, some y)) habs'.symm)

/-- Exact worst-case structural step-count certificate via `Refinement.Amortized` with zero
potential: `enqueue` executes in `4` structural steps and `dequeue` executes in `3` structural
steps (Section 5, `main.tex:191-196`). -/
theorem blankQueue_worstCase_steps (α : Type) (initNode : LNode α := ⟨none, none⟩) :
    (blankQueueRefinement α initNode).Amortized blankStructuralCharge
      (fun _ o ↦ match o with | .enqueue _ => 4 | .dequeue => 3) (fun _ ↦ 0) := by
  refine Refinement.Amortized.ofFn ?_
  intro st o _ _
  cases o with
  | enqueue x =>
    simp [blankQueueRefinement, blankQueueMethods, StateTransitionSpec.totalCost,
      StateTransitionSpec.clientHistory, StateTransitionSpec.stepFn, blankMachineStep,
      blankStructuralCharge]
  | dequeue =>
    change (blankMachineSpec α).totalCost blankStructuralCharge st
        ((blankMachineSpec α).runClient st (blankQueueMethods α initNode .dequeue)).2.2 + 0 ≤
      3 + 0
    simp only [blankQueueMethods, StateTransitionSpec.runClient_liftBind,
      StateTransitionSpec.runClient_pure, StateTransitionSpec.totalCost,
      StateTransitionSpec.stepFn, blankMachineStep, blankStructuralCharge,
      Nat.add_zero, Nat.zero_add]
    omega

/-! ### Concrete Figures `rear_blank_node` and `empty_queue` witnesses -/

/-- Concrete witness reproducing Figure `rear_blank_node` ($Q = (0, 1, 2)$) and Figure
`empty_queue` (`[right, right)` after dequeuing all 3 elements, with `right` unchanged throughout
all dequeues). -/
theorem blankQueue_example_012 :
    let q0 : BlankQueueState ℕ := blankInit ⟨none, none⟩
    let q1 := blankEnqueue q0 0 ⟨none, none⟩
    let q2 := blankEnqueue q1 1 ⟨none, none⟩
    let q3 := blankEnqueue q2 2 ⟨none, none⟩
    BlankQueueInv q3 [0, 1, 2] ∧
      readBlankSeq q3 = [0, 1, 2] ∧
      let d1 := blankDequeue q3
      let d2 := blankDequeue d1.1
      let d3 := blankDequeue d2.1
      d1.2 = some 0 ∧ d2.2 = some 1 ∧ d3.2 = some 2 ∧
        d3.1.left = q3.right ∧ d3.1.right = q3.right ∧
        BlankQueueInv d3.1 [] ∧ blankIsEmpty d3.1 = true := by
  let q0 : BlankQueueState ℕ := blankInit ⟨none, none⟩
  let q1 := blankEnqueue q0 0 ⟨none, none⟩
  let q2 := blankEnqueue q1 1 ⟨none, none⟩
  let q3 := blankEnqueue q2 2 ⟨none, none⟩
  have h0 : BlankQueueInv q0 [] := blankInit_inv _
  have h1 : BlankQueueInv q1 [0] := (blankEnqueue_inv h0 0 ⟨none, none⟩).2.2.2
  have h2 : BlankQueueInv q2 [0, 1] := (blankEnqueue_inv h1 1 ⟨none, none⟩).2.2.2
  have h3 : BlankQueueInv q3 [0, 1, 2] := (blankEnqueue_inv h2 2 ⟨none, none⟩).2.2.2
  obtain ⟨hv1, hr1, _, hd1⟩ := blankDequeue_inv h3
  obtain ⟨hv2, hr2, _, hd2⟩ := blankDequeue_inv hd1
  obtain ⟨hv3, hr3, _, hd3⟩ := blankDequeue_inv hd2
  have hempty : blankIsEmpty (blankDequeue (blankDequeue (blankDequeue q3).1).1).1 = true :=
    (blankIsEmpty_iff hd3).mpr rfl
  have hlr : (blankDequeue (blankDequeue (blankDequeue q3).1).1).1.left =
      (blankDequeue (blankDequeue (blankDequeue q3).1).1).1.right := by
    rcases hd3 with ⟨_, _, hi, _⟩
    exact hi.eq_iff_nil.mpr rfl
  exact ⟨h3, readBlankSeq_eq_of_inv h3, hv1, hv2, hv3,
    hlr.trans (hr3.trans (hr2.trans hr1)), hr3.trans (hr2.trans hr1), hd3, hempty⟩

end Papers.arxiv_2105_08116
