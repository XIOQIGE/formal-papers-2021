module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xie Xie, "A Neat Linked Queue with the Rear
   Blank Node", arXiv:2105.08116, https://arxiv.org/abs/2105.08116. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Queue.Spec
public import CslibFrontier.DataStructure.StateTransition.Refinement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup

/-!
# Singly Linked Heap, Pointer Intervals, and Abstract Queue/Stack Specifications

Core definitions and pointer-interval algebra for the formalization of Xie Xie,
*"A Neat Linked Queue with the Rear Blank Node"* (`arXiv:2105.08116`, Sections 2 and 4).

## Main definitions

- `LNode`: generic singly linked node `lnode<T>` with optional data and optional `next` pointer
  (Section 2, `main.tex:54-60`).
- `LinkedHeap`: explicit pointer-addressed heap with monotonic fresh allocation (`new`) and
  explicit deallocation (`delete`), preserving memory-safety invariants and exact live footprints.
- `LinkedHeap.succPtr`: the successor function $\mathcal{S}(p) = p\texttt{->next}$
  (Section 4, `main.tex:118-122`).
- `IsChain`, `IsPointerInterval`, `IsDataInterval`: half-open pointer interval
  $[\texttt{left}, \texttt{right})$ together with its stored element sequence, leaving the rear
  blank node `right` unconstrained (Section 4, `main.tex:147-150`, Eq. (3)).
- `IsClosedInterval`: closed pointer interval $[\texttt{F}, \texttt{R}]$ ending at `NULL`
  (Section 4, `main.tex:117-142`, Eq. (1)–(2)).
- `stlQueueSpec`, `stlStackSpec`, `ordSpec`: STL-preconditioned FIFO queue (reusing
  `Cslib.DataStructure.Queue.QueueOp`), LIFO stack, and output-restricted deque specifications
  over `Cslib.DataStructure.StateTransitionSpec`.

## Main results

- `isPointerInterval_unique`, `isDataInterval_unique`, `readInterval_eq_of_isDataInterval`:
  uniqueness and computable extraction of the element sequence of a half-open pointer interval.
- `isDataInterval_dequeue_step` and `isDataInterval_enqueue_extend`: uniform dequeue-shift and
  rear-blank-node enqueue extension laws on half-open intervals $[\texttt{left}, \texttt{right})$.
- `stlQueueSpec_stepFn_eq_cslib_queue` and `stlStackSpec_stepFn_eq_cslib_stack`: exact step
  agreement with `Cslib.DataStructure.Queue.queue` and `Cslib.DataStructure.Queue.stack`.
-/

public section

namespace Papers.arxiv_2105_08116

open Cslib.DataStructure
open Cslib.DataStructure.Queue

universe u

/-- A singly linked list node `lnode<T>` storing an optional payload (`none` represents an
uninitialized/blank data slot) and an optional `next` address (`none` represents `NULL` or an
uninitialized link), matching Section 2 (`main.tex:54-60`). -/
@[ext]
structure LNode (α : Type u) where
  /-- Data field `data` of `lnode<T>` (`none` when uninitialized/blank). -/
  data : Option α
  /-- Successor pointer `next` of `lnode<T>` (`none` for `NULL` or uninitialized). -/
  next : Option ℕ
  deriving DecidableEq

/-- An explicit pointer-addressed heap of `LNode α` cells supporting fresh allocation (`new`)
and explicit deallocation (`delete`). An address `p` is live iff `mem p ≠ none`. -/
@[ext]
structure LinkedHeap (α : Type u) where
  /-- Live heap mapping: `some n` for an allocated node, `none` for unallocated or freed. -/
  mem : ℕ → Option (LNode α)
  /-- Strictly fresh allocation watermark: all addresses `≥ nextFresh` are unallocated. -/
  nextFresh : ℕ

namespace LinkedHeap

variable {α : Type u}

/-- The empty heap with no allocated nodes. -/
@[expose] def empty : LinkedHeap α where
  mem _ := none
  nextFresh := 0

/-- Heap well-formedness: every address at or above `nextFresh` is unallocated. -/
def WellFormed (h : LinkedHeap α) : Prop :=
  ∀ p : ℕ, h.nextFresh ≤ p → h.mem p = none

/-- Live predicate: address `p` currently holds an allocated node in `h`. -/
def Live (h : LinkedHeap α) (p : ℕ) : Prop :=
  h.mem p ≠ none

/-- Successor function $\mathcal{S}(p) = p\texttt{->next}$ (Section 4, `main.tex:118-122`). -/
def succPtr (h : LinkedHeap α) (p : ℕ) : Option ℕ :=
  (h.mem p).bind LNode.next

/-- Read the stored element at `p` if `p` is live and its data field is initialized. -/
def readData (h : LinkedHeap α) (p : ℕ) : Option α :=
  (h.mem p).bind LNode.data

/-- Allocate a brand-new node initialized with arbitrary contents `initNode` (modeling `new
lnode<T>` with arbitrary uninitialized fields). Returns `(newHeap, freshAddr)`. -/
def alloc (h : LinkedHeap α) (initNode : LNode α) : LinkedHeap α × ℕ :=
  ({ mem := Function.update h.mem h.nextFresh (some initNode)
     nextFresh := h.nextFresh + 1 }, h.nextFresh)

/-- Free the node at address `p` (modeling `delete p`). -/
def free (h : LinkedHeap α) (p : ℕ) : LinkedHeap α :=
  { mem := Function.update h.mem p none
    nextFresh := h.nextFresh }

/-- Write `item` to `p->data` if `p` is live, preserving `p->next` and all other nodes. -/
def writeData (h : LinkedHeap α) (p : ℕ) (item : α) : LinkedHeap α :=
  { mem := Function.update h.mem p ((h.mem p).map fun n ↦ { n with data := some item })
    nextFresh := h.nextFresh }

/-- Write `nxt` to `p->next` if `p` is live, preserving `p->data` and all other nodes. -/
def writeNext (h : LinkedHeap α) (p : ℕ) (nxt : Option ℕ) : LinkedHeap α :=
  { mem := Function.update h.mem p ((h.mem p).map fun n ↦ { n with next := nxt })
    nextFresh := h.nextFresh }

/-- The empty heap is well-formed. -/
theorem wellFormed_empty : (empty : LinkedHeap α).WellFormed :=
  fun _ _ ↦ rfl

/-- Every cell in the empty heap is `none`. -/
@[simp] theorem empty_mem (p : ℕ) : (empty : LinkedHeap α).mem p = none := by
  simp [empty]

/-- The empty heap has `nextFresh = 0`. -/
@[simp] theorem empty_nextFresh : (empty : LinkedHeap α).nextFresh = 0 := by
  simp [empty]

/-- No address is live in the empty heap. -/
theorem not_live_empty (p : ℕ) : ¬ (empty : LinkedHeap α).Live p := by
  simp [Live, empty]

/-- Characterization of `Live` via `mem ≠ none`. -/
theorem live_iff (h : LinkedHeap α) (p : ℕ) : h.Live p ↔ h.mem p ≠ none := Iff.rfl

/-- Every live address stores some `LNode α`. -/
theorem mem_eq_some_of_live {h : LinkedHeap α} {p : ℕ} (hp : h.Live p) :
    ∃ n, h.mem p = some n :=
  Option.ne_none_iff_exists'.mp hp

/-- The newly allocated address is live after `alloc`. -/
theorem live_alloc_self (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).1.Live (h.alloc initNode).2 := by
  simp [Live, alloc]

/-- After `free p`, address `p` is no longer live. -/
theorem not_live_free_self (h : LinkedHeap α) (p : ℕ) : ¬ (h.free p).Live p := by
  simp [Live, free]

/-- After `free p`, `succPtr p = none`. -/
theorem succPtr_free_self (h : LinkedHeap α) (p : ℕ) : (h.free p).succPtr p = none := by
  simp [succPtr, free]

/-- After `free p`, `readData p = none`. -/
theorem readData_free_self (h : LinkedHeap α) (p : ℕ) : (h.free p).readData p = none := by
  simp [readData, free]

/-- If `h.readData p = some x`, then `p` is live in `h`. -/
theorem live_of_readData_eq_some {h : LinkedHeap α} {p : ℕ} {x : α}
    (hx : h.readData p = some x) : h.Live p := by
  intro hnone
  simp [readData, hnone] at hx

/-- If `h.succPtr p = some q`, then `p` is live in `h`. -/
theorem live_of_succPtr_eq_some {h : LinkedHeap α} {p q : ℕ}
    (hq : h.succPtr p = some q) : h.Live p := by
  intro hnone
  simp [succPtr, hnone] at hq

/-- If `h.mem p = some n`, then `p` is live in `h`. -/
theorem live_of_mem_eq_some {h : LinkedHeap α} {p : ℕ} {n : LNode α}
    (hp : h.mem p = some n) : h.Live p := by
  simp [Live, hp]

/-- If `h.mem p = some n`, then `h.succPtr p = n.next`. -/
theorem succPtr_of_mem_eq_some {h : LinkedHeap α} {p : ℕ} {n : LNode α}
    (hp : h.mem p = some n) : h.succPtr p = n.next := by
  simp [succPtr, hp]

/-- If `h.mem p = some n`, then `h.readData p = n.data`. -/
theorem readData_of_mem_eq_some {h : LinkedHeap α} {p : ℕ} {n : LNode α}
    (hp : h.mem p = some n) : h.readData p = n.data := by
  simp [readData, hp]

/-- If `h.mem p = none`, then `h.succPtr p = none`. -/
theorem succPtr_of_mem_eq_none {h : LinkedHeap α} {p : ℕ} (hp : h.mem p = none) :
    h.succPtr p = none := by
  simp [succPtr, hp]

/-- If `h.mem p = none`, then `h.readData p = none`. -/
theorem readData_of_mem_eq_none {h : LinkedHeap α} {p : ℕ} (hp : h.mem p = none) :
    h.readData p = none := by
  simp [readData, hp]

/-- Characterization of heap well-formedness. -/
theorem wellFormed_iff (h : LinkedHeap α) :
    h.WellFormed ↔ ∀ p : ℕ, h.nextFresh ≤ p → h.mem p = none :=
  Iff.rfl

/-- In a well-formed heap, every address `≥ nextFresh` is unallocated (`none`). -/
theorem WellFormed.mem_eq_none_of_le {h : LinkedHeap α} (hwf : h.WellFormed) {p : ℕ}
    (hp : h.nextFresh ≤ p) : h.mem p = none :=
  hwf p hp

/-- In a well-formed heap, every live address lies strictly below `nextFresh`. -/
theorem lt_nextFresh_of_live {h : LinkedHeap α} (hwf : h.WellFormed) {p : ℕ}
    (hp : h.Live p) : p < h.nextFresh := by
  by_contra hlt
  exact hp (hwf p (Nat.le_of_not_lt hlt))

/-- In a well-formed heap, `nextFresh` is not live. -/
theorem not_live_nextFresh {h : LinkedHeap α} (hwf : h.WellFormed) :
    ¬ h.Live h.nextFresh :=
  fun hlive ↦ Nat.lt_irrefl _ (lt_nextFresh_of_live hwf hlive)

/-- `alloc` returns `h.nextFresh` as the newly allocated address. -/
@[simp] theorem alloc_snd (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).2 = h.nextFresh := by
  simp [alloc]

/-- `alloc` increments `nextFresh` by `1`. -/
@[simp] theorem alloc_nextFresh (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).1.nextFresh = h.nextFresh + 1 := by
  simp [alloc]

/-- Reading the freshly allocated address yields `some initNode`. -/
@[simp] theorem alloc_mem_self (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).1.mem h.nextFresh = some initNode := by
  simp [alloc]

/-- Reading any address distinct from `h.nextFresh` after `alloc` yields the previous cell. -/
theorem alloc_mem_ne (h : LinkedHeap α) (initNode : LNode α) {q : ℕ}
    (hq : q ≠ h.nextFresh) :
    (h.alloc initNode).1.mem q = h.mem q := by
  simp [alloc, Function.update_of_ne hq]

/-- Liveness after `alloc`: live addresses are the previous ones plus `h.nextFresh`. -/
theorem live_alloc_iff (h : LinkedHeap α) (initNode : LNode α) (q : ℕ) :
    (h.alloc initNode).1.Live q ↔ h.Live q ∨ q = h.nextFresh := by
  by_cases hq : q = h.nextFresh
  · subst hq
    simp [Live, alloc]
  · simp [Live, alloc_mem_ne h initNode hq, hq]

/-- `succPtr` at the newly allocated address equals `initNode.next`. -/
theorem succPtr_alloc_self (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).1.succPtr h.nextFresh = initNode.next := by
  simp [succPtr, alloc_mem_self]

/-- `succPtr` at any address `q ≠ h.nextFresh` is unchanged by `alloc`. -/
theorem succPtr_alloc_ne (h : LinkedHeap α) (initNode : LNode α) {q : ℕ}
    (hq : q ≠ h.nextFresh) :
    (h.alloc initNode).1.succPtr q = h.succPtr q := by
  simp [succPtr, alloc_mem_ne h initNode hq]

/-- `readData` at the newly allocated address equals `initNode.data`. -/
theorem readData_alloc_self (h : LinkedHeap α) (initNode : LNode α) :
    (h.alloc initNode).1.readData h.nextFresh = initNode.data := by
  simp [readData, alloc_mem_self]

/-- `readData` at any address `q ≠ h.nextFresh` is unchanged by `alloc`. -/
theorem readData_alloc_ne (h : LinkedHeap α) (initNode : LNode α) {q : ℕ}
    (hq : q ≠ h.nextFresh) :
    (h.alloc initNode).1.readData q = h.readData q := by
  simp [readData, alloc_mem_ne h initNode hq]

/-- `alloc` preserves heap well-formedness. -/
theorem wellFormed_alloc {h : LinkedHeap α} (hwf : h.WellFormed) (initNode : LNode α) :
    (h.alloc initNode).1.WellFormed := by
  intro p hp
  have hne : p ≠ h.nextFresh := by
    simp only [alloc_nextFresh] at hp
    omega
  rw [alloc_mem_ne h initNode hne]
  exact hwf p (by simp only [alloc_nextFresh] at hp; omega)

/-- `free` preserves `nextFresh`. -/
@[simp] theorem free_nextFresh (h : LinkedHeap α) (p : ℕ) :
    (h.free p).nextFresh = h.nextFresh := by
  simp [free]

/-- After `free p`, address `p` is unallocated (`none`). -/
@[simp] theorem free_mem_self (h : LinkedHeap α) (p : ℕ) :
    (h.free p).mem p = none := by
  simp [free]

/-- `free p` leaves every address `q ≠ p` unchanged. -/
theorem free_mem_ne (h : LinkedHeap α) {p q : ℕ} (hq : q ≠ p) :
    (h.free p).mem q = h.mem q := by
  simp [free, Function.update_of_ne hq]

/-- Liveness after `free p`: live addresses are the previous live ones distinct from `p`. -/
theorem live_free_iff (h : LinkedHeap α) (p q : ℕ) :
    (h.free p).Live q ↔ h.Live q ∧ q ≠ p := by
  by_cases hq : q = p
  · subst hq
    simp [Live, free]
  · simp [Live, free_mem_ne h hq, hq]

/-- `succPtr` at any address `q ≠ p` is unchanged by `free p`. -/
theorem succPtr_free_ne (h : LinkedHeap α) {p q : ℕ} (hq : q ≠ p) :
    (h.free p).succPtr q = h.succPtr q := by
  simp [succPtr, free_mem_ne h hq]

/-- `readData` at any address `q ≠ p` is unchanged by `free p`. -/
theorem readData_free_ne (h : LinkedHeap α) {p q : ℕ} (hq : q ≠ p) :
    (h.free p).readData q = h.readData q := by
  simp [readData, free_mem_ne h hq]

/-- `free` preserves heap well-formedness. -/
theorem wellFormed_free {h : LinkedHeap α} (hwf : h.WellFormed) (p : ℕ) :
    (h.free p).WellFormed := by
  intro q hq
  by_cases heq : q = p
  · subst heq; exact free_mem_self h q
  · rw [free_mem_ne h heq]; exact hwf q hq

/-- `writeData` preserves `nextFresh`. -/
@[simp] theorem writeData_nextFresh (h : LinkedHeap α) (p : ℕ) (x : α) :
    (h.writeData p x).nextFresh = h.nextFresh := by
  simp [writeData]

/-- Writing `x` to a live node `p` updates its `data` field to `some x` and preserves `next`. -/
theorem writeData_mem_self_of_eq {h : LinkedHeap α} {p : ℕ} {n : LNode α}
    (hp : h.mem p = some n) (x : α) :
    (h.writeData p x).mem p = some { n with data := some x } := by
  simp [writeData, hp]

/-- `writeData p x` leaves every address `q ≠ p` unchanged. -/
theorem writeData_mem_ne (h : LinkedHeap α) {p q : ℕ} (x : α) (hq : q ≠ p) :
    (h.writeData p x).mem q = h.mem q := by
  simp [writeData, Function.update_of_ne hq]

/-- `writeData` preserves `succPtr` at every address. -/
theorem succPtr_writeData (h : LinkedHeap α) (p : ℕ) (x : α) (q : ℕ) :
    (h.writeData p x).succPtr q = h.succPtr q := by
  by_cases hq : q = p
  · subst hq
    simp only [succPtr, writeData, Function.update_self]
    cases h.mem q <;> rfl
  · simp [succPtr, writeData_mem_ne h x hq]

/-- `writeData p x` sets `readData p = some x` when `p` is live. -/
theorem readData_writeData_self {h : LinkedHeap α} {p : ℕ} (hp : h.Live p) (x : α) :
    (h.writeData p x).readData p = some x := by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hp
  simp [readData, writeData_mem_self_of_eq hn]

/-- `writeData p x` preserves `readData` at every address `q ≠ p`. -/
theorem readData_writeData_ne (h : LinkedHeap α) {p q : ℕ} (x : α) (hq : q ≠ p) :
    (h.writeData p x).readData q = h.readData q := by
  simp [readData, writeData_mem_ne h x hq]

/-- `writeData` preserves liveness at every address. -/
theorem live_writeData_iff (h : LinkedHeap α) (p : ℕ) (x : α) (q : ℕ) :
    (h.writeData p x).Live q ↔ h.Live q := by
  by_cases hq : q = p
  · subst hq
    simp only [Live, writeData, Function.update_self]
    cases h.mem q <;> simp
  · simp [Live, writeData_mem_ne h x hq]

/-- `writeData` preserves heap well-formedness. -/
theorem wellFormed_writeData {h : LinkedHeap α} (hwf : h.WellFormed) (p : ℕ) (x : α) :
    (h.writeData p x).WellFormed := by
  intro q hq
  by_cases heq : q = p
  · subst heq
    simp [writeData, hwf q hq]
  · rw [writeData_mem_ne h x heq]; exact hwf q hq

/-- `writeNext` preserves `nextFresh`. -/
@[simp] theorem writeNext_nextFresh (h : LinkedHeap α) (p : ℕ) (nxt : Option ℕ) :
    (h.writeNext p nxt).nextFresh = h.nextFresh := by
  simp [writeNext]

/-- Writing `nxt` to a live node `p` updates its `next` field to `nxt` and preserves `data`. -/
theorem writeNext_mem_self_of_eq {h : LinkedHeap α} {p : ℕ} {n : LNode α}
    (hp : h.mem p = some n) (nxt : Option ℕ) :
    (h.writeNext p nxt).mem p = some { n with next := nxt } := by
  simp [writeNext, hp]

/-- `writeNext p nxt` leaves every address `q ≠ p` unchanged. -/
theorem writeNext_mem_ne (h : LinkedHeap α) {p q : ℕ} (nxt : Option ℕ) (hq : q ≠ p) :
    (h.writeNext p nxt).mem q = h.mem q := by
  simp [writeNext, Function.update_of_ne hq]

/-- `writeNext` preserves liveness at every address. -/
theorem live_writeNext_iff (h : LinkedHeap α) (p : ℕ) (nxt : Option ℕ) (q : ℕ) :
    (h.writeNext p nxt).Live q ↔ h.Live q := by
  by_cases hq : q = p
  · subst hq
    simp only [Live, writeNext, Function.update_self]
    cases h.mem q <;> simp
  · simp [Live, writeNext_mem_ne h nxt hq]

/-- `writeNext p nxt` sets `succPtr p = nxt` when `p` is live. -/
theorem succPtr_writeNext_self {h : LinkedHeap α} {p : ℕ} (hp : h.Live p) (nxt : Option ℕ) :
    (h.writeNext p nxt).succPtr p = nxt := by
  obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hp
  simp [succPtr, writeNext_mem_self_of_eq hn]

/-- `writeNext p nxt` preserves `succPtr` at every address `q ≠ p`. -/
theorem succPtr_writeNext_ne (h : LinkedHeap α) {p q : ℕ} (nxt : Option ℕ) (hq : q ≠ p) :
    (h.writeNext p nxt).succPtr q = h.succPtr q := by
  simp [succPtr, writeNext_mem_ne h nxt hq]

/-- `writeNext` preserves `readData` at every address. -/
theorem readData_writeNext (h : LinkedHeap α) (p : ℕ) (nxt : Option ℕ) (q : ℕ) :
    (h.writeNext p nxt).readData q = h.readData q := by
  by_cases hq : q = p
  · subst hq
    simp only [readData, writeNext, Function.update_self]
    cases h.mem q <;> rfl
  · simp [readData, writeNext_mem_ne h nxt hq]

/-- `writeNext` preserves heap well-formedness. -/
theorem wellFormed_writeNext {h : LinkedHeap α} (hwf : h.WellFormed) (p : ℕ) (nxt : Option ℕ) :
    (h.writeNext p nxt).WellFormed := by
  intro q hq
  by_cases heq : q = p
  · subst heq
    simp [writeNext, hwf q hq]
  · rw [writeNext_mem_ne h nxt heq]; exact hwf q hq

/-- Any `Nodup` list of addresses all live in a well-formed heap has length at most `nextFresh`. -/
theorem length_le_nextFresh_of_nodup_live {h : LinkedHeap α} (hwf : h.WellFormed)
    {addrs : List ℕ} (hnodup : addrs.Nodup) (hlive : ∀ p ∈ addrs, h.Live p) :
    addrs.length ≤ h.nextFresh := by
  have hsub : addrs.toFinset ⊆ Finset.range h.nextFresh := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rw [Finset.mem_range]
    exact lt_nextFresh_of_live hwf (hlive p hp)
  calc
    addrs.length = addrs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range h.nextFresh).card := Finset.card_le_card hsub
    _ = h.nextFresh := Finset.card_range h.nextFresh

end LinkedHeap

/-- Directed successor chain from `left` to `right` following $\mathcal{S}$ (`LinkedHeap.succPtr`),
visiting precisely the live nodes in `addrs` before reaching `right`. -/
inductive IsChain {α : Type u} (h : LinkedHeap α) : ℕ → ℕ → List ℕ → Prop where
  | nil (p : ℕ) : IsChain h p p []
  | cons {p q right : ℕ} {rest : List ℕ} :
      h.Live p → h.succPtr p = some q → IsChain h q right rest → IsChain h p right (p :: rest)

/-- Every address appearing in an `IsChain` is live in `h`. -/
theorem IsChain.live_mem {α : Type u} {h : LinkedHeap α} {left right : ℕ} {addrs : List ℕ}
    (hc : IsChain h left right addrs) : ∀ p ∈ addrs, h.Live p := by
  induction hc with
  | nil _ => intro p hp; cases hp
  | cons hp _ _ ih =>
    intro r hr
    cases hr with
    | head => exact hp
    | tail _ hmem => exact ih r hmem

/-- Every address in an `IsChain` has a non-null (`isSome`) successor pointer. -/
theorem IsChain.succPtr_isSome_mem {α : Type u} {h : LinkedHeap α} {left right : ℕ}
    {addrs : List ℕ} (hc : IsChain h left right addrs) :
    ∀ p ∈ addrs, (h.succPtr p).isSome := by
  induction hc with
  | nil _ => intro p hp; cases hp
  | cons _ hsucc _ ih =>
    intro r hr
    cases hr with
    | head => simp [hsucc]
    | tail _ hmem => exact ih r hmem

/-- Frame lemma for `IsChain`: if two heaps agree on every address in `addrs`, they share the
same chain. -/
theorem IsChain.congr {α : Type u} {h₁ h₂ : LinkedHeap α} {left right : ℕ} {addrs : List ℕ}
    (hc : IsChain h₁ left right addrs) (heq : ∀ p ∈ addrs, h₂.mem p = h₁.mem p) :
    IsChain h₂ left right addrs := by
  induction hc with
  | nil p => exact .nil p
  | cons hp hsucc _ ih =>
    have hmem : h₂.mem _ = h₁.mem _ := heq _ (List.mem_cons_self ..)
    refine .cons ?_ ?_ (ih fun r hr ↦ heq r (List.mem_cons_of_mem _ hr))
    · rw [LinkedHeap.Live, hmem]; exact hp
    · rw [LinkedHeap.succPtr, hmem]; exact hsucc

/-- Appending a single step `right → newRight` to the end of an `IsChain`. -/
theorem IsChain.append_singleton {α : Type u} {h : LinkedHeap α} {left right newRight : ℕ}
    {addrs : List ℕ} (hc : IsChain h left right addrs) (hr : h.Live right)
    (hsucc : h.succPtr right = some newRight) :
    IsChain h left newRight (addrs ++ [right]) := by
  induction hc with
  | nil p =>
    simpa using IsChain.cons hr hsucc (.nil newRight)
  | cons hp hs _ ih =>
    exact .cons hp hs (ih hr hsucc)

/-- Half-open pointer interval $[\texttt{left}, \texttt{right})$ in a singly linked heap
(Section 4, `main.tex:147-150`): a simple (`Nodup`) live successor chain from `left` to the live
sentinel/blank node `right` with `right ∉ addrs`. -/
structure IsPointerInterval {α : Type u} (h : LinkedHeap α) (left right : ℕ)
    (addrs : List ℕ) : Prop where
  /-- Successor chain from `left` to `right`. -/
  chain : IsChain h left right addrs
  /-- All nodes in the half-open interval are distinct. -/
  nodup : addrs.Nodup
  /-- The sentinel/rear blank node `right` does not appear inside `[left, right)`. -/
  right_not_mem : right ∉ addrs
  /-- The sentinel/rear blank node `right` is live. -/
  right_live : h.Live right

/-- The empty half-open interval $[\texttt{right}, \texttt{right})$ (Equation (3),
`main.tex:198-201`). -/
theorem isPointerInterval_self {α : Type u} {h : LinkedHeap α} {right : ℕ}
    (hr : h.Live right) :
    IsPointerInterval h right right [] where
  chain := .nil right
  nodup := List.nodup_nil
  right_not_mem := List.not_mem_nil
  right_live := hr

/-- If `left = right`, the half-open interval `[left, right)` must be empty (`addrs = []`). -/
theorem IsPointerInterval.eq_nil_of_eq {α : Type u} {h : LinkedHeap α} {right : ℕ}
    {addrs : List ℕ} (hi : IsPointerInterval h right right addrs) :
    addrs = [] := by
  cases hch : hi.chain with
  | nil => rfl
  | cons _ _ _ =>
    exfalso
    exact hi.right_not_mem (List.mem_cons_self ..)

/-- Conversely, an empty half-open interval `[left, right)` has `left = right`. -/
theorem IsPointerInterval.eq_of_nil {α : Type u} {h : LinkedHeap α} {left right : ℕ}
    (hi : IsPointerInterval h left right []) :
    left = right := by
  cases hi.chain
  rfl

/-- Uniqueness of the address list of a half-open pointer interval `[left, right)`. -/
theorem isPointerInterval_unique {α : Type u} {h : LinkedHeap α} {left right : ℕ}
    {addrs₁ addrs₂ : List ℕ}
    (h₁ : IsPointerInterval h left right addrs₁)
    (h₂ : IsPointerInterval h left right addrs₂) :
    addrs₁ = addrs₂ := by
  rcases h₁ with ⟨hc₁, hnd₁, hnr₁, hrl⟩
  induction hc₁ generalizing addrs₂ with
  | nil p =>
    exact (h₂.eq_nil_of_eq).symm
  | cons hp hsucc hc₁' ih =>
    cases hch₂ : h₂.chain with
    | nil =>
      exfalso
      exact hnr₁ (List.mem_cons_self ..)
    | cons _ hsucc₂ hc₂' =>
      have hq : _ = _ := Option.some.inj (hsucc.symm.trans hsucc₂)
      subst hq
      have hnd₁' := (List.nodup_cons.mp hnd₁).2
      have hnr₁' : _ ∉ _ := fun hm ↦ hnr₁ (List.mem_cons_of_mem _ hm)
      have hnd₂' := (List.nodup_cons.mp h₂.nodup).2
      have hnr₂' : _ ∉ _ := fun hm ↦ h₂.right_not_mem (List.mem_cons_of_mem _ hm)
      congr 1
      exact ih ⟨hc₂', hnd₂', hnr₂', h₂.right_live⟩ hnd₁' hnr₁' hrl

/-- Frame lemma for `IsPointerInterval`: agreeing on `addrs ∪ {right}` preserves the interval. -/
theorem IsPointerInterval.congr {α : Type u} {h₁ h₂ : LinkedHeap α} {left right : ℕ}
    {addrs : List ℕ} (hi : IsPointerInterval h₁ left right addrs)
    (heq : ∀ p, p ∈ addrs ∨ p = right → h₂.mem p = h₁.mem p) :
    IsPointerInterval h₂ left right addrs where
  chain := hi.chain.congr (fun p hp ↦ heq p (.inl hp))
  nodup := hi.nodup
  right_not_mem := hi.right_not_mem
  right_live := by
    rw [LinkedHeap.Live, heq right (.inr rfl)]
    exact hi.right_live

/-- Extending a half-open interval `[left, right)` by one link `right → newRight` when `newRight`
is live and outside `addrs ∪ {right}`. -/
theorem IsPointerInterval.append_singleton {α : Type u} {h : LinkedHeap α}
    {left right newRight : ℕ} {addrs : List ℕ}
    (hi : IsPointerInterval h left right addrs)
    (hsucc : h.succPtr right = some newRight)
    (hnew_live : h.Live newRight)
    (hnew_not_mem : newRight ∉ addrs)
    (hnew_ne : newRight ≠ right) :
    IsPointerInterval h left newRight (addrs ++ [right]) where
  chain := hi.chain.append_singleton hi.right_live hsucc
  nodup := by
    rw [List.nodup_append']
    refine ⟨hi.nodup, List.nodup_singleton right, ?_⟩
    intro p hp hpr
    rw [List.mem_singleton] at hpr
    subst hpr
    exact hi.right_not_mem hp
  right_not_mem := by
    rw [List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · exact hnew_not_mem hm
    · exact hnew_ne heq
  right_live := hnew_live

/-- Prepending a live node `p` with `succPtr p = some left` to a half-open interval
`[left, right)`. -/
theorem IsPointerInterval.cons_node {α : Type u} {h : LinkedHeap α}
    {p left right : ℕ} {addrs : List ℕ}
    (hi : IsPointerInterval h left right addrs)
    (hp_live : h.Live p) (hsucc : h.succPtr p = some left)
    (hp_not_mem : p ∉ addrs) (hp_ne : p ≠ right) :
    IsPointerInterval h p right (p :: addrs) where
  chain := .cons hp_live hsucc hi.chain
  nodup := List.nodup_cons.mpr ⟨hp_not_mem, hi.nodup⟩
  right_not_mem := by
    rw [List.mem_cons]
    rintro (heq | hm)
    · exact hp_ne heq.symm
    · exact hi.right_not_mem hm
  right_live := hi.right_live

/-- Element-list correspondence: every address in `addrs` stores the corresponding initialized
element of `xs`. -/
def HasElements {α : Type u} (h : LinkedHeap α) (addrs : List ℕ) (xs : List α) : Prop :=
  List.Forall₂ (fun p x ↦ h.readData p = some x) addrs xs

/-- Empty address list corresponds to the empty element list. -/
theorem hasElements_nil {α : Type u} (h : LinkedHeap α) :
    HasElements h [] [] :=
  .nil

/-- Prepending a node/element pair to `HasElements`. -/
theorem HasElements.cons {α : Type u} {h : LinkedHeap α} {p : ℕ} {x : α}
    {addrs : List ℕ} {xs : List α} (hp : h.readData p = some x) (he : HasElements h addrs xs) :
    HasElements h (p :: addrs) (x :: xs) :=
  List.Forall₂.cons hp he

/-- Left-empty characterization of `HasElements`. -/
theorem hasElements_nil_left_iff {α : Type u} {h : LinkedHeap α} {xs : List α} :
    HasElements h [] xs ↔ xs = [] :=
  List.forall₂_nil_left_iff

/-- Right-empty characterization of `HasElements`. -/
theorem hasElements_nil_right_iff {α : Type u} {h : LinkedHeap α} {addrs : List ℕ} :
    HasElements h addrs [] ↔ addrs = [] :=
  List.forall₂_nil_right_iff

/-- Cons characterization of `HasElements`. -/
theorem hasElements_cons_iff {α : Type u} {h : LinkedHeap α} {p : ℕ} {x : α}
    {addrs : List ℕ} {xs : List α} :
    HasElements h (p :: addrs) (x :: xs) ↔ h.readData p = some x ∧ HasElements h addrs xs :=
  List.forall₂_cons

/-- Left-cons characterization of `HasElements`. -/
theorem hasElements_cons_left_iff {α : Type u} {h : LinkedHeap α} {p : ℕ}
    {addrs : List ℕ} {xs : List α} :
    HasElements h (p :: addrs) xs ↔
      ∃ x rest, h.readData p = some x ∧ HasElements h addrs rest ∧ xs = x :: rest :=
  List.forall₂_cons_left_iff

/-- Right-cons characterization of `HasElements`. -/
theorem hasElements_cons_right_iff {α : Type u} {h : LinkedHeap α} {x : α}
    {addrs : List ℕ} {xs : List α} :
    HasElements h addrs (x :: xs) ↔
      ∃ p rest, h.readData p = some x ∧ HasElements h rest xs ∧ addrs = p :: rest :=
  List.forall₂_cons_right_iff

/-- Monotonicity of `HasElements` under preservation of `readData`. -/
theorem HasElements.imp {α : Type u} {h₁ h₂ : LinkedHeap α} {addrs : List ℕ} {xs : List α}
    (he : HasElements h₁ addrs xs)
    (himp : ∀ p x, h₁.readData p = some x → h₂.readData p = some x) :
    HasElements h₂ addrs xs :=
  List.Forall₂.imp himp he

/-- `HasElements` is uniquely determined by `h` and `addrs`. -/
theorem hasElements_unique {α : Type u} {h : LinkedHeap α} {addrs : List ℕ}
    {xs₁ xs₂ : List α} (h₁ : HasElements h addrs xs₁) (h₂ : HasElements h addrs xs₂) :
    xs₁ = xs₂ := by
  induction h₁ generalizing xs₂ with
  | nil =>
    cases h₂; rfl
  | cons hd _ ih =>
    cases h₂ with
    | cons hd₂ tl₂ =>
      have hx : _ = _ := Option.some.inj (hd.symm.trans hd₂)
      subst hx
      congr 1
      exact ih tl₂

/-- Frame lemma for `HasElements`. -/
theorem HasElements.congr {α : Type u} {h₁ h₂ : LinkedHeap α} {addrs : List ℕ} {xs : List α}
    (he : HasElements h₁ addrs xs) (heq : ∀ p ∈ addrs, h₂.mem p = h₁.mem p) :
    HasElements h₂ addrs xs := by
  induction he with
  | nil => exact .nil
  | cons hd _ ih =>
    refine .cons ?_ (ih fun p hp ↦ heq p (List.mem_cons_of_mem _ hp))
    rw [LinkedHeap.readData, heq _ (List.mem_cons_self ..)]
    exact hd

/-- Appending a single element at `p` to `HasElements`. -/
theorem HasElements.append_singleton {α : Type u} {h : LinkedHeap α} {addrs : List ℕ}
    {xs : List α} {p : ℕ} {x : α} (he : HasElements h addrs xs)
    (hp : h.readData p = some x) :
    HasElements h (addrs ++ [p]) (xs ++ [x]) := by
  induction he with
  | nil => exact .cons hp .nil
  | cons hd _ ih => exact .cons hd ih

/-- `HasElements` preserves length: `addrs.length = xs.length`. -/
theorem HasElements.length_eq {α : Type u} {h : LinkedHeap α} {addrs : List ℕ} {xs : List α}
    (he : HasElements h addrs xs) : addrs.length = xs.length :=
  List.Forall₂.length_eq he

/-- A half-open pointer interval $[\texttt{left}, \texttt{right})$ carrying the sequence `xs`
in its active nodes `addrs` while leaving the rear blank node `right` unconstrained
(Section 4, `main.tex:147-161`). -/
structure IsDataInterval {α : Type u} (h : LinkedHeap α) (left right : ℕ)
    (addrs : List ℕ) (xs : List α) : Prop where
  /-- Underlying half-open pointer interval `[left, right)`. -/
  interval : IsPointerInterval h left right addrs
  /-- Each active node in `addrs` stores the corresponding element of `xs`. -/
  elems : HasElements h addrs xs

/-- Uniqueness of both address list and element sequence for a half-open data interval. -/
theorem isDataInterval_unique {α : Type u} {h : LinkedHeap α} {left right : ℕ}
    {addrs₁ addrs₂ : List ℕ} {xs₁ xs₂ : List α}
    (h₁ : IsDataInterval h left right addrs₁ xs₁)
    (h₂ : IsDataInterval h left right addrs₂ xs₂) :
    addrs₁ = addrs₂ ∧ xs₁ = xs₂ := by
  have haddr := isPointerInterval_unique h₁.interval h₂.interval
  subst haddr
  exact ⟨rfl, hasElements_unique h₁.elems h₂.elems⟩

/-- Frame lemma for `IsDataInterval`: agreeing on `addrs ∪ {right}` preserves `IsDataInterval`. -/
theorem IsDataInterval.congr {α : Type u} {h₁ h₂ : LinkedHeap α} {left right : ℕ}
    {addrs : List ℕ} {xs : List α} (hi : IsDataInterval h₁ left right addrs xs)
    (heq : ∀ p, p ∈ addrs ∨ p = right → h₂.mem p = h₁.mem p) :
    IsDataInterval h₂ left right addrs xs where
  interval := hi.interval.congr heq
  elems := hi.elems.congr (fun p hp ↦ heq p (.inl hp))

/-- Emptiness characterization for `IsDataInterval`: `left = right` iff `xs = []`. -/
theorem IsDataInterval.eq_iff_nil {α : Type u} {h : LinkedHeap α} {left right : ℕ}
    {addrs : List ℕ} {xs : List α} (hi : IsDataInterval h left right addrs xs) :
    left = right ↔ xs = [] := by
  constructor
  · intro heq
    subst heq
    have hnil := hi.interval.eq_nil_of_eq
    subst hnil
    cases hi.elems
    rfl
  · intro hxs
    subst hxs
    cases hi.elems
    exact hi.interval.eq_of_nil

/-- Dequeue-shift law on a non-empty half-open data interval (Section 4–5):
if `IsDataInterval h left right (p :: rest) (x :: xs)`, then `p = left`, `left ≠ right`,
`h.readData left = some x`, `h.succPtr left = some q`, and after freeing `left` the remaining
interval `[q, right)` holds `rest` and `xs` with `right` untouched. -/
theorem isDataInterval_dequeue_step {α : Type u} {h : LinkedHeap α} {left right p : ℕ}
    {rest : List ℕ} {x : α} {xs : List α}
    (hi : IsDataInterval h left right (p :: rest) (x :: xs)) :
    p = left ∧ left ≠ right ∧ h.readData left = some x ∧
      ∃ q, h.succPtr left = some q ∧
        IsDataInterval (h.free left) q right rest xs := by
  rcases hi with ⟨⟨hch, hnd, hnr, hrl⟩, helems⟩
  cases hch with
  | cons _ hsucc hch' =>
    cases helems with
    | cons hdata helems' =>
      have hne_right : left ≠ right := fun heq ↦ hnr (heq ▸ List.mem_cons_self ..)
      have hnot_rest : left ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hnr' : right ∉ rest := fun hm ↦ hnr (List.mem_cons_of_mem _ hm)
      refine ⟨rfl, hne_right, hdata, _, hsucc, ?_⟩
      have hbase : IsDataInterval h _ right rest xs :=
        ⟨⟨hch', hnd', hnr', hrl⟩, helems'⟩
      refine hbase.congr ?_
      intro r hr
      have hne : r ≠ left := by
        rcases hr with hr | rfl
        · exact fun heq ↦ hnot_rest (heq ▸ hr)
        · exact hne_right.symm
      exact LinkedHeap.free_mem_ne h hne

/-- Enqueue-extend law on a half-open data interval (Section 4–5):
writing `item` into `right->data`, allocating a brand-new rear blank node `p_new` with arbitrary
initial contents `initNode`, and setting `right->next = some p_new` extends `[left, right)`
storing `xs` to `[left, p_new)` storing `xs ++ [item]` with `addrs ++ [right]`. -/
theorem isDataInterval_enqueue_extend {α : Type u} {h : LinkedHeap α}
    (hwf : h.WellFormed) {left right : ℕ} {addrs : List ℕ} {xs : List α}
    (hi : IsDataInterval h left right addrs xs) (item : α) (initNode : LNode α) :
    let h₁ := h.writeData right item
    let res := h₁.alloc initNode
    let h₂ := res.1
    let pNew := res.2
    let h₃ := h₂.writeNext right (some pNew)
    pNew = h.nextFresh ∧
      pNew ∉ addrs ∧
      pNew ≠ right ∧
      h₃.WellFormed ∧
      IsDataInterval h₃ left pNew (addrs ++ [right]) (xs ++ [item]) := by
  intro h₁ res h₂ pNew h₃
  have hwf₁ : h₁.WellFormed := LinkedHeap.wellFormed_writeData hwf right item
  have hwf₂ : h₂.WellFormed := LinkedHeap.wellFormed_alloc hwf₁ initNode
  have hwf₃ : h₃.WellFormed := LinkedHeap.wellFormed_writeNext hwf₂ right (some pNew)
  have hpNew_eq : pNew = h.nextFresh := by
    simp [pNew, res, h₁]
  have hnot_mem : pNew ∉ addrs := by
    intro hm
    have hlive : h.Live pNew := hi.interval.chain.live_mem pNew hm
    rw [hpNew_eq] at hlive
    exact LinkedHeap.not_live_nextFresh hwf hlive
  have hne_right : pNew ≠ right := by
    intro heq
    rw [hpNew_eq] at heq
    exact LinkedHeap.not_live_nextFresh hwf (heq ▸ hi.interval.right_live)
  have hr_live₁ : h₁.Live right :=
    (LinkedHeap.live_writeData_iff h right item right).mpr hi.interval.right_live
  have hr_live₂ : h₂.Live right := by
    rw [LinkedHeap.Live, LinkedHeap.alloc_mem_ne h₁ initNode
      (by rw [LinkedHeap.writeData_nextFresh]; exact fun heq ↦ hne_right (hpNew_eq.trans heq.symm))]
    exact hr_live₁
  have hpNew_live₂ : h₂.Live pNew := by
    simp [LinkedHeap.Live, h₂, res, pNew]
  have hpNew_live₃ : h₃.Live pNew :=
    (LinkedHeap.live_writeNext_iff h₂ right (some pNew) pNew).mpr hpNew_live₂
  have hchain₃ : IsChain h₃ left right addrs := by
    refine hi.interval.chain.congr ?_
    intro q hq
    have hqr : q ≠ right := fun heq ↦ hi.interval.right_not_mem (heq ▸ hq)
    have hqp : q ≠ h₁.nextFresh := by
      rw [LinkedHeap.writeData_nextFresh]
      exact fun heq ↦ hnot_mem (hpNew_eq.symm ▸ heq ▸ hq)
    rw [LinkedHeap.writeNext_mem_ne h₂ (some pNew) hqr]
    rw [LinkedHeap.alloc_mem_ne h₁ initNode hqp]
    exact LinkedHeap.writeData_mem_ne h item hqr
  have hint_old : IsPointerInterval h₃ left right addrs :=
    ⟨hchain₃, hi.interval.nodup, hi.interval.right_not_mem,
      (LinkedHeap.live_writeNext_iff h₂ right (some pNew) right).mpr hr_live₂⟩
  have hsucc₃ : h₃.succPtr right = some pNew :=
    LinkedHeap.succPtr_writeNext_self hr_live₂ (some pNew)
  have hint_new : IsPointerInterval h₃ left pNew (addrs ++ [right]) :=
    hint_old.append_singleton hsucc₃ hpNew_live₃ hnot_mem hne_right
  have helems_old : HasElements h₃ addrs xs := by
    refine hi.elems.congr ?_
    intro q hq
    have hqr : q ≠ right := fun heq ↦ hi.interval.right_not_mem (heq ▸ hq)
    have hqp : q ≠ h₁.nextFresh := by
      rw [LinkedHeap.writeData_nextFresh]
      exact fun heq ↦ hnot_mem (hpNew_eq.symm ▸ heq ▸ hq)
    rw [LinkedHeap.writeNext_mem_ne h₂ (some pNew) hqr]
    rw [LinkedHeap.alloc_mem_ne h₁ initNode hqp]
    exact LinkedHeap.writeData_mem_ne h item hqr
  have hdata_right : h₃.readData right = some item := by
    rw [LinkedHeap.readData_writeNext h₂ right (some pNew) right]
    rw [LinkedHeap.readData_alloc_ne h₁ initNode
      (by rw [LinkedHeap.writeData_nextFresh]; exact fun heq ↦ hne_right (hpNew_eq.trans heq.symm))]
    exact LinkedHeap.readData_writeData_self hi.interval.right_live item
  exact ⟨hpNew_eq, hnot_mem, hne_right, hwf₃,
    ⟨hint_new, helems_old.append_singleton hdata_right⟩⟩

/-- Fuel-bounded computable extraction of the element sequence in `[left, right)`. -/
def readIntervalAux {α : Type u} (h : LinkedHeap α) (right : ℕ) : ℕ → ℕ → List α
  | 0, _ => []
  | fuel + 1, cur =>
    if cur = right then []
    else
      match h.mem cur with
      | none => []
      | some node =>
        match node.data, node.next with
        | some x, some nxt => x :: readIntervalAux h right fuel nxt
        | _, _ => []

/-- Computable extraction of the sequence stored in the half-open interval `[left, right)`. -/
def readInterval {α : Type u} (h : LinkedHeap α) (left right : ℕ) : List α :=
  readIntervalAux h right h.nextFresh left

private theorem readIntervalAux_eq_of_isDataInterval {α : Type u} {h : LinkedHeap α}
    {left right : ℕ} {addrs : List ℕ} {xs : List α}
    (hi : IsDataInterval h left right addrs xs) :
    ∀ {fuel : ℕ}, addrs.length + 1 ≤ fuel → readIntervalAux h right fuel left = xs := by
  rcases hi with ⟨⟨hch, hnd, hnr, hrl⟩, helems⟩
  induction hch generalizing xs with
  | nil p =>
    cases helems
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f => simp [readIntervalAux]
  | @cons p q r rest hp hsucc hch' ih =>
    cases helems with
    | cons hdata helems' =>
      rename_i x xs'
      intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ f =>
        have hne : p ≠ r := fun heq ↦ hnr (heq ▸ List.mem_cons_self ..)
        obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hp
        have hnd' := (List.nodup_cons.mp hnd).2
        have hnr' : r ∉ rest := fun hm ↦ hnr (List.mem_cons_of_mem _ hm)
        have hd : n.data = some x := by simpa [LinkedHeap.readData, hn] using hdata
        have hnx : n.next = some q := by simpa [LinkedHeap.succPtr, hn] using hsucc
        simp only [readIntervalAux, hne, ↓reduceIte, hn, hd, hnx]
        congr 1
        exact ih helems' hnd' hnr' hrl (by simp at hfuel; omega)

/-- For any well-formed heap and half-open data interval `[left, right)` storing `xs`,
`readInterval h left right = xs`. -/
theorem readInterval_eq_of_isDataInterval {α : Type u} {h : LinkedHeap α} (hwf : h.WellFormed)
    {left right : ℕ} {addrs : List ℕ} {xs : List α}
    (hi : IsDataInterval h left right addrs xs) :
    readInterval h left right = xs := by
  have hnodup : (right :: addrs).Nodup :=
    List.nodup_cons.mpr ⟨hi.interval.right_not_mem, hi.interval.nodup⟩
  have hlive : ∀ p ∈ right :: addrs, h.Live p := by
    intro p hp
    cases hp with
    | head => exact hi.interval.right_live
    | tail _ hm => exact hi.interval.chain.live_mem p hm
  have hlen : addrs.length + 1 ≤ h.nextFresh := by
    simpa using LinkedHeap.length_le_nextFresh_of_nodup_live hwf hnodup hlive
  exact readIntervalAux_eq_of_isDataInterval hi hlen

/-- Closed pointer interval $[\texttt{F}, \texttt{R}]$ ending at `NULL`
(Section 4, `main.tex:117-142`, Equations (1)–(2)): a non-empty simple chain of live nodes
starting at `F`, ending at `R`, with $\mathcal{S}(\texttt{R}) = \texttt{NULL}$. -/
def IsClosedInterval {α : Type u} (h : LinkedHeap α) (F R : ℕ) (addrs : List ℕ) : Prop :=
  ∃ init : List ℕ, addrs = init ++ [R] ∧ IsPointerInterval h F R init ∧ h.succPtr R = none

/-- Characterization of `IsClosedInterval` via its prefix half-open interval `[F, R)`. -/
theorem isClosedInterval_iff {α : Type u} {h : LinkedHeap α} {F R : ℕ} {addrs : List ℕ} :
    IsClosedInterval h F R addrs ↔
      ∃ init : List ℕ, addrs = init ++ [R] ∧ IsPointerInterval h F R init ∧ h.succPtr R = none :=
  Iff.rfl

/-- Constructor for `IsClosedInterval`. -/
theorem IsClosedInterval.mk {α : Type u} {h : LinkedHeap α} {F R : ℕ} {init : List ℕ}
    (hpre : IsPointerInterval h F R init) (hnull : h.succPtr R = none) :
    IsClosedInterval h F R (init ++ [R]) :=
  ⟨init, rfl, hpre, hnull⟩

/-- The rear pointer `R` of a closed interval `[F, R]` is always live. -/
theorem IsClosedInterval.rear_live {α : Type u} {h : LinkedHeap α} {F R : ℕ} {addrs : List ℕ}
    (hc : IsClosedInterval h F R addrs) : h.Live R := by
  rcases hc with ⟨_, _, hpre, _⟩
  exact hpre.right_live

/-- Every address in a closed pointer interval `[F, R]` is live in `h`. -/
theorem IsClosedInterval.live_mem {α : Type u} {h : LinkedHeap α} {F R : ℕ} {addrs : List ℕ}
    (hc : IsClosedInterval h F R addrs) : ∀ p ∈ addrs, h.Live p := by
  rcases hc with ⟨init, rfl, hpre, _⟩
  intro p hp
  rw [List.mem_append, List.mem_singleton] at hp
  rcases hp with hm | rfl
  · exact hpre.chain.live_mem p hm
  · exact hpre.right_live

/-- Every closed pointer interval `[F, R]` has distinct addresses (`addrs.Nodup`). -/
theorem IsClosedInterval.nodup {α : Type u} {h : LinkedHeap α} {F R : ℕ} {addrs : List ℕ}
    (hc : IsClosedInterval h F R addrs) : addrs.Nodup := by
  rcases hc with ⟨init, rfl, hpre, _⟩
  rw [List.nodup_append']
  refine ⟨hpre.nodup, List.nodup_singleton R, ?_⟩
  intro p hp hpr
  rw [List.mem_singleton] at hpr
  subst hpr
  exact hpre.right_not_mem hp

/-- Equation (1) (`main.tex:132-136`): a singleton closed interval `[e, e]` consists of a single
live node `e` with $\mathcal{S}(e) = \texttt{NULL}$. -/
theorem isClosedInterval_singleton_iff {α : Type u} {h : LinkedHeap α} {F R e : ℕ} :
    IsClosedInterval h F R [e] ↔ F = e ∧ R = e ∧ h.Live e ∧ h.succPtr e = none := by
  constructor
  · rintro ⟨init, hEq, hpre, hnull⟩
    have hinit : init = [] ∧ R = e := by
      cases init with
      | nil =>
        rw [List.nil_append] at hEq
        exact ⟨rfl, (List.cons.inj hEq).1.symm⟩
      | cons a l =>
        simp [List.cons_append] at hEq
    rcases hinit with ⟨rfl, rfl⟩
    have hfr : F = R := hpre.eq_of_nil
    exact ⟨hfr, rfl, hpre.right_live, hnull⟩
  · rintro ⟨rfl, rfl, hlive, hnull⟩
    exact ⟨[], rfl, isPointerInterval_self hlive, hnull⟩

/-- Equation (2) (`main.tex:137-142`): on a singleton closed interval `[e, e]`, advancing `F` to
$\mathcal{S}(e) = \texttt{NULL}$ and freeing `e` leaves `R = e` as a dangling (freed) pointer. -/
theorem closedInterval_singleton_dequeue_dangling {α : Type u} {h : LinkedHeap α} {e : ℕ}
    (hc : IsClosedInterval h e e [e]) :
    h.succPtr e = none ∧ ¬ (h.free e).Live e := by
  rcases hc with ⟨_, _, _, hnull⟩
  exact ⟨hnull, by simp [LinkedHeap.Live]⟩

/-! ### Abstract specifications aligned with `CslibFrontier.DataStructure` -/

/-- STL-preconditioned FIFO queue specification over `Cslib.DataStructure.Queue.QueueOp α`
(Section 2, `main.tex:62-64`): transitions agree with `Cslib.DataStructure.Queue.queue α`,
and `dequeue` is valid iff the queue is non-empty (`q ≠ []`). -/
abbrev stlQueueSpec (α : Type) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := List α) (Op := QueueOp α) (Result := fun
    | .enqueue _ => Unit
    | .dequeue => Option α)
    (fun s o ↦ match o with
      | .enqueue x => (s ++ [x], ())
      | .dequeue => (s.tail, s.head?))
    (fun s o ↦ match o with
      | .enqueue _ => True
      | .dequeue => s ≠ [])

/-- `stlQueueSpec α` has the exact same deterministic transition function as
`Cslib.DataStructure.Queue.queue α`. -/
theorem stlQueueSpec_stepFn_eq_cslib_queue (α : Type) (s : List α) (o : QueueOp α) :
    (stlQueueSpec α).stepFn s o = (Cslib.DataStructure.Queue.queue α).stepFn s o := by
  cases o <;> rfl

/-- Operations of an STL-preconditioned LIFO stack (`push` and `pop`, Section 6, `main.tex:272`). -/
inductive StlStackOp (α : Type u) where
  /-- Push `value` onto the top of the stack. -/
  | push (value : α)
  /-- Pop the top element of a non-empty stack. -/
  | pop
  deriving DecidableEq

/-- STL-preconditioned LIFO stack specification (`pop` valid iff non-empty). -/
abbrev stlStackSpec (α : Type) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := List α) (Op := StlStackOp α) (Result := fun
    | .push _ => Unit
    | .pop => Option α)
    (fun s o ↦ match o with
      | .push x => (x :: s, ())
      | .pop => (s.tail, s.head?))
    (fun s o ↦ match o with
      | .push _ => True
      | .pop => s ≠ [])

/-- Embedding of `StlStackOp α` into `Cslib.DataStructure.Queue.StackOp α`. -/
@[expose] def StlStackOp.toCslib {α : Type} : StlStackOp α → StackOp α
  | .push x => .push x
  | .pop => .pop

/-- On `push` and `pop`, `stlStackSpec α` agrees with `Cslib.DataStructure.Queue.stack α`. -/
theorem stlStackSpec_stepFn_eq_cslib_stack (α : Type) (s : List α) :
    (∀ x, (stlStackSpec α).stepFn s (.push x) =
      (Cslib.DataStructure.Queue.stack α).stepFn s (.push x)) ∧
    (stlStackSpec α).stepFn s .pop = (Cslib.DataStructure.Queue.stack α).stepFn s .pop :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- Operations of an output-restricted deque (Section 6, `main.tex:272`):
insertion at both ends (`pushFront` = stack `push`, `pushBack` = queue `enqueue`) and deletion at
the front (`popFront` = queue `dequeue` = stack `pop`). -/
inductive OutputRestrictedDequeOp (α : Type u) where
  /-- Insert at the front of the sequence (stack `push`). -/
  | pushFront (value : α)
  /-- Insert at the rear of the sequence (queue `enqueue`). -/
  | pushBack (value : α)
  /-- Remove from the front of a non-empty sequence (queue `dequeue` / stack `pop`). -/
  | popFront
  deriving DecidableEq

/-- STL-preconditioned output-restricted deque specification (`popFront` valid iff non-empty). -/
abbrev ordSpec (α : Type) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := List α) (Op := OutputRestrictedDequeOp α) (Result := fun
    | .pushFront _ => Unit
    | .pushBack _ => Unit
    | .popFront => Option α)
    (fun s o ↦ match o with
      | .pushFront x => (x :: s, ())
      | .pushBack x => (s ++ [x], ())
      | .popFront => (s.tail, s.head?))
    (fun s o ↦ match o with
      | .pushFront _ => True
      | .pushBack _ => True
      | .popFront => s ≠ [])

end Papers.arxiv_2105_08116
