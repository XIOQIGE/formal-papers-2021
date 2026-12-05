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
# Section 6: Circularly Linked Queue, Stack, and Output-Restricted Deque

Formalization of the single-pointer circularly linked structure
$[\texttt{right->next}, \texttt{right})$ from Xie Xie, *"A Neat Linked Queue with the Rear Blank
Node"* (`arXiv:2105.08116`, Section 6, `main.tex:216-273`, Figures `circular_queue` and
`empty_circular_queue`).

## Main definitions

- `CircularState`: heap together with a **single** pointer `right` to the sentinel/blank node.
- `CircularInv`: cyclic invariant representing the half-open interval `[right->next, right)` with
  exact live footprint `addrs ∪ {right}` (`right->next = right` iff empty).
- `circInit`, `circIsEmpty`, `circDequeue`, `circEnqueue`, `circPush`, `circPop`: branch-free
  operations matching Section 6 (`main.tex:251-272`).
- `circularOrdRefinement`, `circularQueueRefinement`, `circularStackRefinement`: exact
  `Cslib.DataStructure.Refinement` instances into `ordSpec`, `stlQueueSpec`, and `stlStackSpec`.

## Main results

- `circInit_inv`, `circEnqueue_inv`, `circDequeue_inv`, `circPush_inv`, `circPop_inv`:
  branch-free correctness and memory safety across empty, singleton, and general states.
- `circPop_eq_circDequeue` and `circHeaderFooterDuality`: formalization of Xie Xie's uniform
  stack/queue duality (`main.tex:272`) — `right` is a fixed header node for stack operations
  (`push`/`pop`) and a moving rear blank (footer) node for queue `enqueue`.
- `circularOrd_worstCase_steps`: `O(1)` worst-case step certificate via `Refinement.Amortized`.
- `circular_example_012`: concrete witness reproducing Figures `circular_queue` and
  `empty_circular_queue`, plus mixed stack/queue output-restricted deque operations.
-/

public section

namespace Papers.arxiv_2105_08116

open Cslib.DataStructure
open Cslib.DataStructure.Queue

universe u

/-- State of the circularly linked queue / stack / output-restricted deque (Section 6,
`main.tex:218-248`), maintained using only a **single** pointer `right`. -/
@[ext]
structure CircularState (α : Type u) where
  /-- Underlying pointer-addressed heap of `LNode α` cells. -/
  heap : LinkedHeap α
  /-- Single pointer `right` to the circular blank/sentinel node (`right->next` is `left`). -/
  right : ℕ

/-- Representation invariant of the circularly linked structure `[right->next, right)`
storing sequence `xs`: `right->next = some left`, `[left, right)` is a half-open data interval
storing `xs` on nodes `addrs`, and the live addresses are precisely `addrs ∪ {right}`.
When empty (`xs = []`), `right->next = some right` (Figure `empty_circular_queue`). -/
def CircularInv {α : Type u} (q : CircularState α) (xs : List α) : Prop :=
  q.heap.WellFormed ∧
    ∃ left addrs, q.heap.succPtr q.right = some left ∧
      IsDataInterval q.heap left q.right addrs xs ∧
      ∀ p, q.heap.Live p ↔ p ∈ addrs ∨ p = q.right

/-- Computable sequence abstraction of `[right->next, right)`. -/
def readCircularSeq {α : Type u} (q : CircularState α) : List α :=
  match q.heap.succPtr q.right with
  | none => []
  | some left => readInterval q.heap left q.right

/-- Initialize an empty circularly linked queue/stack (Figure `empty_circular_queue`,
`main.tex:233-248`): a single blank node `right` with `right->next = right`. -/
def circInit {α : Type u} (initData : Option α := none) : CircularState α :=
  let res := (LinkedHeap.empty : LinkedHeap α).alloc ⟨initData, none⟩
  let h' := res.1.writeNext res.2 (some res.2)
  { heap := h', right := res.2 }

/-- Emptiness test for the circular structure: `right->next == right`. -/
def circIsEmpty {α : Type u} (q : CircularState α) : Bool :=
  decide (q.heap.succPtr q.right = some q.right)

/-- Section 6 `dequeue` (`main.tex:251-257`), also serving as stack `pop` (`main.tex:272`):
1. `left = right->next;`
2. `right->next = left->next;`
3. `delete left;`
Branch-free for both singleton and multi-element states. -/
def circDequeue {α : Type u} (q : CircularState α) : CircularState α × Option α :=
  match q.heap.succPtr q.right with
  | none => (q, none)
  | some left =>
    let val := q.heap.readData left
    let h₁ := q.heap.writeNext q.right (q.heap.succPtr left)
    let h₂ := h₁.free left
    ({ heap := h₂, right := q.right }, val)

/-- Section 6 `enqueue` (`main.tex:261-269`, i.e., `pushBack`), branch-free even when empty:
1. `right->data = item;`
2. `p = new lnode<T>;` (uninitialized `data` `initData`)
3. `p->next = right->next;`
4. `right->next = p;`
5. `right = p;` -/
def circEnqueue {α : Type u} (q : CircularState α) (item : α)
    (initData : Option α := none) : CircularState α :=
  let h₁ := q.heap.writeData q.right item
  let res := h₁.alloc ⟨initData, none⟩
  let h₂ := res.1.writeNext res.2 (h₁.succPtr q.right)
  let h₃ := h₂.writeNext q.right (some res.2)
  { heap := h₃, right := res.2 }

/-- Section 6 stack `push` (`pushFront`, `main.tex:272`), inserting a new node immediately after
`right` while leaving `right` fixed as a header node:
1. `p = new lnode<T>;`
2. `p->data = item;`
3. `p->next = right->next;`
4. `right->next = p;` -/
def circPush {α : Type u} (q : CircularState α) (item : α) : CircularState α :=
  let res := q.heap.alloc ⟨some item, q.heap.succPtr q.right⟩
  let h' := res.1.writeNext q.right (some res.2)
  { heap := h', right := q.right }

/-- Section 6 stack `pop` (`main.tex:272`): identical to `circDequeue` (erases the node after
`right`). -/
def circPop {α : Type u} (q : CircularState α) : CircularState α × Option α :=
  circDequeue q

/-- Stack `pop` is definitionally identical to queue `dequeue` (`main.tex:272`). -/
theorem circPop_eq_circDequeue {α : Type u} (q : CircularState α) :
    circPop q = circDequeue q := by
  rfl

/-- `readCircularSeq` recovers the exact sequence `xs` under `CircularInv`. -/
theorem readCircularSeq_eq_of_inv {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) :
    readCircularSeq q = xs := by
  rcases hinv with ⟨hwf, left, _, hsucc, hi, _⟩
  unfold readCircularSeq
  rw [hsucc]
  exact readInterval_eq_of_isDataInterval hwf hi

/-- `circIsEmpty` decides emptiness (`right->next = some right ↔ xs = []`). -/
theorem circIsEmpty_iff {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) :
    circIsEmpty q = true ↔ xs = [] := by
  rcases hinv with ⟨_, left, _, hsucc, hi, _⟩
  simp only [circIsEmpty, hsucc, Option.some.injEq, decide_eq_true_eq]
  exact hi.eq_iff_nil

/-- The freshly initialized empty circular queue satisfies `CircularInv` for `[]`
(Figure `empty_circular_queue`, `main.tex:233-248`). -/
theorem circInit_inv {α : Type u} (initData : Option α := none) :
    CircularInv (circInit initData) ([] : List α) := by
  unfold circInit
  set res := (LinkedHeap.empty : LinkedHeap α).alloc ⟨initData, none⟩
  have hwf₁ : res.1.WellFormed := LinkedHeap.wellFormed_alloc LinkedHeap.wellFormed_empty _
  have hr₁ : res.1.Live res.2 := LinkedHeap.live_alloc_self _ _
  have hwf₂ : (res.1.writeNext res.2 (some res.2)).WellFormed :=
    LinkedHeap.wellFormed_writeNext hwf₁ _ _
  have hr₂ : (res.1.writeNext res.2 (some res.2)).Live res.2 :=
    (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hr₁
  refine ⟨hwf₂, res.2, [], LinkedHeap.succPtr_writeNext_self hr₁ (some res.2),
    ⟨isPointerInterval_self hr₂, hasElements_nil _⟩, ?_⟩
  intro p
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff]
  simp [res, LinkedHeap.not_live_empty]

/-- Correctness and memory safety of Section 6 `circEnqueue` (`pushBack`, `main.tex:261-269`),
uniformly handling both empty (`right->next = right`) and non-empty circular queues without any
branches, installing a brand-new rear blank node at `q.heap.nextFresh`. -/
theorem circEnqueue_inv {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) (item : α) (initData : Option α := none) :
    let q' := circEnqueue q item initData
    q'.right = q.heap.nextFresh ∧
      ¬ q.heap.Live q'.right ∧
      CircularInv q' (xs ++ [item]) := by
  rcases hinv with ⟨hwf, left, addrs, hRsucc, hi, hlive⟩
  unfold circEnqueue
  set h₁ := q.heap.writeData q.right item
  set res := h₁.alloc ⟨initData, none⟩
  set pNew := res.2
  set h₂ := res.1.writeNext pNew (h₁.succPtr q.right)
  set h₃ := h₂.writeNext q.right (some pNew)
  have hwf₁ : h₁.WellFormed := LinkedHeap.wellFormed_writeData hwf q.right item
  have hwf_res : res.1.WellFormed := LinkedHeap.wellFormed_alloc hwf₁ _
  have hwf₂ : h₂.WellFormed := LinkedHeap.wellFormed_writeNext hwf_res _ _
  have hwf₃ : h₃.WellFormed := LinkedHeap.wellFormed_writeNext hwf₂ _ _
  have hpNew_eq : pNew = q.heap.nextFresh := by
    simp [pNew, res, h₁]
  have hpNew_not_live : ¬ q.heap.Live pNew := hpNew_eq ▸ LinkedHeap.not_live_nextFresh hwf
  have hpNew_ne_R : pNew ≠ q.right := fun heq ↦ hpNew_not_live (heq ▸ hi.interval.right_live)
  have hpNew_not_addrs : pNew ∉ addrs :=
    fun hm ↦ hpNew_not_live (hi.interval.chain.live_mem pNew hm)
  have hRsucc₁ : h₁.succPtr q.right = some left := by
    rw [LinkedHeap.succPtr_writeData]; exact hRsucc
  have hR_live₁ : h₁.Live q.right :=
    (LinkedHeap.live_writeData_iff _ _ _ _).mpr hi.interval.right_live
  have hR_live_res : res.1.Live q.right :=
    (LinkedHeap.live_alloc_iff _ _ _).mpr (.inl hR_live₁)
  have hR_live₂ : h₂.Live q.right := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hR_live_res
  have hpNew_live_res : res.1.Live pNew := LinkedHeap.live_alloc_self _ _
  have hpNew_live₂ : h₂.Live pNew := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hpNew_live_res
  have hpNew_live₃ : h₃.Live pNew := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hpNew_live₂
  have hagree_addrs : ∀ u ∈ addrs, h₃.mem u = q.heap.mem u := by
    intro u hu
    have huR : u ≠ q.right := fun heq ↦ hi.interval.right_not_mem (heq ▸ hu)
    have huP : u ≠ pNew := fun heq ↦ hpNew_not_addrs (heq ▸ hu)
    rw [LinkedHeap.writeNext_mem_ne h₂ _ huR]
    rw [LinkedHeap.writeNext_mem_ne res.1 _ huP]
    have huFresh : u ≠ h₁.nextFresh := by
      rw [LinkedHeap.writeData_nextFresh]
      exact fun heq ↦ huP (heq.trans hpNew_eq.symm)
    rw [LinkedHeap.alloc_mem_ne h₁ _ huFresh]
    exact LinkedHeap.writeData_mem_ne q.heap item huR
  have hchain₃ : IsChain h₃ left q.right addrs := hi.interval.chain.congr hagree_addrs
  have hint_old₃ : IsPointerInterval h₃ left q.right addrs :=
    ⟨hchain₃, hi.interval.nodup, hi.interval.right_not_mem,
      (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hR_live₂⟩
  have hRsucc₃ : h₃.succPtr q.right = some pNew :=
    LinkedHeap.succPtr_writeNext_self hR_live₂ (some pNew)
  have hint_new₃ : IsPointerInterval h₃ left pNew (addrs ++ [q.right]) :=
    hint_old₃.append_singleton hRsucc₃ hpNew_live₃ hpNew_not_addrs hpNew_ne_R
  have helems_old₃ : HasElements h₃ addrs xs := hi.elems.congr hagree_addrs
  have hdata_R₃ : h₃.readData q.right = some item := by
    rw [LinkedHeap.readData_writeNext h₂, LinkedHeap.readData_writeNext res.1]
    have hrFresh : q.right ≠ h₁.nextFresh := by
      rw [LinkedHeap.writeData_nextFresh]
      exact fun heq ↦ hpNew_ne_R (hpNew_eq.trans heq.symm)
    rw [LinkedHeap.readData_alloc_ne h₁ _ hrFresh]
    exact LinkedHeap.readData_writeData_self hi.interval.right_live item
  have hpNew_succ₃ : h₃.succPtr pNew = some left := by
    rw [LinkedHeap.succPtr_writeNext_ne h₂ _ hpNew_ne_R]
    rw [LinkedHeap.succPtr_writeNext_self hpNew_live_res]
    exact hRsucc₁
  refine ⟨hpNew_eq, hpNew_not_live, hwf₃, left, addrs ++ [q.right], hpNew_succ₃,
    ⟨hint_new₃, helems_old₃.append_singleton hdata_R₃⟩, ?_⟩
  intro u
  dsimp only
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff,
    LinkedHeap.live_writeData_iff, LinkedHeap.writeData_nextFresh, hlive]
  rw [LinkedHeap.alloc_snd, LinkedHeap.writeData_nextFresh]
  simp only [List.mem_append, List.mem_singleton]

/-- Correctness and memory safety of Section 6 `circDequeue` (`popFront`, `main.tex:251-257`),
uniformly handling singleton (`right->next` becomes `right`) and multi-element queues without
branches, keeping `right` unchanged and freeing the old front node. -/
theorem circDequeue_inv {α : Type u} {q : CircularState α} {x : α} {xs : List α}
    (hinv : CircularInv q (x :: xs)) :
    let res := circDequeue q
    res.2 = some x ∧
      res.1.right = q.right ∧
      CircularInv res.1 xs := by
  rcases hinv with ⟨hwf, left, addrs, hRsucc, hi, hlive⟩
  obtain ⟨p, rest, _, _, rfl⟩ := hasElements_cons_right_iff.mp hi.elems
  obtain ⟨hp_eq, hne_R, hdata, nxt, hLsucc, hi_free⟩ := isDataInterval_dequeue_step hi
  subst hp_eq
  have hL_not_rest : p ∉ rest := (List.nodup_cons.mp hi.interval.nodup).1
  have hR_not_rest : q.right ∉ rest :=
    fun hm ↦ hi.interval.right_not_mem (List.mem_cons_of_mem _ hm)
  unfold circDequeue
  rw [hRsucc]
  set h₁ := q.heap.writeNext q.right (q.heap.succPtr p)
  set h₂ := h₁.free p
  have hwf₁ := LinkedHeap.wellFormed_writeNext hwf q.right (q.heap.succPtr p)
  have hwf₂ := LinkedHeap.wellFormed_free hwf₁ p
  have hRsucc₂ : h₂.succPtr q.right = some nxt := by
    rw [LinkedHeap.succPtr_free_ne h₁ hne_R.symm]
    rw [LinkedHeap.succPtr_writeNext_self hi.interval.right_live]
    exact hLsucc
  have hhi₂ : IsDataInterval h₂ nxt q.right rest xs := by
    have hagree_rest : ∀ u ∈ rest, h₂.mem u = (q.heap.free p).mem u := by
      intro u hu
      have huL : u ≠ p := fun heq ↦ hL_not_rest (heq ▸ hu)
      have huR : u ≠ q.right := fun heq ↦ hR_not_rest (heq ▸ hu)
      rw [LinkedHeap.free_mem_ne h₁ huL, LinkedHeap.free_mem_ne q.heap huL,
        LinkedHeap.writeNext_mem_ne q.heap _ huR]
    have hRlive₂ : h₂.Live q.right :=
      (LinkedHeap.live_free_iff h₁ p q.right).mpr
        ⟨(LinkedHeap.live_writeNext_iff q.heap q.right _ q.right).mpr hi.interval.right_live,
          hne_R.symm⟩
    exact ⟨⟨hi_free.interval.chain.congr hagree_rest, hi_free.interval.nodup,
      hi_free.interval.right_not_mem, hRlive₂⟩, hi_free.elems.congr hagree_rest⟩
  refine ⟨hdata, rfl, hwf₂, nxt, rest, hRsucc₂, hhi₂, ?_⟩
  intro u
  dsimp only
  rw [LinkedHeap.live_free_iff, LinkedHeap.live_writeNext_iff, hlive, List.mem_cons]
  constructor
  · rintro ⟨(rfl | hm) | rfl, hne⟩
    · exact False.elim (hne rfl)
    · exact .inl hm
    · exact .inr rfl
  · rintro (hm | rfl)
    · exact ⟨.inl (.inr hm), fun heq ↦ hL_not_rest (heq ▸ hm)⟩
    · exact ⟨.inr rfl, hne_R.symm⟩

/-- Correctness and memory safety of Section 6 stack `circPush` (`pushFront`, `main.tex:272`),
prepending `item` after the fixed header node `right` with zero branches across empty and
non-empty states. -/
theorem circPush_inv {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) (item : α) :
    let q' := circPush q item
    q'.right = q.right ∧ CircularInv q' (item :: xs) := by
  rcases hinv with ⟨hwf, left, addrs, hRsucc, hi, hlive⟩
  unfold circPush
  set res := q.heap.alloc ⟨some item, q.heap.succPtr q.right⟩
  set pNew := res.2
  set h' := res.1.writeNext q.right (some pNew)
  have hwf_res : res.1.WellFormed :=
    LinkedHeap.wellFormed_alloc hwf ⟨some item, q.heap.succPtr q.right⟩
  have hwf' : h'.WellFormed := LinkedHeap.wellFormed_writeNext hwf_res q.right (some pNew)
  have hpNew_eq : pNew = q.heap.nextFresh := LinkedHeap.alloc_snd _ _
  have hpNew_not_live : ¬ q.heap.Live pNew := hpNew_eq ▸ LinkedHeap.not_live_nextFresh hwf
  have hpNew_ne_R : pNew ≠ q.right := fun heq ↦ hpNew_not_live (heq ▸ hi.interval.right_live)
  have hpNew_not_addrs : pNew ∉ addrs :=
    fun hm ↦ hpNew_not_live (hi.interval.chain.live_mem pNew hm)
  have hR_live_res : res.1.Live q.right :=
    (LinkedHeap.live_alloc_iff q.heap ⟨some item, q.heap.succPtr q.right⟩ q.right).mpr
      (.inl hi.interval.right_live)
  have hR_live' : h'.Live q.right := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hR_live_res
  have hpNew_live' : h'.Live pNew :=
    (LinkedHeap.live_writeNext_iff _ _ _ _).mpr
      (LinkedHeap.live_alloc_self q.heap ⟨some item, q.heap.succPtr q.right⟩)
  have hagree_addrs : ∀ u ∈ addrs, h'.mem u = q.heap.mem u := by
    intro u hu
    have huR : u ≠ q.right := fun heq ↦ hi.interval.right_not_mem (heq ▸ hu)
    have huP : u ≠ q.heap.nextFresh := fun heq ↦ hpNew_not_addrs (hpNew_eq.symm ▸ heq ▸ hu)
    rw [LinkedHeap.writeNext_mem_ne res.1 _ huR, LinkedHeap.alloc_mem_ne q.heap _ huP]
  have hint_old' : IsPointerInterval h' left q.right addrs :=
    ⟨hi.interval.chain.congr hagree_addrs, hi.interval.nodup, hi.interval.right_not_mem, hR_live'⟩
  have hpNew_succ' : h'.succPtr pNew = some left := by
    rw [LinkedHeap.succPtr_writeNext_ne res.1 _ hpNew_ne_R, hpNew_eq,
      LinkedHeap.succPtr_alloc_self, hRsucc]
  have hint_new' : IsPointerInterval h' pNew q.right (pNew :: addrs) :=
    hint_old'.cons_node hpNew_live' hpNew_succ' hpNew_not_addrs hpNew_ne_R
  have hdata_pNew : h'.readData pNew = some item := by
    rw [LinkedHeap.readData_writeNext res.1, hpNew_eq, LinkedHeap.readData_alloc_self]
  have helems_new' : HasElements h' (pNew :: addrs) (item :: xs) :=
    HasElements.cons hdata_pNew (hi.elems.congr hagree_addrs)
  refine ⟨rfl, hwf', pNew, pNew :: addrs,
    LinkedHeap.succPtr_writeNext_self hR_live_res (some pNew),
    ⟨hint_new', helems_new'⟩, ?_⟩
  intro u
  dsimp only
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff, hlive, hpNew_eq, List.mem_cons]
  tauto

/-- Correctness of Section 6 stack `circPop` (`main.tex:272`), establishing LIFO behavior. -/
theorem circPop_inv {α : Type u} {q : CircularState α} {x : α} {xs : List α}
    (hinv : CircularInv q (x :: xs)) :
    (circPop q).2 = some x ∧ (circPop q).1.right = q.right ∧ CircularInv (circPop q).1 xs :=
  circDequeue_inv hinv

/-- Stack LIFO round-trip law: pushing `item` and immediately popping returns `some item` and
restores the exact stack sequence `xs` with `right` unchanged. -/
theorem circPop_circPush {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) (item : α) :
    let res := circPop (circPush q item)
    res.2 = some item ∧ res.1.right = q.right ∧ CircularInv res.1 xs := by
  obtain ⟨hr1, hpush⟩ := circPush_inv hinv item
  obtain ⟨hval, hr2, hpop⟩ := circPop_inv hpush
  exact ⟨hval, hr2.trans hr1, hpop⟩

/-- **Header-node vs. footer-node duality** (`main.tex:272`):
under stack operations (`circPush`, `circPop`), `right` remains fixed as a dummy header node
preceding the top element; under queue `circEnqueue`, `right` advances to a brand-new footer
(rear blank) node distinct from all previously live nodes; and `circPop = circDequeue`. -/
theorem circHeaderFooterDuality {α : Type u} {q : CircularState α} {xs : List α}
    (hinv : CircularInv q xs) (item : α) (initData : Option α := none) :
    (circPush q item).right = q.right ∧
      (circPop (circPush q item)).1.right = q.right ∧
      (circEnqueue q item initData).right ≠ q.right ∧
      ¬ q.heap.Live (circEnqueue q item initData).right ∧
      circPop q = circDequeue q := by
  obtain ⟨hr_push, hpush⟩ := circPush_inv hinv item
  obtain ⟨_, hr_pop, _⟩ := circPop_inv hpush
  obtain ⟨_, hnot_live, _⟩ := circEnqueue_inv hinv item initData
  have hR_live : q.heap.Live q.right := by
    rcases hinv with ⟨_, _, _, _, hi, _⟩
    exact hi.interval.right_live
  exact ⟨hr_push, hr_pop.trans hr_push, fun heq ↦ hnot_live (heq ▸ hR_live), hnot_live, rfl⟩

/-! ### `Cslib.DataStructure.Refinement` instances for Output-Restricted Deque, Queue, and Stack -/

/-- Lower transition specification for the Section 6 circular output-restricted deque. -/
abbrev circularOrdMachineSpec (α : Type) (initData : Option α := none) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := CircularState α) (Op := OutputRestrictedDequeOp α)
    (Result := fun
      | .pushFront _ => Unit
      | .pushBack _ => Unit
      | .popFront => Option α)
    (fun q o ↦ match o with
      | .pushFront x => (circPush q x, ())
      | .pushBack x => (circEnqueue q x initData, ())
      | .popFront => circDequeue q)

/-- Exact `Cslib.DataStructure.Refinement` showing that the single-pointer circularly linked list
implements an output-restricted deque (`ordSpec α`). -/
def circularOrdRefinement (α : Type) (initData : Option α := none) :
    Refinement (ordSpec α) (circularOrdMachineSpec α initData) :=
  Refinement.ofFn
    (methods := fun o ↦ .liftBind o fun a ↦ .pure a)
    (inv := fun q ↦ ∃ xs, CircularInv q xs)
    (abs := readCircularSeq)
    (valid := fun o _ _ ↦ by
      cases o <;> simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory])
    (correct := by
      intro q o ⟨xs, hinv⟩ hvalid
      have habs := readCircularSeq_eq_of_inv hinv
      cases o with
      | pushFront x =>
        have hinv' := (circPush_inv hinv x).2
        have habs' := readCircularSeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, x :: xs, hinv'⟩
      | pushBack x =>
        have hinv' := (circEnqueue_inv hinv x initData).2.2
        have habs' := readCircularSeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, xs ++ [x], hinv'⟩
      | popFront =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨hval, _, hinv'⟩ := circDequeue_inv hinv
          have habs' := readCircularSeq_eq_of_inv hinv'
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs', hval]
          exact ⟨rfl, ys, hinv'⟩)

/-- Exact worst-case step count per operation on the Section 6 circular output-restricted deque:
`4` steps for `pushFront`, `5` steps for `pushBack` (`enqueue`), and `3` steps for `popFront`
(`dequeue`/`pop`) (Section 6, `main.tex:251-272`). -/
@[expose] def circularOrdStepCost {α : Type} (_ : CircularState α) :
    OutputRestrictedDequeOp α → ℕ
  | .pushFront _ => 4
  | .pushBack _ => 5
  | .popFront => 3

/-- Zero-potential `Refinement.Amortized` worst-case `O(1)` step bound for the Section 6
output-restricted deque (`≤ 5` steps per operation). -/
theorem circularOrd_worstCase_steps (α : Type) (initData : Option α := none) :
    (circularOrdRefinement α initData).Amortized circularOrdStepCost
      (fun _ o ↦ match o with | .pushFront _ => 4 | .pushBack _ => 5 | .popFront => 3)
      (fun _ ↦ 0) := by
  refine Refinement.Amortized.ofFn ?_
  intro q o _ _
  cases o <;>
    simp [circularOrdRefinement, StateTransitionSpec.totalCost,
      StateTransitionSpec.clientHistory, circularOrdStepCost]

/-- Exact `Cslib.DataStructure.Refinement` showing that the Section 6 circular structure realizes
the STL FIFO queue specification `stlQueueSpec α` (reusing `Cslib.DataStructure.Queue.QueueOp`). -/
def circularQueueRefinement (α : Type) (initData : Option α := none) :
    Refinement (stlQueueSpec α) (circularOrdMachineSpec α initData) :=
  Refinement.ofFn
    (methods := fun
      | .enqueue x => .liftBind (.pushBack x) fun _ ↦ .pure ()
      | .dequeue => .liftBind .popFront fun v ↦ .pure v)
    (inv := fun q ↦ ∃ xs, CircularInv q xs)
    (abs := readCircularSeq)
    (valid := fun o _ _ ↦ by
      cases o <;> simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory])
    (correct := by
      intro q o ⟨xs, hinv⟩ hvalid
      have habs := readCircularSeq_eq_of_inv hinv
      cases o with
      | enqueue x =>
        have hinv' := (circEnqueue_inv hinv x initData).2.2
        have habs' := readCircularSeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, xs ++ [x], hinv'⟩
      | dequeue =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨hval, _, hinv'⟩ := circDequeue_inv hinv
          have habs' := readCircularSeq_eq_of_inv hinv'
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs', hval]
          exact ⟨rfl, ys, hinv'⟩)

/-- Exact `Cslib.DataStructure.Refinement` showing that the Section 6 circular structure realizes
the STL LIFO stack specification `stlStackSpec α`. -/
def circularStackRefinement (α : Type) (initData : Option α := none) :
    Refinement (stlStackSpec α) (circularOrdMachineSpec α initData) :=
  Refinement.ofFn
    (methods := fun
      | .push x => .liftBind (.pushFront x) fun _ ↦ .pure ()
      | .pop => .liftBind .popFront fun v ↦ .pure v)
    (inv := fun q ↦ ∃ xs, CircularInv q xs)
    (abs := readCircularSeq)
    (valid := fun o _ _ ↦ by
      cases o <;> simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory])
    (correct := by
      intro q o ⟨xs, hinv⟩ hvalid
      have habs := readCircularSeq_eq_of_inv hinv
      cases o with
      | push x =>
        have hinv' := (circPush_inv hinv x).2
        have habs' := readCircularSeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, x :: xs, hinv'⟩
      | pop =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨hval, _, hinv'⟩ := circDequeue_inv hinv
          have habs' := readCircularSeq_eq_of_inv hinv'
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs', hval]
          exact ⟨rfl, ys, hinv'⟩)

/-! ### Concrete Figures `circular_queue` and `empty_circular_queue` witnesses -/

/-- Concrete witness reproducing Figure `circular_queue` ($Q = (0, 1, 2)$), Figure
`empty_circular_queue` (`right->next = right`), and mixed output-restricted deque operations
(pushing `9` at the front and popping `9` back off). -/
theorem circular_example_012 :
    let q0 : CircularState ℕ := circInit
    let q1 := circEnqueue q0 0
    let q2 := circEnqueue q1 1
    let q3 := circEnqueue q2 2
    let qPush := circPush q3 9
    let pRes := circPop qPush
    let d1 := circDequeue q3
    let d2 := circDequeue d1.1
    let d3 := circDequeue d2.1
    CircularInv q0 [] ∧ circIsEmpty q0 = true ∧
      CircularInv q3 [0, 1, 2] ∧ readCircularSeq q3 = [0, 1, 2] ∧
      CircularInv qPush [9, 0, 1, 2] ∧ qPush.right = q3.right ∧
      pRes.2 = some 9 ∧ CircularInv pRes.1 [0, 1, 2] ∧
      d1.2 = some 0 ∧ d2.2 = some 1 ∧ d3.2 = some 2 ∧
      CircularInv d3.1 [] ∧ circIsEmpty d3.1 = true := by
  let q0 : CircularState ℕ := circInit
  let q1 := circEnqueue q0 0
  let q2 := circEnqueue q1 1
  let q3 := circEnqueue q2 2
  have h0 : CircularInv q0 [] := circInit_inv
  have h1 : CircularInv q1 [0] := (circEnqueue_inv h0 0).2.2
  have h2 : CircularInv q2 [0, 1] := (circEnqueue_inv h1 1).2.2
  have h3 : CircularInv q3 [0, 1, 2] := (circEnqueue_inv h2 2).2.2
  obtain ⟨hrp, hpush⟩ := circPush_inv h3 9
  obtain ⟨hpval, _, hpop⟩ := circPop_inv hpush
  obtain ⟨hv1, _, hd1⟩ := circDequeue_inv h3
  obtain ⟨hv2, _, hd2⟩ := circDequeue_inv hd1
  obtain ⟨hv3, _, hd3⟩ := circDequeue_inv hd2
  exact ⟨h0, (circIsEmpty_iff h0).mpr rfl, h3, readCircularSeq_eq_of_inv h3,
    hpush, hrp, hpval, hpop, hv1, hv2, hv3, hd3, (circIsEmpty_iff hd3).mpr rfl⟩

end Papers.arxiv_2105_08116
