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
# Section 7: Lazy Circularly Linked Queue

Formalization of the lazy circularly linked queue from Xie Xie,
*"A Neat Linked Queue with the Rear Blank Node"* (`arXiv:2105.08116`, Section 7, `main.tex:274-346`,
Figures `lazy_circular_queue`, `full_lazy_circular_queue`, and `empty_lazy_circular_queue`).

## Main definitions

- `LazyCircularState`: heap with `left` and `right` pointers on a circular ring of `cap + 1` nodes.
- `LazyCircularInv`: ring invariant partitioning the `cap + 1` live nodes into the active queue
  interval `[left, right)`, the rear blank node `right`, and the vacant reusable pool
  `[right->next, left)` of length `cap - xs.length`.
- `lazyInit`, `lazyIsEmpty`, `lazyIsFull`, `lazyDequeue`, `lazyEnqueue`: exact operational models
  of Section 7 (`main.tex:307-328`).
- `peakQueueLen`, `ValidQueueTrace`, `runLazyTrace`: trace execution and peak-occupancy tracking.
- `lazyCircularQueueRefinement`, `lazyCircularQueue_worstCase_steps`:
  `Cslib.DataStructure.Refinement` and zero-potential worst-case step-count bound.

## Main results

- `lazyCircular_length_le_cap`, `lazyIsEmpty_iff`, `lazyIsFull_iff`: size-capacity bound
  `xs.length ≤ cap`, emptiness (`left = right`), and fullness (`right->next = left`).
- `lazyDequeue_inv`: 1-assignment dequeue (`left = left->next`) with **zero heap writes, zero
  frees, and unchanged capacity**.
- `lazyEnqueue_inv_not_full` and `lazyEnqueue_inv_full`: when `xs.length < cap`, `enqueue` reuses
  a vacant ring node with **zero allocations** and unchanged capacity; when `xs.length = cap`, it
  allocates 1 node and increments capacity by 1.
- `lazyCircular_trace_capacity_eq_peak` and `lazyCircular_steady_state_zero_alloc`:
  proves capacity equals `max cap₀ (peakQueueLen xs₀ ops)` and that when `peakQueueLen xs ops ≤ cap`
  the entire trace executes with **zero allocations**, **zero frees**, 1-assignment dequeues, and
  2-assignment enqueues (`main.tex:345`).
- `lazyCircular_figures_walkthrough`: concrete witness reproducing Figures `circular_queue` →
  `lazy_circular_queue` ($Q' = (1, 2)$, cap 3) → `full_lazy_circular_queue` ($Q'' = (1, 2, 3)$,
  cap 3, `right->next = left`) → `empty_lazy_circular_queue` ($Q = ()$, cap 3, `left = right`).
-/

public section

namespace Papers.arxiv_2105_08116

open Cslib.DataStructure
open Cslib.DataStructure.Queue

universe u

/-- State of the Section 7 lazy circularly linked queue (`main.tex:274-346`), maintaining both
`left` and `right` on a circular singly linked ring of `cap + 1` nodes. -/
@[ext]
structure LazyCircularState (α : Type u) where
  /-- Underlying pointer-addressed heap of `LNode α` cells. -/
  heap : LinkedHeap α
  /-- Front pointer `left` (equals `right` iff queue is empty). -/
  left : ℕ
  /-- Rear blank pointer `right` (`right->next = left` iff queue is at capacity). -/
  right : ℕ

/-- Representation invariant of the lazy circularly linked queue storing sequence `xs` with
capacity `cap` (total ring size `cap + 1` nodes):
- active elements occupy the half-open interval `[left, right)` on `active`;
- `right` is the rear blank node (`right->next = some rightNext`);
- vacant reusable nodes occupy the half-open interval `[rightNext, left)` on `vacant`;
- `active`, `{right}`, and `vacant` are pairwise disjoint and exhaust all live nodes;
- `cap = active.length + vacant.length`. -/
def LazyCircularInv {α : Type u} (q : LazyCircularState α) (xs : List α) (cap : ℕ) : Prop :=
  q.heap.WellFormed ∧
    ∃ active vacant rightNext,
      IsDataInterval q.heap q.left q.right active xs ∧
      q.heap.succPtr q.right = some rightNext ∧
      IsPointerInterval q.heap rightNext q.left vacant ∧
      List.Disjoint active vacant ∧
      q.right ∉ vacant ∧
      cap = active.length + vacant.length ∧
      ∀ p, q.heap.Live p ↔ p ∈ active ∨ p = q.right ∨ p ∈ vacant

/-- Computable sequence abstraction of a lazy circularly linked queue (`[left, right)`). -/
def readLazySeq {α : Type u} (q : LazyCircularState α) : List α :=
  readInterval q.heap q.left q.right

/-- Initialize an empty lazy circularly linked queue of capacity `0` (a single self-looping
blank node `left = right`, `right->next = left`). -/
def lazyInit {α : Type u} (initData : Option α := none) : LazyCircularState α :=
  let res := (LinkedHeap.empty : LinkedHeap α).alloc ⟨initData, none⟩
  let h' := res.1.writeNext res.2 (some res.2)
  { heap := h', left := res.2, right := res.2 }

/-- Emptiness test for the lazy circularly linked queue: `left == right` (`main.tex:331`). -/
def lazyIsEmpty {α : Type u} (q : LazyCircularState α) : Bool :=
  decide (q.left = q.right)

/-- Capacity-reached (fullness) test: `right->next == left` (`main.tex:279, 319`). -/
def lazyIsFull {α : Type u} (q : LazyCircularState α) : Bool :=
  decide (q.heap.succPtr q.right = some q.left)

/-- Section 7 `dequeue` (`main.tex:307-311`):
`left = left->next;`
A single pointer assignment with zero heap writes, zero frees, and zero branches. Returns the new
state together with the dequeued front element. -/
def lazyDequeue {α : Type u} (q : LazyCircularState α) : LazyCircularState α × Option α :=
  match q.heap.succPtr q.left with
  | none => (q, none)
  | some nxt =>
    let val := q.heap.readData q.left
    ({ heap := q.heap, left := nxt, right := q.right }, val)

/-- Section 7 `enqueue` (`main.tex:316-328`):
`right->data = item;`
`if (right->next == left) { p = new lnode<T>; p->next = left; right->next = p; right = p; }`
`else { right = right->next; }` -/
def lazyEnqueue {α : Type u} (q : LazyCircularState α) (item : α)
    (initData : Option α := none) : LazyCircularState α :=
  let h₁ := q.heap.writeData q.right item
  match h₁.succPtr q.right with
  | none => { q with heap := h₁ }
  | some rn =>
    if rn = q.left then
      let res := h₁.alloc ⟨initData, some q.left⟩
      let h₂ := res.1.writeNext q.right (some res.2)
      { heap := h₂, left := q.left, right := res.2 }
    else
      { heap := h₁, left := q.left, right := rn }

/-- `readLazySeq` recovers the exact sequence `xs` under `LazyCircularInv`. -/
theorem readLazySeq_eq_of_inv {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) :
    readLazySeq q = xs := by
  rcases hinv with ⟨hwf, _, _, _, hi, _⟩
  exact readInterval_eq_of_isDataInterval hwf hi

/-- Size-capacity invariant (`main.tex:277`): the number of elements in a lazy circularly linked
queue never exceeds its capacity (`xs.length ≤ cap`). -/
theorem lazyCircular_length_le_cap {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) :
    xs.length ≤ cap := by
  rcases hinv with ⟨_, active, vacant, _, hi, _, _, _, _, hcap, _⟩
  rw [hcap, ← hi.elems.length_eq]
  exact Nat.le_add_right _ _

/-- Emptiness characterization (`main.tex:331`): `left = right` iff `xs = []`. -/
theorem lazyIsEmpty_iff {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) :
    lazyIsEmpty q = true ↔ xs = [] := by
  rcases hinv with ⟨_, _, _, _, hi, _⟩
  simp [lazyIsEmpty, hi.eq_iff_nil]

/-- Capacity-reached characterization (`main.tex:279, 319`): `right->next = some left` iff the
queue is full (`xs.length = cap`). -/
theorem lazyIsFull_iff {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) :
    lazyIsFull q = true ↔ xs.length = cap := by
  rcases hinv with ⟨_, active, vacant, rightNext, hi, hRsucc, hvac, _, _, hcap, _⟩
  simp only [lazyIsFull, hRsucc, Option.some.injEq, decide_eq_true_eq]
  rw [hcap, ← hi.elems.length_eq]
  constructor
  · intro heq
    subst heq
    have hnil := hvac.eq_nil_of_eq
    simp [hnil]
  · intro hlen
    have hvlen : vacant.length = 0 := by omega
    have hnil : vacant = [] := List.eq_nil_of_length_eq_zero hvlen
    subst hnil
    exact hvac.eq_of_nil

/-- The freshly initialized lazy circular queue satisfies `LazyCircularInv` with sequence `[]` and
capacity `0`. -/
theorem lazyInit_inv {α : Type u} (initData : Option α := none) :
    LazyCircularInv (lazyInit initData) ([] : List α) 0 := by
  unfold lazyInit
  set res := (LinkedHeap.empty : LinkedHeap α).alloc ⟨initData, none⟩
  have hwf₁ : res.1.WellFormed := LinkedHeap.wellFormed_alloc LinkedHeap.wellFormed_empty _
  have hr₁ : res.1.Live res.2 := LinkedHeap.live_alloc_self _ _
  have hwf₂ : (res.1.writeNext res.2 (some res.2)).WellFormed :=
    LinkedHeap.wellFormed_writeNext hwf₁ _ _
  have hr₂ : (res.1.writeNext res.2 (some res.2)).Live res.2 :=
    (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hr₁
  refine ⟨hwf₂, [], [], res.2,
    ⟨isPointerInterval_self hr₂, hasElements_nil _⟩,
    LinkedHeap.succPtr_writeNext_self hr₁ (some res.2),
    isPointerInterval_self hr₂,
    List.disjoint_nil_left _, List.not_mem_nil, rfl, ?_⟩
  intro p
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff]
  simp [res, LinkedHeap.not_live_empty]

/-- Correctness of Section 7 `lazyDequeue` (`main.tex:307-311`):
executes `left = left->next` with **zero heap modifications** (`res.1.heap = q.heap`), **zero
frees**, and **unchanged capacity `cap`**, moving the dequeued node from `active` to `vacant`. -/
theorem lazyDequeue_inv {α : Type u} {q : LazyCircularState α} {x : α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q (x :: xs) cap) :
    let res := lazyDequeue q
    res.2 = some x ∧
      res.1.heap = q.heap ∧
      res.1.right = q.right ∧
      LazyCircularInv res.1 xs cap := by
  rcases hinv with ⟨hwf, active, vacant, rightNext, hi, hRsucc, hvac, hdisj, hR_not_vac, hcap,
    hlive⟩
  obtain ⟨p, rest, hdata_p, helems', rfl⟩ := hasElements_cons_right_iff.mp hi.elems
  obtain ⟨hp_eq, hL_ne_R, _, nxt, hLsucc, _⟩ := isDataInterval_dequeue_step hi
  subst hp_eq
  rcases hi with ⟨⟨hch, hnd, hnr, hrl⟩, _⟩
  have hL_not_rest : q.left ∉ rest := (List.nodup_cons.mp hnd).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
  have hR_not_rest : q.right ∉ rest := fun hm ↦ hnr (List.mem_cons_of_mem _ hm)
  have hch' : IsChain q.heap nxt q.right rest := by
    generalize hl_eq : q.left = l0 at hch
    generalize hr_eq : q.right = r0 at hch
    cases hch with
    | cons _ hsucc_l htail =>
      have hq : _ = nxt := Option.some.inj (hsucc_l.symm.trans (hl_eq ▸ hLsucc))
      subst hq; subst hr_eq; exact htail
  have hhi' : IsDataInterval q.heap nxt q.right rest xs :=
    ⟨⟨hch', hnd_rest, hR_not_rest, hrl⟩, helems'⟩
  have hnxt_live : q.heap.Live nxt := by
    cases hch' with
    | nil => exact hrl
    | cons hp' _ _ => exact hp'
  have hnxt_not_vac : nxt ∉ vacant := by
    cases hch' with
    | nil => exact hR_not_vac
    | cons _ _ _ =>
      intro hm
      exact hdisj (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hm
  have hnxt_ne_L : nxt ≠ q.left := by
    cases hch' with
    | nil => exact hL_ne_R.symm
    | cons _ _ _ =>
      intro heq
      exact hL_not_rest (heq ▸ List.mem_cons_self ..)
  have hvac' : IsPointerInterval q.heap rightNext nxt (vacant ++ [q.left]) :=
    hvac.append_singleton hLsucc hnxt_live hnxt_not_vac hnxt_ne_L
  have hdisj' : List.Disjoint rest (vacant ++ [q.left]) := by
    intro u hu hm
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hv | rfl
    · exact hdisj (List.mem_cons_of_mem _ hu) hv
    · exact hL_not_rest hu
  have hR_not_vac' : q.right ∉ vacant ++ [q.left] := by
    rw [List.mem_append, List.mem_singleton]
    rintro (hv | heq)
    · exact hR_not_vac hv
    · exact hL_ne_R heq.symm
  have hcap' : cap = rest.length + (vacant ++ [q.left]).length := by
    simp only [List.length_cons, List.length_append, List.length_nil] at hcap ⊢
    omega
  unfold lazyDequeue
  rw [hLsucc]
  refine ⟨hdata_p, rfl, rfl, hwf, rest, vacant ++ [q.left], rightNext,
    hhi', hRsucc, hvac', hdisj', hR_not_vac', hcap', ?_⟩
  intro u
  dsimp only
  rw [hlive, List.mem_cons, List.mem_append, List.mem_singleton]
  tauto

/-- Correctness of Section 7 `lazyEnqueue` when **not at capacity** (`xs.length < cap`, else
branch of `main.tex:319-328`): reuses the vacant node `right->next` with **zero allocations**
(`q'.heap.nextFresh = q.heap.nextFresh`), identical live node set, and unchanged capacity `cap`. -/
theorem lazyEnqueue_inv_not_full {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) (hnotfull : xs.length < cap) (item : α)
    (initData : Option α := none) :
    let q' := lazyEnqueue q item initData
    q'.heap.nextFresh = q.heap.nextFresh ∧
      (∀ p, q'.heap.Live p ↔ q.heap.Live p) ∧
      q'.left = q.left ∧
      LazyCircularInv q' (xs ++ [item]) cap := by
  rcases hinv with ⟨hwf, active, vacant, rightNext, hi, hRsucc, hvac, hdisj, hR_not_vac, hcap,
    hlive⟩
  have hvac_ne : vacant ≠ [] := by
    intro hnil
    subst hnil
    rw [hi.elems.length_eq] at hcap
    simp at hcap
    omega
  cases hchv : hvac.chain with
  | nil => exact False.elim (hvac_ne rfl)
  | cons hv_live hv_succ hchv' =>
    rename_i rnNext vrest
    have hrn_ne_L : rightNext ≠ q.left :=
      fun heq ↦ hvac.right_not_mem (heq ▸ List.mem_cons_self ..)
    have hrn_ne_R : rightNext ≠ q.right :=
      fun heq ↦ hR_not_vac (heq ▸ List.mem_cons_self ..)
    have hrn_not_active : rightNext ∉ active :=
      fun hm ↦ hdisj hm (List.mem_cons_self ..)
    have hR_not_vrest : q.right ∉ vrest :=
      fun hm ↦ hR_not_vac (List.mem_cons_of_mem _ hm)
    have hdisj_vrest : List.Disjoint active vrest :=
      fun u hu hv ↦ hdisj hu (List.mem_cons_of_mem _ hv)
    have hnd_vrest : vrest.Nodup := (List.nodup_cons.mp hvac.nodup).2
    have hL_not_vrest : q.left ∉ vrest :=
      fun hm ↦ hvac.right_not_mem (List.mem_cons_of_mem _ hm)
    dsimp only [lazyEnqueue]
    set h₁ := q.heap.writeData q.right item
    have hRsucc₁ : h₁.succPtr q.right = some rightNext := by
      rw [LinkedHeap.succPtr_writeData]; exact hRsucc
    rw [hRsucc₁]
    simp only [hrn_ne_L, ↓reduceIte]
    have hwf₁ := LinkedHeap.wellFormed_writeData hwf q.right item
    have hagree_nonR : ∀ u, u ≠ q.right → h₁.mem u = q.heap.mem u :=
      fun u hu ↦ LinkedHeap.writeData_mem_ne q.heap item hu
    have hchain_active₁ : IsChain h₁ q.left q.right active :=
      hi.interval.chain.congr (fun u hu ↦ hagree_nonR u (fun heq ↦ hi.interval.right_not_mem
        (heq ▸ hu)))
    have hint_old₁ : IsPointerInterval h₁ q.left q.right active :=
      ⟨hchain_active₁, hi.interval.nodup, hi.interval.right_not_mem,
        (LinkedHeap.live_writeData_iff _ _ _ _).mpr hi.interval.right_live⟩
    have hv_live₁ : h₁.Live rightNext := (LinkedHeap.live_writeData_iff _ _ _ _).mpr hv_live
    have hint_new₁ : IsPointerInterval h₁ q.left rightNext (active ++ [q.right]) :=
      hint_old₁.append_singleton hRsucc₁ hv_live₁ hrn_not_active hrn_ne_R
    have helems_old₁ : HasElements h₁ active xs :=
      hi.elems.congr (fun u hu ↦ hagree_nonR u (fun heq ↦ hi.interval.right_not_mem (heq ▸ hu)))
    have hdata_R₁ : h₁.readData q.right = some item :=
      LinkedHeap.readData_writeData_self hi.interval.right_live item
    have hhi_new₁ : IsDataInterval h₁ q.left rightNext (active ++ [q.right]) (xs ++ [item]) :=
      ⟨hint_new₁, helems_old₁.append_singleton hdata_R₁⟩
    have hv_succ₁ : h₁.succPtr rightNext = some rnNext := by
      rw [LinkedHeap.succPtr_writeData]; exact hv_succ
    have hvac_new₁ : IsPointerInterval h₁ rnNext q.left vrest :=
      ⟨hchv'.congr (fun u hu ↦ hagree_nonR u (fun heq ↦ hR_not_vrest (heq ▸ hu))),
        hnd_vrest, hL_not_vrest, (LinkedHeap.live_writeData_iff _ _ _ _).mpr hvac.right_live⟩
    have hdisj_new : List.Disjoint (active ++ [q.right]) vrest := by
      intro u hu hv
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with ha | rfl
      · exact hdisj_vrest ha hv
      · exact hR_not_vrest hv
    have hrn_not_vrest : rightNext ∉ vrest := (List.nodup_cons.mp hvac.nodup).1
    have hcap' : cap = (active ++ [q.right]).length + vrest.length := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hcap ⊢
      omega
    refine ⟨LinkedHeap.writeData_nextFresh q.heap q.right item,
      fun p ↦ LinkedHeap.live_writeData_iff q.heap q.right item p, trivial,
      hwf₁, active ++ [q.right], vrest, rnNext, hhi_new₁, hv_succ₁, hvac_new₁,
      hdisj_new, hrn_not_vrest, hcap', ?_⟩
    intro u
    dsimp only
    rw [LinkedHeap.live_writeData_iff, hlive, List.mem_cons, List.mem_append, List.mem_singleton]
    tauto

/-- Correctness of Section 7 `lazyEnqueue` when **at capacity** (`xs.length = cap`, then branch of
`main.tex:319-325`): allocates exactly 1 new node (`q'.heap.nextFresh = q.heap.nextFresh + 1`),
increments capacity to `cap + 1`, and leaves `right'->next = left` (still full). -/
theorem lazyEnqueue_inv_full {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) (hfull : xs.length = cap) (item : α)
    (initData : Option α := none) :
    let q' := lazyEnqueue q item initData
    q'.heap.nextFresh = q.heap.nextFresh + 1 ∧
      q'.left = q.left ∧
      LazyCircularInv q' (xs ++ [item]) (cap + 1) := by
  rcases hinv with ⟨hwf, active, vacant, rightNext, hi, hRsucc, hvac, hdisj, hR_not_vac, hcap,
    hlive⟩
  have hvac_nil : vacant = [] := by
    rw [hi.elems.length_eq] at hcap
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hvac_nil
  have hrn_eq_L : rightNext = q.left := hvac.eq_of_nil
  subst hrn_eq_L
  dsimp only [lazyEnqueue]
  set h₁ := q.heap.writeData q.right item
  have hRsucc₁ : h₁.succPtr q.right = some q.left := by
    rw [LinkedHeap.succPtr_writeData]; exact hRsucc
  rw [hRsucc₁]
  simp only [↓reduceIte]
  obtain ⟨hpNew_eq, _, hpNew_ne_R, hwf₂, hi₂⟩ :=
    isDataInterval_enqueue_extend hwf hi item ⟨initData, some q.left⟩
  set res := h₁.alloc ⟨initData, some q.left⟩
  set pNew := res.2
  set h₂ := res.1.writeNext q.right (some pNew)
  have hnf₂ : h₂.nextFresh = q.heap.nextFresh + 1 := by
    simp [h₂, res, h₁]
  have hpNew_succ₂ : h₂.succPtr pNew = some q.left := by
    rw [LinkedHeap.succPtr_writeNext_ne res.1 _ hpNew_ne_R]
    have hnf₁ : h₁.nextFresh = q.heap.nextFresh := LinkedHeap.writeData_nextFresh _ _ _
    have hpNew_eq₁ : pNew = h₁.nextFresh := LinkedHeap.alloc_snd _ _
    rw [hpNew_eq₁, LinkedHeap.succPtr_alloc_self]
  have hL_live₂ : h₂.Live q.left := by
    have hL_live₀ : q.heap.Live q.left := hvac.right_live
    exact (LinkedHeap.live_writeNext_iff _ _ _ _).mpr
      ((LinkedHeap.live_alloc_iff _ _ _).mpr
        (.inl ((LinkedHeap.live_writeData_iff _ _ _ _).mpr hL_live₀)))
  have hcap' : cap + 1 = (active ++ [q.right]).length + ([] : List ℕ).length := by
    simp only [List.length_nil, Nat.add_zero, List.length_append, List.length_singleton] at hcap ⊢
    omega
  refine ⟨hnf₂, trivial, hwf₂, active ++ [q.right], [], q.left, hi₂, hpNew_succ₂,
    isPointerInterval_self hL_live₂, List.disjoint_nil_right _, List.not_mem_nil, hcap', ?_⟩
  intro u
  dsimp only
  rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff, LinkedHeap.live_writeData_iff,
    LinkedHeap.writeData_nextFresh, hlive, hpNew_eq]
  simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]

/-- Unified correctness and capacity-growth theorem for `lazyEnqueue`:
capacity updates to `max cap (xs.length + 1)` and `nextFresh` increases by
`max cap (xs.length + 1) - cap` (`0` when `xs.length < cap`, `1` when `xs.length = cap`). -/
theorem lazyEnqueue_inv {α : Type u} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) (item : α) (initData : Option α := none) :
    let q' := lazyEnqueue q item initData
    LazyCircularInv q' (xs ++ [item]) (max cap (xs.length + 1)) ∧
      q'.heap.nextFresh = q.heap.nextFresh + (max cap (xs.length + 1) - cap) := by
  have hle := lazyCircular_length_le_cap hinv
  by_cases hlt : xs.length < cap
  · obtain ⟨hnf, _, _, hinv'⟩ := lazyEnqueue_inv_not_full hinv hlt item initData
    have hmax : max cap (xs.length + 1) = cap := Nat.max_eq_left hlt
    rw [hmax, Nat.sub_self, Nat.add_zero]
    exact ⟨hinv', hnf⟩
  · have heq : xs.length = cap := by omega
    obtain ⟨hnf, _, hinv'⟩ := lazyEnqueue_inv_full hinv heq item initData
    have hmax : max cap (xs.length + 1) = cap + 1 := by omega
    rw [hmax, Nat.add_sub_cancel_left]
    exact ⟨hinv', hnf⟩

/-! ### Peak-Occupancy Capacity and Steady-State Zero-Allocation Theorems (`main.tex:345`) -/

/-- Execute a sequence of `QueueOp α` operations on an abstract queue sequence `xs`. -/
@[expose] def runAbstractTrace {α : Type} : List α → List (QueueOp α) → List α
  | xs, [] => xs
  | xs, .enqueue x :: ops => runAbstractTrace (xs ++ [x]) ops
  | xs, .dequeue :: ops => runAbstractTrace xs.tail ops

/-- Admissibility of a trace of `QueueOp α` operations under the STL non-empty dequeue
precondition (`main.tex:62`). -/
def ValidQueueTrace {α : Type} : List α → List (QueueOp α) → Prop
  | _, [] => True
  | xs, .enqueue x :: ops => ValidQueueTrace (xs ++ [x]) ops
  | xs, .dequeue :: ops => xs ≠ [] ∧ ValidQueueTrace xs.tail ops

/-- Maximum abstract queue length attained across all prefixes of `ops` starting from `xs`. -/
@[expose] def peakQueueLen {α : Type} : List α → List (QueueOp α) → ℕ
  | xs, [] => xs.length
  | xs, .enqueue x :: ops => max xs.length (peakQueueLen (xs ++ [x]) ops)
  | xs, .dequeue :: ops => max xs.length (peakQueueLen xs.tail ops)

/-- Execute a sequence of `QueueOp α` operations on a `LazyCircularState α`. -/
def runLazyTrace {α : Type} (initData : Option α := none) :
    LazyCircularState α → List (QueueOp α) → LazyCircularState α
  | q, [] => q
  | q, .enqueue x :: ops => runLazyTrace initData (lazyEnqueue q x initData) ops
  | q, .dequeue :: ops => runLazyTrace initData (lazyDequeue q).1 ops

/-- **Peak-occupancy capacity & allocation theorem** (Section 7):
after executing any valid sequence of queue operations `ops` from a valid lazy circular queue
`(q, xs, cap)`, the final state stores `runAbstractTrace xs ops` with final capacity
`max cap (peakQueueLen xs ops)`, and total heap allocations performed equals
`max cap (peakQueueLen xs ops) - cap`. -/
theorem lazyCircular_trace_capacity_eq_peak {α : Type} (initData : Option α := none)
    {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) {ops : List (QueueOp α)}
    (hvalid : ValidQueueTrace xs ops) :
    let qEnd := runLazyTrace initData q ops
    let capEnd := max cap (peakQueueLen xs ops)
    LazyCircularInv qEnd (runAbstractTrace xs ops) capEnd ∧
      qEnd.heap.nextFresh = q.heap.nextFresh + (capEnd - cap) := by
  induction ops generalizing q xs cap with
  | nil =>
    have hle := lazyCircular_length_le_cap hinv
    have hmax : max cap xs.length = cap := Nat.max_eq_left hle
    simp only [runLazyTrace, runAbstractTrace, peakQueueLen, hmax, Nat.sub_self, Nat.add_zero]
    exact ⟨hinv, trivial⟩
  | cons o rest ih =>
    cases o with
    | enqueue x =>
      obtain ⟨hinv1, hnf1⟩ := lazyEnqueue_inv hinv x initData
      have hvalid' : ValidQueueTrace (xs ++ [x]) rest := hvalid
      obtain ⟨hinvEnd, hnfEnd⟩ := ih hinv1 hvalid'
      have hle_xs : xs.length ≤ cap := lazyCircular_length_le_cap hinv
      have hle_peak : (xs ++ [x]).length ≤ peakQueueLen (xs ++ [x]) rest := by
        cases rest with
        | nil => exact le_rfl
        | cons o2 r2 => cases o2 <;> simp [peakQueueLen]
      have hcap_eq : max (max cap (xs.length + 1)) (peakQueueLen (xs ++ [x]) rest) =
          max cap (max xs.length (peakQueueLen (xs ++ [x]) rest)) := by
        simp only [List.length_append, List.length_singleton] at hle_peak
        omega
      refine ⟨?_, ?_⟩
      · simpa only [runLazyTrace, runAbstractTrace, peakQueueLen, hcap_eq] using hinvEnd
      · simp only [runLazyTrace, peakQueueLen]
        rw [hnfEnd, hnf1, Nat.add_assoc, hcap_eq]
        have hstep_le : cap ≤ max cap (xs.length + 1) := le_max_left _ _
        have hstep_le2 : max cap (xs.length + 1) ≤
            max cap (max xs.length (peakQueueLen (xs ++ [x]) rest)) := by
          simp only [List.length_append, List.length_singleton] at hle_peak
          omega
        omega
    | dequeue =>
      rcases hvalid with ⟨hne, hvalid'⟩
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons y ys =>
        obtain ⟨_, hheap1, _, hinv1⟩ := lazyDequeue_inv hinv
        obtain ⟨hinvEnd, hnfEnd⟩ := ih hinv1 hvalid'
        have hle_xs : (y :: ys).length ≤ cap := lazyCircular_length_le_cap hinv
        have hcap_eq : max cap (peakQueueLen ys rest) =
            max cap (max (y :: ys).length (peakQueueLen ys rest)) := by
          omega
        refine ⟨?_, ?_⟩
        · simpa only [runLazyTrace, runAbstractTrace, peakQueueLen, List.tail_cons, hcap_eq]
            using hinvEnd
        · simp only [runLazyTrace, peakQueueLen, List.tail_cons]
          rw [hnfEnd, hheap1, hcap_eq]

/-- **Steady-state zero-allocation theorem** (Section 7, `main.tex:345`):
if a lazy circular queue has capacity `cap` and the queue length stays at most `cap` throughout a
valid trace `ops` (`peakQueueLen xs ops ≤ cap`), then executing `ops` performs **zero allocations**
(`qEnd.heap.nextFresh = q.heap.nextFresh`), **zero frees** (preserving the exact live address set),
and keeps capacity fixed at `cap`. -/
theorem lazyCircular_steady_state_zero_alloc {α : Type} (initData : Option α := none)
    {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) {ops : List (QueueOp α)}
    (hvalid : ValidQueueTrace xs ops) (hpeak : peakQueueLen xs ops ≤ cap) :
    let qEnd := runLazyTrace initData q ops
    LazyCircularInv qEnd (runAbstractTrace xs ops) cap ∧
      qEnd.heap.nextFresh = q.heap.nextFresh ∧
      (∀ p, qEnd.heap.Live p ↔ q.heap.Live p) := by
  induction ops generalizing q xs with
  | nil =>
    exact ⟨hinv, rfl, fun _ ↦ Iff.rfl⟩
  | cons o rest ih =>
    cases o with
    | enqueue x =>
      have hpeak_tail : peakQueueLen (xs ++ [x]) rest ≤ cap :=
        le_trans (le_max_right _ _) hpeak
      have hle_step : xs.length + 1 ≤ peakQueueLen (xs ++ [x]) rest := by
        cases rest with
        | nil => simp [peakQueueLen]
        | cons o2 r2 =>
          cases o2 <;> simp [peakQueueLen]
      have hlt : xs.length < cap := by omega
      obtain ⟨hnf1, hlive1, _, hinv1⟩ := lazyEnqueue_inv_not_full hinv hlt x initData
      obtain ⟨hinvEnd, hnfEnd, hliveEnd⟩ := ih hinv1 hvalid hpeak_tail
      exact ⟨hinvEnd, hnfEnd.trans hnf1, fun p ↦ (hliveEnd p).trans (hlive1 p)⟩
    | dequeue =>
      rcases hvalid with ⟨hne, hvalid'⟩
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons y ys =>
        have hpeak_tail : peakQueueLen ys rest ≤ cap :=
          le_trans (le_max_right _ _) hpeak
        obtain ⟨_, hheap1, _, hinv1⟩ := lazyDequeue_inv hinv
        obtain ⟨hinvEnd, hnfEnd, hliveEnd⟩ := ih hinv1 hvalid' hpeak_tail
        exact ⟨hinvEnd, hnfEnd.trans (congrArg LinkedHeap.nextFresh hheap1),
          fun p ↦ by simp only [runLazyTrace]; rw [hliveEnd p, hheap1]⟩

/-! ### `Cslib.DataStructure.Refinement` and Worst-Case Step Bounds for Section 7 -/

/-- Transition specification for the Section 7 lazy circularly linked queue over `QueueOp α`. -/
abbrev lazyQueueMachineSpec (α : Type) (initData : Option α := none) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := LazyCircularState α) (Op := QueueOp α) (Result := fun
    | .enqueue _ => Unit
    | .dequeue => Option α)
    (fun q o ↦ match o with
      | .enqueue x => (lazyEnqueue q x initData, ())
      | .dequeue => lazyDequeue q)

/-- Exact assignment-step cost of Section 7 operations (`main.tex:307-328`):
- `dequeue`: `1` assignment (`left = left->next`);
- `enqueue` when not full (`right->next ≠ left`): `2` assignments (`right->data = item;
  right = right->next`);
- `enqueue` when full (`right->next = left`): `5` steps (`right->data = item; p = new;
  p->next = left; right->next = p; right = p`). -/
@[expose] def lazyStepCost {α : Type} (q : LazyCircularState α) : QueueOp α → ℕ
  | .dequeue => 1
  | .enqueue _ => if q.heap.succPtr q.right = some q.left then 5 else 2

/-- Exact `Cslib.DataStructure.Refinement` showing that the Section 7 lazy circularly linked queue
realizes `stlQueueSpec α` (reusing `Cslib.DataStructure.Queue.QueueOp`). -/
def lazyCircularQueueRefinement (α : Type) (initData : Option α := none) :
    Refinement (stlQueueSpec α) (lazyQueueMachineSpec α initData) :=
  Refinement.ofFn
    (methods := fun o ↦ .liftBind o fun a ↦ .pure a)
    (inv := fun q ↦ ∃ xs cap, LazyCircularInv q xs cap)
    (abs := readLazySeq)
    (valid := fun o _ _ ↦ by
      cases o <;> simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory])
    (correct := by
      intro q o ⟨xs, cap, hinv⟩ hvalid
      have habs := readLazySeq_eq_of_inv hinv
      cases o with
      | enqueue x =>
        have hinv' := (lazyEnqueue_inv hinv x initData).1
        have habs' := readLazySeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, xs ++ [x], max cap (xs.length + 1), hinv'⟩
      | dequeue =>
        cases xs with
        | nil => simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨hval, _, _, hinv'⟩ := lazyDequeue_inv hinv
          have habs' := readLazySeq_eq_of_inv hinv'
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs', hval]
          exact ⟨rfl, ys, cap, hinv'⟩)

/-- Zero-potential `Refinement.Amortized` worst-case step bound for Section 7:
`dequeue` executes in `1` assignment step and `enqueue` executes in at most `5` steps (`2` when
not full). -/
theorem lazyCircularQueue_worstCase_steps (α : Type) (initData : Option α := none) :
    (lazyCircularQueueRefinement α initData).Amortized lazyStepCost
      (fun _ o ↦ match o with | .enqueue _ => 5 | .dequeue => 1) (fun _ ↦ 0) := by
  refine Refinement.Amortized.ofFn ?_
  intro q o _ _
  cases o with
  | enqueue x =>
    simp only [lazyCircularQueueRefinement, StateTransitionSpec.totalCost,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      lazyStepCost, Nat.add_zero]
    split_ifs <;> omega
  | dequeue =>
    simp [lazyCircularQueueRefinement, StateTransitionSpec.totalCost,
      StateTransitionSpec.clientHistory, lazyStepCost]

/-- In steady state (`xs.length < cap`), `lazyStepCost` for `enqueue` is exactly `2` and for
`dequeue` is `1`. -/
theorem lazyStepCost_steady_state {α : Type} {q : LazyCircularState α} {xs : List α} {cap : ℕ}
    (hinv : LazyCircularInv q xs cap) (hlt : xs.length < cap) (x : α) :
    lazyStepCost q (.enqueue x) = 2 ∧ lazyStepCost q .dequeue = 1 := by
  have hne : q.heap.succPtr q.right ≠ some q.left := by
    intro heq
    have hfull : lazyIsFull q = true := by simp [lazyIsFull, heq]
    have := (lazyIsFull_iff hinv).mp hfull
    omega
  exact ⟨by simp [lazyStepCost, hne], rfl⟩

/-! ### Concrete Figures `lazy_circular_queue` through `empty_lazy_circular_queue` -/

/-- Concrete walkthrough reproducing Section 7 (`main.tex:277-343`):
1. Build $Q = (0, 1, 2)$ with capacity `3` (matching Figure `circular_queue`);
2. Dequeue `0` without freeing → $Q' = (1, 2)$, capacity still `3`, not full (Figure
   `lazy_circular_queue`);
3. Enqueue `3` with **zero allocations** → $Q'' = (1, 2, 3)$, capacity still `3`, now full
   (`right->next = left`, Figure `full_lazy_circular_queue`);
4. Dequeue `1, 2, 3` → empty queue `()`, capacity still `3`, `left = right` (Figure
   `empty_lazy_circular_queue`). -/
theorem lazyCircular_figures_walkthrough :
    let q0 : LazyCircularState ℕ := lazyInit
    let q1 := lazyEnqueue q0 0
    let q2 := lazyEnqueue q1 1
    let q3 := lazyEnqueue q2 2
    let d1 := lazyDequeue q3
    let qFull := lazyEnqueue d1.1 3
    let d2 := lazyDequeue qFull
    let d3 := lazyDequeue d2.1
    let d4 := lazyDequeue d3.1
    LazyCircularInv q3 [0, 1, 2] 3 ∧
      d1.2 = some 0 ∧ LazyCircularInv d1.1 [1, 2] 3 ∧
      lazyIsFull d1.1 = false ∧
      qFull.heap.nextFresh = d1.1.heap.nextFresh ∧
      LazyCircularInv qFull [1, 2, 3] 3 ∧
      lazyIsFull qFull = true ∧
      d2.2 = some 1 ∧ d3.2 = some 2 ∧ d4.2 = some 3 ∧
      LazyCircularInv d4.1 [] 3 ∧
      lazyIsEmpty d4.1 = true ∧ d4.1.left = d4.1.right := by
  let q0 : LazyCircularState ℕ := lazyInit
  let q1 := lazyEnqueue q0 0
  let q2 := lazyEnqueue q1 1
  let q3 := lazyEnqueue q2 2
  have h0 : LazyCircularInv q0 [] 0 := lazyInit_inv
  have h1 : LazyCircularInv q1 [0] 1 := (lazyEnqueue_inv_full h0 rfl 0).2.2
  have h2 : LazyCircularInv q2 [0, 1] 2 := (lazyEnqueue_inv_full h1 rfl 1).2.2
  have h3 : LazyCircularInv q3 [0, 1, 2] 3 := (lazyEnqueue_inv_full h2 rfl 2).2.2
  obtain ⟨hv1, _, _, hd1⟩ := lazyDequeue_inv h3
  have hnf1 : lazyIsFull (lazyDequeue q3).1 = false := by
    cases h : lazyIsFull (lazyDequeue q3).1 with
    | false => rfl
    | true =>
      have := (lazyIsFull_iff hd1).mp h
      simp at this
  obtain ⟨hnf_full, _, _, hfull_inv⟩ := lazyEnqueue_inv_not_full hd1 (by decide) 3
  have hisfull : lazyIsFull (lazyEnqueue (lazyDequeue q3).1 3) = true :=
    (lazyIsFull_iff hfull_inv).mpr rfl
  obtain ⟨hv2, _, _, hd2⟩ := lazyDequeue_inv hfull_inv
  obtain ⟨hv3, _, _, hd3⟩ := lazyDequeue_inv hd2
  obtain ⟨hv4, _, _, hd4⟩ := lazyDequeue_inv hd3
  have hempty : lazyIsEmpty (lazyDequeue (lazyDequeue (lazyDequeue
      (lazyEnqueue (lazyDequeue q3).1 3)).1).1).1 = true :=
    (lazyIsEmpty_iff hd4).mpr rfl
  have hlr : (lazyDequeue (lazyDequeue (lazyDequeue
      (lazyEnqueue (lazyDequeue q3).1 3)).1).1).1.left =
      (lazyDequeue (lazyDequeue (lazyDequeue
      (lazyEnqueue (lazyDequeue q3).1 3)).1).1).1.right := by
    simpa [lazyIsEmpty] using hempty
  exact ⟨h3, hv1, hd1, hnf1, hnf_full, hfull_inv, hisfull, hv2, hv3, hv4, hd4, hempty, hlr⟩

end Papers.arxiv_2105_08116
