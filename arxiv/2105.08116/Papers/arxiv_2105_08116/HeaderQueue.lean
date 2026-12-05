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
# Section 3: Direct Method (Singly Linked Queue with Header Node)

Formalization of the traditional header-node singly linked queue `(H, R]` from Xie Xie,
*"A Neat Linked Queue with the Rear Blank Node"* (`arXiv:2105.08116`, Section 3, `main.tex:66-114`,
Figure `singly_linked_queue`, and Section 4, `main.tex:132-145`).

## Main definitions

- `HeaderQueueState`: singly linked heap with header pointer `H` and rear pointer `R`.
- `HeaderQueueInv`: representation invariant for the half-open interval `(H, R]` with exact live
  footprint and zero memory leaks.
- `headerInit`, `headerEnqueue`, `headerDequeue`, `headerDequeueNoCheck`: exact operational models
  of the C++ procedures in Section 3 (`main.tex:87-109`), including the unchecked dequeue variant.
- `headerQueueMachineSpec`, `headerQueueRefinement`: `Cslib.DataStructure.Refinement` into
  `stlQueueSpec` (reusing `Cslib.DataStructure.Queue.QueueOp`).

## Main results

- `headerInit_inv`, `headerEnqueue_inv`, `headerDequeue_inv`: full correctness and memory safety.
- `headerDequeueNoCheck_dangling_rear`: proves the boundary failure (`main.tex:83, 92-93, 132-142`):
  omitting `if (F == R) R = H` on any 1-element queue leaves `R` as a dangling pointer and breaks
  the representation invariant.
- `headerQueue_example_012`: concrete witness reproducing Figure `singly_linked_queue` for
  $Q = (0, 1, 2)$.
-/

public section

namespace Papers.arxiv_2105_08116

open Cslib.DataStructure
open Cslib.DataStructure.Queue

universe u

/-- State of the traditional singly linked queue with header node `H` and rear pointer `R`
(Section 3, `main.tex:68-81`, Figure `singly_linked_queue`). -/
@[ext]
structure HeaderQueueState (α : Type u) where
  /-- Underlying heap of `LNode α` cells. -/
  heap : LinkedHeap α
  /-- Pointer `H` to the dummy header node before the front element. -/
  header : ℕ
  /-- Pointer `R` to the rear element (or `H` when the queue is empty). -/
  rear : ℕ

/-- Representation invariant for the header-node queue `(H, R]` storing sequence `xs`:
either empty (`R = H`, `H->next = NULL`, live nodes `{H}`), or non-empty (`H->next = some F`,
closed interval `[F, R]` disjoint from `H` storing `xs`, live nodes `{H} ∪ addrs`). -/
def HeaderQueueInv {α : Type u} (q : HeaderQueueState α) (xs : List α) : Prop :=
  q.heap.WellFormed ∧ q.heap.Live q.header ∧
    ((xs = [] ∧ q.rear = q.header ∧ q.heap.succPtr q.header = none ∧
        ∀ p, q.heap.Live p ↔ p = q.header) ∨
      (∃ F addrs, xs ≠ [] ∧ q.heap.succPtr q.header = some F ∧ q.header ∉ addrs ∧
        IsClosedInterval q.heap F q.rear addrs ∧ HasElements q.heap addrs xs ∧
        ∀ p, q.heap.Live p ↔ p = q.header ∨ p ∈ addrs))

/-- Initialize an empty header-node queue (`H = new lnode; H->next = NULL; R = H`). -/
def headerInit {α : Type u} (initHeaderData : Option α := none) : HeaderQueueState α :=
  let res := (LinkedHeap.empty : LinkedHeap α).alloc ⟨initHeaderData, none⟩
  { heap := res.1, header := res.2, rear := res.2 }

/-- Emptiness test for the header-node queue (`H->next == NULL`). -/
def headerIsEmpty {α : Type u} (q : HeaderQueueState α) : Bool :=
  (q.heap.succPtr q.header).isNone

/-- Section 3 `enqueue` (`main.tex:101-109`): allocates `p` with `p->data = item`, `p->next = NULL`,
sets `R->next = p`, and sets `R = p`. -/
def headerEnqueue {α : Type u} (q : HeaderQueueState α) (item : α) : HeaderQueueState α :=
  let res := q.heap.alloc ⟨some item, none⟩
  let h' := res.1.writeNext q.rear (some res.2)
  { heap := h', header := q.header, rear := res.2 }

/-- Section 3 `dequeue` (`main.tex:87-95`): saves `F = H->next`, updates `H->next = F->next`,
resets `if (F == R) R = H`, and frees `F`. -/
def headerDequeue {α : Type u} (q : HeaderQueueState α) : HeaderQueueState α × Option α :=
  match q.heap.succPtr q.header with
  | none => (q, none)
  | some F =>
    let val := q.heap.readData F
    let h₁ := q.heap.writeNext q.header (q.heap.succPtr F)
    let rear' := if F = q.rear then q.header else q.rear
    let h₂ := h₁.free F
    ({ heap := h₂, header := q.header, rear := rear' }, val)

/-- Section 3 `dequeue` WITHOUT the boundary check `if (F == R) R = H` (`main.tex:92-93, 132-142`):
leaves `R` unmodified when freeing `F`. -/
def headerDequeueNoCheck {α : Type u} (q : HeaderQueueState α) : HeaderQueueState α × Option α :=
  match q.heap.succPtr q.header with
  | none => (q, none)
  | some F =>
    let val := q.heap.readData F
    let h₁ := q.heap.writeNext q.header (q.heap.succPtr F)
    let h₂ := h₁.free F
    ({ heap := h₂, header := q.header, rear := q.rear }, val)

/-- Fuel-bounded traversal of a `NULL`-terminated linked list from `cur`. -/
def readClosedAux {α : Type u} (h : LinkedHeap α) : ℕ → Option ℕ → List α
  | 0, _ => []
  | _, none => []
  | fuel + 1, some cur =>
    match h.mem cur with
    | none => []
    | some node =>
      match node.data with
      | some x => x :: readClosedAux h fuel node.next
      | none => []

/-- Computable sequence abstraction of a header-node queue `(H, R]`. -/
def readHeaderSeq {α : Type u} (q : HeaderQueueState α) : List α :=
  readClosedAux q.heap q.heap.nextFresh (q.heap.succPtr q.header)

private theorem readClosedAux_eq_of_isClosedInterval {α : Type u} {h : LinkedHeap α}
    {F R : ℕ} {addrs : List ℕ} {xs : List α}
    (hc : IsClosedInterval h F R addrs) (he : HasElements h addrs xs) :
    ∀ {fuel : ℕ}, addrs.length ≤ fuel → readClosedAux h fuel (some F) = xs := by
  rcases isClosedInterval_iff.mp hc with ⟨init, rfl, ⟨hch, hnd, hnr, hrl⟩, hnull⟩
  clear hc
  induction hch generalizing xs with
  | nil p =>
    simp only [List.nil_append] at he ⊢
    obtain ⟨x, xs', hdata, hnil, rfl⟩ := hasElements_cons_left_iff.mp he
    have hxs' : xs' = [] := hasElements_nil_left_iff.mp hnil
    subst hxs'
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hrl
      have hd : n.data = some x := by rwa [LinkedHeap.readData_of_mem_eq_some hn] at hdata
      have hnx : n.next = none := by rwa [LinkedHeap.succPtr_of_mem_eq_some hn] at hnull
      cases f <;> simp [readClosedAux, hn, hd, hnx]
  | @cons p q r rest hp hsucc hch' ih =>
    simp only [List.cons_append] at he ⊢
    obtain ⟨x, xs', hdata, he', rfl⟩ := hasElements_cons_left_iff.mp he
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      obtain ⟨n, hn⟩ := LinkedHeap.mem_eq_some_of_live hp
      have hd : n.data = some x := by rwa [LinkedHeap.readData_of_mem_eq_some hn] at hdata
      have hnx : n.next = some q := by rwa [LinkedHeap.succPtr_of_mem_eq_some hn] at hsucc
      have hnd' := (List.nodup_cons.mp hnd).2
      have hnr' : r ∉ rest := fun hm ↦ hnr (List.mem_cons_of_mem _ hm)
      simp only [readClosedAux, hn, hd, hnx]
      congr 1
      exact ih he' hnull hnd' hnr' hrl (by simp at hfuel ⊢; omega)

/-- Computable extraction `readHeaderSeq` recovers the exact sequence `xs` under
`HeaderQueueInv`. -/
theorem readHeaderSeq_eq_of_inv {α : Type u} {q : HeaderQueueState α} {xs : List α}
    (hinv : HeaderQueueInv q xs) :
    readHeaderSeq q = xs := by
  rcases hinv with ⟨hwf, hH, hempty | hnonempty⟩
  · rcases hempty with ⟨rfl, _, hnull, _⟩
    unfold readHeaderSeq
    rw [hnull]
    cases q.heap.nextFresh <;> rfl
  · rcases hnonempty with ⟨F, addrs, _, hHsucc, hHnot, hcl, helems, _⟩
    unfold readHeaderSeq
    rw [hHsucc]
    have hnd : (q.header :: addrs).Nodup := List.nodup_cons.mpr ⟨hHnot, hcl.nodup⟩
    have hlive : ∀ p ∈ q.header :: addrs, q.heap.Live p := by
      intro p hp
      cases hp with
      | head => exact hH
      | tail _ hm => exact hcl.live_mem p hm
    have hlen : addrs.length ≤ q.heap.nextFresh := by
      have := LinkedHeap.length_le_nextFresh_of_nodup_live hwf hnd hlive
      simp at this
      omega
    exact readClosedAux_eq_of_isClosedInterval hcl helems hlen

/-- `headerIsEmpty` decides emptiness of a valid header-node queue. -/
theorem headerIsEmpty_iff {α : Type u} {q : HeaderQueueState α} {xs : List α}
    (hinv : HeaderQueueInv q xs) :
    headerIsEmpty q = true ↔ xs = [] := by
  rcases hinv with ⟨_, _, hempty | hnonempty⟩
  · rcases hempty with ⟨rfl, _, hnull, _⟩
    simp [headerIsEmpty, hnull]
  · rcases hnonempty with ⟨F, _, hne, hsucc, _, _, _, _⟩
    simp [headerIsEmpty, hsucc, hne]

/-- The freshly initialized header-node queue satisfies `HeaderQueueInv` for `[]`. -/
theorem headerInit_inv {α : Type u} (initHeaderData : Option α := none) :
    HeaderQueueInv (headerInit initHeaderData) ([] : List α) := by
  unfold headerInit
  refine ⟨LinkedHeap.wellFormed_alloc LinkedHeap.wellFormed_empty _,
    LinkedHeap.live_alloc_self _ _, .inl ?_⟩
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only
    rw [LinkedHeap.alloc_snd]
    exact LinkedHeap.succPtr_alloc_self _ _
  · intro p
    simp [LinkedHeap.live_alloc_iff, LinkedHeap.not_live_empty]

/-- Correctness and memory safety of Section 3 `headerEnqueue` (`main.tex:101-109`). -/
theorem headerEnqueue_inv {α : Type u} {q : HeaderQueueState α} {xs : List α}
    (hinv : HeaderQueueInv q xs) (item : α) :
    HeaderQueueInv (headerEnqueue q item) (xs ++ [item]) := by
  unfold headerEnqueue
  set res := q.heap.alloc ⟨some item, none⟩
  set pNew := res.2
  set h₁ := res.1
  set h₂ := h₁.writeNext q.rear (some pNew)
  rcases hinv with ⟨hwf, hH, hempty | hnonempty⟩
  · rcases hempty with ⟨rfl, hrear, _, hlive⟩
    have hpNew_eq : pNew = q.heap.nextFresh := LinkedHeap.alloc_snd _ _
    have hpNew_ne_H : pNew ≠ q.header := fun heq ↦
      LinkedHeap.not_live_nextFresh hwf (hpNew_eq ▸ heq ▸ hH)
    have hwf₁ : h₁.WellFormed := LinkedHeap.wellFormed_alloc hwf _
    have hwf₂ : h₂.WellFormed := LinkedHeap.wellFormed_writeNext hwf₁ _ _
    have hH₁ : h₁.Live q.header := (LinkedHeap.live_alloc_iff _ _ _).mpr (.inl hH)
    have hH₂ : h₂.Live q.header := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hH₁
    have hpNew₁ : h₁.Live pNew := (LinkedHeap.live_alloc_iff _ _ _).mpr (.inr hpNew_eq)
    have hpNew₂ : h₂.Live pNew := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hpNew₁
    have hcl_new : IsClosedInterval h₂ pNew pNew [pNew] := by
      have hnull_pNew : h₂.succPtr pNew = none := by
        rw [LinkedHeap.succPtr_writeNext_ne _ _ (hrear.symm ▸ hpNew_ne_H)]
        rw [hpNew_eq]
        exact LinkedHeap.succPtr_alloc_self _ _
      exact isClosedInterval_singleton_iff.mpr ⟨rfl, rfl, hpNew₂, hnull_pNew⟩
    have he_new : HasElements h₂ [pNew] [item] := by
      refine HasElements.cons ?_ (hasElements_nil h₂)
      rw [LinkedHeap.readData_writeNext, hpNew_eq]
      exact LinkedHeap.readData_alloc_self _ _
    refine ⟨hwf₂, hH₂, .inr ⟨pNew, [pNew], List.cons_ne_nil _ _, ?_, ?_, hcl_new, he_new, ?_⟩⟩
    · rw [← hrear]
      exact LinkedHeap.succPtr_writeNext_self (hrear.symm ▸ hH₁) (some pNew)
    · simp [hpNew_ne_H.symm]
    · intro p
      rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff, hlive, hpNew_eq,
        List.mem_singleton]
  · rcases hnonempty with ⟨F, addrs, _, hHsucc, hHnot, hcl, helems, hlive⟩
    rcases isClosedInterval_iff.mp hcl with ⟨init, rfl, hpre, hRnull⟩
    have hpNew_eq : pNew = q.heap.nextFresh := LinkedHeap.alloc_snd _ _
    have hpNew_ne_H : pNew ≠ q.header := fun heq ↦
      LinkedHeap.not_live_nextFresh hwf (hpNew_eq ▸ heq ▸ hH)
    have hpNew_ne_R : pNew ≠ q.rear := fun heq ↦
      LinkedHeap.not_live_nextFresh hwf (hpNew_eq ▸ heq ▸ hpre.right_live)
    have hpNew_not_init : pNew ∉ init := fun hm ↦
      LinkedHeap.not_live_nextFresh hwf (hpNew_eq ▸ hpre.chain.live_mem pNew hm)
    have hR_ne_H : q.rear ≠ q.header := fun heq ↦
      hHnot (by rw [← heq]; exact List.mem_append_right _ (List.mem_singleton_self _))
    have hwf₁ : h₁.WellFormed := LinkedHeap.wellFormed_alloc hwf _
    have hwf₂ : h₂.WellFormed := LinkedHeap.wellFormed_writeNext hwf₁ _ _
    have hH₁ : h₁.Live q.header := (LinkedHeap.live_alloc_iff _ _ _).mpr (.inl hH)
    have hH₂ : h₂.Live q.header := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hH₁
    have hR₁ : h₁.Live q.rear := (LinkedHeap.live_alloc_iff _ _ _).mpr (.inl hpre.right_live)
    have hpNew₁ : h₁.Live pNew := (LinkedHeap.live_alloc_iff _ _ _).mpr (.inr hpNew_eq)
    have hpNew₂ : h₂.Live pNew := (LinkedHeap.live_writeNext_iff _ _ _ _).mpr hpNew₁
    have hchain₂ : IsChain h₂ F q.rear init := by
      refine hpre.chain.congr ?_
      intro p hp
      have hpR : p ≠ q.rear := fun heq ↦ hpre.right_not_mem (heq ▸ hp)
      have hpNew : p ≠ q.heap.nextFresh := fun heq ↦ hpNew_not_init (hpNew_eq.symm ▸ heq ▸ hp)
      rw [LinkedHeap.writeNext_mem_ne h₁ (some pNew) hpR]
      exact LinkedHeap.alloc_mem_ne q.heap _ hpNew
    have hpre_old₂ : IsPointerInterval h₂ F q.rear init :=
      ⟨hchain₂, hpre.nodup, hpre.right_not_mem,
        (LinkedHeap.live_writeNext_iff h₁ q.rear (some pNew) q.rear).mpr hR₁⟩
    have hRsucc₂ : h₂.succPtr q.rear = some pNew :=
      LinkedHeap.succPtr_writeNext_self hR₁ (some pNew)
    have hpre_new₂ : IsPointerInterval h₂ F pNew (init ++ [q.rear]) :=
      hpre_old₂.append_singleton hRsucc₂ hpNew₂ hpNew_not_init hpNew_ne_R
    have hHsucc₂ : h₂.succPtr q.header = some F := by
      rw [LinkedHeap.succPtr_writeNext_ne h₁ (some pNew) hR_ne_H.symm]
      rw [LinkedHeap.succPtr_alloc_ne q.heap _ (hpNew_eq ▸ hpNew_ne_H.symm)]
      exact hHsucc
    have hpNew_null₂ : h₂.succPtr pNew = none := by
      rw [LinkedHeap.succPtr_writeNext_ne h₁ (some pNew) hpNew_ne_R]
      rw [hpNew_eq]
      exact LinkedHeap.succPtr_alloc_self q.heap _
    have helems_old₂ : HasElements h₂ (init ++ [q.rear]) xs := by
      refine helems.imp (fun p x hpx ↦ ?_)
      have hp_live : q.heap.Live p := LinkedHeap.live_of_readData_eq_some hpx
      have hp_ne_new : p ≠ q.heap.nextFresh := fun heq ↦
        LinkedHeap.not_live_nextFresh hwf (heq ▸ hp_live)
      rw [LinkedHeap.readData_writeNext, LinkedHeap.readData_alloc_ne q.heap _ hp_ne_new]
      exact hpx
    have hdata_new : h₂.readData pNew = some item := by
      rw [LinkedHeap.readData_writeNext, hpNew_eq]
      exact LinkedHeap.readData_alloc_self q.heap _
    refine ⟨hwf₂, hH₂, .inr ⟨F, (init ++ [q.rear]) ++ [pNew],
      List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil item []), hHsucc₂, ?_,
      IsClosedInterval.mk hpre_new₂ hpNew_null₂,
      helems_old₂.append_singleton hdata_new, ?_⟩⟩
    · rw [List.mem_append, List.mem_singleton]
      rintro (hm | heq)
      · exact hHnot hm
      · exact hpNew_ne_H heq.symm
    · intro p
      dsimp only
      rw [LinkedHeap.live_writeNext_iff, LinkedHeap.live_alloc_iff, hlive, hpNew_eq]
      simp only [List.mem_append, List.mem_singleton]
      tauto

/-- Correctness and memory safety of Section 3 `headerDequeue` (`main.tex:87-95`), handling both
the singleton boundary case (`F = R`, resetting `R = H`) and the multi-element case (`F ≠ R`). -/
theorem headerDequeue_inv {α : Type u} {q : HeaderQueueState α} {x : α} {xs : List α}
    (hinv : HeaderQueueInv q (x :: xs)) :
    (headerDequeue q).2 = some x ∧ HeaderQueueInv (headerDequeue q).1 xs := by
  rcases hinv with ⟨hwf, hH, hempty | hnonempty⟩
  · exact False.elim (List.cons_ne_nil _ _ hempty.1)
  · rcases hnonempty with ⟨F, addrs, _, hHsucc, hHnot, hcl, helems, hlive⟩
    rcases isClosedInterval_iff.mp hcl with ⟨init, rfl, hpre, hRnull⟩
    unfold headerDequeue
    rw [hHsucc]
    cases hch : hpre.chain with
    | nil =>
      -- Singleton case: `F = q.rear`, `init = []`, `xs = []`, check `F = R` triggers `R = H`.
      simp only [List.nil_append] at helems hHnot hlive
      obtain ⟨hdata, hnil⟩ := hasElements_cons_iff.mp helems
      have hxs : xs = [] := hasElements_nil_left_iff.mp hnil
      subst hxs
      have hF_ne_H : q.rear ≠ q.header := fun heq ↦ hHnot (heq ▸ List.mem_singleton_self _)
      have hwf₁ := LinkedHeap.wellFormed_writeNext hwf q.header (q.heap.succPtr q.rear)
      have hwf₂ := LinkedHeap.wellFormed_free hwf₁ q.rear
      have hH₁ : (q.heap.writeNext q.header (q.heap.succPtr q.rear)).Live q.header :=
        (LinkedHeap.live_writeNext_iff q.heap q.header (q.heap.succPtr q.rear) q.header).mpr hH
      have hH₂ := (LinkedHeap.live_free_iff _ q.rear q.header).mpr ⟨hH₁, hF_ne_H.symm⟩
      refine ⟨hdata, hwf₂, hH₂, .inl ⟨rfl, by simp, ?_, ?_⟩⟩
      · rw [LinkedHeap.succPtr_free_ne _ hF_ne_H.symm]
        rw [LinkedHeap.succPtr_writeNext_self hH]
        exact hRnull
      · intro u
        rw [LinkedHeap.live_free_iff, LinkedHeap.live_writeNext_iff, hlive, List.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact False.elim (hne rfl)
        · rintro rfl
          exact ⟨.inl rfl, hF_ne_H.symm⟩
    | cons hp hFsucc hch' =>
      rename_i qNext rest
      -- Multi-element case: `F ≠ q.rear`, `init = F :: rest`, `xs ≠ []`, `R` unchanged.
      simp only [List.cons_append] at helems hHnot hlive
      obtain ⟨hdata, helems'⟩ := hasElements_cons_iff.mp helems
      have hF_ne_R : F ≠ q.rear := fun heq ↦ hpre.right_not_mem (heq ▸ List.mem_cons_self ..)
      have hF_ne_H : F ≠ q.header := fun heq ↦ hHnot (heq ▸ List.mem_cons_self ..)
      have hF_not_rest : F ∉ rest := (List.nodup_cons.mp hpre.nodup).1
      have hnd' := (List.nodup_cons.mp hpre.nodup).2
      have hR_not_rest : q.rear ∉ rest := fun hm ↦ hpre.right_not_mem (List.mem_cons_of_mem _ hm)
      have hH_not_rest : q.header ∉ rest ++ [q.rear] :=
        fun hm ↦ hHnot (List.mem_cons_of_mem _ hm)
      have hxs_ne : xs ≠ [] := by
        intro hnil
        subst hnil
        have := helems'.length_eq
        simp at this
      have hwf₁ := LinkedHeap.wellFormed_writeNext hwf q.header (q.heap.succPtr F)
      have hwf₂ := LinkedHeap.wellFormed_free hwf₁ F
      have hH₁ : (q.heap.writeNext q.header (q.heap.succPtr F)).Live q.header :=
        (LinkedHeap.live_writeNext_iff q.heap q.header (q.heap.succPtr F) q.header).mpr hH
      have hH₂ := (LinkedHeap.live_free_iff _ F q.header).mpr ⟨hH₁, hF_ne_H.symm⟩
      have hmem_agree : ∀ u, u ∈ rest ∨ u = q.rear →
          ((q.heap.writeNext q.header (q.heap.succPtr F)).free F).mem u = q.heap.mem u := by
        intro u hu
        have huF : u ≠ F := by
          rcases hu with hm | rfl
          · exact fun heq ↦ hF_not_rest (heq ▸ hm)
          · exact hF_ne_R.symm
        have huH : u ≠ q.header := by
          rcases hu with hm | rfl
          · exact fun heq ↦ hH_not_rest (List.mem_append_left _ (heq ▸ hm))
          · exact fun heq ↦
              hH_not_rest (List.mem_append_right _ (heq ▸ List.mem_singleton_self _))
        rw [LinkedHeap.free_mem_ne _ huF, LinkedHeap.writeNext_mem_ne _ _ huH]
      have hpre₂ : IsPointerInterval
          ((q.heap.writeNext q.header (q.heap.succPtr F)).free F) qNext q.rear rest :=
        (IsPointerInterval.mk hch' hnd' hR_not_rest hpre.right_live).congr hmem_agree
      have hRnull₂ : ((q.heap.writeNext q.header (q.heap.succPtr F)).free F).succPtr q.rear =
          none := by
        obtain ⟨nR, hnR⟩ := LinkedHeap.mem_eq_some_of_live hpre.right_live
        have hnR₂ : ((q.heap.writeNext q.header (q.heap.succPtr F)).free F).mem q.rear =
            some nR := (hmem_agree q.rear (.inr rfl)).trans hnR
        rw [LinkedHeap.succPtr_of_mem_eq_some hnR₂]
        rwa [LinkedHeap.succPtr_of_mem_eq_some hnR] at hRnull
      have helems₂ : HasElements ((q.heap.writeNext q.header (q.heap.succPtr F)).free F)
          (rest ++ [q.rear]) xs := by
        refine helems'.congr ?_
        intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        exact hmem_agree u hu
      refine ⟨hdata, hwf₂, hH₂, .inr ⟨qNext, rest ++ [q.rear], hxs_ne, ?_, hH_not_rest,
        ?_, helems₂, ?_⟩⟩
      · rw [LinkedHeap.succPtr_free_ne _ hF_ne_H.symm]
        rw [LinkedHeap.succPtr_writeNext_self hH]
        exact hFsucc
      · simp only [hF_ne_R, ↓reduceIte]
        exact IsClosedInterval.mk hpre₂ hRnull₂
      · intro u
        rw [LinkedHeap.live_free_iff, LinkedHeap.live_writeNext_iff, hlive, List.mem_cons]
        constructor
        · rintro ⟨rfl | rfl | hm, hne⟩
          · exact .inl rfl
          · exact False.elim (hne rfl)
          · exact .inr hm
        · rintro (rfl | hm)
          · exact ⟨.inl rfl, hF_ne_H.symm⟩
          · have huF : u ≠ F := by
              rw [List.mem_append, List.mem_singleton] at hm
              rcases hm with hm | rfl
              · exact fun heq ↦ hF_not_rest (heq ▸ hm)
              · exact hF_ne_R.symm
            exact ⟨.inr (.inr hm), huF⟩

/-- **Necessity of the boundary check `if (F == R) R = H`** (Section 3, `main.tex:83, 92-93`,
and Section 4, `main.tex:132-142`): on any 1-element header-node queue, omitting the check
leaves `R` pointing to the freed node (`¬ q'.heap.Live q'.rear`) and violates `HeaderQueueInv`
for every sequence `xs'`. -/
theorem headerDequeueNoCheck_dangling_rear {α : Type u} {q : HeaderQueueState α} {x : α}
    (hinv : HeaderQueueInv q [x]) :
    let q' := (headerDequeueNoCheck q).1
    q'.rear = q.rear ∧ ¬ q'.heap.Live q'.rear ∧ ∀ xs', ¬ HeaderQueueInv q' xs' := by
  rcases hinv with ⟨_, _, hempty | hnonempty⟩
  · exact False.elim (List.cons_ne_nil _ _ hempty.1)
  · rcases hnonempty with ⟨F, addrs, _, hHsucc, _, hcl, helems, _⟩
    have hlen : addrs.length = 1 := helems.length_eq
    cases addrs with
    | nil => simp at hlen
    | cons a l =>
      cases l with
      | cons _ _ => simp at hlen
      | nil =>
        have hsing := isClosedInterval_singleton_iff.mp hcl
        rcases hsing with ⟨hFa, hRa, _, _⟩
        dsimp only [headerDequeueNoCheck]
        rw [hHsucc]
        have hdangling :
            ¬ ((q.heap.writeNext q.header (q.heap.succPtr F)).free F).Live q.rear := by
          rw [hRa, ← hFa]
          exact LinkedHeap.not_live_free_self _ F
        refine ⟨rfl, hdangling, ?_⟩
        intro xs' hinv'
        rcases hinv' with ⟨_, hH', hempty' | hnonempty'⟩
        · rcases hempty' with ⟨_, hrear', _, _⟩
          exact hdangling (hrear'.symm ▸ hH')
        · rcases hnonempty' with ⟨_, _, _, _, _, hcl', _, _⟩
          exact hdangling hcl'.rear_live

/-! ### `Cslib.DataStructure.Refinement` for the Section 3 header-node queue -/

/-- Transition specification of the Section 3 header-node queue over `QueueOp α`. -/
abbrev headerQueueMachineSpec (α : Type) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := HeaderQueueState α) (Op := QueueOp α) (Result := fun
    | .enqueue _ => Unit
    | .dequeue => Option α)
    (fun q o ↦ match o with
      | .enqueue x => (headerEnqueue q x, ())
      | .dequeue => headerDequeue q)

/-- Exact `Cslib.DataStructure.Refinement` showing the Section 3 header-node queue realizes
`stlQueueSpec α` (matching `Cslib.DataStructure.Queue.queue α` on all valid operations). -/
def headerQueueRefinement (α : Type) :
    Refinement (stlQueueSpec α) (headerQueueMachineSpec α) :=
  Refinement.ofFn
    (methods := fun o ↦ .liftBind o fun a ↦ .pure a)
    (inv := fun q ↦ ∃ xs, HeaderQueueInv q xs)
    (abs := readHeaderSeq)
    (valid := fun o _ _ ↦ by
      cases o <;> simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory])
    (correct := by
      intro q o ⟨xs, hinv⟩ hvalid
      have habs : readHeaderSeq q = xs := readHeaderSeq_eq_of_inv hinv
      cases o with
      | enqueue x =>
        have hinv' := headerEnqueue_inv hinv x
        have habs' := readHeaderSeq_eq_of_inv hinv'
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
          StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs']
        exact ⟨trivial, xs ++ [x], hinv'⟩
      | dequeue =>
        cases xs with
        | nil =>
          simp [habs] at hvalid
        | cons y ys =>
          obtain ⟨hval, hinv'⟩ := headerDequeue_inv hinv
          have habs' := readHeaderSeq_eq_of_inv hinv'
          simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
            StateTransitionSpec.runClient, StateTransitionSpec.stepFn, habs, habs', hval]
          exact ⟨rfl, ys, hinv'⟩)

/-! ### Concrete Figure `singly_linked_queue` and non-vacuity witnesses -/

/-- Concrete construction of $Q = (0, 1, 2)$ in Figure `singly_linked_queue` (`main.tex:68-81`),
along with its invariant and demonstration that unchecked dequeue on the final element leaves
a dangling rear pointer. -/
theorem headerQueue_example_012 :
    let q0 : HeaderQueueState ℕ := headerInit
    let q1 := headerEnqueue q0 0
    let q2 := headerEnqueue q1 1
    let q3 := headerEnqueue q2 2
    HeaderQueueInv q3 [0, 1, 2] ∧
      readHeaderSeq q3 = [0, 1, 2] ∧
      let r1 := headerDequeue q3
      let r2 := headerDequeue r1.1
      r1.2 = some 0 ∧ r2.2 = some 1 ∧ HeaderQueueInv r2.1 [2] ∧
        ¬ (headerDequeueNoCheck r2.1).1.heap.Live (headerDequeueNoCheck r2.1).1.rear := by
  have h0 : HeaderQueueInv (headerInit : HeaderQueueState ℕ) [] := headerInit_inv
  have h1 := headerEnqueue_inv h0 0
  have h2 := headerEnqueue_inv h1 1
  have h3 := headerEnqueue_inv h2 2
  obtain ⟨hv1, hd1⟩ := headerDequeue_inv h3
  obtain ⟨hv2, hd2⟩ := headerDequeue_inv hd1
  have hbad := headerDequeueNoCheck_dangling_rear hd2
  exact ⟨h3, readHeaderSeq_eq_of_inv h3, hv1, hv2, hd2, hbad.2.1⟩

end Papers.arxiv_2105_08116
