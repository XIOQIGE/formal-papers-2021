module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03605.EdgeRemovalEmbeddingCore

/-!
# Section 4 Core: Typed Event-Removal Gadget LTS and Lemmas

This module formalizes the typed LTS and core correctness lemmas of Section 4 of Devillers and
Tredup (`arXiv:2112.03605`):

* `EvState`, `EvEvent`, `evDetLTS`: for each `i < m`, path gadget `T_i` (`m_i + 3` states) and
  cycle gadget `D_i` (`m_i` states), connected from `init` by unique root events `u_{i,k}` and
  `v_{i,k}`.
* **Lemma `lem:event_removal_essp_or_ssp_implies_hs`**: any event removal `B` having SSP or ESSP
  yields an explicit hitting set `Z` of size `≤ |E \ E'|` (unconditionally, with no WLOG
  reinsertion).
* **Lemma `lem:event_removal_hs_implies_essp_and_ssp`**: any hitting set `Z` yields a reachable
  event removal `B` removing exactly `|Z|` events (`var r` for `r ∈ Z`) that has both SSP and
  ESSP.

## Main definitions

* `EvState`, `EvEvent`, `evDetLTS`: typed states, events, and deterministic LTS of Section 4.
* `mkEvRegion`: region builder on sub-LTSs of `evDetLTS`.

## Main results

* `event_removal_essp_or_ssp_implies_hs`: **Lemma `lem:event_removal_essp_or_ssp_implies_hs`**.
* `event_removal_hs_implies_essp_and_ssp`: **Lemma `lem:event_removal_hs_implies_essp_and_ssp`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset

/-! ### Typed Section 4 gadget LTS -/

/-- States of the Section 4 event-removal gadget LTS `A`. -/
inductive EvState (n : ℕ) (Cs : List (List ℕ)) : Type where
  | init
  | t (i : Fin Cs.length) (k : Fin (Cs[i.1].length + 3))
  | d (i : Fin Cs.length) (k : Fin (Cs[i.1].length))
  deriving DecidableEq

/-- Events of the Section 4 event-removal gadget LTS `A`. -/
inductive EvEvent (n : ℕ) (Cs : List (List ℕ)) : Type where
  | var (r : Fin n)
  | kEv (i : Fin Cs.length)
  | u (i : Fin Cs.length) (k : Fin (Cs[i.1].length + 3))
  | v (i : Fin Cs.length) (k : Fin (Cs[i.1].length))
  deriving DecidableEq

instance (n : ℕ) (Cs : List (List ℕ)) : Finite (EvState n Cs) := by
  let enc : EvState n Cs →
      Unit ⊕ (Σ i : Fin Cs.length, Fin (Cs[i.1].length + 3)) ⊕
        (Σ i : Fin Cs.length, Fin (Cs[i.1].length))
    | .init => Sum.inl ()
    | .t i k => Sum.inr (Sum.inl ⟨i, k⟩)
    | .d i k => Sum.inr (Sum.inr ⟨i, k⟩)
  exact Finite.of_injective enc fun x y h => by
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
      reduceCtorEq] at h
    · rfl
    · rcases h with ⟨rfl, h'⟩; simp only [heq_eq_eq] at h'; subst h'; rfl
    · rcases h with ⟨rfl, h'⟩; simp only [heq_eq_eq] at h'; subst h'; rfl

instance (n : ℕ) (Cs : List (List ℕ)) : Finite (EvEvent n Cs) := by
  let enc : EvEvent n Cs →
      Fin n ⊕ Fin Cs.length ⊕ (Σ i : Fin Cs.length, Fin (Cs[i.1].length + 3)) ⊕
        (Σ i : Fin Cs.length, Fin (Cs[i.1].length))
    | .var r => Sum.inl r
    | .kEv i => Sum.inr (Sum.inl i)
    | .u i k => Sum.inr (Sum.inr (Sum.inl ⟨i, k⟩))
    | .v i k => Sum.inr (Sum.inr (Sum.inr ⟨i, k⟩))
  exact Finite.of_injective enc fun x y h => by
    cases x <;> cases y <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
      reduceCtorEq] at h
    · exact congrArg EvEvent.var h
    · exact congrArg EvEvent.kEv h
    · rcases h with ⟨rfl, h'⟩; simp only [heq_eq_eq] at h'; subst h'; rfl
    · rcases h with ⟨rfl, h'⟩; simp only [heq_eq_eq] at h'; subst h'; rfl

/-- The `k`-th event along path gadget `T_i` (`0 ≤ k < m_i + 2`):
`k = 0 ↦ k_i`, `1 ≤ k ≤ m_i ↦ var(C_i[k - 1])`, `k = m_i + 1 ↦ k_i`. -/
@[expose] def evTStepEvent {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : ℕ) (_hk : k < Cs[i.1].length + 2) : EvEvent n Cs :=
  if hk0 : k = 0 then .kEv i
  else if hkm : k < Cs[i.1].length + 1 then
    .var ⟨Cs[i.1][k - 1]'(by omega),
      (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem _)⟩
  else .kEv i

theorem evTStepEvent_eq_dite {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : ℕ) (hk : k < Cs[i.1].length + 2) :
    evTStepEvent hbd i k hk =
      if hk0 : k = 0 then .kEv i
      else if hkm : k < Cs[i.1].length + 1 then
        .var ⟨Cs[i.1][k - 1]'(by omega),
          (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem _)⟩
      else .kEv i :=
  rfl

/-- The event leaving `d(i, k)` around cycle `D_i`: `var(C_i[k])`. -/
@[expose] def evDStepEvent {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : Fin Cs[i.1].length) : EvEvent n Cs :=
  .var ⟨Cs[i.1][k.1]'k.2, (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem k.2)⟩

theorem evDStepEvent_eq {n : ℕ} {Cs : List (List ℕ)}
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : Fin Cs[i.1].length) :
    evDStepEvent hbd i k =
      .var ⟨Cs[i.1][k.1]'k.2, (hbd Cs[i.1] (List.getElem_mem i.2)).2 _ (List.getElem_mem k.2)⟩ :=
  rfl

/-- The Section 4 deterministic LTS `A`. -/
@[expose] def evDetLTS (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) :
    DetLTS (EvState n Cs) (EvEvent n Cs) where
  init := .init
  delta s e :=
    match s with
    | .init =>
      match e with
      | .u i k => some (.t i k)
      | .v i k => some (.d i k)
      | _ => none
    | .t i k =>
      if hk : k.1 < Cs[i.1].length + 2 then
        if e = evTStepEvent hbd i k.1 hk then some (.t i ⟨k.1 + 1, by omega⟩) else none
      else none
    | .d i k =>
      if e = evDStepEvent hbd i k then
        some (.d i ⟨(k.1 + 1) % Cs[i.1].length,
          Nat.mod_lt _ (hbd Cs[i.1] (List.getElem_mem i.2)).1⟩)
      else none

theorem evDetLTS_delta_init (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) (e : EvEvent n Cs) :
    (evDetLTS n Cs hbd).delta .init e =
      match e with
      | .u i k => some (.t i k)
      | .v i k => some (.d i k)
      | _ => none :=
  rfl

theorem evDetLTS_delta_t (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : Fin (Cs[i.1].length + 3)) (e : EvEvent n Cs) :
    (evDetLTS n Cs hbd).delta (.t i k) e =
      if hk : k.1 < Cs[i.1].length + 2 then
        if e = evTStepEvent hbd i k.1 hk then some (.t i ⟨k.1 + 1, by omega⟩) else none
      else none :=
  rfl

theorem evDetLTS_delta_d (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n)
    (i : Fin Cs.length) (k : Fin Cs[i.1].length) (e : EvEvent n Cs) :
    (evDetLTS n Cs hbd).delta (.d i k) e =
      if e = evDStepEvent hbd i k then
        some (.d i ⟨(k.1 + 1) % Cs[i.1].length,
          Nat.mod_lt _ (hbd Cs[i.1] (List.getElem_mem i.2)).1⟩)
      else none :=
  rfl

theorem evDetLTS_isReachable (n : ℕ) (Cs : List (List ℕ))
    (hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n) :
    (evDetLTS n Cs hbd).IsReachable := by
  intro s
  cases s with
  | init => exact ⟨[], (evDetLTS n Cs hbd).path_refl _⟩
  | t i k => exact ⟨[.u i k], (evDetLTS n Cs hbd).path_single rfl⟩
  | d i k => exact ⟨[.v i k], (evDetLTS n Cs hbd).path_single rfl⟩

/-! ### Lemma `lem:event_removal_essp_or_ssp_implies_hs` -/

/-- Explicit predicate: at least one dedicated event of gadget pair `(T_i, D_i)` (`k_i`, some
`u_{i,k}`, or some `v_{i,k}`) was removed from `B`. -/
@[expose] def evGadgetLost {n : ℕ} {Cs : List (List ℕ)}
    {hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n}
    (B : SubLTS (evDetLTS n Cs hbd)) (i : Fin Cs.length) : Prop :=
  EvEvent.kEv i ∈ B.removedEvents ∨
  (∃ k, EvEvent.u i k ∈ B.removedEvents) ∨
  (∃ k, EvEvent.v i k ∈ B.removedEvents)

/-- **Lemma `lem:event_removal_essp_or_ssp_implies_hs`**: For ANY event removal `B` of `evDetLTS`
having SSP or ESSP, the set `Z` consisting of every removed variable `var r` together with the
first element `C_i[0]` of every gadget `(T_i, D_i)` that lost a dedicated event (`k_i`, `u_{i,k}`,
or `v_{i,k}`) is a hitting set of `H` satisfying `Z.card ≤ B.removedEvents.ncard` unconditionally.
-/
theorem event_removal_essp_or_ssp_implies_hs {H : HittingSetSystem} (_hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {B : SubLTS (evDetLTS H.numElements (cleanHSSets H) hbd)}
    (hBev : B.IsEventRemoval)
    (hsep : B.toDetLTS.HasSSP ∨ B.toDetLTS.HasESSP) :
    ∃ Z : Finset ℕ, Z ⊆ Finset.range H.numElements ∧
      (∀ r (hr : r < H.numElements), r ∈ Z ↔
        EvEvent.var ⟨r, hr⟩ ∈ B.removedEvents ∨
        ∃ i : Fin (cleanHSSets H).length,
          (cleanHSSets H)[i.1][0]'(hbd _ (List.getElem_mem i.2)).1 = r ∧ evGadgetLost B i) ∧
      H.IsHittingSet Z ∧ Z.card ≤ B.removedEvents.ncard := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let Z : Finset ℕ := (Finset.range n).filter fun r =>
    if hr : r < n then
      EvEvent.var ⟨r, hr⟩ ∈ B.removedEvents ∨
      ∃ i : Fin Cs.length, Cs[i.1][0]'(hbd _ (List.getElem_mem i.2)).1 = r ∧ evGadgetLost B i
    else false
  have hZmem : ∀ r (hr : r < n), r ∈ Z ↔
      EvEvent.var ⟨r, hr⟩ ∈ B.removedEvents ∨
      ∃ i : Fin Cs.length, Cs[i.1][0]'(hbd _ (List.getElem_mem i.2)).1 = r ∧ evGadgetLost B i := by
    intro r hr; simp [Z, hr]
  -- Unconditional injection `Z → B.removedEvents` proving `Z.card ≤ B.removedEvents.ncard`.
  have hZcard : Z.card ≤ B.removedEvents.ncard := by
    have hex_ev : ∀ r : Z, ∃ e ∈ B.removedEvents,
        (∃ hr : r.1 < n, e = EvEvent.var ⟨r.1, hr⟩) ∨
        ∃ i : Fin Cs.length, Cs[i.1][0]'(hbd _ (List.getElem_mem i.2)).1 = r.1 ∧
          (e = .kEv i ∨ (∃ k, e = .u i k) ∨ (∃ k, e = .v i k)) := by
      rintro ⟨r, hrZ⟩
      have hr : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hrZ).1
      rcases (hZmem r hr).mp hrZ with hvar | ⟨i, hi0, hgl⟩
      · exact ⟨.var ⟨r, hr⟩, hvar, Or.inl ⟨hr, rfl⟩⟩
      · rcases hgl with hk | ⟨k, hu⟩ | ⟨k, hv⟩
        · exact ⟨.kEv i, hk, Or.inr ⟨i, hi0, Or.inl rfl⟩⟩
        · exact ⟨.u i k, hu, Or.inr ⟨i, hi0, Or.inr (Or.inl ⟨k, rfl⟩)⟩⟩
        · exact ⟨.v i k, hv, Or.inr ⟨i, hi0, Or.inr (Or.inr ⟨k, rfl⟩)⟩⟩
    choose g hg_mem hg_tag using hex_ev
    have hinj : Function.Injective g := by
      intro r₁ r₂ heq
      have ht1 := hg_tag r₁
      have ht2 := hg_tag r₂
      apply Subtype.ext
      rcases ht1 with ⟨_, h1⟩ | ⟨i₁, hi₁, h1⟩ <;> rcases ht2 with ⟨_, h2⟩ | ⟨i₂, hi₂, h2⟩
      · rw [h1, h2] at heq; simp only [EvEvent.var.injEq, Fin.mk.injEq] at heq; exact heq
      · rcases h2 with h2 | ⟨k, h2⟩ | ⟨k, h2⟩ <;> (rw [h1, h2] at heq; cases heq)
      · rcases h1 with h1 | ⟨k, h1⟩ | ⟨k, h1⟩ <;> (rw [h1, h2] at heq; cases heq)
      · have hi : i₁ = i₂ := by
          rcases h1 with h1 | ⟨k₁, h1⟩ | ⟨k₁, h1⟩ <;> rcases h2 with h2 | ⟨k₂, h2⟩ | ⟨k₂, h2⟩ <;>
            rw [h1, h2] at heq <;>
            first
            | exact EvEvent.kEv.inj heq
            | (simp only [EvEvent.u.injEq] at heq; exact heq.1)
            | (simp only [EvEvent.v.injEq] at heq; exact heq.1)
            | cases heq
        subst hi; exact hi₁.symm.trans hi₂
    have hle : (Set.range g).ncard ≤ B.removedEvents.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hg_mem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = Z.card := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  refine ⟨Z, Finset.filter_subset _ _, hZmem,
    ⟨fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩, hZcard⟩
  -- Show `Z` hits every `M ∈ H.sets`.
  intro M hM
  obtain ⟨i_idx, hi_lt, hi_eq⟩ := List.getElem_of_mem hM
  have hiC : i_idx < Cs.length := by simpa [Cs, cleanHSSets_eq_map] using hi_lt
  let i : Fin Cs.length := ⟨i_idx, hiC⟩
  have hC_eq : Cs[i.1] = (List.range n).filter fun y => M.contains y := by
    simp only [Cs, cleanHSSets_eq_map, i, List.getElem_map, hi_eq, n]
  have hm1 : 1 ≤ Cs[i.1].length := (hbd _ (List.getElem_mem i.2)).1
  by_cases hgl : evGadgetLost B i
  · let r0 := Cs[i.1][0]'hm1
    have hr0_lt : r0 < n := (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hm1)
    have hr0Z : r0 ∈ Z := (hZmem r0 hr0_lt).mpr (Or.inr ⟨i, rfl, hgl⟩)
    have hr0M : r0 ∈ M := by
      have hmem : r0 ∈ Cs[i.1] := List.getElem_mem hm1
      rw [hC_eq] at hmem; exact ((mem_cleanHSSets_iff H M r0).mp hmem).2
    exact ⟨r0, hr0Z, hr0M⟩
  · -- All dedicated events `k_i`, `u(i, k)`, `v(i, k)` survive in `B`!
    by_contra hnot_hit
    push Not at hnot_hit
    have hk_in : EvEvent.kEv i ∈ B.events := by
      by_contra hne; exact hgl (Or.inl hne)
    have hu_in : ∀ k, EvEvent.u i k ∈ B.events := fun k => by
      by_contra hne; exact hgl (Or.inr (Or.inl ⟨k, hne⟩))
    have hv_in : ∀ k, EvEvent.v i k ∈ B.events := fun k => by
      by_contra hne; exact hgl (Or.inr (Or.inr ⟨k, hne⟩))
    have hvar_in : ∀ (q : ℕ) (hq : q < Cs[i.1].length),
        EvEvent.var ⟨Cs[i.1][q]'hq, (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩ ∈
          B.events := by
      intro q hq
      let r := Cs[i.1][q]'hq
      have hr_lt : r < n := (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)
      have hrM : r ∈ M := by
        have hmem : r ∈ Cs[i.1] := List.getElem_mem hq
        rw [hC_eq] at hmem; exact ((mem_cleanHSSets_iff H M r).mp hmem).2
      by_contra hne
      have hrZ : r ∈ Z := (hZmem r hr_lt).mpr (Or.inl hne)
      exact hnot_hit r hrZ hrM
    -- All `T_i` edges and `D_i` edges survive in `B` by `hBev.2`.
    have hT_edge : ∀ (q : ℕ) (hq : q < Cs[i.1].length),
        B.HasEdge (.t i ⟨q + 1, by dsimp only [Cs] at hq ⊢; omega⟩)
          (.var ⟨Cs[i.1][q]'hq,
            (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩)
          (.t i ⟨q + 2, by dsimp only [Cs] at hq ⊢; omega⟩) := by
      intro q hq
      rw [hBev.2 _ (hvar_in q hq)]
      have hk' : q + 1 < (cleanHSSets H)[i.1].length + 2 := by dsimp only [Cs] at hq; omega
      have hstep : evTStepEvent hbd i (q + 1) hk' =
          .var ⟨(cleanHSSets H)[i.1][q]'hq,
            (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩ := by
        dsimp only [evTStepEvent]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, show q + 1 < (cleanHSSets H)[i.1].length + 1 by
          dsimp only [Cs] at hq; omega, Nat.add_sub_cancel]
      rw [DetLTS.hasEdge_iff]
      dsimp only [evDetLTS, Cs]
      simp only [hk', ↓reduceDIte, hstep, ↓reduceIte]
    have hTk_end : B.HasEdge (.t i ⟨Cs[i.1].length + 1, by dsimp only [Cs]; omega⟩) (.kEv i)
        (.t i ⟨Cs[i.1].length + 2, by dsimp only [Cs]; omega⟩) := by
      rw [hBev.2 _ hk_in]
      have hk' : (cleanHSSets H)[i.1].length + 1 < (cleanHSSets H)[i.1].length + 2 := by omega
      have hstep : evTStepEvent hbd i ((cleanHSSets H)[i.1].length + 1) hk' = .kEv i := by
        dsimp only [evTStepEvent]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, lt_irrefl]
      rw [DetLTS.hasEdge_iff]
      dsimp only [evDetLTS, Cs]
      simp only [hk', ↓reduceDIte, hstep, ↓reduceIte]
    have hD_edge : ∀ (q : ℕ) (hq : q < Cs[i.1].length),
        B.HasEdge (.d i ⟨q, hq⟩)
          (.var ⟨Cs[i.1][q]'hq,
            (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩)
          (.d i ⟨(q + 1) % Cs[i.1].length, Nat.mod_lt _ hm1⟩) := by
      intro q hq
      rw [hBev.2 _ (hvar_in q hq)]
      rw [DetLTS.hasEdge_iff]
      dsimp only [evDetLTS, evDStepEvent, Cs]
      simp only [↓reduceIte]
    have ht1_st : EvState.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩ ∈ B.states :=
      (B.delta_mem _ _ _ (hT_edge 0 hm1)).1
    have htm_st : EvState.t i ⟨Cs[i.1].length + 1, by dsimp only [Cs]; omega⟩ ∈ B.states :=
      (B.delta_mem _ _ _ hTk_end).1
    -- Obtain a region `R` separating `t(i, 1)` from `t(i, m_i + 1)` (from either SSP or ESSP).
    have hex_R : ∃ R : Region B.toDetLTS,
        R.sup ⟨.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩, ht1_st⟩ ≠
          R.sup ⟨.t i ⟨Cs[i.1].length + 1, by dsimp only [Cs]; omega⟩, htm_st⟩ := by
      rcases hsep with hSSP | hESSP
      · have hne : (⟨EvState.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩, ht1_st⟩ : B.states) ≠
            ⟨EvState.t i ⟨Cs[i.1].length + 1, by dsimp only [Cs]; omega⟩, htm_st⟩ := by
          intro h
          have hv : (1 : ℕ) = Cs[i.1].length + 1 := by
            have hv0 := congrArg Subtype.val h
            simp only [EvState.t.injEq, true_and, heq_eq_eq, Fin.mk.injEq] at hv0
            exact hv0
          dsimp only [Cs] at hm1 hv; omega
        exact hSSP _ _ hne
      · have hno : B.toDetLTS.NotOccurs ⟨.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩, ht1_st⟩
            ⟨.kEv i, hk_in⟩ := by
          rw [SubLTS.toDetLTS_notOccurs_iff, Option.eq_none_iff_forall_ne_some]
          intro s' hs'
          have hA : (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge
              (.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩) (.kEv i) s' :=
            (hBev.2 _ hk_in _ _).mp hs'
          have hk' : 1 < (cleanHSSets H)[i.1].length + 2 := by dsimp only [Cs] at hm1; omega
          have hstep : evTStepEvent hbd i 1 hk' =
              .var ⟨(cleanHSSets H)[i.1][0]'hm1,
                (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hm1)⟩ := by
            dsimp only [evTStepEvent]
            simp only [one_ne_zero, ↓reduceDIte,
              show 1 < (cleanHSSets H)[i.1].length + 1 by dsimp only [Cs] at hm1; omega]
          rw [DetLTS.hasEdge_iff] at hA
          dsimp only [evDetLTS, Cs] at hA
          simp [hk', hstep] at hA
        obtain ⟨R, hR⟩ := hESSP ⟨.kEv i, hk_in⟩
          ⟨.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩, ht1_st⟩ hno
        have htr' : B.toDetLTS.HasEdge
            ⟨.t i ⟨Cs[i.1].length + 1, by dsimp only [Cs]; omega⟩, htm_st⟩
            ⟨.kEv i, hk_in⟩
            ⟨.t i ⟨Cs[i.1].length + 2, by dsimp only [Cs]; omega⟩,
              (B.delta_mem _ _ _ hTk_end).2.2⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr hTk_end
        have hle := R.edge_le _ _ _ htr'
        exact ⟨R, by omega⟩
    obtain ⟨R, hR⟩ := hex_R
    -- Define the sum of variable effects over `0 ≤ q < k`.
    let effSum : ℕ → ℤ := fun k =>
      ∑ q ∈ Finset.range k,
        if hq : q < Cs[i.1].length then
          R.effect ⟨.var ⟨Cs[i.1][q]'hq,
            (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩, hvar_in q hq⟩
        else 0
    -- Walk along `D_i`: after `Cs[i].length` steps we return to `d(i, 0)`, so `effSum m_i = 0`.
    have hd0_st : EvState.d i ⟨0, hm1⟩ ∈ B.states := (B.delta_mem _ _ _ (hD_edge 0 hm1)).1
    have hD_walk : ∀ (k : ℕ) (hk : k ≤ Cs[i.1].length)
        (hk_st : EvState.d i ⟨k % Cs[i.1].length, Nat.mod_lt _ hm1⟩ ∈ B.states),
        (R.sup ⟨.d i ⟨k % Cs[i.1].length, Nat.mod_lt _ hm1⟩, hk_st⟩ : ℤ) =
          (R.sup ⟨.d i ⟨0, hm1⟩, hd0_st⟩ : ℤ) + effSum k := by
      intro k
      induction k with
      | zero =>
        intro _ hk_st
        simp only [effSum, Finset.range_zero, Finset.sum_empty, add_zero, Nat.zero_mod]
      | succ k ih =>
        intro hk hk_st
        have hq : k < Cs[i.1].length := by omega
        have htr := hD_edge k hq
        have hm := B.delta_mem _ _ _ htr
        have hkmod : k % Cs[i.1].length = k := Nat.mod_eq_of_lt hq
        have hk_prev : EvState.d i ⟨k % Cs[i.1].length, Nat.mod_lt _ hm1⟩ ∈ B.states := by
          simpa [hkmod] using hm.1
        have htr' : B.toDetLTS.HasEdge
            ⟨.d i ⟨k % Cs[i.1].length, Nat.mod_lt _ hm1⟩, hk_prev⟩
            ⟨.var ⟨Cs[i.1][k]'hq, (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩,
              hvar_in k hq⟩
            ⟨.d i ⟨(k + 1) % Cs[i.1].length, Nat.mod_lt _ hm1⟩, hk_st⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff]
          simpa [hkmod] using htr
        have hle := R.edge_le _ _ _ htr'
        have heq := R.edge_eq _ _ _ htr'
        have ih' := ih (by omega) hk_prev
        have hsum_succ : effSum (k + 1) = effSum k +
            R.effect ⟨.var ⟨Cs[i.1][k]'hq,
              (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩, hvar_in k hq⟩ := by
          simp only [effSum, Finset.sum_range_succ, hq, ↓reduceDIte]
        simp only [Region.effect_eq] at hsum_succ ⊢
        omega
    have heff_zero : effSum Cs[i.1].length = 0 := by
      have hd_end_st : EvState.d i ⟨Cs[i.1].length % Cs[i.1].length, Nat.mod_lt _ hm1⟩ ∈
          B.states := by simpa [Nat.mod_self] using hd0_st
      have hD_end := hD_walk Cs[i.1].length le_rfl hd_end_st
      have hsame : (⟨EvState.d i ⟨Cs[i.1].length % Cs[i.1].length, Nat.mod_lt _ hm1⟩,
          hd_end_st⟩ : B.states) = ⟨.d i ⟨0, hm1⟩, hd0_st⟩ :=
        Subtype.ext (congrArg (EvState.d i) (Fin.ext (Nat.mod_self _)))
      rw [hsame] at hD_end
      omega
    -- Walk along `T_i`: `R.sup t(i, m_i + 1) = R.sup t(i, 1) + effSum m_i = R.sup t(i, 1)`.
    have hT_walk : ∀ (k : ℕ) (hk : k ≤ Cs[i.1].length)
        (hk_st : EvState.t i ⟨k + 1, by dsimp only [Cs] at hk ⊢; omega⟩ ∈ B.states),
        (R.sup ⟨.t i ⟨k + 1, by dsimp only [Cs] at hk ⊢; omega⟩, hk_st⟩ : ℤ) =
          (R.sup ⟨.t i ⟨1, by dsimp only [Cs] at hm1 ⊢; omega⟩, ht1_st⟩ : ℤ) + effSum k := by
      intro k
      induction k with
      | zero =>
        intro _ hk_st
        simp only [effSum, Finset.range_zero, Finset.sum_empty, add_zero, Nat.zero_add]
      | succ k ih =>
        intro hk hk_st
        have hq : k < Cs[i.1].length := by omega
        have htr := hT_edge k hq
        have hm := B.delta_mem _ _ _ htr
        have htr' : B.toDetLTS.HasEdge ⟨.t i ⟨k + 1, by dsimp only [Cs] at hk ⊢; omega⟩, hm.1⟩
            ⟨.var ⟨Cs[i.1][k]'hq, (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩,
              hvar_in k hq⟩
            ⟨.t i ⟨k + 1 + 1, by dsimp only [Cs] at hk ⊢; omega⟩, hk_st⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr
        have hle := R.edge_le _ _ _ htr'
        have heq := R.edge_eq _ _ _ htr'
        have ih' := ih (by omega) hm.1
        have hsum_succ : effSum (k + 1) = effSum k +
            R.effect ⟨.var ⟨Cs[i.1][k]'hq,
              (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem hq)⟩, hvar_in k hq⟩ := by
          simp only [effSum, Finset.sum_range_succ, hq, ↓reduceDIte]
        simp only [Region.effect_eq] at hsum_succ ⊢
        omega
    have hT_end := hT_walk Cs[i.1].length le_rfl htm_st
    rw [heff_zero, add_zero] at hT_end
    exact hR (Int.ofNat.inj hT_end.symm)

/-! ### Lemma `lem:event_removal_hs_implies_essp_and_ssp` -/

/-- Helper constructing a `Region` on any sub-LTS `B` of `evDetLTS`, automatically setting valid
`(con, pro)` for the single-occurrence root events `u(i, k)` and `v(i, k)`. -/
def mkEvRegion {n : ℕ} {Cs : List (List ℕ)}
    {hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n}
    {B : SubLTS (evDetLTS n Cs hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' → (evDetLTS n Cs hbd).HasEdge s e s')
    (supI : ℕ)
    (supT : (i : Fin Cs.length) → ℕ → ℕ)
    (supD : (i : Fin Cs.length) → ℕ → ℕ)
    (conInt proInt : EvEvent n Cs → ℕ)
    (hT_ok : ∀ i (k : ℕ) (hk : k < Cs[i.1].length + 2),
      B.HasEdge (.t i ⟨k, Nat.lt_succ_of_lt hk⟩) (evTStepEvent hbd i k hk)
        (.t i ⟨k + 1, Nat.succ_lt_succ hk⟩) →
      conInt (evTStepEvent hbd i k hk) ≤ supT i k ∧
      supT i (k + 1) =
        supT i k - conInt (evTStepEvent hbd i k hk) + proInt (evTStepEvent hbd i k hk))
    (hD_ok : ∀ i (k : Fin Cs[i.1].length),
      B.HasEdge (.d i k) (evDStepEvent hbd i k)
        (.d i ⟨(k.1 + 1) % Cs[i.1].length, Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) →
      conInt (evDStepEvent hbd i k) ≤ supD i k.1 ∧
      supD i ((k.1 + 1) % Cs[i.1].length) =
        supD i k.1 - conInt (evDStepEvent hbd i k) + proInt (evDStepEvent hbd i k)) :
    Region B.toDetLTS where
  sup s :=
    match s.1 with
    | .init => supI
    | .t i k => supT i k.1
    | .d i k => supD i k.1
  con e :=
    match e.1 with
    | .u i k => supI - supT i k.1
    | .v i k => supI - supD i k.1
    | e' => conInt e'
  pro e :=
    match e.1 with
    | .u i k => supT i k.1 - supI
    | .v i k => supD i k.1 - supI
    | e' => proInt e'
  edge_le s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, evDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals dsimp only; omega
    | t i k =>
      simp only [DetLTS.hasEdge_iff, evDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA; subst hA; subst heq
        have hstep := (hT_ok i k.1 hk hB).1
        dsimp only [evTStepEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | d i k =>
      simp only [DetLTS.hasEdge_iff, evDetLTS] at hA
      split_ifs at hA with heq
      · simp only [Option.some.injEq] at hA; subst hA; subst heq
        exact (hD_ok i k hB).1
  edge_eq s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, evDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals subst hA; dsimp only; omega
    | t i k =>
      simp only [DetLTS.hasEdge_iff, evDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA; subst hA; subst heq
        have hstep := (hT_ok i k.1 hk hB).2
        dsimp only [evTStepEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | d i k =>
      simp only [DetLTS.hasEdge_iff, evDetLTS] at hA
      split_ifs at hA with heq
      · simp only [Option.some.injEq] at hA; subst hA; subst heq
        exact (hD_ok i k hB).2

theorem mkEvRegion_sup {n : ℕ} {Cs : List (List ℕ)}
    {hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n}
    {B : SubLTS (evDetLTS n Cs hbd)} {hsub supI supT supD conInt proInt hT_ok hD_ok}
    (s : B.states) :
    (mkEvRegion hsub supI supT supD conInt proInt hT_ok hD_ok).sup s =
      match s.1 with
      | .init => supI
      | .t i k => supT i k.1
      | .d i k => supD i k.1 := by rfl

theorem mkEvRegion_con {n : ℕ} {Cs : List (List ℕ)}
    {hbd : ∀ C ∈ Cs, 1 ≤ C.length ∧ ∀ x ∈ C, x < n}
    {B : SubLTS (evDetLTS n Cs hbd)} {hsub supI supT supD conInt proInt hT_ok hD_ok}
    (e : B.events) :
    (mkEvRegion hsub supI supT supD conInt proInt hT_ok hD_ok).con e =
      match e.1 with
      | .u i k => supI - supT i k.1
      | .v i k => supI - supD i k.1
      | e' => conInt e' := by rfl

/-- Rotated linear position `0, ..., m - 1` around a cycle of length `m` cut at edge `h → h + 1`:
`pos m h ((h + 1) % m) = 0`, ..., `pos m h h = m - 1`. -/
private def cycPos (m h k : ℕ) : ℕ := (k + m - (h + 1) % m) % m

private lemma cycPos_lt {m h k : ℕ} (hm : 0 < m) : cycPos m h k < m :=
  Nat.mod_lt _ hm

private lemma cycPos_succ {m h k : ℕ} (hk : k < m) (hh : h < m) (hne : k ≠ h) :
    cycPos m h ((k + 1) % m) = cycPos m h k + 1 := by
  unfold cycPos
  by_cases hh1 : h + 1 = m
  · have hmod : (h + 1) % m = 0 := by rw [hh1, Nat.mod_self]
    have hlt : k + 1 < m := by omega
    rw [hmod, Nat.sub_zero, Nat.sub_zero, Nat.mod_eq_of_lt hlt,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
  · have hh_lt : h + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hh_lt]
    by_cases hle : h + 1 ≤ k
    · have h1 : (k + m - (h + 1)) % m = k - (h + 1) := by
        have : k + m - (h + 1) = (k - (h + 1)) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hk1 : k + 1 = m
      · rw [hk1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega), h1]; omega
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < m)]
        have : (k + 1) + m - (h + 1) = (k + 1 - (h + 1)) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), h1]; omega
    · have h1 : (k + m - (h + 1)) % m = k + m - (h + 1) := Nat.mod_eq_of_lt (by omega)
      have h2 : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, Nat.mod_eq_of_lt (by omega : (k + 1) + m - (h + 1) < m), h1]; omega

private lemma cycPos_inj {m h k₁ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (_hh : h < m)
    (heq : cycPos m h k₁ = cycPos m h k₂) : k₁ = k₂ := by
  unfold cycPos at heq
  set a := (h + 1) % m
  have ha : a < m := Nat.mod_lt _ (by omega)
  have h1 : (k₁ + m - a) % m = if a ≤ k₁ then k₁ - a else k₁ + m - a := by
    split_ifs with hle
    · have : k₁ + m - a = (k₁ - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (k₂ + m - a) % m = if a ≤ k₂ then k₂ - a else k₂ + m - a := by
    split_ifs with hle
    · have : k₂ + m - a = (k₂ - a) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at heq
  split_ifs at heq <;> omega

/-- Helper proving ESSP for `var r` on the Section 4 event-removal LTS `B` via `Rbefore` and
`Rafter`. -/
private lemma ev_essp_var {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {B : SubLTS (evDetLTS H.numElements (cleanHSSets H) hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' →
      (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s')
    (hIdx : Fin (cleanHSSets H).length → ℕ)
    (hIdx_lt : ∀ i, hIdx i < (cleanHSSets H)[i.1].length)
    (hD_cut : ∀ (i : Fin (cleanHSSets H).length) (k : Fin (cleanHSSets H)[i.1].length),
      B.HasEdge (.d i k) (evDStepEvent hbd i k)
        (.d i ⟨(k.1 + 1) % (cleanHSSets H)[i.1].length,
          Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) →
      k.1 ≠ hIdx i)
    (r : Fin H.numElements) (he : EvEvent.var r ∈ B.events)
    (hBev_var : ∀ s s', B.HasEdge s (.var r) s' ↔
      (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s (.var r) s')
    (s : EvState H.numElements (cleanHSSets H)) (hs : s ∈ B.states)
    (hno : B.delta s (.var r) = none) :
    ∃ R : Region B.toDetLTS, R.sup ⟨s, hs⟩ < R.con ⟨.var r, he⟩ := by
  classical
  let M : ℕ := ((cleanHSSets H).map (·.length + 3)).sum + 1
  have hlen_lt_M : ∀ i : Fin (cleanHSSets H).length,
      (cleanHSSets H)[i.1].length + 3 < M := fun i => by
    have hle : (cleanHSSets H)[i.1].length + 3 ≤ ((cleanHSSets H).map (·.length + 3)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := (·.length + 3)) (List.getElem_mem i.2))
    dsimp only [M]; omega
  have hnd_all : ∀ i : Fin (cleanHSSets H).length, (cleanHSSets H)[i.1].Nodup := fun i =>
    (cleanHSSets_props hH (List.getElem_mem i.2)).2.1
  have hidxOf_iff : ∀ (i : Fin (cleanHSSets H).length) (q : ℕ)
      (hq : q < (cleanHSSets H)[i.1].length),
      (cleanHSSets H)[i.1][q]'hq = r.1 ↔ (cleanHSSets H)[i.1].idxOf? r.1 = some q := by
    intro i q hq
    constructor
    · intro hqr
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hq, hqr, fun j hj => ?_⟩
      intro hjr
      have hjeq := (List.Nodup.getElem_inj_iff (hnd_all i)).mp (hjr.trans hqr.symm)
      omega
    · intro hsome; exact ((List.idxOf?_eq_some_iff).mp hsome).2.1
  have hT_var_idx : ∀ (i : Fin (cleanHSSets H).length) (k : ℕ)
      (hk : k < (cleanHSSets H)[i.1].length + 2),
      evTStepEvent hbd i k hk = .var r →
      1 ≤ k ∧ k < (cleanHSSets H)[i.1].length + 1 ∧
        (cleanHSSets H)[i.1].idxOf? r.1 = some (k - 1) := by
    intro i k hk hev
    dsimp only [evTStepEvent] at hev
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte] at hev; cases hev
    · by_cases hm : k < (cleanHSSets H)[i.1].length + 1
      · simp only [h0, hm, ↓reduceDIte] at hev
        have hqr : (cleanHSSets H)[i.1][k - 1]'(by omega) = r.1 :=
          congrArg Fin.val (EvEvent.var.inj hev)
        exact ⟨by omega, hm, (hidxOf_iff i (k - 1) (by omega)).mp hqr⟩
      · simp only [h0, hm, ↓reduceDIte] at hev; cases hev
  let Rbefore : Region B.toDetLTS := mkEvRegion hsub 0
    (fun i k => match (cleanHSSets H)[i.1].idxOf? r.1 with | some q => M - (q + 1) + k | none => k)
    (fun i k => match (cleanHSSets H)[i.1].idxOf? r.1 with
      | some q => M - cycPos (cleanHSSets H)[i.1].length (hIdx i) q +
          cycPos (cleanHSSets H)[i.1].length (hIdx i) k
      | none => cycPos (cleanHSSets H)[i.1].length (hIdx i) k)
    (fun ev => if ev = .var r then M else 0)
    (fun ev => if ev = .var r then M + 1 else 1)
    (fun i k hk _ => by
      have hM := hlen_lt_M i
      by_cases hev : evTStepEvent hbd i k hk = .var r
      · obtain ⟨hk1, hkm, hsome⟩ := hT_var_idx i k hk hev
        simp only [hev, ↓reduceIte, hsome]; omega
      · cases hq : (cleanHSSets H)[i.1].idxOf? r.1 <;> simp only [hev, ↓reduceIte] <;> omega)
    (fun i k htr => by
      have hM := hlen_lt_M i
      have hne := hD_cut i k htr
      have hsucc := cycPos_succ k.2 (hIdx_lt i) hne
      by_cases hev : evDStepEvent hbd i k = .var r
      · have hkr : (cleanHSSets H)[i.1][k.1]'k.2 = r.1 := congrArg Fin.val (EvEvent.var.inj hev)
        have hsome := (hidxOf_iff i k.1 k.2).mp hkr
        have hclt := cycPos_lt (h := hIdx i) (k := k.1) (hbd _ (List.getElem_mem i.2)).1
        simp only [hev, ↓reduceIte, hsome, hsucc]; omega
      · cases hq : (cleanHSSets H)[i.1].idxOf? r.1 <;> simp only [hev, ↓reduceIte, hsucc] <;> omega)
  let Rafter : Region B.toDetLTS := mkEvRegion hsub 0
    (fun i k => match (cleanHSSets H)[i.1].idxOf? r.1 with
      | some q => M + (q + 1) - k
      | none => (cleanHSSets H)[i.1].length + 2 - k)
    (fun i k => match (cleanHSSets H)[i.1].idxOf? r.1 with
      | some q => M + cycPos (cleanHSSets H)[i.1].length (hIdx i) q -
          cycPos (cleanHSSets H)[i.1].length (hIdx i) k
      | none => (cleanHSSets H)[i.1].length - 1 - cycPos (cleanHSSets H)[i.1].length (hIdx i) k)
    (fun ev => if ev = .var r then M else 1)
    (fun ev => if ev = .var r then M - 1 else 0)
    (fun i k hk _ => by
      have hM := hlen_lt_M i
      by_cases hev : evTStepEvent hbd i k hk = .var r
      · obtain ⟨hk1, hkm, hsome⟩ := hT_var_idx i k hk hev
        simp only [hev, ↓reduceIte, hsome]; omega
      · cases hq : (cleanHSSets H)[i.1].idxOf? r.1
        · simp only [hev, ↓reduceIte]; omega
        · rename_i q
          have hqlt : q < (cleanHSSets H)[i.1].length := ((List.idxOf?_eq_some_iff).mp hq).1
          simp only [hev, ↓reduceIte]; omega)
    (fun i k htr => by
      have hM := hlen_lt_M i
      have hne := hD_cut i k htr
      have hsucc := cycPos_succ k.2 (hIdx_lt i) hne
      have hclt := cycPos_lt (h := hIdx i) (k := k.1) (hbd _ (List.getElem_mem i.2)).1
      have hclt' := cycPos_lt (h := hIdx i) (k := (k.1 + 1) % (cleanHSSets H)[i.1].length)
        (hbd _ (List.getElem_mem i.2)).1
      by_cases hev : evDStepEvent hbd i k = .var r
      · have hkr : (cleanHSSets H)[i.1][k.1]'k.2 = r.1 := congrArg Fin.val (EvEvent.var.inj hev)
        have hsome := (hidxOf_iff i k.1 k.2).mp hkr
        simp only [hev, ↓reduceIte, hsome, hsucc]; omega
      · cases hq : (cleanHSSets H)[i.1].idxOf? r.1 <;>
          simp only [hev, ↓reduceIte, hsucc] <;> omega)
  cases s with
  | init =>
    refine ⟨Rbefore, ?_⟩
    simp only [Rbefore, mkEvRegion_sup, mkEvRegion_con, ↓reduceIte]; dsimp only [M]; omega
  | t i k =>
    have hM := hlen_lt_M i
    cases hq : (cleanHSSets H)[i.1].idxOf? r.1 with
    | none =>
      refine ⟨Rbefore, ?_⟩
      simp only [Rbefore, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega
    | some q =>
      have hqlt : q < (cleanHSSets H)[i.1].length := ((List.idxOf?_eq_some_iff).mp hq).1
      have hqr : (cleanHSSets H)[i.1][q]'hqlt = r.1 := ((List.idxOf?_eq_some_iff).mp hq).2.1
      have hkne : k.1 ≠ q + 1 := by
        intro hkeq
        have hk' : q + 1 < (cleanHSSets H)[i.1].length + 2 := by omega
        have htr : B.HasEdge (.t i ⟨q + 1, by omega⟩) (.var r) (.t i ⟨q + 2, by omega⟩) := by
          rw [hBev_var]
          have hstep : evTStepEvent hbd i (q + 1) hk' = .var r := by
            dsimp only [evTStepEvent]
            simp only [Nat.succ_ne_zero, ↓reduceDIte,
              show q + 1 < (cleanHSSets H)[i.1].length + 1 by omega, Nat.add_sub_cancel]
            exact congrArg EvEvent.var (Fin.ext hqr)
          rw [DetLTS.hasEdge_iff]
          dsimp only [evDetLTS]
          simp only [hk', ↓reduceDIte, hstep, ↓reduceIte]
        have hfin : (⟨q + 1, by omega⟩ : Fin ((cleanHSSets H)[i.1].length + 3)) = k :=
          Fin.ext hkeq.symm
        rw [hfin] at htr
        have htr' : B.delta (.t i k) (.var r) = some (.t i ⟨q + 2, by omega⟩) := htr
        rw [hno] at htr'; cases htr'
      by_cases hlt : k.1 < q + 1
      · refine ⟨Rbefore, ?_⟩
        simp only [Rbefore, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega
      · refine ⟨Rafter, ?_⟩
        simp only [Rafter, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega
  | d i k =>
    have hM := hlen_lt_M i
    have hclt := cycPos_lt (h := hIdx i) (k := k.1) (hbd _ (List.getElem_mem i.2)).1
    cases hq : (cleanHSSets H)[i.1].idxOf? r.1 with
    | none =>
      refine ⟨Rbefore, ?_⟩
      simp only [Rbefore, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega
    | some q =>
      have hqlt : q < (cleanHSSets H)[i.1].length := ((List.idxOf?_eq_some_iff).mp hq).1
      have hqr : (cleanHSSets H)[i.1][q]'hqlt = r.1 := ((List.idxOf?_eq_some_iff).mp hq).2.1
      have hkne : k.1 ≠ q := by
        intro hkeq
        have htr : B.HasEdge (.d i ⟨q, hqlt⟩) (.var r)
            (.d i ⟨(q + 1) % (cleanHSSets H)[i.1].length,
              Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) := by
          rw [hBev_var]
          have hstep : evDStepEvent hbd i ⟨q, hqlt⟩ = .var r :=
            congrArg EvEvent.var (Fin.ext hqr)
          rw [DetLTS.hasEdge_iff]
          dsimp only [evDetLTS]
          simp only [hstep, ↓reduceIte]
        have hfin : (⟨q, hqlt⟩ : Fin (cleanHSSets H)[i.1].length) = k := Fin.ext hkeq.symm
        rw [hfin] at htr
        have htr' : B.delta (.d i k) (.var r) =
            some (.d i ⟨(q + 1) % (cleanHSSets H)[i.1].length,
              Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) := htr
        rw [hno] at htr'; cases htr'
      have hcp_ne : cycPos (cleanHSSets H)[i.1].length (hIdx i) k.1 ≠
          cycPos (cleanHSSets H)[i.1].length (hIdx i) q :=
        fun heq => hkne (cycPos_inj k.2 hqlt (hIdx_lt i) heq)
      have hqclt := cycPos_lt (h := hIdx i) (k := q) (hbd _ (List.getElem_mem i.2)).1
      by_cases hlt : cycPos (cleanHSSets H)[i.1].length (hIdx i) k.1 <
          cycPos (cleanHSSets H)[i.1].length (hIdx i) q
      · refine ⟨Rbefore, ?_⟩
        simp only [Rbefore, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega
      · refine ⟨Rafter, ?_⟩
        simp only [Rafter, mkEvRegion_sup, mkEvRegion_con, hq, ↓reduceIte]; omega

/-- Helper proving ESSP for `kEv i0` on the Section 4 event-removal LTS `B` via `Rk_out`,
`Rk_after`, and `Rk_before`. -/
private lemma ev_essp_k {H : HittingSetSystem}
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {B : SubLTS (evDetLTS H.numElements (cleanHSSets H) hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' →
      (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s')
    (hIdx : Fin (cleanHSSets H).length → ℕ)
    (hIdx_lt : ∀ i, hIdx i < (cleanHSSets H)[i.1].length)
    (hD_cut : ∀ (i : Fin (cleanHSSets H).length) (k : Fin (cleanHSSets H)[i.1].length),
      B.HasEdge (.d i k) (evDStepEvent hbd i k)
        (.d i ⟨(k.1 + 1) % (cleanHSSets H)[i.1].length,
          Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) →
      k.1 ≠ hIdx i)
    (hT_cut : ∀ (i : Fin (cleanHSSets H).length) (k : ℕ)
      (hk : k < (cleanHSSets H)[i.1].length + 2),
      B.HasEdge (.t i ⟨k, by omega⟩) (evTStepEvent hbd i k hk) (.t i ⟨k + 1, by omega⟩) →
      k ≠ hIdx i + 1)
    (i0 : Fin (cleanHSSets H).length) (he : EvEvent.kEv i0 ∈ B.events)
    (hBev_k : ∀ s s', B.HasEdge s (.kEv i0) s' ↔
      (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s (.kEv i0) s')
    (s : EvState H.numElements (cleanHSSets H)) (hs : s ∈ B.states)
    (hno : B.delta s (.kEv i0) = none) :
    ∃ R : Region B.toDetLTS, R.sup ⟨s, hs⟩ < R.con ⟨.kEv i0, he⟩ := by
  classical
  let M : ℕ := ((cleanHSSets H).map (·.length + 3)).sum + 1
  have hlen_lt_M : ∀ i : Fin (cleanHSSets H).length,
      (cleanHSSets H)[i.1].length + 3 < M := fun i => by
    have hle : (cleanHSSets H)[i.1].length + 3 ≤ ((cleanHSSets H).map (·.length + 3)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := (·.length + 3)) (List.getElem_mem i.2))
    dsimp only [M]; omega
  let Rk_out : Region B.toDetLTS := mkEvRegion hsub 0
    (fun i _ => if i = i0 then 1 else 0) (fun _ _ => 0)
    (fun ev => if ev = .kEv i0 then 1 else 0) (fun ev => if ev = .kEv i0 then 1 else 0)
    (fun i k hk _ => by
      by_cases hev : evTStepEvent hbd i k hk = .kEv i0
      · have hi : i = i0 := by
          dsimp only [evTStepEvent] at hev
          split_ifs at hev <;> exact EvEvent.kEv.inj hev
        subst hi
        simp [hev]
      · by_cases hi : i = i0
        · subst hi; simp [hev]
        · simp [hev, hi])
    (fun i k _ => by
      have hne : evDStepEvent hbd i k ≠ .kEv i0 := by simp [evDStepEvent]
      simp [hne])
  cases s with
  | init => exact ⟨Rk_out, by simp [Rk_out, mkEvRegion_sup, mkEvRegion_con]⟩
  | d _ _ => exact ⟨Rk_out, by simp [Rk_out, mkEvRegion_sup, mkEvRegion_con]⟩
  | t i k =>
    by_cases hi : i = i0
    · subst hi
      have hM0 := hlen_lt_M i
      have hk_ne0 : k.1 ≠ 0 := by
        intro hk0
        have htr : B.HasEdge (.t i ⟨0, by omega⟩) (.kEv i) (.t i ⟨1, by omega⟩) := by
          rw [hBev_k, DetLTS.hasEdge_iff]
          dsimp only [evDetLTS, evTStepEvent]
          simp only [show 0 < (cleanHSSets H)[i.1].length + 2 by omega, ↓reduceDIte, ↓reduceIte]
        have hfin : (⟨0, by omega⟩ : Fin ((cleanHSSets H)[i.1].length + 3)) = k := Fin.ext hk0.symm
        rw [hfin] at htr
        have htr' : B.delta (.t i k) (.kEv i) = some (.t i ⟨1, by omega⟩) := htr
        rw [hno] at htr'; cases htr'
      have hk_nem1 : k.1 ≠ (cleanHSSets H)[i.1].length + 1 := by
        intro hkm
        have hk' : (cleanHSSets H)[i.1].length + 1 < (cleanHSSets H)[i.1].length + 2 := by omega
        have htr : B.HasEdge (.t i ⟨(cleanHSSets H)[i.1].length + 1, by omega⟩) (.kEv i)
            (.t i ⟨(cleanHSSets H)[i.1].length + 2, by omega⟩) := by
          rw [hBev_k]
          have hstep : evTStepEvent hbd i ((cleanHSSets H)[i.1].length + 1) hk' = .kEv i := by
            dsimp only [evTStepEvent]; simp only [Nat.succ_ne_zero, ↓reduceDIte, lt_irrefl]
          rw [DetLTS.hasEdge_iff]
          dsimp only [evDetLTS]
          simp only [hk', ↓reduceDIte, hstep, ↓reduceIte]
        have hfin : (⟨(cleanHSSets H)[i.1].length + 1, by omega⟩ :
            Fin ((cleanHSSets H)[i.1].length + 3)) = k := Fin.ext hkm.symm
        rw [hfin] at htr
        have htr' : B.delta (.t i k) (.kEv i) =
            some (.t i ⟨(cleanHSSets H)[i.1].length + 2, by omega⟩) := htr
        rw [hno] at htr'; cases htr'
      have hstep_k_iff : ∀ (i' : Fin (cleanHSSets H).length) (k' : ℕ)
          (hk' : k' < (cleanHSSets H)[i'.1].length + 2),
          evTStepEvent hbd i' k' hk' = .kEv i ↔
            i' = i ∧ (k' = 0 ∨ k' = (cleanHSSets H)[i.1].length + 1) := by
        intro i' k' hk'
        constructor
        · intro heq
          dsimp only [evTStepEvent] at heq
          by_cases h0 : k' = 0
          · simp only [h0, ↓reduceDIte, EvEvent.kEv.injEq] at heq
            exact ⟨heq, Or.inl h0⟩
          · by_cases hlt : k' < (cleanHSSets H)[i'.1].length + 1
            · simp only [h0, hlt, ↓reduceDIte] at heq; cases heq
            · simp only [h0, hlt, ↓reduceDIte, EvEvent.kEv.injEq] at heq
              subst heq; exact ⟨rfl, Or.inr (by omega)⟩
        · rintro ⟨rfl, hk0 | hkm⟩
          · dsimp only [evTStepEvent]; simp only [hk0, ↓reduceDIte]
          · dsimp only [evTStepEvent]; simp only [hkm, Nat.succ_ne_zero, ↓reduceDIte, lt_irrefl]
      by_cases hleft : k.1 ≤ hIdx i + 1 ∨ k.1 = (cleanHSSets H)[i.1].length + 2
      · let Rk_after : Region B.toDetLTS := mkEvRegion hsub 0
          (fun i' k' =>
            if i' = i then
              if k' ≤ hIdx i + 1 then M - k' else M + ((cleanHSSets H)[i.1].length + 1) - k'
            else (cleanHSSets H)[i'.1].length + 2 - k')
          (fun i' k' => (cleanHSSets H)[i'.1].length - 1 -
            cycPos (cleanHSSets H)[i'.1].length (hIdx i') k')
          (fun ev => if ev = .kEv i then M else 1)
          (fun ev => if ev = .kEv i then M - 1 else 0)
          (fun i' k' hk' htr => by
            have hM' := hlen_lt_M i'
            by_cases hi' : i' = i
            · rcases hi'.symm with rfl
              have hne_cut := hT_cut i k' hk' htr
              by_cases hev : evTStepEvent hbd i k' hk' = .kEv i
              · rcases ((hstep_k_iff i k' hk').mp hev).2 with hk0 | hkm
                · rw [hev]
                  simp only [hk0, ↓reduceIte, Nat.zero_le, show 0 + 1 ≤ hIdx i + 1 by omega]
                  omega
                · have hh := hIdx_lt i
                  rw [hev]
                  simp only [hkm, ↓reduceIte,
                    show ¬ (cleanHSSets H)[i.1].length + 1 ≤ hIdx i + 1 by omega,
                    show ¬ (cleanHSSets H)[i.1].length + 2 ≤ hIdx i + 1 by omega]
                  omega
              · by_cases hle : k' ≤ hIdx i + 1
                · have hle2 : k' + 1 ≤ hIdx i + 1 := by omega
                  simp only [hev, ↓reduceIte, hle, hle2]; omega
                · have hgt2 : ¬ k' + 1 ≤ hIdx i + 1 := by omega
                  simp only [hev, ↓reduceIte, hle, hgt2]; omega
            · have hne : evTStepEvent hbd i' k' hk' ≠ .kEv i := fun h =>
                hi' ((hstep_k_iff i' k' hk').mp h).1
              simp only [hi', hne, ↓reduceIte]; omega)
          (fun i' k' htr => by
            have hne : evDStepEvent hbd i' k' ≠ .kEv i := by simp [evDStepEvent]
            have hcut := hD_cut i' k' htr
            have hsucc := cycPos_succ k'.2 (hIdx_lt i') hcut
            have hclt' := cycPos_lt (h := hIdx i') (k := (k'.1 + 1) % (cleanHSSets H)[i'.1].length)
              (hbd _ (List.getElem_mem i'.2)).1
            simp only [hne, ↓reduceIte, hsucc]; omega)
        refine ⟨Rk_after, ?_⟩
        simp only [Rk_after, mkEvRegion_sup, mkEvRegion_con, ↓reduceIte]
        rcases hleft with hle | heq
        · simp only [hle, ↓reduceIte]; omega
        · have hh := hIdx_lt i
          simp only [heq, show ¬ (cleanHSSets H)[i.1].length + 2 ≤ hIdx i + 1 by omega,
            ↓reduceIte]
          omega
      · let Rk_before : Region B.toDetLTS := mkEvRegion hsub 0
          (fun i' k' =>
            if i' = i then
              if k' ≤ hIdx i + 1 then M + k' else M - ((cleanHSSets H)[i.1].length + 1) + k'
            else k')
          (fun i' k' => cycPos (cleanHSSets H)[i'.1].length (hIdx i') k')
          (fun ev => if ev = .kEv i then M else 0)
          (fun ev => if ev = .kEv i then M + 1 else 1)
          (fun i' k' hk' htr => by
            have hM' := hlen_lt_M i'
            by_cases hi' : i' = i
            · rcases hi'.symm with rfl
              have hne_cut := hT_cut i k' hk' htr
              by_cases hev : evTStepEvent hbd i k' hk' = .kEv i
              · rcases ((hstep_k_iff i k' hk').mp hev).2 with hk0 | hkm
                · rw [hev]
                  simp only [hk0, ↓reduceIte, Nat.zero_le, show 0 + 1 ≤ hIdx i + 1 by omega]
                  omega
                · have hh := hIdx_lt i
                  rw [hev]
                  simp only [hkm, ↓reduceIte,
                    show ¬ (cleanHSSets H)[i.1].length + 1 ≤ hIdx i + 1 by omega,
                    show ¬ (cleanHSSets H)[i.1].length + 2 ≤ hIdx i + 1 by omega]
                  omega
              · by_cases hle : k' ≤ hIdx i + 1
                · have hle2 : k' + 1 ≤ hIdx i + 1 := by omega
                  simp only [hev, ↓reduceIte, hle, hle2]; omega
                · have hgt2 : ¬ k' + 1 ≤ hIdx i + 1 := by omega
                  simp only [hev, ↓reduceIte, hle, hgt2]; omega
            · have hne : evTStepEvent hbd i' k' hk' ≠ .kEv i := fun h =>
                hi' ((hstep_k_iff i' k' hk').mp h).1
              simp only [hi', hne, ↓reduceIte]; omega)
          (fun i' k' htr => by
            have hne : evDStepEvent hbd i' k' ≠ .kEv i := by simp [evDStepEvent]
            have hcut := hD_cut i' k' htr
            have hsucc := cycPos_succ k'.2 (hIdx_lt i') hcut
            simp only [hne, ↓reduceIte, hsucc]; omega)
        refine ⟨Rk_before, ?_⟩
        simp only [Rk_before, mkEvRegion_sup, mkEvRegion_con, ↓reduceIte,
          show ¬ k.1 ≤ hIdx i + 1 by omega]
        omega
    · exact ⟨Rk_out, by simp [Rk_out, mkEvRegion_sup, mkEvRegion_con, hi]⟩

/-- **Lemma `lem:event_removal_hs_implies_essp_and_ssp`**: For any hitting set `Z` of `H`, removing
exactly the `|Z|` events `{var r | r ∈ Z}` produces a reachable event removal `B` of `evDetLTS`
with `B.removedEvents.ncard = Z.card` that has both the SSP and the ESSP. -/
theorem event_removal_hs_implies_essp_and_ssp {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    ∃ B : SubLTS (evDetLTS H.numElements (cleanHSSets H) hbd),
      B.IsEventRemoval ∧ B.removedEvents.ncard = Z.card ∧
      B.toDetLTS.HasSSP ∧ B.toDetLTS.HasESSP := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let keepEv : EvEvent n Cs → Prop
    | .var r => r.1 ∉ Z
    | _ => True
  let B : SubLTS (evDetLTS n Cs hbd) :=
    { states := Set.univ
      events := {e | keepEv e}
      init_mem := trivial
      delta := fun s e => if keepEv e then (evDetLTS n Cs hbd).delta s e else none
      delta_mem := fun s e s' h => by
        split_ifs at h with hk
        exact ⟨trivial, hk, trivial⟩ }
  have hsub : ∀ s e s', B.HasEdge s e s' → (evDetLTS n Cs hbd).HasEdge s e s' := by
    intro s e s' h
    simp only [SubLTS.hasEdge_iff, B] at h
    split_ifs at h
    exact h
  have hreach : B.IsReachable := by
    rintro ⟨s, _⟩
    cases s with
    | init => exact ⟨[], B.toDetLTS.path_refl _⟩
    | t i k =>
      have htr : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.u i k, trivial⟩ ⟨.t i k, trivial⟩ :=
        (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, evDetLTS, keepEv])
      exact ⟨[⟨.u i k, trivial⟩], B.toDetLTS.path_single htr⟩
    | d i k =>
      have htr : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v i k, trivial⟩ ⟨.d i k, trivial⟩ :=
        (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, evDetLTS, keepEv])
      exact ⟨[⟨.v i k, trivial⟩], B.toDetLTS.path_single htr⟩
  have hBev : B.IsEventRemoval := ⟨hreach, fun e he s s' => by
    have hke : keepEv e := he
    simp only [SubLTS.hasEdge_iff, B, hke, ↓reduceIte]; rfl⟩
  have hrem_eq : B.removedEvents.ncard = Z.card := by
    by_cases hZe : Z = ∅
    · subst hZe
      have hemp : B.removedEvents = ∅ := by
        ext e
        simp only [SubLTS.mem_removedEvents_iff, Set.mem_empty_iff_false, iff_false]
        cases e <;> simp [B, keepEv]
      simp [hemp]
    · obtain ⟨x0, hx0Z⟩ := Finset.nonempty_iff_ne_empty.mpr hZe
      have hn0 : 0 < n := by have := hZ.1 x0 hx0Z; omega
      let g' : ℕ → EvEvent n Cs := fun r =>
        if hr : r < n then .var ⟨r, hr⟩ else .var ⟨0, hn0⟩
      have himg : g' '' (Z : Set ℕ) = B.removedEvents := by
        ext e
        simp only [Set.mem_image, Finset.mem_coe, SubLTS.mem_removedEvents_iff, B,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨r, hrZ, rfl⟩
          have hr : r < n := hZ.1 r hrZ
          simp [g', hr, keepEv, hrZ]
        · intro hnot
          cases e with
          | var r =>
            simp only [keepEv, not_not] at hnot
            exact ⟨r.1, hnot, by simp [g', r.2]⟩
          | _ => simp [keepEv] at hnot
      have hinj : Set.InjOn g' (Z : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ < n := hZ.1 r₁ (Finset.mem_coe.mp hr₁)
        have h2 : r₂ < n := hZ.1 r₂ (Finset.mem_coe.mp hr₂)
        simp only [g', h1, h2, ↓reduceDIte, EvEvent.var.injEq, Fin.mk.injEq] at heq
        exact heq
      rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  -- Pick one hit index `hIdx i < Cs[i].length` with `Cs[i][hIdx i] ∈ Z` for every `i`.
  have hex_hit : ∀ i : Fin Cs.length, ∃ q, ∃ hq : q < Cs[i.1].length, Cs[i.1][q]'hq ∈ Z := by
    intro i
    have hiM : i.1 < H.sets.length := by simpa [Cs, cleanHSSets_eq_map] using i.2
    obtain ⟨x, hxZ, hxM⟩ := hZ.2 H.sets[i.1] (List.getElem_mem hiM)
    have hxC : x ∈ Cs[i.1] := by
      have hC_eq : Cs[i.1] = (List.range n).filter fun y => H.sets[i.1].contains y := by
        simp [Cs, cleanHSSets_eq_map, n]
      rw [hC_eq]
      exact (mem_cleanHSSets_iff H _ x).mpr ⟨hZ.1 x hxZ, hxM⟩
    obtain ⟨q, hq, hxq⟩ := List.getElem_of_mem hxC
    exact ⟨q, hq, hxq.symm ▸ hxZ⟩
  choose hIdx hIdx_lt hIdx_mem using hex_hit
  -- Key consequence: the cut edge of `D_i` (at `k = hIdx i`) and the cut edge of `T_i`
  -- (at `k = hIdx i + 1`) are ABSENT in `B`!
  have hD_cut : ∀ (i : Fin Cs.length) (k : Fin Cs[i.1].length),
      B.HasEdge (.d i k) (evDStepEvent hbd i k)
        (.d i ⟨(k.1 + 1) % Cs[i.1].length, Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩) →
      k.1 ≠ hIdx i := by
    intro i k htr heq
    have hm := (B.delta_mem _ _ _ htr).2.1
    simp only [B, Set.mem_ofPred_eq, evDStepEvent, keepEv] at hm
    have : Cs[i.1][k.1]'k.2 ∈ Z := by
      have := hIdx_mem i; convert this using 2
    exact hm this
  have hT_cut : ∀ (i : Fin Cs.length) (k : ℕ) (hk : k < Cs[i.1].length + 2),
      B.HasEdge (.t i ⟨k, by dsimp only [Cs] at hk ⊢; omega⟩) (evTStepEvent hbd i k hk)
        (.t i ⟨k + 1, by dsimp only [Cs] at hk ⊢; omega⟩) →
      k ≠ hIdx i + 1 := by
    intro i k hk htr heq
    have hm := (B.delta_mem _ _ _ htr).2.1
    have hstep : evTStepEvent hbd i k hk =
        .var ⟨Cs[i.1][hIdx i]'(hIdx_lt i),
          (hbd _ (List.getElem_mem i.2)).2 _ (List.getElem_mem (hIdx_lt i))⟩ := by
      subst heq
      dsimp only [evTStepEvent, Cs]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, show hIdx i + 1 < (cleanHSSets H)[i.1].length + 1
        by have := hIdx_lt i; dsimp only [Cs] at this; omega, Nat.add_sub_cancel]
    rw [hstep] at hm
    simp only [B, Set.mem_ofPred_eq, keepEv] at hm
    exact hm (hIdx_mem i)
  -- Region 1: `R_init` separates `init` from all non-`init` states AND separates `u, v` from all
  -- non-`init` states!
  let Rinit : Region B.toDetLTS := mkEvRegion hsub 1 (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)
  -- Region 2: `R_ssp` (`con = 0, pro = 1` on all internal events, disjoint blocks per gadget).
  let M : ℕ := (Cs.map (·.length + 3)).sum + 1
  let baseT (i : Fin Cs.length) : ℕ := 2 * i.1 * M
  let baseD (i : Fin Cs.length) : ℕ := (2 * i.1 + 1) * M
  have hlen_lt_M : ∀ i : Fin Cs.length, Cs[i.1].length + 3 < M := fun i => by
    have hle : Cs[i.1].length + 3 ≤ (Cs.map (·.length + 3)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := (·.length + 3)) (List.getElem_mem i.2))
    dsimp only [M]; omega
  let Rssp : Region B.toDetLTS := mkEvRegion hsub 0
    (fun i k => baseT i + k)
    (fun i k => baseD i + cycPos Cs[i.1].length (hIdx i) k)
    (fun _ => 0) (fun _ => 1)
    (fun i k _ _ => by omega)
    (fun i k htr => by
      have hne := hD_cut i k htr
      have hsucc := cycPos_succ k.2 (hIdx_lt i) hne
      dsimp only [Cs] at hsucc ⊢
      omega)
  -- Prove **SSP** using `Rinit` and `Rssp`!
  have hSSP : B.toDetLTS.HasSSP := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
    have hne' : s₁ ≠ s₂ := fun h => hne (Subtype.ext h)
    cases s₁ with
    | init =>
      cases s₂ with
      | init => exact absurd rfl hne'
      | _ => exact ⟨Rinit, by simp [Rinit, mkEvRegion_sup]⟩
    | t i₁ k₁ =>
      cases s₂ with
      | init => exact ⟨Rinit, by simp [Rinit, mkEvRegion_sup]⟩
      | t i₂ k₂ =>
        refine ⟨Rssp, ?_⟩
        simp only [Rssp, mkEvRegion_sup, baseT]
        have hM1 := hlen_lt_M i₁; have hM2 := hlen_lt_M i₂
        by_cases hi : i₁ = i₂
        · subst hi
          have hk : k₁.1 ≠ k₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
          omega
        · have hi' : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hi' with hlt | hgt
          · have : 2 * i₁.1 * M + M ≤ 2 * i₂.1 * M := by nlinarith
            omega
          · have : 2 * i₂.1 * M + M ≤ 2 * i₁.1 * M := by nlinarith
            omega
      | d i₂ k₂ =>
        refine ⟨Rssp, ?_⟩
        simp only [Rssp, mkEvRegion_sup, baseT, baseD]
        have hM1 := hlen_lt_M i₁; have hM2 := hlen_lt_M i₂
        have hc2 := cycPos_lt (h := hIdx i₂) (k := k₂.1) (hbd _ (List.getElem_mem i₂.2)).1
        by_cases hle : i₁.1 ≤ i₂.1
        · have : 2 * i₁.1 * M + M ≤ (2 * i₂.1 + 1) * M := by nlinarith
          omega
        · have : (2 * i₂.1 + 1) * M + M ≤ 2 * i₁.1 * M := by nlinarith
          omega
    | d i₁ k₁ =>
      cases s₂ with
      | init => exact ⟨Rinit, by simp [Rinit, mkEvRegion_sup]⟩
      | t i₂ k₂ =>
        refine ⟨Rssp, ?_⟩
        simp only [Rssp, mkEvRegion_sup, baseT, baseD]
        have hM1 := hlen_lt_M i₁; have hM2 := hlen_lt_M i₂
        have hc1 := cycPos_lt (h := hIdx i₁) (k := k₁.1) (hbd _ (List.getElem_mem i₁.2)).1
        by_cases hle : i₂.1 ≤ i₁.1
        · have : 2 * i₂.1 * M + M ≤ (2 * i₁.1 + 1) * M := by nlinarith
          omega
        · have : (2 * i₁.1 + 1) * M + M ≤ 2 * i₂.1 * M := by nlinarith
          omega
      | d i₂ k₂ =>
        refine ⟨Rssp, ?_⟩
        simp only [Rssp, mkEvRegion_sup, baseD]
        have hM1 := hlen_lt_M i₁; have hM2 := hlen_lt_M i₂
        have hc1 := cycPos_lt (h := hIdx i₁) (k := k₁.1) (hbd _ (List.getElem_mem i₁.2)).1
        have hc2 := cycPos_lt (h := hIdx i₂) (k := k₂.1) (hbd _ (List.getElem_mem i₂.2)).1
        by_cases hi : i₁ = i₂
        · subst hi
          intro heq
          have hceq : cycPos Cs[i₁.1].length (hIdx i₁) k₁.1 =
              cycPos Cs[i₁.1].length (hIdx i₁) k₂.1 := by omega
          exact hne' (congrArg (EvState.d i₁)
            (Fin.ext (cycPos_inj k₁.2 k₂.2 (hIdx_lt i₁) hceq)))
        · have hi' : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hi' with hlt | hgt
          · have : (2 * i₁.1 + 1) * M + M ≤ (2 * i₂.1 + 1) * M := by nlinarith
            omega
          · have : (2 * i₂.1 + 1) * M + M ≤ (2 * i₁.1 + 1) * M := by nlinarith
            omega
  -- Prove **ESSP** using `Rinit`, `ev_essp_var`, and `ev_essp_k`!
  refine ⟨B, hBev, hrem_eq, hSSP, ?_⟩
  rintro ⟨e, he⟩ ⟨s, hs⟩ hno
  rw [SubLTS.toDetLTS_notOccurs_iff] at hno
  cases e with
  | u i k =>
    cases s with
    | init =>
      have htr : B.delta .init (.u i k) = some (.t i k) := by
        simp [B, evDetLTS, keepEv]
      rw [hno] at htr; cases htr
    | _ => exact ⟨Rinit, by simp [Rinit, mkEvRegion_sup, mkEvRegion_con]⟩
  | v i k =>
    cases s with
    | init =>
      have htr : B.delta .init (.v i k) = some (.d i k) := by
        simp [B, evDetLTS, keepEv]
      rw [hno] at htr; cases htr
    | _ => exact ⟨Rinit, by simp [Rinit, mkEvRegion_sup, mkEvRegion_con]⟩
  | var r =>
    exact ev_essp_var hH hbd hsub hIdx hIdx_lt hD_cut r he (hBev.2 (.var r) he) s hs hno
  | kEv i0 =>
    exact ev_essp_k hbd hsub hIdx hIdx_lt hD_cut hT_cut i0 he (hBev.2 (.kEv i0) he) s hs hno

end Papers.arxiv_2112_03605
