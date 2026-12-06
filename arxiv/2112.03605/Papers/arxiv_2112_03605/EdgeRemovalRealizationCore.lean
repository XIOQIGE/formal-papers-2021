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

public import Papers.arxiv_2112_03605.HittingSet
public import Papers.arxiv_2112_03605.RemovalCheck

/-!
# Section 3.1 Core: Shared Reduction Infrastructure and Backward Direction

Shared hitting-set preprocessing (`cleanHSSets`, `paddedHSSets`), sub-LTS isomorphism transport
(`transportSubLTS`), the Section 3.1 / 5.1 typed gadget LTS (`ERState`, `EREvent`, `erDetLTS`),
**Lemma 3 (`lem:edge_removal_essp_implies_hs`)**, and the `mkERRegion`/`walkSup` builders.

## Main definitions

* `cleanHSSets`, `paddedHSSets`: normalized hitting-set collections.
* `transportSubLTS`: transport of sub-LTSs along LTS isomorphisms.
* `ERState`, `EREvent`, `erDetLTS`: typed states, events, and deterministic LTS of Section 3.1.
* `mkERRegion`, `walkSup`: region and path-support builders on sub-LTSs of `erDetLTS`.

## Main results

* `er_essp_contradiction`: shared ESSP contradiction for Sections 3.1 and 5.1.
* `edge_removal_essp_implies_hs`: **Lemma `lem:edge_removal_essp_implies_hs`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared normalization of hitting-set systems and LTS isomorphism transport -/

/-- Normalize each set `M ∈ H.sets` to a strictly increasing duplicate-free list of elements
`< H.numElements`. -/
@[expose] def cleanHSSets (H : HittingSetSystem) : List (List ℕ) :=
  H.sets.map fun M => (List.range H.numElements).filter fun x => M.contains x

/-- Pad any singleton set `[r]` with the auxiliary element `n` so every set has length `≥ 2`. -/
@[expose] def padSingletonSet (n : ℕ) (M : List ℕ) : List ℕ :=
  if M.length = 1 then M ++ [n] else M

/-- Padded normalized sets for Section 3.1 / 5.1. -/
@[expose] def paddedHSSets (H : HittingSetSystem) : List (List ℕ) :=
  (cleanHSSets H).map (padSingletonSet H.numElements)

theorem cleanHSSets_eq_map (H : HittingSetSystem) :
    cleanHSSets H =
      H.sets.map fun M => (List.range H.numElements).filter fun x => M.contains x :=
  rfl

theorem padSingletonSet_eq_ite (n : ℕ) (M : List ℕ) :
    padSingletonSet n M = if M.length = 1 then M ++ [n] else M :=
  rfl

theorem paddedHSSets_eq_map (H : HittingSetSystem) :
    paddedHSSets H = (cleanHSSets H).map (padSingletonSet H.numElements) :=
  rfl

theorem mem_cleanHSSets_iff (H : HittingSetSystem) (M : List ℕ) (x : ℕ) :
    x ∈ ((List.range H.numElements).filter fun y => M.contains y) ↔
      x < H.numElements ∧ x ∈ M := by
  simp [List.mem_filter, List.mem_range]

theorem cleanHSSets_nodup {H : HittingSetSystem} {M' : List ℕ} (hM : M' ∈ cleanHSSets H) :
    M'.Nodup ∧ ∀ x ∈ M', x < H.numElements := by
  obtain ⟨M, _, rfl⟩ := List.mem_map.mp hM
  exact ⟨List.nodup_range.filter _, fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1⟩

theorem paddedHSSets_props {H : HittingSetSystem} (hH : H.Hittable) {P : List ℕ}
    (hP : P ∈ paddedHSSets H) :
    2 ≤ P.length ∧ P.Nodup ∧ (∀ x ∈ P, x < H.numElements + 1) ∧
      (∀ hi : 0 < P.length, P[0]'hi < H.numElements) ∧
      (∀ (r : ℕ) (hr : r < P.length), P[r]'hr = H.numElements → r = 1 ∧ P.length = 2) := by
  obtain ⟨M', hM', rfl⟩ := List.mem_map.mp hP
  obtain ⟨hnd, hlt⟩ := cleanHSSets_nodup hM'
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hM'
  obtain ⟨Z, hZlt, hZhit⟩ := hH
  obtain ⟨x0, hx0Z, hx0M⟩ := hZhit M hM
  have hne : ((List.range H.numElements).filter fun y => M.contains y) ≠ [] := by
    intro hemp
    have hmem : x0 ∈ ((List.range H.numElements).filter fun y => M.contains y) :=
      (mem_cleanHSSets_iff H M x0).mpr ⟨hZlt x0 hx0Z, hx0M⟩
    rw [hemp] at hmem; cases hmem
  set M' := (List.range H.numElements).filter fun y => M.contains y
  have hpos : 0 < M'.length := List.length_pos_iff.mpr hne
  unfold padSingletonSet
  by_cases h1 : M'.length = 1
  · simp only [h1, ↓reduceIte]
    have hnd' : (M' ++ [H.numElements]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      exact Nat.ne_of_lt (hlt a ha)
    refine ⟨by simp [h1], hnd', ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hlt x h; omega
      · simp only [List.mem_singleton] at h; omega
    · intro hi
      have : (M' ++ [H.numElements])[0]'hi = M'[0]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [this]
      exact hlt _ (List.getElem_mem _)
    · intro r hr heq
      have hlen : (M' ++ [H.numElements]).length = 2 := by simp [h1]
      by_cases hr0 : r = 0
      · subst hr0
        have hget : (M' ++ [H.numElements])[0]'hr = M'[0]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hget] at heq
        exact absurd heq (Nat.ne_of_lt (hlt _ (List.getElem_mem _)))
      · exact ⟨by omega, hlen⟩
  · simp only [h1, ↓reduceIte]
    refine ⟨by omega, hnd, fun x hx => by have := hlt x hx; omega,
      fun hi => hlt _ (List.getElem_mem hi), fun r hr heq =>
        absurd heq (Nat.ne_of_lt (hlt _ (List.getElem_mem hr)))⟩

/-- Transport a `SubLTS` across an isomorphism of deterministic LTSs. -/
def transportSubLTS {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁} {A₂ : DetLTS S₂ E₂}
    (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (_hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (B : SubLTS A₁) : SubLTS A₂ where
  states := eS '' B.states
  events := eE '' B.events
  init_mem := ⟨A₁.init, B.init_mem, hinit⟩
  delta s e := (B.delta (eS.symm s) (eE.symm e)).map eS
  delta_mem s e s' h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    have hm := B.delta_mem (eS.symm s) (eE.symm e) t ht
    exact ⟨⟨eS.symm s, hm.1, eS.apply_symm_apply s⟩,
      ⟨eE.symm e, hm.2.1, eE.apply_symm_apply e⟩, ⟨t, hm.2.2, rfl⟩⟩

theorem transportSubLTS_hasEdge_iff {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (B : SubLTS A₁) (s : S₁) (e : E₁) (s' : S₁) :
    (transportSubLTS eS eE hinit hedge B).HasEdge (eS s) (eE e) (eS s') ↔ B.HasEdge s e s' := by
  simp only [SubLTS.hasEdge_iff, transportSubLTS, Equiv.symm_apply_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨t, ht, heq⟩ => eS.injective heq ▸ ht, fun h => ⟨s', h, rfl⟩⟩

theorem transportSubLTS_mem_states {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (B : SubLTS A₁) (s : S₁) :
    eS s ∈ (transportSubLTS eS eE hinit hedge B).states ↔ s ∈ B.states := by
  exact ⟨fun ⟨_, hu, heq⟩ => eS.injective heq ▸ hu, fun h => ⟨s, h, rfl⟩⟩

theorem transportSubLTS_mem_events {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (B : SubLTS A₁) (e : E₁) :
    eE e ∈ (transportSubLTS eS eE hinit hedge B).events ↔ e ∈ B.events := by
  exact ⟨fun ⟨_, hu, heq⟩ => eE.injective heq ▸ hu, fun h => ⟨e, h, rfl⟩⟩

private lemma detLTS_path_of_equiv {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁}
    {A₂ : DetLTS S₂ E₂} (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    {s t : S₁} {w : List E₁} (hp : A₁.Path s w t) :
    A₂.Path (eS s) (w.map eE) (eS t) := by
  induction w generalizing s with
  | nil => cases hp; exact A₂.path_refl _
  | cons e ws ih =>
    cases hp with
    | stepL hstep hrest =>
      exact A₂.path_cons ((hedge _ _ _).mp hstep) (ih hrest)

theorem isReachable_of_equiv {S₁ S₂ E₁ E₂ : Type*} {A₁ : DetLTS S₁ E₁} {A₂ : DetLTS S₂ E₂}
    (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (h : A₁.IsReachable) : A₂.IsReachable := by
  intro s
  obtain ⟨w, hw⟩ := h (eS.symm s)
  have hp := detLTS_path_of_equiv eS eE hedge hw
  rw [hinit, Equiv.apply_symm_apply] at hp
  exact ⟨w.map eE, hp⟩

theorem transportSubLTS_props {S₁ S₂ E₁ E₂ : Type*}
    {A₁ : DetLTS S₁ E₁} {A₂ : DetLTS S₂ E₂}
    (eS : S₁ ≃ S₂) (eE : E₁ ≃ E₂) (hinit : eS A₁.init = A₂.init)
    (hedge : ∀ s e s', A₁.HasEdge s e s' ↔ A₂.HasEdge (eS s) (eE e) (eS s'))
    (B : SubLTS A₁) (impl : ImplKind) :
    let B' := transportSubLTS eS eE hinit hedge B
    (B.IsReachable → B'.IsReachable) ∧
    (B.IsEdgeRemoval → B'.IsEdgeRemoval) ∧
    (B.IsEventRemoval → B'.IsEventRemoval) ∧
    (B.IsStateRemoval → B'.IsStateRemoval) ∧
    B'.removedEdges.ncard = B.removedEdges.ncard ∧
    B'.removedEvents.ncard = B.removedEvents.ncard ∧
    B'.removedStates.ncard = B.removedStates.ncard ∧
    (B.toDetLTS.HasSepProp impl ↔ B'.toDetLTS.HasSepProp impl) := by
  intro B'
  let eSB : B.states ≃ B'.states :=
    { toFun := fun s => ⟨eS s.1, ⟨s.1, s.2, rfl⟩⟩
      invFun := fun s => ⟨eS.symm s.1, by
        obtain ⟨u, hu, heq⟩ := s.2
        have : eS.symm s.1 = u := by rw [← heq]; exact eS.symm_apply_apply u
        rwa [this]⟩
      left_inv := fun s => Subtype.ext (eS.symm_apply_apply s.1)
      right_inv := fun s => Subtype.ext (eS.apply_symm_apply s.1) }
  let eEB : B.events ≃ B'.events :=
    { toFun := fun e => ⟨eE e.1, ⟨e.1, e.2, rfl⟩⟩
      invFun := fun e => ⟨eE.symm e.1, by
        obtain ⟨u, hu, heq⟩ := e.2
        have : eE.symm e.1 = u := by rw [← heq]; exact eE.symm_apply_apply u
        rwa [this]⟩
      left_inv := fun e => Subtype.ext (eE.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (eE.apply_symm_apply e.1) }
  have hB_init : eSB B.toDetLTS.init = B'.toDetLTS.init := Subtype.ext hinit
  have hB_edge : ∀ s e s',
      B.toDetLTS.HasEdge s e s' ↔ B'.toDetLTS.HasEdge (eSB s) (eEB e) (eSB s') := by
    intro s e s'
    rw [SubLTS.toDetLTS_hasEdge_iff, SubLTS.toDetLTS_hasEdge_iff]
    exact (transportSubLTS_hasEdge_iff eS eE hinit hedge B s.1 e.1 s'.1).symm
  have hreach : B.IsReachable → B'.IsReachable :=
    fun hr => isReachable_of_equiv eSB eEB hB_init hB_edge hr
  have hB'_edge_iff : ∀ s e s',
      B'.HasEdge s e s' ↔ B.HasEdge (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
    simpa [Equiv.apply_symm_apply] using
      transportSubLTS_hasEdge_iff eS eE hinit hedge B (eS.symm s) (eE.symm e) (eS.symm s')
  have hA_edge_iff : ∀ s e s',
      A₂.HasEdge s e s' ↔ A₁.HasEdge (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
    simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
  have hmemS : ∀ s, s ∈ B'.states ↔ eS.symm s ∈ B.states := fun s =>
    ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, eS.symm_apply_apply]; exact hu,
      fun h => ⟨eS.symm s, h, eS.apply_symm_apply s⟩⟩
  have hmemE : ∀ e, e ∈ B'.events ↔ eE.symm e ∈ B.events := fun e =>
    ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, eE.symm_apply_apply]; exact hu,
      fun h => ⟨eE.symm e, h, eE.apply_symm_apply e⟩⟩
  refine ⟨hreach, ?_, ?_, ?_, ?_, ?_, ?_, hasSepProp_iff_of_equiv impl eSB eEB hB_edge⟩
  · intro hBe
    exact ⟨hreach hBe.1, fun s e s' htr =>
      (hA_edge_iff s e s').mpr (hBe.2 _ _ _ ((hB'_edge_iff s e s').mp htr))⟩
  · intro hBev
    refine ⟨hreach hBev.1, fun e he s s' => ?_⟩
    rw [hB'_edge_iff, hA_edge_iff]
    exact hBev.2 _ ((hmemE e).mp he) _ _
  · intro hBs
    refine ⟨hreach hBs.1, fun e he s hs s' hs' => ?_, fun s e s' hAtr hnotB => ?_⟩
    · rw [hB'_edge_iff, hA_edge_iff]
      exact hBs.2.1 _ ((hmemE e).mp he) _ ((hmemS s).mp hs) _ ((hmemS s').mp hs')
    · rcases hBs.2.2 _ _ _ ((hA_edge_iff s e s').mp hAtr)
        (fun h => hnotB ((hB'_edge_iff s e s').mpr h)) with h | h
      · exact Or.inl (fun hm => h ((hmemS s).mp hm))
      · exact Or.inr (fun hm => h ((hmemS s').mp hm))
  · let f : S₁ × E₁ × S₁ → S₂ × E₂ × S₂ := fun t => (eS t.1, eE t.2.1, eS t.2.2)
    have hf : Function.Injective f := fun a b hab => by
      simp only [f, Prod.mk.injEq] at hab
      exact Prod.ext (eS.injective hab.1) (Prod.ext (eE.injective hab.2.1) (eS.injective hab.2.2))
    have himg : f '' B.removedEdges = B'.removedEdges := by
      ext ⟨s, e, s'⟩
      simp only [Set.mem_image, SubLTS.mem_removedEdges_iff, f]
      constructor
      · rintro ⟨⟨u, a, v⟩, ⟨hA, hnotB⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨(hedge u a v).mp hA, fun h => hnotB ((transportSubLTS_hasEdge_iff ..).mp h)⟩
      · rintro ⟨hA, hnotB⟩
        refine ⟨(eS.symm s, eE.symm e, eS.symm s'),
          ⟨(hA_edge_iff s e s').mp hA, fun h => hnotB ((hB'_edge_iff s e s').mpr h)⟩, ?_⟩
        simp
    rw [← himg, Set.ncard_image_of_injective _ hf]
  · have himg : eE '' B.removedEvents = B'.removedEvents := by
      ext e
      simp only [Set.mem_image, SubLTS.mem_removedEvents_iff]
      exact ⟨fun ⟨a, ha, heq⟩ => fun hm => by
          have := (hmemE e).mp hm; rw [← heq, eE.symm_apply_apply] at this; exact ha this,
        fun h => ⟨eE.symm e, fun hm => h ((hmemE e).mpr hm), eE.apply_symm_apply e⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ eE.injective]
  · have himg : eS '' B.removedStates = B'.removedStates := by
      ext s
      simp only [Set.mem_image, SubLTS.mem_removedStates_iff]
      exact ⟨fun ⟨u, hu, heq⟩ => fun hm => by
          have := (hmemS s).mp hm; rw [← heq, eS.symm_apply_apply] at this; exact hu this,
        fun h => ⟨eS.symm s, fun hm => h ((hmemS s).mpr hm), eS.apply_symm_apply s⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ eS.injective]

/-! ### Typed LTS construction for Section 3.1 (and Section 5.1) -/

/-- States of the Section 3.1 / 5.1 gadget LTS for universe size `n` and padded sets `Ps`. -/
inductive ERState (n : ℕ) (Ps : List (List ℕ)) where
  | init : ERState n Ps
  | t (i : Fin Ps.length) (j : Fin (n + 1)) (k : Fin (Ps[i.1].length + 2)) : ERState n Ps
  | f (r : Fin n) (b : Fin 2) : ERState n Ps
  | fy (c : Fin (n + 1)) (b : Fin 2) : ERState n Ps
  deriving DecidableEq

/-- Events of the Section 3.1 / 5.1 gadget LTS. -/
inductive EREvent (n : ℕ) (Ps : List (List ℕ)) where
  | var (r : Fin n) : EREvent n Ps
  | dummyY : EREvent n Ps
  | a (h : Fin (n + 1)) : EREvent n Ps
  | u (i : Fin Ps.length) (j : Fin (n + 1)) : EREvent n Ps
  | v (r : Fin n) : EREvent n Ps
  | vy (c : Fin (n + 1)) : EREvent n Ps
  deriving DecidableEq

instance instFiniteERState {n : ℕ} {Ps : List (List ℕ)} : Finite (ERState n Ps) := by
  let f : ERState n Ps →
      Unit ⊕ (Σ i : Fin Ps.length, Fin (n + 1) × Fin (Ps[i.1].length + 2)) ⊕
        (Fin n × Fin 2) ⊕ (Fin (n + 1) × Fin 2)
    | .init => Sum.inl ()
    | .t i j k => Sum.inr (Sum.inl ⟨i, j, k⟩)
    | .f r b => Sum.inr (Sum.inr (Sum.inl (r, b)))
    | .fy c b => Sum.inr (Sum.inr (Sum.inr (c, b)))
  refine Finite.of_injective f fun s₁ s₂ h => ?_
  cases s₁ <;> cases s₂ <;> simp only [f, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, Sigma.mk.injEq] at h
  · rfl
  · rcases h with ⟨rfl, hjk⟩
    rw [heq_eq_eq, Prod.mk.injEq] at hjk
    rw [hjk.1, hjk.2]
  · rw [h.1, h.2]
  · rw [h.1, h.2]

instance instFiniteEREvent {n : ℕ} {Ps : List (List ℕ)} : Finite (EREvent n Ps) :=
  Finite.of_injective
    (fun e : EREvent n Ps =>
      match e with
      | .var r => Sum.inl (Sum.inl r)
      | .dummyY => Sum.inl (Sum.inr ())
      | .a h => Sum.inr (Sum.inl (Sum.inl h))
      | .u i j => Sum.inr (Sum.inl (Sum.inr (i, j)))
      | .v r => Sum.inr (Sum.inr (Sum.inl r))
      | .vy c => Sum.inr (Sum.inr (Sum.inr c)))
    (by
      rintro (_ | _ | _ | ⟨_, _⟩ | _ | _) (_ | _ | _ | ⟨_, _⟩ | _ | _) h <;>
        cases h <;> rfl)

/-- Convert an element `x < n + 1` of a padded set into its internal event (`var` or `dummyY`). -/
@[expose] def erElemEvent {n : ℕ} {Ps : List (List ℕ)} (x : ℕ) (_hx : x < n + 1) : EREvent n Ps :=
  if h : x < n then .var ⟨x, h⟩ else .dummyY

theorem erElemEvent_eq_dite {n : ℕ} {Ps : List (List ℕ)} (x : ℕ) (hx : x < n + 1) :
    (erElemEvent (n := n) (Ps := Ps) x hx) = if h : x < n then .var ⟨x, h⟩ else .dummyY :=
  rfl

/-- The label of step `k < m_i + 1` along `T_{i,j}` (`P_i[0]` at `k = m_i`, else `P_i[k]`). -/
@[expose] def erStepEvent {n : ℕ} {Ps : List (List ℕ)}
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (i : Fin Ps.length) (k : ℕ) (hk : k < Ps[i.1].length + 1) : EREvent n Ps :=
  have hP := hbd Ps[i.1] (List.getElem_mem i.2)
  if hk' : k < Ps[i.1].length then
    erElemEvent (Ps[i.1][k]'hk') (hP.2 _ (List.getElem_mem hk'))
  else
    erElemEvent (Ps[i.1][0]'(by omega)) (hP.2 _ (List.getElem_mem (by omega)))

theorem erStepEvent_eq_dite {n : ℕ} {Ps : List (List ℕ)}
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (i : Fin Ps.length) (k : ℕ) (hk : k < Ps[i.1].length + 1) :
    erStepEvent hbd i k hk =
      have hP := hbd Ps[i.1] (List.getElem_mem i.2)
      if hk' : k < Ps[i.1].length then
        erElemEvent (Ps[i.1][k]'hk') (hP.2 _ (List.getElem_mem hk'))
      else
        erElemEvent (Ps[i.1][0]'(by omega)) (hP.2 _ (List.getElem_mem (by omega))) :=
  rfl

/-- The deterministic LTS `A` of Section 3.1 (reused in Section 5.1). -/
@[expose] def erDetLTS (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1) :
    DetLTS (ERState n Ps) (EREvent n Ps) where
  init := .init
  delta s e :=
    match s with
    | .init =>
      match e with
      | .u i j => some (.t i j ⟨0, by omega⟩)
      | .v r => some (.f r 0)
      | .vy c => some (.fy c 0)
      | _ => none
    | .t i j k =>
      if hk : k.1 < Ps[i.1].length + 1 then
        if e = erStepEvent hbd i k.1 hk then
          some (.t i j ⟨k.1 + 1, by omega⟩)
        else none
      else none
    | .f r b =>
      if b.1 = 0 then
        match e with
        | .var r' => if r' = r then some (.f r 1) else none
        | .a _ => some (.f r 1)
        | _ => none
      else none
    | .fy c b =>
      if b.1 = 0 then
        match e with
        | .dummyY => some (.fy c 1)
        | .a _ => some (.fy c 1)
        | _ => none
      else none

theorem erDetLTS_delta_init (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1) (e : EREvent n Ps) :
    (erDetLTS n Ps hbd).delta .init e =
      match e with
      | .u i j => some (.t i j ⟨0, by omega⟩)
      | .v r => some (.f r 0)
      | .vy c => some (.fy c 0)
      | _ => none :=
  rfl

theorem erDetLTS_delta_t (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (i : Fin Ps.length) (j : Fin (n + 1)) (k : Fin (Ps[i.1].length + 2)) (e : EREvent n Ps) :
    (erDetLTS n Ps hbd).delta (.t i j k) e =
      if hk : k.1 < Ps[i.1].length + 1 then
        if e = erStepEvent hbd i k.1 hk then
          some (.t i j ⟨k.1 + 1, by omega⟩)
        else none
      else none :=
  rfl

theorem erDetLTS_delta_f (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (r : Fin n) (b : Fin 2) (e : EREvent n Ps) :
    (erDetLTS n Ps hbd).delta (.f r b) e =
      if b.1 = 0 then
        match e with
        | .var r' => if r' = r then some (.f r 1) else none
        | .a _ => some (.f r 1)
        | _ => none
      else none :=
  rfl

theorem erDetLTS_delta_fy (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (c : Fin (n + 1)) (b : Fin 2) (e : EREvent n Ps) :
    (erDetLTS n Ps hbd).delta (.fy c b) e =
      if b.1 = 0 then
        match e with
        | .dummyY => some (.fy c 1)
        | .a _ => some (.fy c 1)
        | _ => none
      else none :=
  rfl

theorem erDetLTS_isReachable (n : ℕ) (Ps : List (List ℕ))
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1) :
    (erDetLTS n Ps hbd).IsReachable := by
  intro s
  cases s with
  | init => exact ⟨[], (erDetLTS n Ps hbd).path_refl _⟩
  | f r b =>
    fin_cases b
    · exact ⟨[.v r], (erDetLTS n Ps hbd).path_single rfl⟩
    · exact ⟨[.v r, .a 0],
        (erDetLTS n Ps hbd).path_cons rfl ((erDetLTS n Ps hbd).path_single rfl)⟩
  | fy c b =>
    fin_cases b
    · exact ⟨[.vy c], (erDetLTS n Ps hbd).path_single rfl⟩
    · exact ⟨[.vy c, .a 0],
        (erDetLTS n Ps hbd).path_cons rfl ((erDetLTS n Ps hbd).path_single rfl)⟩
  | t i j k =>
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => exact ⟨[.u i j], (erDetLTS n Ps hbd).path_single rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hstep : (erDetLTS n Ps hbd).HasEdge (.t i j ⟨k, by omega⟩)
          (erStepEvent hbd i k (by omega)) (.t i j ⟨k + 1, hk⟩) := by
        have hk' : k < Ps[i.1].length + 1 := by omega
        simp only [DetLTS.hasEdge_iff, erDetLTS, hk', ↓reduceDIte, ↓reduceIte]
      exact ⟨w ++ [erStepEvent hbd i k (by omega)],
        (erDetLTS n Ps hbd).path_comp hw ((erDetLTS n Ps hbd).path_single hstep)⟩

/-! ### Lemma 3 (`lem:edge_removal_essp_implies_hs`) -/

/-- Effect sum along the interior subpath `t(i,j,1) → ... → t(i,j,m_i)` of `T_{i,j}` in any
sub-LTS `B` where that subpath is intact. -/
private lemma er_subpath_sup {n : ℕ} {Ps : List (List ℕ)}
    {hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1}
    {B : SubLTS (erDetLTS n Ps hbd)} (R : Region B.toDetLTS)
    (i : Fin Ps.length) (j : Fin (n + 1))
    (hsteps : ∀ (k : ℕ), 1 ≤ k → ∀ (_hk' : k < Ps[i.1].length),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k (by omega))
        (.t i j ⟨k + 1, by omega⟩)) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (_hm : m ≤ Ps[i.1].length)
      (h1 : (.t i j ⟨1, by have := (hbd _ (List.getElem_mem i.2)).1; omega⟩) ∈ B.states)
      (hm_st : (.t i j ⟨m, by omega⟩) ∈ B.states),
      (R.sup ⟨.t i j ⟨m, by omega⟩, hm_st⟩ : ℤ) =
        (R.sup ⟨.t i j ⟨1, by have := (hbd _ (List.getElem_mem i.2)).1; omega⟩, h1⟩ : ℤ) +
          ∑ k ∈ Finset.Ico 1 m,
            if hk : 1 ≤ k ∧ k < Ps[i.1].length then
              R.effect ⟨erStepEvent hbd i k (by omega),
                (B.delta_mem _ _ _ (hsteps k hk.1 hk.2)).2.1⟩
            else 0 := by
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m ih =>
    intro hm1 hm h1 hm_st
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, add_zero]
    · have hlt : 1 ≤ m ∧ m < Ps[i.1].length := ⟨by omega, by omega⟩
      have htr := hsteps m hlt.1 hlt.2
      have hm_prev : (.t i j ⟨m, by omega⟩) ∈ B.states := (B.delta_mem _ _ _ htr).1
      have hev_mem : erStepEvent hbd i m (by omega) ∈ B.events := (B.delta_mem _ _ _ htr).2.1
      have heq_step : (R.sup ⟨.t i j ⟨m + 1, by omega⟩, hm_st⟩ : ℤ) =
          (R.sup ⟨.t i j ⟨m, by omega⟩, hm_prev⟩ : ℤ) +
            R.effect ⟨erStepEvent hbd i m (by omega), hev_mem⟩ := by
        have htr' : B.toDetLTS.HasEdge ⟨.t i j ⟨m, by omega⟩, hm_prev⟩
            ⟨erStepEvent hbd i m (by omega), hev_mem⟩ ⟨.t i j ⟨m + 1, by omega⟩, hm_st⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr
        have hle := R.edge_le _ _ _ htr'
        have heq := R.edge_eq _ _ _ htr'
        simp only [Region.effect_eq]
        omega
      rw [heq_step, ih (by omega) (by omega) h1 hm_prev, Finset.sum_Ico_succ_top (by omega)]
      simp only [hlt.1, hlt.2, and_self, ↓reduceDIte]
      ring

/-- Core ESSP contradiction lemma shared by Section 3.1 (edge removal) and Section 5.1 (state
removal): if in a sub-LTS `B` with ESSP, some copy `T_{i,j}` is completely intact, some `a_h`
occurs in every intact `F_r` and some intact `Fy_c`, and every `F_r` for `r ∈ M_i` is intact, then
`False`. -/
theorem er_essp_contradiction {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd)}
    (hESSP : B.toDetLTS.HasESSP)
    (i : Fin (paddedHSSets H).length) (j : Fin (H.numElements + 1))
    (hT : ∀ (k : ℕ) (hk : k < (paddedHSSets H)[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k hk) (.t i j ⟨k + 1, by omega⟩))
    (hT_no : B.toDetLTS.NotOccurs
      ⟨.t i j ⟨1, by have := (hbd _ (List.getElem_mem i.2)).1; omega⟩,
        (B.delta_mem _ _ _ (hT 0 (by omega))).2.2⟩
      ⟨erStepEvent hbd i 0 (by omega), (B.delta_mem _ _ _ (hT 0 (by omega))).2.1⟩)
    (h0 : Fin (H.numElements + 1))
    (hFy : ∃ c : Fin (H.numElements + 1),
      B.HasEdge (.fy c 0) .dummyY (.fy c 1) ∧ B.HasEdge (.fy c 0) (.a h0) (.fy c 1))
    (hF : ∀ r : Fin H.numElements, r.1 ∈ (paddedHSSets H)[i.1] →
      B.HasEdge (.f r 0) (.var r) (.f r 1) ∧ B.HasEdge (.f r 0) (.a h0) (.f r 1)) :
    False := by
  let n := H.numElements
  let Ps := paddedHSSets H
  have hPprops := paddedHSSets_props hH (List.getElem_mem i.2)
  have hlen : 2 ≤ Ps[i.1].length := hPprops.1
  have hnd : Ps[i.1].Nodup := hPprops.2.1
  have hlt_all := hPprops.2.2.1
  have h0lt : 0 < Ps[i.1].length := by dsimp only [Ps] at hlen ⊢; omega
  have he0_lt : Ps[i.1][0]'h0lt < n := hPprops.2.2.2.1 h0lt
  let r0 : Fin n := ⟨Ps[i.1][0]'h0lt, he0_lt⟩
  have hmlt1 : Ps[i.1].length < (paddedHSSets H)[i.1].length + 1 := Nat.lt_succ_self _
  have hmlt2 : Ps[i.1].length < (paddedHSSets H)[i.1].length + 2 := Nat.lt_succ_of_lt hmlt1
  have hstep0_eq : erStepEvent hbd i 0 (by omega) = EREvent.var r0 := by
    dsimp only [n, Ps, r0] at h0lt he0_lt ⊢
    simp only [erStepEvent, erElemEvent, h0lt, he0_lt, ↓reduceDIte]
  have hstepLast_eq : erStepEvent hbd i Ps[i.1].length hmlt1 = EREvent.var r0 := by
    dsimp only [n, Ps, r0] at h0lt he0_lt ⊢
    simp only [erStepEvent, erElemEvent, lt_irrefl, he0_lt, ↓reduceDIte]
  have ht0_tr := hT 0 (by omega)
  have htlast_tr := hT Ps[i.1].length hmlt1
  have ht0_st : ERState.t i j ⟨0, by omega⟩ ∈ B.states := (B.delta_mem _ _ _ ht0_tr).1
  have ht1_st : ERState.t i j ⟨1, by omega⟩ ∈ B.states := (B.delta_mem _ _ _ ht0_tr).2.2
  have htm_st : ERState.t i j ⟨Ps[i.1].length, hmlt2⟩ ∈ B.states :=
    (B.delta_mem _ _ _ htlast_tr).1
  have he0_ev : erStepEvent hbd i 0 (by omega) ∈ B.events := (B.delta_mem _ _ _ ht0_tr).2.1
  obtain ⟨R, hR⟩ := hESSP ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩
    ⟨.t i j ⟨1, by omega⟩, ht1_st⟩ hT_no
  -- From `t_0 --e_0--> t_1` and `sup(t_1) < con(e_0)`, deduce `pro(e_0) < con(e_0)`,
  -- i.e. `R.effect e_0 < 0`.
  have h0_tr' : B.toDetLTS.HasEdge ⟨.t i j ⟨0, by omega⟩, ht0_st⟩
      ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ ⟨.t i j ⟨1, by omega⟩, ht1_st⟩ :=
    (SubLTS.toDetLTS_hasEdge_iff B ..).mpr ht0_tr
  have h0_le : R.con ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ ≤
      R.sup ⟨.t i j ⟨0, by omega⟩, ht0_st⟩ := R.edge_le _ _ _ h0_tr'
  have h0_eq : R.sup ⟨.t i j ⟨1, by omega⟩, ht1_st⟩ =
      R.sup ⟨.t i j ⟨0, by omega⟩, ht0_st⟩ - R.con ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ +
        R.pro ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ := R.edge_eq _ _ _ h0_tr'
  have heff0_neg : R.effect ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ < 0 := by
    simp only [Region.effect_eq]; omega
  -- From `t_{m_i} --e_0--> t_{m_i+1}` and `sup(t_1) < con(e_0) ≤ sup(t_{m_i})`,
  -- deduce `sum_{1 ≤ k < m_i} eff(e_k) > 0`.
  have hlast_le : R.con ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ ≤
      R.sup ⟨.t i j ⟨Ps[i.1].length, by omega⟩, htm_st⟩ := by
    have htr' : B.HasEdge (.t i j ⟨Ps[i.1].length, by omega⟩)
        (erStepEvent hbd i 0 (by omega)) (.t i j ⟨Ps[i.1].length + 1, by omega⟩) := by
      rw [hstep0_eq, ← hstepLast_eq]; exact htlast_tr
    have htr'' : B.toDetLTS.HasEdge ⟨.t i j ⟨Ps[i.1].length, by omega⟩, htm_st⟩
        ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩
        ⟨.t i j ⟨Ps[i.1].length + 1, by omega⟩, (B.delta_mem _ _ _ htr').2.2⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr htr'
    exact R.edge_le _ _ _ htr''
  have hsum_eq := er_subpath_sup R i j (fun k _ hk' => hT k (by omega))
    Ps[i.1].length (by omega) le_rfl ht1_st htm_st
  have hsum_pos : (0 : ℤ) < ∑ k ∈ Finset.Ico 1 Ps[i.1].length,
      if hk : 1 ≤ k ∧ k < Ps[i.1].length then
        R.effect ⟨erStepEvent hbd i k (by omega),
          (B.delta_mem _ _ _ (hT k (by omega))).2.1⟩
      else 0 := by
    dsimp only [Ps] at hlast_le hsum_eq hR ⊢
    omega
  -- Therefore some `1 ≤ k < m_i` has `R.effect (e_k) > 0`.
  have hex_pos : ∃ k ∈ Finset.Ico 1 Ps[i.1].length,
      (0 : ℤ) < if hk : 1 ≤ k ∧ k < Ps[i.1].length then
        R.effect ⟨erStepEvent hbd i k (by omega),
          (B.delta_mem _ _ _ (hT k (by omega))).2.1⟩
      else 0 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ k ∈ Finset.Ico 1 Ps[i.1].length,
        (if hk : 1 ≤ k ∧ k < Ps[i.1].length then
          R.effect ⟨erStepEvent hbd i k (by omega),
            (B.delta_mem _ _ _ (hT k (by omega))).2.1⟩
        else 0) ≤ 0 := Finset.sum_nonpos hall
    omega
  obtain ⟨k, hkmem, hkpos⟩ := hex_pos
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hkmem).1
  have hklt : k < Ps[i.1].length := (Finset.mem_Ico.mp hkmem).2
  simp only [hk1, hklt, and_self, ↓reduceDIte] at hkpos
  -- Compare effects of `e_0` (`< 0`) and `e_k` (`> 0`) against `a_{h0}` via `F_{r0}` and `F_{r_k}`.
  have h_same_eff : ∀ {s s' : ERState n Ps} {e₁ e₂ : EREvent n Ps}
      (h1 : B.HasEdge s e₁ s') (h2 : B.HasEdge s e₂ s'),
      R.effect ⟨e₁, (B.delta_mem _ _ _ h1).2.1⟩ = R.effect ⟨e₂, (B.delta_mem _ _ _ h2).2.1⟩ := by
    intro s s' e₁ e₂ h1 h2
    have hm1 := B.delta_mem _ _ _ h1
    have hm2 := B.delta_mem _ _ _ h2
    have h1' : B.toDetLTS.HasEdge ⟨s, hm1.1⟩ ⟨e₁, hm1.2.1⟩ ⟨s', hm1.2.2⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr h1
    have h2' : B.toDetLTS.HasEdge ⟨s, hm2.1⟩ ⟨e₂, hm2.2.1⟩ ⟨s', hm2.2.2⟩ :=
      (SubLTS.toDetLTS_hasEdge_iff B ..).mpr h2
    have le1 := R.edge_le _ _ _ h1'
    have eq1 := R.edge_eq _ _ _ h1'
    have le2 := R.edge_le _ _ _ h2'
    have eq2 := R.edge_eq _ _ _ h2'
    simp only [Region.effect_eq]
    omega
  obtain ⟨hFr0_x, hFr0_a⟩ := hF r0 (List.getElem_mem (by omega))
  have ha_neg : R.effect ⟨.a h0, (B.delta_mem _ _ _ hFr0_a).2.1⟩ < 0 := by
    have heq := h_same_eff hFr0_x hFr0_a
    have h0' : (⟨EREvent.var r0, (B.delta_mem _ _ _ hFr0_x).2.1⟩ : B.events) =
        ⟨erStepEvent hbd i 0 (by omega), he0_ev⟩ := Subtype.ext hstep0_eq.symm
    rw [h0'] at heq
    omega
  have ha_pos : 0 < R.effect ⟨.a h0, (B.delta_mem _ _ _ hFr0_a).2.1⟩ := by
    dsimp only [n, Ps] at hklt
    by_cases hxn : (paddedHSSets H)[i.1][k]'hklt < H.numElements
    · let rk : Fin n := ⟨(paddedHSSets H)[i.1][k]'hklt, hxn⟩
      have hstepk_eq : erStepEvent hbd i k (by omega) = EREvent.var rk := by
        simp only [erStepEvent, erElemEvent, hklt, hxn, ↓reduceDIte, rk]
      obtain ⟨hFrk_x, hFrk_a⟩ := hF rk (List.getElem_mem hklt)
      have heq := h_same_eff hFrk_x hFrk_a
      have hk' : (⟨EREvent.var rk, (B.delta_mem _ _ _ hFrk_x).2.1⟩ : B.events) =
          ⟨erStepEvent hbd i k (by omega), (B.delta_mem _ _ _ (hT k (by omega))).2.1⟩ :=
        Subtype.ext hstepk_eq.symm
      rw [hk'] at heq
      have ha' : (⟨EREvent.a h0, (B.delta_mem _ _ _ hFrk_a).2.1⟩ : B.events) =
          ⟨EREvent.a h0, (B.delta_mem _ _ _ hFr0_a).2.1⟩ := Subtype.ext rfl
      rw [ha'] at heq
      omega
    · have hstepk_eq : erStepEvent hbd i k (by omega) = EREvent.dummyY := by
        simp only [erStepEvent, erElemEvent, hklt, hxn, ↓reduceDIte]
      obtain ⟨c, hFyc_y, hFyc_a⟩ := hFy
      have heq := h_same_eff hFyc_y hFyc_a
      have hk' : (⟨EREvent.dummyY, (B.delta_mem _ _ _ hFyc_y).2.1⟩ : B.events) =
          ⟨erStepEvent hbd i k (by omega), (B.delta_mem _ _ _ (hT k (by omega))).2.1⟩ :=
        Subtype.ext hstepk_eq.symm
      rw [hk'] at heq
      have ha' : (⟨EREvent.a h0, (B.delta_mem _ _ _ hFyc_a).2.1⟩ : B.events) =
          ⟨EREvent.a h0, (B.delta_mem _ _ _ hFr0_a).2.1⟩ := Subtype.ext rfl
      rw [ha'] at heq
      omega
  omega

/-- **Lemma 3 (`lem:edge_removal_essp_implies_hs`)**: If `B` is an edge removal of `erDetLTS`
removing at most `n` edges that has the ESSP, then the set of variables `r < n` whose `F_r` gadget
lost its `var r` edge is a hitting set of `H` of size `≤ B.removedEdges.ncard`. -/
theorem edge_removal_essp_implies_hs {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd)}
    (hBe : B.IsEdgeRemoval) (hcard : B.removedEdges.ncard ≤ H.numElements)
    (hESSP : B.toDetLTS.HasESSP) :
    ∃ Z : Finset ℕ, Z ⊆ Finset.range H.numElements ∧
      (∀ r (hr : r < H.numElements), r ∈ Z ↔
        ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1)) ∧
      H.IsHittingSet Z ∧ Z.card ≤ B.removedEdges.ncard := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
  let Z : Finset ℕ := (Finset.range n).filter fun r =>
    if hr : r < n then
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1)
    else false
  have hZmem : ∀ r (hr : r < n), r ∈ Z ↔
      ¬ B.HasEdge (.f ⟨r, hr⟩ 0) (.var ⟨r, hr⟩) (.f ⟨r, hr⟩ 1) := by
    intro r hr
    simp [Z, hr]
  -- First bound `Z.card ≤ B.removedEdges.ncard` by injection `r ↦ (f r 0, var r, f r 1)`.
  have hZcard : Z.card ≤ B.removedEdges.ncard := by
    let f : ℕ → ERState n Ps × EREvent n Ps × ERState n Ps := fun r =>
      if hr : r < n then (.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1)
      else (.init, .dummyY, .init)
    have hsub : f '' (Z : Set ℕ) ⊆ B.removedEdges := by
      rintro _ ⟨r, hrZ, rfl⟩
      have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hrZ)
      have hr : r < n := Finset.mem_range.mp hf.1
      simp only [f, hr, ↓reduceDIte, SubLTS.mem_removedEdges_iff]
      exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS], by simpa [hr] using hf.2⟩
    have hinj : Set.InjOn f (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      simp only [f, h1, h2, ↓reduceDIte, Prod.mk.injEq, ERState.f.injEq, Fin.mk.injEq] at heq
      exact heq.1.1
    calc Z.card = (Z : Set ℕ).ncard := (Set.ncard_coe_finset Z).symm
      _ = (f '' (Z : Set ℕ)).ncard := hinj.ncard_image.symm
      _ ≤ B.removedEdges.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨Z, Finset.filter_subset _ _, hZmem,
    ⟨fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩, hZcard⟩
  -- Pigeonhole 1: some `h0 < n + 1` has NO removed `a_{h0}` edge anywhere in `B`.
  have hex_a : ∃ h0 : Fin (n + 1),
      (∀ r : Fin n, B.HasEdge (.f r 0) (.a h0) (.f r 1)) ∧
      (∀ c : Fin (n + 1), B.HasEdge (.fy c 0) (.a h0) (.fy c 1)) := by
    by_contra hall
    push Not at hall
    have hbad : ∀ h : Fin (n + 1), ∃ e ∈ B.removedEdges, e.2.1 = EREvent.a h := by
      intro h
      by_cases h1 : ∀ r : Fin n, B.HasEdge (.f r 0) (.a h) (.f r 1)
      · obtain ⟨c, hc⟩ := hall h h1
        exact ⟨(.fy c 0, .a h, .fy c 1), ⟨by simp [DetLTS.hasEdge_iff, erDetLTS], hc⟩, rfl⟩
      · push Not at h1
        obtain ⟨r, hr⟩ := h1
        exact ⟨(.f r 0, .a h, .f r 1), ⟨by simp [DetLTS.hasEdge_iff, erDetLTS], hr⟩, rfl⟩
    choose! g hg_mem hg_ev using hbad
    have hinj : Function.Injective g := fun h₁ h₂ heq => by
      have := congrArg (fun t => t.2.1) heq
      rw [hg_ev h₁, hg_ev h₂] at this
      exact EREvent.a.inj this
    have hle : (Set.range g).ncard ≤ B.removedEdges.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hg_mem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨h0, hFa, hFya⟩ := hex_a
  -- Pigeonhole 2: some `c0 < n + 1` has `fy c0 0 --dummyY--> fy c0 1` intact.
  have hex_fy : ∃ c0 : Fin (n + 1),
      B.HasEdge (.fy c0 0) .dummyY (.fy c0 1) ∧ B.HasEdge (.fy c0 0) (.a h0) (.fy c0 1) := by
    by_contra hall
    push Not at hall
    let g : Fin (n + 1) → ERState n Ps × EREvent n Ps × ERState n Ps :=
      fun c => (.fy c 0, .dummyY, .fy c 1)
    have hmem : ∀ c, g c ∈ B.removedEdges := fun c => by
      change (erDetLTS n Ps hbd).HasEdge (.fy c 0) .dummyY (.fy c 1) ∧
        ¬ B.HasEdge (.fy c 0) .dummyY (.fy c 1)
      exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS], fun hy => hall c hy (hFya c)⟩
    have hinj : Function.Injective g := fun c₁ c₂ heq => by
      simp only [g, Prod.mk.injEq, ERState.fy.injEq] at heq; exact heq.1.1
    have hle : (Set.range g).ncard ≤ B.removedEdges.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  -- Now prove `Z` hits every `M ∈ H.sets`.
  intro M hM
  obtain ⟨i_idx, hi_lt, hi_eq⟩ := List.getElem_of_mem hM
  have hiP : i_idx < Ps.length := by simpa [Ps, paddedHSSets, cleanHSSets] using hi_lt
  let i : Fin Ps.length := ⟨i_idx, hiP⟩
  -- Pigeonhole 3: some copy `j < n + 1` of `T_{i,j}` has ALL its edges intact.
  have hex_T : ∃ j : Fin (n + 1), ∀ (k : ℕ) (hk : k < (paddedHSSets H)[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k hk) (.t i j ⟨k + 1, by omega⟩) := by
    by_contra hall
    push Not at hall
    have hbad : ∀ j : Fin (n + 1), ∃ k : ℕ, ∃ hk : k < (paddedHSSets H)[i.1].length + 1,
        (ERState.t i j ⟨k, by dsimp only [Ps]; omega⟩, erStepEvent hbd i k hk,
          ERState.t i j ⟨k + 1, by dsimp only [Ps]; omega⟩) ∈ B.removedEdges := by
      intro j
      obtain ⟨k, hk, hnot⟩ := hall j
      refine ⟨k, hk, ?_⟩
      change (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge _ _ _ ∧ ¬ B.HasEdge _ _ _
      exact ⟨by simp only [DetLTS.hasEdge_iff, erDetLTS, hk, ↓reduceDIte, ↓reduceIte], hnot⟩
    choose! k hk hmem using hbad
    let g : Fin (n + 1) → ERState n Ps × EREvent n Ps × ERState n Ps :=
      fun j => (.t i j ⟨k j, by have := hk j; dsimp only [Ps]; omega⟩,
        erStepEvent hbd i (k j) (hk j),
        .t i j ⟨k j + 1, by have := hk j; dsimp only [Ps]; omega⟩)
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      simp only [g, Prod.mk.injEq, ERState.t.injEq] at heq; exact heq.1.2.1
    have hle : (Set.range g).ncard ≤ B.removedEdges.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨j, hT⟩ := hex_T
  -- Check that `erStepEvent hbd i 0` does NOT occur at `t(i, j, 1)` in `B`.
  have hPprops := paddedHSSets_props hH (List.getElem_mem i.2)
  have hT_no : B.toDetLTS.NotOccurs
      ⟨.t i j ⟨1, by have := hPprops.1; dsimp only [Ps] at this; omega⟩,
        (B.delta_mem _ _ _ (hT 0 (by omega))).2.2⟩
      ⟨erStepEvent hbd i 0 (by omega), (B.delta_mem _ _ _ (hT 0 (by omega))).2.1⟩ := by
    rw [SubLTS.toDetLTS_notOccurs_iff, Option.eq_none_iff_forall_ne_some]
    intro s' hs'
    have hAtr := hBe.2 _ _ _ hs'
    have hlt1 : 1 < (paddedHSSets H)[i.1].length := by
      have := hPprops.1; dsimp only [Ps] at this; omega
    have hlt0 : 0 < (paddedHSSets H)[i.1].length := by omega
    have h1lt : 1 < (paddedHSSets H)[i.1].length + 1 := by omega
    have hstep1 : erStepEvent hbd i 1 h1lt =
        erElemEvent ((paddedHSSets H)[i.1][1]'hlt1)
          (hPprops.2.2.1 _ (List.getElem_mem hlt1)) := by
      dsimp only [erStepEvent]; simp [hlt1]
    have hstep0 : erStepEvent hbd i 0 (by omega) =
        erElemEvent ((paddedHSSets H)[i.1][0]'hlt0)
          (hPprops.2.2.1 _ (List.getElem_mem hlt0)) := by
      dsimp only [erStepEvent]; simp [hlt0]
    rw [DetLTS.hasEdge_iff] at hAtr
    dsimp only [erDetLTS] at hAtr
    simp only [h1lt, ↓reduceDIte] at hAtr
    split_ifs at hAtr with heq
    · rw [hstep0, hstep1] at heq
      have hne : (paddedHSSets H)[i.1][0]'hlt0 ≠ (paddedHSSets H)[i.1][1]'hlt1 := by
        intro h01
        have := (List.Nodup.getElem_inj_iff hPprops.2.1).mp h01
        omega
      have h0lt : (paddedHSSets H)[i.1][0]'hlt0 < H.numElements := hPprops.2.2.2.1 hlt0
      simp only [erElemEvent, h0lt, ↓reduceDIte] at heq
      by_cases h1lt' : (paddedHSSets H)[i.1][1]'hlt1 < H.numElements
      · simp only [h1lt', ↓reduceDIte, EREvent.var.injEq, Fin.mk.injEq] at heq
        exact hne heq
      · simp only [h1lt', ↓reduceDIte] at heq
        cases heq
  -- By `er_essp_contradiction`, some `r ∈ Ps[i]` with `r < n` must be in `Z`!
  by_contra hnot_hit
  push Not at hnot_hit
  refine er_essp_contradiction hH hbd hESSP i j hT hT_no h0 hex_fy fun r hrP => ?_
  refine ⟨?_, hFa r⟩
  by_contra hnot_edge
  have hrZ : r.1 ∈ Z := (hZmem r.1 r.2).mpr hnot_edge
  have hrM : r.1 ∈ M := by
    have hPs_eq : (paddedHSSets H)[i.1] = padSingletonSet n
        ((List.range n).filter fun y => M.contains y) := by
      simp only [paddedHSSets, cleanHSSets, i, List.getElem_map, hi_eq, n]
    rw [hPs_eq] at hrP
    unfold padSingletonSet at hrP
    split_ifs at hrP with h1
    · rcases List.mem_append.mp hrP with h | h
      · exact ((mem_cleanHSSets_iff H M r.1).mp h).2
      · simp only [List.mem_singleton] at h; omega
    · exact ((mem_cleanHSSets_iff H M r.1).mp hrP).2
  exact hnot_hit r.1 hrZ hrM

/-! ### Lemma 4 (`lem:edge_removal_hs_implies_essp_and_ssp`): Explicit regions `R_0`–`R_5` -/

/-- Helper constructing a `Region` on any sub-LTS `B` of `erDetLTS` whose events include all
events (`B.events = Set.univ`), given:
- `conE, proE : EREvent n Ps → ℕ` on internal events (`var`, `dummyY`, `a`),
- `supT : Fin Ps.length → Fin (n + 1) → ℕ → ℕ`, `supF : Fin n → Fin 2 → ℕ`,
  `supFy : Fin (n + 1) → Fin 2 → ℕ`, `supI : ℕ`,
automatically choosing valid `(con, pro)` for the single-occurrence root events `u, v, vy`. -/
def mkERRegion {n : ℕ} {Ps : List (List ℕ)}
    {hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1}
    {B : SubLTS (erDetLTS n Ps hbd)} (hsub : ∀ s e s', B.HasEdge s e s' →
      (erDetLTS n Ps hbd).HasEdge s e s')
    (supI : ℕ)
    (supT : Fin Ps.length → Fin (n + 1) → ℕ → ℕ)
    (supF : Fin n → Fin 2 → ℕ)
    (supFy : Fin (n + 1) → Fin 2 → ℕ)
    (conInt proInt : EREvent n Ps → ℕ)
    (hT_ok : ∀ i j (k : ℕ) (hk : k < Ps[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, Nat.lt_succ_of_lt hk⟩) (erStepEvent hbd i k hk)
        (.t i j ⟨k + 1, Nat.succ_lt_succ hk⟩) →
      conInt (erStepEvent hbd i k hk) ≤ supT i j k ∧
      supT i j (k + 1) =
        supT i j k - conInt (erStepEvent hbd i k hk) + proInt (erStepEvent hbd i k hk))
    (hFx_ok : ∀ r : Fin n, B.HasEdge (.f r 0) (.var r) (.f r 1) →
      conInt (.var r) ≤ supF r 0 ∧
      supF r 1 = supF r 0 - conInt (.var r) + proInt (.var r))
    (hFa_ok : ∀ (r : Fin n) (h : Fin (n + 1)), B.HasEdge (.f r 0) (.a h) (.f r 1) →
      conInt (.a h) ≤ supF r 0 ∧
      supF r 1 = supF r 0 - conInt (.a h) + proInt (.a h))
    (hFyy_ok : ∀ c : Fin (n + 1), B.HasEdge (.fy c 0) .dummyY (.fy c 1) →
      conInt .dummyY ≤ supFy c 0 ∧
      supFy c 1 = supFy c 0 - conInt .dummyY + proInt .dummyY)
    (hFya_ok : ∀ (c h : Fin (n + 1)), B.HasEdge (.fy c 0) (.a h) (.fy c 1) →
      conInt (.a h) ≤ supFy c 0 ∧
      supFy c 1 = supFy c 0 - conInt (.a h) + proInt (.a h)) :
    Region B.toDetLTS where
  sup s :=
    match s.1 with
    | .init => supI
    | .t i j k => supT i j k.1
    | .f r b => supF r b
    | .fy c b => supFy c b
  con e :=
    match e.1 with
    | .u i j => supI - supT i j 0
    | .v r => supI - supF r 0
    | .vy c => supI - supFy c 0
    | e' => conInt e'
  pro e :=
    match e.1 with
    | .u i j => supT i j 0 - supI
    | .v r => supF r 0 - supI
    | .vy c => supFy c 0 - supI
    | e' => proInt e'
  edge_le s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, erDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals dsimp only; omega
    | t i j k =>
      simp only [DetLTS.hasEdge_iff, erDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA
        subst hA; subst heq
        have hstep := (hT_ok i j k.1 hk hB).1
        dsimp only [erStepEvent, erElemEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | f r b =>
      fin_cases b
      · cases e with
        | var r' =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte] at hA
          split_ifs at hA with hr
          · rcases hr.symm with rfl; simp only [Option.some.injEq] at hA; subst hA
            exact (hFx_ok r hB).1
        | a h =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFa_ok r h hB).1
        | _ => simp [DetLTS.hasEdge_iff, erDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, erDetLTS] at hA
    | fy c b =>
      fin_cases b
      · cases e with
        | dummyY =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFyy_ok c hB).1
        | a h =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFya_ok c h hB).1
        | _ => simp [DetLTS.hasEdge_iff, erDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, erDetLTS] at hA
  edge_eq s e s' htr := by
    have hB : B.HasEdge s.1 e.1 s'.1 := (SubLTS.toDetLTS_hasEdge_iff B s e s').mp htr
    have hA := hsub _ _ _ hB
    rcases s with ⟨s, hs⟩; rcases e with ⟨e, he⟩; rcases s' with ⟨s', hs'⟩
    cases s with
    | init =>
      cases e <;> simp only [DetLTS.hasEdge_iff, erDetLTS, Option.some.injEq, reduceCtorEq] at hA
      all_goals subst hA; dsimp only; omega
    | t i j k =>
      simp only [DetLTS.hasEdge_iff, erDetLTS] at hA
      split_ifs at hA with hk heq
      · simp only [Option.some.injEq] at hA
        subst hA; subst heq
        have hstep := (hT_ok i j k.1 hk hB).2
        dsimp only [erStepEvent, erElemEvent] at hstep ⊢
        split_ifs at hstep ⊢ <;> exact hstep
    | f r b =>
      fin_cases b
      · cases e with
        | var r' =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte] at hA
          split_ifs at hA with hr
          · rcases hr.symm with rfl; simp only [Option.some.injEq] at hA; subst hA
            exact (hFx_ok r hB).2
        | a h =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFa_ok r h hB).2
        | _ => simp [DetLTS.hasEdge_iff, erDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, erDetLTS] at hA
    | fy c b =>
      fin_cases b
      · cases e with
        | dummyY =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFyy_ok c hB).2
        | a h =>
          simp only [DetLTS.hasEdge_iff, erDetLTS, ↓reduceIte, Option.some.injEq] at hA
          subst hA; exact (hFya_ok c h hB).2
        | _ => simp [DetLTS.hasEdge_iff, erDetLTS] at hA
      · simp [DetLTS.hasEdge_iff, erDetLTS] at hA

theorem mkERRegion_sup {n : ℕ} {Ps : List (List ℕ)}
    {hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1}
    {B : SubLTS (erDetLTS n Ps hbd)} {hsub} {supI supT supF supFy conInt proInt}
    {hT_ok hFx_ok hFa_ok hFyy_ok hFya_ok} (s : B.states) :
    (mkERRegion hsub supI supT supF supFy conInt proInt
      hT_ok hFx_ok hFa_ok hFyy_ok hFya_ok).sup s =
      match s.1 with
      | .init => supI
      | .t i j k => supT i j k.1
      | .f r b => supF r b
      | .fy c b => supFy c b := by rfl

theorem mkERRegion_con {n : ℕ} {Ps : List (List ℕ)}
    {hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1}
    {B : SubLTS (erDetLTS n Ps hbd)} {hsub} {supI supT supF supFy conInt proInt}
    {hT_ok hFx_ok hFa_ok hFyy_ok hFya_ok} (e : B.events) :
    (mkERRegion hsub supI supT supF supFy conInt proInt
      hT_ok hFx_ok hFa_ok hFyy_ok hFya_ok).con e =
      match e.1 with
      | .u i j => supI - supT i j 0
      | .v r => supI - supF r 0
      | .vy c => supI - supFy c 0
      | e' => conInt e' := by rfl

/-- Generic path support by walking `k` steps along `T_{i,j}` starting from `base`. -/
@[expose] def walkSup {n : ℕ} {Ps : List (List ℕ)}
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (conInt proInt : EREvent n Ps → ℕ) (i : Fin Ps.length) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | k + 1 =>
    if hk : k < Ps[i.1].length + 1 then
      walkSup hbd conInt proInt i base k - conInt (erStepEvent hbd i k hk) +
        proInt (erStepEvent hbd i k hk)
    else walkSup hbd conInt proInt i base k

theorem walkSup_zero {n : ℕ} {Ps : List (List ℕ)}
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (conInt proInt : EREvent n Ps → ℕ) (i : Fin Ps.length) (base : ℕ) :
    walkSup hbd conInt proInt i base 0 = base :=
  rfl

theorem walkSup_succ {n : ℕ} {Ps : List (List ℕ)}
    (hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1)
    (conInt proInt : EREvent n Ps → ℕ) (i : Fin Ps.length) (base k : ℕ) :
    walkSup hbd conInt proInt i base (k + 1) =
      if hk : k < Ps[i.1].length + 1 then
        walkSup hbd conInt proInt i base k - conInt (erStepEvent hbd i k hk) +
          proInt (erStepEvent hbd i k hk)
      else walkSup hbd conInt proInt i base k :=
  rfl

lemma walkSup_ge_sub {n : ℕ} {Ps : List (List ℕ)}
    {hbd : ∀ P ∈ Ps, 2 ≤ P.length ∧ ∀ x ∈ P, x < n + 1}
    {conInt proInt : EREvent n Ps → ℕ} {C : ℕ}
    (hC : ∀ e, conInt e ≤ C) (i : Fin Ps.length) (base k : ℕ) :
    base - k * C ≤ walkSup hbd conInt proInt i base k := by
  induction k with
  | zero => simp [walkSup]
  | succ k ih =>
    unfold walkSup
    split_ifs with hk
    · have hc := hC (erStepEvent hbd i k hk)
      have hmul : (k + 1) * C = k * C + C := by ring
      omega
    · have hmul : (k + 1) * C = k * C + C := by ring
      omega


end Papers.arxiv_2112_03605
