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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2112_03605.EdgeRemovalEmbedding
public import Papers.arxiv_2112_03605.EdgeRemovalRealization

/-!
# Section 5: State Removal for Language-Simulation, Realization, and Embedding

This module formalizes Section 5 of Devillers and Tredup (`arXiv:2112.03605`), reusing the
gadget LTSs `edgeRealFinLTS` (Section 3.1) and `edgeEmbFinLTS` (Section 3.2):

* **Section 5.1**:
  * `state_removal_essp_implies_hs` (**Lemma `lem:state_removal_essp_implies_hs`**)
  * `state_removal_hs_implies_essp_and_ssp` (**Lemma `lem:state_removal_hs_implies_essp_and_ssp`**)
  * `stateRemoval_realization_npComplete` (**Theorem `the:state_removal_realization`**)
* **Section 5.2**:
  * `state_removal_ssp_implies_hs`
    (**Lemma `lem:state_removal_language_simulation_essp_implies_vc`**)
  * `state_removal_hs_implies_ssp`
    (**Lemma `lem:state_removal_language_simulation_essp_implies_vc2`**)
  * `stateRemoval_embedding_npComplete` (**Theorem `the:state_removal_embedding`**)

## Main results

* `stateRemoval_realization_npComplete`: `StateRemovalLangSim` and `StateRemovalRealization` are
  `NP`-complete.
* `stateRemoval_embedding_npComplete`: `StateRemovalEmbedding` is `NP`-complete.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset

/-! ### Helper properties of state removals -/

private lemma stateRemoval_hasEdge_of_mem {S E : Type*} {A : DetLTS S E} {B : SubLTS A}
    (hBs : B.IsStateRemoval) {s s' : S} {e : E}
    (hA : A.HasEdge s e s') (hs : s ∈ B.states) (hs' : s' ∈ B.states) :
    B.HasEdge s e s' := by
  by_contra hnot
  rcases hBs.2.2 s e s' hA hnot with h | h
  · exact h hs
  · exact h hs'

private lemma stateRemoval_subEdge {S E : Type*} {A : DetLTS S E} {B : SubLTS A}
    (hBs : B.IsStateRemoval) {s s' : S} {e : E} (hB : B.HasEdge s e s') :
    A.HasEdge s e s' := by
  have hm := B.delta_mem _ _ _ hB
  exact (hBs.2.1 e hm.2.1 s hm.1 s' hm.2.2).mp hB

/-! ### Section 5.1: State Removal for Language-Simulation and Realization -/

/-- **Lemma `lem:state_removal_essp_implies_hs`**: If `B` is a state removal of `erDetLTS`
removing at most `n = H.numElements` states and having the ESSP, then the set `Z` of elements
`r < n` whose synchronizer gadget `F_r` lost at least one state (`f_{r,0}` or `f_{r,1}`) is a
hitting set of `H` with `Z.card ≤ |S \ S'|`. -/
theorem state_removal_essp_implies_hs {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd)}
    (hBs : B.IsStateRemoval) (hcard : B.removedStates.ncard ≤ H.numElements)
    (hESSP : B.toDetLTS.HasESSP) :
    ∃ Z : Finset ℕ, Z ⊆ Finset.range H.numElements ∧
      (∀ r (hr : r < H.numElements), r ∈ Z ↔
        ERState.f ⟨r, hr⟩ 0 ∉ B.states ∨ ERState.f ⟨r, hr⟩ 1 ∉ B.states) ∧
      H.IsHittingSet Z ∧ Z.card ≤ B.removedStates.ncard := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
  let Z : Finset ℕ := (Finset.range n).filter fun r =>
    if hr : r < n then
      ERState.f ⟨r, hr⟩ 0 ∉ B.states ∨ ERState.f ⟨r, hr⟩ 1 ∉ B.states
    else false
  have hZmem : ∀ r (hr : r < n), r ∈ Z ↔
      ERState.f ⟨r, hr⟩ 0 ∉ B.states ∨ ERState.f ⟨r, hr⟩ 1 ∉ B.states := by
    intro r hr; simp [Z, hr]
  have hZcard : Z.card ≤ B.removedStates.ncard := by
    let g : ℕ → ERState n Ps := fun r =>
      if hr : r < n then
        if ERState.f ⟨r, hr⟩ 0 ∉ B.states then .f ⟨r, hr⟩ 0 else .f ⟨r, hr⟩ 1
      else .init
    have hsub : g '' (Z : Set ℕ) ⊆ B.removedStates := by
      rintro _ ⟨r, hrZ, rfl⟩
      have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hrZ)
      have hr : r < n := Finset.mem_range.mp hf.1
      have hor : ERState.f ⟨r, hr⟩ 0 ∉ B.states ∨ ERState.f ⟨r, hr⟩ 1 ∉ B.states := by
        simpa [hr] using hf.2
      by_cases h0 : ERState.f ⟨r, hr⟩ 0 ∉ B.states
      · simp only [g, hr, h0, ↓reduceDIte, SubLTS.mem_removedStates_iff]; exact h0
      · simp only [g, hr, h0, ↓reduceDIte, ↓reduceIte, SubLTS.mem_removedStates_iff]
        exact hor.resolve_left h0
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      simp only [g, h1, h2, ↓reduceDIte] at heq
      split_ifs at heq <;> simp only [ERState.f.injEq, Fin.mk.injEq] at heq <;> exact heq.1
    calc Z.card = (Z : Set ℕ).ncard := (Set.ncard_coe_finset Z).symm
      _ = (g '' (Z : Set ℕ)).ncard := hinj.ncard_image.symm
      _ ≤ B.removedStates.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨Z, Finset.filter_subset _ _, hZmem,
    ⟨fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩, hZcard⟩
  -- Pigeonhole 1: some `c0 : Fin (n + 1)` has both `fy c0 0` and `fy c0 1` in `B.states`.
  have hex_fy : ∃ c0 : Fin (n + 1),
      B.HasEdge (.fy c0 0) .dummyY (.fy c0 1) ∧ B.HasEdge (.fy c0 0) (.a 0) (.fy c0 1) := by
    have hex_st : ∃ c0 : Fin (n + 1),
        ERState.fy c0 0 ∈ B.states ∧ ERState.fy c0 1 ∈ B.states := by
      by_contra hall
      push Not at hall
      let g : Fin (n + 1) → ERState n Ps := fun c =>
        if ERState.fy c 0 ∉ B.states then .fy c 0 else .fy c 1
      have hmem : ∀ c, g c ∈ B.removedStates := fun c => by
        by_cases h0 : ERState.fy c 0 ∉ B.states
        · simp only [g, h0, SubLTS.mem_removedStates_iff]; exact h0
        · simp only [g, h0, ↓reduceIte, SubLTS.mem_removedStates_iff]
          exact hall c (not_not.mp h0)
      have hinj : Function.Injective g := fun c₁ c₂ heq => by
        simp only [g] at heq
        split_ifs at heq <;> simp only [ERState.fy.injEq] at heq <;> exact heq.1
      have hle : (Set.range g).ncard ≤ B.removedStates.ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (Set.toFinite _)
      have hrg : (Set.range g).ncard = n + 1 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
      omega
    obtain ⟨c0, h0, h1⟩ := hex_st
    exact ⟨c0,
      stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy]) h0 h1,
      stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy]) h0 h1⟩
  -- Show `Z` hits every `M ∈ H.sets`.
  intro M hM
  obtain ⟨i_idx, hi_lt, hi_eq⟩ := List.getElem_of_mem hM
  have hiP : i_idx < Ps.length := by
    simpa [Ps, paddedHSSets_eq_map, cleanHSSets_eq_map] using hi_lt
  let i : Fin Ps.length := ⟨i_idx, hiP⟩
  -- Pigeonhole 2: some `j : Fin (n + 1)` has ALL states of `T_{i,j}` in `B.states`.
  have hex_Tj : ∃ j : Fin (n + 1),
      ∀ k : Fin ((paddedHSSets H)[i.1].length + 2), ERState.t i j k ∈ B.states := by
    by_contra hall
    push Not at hall
    choose k hk using hall
    let g : Fin (n + 1) → ERState n Ps := fun j => .t i j (k j)
    have hmem : ∀ j, g j ∈ B.removedStates := fun j => hk j
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      simp only [g, ERState.t.injEq] at heq; exact heq.2.1
    have hle : (Set.range g).ncard ≤ B.removedStates.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨j, hTj⟩ := hex_Tj
  have hT : ∀ (k : ℕ) (hk : k < (paddedHSSets H)[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k hk) (.t i j ⟨k + 1, by omega⟩) :=
    fun k hk => stateRemoval_hasEdge_of_mem hBs
      (by simp only [DetLTS.hasEdge_iff, erDetLTS_delta_t, hk, ↓reduceDIte, ↓reduceIte])
      (hTj ⟨k, by omega⟩) (hTj ⟨k + 1, by omega⟩)
  have hPprops := paddedHSSets_props hH (List.getElem_mem i.2)
  have hT_no : B.toDetLTS.NotOccurs
      ⟨.t i j ⟨1, by have := hPprops.1; omega⟩, (B.delta_mem _ _ _ (hT 0 (by omega))).2.2⟩
      ⟨erStepEvent hbd i 0 (by omega), (B.delta_mem _ _ _ (hT 0 (by omega))).2.1⟩ := by
    rw [SubLTS.toDetLTS_notOccurs_iff, Option.eq_none_iff_forall_ne_some]
    intro s' hs'
    have hAtr := stateRemoval_subEdge hBs hs'
    have hlt1 : 1 < (paddedHSSets H)[i.1].length := by
      have := hPprops.1; dsimp only [Ps] at this; omega
    have hlt0 : 0 < (paddedHSSets H)[i.1].length := by omega
    have h1lt : 1 < (paddedHSSets H)[i.1].length + 1 := by omega
    have hstep1 : erStepEvent hbd i 1 h1lt =
        erElemEvent ((paddedHSSets H)[i.1][1]'hlt1)
          (hPprops.2.2.1 _ (List.getElem_mem hlt1)) := by
      rw [erStepEvent_eq_dite]; simp [hlt1]
    have hstep0 : erStepEvent hbd i 0 (by omega) =
        erElemEvent ((paddedHSSets H)[i.1][0]'hlt0)
          (hPprops.2.2.1 _ (List.getElem_mem hlt0)) := by
      rw [erStepEvent_eq_dite]; simp [hlt0]
    rw [DetLTS.hasEdge_iff, erDetLTS_delta_t] at hAtr
    simp only [h1lt, ↓reduceDIte] at hAtr
    split_ifs at hAtr with heq
    rw [hstep0, hstep1] at heq
    have hne : (paddedHSSets H)[i.1][0]'hlt0 ≠ (paddedHSSets H)[i.1][1]'hlt1 := by
      intro h01
      have := (List.Nodup.getElem_inj_iff hPprops.2.1).mp h01
      omega
    have h0lt : (paddedHSSets H)[i.1][0]'hlt0 < H.numElements := hPprops.2.2.2.1 hlt0
    simp only [erElemEvent_eq_dite, h0lt, ↓reduceDIte] at heq
    by_cases h1lt' : (paddedHSSets H)[i.1][1]'hlt1 < H.numElements
    · simp only [h1lt', ↓reduceDIte, EREvent.var.injEq, Fin.mk.injEq] at heq
      exact hne heq
    · simp only [h1lt', ↓reduceDIte] at heq; cases heq
  by_contra hnot_hit
  push Not at hnot_hit
  refine er_essp_contradiction hH hbd hESSP i j hT hT_no 0 hex_fy fun r hrP => ?_
  have hrM : r.1 ∈ M := by
    have hPs_eq : (paddedHSSets H)[i.1] = padSingletonSet n
        ((List.range n).filter fun y => M.contains y) := by
      simp only [paddedHSSets_eq_map, cleanHSSets_eq_map, i, List.getElem_map, hi_eq, n]
    rw [hPs_eq, padSingletonSet_eq_ite] at hrP
    split_ifs at hrP with h1
    · rcases List.mem_append.mp hrP with h | h
      · exact ((mem_cleanHSSets_iff H M r.1).mp h).2
      · simp only [List.mem_singleton] at h; omega
    · exact ((mem_cleanHSSets_iff H M r.1).mp hrP).2
  have hnotZ : r.1 ∉ Z := fun hz => hnot_hit r.1 hz hrM
  have hboth := mt (hZmem r.1 r.2).mpr hnotZ
  push Not at hboth
  exact ⟨stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f])
      hboth.1 hboth.2,
    stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f])
      hboth.1 hboth.2⟩

/-- **Lemma `lem:state_removal_hs_implies_essp_and_ssp`**: From any hitting set `Z` of `H`,
removing the `|Z|` states `{f_{r,1} | r ∈ Z}` produces a reachable state removal `B` of
`erDetLTS` with `B.removedStates.ncard = Z.card` that has both SSP and ESSP. -/
theorem state_removal_hs_implies_essp_and_ssp {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    ∃ B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd),
      B.IsStateRemoval ∧ B.removedStates.ncard = Z.card ∧
      B.toDetLTS.HasSSP ∧ B.toDetLTS.HasESSP := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
  let keepS : ERState n Ps → Prop
    | .f r b => ¬ (b.1 = 1 ∧ r.1 ∈ Z)
    | _ => True
  let B : SubLTS (erDetLTS n Ps hbd) :=
    { states := {s | keepS s}
      events := Set.univ
      init_mem := trivial
      delta := fun s e =>
        if keepS s then
          match (erDetLTS n Ps hbd).delta s e with
          | some s' => if keepS s' then some s' else none
          | none => none
        else none
      delta_mem := fun s e s' h => by
        split_ifs at h with hs
        · cases hA : (erDetLTS n Ps hbd).delta s e with
          | none => rw [hA] at h; cases h
          | some t =>
            rw [hA] at h; dsimp only at h
            split_ifs at h with ht
            simp only [Option.some.injEq] at h; subst h; exact ⟨hs, trivial, ht⟩ }
  have hsub : ∀ s e s', B.HasEdge s e s' → (erDetLTS n Ps hbd).HasEdge s e s' := by
    intro s e s' h
    simp only [SubLTS.hasEdge_iff, B] at h
    split_ifs at h with hs
    · cases hA : (erDetLTS n Ps hbd).delta s e with
      | none => rw [hA] at h; cases h
      | some t =>
        rw [hA] at h; dsimp only at h
        split_ifs at h with ht
        simp only [Option.some.injEq] at h; subst h; exact hA
  have hEdge_iff : ∀ s e s', B.HasEdge s e s' ↔
      (erDetLTS n Ps hbd).HasEdge s e s' ∧ keepS s ∧ keepS s' := by
    intro s e s'
    constructor
    · intro h; have hm := B.delta_mem _ _ _ h; exact ⟨hsub _ _ _ h, hm.1, hm.2.2⟩
    · rintro ⟨hA, hs, hs'⟩
      simp only [SubLTS.hasEdge_iff, B, hs, ↓reduceIte, DetLTS.hasEdge_iff] at hA ⊢
      rw [hA]; simp only [hs', ↓reduceIte]
  have hreach : B.IsReachable := by
    rintro ⟨s, hs⟩
    cases s with
    | init => exact ⟨[], B.toDetLTS.path_refl _⟩
    | f r b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v r, trivial⟩ ⟨.f r 0, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init], trivial, hs⟩
        exact ⟨[⟨.v r, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h0_mem : ERState.f r 0 ∈ B.states := by simp [B, keepS]
        have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v r, trivial⟩ ⟨.f r 0, h0_mem⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init], trivial, h0_mem⟩
        have h2 : B.toDetLTS.HasEdge ⟨.f r 0, h0_mem⟩ ⟨.a 0, trivial⟩ ⟨.f r 1, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f], h0_mem, hs⟩
        exact ⟨[⟨.v r, trivial⟩, ⟨.a 0, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | fy c b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.vy c, trivial⟩ ⟨.fy c 0, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init], trivial, hs⟩
        exact ⟨[⟨.vy c, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.vy c, trivial⟩ ⟨.fy c 0, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init], trivial, trivial⟩
        have h2 : B.toDetLTS.HasEdge ⟨.fy c 0, trivial⟩ ⟨.a 0, trivial⟩ ⟨.fy c 1, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy], trivial, hs⟩
        exact ⟨[⟨.vy c, trivial⟩, ⟨.a 0, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | t i j k =>
      suffices ∀ (k : ℕ) (hk : k < Ps[i.1].length + 2),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.t i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.u i j, trivial⟩
            ⟨.t i j ⟨0, by omega⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init], trivial, trivial⟩
        exact ⟨[⟨.u i j, trivial⟩], B.toDetLTS.path_single h1⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Ps[i.1].length + 1 := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.t i j ⟨k, by omega⟩, trivial⟩
            ⟨erStepEvent hbd i k hk', trivial⟩ ⟨.t i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp only [DetLTS.hasEdge_iff, erDetLTS_delta_t, hk', ↓reduceDIte, ↓reduceIte],
            trivial, trivial⟩
        exact ⟨w ++ [⟨erStepEvent hbd i k hk', trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
  have hBs : B.IsStateRemoval :=
    ⟨hreach,
      fun _ _ s hs s' hs' => by rw [hEdge_iff]; exact ⟨fun h => h.1, fun h => ⟨h, hs, hs'⟩⟩,
      fun s e s' hA hnotB => by
        by_contra hboth; push Not at hboth
        exact hnotB ((hEdge_iff s e s').mpr ⟨hA, hboth.1, hboth.2⟩)⟩
  have hrem_eq : B.removedStates.ncard = Z.card := by
    let g : ℕ → ERState n Ps := fun r => if hr : r < n then .f ⟨r, hr⟩ 1 else .init
    have himg : g '' (Z : Set ℕ) = B.removedStates := by
      ext s
      simp only [Set.mem_image, Finset.mem_coe, SubLTS.mem_removedStates_iff, B,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hrZ, rfl⟩
        have hr : r < n := hZ.1 r hrZ
        simp [g, hr, keepS, hrZ]
      · intro hnot
        cases s with
        | f r b =>
          simp only [keepS, not_not] at hnot
          have hb : b = 1 := Fin.ext hnot.1; subst hb
          exact ⟨r.1, hnot.2, by simp [g, r.2]⟩
        | _ => simp [keepS] at hnot
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := hZ.1 r₁ (Finset.mem_coe.mp hr₁)
      have h2 : r₂ < n := hZ.1 r₂ (Finset.mem_coe.mp hr₂)
      simp only [g, h1, h2, ↓reduceDIte, ERState.f.injEq, Fin.mk.injEq] at heq
      exact heq.1
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  have hsep := er_subLTS_hasSSP_and_hasESSP hH hbd hZ hsub
    (fun r hrZ => by rw [hEdge_iff]; simp [keepS, hrZ])
    (fun r hrnZ => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f],
      by simp [keepS], by simp [keepS, hrnZ]⟩)
    (fun i j k hk => (hEdge_iff ..).mpr
      ⟨by dsimp only [Ps]; simp only [DetLTS.hasEdge_iff, erDetLTS_delta_t, hk, ↓reduceDIte,
          ↓reduceIte],
        trivial, trivial⟩)
    (fun c => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy],
      trivial, trivial⟩)
    (fun c h => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy],
      trivial, trivial⟩)
    (fun i j => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init],
      trivial, trivial⟩)
    (fun r => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init],
      trivial, by simp [keepS]⟩)
    (fun c => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_init],
      trivial, trivial⟩)
    (fun r h hf1 => (hEdge_iff ..).mpr ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f],
      by simp [keepS], hf1⟩)
  exact ⟨B, hBs, hrem_eq, hsep.1, hsep.2⟩

theorem stateRealReduce_mem_iff (inst : HittingSetInstance) (impl : ImplKind)
    (himpl : impl = .langSim ∨ impl = .realization) :
    edgeRealReduce inst ∈ RemovalProblem .state impl ↔ inst ∈ HittingSet := by
  rw [edgeRealReduce_eq_ite]
  by_cases hhit : inst.system.hittableBool = true
  · simp only [hhit, ↓reduceIte]
    have hH : inst.system.Hittable :=
      (HittingSetSystem.hittableBool_eq_true_iff inst.system).mp hhit
    obtain ⟨hwf, eS, eE, hinit, hedge, hreach⟩ := edgeRealFinLTS_equiv hH
    let hbd : ∀ P ∈ paddedHSSets inst.system,
        2 ≤ P.length ∧ ∀ x ∈ P, x < inst.system.numElements + 1 :=
      fun P hP => let hp := paddedHSSets_props hH hP; ⟨hp.1, hp.2.2.1⟩
    simp only [mem_RemovalProblem_state_iff, mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf', _, B, hBs, hcard, hsep⟩
      by_cases hlam : inst.system.numElements < inst.bound
      · obtain ⟨Z, hZ⟩ := hH
        have hsub : Z ⊆ Finset.range inst.system.numElements := fun x hx =>
          Finset.mem_range.mpr (hZ.1 x hx)
        have hZc : Z.card ≤ inst.system.numElements := by simpa using Finset.card_le_card hsub
        exact ⟨Z, hZ, hZc.trans hlam.le⟩
      · have hinit' : eS.symm ((edgeRealFinLTS inst.system).toDetLTS hwf.1).init =
            (erDetLTS inst.system.numElements (paddedHSSets inst.system) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s',
            ((edgeRealFinLTS inst.system).toDetLTS hwf.1).HasEdge s e s' ↔
              (erDetLTS inst.system.numElements (paddedHSSets inst.system) hbd).HasEdge
                (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B impl
        have hB's : B'.IsStateRemoval := hprops.2.2.2.1 hBs
        have hB'card : B'.removedStates.ncard ≤ inst.bound := by
          rw [hprops.2.2.2.2.2.2.1]; exact hcard
        have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp hsep
        have hB'essp : B'.toDetLTS.HasESSP := by
          rcases himpl with rfl | rfl
          · exact hB'sep
          · exact hB'sep.2
        obtain ⟨Z, _, _, hZ, hZc⟩ := state_removal_essp_implies_hs hH hbd hB's
          (hB'card.trans (Nat.le_of_not_lt hlam)) hB'essp
        exact ⟨Z, hZ, hZc.trans hB'card⟩
    · rintro ⟨Z, hZ, hZcard⟩
      obtain ⟨B, hBs, hBcard, hssp, hessp⟩ := state_removal_hs_implies_essp_and_ssp hH hbd hZ
      let B' := transportSubLTS eS eE hinit hedge B
      have hprops := transportSubLTS_props eS eE hinit hedge B impl
      have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp (by
        rcases himpl with rfl | rfl
        · exact hessp
        · exact ⟨hssp, hessp⟩)
      exact ⟨hwf, hreach, B', hprops.2.2.2.1 hBs,
        by rw [hprops.2.2.2.2.2.2.1, hBcard]; exact hZcard, hB'sep⟩
  · have hf : inst.system.hittableBool = false := Bool.eq_false_iff.mpr hhit
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_RemovalProblem_state_iff,
      mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf, _⟩; exact absurd hwf.1 (by decide)
    · rintro ⟨Z, hZ, _⟩
      exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit

/-- **Theorem `the:state_removal_realization`**: State Removal for Language-Simulation and State
Removal for Realization are `NP`-complete. -/
theorem stateRemoval_realization_npComplete :
    NPComplete encRemovalInstance StateRemovalLangSim ∧
    NPComplete encRemovalInstance StateRemovalRealization := by
  refine ⟨⟨RemovalProblem_mem_NP .state .langSim, ?_⟩,
    ⟨RemovalProblem_mem_NP .state .realization, ?_⟩⟩
  · exact HittingSet_npHard.trans
      ⟨edgeRealReduce, computableInPolyTime_edgeRealReduce,
        fun inst => (stateRealReduce_mem_iff inst .langSim (Or.inl rfl)).symm⟩
  · exact HittingSet_npHard.trans
      ⟨edgeRealReduce, computableInPolyTime_edgeRealReduce,
        fun inst => (stateRealReduce_mem_iff inst .realization (Or.inr rfl)).symm⟩

/-! ### Section 5.2: State Removal for Embedding -/

/-- **Lemma `lem:state_removal_language_simulation_essp_implies_vc`**: If `B` is a state removal
of `eeDetLTS` removing at most `n = H.numElements` states and having the SSP, then the set `Z` of
elements `r < n` whose synchronizer gadget `F_r` lost at least one state is a hitting set of `H`
with `Z.card ≤ |S \ S'|`. -/
theorem state_removal_ssp_implies_hs {H : HittingSetSystem} (_hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {B : SubLTS (eeDetLTS H.numElements (cleanHSSets H) hbd)}
    (hBs : B.IsStateRemoval) (hcard : B.removedStates.ncard ≤ H.numElements)
    (hSSP : B.toDetLTS.HasSSP) :
    ∃ Z : Finset ℕ, Z ⊆ Finset.range H.numElements ∧
      (∀ r (hr : r < H.numElements), r ∈ Z ↔
        EEState.f ⟨r, hr⟩ 0 ∉ B.states ∨ EEState.f ⟨r, hr⟩ 1 ∉ B.states) ∧
      H.IsHittingSet Z ∧ Z.card ≤ B.removedStates.ncard := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let Z : Finset ℕ := (Finset.range n).filter fun r =>
    if hr : r < n then
      EEState.f ⟨r, hr⟩ 0 ∉ B.states ∨ EEState.f ⟨r, hr⟩ 1 ∉ B.states
    else false
  have hZmem : ∀ r (hr : r < n), r ∈ Z ↔
      EEState.f ⟨r, hr⟩ 0 ∉ B.states ∨ EEState.f ⟨r, hr⟩ 1 ∉ B.states := by
    intro r hr; simp [Z, hr]
  have hZcard : Z.card ≤ B.removedStates.ncard := by
    let g : ℕ → EEState n Cs := fun r =>
      if hr : r < n then
        if EEState.f ⟨r, hr⟩ 0 ∉ B.states then .f ⟨r, hr⟩ 0 else .f ⟨r, hr⟩ 1
      else .init
    have hsub : g '' (Z : Set ℕ) ⊆ B.removedStates := by
      rintro _ ⟨r, hrZ, rfl⟩
      have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hrZ)
      have hr : r < n := Finset.mem_range.mp hf.1
      have hor : EEState.f ⟨r, hr⟩ 0 ∉ B.states ∨ EEState.f ⟨r, hr⟩ 1 ∉ B.states := by
        simpa [hr] using hf.2
      by_cases h0 : EEState.f ⟨r, hr⟩ 0 ∉ B.states
      · simp only [g, hr, h0, ↓reduceDIte, SubLTS.mem_removedStates_iff]; exact h0
      · simp only [g, hr, h0, ↓reduceDIte, ↓reduceIte, SubLTS.mem_removedStates_iff]
        exact hor.resolve_left h0
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
      have h2 : r₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
      simp only [g, h1, h2, ↓reduceDIte] at heq
      split_ifs at heq <;> simp only [EEState.f.injEq, Fin.mk.injEq] at heq <;> exact heq.1
    calc Z.card = (Z : Set ℕ).ncard := (Set.ncard_coe_finset Z).symm
      _ = (g '' (Z : Set ℕ)).ncard := hinj.ncard_image.symm
      _ ≤ B.removedStates.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨Z, Finset.filter_subset _ _, hZmem,
    ⟨fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1, ?_⟩, hZcard⟩
  intro M hM
  obtain ⟨i_idx, hi_lt, hi_eq⟩ := List.getElem_of_mem hM
  have hiC : i_idx < Cs.length := by simpa [Cs, cleanHSSets_eq_map] using hi_lt
  let i : Fin Cs.length := ⟨i_idx, hiC⟩
  have hex_Tj : ∃ jT : Fin (n + 1),
      ∀ k : Fin ((cleanHSSets H)[i.1].length + 2), EEState.t i jT k ∈ B.states := by
    by_contra hall; push Not at hall
    choose k hk using hall
    let g : Fin (n + 1) → EEState n Cs := fun j => .t i j (k j)
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      simp only [g, EEState.t.injEq] at heq; exact heq.2.1
    have hle : (Set.range g).ncard ≤ B.removedStates.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hk) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  have hex_Dj : ∃ jD : Fin (n + 1),
      ∀ k : Fin ((cleanHSSets H)[i.1].length + 1), EEState.d i jD k ∈ B.states := by
    by_contra hall; push Not at hall
    choose k hk using hall
    let g : Fin (n + 1) → EEState n Cs := fun j => .d i j (k j)
    have hinj : Function.Injective g := fun j₁ j₂ heq => by
      simp only [g, EEState.d.injEq] at heq; exact heq.2.1
    have hle : (Set.range g).ncard ≤ B.removedStates.ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hk) (Set.toFinite _)
    have hrg : (Set.range g).ncard = n + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨jT, hTj⟩ := hex_Tj
  obtain ⟨jD, hDj⟩ := hex_Dj
  by_contra hnot_hit; push Not at hnot_hit
  refine ee_ssp_contradiction hbd hSSP i jT jD
    (fun k hk => stateRemoval_hasEdge_of_mem hBs
      (by simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_t, hk, ↓reduceDIte, ↓reduceIte])
      (hTj ⟨k, by omega⟩) (hTj ⟨k + 1, by omega⟩))
    (fun k hk => stateRemoval_hasEdge_of_mem hBs
      (by simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d, hk, ↓reduceDIte, ↓reduceIte])
      (hDj ⟨k, by omega⟩) (hDj ⟨k + 1, by omega⟩))
    (stateRemoval_hasEdge_of_mem hBs
      (by simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d, lt_irrefl, ↓reduceDIte, ↓reduceIte])
      (hDj ⟨(cleanHSSets H)[i.1].length, by omega⟩) (hDj ⟨0, by omega⟩))
    (fun r hrC => by
      have hrM : r.1 ∈ M := by
        have hC_eq : (cleanHSSets H)[i.1] = (List.range n).filter fun y => M.contains y := by
          simp only [cleanHSSets_eq_map, i, List.getElem_map, hi_eq, n]
        rw [hC_eq] at hrC
        exact ((mem_cleanHSSets_iff H M r.1).mp hrC).2
      have hnotZ : r.1 ∉ Z := fun hz => hnot_hit r.1 hz hrM
      have hboth := mt (hZmem r.1 r.2).mpr hnotZ
      push Not at hboth
      exact ⟨stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f])
          hboth.1 hboth.2,
        stateRemoval_hasEdge_of_mem hBs (by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f])
          hboth.1 hboth.2⟩)

/-- **Lemma `lem:state_removal_language_simulation_essp_implies_vc2`**: From any hitting set `Z`
of `H`, removing the `|Z|` states `{f_{r,1} | r ∈ Z}` produces a reachable state removal `B` of
`eeDetLTS` with `B.removedStates.ncard = Z.card` that has the SSP. -/
theorem state_removal_hs_implies_ssp {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    ∃ B : SubLTS (eeDetLTS H.numElements (cleanHSSets H) hbd),
      B.IsStateRemoval ∧ B.removedStates.ncard = Z.card ∧ B.toDetLTS.HasSSP := by
  classical
  let n := H.numElements
  let Cs := cleanHSSets H
  let keepS : EEState n Cs → Prop
    | .f r b => ¬ (b.1 = 1 ∧ r.1 ∈ Z)
    | _ => True
  let B : SubLTS (eeDetLTS n Cs hbd) :=
    { states := {s | keepS s}
      events := Set.univ
      init_mem := trivial
      delta := fun s e =>
        if keepS s then
          match (eeDetLTS n Cs hbd).delta s e with
          | some s' => if keepS s' then some s' else none
          | none => none
        else none
      delta_mem := fun s e s' h => by
        split_ifs at h with hs
        · cases hA : (eeDetLTS n Cs hbd).delta s e with
          | none => rw [hA] at h; cases h
          | some t =>
            rw [hA] at h; dsimp only at h
            split_ifs at h with ht
            simp only [Option.some.injEq] at h; subst h; exact ⟨hs, trivial, ht⟩ }
  have hsub : ∀ s e s', B.HasEdge s e s' → (eeDetLTS n Cs hbd).HasEdge s e s' := by
    intro s e s' h
    simp only [SubLTS.hasEdge_iff, B] at h
    split_ifs at h with hs
    · cases hA : (eeDetLTS n Cs hbd).delta s e with
      | none => rw [hA] at h; cases h
      | some t =>
        rw [hA] at h; dsimp only at h
        split_ifs at h with ht
        simp only [Option.some.injEq] at h; subst h; exact hA
  have hEdge_iff : ∀ s e s', B.HasEdge s e s' ↔
      (eeDetLTS n Cs hbd).HasEdge s e s' ∧ keepS s ∧ keepS s' := by
    intro s e s'
    constructor
    · intro h; have hm := B.delta_mem _ _ _ h; exact ⟨hsub _ _ _ h, hm.1, hm.2.2⟩
    · rintro ⟨hA, hs, hs'⟩
      simp only [SubLTS.hasEdge_iff, B, hs, ↓reduceIte, DetLTS.hasEdge_iff] at hA ⊢
      rw [hA]; simp only [hs', ↓reduceIte]
  have hreach : B.IsReachable := by
    rintro ⟨s, hs⟩
    cases s with
    | init => exact ⟨[], B.toDetLTS.path_refl _⟩
    | f r b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.w r, trivial⟩ ⟨.f r 0, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_init], trivial, hs⟩
        exact ⟨[⟨.w r, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h0_mem : EEState.f r 0 ∈ B.states := by simp [B, keepS]
        have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.w r, trivial⟩ ⟨.f r 0, h0_mem⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_init], trivial, h0_mem⟩
        have h2 : B.toDetLTS.HasEdge ⟨.f r 0, h0_mem⟩ ⟨.a, trivial⟩ ⟨.f r 1, hs⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_f], h0_mem, hs⟩
        exact ⟨[⟨.w r, trivial⟩, ⟨.a, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | t i j k =>
      suffices ∀ (k : ℕ) (hk : k < Cs[i.1].length + 2),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.t i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.u i j, trivial⟩
            ⟨.t i j ⟨0, by omega⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_init], trivial, trivial⟩
        exact ⟨[⟨.u i j, trivial⟩], B.toDetLTS.path_single h1⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Cs[i.1].length + 1 := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.t i j ⟨k, by omega⟩, trivial⟩
            ⟨eeTStepEvent hbd i k hk', trivial⟩ ⟨.t i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_t, hk', ↓reduceDIte, ↓reduceIte],
            trivial, trivial⟩
        exact ⟨w ++ [⟨eeTStepEvent hbd i k hk', trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
    | d i j k =>
      suffices ∀ (k : ℕ) (hk : k < Cs[i.1].length + 1),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.d i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v i j, trivial⟩
            ⟨.d i j ⟨0, by omega⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp [DetLTS.hasEdge_iff, eeDetLTS_delta_init], trivial, trivial⟩
        exact ⟨[⟨.v i j, trivial⟩], B.toDetLTS.path_single h1⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Cs[i.1].length := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.d i j ⟨k, by omega⟩, trivial⟩
            ⟨.a, trivial⟩ ⟨.d i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff, hEdge_iff]
          exact ⟨by simp only [DetLTS.hasEdge_iff, eeDetLTS_delta_d, hk', ↓reduceDIte, ↓reduceIte],
            trivial, trivial⟩
        exact ⟨w ++ [⟨.a, trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
  have hBs : B.IsStateRemoval :=
    ⟨hreach,
      fun _ _ s hs s' hs' => by rw [hEdge_iff]; exact ⟨fun h => h.1, fun h => ⟨h, hs, hs'⟩⟩,
      fun s e s' hA hnotB => by
        by_contra hboth; push Not at hboth
        exact hnotB ((hEdge_iff s e s').mpr ⟨hA, hboth.1, hboth.2⟩)⟩
  have hrem_eq : B.removedStates.ncard = Z.card := by
    let g : ℕ → EEState n Cs := fun r => if hr : r < n then .f ⟨r, hr⟩ 1 else .init
    have himg : g '' (Z : Set ℕ) = B.removedStates := by
      ext s
      simp only [Set.mem_image, Finset.mem_coe, SubLTS.mem_removedStates_iff, B,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hrZ, rfl⟩
        have hr : r < n := hZ.1 r hrZ
        simp [g, hr, keepS, hrZ]
      · intro hnot
        cases s with
        | f r b =>
          simp only [keepS, not_not] at hnot
          have hb : b = 1 := Fin.ext hnot.1; subst hb
          exact ⟨r.1, hnot.2, by simp [g, r.2]⟩
        | _ => simp [keepS] at hnot
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := hZ.1 r₁ (Finset.mem_coe.mp hr₁)
      have h2 : r₂ < n := hZ.1 r₂ (Finset.mem_coe.mp hr₂)
      simp only [g, h1, h2, ↓reduceDIte, EEState.f.injEq, Fin.mk.injEq] at heq
      exact heq.1
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  have hssp := ee_subLTS_hasSSP hH hbd hZ hsub (fun r hrZ => by rw [hEdge_iff]; simp [keepS, hrZ])
  exact ⟨B, hBs, hrem_eq, hssp⟩

theorem stateEmbReduce_mem_iff (inst : HittingSetInstance) :
    edgeEmbReduce inst ∈ StateRemovalEmbedding ↔ inst ∈ HittingSet := by
  rw [edgeEmbReduce_eq_ite]
  by_cases hhit : inst.system.hittableBool = true
  · simp only [hhit, ↓reduceIte]
    have hH : inst.system.Hittable :=
      (HittingSetSystem.hittableBool_eq_true_iff inst.system).mp hhit
    obtain ⟨hwf, eS, eE, hinit, hedge, hreach⟩ := edgeEmbFinLTS_equiv hH
    let hbd : ∀ C ∈ cleanHSSets inst.system, 1 ≤ C.length ∧ ∀ x ∈ C, x < inst.system.numElements :=
      fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    simp only [mem_StateRemovalEmbedding_iff, mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf', _, B, hBs, hcard, hsep⟩
      by_cases hlam : inst.system.numElements < inst.bound
      · obtain ⟨Z, hZ⟩ := hH
        have hsub : Z ⊆ Finset.range inst.system.numElements := fun x hx =>
          Finset.mem_range.mpr (hZ.1 x hx)
        have hZc : Z.card ≤ inst.system.numElements := by simpa using Finset.card_le_card hsub
        exact ⟨Z, hZ, hZc.trans hlam.le⟩
      · have hinit' : eS.symm ((edgeEmbFinLTS inst.system).toDetLTS hwf.1).init =
            (eeDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).init := by
          rw [← hinit, eS.symm_apply_apply]
        have hedge' : ∀ s e s',
            ((edgeEmbFinLTS inst.system).toDetLTS hwf.1).HasEdge s e s' ↔
              (eeDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).HasEdge
                (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
          simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
        let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
        have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B .embedding
        have hB's : B'.IsStateRemoval := hprops.2.2.2.1 hBs
        have hB'card : B'.removedStates.ncard ≤ inst.bound := by
          rw [hprops.2.2.2.2.2.2.1]; exact hcard
        have hB'ssp : B'.toDetLTS.HasSSP := hprops.2.2.2.2.2.2.2.mp hsep
        obtain ⟨Z, _, _, hZ, hZc⟩ := state_removal_ssp_implies_hs hH hbd hB's
          (hB'card.trans (Nat.le_of_not_lt hlam)) hB'ssp
        exact ⟨Z, hZ, hZc.trans hB'card⟩
    · rintro ⟨Z, hZ, hZcard⟩
      obtain ⟨B, hBs, hBcard, hssp⟩ := state_removal_hs_implies_ssp hH hbd hZ
      let B' := transportSubLTS eS eE hinit hedge B
      have hprops := transportSubLTS_props eS eE hinit hedge B .embedding
      exact ⟨hwf, hreach, B', hprops.2.2.2.1 hBs,
        by rw [hprops.2.2.2.2.2.2.1, hBcard]; exact hZcard, hprops.2.2.2.2.2.2.2.mp hssp⟩
  · have hf : inst.system.hittableBool = false := Bool.eq_false_iff.mpr hhit
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_StateRemovalEmbedding_iff,
      mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf, _⟩; exact absurd hwf.1 (by decide)
    · rintro ⟨Z, hZ, _⟩
      exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit

/-- **Theorem `the:state_removal_embedding`**: State Removal for Embedding is `NP`-complete. -/
theorem stateRemoval_embedding_npComplete :
    NPComplete encRemovalInstance StateRemovalEmbedding :=
  ⟨RemovalProblem_mem_NP .state .embedding,
    HittingSet_npHard.trans
      ⟨edgeEmbReduce, computableInPolyTime_edgeEmbReduce,
        fun inst => (stateEmbReduce_mem_iff inst).symm⟩⟩

end Papers.arxiv_2112_03605
