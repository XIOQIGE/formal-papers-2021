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
public import Papers.arxiv_2112_03605.EventRemovalCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 4: Event Removal for Embedding, Language-Simulation, and Realization

Flat `FinLTS` serialization `eventRemFinLTS`, exact isomorphism `eventRemFinLTS_equiv`,
polynomial-time computability `computableInPolyTime_eventRemFinLTS`, and **Theorem
`the:event_removal`**: `EventRemovalEmbedding`, `EventRemovalLangSim`, and
`EventRemovalRealization` are all `NP`-complete.

## Main definitions

* `eventRemFinLTS`: flat `FinLTS` serialization of the Section 4 gadget LTS.
* `eventRemReduce`: polynomial-time reduction from `HittingSet` to event removal.

## Main results

* `eventRemFinLTS_equiv`: `eventRemFinLTS H` is well-formed, reachable, and isomorphic to
  `evDetLTS` whenever `H` is hittable.
* `computableInPolyTime_eventRemFinLTS`: polynomial-time computability of `eventRemFinLTS`.
* `eventRemoval_npComplete`: **Theorem `the:event_removal`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset

/-! ### Flat `FinLTS` serialization and exact isomorphism -/

/-- State/event offset for `T_i` in `eventRemFinLTS`. -/
@[expose] def evTBase (Cs : List (List ℕ)) (i : ℕ) : ℕ :=
  ((Cs.take i).map (·.length + 3)).sum

/-- Total number of `T_i` states in `eventRemFinLTS`. -/
@[expose] def evTotalT (Cs : List (List ℕ)) : ℕ :=
  (Cs.map (·.length + 3)).sum

/-- State/event offset for `D_i` in `eventRemFinLTS`. -/
@[expose] def evDBase (Cs : List (List ℕ)) (i : ℕ) : ℕ :=
  ((Cs.take i).map (·.length)).sum

theorem evDBase_eq (Cs : List (List ℕ)) (i : ℕ) :
    evDBase Cs i = ((Cs.take i).map (·.length)).sum :=
  rfl

/-- Total number of `D_i` states in `eventRemFinLTS`. -/
@[expose] def evTotalD (Cs : List (List ℕ)) : ℕ :=
  (Cs.map (·.length)).sum

/-- Flat state index of `t(i, k)` in `eventRemFinLTS`. -/
@[expose] def evIdxT (Cs : List (List ℕ)) (i k : ℕ) : ℕ :=
  1 + evTBase Cs i + k

/-- Flat state index of `d(i, k)` in `eventRemFinLTS`. -/
@[expose] def evIdxD (Cs : List (List ℕ)) (i k : ℕ) : ℕ :=
  1 + evTotalT Cs + evDBase Cs i + k

/-- Flat `FinLTS` serialization of the Section 4 event-removal gadget LTS. -/
@[expose] def eventRemFinLTS (H : HittingSetSystem) : FinLTS :=
  let n := H.numElements
  let Cs := cleanHSSets H
  let m := Cs.length
  let totalT := evTotalT Cs
  let totalD := evTotalD Cs
  let initEdges : List FinEdge :=
    ((List.range m).flatMap fun i =>
      (List.range ((Cs.getD i []).length + 3)).map fun k =>
        (0, n + m + evTBase Cs i + k, evIdxT Cs i k)) ++
    ((List.range m).flatMap fun i =>
      (List.range (Cs.getD i []).length).map fun k =>
        (0, n + m + totalT + evDBase Cs i + k, evIdxD Cs i k))
  let tEdges : List FinEdge :=
    (List.range m).flatMap fun i =>
      let C := Cs.getD i []
      (List.range (C.length + 2)).map fun k =>
        let ev := if k = 0 then n + i else if k < C.length + 1 then C.getD (k - 1) 0 else n + i
        (evIdxT Cs i k, ev, evIdxT Cs i (k + 1))
  let dEdges : List FinEdge :=
    (List.range m).flatMap fun i =>
      let C := Cs.getD i []
      (List.range C.length).map fun k =>
        let nxt := if k + 1 < C.length then k + 1 else 0
        (evIdxD Cs i k, C.getD k 0, evIdxD Cs i nxt)
  { numStates := 1 + totalT + totalD
    numEvents := n + m + totalT + totalD
    init := 0
    edges := initEdges ++ tEdges ++ dEdges }

private lemma evBase_succ (c : ℕ) (Cs : List (List ℕ)) {i : ℕ} (hi : i < Cs.length) :
    ((Cs.take (i + 1)).map (·.length + c)).sum =
      ((Cs.take i).map (·.length + c)).sum + (Cs[i].length + c) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

private lemma evBase_mono (c : ℕ) (Cs : List (List ℕ)) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    ((Cs.take i₁).map (·.length + c)).sum ≤ ((Cs.take i₂).map (·.length + c)).sum := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < Cs.length
    · rw [evBase_succ c Cs hm]; omega
    · rw [List.take_of_length_le (show Cs.length ≤ m + 1 by omega)]
      rw [List.take_of_length_le (show Cs.length ≤ m by omega)] at ih
      exact ih

private lemma evIdx_lt_total {c : ℕ} {Cs : List (List ℕ)} {i k : ℕ}
    (hi : i < Cs.length) (hk : k < Cs[i].length + c) :
    ((Cs.take i).map (·.length + c)).sum + k < (Cs.map (·.length + c)).sum := by
  have hle : ((Cs.take (i + 1)).map (·.length + c)).sum ≤
      ((Cs.take Cs.length).map (·.length + c)).sum := evBase_mono c Cs hi
  rw [evBase_succ c Cs hi, List.take_length] at hle
  omega

private lemma evIdx_inj {c : ℕ} {Cs : List (List ℕ)} {i₁ i₂ k₁ k₂ : ℕ}
    (hi₁ : i₁ < Cs.length) (hi₂ : i₂ < Cs.length)
    (hk₁ : k₁ < Cs[i₁].length + c) (hk₂ : k₂ < Cs[i₂].length + c)
    (heq : ((Cs.take i₁).map (·.length + c)).sum + k₁ =
      ((Cs.take i₂).map (·.length + c)).sum + k₂) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h3 := evBase_mono c Cs hlt; rw [evBase_succ c Cs hi₁] at h3; omega
    · have h3 := evBase_mono c Cs hgt; rw [evBase_succ c Cs hi₂] at h3; omega
  subst hi_eq
  exact ⟨rfl, by omega⟩

private lemma evFindBlock (c : ℕ) (Cs : List (List ℕ)) (x : ℕ)
    (hx : x < (Cs.map (·.length + c)).sum) :
    ∃ i : ℕ, i < Cs.length ∧
      ((Cs.take i).map (·.length + c)).sum ≤ x ∧
      x < ((Cs.take (i + 1)).map (·.length + c)).sum := by
  have haux : ∀ k, k ≤ Cs.length → x < ((Cs.take k).map (·.length + c)).sum →
      ∃ i < k, ((Cs.take i).map (·.length + c)).sum ≤ x ∧
        x < ((Cs.take (i + 1)).map (·.length + c)).sum := by
    intro k
    induction k with
    | zero => intro _ h0; simp at h0
    | succ m ih =>
      intro hm hlt
      by_cases hlast : ((Cs.take m).map (·.length + c)).sum ≤ x
      · exact ⟨m, by omega, hlast, hlt⟩
      · obtain ⟨i, hi, hlo, hhi⟩ := ih (by omega) (by omega)
        exact ⟨i, by omega, hlo, hhi⟩
  exact haux Cs.length le_rfl (by rwa [List.take_length])

/-- Canonical flat state index bijection for `eventRemFinLTS H`. -/
@[expose] def evStateToFin (H : HittingSetSystem) :
    EvState H.numElements (cleanHSSets H) → Fin (eventRemFinLTS H).numStates
  | .init => ⟨0, by simp only [eventRemFinLTS]; omega⟩
  | .t i k =>
    ⟨evIdxT (cleanHSSets H) i.1 k.1, by
      have h := evIdx_lt_total (c := 3) i.2 k.2
      simp only [eventRemFinLTS, evIdxT, evTBase, evTotalT] at h ⊢; omega⟩
  | .d i k =>
    ⟨evIdxD (cleanHSSets H) i.1 k.1, by
      have h := evIdx_lt_total (c := 0) i.2 (show k.1 < (cleanHSSets H)[i.1].length + 0 from k.2)
      simp only [eventRemFinLTS, evIdxD, evDBase, evTotalD, Nat.add_zero] at h ⊢; omega⟩

/-- Canonical flat event index bijection for `eventRemFinLTS H`. -/
@[expose] def evEventToFin (H : HittingSetSystem) :
    EvEvent H.numElements (cleanHSSets H) → Fin (eventRemFinLTS H).numEvents
  | .var r => ⟨r.1, by simp only [eventRemFinLTS]; omega⟩
  | .kEv i => ⟨H.numElements + i.1, by simp only [eventRemFinLTS]; omega⟩
  | .u i k =>
    ⟨H.numElements + (cleanHSSets H).length + evTBase (cleanHSSets H) i.1 + k.1, by
      have h := evIdx_lt_total (c := 3) i.2 k.2
      simp only [eventRemFinLTS, evTBase, evTotalT] at h ⊢; omega⟩
  | .v i k =>
    ⟨H.numElements + (cleanHSSets H).length + evTotalT (cleanHSSets H) +
        evDBase (cleanHSSets H) i.1 + k.1, by
      have h := evIdx_lt_total (c := 0) i.2 (show k.1 < (cleanHSSets H)[i.1].length + 0 from k.2)
      simp only [eventRemFinLTS, evDBase, evTotalD, Nat.add_zero] at h ⊢; omega⟩

private lemma evStateToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (evStateToFin H) := by
  let Cs := cleanHSSets H
  have hinj : Function.Injective (evStateToFin H) := by
    intro s₁ s₂ heq
    have hval := congrArg Fin.val heq
    cases s₁ <;> cases s₂ <;> simp only [evStateToFin, evIdxT, evIdxD] at hval
    all_goals try rfl
    · omega
    · omega
    · omega
    · rename_i i₁ k₁ i₂ k₂
      obtain ⟨hi, hk⟩ := evIdx_inj (c := 3) i₁.2 i₂.2 k₁.2 k₂.2
        (by dsimp only [evTBase] at hval; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg (EvState.t i₁) (Fin.ext hk)
    · rename_i i₁ k₁ i₂ k₂
      have h := evIdx_lt_total (c := 3) i₁.2 k₁.2
      dsimp only [evTBase, evTotalT] at *; omega
    · omega
    · rename_i i₁ k₁ i₂ k₂
      have h := evIdx_lt_total (c := 3) i₂.2 k₂.2
      dsimp only [evTBase, evTotalT] at *; omega
    · rename_i i₁ k₁ i₂ k₂
      obtain ⟨hi, hk⟩ := evIdx_inj (c := 0) i₁.2 i₂.2
        (show k₁.1 < (cleanHSSets H)[i₁.1].length + 0 from k₁.2)
        (show k₂.1 < (cleanHSSets H)[i₂.1].length + 0 from k₂.2)
        (by dsimp only [evDBase] at hval; simp only [Nat.add_zero]; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg (EvState.d i₁) (Fin.ext hk)
  refine ⟨hinj, fun s => ?_⟩
  rcases s with ⟨v, hv⟩
  simp only [eventRemFinLTS] at hv
  by_cases h0 : v = 0
  · exact ⟨.init, Fin.ext (by simp [evStateToFin, h0])⟩
  · by_cases hT : v < 1 + evTotalT Cs
    · obtain ⟨i, hi, hlo, hhi⟩ := evFindBlock 3 Cs (v - 1) (by dsimp only [evTotalT] at hT; omega)
      rw [evBase_succ 3 Cs hi] at hhi
      refine ⟨.t ⟨i, hi⟩ ⟨v - 1 - evTBase Cs i, by dsimp only [Cs, evTBase] at *; omega⟩,
        Fin.ext ?_⟩
      simp only [evStateToFin, evIdxT, evTBase]; dsimp only [Cs, evTBase] at *; omega
    · obtain ⟨i, hi, hlo, hhi⟩ := evFindBlock 0 Cs (v - 1 - evTotalT Cs)
        (by
          dsimp only [Cs, evTotalD, evTotalT] at hv hT ⊢
          simp only [Nat.add_zero]; omega)
      rw [evBase_succ 0 Cs hi] at hhi
      refine ⟨.d ⟨i, hi⟩ ⟨v - 1 - evTotalT Cs - evDBase Cs i, by
        dsimp only [Cs, evDBase, evTotalT] at *
        simp only [Nat.add_zero] at hlo hhi; omega⟩,
        Fin.ext ?_⟩
      simp only [evStateToFin, evIdxD, evDBase, evTotalT]
      dsimp only [Cs, evDBase, evTotalT] at *; simp only [Nat.add_zero] at hlo hhi; omega

private lemma evEventToFin_bijective (H : HittingSetSystem) :
    Function.Bijective (evEventToFin H) := by
  let n := H.numElements
  let Cs := cleanHSSets H
  have hinj : Function.Injective (evEventToFin H) := by
    intro e₁ e₂ heq
    have hval := congrArg Fin.val heq
    cases e₁ <;> cases e₂ <;> simp only [evEventToFin] at hval
    · exact congrArg EvEvent.var (Fin.ext hval)
    · omega
    · omega
    · omega
    · omega
    · exact congrArg EvEvent.kEv (Fin.ext (by omega))
    · omega
    · omega
    · omega
    · omega
    · rename_i i₁ k₁ i₂ k₂
      obtain ⟨hi, hk⟩ := evIdx_inj (c := 3) i₁.2 i₂.2 k₁.2 k₂.2
        (by dsimp only [evTBase] at hval; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg (EvEvent.u i₁) (Fin.ext hk)
    · rename_i i₁ k₁ i₂ k₂
      have := evIdx_lt_total (c := 3) i₁.2 k₁.2
      dsimp only [evTBase, evTotalT] at *; omega
    · omega
    · omega
    · rename_i i₁ k₁ i₂ k₂
      have := evIdx_lt_total (c := 3) i₂.2 k₂.2
      dsimp only [evTBase, evTotalT] at *; omega
    · rename_i i₁ k₁ i₂ k₂
      obtain ⟨hi, hk⟩ := evIdx_inj (c := 0) i₁.2 i₂.2
        (show k₁.1 < (cleanHSSets H)[i₁.1].length + 0 from k₁.2)
        (show k₂.1 < (cleanHSSets H)[i₂.1].length + 0 from k₂.2)
        (by dsimp only [evDBase] at hval; simp only [Nat.add_zero]; omega)
      have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
      exact congrArg (EvEvent.v i₁) (Fin.ext hk)
  refine ⟨hinj, fun e => ?_⟩
  rcases e with ⟨v, hv⟩
  simp only [eventRemFinLTS] at hv
  by_cases h1 : v < n
  · exact ⟨.var ⟨v, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : v < n + Cs.length
    · exact ⟨.kEv ⟨v - n, by dsimp only [n, Cs] at *; omega⟩,
        Fin.ext (by simp [evEventToFin]; omega)⟩
    · by_cases h3 : v < n + Cs.length + evTotalT Cs
      · obtain ⟨i, hi, hlo, hhi⟩ :=
          evFindBlock 3 Cs (v - (n + Cs.length)) (by dsimp only [evTotalT] at h3; omega)
        rw [evBase_succ 3 Cs hi] at hhi
        refine ⟨.u ⟨i, hi⟩ ⟨v - (n + Cs.length) - evTBase Cs i,
          by dsimp only [n, Cs, evTBase] at *; omega⟩, Fin.ext ?_⟩
        simp only [evEventToFin, evTBase]; dsimp only [n, Cs, evTBase] at *; omega
      · obtain ⟨i, hi, hlo, hhi⟩ := evFindBlock 0 Cs (v - (n + Cs.length + evTotalT Cs))
          (by
            dsimp only [n, Cs, evTotalD, evTotalT] at hv h3 ⊢
            simp only [Nat.add_zero]; omega)
        rw [evBase_succ 0 Cs hi] at hhi
        refine ⟨.v ⟨i, hi⟩ ⟨v - (n + Cs.length + evTotalT Cs) - evDBase Cs i, by
          dsimp only [n, Cs, evDBase, evTotalT] at *
          simp only [Nat.add_zero] at hlo hhi; omega⟩,
          Fin.ext ?_⟩
        simp only [evEventToFin, evDBase, evTotalT]
        dsimp only [n, Cs, evDBase, evTotalT] at *; simp only [Nat.add_zero] at hlo hhi; omega

/-- `eventRemFinLTS H` is well-formed, reachable, and canonically isomorphic (via `evStateToFin` /
`evEventToFin`) to `evDetLTS` whenever `H` is hittable. -/
theorem eventRemFinLTS_equiv_maps {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
      fun _C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    ∃ (hwf : (eventRemFinLTS H).WellFormed)
      (eS : EvState H.numElements (cleanHSSets H) ≃ Fin (eventRemFinLTS H).numStates)
      (eE : EvEvent H.numElements (cleanHSSets H) ≃ Fin (eventRemFinLTS H).numEvents),
      eS (evDetLTS H.numElements (cleanHSSets H) hbd).init =
        ((eventRemFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s' ↔
        ((eventRemFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((eventRemFinLTS H).toDetLTS hwf.1).IsReachable ∧
      (∀ s, (eS s).1 = (evStateToFin H s).1) ∧
      (∀ e, (eE e).1 = (evEventToFin H e).1) := by
  intro hbd
  let n := H.numElements
  let Cs := cleanHSSets H
  let A := eventRemFinLTS H
  let eS : EvState n Cs ≃ Fin A.numStates := Equiv.ofBijective _ (evStateToFin_bijective H)
  let eE : EvEvent n Cs ≃ Fin A.numEvents := Equiv.ofBijective _ (evEventToFin_bijective H)
  have hmod_ite : ∀ (m k : ℕ), k < m → (k + 1) % m = if k + 1 < m then k + 1 else 0 := by
    intro m k hk
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : k + 1 = m := by omega
      rw [this, Nat.mod_self]
  have hmem_iff : ∀ t : FinEdge, t ∈ A.edges ↔
      ∃ s e s', (evDetLTS n Cs hbd).HasEdge s e s' ∧
        t = ((eS s).1, (eE e).1, (eS s').1) := by
    intro t
    have heS : ∀ s, (eS s).1 = (evStateToFin H s).1 := fun _ => rfl
    have heE : ∀ e, (eE e).1 = (evEventToFin H e).1 := fun _ => rfl
    constructor
    · intro ht
      simp only [A, eventRemFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at ht
      rcases ht with (((⟨i, hi, k, hk, rfl⟩ | ⟨i, hi, k, hk, rfl⟩) |
        ⟨i, hi, k, hk, rfl⟩) | ⟨i, hi, k, hk, rfl⟩)
      · rw [List.getD_eq_getElem _ _ hi] at hk
        exact ⟨.init, .u ⟨i, hi⟩ ⟨k, hk⟩, .t ⟨i, hi⟩ ⟨k, hk⟩, rfl, rfl⟩
      · rw [List.getD_eq_getElem _ _ hi] at hk
        exact ⟨.init, .v ⟨i, hi⟩ ⟨k, hk⟩, .d ⟨i, hi⟩ ⟨k, hk⟩, rfl, rfl⟩
      · rw [List.getD_eq_getElem _ _ hi] at hk
        refine ⟨.t ⟨i, hi⟩ ⟨k, by dsimp only [Cs]; omega⟩, evTStepEvent hbd ⟨i, hi⟩ k hk,
          .t ⟨i, hi⟩ ⟨k + 1, by dsimp only [Cs]; omega⟩, by
            dsimp only [Cs]
            simp only [DetLTS.hasEdge_iff, evDetLTS_delta_t, hk, ↓reduceDIte, ↓reduceIte], ?_⟩
        simp only [heS, heE, evStateToFin, evTStepEvent_eq_dite, List.getD_eq_getElem _ _ hi,
          Prod.mk.injEq, true_and, and_true]
        dsimp only [n, Cs] at hk ⊢
        by_cases hk0 : k = 0
        · simp [hk0, evEventToFin]
        · by_cases hkm : k < (cleanHSSets H)[i].length + 1
          · have hq : k - 1 < (cleanHSSets H)[i].length := by omega
            simp only [hk0, hkm, ↓reduceIte, ↓reduceDIte, evEventToFin]
            rw [List.getD_eq_getElem _ _ hq]
          · simp [hk0, hkm, evEventToFin]
      · rw [List.getD_eq_getElem _ _ hi] at hk
        refine ⟨.d ⟨i, hi⟩ ⟨k, hk⟩, evDStepEvent hbd ⟨i, hi⟩ ⟨k, hk⟩,
          .d ⟨i, hi⟩ ⟨(k + 1) % (cleanHSSets H)[i].length,
            Nat.mod_lt _ (hbd _ (List.getElem_mem hi)).1⟩,
          by dsimp only [Cs]; simp only [DetLTS.hasEdge_iff, evDetLTS_delta_d, ↓reduceIte], ?_⟩
        simp only [heS, heE, evStateToFin, evEventToFin, evDStepEvent_eq,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk, Prod.mk.injEq, true_and]
        dsimp only [n, Cs] at hk ⊢
        rw [hmod_ite _ _ hk]
        exact ⟨rfl, rfl⟩
    · rintro ⟨s, e, s', htr, ht⟩
      simp only [A, eventRemFinLTS, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      rw [ht]
      cases s with
      | init =>
        cases e <;>
          simp only [DetLTS.hasEdge_iff, evDetLTS_delta_init, Option.some.injEq,
            reduceCtorEq] at htr
        · subst htr; rename_i i k
          left; left; left
          exact ⟨i.1, i.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; exact k.2, rfl⟩
        · subst htr; rename_i i k
          left; left; right
          exact ⟨i.1, i.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; exact k.2, rfl⟩
      | t i k =>
        simp only [DetLTS.hasEdge_iff, evDetLTS_delta_t] at htr
        split_ifs at htr with hk heq
        · simp only [Option.some.injEq] at htr; subst htr; subst heq
          left; right
          refine ⟨i.1, i.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; exact hk, ?_⟩
          have hS1 : (eS (.t i k)).1 = evIdxT Cs i.1 k.1 := heS _
          have hS2 : (eS (.t i ⟨k.1 + 1, by dsimp only [Cs] at hk ⊢; omega⟩)).1 =
              evIdxT Cs i.1 (k.1 + 1) := heS _
          have hE1 : (eE (evTStepEvent hbd i k.1 hk)).1 =
              (evEventToFin H (evTStepEvent hbd i k.1 hk)).1 := heE _
          rw [hS1, hS2, hE1]
          simp only [Prod.mk.injEq, evTStepEvent_eq_dite]
          rw [List.getD_eq_getElem _ _ i.2]
          dsimp only [n, Cs] at hk ⊢
          by_cases hk0 : k.1 = 0
          · simp [hk0, evEventToFin]
          · by_cases hkm : k.1 < (cleanHSSets H)[i.1].length + 1
            · have hq : k.1 - 1 < (cleanHSSets H)[i.1].length := by omega
              simp only [hk0, hkm, ↓reduceIte, ↓reduceDIte, evEventToFin]
              rw [List.getD_eq_getElem _ _ hq]; simp
            · simp [hk0, hkm, evEventToFin]
      | d i k =>
        simp only [DetLTS.hasEdge_iff, evDetLTS_delta_d] at htr
        split_ifs at htr with heq
        · simp only [Option.some.injEq] at htr; subst htr; subst heq
          right
          refine ⟨i.1, i.2, k.1, by rw [List.getD_eq_getElem _ _ i.2]; exact k.2, ?_⟩
          have hS1 : (eS (.d i k)).1 = evIdxD Cs i.1 k.1 := heS _
          have hS2 : (eS (.d i ⟨(k.1 + 1) % Cs[i.1].length,
              Nat.mod_lt _ (hbd _ (List.getElem_mem i.2)).1⟩)).1 =
              evIdxD Cs i.1 ((k.1 + 1) % Cs[i.1].length) := heS _
          have hE1 : (eE (evDStepEvent hbd i k)).1 =
              (evEventToFin H (evDStepEvent hbd i k)).1 := heE _
          rw [hS1, hS2, hE1]
          simp only [Prod.mk.injEq, evDStepEvent_eq, evEventToFin]
          rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ k.2, hmod_ite _ _ k.2]
          dsimp only [n, Cs]; simp
  have hwf : A.WellFormed := by
    refine ⟨by simp [A, eventRemFinLTS], ?_, ?_, ?_⟩
    · intro t ht; obtain ⟨s, e, s', _, rfl⟩ := (hmem_iff t).mp ht
      exact ⟨(eS s).2, (eE e).2, (eS s').2⟩
    · intro t₁ ht₁ t₂ ht₂ h1 h2
      obtain ⟨s₁, e₁, s₁', htr₁, rfl⟩ := (hmem_iff t₁).mp ht₁
      obtain ⟨s₂, e₂, s₂', htr₂, rfl⟩ := (hmem_iff t₂).mp ht₂
      have hs : s₁ = s₂ := eS.injective (Fin.ext h1)
      have he : e₁ = e₂ := eE.injective (Fin.ext h2)
      subst hs; subst he
      have hs' := DetLTS.hasEdge_unique htr₁ htr₂; subst hs'; rfl
    · simp only [A, eventRemFinLTS]
      have hnd_u : ((List.range Cs.length).flatMap fun i =>
          (List.range ((Cs.getD i []).length + 3)).map fun k =>
            (0, n + Cs.length + evTBase Cs i + k, evIdxT Cs i k)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun _ _ => List.nodup_range.map fun k₁ k₂ h => by
          simp only [Prod.mk.injEq] at h; omega,
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        intro t ht1 ht2
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
        simp only [List.mem_range] at hi₁ hi₂ hk₁ hk₂
        rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
        simp only [Prod.mk.injEq, evTBase] at heq
        exact hne (evIdx_inj (c := 3) hi₁ hi₂ hk₁ hk₂ (by omega)).1
      have hnd_v : ((List.range Cs.length).flatMap fun i =>
          (List.range (Cs.getD i []).length).map fun k =>
            (0, n + Cs.length + evTotalT Cs + evDBase Cs i + k, evIdxD Cs i k)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun _ _ => List.nodup_range.map fun k₁ k₂ h => by
          simp only [Prod.mk.injEq] at h; omega,
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        intro t ht1 ht2
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
        simp only [List.mem_range] at hi₁ hi₂ hk₁ hk₂
        rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
        simp only [Prod.mk.injEq, evDBase] at heq
        exact hne (evIdx_inj (c := 0) hi₁ hi₂ (by omega) (by omega)
          (by simp only [Nat.add_zero]; omega)).1
      have hnd_init : (((List.range Cs.length).flatMap fun i =>
          (List.range ((Cs.getD i []).length + 3)).map fun k =>
            (0, n + Cs.length + evTBase Cs i + k, evIdxT Cs i k)) ++
          ((List.range Cs.length).flatMap fun i =>
            (List.range (Cs.getD i []).length).map fun k =>
              (0, n + Cs.length + evTotalT Cs + evDBase Cs i + k, evIdxD Cs i k))).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_u, hnd_v, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
        obtain ⟨i₁, hi₁, h1⟩ := List.mem_flatMap.mp ht₁
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp h1
        obtain ⟨i₂, hi₂, h2⟩ := List.mem_flatMap.mp ht₂
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.mp h2
        simp only [List.mem_range] at hi₁ hk₁ hi₂ hk₂
        rw [List.getD_eq_getElem _ _ hi₁] at hk₁
        have hlt := evIdx_lt_total (c := 3) hi₁ hk₁
        simp only [Prod.mk.injEq, evTBase, evTotalT] at hlt heq; omega
      have hnd_T : ((List.range Cs.length).flatMap fun i =>
          (List.range ((Cs.getD i []).length + 2)).map fun k =>
            (evIdxT Cs i k,
              if k = 0 then n + i else if k < (Cs.getD i []).length + 1
                then (Cs.getD i []).getD (k - 1) 0 else n + i,
              evIdxT Cs i (k + 1))).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun _ _ => List.nodup_range.map fun k₁ k₂ h => by
          simp only [Prod.mk.injEq, evIdxT] at h; omega,
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        intro t ht1 ht2
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
        simp only [List.mem_range] at hi₁ hi₂ hk₁ hk₂
        dsimp only [Cs] at hi₁ hi₂ hk₁ hk₂ heq ⊢
        rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
        simp only [Prod.mk.injEq, evIdxT, evTBase] at heq
        exact hne (evIdx_inj (c := 3) (k₁ := k₁) (k₂ := k₂) hi₁ hi₂
          (by omega) (by omega) (by omega)).1
      have hnd_D : ((List.range Cs.length).flatMap fun i =>
          (List.range (Cs.getD i []).length).map fun k =>
            (evIdxD Cs i k, (Cs.getD i []).getD k 0,
              evIdxD Cs i (if k + 1 < (Cs.getD i []).length then k + 1 else 0))).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun _ _ => List.nodup_range.map fun k₁ k₂ h => by
          simp only [Prod.mk.injEq, evIdxD] at h; omega,
          List.nodup_range.pairwise_of_forall_ne fun i₁ hi₁ i₂ hi₂ hne => ?_⟩
        intro t ht1 ht2
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp ht1
        obtain ⟨k₂, hk₂, heq⟩ := List.mem_map.mp ht2
        simp only [List.mem_range] at hi₁ hi₂ hk₁ hk₂
        dsimp only [Cs] at hi₁ hi₂ hk₁ hk₂ heq ⊢
        rw [List.getD_eq_getElem _ _ hi₁] at hk₁; rw [List.getD_eq_getElem _ _ hi₂] at hk₂
        simp only [Prod.mk.injEq, evIdxD, evDBase] at heq
        exact hne (evIdx_inj (c := 0) (k₁ := k₁) (k₂ := k₂) hi₁ hi₂ (by omega) (by omega)
          (by simp only [Nat.add_zero]; omega)).1
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hnd_init, hnd_T, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩, hnd_D, fun t₁ ht₁ t₂ ht₂ heq => ?_⟩
      · have hs1 : t₁.1 = 0 := by
          simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht₁
          rcases ht₁ with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
        obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp ht₂
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp h2
        have := congrArg Prod.fst heq; simp only [hs1, evIdxT] at this; omega
      · obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp ht₂
        obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp h2
        have hs2 : 1 + evTotalT Cs ≤ (evIdxD Cs i₂ k₂) := by simp only [evIdxD]; omega
        rcases List.mem_append.mp ht₁ with h | h
        · have hs1 : t₁.1 = 0 := by
            simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
            rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
          have := congrArg Prod.fst heq; dsimp only [Cs] at *; omega
        · obtain ⟨i₁, hi₁, h1⟩ := List.mem_flatMap.mp h
          obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp h1
          simp only [List.mem_range] at hi₁ hk₁
          dsimp only [Cs] at hi₁ hk₁ hs2 ⊢
          rw [List.getD_eq_getElem _ _ hi₁] at hk₁
          have hlt := evIdx_lt_total (c := 3) (k := k₁) hi₁ (by omega)
          have := congrArg Prod.fst heq
          dsimp only [Cs] at this
          simp only [evIdxT, evTBase, evTotalT] at hlt this hs2; omega
  have hinit : eS (evDetLTS n Cs hbd).init = (A.toDetLTS hwf.1).init := Fin.ext rfl
  have hedge : ∀ s e s', (evDetLTS n Cs hbd).HasEdge s e s' ↔
      (A.toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s') := by
    intro s e s'
    rw [FinLTS.toDetLTS_hasEdge_iff hwf]
    constructor
    · intro h; exact (hmem_iff _).mpr ⟨s, e, s', h, rfl⟩
    · intro h
      obtain ⟨s₁, e₁, s₁', htr, heq⟩ := (hmem_iff _).mp h
      simp only [Prod.mk.injEq] at heq
      have hs := eS.injective (Fin.ext heq.1)
      have he := eE.injective (Fin.ext heq.2.1)
      have hs' := eS.injective (Fin.ext heq.2.2)
      subst hs; subst he; subst hs'; exact htr
  exact ⟨hwf, eS, eE, hinit, hedge,
    isReachable_of_equiv eS eE hinit hedge (evDetLTS_isReachable n Cs hbd),
    fun _ => rfl, fun _ => rfl⟩

/-- `eventRemFinLTS H` is well-formed, reachable, and isomorphic to `evDetLTS` whenever `H` is
hittable. -/
theorem eventRemFinLTS_equiv {H : HittingSetSystem} (hH : H.Hittable) :
    let hbd : ∀ C ∈ cleanHSSets H, 1 ≤ C.length ∧ ∀ x ∈ C, x < H.numElements :=
      fun _C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    ∃ (hwf : (eventRemFinLTS H).WellFormed)
      (eS : EvState H.numElements (cleanHSSets H) ≃ Fin (eventRemFinLTS H).numStates)
      (eE : EvEvent H.numElements (cleanHSSets H) ≃ Fin (eventRemFinLTS H).numEvents),
      eS (evDetLTS H.numElements (cleanHSSets H) hbd).init =
        ((eventRemFinLTS H).toDetLTS hwf.1).init ∧
      (∀ s e s', (evDetLTS H.numElements (cleanHSSets H) hbd).HasEdge s e s' ↔
        ((eventRemFinLTS H).toDetLTS hwf.1).HasEdge (eS s) (eE e) (eS s')) ∧
      ((eventRemFinLTS H).toDetLTS hwf.1).IsReachable := by
  obtain ⟨hwf, eS, eE, hinit, hedge, hreach, _, _⟩ := eventRemFinLTS_equiv_maps hH
  exact ⟨hwf, eS, eE, hinit, hedge, hreach⟩

/-! ### Polynomial-time computability of `eventRemFinLTS` and Theorem `the:event_removal` -/

open Turing.MultiTapeTM ComputableInPolyTime

private lemma poly_evTakeSum {α : Type} {encIn : α ↪ List Bool} (c : ℕ)
    {fCs : α → List (List ℕ)} {fi : α → ℕ}
    (hCs : ComputableInPolyTime fCs encIn (encList (encList encUnary)))
    (hi : ComputableInPolyTime fi encIn encUnary) :
    ComputableInPolyTime (fun x => ((fCs x).take (fi x)).map (·.length + c) |>.sum)
      encIn encUnary := by
  have htake := listTakeWithInput hCs hi
  have hlen : ComputableInPolyTime (fun x => ((fCs x).take (fi x)).map (·.length + c))
      encIn (encList encUnary) := by
    refine mapWithInput htake ?_
    exact unary_add.comp (((length (enc := encUnary)).comp (snd _ _)).prod (const c))
  have hflat : ComputableInPolyTime
      (fun x => (((fCs x).take (fi x)).map (·.length + c) |>.flatMap List.range).length)
      encIn encUnary :=
    (length (enc := encUnary)).comp (flatMapWithInput hlen (range.comp (snd _ _)))
  exact hflat.of_enc_eq fun x => by
    congr 1; simp [List.length_flatMap, List.map_map, Function.comp_def]

@[fun_prop] theorem computableInPolyTime_eventRemFinLTS :
    ComputableInPolyTime eventRemFinLTS encHittingSetSystem encFinLTS := by
  have hn := computableInPolyTime_hsNumElements
  have hsets := computableInPolyTime_hsSets
  have hCs : ComputableInPolyTime cleanHSSets encHittingSetSystem
      (encList (encList encUnary)) :=
    (mapWithInput hsets
      (filterWithInput (range.comp (hn.comp (fst _ _)))
        (ComputableInPolyTime.contains ((snd _ _).comp (fst _ _)) (snd _ _)))).of_enc_eq
      fun H => by rw [cleanHSSets_eq_map]
  have hm := (length (enc := encList encUnary)).comp hCs
  have htotT : ComputableInPolyTime (fun H => evTotalT (cleanHSSets H))
      encHittingSetSystem encUnary :=
    (poly_evTakeSum 3 hCs hm).of_enc_eq fun H => by simp [evTotalT, List.take_length]
  have htotD : ComputableInPolyTime (fun H => evTotalD (cleanHSSets H))
      encHittingSetSystem encUnary :=
    (poly_evTakeSum 0 hCs hm).of_enc_eq fun H => by simp [evTotalD, List.take_length]
  have hnumS : ComputableInPolyTime (fun H => (eventRemFinLTS H).numStates)
      encHittingSetSystem encUnary :=
    unary_add.comp ((unary_add.comp ((const 1).prod htotT)).prod htotD)
  have hnumE : ComputableInPolyTime (fun H => (eventRemFinLTS H).numEvents)
      encHittingSetSystem encUnary :=
    unary_add.comp ((unary_add.comp ((unary_add.comp (hn.prod hm)).prod htotT)).prod htotD)
  have hmkEdge : ∀ {γ : Type} {eIn : γ ↪ List Bool} {f₁ f₂ f₃ : γ → ℕ},
      ComputableInPolyTime f₁ eIn encUnary → ComputableInPolyTime f₂ eIn encUnary →
      ComputableInPolyTime f₃ eIn encUnary →
      ComputableInPolyTime (fun x => (f₁ x, f₂ x, f₃ x)) eIn encFinEdge := fun h1 h2 h3 =>
    h1.prod (h2.prod h3)
  have hTBase_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem} {fi : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem → ComputableInPolyTime fi eIn encUnary →
      ComputableInPolyTime (fun x => evTBase (cleanHSSets (fH x)) (fi x)) eIn encUnary :=
    fun hH hi => poly_evTakeSum 3 (hCs.comp hH) hi
  have hDBase_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem} {fi : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem → ComputableInPolyTime fi eIn encUnary →
      ComputableInPolyTime (fun x => evDBase (cleanHSSets (fH x)) (fi x)) eIn encUnary :=
    fun hH hi => (poly_evTakeSum 0 (hCs.comp hH) hi).of_enc_eq fun _ => by simp [evDBase]
  have hIdxT_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem}
      {fi fk : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem →
      ComputableInPolyTime fi eIn encUnary → ComputableInPolyTime fk eIn encUnary →
      ComputableInPolyTime (fun x => evIdxT (cleanHSSets (fH x)) (fi x) (fk x)) eIn encUnary :=
    fun hH hi fk => unary_add.comp ((unary_add.comp ((const 1).prod (hTBase_gen hH hi))).prod fk)
  have hIdxD_gen : ∀ {γ : Type} {eIn : γ ↪ List Bool} {fH : γ → HittingSetSystem}
      {fi fk : γ → ℕ},
      ComputableInPolyTime fH eIn encHittingSetSystem →
      ComputableInPolyTime fi eIn encUnary → ComputableInPolyTime fk eIn encUnary →
      ComputableInPolyTime (fun x => evIdxD (cleanHSSets (fH x)) (fi x) (fk x)) eIn encUnary :=
    fun hH hi fk => unary_add.comp ((unary_add.comp
      ((unary_add.comp ((const 1).prod (htotT.comp hH))).prod (hDBase_gen hH hi))).prod fk)
  set E1 := encPair encHittingSetSystem encUnary
  set E2 := encPair E1 encUnary
  have hInitU : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (((cleanHSSets H).getD i []).length + 3)).map fun k =>
          (0, H.numElements + (cleanHSSets H).length + evTBase (cleanHSSets H) i + k,
            evIdxT (cleanHSSets H) i k))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hCi := listGetDWithInput (hCs.comp (fst encHittingSetSystem encUnary))
      (snd encHittingSetSystem encUnary) []
    refine mapWithInput (range.comp (unary_add.comp
      (((length (enc := encUnary)).comp hCi).prod (const 3)))) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hk := snd E1 encUnary
    have hev := unary_add.comp ((unary_add.comp
      ((unary_add.comp ((hn.comp hH).prod (hm.comp hH))).prod (hTBase_gen hH hi))).prod hk)
    exact hmkEdge (const 0) hev (hIdxT_gen hH hi hk)
  have hInitV : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range ((cleanHSSets H).getD i []).length).map fun k =>
          (0, H.numElements + (cleanHSSets H).length + evTotalT (cleanHSSets H) +
              evDBase (cleanHSSets H) i + k,
            evIdxD (cleanHSSets H) i k))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hCi := listGetDWithInput (hCs.comp (fst encHittingSetSystem encUnary))
      (snd encHittingSetSystem encUnary) []
    refine mapWithInput (range.comp ((length (enc := encUnary)).comp hCi)) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hk := snd E1 encUnary
    have hev := unary_add.comp ((unary_add.comp ((unary_add.comp
      ((unary_add.comp ((hn.comp hH).prod (hm.comp hH))).prod (htotT.comp hH))).prod
      (hDBase_gen hH hi))).prod hk)
    exact hmkEdge (const 0) hev (hIdxD_gen hH hi hk)
  have hTEdges : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range (((cleanHSSets H).getD i []).length + 2)).map fun k =>
          (evIdxT (cleanHSSets H) i k,
            if k = 0 then H.numElements + i
            else if k < ((cleanHSSets H).getD i []).length + 1 then
              ((cleanHSSets H).getD i []).getD (k - 1) 0
            else H.numElements + i,
            evIdxT (cleanHSSets H) i (k + 1)))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hCi := listGetDWithInput (hCs.comp (fst encHittingSetSystem encUnary))
      (snd encHittingSetSystem encUnary) []
    refine mapWithInput (range.comp (unary_add.comp
      (((length (enc := encUnary)).comp hCi).prod (const 2)))) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hk := snd E1 encUnary
    have hCi' := listGetDWithInput (hCs.comp hH) hi []
    have hlen1 := unary_add.comp (((length (enc := encUnary)).comp hCi').prod (const 1))
    have hk0 := unary_eq' hk (const 0)
    have hlt := unary_lt.comp (hk.prod hlen1)
    have hki := unary_add.comp ((hn.comp hH).prod hi)
    have hvar := listGetDWithInput hCi'
      (unary_sub.comp (hk.prod (const 1))) 0
    have hev : ComputableInPolyTime (fun p : (HittingSetSystem × ℕ) × ℕ =>
        if p.2 = 0 then p.1.1.numElements + p.1.2
        else if p.2 < ((cleanHSSets p.1.1).getD p.1.2 []).length + 1 then
          ((cleanHSSets p.1.1).getD p.1.2 []).getD (p.2 - 1) 0
        else p.1.1.numElements + p.1.2) E2 encUnary :=
      (hk0.ite' hki (hlt.ite' hvar hki)).of_enc_eq fun p => by
        dsimp only [Function.comp_apply]
        by_cases h1 : p.2 = 0
        · simp [h1]
        · by_cases h2 : p.2 < ((cleanHSSets p.1.1).getD p.1.2 []).length + 1 <;> simp [h1]
    exact hmkEdge (hIdxT_gen hH hi hk) hev
      (hIdxT_gen hH hi (unary_add.comp (hk.prod (const 1))))
  have hDEdges : ComputableInPolyTime (fun H =>
      (List.range (cleanHSSets H).length).flatMap fun i =>
        (List.range ((cleanHSSets H).getD i []).length).map fun k =>
          (evIdxD (cleanHSSets H) i k, ((cleanHSSets H).getD i []).getD k 0,
            evIdxD (cleanHSSets H) i
              (if k + 1 < ((cleanHSSets H).getD i []).length then k + 1 else 0)))
      encHittingSetSystem (encList encFinEdge) := by
    refine flatMapWithInput (range.comp hm) ?_
    have hCi := listGetDWithInput (hCs.comp (fst encHittingSetSystem encUnary))
      (snd encHittingSetSystem encUnary) []
    refine mapWithInput (range.comp ((length (enc := encUnary)).comp hCi)) ?_
    have hH := (fst encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hi := (snd encHittingSetSystem encUnary).comp (fst E1 encUnary)
    have hk := snd E1 encUnary
    have hCi' := listGetDWithInput (hCs.comp hH) hi []
    have hk1 := unary_add.comp (hk.prod (const 1))
    have hlt := unary_lt.comp (hk1.prod ((length (enc := encUnary)).comp hCi'))
    have hnxt : ComputableInPolyTime (fun p : (HittingSetSystem × ℕ) × ℕ =>
        if p.2 + 1 < ((cleanHSSets p.1.1).getD p.1.2 []).length then p.2 + 1 else 0)
        E2 encUnary :=
      (hlt.ite' hk1 (const 0)).of_enc_eq fun p => by
        dsimp only [Function.comp_apply]
        by_cases h : p.2 + 1 < ((cleanHSSets p.1.1).getD p.1.2 []).length <;> simp
    exact hmkEdge (hIdxD_gen hH hi hk) (listGetDWithInput hCi' hk 0)
      (hIdxD_gen hH hi hnxt)
  have hEdges : ComputableInPolyTime (fun H => (eventRemFinLTS H).edges)
      encHittingSetSystem (encList encFinEdge) :=
    (listAppend encFinEdge).comp (((listAppend encFinEdge).comp
      (((listAppend encFinEdge).comp (hInitU.prod hInitV)).prod hTEdges)).prod hDEdges)
  have htuple := hnumS.prod (hnumE.prod ((const (encOut := encUnary) 0).prod hEdges))
  exact htuple.of_enc_eq fun _ => rfl

/-- Decision-problem reduction from `HittingSet` to `EventRemoval*` (all 3 `ImplKind`s). -/
@[expose] def eventRemReduce (inst : HittingSetInstance) : FinLTS × ℕ :=
  if inst.system.hittableBool then (eventRemFinLTS inst.system, inst.bound)
  else (⟨0, 0, 0, []⟩, 0)

theorem evEventToFin_var_val (H : HittingSetSystem) (r : Fin H.numElements) :
    (evEventToFin H (.var r)).1 = r.1 :=
  rfl

theorem evEventToFin_kEv_val (H : HittingSetSystem) (i : Fin (cleanHSSets H).length) :
    (evEventToFin H (.kEv i)).1 = H.numElements + i.1 :=
  rfl

theorem evEventToFin_u_val (H : HittingSetSystem) (i : Fin (cleanHSSets H).length)
    (k : Fin ((cleanHSSets H)[i.1].length + 3)) :
    (evEventToFin H (.u i k)).1 =
      H.numElements + (cleanHSSets H).length + evTBase (cleanHSSets H) i.1 + k.1 :=
  rfl

theorem evEventToFin_v_val (H : HittingSetSystem) (i : Fin (cleanHSSets H).length)
    (k : Fin (cleanHSSets H)[i.1].length) :
    (evEventToFin H (.v i k)).1 =
      H.numElements + (cleanHSSets H).length + evTotalT (cleanHSSets H) +
        evDBase (cleanHSSets H) i.1 + k.1 :=
  rfl

theorem eventRemReduce_eq_ite (inst : HittingSetInstance) :
    eventRemReduce inst =
      if inst.system.hittableBool then (eventRemFinLTS inst.system, inst.bound)
      else (⟨0, 0, 0, []⟩, 0) :=
  rfl

theorem eventRemReduce_snd_le (inst : HittingSetInstance) :
    (eventRemReduce inst).2 ≤ inst.bound := by
  unfold eventRemReduce
  split_ifs <;> simp

theorem computableInPolyTime_eventRemReduce :
    ComputableInPolyTime eventRemReduce encHittingSet encRemovalInstance := by
  have hsys := computableInPolyTime_hsInstSystem
  have hbd := computableInPolyTime_hsInstBound
  have hchk := HittingSetSystem.computableInPolyTime_hittableBool.comp hsys
  have hyes := (computableInPolyTime_eventRemFinLTS.comp hsys).prod hbd
  exact (hchk.ite' hyes (const (⟨0, 0, 0, []⟩, 0))).of_enc_eq fun _ =>
    congrArg encRemovalInstance rfl

theorem eventRemReduce_mem_iff (inst : HittingSetInstance) (impl : ImplKind) :
    eventRemReduce inst ∈ RemovalProblem .event impl ↔ inst ∈ HittingSet := by
  unfold eventRemReduce
  by_cases hhit : inst.system.hittableBool = true
  · simp only [hhit, ↓reduceIte]
    have hH : inst.system.Hittable :=
      (HittingSetSystem.hittableBool_eq_true_iff inst.system).mp hhit
    obtain ⟨hwf, eS, eE, hinit, hedge, hreach⟩ := eventRemFinLTS_equiv hH
    let hbd : ∀ C ∈ cleanHSSets inst.system, 1 ≤ C.length ∧ ∀ x ∈ C, x < inst.system.numElements :=
      fun C hC => let hp := cleanHSSets_props hH hC; ⟨hp.1, hp.2.2⟩
    simp only [mem_RemovalProblem_event_iff, mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf', _, B, hBev, hcard, hsep⟩
      have hinit' : eS.symm ((eventRemFinLTS inst.system).toDetLTS hwf.1).init =
          (evDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).init := by
        rw [← hinit, eS.symm_apply_apply]
      have hedge' : ∀ s e s',
          ((eventRemFinLTS inst.system).toDetLTS hwf.1).HasEdge s e s' ↔
            (evDetLTS inst.system.numElements (cleanHSSets inst.system) hbd).HasEdge
              (eS.symm s) (eE.symm e) (eS.symm s') := fun s e s' => by
        simpa [Equiv.apply_symm_apply] using (hedge (eS.symm s) (eE.symm e) (eS.symm s')).symm
      let B' := transportSubLTS eS.symm eE.symm hinit' hedge' B
      have hprops := transportSubLTS_props eS.symm eE.symm hinit' hedge' B impl
      have hB'ev : B'.IsEventRemoval := hprops.2.2.1 hBev
      have hB'card : B'.removedEvents.ncard ≤ inst.bound := by rw [hprops.2.2.2.2.2.1]; exact hcard
      have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp hsep
      have hB'or : B'.toDetLTS.HasSSP ∨ B'.toDetLTS.HasESSP := by
        cases impl
        · exact Or.inl hB'sep
        · exact Or.inr hB'sep
        · exact Or.inl hB'sep.1
      obtain ⟨Z, _, _, hZ, hZc⟩ := event_removal_essp_or_ssp_implies_hs hH hbd hB'ev hB'or
      exact ⟨Z, hZ, hZc.trans hB'card⟩
    · rintro ⟨Z, hZ, hZcard⟩
      obtain ⟨B, hBev, hBcard, hssp, hessp⟩ := event_removal_hs_implies_essp_and_ssp hH hbd hZ
      let B' := transportSubLTS eS eE hinit hedge B
      have hprops := transportSubLTS_props eS eE hinit hedge B impl
      have hB'sep : B'.toDetLTS.HasSepProp impl := hprops.2.2.2.2.2.2.2.mp (by
        cases impl
        · exact hssp
        · exact hessp
        · exact ⟨hssp, hessp⟩)
      exact ⟨hwf, hreach, B', hprops.2.2.1 hBev,
        by rw [hprops.2.2.2.2.2.1, hBcard]; exact hZcard, hB'sep⟩
  · have hf : inst.system.hittableBool = false := Bool.eq_false_iff.mpr hhit
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_RemovalProblem_event_iff,
      mem_HittingSet_iff]
    constructor
    · rintro ⟨hwf, _⟩; exact absurd hwf.1 (by simp)
    · rintro ⟨Z, hZ, _⟩
      exact absurd ((HittingSetSystem.hittableBool_eq_true_iff _).mpr ⟨Z, hZ⟩) hhit

/-- **Theorem `the:event_removal`**: Event Removal for Embedding, Event Removal for
Language-Simulation, and Event Removal for Realization are all `NP`-complete. -/
theorem eventRemoval_npComplete :
    NPComplete encRemovalInstance EventRemovalEmbedding ∧
    NPComplete encRemovalInstance EventRemovalLangSim ∧
    NPComplete encRemovalInstance EventRemovalRealization := by
  refine ⟨⟨RemovalProblem_mem_NP .event .embedding, ?_⟩,
    ⟨RemovalProblem_mem_NP .event .langSim, ?_⟩,
    ⟨RemovalProblem_mem_NP .event .realization, ?_⟩⟩
  · exact HittingSet_npHard.trans
      ⟨eventRemReduce, computableInPolyTime_eventRemReduce,
        fun inst => (eventRemReduce_mem_iff inst .embedding).symm⟩
  · exact HittingSet_npHard.trans
      ⟨eventRemReduce, computableInPolyTime_eventRemReduce,
        fun inst => (eventRemReduce_mem_iff inst .langSim).symm⟩
  · exact HittingSet_npHard.trans
      ⟨eventRemReduce, computableInPolyTime_eventRemReduce,
        fun inst => (eventRemReduce_mem_iff inst .realization).symm⟩

end Papers.arxiv_2112_03605
