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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2112_03605.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Finite Encodable Transition Systems and Polynomial-Time Reachability

This module defines finite encodable deterministic labeled transition systems (`FinLTS`), bridges
them to `DetLTS (Fin A.numStates) (Fin A.numEvents)`, and proves polynomial-time decidability of
structural well-formedness and reachability.

## Main definitions

* `FinEdge`, `encFinEdge`: directed labeled edge `(s, e, s')` and its unary encoding.
* `FinLTS`, `encFinLTS`: encodable finite deterministic LTS `A = (S, E, δ, ι)`.
* `FinLTS.deltaNat`, `FinLTS.WellFormed`, `FinLTS.toDetLTS`, `FinLTS.Valid`: transition lookup,
  structural well-formedness, `DetLTS` realization, and reachability validity.
* `FinLTS.isWellFormedBool`, `FinLTS.reachableMask`, `FinLTS.isReachableBool`,
  `FinLTS.isValidBool`: polynomial-time checkers.

## Main results

* `FinLTS.deltaNat_eq_some_iff`, `FinLTS.toDetLTS_hasEdge_iff`, `FinLTS.toDetLTS_notOccurs_iff`.
* `FinLTS.isWellFormedBool_eq_true_iff`, `FinLTS.reachableMask_getD_eq_true_iff`,
  `FinLTS.isReachableBool_eq_true_iff`, `FinLTS.isValidBool_eq_true_iff`.
* `FinLTS.computableInPolyTime_deltaNat`, `FinLTS.computableInPolyTime_isWellFormedBool`,
  `FinLTS.computableInPolyTime_reachableMask`, `FinLTS.computableInPolyTime_isReachableBool`,
  `FinLTS.computableInPolyTime_isValidBool`.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite encodable labeled transition systems -/

/-- A directed labeled edge `(s, e, s')` in a finite LTS. -/
abbrev FinEdge := ℕ × ℕ × ℕ

/-- Multi-tape encoding of a directed labeled edge with unary indices. -/
abbrev encFinEdge : FinEdge ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Finite encodable deterministic labeled transition system `A = (S, E, δ, ι)` on
`S = Fin numStates` and `E = Fin numEvents`. -/
@[ext]
structure FinLTS where
  /-- Number of states `|S|`. -/
  numStates : ℕ
  /-- Number of events `|E|`. -/
  numEvents : ℕ
  /-- Initial state index `ι`. -/
  init : ℕ
  /-- Explicit list of directed labeled edges `(s, e, s')`. -/
  edges : List FinEdge
  deriving DecidableEq, Repr

/-- Multi-tape encoding of `FinLTS` with unary state/event dimensions and edge list. -/
enc_structure encFinLTS : FinLTS where
  numStates : encUnary,
  numEvents : encUnary,
  init : encUnary,
  edges : (encList encFinEdge)

namespace FinLTS

/-- Partial transition lookup `δ(s, e)` on natural-number indices. -/
@[expose] def deltaNat (A : FinLTS) (s e : ℕ) : Option ℕ :=
  (A.edges.find? fun t => decide (t.1 = s ∧ t.2.1 = e)).map fun t => t.2.2

/-- Structural well-formedness of a `FinLTS`: in-bounds initial state and edges, determinism, and
no duplicate edges. -/
@[expose] def WellFormed (A : FinLTS) : Prop :=
  A.init < A.numStates ∧
  (∀ t ∈ A.edges, t.1 < A.numStates ∧ t.2.1 < A.numEvents ∧ t.2.2 < A.numStates) ∧
  (∀ t₁ ∈ A.edges, ∀ t₂ ∈ A.edges,
    t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2) ∧
  A.edges.Nodup

/-- Underlying `DetLTS (Fin A.numStates) (Fin A.numEvents)` of a `FinLTS` with `init < numStates`.
-/
@[expose] def toDetLTS (A : FinLTS) (h : A.init < A.numStates) :
    DetLTS (Fin A.numStates) (Fin A.numEvents) where
  delta s e :=
    match A.deltaNat s.1 e.1 with
    | none => none
    | some s' => if hs' : s' < A.numStates then some ⟨s', hs'⟩ else none
  init := ⟨A.init, h⟩

/-- A `FinLTS` is valid when it is well-formed and reachable from its initial state. -/
@[expose] def Valid (A : FinLTS) : Prop :=
  ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable

theorem deltaNat_eq_some_iff {A : FinLTS} (h : A.WellFormed) {s e s' : ℕ} :
    A.deltaNat s e = some s' ↔ (s, e, s') ∈ A.edges := by
  unfold deltaNat
  constructor
  · intro hm
    rcases Option.map_eq_some_iff.mp hm with ⟨t, ht, rfl⟩
    have ht_mem := List.mem_of_find?_eq_some ht
    have ht_pred : t.1 = s ∧ t.2.1 = e := by
      simpa only [decide_eq_true_eq] using List.find?_some ht
    rcases t with ⟨a, b, c⟩
    dsimp only at ht_pred ⊢
    rw [← ht_pred.1, ← ht_pred.2]
    exact ht_mem
  · intro hmem
    cases hfind : A.edges.find? (fun t => decide (t.1 = s ∧ t.2.1 = e)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind (s, e, s') hmem
      simp at hnone
    | some t =>
      simp only [Option.map_some, Option.some.injEq]
      have ht_mem := List.mem_of_find?_eq_some hfind
      have ht_pred : t.1 = s ∧ t.2.1 = e := by
        simpa only [decide_eq_true_eq] using List.find?_some hfind
      exact h.2.2.1 t ht_mem (s, e, s') hmem ht_pred.1 ht_pred.2

theorem toDetLTS_hasEdge_iff {A : FinLTS} (h : A.WellFormed)
    (s s' : Fin A.numStates) (e : Fin A.numEvents) :
    (A.toDetLTS h.1).HasEdge s e s' ↔ (s.1, e.1, s'.1) ∈ A.edges := by
  rw [DetLTS.hasEdge_iff]
  simp only [toDetLTS]
  cases hd : A.deltaNat s.1 e.1 with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have := (deltaNat_eq_some_iff h).mpr hmem
    rw [hd] at this
    cases this
  | some u =>
    have hu_mem : (s.1, e.1, u) ∈ A.edges := (deltaNat_eq_some_iff h).mp hd
    have hu_lt : u < A.numStates := (h.2.1 _ hu_mem).2.2
    simp only [hu_lt, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
    constructor
    · rintro rfl; exact hu_mem
    · intro hmem
      exact h.2.2.1 _ hu_mem _ hmem rfl rfl

theorem toDetLTS_notOccurs_iff {A : FinLTS} (h : A.WellFormed)
    (s : Fin A.numStates) (e : Fin A.numEvents) :
    (A.toDetLTS h.1).NotOccurs s e ↔ A.deltaNat s.1 e.1 = none := by
  rw [DetLTS.notOccurs_iff]
  simp only [toDetLTS]
  cases hd : A.deltaNat s.1 e.1 with
  | none => simp
  | some u =>
    have hu_lt : u < A.numStates := (h.2.1 _ ((deltaNat_eq_some_iff h).mp hd)).2.2
    simp [hu_lt]

/-- Boolean checker for `FinLTS.WellFormed`. -/
@[expose] def isWellFormedBool (A : FinLTS) : Bool :=
  decide (A.init < A.numStates) &&
  (A.edges.all fun t =>
    decide (t.1 < A.numStates) && decide (t.2.1 < A.numEvents) && decide (t.2.2 < A.numStates)) &&
  (A.edges.all fun t₁ => A.edges.all fun t₂ =>
    !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) || decide (t₁.2.2 = t₂.2.2)) &&
  ((List.range A.edges.length).all fun i =>
    (List.range A.edges.length).all fun j =>
      decide (i = j) || decide (A.edges.getD i (0, 0, 0) ≠ A.edges.getD j (0, 0, 0)))

theorem isWellFormedBool_eq_true_iff (A : FinLTS) :
    A.isWellFormedBool = true ↔ A.WellFormed := by
  unfold isWellFormedBool WellFormed
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hinit, hbd⟩, hdet⟩, hnd⟩
    refine ⟨hinit, fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ h1 h2 => ?_, ?_⟩
    · have := hbd t ht; exact ⟨this.1.1, this.1.2, this.2⟩
    · rcases hdet t₁ ht₁ t₂ ht₂ with (h | h) | h
      · exact absurd h1 h
      · exact absurd h2 h
      · exact h
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases hnd i.1 i.2 j.1 j.2 with heq | hdiff
      · exact hne_val heq
      · rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at hdiff
        exact hdiff hij
  · rintro ⟨hinit, hbd, hdet, hnd⟩
    refine ⟨⟨⟨hinit, fun t ht => ⟨⟨(hbd t ht).1, (hbd t ht).2.1⟩, (hbd t ht).2.2⟩⟩,
      fun t₁ ht₁ t₂ ht₂ => ?_⟩, fun i hi j hj => ?_⟩
    · by_cases h1 : t₁.1 = t₂.1
      · by_cases h2 : t₁.2.1 = t₂.2.1
        · exact Or.inr (hdet t₁ ht₁ t₂ ht₂ h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        exact hij (congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))

/-! ### Polynomial-time reachability via boolean visited masks -/

/-- Initial reachability bitmask with only `init` marked reachable. -/
@[expose] def initMask (n init : ℕ) : List Bool :=
  (List.range n).map fun s => decide (s = init)

/-- One relaxation step on a reachability bitmask of length `n`. -/
@[expose] def reachStepMask (n : ℕ) (edges : List FinEdge) (vis : List Bool) : List Bool :=
  (List.range n).map fun s =>
    vis.getD s false || edges.any fun t => decide (t.2.2 = s) && vis.getD t.1 false

/-- Reachability bitmask after `A.numStates` relaxation steps from `A.init`. -/
@[expose] def reachableMask (A : FinLTS) : List Bool :=
  (reachStepMask A.numStates A.edges)^[A.numStates] (initMask A.numStates A.init)

/-- Boolean checker for reachability of `A`. -/
@[expose] def isReachableBool (A : FinLTS) : Bool :=
  (reachableMask A).all id

/-- Combined boolean checker for `FinLTS.Valid`. -/
@[expose] def isValidBool (A : FinLTS) : Bool :=
  A.isWellFormedBool && A.isReachableBool

theorem reachStepMask_iter_length (n init : ℕ) (edges : List FinEdge) (k : ℕ) :
    ((reachStepMask n edges)^[k] (initMask n init)).length = n := by
  induction k with
  | zero => simp [initMask]
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    simp [reachStepMask]

theorem reachableMask_length (A : FinLTS) : (reachableMask A).length = A.numStates :=
  reachStepMask_iter_length A.numStates A.init A.edges A.numStates

private lemma path_append_singleton_mp {S E : Type*} {A : DetLTS S E} {s t : S}
    {w' : List E} {e : E} (hp : A.Path s (w' ++ [e]) t) :
    ∃ u : S, A.Path s w' u ∧ A.HasEdge u e t := by
  induction w' generalizing s with
  | nil =>
    cases hp with
    | stepL hstep hrest =>
      have heq := Cslib.LTS.MTr.nil_eq _ hrest
      subst heq
      exact ⟨s, A.path_refl s, hstep⟩
  | cons a as ih =>
    cases hp with
    | stepL hstep hrest =>
      obtain ⟨u, hpu, hedge⟩ := ih hrest
      exact ⟨u, A.path_cons hstep hpu, hedge⟩

private lemma reachStepMask_iter_getD_iff {A : FinLTS} (h : A.WellFormed) (k : ℕ)
    (s : Fin A.numStates) :
    ((reachStepMask A.numStates A.edges)^[k] (initMask A.numStates A.init)).getD s.1 false =
        true ↔
      ∃ w : List (Fin A.numEvents),
        w.length ≤ k ∧ (A.toDetLTS h.1).Path ⟨A.init, h.1⟩ w s := by
  induction k generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply, initMask, Nat.le_zero, List.length_eq_zero_iff]
    rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
    simp only [decide_eq_true_eq]
    constructor
    · intro hEq
      exact ⟨[], rfl, by
        have : s = ⟨A.init, h.1⟩ := Fin.ext hEq
        rw [this]; exact (A.toDetLTS h.1).path_refl _⟩
    · rintro ⟨w, rfl, hp⟩
      have heq := Cslib.LTS.MTr.nil_eq _ hp
      exact congrArg Fin.val heq.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set vis := (reachStepMask A.numStates A.edges)^[k] (initMask A.numStates A.init)
    unfold reachStepMask
    rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hprev | ⟨t, ht_mem, ht_dst, ht_vis⟩)
      · obtain ⟨w, hw_len, hp⟩ := (ih s).mp hprev
        exact ⟨w, hw_len.trans (Nat.le_succ k), hp⟩
      · have ht_bd := h.2.1 t ht_mem
        let u : Fin A.numStates := ⟨t.1, ht_bd.1⟩
        let e : Fin A.numEvents := ⟨t.2.1, ht_bd.2.1⟩
        obtain ⟨w, hw_len, hp⟩ := (ih u).mp ht_vis
        have hedge : (A.toDetLTS h.1).HasEdge u e s := by
          rw [toDetLTS_hasEdge_iff h]
          rcases t with ⟨a, b, c⟩
          dsimp only at ht_dst ⊢
          rw [← ht_dst]
          exact ht_mem
        exact ⟨w ++ [e], by simp; omega,
          (A.toDetLTS h.1).path_comp hp ((A.toDetLTS h.1).path_single hedge)⟩
    · rintro ⟨w, hw_len, hp⟩
      by_cases hle : w.length ≤ k
      · exact Or.inl ((ih s).mpr ⟨w, hle, hp⟩)
      · have hne : w ≠ [] := by intro hnil; subst hnil; simp at hle
        have hcat := List.dropLast_append_getLast hne
        set w' := w.dropLast
        set e := w.getLast hne
        rw [← hcat] at hw_len hp
        have hw'_len : w'.length ≤ k := by simp at hw_len; omega
        obtain ⟨u, hpu, hstep⟩ := path_append_singleton_mp hp
        have hedge : (u.1, e.1, s.1) ∈ A.edges := (toDetLTS_hasEdge_iff h u s e).mp hstep
        have hu_vis : vis.getD u.1 false = true := (ih u).mpr ⟨w', hw'_len, hpu⟩
        exact Or.inr ⟨(u.1, e.1, s.1), hedge, rfl, hu_vis⟩

private lemma exists_short_path {S E : Type*} [Fintype S] {A : DetLTS S E} {s t : S}
    {w : List E} (hp : A.Path s w t) :
    ∃ w' : List E, w'.length ≤ Fintype.card S ∧ A.Path s w' t := by
  classical
  suffices h : ∀ n (w : List E), w.length = n → A.Path s w t →
      ∃ w' : List E, w'.length ≤ Fintype.card S ∧ A.Path s w' t from
    h w.length w rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hpath
    by_cases hle : w.length ≤ Fintype.card S
    · exact ⟨w, hle, hpath⟩
    · have hgt : Fintype.card S < w.length + 1 := by omega
      have hstates : ∀ (u : S) (p : List E) (v : S), A.Path u p v →
          ∃ f : Fin (p.length + 1) → S,
            f ⟨0, Nat.zero_lt_succ _⟩ = u ∧
            f ⟨p.length, Nat.lt_succ_self _⟩ = v ∧
            ∀ (a b : Fin (p.length + 1)), a.1 ≤ b.1 →
              A.Path (f a) ((p.drop a.1).take (b.1 - a.1)) (f b) := by
        intro u p
        induction p generalizing u with
        | nil =>
          intro v hnil
          have heq := Cslib.LTS.MTr.nil_eq _ hnil
          subst heq
          refine ⟨fun _ => u, rfl, rfl, fun a b _ => ?_⟩
          simp [A.path_refl]
        | cons e es ihp =>
          intro v hcons
          cases hcons with
          | stepL hstep hrest =>
            rename_i u₁
            obtain ⟨g, hg0, hglast, hgpath⟩ := ihp u₁ v hrest
            let f : Fin (es.length + 1 + 1) → S := fun idx =>
              if h0 : idx.1 = 0 then u else g ⟨idx.1 - 1, by omega⟩
            refine ⟨f, by simp [f], by simp [f, hglast], fun a b hab => ?_⟩
            have ha_lt : a.1 < es.length + 2 := a.2
            have hb_lt : b.1 < es.length + 2 := b.2
            by_cases ha0 : a.1 = 0
            · by_cases hb0 : b.1 = 0
              · simp only [ha0, hb0, Nat.sub_self, List.take_zero, f, ↓reduceDIte]
                exact A.path_refl u
              · have htake : ((e :: es).drop a.1).take (b.1 - a.1) =
                    e :: (es.drop 0).take (b.1 - 1) := by
                  rw [ha0, List.drop_zero, Nat.sub_zero]
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb0
                  rw [hm, List.take_succ_cons, List.drop_zero]
                  simp
                rw [htake]
                simp only [f, ha0, ↓reduceDIte, hb0]
                have hgp := hgpath ⟨0, Nat.zero_lt_succ _⟩ ⟨b.1 - 1, by omega⟩
                  (Nat.zero_le _)
                rw [hg0, Nat.sub_zero] at hgp
                exact A.path_cons hstep hgp
            · have hb0 : b.1 ≠ 0 := by omega
              simp only [f, ha0, hb0, ↓reduceDIte]
              have hdrop : (e :: es).drop a.1 = es.drop (a.1 - 1) := by
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
                rw [hm, List.drop_succ_cons]
                simp
              rw [hdrop, show b.1 - a.1 = (b.1 - 1) - (a.1 - 1) by omega]
              exact hgpath ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp only; omega)
      obtain ⟨f, hf0, hflast, hfpath⟩ := hstates s w t hpath
      have hcard : Fintype.card S < Fintype.card (Fin (w.length + 1)) := by
        rw [Fintype.card_fin]; exact hgt
      obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · let w1 := (w.drop 0).take (a.1 - 0)
        let w2 := (w.drop b.1).take (w.length - b.1)
        have hp1 : A.Path s w1 (f a) := by
          rw [← hf0]; exact hfpath ⟨0, Nat.zero_lt_succ _⟩ a (Nat.zero_le _)
        have hp2 : A.Path (f b) w2 t := by
          rw [← hflast]; exact hfpath b ⟨w.length, Nat.lt_succ_self _⟩ (Nat.le_of_lt_succ b.2)
        rw [← hfab] at hp2
        have hshort : (w1 ++ w2).length < n := by
          simp only [w1, w2, List.length_append, List.length_take, List.length_drop,
            Nat.sub_zero]
          omega
        exact ih (w1 ++ w2).length hshort (w1 ++ w2) rfl (A.path_comp hp1 hp2)
      · let w1 := (w.drop 0).take (b.1 - 0)
        let w2 := (w.drop a.1).take (w.length - a.1)
        have hp1 : A.Path s w1 (f b) := by
          rw [← hf0]; exact hfpath ⟨0, Nat.zero_lt_succ _⟩ b (Nat.zero_le _)
        have hp2 : A.Path (f a) w2 t := by
          rw [← hflast]; exact hfpath a ⟨w.length, Nat.lt_succ_self _⟩ (Nat.le_of_lt_succ a.2)
        rw [hfab] at hp2
        have hshort : (w1 ++ w2).length < n := by
          simp only [w1, w2, List.length_append, List.length_take, List.length_drop,
            Nat.sub_zero]
          omega
        exact ih (w1 ++ w2).length hshort (w1 ++ w2) rfl (A.path_comp hp1 hp2)

theorem reachableMask_getD_eq_true_iff {A : FinLTS} (h : A.WellFormed) (s : Fin A.numStates) :
    (reachableMask A).getD s.1 false = true ↔
      ∃ w : List (Fin A.numEvents), (A.toDetLTS h.1).Path ⟨A.init, h.1⟩ w s := by
  unfold reachableMask
  rw [reachStepMask_iter_getD_iff h A.numStates s]
  constructor
  · rintro ⟨w, _, hp⟩; exact ⟨w, hp⟩
  · rintro ⟨w, hp⟩
    obtain ⟨w', hw', hp'⟩ := exists_short_path hp
    exact ⟨w', by simpa using hw', hp'⟩

theorem isReachableBool_eq_true_iff {A : FinLTS} (h : A.WellFormed) :
    A.isReachableBool = true ↔ (A.toDetLTS h.1).IsReachable := by
  unfold isReachableBool
  rw [DetLTS.isReachable_iff, List.all_eq_true]
  constructor
  · intro hall s
    have hmem : (reachableMask A).getD s.1 false ∈ reachableMask A := by
      rw [List.getD_eq_getElem _ _ (by rw [reachableMask_length]; exact s.2)]
      exact List.getElem_mem _
    exact (reachableMask_getD_eq_true_iff h s).mp (by simpa using hall _ hmem)
  · intro hreach b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hi' : i < A.numStates := by rwa [reachableMask_length] at hi
    have hget := (reachableMask_getD_eq_true_iff h ⟨i, hi'⟩).mpr (hreach ⟨i, hi'⟩)
    rw [List.getD_eq_getElem _ _ hi] at hget
    simpa using hget

theorem valid_iff (A : FinLTS) :
    A.Valid ↔ ∃ h : A.WellFormed, (A.toDetLTS h.1).IsReachable :=
  Iff.rfl

theorem isValidBool_eq_true_iff (A : FinLTS) : A.isValidBool = true ↔ A.Valid := by
  unfold isValidBool Valid
  rw [Bool.and_eq_true, isWellFormedBool_eq_true_iff]
  constructor
  · rintro ⟨hwf, hr⟩
    exact ⟨hwf, (isReachableBool_eq_true_iff hwf).mp hr⟩
  · rintro ⟨hwf, hr⟩
    exact ⟨hwf, (isReachableBool_eq_true_iff hwf).mpr hr⟩

/-! ### Polynomial-time computability certificates -/

/-- `FinLTS.deltaNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_deltaNat :
    ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.1.deltaNat p.2.1 p.2.2)
      (encPair encFinLTS (encPair encUnary encUnary)) (encOption encUnary) := by
  unfold deltaNat
  set E := encPair encFinLTS (encPair encUnary encUnary)
  have hedges := encFinLTS_edges_polyTime (fst encFinLTS (encPair encUnary encUnary))
  have hs : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.1) E encUnary :=
    (fst encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have he : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) => p.2.2) E encUnary :=
    (snd encUnary encUnary).comp (snd encFinLTS (encPair encUnary encUnary))
  have hfind : ComputableInPolyTime (fun p : FinLTS × (ℕ × ℕ) =>
      p.1.edges.find? fun t => decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2))
      E (encOption encFinEdge) := by
    refine findWithInput hedges ?_
    have ht1 : ComputableInPolyTime (fun q : (FinLTS × (ℕ × ℕ)) × FinEdge => q.2.1)
        (encPair E encFinEdge) encUnary :=
      (fst encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge)
    have ht21 : ComputableInPolyTime (fun q : (FinLTS × (ℕ × ℕ)) × FinEdge => q.2.2.1)
        (encPair E encFinEdge) encUnary :=
      (fst encUnary encUnary).comp
        ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge))
    have h1 := unary_eq' ht1 (hs.comp (fst E encFinEdge))
    have h2 := unary_eq' ht21 (he.comp (fst E encFinEdge))
    exact (bool_and.comp (h1.prod h2)).of_enc_eq fun q => by simp
  exact (optionElimWithInput hfind (const none)
    ((optionSome encUnary).comp
      ((snd encUnary encUnary).comp
        ((snd encUnary (encPair encUnary encUnary)).comp (snd E encFinEdge))))).of_enc_eq
    fun p => by cases p.1.edges.find? fun t => decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2) <;> rfl

/-- `FinLTS.isWellFormedBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encFinLTS encBool := by
  unfold isWellFormedBool
  have hnS := encFinLTS_numStates_polyTime id'
  have hnE := encFinLTS_numEvents_polyTime id'
  have hinit := encFinLTS_init_polyTime id'
  have hedges := encFinLTS_edges_polyTime id'
  have hc1 := unary_lt.comp (hinit.prod hnS)
  have hc2 : ComputableInPolyTime (fun A : FinLTS =>
      A.edges.all fun t =>
        decide (t.1 < A.numStates) && decide (t.2.1 < A.numEvents) &&
          decide (t.2.2 < A.numStates)) encFinLTS encBool := by
    refine allWithInput hedges ?_
    have ht1 := (fst encUnary (encPair encUnary encUnary)).comp (snd encFinLTS encFinEdge)
    have ht21 := (fst encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd encFinLTS encFinEdge))
    have ht22 := (snd encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd encFinLTS encFinEdge))
    have a1 := unary_lt.comp (ht1.prod (hnS.comp (fst encFinLTS encFinEdge)))
    have a2 := unary_lt.comp (ht21.prod (hnE.comp (fst encFinLTS encFinEdge)))
    have a3 := unary_lt.comp (ht22.prod (hnS.comp (fst encFinLTS encFinEdge)))
    exact bool_and.comp ((bool_and.comp (a1.prod a2)).prod a3)
  have hc3 : ComputableInPolyTime (fun A : FinLTS =>
      A.edges.all fun t₁ => A.edges.all fun t₂ =>
        !(decide (t₁.1 = t₂.1) && decide (t₁.2.1 = t₂.2.1)) || decide (t₁.2.2 = t₂.2.2))
      encFinLTS encBool := by
    refine allWithInput hedges ?_
    refine allWithInput (hedges.comp (fst encFinLTS encFinEdge)) ?_
    set E2 := encPair (encPair encFinLTS encFinEdge) encFinEdge
    have ht1 : ComputableInPolyTime (fun q : (FinLTS × FinEdge) × FinEdge => q.1.2)
        E2 encFinEdge :=
      (snd encFinLTS encFinEdge).comp (fst (encPair encFinLTS encFinEdge) encFinEdge)
    have ht2 : ComputableInPolyTime (fun q : (FinLTS × FinEdge) × FinEdge => q.2)
        E2 encFinEdge := snd (encPair encFinLTS encFinEdge) encFinEdge
    have e1 := unary_eq'
      ((fst encUnary (encPair encUnary encUnary)).comp ht1)
      ((fst encUnary (encPair encUnary encUnary)).comp ht2)
    have e2 := unary_eq'
      ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp ht1))
      ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp ht2))
    have e3 := unary_eq'
      ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp ht1))
      ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp ht2))
    exact bool_or.comp ((bool_not.comp (bool_and.comp (e1.prod e2))).prod e3)
  have hc4 : ComputableInPolyTime (fun A : FinLTS =>
      (List.range A.edges.length).all fun i =>
        (List.range A.edges.length).all fun j =>
          decide (i = j) || decide (A.edges.getD i (0, 0, 0) ≠ A.edges.getD j (0, 0, 0)))
      encFinLTS encBool := by
    have hlen : ComputableInPolyTime (fun A : FinLTS => A.edges.length) encFinLTS encUnary :=
      (length (enc := encFinEdge)).comp hedges
    refine allWithInput (range.comp hlen) ?_
    refine allWithInput (range.comp (hlen.comp (fst encFinLTS encUnary))) ?_
    set E2 := encPair (encPair encFinLTS encUnary) encUnary
    have hA : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.1) E2 encFinLTS :=
      (fst encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.1.2) E2 encUnary :=
      (snd encFinLTS encUnary).comp (fst (encPair encFinLTS encUnary) encUnary)
    have hj : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ => q.2) E2 encUnary :=
      snd (encPair encFinLTS encUnary) encUnary
    have hgi := listGetDWithInput (hedges.comp hA) hi (0, 0, 0)
    have hgj := listGetDWithInput (hedges.comp hA) hj (0, 0, 0)
    have heq_ij := unary_eq' hi hj
    have hneq_e : ComputableInPolyTime (fun q : (FinLTS × ℕ) × ℕ =>
        decide (q.1.1.edges.getD q.1.2 (0, 0, 0) ≠ q.1.1.edges.getD q.2 (0, 0, 0)))
        E2 encBool := by
      have c1 := unary_eq'
        ((fst encUnary (encPair encUnary encUnary)).comp hgi)
        ((fst encUnary (encPair encUnary encUnary)).comp hgj)
      have c2 := unary_eq'
        ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hgi))
        ((fst encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hgj))
      have c3 := unary_eq'
        ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hgi))
        ((snd encUnary encUnary).comp ((snd encUnary (encPair encUnary encUnary)).comp hgj))
      exact (bool_not.comp (bool_and.comp ((bool_and.comp (c1.prod c2)).prod c3))).of_enc_eq
        fun q => by simp [Prod.ext_iff, Bool.or_assoc]
    exact bool_or.comp (heq_ij.prod hneq_e)
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)

private lemma poly_initMask :
    ComputableInPolyTime (fun p : ℕ × ℕ => initMask p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  unfold initMask
  refine mapToBitsWithInput (range.comp (fst encUnary encUnary)) ?_
  exact unary_eq' (snd (encPair encUnary encUnary) encUnary)
    ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))

private lemma poly_reachStepMask :
    ComputableInPolyTime
      (fun p : (ℕ × List FinEdge) × List Bool => reachStepMask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encFinEdge)) encBits) encBits := by
  unfold reachStepMask
  set P := encPair encUnary (encList encFinEdge)
  set E := encPair P encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List FinEdge) × List Bool => p.1.1) E encUnary :=
    (fst encUnary (encList encFinEdge)).comp (fst P encBits)
  have hedges : ComputableInPolyTime (fun p : (ℕ × List FinEdge) × List Bool => p.1.2)
      E (encList encFinEdge) :=
    (snd encUnary (encList encFinEdge)).comp (fst P encBits)
  have hvis : ComputableInPolyTime (fun p : (ℕ × List FinEdge) × List Bool => p.2) E encBits :=
    snd P encBits
  refine mapToBitsWithInput (range.comp hn) ?_
  have h1 := bitsGetDWithInput (hvis.comp (fst E encUnary)) (snd E encUnary) false
  have h2 : ComputableInPolyTime (fun q : ((ℕ × List FinEdge) × List Bool) × ℕ =>
      q.1.1.2.any fun t => decide (t.2.2 = q.2) && q.1.2.getD t.1 false)
      (encPair E encUnary) encBool := by
    refine anyWithInput (hedges.comp (fst E encUnary)) ?_
    have ht1 :=
      (fst encUnary (encPair encUnary encUnary)).comp (snd (encPair E encUnary) encFinEdge)
    have ht22 := (snd encUnary encUnary).comp
      ((snd encUnary (encPair encUnary encUnary)).comp (snd (encPair E encUnary) encFinEdge))
    have hs := (snd E encUnary).comp (fst (encPair E encUnary) encFinEdge)
    have hv := (hvis.comp (fst E encUnary)).comp (fst (encPair E encUnary) encFinEdge)
    exact bool_and.comp ((unary_eq' ht22 hs).prod (bitsGetDWithInput hv ht1 false))
  exact bool_or.comp (h1.prod h2)

/-- `FinLTS.reachableMask` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reachableMask :
    ComputableInPolyTime reachableMask encFinLTS encBits := by
  unfold reachableMask
  have hpar := (encFinLTS_numStates_polyTime id').prod (encFinLTS_edges_polyTime id')
  have hcount := encFinLTS_numStates_polyTime id'
  have hinit := poly_initMask.comp
    ((encFinLTS_numStates_polyTime id').prod (encFinLTS_init_polyTime id'))
  have hbound : PolyBounded (fun A : FinLTS => (encFinLTS A).length)
      (fun A => (encFinLTS A).length) := PolyBounded.self
  refine iterateWith (step := fun p => reachStepMask p.1 p.2) hpar hcount hinit
    poly_reachStepMask hbound ?_
  intro A i _
  dsimp only [Function.comp_apply]
  rw [encBits_apply, reachStepMask_iter_length]
  have h1 := encFinLTS_numStates_length_le A
  simpa only [encUnary_apply, List.length_replicate] using h1

/-- `FinLTS.isReachableBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isReachableBool :
    ComputableInPolyTime isReachableBool encFinLTS encBool := by
  unfold isReachableBool
  exact bitsAllWithInput computableInPolyTime_reachableMask (snd encFinLTS encBool)

/-- `FinLTS.isValidBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidBool :
    ComputableInPolyTime isValidBool encFinLTS encBool := by
  unfold isValidBool
  exact bool_and.comp
    (computableInPolyTime_isWellFormedBool.prod computableInPolyTime_isReachableBool)

end FinLTS

end Papers.arxiv_2112_03605
