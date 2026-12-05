module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayukh Ghosh, Alex Kuiper, Roshan Mahes,
   Donato Maragno, "Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile
   Routing", arXiv:2112.01937, https://arxiv.org/abs/2112.01937. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Zone Sequence Extraction and Transition Count Matrix (Section 3.1, Algorithm 1)

This module formalizes the zone-preference learning pipeline from Section 3.1 and Algorithm 1 of
Ghosh, Kuiper, Mahes, and Maragno (*Learn Global and Optimize Local: A Data-Driven Methodology for
Last-Mile Routing*, arXiv:2112.01937), under standard Lean axioms.

## Main declarations
- `RouteStop`, `Route`, `routeZones`: stops with planar Euclidean coordinates
  (`EuclideanSpace ℝ (Fin 2)`) and zone identifiers, routes anchored at a depot station, and
  extraction of the stop-level zone sequence.
- `runLengthEncode`: run-length compression of a zone sequence into `(zone, count)` pairs, with
  positivity of counts (`pos_of_mem_runLengthEncode`), adjacent distinctness
  (`chain_ne_runLengthEncode`), exact expansion (`runLengthEncode_flatten`), and membership
  characterization (`mem_runLengthEncode_iff`).
- `maxRunKeep`, `dedupStep`, `dedupRuns`, `toZoneSeq`: canonical winner characterization and
  iterative duplicate-zone elimination (`dedupRuns_eq_maxRunKeep`), with uniqueness
  (`toZoneSeq_nodup`), support preservation (`mem_toZoneSeq_iff`), idempotence
  (`toZoneSeq_idem`), and verification of the worked examples.
- `augmentedZoneSeq`, `seqTransitions`, `allZones`, `countMatrix`: station-augmented route
  sequences, transition counts, dataset zone support, Eulerian flow conservation
  (`sum_countMatrix_out_eq_in` and `sum_allZones_countMatrix_out_eq_in`), station out-degree
  (`countMatrix_station_out`), zero diagonal for nonempty routes
  (`countMatrix_diag_eq_zero_of_nodup`), and a three-route witness over `Fin 3`.

## Source correspondence
- Section 3.1: `RouteStop`, `Route`, `routeZones`, `runLengthEncode`,
  `maxRunKeep`, `dedupStep`, `dedupRuns`, `toZoneSeq`, `example1_toZoneSeq`,
  `example2a_toZoneSeq`, `example2b_toZoneSeq`, and `countMatrix`.
- Appendix, Algorithm 1: `allZones`, `augmentedZoneSeq`,
  `seqTransitions`, `countMatrix`, `sum_allZones_countMatrix_out_eq_in`, and
  `sum_countMatrix_out_eq_in`.

## Formalization Notes
None observed for Section 3.1 and Algorithm 1.
-/

@[expose] public section

namespace Papers.arxiv_2112_01937

section RouteRepresentation

/-- A delivery stop along a route, pairing planar GPS coordinates with a zone identifier. -/
@[ext]
structure RouteStop (Z : Type*) where
  /-- Planar coordinates of the stop in `ℝ²`. -/
  coord : EuclideanSpace ℝ (Fin 2)
  /-- Zone identifier assigned to the stop. -/
  zone : Z

/-- A realized delivery route anchored at a depot station with an ordered list of delivery
stops. -/
@[ext]
structure Route (Z : Type*) where
  /-- Planar coordinates of the depot station. -/
  stationCoord : EuclideanSpace ℝ (Fin 2)
  /-- Ordered sequence of delivery stops visited after leaving the station. -/
  stops : List (RouteStop Z)

/-- The sequence of stop zone identifiers extracted from a route. -/
def routeZones {Z : Type*} (r : Route Z) : List Z :=
  r.stops.map RouteStop.zone

/-- Definitional unfolding of `routeZones`. -/
theorem routeZones_def {Z : Type*} (r : Route Z) :
    routeZones r = r.stops.map RouteStop.zone :=
  rfl

/-- Length of `routeZones` equals the number of delivery stops. -/
@[simp]
theorem length_routeZones {Z : Type*} (r : Route Z) :
    (routeZones r).length = r.stops.length := by
  simp [routeZones]

/-- Membership in `routeZones` characterizes zones occurring among the route's stops. -/
@[simp]
theorem mem_routeZones_iff {Z : Type*} {r : Route Z} {z : Z} :
    z ∈ routeZones r ↔ ∃ s ∈ r.stops, s.zone = z := by
  simp [routeZones]

end RouteRepresentation

section RunLengthEncoding

/-- Run-length compression of a list of zone identifiers into pairs `(ζ, τ)` recording each
zone `ζ` and its positive consecutive run length `τ`. -/
def runLengthEncode {Z : Type*} [DecidableEq Z] : List Z → List (Z × ℕ)
  | [] => []
  | z :: zs =>
    match runLengthEncode zs with
    | [] => [(z, 1)]
    | (w, k) :: rest =>
      if z = w then (w, k + 1) :: rest
      else (z, 1) :: (w, k) :: rest

/-- Definitional equation of `runLengthEncode` on a nonempty list. -/
theorem runLengthEncode_def {Z : Type*} [DecidableEq Z] (z : Z) (zs : List Z) :
    runLengthEncode (z :: zs) =
      match runLengthEncode zs with
      | [] => [(z, 1)]
      | (w, k) :: rest =>
        if z = w then (w, k + 1) :: rest
        else (z, 1) :: (w, k) :: rest :=
  rfl

/-- Run-length encoding of the empty list is empty. -/
@[simp]
theorem runLengthEncode_nil {Z : Type*} [DecidableEq Z] :
    runLengthEncode ([] : List Z) = [] :=
  rfl

/-- Run-length encoding of a singleton list is a single run of length `1`. -/
@[simp]
theorem runLengthEncode_singleton {Z : Type*} [DecidableEq Z] (z : Z) :
    runLengthEncode [z] = [(z, 1)] :=
  rfl

/-- Run-length encoding is empty if and only if the input list is empty. -/
@[simp]
theorem runLengthEncode_eq_nil_iff {Z : Type*} [DecidableEq Z] {zs : List Z} :
    runLengthEncode zs = [] ↔ zs = [] := by
  cases zs with
  | nil => simp
  | cons z zs =>
    rw [runLengthEncode_def]
    cases runLengthEncode zs with
    | nil => simp
    | cons p rest => dsimp; split_ifs <;> simp

/-- Expanding each run `(ζ, τ)` via `List.replicate τ ζ` and flattening recovers the input
list. -/
theorem runLengthEncode_flatten {Z : Type*} [DecidableEq Z] (zs : List Z) :
    ((runLengthEncode zs).map fun p => List.replicate p.2 p.1).flatten = zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [runLengthEncode_def]
    cases h : runLengthEncode zs with
    | nil => rw [h] at ih; simpa using ih
    | cons p rest =>
      rcases p with ⟨w, k⟩
      rw [h] at ih; dsimp
      split_ifs with heq
      · subst heq; simpa [List.replicate_succ] using ih
      · simpa using ih

/-- Every run produced by `runLengthEncode` has strictly positive length. -/
theorem pos_of_mem_runLengthEncode {Z : Type*} [DecidableEq Z] {zs : List Z} {p : Z × ℕ}
    (hp : p ∈ runLengthEncode zs) : 0 < p.2 := by
  induction zs generalizing p with
  | nil => simp at hp
  | cons z zs ih =>
    rw [runLengthEncode_def] at hp
    cases h : runLengthEncode zs with
    | nil =>
      rw [h] at hp; simp only [List.mem_singleton] at hp; subst hp; exact Nat.one_pos
    | cons q rest =>
      rcases q with ⟨w, k⟩
      rw [h] at hp; dsimp at hp
      split_ifs at hp
      · rcases List.mem_cons.1 hp with rfl | hp'
        · exact Nat.succ_pos k
        · exact ih (h ▸ List.mem_cons_of_mem _ hp')
      · rcases List.mem_cons.1 hp with rfl | hp'
        · exact Nat.one_pos
        · exact ih (h ▸ hp')

/-- Adjacent pairs produced by `runLengthEncode` have distinct zone identifiers. -/
theorem chain_ne_runLengthEncode {Z : Type*} [DecidableEq Z] (zs : List Z) :
    (runLengthEncode zs).IsChain (fun a b => a.1 ≠ b.1) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [runLengthEncode_def]
    cases h : runLengthEncode zs with
    | nil => simp
    | cons q rest =>
      rcases q with ⟨w, k⟩
      rw [h] at ih; dsimp
      split_ifs with heq
      · cases ih with
        | singleton => exact List.IsChain.singleton _
        | cons_cons hrel htail => exact List.IsChain.cons_cons hrel htail
      · exact List.IsChain.cons_cons heq ih

/-- The first run of a nonempty list starts with the head element of the list. -/
theorem head_fst_runLengthEncode {Z : Type*} [DecidableEq Z] (z : Z) (zs : List Z) :
    ((runLengthEncode (z :: zs)).head
      (fun h => List.cons_ne_nil z zs (runLengthEncode_eq_nil_iff.1 h))).1 = z := by
  cases h : runLengthEncode zs with
  | nil => simp [runLengthEncode_def, h]
  | cons q rest =>
    rcases q with ⟨w, k⟩
    by_cases heq : z = w <;> simp [runLengthEncode_def, h, heq]

/-- Sum of run lengths equals the length of the input list. -/
theorem sum_snd_runLengthEncode {Z : Type*} [DecidableEq Z] (zs : List Z) :
    ((runLengthEncode zs).map Prod.snd).sum = zs.length := by
  have hflat := congrArg List.length (runLengthEncode_flatten zs)
  simpa [List.length_flatten, Function.comp_def] using hflat

private theorem length_le_sum_snd {Z : Type*} :
    ∀ (r : List (Z × ℕ)), (∀ p ∈ r, 0 < p.2) → r.length ≤ (r.map Prod.snd).sum
  | [], _ => Nat.le_refl 0
  | p :: r', h => by
    have hp : 1 ≤ p.2 := h p List.mem_cons_self
    have ih := length_le_sum_snd r' (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Run-length compression does not increase list length. -/
theorem length_runLengthEncode_le {Z : Type*} [DecidableEq Z] (zs : List Z) :
    (runLengthEncode zs).length ≤ zs.length := by
  rw [← sum_snd_runLengthEncode zs]
  exact length_le_sum_snd (runLengthEncode zs) (fun p hp => pos_of_mem_runLengthEncode hp)

/-- Run-length encoding of `k > 0` copies of `z` is the single run `[(z, k)]`. -/
theorem runLengthEncode_replicate {Z : Type*} [DecidableEq Z] (z : Z) {k : ℕ} (hk : 0 < k) :
    runLengthEncode (List.replicate k z) = [(z, k)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, runLengthEncode_def, ih (Nat.succ_pos m)]; simp

/-- When the last element of `l₁` differs from the first element of `l₂`, run-length encoding
distributes over list concatenation. -/
theorem runLengthEncode_append {Z : Type*} [DecidableEq Z] {l₁ l₂ : List Z}
    (h : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, x ≠ y) :
    runLengthEncode (l₁ ++ l₂) = runLengthEncode l₁ ++ runLengthEncode l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₁ with
    | nil =>
      rw [List.singleton_append, runLengthEncode_def, runLengthEncode_singleton]
      cases l₂ with
      | nil => simp
      | cons b l₂' =>
        have hab : a ≠ b := h a (by simp) b (by simp)
        cases henc : runLengthEncode (b :: l₂') with
        | nil => exact absurd (runLengthEncode_eq_nil_iff.1 henc) (List.cons_ne_nil _ _)
        | cons q rest =>
          have hhead : q.1 = b := by
            have hh := head_fst_runLengthEncode b l₂'; simpa [henc] using hh
          simp [hhead ▸ hab]
    | cons a' t =>
      have ih' := ih (fun x hx y hy => h x (by simpa using hx) y hy)
      rw [List.cons_append, runLengthEncode_def, ih']
      cases h1 : runLengthEncode (a' :: t) with
      | nil => exact absurd (runLengthEncode_eq_nil_iff.1 h1) (List.cons_ne_nil _ _)
      | cons q rest =>
        rcases q with ⟨w, k⟩
        rw [List.cons_append, runLengthEncode_def a (a' :: t), h1]; dsimp
        split_ifs <;> simp

private theorem getLast?_replicate_succ {α : Type*} (a : α) :
    ∀ n : ℕ, (List.replicate (n + 1) a).getLast? = some a
  | 0 => rfl
  | n + 1 => by simpa [List.replicate_succ] using getLast?_replicate_succ a n

private theorem flatten_replicate_getLast? {Z : Type*} {r : List (Z × ℕ)}
    (hr : ∀ p ∈ r, 0 < p.2) (hne : r ≠ []) :
    ((r.map fun p => List.replicate p.2 p.1).flatten).getLast? = some (r.getLast hne).1 := by
  induction r with
  | nil => exact absurd rfl hne
  | cons p r' ih =>
    cases r' with
    | nil =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hr p List.mem_cons_self))
      simp [hm, getLast?_replicate_succ]
    | cons q r'' =>
      have ih' := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil _ _)
      have hflat : ((q :: r'').map fun p => List.replicate p.2 p.1).flatten ≠ [] := by
        intro h0; rw [h0] at ih'; simp at ih'
      rw [List.map_cons, List.flatten_cons, List.getLast?_append_of_ne_nil _ hflat]
      simpa using ih'

private theorem flatten_replicate_head? {Z : Type*} {r : List (Z × ℕ)}
    (hr : ∀ p ∈ r, 0 < p.2) (hne : r ≠ []) :
    ((r.map fun p => List.replicate p.2 p.1).flatten).head? = some (r.head hne).1 := by
  cases r with
  | nil => exact absurd rfl hne
  | cons p r' =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hr p List.mem_cons_self))
    simp [hm, List.replicate_succ]

/-- Exact characterization of membership `(ζ, τ) ∈ runLengthEncode zs` as a maximal contiguous
block of `τ > 0` occurrences of `ζ` in `zs`. -/
theorem mem_runLengthEncode_iff {Z : Type*} [DecidableEq Z] {zs : List Z} {ζ : Z} {τ : ℕ} :
    (ζ, τ) ∈ runLengthEncode zs ↔
      0 < τ ∧ ∃ l₁ l₂, zs = l₁ ++ List.replicate τ ζ ++ l₂ ∧
        (∀ x ∈ l₁.getLast?, x ≠ ζ) ∧ (∀ y ∈ l₂.head?, ζ ≠ y) := by
  constructor
  · intro hmem
    refine ⟨pos_of_mem_runLengthEncode hmem, ?_⟩
    rcases List.mem_iff_append.1 hmem with ⟨r₁, r₂, hr⟩
    refine ⟨(r₁.map fun p => List.replicate p.2 p.1).flatten,
      (r₂.map fun p => List.replicate p.2 p.1).flatten, ?_, ?_, ?_⟩
    · have hflat := runLengthEncode_flatten zs; rw [hr] at hflat
      simpa [List.map_append, List.flatten_append, List.append_assoc] using hflat.symm
    · intro x hx
      cases r₁ with
      | nil => simp at hx
      | cons a r₁' =>
        have hpos : ∀ p ∈ a :: r₁', 0 < p.2 :=
          fun p hp => pos_of_mem_runLengthEncode (hr ▸ List.mem_append_left _ hp)
        rw [flatten_replicate_getLast? hpos (List.cons_ne_nil _ _)] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx; subst hx
        have hch := chain_ne_runLengthEncode zs; rw [hr] at hch
        exact List.IsChain.rel_getLast_head_of_append hch (List.cons_ne_nil _ _)
          (List.cons_ne_nil _ _)
    · intro y hy
      cases r₂ with
      | nil => simp at hy
      | cons b r₂' =>
        have hpos : ∀ p ∈ b :: r₂', 0 < p.2 := fun p hp =>
          pos_of_mem_runLengthEncode (hr ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
        rw [flatten_replicate_head? hpos (List.cons_ne_nil _ _)] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy; subst hy
        have hch := chain_ne_runLengthEncode zs; rw [hr] at hch
        cases hch.right_of_append with
        | cons_cons hrel _ => exact hrel
  · rintro ⟨hτ, l₁, l₂, rfl, hl₁, hl₂⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hτ)
    rw [List.append_assoc, runLengthEncode_append, runLengthEncode_append,
      runLengthEncode_replicate ζ (Nat.succ_pos m)]
    · simp
    · intro x hx y hy; rw [getLast?_replicate_succ] at hx; cases hx; exact hl₂ y hy
    · intro x hx y hy
      rw [List.replicate_succ, List.cons_append, List.head?_cons] at hy
      cases hy; exact hl₁ x hx

/-- A zone identifier appears as the first component of a run iff it appears in the original
list. -/
@[simp]
theorem mem_map_fst_runLengthEncode_iff {Z : Type*} [DecidableEq Z] {zs : List Z} {ζ : Z} :
    ζ ∈ (runLengthEncode zs).map Prod.fst ↔ ζ ∈ zs := by
  constructor
  · intro h
    rcases List.mem_map.1 h with ⟨⟨w, τ⟩, hmem, rfl⟩
    have hpos := pos_of_mem_runLengthEncode hmem
    have hflat := runLengthEncode_flatten zs
    rw [← hflat, List.mem_flatten]
    exact ⟨List.replicate τ w, List.mem_map.2 ⟨(w, τ), hmem, rfl⟩,
      List.mem_replicate.2 ⟨Nat.ne_of_gt hpos, rfl⟩⟩
  · intro h
    have hflat := runLengthEncode_flatten zs; rw [← hflat, List.mem_flatten] at h
    rcases h with ⟨l, hl, hzl⟩
    rcases List.mem_map.1 hl with ⟨⟨w, τ⟩, hmem, rfl⟩
    rcases List.mem_replicate.1 hzl with ⟨_, hzw⟩
    exact List.mem_map.2 ⟨(w, τ), hmem, hzw.symm⟩

/-- Run-length encoding of an adjacently-distinct list produces singleton runs of length `1`. -/
theorem runLengthEncode_of_isChain_ne {Z : Type*} [DecidableEq Z] {zs : List Z}
    (h : zs.IsChain (· ≠ ·)) : runLengthEncode zs = zs.map (·, 1) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    cases zs with
    | nil => rfl
    | cons w rest =>
      cases h with
      | cons_cons hzw htail => rw [runLengthEncode_def, ih htail]; simp [hzw]

/-- Run-length encoding of a duplicate-free list produces singleton runs of length `1`. -/
theorem runLengthEncode_of_nodup {Z : Type*} [DecidableEq Z] {zs : List Z} (h : zs.Nodup) :
    runLengthEncode zs = zs.map (·, 1) :=
  runLengthEncode_of_isChain_ne h.isChain

end RunLengthEncoding

section DuplicateZoneReduction

/-- Predicate deciding whether the run at index `i` is the canonical winner for its zone:
no other index `j` has the same zone with either a strictly larger run length or equal run length
at a strictly earlier index `j < i`. -/
def isMaxRun {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) (i : Fin runs.length) : Bool :=
  (List.finRange runs.length).all fun j =>
    let (ζi, τi) := runs[i]
    let (ζj, τj) := runs[j]
    decide (ζj ≠ ζi ∨ τj < τi ∨ (τj = τi ∧ i.1 ≤ j.1))

/-- Canonical winner selection keeping each run `(ζ, τ)` at index `i` iff no other index `j` has
the same zone `ζ` with `τ_j > τ` or `(τ_j = τ ∧ j < i)`. -/
def maxRunKeep {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) : List Z :=
  ((List.finRange runs.length).filter (isMaxRun runs)).map fun i => (runs[i]).1

private def maxRunKeepRec {Z : Type*} [DecidableEq Z] :
    List (Z × ℕ) → List (Z × ℕ) → List Z
  | _, [] => []
  | prev, (z, τ) :: rest =>
    if decide ((∀ p ∈ prev, p.1 = z → p.2 < τ) ∧ (∀ p ∈ rest, p.1 = z → p.2 ≤ τ)) then
      z :: maxRunKeepRec (prev ++ [(z, τ)]) rest
    else
      maxRunKeepRec (prev ++ [(z, τ)]) rest

private theorem isMaxRun_congr {Z : Type*} [DecidableEq Z] {r₁ r₂ : List (Z × ℕ)}
    (hr : r₁ = r₂) (i₁ : Fin r₁.length) (i₂ : Fin r₂.length) (hi : i₁.1 = i₂.1) :
    isMaxRun r₁ i₁ = isMaxRun r₂ i₂ := by
  subst hr; congr 1; exact Fin.ext hi

private theorem isMaxRun_append_cons_eq {Z : Type*} [DecidableEq Z]
    (prev rest : List (Z × ℕ)) (z : Z) (τ : ℕ) :
    isMaxRun (prev ++ (z, τ) :: rest) ⟨prev.length, by simp⟩ =
      decide ((∀ p ∈ prev, p.1 = z → p.2 < τ) ∧ (∀ p ∈ rest, p.1 = z → p.2 ≤ τ)) := by
  apply Bool.eq_iff_iff.2
  simp only [isMaxRun, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  have hget : (prev ++ (z, τ) :: rest)[(⟨prev.length, by simp⟩ :
      Fin (prev ++ (z, τ) :: rest).length)] = (z, τ) := by simp
  simp only [hget]
  constructor
  · intro h
    refine ⟨fun p hp hpz => ?_, fun p hp hpz => ?_⟩
    · rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
      have hj := h ⟨k, by simp; omega⟩
      have hjk : (prev ++ (z, τ) :: rest)[(⟨k, by simp; omega⟩ :
          Fin (prev ++ (z, τ) :: rest).length)] = prev[k] := by
        simp [List.getElem_append_left hk]
      rw [hjk] at hj
      rcases hj with hne | hlt | ⟨_, hle⟩
      · exact absurd hpz hne
      · exact hlt
      · dsimp only at hle; omega
    · rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
      have hj := h ⟨prev.length + 1 + k, by simp; omega⟩
      have hjk : (prev ++ (z, τ) :: rest)[(⟨prev.length + 1 + k, by simp; omega⟩ :
          Fin (prev ++ (z, τ) :: rest).length)] = rest[k] := by
        change (prev ++ (z, τ) :: rest)[prev.length + 1 + k]'(by simp; omega) = rest[k]
        rw [List.getElem_append_right (by omega)]
        have : prev.length + 1 + k - prev.length = k + 1 := by omega
        simp [this]
      rw [hjk] at hj
      rcases hj with hne | hlt | ⟨heq, _⟩
      · exact absurd hpz hne
      · exact Nat.le_of_lt hlt
      · exact Nat.le_of_eq heq
  · rintro ⟨hprev, hrest⟩ j; dsimp
    by_cases hlt : j.1 < prev.length
    · have hj : (prev ++ (z, τ) :: rest)[j.1]'j.2 = prev[j.1] := List.getElem_append_left hlt
      rw [hj]
      by_cases heq : prev[j.1].1 = z
      · exact Or.inr (Or.inl (hprev _ (List.getElem_mem hlt) heq))
      · exact Or.inl heq
    · by_cases heq_idx : j.1 = prev.length
      · have hj : (prev ++ (z, τ) :: rest)[j.1]'j.2 = (z, τ) := by simp [heq_idx]
        rw [hj]; exact Or.inr (Or.inr ⟨rfl, le_of_eq heq_idx.symm⟩)
      · have hgt : prev.length < j.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq_idx)
        have hlen : j.1 - prev.length - 1 < rest.length := by
          have := j.2; simp at this; omega
        have hj : (prev ++ (z, τ) :: rest)[j.1]'j.2 = rest[j.1 - prev.length - 1] := by
          rw [List.getElem_append_right (Nat.le_of_lt hgt)]
          obtain ⟨m, hm⟩ : ∃ m, j.1 - prev.length = m + 1 := ⟨j.1 - prev.length - 1, by omega⟩
          simp [hm]
        rw [hj]
        by_cases heq : rest[j.1 - prev.length - 1].1 = z
        · rcases Nat.lt_or_eq_of_le (hrest _ (List.getElem_mem hlen) heq) with hlt' | heq'
          · exact Or.inr (Or.inl hlt')
          · exact Or.inr (Or.inr ⟨heq', Nat.le_of_lt hgt⟩)
        · exact Or.inl heq

private theorem maxRunKeepRec_eq_filter_finRange {Z : Type*} [DecidableEq Z]
    (prev rest : List (Z × ℕ)) :
    maxRunKeepRec prev rest =
      ((List.finRange rest.length).filter (fun k =>
        isMaxRun (prev ++ rest) ⟨prev.length + k.1, by rw [List.length_append]; omega⟩)).map
        fun k => (rest[k]).1 := by
  induction rest generalizing prev with
  | nil => simp [maxRunKeepRec]
  | cons p rest ih =>
    rcases p with ⟨z, τ⟩
    have hfr : List.finRange ((z, τ) :: rest).length =
        0 :: (List.finRange rest.length).map Fin.succ := List.finRange_succ
    rw [maxRunKeepRec, hfr, List.filter_cons]
    have hcond := isMaxRun_append_cons_eq prev rest z τ
    dsimp only [Fin.val_zero, Nat.add_zero] at hcond ⊢
    rw [← hcond]
    have ih' := ih (prev ++ [(z, τ)])
    by_cases hb : isMaxRun (prev ++ (z, τ) :: rest) ⟨prev.length, by simp⟩ = true
    · simp only [hb, ↓reduceIte, List.map_cons, List.filter_map, List.map_map]
      congr 1; rw [ih']; congr 1; apply List.filter_congr
      intro k _; exact isMaxRun_congr (by simp) _ _ (by simp; omega)
    · have hbf : isMaxRun (prev ++ (z, τ) :: rest) ⟨prev.length, by simp⟩ = false :=
        Bool.eq_false_iff.2 hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
      rw [ih']; congr 1; apply List.filter_congr
      intro k _; exact isMaxRun_congr (by simp) _ _ (by simp; omega)

private theorem maxRunKeep_eq_maxRunKeepRec {Z : Type*} [DecidableEq Z]
    (runs : List (Z × ℕ)) : maxRunKeep runs = maxRunKeepRec [] runs := by
  rw [maxRunKeepRec_eq_filter_finRange [] runs]; simp [maxRunKeep]

private theorem maxRunKeepRec_prev_erase_of_dominated {Z : Type*} [DecidableEq Z]
    (prev₁ prev₂ b : List (Z × ℕ)) (z : Z) (τ' : ℕ)
    (hdom : (∃ p ∈ prev₁ ++ prev₂, p.1 = z ∧ τ' ≤ p.2) ∨ (∃ p ∈ b, p.1 = z ∧ τ' < p.2)) :
    maxRunKeepRec (prev₁ ++ (z, τ') :: prev₂) b = maxRunKeepRec (prev₁ ++ prev₂) b := by
  induction b generalizing prev₂ with
  | nil => rfl
  | cons q b' ih =>
    rcases q with ⟨w, σ⟩; simp only [maxRunKeepRec]
    have hcond :
        decide ((∀ p ∈ prev₁ ++ (z, τ') :: prev₂, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ b', p.1 = w → p.2 ≤ σ)) =
        decide ((∀ p ∈ prev₁ ++ prev₂, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ b', p.1 = w → p.2 ≤ σ)) := by
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; constructor
      · rintro ⟨hp, hb⟩
        refine ⟨fun p hp' => hp p ?_, hb⟩
        simp only [List.mem_append, List.mem_cons] at hp' ⊢
        rcases hp' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro ⟨hp, hb⟩; refine ⟨fun p hp' => ?_, hb⟩
        simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with hp1 | rfl | hp2
        · exact hp p (List.mem_append_left _ hp1)
        · intro hwz; subst hwz
          by_cases hlt : τ' < σ
          · exact hlt
          · exfalso
            rcases hdom with ⟨q, hq, hqz, hqle⟩ | ⟨q, hq, hqz, hqlt⟩
            · exact absurd (hp q hq hqz) (by omega)
            · rcases List.mem_cons.1 hq with rfl | hqb'
              · omega
              · exact absurd (hb q hqb' hqz) (by omega)
        · exact hp p (List.mem_append_right _ hp2)
    have hdom' :
        (∃ p ∈ prev₁ ++ (prev₂ ++ [(w, σ)]), p.1 = z ∧ τ' ≤ p.2) ∨
        (∃ p ∈ b', p.1 = z ∧ τ' < p.2) := by
      rcases hdom with ⟨p, hp, hpz, hple⟩ | ⟨p, hp, hpz, hplt⟩
      · refine Or.inl ⟨p, ?_, hpz, hple⟩
        simp only [List.mem_append] at hp ⊢
        rcases hp with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · rcases List.mem_cons.1 hp with rfl | hpb'
        · exact Or.inl ⟨(w, σ), by simp, hpz, Nat.le_of_lt hplt⟩
        · exact Or.inr ⟨p, hpb', hpz, hplt⟩
    have ih' := ih (prev₂ ++ [(w, σ)]) hdom'
    simp only [List.append_assoc, List.cons_append] at ih' ⊢
    rw [hcond]; split_ifs <;> simp [ih']

private theorem maxRunKeepRec_erase_of_dominated {Z : Type*} [DecidableEq Z]
    (prev a b : List (Z × ℕ)) (z : Z) (τ' : ℕ)
    (hdom : (∃ p ∈ prev ++ a, p.1 = z ∧ τ' ≤ p.2) ∨ (∃ p ∈ b, p.1 = z ∧ τ' < p.2)) :
    maxRunKeepRec prev (a ++ (z, τ') :: b) = maxRunKeepRec prev (a ++ b) := by
  induction a generalizing prev with
  | nil =>
    simp only [List.nil_append]; simp only [List.append_nil] at hdom; rw [maxRunKeepRec]
    have hfalse : decide ((∀ p ∈ prev, p.1 = z → p.2 < τ') ∧
        (∀ p ∈ b, p.1 = z → p.2 ≤ τ')) = false := by
      apply Bool.eq_false_iff.2; intro h
      rw [decide_eq_true_eq] at h
      rcases hdom with ⟨p, hp, hpz, hple⟩ | ⟨p, hp, hpz, hplt⟩
      · exact absurd (h.1 p hp hpz) (by omega)
      · exact absurd (h.2 p hp hpz) (by omega)
    rw [hfalse]
    have hdom0 : (∃ p ∈ prev ++ [], p.1 = z ∧ τ' ≤ p.2) ∨ (∃ p ∈ b, p.1 = z ∧ τ' < p.2) := by
      simpa using hdom
    simpa using maxRunKeepRec_prev_erase_of_dominated prev [] b z τ' hdom0
  | cons q a' ih =>
    rcases q with ⟨w, σ⟩; simp only [List.cons_append, maxRunKeepRec]
    have hcond :
        decide ((∀ p ∈ prev, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ a' ++ (z, τ') :: b, p.1 = w → p.2 ≤ σ)) =
        decide ((∀ p ∈ prev, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ a' ++ b, p.1 = w → p.2 ≤ σ)) := by
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; constructor
      · rintro ⟨hp, hrest⟩
        refine ⟨hp, fun p hp' => hrest p ?_⟩
        simp only [List.mem_append, List.mem_cons] at hp' ⊢
        rcases hp' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro ⟨hp, hrest⟩; refine ⟨hp, fun p hp' => ?_⟩
        simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with ha | rfl | hb
        · exact hrest p (List.mem_append_left _ ha)
        · intro hwz; subst hwz
          by_cases hle : τ' ≤ σ
          · exact hle
          · exfalso
            rcases hdom with ⟨q, hq, hqz, hqle⟩ | ⟨q, hq, hqz, hqlt⟩
            · simp only [List.mem_append, List.mem_cons] at hq
              rcases hq with hqp | rfl | hqa
              · exact absurd (hp q hqp hqz) (by omega)
              · omega
              · exact absurd (hrest q (List.mem_append_left _ hqa) hqz) (by omega)
            · exact absurd (hrest q (List.mem_append_right _ hq) hqz) (by omega)
        · exact hrest p (List.mem_append_right _ hb)
    have hdom' :
        (∃ p ∈ prev ++ [(w, σ)] ++ a', p.1 = z ∧ τ' ≤ p.2) ∨
        (∃ p ∈ b, p.1 = z ∧ τ' < p.2) := by
      rcases hdom with ⟨p, hp, hpz, hple⟩ | ⟨p, hp, hpz, hplt⟩
      · refine Or.inl ⟨p, ?_, hpz, hple⟩
        simp only [List.mem_append, List.mem_cons] at hp ⊢
        rcases hp with h1 | rfl | h2 <;> simp_all
      · exact Or.inr ⟨p, hp, hpz, hplt⟩
    have ih' := ih (prev ++ [(w, σ)]) hdom'
    rw [hcond]; split_ifs <;> simp [ih']

private theorem maxRunKeepRec_cons_of_notMem {Z : Type*} [DecidableEq Z]
    (prev : List (Z × ℕ)) {l : List (Z × ℕ)} (z : Z) (τ : ℕ) (hz : z ∉ l.map Prod.fst) :
    maxRunKeepRec ((z, τ) :: prev) l = maxRunKeepRec prev l := by
  induction l generalizing prev with
  | nil => rfl
  | cons q l' ih =>
    rcases q with ⟨w, σ⟩
    have hne : z ≠ w := fun heq => hz (by simp [heq])
    have hz' : z ∉ l'.map Prod.fst := fun hm => hz (by simp [hm])
    simp only [maxRunKeepRec]
    have hcond :
        decide ((∀ p ∈ (z, τ) :: prev, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ l', p.1 = w → p.2 ≤ σ)) =
        decide ((∀ p ∈ prev, p.1 = w → p.2 < σ) ∧
          (∀ p ∈ l', p.1 = w → p.2 ≤ σ)) := by
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨_, hp⟩, hl⟩ => ⟨hp, hl⟩,
        fun ⟨hp, hl⟩ => ⟨⟨fun heq => absurd heq hne, hp⟩, hl⟩⟩
    have hprev := ih (prev ++ [(w, σ)]) hz'
    rw [hcond]; split_ifs <;> simp [hprev]

private theorem maxRunKeepRec_of_nodup {Z : Type*} [DecidableEq Z]
    (prev rest : List (Z × ℕ)) (h : ((prev ++ rest).map Prod.fst).Nodup) :
    maxRunKeepRec prev rest = rest.map Prod.fst := by
  induction rest generalizing prev with
  | nil => rfl
  | cons q rest' ih =>
    rcases q with ⟨z, τ⟩
    rw [maxRunKeepRec]
    have hnodup : z ∉ (prev ++ rest').map Prod.fst := by
      rw [List.map_append, List.nodup_append] at h
      rcases h with ⟨_, hr, hdisj⟩
      simp only [List.map_cons, List.nodup_cons] at hr
      intro hm; rw [List.map_append, List.mem_append] at hm
      rcases hm with hmp | hmr
      · exact hdisj z hmp z List.mem_cons_self rfl
      · exact hr.1 hmr
    have hcond :
        decide ((∀ p ∈ prev, p.1 = z → p.2 < τ) ∧
          (∀ p ∈ rest', p.1 = z → p.2 ≤ τ)) = true :=
      decide_eq_true ⟨fun p hp heq => absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst)
          (List.mem_append_left _ hp)) hnodup,
        fun p hp heq => absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst)
          (List.mem_append_right _ hp)) hnodup⟩
    rw [hcond]
    simp [ih (prev ++ [(z, τ)]) (by simpa using h)]

/-- Canonical winner selection on a duplicate-free list of runs simply extracts the zones. -/
theorem maxRunKeep_of_nodup {Z : Type*} [DecidableEq Z] {runs : List (Z × ℕ)}
    (h : (runs.map Prod.fst).Nodup) : maxRunKeep runs = runs.map Prod.fst := by
  rw [maxRunKeep_eq_maxRunKeepRec]; exact maxRunKeepRec_of_nodup [] runs h

/-- Drops the first run in `runs` whose zone equals `z`. -/
def eraseFirstZone {Z : Type*} [DecidableEq Z] (z : Z) : List (Z × ℕ) → List (Z × ℕ)
  | [] => []
  | p :: rest => if p.1 = z then rest else p :: eraseFirstZone z rest

private theorem eraseFirstZone_split {Z : Type*} [DecidableEq Z] (z : Z) (runs : List (Z × ℕ))
    (τ' : ℕ) (hfind : runs.find? (fun p => p.1 == z) = some (z, τ')) :
    ∃ a b, runs = a ++ (z, τ') :: b ∧ eraseFirstZone z runs = a ++ b := by
  induction runs with
  | nil => simp at hfind
  | cons p rest ih =>
    rw [List.find?_cons] at hfind
    by_cases hp : p.1 = z
    · rw [beq_iff_eq.2 hp] at hfind; simp only [Option.some.injEq] at hfind; subst hfind
      exact ⟨[], rest, rfl, by simp [eraseFirstZone]⟩
    · rw [beq_false_of_ne hp] at hfind
      obtain ⟨a, b, hsplit, herase⟩ := ih hfind
      exact ⟨p :: a, b, by simp [hsplit], by simp [eraseFirstZone, hp, herase]⟩

private theorem find?_fst_eq {Z : Type*} [DecidableEq Z] {runs : List (Z × ℕ)} {z : Z}
    {q : Z × ℕ} (h : runs.find? (fun p => p.1 == z) = some q) : q.1 = z := by
  simpa using List.find?_some h

private theorem length_eraseFirstZone_lt {Z : Type*} [DecidableEq Z] {z : Z}
    {runs : List (Z × ℕ)} (h : ∃ p ∈ runs, p.1 = z) :
    (eraseFirstZone z runs).length < runs.length := by
  induction runs with
  | nil => simp at h
  | cons p rest ih =>
    rw [eraseFirstZone]; split_ifs with hp
    · exact Nat.lt_succ_self _
    · rcases h with ⟨q, hq, hqz⟩
      rcases List.mem_cons.1 hq with rfl | hq'
      · exact absurd hqz hp
      · exact Nat.succ_lt_succ (ih ⟨q, hq', hqz⟩)

private theorem mem_fst_eraseFirstZone_of_ne {Z : Type*} [DecidableEq Z] {z w : Z}
    {runs : List (Z × ℕ)} (hne : w ≠ z) :
    w ∈ (eraseFirstZone z runs).map Prod.fst ↔ w ∈ runs.map Prod.fst := by
  induction runs with
  | nil => simp [eraseFirstZone]
  | cons p rest ih =>
    rw [eraseFirstZone]; split_ifs with hp
    · exact ⟨fun h => List.mem_cons_of_mem _ h,
        fun h => by rcases List.mem_cons.1 h with rfl | h'; exacts [absurd hp hne, h']⟩
    · simp [ih, List.mem_cons]

/-- Performs one step of duplicate-zone elimination: scans left to right for the first zone
appearing more than once and drops the dominated occurrence (keeping the strictly longer run,
or the earlier run on ties). Returns `none` when all zones occur at most once. -/
def dedupStep {Z : Type*} [DecidableEq Z] : List (Z × ℕ) → Option (List (Z × ℕ))
  | [] => none
  | (z, τ) :: rest =>
    match rest.find? (fun p => p.1 == z) with
    | none => (dedupStep rest).map ((z, τ) :: ·)
    | some (_, τ') =>
      if τ < τ' then some rest
      else some ((z, τ) :: eraseFirstZone z rest)

private theorem dedupStep_ind {Z : Type*} [DecidableEq Z]
    (P : List (Z × ℕ) → List (Z × ℕ) → Prop)
    (hnone : ∀ z τ rest r', dedupStep rest = some r' → P rest r' →
      rest.find? (fun q => q.1 == z) = none → P ((z, τ) :: rest) ((z, τ) :: r'))
    (hlt : ∀ z τ rest τ', rest.find? (fun q => q.1 == z) = some (z, τ') → τ < τ' →
      P ((z, τ) :: rest) rest)
    (hge : ∀ z τ rest τ', rest.find? (fun q => q.1 == z) = some (z, τ') → ¬ τ < τ' →
      P ((z, τ) :: rest) ((z, τ) :: eraseFirstZone z rest)) :
    ∀ {runs runs' : List (Z × ℕ)}, dedupStep runs = some runs' → P runs runs'
  | [], _, h => by simp [dedupStep] at h
  | (z, τ) :: rest, runs', h => by
    dsimp only [dedupStep] at h
    cases hf : rest.find? (fun q => q.1 == z) with
    | none =>
      rw [hf] at h; rcases Option.map_eq_some_iff.1 h with ⟨r', hr', rfl⟩
      exact hnone z τ rest r' hr' (dedupStep_ind P hnone hlt hge hr') hf
    | some q =>
      rcases q with ⟨u, τ'⟩
      rw [hf] at h; dsimp only at h
      have huz : u = z := find?_fst_eq hf
      rw [huz] at hf
      split_ifs at h with hlt_cond
      · cases h; exact hlt z τ rest τ' hf hlt_cond
      · cases h; exact hge z τ rest τ' hf hlt_cond

/-- Each elimination step strictly reduces the number of runs. -/
theorem dedupStep_length_lt {Z : Type*} [DecidableEq Z] {runs runs' : List (Z × ℕ)}
    (h : dedupStep runs = some runs') : runs'.length < runs.length := by
  refine dedupStep_ind (fun r r' => r'.length < r.length) ?_ ?_ ?_ h
  · intro z τ rest r' _ ih _; simpa using Nat.succ_lt_succ ih
  · intro z τ rest τ' _ _; exact Nat.lt_succ_self _
  · intro z τ rest τ' hf _
    exact Nat.succ_lt_succ (length_eraseFirstZone_lt ⟨(z, τ'), List.mem_of_find?_eq_some hf, rfl⟩)

/-- `dedupStep` returns `none` if and only if the run list has no duplicate zones. -/
theorem dedupStep_eq_none_iff {Z : Type*} [DecidableEq Z] {runs : List (Z × ℕ)} :
    dedupStep runs = none ↔ (runs.map Prod.fst).Nodup := by
  induction runs with
  | nil => simp [dedupStep]
  | cons p rest ih =>
    rcases p with ⟨z, τ⟩
    dsimp only [dedupStep]
    cases hf : rest.find? (fun q => q.1 == z) with
    | none =>
      have hz : z ∉ rest.map Prod.fst := by
        intro hm; rcases List.mem_map.1 hm with ⟨u, hu, rfl⟩
        simpa using List.find?_eq_none.1 hf u hu
      simp [ih, hz]
    | some q =>
      have hmem : z ∈ rest.map Prod.fst :=
        List.mem_map.2 ⟨q, List.mem_of_find?_eq_some hf, find?_fst_eq hf⟩
      dsimp only; split_ifs <;> simp [hmem]

/-- `dedupStep` preserves the set of zones appearing in the run list. -/
theorem mem_fst_dedupStep_iff {Z : Type*} [DecidableEq Z] {runs runs' : List (Z × ℕ)}
    (h : dedupStep runs = some runs') (w : Z) :
    w ∈ runs'.map Prod.fst ↔ w ∈ runs.map Prod.fst := by
  refine dedupStep_ind (fun r r' => w ∈ r'.map Prod.fst ↔ w ∈ r.map Prod.fst) ?_ ?_ ?_ h
  · intro z τ rest r' _ ih _; simp [ih]
  · intro z τ rest τ' hf _
    have hmem : z ∈ rest.map Prod.fst :=
      List.mem_map.2 ⟨(z, τ'), List.mem_of_find?_eq_some hf, rfl⟩
    simp only [List.map_cons, List.mem_cons]
    exact ⟨fun hw => Or.inr hw, fun hw => by rcases hw with rfl | hw'; exacts [hmem, hw']⟩
  · intro z τ rest τ' _ _
    simp only [List.map_cons, List.mem_cons]
    by_cases hw : w = z
    · subst hw; simp
    · simp [mem_fst_eraseFirstZone_of_ne hw]

/-- Each `dedupStep` preserves the canonical winner list `maxRunKeep`. -/
theorem maxRunKeep_dedupStep {Z : Type*} [DecidableEq Z] {runs runs' : List (Z × ℕ)}
    (h : dedupStep runs = some runs') : maxRunKeep runs' = maxRunKeep runs := by
  rw [maxRunKeep_eq_maxRunKeepRec, maxRunKeep_eq_maxRunKeepRec]
  refine dedupStep_ind (fun r r' => maxRunKeepRec [] r' = maxRunKeepRec [] r) ?_ ?_ ?_ h
  · intro z τ rest r' hr' ih hf
    have hz : z ∉ rest.map Prod.fst := by
      intro hm; rcases List.mem_map.1 hm with ⟨u, hu, rfl⟩
      simpa using List.find?_eq_none.1 hf u hu
    have hz' : z ∉ r'.map Prod.fst := by rwa [mem_fst_dedupStep_iff hr']
    rw [maxRunKeepRec, maxRunKeepRec]
    have ht1 : decide ((∀ p ∈ ([] : List (Z × ℕ)), p.1 = z → p.2 < τ) ∧
        (∀ p ∈ r', p.1 = z → p.2 ≤ τ)) = true :=
      decide_eq_true ⟨by simp, fun p hp heq =>
        absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp) hz'⟩
    have ht2 : decide ((∀ p ∈ ([] : List (Z × ℕ)), p.1 = z → p.2 < τ) ∧
        (∀ p ∈ rest, p.1 = z → p.2 ≤ τ)) = true :=
      decide_eq_true ⟨by simp, fun p hp heq =>
        absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hp) hz⟩
    rw [ht1, ht2]; dsimp only [List.nil_append]
    rw [maxRunKeepRec_cons_of_notMem [] z τ hz', maxRunKeepRec_cons_of_notMem [] z τ hz]
    exact congrArg (z :: ·) ih
  · intro z τ rest τ' hf hlt
    exact (maxRunKeepRec_erase_of_dominated [] [] rest z τ
      (Or.inr ⟨(z, τ'), List.mem_of_find?_eq_some hf, rfl, hlt⟩)).symm
  · intro z τ rest τ' hf hlt
    obtain ⟨a, b, hsplit, herase⟩ := eraseFirstZone_split z rest τ' hf
    rw [herase, hsplit]
    have hdom : (∃ p ∈ ([] : List (Z × ℕ)) ++ (z, τ) :: a, p.1 = z ∧ τ' ≤ p.2) ∨
        (∃ p ∈ b, p.1 = z ∧ τ' < p.2) :=
      Or.inl ⟨(z, τ), by simp, rfl, Nat.le_of_not_lt hlt⟩
    simpa using (maxRunKeepRec_erase_of_dominated [] ((z, τ) :: a) b z τ' hdom).symm

/-- Iterates `dedupStep` by well-founded recursion on `runs.length` until all zones are
distinct. -/
def dedupRuns {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) : List (Z × ℕ) :=
  if h : (dedupStep runs).isSome then
    dedupRuns ((dedupStep runs).get h)
  else runs
termination_by runs.length
decreasing_by exact dedupStep_length_lt (Option.some_get h).symm

private theorem dedupRuns_eq_self_of_none {Z : Type*} [DecidableEq Z] {runs : List (Z × ℕ)}
    (h : dedupStep runs = none) : dedupRuns runs = runs := by
  rw [dedupRuns, dite_eq_right (fun hs => absurd hs (by simp [h]))]

private theorem dedupRuns_eq_of_some {Z : Type*} [DecidableEq Z] {runs runs' : List (Z × ℕ)}
    (h : dedupStep runs = some runs') : dedupRuns runs = dedupRuns runs' := by
  have hs : (dedupStep runs).isSome = true := by simp [h]
  rw [dedupRuns, dite_eq_left hs]
  exact congrArg dedupRuns (Option.some.inj ((Option.some_get hs).trans h))

/-- `dedupRuns` leaves an already duplicate-free run list unchanged. -/
theorem dedupRuns_of_nodup {Z : Type*} [DecidableEq Z] {runs : List (Z × ℕ)}
    (h : (runs.map Prod.fst).Nodup) : dedupRuns runs = runs :=
  dedupRuns_eq_self_of_none (dedupStep_eq_none_iff.2 h)

/-- The output of `dedupRuns` has pairwise distinct zone identifiers. -/
theorem dedupRuns_nodup {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) :
    ((dedupRuns runs).map Prod.fst).Nodup := by
  cases h : dedupStep runs with
  | none =>
    rw [dedupRuns_eq_self_of_none h]
    exact dedupStep_eq_none_iff.1 h
  | some runs' =>
    have hlt := dedupStep_length_lt h
    rw [dedupRuns_eq_of_some h]
    exact dedupRuns_nodup runs'
termination_by runs.length
decreasing_by exact hlt

/-- `dedupRuns` preserves the set of occurring zone identifiers. -/
theorem mem_fst_dedupRuns_iff {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) (z : Z) :
    z ∈ (dedupRuns runs).map Prod.fst ↔ z ∈ runs.map Prod.fst := by
  cases h : dedupStep runs with
  | none => rw [dedupRuns_eq_self_of_none h]
  | some runs' =>
    have hlt := dedupStep_length_lt h
    rw [dedupRuns_eq_of_some h]
    exact (mem_fst_dedupRuns_iff runs' z).trans (mem_fst_dedupStep_iff h z)
termination_by runs.length
decreasing_by exact hlt

/-- `dedupRuns` does not increase the number of runs. -/
theorem dedupRuns_length_le {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) :
    (dedupRuns runs).length ≤ runs.length := by
  cases h : dedupStep runs with
  | none => rw [dedupRuns_eq_self_of_none h]
  | some runs' =>
    have hlt := dedupStep_length_lt h
    rw [dedupRuns_eq_of_some h]
    exact Nat.le_trans (dedupRuns_length_le runs') (Nat.le_of_lt hlt)
termination_by runs.length
decreasing_by exact hlt

/-- Exact equivalence between iterative duplicate-zone elimination (`dedupRuns`) and the
canonical winner characterization (`maxRunKeep`). -/
theorem dedupRuns_eq_maxRunKeep {Z : Type*} [DecidableEq Z] (runs : List (Z × ℕ)) :
    (dedupRuns runs).map Prod.fst = maxRunKeep runs := by
  cases h : dedupStep runs with
  | none =>
    rw [dedupRuns_eq_self_of_none h]
    exact (maxRunKeep_of_nodup (dedupStep_eq_none_iff.1 h)).symm
  | some runs' =>
    have hlt := dedupStep_length_lt h
    rw [dedupRuns_eq_of_some h]
    exact (dedupRuns_eq_maxRunKeep runs').trans (maxRunKeep_dedupStep h)
termination_by runs.length
decreasing_by exact hlt

/-- Converts a stop-level zone sequence into the reduced sequence of unique zones by run-length
compression followed by iterative duplicate-zone elimination. -/
def toZoneSeq {Z : Type*} [DecidableEq Z] (zs : List Z) : List Z :=
  (dedupRuns (runLengthEncode zs)).map Prod.fst

/-- Definitional unfolding of `toZoneSeq`. -/
theorem toZoneSeq_def {Z : Type*} [DecidableEq Z] (zs : List Z) :
    toZoneSeq zs = (dedupRuns (runLengthEncode zs)).map Prod.fst :=
  rfl

/-- `toZoneSeq` coincides with the canonical winner characterization `maxRunKeep` applied to
the run-length encoding. -/
theorem toZoneSeq_eq_maxRunKeep {Z : Type*} [DecidableEq Z] (zs : List Z) :
    toZoneSeq zs = maxRunKeep (runLengthEncode zs) :=
  dedupRuns_eq_maxRunKeep (runLengthEncode zs)

/-- Reduction of the empty zone sequence is empty. -/
@[simp]
theorem toZoneSeq_nil {Z : Type*} [DecidableEq Z] :
    toZoneSeq ([] : List Z) = [] := by
  rw [toZoneSeq_eq_maxRunKeep, runLengthEncode_nil, maxRunKeep]; rfl

/-- Reduction of a singleton zone sequence is itself. -/
@[simp]
theorem toZoneSeq_singleton {Z : Type*} [DecidableEq Z] (z : Z) :
    toZoneSeq [z] = [z] := by
  rw [toZoneSeq_eq_maxRunKeep, runLengthEncode_singleton, maxRunKeep_of_nodup] <;> simp

/-- The reduced zone sequence contains no duplicate zones. -/
theorem toZoneSeq_nodup {Z : Type*} [DecidableEq Z] (zs : List Z) :
    (toZoneSeq zs).Nodup :=
  dedupRuns_nodup (runLengthEncode zs)

/-- Membership in `toZoneSeq zs` is equivalent to membership in `zs`. -/
theorem mem_toZoneSeq_iff {Z : Type*} [DecidableEq Z] {zs : List Z} {z : Z} :
    z ∈ toZoneSeq zs ↔ z ∈ zs := by
  rw [toZoneSeq, mem_fst_dedupRuns_iff, mem_map_fst_runLengthEncode_iff]

/-- The reduced zone sequence is empty if and only if the input sequence is empty. -/
@[simp]
theorem toZoneSeq_eq_nil_iff {Z : Type*} [DecidableEq Z] {zs : List Z} :
    toZoneSeq zs = [] ↔ zs = [] := by
  constructor
  · intro h
    cases zs with
    | nil => rfl
    | cons z zs' =>
      have hz : z ∈ toZoneSeq (z :: zs') := mem_toZoneSeq_iff.2 List.mem_cons_self
      rw [h] at hz; simp at hz
  · intro h; subst h; exact toZoneSeq_nil

/-- `toZoneSeq` acts as the identity on any already duplicate-free zone sequence. -/
theorem toZoneSeq_of_nodup {Z : Type*} [DecidableEq Z] {zs : List Z} (h : zs.Nodup) :
    toZoneSeq zs = zs := by
  have henc := runLengthEncode_of_nodup h
  have hnodup : ((runLengthEncode zs).map Prod.fst).Nodup := by
    simpa [henc, Function.comp_def] using h
  rw [toZoneSeq, dedupRuns_of_nodup hnodup, henc]
  simp [Function.comp_def]

/-- `toZoneSeq` is idempotent. -/
theorem toZoneSeq_idem {Z : Type*} [DecidableEq Z] (zs : List Z) :
    toZoneSeq (toZoneSeq zs) = toZoneSeq zs :=
  toZoneSeq_of_nodup (toZoneSeq_nodup zs)

/-- The reduced zone sequence is no longer than the input sequence. -/
theorem toZoneSeq_length_le {Z : Type*} [DecidableEq Z] (zs : List Z) :
    (toZoneSeq zs).length ≤ zs.length := by
  rw [toZoneSeq, List.length_map]
  exact Nat.le_trans (dedupRuns_length_le _) (length_runLengthEncode_le zs)

/-- Worked verification of zone-sequence reduction on `(Z₁, Z₁, Z₁, Z₂, Z₃, Z₃)`. -/
theorem example1_toZoneSeq :
    toZoneSeq ([0, 0, 0, 1, 2, 2] : List (Fin 3)) = [0, 1, 2] := by
  rw [toZoneSeq_eq_maxRunKeep]; decide

/-- Worked verification of zone-sequence reduction on `(Z₃, Z₁, Z₁, Z₂, Z₃, Z₃)`, where
the longer second run of `Z₃` wins over the earlier length-`1` run. -/
theorem example2a_toZoneSeq :
    toZoneSeq ([2, 0, 0, 1, 2, 2] : List (Fin 3)) = [0, 1, 2] := by
  rw [toZoneSeq_eq_maxRunKeep]; decide

/-- Worked verification of zone-sequence reduction on `(Z₁, Z₃, Z₁, Z₂, Z₂, Z₁)`, where
breaking length-`1` ties twice keeps `Z₁` at its earliest occurrence. -/
theorem example2b_toZoneSeq :
    toZoneSeq ([0, 2, 0, 1, 1, 0] : List (Fin 3)) = [0, 2, 1] := by
  rw [toZoneSeq_eq_maxRunKeep]; decide

end DuplicateZoneReduction

section TransitionCountMatrix

/-- Prepends and appends the depot station `none` to a zone sequence `zs`, forming the closed
station-to-station tour `s → ζ₁ → ⋯ → ζₘ → s` in `Option Z`. -/
def augmentedZoneSeq {Z : Type*} (zs : List Z) : List (Option Z) :=
  none :: (zs.map some ++ [none])

/-- Definitional unfolding of `augmentedZoneSeq`. -/
theorem augmentedZoneSeq_def {Z : Type*} (zs : List Z) :
    augmentedZoneSeq zs = none :: (zs.map some ++ [none]) :=
  rfl

/-- The augmented sequence of an empty zone list is `[none, none]`. -/
@[simp]
theorem augmentedZoneSeq_nil {Z : Type*} :
    augmentedZoneSeq ([] : List Z) = [none, none] :=
  rfl

/-- An augmented zone sequence is always nonempty. -/
@[simp]
theorem augmentedZoneSeq_ne_nil {Z : Type*} (zs : List Z) :
    augmentedZoneSeq zs ≠ [] :=
  List.cons_ne_nil _ _

/-- Length of an augmented zone sequence is `zs.length + 2`. -/
@[simp]
theorem length_augmentedZoneSeq {Z : Type*} (zs : List Z) :
    (augmentedZoneSeq zs).length = zs.length + 2 := by
  simp [augmentedZoneSeq]

/-- The first element of an augmented zone sequence is always the station `none`. -/
@[simp]
theorem head_augmentedZoneSeq {Z : Type*} (zs : List Z) :
    (augmentedZoneSeq zs).head (augmentedZoneSeq_ne_nil zs) = none :=
  rfl

/-- The last element of an augmented zone sequence is always the station `none`. -/
@[simp]
theorem getLast_augmentedZoneSeq {Z : Type*} (zs : List Z) :
    (augmentedZoneSeq zs).getLast (augmentedZoneSeq_ne_nil zs) = none := by
  simp [augmentedZoneSeq]

/-- Membership in `augmentedZoneSeq zs`. -/
@[simp]
theorem mem_augmentedZoneSeq_iff {Z : Type*} {zs : List Z} {x : Option Z} :
    x ∈ augmentedZoneSeq zs ↔ x = none ∨ ∃ z ∈ zs, x = some z := by
  simp only [augmentedZoneSeq, List.mem_cons, List.mem_append, List.mem_map]
  grind

/-- For a nonempty duplicate-free zone sequence, adjacent entries in `augmentedZoneSeq zs` are
always distinct. -/
theorem isChain_ne_augmentedZoneSeq {Z : Type*} {zs : List Z} (hne : zs ≠ [])
    (hnodup : zs.Nodup) : (augmentedZoneSeq zs).IsChain (· ≠ ·) := by
  cases zs with
  | nil => exact absurd rfl hne
  | cons z zs' =>
    have hmap : ((z :: zs').map some).IsChain (· ≠ ·) :=
      List.isChain_map_of_isChain some (fun _ _ h => by simpa using h) hnodup.isChain
    have happ : ((z :: zs').map some ++ [none]).IsChain (· ≠ ·) := by
      refine List.IsChain.append hmap (List.IsChain.singleton none) ?_
      intro x hx y hy
      simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
      subst hy
      rcases List.mem_map.1 (List.mem_of_mem_getLast? hx) with ⟨w, _, rfl⟩
      exact Option.some_ne_none w
    exact List.IsChain.cons_of_ne_nil (by simp) happ (by simp)

/-- Number of adjacent transitions `i → j` in a sequence `l`. -/
def seqTransitions {α : Type*} [DecidableEq α] : List α → α → α → ℕ
  | [], _, _ => 0
  | [_], _, _ => 0
  | a :: b :: rest, i, j =>
    (if a = i ∧ b = j then 1 else 0) + seqTransitions (b :: rest) i j

/-- Transition count of an empty sequence is `0`. -/
@[simp]
theorem seqTransitions_nil {α : Type*} [DecidableEq α] (i j : α) :
    seqTransitions ([] : List α) i j = 0 :=
  rfl

/-- Transition count of a singleton sequence is `0`. -/
@[simp]
theorem seqTransitions_singleton {α : Type*} [DecidableEq α] (a i j : α) :
    seqTransitions [a] i j = 0 :=
  rfl

/-- Recursive unfolding of `seqTransitions` on a sequence of length at least `2`. -/
theorem seqTransitions_cons_cons {α : Type*} [DecidableEq α] (a b : α) (rest : List α)
    (i j : α) :
    seqTransitions (a :: b :: rest) i j =
      (if a = i ∧ b = j then 1 else 0) + seqTransitions (b :: rest) i j :=
  rfl

/-- `seqTransitions l i j` equals the multiplicity of `(i, j)` in `l.zip l.tail`. -/
theorem seqTransitions_eq_count_zip {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (i j : α), seqTransitions l i j = (l.zip l.tail).count (i, j)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, i, j => by
    rw [seqTransitions_cons_cons, seqTransitions_eq_count_zip (b :: rest) i j]
    dsimp [List.tail]; rw [List.count_cons, Nat.add_comm]
    simp only [beq_iff_eq, Prod.mk.injEq]

/-- Transition count vanishes if the source node does not occur in the sequence. -/
theorem seqTransitions_eq_zero_of_notMem_left {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {i j : α}, i ∉ l → seqTransitions l i j = 0
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | a :: b :: rest, i, j, hi => by
    rw [seqTransitions_cons_cons,
      seqTransitions_eq_zero_of_notMem_left (fun h => hi (List.mem_cons_of_mem _ h))]
    have ha : a ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    simp [ha]

/-- Transition count vanishes if the target node does not occur in the sequence. -/
theorem seqTransitions_eq_zero_of_notMem_right {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {i j : α}, j ∉ l → seqTransitions l i j = 0
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | a :: b :: rest, i, j, hj => by
    rw [seqTransitions_cons_cons,
      seqTransitions_eq_zero_of_notMem_right (fun h => hj (List.mem_cons_of_mem _ h))]
    have hb : b ≠ j := fun h => hj (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    simp [hb]

/-- Self-transitions vanish along any sequence whose consecutive elements are distinct. -/
theorem seqTransitions_self_eq_zero_of_isChain_ne {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.IsChain (· ≠ ·) → ∀ i : α, seqTransitions l i i = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hc, i => by
    cases hc with
    | cons_cons hab htail =>
      rw [seqTransitions_cons_cons, seqTransitions_self_eq_zero_of_isChain_ne htail i]
      have hnot : ¬ (a = i ∧ b = i) := fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)
      simp [hnot]

private theorem sum_finset_seqTransitions_row {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (l : List α), (∀ x ∈ l, x ∈ s) → ∀ v : α,
      ∑ j ∈ s, seqTransitions l v j = l.dropLast.count v
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hs, v => by
    have hb : b ∈ s := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := sum_finset_seqTransitions_row s (b :: rest)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) v
    simp only [seqTransitions_cons_cons, Finset.sum_add_distrib, ih, List.dropLast_cons_cons,
      List.count_cons, beq_iff_eq]
    have hrow : (∑ j ∈ s, if a = v ∧ b = j then 1 else 0) = if a = v then 1 else 0 := by
      by_cases hav : a = v <;> simp [hav, hb]
    rw [hrow, Nat.add_comm]

private theorem sum_finset_seqTransitions_col {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (l : List α), (∀ x ∈ l, x ∈ s) → ∀ v : α,
      ∑ i ∈ s, seqTransitions l i v = l.tail.count v
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hs, v => by
    have ha : a ∈ s := hs a List.mem_cons_self
    have ih := sum_finset_seqTransitions_col s (b :: rest)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) v
    simp only [seqTransitions_cons_cons, Finset.sum_add_distrib, ih, List.tail_cons,
      List.count_cons, beq_iff_eq]
    have hcol : (∑ i ∈ s, if a = i ∧ b = v then 1 else 0) = if b = v then 1 else 0 := by
      by_cases hbv : b = v <;> simp [hbv, ha]
    rw [hcol, Nat.add_comm]

private theorem count_dropLast_add_getLast {α : Type*} [DecidableEq α] :
    ∀ (a : α) (rest : List α) (v : α),
      (a :: rest).dropLast.count v +
        (if (a :: rest).getLast (List.cons_ne_nil a rest) = v then 1 else 0) =
      (a :: rest).count v
  | a, [], v => by
    simp only [List.dropLast_singleton, List.count_nil, Nat.zero_add, List.getLast_singleton,
      List.count_cons, beq_iff_eq]
    split_ifs <;> simp_all
  | a, b :: rest, v => by
    have ih := count_dropLast_add_getLast b rest v
    rw [List.dropLast_cons_cons, List.count_cons, List.count_cons, Nat.add_assoc,
      Nat.add_left_comm ((b :: rest).dropLast.count v), List.getLast_cons_cons, ih, Nat.add_comm]

private theorem count_tail_add_head {α : Type*} [DecidableEq α] (a : α) (rest : List α) (v : α) :
    (a :: rest).tail.count v + (if a = v then 1 else 0) = (a :: rest).count v := by
  simp only [List.tail_cons, List.count_cons, beq_iff_eq]

private theorem sum_finset_seqTransitions_out_eq_in_plus {α : Type*} [DecidableEq α]
    (s : Finset α) {a : α} {rest : List α} (hs : ∀ x ∈ a :: rest, x ∈ s) (v : α) :
    (∑ j ∈ s, seqTransitions (a :: rest) v j) +
        (if (a :: rest).getLast (List.cons_ne_nil a rest) = v then 1 else 0) =
      (∑ i ∈ s, seqTransitions (a :: rest) i v) + (if a = v then 1 else 0) := by
  rw [sum_finset_seqTransitions_row s (a :: rest) hs v,
    sum_finset_seqTransitions_col s (a :: rest) hs v,
    count_dropLast_add_getLast a rest v, count_tail_add_head a rest v]

/-- For a finite state space `α` and a nonempty sequence `l`, the total number of adjacent
transitions equals `l.length - 1`. -/
theorem sum_seqTransitions_eq {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ {l : List α}, l ≠ [] → ∑ i, ∑ j, seqTransitions l i j = l.length - 1
  | [], hl => absurd rfl hl
  | [_], _ => by simp
  | a :: b :: rest, _ => by
    have ih := sum_seqTransitions_eq (List.cons_ne_nil b rest)
    simp only [seqTransitions_cons_cons, Finset.sum_add_distrib, ih]
    have hrow : ∀ i : α, (∑ j : α, if a = i ∧ b = j then 1 else 0) = if a = i then 1 else 0 :=
      fun i => by by_cases hi : a = i <;> simp [hi]
    simp_rw [hrow]; simp; omega

/-- Flow conservation along any nonempty path over a finite state space: out-degree minus
in-degree at vertex `v` is accounted for by the start and end vertices. -/
theorem sum_seqTransitions_out_eq_in_plus {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (rest : List α) (v : α) :
    (∑ j, seqTransitions (a :: rest) v j) +
        (if (a :: rest).getLast (List.cons_ne_nil a rest) = v then 1 else 0) =
      (∑ i, seqTransitions (a :: rest) i v) + (if a = v then 1 else 0) :=
  sum_finset_seqTransitions_out_eq_in_plus Finset.univ (fun _ _ => Finset.mem_univ _) v

/-- Every station-augmented zone sequence satisfies exact Eulerian balance (out-degree equals
in-degree at every node). -/
theorem sum_seqTransitions_augmentedZoneSeq_out_eq_in {Z : Type*} [DecidableEq Z] [Fintype Z]
    (zs : List Z) (v : Option Z) :
    ∑ j, seqTransitions (augmentedZoneSeq zs) v j =
      ∑ i, seqTransitions (augmentedZoneSeq zs) i v := by
  have h := sum_seqTransitions_out_eq_in_plus none (zs.map some ++ [none]) v
  have hlast : (none :: (zs.map some ++ [none])).getLast (List.cons_ne_nil none _) = none := by
    simp
  rw [hlast] at h; exact Nat.add_right_cancel h

/-- The set of all station and zone nodes appearing in the reduced routes of a dataset, matching
`AllZones` in Algorithm 1. -/
def allZones {Z : Type*} [DecidableEq Z] (routes : List (List Z)) : Finset (Option Z) :=
  insert none (routes.flatMap fun r => (toZoneSeq r).map some).toFinset

/-- Definitional unfolding of `allZones`. -/
theorem allZones_def {Z : Type*} [DecidableEq Z] (routes : List (List Z)) :
    allZones routes = insert none (routes.flatMap fun r => (toZoneSeq r).map some).toFinset := rfl

/-- On an empty dataset of routes, `allZones` consists solely of the station `none`. -/
@[simp]
theorem allZones_nil {Z : Type*} [DecidableEq Z] : allZones ([] : List (List Z)) = {none} := rfl

/-- The station `none` always belongs to `allZones`. -/
@[simp]
theorem none_mem_allZones {Z : Type*} [DecidableEq Z] (routes : List (List Z)) :
    none ∈ allZones routes := Finset.mem_insert_self none _

/-- Membership in `allZones routes`: either the station `none`, or `some z` for a zone `z`
visited in at least one route. -/
theorem mem_allZones_iff {Z : Type*} [DecidableEq Z] {routes : List (List Z)} {x : Option Z} :
    x ∈ allZones routes ↔ x = none ∨ ∃ z, x = some z ∧ ∃ r ∈ routes, z ∈ r := by
  simp only [allZones, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (rfl | ⟨r, hr, z, hz, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, rfl, r, hr, mem_toZoneSeq_iff.1 hz⟩
  · rintro (rfl | ⟨z, rfl, r, hr, hz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, z, mem_toZoneSeq_iff.2 hz, rfl⟩

/-- Every element of a route's augmented zone sequence lies in `allZones routes`. -/
theorem mem_allZones_of_mem_augmentedZoneSeq {Z : Type*} [DecidableEq Z]
    {routes : List (List Z)} {r : List Z} (hr : r ∈ routes) {x : Option Z}
    (hx : x ∈ augmentedZoneSeq (toZoneSeq r)) : x ∈ allZones routes := by
  rw [mem_augmentedZoneSeq_iff] at hx; rw [mem_allZones_iff]
  rcases hx with rfl | ⟨z, hz, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨z, rfl, r, hr, mem_toZoneSeq_iff.1 hz⟩

/-- Dataset transition count matrix `N` over `Option Z`, where `none` represents the station and
`some z` represents zone `z`. Entry `(i, j)` counts how many times `i → j` occurs across the
augmented reduced zone sequences of all routes. -/
def countMatrix {Z : Type*} [DecidableEq Z] (routes : List (List Z)) :
    Matrix (Option Z) (Option Z) ℕ :=
  Matrix.of fun i j =>
    (routes.map fun r => seqTransitions (augmentedZoneSeq (toZoneSeq r)) i j).sum

/-- Definitional entry formula of `countMatrix`. -/
theorem countMatrix_apply {Z : Type*} [DecidableEq Z] (routes : List (List Z)) (i j : Option Z) :
    countMatrix routes i j =
      (routes.map fun r => seqTransitions (augmentedZoneSeq (toZoneSeq r)) i j).sum := rfl

/-- Entries of `countMatrix` outside `allZones routes` in the row index vanish. -/
theorem countMatrix_eq_zero_of_notMem_left {Z : Type*} [DecidableEq Z]
    {routes : List (List Z)} {i j : Option Z} (hi : i ∉ allZones routes) :
    countMatrix routes i j = 0 := by
  rw [countMatrix_apply]; apply List.sum_eq_zero; rintro n hn
  rcases List.mem_map.1 hn with ⟨r, hr, rfl⟩
  exact seqTransitions_eq_zero_of_notMem_left
    (fun h => hi (mem_allZones_of_mem_augmentedZoneSeq hr h))

/-- Entries of `countMatrix` outside `allZones routes` in the column index vanish. -/
theorem countMatrix_eq_zero_of_notMem_right {Z : Type*} [DecidableEq Z]
    {routes : List (List Z)} {i j : Option Z} (hj : j ∉ allZones routes) :
    countMatrix routes i j = 0 := by
  rw [countMatrix_apply]; apply List.sum_eq_zero; rintro n hn
  rcases List.mem_map.1 hn with ⟨r, hr, rfl⟩
  exact seqTransitions_eq_zero_of_notMem_right
    (fun h => hj (mem_allZones_of_mem_augmentedZoneSeq hr h))

private theorem list_sum_map_finset_sum {α β : Type*} (l : List α) (s : Finset β)
    (f : α → β → ℕ) :
    ∑ b ∈ s, (l.map fun a => f a b).sum = (l.map fun a => ∑ b ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

/-- Eulerian flow conservation summed over `allZones routes`, without requiring `[Fintype Z]`. -/
theorem sum_allZones_countMatrix_out_eq_in {Z : Type*} [DecidableEq Z]
    (routes : List (List Z)) (v : Option Z) :
    ∑ j ∈ allZones routes, countMatrix routes v j =
      ∑ i ∈ allZones routes, countMatrix routes i v := by
  simp only [countMatrix_apply, list_sum_map_finset_sum]
  congr 1; apply List.map_congr_left; intro r hr
  have h := sum_finset_seqTransitions_out_eq_in_plus (allZones routes)
    (fun x hx => mem_allZones_of_mem_augmentedZoneSeq hr hx) v
  have hlast : (none :: ((toZoneSeq r).map some ++ [none])).getLast
      (List.cons_ne_nil none _) = none := by simp
  change (∑ j ∈ allZones routes, seqTransitions (augmentedZoneSeq (toZoneSeq r)) v j) +
      (if (none :: ((toZoneSeq r).map some ++ [none])).getLast
          (List.cons_ne_nil none _) = v then 1 else 0) =
    (∑ i ∈ allZones routes, seqTransitions (augmentedZoneSeq (toZoneSeq r)) i v) +
      (if none = v then 1 else 0) at h
  rw [hlast] at h; exact Nat.add_right_cancel h

/-- Eulerian flow conservation for `countMatrix`: at every node (station or zone), total
outgoing transitions equal total incoming transitions. -/
theorem sum_countMatrix_out_eq_in {Z : Type*} [DecidableEq Z] [Fintype Z]
    (routes : List (List Z)) (v : Option Z) :
    ∑ j : Option Z, countMatrix routes v j = ∑ i : Option Z, countMatrix routes i v := by
  have hout : ∑ j : Option Z, countMatrix routes v j =
      ∑ j ∈ allZones routes, countMatrix routes v j := by
    symm; exact Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj => countMatrix_eq_zero_of_notMem_right hj)
  have hin : ∑ i : Option Z, countMatrix routes i v =
      ∑ i ∈ allZones routes, countMatrix routes i v := by
    symm; exact Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => countMatrix_eq_zero_of_notMem_left hi)
  rw [hout, hin]; exact sum_allZones_countMatrix_out_eq_in routes v

private theorem count_augmentedZoneSeq_dropLast_none {Z : Type*} [DecidableEq Z] (zs : List Z) :
    @List.count (Option Z) instBEqOfDecidableEq none (augmentedZoneSeq zs).dropLast = 1 := by
  have hdrop : (augmentedZoneSeq zs).dropLast = none :: zs.map some := by
    rw [augmentedZoneSeq, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
  have hnot : (none : Option Z) ∉ zs.map some := by simp
  rw [hdrop, @List.count_cons _ instBEqOfDecidableEq,
    @List.count_eq_zero _ instBEqOfDecidableEq |>.2 hnot]
  simp

/-- Total number of departures from the station over `allZones routes` equals the number of
routes, without requiring `[Fintype Z]`. -/
theorem sum_allZones_countMatrix_station_out {Z : Type*} [DecidableEq Z]
    (routes : List (List Z)) :
    ∑ j ∈ allZones routes, countMatrix routes none j = routes.length := by
  simp only [countMatrix_apply, list_sum_map_finset_sum]
  have hmap : (routes.map fun r =>
      ∑ j ∈ allZones routes, seqTransitions (augmentedZoneSeq (toZoneSeq r)) none j) =
      List.replicate routes.length 1 := by
    induction routes with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ]; congr 1
      · rw [sum_finset_seqTransitions_row (allZones (r :: rs)) _
          (fun x hx => mem_allZones_of_mem_augmentedZoneSeq List.mem_cons_self hx) none]
        exact count_augmentedZoneSeq_dropLast_none (toZoneSeq r)
      · have hsub : ∀ r' ∈ rs,
            (∑ j ∈ allZones (r :: rs),
              seqTransitions (augmentedZoneSeq (toZoneSeq r')) none j) =
            (∑ j ∈ allZones rs,
              seqTransitions (augmentedZoneSeq (toZoneSeq r')) none j) := by
          intro r' hr'
          rw [sum_finset_seqTransitions_row (allZones (r :: rs)) _
              (fun x hx => mem_allZones_of_mem_augmentedZoneSeq
                (List.mem_cons_of_mem _ hr') hx) none,
            sum_finset_seqTransitions_row (allZones rs) _
              (fun x hx => mem_allZones_of_mem_augmentedZoneSeq hr' hx) none]
        rw [List.map_congr_left hsub]; exact ih
  rw [hmap]; simp

/-- Total number of transitions out of the depot station `none` equals the number of routes. -/
theorem countMatrix_station_out {Z : Type*} [DecidableEq Z] [Fintype Z]
    (routes : List (List Z)) :
    ∑ j : Option Z, countMatrix routes none j = routes.length := by
  have hout : ∑ j : Option Z, countMatrix routes none j =
      ∑ j ∈ allZones routes, countMatrix routes none j := by
    symm; exact Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj => countMatrix_eq_zero_of_notMem_right hj)
  rw [hout]; exact sum_allZones_countMatrix_station_out routes

/-- Total number of transitions in `countMatrix routes` across all routes. -/
theorem sum_countMatrix_eq {Z : Type*} [DecidableEq Z] [Fintype Z]
    (routes : List (List Z)) :
    ∑ i : Option Z, ∑ j : Option Z, countMatrix routes i j =
      (routes.map fun r => (toZoneSeq r).length + 1).sum := by
  simp only [countMatrix_apply, list_sum_map_finset_sum]
  congr 1; apply List.map_congr_left; intro r _
  rw [sum_seqTransitions_eq (augmentedZoneSeq_ne_nil _), length_augmentedZoneSeq]; omega

/-- When every route in `routes` visits at least one stop, every diagonal entry of
`countMatrix routes` is `0`. -/
theorem countMatrix_diag_eq_zero_of_nodup {Z : Type*} [DecidableEq Z]
    {routes : List (List Z)} (hroutes : ∀ r ∈ routes, r ≠ []) (i : Option Z) :
    countMatrix routes i i = 0 := by
  rw [countMatrix_apply]; apply List.sum_eq_zero; intro n hn
  rcases List.mem_map.1 hn with ⟨r, hr, rfl⟩
  have hne : toZoneSeq r ≠ [] := mt toZoneSeq_eq_nil_iff.1 (hroutes r hr)
  exact seqTransitions_self_eq_zero_of_isChain_ne
    (isChain_ne_augmentedZoneSeq hne (toZoneSeq_nodup r)) i

end TransitionCountMatrix

section BenchmarkWitness

/-- Representative depot coordinates `(0, 0)` for the three-route benchmark over `Fin 3`. -/
noncomputable def benchmarkStation : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- First representative `Route (Fin 3)` matching `[0, 0, 0, 1, 2, 2]`. -/
noncomputable def benchmarkRoute1 : Route (Fin 3) where
  stationCoord := benchmarkStation
  stops :=
    [ ⟨!₂[1, 0], 0⟩, ⟨!₂[1, 1], 0⟩, ⟨!₂[2, 1], 0⟩,
      ⟨!₂[3, 2], 1⟩, ⟨!₂[4, 1], 2⟩, ⟨!₂[4, 0], 2⟩ ]

/-- Second representative `Route (Fin 3)` matching `[2, 0, 0, 1, 2, 2]`. -/
noncomputable def benchmarkRoute2 : Route (Fin 3) where
  stationCoord := benchmarkStation
  stops :=
    [ ⟨!₂[4, 0], 2⟩, ⟨!₂[1, 0], 0⟩, ⟨!₂[1, 1], 0⟩,
      ⟨!₂[3, 2], 1⟩, ⟨!₂[4, 1], 2⟩, ⟨!₂[5, 0], 2⟩ ]

/-- Third representative `Route (Fin 3)` matching `[0, 2, 0, 1, 1, 0]`. -/
noncomputable def benchmarkRoute3 : Route (Fin 3) where
  stationCoord := benchmarkStation
  stops :=
    [ ⟨!₂[1, 0], 0⟩, ⟨!₂[4, 1], 2⟩, ⟨!₂[1, 1], 0⟩,
      ⟨!₂[3, 2], 1⟩, ⟨!₂[3, 3], 1⟩, ⟨!₂[2, 0], 0⟩ ]

/-- Zone sequences extracted from the three benchmark routes recover the worked examples. -/
theorem benchmark_routeZones :
    [routeZones benchmarkRoute1, routeZones benchmarkRoute2, routeZones benchmarkRoute3] =
      [([0, 0, 0, 1, 2, 2] : List (Fin 3)), [2, 0, 0, 1, 2, 2], [0, 2, 0, 1, 1, 0]] := by
  simp [routeZones, benchmarkRoute1, benchmarkRoute2, benchmarkRoute3]

/-- The benchmark dataset visits the depot and all three zones `{none, some 0, some 1, some 2}`. -/
theorem benchmark_allZones :
    allZones [routeZones benchmarkRoute1, routeZones benchmarkRoute2,
      routeZones benchmarkRoute3] =
      ({none, some 0, some 1, some 2} : Finset (Option (Fin 3))) := by
  rw [benchmark_routeZones]
  simp only [allZones, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    example1_toZoneSeq, example2a_toZoneSeq, example2b_toZoneSeq]
  decide

/-- Exact transition count matrix, station out-degree, diagonal vanishing, and Eulerian balance
on the three-route benchmark over `Fin 3`. -/
theorem benchmark_countMatrix_properties :
    let routes := [routeZones benchmarkRoute1, routeZones benchmarkRoute2,
      routeZones benchmarkRoute3]
    let N := countMatrix routes
    N none (some 0) = 3 ∧ N (some 0) (some 1) = 2 ∧ N (some 0) (some 2) = 1 ∧
    N (some 1) (some 2) = 2 ∧ N (some 1) none = 1 ∧ N (some 2) (some 1) = 1 ∧
    N (some 2) none = 2 ∧ (∀ i, N i i = 0) ∧ (∑ j, N none j = 3) ∧
    (∀ v, ∑ j, N v j = ∑ i, N i v) := by
  dsimp only; rw [benchmark_routeZones]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, countMatrix_diag_eq_zero_of_nodup (by simp),
    countMatrix_station_out _, sum_countMatrix_out_eq_in _⟩ <;>
    simp [countMatrix_apply, example1_toZoneSeq, example2a_toZoneSeq, example2b_toZoneSeq,
      augmentedZoneSeq, seqTransitions]

end BenchmarkWitness

end Papers.arxiv_2112_01937
