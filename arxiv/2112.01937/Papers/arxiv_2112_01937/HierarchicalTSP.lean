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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2112_01937.ZoneSequence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical TSP, MTZ Formulation, and Iterative OTSP Patching (Sections 2.1, 3.2–3.3)

This module formalizes the Traveling Salesman Problem (TSP), Open TSP (OTSP), the
Miller–Tucker–Zemlin (MTZ) integer programming formulation, and the hierarchical zone-to-stop
iterative OTSP patching theory from Ghosh, Kuiper, Mahes, and Maragno (*Learn Global and Optimize
Local: A Data-Driven Methodology for Last-Mile Routing*, `arXiv:2112.01937`) in Lean with standard
axioms.

## Main declarations

- `pathCost`, `tourCost`, `IsTSPTour`, `optimalTSPCost`, `exists_optimal_isTSPTour`: open-path
  and closed-tour objective costs, Hamiltonian tour predicate, minimum tour cost, and attainment
  on any finite vertex type.
- `IsFixedOTSP`, `IsFreeOTSP`: fixed-endpoint and free-endpoint open TSP path predicates.
- `IsMTZSolution`, `mtzObj`, `isTSPTour_of_isMTZSolution`, `isMTZSolution_of_isTSPTour`,
  `exists_isTSPTour_eq_mtzObj_iff`: the MTZ integer programming constraints and exact equivalence
  with Hamiltonian tours on `Fintype.card V ≥ 2`.
- `zoneStops`, `patchOTSPPaths`, `patchedDeliveryStops`, `patchBridgePenalty`,
  `IsOTSPPatchChain`: formalization of iterative within-zone fixed-endpoint OTSP patching,
  proving Hamiltonian tour validity (`patchOTSPPaths_isTSPTour`), exact zone-sequence
  recovery (`toZoneSeq_patchOTSPPaths_eq`), the telescoping cost identity
  (`sum_pathCost_isOTSPPatchChain`), and the full-TSP lower bound
  (`optimalTSPCost_le_patchedTourCost`).
- `sharpPts`, `sharpCost`, `sharpFreePath`, `sharpFreePath_is_min`, `sharpFixed_pathCost_ge`:
  four-point planar Euclidean witness showing that an unguided free-endpoint OTSP can place the
  guide stop in the interior, justifying fixed-endpoint OTSP subproblems.

## Source correspondence

- Section 2.1 (line 315): `IsMTZSolution`, `mtzObj`,
  `exists_isTSPTour_eq_mtzObj_iff`, `exists_optimal_isTSPTour`.
- Section 3.2 and Section 3.3 (lines 440–479): `IsFixedOTSP`,
  `IsFreeOTSP`, `IsOTSPPatchChain`, `patchOTSPPaths`, `toZoneSeq_patchOTSPPaths_eq`,
  `sum_pathCost_isOTSPPatchChain`, `optimalTSPCost_le_patchedTourCost`, `sharpFreePath_is_min`.
- Appendix, Algorithm 2 (lines 965–988): `patchOTSPPaths`,
  `patchOTSPPaths_isTSPTour`.

## Formalization Notes

See `README.md#formalization-notes` (Section 1): Section 3.3 and Algorithm 2 are repaired using
fixed-endpoint `IsFixedOTSP` (`sharpFreePath_is_min`, `sharpFreePath_guide_interior`).
-/

@[expose] public section

namespace Papers.arxiv_2112_01937

section ToursAndPaths

/-- Total edge cost along an open path `l` under edge cost matrix `c`. -/
def pathCost {V : Type*} (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => c a b + pathCost c (b :: rest)

/-- Path cost of the empty list is `0`. -/
@[simp]
lemma pathCost_nil {V : Type*} (c : V → V → ℝ) : pathCost c ([] : List V) = 0 := rfl

/-- Path cost of a singleton list is `0`. -/
@[simp]
lemma pathCost_singleton {V : Type*} (c : V → V → ℝ) (a : V) : pathCost c [a] = 0 := rfl

/-- Recursive unfolding of `pathCost` on a path with at least two vertices. -/
@[simp, grind =]
lemma pathCost_cons_cons {V : Type*} (c : V → V → ℝ) (a b : V) (rest : List V) :
    pathCost c (a :: b :: rest) = c a b + pathCost c (b :: rest) := rfl

/-- If edge costs are nonnegative, every open path has nonnegative cost. -/
lemma pathCost_nonneg {V : Type*} {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    ∀ l : List V, 0 ≤ pathCost c l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: rest => add_nonneg (hc a b) (pathCost_nonneg hc (b :: rest))

/-- Path cost of a concatenation `l₁ ++ l₂` with nonempty `l₁` splits at `l₁.getLast`. -/
lemma pathCost_append_left {V : Type*} (c : V → V → ℝ) :
    ∀ {l₁ : List V} (hl₁ : l₁ ≠ []) (l₂ : List V),
      pathCost c (l₁ ++ l₂) = pathCost c l₁ + pathCost c (l₁.getLast hl₁ :: l₂)
  | [], hl₁, _ => absurd rfl hl₁
  | [a], _, l₂ => by cases l₂ <;> simp
  | a :: b :: rest, _, l₂ => by
    have ih := pathCost_append_left c (List.cons_ne_nil b rest) l₂
    rw [List.cons_append, List.cons_append, pathCost_cons_cons,
      ← List.cons_append (a := b), ih, pathCost_cons_cons,
      List.getLast_cons (List.cons_ne_nil b rest), add_assoc]

/-- Path cost of `l₁ ++ a :: l₂` equals `pathCost c (l₁ ++ [a]) + pathCost c (a :: l₂)`. -/
lemma pathCost_append_cons {V : Type*} (c : V → V → ℝ) (l₁ : List V) (a : V) (l₂ : List V) :
    pathCost c (l₁ ++ a :: l₂) = pathCost c (l₁ ++ [a]) + pathCost c (a :: l₂) := by
  have happ : l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ := by simp
  rw [happ, pathCost_append_left c (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
  simp

/-- Appending a single vertex `b` to a nonempty path `l` adds the final edge `l.getLast → b`. -/
lemma pathCost_concat {V : Type*} (c : V → V → ℝ) {l : List V} (hl : l ≠ []) (b : V) :
    pathCost c (l ++ [b]) = pathCost c l + c (l.getLast hl) b := by
  rw [pathCost_append_left c hl [b], pathCost_cons_cons, pathCost_singleton, add_zero]

/-- Path cost along `(List.finRange (n + 1)).map f` equals the sum of consecutive edge costs. -/
lemma pathCost_map_finRange {V : Type*} (c : V → V → ℝ) (f : ℕ → V) :
    ∀ n : ℕ,
      pathCost c ((List.finRange (n + 1)).map fun i : Fin (n + 1) => f i.1) =
        ∑ i : Fin n, c (f i.1) (f (i.1 + 1))
  | 0 => by simp
  | n + 1 => by
    have ih := pathCost_map_finRange c (fun k => f (k + 1)) n
    have hfr : List.finRange (n + 2) = 0 :: (List.finRange (n + 1)).map Fin.succ :=
      List.finRange_succ
    have hhead :
        ((List.finRange (n + 1)).map Fin.succ).map (fun i : Fin (n + 2) => f i.1) =
          f 1 :: ((List.finRange n).map Fin.succ).map (fun i : Fin (n + 1) => f (i.1 + 1)) := by
      rw [List.finRange_succ]; simp [Function.comp_def]
    have hmap :
        ((List.finRange (n + 1)).map Fin.succ).map (fun i : Fin (n + 2) => f i.1) =
          (List.finRange (n + 1)).map (fun i : Fin (n + 1) => f (i.1 + 1)) := by
      simp [Function.comp_def]
    rw [hfr, List.map_cons, hhead, pathCost_cons_cons, ← hhead, hmap, ih, Fin.sum_univ_succ]
    simp

/-- Total edge cost of a closed tour `tour`, adding the return edge `tour.getLast → tour.head`
for nonempty tours and returning `0` on the empty list. -/
def tourCost {V : Type*} (c : V → V → ℝ) : List V → ℝ
  | [] => 0
  | a :: rest => pathCost c (a :: rest ++ [a])

/-- Tour cost of the empty tour is `0`. -/
@[simp]
lemma tourCost_nil {V : Type*} (c : V → V → ℝ) : tourCost c ([] : List V) = 0 := rfl

/-- Definitional unfolding of `tourCost` on a nonempty tour. -/
@[simp, grind =]
lemma tourCost_cons {V : Type*} (c : V → V → ℝ) (a : V) (rest : List V) :
    tourCost c (a :: rest) = pathCost c (a :: rest ++ [a]) := rfl

/-- Tour cost equals the open-path cost plus the wrap-around edge from last to first vertex. -/
lemma tourCost_eq_pathCost_add {V : Type*} (c : V → V → ℝ) {tour : List V} (ht : tour ≠ []) :
    tourCost c tour = pathCost c tour + c (tour.getLast ht) (tour.head ht) := by
  cases tour with
  | nil => exact absurd rfl ht
  | cons a rest => rw [tourCost_cons, pathCost_concat c (List.cons_ne_nil a rest) a]; rfl

/-- If edge costs are nonnegative, every closed tour has nonnegative cost. -/
lemma tourCost_nonneg {V : Type*} {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    ∀ tour : List V, 0 ≤ tourCost c tour
  | [] => le_rfl
  | a :: rest => pathCost_nonneg hc (a :: rest ++ [a])

/-- Hamiltonian TSP tour predicate: `tour` starts at `depot`, visits no vertex twice, and has
length equal to `Fintype.card V`. -/
def IsTSPTour {V : Type*} [Fintype V] (depot : V) (tour : List V) : Prop :=
  tour.head? = some depot ∧ tour.Nodup ∧ tour.length = Fintype.card V

/-- Definitional unfolding of `IsTSPTour`. -/
lemma isTSPTour_def {V : Type*} [Fintype V] (depot : V) (tour : List V) :
    IsTSPTour depot tour ↔
      tour.head? = some depot ∧ tour.Nodup ∧ tour.length = Fintype.card V :=
  Iff.rfl

/-- Every TSP tour is nonempty. -/
lemma isTSPTour_nonempty {V : Type*} [Fintype V] {depot : V} {tour : List V}
    (ht : IsTSPTour depot tour) : tour ≠ [] := by
  intro h; rw [h] at ht; simp [IsTSPTour] at ht

/-- Every TSP tour has `depot` as its head element. -/
lemma isTSPTour_head {V : Type*} [Fintype V] {depot : V} {tour : List V}
    (ht : IsTSPTour depot tour) : ∃ rest, tour = depot :: rest := by
  cases tour with
  | nil => exact absurd rfl (isTSPTour_nonempty ht)
  | cons a rest =>
    have ha := ht.1; simp only [List.head?_cons, Option.some.injEq] at ha
    exact ⟨rest, ha ▸ rfl⟩

/-- Every vertex of `V` appears in any TSP tour. -/
lemma mem_of_isTSPTour {V : Type*} [Fintype V] {depot : V} {tour : List V}
    (ht : IsTSPTour depot tour) (v : V) : v ∈ tour := by
  classical
  have hcard : tour.toFinset.card = (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup ht.2.1, ht.2.2, Finset.card_univ]
  have hsub : tour.toFinset = (Finset.univ : Finset V) :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
  simp [← List.mem_toFinset, hsub]

/-- Equivalent characterization of `IsTSPTour` using universal vertex membership. -/
theorem isTSPTour_iff_forall_mem {V : Type*} [Fintype V] (depot : V) (tour : List V) :
    IsTSPTour depot tour ↔ tour.head? = some depot ∧ tour.Nodup ∧ ∀ v : V, v ∈ tour := by
  classical
  refine ⟨fun ht => ⟨ht.1, ht.2.1, mem_of_isTSPTour ht⟩, fun ⟨hh, hn, hm⟩ => ⟨hh, hn, ?_⟩⟩
  have hsub : tour.toFinset = (Finset.univ : Finset V) := by ext v; simp [hm v]
  rw [← List.toFinset_card_of_nodup hn, hsub, Finset.card_univ]

/-- At least one TSP tour exists for any finite vertex type with a designated `depot`. -/
theorem exists_isTSPTour {V : Type*} [Fintype V] (depot : V) :
    ∃ tour : List V, IsTSPTour depot tour := by
  classical
  refine ⟨depot :: (Finset.univ.erase depot).toList, by simp,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, ?_⟩
  rw [List.length_cons, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ depot),
    Finset.card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨depot⟩
  omega

/-- Minimum cost of a Hamiltonian TSP tour starting at `depot` under cost function `c`. -/
noncomputable def optimalTSPCost {V : Type*} [Fintype V] (c : V → V → ℝ) (depot : V) : ℝ :=
  sInf {r : ℝ | ∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = r}

/-- Definitional unfolding of `optimalTSPCost`. -/
lemma optimalTSPCost_def {V : Type*} [Fintype V] (c : V → V → ℝ) (depot : V) :
    optimalTSPCost c depot =
      sInf {r : ℝ | ∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = r} :=
  rfl

private lemma finite_isTSPTour_costs {V : Type*} [Fintype V] (c : V → V → ℝ) (depot : V) :
    ({r : ℝ | ∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = r}).Finite := by
  refine (Set.finite_range (fun f : Fin (Fintype.card V) → V => tourCost c (List.ofFn f))).subset ?_
  rintro r ⟨tour, ht, rfl⟩
  refine ⟨fun i : Fin (Fintype.card V) => tour[i.1]'(i.2.trans_eq ht.2.2.symm), ?_⟩
  refine congrArg (tourCost c) ?_
  exact List.ext_getElem (by rw [List.length_ofFn, ht.2.2]) fun i hi _ => by
    rw [List.getElem_ofFn]

/-- Every feasible TSP tour has cost at least `optimalTSPCost`. -/
theorem optimalTSPCost_le_tourCost {V : Type*} [Fintype V] (c : V → V → ℝ) {depot : V}
    {tour : List V} (ht : IsTSPTour depot tour) :
    optimalTSPCost c depot ≤ tourCost c tour :=
  csInf_le (finite_isTSPTour_costs c depot).bddBelow ⟨tour, ht, rfl⟩

/-- Any lower bound on all feasible TSP tour costs is a lower bound on `optimalTSPCost`. -/
theorem le_optimalTSPCost {V : Type*} [Fintype V] (c : V → V → ℝ) (depot : V) {b : ℝ}
    (hb : ∀ tour : List V, IsTSPTour depot tour → b ≤ tourCost c tour) :
    b ≤ optimalTSPCost c depot := by
  obtain ⟨tour₀, ht₀⟩ := exists_isTSPTour depot
  refine le_csInf ⟨tourCost c tour₀, tour₀, ht₀, rfl⟩ ?_
  rintro r ⟨tour, ht, rfl⟩; exact hb tour ht

/-- An optimal Hamiltonian TSP tour attaining `optimalTSPCost` always exists. -/
theorem exists_optimal_isTSPTour {V : Type*} [Fintype V] (c : V → V → ℝ) (depot : V) :
    ∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = optimalTSPCost c depot := by
  let S : Set ℝ := {r : ℝ | ∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = r}
  obtain ⟨tour₀, ht₀⟩ := exists_isTSPTour depot
  have hne : S.Nonempty := ⟨tourCost c tour₀, tour₀, ht₀, rfl⟩
  exact hne.csInf_mem (finite_isTSPTour_costs c depot)

/-- Fixed-endpoint Open TSP (OTSP) path predicate: `p` starts at `start`, ends at `target`
(`start ≠ target`), visits no vertex twice, and its interior vertices form exactly `interior`. -/
def IsFixedOTSP {V : Type*} (start target : V) (interior : Finset V) (p : List V) : Prop :=
  p.head? = some start ∧ p.getLast? = some target ∧ p.Nodup ∧
    start ∉ interior ∧ target ∉ interior ∧ start ≠ target ∧
    ∀ v, v ∈ p ↔ v = start ∨ v = target ∨ v ∈ interior

/-- Definitional unfolding of `IsFixedOTSP`. -/
lemma isFixedOTSP_def {V : Type*} (start target : V) (interior : Finset V) (p : List V) :
    IsFixedOTSP start target interior p ↔
      p.head? = some start ∧ p.getLast? = some target ∧ p.Nodup ∧
        start ∉ interior ∧ target ∉ interior ∧ start ≠ target ∧
        ∀ v, v ∈ p ↔ v = start ∨ v = target ∨ v ∈ interior :=
  Iff.rfl

/-- Characterization of `IsFixedOTSP` as `start :: mid ++ [target]` for a duplicate-free listing
`mid` of `interior`. -/
theorem isFixedOTSP_iff_exists_mid {V : Type*} (start target : V) (interior : Finset V)
    (p : List V) :
    IsFixedOTSP start target interior p ↔
      start ∉ interior ∧ target ∉ interior ∧ start ≠ target ∧
      ∃ mid : List V, p = start :: mid ++ [target] ∧ mid.Nodup ∧ ∀ v, v ∈ mid ↔ v ∈ interior := by
  constructor
  · rintro ⟨hhead, hlast, hnodup, hs, ht, hst, hmem⟩
    refine ⟨hs, ht, hst, ?_⟩
    cases p with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact absurd hlast hst
      | cons b rest' =>
        have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
        have hgl : (b :: rest').getLast hne = target := by
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        have hdrop_eq : b :: rest' = (b :: rest').dropLast ++ [target] := by
          rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
        rw [hdrop_eq, List.nodup_cons, List.nodup_append] at hnodup
        refine ⟨(b :: rest').dropLast, by rw [List.cons_append, ← hdrop_eq],
          hnodup.2.1, fun v => ?_⟩
        have hvp := hmem v; rw [hdrop_eq] at hvp
        have hna : a ∉ (b :: rest').dropLast := fun hm => hnodup.1 (List.mem_append_left _ hm)
        have hnt : target ∉ (b :: rest').dropLast :=
          fun hm => hnodup.2.2.2 target hm target List.mem_cons_self rfl
        constructor
        · intro hvm
          rcases hvp.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hvm)) with rfl | rfl | hin
          · exact absurd hvm hna
          · exact absurd hvm hnt
          · exact hin
        · intro hin
          rcases List.mem_cons.1 (hvp.2 (Or.inr (Or.inr hin))) with rfl | hrest
          · exact absurd hin hs
          · rcases List.mem_append.1 hrest with hm | htmem
            · exact hm
            · simp only [List.mem_singleton] at htmem; exact absurd (htmem ▸ hin) ht
  · rintro ⟨hs, ht, hst, mid, rfl, hmid, hmem⟩
    have hsm : start ∉ mid := fun h => hs ((hmem start).1 h)
    have htm : target ∉ mid := fun h => ht ((hmem target).1 h)
    have hgl : (start :: mid ++ [target]).getLast? = some target := by
      have : start :: mid ++ [target] = (start :: mid) ++ [target] := rfl
      rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
    refine ⟨rfl, hgl, ?_, hs, ht, hst, fun v => ?_⟩
    · rw [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
      refine ⟨not_or.2 ⟨hsm, hst⟩, List.nodup_append.2 ⟨hmid, List.nodup_singleton _, ?_⟩⟩
      intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
      exact fun hab => htm (hab ▸ ha)
    · simp only [List.cons_append, List.mem_cons, List.mem_append, hmem]; tauto

/-- Free-endpoint Open TSP path predicate: `p` starts at `start` (`start ∉ interior`),
visits no vertex twice, and covers `{start} ∪ interior`. -/
def IsFreeOTSP {V : Type*} (start : V) (interior : Finset V) (p : List V) : Prop :=
  p.head? = some start ∧ p.Nodup ∧ start ∉ interior ∧ ∀ v, v ∈ p ↔ v = start ∨ v ∈ interior

/-- Definitional unfolding of `IsFreeOTSP`. -/
lemma isFreeOTSP_def {V : Type*} (start : V) (interior : Finset V) (p : List V) :
    IsFreeOTSP start interior p ↔
      p.head? = some start ∧ p.Nodup ∧ start ∉ interior ∧ ∀ v, v ∈ p ↔ v = start ∨ v ∈ interior :=
  Iff.rfl

/-- Characterization of `IsFreeOTSP` as `start :: mid` for a duplicate-free listing `mid` of
`interior`. -/
theorem isFreeOTSP_iff_exists_mid {V : Type*} (start : V) (interior : Finset V) (p : List V) :
    IsFreeOTSP start interior p ↔
      start ∉ interior ∧
        ∃ mid : List V, p = start :: mid ∧ mid.Nodup ∧ ∀ v, v ∈ mid ↔ v ∈ interior := by
  constructor
  · rintro ⟨hhead, hnodup, hs, hmem⟩
    cases p with
    | nil => simp at hhead
    | cons a mid =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      rw [List.nodup_cons] at hnodup
      refine ⟨hs, mid, rfl, hnodup.2, fun v => ?_⟩
      constructor
      · intro hvm
        rcases (hmem v).1 (List.mem_cons_of_mem _ hvm) with rfl | hin
        · exact absurd hvm hnodup.1
        · exact hin
      · intro hin
        rcases List.mem_cons.1 ((hmem v).2 (Or.inr hin)) with rfl | hvm
        · exact absurd hin hs
        · exact hvm
  · rintro ⟨hs, mid, rfl, hmid, hmem⟩
    refine ⟨rfl, List.nodup_cons.2 ⟨fun h => hs ((hmem start).1 h), hmid⟩, hs, fun v => ?_⟩
    simp only [List.mem_cons, hmem]

/-- Every fixed-endpoint OTSP path from `start` to `target` through `interior` is also a
free-endpoint OTSP path from `start` through `insert target interior`. -/
theorem isFreeOTSP_of_isFixedOTSP {V : Type*} [DecidableEq V] {start target : V}
    {interior : Finset V} {p : List V} (h : IsFixedOTSP start target interior p) :
    IsFreeOTSP start (insert target interior) p := by
  refine ⟨h.1, h.2.2.1, ?_, fun v => ?_⟩
  · simp [h.2.2.2.1, h.2.2.2.2.2.1]
  · simp [h.2.2.2.2.2.2 v, Finset.mem_insert]

end ToursAndPaths

section MTZFormulation

/-- Feasibility predicate for the Miller–Tucker–Zemlin (MTZ) integer programming formulation of the
TSP on vertex type `V` with depot `depot`, binary arc variables `x`, and node potentials `u`. -/
structure IsMTZSolution {V : Type*} [Fintype V] (depot : V)
    (x : V → V → ℕ) (u : V → ℝ) : Prop where
  /-- Arc variables are binary (`0` or `1`). -/
  binary : ∀ i j : V, x i j = 0 ∨ x i j = 1
  /-- No self-loops are selected. -/
  no_self_loop : ∀ i : V, x i i = 0
  /-- Each vertex has out-degree `1`. -/
  out_deg : ∀ i : V, ∑ j : V, x i j = 1
  /-- Each vertex has in-degree `1`. -/
  in_deg : ∀ j : V, ∑ i : V, x i j = 1
  /-- The depot potential is normalized to `0`. -/
  depot_potential : u depot = 0
  /-- Non-depot vertex potentials lie in `[1, |V| - 1]`. -/
  potential_bounds : ∀ i : V, i ≠ depot → 1 ≤ u i ∧ u i ≤ (Fintype.card V : ℝ) - 1
  /-- MTZ subtour-elimination constraints between non-depot vertices. -/
  subtour_elim : ∀ i : V, i ≠ depot → ∀ j : V, j ≠ depot →
    u i - u j + (Fintype.card V : ℝ) * (x i j : ℝ) ≤ (Fintype.card V : ℝ) - 1

/-- Objective value of an MTZ solution under arc cost function `c`. -/
def mtzObj {V : Type*} [Fintype V] (c : V → V → ℝ) (x : V → V → ℕ) : ℝ :=
  ∑ i : V, ∑ j : V, c i j * (x i j : ℝ)

/-- Definitional unfolding of `mtzObj`. -/
lemma mtzObj_def {V : Type*} [Fintype V] (c : V → V → ℝ) (x : V → V → ℕ) :
    mtzObj c x = ∑ i : V, ∑ j : V, c i j * (x i j : ℝ) :=
  rfl

private lemma exists_unique_of_binary_sum_eq_one {V : Type*} [Fintype V]
    {f : V → ℕ} (hbin : ∀ j, f j = 0 ∨ f j = 1) (hsum : ∑ j : V, f j = 1) :
    ∃! j : V, f j = 1 := by
  classical
  have hex : ∃ j : V, f j = 1 := by
    by_contra hnone
    have hzero : ∀ j : V, f j = 0 := fun j => (hbin j).resolve_right fun hj => hnone ⟨j, hj⟩
    simp [hzero] at hsum
  rcases hex with ⟨j₀, hj₀⟩
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  by_contra hne
  have hle : f j + f j₀ ≤ ∑ k : V, f k := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) f (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)]
    omega
  omega

/-- Any feasible MTZ solution forces at least two vertices. -/
theorem card_ge_two_of_isMTZSolution {V : Type*} [Fintype V] {depot : V}
    {x : V → V → ℕ} {u : V → ℝ} (h : IsMTZSolution depot x u) :
    2 ≤ Fintype.card V := by
  obtain ⟨j, hj, -⟩ := exists_unique_of_binary_sum_eq_one (h.binary depot) (h.out_deg depot)
  have hne : j ≠ depot := fun hjd => by rw [hjd, h.no_self_loop depot] at hj; simp at hj
  exact Fintype.one_lt_card_iff.2 ⟨j, depot, hne⟩

/-- Every feasible MTZ solution defines a Hamiltonian TSP tour with identical objective cost. -/
theorem isTSPTour_of_isMTZSolution {V : Type*} [Fintype V] {depot : V}
    {x : V → V → ℕ} {u : V → ℝ} (h : IsMTZSolution depot x u) :
    ∃ tour : List V, IsTSPTour depot tour ∧ ∀ c : V → V → ℝ, tourCost c tour = mtzObj c x := by
  classical
  have hsucc_ex : ∀ i : V, ∃! j : V, x i j = 1 :=
    fun i => exists_unique_of_binary_sum_eq_one (h.binary i) (h.out_deg i)
  have hpred_ex : ∀ j : V, ∃! i : V, x i j = 1 :=
    fun j => exists_unique_of_binary_sum_eq_one (fun i => h.binary i j) (h.in_deg j)
  let succ : V → V := fun i => Classical.choose (hsucc_ex i).exists
  have hsucc_eq : ∀ i, x i (succ i) = 1 := fun i => Classical.choose_spec (hsucc_ex i).exists
  have hsucc_uniq : ∀ i j, x i j = 1 → j = succ i := fun i j hij =>
    (hsucc_ex i).unique hij (hsucc_eq i)
  have hsucc_inj : Function.Injective succ := fun i₁ i₂ heq =>
    (hpred_ex (succ i₂)).unique (heq ▸ hsucc_eq i₁) (hsucc_eq i₂)
  let orbit : ℕ → V := fun k => (succ^[k]) depot
  have horbit_diff : ∀ a b : ℕ, a < b → orbit a = orbit b → orbit (b - a) = depot := by
    intro a b hlt hab
    have heq : (succ^[a]) depot = (succ^[a]) (orbit (b - a)) := by
      change orbit a = (succ^[a]) ((succ^[b - a]) depot)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hab
    exact ((hsucc_inj.iterate a) heq).symm
  have hex_return : ∃ k : ℕ, 0 < k ∧ orbit k = depot := by
    obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card V + 1) => orbit i.1) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨b.1 - a.1, Nat.sub_pos_of_lt hlt, horbit_diff a.1 b.1 hlt hab⟩
    · exact ⟨a.1 - b.1, Nat.sub_pos_of_lt hlt, horbit_diff b.1 a.1 hlt hab.symm⟩
  let m : ℕ := Nat.find hex_return
  have hm_pos : 0 < m := (Nat.find_spec hex_return).1
  have hm_ret : orbit m = depot := (Nat.find_spec hex_return).2
  have hm_inj : ∀ a b : ℕ, a < m → b < m → orbit a = orbit b → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.find_min hex_return (by omega : b - a < m)
        ⟨Nat.sub_pos_of_lt hlt, horbit_diff a b hlt hab⟩
    · exact Nat.find_min hex_return (by omega : a - b < m)
        ⟨Nat.sub_pos_of_lt hlt, horbit_diff b a hlt hab.symm⟩
  let T : Finset V := (Finset.range m).image orbit
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hm_inj a b ha hb hab
  have hm_le : m ≤ Fintype.card V := by
    rw [← hT_card, ← Finset.card_univ]; exact Finset.card_le_univ T
  have hm_eq : m = Fintype.card V := by
    by_contra hne
    have hm_lt : m < Fintype.card V := lt_of_le_of_ne hm_le hne
    have hT_lt : T.card < (Finset.univ : Finset V).card := by
      rw [hT_card, Finset.card_univ]; exact hm_lt
    have hex_out : ∃ w : V, w ∉ T := by
      by_contra hnone
      exact absurd (Finset.card_le_card fun v _ => by by_contra hv; exact hnone ⟨v, hv⟩)
        (not_le_of_gt hT_lt)
    rcases hex_out with ⟨w, hwT⟩
    have hT_closed : T.image succ ⊆ T := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      dsimp only [orbit]; rw [← Function.iterate_succ_apply' succ r depot]
      by_cases hrm : r + 1 < m
      · exact Finset.mem_image.2 ⟨r + 1, Finset.mem_range.2 hrm, rfl⟩
      · have hreq : r + 1 = m := by omega
        rw [show (succ^[r + 1]) depot = orbit (r + 1) from rfl, hreq, hm_ret]
        exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm_pos, rfl⟩
    have hT_img : T.image succ = T :=
      Finset.eq_of_subset_of_card_le hT_closed
        (by rw [Finset.card_image_of_injective T hsucc_inj])
    have horbit_w_out : ∀ k : ℕ, (succ^[k]) w ∉ T := by
      intro k; induction k with
      | zero => exact hwT
      | succ k ih =>
        rw [Function.iterate_succ_apply']; intro hsv
        rw [← hT_img, Finset.mem_image] at hsv; rcases hsv with ⟨v', hv', heq⟩
        exact ih (hsucc_inj heq ▸ hv')
    have hdepot_T : depot ∈ T := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm_pos, rfl⟩
    have horbit_w_ne : ∀ k : ℕ, (succ^[k]) w ≠ depot :=
      fun k heq => horbit_w_out k (heq ▸ hdepot_T)
    have hpot_inc : ∀ k : ℕ, u w + (k : ℝ) ≤ u ((succ^[k]) w) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hk1_ne : succ ((succ^[k]) w) ≠ depot := by
          rw [← Function.iterate_succ_apply' succ k w]; exact horbit_w_ne (k + 1)
        have hsub := h.subtour_elim ((succ^[k]) w) (horbit_w_ne k) (succ ((succ^[k]) w)) hk1_ne
        rw [hsucc_eq] at hsub; simp only [Nat.cast_one, mul_one] at hsub
        rw [Function.iterate_succ_apply', Nat.cast_succ]; linarith
    have hlo : 1 ≤ u w := (h.potential_bounds w (horbit_w_ne 0)).1
    have hhi : u ((succ^[Fintype.card V]) w) ≤ (Fintype.card V : ℝ) - 1 :=
      (h.potential_bounds _ (horbit_w_ne (Fintype.card V))).2
    linarith [hpot_inc (Fintype.card V)]
  let n := Fintype.card V
  have hn_pos : 0 < n := by change 0 < Fintype.card V; rw [← hm_eq]; exact hm_pos
  have hn_ret : orbit n = depot := by
    change orbit (Fintype.card V) = depot; rw [← hm_eq]; exact hm_ret
  let tour : List V := (List.finRange n).map fun i : Fin n => orbit i.1
  have htour_nodup : tour.Nodup := List.Nodup.map
    (fun a b hab => Fin.ext (hm_inj a.1 b.1 (hm_eq ▸ a.2) (hm_eq ▸ b.2) hab))
    (List.nodup_finRange n)
  have htour_head : tour.head? = some depot := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have htr : tour = (List.finRange (k + 1)).map fun i : Fin (k + 1) => orbit i.1 := by
      dsimp [tour]; rw [hk]
    rw [htr, List.finRange_succ, List.map_cons]; simp [orbit]
  have htour : IsTSPTour depot tour := ⟨htour_head, htour_nodup, by simp [tour, n]⟩
  refine ⟨tour, htour, fun c => ?_⟩
  have he_bij : Function.Bijective (fun i : Fin n => orbit i.1) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b hab => Fin.ext (hm_inj a.1 b.1 (hm_eq ▸ a.2) (hm_eq ▸ b.2) hab), by simp [n]⟩
  let e : Fin n ≃ V := Equiv.ofBijective _ he_bij
  have htour_concat :
      tour ++ [depot] = (List.finRange (n + 1)).map fun i : Fin (n + 1) => orbit i.1 := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton]
    simp [tour, Function.comp_def, hn_ret]
  have hcost_tour : tourCost c tour = ∑ i : Fin n, c (orbit i.1) (orbit (i.1 + 1)) := by
    cases htr : tour with
    | nil => exact absurd htr (isTSPTour_nonempty htour)
    | cons a rest =>
      have ha : a = depot := by
        rw [htr] at htour_head; simp only [List.head?_cons, Option.some.injEq] at htour_head
        exact htour_head
      rw [tourCost_cons, ← htr, ha, htour_concat, pathCost_map_finRange c orbit n]
  have hcost_mtz : mtzObj c x = ∑ i : V, c i (succ i) := by
    rw [mtzObj_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∀ j : V, c i j * (x i j : ℝ) = if j = succ i then c i (succ i) else 0 := by
      intro j; by_cases hj : j = succ i
      · subst hj; simp [hsucc_eq i]
      · have hx0 : x i j = 0 := (h.binary i j).resolve_right fun h1 => hj (hsucc_uniq i j h1)
        simp [hj, hx0]
    simp [hrow]
  rw [hcost_tour, hcost_mtz, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomm : orbit (i.1 + 1) = succ (orbit i.1) :=
    Function.iterate_succ_apply' succ i.1 depot
  dsimp [e]; rw [hcomm]

/-- Every Hamiltonian TSP tour on `V` (`|V| ≥ 2`) induces a feasible MTZ solution with identical
objective cost. -/
theorem isMTZSolution_of_isTSPTour {V : Type*} [Fintype V] {depot : V}
    {tour : List V} (ht : IsTSPTour depot tour) (hn : 2 ≤ Fintype.card V) :
    ∃ (x : V → V → ℕ) (u : V → ℝ),
      IsMTZSolution depot x u ∧ ∀ c : V → V → ℝ, mtzObj c x = tourCost c tour := by
  classical
  let n := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hlen : tour.length = n := ht.2.2
  let f : Fin n → V := fun i => tour[i.1]'(i.2.trans_eq hlen.symm)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff ht.2.1).1 hab), by simp [n]⟩
  let e : Fin n ≃ V := Equiv.ofBijective f hf_bij
  have he0 : e ⟨0, hn_pos⟩ = depot := by
    obtain ⟨rest, hrest⟩ := isTSPTour_head ht; simp [e, f, hrest]
  have hes0 : e.symm depot = ⟨0, hn_pos⟩ := e.symm_apply_eq.2 he0.symm
  let succTour : V → V := fun v => e (e.symm v + ⟨1, by omega⟩)
  have hsucc_inj : Function.Injective succTour := by
    intro i₁ i₂ heq
    have hval := congrArg (fun v => (e.symm v).1) heq
    simp only [succTour, Equiv.symm_apply_apply, Fin.val_add] at hval
    have h1 : (e.symm i₁).1 < n := (e.symm i₁).2
    have h2 : (e.symm i₂).1 < n := (e.symm i₂).2
    have hmod : ∀ a b : ℕ, a < n → b < n → (a + 1) % n = (b + 1) % n → a = b := by
      intro a b ha hb hm
      by_cases ha1 : a + 1 < n <;> by_cases hb1 : b + 1 < n
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hm; omega
      · have hb_eq : b + 1 = n := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hm; omega
      · have ha_eq : a + 1 = n := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hm; omega
      · omega
    exact e.symm.injective (Fin.ext (hmod _ _ h1 h2 hval))
  have hsucc_bij : Function.Bijective succTour :=
    (Fintype.bijective_iff_injective_and_card succTour).2 ⟨hsucc_inj, rfl⟩
  let x : V → V → ℕ := fun i j => if j = succTour i then 1 else 0
  let u : V → ℝ := fun v => ((e.symm v).1 : ℝ)
  have hne_succ : ∀ i : V, i ≠ succTour i := by
    intro i hi
    have hval := congrArg (fun v => (e.symm v).1) hi
    simp only [succTour, Equiv.symm_apply_apply, Fin.val_add] at hval
    have hi_lt : (e.symm i).1 < n := (e.symm i).2
    by_cases hwrap : (e.symm i).1 + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
    · have h_eq : (e.symm i).1 + 1 = n := by omega
      rw [h_eq, Nat.mod_self] at hval; omega
  have hmtz : IsMTZSolution depot x u :=
    { binary := fun i j => by dsimp [x]; split_ifs <;> simp
      no_self_loop := fun i => by dsimp [x]; simp [hne_succ i]
      out_deg := fun i => by dsimp [x]; simp
      in_deg := fun j => by
        obtain ⟨i₀, hi₀⟩ := hsucc_bij.2 j
        have heq : ∀ i : V, x i j = if i = i₀ then 1 else 0 := fun i => by
          dsimp [x]; by_cases hi : i = i₀
          · subst hi; simp [hi₀]
          · have hne : j ≠ succTour i := fun hj => hi (hsucc_inj (hi₀.trans hj)).symm
            simp [hi, hne]
        simp [heq]
      depot_potential := by simp [u, hes0]
      potential_bounds := fun i hi => by
        have hnz : e.symm i ≠ ⟨0, hn_pos⟩ := fun h => hi (e.symm.injective (h.trans hes0.symm))
        have hpos : 0 < (e.symm i).1 := Nat.pos_of_ne_zero (fun h => hnz (Fin.ext h))
        have h1 : (1 : ℝ) ≤ ((e.symm i).1 : ℝ) := by exact_mod_cast hpos
        have h2 : ((e.symm i).1 : ℝ) ≤ (n : ℝ) - 1 := by
          have : ((e.symm i).1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (e.symm i).2
          linarith
        exact ⟨h1, h2⟩
      subtour_elim := fun i hi j hj => by
        by_cases hij : j = succTour i
        · have hx : x i j = 1 := by simp [x, hij]
          have hj_ne0 : e.symm j ≠ ⟨0, hn_pos⟩ := fun h => hj (e.symm.injective (h.trans hes0.symm))
          have hjs : e.symm j = e.symm i + ⟨1, by omega⟩ := by
            have := congrArg e.symm hij; simpa [succTour] using this
          have hsum_lt : (e.symm i).1 + 1 < n := by
            by_contra hge
            have hwrap : (e.symm i).1 + 1 = n := by have := (e.symm i).2; omega
            have hj0 : (e.symm j).1 = 0 := by rw [hjs]; simp [Fin.val_add, hwrap]
            exact hj_ne0 (Fin.ext hj0)
          have hval : (e.symm j).1 = (e.symm i).1 + 1 := by
            rw [hjs, Fin.val_add]; exact Nat.mod_eq_of_lt (by simpa using hsum_lt)
          have hu : u j = u i + 1 := by dsimp [u]; rw [hval]; push_cast; ring
          rw [hx, hu]; simp
        · have hx : x i j = 0 := by simp [x, hij]
          have hjz : e.symm j ≠ ⟨0, hn_pos⟩ := fun h => hj (e.symm.injective (h.trans hes0.symm))
          have hi_ub : u i ≤ (n : ℝ) - 1 := by
            have : ((e.symm i).1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (e.symm i).2
            dsimp [u]; linarith
          have hj_lb : 1 ≤ u j := by
            have hpos : 0 < (e.symm j).1 := Nat.pos_of_ne_zero (fun h => hjz (Fin.ext h))
            dsimp [u]; exact_mod_cast hpos
          rw [hx]; simp; linarith }
  refine ⟨x, u, hmtz, fun c => ?_⟩
  let g : ℕ → V := fun k => e ⟨k % n, Nat.mod_lt k hn_pos⟩
  have hg_lt : ∀ i : Fin n, g i.1 = e i := fun i => by
    dsimp [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
  have hg_n : g n = depot := by dsimp [g]; simp [he0]
  have htour_eq : tour = (List.finRange n).map fun i : Fin n => g i.1 :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [hg_lt ⟨i, hlen ▸ hi⟩, e, f]
  have htour_concat :
      tour ++ [depot] = (List.finRange (n + 1)).map fun i : Fin (n + 1) => g i.1 := by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton]
    simp [htour_eq, Function.comp_def, hg_n]
  have hcost_tour : tourCost c tour = ∑ i : Fin n, c (g i.1) (g (i.1 + 1)) := by
    cases htr : tour with
    | nil => exact absurd htr (isTSPTour_nonempty ht)
    | cons a rest =>
      have ha : a = depot := by
        rw [htr] at ht; have := ht.1; simp only [List.head?_cons, Option.some.injEq] at this
        exact this
      rw [tourCost_cons, ← htr, ha, htour_concat, pathCost_map_finRange c g n]
  have hcost_mtz : mtzObj c x = ∑ i : V, c i (succTour i) := by
    rw [mtzObj_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∀ j : V, c i j * (x i j : ℝ) = if j = succTour i then c i (succTour i) else 0 :=
      fun j => by dsimp [x]; split_ifs with h <;> simp [h]
    simp [hrow]
  rw [hcost_mtz, hcost_tour, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsuc : succTour (e i) = g (i.1 + 1) := by simp [succTour, g, Fin.ext_iff, Fin.val_add]
  rw [hg_lt i, hsuc]

/-- Exact objective-value equivalence between Hamiltonian TSP tours and MTZ solutions for
`|V| ≥ 2`. -/
theorem exists_isTSPTour_eq_mtzObj_iff {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (c : V → V → ℝ) (depot : V) (val : ℝ) :
    (∃ tour : List V, IsTSPTour depot tour ∧ tourCost c tour = val) ↔
      (∃ (x : V → V → ℕ) (u : V → ℝ), IsMTZSolution depot x u ∧ mtzObj c x = val) := by
  constructor
  · rintro ⟨tour, ht, rfl⟩
    obtain ⟨x, u, hmtz, hcost⟩ := isMTZSolution_of_isTSPTour ht hn
    exact ⟨x, u, hmtz, hcost c⟩
  · rintro ⟨x, u, hmtz, rfl⟩
    obtain ⟨tour, ht, hcost⟩ := isTSPTour_of_isMTZSolution hmtz
    exact ⟨tour, ht, hcost c⟩

/-- Every feasible MTZ solution achieves objective value at least `optimalTSPCost`. -/
theorem optimalTSPCost_le_mtzObj {V : Type*} [Fintype V] (c : V → V → ℝ) {depot : V}
    {x : V → V → ℕ} {u : V → ℝ} (h : IsMTZSolution depot x u) :
    optimalTSPCost c depot ≤ mtzObj c x := by
  obtain ⟨tour, ht, hcost⟩ := isTSPTour_of_isMTZSolution h
  rw [← hcost c]; exact optimalTSPCost_le_tourCost c ht

/-- An optimal MTZ solution attaining `optimalTSPCost` exists whenever `|V| ≥ 2`. -/
theorem exists_optimal_isMTZSolution {V : Type*} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (c : V → V → ℝ) (depot : V) :
    ∃ (x : V → V → ℕ) (u : V → ℝ),
      IsMTZSolution depot x u ∧ mtzObj c x = optimalTSPCost c depot := by
  obtain ⟨tour, ht, hcost⟩ := exists_optimal_isTSPTour c depot
  exact (exists_isTSPTour_eq_mtzObj_iff hn c depot (optimalTSPCost c depot)).1 ⟨tour, ht, hcost⟩

/-- Four-vertex witness tour `[0, 1, 2, 3]` on `Fin 4` starting at depot `0`. -/
def mtzWitnessTour : List (Fin 4) := [0, 1, 2, 3]

/-- The witness tour is a valid Hamiltonian TSP tour on `Fin 4`. -/
theorem mtzWitnessTour_isTSPTour : IsTSPTour (0 : Fin 4) mtzWitnessTour := by
  refine ⟨rfl, ?_, rfl⟩; decide

/-- Existence of an MTZ solution on `Fin 4` matching `mtzWitnessTour` in cost. -/
theorem mtzWitness_exists_isMTZSolution (c : Fin 4 → Fin 4 → ℝ) :
    ∃ (x : Fin 4 → Fin 4 → ℕ) (u : Fin 4 → ℝ),
      IsMTZSolution (0 : Fin 4) x u ∧ mtzObj c x = tourCost c mtzWitnessTour := by
  obtain ⟨x, u, hmtz, hcost⟩ := isMTZSolution_of_isTSPTour mtzWitnessTour_isTSPTour (by decide)
  exact ⟨x, u, hmtz, hcost c⟩

end MTZFormulation

section HierarchicalPatching

/-- Finite set of option-lifted delivery stops belonging to zone `z`. -/
def zoneStops {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) (z : Z) : Finset (Option S) :=
  (Finset.univ.filter fun s : S => zoneOf s = z).image some

/-- Definitional unfolding of `zoneStops`. -/
lemma zoneStops_def {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) (z : Z) :
    zoneStops zoneOf z = (Finset.univ.filter fun s : S => zoneOf s = z).image some :=
  rfl

/-- Membership characterization for `zoneStops`. -/
lemma mem_zoneStops_iff {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {z : Z} {v : Option S} :
    v ∈ zoneStops zoneOf z ↔ ∃ s : S, zoneOf s = z ∧ v = some s := by
  simp only [zoneStops, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩

/-- A lifted stop `some s` belongs to `zoneStops zoneOf z` if and only if `zoneOf s = z`. -/
@[simp]
lemma some_mem_zoneStops_iff {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {z : Z} {s : S} :
    some s ∈ zoneStops zoneOf z ↔ zoneOf s = z := by
  simp [mem_zoneStops_iff]

/-- The depot station `none` never belongs to any zone's delivery stops. -/
@[simp]
lemma none_notMem_zoneStops {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) (z : Z) : (none : Option S) ∉ zoneStops zoneOf z := by
  simp [mem_zoneStops_iff]

/-- Iterative patching of within-zone OTSP paths starting from `start`: each local path `p`
drops its guide endpoint via `p.dropLast` and its starting vertex via `.tail`, concatenating the
interior zone stops after `start`. -/
def patchOTSPPaths {V : Type*} (start : V) (paths : List (List V)) : List V :=
  start :: (paths.flatMap fun p => p.dropLast.tail)

/-- Definitional unfolding of `patchOTSPPaths`. -/
lemma patchOTSPPaths_def {V : Type*} (start : V) (paths : List (List V)) :
    patchOTSPPaths start paths = start :: (paths.flatMap fun p => p.dropLast.tail) :=
  rfl

/-- Equivalence between `patchOTSPPaths` and left-folding step-by-step path appending. -/
theorem patchOTSPPaths_eq_foldl {V : Type*} (start : V) (paths : List (List V)) :
    patchOTSPPaths start paths = paths.foldl (fun acc p => acc ++ p.dropLast.tail) [start] := by
  have hfold : ∀ (init : List V) (qs : List (List V)),
      qs.foldl (fun acc q => acc ++ q.dropLast.tail) init =
        init ++ (qs.flatMap fun q => q.dropLast.tail) := by
    intro init qs
    induction qs generalizing init with
    | nil => simp
    | cons q qs' ihq =>
      simp only [List.foldl_cons, List.flatMap_cons]
      rw [ihq (init ++ q.dropLast.tail), List.append_assoc]
  rw [hfold]; rfl

/-- Extracted sequence of delivery stops (in `S`) from a list of patched local OTSP paths. -/
def patchedDeliveryStops {S : Type*} (paths : List (List (Option S))) : List S :=
  (paths.flatMap fun p => p.dropLast.tail).filterMap id

/-- Definitional unfolding of `patchedDeliveryStops`. -/
lemma patchedDeliveryStops_def {S : Type*} (paths : List (List (Option S))) :
    patchedDeliveryStops paths = (paths.flatMap fun p => p.dropLast.tail).filterMap id :=
  rfl

/-- Edge penalty from the last delivery stop of a local OTSP path `p` to its trailing guide
endpoint, returning `0` if `p` has length less than `2`. -/
def patchBridgePenalty {V : Type*} (c : V → V → ℝ) (p : List V) : ℝ :=
  match p.dropLast.getLast?, p.getLast? with
  | some u, some v => c u v
  | _, _ => 0

/-- Definitional unfolding of `patchBridgePenalty`. -/
lemma patchBridgePenalty_def {V : Type*} (c : V → V → ℝ) (p : List V) :
    patchBridgePenalty c p =
      match p.dropLast.getLast?, p.getLast? with
      | some u, some v => c u v
      | _, _ => 0 :=
  rfl

private lemma getLast?_cons_append_mid {V : Type*} (prev : V) {mid : List V} (hmid : mid ≠ []) :
    (prev :: mid).getLast? = some (mid.getLast hmid) := by
  cases mid with
  | nil => exact absurd rfl hmid
  | cons x xs => rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hmid]

/-- On a path `prev :: mid ++ [guide]` with nonempty `mid`, `patchBridgePenalty` equals the edge
cost from `mid.getLast` to `guide`. -/
lemma patchBridgePenalty_cons_append_singleton {V : Type*} (c : V → V → ℝ) (prev guide : V)
    {mid : List V} (hmid : mid ≠ []) :
    patchBridgePenalty c (prev :: mid ++ [guide]) = c (mid.getLast hmid) guide := by
  have hdrop : (prev :: mid ++ [guide]).dropLast = prev :: mid := by
    have : prev :: mid ++ [guide] = (prev :: mid) ++ [guide] := rfl
    rw [this, List.dropLast_concat]
  have hlast : (prev :: mid ++ [guide]).getLast? = some guide := by
    have : prev :: mid ++ [guide] = (prev :: mid) ++ [guide] := rfl
    rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp
  rw [patchBridgePenalty_def, hdrop, getLast?_cons_append_mid prev hmid, hlast]

/-- Inductive chain specification for iterative within-zone OTSP patching across a zone sequence
`zones`: each intermediate zone solves a fixed-endpoint OTSP to a guide stop `some g` in the next
zone, and the final zone returns to the station `none`. -/
inductive IsOTSPPatchChain {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) : Option S → List Z → List (List (Option S)) → Prop
  | single (prev : Option S) (z : Z) (p : List (Option S)) :
      (∃ s : S, zoneOf s = z) →
      (prev = none ∨ ∃ s : S, prev = some s ∧ zoneOf s ≠ z) →
      (∃ mid : List (Option S), p = prev :: mid ++ [none] ∧ mid.Nodup ∧
        ∀ v, v ∈ mid ↔ v ∈ zoneStops zoneOf z) →
      IsOTSPPatchChain zoneOf prev [z] [p]
  | cons (prev : Option S) (z z' : Z) (zs : List Z) (p : List (Option S))
      (ps : List (List (Option S))) (g lastStop : S) :
      (∃ s : S, zoneOf s = z) →
      z ∉ z' :: zs →
      zoneOf g = z' →
      IsFixedOTSP prev (some g) (zoneStops zoneOf z) p →
      p.dropLast.getLast? = some (some lastStop) →
      IsOTSPPatchChain zoneOf (some lastStop) (z' :: zs) ps →
      IsOTSPPatchChain zoneOf prev (z :: z' :: zs) (p :: ps)

/-- Every zone sequence and path list in `IsOTSPPatchChain` is nonempty and has equal length. -/
theorem isOTSPPatchChain_length {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) :
    zones ≠ [] ∧ paths ≠ [] ∧ paths.length = zones.length := by
  induction h with
  | single => exact ⟨by simp, by simp, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih with ⟨_, _, hlen⟩; exact ⟨by simp, by simp, by simp [hlen]⟩

/-- The zone sequence in `IsOTSPPatchChain` contains no duplicate zones. -/
theorem isOTSPPatchChain_zones_nodup {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) : zones.Nodup := by
  induction h with
  | single => simp
  | cons _ z z' zs _ _ _ _ _ hnotin _ _ _ _ ih => exact List.nodup_cons.2 ⟨hnotin, ih⟩

/-- Every zone occurring in `IsOTSPPatchChain` contains at least one delivery stop. -/
theorem isOTSPPatchChain_zones_nonempty {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) :
    ∀ z ∈ zones, ∃ s : S, zoneOf s = z := by
  induction h with
  | single _ z _ hz _ _ => intro w hw; simp only [List.mem_singleton] at hw; exact hw ▸ hz
  | cons _ z z' zs _ _ _ _ hz _ _ _ _ _ ih =>
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw'
    · exact hz
    · exact ih w hw'

/-- When `zones` has at least two zones, every step of `IsOTSPPatchChain` satisfies
`IsFixedOTSP`. -/
theorem isOTSPPatchChain_steps_isFixedOTSP {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) (htwo : 2 ≤ zones.length) :
    ∀ (r : Fin paths.length) (hrz : r.1 < zones.length),
      ∃ prev_r guide_r : Option S,
        IsFixedOTSP prev_r guide_r (zoneStops zoneOf zones[r.1]) paths[r.1] := by
  induction h with
  | single => simp at htwo
  | cons prev z z' zs p ps g lastStop _ _ _ hfix _ htail ih =>
    intro r hrz
    rcases r with ⟨r, hr⟩
    cases r with
    | zero => exact ⟨prev, some g, hfix⟩
    | succ r' =>
      cases htail with
      | single _ _ p_last hz_last hprev_last hmid_last =>
        cases r' with
        | zero =>
          rcases hprev_last with hnone | ⟨s0, hs0, hne0⟩
          · exact absurd hnone (Option.some_ne_none _)
          · have hs0' : s0 = lastStop := Option.some.inj hs0.symm
            subst hs0'
            rcases hmid_last with ⟨mid, rfl, hnodup, hmem⟩
            have hfixed : IsFixedOTSP (some s0) none (zoneStops zoneOf z')
                (some s0 :: mid ++ [none]) :=
              (isFixedOTSP_iff_exists_mid (some s0) none (zoneStops zoneOf z') _).2
                ⟨by simp [hne0], by simp, Option.some_ne_none s0, mid, rfl, hnodup, hmem⟩
            exact ⟨some s0, none, hfixed⟩
        | succ k => simp at hr
      | cons _ _ z3 zs2 p2 ps2 g2 ls2 hz2 hnd2 hg2 hfix2 hdrop2 htail2 =>
        have hr' : r' < (p2 :: ps2).length := by simp only [List.length_cons] at hr ⊢; omega
        have hrz' : r' < (z' :: z3 :: zs2).length := by
          simp only [List.length_cons] at hrz ⊢; omega
        exact ih (by simp) ⟨r', hr'⟩ hrz'

private lemma patch_flatMap_invariants {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) :
    (paths.flatMap fun p => p.dropLast.tail).Nodup ∧
    (∀ v : Option S, v ∈ (paths.flatMap fun p => p.dropLast.tail) ↔
      ∃ s : S, zoneOf s ∈ zones ∧ v = some s) := by
  induction h with
  | single prev z p _ _ hmid =>
    rcases hmid with ⟨mid, rfl, hnodup, hmem⟩
    have hdrop : (prev :: mid ++ [none]).dropLast.tail = mid := by
      have : prev :: mid ++ [none] = (prev :: mid) ++ [none] := rfl
      rw [this, List.dropLast_concat, List.tail_cons]
    simp only [List.flatMap_singleton, hdrop]
    refine ⟨hnodup, fun v => ?_⟩
    rw [hmem v, mem_zoneStops_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, by simp [hs], rfl⟩
    · rintro ⟨s, hs, rfl⟩; simp only [List.mem_singleton] at hs; exact ⟨s, hs, rfl⟩
  | cons prev z z' zs p ps g lastStop _ hnotin _ hfix _ _ ih =>
    obtain ⟨_, _, _, mid, hp, hnodup, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hfix
    have hdrop : p.dropLast.tail = mid := by
      rw [hp]
      have : prev :: mid ++ [some g] = (prev :: mid) ++ [some g] := rfl
      rw [this, List.dropLast_concat, List.tail_cons]
    rcases ih with ⟨ih_nodup, ih_mem⟩
    rw [List.flatMap_cons, hdrop]
    refine ⟨List.nodup_append.2 ⟨hnodup, ih_nodup, ?_⟩, fun v => ?_⟩
    · intro a ha b hb hab
      subst hab
      rcases (mem_zoneStops_iff.1 ((hmem a).1 ha)) with ⟨s₁, hs₁, rfl⟩
      rcases (ih_mem (some s₁)).1 hb with ⟨s₂, hs₂, heq⟩
      exact hnotin (hs₁ ▸ (Option.some.inj heq) ▸ hs₂)
    · rw [List.mem_append, hmem v, mem_zoneStops_iff, ih_mem v]
      constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨s, hs ▸ List.mem_cons_self, rfl⟩
        · exact ⟨s, List.mem_cons_of_mem _ hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        rcases List.mem_cons.1 hs with rfl | hs'
        · exact Or.inl ⟨s, rfl, rfl⟩
        · exact Or.inr ⟨s, hs', rfl⟩

/-- The patched route `patchOTSPPaths none paths` starts at the station `none`, visits no vertex
twice, and covers `{none}` together with all delivery stops whose zones lie in `zones`. -/
theorem patchOTSPPaths_covers {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf none zones paths) :
    (patchOTSPPaths none paths).head? = some none ∧
    (patchOTSPPaths none paths).Nodup ∧
    ∀ v : Option S, v ∈ patchOTSPPaths none paths ↔
      v = none ∨ ∃ s : S, zoneOf s ∈ zones ∧ v = some s := by
  obtain ⟨hnodup, hmem⟩ := patch_flatMap_invariants h
  refine ⟨rfl, List.nodup_cons.2 ⟨?_, hnodup⟩, fun v => ?_⟩
  · intro hnone
    rcases (hmem none).1 hnone with ⟨s, _, hs⟩
    exact absurd hs.symm (Option.some_ne_none s)
  · simp [patchOTSPPaths, hmem v]

/-- When `zones` covers all delivery stops of `S`, `patchOTSPPaths none paths` is a valid
Hamiltonian TSP tour on `Option S` anchored at station `none`. -/
theorem patchOTSPPaths_isTSPTour {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf none zones paths)
    (hcover : ∀ s : S, zoneOf s ∈ zones) :
    IsTSPTour (none : Option S) (patchOTSPPaths none paths) := by
  obtain ⟨hhead, hnodup, hmem⟩ := patchOTSPPaths_covers h
  refine (isTSPTour_iff_forall_mem none (patchOTSPPaths none paths)).2 ⟨hhead, hnodup, ?_⟩
  intro v; rw [hmem v]
  cases v with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨s, hcover s, rfl⟩

private lemma runLengthEncode_flatten_replicate {Z : Type*} [DecidableEq Z] :
    ∀ blocks : List (Z × ℕ),
      (∀ b ∈ blocks, 0 < b.2) →
      (blocks.map Prod.fst).Nodup →
      runLengthEncode ((blocks.map fun b => List.replicate b.2 b.1).flatten) = blocks
  | [], _, _ => rfl
  | [b], hpos, _ => by simp [runLengthEncode_replicate b.1 (hpos b List.mem_cons_self)]
  | b₁ :: b₂ :: bs, hpos, hnodup => by
    have hb₁ : 0 < b₁.2 := hpos b₁ List.mem_cons_self
    have hb₂ : 0 < b₂.2 := hpos b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hne : b₁.1 ≠ b₂.1 := by
      simp only [List.map_cons, List.nodup_cons] at hnodup
      intro heq; exact hnodup.1 (heq ▸ List.mem_cons_self)
    have hnd2 : ((b₂ :: bs).map Prod.fst).Nodup := by
      simp only [List.map_cons] at hnodup; exact (List.nodup_cons.1 hnodup).2
    have ih := runLengthEncode_flatten_replicate (b₂ :: bs)
      (fun b hb => hpos b (List.mem_cons_of_mem _ hb)) hnd2
    have hflat_head :
        ((List.replicate b₂.2 b₂.1 ::
          (bs.map fun b => List.replicate b.2 b.1)).flatten).head? = some b₂.1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb₂.ne'
      simp [hm, List.replicate_succ]
    have hrep_last : (List.replicate b₁.2 b₁.1).getLast? = some b₁.1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb₁.ne'
      have hlast : ∀ k, (List.replicate (k + 1) b₁.1).getLast? = some b₁.1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => simpa [List.replicate_succ] using ihk
      simpa [hm] using hlast m
    rw [List.map_cons, List.flatten_cons, runLengthEncode_append]
    · rw [runLengthEncode_replicate b₁.1 hb₁, ih]; rfl
    · intro x hx y hy
      rw [hrep_last] at hx; rw [List.map_cons, hflat_head] at hy
      cases hx; cases hy; exact hne

private lemma map_zoneOf_filterMap {S Z : Type*} (zoneOf : S → Z) (z : Z) :
    ∀ l : List (Option S),
      (∀ v ∈ l, ∃ s : S, zoneOf s = z ∧ v = some s) →
      (l.filterMap id).map zoneOf = List.replicate l.length z
  | [], _ => rfl
  | v :: ls, hl => by
    rcases hl v List.mem_cons_self with ⟨s, hs, rfl⟩
    dsimp only [List.filterMap_cons, id_eq, List.length_cons]
    rw [List.map_cons, List.replicate_succ, hs,
      map_zoneOf_filterMap zoneOf z ls (fun w hw => hl w (List.mem_cons_of_mem _ hw))]

private lemma patchedDeliveryStops_blocks {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {prev : Option S} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf prev zones paths) :
    ∃ blocks : List (Z × ℕ),
      blocks.map Prod.fst = zones ∧
      (∀ b ∈ blocks, 0 < b.2) ∧
      (patchedDeliveryStops paths).map zoneOf =
        (blocks.map fun b => List.replicate b.2 b.1).flatten := by
  induction h with
  | single prev z p hz _ hmid =>
    rcases hz with ⟨s₀, hs₀⟩
    rcases hmid with ⟨mid, rfl, _, hmem⟩
    have hdrop : (prev :: mid ++ [none]).dropLast.tail = mid := by
      have : prev :: mid ++ [none] = (prev :: mid) ++ [none] := rfl
      rw [this, List.dropLast_concat, List.tail_cons]
    have hmid_ne : mid ≠ [] :=
      List.ne_nil_of_mem ((hmem (some s₀)).2 (mem_zoneStops_iff.2 ⟨s₀, hs₀, rfl⟩))
    have hzone_eq := map_zoneOf_filterMap zoneOf z mid
      (fun v hv => mem_zoneStops_iff.1 ((hmem v).1 hv))
    refine ⟨[(z, mid.length)], rfl, ?_, ?_⟩
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      exact List.length_pos_of_ne_nil hmid_ne
    · rw [patchedDeliveryStops_def, List.flatMap_singleton, hdrop, hzone_eq]; simp
  | cons prev z z' zs p ps g lastStop hz _ _ hfix _ _ ih =>
    rcases hz with ⟨s₀, hs₀⟩
    obtain ⟨_, _, _, mid, hp, _, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hfix
    have hdrop : p.dropLast.tail = mid := by
      rw [hp]
      have : prev :: mid ++ [some g] = (prev :: mid) ++ [some g] := rfl
      rw [this, List.dropLast_concat, List.tail_cons]
    have hmid_ne : mid ≠ [] :=
      List.ne_nil_of_mem ((hmem (some s₀)).2 (mem_zoneStops_iff.2 ⟨s₀, hs₀, rfl⟩))
    have hzone_eq := map_zoneOf_filterMap zoneOf z mid
      (fun v hv => mem_zoneStops_iff.1 ((hmem v).1 hv))
    rcases ih with ⟨blocks, hfst, hpos, hflat⟩
    refine ⟨(z, mid.length) :: blocks, by simp [hfst], ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact List.length_pos_of_ne_nil hmid_ne
      · exact hpos b hb'
    · rw [patchedDeliveryStops, List.flatMap_cons, hdrop, List.filterMap_append, List.map_append,
        hzone_eq, List.map_cons, List.flatten_cons]
      simpa [patchedDeliveryStops] using congrArg (List.replicate mid.length z ++ ·) hflat

/-- Extracting the reduced zone sequence via `toZoneSeq` from the patched delivery stops recovers
`zones` identically (zero zone revisitations). -/
theorem toZoneSeq_patchOTSPPaths_eq {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf none zones paths) :
    toZoneSeq ((patchedDeliveryStops paths).map zoneOf) = zones := by
  rcases patchedDeliveryStops_blocks h with ⟨blocks, hfst, hpos, hflat⟩
  have hnodup : (blocks.map Prod.fst).Nodup := hfst ▸ isOTSPPatchChain_zones_nodup h
  have henc := runLengthEncode_flatten_replicate blocks hpos hnodup
  rw [hflat, toZoneSeq_def, henc, dedupRuns_of_nodup hnodup, hfst]

/-- The tail of `patchOTSPPaths none paths` equals the option-lifted patched delivery stops. -/
theorem map_some_patchedDeliveryStops {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    {zoneOf : S → Z} {zones : List Z} {paths : List (List (Option S))}
    (h : IsOTSPPatchChain zoneOf none zones paths) :
    (patchedDeliveryStops paths).map some = (patchOTSPPaths none paths).tail := by
  obtain ⟨_, hmem⟩ := patch_flatMap_invariants h
  have hmap : ∀ l : List (Option S),
      (∀ v ∈ l, ∃ s : S, v = some s) → (l.filterMap id).map some = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons v ls ihl =>
      rcases hl v List.mem_cons_self with ⟨s, rfl⟩
      dsimp only [List.filterMap_cons, id_eq]
      rw [List.map_cons, ihl (fun w hw => hl w (List.mem_cons_of_mem _ hw))]
  rw [patchedDeliveryStops_def, patchOTSPPaths_def, List.tail_cons]
  exact hmap _ fun v hv => by rcases (hmem v).1 hv with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

private lemma sum_pathCost_isOTSPPatchChain_aux {S Z : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq Z] (c : Option S → Option S → ℝ) {zoneOf : S → Z} :
    ∀ {prev : Option S} {zones : List Z} {paths : List (List (Option S))},
      IsOTSPPatchChain zoneOf prev zones paths →
      (paths.map (pathCost c)).sum =
        pathCost c (patchOTSPPaths prev paths ++ [none]) +
          (paths.dropLast.map (patchBridgePenalty c)).sum
  | prev, [z], [p], IsOTSPPatchChain.single _ _ _ _ _ hmid => by
    rcases hmid with ⟨mid, rfl, _, _⟩
    have hdrop : (prev :: mid ++ [none]).dropLast.tail = mid := by
      have : prev :: mid ++ [none] = (prev :: mid) ++ [none] := rfl
      rw [this, List.dropLast_concat, List.tail_cons]
    rw [List.map_singleton, List.sum_singleton, List.dropLast_singleton, List.map_nil,
      List.sum_nil, add_zero, patchOTSPPaths_def, List.flatMap_singleton, hdrop]
  | prev, z :: z' :: zs, p :: ps,
      IsOTSPPatchChain.cons _ _ _ _ _ _ g lastStop hz _ _ hfix hdrop htail => by
    have ih := sum_pathCost_isOTSPPatchChain_aux c htail
    rcases hz with ⟨s₀, hs₀⟩
    obtain ⟨_, _, _, mid, hp, _, hmem⟩ := (isFixedOTSP_iff_exists_mid _ _ _ p).1 hfix
    have hmid_ne : mid ≠ [] :=
      List.ne_nil_of_mem ((hmem (some s₀)).2 (mem_zoneStops_iff.2 ⟨s₀, hs₀, rfl⟩))
    have hp_drop : p.dropLast = prev :: mid := by
      rw [hp]; have : prev :: mid ++ [some g] = (prev :: mid) ++ [some g] := rfl
      rw [this, List.dropLast_concat]
    have hp_drop_tail : p.dropLast.tail = mid := by rw [hp_drop, List.tail_cons]
    have hlast_eq : mid.getLast hmid_ne = some lastStop := by
      rw [hp_drop, getLast?_cons_append_mid prev hmid_ne] at hdrop
      exact Option.some.inj hdrop
    have hps_ne : ps ≠ [] := (isOTSPPatchChain_length htail).2.1
    have hp_cost : pathCost c p = pathCost c (prev :: mid) + patchBridgePenalty c p := by
      rw [hp, patchBridgePenalty_cons_append_singleton c prev (some g) hmid_ne,
        pathCost_concat c (List.cons_ne_nil prev mid) (some g), List.getLast_cons hmid_ne]
    have hpatch_cost :
        pathCost c (patchOTSPPaths prev (p :: ps) ++ [none]) =
          pathCost c (prev :: mid) + pathCost c (patchOTSPPaths (some lastStop) ps ++ [none]) := by
      have hl₁_last : (prev :: mid).getLast (List.cons_ne_nil prev mid) = some lastStop := by
        rw [List.getLast_cons hmid_ne, hlast_eq]
      have hsplit : patchOTSPPaths prev (p :: ps) ++ [none] =
          (prev :: mid) ++ ((ps.flatMap fun q => q.dropLast.tail) ++ [none]) := by
        simp [patchOTSPPaths, hp_drop_tail, List.append_assoc]
      rw [hsplit, pathCost_append_left c (List.cons_ne_nil prev mid), hl₁_last]; rfl
    have hdrop_ps : (p :: ps).dropLast = p :: ps.dropLast := List.dropLast_cons_of_ne_nil hps_ne
    rw [List.map_cons, List.sum_cons, ih, hp_cost, hpatch_cost, hdrop_ps, List.map_cons,
      List.sum_cons]
    ring

/-- Exact telescoping cost identity: the sum of the local within-zone fixed-endpoint OTSP costs
equals the patched tour cost plus the sum of the `|zones| - 1` inter-zone bridge-edge costs. -/
theorem sum_pathCost_isOTSPPatchChain {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (c : Option S → Option S → ℝ) {zoneOf : S → Z} {zones : List Z}
    {paths : List (List (Option S))} (h : IsOTSPPatchChain zoneOf none zones paths) :
    (paths.map (pathCost c)).sum =
      tourCost c (patchOTSPPaths none paths) + (paths.dropLast.map (patchBridgePenalty c)).sum := by
  have haux := sum_pathCost_isOTSPPatchChain_aux c h
  have htour : pathCost c (patchOTSPPaths none paths ++ [none]) =
      tourCost c (patchOTSPPaths none paths) := by
    rw [patchOTSPPaths_def, tourCost_cons]
  rwa [htour] at haux

/-- Indexed form of the telescoping cost identity over `r : Fin (paths.length - 1)`. -/
theorem sum_pathCost_isOTSPPatchChain_fin {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (c : Option S → Option S → ℝ) {zoneOf : S → Z} {zones : List Z}
    {paths : List (List (Option S))} (h : IsOTSPPatchChain zoneOf none zones paths) :
    (paths.map (pathCost c)).sum =
      tourCost c (patchOTSPPaths none paths) +
        ∑ r : Fin (paths.length - 1), patchBridgePenalty c paths[r.1] := by
  have hsum_drop : (paths.dropLast.map (patchBridgePenalty c)).sum =
      ∑ r : Fin (paths.length - 1), patchBridgePenalty c paths[r.1] := by
    rw [← List.sum_ofFn]; congr 1
    refine List.ext_getElem (by simp) fun i hi _ => by simp [List.getElem_dropLast]
  rw [← hsum_drop]; exact sum_pathCost_isOTSPPatchChain c h

/-- The patched tour cost is always an upper bound on the full-route optimal TSP cost. -/
theorem optimalTSPCost_le_patchedTourCost {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (c : Option S → Option S → ℝ) {zoneOf : S → Z} {zones : List Z}
    {paths : List (List (Option S))} (h : IsOTSPPatchChain zoneOf none zones paths)
    (hcover : ∀ s : S, zoneOf s ∈ zones) :
    optimalTSPCost c (none : Option S) ≤ tourCost c (patchOTSPPaths none paths) :=
  optimalTSPCost_le_tourCost c (patchOTSPPaths_isTSPTour h hcover)

private lemma exists_isOTSPPatchChain_aux {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) :
    ∀ (zones : List Z) (prev : Option S),
      zones ≠ [] →
      zones.Nodup →
      (∀ z ∈ zones, ∃ s : S, zoneOf s = z) →
      (prev = none ∨ ∃ s : S, prev = some s ∧ zoneOf s ∉ zones) →
      ∃ paths : List (List (Option S)), IsOTSPPatchChain zoneOf prev zones paths
  | [], _, hne, _, _, _ => absurd rfl hne
  | [z], prev, _, _, hz_ne, hprev => by
    classical
    have hz : ∃ s : S, zoneOf s = z := hz_ne z List.mem_cons_self
    let mid : List (Option S) := (zoneStops zoneOf z).toList
    have hprev' : prev = none ∨ ∃ s : S, prev = some s ∧ zoneOf s ≠ z := by
      rcases hprev with rfl | ⟨s, rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, rfl, fun heq => hnot (heq ▸ List.mem_cons_self)⟩
    exact ⟨[prev :: mid ++ [none]], IsOTSPPatchChain.single prev z _ hz hprev'
      ⟨mid, rfl, Finset.nodup_toList _, fun v => Finset.mem_toList⟩⟩
  | z :: z' :: zs, prev, _, hnodup, hz_ne, hprev => by
    classical
    rcases hz_ne z List.mem_cons_self with ⟨s₀, hs₀⟩
    rcases hz_ne z' (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨g, hg⟩
    rw [List.nodup_cons] at hnodup
    let mid : List (Option S) := (zoneStops zoneOf z).toList
    have hmid_mem : ∀ v, v ∈ mid ↔ v ∈ zoneStops zoneOf z := fun v => Finset.mem_toList
    have hmid_ne : mid ≠ [] :=
      List.ne_nil_of_mem ((hmid_mem _).2 (mem_zoneStops_iff.2 ⟨s₀, hs₀, rfl⟩))
    have hprev_not : prev ∉ zoneStops zoneOf z := by
      rcases hprev with rfl | ⟨s, rfl, hnot⟩
      · simp
      · intro hmem; rcases mem_zoneStops_iff.1 hmem with ⟨s', hs', heq⟩
        exact hnot ((Option.some.inj heq) ▸ hs' ▸ List.mem_cons_self)
    have hg_not : some g ∉ zoneStops zoneOf z := by
      intro hmem; rcases mem_zoneStops_iff.1 hmem with ⟨s', hs', heq⟩
      exact hnodup.1 ((hg.symm.trans ((Option.some.inj heq) ▸ hs')) ▸ List.mem_cons_self)
    have hpg_ne : prev ≠ some g := by
      rcases hprev with rfl | ⟨s, rfl, hnot⟩
      · exact fun hc => Option.some_ne_none g hc.symm
      · intro heq
        exact hnot ((Option.some.inj heq) ▸ hg ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    let p : List (Option S) := prev :: mid ++ [some g]
    have hfix : IsFixedOTSP prev (some g) (zoneStops zoneOf z) p :=
      (isFixedOTSP_iff_exists_mid prev (some g) (zoneStops zoneOf z) p).2
        ⟨hprev_not, hg_not, hpg_ne, mid, rfl, Finset.nodup_toList _, hmid_mem⟩
    rcases mem_zoneStops_iff.1 ((hmid_mem (mid.getLast hmid_ne)).1 (List.getLast_mem hmid_ne))
      with ⟨lastStop, hlast_zone, hlast_eq⟩
    have hp_drop : p.dropLast.getLast? = some (some lastStop) := by
      have : p = (prev :: mid) ++ [some g] := rfl
      rw [this, List.dropLast_concat, getLast?_cons_append_mid prev hmid_ne, hlast_eq]
    obtain ⟨ps, hps⟩ := exists_isOTSPPatchChain_aux zoneOf (z' :: zs) (some lastStop)
      (List.cons_ne_nil _ _) hnodup.2 (fun w hw => hz_ne w (List.mem_cons_of_mem _ hw))
      (Or.inr ⟨lastStop, rfl, fun hmem => hnodup.1 (hlast_zone ▸ hmem)⟩)
    exact ⟨p :: ps, IsOTSPPatchChain.cons prev z z' zs p ps g lastStop
      ⟨s₀, hs₀⟩ hnodup.1 hg hfix hp_drop hps⟩

/-- For any nonempty duplicate-free zone sequence whose zones are nonempty, there exists a valid
iterative OTSP patch chain. -/
theorem exists_isOTSPPatchChain {S Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq Z]
    (zoneOf : S → Z) {zones : List Z} (hne : zones ≠ []) (hnodup : zones.Nodup)
    (hz : ∀ z ∈ zones, ∃ s : S, zoneOf s = z) :
    ∃ paths : List (List (Option S)), IsOTSPPatchChain zoneOf none zones paths :=
  exists_isOTSPPatchChain_aux zoneOf zones none hne hnodup hz (Or.inl rfl)

/-- Zone assignment for a 2-zone, 4-stop witness route over `Fin 4` and `Fin 2`. -/
def patchWitnessZoneOf : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Two-step local OTSP paths `[p₀, p₁]` for the 2-zone witness: zone `0` uses `some 2` as guide
stop and zone `1` returns to station `none`. -/
def patchWitnessPaths : List (List (Option (Fin 4))) :=
  [ [none, some 0, some 1, some 2],
    [some 1, some 2, some 3, none] ]

/-- The 2-zone witness paths satisfy `IsOTSPPatchChain`. -/
theorem patchWitness_isChain :
    IsOTSPPatchChain patchWitnessZoneOf none ([0, 1] : List (Fin 2)) patchWitnessPaths := by
  have hfix0 : IsFixedOTSP (none : Option (Fin 4)) (some 2)
      (zoneStops patchWitnessZoneOf 0) [none, some 0, some 1, some 2] := by
    refine (isFixedOTSP_iff_exists_mid none (some 2) _ _).2 ?_
    refine ⟨by simp, by simp [patchWitnessZoneOf], (Option.some_ne_none 2).symm,
      [some 0, some 1], rfl, by decide, fun v => ?_⟩
    rcases v with _ | s <;> [simp; fin_cases s <;> simp [patchWitnessZoneOf]]
  have hsingle : IsOTSPPatchChain patchWitnessZoneOf (some 1) ([1] : List (Fin 2))
      [[some 1, some 2, some 3, none]] := by
    refine IsOTSPPatchChain.single (some 1) 1 [some 1, some 2, some 3, none] ⟨2, rfl⟩
      (Or.inr ⟨1, rfl, by decide⟩) ⟨[some 2, some 3], rfl, by decide, fun v => ?_⟩
    rcases v with _ | s <;> [simp; fin_cases s <;> simp [patchWitnessZoneOf]]
  exact IsOTSPPatchChain.cons none 0 1 [] [none, some 0, some 1, some 2]
    [[some 1, some 2, some 3, none]] 2 1 ⟨0, rfl⟩ (by decide) rfl hfix0 rfl hsingle

/-- The patched witness tour is a valid Hamiltonian TSP tour, preserves the zone sequence `[0, 1]`,
and satisfies the exact telescoping identity. -/
theorem patchWitness_properties (c : Option (Fin 4) → Option (Fin 4) → ℝ) :
    IsTSPTour (none : Option (Fin 4)) (patchOTSPPaths none patchWitnessPaths) ∧
    toZoneSeq ((patchedDeliveryStops patchWitnessPaths).map patchWitnessZoneOf) = [0, 1] ∧
    (patchWitnessPaths.map (pathCost c)).sum =
      tourCost c (patchOTSPPaths none patchWitnessPaths) + c (some 1) (some 2) := by
  refine ⟨patchOTSPPaths_isTSPTour patchWitness_isChain (fun s => by fin_cases s <;> decide),
    toZoneSeq_patchOTSPPaths_eq patchWitness_isChain, ?_⟩
  have htel := sum_pathCost_isOTSPPatchChain c patchWitness_isChain
  simpa [patchWitnessPaths, patchBridgePenalty] using htel

end HierarchicalPatching

section SharpnessWitness

/-- Four-point planar Euclidean configuration illustrating why free-endpoint OTSPs can place the
guide stop in the interior: `0` is the station at `(0, 0)`, `{1, 2}` is Zone A at `(1, 0)` and
`(3, 0)`, and `3` is the Zone B guide stop at `(2, 0)`. -/
noncomputable def sharpPts : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[3, 0]
  | 3 => !₂[2, 0]

/-- Euclidean edge cost on the four-point configuration `sharpPts`. -/
noncomputable def sharpCost (i j : Fin 4) : ℝ :=
  dist (sharpPts i) (sharpPts j)

private def sharpX : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

private lemma sharpPts_fst (i : Fin 4) : sharpPts i 0 = sharpX i := by
  fin_cases i <;> simp [sharpPts, sharpX]

private lemma abs_sharpX_sub_le (i j : Fin 4) : |sharpX j - sharpX i| ≤ sharpCost i j := by
  rw [← sharpPts_fst i, ← sharpPts_fst j, sharpCost, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h1 : 0 ≤ dist (sharpPts i 1) (sharpPts j 1) ^ 2 := sq_nonneg _
  have hsqrt : dist (sharpPts i 0) (sharpPts j 0) ≤
      √(dist (sharpPts i 0) (sharpPts j 0) ^ 2 + dist (sharpPts i 1) (sharpPts j 1) ^ 2) := by
    calc
      dist (sharpPts i 0) (sharpPts j 0) = √(dist (sharpPts i 0) (sharpPts j 0) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(dist (sharpPts i 0) (sharpPts j 0) ^ 2 + dist (sharpPts i 1) (sharpPts j 1) ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right h1)
  simpa [Real.dist_eq, abs_sub_comm] using hsqrt

private lemma abs_sharpX_sub_le_pathCost :
    ∀ {q : List (Fin 4)} (hq : q ≠ []),
      |sharpX (q.getLast hq) - sharpX (q.head hq)| ≤ pathCost sharpCost q
  | [], hq => absurd rfl hq
  | [a], _ => by simp
  | a :: b :: rest, _ => by
    have ih := abs_sharpX_sub_le_pathCost (List.cons_ne_nil b rest)
    have htri : |sharpX ((a :: b :: rest).getLast (List.cons_ne_nil a _)) - sharpX a| ≤
        |sharpX ((b :: rest).getLast (List.cons_ne_nil b rest)) - sharpX b| +
          |sharpX b - sharpX a| := by
      have heq : sharpX ((a :: b :: rest).getLast (List.cons_ne_nil a _)) - sharpX a =
          (sharpX ((b :: rest).getLast (List.cons_ne_nil b rest)) - sharpX b) +
            (sharpX b - sharpX a) := by
        rw [List.getLast_cons (List.cons_ne_nil b rest)]; ring
      rw [heq]; exact abs_add_le _ _
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at ih htri ⊢
    rw [pathCost_cons_cons]
    linarith [abs_sharpX_sub_le a b]

private lemma sharpCost_0_1 : sharpCost 0 1 = 1 := by
  rw [sharpCost, EuclideanSpace.dist_eq]; simp [sharpPts, Fin.sum_univ_two, Real.dist_eq]

private lemma sharpCost_1_3 : sharpCost 1 3 = 1 := by
  rw [sharpCost, EuclideanSpace.dist_eq]; simp [sharpPts, Fin.sum_univ_two, Real.dist_eq]; norm_num

private lemma sharpCost_3_2 : sharpCost 3 2 = 1 := by
  rw [sharpCost, EuclideanSpace.dist_eq]; simp [sharpPts, Fin.sum_univ_two, Real.dist_eq]; norm_num

private lemma sharpCost_1_2 : sharpCost 1 2 = 2 := by
  have hsum : ∑ k : Fin 2, dist (sharpPts 1 k) (sharpPts 2 k) ^ 2 = 4 := by
    simp [sharpPts, Fin.sum_univ_two, Real.dist_eq]; norm_num
  rw [sharpCost, EuclideanSpace.dist_eq, hsum, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma sharpCost_2_3 : sharpCost 2 3 = 1 := by
  rw [sharpCost, dist_comm]; exact sharpCost_3_2

private lemma sharp_split_at_two {p : List (Fin 4)}
    (hp : IsFreeOTSP (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) p) :
    ∃ l₁ l₂ : List (Fin 4),
      p = l₁ ++ 2 :: l₂ ∧ (3 : ℝ) ≤ pathCost sharpCost (l₁ ++ [2]) := by
  have hp_head : p.head? = some 0 := hp.1
  have h2_mem : (2 : Fin 4) ∈ p := (hp.2.2.2 2).2 (Or.inr (by decide))
  rcases List.mem_iff_append.1 h2_mem with ⟨l₁, l₂, rfl⟩
  have hl₁_head : (l₁ ++ [2]).head? = some 0 := by
    cases l₁ with
    | nil => simp at hp_head
    | cons a l₁' => simpa using hp_head
  have hl₁_ne : l₁ ++ [2] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hhead_val : (l₁ ++ [2]).head hl₁_ne = 0 := by
    have := List.head?_eq_some_head hl₁_ne; rw [hl₁_head] at this
    exact (Option.some.inj this).symm
  have hbound := abs_sharpX_sub_le_pathCost hl₁_ne
  rw [hhead_val, List.getLast_append_singleton] at hbound
  exact ⟨l₁, l₂, rfl, by simpa [sharpX] using hbound⟩

/-- The optimal free-endpoint OTSP path `[0, 1, 3, 2]` visits Zone A `{1, 2}` and the guide stop
`3` from station `0`, placing the guide stop `3` strictly in the interior. -/
def sharpFreePath : List (Fin 4) := [0, 1, 3, 2]

/-- The path `[0, 1, 3, 2]` is a valid free-endpoint OTSP starting at `0` on `{1, 2, 3}`. -/
theorem sharpFreePath_isFreeOTSP :
    IsFreeOTSP (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) sharpFreePath := by
  refine ⟨rfl, by decide, by decide, fun v => ?_⟩; fin_cases v <;> decide

/-- The path `[0, 1, 3, 2]` has total Euclidean cost `3`. -/
theorem sharpFreePath_pathCost : pathCost sharpCost sharpFreePath = 3 := by
  simp only [sharpFreePath, pathCost_cons_cons, pathCost_singleton, add_zero]
  rw [sharpCost_0_1, sharpCost_1_3, sharpCost_3_2]; norm_num

/-- Every free-endpoint OTSP path on `{1, 2, 3}` starting at `0` has cost at least `3`, so
`[0, 1, 3, 2]` attains the global minimum. -/
theorem sharpFreePath_is_min {p : List (Fin 4)}
    (hp : IsFreeOTSP (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) p) :
    3 ≤ pathCost sharpCost p := by
  rcases sharp_split_at_two hp with ⟨l₁, l₂, rfl, h3⟩
  have hsplit := pathCost_append_cons sharpCost l₁ 2 l₂
  have hnonneg : 0 ≤ pathCost sharpCost (2 :: l₂) :=
    pathCost_nonneg (fun _ _ => dist_nonneg) (2 :: l₂)
  linarith

/-- Every fixed-endpoint OTSP path starting at `0` and constrained to end at the guide stop `3`
has Euclidean cost at least `4` (witnessed with equality by `[0, 1, 2, 3]`). -/
theorem sharpFixed_pathCost_ge {p : List (Fin 4)}
    (hp : IsFreeOTSP (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) p)
    (hlast : p.getLast? = some 3) :
    4 ≤ pathCost sharpCost p := by
  rcases sharp_split_at_two hp with ⟨l₁, l₂, rfl, h3⟩
  have hl₂_ne : 2 :: l₂ ≠ [] := List.cons_ne_nil _ _
  have hl₂_last : (2 :: l₂).getLast hl₂_ne = 3 := by
    have hget : (l₁ ++ 2 :: l₂).getLast? = (2 :: l₂).getLast? :=
      List.getLast?_append_of_ne_nil l₁ hl₂_ne
    rw [hget, List.getLast?_eq_some_getLast hl₂_ne] at hlast
    exact Option.some.inj hlast
  have hbound2 := abs_sharpX_sub_le_pathCost hl₂_ne
  rw [hl₂_last, List.head_cons] at hbound2
  have h1 : (1 : ℝ) ≤ pathCost sharpCost (2 :: l₂) := by
    have hval : |sharpX 3 - sharpX 2| = 1 := by dsimp [sharpX]; norm_num
    linarith
  have hsplit := pathCost_append_cons sharpCost l₁ 2 l₂
  linarith

/-- The fixed-endpoint OTSP path `[0, 1, 2, 3]` attains cost `4`, strictly above the unguided
free-endpoint optimum `3`. -/
theorem sharpFixedExample_pathCost :
    IsFixedOTSP (0 : Fin 4) 3 ({1, 2} : Finset (Fin 4)) [0, 1, 2, 3] ∧
    pathCost sharpCost [0, 1, 2, 3] = 4 := by
  refine ⟨?_, ?_⟩
  · refine (isFixedOTSP_iff_exists_mid 0 3 ({1, 2} : Finset (Fin 4)) _).2 ?_
    refine ⟨by decide, by decide, by decide, [1, 2], rfl, by decide, fun v => ?_⟩
    fin_cases v <;> decide
  · simp only [pathCost_cons_cons, pathCost_singleton, add_zero]
    rw [sharpCost_0_1, sharpCost_1_2, sharpCost_2_3]; norm_num

/-- Because `sharpFreePath` places guide stop `3` in the interior, dropping the last stop discards
Zone A stop `2` while leaving guide stop `3` in the Zone A sequence. -/
theorem sharpFreePath_guide_interior :
    sharpFreePath.getLast? ≠ some 3 ∧
    (3 : Fin 4) ∈ sharpFreePath.dropLast ∧
    (2 : Fin 4) ∉ sharpFreePath.dropLast := by
  decide

end SharpnessWitness

end Papers.arxiv_2112_01937
