module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import Papers.arxiv_2108_08444.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Lower Bounds, Disproof of the MST+Matching Cycle Bound, and Star+Matching Tour Repair

This module formalizes Section 2 of Shinji Imahori's paper
*"A `1 + O(1/n)` approximation algorithm for TTP(2)"* (`arXiv:2108.08444`, `main.tex:153-191`):

1. **Independent lower bound (`eq. (1)`, `main.tex:165-174`)**: every team `i` in a feasible
   `TTP(2)` schedule travels at least `s(i) + d(M)`, so the total distance is at least
   `Δ + n * d(M)`.
2. **MST lower bound (`eq. (2)`, `main.tex:181-187`)**: for any minimum spanning tree `T` of the
   complete graph, `d(T) ≤ s(i)` for every team `i`, yielding `n * (d(T) + d(M)) ≤ totalDist`.
3. **Counterexample to the literal `d(T) + d(M)` Hamiltonian-cycle claim (`main.tex:188-190`,
   `213-215`)**: for every even `n ≥ 4`, there is a metric instance with `d(T) = 1` and
   `d(M) = 0` in which *every* Hamiltonian cycle has length at least `2 > d(T) + d(M)`.
4. **Sharp repair (`starMatchingTour`)**: using Hierholzer's Euler circuit
   (`Cslib.Algorithms.Lean.Euler.eulerCircuit`) on the multigraph formed by a minimum-weight
   spanning star `S_{i*}` and a minimum-weight perfect matching `M`, shortcutting yields a
   Hamiltonian cycle `C` of length at most `s(i*) + d(M) ≤ Δ / n + d(M)`, which preserves the
   exact `1 + 24 / n` approximation ratio in Section 4.

## Main definitions

* `Papers.arxiv_2108_08444.starGraph`: spanning star centered at a vertex `i`.
* `Papers.arxiv_2108_08444.twoClusterDist`, `Papers.arxiv_2108_08444.pathGraph`,
  `Papers.arxiv_2108_08444.stdMatching`: counterexample instance for `main.tex:188-190`.
* `Papers.arxiv_2108_08444.starMatchingTour`: Hamiltonian cycle obtained by shortcutting
  Hierholzer's Euler circuit of `Star(i₀) ⊎ M`.

## Main results

* `Papers.arxiv_2108_08444.starWeight_add_matchingWeight_le_teamDist`,
  `Papers.arxiv_2108_08444.independent_lower_bound`: Campbell–Chen independent lower bound.
* `Papers.arxiv_2108_08444.mstWeight_le_starWeight`,
  `Papers.arxiv_2108_08444.mst_matching_lower_bound`: MST + matching lower bound.
* `Papers.arxiv_2108_08444.no_hamiltonianCycle_le_mst_add_matching`: refutation of the literal
  `length(C) ≤ d(T) + d(M)` bound for all even `n ≥ 4`.
* `Papers.arxiv_2108_08444.starMatchingTour_perm`,
  `Papers.arxiv_2108_08444.realCycleCost_starMatchingTour_le`,
  `Papers.arxiv_2108_08444.exists_hamiltonianCycle_le_avg_star_add_matching`: repaired
  Hamiltonian cycle bound `length(C) ≤ Δ / n + d(M)`.
-/

public section

namespace Papers.arxiv_2108_08444

open Cslib.Algorithms.Lean.Euler

/-! ### Constructing a `TauCeti.PerfectMatching` from a disjoint edge list -/

private def pairEndpoints {V : Type*} (ps : List (V × V)) : List V :=
  ps.flatMap fun p => [p.1, p.2]

private def pairPartner {V : Type*} [DecidableEq V] : List (V × V) → V → V
  | [], x => x
  | (a, b) :: ps, x => if x = a then b else if x = b then a else pairPartner ps x

private theorem pairPartner_of_not_mem {V : Type*} [DecidableEq V] :
    ∀ {ps : List (V × V)} {x : V}, x ∉ pairEndpoints ps → pairPartner ps x = x
  | [], _, _ => rfl
  | (a, b) :: ps, x, hx => by
    simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.mem_cons, not_or] at hx
    obtain ⟨hxa, hxb, hps⟩ := hx
    simp [pairPartner, hxa, hxb, pairPartner_of_not_mem hps]

private theorem pairPartner_involutive {V : Type*} [DecidableEq V] :
    ∀ {ps : List (V × V)}, (pairEndpoints ps).Nodup → Function.Involutive (pairPartner ps)
  | [], _, _ => rfl
  | (a, b) :: ps, hnd, x => by
    simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, ha⟩, ⟨hb, hnd'⟩⟩ := hnd
    have hba : b ≠ a := Ne.symm hab
    by_cases hxa : x = a
    · subst hxa; simp [pairPartner, hba]
    · by_cases hxb : x = b
      · subst hxb; simp [pairPartner, hba]
      · have hmem : pairPartner ps x ≠ a ∧ pairPartner ps x ≠ b := by
          by_cases hx : x ∈ pairEndpoints ps
          · have hinv := pairPartner_involutive hnd' x
            constructor
            · intro h; rw [← hinv, h, pairPartner_of_not_mem ha] at hxa; exact hxa rfl
            · intro h; rw [← hinv, h, pairPartner_of_not_mem hb] at hxb; exact hxb rfl
          · rw [pairPartner_of_not_mem hx]; exact ⟨hxa, hxb⟩
        simp [pairPartner, hxa, hxb, hmem.1, hmem.2, pairPartner_involutive hnd' x]

private theorem pairPartner_ne_of_mem {V : Type*} [DecidableEq V] :
    ∀ {ps : List (V × V)}, (pairEndpoints ps).Nodup →
      ∀ {x : V}, x ∈ pairEndpoints ps → pairPartner ps x ≠ x
  | [], _, _, hx => by simp [pairEndpoints] at hx
  | (a, b) :: ps, hnd, x, hx => by
    simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnd hx
    obtain ⟨⟨hab, _⟩, ⟨_, hnd'⟩⟩ := hnd
    by_cases hxa : x = a
    · subst hxa; simp [pairPartner, Ne.symm hab]
    · by_cases hxb : x = b
      · subst hxb; simp [pairPartner, hab, Ne.symm hab]
      · rcases hx with rfl | rfl | hps
        · exact absurd rfl hxa
        · exact absurd rfl hxb
        · simp [pairPartner, hxa, hxb, pairPartner_ne_of_mem hnd' hps]

private theorem sum_pairPartner_eq {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hsymm : ∀ u v, d u v = d v u) :
    ∀ {ps : List (V × V)}, (pairEndpoints ps).Nodup →
      ((pairEndpoints ps).map fun x => d x (pairPartner ps x)).sum =
        2 * (ps.map fun p => d p.1 p.2).sum
  | [], _ => by simp [pairEndpoints]
  | (a, b) :: ps, hnd => by
    simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hab, ha⟩, ⟨hb, hnd'⟩⟩ := hnd
    have hba : b ≠ a := Ne.symm hab
    have hmap : (pairEndpoints ps).map (fun x => d x (pairPartner ((a, b) :: ps) x)) =
        (pairEndpoints ps).map (fun x => d x (pairPartner ps x)) := by
      refine List.map_congr_left fun x hx => ?_
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have hxb : x ≠ b := fun h => hb (h ▸ hx)
      simp [pairPartner, hxa, hxb]
    simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons]
    change d a (pairPartner ((a, b) :: ps) a) + (d b (pairPartner ((a, b) :: ps) b) +
        ((pairEndpoints ps).map fun x => d x (pairPartner ((a, b) :: ps) x)).sum) =
      2 * (d a b + (ps.map fun p => d p.1 p.2).sum)
    rw [hmap, sum_pairPartner_eq hsymm hnd']
    simp only [pairPartner, ↓reduceIte, hba]
    rw [hsymm b a]
    ring

private def perfectMatchingOfPairs {n : ℕ} (ps : List (Fin n × Fin n))
    (hperm : (pairEndpoints ps).Perm (List.finRange n)) : TauCeti.PerfectMatching (Fin n) :=
  have hnd : (pairEndpoints ps).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  TauCeti.PerfectMatching.ofInvolutive (pairPartner_involutive hnd) fun x =>
    pairPartner_ne_of_mem hnd (hperm.mem_iff.mpr (List.mem_finRange x))

private theorem matchingWeight_perfectMatchingOfPairs {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (ps : List (Fin n × Fin n))
    (hperm : (pairEndpoints ps).Perm (List.finRange n)) :
    matchingWeight d (perfectMatchingOfPairs ps hperm) = (ps.map fun p => d p.1 p.2).sum := by
  have hnd : (pairEndpoints ps).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  rw [matchingWeight_eq_half_sum]
  have hval : ∀ i : Fin n, (perfectMatchingOfPairs ps hperm).val i = pairPartner ps i := fun i => by
    simp [perfectMatchingOfPairs]
  simp_rw [hval]
  have hsum : (∑ i : Fin n, d i (pairPartner ps i)) =
      ((List.finRange n).map fun i => d i (pairPartner ps i)).sum := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext x; simp
    rw [hto]
  rw [hsum, ← (hperm.map fun i => d i (pairPartner ps i)).sum_eq,
    sum_pairPartner_eq hsymm hnd]
  ring

/-! ### Independent lower bound (`eq. (1)`, `main.tex:165-174`) -/

/-- Pair up consecutive elements of a list into disjoint pairs. -/
private def pairUpList {α : Type*} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairUpList l
  | _ => []

private theorem pairEndpoints_pairUpList {α : Type*} :
    ∀ {l : List α}, Even l.length → pairEndpoints (pairUpList l) = l
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | a :: b :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpList, pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append]
    exact congrArg (fun t => a :: b :: t) (pairEndpoints_pairUpList hl)

private theorem sum_pairUpList_le_star {V : Type*} {d : V → V → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (htri : ∀ u v w, d u w ≤ d u v + d v w) (i : V) :
    ∀ (l : List V), Even l.length →
      ((pairUpList l).map fun p => d p.1 p.2).sum ≤ (l.map fun u => d i u).sum
  | [], _ => by simp [pairUpList]
  | [_], h => absurd h (by simp)
  | a :: b :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    have ih := sum_pairUpList_le_star hsymm htri i l hl
    simp only [pairUpList, List.map_cons, List.sum_cons]
    have h1 : d a b ≤ d i a + d i b := by
      rw [hsymm i a]; exact htri a i b
    linarith

private theorem sum_pairUpList_cons_le {V : Type*} {d : V → V → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (htri : ∀ u v w, d u w ≤ d u v + d v w) (i : V) :
    ∀ (l : List V), Odd l.length →
      ((pairUpList (i :: l)).map fun p => d p.1 p.2).sum ≤ (l.map fun u => d i u).sum
  | [], h => absurd h (by simp)
  | a :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUpList, List.map_cons, List.sum_cons]
    have hrest := sum_pairUpList_le_star hsymm htri i l hl
    linarith

/-- Decompose a team's away slots in `[r, r + rem)` into length-1 trips (`singles`) and
length-2 trips (`pairs`), given that team `i` plays at most two consecutive away games. -/
private def extractAwayTrips {n : ℕ} (S : TTP2Schedule n) (i : Fin n) :
    ℕ → ℕ → List (Fin n) × List (Fin n × Fin n)
  | _, 0 => ([], [])
  | r, rem + 1 =>
    if hr : r < 2 * (n - 1) then
      if S.isHome i ⟨r, hr⟩ then
        extractAwayTrips S i (r + 1) rem
      else if hr1 : r + 1 < 2 * (n - 1) ∧ 1 ≤ rem then
        if S.isHome i ⟨r + 1, hr1.1⟩ then
          let res := extractAwayTrips S i (r + 2) (rem - 1)
          (S.opp i ⟨r, hr⟩ :: res.1, res.2)
        else
          let res := extractAwayTrips S i (r + 3) (rem - 2)
          (res.1, (S.opp i ⟨r, hr⟩, S.opp i ⟨r + 1, hr1.1⟩) :: res.2)
      else
        ([S.opp i ⟨r, hr⟩], [])
    else
      ([], [])
termination_by _ rem => rem

/-- List of away opponents of team `i` in slots `[r, r + rem)`. -/
private def awayOppsRange {n : ℕ} (S : DRRSchedule n) (i : Fin n) (r rem : ℕ) : List (Fin n) :=
  ((List.range rem).map (r + ·)).filterMap fun t =>
    if ht : t < 2 * (n - 1) then
      if S.isHome i ⟨t, ht⟩ then none else some (S.opp i ⟨t, ht⟩)
    else none

private theorem awayOppsRange_succ {n : ℕ} (S : DRRSchedule n) (i : Fin n) (r rem : ℕ) :
    awayOppsRange S i r (rem + 1) =
      (if ht : r < 2 * (n - 1) then
        if S.isHome i ⟨r, ht⟩ then [] else [S.opp i ⟨r, ht⟩]
       else []) ++ awayOppsRange S i (r + 1) rem := by
  unfold awayOppsRange
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filterMap_cons]
  have hcomp : ((r + ·) ∘ Nat.succ) = fun x => (r + 1) + x := by
    funext x; dsimp; omega
  rw [hcomp, Nat.add_zero]
  split_ifs <;> simp

private theorem extractAwayTrips_spec {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (S : TTP2Schedule n) (i : Fin n) :
    ∀ (rem r : ℕ), r + rem = 2 * (n - 1) → S.loc i r = i →
      let res := extractAwayTrips S i r rem
      (res.1 ++ pairEndpoints res.2).Perm (awayOppsRange S.toDRRSchedule i r rem) ∧
      ((res.1.map fun u => 2 * d i u).sum +
        (res.2.map fun p => d i p.1 + d p.1 p.2 + d i p.2).sum =
       ∑ t ∈ Finset.range (rem + 1), stepDist d (S.loc i (r + t)) (S.loc i (r + t + 1))) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro r hrem hlocr
    cases rem with
    | zero =>
      simp only [extractAwayTrips, pairEndpoints, List.flatMap_nil, List.append_nil,
        awayOppsRange, List.range_zero, List.map_nil, List.filterMap_nil, List.Perm.refl,
        List.sum_nil, add_zero, Nat.zero_add, Finset.sum_range_one, true_and]
      rw [hlocr, S.toDRRSchedule.loc_after i (r + 1) (by omega), stepDist_self]
    | succ rem =>
      have hr : r < 2 * (n - 1) := by omega
      have hloc1 : S.loc i (r + 1) = S.venue i ⟨r, hr⟩ := S.toDRRSchedule.loc_slot i r hr
      by_cases hh0 : S.isHome i ⟨r, hr⟩ = true
      · have hloc1i : S.loc i (r + 1) = i := by
          rw [hloc1, S.toDRRSchedule.venue_of_isHome i ⟨r, hr⟩ hh0]
        obtain ⟨hperm, hsum⟩ := ih rem (by omega) (r + 1) (by omega) hloc1i
        have hex : extractAwayTrips S i r (rem + 1) = extractAwayTrips S i (r + 1) rem := by
          rw [extractAwayTrips]; simp [hr, hh0]
        rw [hex]
        refine ⟨?_, ?_⟩
        · rw [awayOppsRange_succ]; simp [hr, hh0, hperm]
        · rw [Finset.sum_range_succ']
          simp only [hlocr, hloc1i, stepDist_self, add_zero]
          rw [hsum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [show r + (t + 1) = r + 1 + t by omega]
      · have ha0 : S.isHome i ⟨r, hr⟩ = false := Bool.eq_false_iff.mpr hh0
        have hloc1u : S.loc i (r + 1) = S.opp i ⟨r, hr⟩ := by
          rw [hloc1, S.toDRRSchedule.venue_of_isAway i ⟨r, hr⟩ ha0]
        by_cases hrem1 : rem = 0
        · subst hrem1
          have hex : extractAwayTrips S i r 1 = ([S.opp i ⟨r, hr⟩], []) := by
            rw [extractAwayTrips]; simp [hr, ha0]
          rw [hex]
          refine ⟨?_, ?_⟩
          · rw [awayOppsRange_succ]
            simp [hr, ha0, awayOppsRange, pairEndpoints]
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [Nat.add_zero, hlocr, hloc1u,
              S.toDRRSchedule.loc_after i (r + 1 + 1) (by omega)]
            rw [stepDist_of_ne d (S.no_self i ⟨r, hr⟩).symm,
              stepDist_of_ne d (S.no_self i ⟨r, hr⟩), hsymm (S.opp i ⟨r, hr⟩) i]
            ring
        · have hr1 : r + 1 < 2 * (n - 1) ∧ 1 ≤ rem := ⟨by omega, by omega⟩
          have hloc2 : S.loc i (r + 2) = S.venue i ⟨r + 1, hr1.1⟩ :=
            S.toDRRSchedule.loc_slot i (r + 1) hr1.1
          by_cases hh1 : S.isHome i ⟨r + 1, hr1.1⟩ = true
          · have hloc2i : S.loc i (r + 2) = i := by
              rw [hloc2, S.toDRRSchedule.venue_of_isHome i ⟨r + 1, hr1.1⟩ hh1]
            obtain ⟨hperm, hsum⟩ := ih (rem - 1) (by omega) (r + 2) (by omega) hloc2i
            have hex : extractAwayTrips S i r (rem + 1) =
                (S.opp i ⟨r, hr⟩ :: (extractAwayTrips S i (r + 2) (rem - 1)).1,
                 (extractAwayTrips S i (r + 2) (rem - 1)).2) := by
              rw [extractAwayTrips]; simp [hr, ha0, hr1, hh1]
            rw [hex]
            refine ⟨?_, ?_⟩
            · rw [awayOppsRange_succ, show rem = (rem - 1) + 1 by omega, awayOppsRange_succ]
              simp only [hr, ha0, hr1.1, hh1, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                List.nil_append, List.cons_append]
              simpa [show r + 1 + 1 = r + 2 by omega] using hperm.cons (S.opp i ⟨r, hr⟩)
            · simp only [List.map_cons, List.sum_cons]
              rw [show rem + 1 + 1 = (rem - 1 + 1) + 2 by omega]
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [Nat.add_zero, hlocr, hloc1u, hloc2i]
              rw [stepDist_of_ne d (S.no_self i ⟨r, hr⟩).symm,
                stepDist_of_ne d (S.no_self i ⟨r, hr⟩), hsymm (S.opp i ⟨r, hr⟩) i]
              have hshift :
                  ∑ t ∈ Finset.range (rem - 1 + 1),
                    stepDist d (S.loc i (r + (t + 1 + 1))) (S.loc i (r + (t + 1 + 1) + 1)) =
                  ∑ t ∈ Finset.range (rem - 1 + 1),
                    stepDist d (S.loc i (r + 2 + t)) (S.loc i (r + 2 + t + 1)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [show r + (t + 1 + 1) = r + 2 + t by omega]
              rw [hshift, ← hsum]
              ring
          · have ha1 : S.isHome i ⟨r + 1, hr1.1⟩ = false := Bool.eq_false_iff.mpr hh1
            have hloc2v : S.loc i (r + 2) = S.opp i ⟨r + 1, hr1.1⟩ := by
              rw [hloc2, S.toDRRSchedule.venue_of_isAway i ⟨r + 1, hr1.1⟩ ha1]
            have huv : S.opp i ⟨r, hr⟩ ≠ S.opp i ⟨r + 1, hr1.1⟩ := S.no_repeater i r hr1.1
            have hloc3i : S.loc i (r + 3) = i := by
              by_cases hr2 : r + 2 < 2 * (n - 1)
              · have hh2 : S.isHome i ⟨r + 2, hr2⟩ = true := by
                  cases h2 : S.isHome i ⟨r + 2, hr2⟩
                  · exact absurd ⟨ha0, ha1, h2⟩ (S.no_three_away i r hr2)
                  · rfl
                rw [S.toDRRSchedule.loc_slot i (r + 2) hr2,
                  S.toDRRSchedule.venue_of_isHome i ⟨r + 2, hr2⟩ hh2]
              · exact S.toDRRSchedule.loc_after i (r + 3) (by omega)
            have hex : extractAwayTrips S i r (rem + 1) =
                ((extractAwayTrips S i (r + 3) (rem - 2)).1,
                 (S.opp i ⟨r, hr⟩, S.opp i ⟨r + 1, hr1.1⟩) ::
                   (extractAwayTrips S i (r + 3) (rem - 2)).2) := by
              rw [extractAwayTrips]; simp [hr, ha0, hr1, ha1]
            rw [hex]
            by_cases hrem2 : rem = 1
            · subst hrem2
              have hnil : extractAwayTrips S i (r + 3) 0 = ([], []) := by
                rw [extractAwayTrips]
              simp only [Nat.sub_eq_zero_of_le (by omega : 1 ≤ 2), hnil]
              refine ⟨?_, ?_⟩
              · rw [awayOppsRange_succ, awayOppsRange_succ]
                simp [hr, ha0, hr1.1, ha1, pairEndpoints, awayOppsRange]
              · simp only [List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons,
                  add_zero]
                rw [show (1 : ℕ) + 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
                  Finset.sum_range_one]
                simp only [Nat.add_zero, hlocr, hloc1u, hloc2v,
                  show r + 1 + 1 = r + 2 by omega, show r + 2 + 1 = r + 3 by omega, hloc3i]
                rw [stepDist_of_ne d (S.no_self i ⟨r, hr⟩).symm,
                  stepDist_of_ne d huv,
                  stepDist_of_ne d (S.no_self i ⟨r + 1, hr1.1⟩),
                  hsymm (S.opp i ⟨r + 1, hr1.1⟩) i]
            · have hr2 : r + 2 < 2 * (n - 1) := by omega
              have hh2 : S.isHome i ⟨r + 2, hr2⟩ = true := by
                cases h2 : S.isHome i ⟨r + 2, hr2⟩
                · exact absurd ⟨ha0, ha1, h2⟩ (S.no_three_away i r hr2)
                · rfl
              obtain ⟨hperm, hsum⟩ := ih (rem - 2) (by omega) (r + 3) (by omega) hloc3i
              refine ⟨?_, ?_⟩
              · have hstepA : awayOppsRange S.toDRRSchedule i r (rem + 1) =
                    S.opp i ⟨r, hr⟩ :: S.opp i ⟨r + 1, hr1.1⟩ ::
                      awayOppsRange S.toDRRSchedule i (r + 3) (rem - 2) := by
                  rw [awayOppsRange_succ]
                  have h1 : awayOppsRange S.toDRRSchedule i (r + 1) rem =
                      S.opp i ⟨r + 1, hr1.1⟩ ::
                        awayOppsRange S.toDRRSchedule i (r + 2) (rem - 1) := by
                    conv_lhs => rw [show rem = (rem - 1) + 1 by omega]
                    rw [awayOppsRange_succ]
                    simp [hr1.1, ha1, show r + 1 + 1 = r + 2 by omega]
                  have h2 : awayOppsRange S.toDRRSchedule i (r + 2) (rem - 1) =
                      awayOppsRange S.toDRRSchedule i (r + 3) (rem - 2) := by
                    conv_lhs => rw [show rem - 1 = (rem - 2) + 1 by omega]
                    rw [awayOppsRange_succ]
                    simp [hr2, hh2, show r + 2 + 1 = r + 3 by omega]
                  rw [h1, h2]
                  simp [hr, ha0]
                rw [hstepA]
                simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append]
                have hperm' : ((extractAwayTrips S i (r + 3) (rem - 2)).1 ++
                    S.opp i ⟨r, hr⟩ :: S.opp i ⟨r + 1, hr1.1⟩ ::
                      pairEndpoints (extractAwayTrips S i (r + 3) (rem - 2)).2).Perm
                    (S.opp i ⟨r, hr⟩ :: S.opp i ⟨r + 1, hr1.1⟩ ::
                      ((extractAwayTrips S i (r + 3) (rem - 2)).1 ++
                        pairEndpoints (extractAwayTrips S i (r + 3) (rem - 2)).2)) := by
                  exact List.perm_middle.trans (List.perm_middle.cons _)
                exact hperm'.trans ((hperm.cons (S.opp i ⟨r + 1, hr1.1⟩)).cons (S.opp i ⟨r, hr⟩))
              · simp only [List.map_cons, List.sum_cons]
                rw [show rem + 1 + 1 = (rem - 2 + 1) + 3 by omega]
                rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
                simp only [Nat.add_zero, hlocr, hloc1u, hloc2v,
                  show r + 1 + 1 = r + 2 by omega, show r + 2 + 1 = r + 3 by omega, hloc3i]
                rw [stepDist_of_ne d (S.no_self i ⟨r, hr⟩).symm,
                  stepDist_of_ne d huv,
                  stepDist_of_ne d (S.no_self i ⟨r + 1, hr1.1⟩),
                  hsymm (S.opp i ⟨r + 1, hr1.1⟩) i]
                have hshift :
                    ∑ t ∈ Finset.range (rem - 2 + 1),
                      stepDist d (S.loc i (r + (t + 1 + 1 + 1)))
                        (S.loc i (r + (t + 1 + 1 + 1) + 1)) =
                    ∑ t ∈ Finset.range (rem - 2 + 1),
                      stepDist d (S.loc i (r + 3 + t)) (S.loc i (r + 3 + t + 1)) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [show r + (t + 1 + 1 + 1) = r + 3 + t by omega]
                rw [hshift, ← hsum]
                ring

private theorem nodup_filterMap_of_inj {α β : Type*} (f : α → Option β) :
    ∀ {l : List α}, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, ∀ y, f a = some y → f b = some y → a = b) →
      (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    have hrec : (l.filterMap f).Nodup :=
      nodup_filterMap_of_inj f hnd.2 fun x hx z hz y h1 h2 =>
        hinj x (List.mem_cons_of_mem _ hx) z (List.mem_cons_of_mem _ hz) y h1 h2
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact hrec
    | some y =>
      rw [List.nodup_cons]
      refine ⟨?_, hrec⟩
      intro hy
      obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
      have hab := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) y hfa hfb
      exact hnd.1 (hab ▸ hb)

private theorem awayOppsRange_full_perm {n : ℕ} (S : DRRSchedule n) (i : Fin n) :
    (awayOppsRange S i 0 (2 * (n - 1))).Perm ((List.finRange n).erase i) := by
  have hnd : (awayOppsRange S i 0 (2 * (n - 1))).Nodup := by
    unfold awayOppsRange
    have hnd_map : ((List.range (2 * (n - 1))).map (0 + ·)).Nodup := by
      simpa using List.nodup_range (n := 2 * (n - 1))
    refine nodup_filterMap_of_inj _ hnd_map fun a ha b hb y hya hyb => ?_
    simp only [List.mem_map, List.mem_range, zero_add] at ha hb
    obtain ⟨t₁, ht₁, rfl⟩ := ha
    obtain ⟨t₂, ht₂, rfl⟩ := hb
    simp only [ht₁, ht₂, ↓reduceDIte] at hya hyb
    cases h1 : S.isHome i ⟨t₁, ht₁⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hya
      cases h2 : S.isHome i ⟨t₂, ht₂⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hyb
        have hyne : S.opp i ⟨t₁, ht₁⟩ ≠ i := S.no_self i ⟨t₁, ht₁⟩
        obtain ⟨-, ⟨r, -, huniq⟩⟩ := S.double_round_robin i (S.opp i ⟨t₁, ht₁⟩) hyne.symm
        have heq1 : (⟨t₁, ht₁⟩ : Fin (2 * (n - 1))) = r := huniq _ ⟨rfl, h1⟩
        have heq2 : (⟨t₂, ht₂⟩ : Fin (2 * (n - 1))) = r := huniq _ ⟨hyb.trans hya.symm, h2⟩
        exact congrArg Fin.val (heq1.trans heq2.symm)
      · simp only [h2, ↓reduceIte, reduceCtorEq] at hyb
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hya
  refine (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange n).erase i)).mpr fun j => ?_
  rw [(List.nodup_finRange n).mem_erase_iff]
  simp only [List.mem_finRange, and_true, awayOppsRange, List.mem_filterMap, List.mem_map,
    List.mem_range, zero_add]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    simp only [ht, ↓reduceDIte] at h
    cases hh : S.isHome i ⟨t, ht⟩
    · simp only [hh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact S.no_self i ⟨t, ht⟩
    · simp only [hh, ↓reduceIte, reduceCtorEq] at h
  · intro hji
    obtain ⟨-, ⟨r, hr, -⟩⟩ := S.double_round_robin i j hji.symm
    refine ⟨r.val, ⟨r.val, r.isLt, rfl⟩, ?_⟩
    simp [r.isLt, hr.2, hr.1]

/-- **Per-team independent lower bound (`main.tex:168`)**: in any feasible `TTP(2)` schedule on
an even number `n` of teams, team `i` travels at least `s(i) + d(M)`. -/
theorem starWeight_add_matchingWeight_le_teamDist {n : ℕ} (heven : Even n)
    {d : Fin n → Fin n → ℝ} (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : TTP2Schedule n) {M : TauCeti.PerfectMatching (Fin n)} (hM : IsMinPerfectMatching d M)
    (i : Fin n) :
    starWeight d i + matchingWeight d M ≤ teamDist d S.toDRRSchedule i := by
  obtain ⟨hperm, hsum⟩ := extractAwayTrips_spec hsymm S i (2 * (n - 1)) 0 (by omega)
    (S.toDRRSchedule.loc_zero i)
  set singles := (extractAwayTrips S i 0 (2 * (n - 1))).1
  set pairs := (extractAwayTrips S i 0 (2 * (n - 1))).2
  have hpermAll : (singles ++ pairEndpoints pairs).Perm ((List.finRange n).erase i) :=
    hperm.trans (awayOppsRange_full_perm S.toDRRSchedule i)
  have hlenErase : ((List.finRange n).erase i).length = n - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange i), List.length_finRange]
  have hlenPairs : (pairEndpoints pairs).length = 2 * pairs.length := by
    induction pairs with
    | nil => simp [pairEndpoints]
    | cons p ps ih =>
      simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons] at ih ⊢
      omega
  have hsinglesOdd : Odd singles.length := by
    have hlen := hpermAll.length_eq
    rw [List.length_append, hlenPairs, hlenErase] at hlen
    obtain ⟨k, hk⟩ := heven
    have hpos : 0 < n := Fin.pos i
    exact ⟨k - 1 - pairs.length, by omega⟩
  have hconsEven : Even (i :: singles).length := by
    obtain ⟨k, hk⟩ := hsinglesOdd
    exact ⟨k + 1, by simp only [List.length_cons]; omega⟩
  set M_edges := pairUpList (i :: singles) ++ pairs
  have hMperm : (pairEndpoints M_edges).Perm (List.finRange n) := by
    have h1 : pairEndpoints M_edges = (i :: singles) ++ pairEndpoints pairs := by
      simp only [M_edges, pairEndpoints, List.flatMap_append]
      rw [← pairEndpoints, pairEndpoints_pairUpList hconsEven]
    rw [h1, List.cons_append]
    exact (hpermAll.cons i).trans (List.perm_cons_erase (List.mem_finRange i)).symm
  set Mi := perfectMatchingOfPairs M_edges hMperm
  have hMle : matchingWeight d M ≤ matchingWeight d Mi := hM.le Mi
  have hMi_eq : matchingWeight d Mi =
      ((pairUpList (i :: singles)).map fun p => d p.1 p.2).sum +
      (pairs.map fun p => d p.1 p.2).sum := by
    rw [matchingWeight_perfectMatchingOfPairs hsymm M_edges hMperm]
    simp [M_edges]
  have hpairBound : ((pairUpList (i :: singles)).map fun p => d p.1 p.2).sum ≤
      (singles.map fun u => d i u).sum :=
    sum_pairUpList_cons_le hsymm htri i singles hsinglesOdd
  have hstar : starWeight d i =
      (singles.map fun u => d i u).sum + (pairs.map fun p => d i p.1 + d i p.2).sum := by
    have hstar1 : starWeight d i = (((List.finRange n).erase i).map fun u => d i u).sum := by
      rw [starWeight_eq_sum]
      have hnd : ((List.finRange n).erase i).Nodup := (List.nodup_finRange n).erase i
      rw [← List.sum_toFinset _ hnd]
      congr 1
      ext x
      simp [(List.nodup_finRange n).mem_erase_iff]
    rw [hstar1, ← (hpermAll.map fun u => d i u).sum_eq, List.map_append, List.sum_append]
    congr 1
    have haux : ∀ ps : List (Fin n × Fin n),
        ((pairEndpoints ps).map fun u => d i u).sum = (ps.map fun p => d i p.1 + d i p.2).sum := by
      intro ps
      induction ps with
      | nil => simp [pairEndpoints]
      | cons p ps ih =>
        simp only [pairEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
          List.map_cons, List.sum_cons] at ih ⊢
        linarith
    exact haux pairs
  have hteam : teamDist d S.toDRRSchedule i =
      (singles.map fun u => 2 * d i u).sum +
      (pairs.map fun p => d i p.1 + d p.1 p.2 + d i p.2).sum := by
    rw [teamDist_eq_sum]
    simpa [Nat.zero_add] using hsum.symm
  have h2s : (singles.map fun u => 2 * d i u).sum = 2 * (singles.map fun u => d i u).sum := by
    have haux : ∀ us : List (Fin n),
        (us.map fun u => 2 * d i u).sum = 2 * (us.map fun u => d i u).sum := by
      intro us
      induction us with
      | nil => simp
      | cons u us ih => simp [ih]; ring
    exact haux singles
  have h2p : (pairs.map fun p => d i p.1 + d p.1 p.2 + d i p.2).sum =
      (pairs.map fun p => d i p.1 + d i p.2).sum + (pairs.map fun p => d p.1 p.2).sum := by
    have haux : ∀ ps : List (Fin n × Fin n),
        (ps.map fun p => d i p.1 + d p.1 p.2 + d i p.2).sum =
        (ps.map fun p => d i p.1 + d i p.2).sum + (ps.map fun p => d p.1 p.2).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih => simp [ih]; ring
    exact haux pairs
  linarith

/-- **Independent lower bound (`eq. (1)`, `main.tex:169-174`)**: for any even `n`, symmetric
triangle-inequality distances `d`, minimum-weight perfect matching `M`, and feasible `TTP(2)`
schedule `S`, `Δ + n * d(M) ≤ totalDist d S`. -/
theorem independent_lower_bound {n : ℕ} (heven : Even n)
    {d : Fin n → Fin n → ℝ} (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : TTP2Schedule n) {M : TauCeti.PerfectMatching (Fin n)} (hM : IsMinPerfectMatching d M) :
    totalStarWeight d + (n : ℝ) * matchingWeight d M ≤ totalDist d S.toDRRSchedule := by
  rw [totalStarWeight_eq_sum, totalDist_eq_sum]
  have hsum : ∑ i : Fin n, (starWeight d i + matchingWeight d M) ≤
      ∑ i : Fin n, teamDist d S.toDRRSchedule i :=
    Finset.sum_le_sum fun i _ =>
      starWeight_add_matchingWeight_le_teamDist heven hsymm htri S hM i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact hsum

/-! ### Spanning star and MST lower bound (`eq. (2)`, `main.tex:181-187`) -/

/-- Spanning star graph on `V` centered at vertex `i`. -/
def starGraph {V : Type*} (i : V) : SimpleGraph V where
  Adj u v := (u = i ∧ v ≠ i) ∨ (v = i ∧ u ≠ i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

theorem isTree_starGraph {V : Type*} (i : V) : (starGraph i).IsTree := by
  have _ : Nonempty V := ⟨i⟩
  refine ⟨⟨fun u v => ?_⟩, fun v c hc => ?_⟩
  · by_cases hu : u = i
    · subst hu
      by_cases hv : v = u
      · subst hv; exact ⟨SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, hv⟩) SimpleGraph.Walk.nil⟩
    · by_cases hv : v = i
      · subst hv
        exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hu⟩) SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hu⟩)
          (SimpleGraph.Walk.cons (Or.inl ⟨rfl, hv⟩) SimpleGraph.Walk.nil)⟩
  · have hlen := hc.three_le_length
    have hnd := hc.support_nodup
    match c with
    | .nil => simp at hlen
    | .cons h1 .nil => simp at hlen
    | .cons h1 (.cons h2 .nil) => simp at hlen
    | .cons (u := a) (v := b) h1 (.cons (v := w) h2 (.cons (v := z) h3 p)) =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
      rcases h1 with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · rcases h2 with ⟨hbi, _⟩ | ⟨rfl, _⟩
        · exact hb hbi
        · exact hnd.2.1 (by simp)
      · rcases h2 with ⟨_, hwb⟩ | ⟨rfl, hne⟩
        · rcases h3 with ⟨hw', _⟩ | ⟨rfl, _⟩
          · exact hwb hw'
          · exact hnd.1 (by simp)
        · exact hne rfl

theorem edgeWeightSum_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (hsymm : ∀ u v, d u v = d v u) (i : V) :
    SimpleGraph.edgeWeightSum (starGraph i) (edgeWeight d hsymm) = starWeight d i := by
  classical
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, starWeight_eq_sum]
  symm
  refine Finset.sum_bij (fun j _ => s(i, j)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨rfl, hj.1⟩
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · rw [Finset.mem_erase] at hj₂
      exact absurd rfl hj₂.1
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  · intro j _
    simp [edgeWeight_mk]

/-- For any minimum spanning tree `T` of the complete graph, `d(T) ≤ s(i)` for every team `i`
(`main.tex:182`). -/
theorem mstWeight_le_starWeight {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → V → ℝ} (hsymm : ∀ u v, d u v = d v u)
    {T : SimpleGraph V} (hT : SimpleGraph.IsMST ⊤ (edgeWeight d hsymm) T) (i : V) :
    SimpleGraph.edgeWeightSum T (edgeWeight d hsymm) ≤ starWeight d i := by
  rw [← edgeWeightSum_starGraph hsymm i]
  exact hT.2 (starGraph i) ⟨le_top, isTree_starGraph i⟩

/-- **Second (MST + matching) lower bound (`eq. (2)`, `main.tex:183-187`)**: for any even `n`,
minimum spanning tree `T`, minimum-weight perfect matching `M`, and feasible `TTP(2)` schedule `S`,
`n * (d(T) + d(M)) ≤ totalDist d S`. -/
theorem mst_matching_lower_bound {n : ℕ} (heven : Even n)
    {d : Fin n → Fin n → ℝ} (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (S : TTP2Schedule n) {T : SimpleGraph (Fin n)}
    (hT : SimpleGraph.IsMST ⊤ (edgeWeight d hsymm) T)
    {M : TauCeti.PerfectMatching (Fin n)} (hM : IsMinPerfectMatching d M) :
    (n : ℝ) * (SimpleGraph.edgeWeightSum T (edgeWeight d hsymm) + matchingWeight d M) ≤
      totalDist d S.toDRRSchedule := by
  have h1 := independent_lower_bound heven hsymm htri S hM
  have h2 : (n : ℝ) * SimpleGraph.edgeWeightSum T (edgeWeight d hsymm) ≤ totalStarWeight d := by
    rw [totalStarWeight_eq_sum]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      mstWeight_le_starWeight hsymm hT i
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  linarith

/-! ### Counterexample to the literal `length(C) ≤ d(T) + d(M)` claim (`main.tex:188-190`) -/

/-- Two-cluster metric on `Fin n`: teams `0, …, n - 3` sit at coordinate `0` and teams
`n - 2, n - 1` sit at coordinate `1`. -/
def twoClusterDist (n : ℕ) (u v : Fin n) : ℝ :=
  if (u.val < n - 2) = (v.val < n - 2) then 0 else 1

theorem twoClusterDist_nonneg (n : ℕ) (u v : Fin n) : 0 ≤ twoClusterDist n u v := by
  unfold twoClusterDist
  split_ifs <;> norm_num

theorem twoClusterDist_self (n : ℕ) (u : Fin n) : twoClusterDist n u u = 0 := by
  simp [twoClusterDist]

theorem twoClusterDist_symm (n : ℕ) (u v : Fin n) :
    twoClusterDist n u v = twoClusterDist n v u := by
  unfold twoClusterDist
  simp [eq_comm]

theorem twoClusterDist_triangle (n : ℕ) (u v w : Fin n) :
    twoClusterDist n u w ≤ twoClusterDist n u v + twoClusterDist n v w := by
  unfold twoClusterDist
  by_cases hu : u.val < n - 2 <;> by_cases hv : v.val < n - 2 <;> by_cases hw : w.val < n - 2 <;>
    simp [hu, hv, hw]

/-- Path graph `0 — 1 — ⋯ — (n - 1)` on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private theorem pathGraph_walk_up {n : ℕ} :
    ∀ {u v w : Fin n} (huv : u.val + 1 = v.val) (p : (pathGraph n).Walk v w),
      (SimpleGraph.Walk.cons (show (pathGraph n).Adj u v from Or.inl huv) p).IsTrail →
      u.val < w.val
  | u, v, _, huv, .nil, _ => by omega
  | u, v, w, huv, .cons (v := x) hvx q, ht => by
    have hne : s(u, v) ≠ s(v, x) := by
      have hnd := ht.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have hvx_up : v.val + 1 = x.val := by
      rcases hvx with h | h
      · exact h
      · exfalso
        apply hne
        have hux : u = x := Fin.ext (by omega)
        subst hux
        exact Sym2.eq_swap
    have hq : (SimpleGraph.Walk.cons (show (pathGraph n).Adj v x from Or.inl hvx_up) q).IsTrail :=
      ht.of_cons
    have hlt := pathGraph_walk_up hvx_up q hq
    omega

private theorem pathGraph_walk_down {n : ℕ} :
    ∀ {u v w : Fin n} (hvu : v.val + 1 = u.val) (p : (pathGraph n).Walk v w),
      (SimpleGraph.Walk.cons (show (pathGraph n).Adj u v from Or.inr hvu) p).IsTrail →
      w.val < u.val
  | u, v, _, hvu, .nil, _ => by omega
  | u, v, w, hvu, .cons (v := x) hvx q, ht => by
    have hne : s(u, v) ≠ s(v, x) := by
      have hnd := ht.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have hxv : x.val + 1 = v.val := by
      rcases hvx with h | h
      · exfalso
        apply hne
        have hux : u = x := Fin.ext (by omega)
        subst hux
        exact Sym2.eq_swap
      · exact h
    have hq : (SimpleGraph.Walk.cons (show (pathGraph n).Adj v x from Or.inr hxv) q).IsTrail :=
      ht.of_cons
    have hlt := pathGraph_walk_down hxv q hq
    omega

theorem isTree_pathGraph {n : ℕ} (hn : 0 < n) : (pathGraph n).IsTree := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreach0 : ∀ k : ℕ, ∀ hk : k < n, (pathGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl))
  refine ⟨⟨fun u v => (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)⟩,
    fun v c hc => ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons huv p =>
    rcases huv with h | h
    · exact absurd (pathGraph_walk_up h p hc.isTrail) (lt_irrefl _)
    · exact absurd (pathGraph_walk_down h p hc.isTrail) (lt_irrefl _)

private theorem edgeWeightSum_pathGraph_twoCluster {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.edgeWeightSum (pathGraph n)
      (edgeWeight (twoClusterDist n) (twoClusterDist_symm n)) = 1 := by
  classical
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  let e0 : Sym2 (Fin n) := s(⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩)
  have he0_mem : e0 ∈ (pathGraph n).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl (by dsimp; omega)
  have hzero : ∀ e ∈ (pathGraph n).edgeFinset, e ≠ e0 →
      edgeWeight (twoClusterDist n) (twoClusterDist_symm n) e = 0 := by
    intro e he hne
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [edgeWeight_mk, twoClusterDist]
      rcases he with h | h
      · by_cases hu : u.val < n - 2
        · by_cases hv : v.val < n - 2
          · simp [hu, hv]
          · exfalso; apply hne
            have hu' : u = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp; omega)
            have hv' : v = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            exact congrArg₂ (fun x y => s(x, y)) hu' hv'
        · have hv : ¬(v.val < n - 2) := by omega
          simp [hu, hv]
      · by_cases hv : v.val < n - 2
        · by_cases hu : u.val < n - 2
          · simp [hu, hv]
          · exfalso; apply hne
            have hv' : v = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp; omega)
            have hu' : u = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            exact (congrArg₂ (fun x y => s(x, y)) hu' hv').trans Sym2.eq_swap
        · have hu : ¬(u.val < n - 2) := by omega
          simp [hu, hv]
  rw [Finset.sum_eq_single e0 hzero (fun h => absurd he0_mem h)]
  simp [e0, twoClusterDist, show n - 3 < n - 2 by omega]

private theorem walk_exists_cut_edge {V : Type*} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {u v : V} (w : G.Walk u v), P u → ¬P v →
      ∃ e ∈ w.edges, ∃ a b : V, e = s(a, b) ∧ P a ∧ ¬P b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := x) hux q, hu, hv => by
    by_cases hx : P x
    · obtain ⟨_, he, a, b, rfl, ha, hb⟩ := walk_exists_cut_edge P q hx hv
      exact ⟨s(a, b), List.mem_cons_of_mem _ he, a, b, rfl, ha, hb⟩
    · exact ⟨s(u, x), List.mem_cons_self, u, x, rfl, hu, hx⟩

theorem isMST_pathGraph_twoCluster {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.IsMST ⊤ (edgeWeight (twoClusterDist n) (twoClusterDist_symm n)) (pathGraph n) := by
  classical
  refine ⟨⟨le_top, isTree_pathGraph (by omega)⟩, fun T' hT' => ?_⟩
  rw [edgeWeightSum_pathGraph_twoCluster hn, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  obtain ⟨w⟩ := hT'.2.connected ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  obtain ⟨e, he, a, b, hEq, ha, hb⟩ :=
    walk_exists_cut_edge (fun x : Fin n => x.val < n - 2) w (by dsimp; omega) (by dsimp; omega)
  have he_mem : s(a, b) ∈ T'.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, ← hEq]
    exact w.edges_subset_edgeSet he
  have h1 : edgeWeight (twoClusterDist n) (twoClusterDist_symm n) s(a, b) = 1 := by
    simp [twoClusterDist, ha, hb]
  calc
    (1 : ℝ) = edgeWeight (twoClusterDist n) (twoClusterDist_symm n) s(a, b) := h1.symm
    _ ≤ ∑ e' ∈ T'.edgeFinset, edgeWeight (twoClusterDist n) (twoClusterDist_symm n) e' := by
      refine Finset.single_le_sum (fun e' _ => ?_) he_mem
      induction e' using Sym2.ind with
      | _ u v =>
        rw [edgeWeight_mk]
        exact twoClusterDist_nonneg n u v

/-- Standard consecutive-pair perfect matching `2k ↔ 2k + 1` on `Fin n` for even `n`. -/
def stdMatching {n : ℕ} (heven : Even n) : TauCeti.PerfectMatching (Fin n) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun i : Fin n => if h : i.val % 2 = 0 then ⟨i.val + 1, by obtain ⟨k, hk⟩ := heven; omega⟩
      else ⟨i.val - 1, by omega⟩)
    (fun i => by
      by_cases h : i.val % 2 = 0
      · ext; simp only [h, ↓reduceDIte]
        have h1 : (i.val + 1) % 2 ≠ 0 := by omega
        simp [h1]
      · ext; simp only [h, ↓reduceDIte]
        have h1 : (i.val - 1) % 2 = 0 := by omega
        simp only [h1, ↓reduceDIte]
        omega)
    (fun i => by
      by_cases h : i.val % 2 = 0
      · simp only [h, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      · simp only [h, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)

/-- Value of `stdMatching` on an even or odd index. -/
theorem stdMatching_val_apply {n : ℕ} (heven : Even n) (i : Fin n) :
    ((stdMatching heven).val i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  have h1 : (stdMatching heven).val i =
      if h : i.val % 2 = 0 then ⟨i.val + 1, by obtain ⟨k, hk⟩ := heven; omega⟩
      else ⟨i.val - 1, by omega⟩ :=
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ i
  rw [h1]
  split_ifs <;> rfl

private theorem matchingWeight_stdMatching_twoCluster {n : ℕ} (heven : Even n) :
    matchingWeight (twoClusterDist n) (stdMatching heven) = 0 := by
  rw [matchingWeight_eq_half_sum]
  have hzero : ∀ i : Fin n, twoClusterDist n i ((stdMatching heven).val i) = 0 := by
    intro i
    unfold twoClusterDist
    rw [stdMatching_val_apply heven i]
    obtain ⟨k, hk⟩ := heven
    by_cases hm : i.val % 2 = 0
    · simp only [hm, ↓reduceIte]
      have hiff : (i.val < n - 2) ↔ (i.val + 1 < n - 2) := by omega
      simp [hiff]
    · simp only [hm, ↓reduceIte]
      have hiff : (i.val < n - 2) ↔ (i.val - 1 < n - 2) := by omega
      simp [hiff]
  simp [hzero]

private theorem list_sum_zipWith_ge_two {n : ℕ} (hn : 4 ≤ n)
    (C : List (Fin n)) (hperm : C.Perm (List.finRange n)) :
    2 ≤ realCycleCost (twoClusterDist n) C := by
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ C := hperm.mem_iff.mpr (List.mem_finRange _)
  have h1 : (⟨n - 1, by omega⟩ : Fin n) ∈ C := hperm.mem_iff.mpr (List.mem_finRange _)
  obtain ⟨P, Q, hC⟩ := List.append_of_mem h0
  have hrot : realCycleCost (twoClusterDist n) C =
      realCycleCost (twoClusterDist n) (⟨0, by omega⟩ :: (Q ++ P)) := by
    rw [hC, realCycleCost_append_comm]
    rfl
  rw [hrot]
  have h1' : (⟨n - 1, by omega⟩ : Fin n) ∈ Q ++ P := by
    have : (⟨n - 1, by omega⟩ : Fin n) ∈ ⟨0, by omega⟩ :: (Q ++ P) := by
      have hp : (⟨0, by omega⟩ :: (Q ++ P)).Perm C := by
        rw [hC]
        change ((⟨0, by omega⟩ :: Q) ++ P).Perm (P ++ (⟨0, by omega⟩ :: Q))
        exact List.perm_append_comm
      exact hp.mem_iff.mpr h1
    rcases List.mem_cons.mp this with heq | hmem
    · exfalso; have := congrArg Fin.val heq; dsimp at this; omega
    · exact hmem
  obtain ⟨A, B, hQP⟩ := List.append_of_mem h1'
  rw [hQP]
  have hwalk_nn : ∀ (a b : Fin n) (L : List (Fin n)),
      0 ≤ (List.zipWith (stepDist (twoClusterDist n)) (a :: L) (L ++ [b])).sum := by
    intro a b L
    induction L generalizing a with
    | nil => simp [stepDist_nonneg (twoClusterDist_nonneg n)]
    | cons y L' ih' =>
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
      exact add_nonneg (stepDist_nonneg (twoClusterDist_nonneg n) a y) (ih' y)
  have hwalk_ge : ∀ (P : Fin n → Prop) (a b : Fin n) (L : List (Fin n)),
      P a → ¬P b →
      (∀ u v : Fin n, P u → ¬P v → 1 ≤ stepDist (twoClusterDist n) u v) →
      1 ≤ (List.zipWith (stepDist (twoClusterDist n)) (a :: L) (L ++ [b])).sum := by
    intro P a b L
    induction L generalizing a with
    | nil =>
      intro ha hb hge
      simp only [List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.sum_cons, List.sum_nil, add_zero]
      exact hge a b ha hb
    | cons x L ih =>
      intro ha hb hge
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons]
      have hnn1 : 0 ≤ stepDist (twoClusterDist n) a x :=
        stepDist_nonneg (twoClusterDist_nonneg n) a x
      have hnn2 := hwalk_nn x b L
      by_cases hx : P x
      · have := ih x hx hb hge; linarith
      · have := hge a x ha hx; linarith
  have hcost_split :
      realCycleCost (twoClusterDist n) (⟨0, by omega⟩ :: (A ++ ⟨n - 1, by omega⟩ :: B)) =
      (List.zipWith (stepDist (twoClusterDist n))
        (⟨0, by omega⟩ :: A) (A ++ [⟨n - 1, by omega⟩])).sum +
      (List.zipWith (stepDist (twoClusterDist n))
        (⟨n - 1, by omega⟩ :: B) (B ++ [⟨0, by omega⟩])).sum := by
    rw [realCycleCost_eq_sum_zipWith]
    rw [show (⟨0, by omega⟩ :: (A ++ ⟨n - 1, by omega⟩ :: B)).rotate 1 =
        (A ++ ⟨n - 1, by omega⟩ :: B) ++ [⟨0, by omega⟩] by
      simp [List.rotate_cons_succ]]
    have hzip : List.zipWith (stepDist (twoClusterDist n))
        (⟨0, by omega⟩ :: (A ++ ⟨n - 1, by omega⟩ :: B))
        ((A ++ ⟨n - 1, by omega⟩ :: B) ++ [⟨0, by omega⟩]) =
      List.zipWith (stepDist (twoClusterDist n))
        (⟨0, by omega⟩ :: A) (A ++ [⟨n - 1, by omega⟩]) ++
      List.zipWith (stepDist (twoClusterDist n))
        (⟨n - 1, by omega⟩ :: B) (B ++ [⟨0, by omega⟩]) := by
      have h1 : (⟨0, by omega⟩ :: (A ++ ⟨n - 1, by omega⟩ :: B)) =
          (⟨0, by omega⟩ :: A) ++ (⟨n - 1, by omega⟩ :: B) := rfl
      have h2 : ((A ++ ⟨n - 1, by omega⟩ :: B) ++ [⟨0, by omega⟩]) =
          (A ++ [⟨n - 1, by omega⟩]) ++ (B ++ [⟨0, by omega⟩]) := by simp
      rw [h1, h2, List.zipWith_append]
      simp
    rw [hzip, List.sum_append]
  rw [hcost_split]
  have hleg1 := hwalk_ge (fun x : Fin n => x.val < n - 2) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ A
    (by dsimp; omega) (by dsimp; omega) (fun u v hu hv => by
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      simp [stepDist_of_ne _ hne, twoClusterDist, hu, hv])
  have hleg2 := hwalk_ge (fun x : Fin n => ¬(x.val < n - 2)) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ B
    (by dsimp; omega) (by dsimp; omega) (fun u v hu hv => by
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      simp [stepDist_of_ne _ hne, twoClusterDist, hu, hv])
  linarith

/-- **Counterexample to `main.tex:188-190, 213-215`**: for every even `n ≥ 4`, there exists a
nonnegative symmetric triangle-inequality distance matrix `d` on `Fin n` (with `d i i = 0`), a
minimum spanning tree `T`, and a minimum-weight perfect matching `M` such that `d(T) = 1`,
`d(M) = 0`, and *every* Hamiltonian cycle `C` has length at least `2 > d(T) + d(M)`. -/
theorem no_hamiltonianCycle_le_mst_add_matching {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    ∃ (d : Fin n → Fin n → ℝ) (_ : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
      (_ : ∀ u v w, d u w ≤ d u v + d v w) (_ : ∀ u, d u u = 0)
      (T : SimpleGraph (Fin n)) (M : TauCeti.PerfectMatching (Fin n)),
      SimpleGraph.IsMST ⊤ (edgeWeight d hsymm) T ∧
      IsMinPerfectMatching d M ∧
      SimpleGraph.edgeWeightSum T (edgeWeight d hsymm) = 1 ∧
      matchingWeight d M = 0 ∧
      ∀ C : List (Fin n), C.Perm (List.finRange n) →
        SimpleGraph.edgeWeightSum T (edgeWeight d hsymm) + matchingWeight d M <
          realCycleCost d C := by
  refine ⟨twoClusterDist n, twoClusterDist_nonneg n, twoClusterDist_symm n,
    twoClusterDist_triangle n, twoClusterDist_self n, pathGraph n, stdMatching heven,
    isMST_pathGraph_twoCluster hn, ?_, edgeWeightSum_pathGraph_twoCluster hn,
    matchingWeight_stdMatching_twoCluster heven, ?_⟩
  · refine isMinPerfectMatching_of_forall_le fun M' => ?_
    rw [matchingWeight_stdMatching_twoCluster heven]
    exact matchingWeight_nonneg (twoClusterDist_nonneg n) M'
  · intro C hC
    rw [edgeWeightSum_pathGraph_twoCluster hn, matchingWeight_stdMatching_twoCluster heven,
      add_zero]
    have h2 := list_sum_zipWith_ge_two hn C hC
    linarith

/-! ### Real-valued shortcutting and the repaired Star + Matching Euler tour -/

/-- Closed-walk cost from `a` equals the sum along consecutive pairs of `a :: L ++ [a]`. -/
theorem realCycleCost_cons_eq_sum_consecutivePairs {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (a : V) (L : List V) :
    realCycleCost d (a :: L) = ((a :: L ++ [a]).consecutivePairs.map
      fun e => stepDist d e.1 e.2).sum := by
  have hrot : (a :: L).rotate 1 = L ++ [a] := by simp [List.rotate_cons_succ]
  have hz := List.zip_append (r₁ := [a]) (r₂ := ([] : List V))
    (show (a :: L).length = (L ++ [a]).length by simp)
  rw [List.append_nil, List.zip_nil_right, List.append_nil] at hz
  have ht : (a :: L ++ [a]).tail = L ++ [a] := rfl
  rw [realCycleCost_eq_sum_zipWith, hrot, ← List.map_uncurry_zip_eq_zipWith, List.consecutivePairs,
    ht, hz]
  rfl

private theorem sum_walk_real_le_of_sublist {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    {l₁ l₂ : List V} (h : l₁.Sublist l₂) (a b : V) :
    ((a :: l₁ ++ [b]).consecutivePairs.map fun e => stepDist d e.1 e.2).sum ≤
      ((a :: l₂ ++ [b]).consecutivePairs.map fun e => stepDist d e.1 e.2).sum := by
  induction h generalizing a with
  | slnil => exact le_rfl
  | cons x _ ih =>
    refine (ih a).trans ?_
    rename_i l₁ l₂ _
    rcases l₂ with _ | ⟨y, _⟩ <;>
      simp only [List.cons_append, List.nil_append, List.consecutivePairs_cons_cons,
        List.consecutivePairs_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, ← add_assoc]
    · exact stepDist_triangle hnonneg htri a x b
    · linarith [stepDist_triangle hnonneg htri a x y]
  | cons_cons x _ ih =>
    simpa only [List.cons_append, List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons,
      add_le_add_iff_left] using ih x

/-- **Shortcutting in `ℝ`**: under nonnegativity and the triangle inequality, skipping vertices
of a closed walk does not increase `realCycleCost`. -/
theorem realCycleCost_le_of_sublist {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (htri : ∀ u v w, d u w ≤ d u v + d v w)
    {l₁ l₂ : List V} (h : l₁.Sublist l₂) : realCycleCost d l₁ ≤ realCycleCost d l₂ := by
  cases l₁ with
  | nil => rw [realCycleCost_nil]; exact realCycleCost_nonneg hnonneg l₂
  | cons a l =>
    obtain ⟨r₁, r₂, rfl, ha, hl⟩ := List.cons_sublist_iff.mp h
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
    have hrot : realCycleCost d (P ++ a :: Q ++ r₂) = realCycleCost d (a :: (Q ++ r₂ ++ P)) := by
      rw [List.append_assoc, realCycleCost_append_comm]
      simp
    rw [hrot, realCycleCost_cons_eq_sum_consecutivePairs,
      realCycleCost_cons_eq_sum_consecutivePairs]
    exact sum_walk_real_le_of_sublist hnonneg htri
      ((hl.trans (List.sublist_append_right Q r₂)).trans (List.sublist_append_left _ P)) a a

/-- **Shortcutting an Euler circuit in `ℝ`** (real-valued counterpart of
`Cslib.Algorithms.Lean.TSP.cycleCost_dedup_le_of_isEulerCircuit`): the distinct vertices of an
Euler circuit of a nonempty multigraph `H` form a closed walk costing at most the weight of `H`. -/
theorem realCycleCost_dedup_le_of_isEulerCircuit {V : Type*} [DecidableEq V] {d : V → V → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    {H : List (V × V)} {u : V} {w : List V} (hw : IsEulerCircuit H u w) (hH : H ≠ []) :
    realCycleCost d w.dedup ≤ (H.map fun e => stepDist d e.1 e.2).sum := by
  rw [← sum_map_consecutivePairs_eq (stepDist_symm hsymm) hw]
  obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.mp hw.head
  obtain ⟨R, rfl⟩ : ∃ R, w' = R ++ [u] := by
    cases w' with
    | nil =>
      have hp := hw.perm
      simp only [List.consecutivePairs_singleton, List.map_nil] at hp
      exact absurd (List.map_eq_nil_iff.mp hp.symm.eq_nil) hH
    | cons b w' => exact List.getLast?_eq_some_iff.mp (List.getLast?_cons_cons ▸ hw.getLast)
  rw [List.dedup_cons_of_mem (by simp)]
  refine (realCycleCost_le_of_sublist hnonneg htri (List.dedup_sublist _)).trans ?_
  rw [realCycleCost_append_comm, List.singleton_append, realCycleCost_cons_eq_sum_consecutivePairs]
  simp

/-- Edge list of the spanning star centered at `i₀` on `Fin n`. -/
private def starEdgeList {n : ℕ} (i₀ : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).erase i₀).map fun j => (i₀, j)

/-- Edge list of a perfect matching `M` on `Fin n`, keeping each edge `{x, M x}` once with
`x.val < (M x).val`. -/
private def matchingEdgeList {n : ℕ} (M : TauCeti.PerfectMatching (Fin n)) :
    List (Fin n × Fin n) :=
  ((List.finRange n).filter fun x => decide (x.val < (M.val x).val)).map fun x => (x, M.val x)

private theorem degree_starEdgeList {n : ℕ} (i₀ x : Fin n) :
    degree (starEdgeList i₀) x = if x = i₀ then n - 1 else 1 := by
  have haux : ∀ (L : List (Fin n)), L.Nodup → i₀ ∉ L →
      degree (L.map fun j => (i₀, j)) x = if x = i₀ then L.length else if x ∈ L then 1 else 0 := by
    intro L
    induction L with
    | nil => intro _ _; simp [degree_nil]
    | cons y L ih =>
      intro hnd hi0
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons, not_or] at hi0
      simp only [List.map_cons, degree_cons, ih hnd.2 hi0.2, List.length_cons, List.mem_cons, ends]
      by_cases hxi : x = i₀
      · subst hxi
        have hiy : x ≠ y := hi0.1
        simp [hiy]; omega
      · by_cases hxy : x = y
        · subst hxy
          simp [hxi, hnd.1]
        · simp [hxi, hxy]
  have hnd : ((List.finRange n).erase i₀).Nodup := (List.nodup_finRange n).erase i₀
  have hnotmem : i₀ ∉ (List.finRange n).erase i₀ :=
    fun h => ((List.nodup_finRange n).mem_erase_iff.mp h).1 rfl
  rw [starEdgeList, haux _ hnd hnotmem]
  by_cases hxi : x = i₀
  · subst hxi
    simp [List.length_erase_of_mem (List.mem_finRange x)]
  · have hxmem : x ∈ (List.finRange n).erase i₀ :=
      (List.nodup_finRange n).mem_erase_iff.mpr ⟨hxi, List.mem_finRange x⟩
    simp [hxi, hxmem]

private theorem degree_matchingEdgeList {n : ℕ} (M : TauCeti.PerfectMatching (Fin n)) (x : Fin n) :
    degree (matchingEdgeList M) x = 1 := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      (∀ a ∈ L, a.val < (M.val a).val) →
      degree (L.map fun a => (a, M.val a)) x =
        (if x ∈ L then 1 else 0) + (if M.val x ∈ L then 1 else 0) := by
    intro L
    induction L with
    | nil => intro _ _; simp [degree_nil]
    | cons a L ih =>
      intro hnd hlt
      rw [List.nodup_cons] at hnd
      have ha : a.val < (M.val a).val := hlt a List.mem_cons_self
      have hL : ∀ b ∈ L, b.val < (M.val b).val := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, degree_cons, ih hnd.2 hL, ends, List.mem_cons]
      have hne : a ≠ M.val a := fun h => by have := congrArg Fin.val h; omega
      have hMa : M.val x = a ↔ x = M.val a := by
        constructor
        · intro h; rw [← h, M.prop.apply_apply]
        · intro h; rw [h, M.prop.apply_apply]
      by_cases hxa : x = a
      · subst hxa
        have hMxnot : M.val x ∉ L := fun hm => by
          have := hL _ hm; rw [M.prop.apply_apply] at this; omega
        simp [hne, hnd.1, hMxnot]
      · by_cases hxMa : x = M.val a
        · subst hxMa
          have hMx : M.val (M.val a) = a := M.prop.apply_apply a
          have hManot : M.val a ∉ L := fun hm => by
            have := hL _ hm; rw [hMx] at this; omega
          simp [hxa, hMx, hnd.1, hManot]
        · have hMxa : M.val x ≠ a := fun h => hxMa (hMa.mp h)
          simp [hxa, hxMa, hMxa]
  set L := (List.finRange n).filter fun a => decide (a.val < (M.val a).val)
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  have hlt : ∀ a ∈ L, a.val < (M.val a).val := fun a ha => by
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
    exact ha
  rw [matchingEdgeList, haux L hnd hlt]
  have hne : x.val ≠ (M.val x).val := fun h => M.prop.apply_ne x (Fin.ext h).symm
  by_cases h : x.val < (M.val x).val
  · have h1 : x ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact h
    have h2 : M.val x ∉ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        M.prop.apply_apply]
      omega
    simp [h1, h2]
  · have h' : (M.val x).val < x.val := by omega
    have h1 : x ∉ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact h
    have h2 : M.val x ∈ L := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        M.prop.apply_apply]
      exact h'
    simp [h1, h2]

private theorem sum_starEdgeList {n : ℕ} (d : Fin n → Fin n → ℝ) (i₀ : Fin n) :
    ((starEdgeList i₀).map fun e => stepDist d e.1 e.2).sum = starWeight d i₀ := by
  unfold starEdgeList
  rw [starWeight_eq_sum, List.map_map]
  have hcongr : ((List.finRange n).erase i₀).map ((fun e : Fin n × Fin n => stepDist d e.1 e.2) ∘
      fun j => (i₀, j)) = ((List.finRange n).erase i₀).map fun j => d i₀ j := by
    refine List.map_congr_left fun j hj => ?_
    have hne : j ≠ i₀ := ((List.nodup_finRange n).mem_erase_iff.mp hj).1
    exact stepDist_of_ne d hne.symm
  rw [hcongr]
  have hnd : ((List.finRange n).erase i₀).Nodup := (List.nodup_finRange n).erase i₀
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext x
  simp [(List.nodup_finRange n).mem_erase_iff]

private theorem sum_matchingEdgeList {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (M : TauCeti.PerfectMatching (Fin n)) :
    ((matchingEdgeList M).map fun e => stepDist d e.1 e.2).sum = matchingWeight d M := by
  unfold matchingEdgeList
  rw [matchingWeight_eq_half_sum, List.map_map]
  set L := (List.finRange n).filter fun x => decide (x.val < (M.val x).val)
  have hcongr : L.map ((fun e : Fin n × Fin n => stepDist d e.1 e.2) ∘ fun x => (x, M.val x)) =
      L.map fun x => d x (M.val x) := by
    refine List.map_congr_left fun x _ => stepDist_of_ne d (M.prop.apply_ne x).symm
  rw [hcongr]
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  rw [← List.sum_toFinset _ hnd]
  set S : Finset (Fin n) := Finset.univ.filter fun x => x.val < (M.val x).val
  have hto : L.toFinset = S := by
    ext x; simp [L, S]
  rw [hto]
  have hcompl : Finset.univ.filter (fun x : Fin n => ¬(x.val < (M.val x).val)) =
      S.image M.val := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S]
    constructor
    · intro hy
      refine ⟨M.val y, ?_, M.prop.apply_apply y⟩
      have hne : y.val ≠ (M.val y).val := fun h => M.prop.apply_ne y (Fin.ext h).symm
      rw [M.prop.apply_apply]
      omega
    · rintro ⟨x, hx, rfl⟩
      rw [M.prop.apply_apply]
      omega
  have hsplit : ∑ x : Fin n, d x (M.val x) =
      (∑ x ∈ S, d x (M.val x)) + (∑ x ∈ S.image M.val, d x (M.val x)) := by
    rw [← hcompl]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n => x.val < (M.val x).val) (fun x => d x (M.val x))).symm
  have himg : ∑ x ∈ S.image M.val, d x (M.val x) = ∑ x ∈ S, d x (M.val x) := by
    rw [Finset.sum_image (fun a _ b _ h => M.val.injective h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [M.prop.apply_apply, hsymm]
  rw [hsplit, himg]
  ring

/-- **Repaired Star + Matching Hamiltonian tour**: shortcut Hierholzer's Euler circuit
(`Cslib.Algorithms.Lean.Euler.eulerCircuit`) on the connected even-degree multigraph
`Star(i₀) ⊎ M`. -/
def starMatchingTour {n : ℕ} (i₀ : Fin n) (M : TauCeti.PerfectMatching (Fin n)) : List (Fin n) :=
  (eulerCircuit (starEdgeList i₀ ++ matchingEdgeList M) i₀).dedup

private theorem isEulerCircuit_starMatching {n : ℕ} (heven : Even n) (i₀ : Fin n)
    (M : TauCeti.PerfectMatching (Fin n)) :
    IsEulerCircuit (starEdgeList i₀ ++ matchingEdgeList M) i₀
      (eulerCircuit (starEdgeList i₀ ++ matchingEdgeList M) i₀) := by
  refine isEulerCircuit_eulerCircuit (fun x => ?_) (fun e _ => ?_)
  · rw [degree_append, degree_starEdgeList, degree_matchingEdgeList]
    split_ifs
    · obtain ⟨k, hk⟩ := heven
      have hpos : 0 < n := Fin.pos i₀
      exact ⟨k, by omega⟩
    · exact ⟨1, by omega⟩
  · by_cases h : e.1 = i₀
    · subst h; exact Relation.EqvGen.refl _
    · have hmem : (i₀, e.1) ∈ starEdgeList i₀ ++ matchingEdgeList M := by
        apply List.mem_append_left
        unfold starEdgeList
        exact List.mem_map.mpr ⟨e.1,
          (List.nodup_finRange n).mem_erase_iff.mpr ⟨h, List.mem_finRange e.1⟩, rfl⟩
      exact (Relation.EqvGen.rel i₀ e.1 hmem).symm

/-- `starMatchingTour i₀ M` visits every vertex of `Fin n` exactly once. -/
theorem starMatchingTour_perm {n : ℕ} (heven : Even n) (i₀ : Fin n)
    (M : TauCeti.PerfectMatching (Fin n)) :
    (starMatchingTour i₀ M).Perm (List.finRange n) := by
  have hw := isEulerCircuit_starMatching heven i₀ M
  refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_finRange n)).mpr fun x => ?_
  simp only [List.mem_dedup, List.mem_finRange, iff_true]
  by_cases h : x = i₀
  · subst h
    exact mem_of_isEulerCircuit hw (Relation.EqvGen.refl _)
  · have hmem : (i₀, x) ∈ starEdgeList i₀ ++ matchingEdgeList M := by
      apply List.mem_append_left
      unfold starEdgeList
      exact List.mem_map.mpr ⟨x,
        (List.nodup_finRange n).mem_erase_iff.mpr ⟨h, List.mem_finRange x⟩, rfl⟩
    exact mem_of_isEulerCircuit hw (Relation.EqvGen.rel i₀ x hmem).symm

/-- **Star + Matching tour cost bound**: for even `n ≥ 2` and a symmetric triangle-inequality
distance `d`, the shortcut Euler tour of `Star(i₀) ⊎ M` has length at most `s(i₀) + d(M)`. -/
theorem realCycleCost_starMatchingTour_le {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (i₀ : Fin n) (M : TauCeti.PerfectMatching (Fin n)) :
    realCycleCost d (starMatchingTour i₀ M) ≤ starWeight d i₀ + matchingWeight d M := by
  have hw := isEulerCircuit_starMatching heven i₀ M
  have hH : starEdgeList i₀ ++ matchingEdgeList M ≠ [] := by
    intro hnil
    have h1 := List.append_eq_nil_iff.mp hnil
    have hlen := congrArg List.length h1.1
    simp [starEdgeList, List.length_erase_of_mem (List.mem_finRange i₀)] at hlen
    omega
  refine (realCycleCost_dedup_le_of_isEulerCircuit hnonneg hsymm htri hw hH).trans_eq ?_
  rw [List.map_append, List.sum_append, sum_starEdgeList, sum_matchingEdgeList hsymm]

/-- **Sharp repair of `main.tex:188-190, 213-215`**: for even `n ≥ 2`, symmetric
triangle-inequality distances `d`, and any perfect matching `M`, choosing `i₀` minimizing `s(i)`
yields a Hamiltonian cycle `C` with `realCycleCost d C ≤ Δ / n + d(M)`. -/
theorem exists_hamiltonianCycle_le_avg_star_add_matching {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {d : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w) (M : TauCeti.PerfectMatching (Fin n)) :
    ∃ C : List (Fin n), C.Perm (List.finRange n) ∧
      realCycleCost d C ≤ totalStarWeight d / (n : ℝ) + matchingWeight d M := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (starWeight d) Finset.univ_nonempty
  refine ⟨starMatchingTour i₀ M, starMatchingTour_perm heven i₀ M, ?_⟩
  have htour := realCycleCost_starMatchingTour_le heven hn hnonneg hsymm htri i₀ M
  have havg : (n : ℝ) * starWeight d i₀ ≤ totalStarWeight d := by
    rw [totalStarWeight_eq_sum]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      hmin i (Finset.mem_univ i)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv : starWeight d i₀ ≤ totalStarWeight d / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  linarith

end Papers.arxiv_2108_08444
