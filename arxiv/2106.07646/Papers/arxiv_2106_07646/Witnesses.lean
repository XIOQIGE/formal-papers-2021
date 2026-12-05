module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Comments on Sen's restricted
   preferences and rational choice", arXiv:2106.07646 (v1), https://arxiv.org/abs/2106.07646.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07646.ConditionC
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Concrete Voting Witnesses and Comparison with Sen's Value-Restriction

This module provides non-degenerate intended-domain witnesses for the definitions and theorems of
Labib Haddad, *"Comments on Sen's restricted preferences and rational choice"*
(`arXiv:2106.07646v1`), and formalizes the relationship between Haddad's Condition `(C)` and
Sen's triplewise value-restriction discussed in the final section ("A quotation", lines 252–275).

## Main declarations

- `Papers.arxiv_2106_07646.condorcetThreeProf`, `Papers.arxiv_2106_07646.transitiveThreeProf`:
  three-voter Condorcet cycle (`1, 3, 5`) and transitive (`1, 2, 4`) profiles under odd majority.
- `Papers.arxiv_2106_07646.evenCastingVoteTransitiveProf`: four-voter profile illustrating why
  pure majority fails on even assemblies while casting-vote majority recovers Condition `(C)`.
- `Papers.arxiv_2106_07646.conditionC_dictator`: every dictatorship satisfies Condition `(C)` for
  all voter profiles.
- `Papers.arxiv_2106_07646.IsSenValueRestricted`,
  `Papers.arxiv_2106_07646.conditionC_of_isSenValueRestricted`,
  `Papers.arxiv_2106_07646.exists_majority_conditionC_not_isSenValueRestricted`: proof that Sen's
  triplewise value-restriction implies Condition `(C)` in every Guilbaud voting system, together
  with a five-voter majority witness satisfying Condition `(C)` while violating value-restriction.

## Source correspondence

- `main.tex`, Introduction, "On Guilbaud's voting systems", "The
  problem", and "A quotation" (lines 94–140, 250–275): `condorcetThreeProf`,
  `transitiveThreeProf`, `evenCastingVoteTransitiveProf`, `conditionC_dictator`,
  `IsSenValueRestricted`, `conditionC_of_isSenValueRestricted`,
  `exists_majority_conditionC_not_isSenValueRestricted`.

## Formalization Notes

None in this section.
-/

namespace Papers.arxiv_2106_07646

public section

open Set

private lemma finSixCasesW {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (p : ZMod 6) : P p := by
  rcases p with ⟨i, hi⟩
  interval_cases i
  exacts [h0, h1, h2, h3, h4, h5]

private lemma two_le_ncard_of_pair {α : Type*} [Finite α] (a b : α) (hne : a ≠ b)
    (S : Set α) (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ S.ncard := by
  classical
  have hsub : (({a, b} : Finset α) : Set α) ⊆ S := by
    intro m hm
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hne
  have hle := ncard_le_ncard hsub (toFinite S)
  rw [ncard_coe_finset, hcard] at hle
  exact hle

/-! ### 1. Three-Voter Majority Witnesses (Condorcet Cycle vs. Linear Decision) -/

section ThreeVoterWitnesses

/-- Classic three-voter Condorcet cycle profile on `Fin 3`: voter `0` holds `1` (`a > b > c`),
voter `1` holds `3` (`c > a > b`), and voter `2` holds `5` (`b > c > a`). -/
@[instance_reducible]
def condorcetThreeProf (m : Fin 3) : LinearOrder (Fin 3) :=
  match m.val with
  | 0 => ranking 1
  | 1 => ranking 3
  | _ => ranking 5

/-- Under odd majority on `Fin 3`, `condorcetThreeProf` yields the directed $3$-cycle
`Digraph.cycTournamentFinThree` (`a > b > c > a`). -/
theorem collectivePref_condorcetThreeProf :
    collectivePref (majorityFamily (Fin 3)) condorcetThreeProf = Digraph.cycTournamentFinThree := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  have hT : (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf).IsTournament :=
    isTournament_collectivePref (isGuilbaudFamily_majority_of_odd hodd) condorcetThreeProf
  have h01 : (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf).Adj 0 1 := by
    rw [collectivePref_adj, mem_majorityFamily_iff, Fintype.card_fin]
    have h2 : 2 ≤ ({m : Fin 3 | @LT.lt (Fin 3) (condorcetThreeProf m).toLT 1 0}).ncard :=
      two_le_ncard_of_pair 0 1 (by decide) _
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_one]; decide)
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_three]; decide)
    omega
  have h12 : (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf).Adj 1 2 := by
    rw [collectivePref_adj, mem_majorityFamily_iff, Fintype.card_fin]
    have h2 : 2 ≤ ({m : Fin 3 | @LT.lt (Fin 3) (condorcetThreeProf m).toLT 2 1}).ncard :=
      two_le_ncard_of_pair 0 2 (by decide) _
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_one]; decide)
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_five]; decide)
    omega
  have h20 : (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf).Adj 2 0 := by
    rw [collectivePref_adj, mem_majorityFamily_iff, Fintype.card_fin]
    have h2 : 2 ≤ ({m : Fin 3 | @LT.lt (Fin 3) (condorcetThreeProf m).toLT 0 2}).ncard :=
      two_le_ncard_of_pair 1 2 (by decide) _
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_three]; decide)
        (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_five]; decide)
    omega
  have hcyc : IsCyclicThree (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf) := by
    rw [isCyclicThree_iff]
    exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12, h20⟩
  rcases (isCyclicThree_iff_eq_cycTournamentFinThree hT).mp hcyc with h | hrev
  · exact h
  · have h10 : (collectivePref (majorityFamily (Fin 3)) condorcetThreeProf).Adj 1 0 := by
      rw [hrev, Digraph.reverse_adj, Digraph.cycTournamentFinThree_adj]
      decide
    exact absurd h10 (hT.isOriented.not_adj_symm h01)

/-- `condorcetThreeProf` fails Condition `(C)` under three-voter majority, matching its cyclic
collective preference. -/
theorem not_conditionC_condorcetThreeProf :
    ¬ ConditionC (majorityFamily (Fin 3)) condorcetThreeProf := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  rw [conditionC_iff_not_isCyclicThree (isGuilbaudFamily_majority_of_odd hodd)]
  push Not
  rw [collectivePref_condorcetThreeProf]
  exact (isCyclicThree_iff_eq_cycTournamentFinThree Digraph.isTournament_cycTournamentFinThree).mpr
    (.inl rfl)

/-- Three-voter majority profile satisfying Condition `(C)`: voters hold `1` (`a > b > c`),
`2` (`a > c > b`), and `4` (`c > b > a`). -/
@[instance_reducible]
def transitiveThreeProf (m : Fin 3) : LinearOrder (Fin 3) :=
  match m.val with
  | 0 => ranking 1
  | 1 => ranking 2
  | _ => ranking 4

/-- `transitiveThreeProf` satisfies Condition `(C)` and produces the linear collective ranking `2`
(`a > c > b`). -/
theorem conditionC_and_collectivePref_transitiveThreeProf :
    IsGuilbaudFamily (majorityFamily (Fin 3)) ∧
      ConditionC (majorityFamily (Fin 3)) transitiveThreeProf ∧
      collectivePref (majorityFamily (Fin 3)) transitiveThreeProf = prefDigraph (ranking 2) := by
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  have hG : IsGuilbaudFamily (majorityFamily (Fin 3)) := isGuilbaudFamily_majority_of_odd hodd
  have hC0 : ConditionCAt (majorityFamily (Fin 3)) transitiveThreeProf 0 := by
    rw [conditionCAt_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_majorityFamily_iff, Fintype.card_fin]
      have h2 : 2 ≤ (coalition₃ transitiveThreeProf 0 (0 + 1) (0 + 2)).ncard :=
        two_le_ncard_of_pair 0 1 (by decide) _
          (by rw [mem_coalition₃_iff]; exact .inr (.inl rfl))
          (by rw [mem_coalition₃_iff]; exact .inr (.inr rfl))
      omega
    · rw [mem_majorityFamily_iff, Fintype.card_fin]
      have h2 : 2 ≤ (coalition₃ transitiveThreeProf (0 + 1) (0 + 2) (0 + 3)).ncard :=
        two_le_ncard_of_pair 0 1 (by decide) _
          (by rw [mem_coalition₃_iff]; exact .inl rfl)
          (by rw [mem_coalition₃_iff]; exact .inr (.inl rfl))
      omega
  have hcoll :
      collectivePref (majorityFamily (Fin 3)) transitiveThreeProf = prefDigraph (ranking 2) := by
    rcases collectivePref_eq_succ_or_add_two_of_conditionCAt hG transitiveThreeProf hC0 with
      h1 | h2
    · exfalso
      have hadj21 : (collectivePref (majorityFamily (Fin 3)) transitiveThreeProf).Adj 2 1 := by
        rw [collectivePref_adj, mem_majorityFamily_iff, Fintype.card_fin]
        have h2' : 2 ≤ ({m : Fin 3 | @LT.lt (Fin 3) (transitiveThreeProf m).toLT 1 2}).ncard :=
          two_le_ncard_of_pair 1 2 (by decide) _
            (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_two]; decide)
            (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_four]; decide)
        omega
      rw [h1, zero_add, prefDigraph_adj, ranking_lt_iff, rankScore_one, rankScore_one] at hadj21
      exact absurd hadj21 (by decide)
    · simpa only [zero_add] using h2
  exact ⟨hG, (conditionC_iff).mpr ⟨0, hC0⟩, hcoll⟩

end ThreeVoterWitnesses

/-! ### 2. Even Assemblies, Casting Votes, and Dictatorships -/

section EvenAndDictatorWitnesses

/-- Strict majority without a tie-breaking rule fails to be a Guilbaud voting system on `Fin 4`. -/
theorem not_isGuilbaudFamily_majority_finFour : ¬ IsGuilbaudFamily (majorityFamily (Fin 4)) :=
  not_isGuilbaudFamily_majority_of_even ⟨0⟩ (by decide : Even (Fintype.card (Fin 4)))

/-- Four-voter profile `(1, 2, 4, 5)` under casting-vote majority with tie-breaker `0 : Fin 4`:
voter `0` breaks the `2–2` tie between `a` and `b` in favor of `a > b`. -/
@[instance_reducible]
def evenCastingVoteTransitiveProf (m : Fin 4) : LinearOrder (Fin 3) :=
  match m.val with
  | 0 => ranking 1
  | 1 => ranking 2
  | 2 => ranking 4
  | _ => ranking 5

/-- Under `castingVoteMajorityFamily (0 : Fin 4)`, `evenCastingVoteTransitiveProf` satisfies
Condition `(C)` and produces the linear collective ranking `1` (`a > b > c`). -/
theorem conditionC_and_collectivePref_evenCastingVoteTransitiveProf :
    IsGuilbaudFamily (castingVoteMajorityFamily (0 : Fin 4)) ∧
      ConditionC (castingVoteMajorityFamily (0 : Fin 4)) evenCastingVoteTransitiveProf ∧
      collectivePref (castingVoteMajorityFamily (0 : Fin 4)) evenCastingVoteTransitiveProf =
        prefDigraph (ranking 1) := by
  have hG : IsGuilbaudFamily (castingVoteMajorityFamily (0 : Fin 4)) :=
    isGuilbaudFamily_castingVoteMajority 0
  have hC0 :
      ConditionCAt (castingVoteMajorityFamily (0 : Fin 4)) evenCastingVoteTransitiveProf 0 := by
    rw [conditionCAt_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_castingVoteMajorityFamily_iff, Fintype.card_fin]
      have h0mem :
          (0 : Fin 4) ∈ coalition₃ evenCastingVoteTransitiveProf 0 (0 + 1) (0 + 2) := by
        rw [mem_coalition₃_iff]; exact .inr (.inl rfl)
      have h2 : 2 ≤ (coalition₃ evenCastingVoteTransitiveProf 0 (0 + 1) (0 + 2)).ncard :=
        two_le_ncard_of_pair 0 1 (by decide) _ h0mem
          (by rw [mem_coalition₃_iff]; exact .inr (.inr rfl))
      by_cases hgt : 4 < 2 * (coalition₃ evenCastingVoteTransitiveProf 0 (0 + 1) (0 + 2)).ncard
      · exact .inl hgt
      · exact .inr ⟨by omega, h0mem⟩
    · rw [mem_castingVoteMajorityFamily_iff, Fintype.card_fin]
      have h0mem :
          (0 : Fin 4) ∈ coalition₃ evenCastingVoteTransitiveProf (0 + 1) (0 + 2) (0 + 3) := by
        rw [mem_coalition₃_iff]; exact .inl rfl
      have h2 : 2 ≤ (coalition₃ evenCastingVoteTransitiveProf (0 + 1) (0 + 2) (0 + 3)).ncard :=
        two_le_ncard_of_pair 0 1 (by decide) _ h0mem
          (by rw [mem_coalition₃_iff]; exact .inr (.inl rfl))
      by_cases hgt :
          4 < 2 * (coalition₃ evenCastingVoteTransitiveProf (0 + 1) (0 + 2) (0 + 3)).ncard
      · exact .inl hgt
      · exact .inr ⟨by omega, h0mem⟩
  have hcoll :
      collectivePref (castingVoteMajorityFamily (0 : Fin 4)) evenCastingVoteTransitiveProf =
        prefDigraph (ranking 1) := by
    rcases collectivePref_eq_succ_or_add_two_of_conditionCAt hG
        evenCastingVoteTransitiveProf hC0 with h1 | h2
    · simpa only [zero_add] using h1
    · exfalso
      have hadj12 :
          (collectivePref (castingVoteMajorityFamily (0 : Fin 4))
            evenCastingVoteTransitiveProf).Adj 1 2 := by
        rw [collectivePref_adj, mem_castingVoteMajorityFamily_iff, Fintype.card_fin]
        have h0mem : (0 : Fin 4) ∈
            {m : Fin 4 | @LT.lt (Fin 3) (evenCastingVoteTransitiveProf m).toLT 2 1} := by
          simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_one]
          decide
        have h2' : 2 ≤ ({m : Fin 4 |
            @LT.lt (Fin 3) (evenCastingVoteTransitiveProf m).toLT 2 1}).ncard :=
          two_le_ncard_of_pair 0 3 (by decide) _ h0mem
            (by simp only [mem_ofPred_eq, ranking_lt_iff, rankScore_five]; decide)
        by_cases hgt : 4 < 2 * ({m : Fin 4 |
            @LT.lt (Fin 3) (evenCastingVoteTransitiveProf m).toLT 2 1}).ncard
        · exact .inl hgt
        · exact .inr ⟨by omega, h0mem⟩
      rw [h2, zero_add, prefDigraph_adj, ranking_lt_iff, rankScore_two, rankScore_two] at hadj12
      exact absurd hadj12 (by decide)
  exact ⟨hG, (conditionC_iff).mpr ⟨0, hC0⟩, hcoll⟩

/-- Every dictatorship `dictatorFamily a₀` unconditionally satisfies Condition `(C)` for every
profile assignment `prof : A → LinearOrder (Fin 3)` (matching Haddad, line 139). -/
theorem conditionC_dictator {A : Type*} (a₀ : A) (prof : A → LinearOrder (Fin 3)) :
    ConditionC (dictatorFamily a₀) prof := by
  rw [conditionC_iff_exists_ranking (isGuilbaudFamily_dictator a₀) prof]
  obtain ⟨p, hp, -⟩ := existsUnique_ranking (prof a₀)
  exact ⟨p, (collectivePref_dictator a₀ prof).trans (congrArg prefDigraph hp.symm)⟩

end EvenAndDictatorWitnesses

/-! ### 3. Sen's Triplewise Value-Restriction vs. Condition (C) -/

section SenValueRestriction

/-- **Sen's triplewise value-restriction** (`main.tex`, lines 264–265): there exists a candidate
`c : Fin 3` and a rank level `s : Fin 3` (`2` = best, `1` = middle, `0` = worst) that `c` never
occupies in any assembly member's preference profile. -/
def IsSenValueRestricted {A : Type*} (prof : A → LinearOrder (Fin 3)) : Prop :=
  ∃ c s : Fin 3, ∀ m : A, rankScore (zmodSixEquivLinearOrder.symm (prof m)) c ≠ s

/-- Definitional unfolding of `IsSenValueRestricted`. -/
lemma isSenValueRestricted_def {A : Type*} (prof : A → LinearOrder (Fin 3)) :
    IsSenValueRestricted prof =
      (∃ c s : Fin 3, ∀ m : A, rankScore (zmodSixEquivLinearOrder.symm (prof m)) c ≠ s) := by
  rfl

/-- Characterization of `IsSenValueRestricted`. -/
@[simp, grind =]
theorem isSenValueRestricted_iff {A : Type*} {prof : A → LinearOrder (Fin 3)} :
    IsSenValueRestricted prof ↔
      ∃ c s : Fin 3, ∀ m : A, rankScore (zmodSixEquivLinearOrder.symm (prof m)) c ≠ s := by
  exact Iff.rfl

private lemma sen_forbidden_support_pattern (c s : Fin 3) :
    (∃ r : ZMod 6, ∀ q : ZMod 6, rankScore q c ≠ s →
      q = r ∨ q = r + 1 ∨ q = r + 2 ∨ q = r + 3) ∨
    (∃ r : ZMod 6, ∀ q : ZMod 6, rankScore q c ≠ s →
      q = r ∨ q = r + 1 ∨ q = r + 3 ∨ q = r + 4) := by
  fin_cases c <;> fin_cases s
  · refine .inl ⟨0, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inr ⟨1, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inl ⟨3, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inl ⟨4, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inr ⟨2, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inl ⟨1, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inl ⟨2, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inr ⟨3, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine .inl ⟨5, fun q hq ↦ ?_⟩
    revert hq
    induction q using finSixCasesW <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide

private lemma conditionC_of_supported_on_four_block {A : Type*} {E : Set (Set A)}
    (hE : IsGuilbaudFamily E) {prof : A → LinearOrder (Fin 3)} (r : ZMod 6)
    (hsupp : ∀ m : A, prof m = ranking r ∨ prof m = ranking (r + 1) ∨
      prof m = ranking (r + 2) ∨ prof m = ranking (r + 3)) :
    ConditionC E prof := by
  rw [conditionC_iff]
  by_cases hr0 : coalition prof r ∈ E
  · refine ⟨r - 1, ?_⟩
    rw [conditionCAt_iff]
    refine ⟨hE.mem_of_subset (fun m hm ↦ ?_) hr0, hE.mem_of_subset (fun m hm ↦ ?_) hr0⟩
    · simp only [mem_coalition₃_iff, mem_coalition_iff] at hm ⊢
      right; left
      have h1 : (r - 1 : ZMod 6) + 1 = r := by ring
      rw [h1]
      exact hm
    · simp only [mem_coalition₃_iff, mem_coalition_iff] at hm ⊢
      left
      have h1 : (r - 1 : ZMod 6) + 1 = r := by ring
      rw [h1]
      exact hm
  · by_cases hr3 : coalition prof (r + 3) ∈ E
    · refine ⟨r + 1, ?_⟩
      rw [conditionCAt_iff]
      refine ⟨hE.mem_of_subset (fun m hm ↦ ?_) hr3, hE.mem_of_subset (fun m hm ↦ ?_) hr3⟩
      · simp only [mem_coalition₃_iff, mem_coalition_iff] at hm ⊢
        right; right
        have h12 : (r + 1 : ZMod 6) + 2 = r + 3 := by ring
        rw [h12]
        exact hm
      · simp only [mem_coalition₃_iff, mem_coalition_iff] at hm ⊢
        right; left
        have h12 : (r + 1 : ZMod 6) + 2 = r + 3 := by ring
        rw [h12]
        exact hm
    · have hc0 : (coalition prof r)ᶜ ∈ E := (hE.compl_mem_iff _).mpr hr0
      have hc3 : (coalition prof (r + 3))ᶜ ∈ E := (hE.compl_mem_iff _).mpr hr3
      refine ⟨r, ?_⟩
      rw [conditionCAt_iff]
      refine ⟨hE.mem_of_subset (fun m hm ↦ ?_) hc3, hE.mem_of_subset (fun m hm ↦ ?_) hc0⟩
      · simp only [mem_compl_iff, mem_coalition_iff] at hm
        simp only [mem_coalition₃_iff]
        rcases hsupp m with h0 | h1 | h2 | h3
        · exact .inl h0
        · exact .inr (.inl h1)
        · exact .inr (.inr h2)
        · exact absurd h3 hm
      · simp only [mem_compl_iff, mem_coalition_iff] at hm
        simp only [mem_coalition₃_iff]
        rcases hsupp m with h0 | h1 | h2 | h3
        · exact absurd h0 hm
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr h3)

private lemma conditionC_of_supported_on_opposite_pairs {A : Type*} {E : Set (Set A)}
    (hE : IsGuilbaudFamily E) {prof : A → LinearOrder (Fin 3)} (r : ZMod 6)
    (hsupp : ∀ m : A, prof m = ranking r ∨ prof m = ranking (r + 1) ∨
      prof m = ranking (r + 3) ∨ prof m = ranking (r + 4)) :
    ConditionC E prof := by
  rw [conditionC_iff]
  by_cases hpair : coalition₂ prof r (r + 1) ∈ E
  · refine ⟨r - 1, ?_⟩
    rw [conditionCAt_iff]
    have hsub : coalition₂ prof r (r + 1) ⊆ coalition₃ prof (r - 1) (r - 1 + 1) (r - 1 + 2) := by
      intro m hm
      simp only [mem_coalition₂_iff] at hm
      simp only [mem_coalition₃_iff]
      have h1 : (r - 1 : ZMod 6) + 1 = r := by ring
      have h2 : (r - 1 : ZMod 6) + 2 = r + 1 := by ring
      rw [h1, h2]
      rcases hm with h0 | h1'
      · exact .inr (.inl h0)
      · exact .inr (.inr h1')
    have hsub' :
        coalition₂ prof r (r + 1) ⊆ coalition₃ prof (r - 1 + 1) (r - 1 + 2) (r - 1 + 3) := by
      intro m hm
      simp only [mem_coalition₂_iff] at hm
      simp only [mem_coalition₃_iff]
      have h1 : (r - 1 : ZMod 6) + 1 = r := by ring
      have h2 : (r - 1 : ZMod 6) + 2 = r + 1 := by ring
      rw [h1, h2]
      rcases hm with h0 | h1'
      · exact .inl h0
      · exact .inr (.inl h1')
    exact ⟨hE.mem_of_subset hsub hpair, hE.mem_of_subset hsub' hpair⟩
  · have hc : (coalition₂ prof r (r + 1))ᶜ ∈ E := (hE.compl_mem_iff _).mpr hpair
    refine ⟨r + 2, ?_⟩
    rw [conditionCAt_iff]
    have hsub :
        (coalition₂ prof r (r + 1))ᶜ ⊆ coalition₃ prof (r + 2) (r + 2 + 1) (r + 2 + 2) := by
      intro m hm
      simp only [mem_compl_iff, mem_coalition₂_iff, not_or] at hm
      simp only [mem_coalition₃_iff]
      have h21 : (r + 2 : ZMod 6) + 1 = r + 3 := by ring
      have h22 : (r + 2 : ZMod 6) + 2 = r + 4 := by ring
      rw [h21, h22]
      rcases hsupp m with h0 | h1 | h3 | h4
      · exact absurd h0 hm.1
      · exact absurd h1 hm.2
      · exact .inr (.inl h3)
      · exact .inr (.inr h4)
    have hsub' :
        (coalition₂ prof r (r + 1))ᶜ ⊆
          coalition₃ prof (r + 2 + 1) (r + 2 + 2) (r + 2 + 3) := by
      intro m hm
      simp only [mem_compl_iff, mem_coalition₂_iff, not_or] at hm
      simp only [mem_coalition₃_iff]
      have h21 : (r + 2 : ZMod 6) + 1 = r + 3 := by ring
      have h22 : (r + 2 : ZMod 6) + 2 = r + 4 := by ring
      rw [h21, h22]
      rcases hsupp m with h0 | h1 | h3 | h4
      · exact absurd h0 hm.1
      · exact absurd h1 hm.2
      · exact .inl h3
      · exact .inr (.inl h4)
    exact ⟨hE.mem_of_subset hsub hc, hE.mem_of_subset hsub' hc⟩

/-- **Sen's Possibility Theorem via Condition `(C)`**: for any Guilbaud voting system `(A, E)`
and any triplewise value-restricted profile `prof`, Condition `(C)` holds automatically, and
hence the collective preference is transitive and acyclic. -/
theorem conditionC_of_isSenValueRestricted {A : Type*} {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    {prof : A → LinearOrder (Fin 3)} (hsen : IsSenValueRestricted prof) :
    ConditionC E prof := by
  obtain ⟨c, s, hcs⟩ := hsen
  rcases sen_forbidden_support_pattern c s with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine conditionC_of_supported_on_four_block hE r fun m ↦ ?_
    have hq := hr (zmodSixEquivLinearOrder.symm (prof m)) (hcs m)
    have happly := zmodSixEquivLinearOrder.apply_symm_apply (prof m)
    rw [zmodSixEquivLinearOrder_apply] at happly
    rcases hq with h0 | h1 | h2 | h3
    · left; rw [← h0, happly]
    · right; left; rw [← h1, happly]
    · right; right; left; rw [← h2, happly]
    · right; right; right; rw [← h3, happly]
  · refine conditionC_of_supported_on_opposite_pairs hE r fun m ↦ ?_
    have hq := hr (zmodSixEquivLinearOrder.symm (prof m)) (hcs m)
    have happly := zmodSixEquivLinearOrder.apply_symm_apply (prof m)
    rw [zmodSixEquivLinearOrder_apply] at happly
    rcases hq with h0 | h1 | h3 | h4
    · left; rw [← h0, happly]
    · right; left; rw [← h1, happly]
    · right; right; left; rw [← h3, happly]
    · right; right; right; rw [← h4, happly]

/-- Five-voter majority profile `(1, 1, 2, 3, 5)` separating Condition `(C)` from Sen's
triplewise value-restriction (`main.tex`, lines 267–270). -/
@[instance_reducible]
def fiveVoterStrictSeparationProf (m : Fin 5) : LinearOrder (Fin 3) :=
  match m.val with
  | 0 => ranking 1
  | 1 => ranking 1
  | 2 => ranking 2
  | 3 => ranking 3
  | _ => ranking 5

@[simp] private lemma fiveVoterStrictSeparationProf_zero :
    fiveVoterStrictSeparationProf 0 = ranking 1 := rfl
@[simp] private lemma fiveVoterStrictSeparationProf_one :
    fiveVoterStrictSeparationProf 1 = ranking 1 := rfl
@[simp] private lemma fiveVoterStrictSeparationProf_two :
    fiveVoterStrictSeparationProf 2 = ranking 2 := rfl
@[simp] private lemma fiveVoterStrictSeparationProf_three :
    fiveVoterStrictSeparationProf 3 = ranking 3 := rfl
@[simp] private lemma fiveVoterStrictSeparationProf_four :
    fiveVoterStrictSeparationProf 4 = ranking 5 := rfl

private lemma conditionC_fiveVoterStrictSeparationProf :
    ConditionC (majorityFamily (Fin 5)) fiveVoterStrictSeparationProf := by
  rw [conditionC_iff]
  refine ⟨0, ?_⟩
  rw [conditionCAt_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_majorityFamily_iff, Fintype.card_fin]
    have hsub : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) ⊆
        coalition₃ fiveVoterStrictSeparationProf 0 (0 + 1) (0 + 2) := by
      intro m hm
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hm
      simp only [mem_coalition₃_iff]
      rcases hm with rfl | rfl | rfl <;>
        simp only [fiveVoterStrictSeparationProf_zero, fiveVoterStrictSeparationProf_one,
          fiveVoterStrictSeparationProf_two, ranking_injective.eq_iff] <;>
        decide
    have hle := ncard_le_ncard hsub (toFinite _)
    rw [ncard_coe_finset] at hle
    have hcard : 3 ≤ ({0, 1, 2} : Finset (Fin 5)).card := by decide
    omega
  · rw [mem_majorityFamily_iff, Fintype.card_fin]
    have hsub : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) ⊆
        coalition₃ fiveVoterStrictSeparationProf (0 + 1) (0 + 2) (0 + 3) := by
      intro m hm
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hm
      simp only [mem_coalition₃_iff]
      rcases hm with rfl | rfl | rfl | rfl <;>
        simp only [fiveVoterStrictSeparationProf_zero, fiveVoterStrictSeparationProf_one,
          fiveVoterStrictSeparationProf_two, fiveVoterStrictSeparationProf_three,
          ranking_injective.eq_iff] <;>
        decide
    have hle := ncard_le_ncard hsub (toFinite _)
    rw [ncard_coe_finset] at hle
    have hcard : 4 ≤ ({0, 1, 2, 3} : Finset (Fin 5)).card := by decide
    omega

/-- **Strict separation witness**: on `Fin 5` under odd majority (`majorityFamily (Fin 5)`),
`fiveVoterStrictSeparationProf` satisfies Condition `(C)` and yields a transitive linear
collective preference (`a > c > b`), while violating Sen's triplewise value-restriction for
every candidate and rank level. -/
theorem exists_majority_conditionC_not_isSenValueRestricted :
    ∃ prof : Fin 5 → LinearOrder (Fin 3),
      IsGuilbaudFamily (majorityFamily (Fin 5)) ∧
        ConditionC (majorityFamily (Fin 5)) prof ∧
        IsTrans (Fin 3) (collectivePref (majorityFamily (Fin 5)) prof).Adj ∧
        ¬ IsSenValueRestricted prof := by
  have hG : IsGuilbaudFamily (majorityFamily (Fin 5)) :=
    isGuilbaudFamily_majority_of_odd (by decide : Odd (Fintype.card (Fin 5)))
  refine ⟨fiveVoterStrictSeparationProf, hG, conditionC_fiveVoterStrictSeparationProf,
    (conditionC_iff_isTrans hG fiveVoterStrictSeparationProf).mp
      conditionC_fiveVoterStrictSeparationProf, ?_⟩
  rintro ⟨c, s, hcs⟩
  have hsymm : ∀ p : ZMod 6, zmodSixEquivLinearOrder.symm (ranking p) = p := fun p ↦ by
    simpa only [zmodSixEquivLinearOrder_apply] using zmodSixEquivLinearOrder.symm_apply_apply p
  fin_cases c <;> fin_cases s
  · exact hcs 4 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 3 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 0 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 2 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 0 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 4 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 0 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 2 (by simp [fiveVoterStrictSeparationProf, hsymm])
  · exact hcs 3 (by simp [fiveVoterStrictSeparationProf, hsymm])

end SenValueRestriction

end

end Papers.arxiv_2106_07646
