module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Andriushchenko, Milan Ceska,
   Sebastian Junges, Joost-Pieter Katoen, "Inductive Synthesis for Probabilistic Programs
   Reaches New Horizons", arXiv:2101.12683, https://arxiv.org/abs/2101.12683. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12683.Synthesis

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Multi-Property, Optimal, and `ε`-Optimal Synthesis (Section 5, Remark 1)

This module formalizes the extensions from Remark 1 (`main.tex:763-769`) and the relaxed
`ε`-optimal synthesis procedure (`main.tex:910`) of `arXiv:2101.12683`:

## Main definitions

* `optimalMaxLoop`, `optimalMaxSynthesis`: exact maximal synthesis via iterative threshold
  tightening (`main.tex:355, 768`).
* `optimalMinLoop`, `optimalMinSynthesis`: exact minimal synthesis via iterative threshold
  tightening (`main.tex:356, 768`).
* `epsOptimalMaxLoop`, `epsOptimalMaxSynthesis`: relaxed `ε`-optimal maximal synthesis
  (`main.tex:910`, e.g. `5%`-optimality).

## Main results

* `multiProp_quotient_allSat_sound`, `multiProp_quotient_prune_sound`,
  `multiProp_cegis_union_prune_sound`: soundness of multi-property quotient-MDP abstraction and
  per-property CEGIS conflict unions (`main.tex:765-767`).
* `optimalMaxSynthesis_sound`, `optimalMaxSynthesis_complete`,
  `optimalMinSynthesis_sound`, `optimalMinSynthesis_complete`: exact soundness and completeness
  of optimal synthesis (`main.tex:355-356, 768`).
* `epsOptimalMaxSynthesis_sound`, `epsOptimalMaxSynthesis_complete`: soundness and completeness
  of `(1 + ε)`-optimal synthesis (`main.tex:910`).

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2101_12683

section Remark1Generalizations

variable {S K ι : Type*}

/-- **Remark 1 (Multi-property abstraction soundness — `allSat`, `main.tex:766`)**:
if the quotient MDP certifies `allSat` for every property `φ_i ∈ Φ`, then every realization in `R`
satisfies the full specification `Φ`. -/
theorem multiProp_quotient_allSat_sound [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (Φ : ι → ReachProp S)
    (hall : ∀ i : ι, quotientCheck F R hR (Φ i) = .allSat) :
    ∀ r ∈ R, (F.induce r).SatisfiesSpec Φ := by
  intro r hr
  rw [MC.satisfiesSpec_iff]
  intro i
  exact quotientCheck_allSat_sound F R hR (Φ i) (hall i) r hr

/-- **Remark 1 (Multi-property abstraction soundness — `allUnsat`, `main.tex:766`)**:
if the quotient MDP certifies `allUnsat` for any single property `φ_i ∈ Φ`, then no realization in
`R` satisfies `Φ`. -/
theorem multiProp_quotient_prune_sound [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (Φ : ι → ReachProp S)
    (hunsat : ∃ i : ι, quotientCheck F R hR (Φ i) = .allUnsat) :
    ∀ r ∈ R, ¬ (F.induce r).SatisfiesSpec Φ := by
  obtain ⟨i, hi⟩ := hunsat
  intro r hr hspec
  rw [MC.satisfiesSpec_iff] at hspec
  exact quotientCheck_allUnsat_sound F R hR (Φ i) hi r hr (hspec i)

/-- **Remark 1 (Multi-property CEGIS conflict union soundness, `main.tex:767`)**:
when `𝒟_r ⊭ Φ`, constructing a separate rerouting conflict `K_i = greedyCE(𝒟_r, φ_i, γ_i)` for each
violated property `φ_i` yields a union of generalized subfamilies containing `r` all of whose
members violate `Φ`. -/
theorem multiProp_cegis_union_prune_sound [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty) (hRsub : R ⊆ F.realizations)
    (Φ : ι → ReachProp S) {r : K → S} (hr : r ∈ R)
    (hviol : ¬ (F.induce r).SatisfiesSpec Φ) :
    let pruned : Set (K → S) :=
      ⋃ (i : ι) (_ : ¬ (F.induce r).Satisfies (Φ i)),
        F.generalize r (greedyCE F r (Φ i) (quotientBound F R hR (Φ i)) : Set K) ∩ R
    r ∈ pruned ∧ ∀ r' ∈ pruned, ¬ (F.induce r').SatisfiesSpec Φ := by
  dsimp only
  constructor
  · have hex : ∃ i : ι, ¬ (F.induce r).Satisfies (Φ i) := by
      by_contra hall
      push Not at hall
      exact hviol ((MC.satisfiesSpec_iff _ _).mpr hall)
    obtain ⟨i, hi⟩ := hex
    exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨F.mem_generalize_self (hRsub hr) _, hr⟩⟩
  · intro r' hr' hspec
    rw [Set.mem_iUnion₂] at hr'
    obtain ⟨i, hi, hr'mem⟩ := hr'
    have hsound := greedyCE_sound F R r (Φ i) (quotientBound F R hR (Φ i)) hi
      (validBound_quotientBound F R hR (Φ i))
    rw [MC.satisfiesSpec_iff] at hspec
    exact hsound r' hr'mem (hspec i)

private noncomputable def feasibleFinset [Fintype S] [Fintype K]
    (F : MCFamily S K) (Φ : ι → ReachProp S) : Finset (K → S) := by
  classical
  exact Finset.univ.filter fun r => r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ

private lemma mem_feasibleFinset_iff [Fintype S] [Fintype K]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (r : K → S) :
    r ∈ feasibleFinset F Φ ↔ r ∈ F.realizations ∧ (F.induce r).SatisfiesSpec Φ := by
  classical
  simp [feasibleFinset]

private lemma feasibleFinset_nonempty_iff [Fintype S] [Fintype K]
    (F : MCFamily S K) (Φ : ι → ReachProp S) :
    (feasibleFinset F Φ).Nonempty ↔ F.Feasible Φ := by
  rw [MCFamily.feasible_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hmem := (mem_feasibleFinset_iff F Φ r).mp hr
    exact ⟨r, hmem.1, hmem.2⟩
  · rintro ⟨r, hr, hsat⟩
    exact ⟨r, (mem_feasibleFinset_iff F Φ r).mpr ⟨hr, hsat⟩⟩

private lemma option_eq_none_iff_not_feasible [Fintype S] [Fintype K]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (res : Option (K → S))
    (hsome : (feasibleFinset F Φ).Nonempty → ∃ r, res = some r)
    (hnone : ¬ (feasibleFinset F Φ).Nonempty → res = none) :
    res = none ↔ ¬ F.Feasible Φ := by
  rw [← feasibleFinset_nonempty_iff F Φ]
  constructor
  · intro h hne
    obtain ⟨r, hr⟩ := hsome hne
    rw [h] at hr
    cases hr
  · exact hnone

/-- Iterative threshold-tightening loop for **maximal synthesis** (Remark 1, `main.tex:768`),
repeatedly searching the remaining feasible realizations strictly improving the current best
objective value `ℙ[𝒟_r, s₀ ⊨ ♢T]`. -/
noncomputable def optimalMaxLoop [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S)
    (Q : Finset (K → S)) (best : Option (K → S)) : Option (K → S) × ℕ := by
  classical
  exact
    if hQ : Q.Nonempty then
      let r := hQ.choose
      have hrQ : r ∈ Q := hQ.choose_spec
      let Q' := Q.filter fun r' =>
        reachProbReal (F.induce r) T F.init < reachProbReal (F.induce r') T F.init
      have hlt : Q'.card < Q.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, lt_irrefl _⟩)
      let res := optimalMaxLoop F T Q' (some r)
      (res.1, res.2 + 1)
    else
      (best, 1)
termination_by Q.card

/-- Maximal synthesis via iterative threshold tightening (Remark 1, `main.tex:355, 768`). -/
noncomputable def optimalMaxSynthesis [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) : Option (K → S) × ℕ :=
  optimalMaxLoop F T (feasibleFinset F Φ) none

private lemma optimalMaxLoop_spec [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S) (Q : Finset (K → S)) (best : Option (K → S))
    (hinv : ∀ b, best = some b →
      ∀ r' ∈ Q, reachProbReal (F.induce b) T F.init < reachProbReal (F.induce r') T F.init) :
    (∀ b, best = some b →
      ∃ rOpt, (optimalMaxLoop F T Q best).1 = some rOpt ∧
        (rOpt = b ∨ rOpt ∈ Q) ∧
        reachProbReal (F.induce b) T F.init ≤ reachProbReal (F.induce rOpt) T F.init ∧
        ∀ r' ∈ Q,
          reachProbReal (F.induce r') T F.init ≤ reachProbReal (F.induce rOpt) T F.init) ∧
    (best = none →
      (Q.Nonempty → ∃ rOpt, (optimalMaxLoop F T Q best).1 = some rOpt ∧ rOpt ∈ Q ∧
        ∀ r' ∈ Q,
          reachProbReal (F.induce r') T F.init ≤ reachProbReal (F.induce rOpt) T F.init) ∧
      (¬ Q.Nonempty → (optimalMaxLoop F T Q best).1 = none)) ∧
    (optimalMaxLoop F T Q best).2 ≤ Q.card + 1 := by
  classical
  rw [optimalMaxLoop]
  split_ifs with hQ
  · set r := hQ.choose
    have hrQ : r ∈ Q := hQ.choose_spec
    set Q' := Q.filter fun r' =>
      reachProbReal (F.induce r) T F.init < reachProbReal (F.induce r') T F.init
    have hlt : Q'.card < Q.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, lt_irrefl _⟩)
    have hinv' : ∀ b, (some r : Option (K → S)) = some b →
        ∀ r' ∈ Q', reachProbReal (F.induce b) T F.init < reachProbReal (F.induce r') T F.init := by
      intro b hb r' hr'
      cases hb
      exact (Finset.mem_filter.mp hr').2
    have ih := optimalMaxLoop_spec F T Q' (some r) hinv'
    obtain ⟨rOpt, hrOptEq, hrOptMem, hrOptGe, hrOptMax⟩ := ih.1 r rfl
    have hrOptInQ : rOpt ∈ Q := by
      rcases hrOptMem with rfl | hmemQ'
      · exact hrQ
      · exact (Finset.mem_filter.mp hmemQ').1
    have hallQ : ∀ r' ∈ Q,
        reachProbReal (F.induce r') T F.init ≤ reachProbReal (F.induce rOpt) T F.init := by
      intro r' hr'Q
      by_cases hgt : reachProbReal (F.induce r) T F.init < reachProbReal (F.induce r') T F.init
      · exact hrOptMax r' (Finset.mem_filter.mpr ⟨hr'Q, hgt⟩)
      · exact le_trans (le_of_not_gt hgt) hrOptGe
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hbr : reachProbReal (F.induce b) T F.init < reachProbReal (F.induce r) T F.init :=
        hinv b hb r hrQ
      exact ⟨rOpt, hrOptEq, Or.inr hrOptInQ, le_trans (le_of_lt hbr) hrOptGe, hallQ⟩
    · intro _
      exact ⟨fun _ => ⟨rOpt, hrOptEq, hrOptInQ, hallQ⟩, fun hnot => (hnot hQ).elim⟩
    · exact Nat.add_le_add_right (le_trans ih.2.2 hlt) 1
  · refine ⟨?_, ?_, Nat.le_add_left 1 Q.card⟩
    · intro b hb
      subst hb
      exact ⟨b, rfl, Or.inl rfl, le_rfl, fun r' hr' => (hQ ⟨r', hr'⟩).elim⟩
    · intro hb
      subst hb
      exact ⟨fun hne => (hQ hne).elim, fun _ => rfl⟩
termination_by Q.card

/-- **Soundness of maximal synthesis (Remark 1, `main.tex:355, 768`)**:
if `optimalMaxSynthesis` returns `some rOpt`, then `rOpt` is an exact maximal feasible
realization. -/
theorem optimalMaxSynthesis_sound [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) {rOpt : K → S}
    (hres : (optimalMaxSynthesis F Φ T).1 = some rOpt) :
    F.IsMaximalSolution Φ T rOpt := by
  have hspec := optimalMaxLoop_spec F T (feasibleFinset F Φ) none (fun _ h => by cases h)
  by_cases hne : (feasibleFinset F Φ).Nonempty
  · obtain ⟨r', hr'eq, hr'mem, hr'max⟩ := (hspec.2.1 rfl).1 hne
    have hopt : (optimalMaxSynthesis F Φ T).1 = some r' := hr'eq
    rw [hres] at hopt
    cases hopt
    have hmem := (mem_feasibleFinset_iff F Φ rOpt).mp hr'mem
    rw [MCFamily.isMaximalSolution_iff]
    exact ⟨hmem.1, hmem.2, fun r₁ hr₁ hsat₁ =>
      hr'max r₁ ((mem_feasibleFinset_iff F Φ r₁).mpr ⟨hr₁, hsat₁⟩)⟩
  · have hnone : (optimalMaxSynthesis F Φ T).1 = none := (hspec.2.1 rfl).2 hne
    rw [hres] at hnone
    cases hnone

/-- **Completeness of maximal synthesis (Remark 1, `main.tex:355, 768`)**:
`optimalMaxSynthesis` returns `none` iff `Φ` is infeasible. -/
theorem optimalMaxSynthesis_complete [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) :
    (optimalMaxSynthesis F Φ T).1 = none ↔ ¬ F.Feasible Φ := by
  have hspec := (optimalMaxLoop_spec F T (feasibleFinset F Φ) none (fun _ h => by cases h)).2.1 rfl
  exact option_eq_none_iff_not_feasible F Φ _
    (fun hne => let ⟨r', hr', _, _⟩ := hspec.1 hne; ⟨r', hr'⟩)
    hspec.2

/-- Iterative threshold-tightening loop for **minimal synthesis** (`main.tex:356, 768`). -/
noncomputable def optimalMinLoop [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S)
    (Q : Finset (K → S)) (best : Option (K → S)) : Option (K → S) × ℕ := by
  classical
  exact
    if hQ : Q.Nonempty then
      let r := hQ.choose
      have hrQ : r ∈ Q := hQ.choose_spec
      let Q' := Q.filter fun r' =>
        reachProbReal (F.induce r') T F.init < reachProbReal (F.induce r) T F.init
      have hlt : Q'.card < Q.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, lt_irrefl _⟩)
      let res := optimalMinLoop F T Q' (some r)
      (res.1, res.2 + 1)
    else
      (best, 1)
termination_by Q.card

/-- Minimal synthesis via iterative threshold tightening (`main.tex:356, 768`). -/
noncomputable def optimalMinSynthesis [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) : Option (K → S) × ℕ :=
  optimalMinLoop F T (feasibleFinset F Φ) none

private lemma optimalMinLoop_spec [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S) (Q : Finset (K → S)) (best : Option (K → S))
    (hinv : ∀ b, best = some b →
      ∀ r' ∈ Q, reachProbReal (F.induce r') T F.init < reachProbReal (F.induce b) T F.init) :
    (∀ b, best = some b →
      ∃ rOpt, (optimalMinLoop F T Q best).1 = some rOpt ∧
        (rOpt = b ∨ rOpt ∈ Q) ∧
        reachProbReal (F.induce rOpt) T F.init ≤ reachProbReal (F.induce b) T F.init ∧
        ∀ r' ∈ Q,
          reachProbReal (F.induce rOpt) T F.init ≤ reachProbReal (F.induce r') T F.init) ∧
    (best = none →
      (Q.Nonempty → ∃ rOpt, (optimalMinLoop F T Q best).1 = some rOpt ∧ rOpt ∈ Q ∧
        ∀ r' ∈ Q,
          reachProbReal (F.induce rOpt) T F.init ≤ reachProbReal (F.induce r') T F.init) ∧
      (¬ Q.Nonempty → (optimalMinLoop F T Q best).1 = none)) ∧
    (optimalMinLoop F T Q best).2 ≤ Q.card + 1 := by
  classical
  rw [optimalMinLoop]
  split_ifs with hQ
  · set r := hQ.choose
    have hrQ : r ∈ Q := hQ.choose_spec
    set Q' := Q.filter fun r' =>
      reachProbReal (F.induce r') T F.init < reachProbReal (F.induce r) T F.init
    have hlt : Q'.card < Q.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, lt_irrefl _⟩)
    have hinv' : ∀ b, (some r : Option (K → S)) = some b →
        ∀ r' ∈ Q', reachProbReal (F.induce r') T F.init < reachProbReal (F.induce b) T F.init := by
      intro b hb r' hr'
      cases hb
      exact (Finset.mem_filter.mp hr').2
    have ih := optimalMinLoop_spec F T Q' (some r) hinv'
    obtain ⟨rOpt, hrOptEq, hrOptMem, hrOptLe, hrOptMin⟩ := ih.1 r rfl
    have hrOptInQ : rOpt ∈ Q := by
      rcases hrOptMem with rfl | hmemQ'
      · exact hrQ
      · exact (Finset.mem_filter.mp hmemQ').1
    have hallQ : ∀ r' ∈ Q,
        reachProbReal (F.induce rOpt) T F.init ≤ reachProbReal (F.induce r') T F.init := by
      intro r' hr'Q
      by_cases hlt' : reachProbReal (F.induce r') T F.init < reachProbReal (F.induce r) T F.init
      · exact hrOptMin r' (Finset.mem_filter.mpr ⟨hr'Q, hlt'⟩)
      · exact le_trans hrOptLe (le_of_not_gt hlt')
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hrb : reachProbReal (F.induce r) T F.init < reachProbReal (F.induce b) T F.init :=
        hinv b hb r hrQ
      exact ⟨rOpt, hrOptEq, Or.inr hrOptInQ, le_trans hrOptLe (le_of_lt hrb), hallQ⟩
    · intro _
      exact ⟨fun _ => ⟨rOpt, hrOptEq, hrOptInQ, hallQ⟩, fun hnot => (hnot hQ).elim⟩
    · exact Nat.add_le_add_right (le_trans ih.2.2 hlt) 1
  · refine ⟨?_, ?_, Nat.le_add_left 1 Q.card⟩
    · intro b hb
      subst hb
      exact ⟨b, rfl, Or.inl rfl, le_rfl, fun r' hr' => (hQ ⟨r', hr'⟩).elim⟩
    · intro hb
      subst hb
      exact ⟨fun hne => (hQ hne).elim, fun _ => rfl⟩
termination_by Q.card

/-- **Soundness of minimal synthesis (`main.tex:356, 768`)**:
if `optimalMinSynthesis` returns `some rOpt`, then `rOpt` is an exact minimal feasible
realization. -/
theorem optimalMinSynthesis_sound [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) {rOpt : K → S}
    (hres : (optimalMinSynthesis F Φ T).1 = some rOpt) :
    F.IsMinimalSolution Φ T rOpt := by
  have hspec := optimalMinLoop_spec F T (feasibleFinset F Φ) none (fun _ h => by cases h)
  by_cases hne : (feasibleFinset F Φ).Nonempty
  · obtain ⟨r', hr'eq, hr'mem, hr'min⟩ := (hspec.2.1 rfl).1 hne
    have hopt : (optimalMinSynthesis F Φ T).1 = some r' := hr'eq
    rw [hres] at hopt
    cases hopt
    have hmem := (mem_feasibleFinset_iff F Φ rOpt).mp hr'mem
    rw [MCFamily.isMinimalSolution_iff]
    exact ⟨hmem.1, hmem.2, fun r₁ hr₁ hsat₁ =>
      hr'min r₁ ((mem_feasibleFinset_iff F Φ r₁).mpr ⟨hr₁, hsat₁⟩)⟩
  · have hnone : (optimalMinSynthesis F Φ T).1 = none := (hspec.2.1 rfl).2 hne
    rw [hres] at hnone
    cases hnone

/-- **Completeness of minimal synthesis (`main.tex:356, 768`)**:
`optimalMinSynthesis` returns `none` iff `Φ` is infeasible. -/
theorem optimalMinSynthesis_complete [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) :
    (optimalMinSynthesis F Φ T).1 = none ↔ ¬ F.Feasible Φ := by
  have hspec := (optimalMinLoop_spec F T (feasibleFinset F Φ) none (fun _ h => by cases h)).2.1 rfl
  exact option_eq_none_iff_not_feasible F Φ _
    (fun hne => let ⟨r', hr', _, _⟩ := hspec.1 hne; ⟨r', hr'⟩)
    hspec.2

/-- Relaxed `ε`-optimal maximal synthesis loop (`main.tex:910`, e.g. `5%`-optimality):
each step restricts to realizations improving the current best by strictly more than factor
`(1 + ε)`. -/
noncomputable def epsOptimalMaxLoop [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S) (ε : ℝ) (hε : 0 ≤ ε)
    (Q : Finset (K → S)) (best : Option (K → S)) : Option (K → S) := by
  classical
  exact
    if hQ : Q.Nonempty then
      let r := hQ.choose
      have hrQ : r ∈ Q := hQ.choose_spec
      let Q' := Q.filter fun r' =>
        (1 + ε) * reachProbReal (F.induce r) T F.init < reachProbReal (F.induce r') T F.init
      have hlt : Q'.card < Q.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, by
          simp only [not_lt]
          have hnn := reachProbReal_nonneg (F.induce r) T F.init
          nlinarith⟩)
      epsOptimalMaxLoop F T ε hε Q' (some r)
    else
      best
termination_by Q.card

/-- Relaxed `ε`-optimal maximal synthesis (`main.tex:910`): returns a feasible realization whose
reachability probability is within a multiplicative factor `(1 + ε)` of the global optimum. -/
noncomputable def epsOptimalMaxSynthesis [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) (ε : ℝ) (hε : 0 ≤ ε) :
    Option (K → S) :=
  epsOptimalMaxLoop F T ε hε (feasibleFinset F Φ) none

private lemma epsOptimalMaxLoop_spec [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (T : Set S) (ε : ℝ) (hε : 0 ≤ ε)
    (Q : Finset (K → S)) (best : Option (K → S))
    (hinv : ∀ b, best = some b →
      ∀ r' ∈ Q, (1 + ε) * reachProbReal (F.induce b) T F.init <
        reachProbReal (F.induce r') T F.init) :
    (∀ b, best = some b →
      ∃ rOpt, epsOptimalMaxLoop F T ε hε Q best = some rOpt ∧
        (rOpt = b ∨ rOpt ∈ Q) ∧
        reachProbReal (F.induce b) T F.init ≤ reachProbReal (F.induce rOpt) T F.init ∧
        ∀ r' ∈ Q, reachProbReal (F.induce r') T F.init ≤
          (1 + ε) * reachProbReal (F.induce rOpt) T F.init) ∧
    (best = none →
      (Q.Nonempty → ∃ rOpt, epsOptimalMaxLoop F T ε hε Q best = some rOpt ∧ rOpt ∈ Q ∧
        ∀ r' ∈ Q, reachProbReal (F.induce r') T F.init ≤
          (1 + ε) * reachProbReal (F.induce rOpt) T F.init) ∧
      (¬ Q.Nonempty → epsOptimalMaxLoop F T ε hε Q best = none)) := by
  classical
  rw [epsOptimalMaxLoop]
  split_ifs with hQ
  · set r := hQ.choose
    have hrQ : r ∈ Q := hQ.choose_spec
    set Q' := Q.filter fun r' =>
      (1 + ε) * reachProbReal (F.induce r) T F.init < reachProbReal (F.induce r') T F.init
    have hlt : Q'.card < Q.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨r, hrQ, by
        simp only [not_lt]
        have hnn := reachProbReal_nonneg (F.induce r) T F.init
        nlinarith⟩)
    have hinv' : ∀ b, (some r : Option (K → S)) = some b →
        ∀ r' ∈ Q', (1 + ε) * reachProbReal (F.induce b) T F.init <
          reachProbReal (F.induce r') T F.init := by
      intro b hb r' hr'
      cases hb
      exact (Finset.mem_filter.mp hr').2
    have ih := epsOptimalMaxLoop_spec F T ε hε Q' (some r) hinv'
    obtain ⟨rOpt, hrOptEq, hrOptMem, hrOptGe, hrOptMax⟩ := ih.1 r rfl
    have hrOptInQ : rOpt ∈ Q := by
      rcases hrOptMem with rfl | hmemQ'
      · exact hrQ
      · exact (Finset.mem_filter.mp hmemQ').1
    have hallQ : ∀ r' ∈ Q,
        reachProbReal (F.induce r') T F.init ≤
          (1 + ε) * reachProbReal (F.induce rOpt) T F.init := by
      intro r' hr'Q
      by_cases hgt : (1 + ε) * reachProbReal (F.induce r) T F.init <
          reachProbReal (F.induce r') T F.init
      · exact hrOptMax r' (Finset.mem_filter.mpr ⟨hr'Q, hgt⟩)
      · have h1 : reachProbReal (F.induce r') T F.init ≤
            (1 + ε) * reachProbReal (F.induce r) T F.init := le_of_not_gt hgt
        exact le_trans h1 (mul_le_mul_of_nonneg_left hrOptGe (by linarith))
    refine ⟨?_, fun _ => ⟨fun _ => ⟨rOpt, hrOptEq, hrOptInQ, hallQ⟩, fun hnot => (hnot hQ).elim⟩⟩
    intro b hb
    have hbr := hinv b hb r hrQ
    have hbnn := reachProbReal_nonneg (F.induce b) T F.init
    have hble : reachProbReal (F.induce b) T F.init ≤ reachProbReal (F.induce r) T F.init := by
      nlinarith
    exact ⟨rOpt, hrOptEq, Or.inr hrOptInQ, le_trans hble hrOptGe, hallQ⟩
  · refine ⟨?_, fun hb => by subst hb; exact ⟨fun hne => (hQ hne).elim, fun _ => rfl⟩⟩
    intro b hb
    subst hb
    exact ⟨b, rfl, Or.inl rfl, le_rfl, fun r' hr' => (hQ ⟨r', hr'⟩).elim⟩
termination_by Q.card

/-- **Soundness of `ε`-optimal synthesis (`main.tex:910`)**:
any returned realization `rOpt` is feasible and within factor `(1 + ε)` of every feasible
realization's reachability probability. -/
theorem epsOptimalMaxSynthesis_sound [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) (ε : ℝ) (hε : 0 ≤ ε) {rOpt : K → S}
    (hres : epsOptimalMaxSynthesis F Φ T ε hε = some rOpt) :
    rOpt ∈ F.realizations ∧ (F.induce rOpt).SatisfiesSpec Φ ∧
      ∀ r' ∈ F.realizations, (F.induce r').SatisfiesSpec Φ →
        reachProbReal (F.induce r') T F.init ≤
          (1 + ε) * reachProbReal (F.induce rOpt) T F.init := by
  have hspec := epsOptimalMaxLoop_spec F T ε hε (feasibleFinset F Φ) none (fun _ h => by cases h)
  by_cases hne : (feasibleFinset F Φ).Nonempty
  · obtain ⟨r', hr'eq, hr'mem, hr'max⟩ := (hspec.2 rfl).1 hne
    have hopt : epsOptimalMaxSynthesis F Φ T ε hε = some r' := hr'eq
    rw [hres] at hopt
    cases hopt
    have hmem := (mem_feasibleFinset_iff F Φ rOpt).mp hr'mem
    exact ⟨hmem.1, hmem.2, fun r₁ hr₁ hsat₁ =>
      hr'max r₁ ((mem_feasibleFinset_iff F Φ r₁).mpr ⟨hr₁, hsat₁⟩)⟩
  · have hnone : epsOptimalMaxSynthesis F Φ T ε hε = none := (hspec.2 rfl).2 hne
    rw [hres] at hnone
    cases hnone

/-- **Completeness of `ε`-optimal synthesis (`main.tex:910`)**:
`epsOptimalMaxSynthesis` returns `none` iff `Φ` is infeasible. -/
theorem epsOptimalMaxSynthesis_complete [Fintype S] [Fintype K] [DecidableEq (K → S)]
    (F : MCFamily S K) (Φ : ι → ReachProp S) (T : Set S) (ε : ℝ) (hε : 0 ≤ ε) :
    epsOptimalMaxSynthesis F Φ T ε hε = none ↔ ¬ F.Feasible Φ := by
  have hspec :=
    (epsOptimalMaxLoop_spec F T ε hε (feasibleFinset F Φ) none (fun _ h => by cases h)).2 rfl
  exact option_eq_none_iff_not_feasible F Φ _
    (fun hne => let ⟨r', hr', _, _⟩ := hspec.1 hne; ⟨r', hr'⟩)
    hspec.2

end Remark1Generalizations

end Papers.arxiv_2101_12683
