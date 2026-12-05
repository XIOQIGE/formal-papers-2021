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

public import Papers.arxiv_2101_12683.QuotientMDP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Greedy Counterexample Construction and Hybrid Dual-Oracle Synthesis

This module formalizes the core synthesis algorithms of `arXiv:2101.12683` and proves their
termination, soundness, completeness, and worst-case iteration bounds:

## Main definitions

* `IsAllowed`, `allowedReachable`, `horizon`, `chooseToExpand`, `greedyCE`:
  Algorithm 1 (`alg:ce`, `main.tex:634-666`) — greedy state-expansion counterexample construction
  based on rerouting.
* `PruningOracle`, `cegisLoop`: Section 3 oracle-guided inductive synthesis loop (Figure 1,
  `main.tex:391-399`).
* `SubfamilySplitter`, `worklistPotential`, `arStep`, `cegisStep`, `cegisPhase`, `updateDelta`,
  `hybridSynthesis`, `arSynthesis`: Algorithm 2 (`alg:hybrid`, `main.tex:730-760`) — hybrid
  dual-oracle synthesis alternating abstraction-refinement (AR) and CEGIS.

## Main results

* `greedyCE_isRerouteCE`, `greedyCE_sound`, `greedyCE_expansions_le_card`:
  Algorithm 1 always terminates in at most `|K|` expansion steps (`≤ |K| + 1` rerouting checks)
  and produces a sound CE-modulo-`ℛ` conflict for both safety and liveness properties
  (`main.tex:634-666, 862`).
* `cegisLoop_sound`, `cegisLoop_complete`, `cegisLoop_queries_le`: soundness, completeness, and
  `|ℛ|` query bound of oracle-guided inductive synthesis (`main.tex:391-399`).
* `hybridSynthesis_sound`, `hybridSynthesis_complete`, `hybridSynthesis_steps_le`:
  soundness, completeness, and `2|ℛ| - 1` step bound of Algorithm 2 (`main.tex:730-760`).
* `ar_worst_case_bound`: pure abstraction-refinement analyzes at most `2|ℛ| - 1` (hence `≤ 2|ℛ|`)
  quotient MDPs (`main.tex:684, 691`).

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2101_12683

/-! ### Algorithm 1: Greedy state expansion (`alg:ce`, `main.tex:634-666`) -/

section GreedyCE

variable {S K : Type*}

/-- A state `s` is allowed under relevant-parameter set `K'` iff `supp(ℬ(s)) ⊆ K'`
(`main.tex:661`). -/
def IsAllowed (F : MCFamily S K) (K' : Set K) (s : S) : Prop :=
  (F.trans s).support ⊆ K'

/-- The set `C^{(i)}` of states reachable from `s₀` in `𝒟_r` via states whose relevant parameters
all lie in `K'` (`reachableViaHoles`, `main.tex:647, 661`). -/
def allowedReachable (F : MCFamily S K) (r : K → S) (K' : Set K) : Set S :=
  {s : S | IsAllowed F K' F.init ∧
    Relation.ReflTransGen (fun u v => (F.induce r).chain u v ≠ 0 ∧ IsAllowed F K' v) F.init s}

/-- The exploration horizon `H^{(i)}`: non-allowed states that are either `s₀` itself or
reachable in one positive-probability step from `allowedReachable F r K'` (`main.tex:647, 662`). -/
def horizon (F : MCFamily S K) (r : K → S) (K' : Set K) : Set S :=
  {s : S | ¬ IsAllowed F K' s ∧
    (s = F.init ∨ ∃ u ∈ allowedReachable F r K', (F.induce r).chain u s ≠ 0)}

theorem isAllowed_iff (F : MCFamily S K) (K' : Set K) (s : S) :
    IsAllowed F K' s ↔ (F.trans s).support ⊆ K' := by rfl

theorem mem_allowedReachable_iff (F : MCFamily S K) (r : K → S) (K' : Set K) (s : S) :
    s ∈ allowedReachable F r K' ↔
      IsAllowed F K' F.init ∧
      Relation.ReflTransGen
        (fun u v => (F.induce r).chain u v ≠ 0 ∧ IsAllowed F K' v) F.init s := by
  rfl

theorem mem_horizon_iff (F : MCFamily S K) (r : K → S) (K' : Set K) (s : S) :
    s ∈ horizon F r K' ↔
      ¬ IsAllowed F K' s ∧
      (s = F.init ∨ ∃ u ∈ allowedReachable F r K', (F.induce r).chain u s ≠ 0) := by rfl

theorem isAllowed_of_mem_allowedReachable {F : MCFamily S K} {r : K → S} {K' : Set K} {s : S}
    (hs : s ∈ allowedReachable F r K') : IsAllowed F K' s := by
  rcases hs with ⟨hinit, hpath⟩
  cases hpath with
  | refl => exact hinit
  | tail _ hstep => exact hstep.2

/-- Every state in `allowedReachable F r K'` uses only parameters from `K'`. -/
theorem conflict_allowedReachable_subset (F : MCFamily S K) (r : K → S) (K' : Set K) :
    F.conflict (allowedReachable F r K') ⊆ K' := by
  intro k hk
  rw [MCFamily.mem_conflict_iff] at hk
  obtain ⟨s, hs, hks⟩ := hk
  exact isAllowed_of_mem_allowedReachable hs hks

/-- If the exploration horizon `H^{(i)}` is empty, then `C^{(i)}` contains `s₀` and is closed
under all positive-probability transitions of `𝒟_r`. -/
theorem allowedReachable_closed_of_horizon_empty (F : MCFamily S K) (r : K → S) (K' : Set K)
    (hH : horizon F r K' = ∅) :
    F.init ∈ allowedReachable F r K' ∧
      ∀ u ∈ allowedReachable F r K', ∀ v, (F.induce r).chain u v ≠ 0 →
        v ∈ allowedReachable F r K' := by
  have hinit_all : IsAllowed F K' F.init := by
    by_contra hnot
    have hmem : F.init ∈ horizon F r K' := ⟨hnot, Or.inl rfl⟩
    rw [hH] at hmem
    exact hmem
  refine ⟨⟨hinit_all, Relation.ReflTransGen.refl⟩, ?_⟩
  intro u hu v huv
  have hv_all : IsAllowed F K' v := by
    by_contra hnot
    have hmem : v ∈ horizon F r K' := ⟨hnot, Or.inr ⟨u, hu, huv⟩⟩
    rw [hH] at hmem
    exact hmem
  exact ⟨hinit_all, Relation.ReflTransGen.tail hu.2 ⟨huv, hv_all⟩⟩

/-- When the horizon `H^{(i)}` is empty, the rerouted MC `𝒟_r ↓ C^{(i)}[γ]` has the exact same
initial reachability probability as `𝒟_r`. -/
theorem reroute_allowedReachable_eq_of_horizon_empty [Countable S] (F : MCFamily S K)
    (r : K → S) (K' : Set K) (γ : S → unitInterval) (T : Set S) (hH : horizon F r K' = ∅) :
    reachProb ((F.induce r).reroute (allowedReachable F r K') γ) (RerouteState.targetSet T)
        (.state F.init) =
      reachProb (F.induce r) T F.init := by
  have ⟨hinit, hclosed⟩ := allowedReachable_closed_of_horizon_empty F r K' hH
  exact reroute_reachProb_eq_of_closed (F.induce r) hclosed γ T F.init hinit

/-- Number of currently irrelevant parameters at state `s` relative to `K'` (`main.tex:664`). -/
noncomputable def irrelevantParamCount [Fintype K] (F : MCFamily S K) (K' : Finset K) (s : S) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun k => k ∈ (F.trans s).support ∧ k ∉ K').card

/-- Greedy horizon selection `chooseToExpand(H, K')` (`main.tex:651, 664`): picks a state `s̄ ∈ H`
minimizing the number of irrelevant parameters in `supp(ℬ(s̄)) \ K'`. -/
noncomputable def chooseToExpand [Fintype S] [Fintype K] (F : MCFamily S K) (K' : Finset K)
    (H : Set S) (hH : H.Nonempty) : S := by
  classical
  have hfin : H.toFinset.Nonempty := by
    obtain ⟨s, hs⟩ := hH
    exact ⟨s, Set.mem_toFinset.mpr hs⟩
  exact (Finset.exists_min_image H.toFinset (irrelevantParamCount F K') hfin).choose

theorem chooseToExpand_mem [Fintype S] [Fintype K] (F : MCFamily S K) (K' : Finset K)
    (H : Set S) (hH : H.Nonempty) :
    chooseToExpand F K' H hH ∈ H := by
  classical
  have hfin : H.toFinset.Nonempty := by
    obtain ⟨s, hs⟩ := hH
    exact ⟨s, Set.mem_toFinset.mpr hs⟩
  exact Set.mem_toFinset.mp
    (Finset.exists_min_image H.toFinset (irrelevantParamCount F K') hfin).choose_spec.1

theorem chooseToExpand_min [Fintype S] [Fintype K] (F : MCFamily S K) (K' : Finset K)
    (H : Set S) (hH : H.Nonempty) {s : S} (hs : s ∈ H) :
    irrelevantParamCount F K' (chooseToExpand F K' H hH) ≤ irrelevantParamCount F K' s := by
  classical
  have hfin : H.toFinset.Nonempty := by
    obtain ⟨u, hu⟩ := hH
    exact ⟨u, Set.mem_toFinset.mpr hu⟩
  exact (Finset.exists_min_image H.toFinset (irrelevantParamCount F K') hfin).choose_spec.2
    s (Set.mem_toFinset.mpr hs)

/-- Finite set of parameters in the support of `ℬ(s)`. -/
noncomputable def supportFinset [Fintype K] (F : MCFamily S K) (s : S) : Finset K := by
  classical
  exact Finset.univ.filter fun k => k ∈ (F.trans s).support

theorem mem_supportFinset_iff [Fintype K] (F : MCFamily S K) (s : S) (k : K) :
    k ∈ supportFinset F s ↔ k ∈ (F.trans s).support := by
  classical
  simp [supportFinset]

private lemma card_sub_lt_of_horizon [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (K' : Finset K) (hH : (horizon F r (K' : Set K)).Nonempty) :
    let sbar := chooseToExpand F K' (horizon F r (K' : Set K)) hH
    let Knext := K' ∪ supportFinset F sbar
    Fintype.card K - Knext.card < Fintype.card K - K'.card := by
  dsimp only
  set sbar := chooseToExpand F K' (horizon F r (K' : Set K)) hH
  have hsbar : sbar ∈ horizon F r (K' : Set K) := chooseToExpand_mem F K' _ hH
  have hnotall : ¬ (F.trans sbar).support ⊆ (K' : Set K) := hsbar.1
  rw [Set.not_subset] at hnotall
  obtain ⟨k, hksupp, hknot⟩ := hnotall
  have hssub : K' ⊂ K' ∪ supportFinset F sbar := by
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
    exact ⟨k, Finset.mem_union_right _ ((mem_supportFinset_iff F sbar k).mpr hksupp), hknot⟩
  have hlt : K'.card < (K' ∪ supportFinset F sbar).card := Finset.card_lt_card hssub
  have hle : (K' ∪ supportFinset F sbar).card ≤ Fintype.card K := Finset.card_le_univ _
  omega

/-- Auxiliary loop for Algorithm 1 (`alg:ce`, `main.tex:634-658`), returning the final conflict
`K^{(i)}` together with the number `i` of expansion steps performed. -/
noncomputable def greedyCEAux [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval)
    (K' : Finset K) : Finset K × ℕ := by
  classical
  exact
    let C := allowedReachable F r (K' : Set K)
    if (F.induce r).IsRerouteCounterexample C γ φ then
      (K', 0)
    else
      let H := horizon F r (K' : Set K)
      if hH : H.Nonempty then
        let sbar := chooseToExpand F K' H hH
        let Knext := K' ∪ supportFinset F sbar
        have _ : Fintype.card K - Knext.card < Fintype.card K - K'.card :=
          card_sub_lt_of_horizon F r K' hH
        let res := greedyCEAux F r φ γ Knext
        (res.1, res.2 + 1)
      else
        (K', 0)
termination_by Fintype.card K - K'.card

/-- Algorithm 1 (`alg:ce`, `main.tex:634-658`): greedy rerouting counterexample conflict
starting from `K^{(0)} = ∅`. -/
noncomputable def greedyCE [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) : Finset K :=
  (greedyCEAux F r φ γ ∅).1

/-- Number of expansion iterations performed by Algorithm 1 (`main.tex:645-654, 862`). -/
noncomputable def greedyCEExpansions [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) : ℕ :=
  (greedyCEAux F r φ γ ∅).2

theorem greedyCE_eq_aux_fst [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) :
    greedyCE F r φ γ = (greedyCEAux F r φ γ ∅).1 := by rfl

theorem greedyCEExpansions_eq_aux_snd [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) :
    greedyCEExpansions F r φ γ = (greedyCEAux F r φ γ ∅).2 := by rfl

theorem greedyCEAux_of_isRerouteCE [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) (K' : Finset K)
    (hce : (F.induce r).IsRerouteCounterexample (allowedReachable F r (K' : Set K)) γ φ) :
    greedyCEAux F r φ γ K' = (K', 0) := by
  classical
  rw [greedyCEAux]
  simp [hce]

theorem greedyCEAux_step [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) (K' : Finset K)
    (hnot : ¬ (F.induce r).IsRerouteCounterexample (allowedReachable F r (K' : Set K)) γ φ)
    (hH : (horizon F r (K' : Set K)).Nonempty) :
    let sbar := chooseToExpand F K' (horizon F r (K' : Set K)) hH
    let res := greedyCEAux F r φ γ (K' ∪ supportFinset F sbar)
    greedyCEAux F r φ γ K' = (res.1, res.2 + 1) := by
  classical
  dsimp only
  rw [greedyCEAux]
  simp [hnot, hH]

private lemma greedyCEAux_expansions_le [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval)
    (K' : Finset K) :
    (greedyCEAux F r φ γ K').2 ≤ Fintype.card K - K'.card := by
  classical
  rw [greedyCEAux]
  dsimp only
  split_ifs with hce hH
  · exact Nat.zero_le _
  · set sbar := chooseToExpand F K' (horizon F r (K' : Set K)) hH
    set Knext := K' ∪ supportFinset F sbar
    have hdec : Fintype.card K - Knext.card < Fintype.card K - K'.card :=
      card_sub_lt_of_horizon F r K' hH
    have ih : (greedyCEAux F r φ γ Knext).2 ≤ Fintype.card K - Knext.card :=
      greedyCEAux_expansions_le F r φ γ Knext
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hdec)
  · exact Nat.zero_le _
termination_by Fintype.card K - K'.card

/-- **Iteration bound of Algorithm 1 (`main.tex:862`)**:
Algorithm 1 performs at most `|K|` expansion steps (hence at most `|K| + 1` rerouting checks in
total, and at most `|K|` non-empty rerouting model checks when `C^{(0)} = ∅`). -/
theorem greedyCE_expansions_le_card [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval) :
    greedyCEExpansions F r φ γ ≤ Fintype.card K := by
  simpa [greedyCEExpansions] using greedyCEAux_expansions_le F r φ γ ∅

private lemma greedyCEAux_isRerouteCE [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval)
    (hviol : ¬ (F.induce r).Satisfies φ) (K' : Finset K) :
    (F.induce r).IsRerouteCounterexample
      (allowedReachable F r ((greedyCEAux F r φ γ K').1 : Set K)) γ φ := by
  classical
  rw [greedyCEAux]
  dsimp only
  split_ifs with hce hH
  · exact hce
  · set sbar := chooseToExpand F K' (horizon F r (K' : Set K)) hH
    set Knext := K' ∪ supportFinset F sbar
    have _ : Fintype.card K - Knext.card < Fintype.card K - K'.card :=
      card_sub_lt_of_horizon F r K' hH
    exact greedyCEAux_isRerouteCE F r φ γ hviol Knext
  · exfalso
    have hHempty : horizon F r (K' : Set K) = ∅ := Set.not_nonempty_iff_eq_empty.mp hH
    have heq := reroute_allowedReachable_eq_of_horizon_empty F r (K' : Set K) γ φ.target hHempty
    have heqR : reachProbReal ((F.induce r).reroute (allowedReachable F r (K' : Set K)) γ)
        (RerouteState.targetSet φ.target) (.state F.init) =
        reachProbReal (F.induce r) φ.target F.init :=
      (reachProbReal_eq_iff _ _ _ _ _ _).mpr heq
    apply hce
    cases φ with
    | mk dir lam T =>
      cases dir with
      | le =>
        have hφ : ({ dir := .le, threshold := lam, target := T } : ReachProp S) =
            .safety lam T := by ext <;> simp
        rw [hφ] at hviol ⊢
        rw [MC.isRerouteCounterexample_safety_iff, MCFamily.induce_init]
        rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_safety_iff] at hviol
        have hlt : (lam : ℝ) < reachProbReal (F.induce r) T F.init := lt_of_not_ge hviol
        simpa [heqR] using hlt
      | ge =>
        have hφ : ({ dir := .ge, threshold := lam, target := T } : ReachProp S) =
            .liveness lam T := by ext <;> simp
        rw [hφ] at hviol ⊢
        rw [MC.isRerouteCounterexample_liveness_iff, MCFamily.induce_init]
        rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_liveness_iff] at hviol
        have hlt : reachProbReal (F.induce r) T F.init < (lam : ℝ) := lt_of_not_ge hviol
        simpa [heqR] using hlt
termination_by Fintype.card K - K'.card

/-- Whenever `𝒟_r ⊭ φ`, Algorithm 1 terminates with a conflict `K*` whose expanded set
`C* = allowedReachable F r K*` is a valid rerouting counterexample. -/
theorem greedyCE_isRerouteCE [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval)
    (hviol : ¬ (F.induce r).Satisfies φ) :
    (F.induce r).IsRerouteCounterexample
      (allowedReachable F r (greedyCE F r φ γ : Set K)) γ φ :=
  greedyCEAux_isRerouteCE F r φ γ hviol ∅

/-- Validity of a rerouting vector `γ` for property `φ` over subfamily `R`:
pointwise lower bound for safety (`≤`), pointwise upper bound for liveness (`≥`)
(`main.tex:563, 586, 666`). -/
def ValidBound [Countable S] (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S)
    (γ : S → unitInterval) : Prop :=
  match φ.dir with
  | .le => ∀ r' ∈ R, ∀ s, (γ s : ℝ) ≤ reachProbReal (F.induce r') φ.target s
  | .ge => ∀ r' ∈ R, ∀ s, reachProbReal (F.induce r') φ.target s ≤ (γ s : ℝ)

/-- Canonical quotient-MDP rerouting vector for property `φ`: `lb^ℛ` for safety, `ub^ℛ` for
liveness (`main.tex:586, 666`). -/
noncomputable def quotientBound (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (φ : ReachProp S) : S → unitInterval :=
  match φ.dir with
  | .le => quotientLB F R hR φ.target
  | .ge => quotientUB F R hR φ.target

theorem validBound_quotientBound [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (φ : ReachProp S) :
    ValidBound F R φ (quotientBound F R hR φ) := by
  unfold ValidBound quotientBound
  cases hdir : φ.dir with
  | le =>
    intro r' hr' s
    exact (quotientBounds_sound F R hR φ.target hr' s).1
  | ge =>
    intro r' hr' s
    exact (quotientBounds_sound F R hR φ.target hr' s).2

/-- **Soundness of Algorithm 1 (`alg:ce`, `main.tex:634-666`)**:
for any violating realization `r` and valid bound vector `γ` over `R` (for either safety or
liveness), every realization in `(r ↑ greedyCE F r φ γ) ∩ R` violates `φ`. -/
theorem greedyCE_sound [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Set (K → S)) (r : K → S) (φ : ReachProp S) (γ : S → unitInterval)
    (hviol : ¬ (F.induce r).Satisfies φ) (hγ : ValidBound F R φ γ) :
    ∀ r' ∈ F.generalize r (greedyCE F r φ γ : Set K) ∩ R, ¬ (F.induce r').Satisfies φ := by
  set Kstar : Finset K := greedyCE F r φ γ
  set Cstar : Set S := allowedReachable F r (Kstar : Set K)
  have hce : (F.induce r).IsRerouteCounterexample Cstar γ φ :=
    greedyCE_isRerouteCE F r φ γ hviol
  have hsub : F.conflict Cstar ⊆ (Kstar : Set K) :=
    conflict_allowedReachable_subset F r (Kstar : Set K)
  rintro r' ⟨hr'gen, hr'R⟩
  have hr'C : r' ∈ F.generalize r (F.conflict Cstar) :=
    F.generalize_anti r hsub hr'gen
  cases φ with
  | mk dir lam T =>
    cases dir with
    | le =>
      have hφ : ({ dir := .le, threshold := lam, target := T } : ReachProp S) = .safety lam T := by
        ext <;> simp
      rw [hφ] at hce ⊢
      exact reroute_counterexample_sound_safety F R r Cstar γ lam T hγ hce r' ⟨hr'C, hr'R⟩
    | ge =>
      have hφ : ({ dir := .ge, threshold := lam, target := T } : ReachProp S) =
          .liveness lam T := by
        ext <;> simp
      rw [hφ] at hce ⊢
      exact reroute_counterexample_sound_liveness F R r Cstar γ lam T hγ hce r' ⟨hr'C, hr'R⟩

end GreedyCE

/-! ### Section 3: Oracle-guided inductive synthesis (Figure 1, `main.tex:391-399`) -/

section CEGISLoop

variable {S K : Type*}

/-- A sound CEGIS pruning oracle for subfamily `R` and property `φ` (Figure 1, `main.tex:379-397`):
given any violating realization `r ∈ R`, it returns a subset `pruned ⊆ R` containing `r` such that
every `r' ∈ pruned` violates `φ`. -/
structure PruningOracle [Countable S] (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) where
  /-- Pruned violating subset returned for `r`. -/
  prune : (r : K → S) → r ∈ R → ¬ (F.induce r).Satisfies φ → Set (K → S)
  /-- The queried realization `r` belongs to the pruned set. -/
  mem_prune : ∀ r hr hviol, r ∈ prune r hr hviol
  /-- Every realization in the pruned set violates `φ`. -/
  prune_violates : ∀ r hr hviol, ∀ r' ∈ prune r hr hviol, ¬ (F.induce r').Satisfies φ

/-- Concrete smart CEGIS oracle built from Algorithm 1 (`greedyCE`) and any valid bound vector `γ`
(in particular `quotientBound F R hR φ`). -/
noncomputable def smartCEGISOracle [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Set (K → S)) (hRsub : R ⊆ F.realizations)
    (φ : ReachProp S) (γ : S → unitInterval) (hγ : ValidBound F R φ γ) :
    PruningOracle F R φ where
  prune r _ _ := F.generalize r (greedyCE F r φ γ : Set K) ∩ R
  mem_prune _ hr _ := ⟨F.mem_generalize_self (hRsub hr) _, hr⟩
  prune_violates r _ hviol := greedyCE_sound F R r φ γ hviol hγ

/-- Oracle-guided inductive synthesis loop (Figure 1, `main.tex:391-399`), returning
`(result, queries)` where `result = some r` for a satisfying realization or `none` if none exists,
and `queries` is the number of oracle queries made. -/
noncomputable def cegisLoop [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) (O : PruningOracle F R φ)
    (Q : Finset (K → S)) (hQR : (Q : Set (K → S)) ⊆ R) : Option (K → S) × ℕ := by
  classical
  exact
    if hQ : Q.Nonempty then
      let r := hQ.choose
      have hrQ : r ∈ Q := hQ.choose_spec
      have hrR : r ∈ R := hQR hrQ
      if hsat : (F.induce r).Satisfies φ then
        (some r, 1)
      else
        let pruned := O.prune r hrR hsat
        let Q' := Q.filter fun r' => r' ∉ pruned
        have hcard : Q'.card < Q.card :=
          Finset.card_lt_card
            (Finset.filter_ssubset.mpr ⟨r, hrQ, not_not.mpr (O.mem_prune r hrR hsat)⟩)
        have hQ'R : (Q' : Set (K → S)) ⊆ R := fun r' hr' =>
          hQR (Finset.mem_filter.mp hr').1
        let res := cegisLoop F R φ O Q' hQ'R
        (res.1, res.2 + 1)
    else
      (none, 0)
termination_by Q.card

private lemma cegisLoop_spec [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) (O : PruningOracle F R φ)
    (Q : Finset (K → S)) (hQR : (Q : Set (K → S)) ⊆ R) :
    (∀ r, (cegisLoop F R φ O Q hQR).1 = some r → r ∈ Q ∧ (F.induce r).Satisfies φ) ∧
    ((cegisLoop F R φ O Q hQR).1 = none → ∀ r ∈ Q, ¬ (F.induce r).Satisfies φ) ∧
    (cegisLoop F R φ O Q hQR).2 ≤ Q.card := by
  classical
  rw [cegisLoop]
  split_ifs with hQ
  · dsimp only
    split_ifs with hsat
    · refine ⟨fun r hr => (by cases hr; exact ⟨hQ.choose_spec, hsat⟩),
        fun h => (by cases h), Finset.card_pos.mpr hQ⟩
    · set r₀ := hQ.choose
      have hr₀Q : r₀ ∈ Q := hQ.choose_spec
      have hr₀R : r₀ ∈ R := hQR hr₀Q
      set pruned := O.prune r₀ hr₀R hsat
      set Q' := Q.filter fun r' => r' ∉ pruned
      have hcard : Q'.card < Q.card :=
        Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨r₀, hr₀Q, not_not.mpr (O.mem_prune r₀ hr₀R hsat)⟩)
      have hQ'R : (Q' : Set (K → S)) ⊆ R := fun r' hr' =>
        hQR (Finset.mem_filter.mp hr').1
      have ih := cegisLoop_spec F R φ O Q' hQ'R
      refine ⟨fun r hr => ?_, fun hnone r hrQ => ?_,
        Nat.succ_le_of_lt (lt_of_le_of_lt ih.2.2 hcard)⟩
      · have ⟨hrQ', hrsat⟩ := ih.1 r hr
        exact ⟨(Finset.mem_filter.mp hrQ').1, hrsat⟩
      · by_cases hrp : r ∈ pruned
        · exact O.prune_violates r₀ hr₀R hsat r hrp
        · exact ih.2.1 hnone r (Finset.mem_filter.mpr ⟨hrQ, hrp⟩)
  · exact ⟨fun _ h => (by cases h), fun _ r hrQ => (hQ ⟨r, hrQ⟩).elim, Nat.zero_le _⟩
termination_by Q.card

/-- Soundness of oracle-guided synthesis (Figure 1): any returned `some r` belongs to `Q`
and satisfies `φ`. -/
theorem cegisLoop_sound [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) (O : PruningOracle F R φ)
    (Q : Finset (K → S)) (hQR : (Q : Set (K → S)) ⊆ R) {r : K → S}
    (hres : (cegisLoop F R φ O Q hQR).1 = some r) :
    r ∈ Q ∧ (F.induce r).Satisfies φ :=
  (cegisLoop_spec F R φ O Q hQR).1 r hres

/-- Completeness of oracle-guided synthesis (Figure 1): returning `none` certifies that no
realization in `Q` satisfies `φ`. -/
theorem cegisLoop_complete [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) (O : PruningOracle F R φ)
    (Q : Finset (K → S)) (hQR : (Q : Set (K → S)) ⊆ R)
    (hres : (cegisLoop F R φ O Q hQR).1 = none) :
    ∀ r ∈ Q, ¬ (F.induce r).Satisfies φ :=
  (cegisLoop_spec F R φ O Q hQR).2.1 hres

/-- Query bound of oracle-guided synthesis: terminates in at most `|Q|` oracle queries. -/
theorem cegisLoop_queries_le [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Set (K → S)) (φ : ReachProp S) (O : PruningOracle F R φ)
    (Q : Finset (K → S)) (hQR : (Q : Set (K → S)) ⊆ R) :
    (cegisLoop F R φ O Q hQR).2 ≤ Q.card :=
  (cegisLoop_spec F R φ O Q hQR).2.2

end CEGISLoop

/-! ### Section 5: Hybrid Dual-Oracle Synthesis (Algorithm 2, `alg:hybrid`, `main.tex:730-760`) -/

section HybridSynthesis

variable {S K : Type*}

/-- A valid subfamily splitting heuristic for abstraction-refinement: partitions any subfamily
with at least two realizations into two nonempty disjoint subsets covering it. -/
structure SubfamilySplitter (α : Type*) [DecidableEq α] where
  /-- Split a subfamily of size `≥ 2` into two subsets. -/
  split : (B : Finset α) → 2 ≤ B.card → Finset α × Finset α
  /-- Left part is nonempty. -/
  left_nonempty : ∀ B h, (split B h).1.Nonempty
  /-- Right part is nonempty. -/
  right_nonempty : ∀ B h, (split B h).2.Nonempty
  /-- The two parts are disjoint. -/
  disjoint : ∀ B h, Disjoint (split B h).1 (split B h).2
  /-- The two parts cover `B`. -/
  union_eq : ∀ B h, (split B h).1 ∪ (split B h).2 = B

/-- Canonical default splitter peeling off one element from a subfamily of size `≥ 2`. -/
noncomputable def defaultSplitter (α : Type*) [DecidableEq α] : SubfamilySplitter α where
  split B h :=
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    let x := hne.choose
    ({x}, B.erase x)
  left_nonempty _ _ := Finset.singleton_nonempty _
  right_nonempty B h := by
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hx : hne.choose ∈ B := hne.choose_spec
    have hcard : (B.erase hne.choose).card = B.card - 1 := Finset.card_erase_of_mem hx
    exact Finset.card_pos.mp (by rw [hcard]; omega)
  disjoint _ _ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  union_eq B h := by
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.insert_erase hne.choose_spec

/-- Potential function `Ψ(W) = ∑_{B ∈ W} (2|B| - 1)` on a worklist of nonempty subfamilies.
Strictly decreases on every AR step (prune or split) and every CEGIS step. -/
def worklistPotential {α : Type*} (W : List (Finset α)) : ℕ :=
  (W.map fun B => 2 * B.card - 1).sum

/-- Coverage predicate: a worklist `W` of nonempty subfamilies of `F.realizations` covers all
potentially-satisfying realizations of `R`. -/
def WorklistValid [Countable S] (F : MCFamily S K) (R : Finset (K → S)) (φ : ReachProp S)
    (W : List (Finset (K → S))) : Prop :=
  (∀ B ∈ W, B.Nonempty ∧ B ⊆ R) ∧
    (∀ r ∈ R, (F.induce r).Satisfies φ → ∃ B ∈ W, r ∈ B)

/-- Outcome of one AR or CEGIS step on a worklist: either a satisfying realization is found,
or an updated worklist is returned. -/
inductive StepOutcome (α : Type*) where
  | sat (r : α)
  | cont (W : List (Finset α))

/-- One abstraction-refinement (AR) oracle step (`AR.run` in Algorithm 2, `main.tex:743, 758`):
analyzes the head subfamily `B` via `quotientCheck`, either certifying `allSat` (returning a
member of `B`), pruning `allUnsat`, or splitting `undecided` into two nonempty subfamilies. -/
noncomputable def arStep [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (φ : ReachProp S) (Splt : SubfamilySplitter (K → S))
    (W : List (Finset (K → S))) : StepOutcome (K → S) :=
  match W with
  | [] => .cont []
  | B :: rest =>
    if hB : B.Nonempty then
      match hchk : quotientCheck F (B : Set (K → S)) hB.to_set φ with
      | .allSat => .sat hB.choose
      | .allUnsat => .cont rest
      | .undecided =>
        have hnt : (B : Set (K → S)).Nontrivial :=
          quotientCheck_undecided_nontrivial F (B : Set (K → S)) hB.to_set φ hchk
        have h2 : 2 ≤ B.card := by
          obtain ⟨a, ha, b, hb, hab⟩ := hnt
          have hsub : ({a, b} : Finset (K → S)) ⊆ B := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair : ({a, b} : Finset (K → S)).card = 2 := Finset.card_pair hab
          exact hpair ▸ Finset.card_le_card hsub
        let p := Splt.split B h2
        .cont (p.1 :: p.2 :: rest)
    else
      .cont rest

/-- One CEGIS oracle step on the head subfamily `B` using Algorithm 1 (`greedyCE`) with `B`'s
quotient-MDP bounds (`main.tex:746, 759`). -/
noncomputable def cegisStep [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (φ : ReachProp S) (W : List (Finset (K → S))) :
    StepOutcome (K → S) := by
  classical
  exact match W with
  | [] => .cont []
  | B :: rest =>
    if hB : B.Nonempty then
      let r := hB.choose
      if (F.induce r).Satisfies φ then
        .sat r
      else
        let γ := quotientBound F (B : Set (K → S)) hB.to_set φ
        let Kstar := greedyCE F r φ γ
        let B' := B.filter fun r' => ¬ (∀ k ∈ Kstar, r k = r' k)
        if B'.Nonempty then .cont (B' :: rest) else .cont rest
    else
      .cont rest

/-- Adaptive time-allocation update `δ_CEGIS ← σ_CEGIS / σ_AR` (`main.tex:748`),
guarded against zero `σ_AR`. -/
noncomputable def updateDelta (δ σ_CEGIS σ_AR : ℝ) : ℝ :=
  if 0 < σ_AR then σ_CEGIS / σ_AR else δ

lemma arStep_sat_sound [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (φ : ReachProp S) (Splt : SubfamilySplitter (K → S))
    {W : List (Finset (K → S))} (hW : WorklistValid F R φ W) {r : K → S}
    (hsat : arStep F φ Splt W = .sat r) :
    r ∈ R ∧ (F.induce r).Satisfies φ := by
  cases W with
  | nil => simp [arStep] at hsat
  | cons B rest =>
    have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
    have hBR : B ⊆ R := (hW.1 B (List.mem_cons_self ..)).2
    unfold arStep at hsat
    simp only [hBne, ↓reduceDIte] at hsat
    split at hsat
    · rename_i hchk
      cases hsat
      exact ⟨hBR hBne.choose_spec,
        quotientCheck_allSat_sound F (B : Set (K → S)) hBne.to_set φ hchk
          hBne.choose hBne.choose_spec⟩
    · cases hsat
    · cases hsat

lemma arStep_cont_valid_and_lt [Countable S] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (φ : ReachProp S) (Splt : SubfamilySplitter (K → S))
    {W W' : List (Finset (K → S))} (hW : WorklistValid F R φ W) (hne : W ≠ [])
    (hcont : arStep F φ Splt W = .cont W') :
    WorklistValid F R φ W' ∧ worklistPotential W' < worklistPotential W := by
  cases W with
  | nil => exact (hne rfl).elim
  | cons B rest =>
    have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
    have hBR : B ⊆ R := (hW.1 B (List.mem_cons_self ..)).2
    have hBcard : 1 ≤ B.card := Finset.card_pos.mpr hBne
    unfold arStep at hcont
    simp only [hBne, ↓reduceDIte] at hcont
    split at hcont
    · cases hcont
    · rename_i hchk
      cases hcont
      refine ⟨⟨fun B' hB' => hW.1 B' (List.mem_cons_of_mem _ hB'), ?_⟩, ?_⟩
      · intro r hrR hrsat
        obtain ⟨B₀, hB₀W, hrB₀⟩ := hW.2 r hrR hrsat
        rcases List.mem_cons.mp hB₀W with hEq | hrest
        · rw [hEq] at hrB₀
          exact (quotientCheck_allUnsat_sound F (B : Set (K → S)) hBne.to_set φ hchk
            r hrB₀ hrsat).elim
        · exact ⟨B₀, hrest, hrB₀⟩
      · simp only [worklistPotential, List.map_cons, List.sum_cons]
        omega
    · rename_i hchk
      cases hcont
      set h2 : 2 ≤ B.card := by
        obtain ⟨a, ha, b, hb, hab⟩ :=
          quotientCheck_undecided_nontrivial F (B : Set (K → S)) hBne.to_set φ hchk
        have hsub : ({a, b} : Finset (K → S)) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub
      set p := Splt.split B h2
      have h1ne : p.1.Nonempty := Splt.left_nonempty B h2
      have h2ne : p.2.Nonempty := Splt.right_nonempty B h2
      have hdisj : Disjoint p.1 p.2 := Splt.disjoint B h2
      have hunion : p.1 ∪ p.2 = B := Splt.union_eq B h2
      have hcard_add : p.1.card + p.2.card = B.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h1pos : 1 ≤ p.1.card := Finset.card_pos.mpr h1ne
      have h2pos : 1 ≤ p.2.card := Finset.card_pos.mpr h2ne
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro B' hB'
        rcases List.mem_cons.mp hB' with rfl | hB'
        · exact ⟨h1ne, (hunion ▸ Finset.subset_union_left).trans hBR⟩
        · rcases List.mem_cons.mp hB' with rfl | hrest
          · exact ⟨h2ne, (hunion ▸ Finset.subset_union_right).trans hBR⟩
          · exact hW.1 B' (List.mem_cons_of_mem _ hrest)
      · intro r hrR hrsat
        obtain ⟨B₀, hB₀W, hrB₀⟩ := hW.2 r hrR hrsat
        rcases List.mem_cons.mp hB₀W with rfl | hrest
        · rw [← hunion, Finset.mem_union] at hrB₀
          rcases hrB₀ with h1 | h2m
          · exact ⟨p.1, List.mem_cons_self .., h1⟩
          · exact ⟨p.2, List.mem_cons_of_mem _ (List.mem_cons_self ..), h2m⟩
        · exact ⟨B₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hrB₀⟩
      · simp only [worklistPotential, List.map_cons, List.sum_cons]
        omega

lemma cegisStep_sat_sound [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Finset (K → S)) (φ : ReachProp S)
    {W : List (Finset (K → S))} (hW : WorklistValid F R φ W) {r : K → S}
    (hsat : cegisStep F φ W = .sat r) :
    r ∈ R ∧ (F.induce r).Satisfies φ := by
  classical
  cases W with
  | nil => simp [cegisStep] at hsat
  | cons B rest =>
    have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
    have hBR : B ⊆ R := (hW.1 B (List.mem_cons_self ..)).2
    unfold cegisStep at hsat
    simp only [hBne, ↓reduceDIte] at hsat
    split_ifs at hsat with h1
    cases hsat
    exact ⟨hBR hBne.choose_spec, h1⟩

lemma cegisStep_cont_valid_and_lt [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) {W W' : List (Finset (K → S))}
    (hW : WorklistValid F R φ W) (hne : W ≠ [])
    (hcont : cegisStep F φ W = .cont W') :
    WorklistValid F R φ W' ∧ worklistPotential W' < worklistPotential W := by
  classical
  cases W with
  | nil => exact (hne rfl).elim
  | cons B rest =>
    have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
    have hBR : B ⊆ R := (hW.1 B (List.mem_cons_self ..)).2
    have hBcard : 1 ≤ B.card := Finset.card_pos.mpr hBne
    set r₀ := hBne.choose
    have hr₀B : r₀ ∈ B := hBne.choose_spec
    unfold cegisStep at hcont
    simp only [hBne, ↓reduceDIte] at hcont
    split_ifs at hcont with hsat hB'ne
    · cases hcont
      set γ := quotientBound F (B : Set (K → S)) hBne.to_set φ
      set Kstar := greedyCE F r₀ φ γ
      set B' := B.filter fun r' => ¬ (∀ k ∈ Kstar, r₀ k = r' k)
      have hB'lt : B'.card < B.card :=
        Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨r₀, hr₀B, by simp⟩)
      have hB'pos : 1 ≤ B'.card := Finset.card_pos.mpr hB'ne
      have hsound := greedyCE_sound F (B : Set (K → S)) r₀ φ γ hsat
        (validBound_quotientBound F (B : Set (K → S)) hBne.to_set φ)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro B₀ hB₀
        rcases List.mem_cons.mp hB₀ with rfl | hrest
        · exact ⟨hB'ne, (Finset.filter_subset _ B).trans hBR⟩
        · exact hW.1 B₀ (List.mem_cons_of_mem _ hrest)
      · intro r hrR hrsat
        obtain ⟨B₀, hB₀W, hrB₀⟩ := hW.2 r hrR hrsat
        rcases List.mem_cons.mp hB₀W with rfl | hrest
        · refine ⟨B', List.mem_cons_self .., Finset.mem_filter.mpr ⟨hrB₀, ?_⟩⟩
          intro hagree
          have hrgen : r ∈ F.generalize r₀ (Kstar : Set K) :=
            (MCFamily.mem_generalize_iff F r₀ r (Kstar : Set K)).mpr
              ⟨hRreal hrR, fun k hk => hagree k hk⟩
          exact hsound r ⟨hrgen, hrB₀⟩ hrsat
        · exact ⟨B₀, List.mem_cons_of_mem _ hrest, hrB₀⟩
      · simp only [worklistPotential, List.map_cons, List.sum_cons]
        omega
    · cases hcont
      set γ := quotientBound F (B : Set (K → S)) hBne.to_set φ
      set Kstar := greedyCE F r₀ φ γ
      set B' := B.filter fun r' => ¬ (∀ k ∈ Kstar, r₀ k = r' k)
      have hB'empty : B' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB'ne
      have hsound := greedyCE_sound F (B : Set (K → S)) r₀ φ γ hsat
        (validBound_quotientBound F (B : Set (K → S)) hBne.to_set φ)
      refine ⟨⟨fun B₀ hB₀ => hW.1 B₀ (List.mem_cons_of_mem _ hB₀), ?_⟩, ?_⟩
      · intro r hrR hrsat
        obtain ⟨B₀, hB₀W, hrB₀⟩ := hW.2 r hrR hrsat
        rcases List.mem_cons.mp hB₀W with rfl | hrest
        · exfalso
          have hagree : ∀ k ∈ Kstar, r₀ k = r k := by
            by_contra hnot
            have hmem : r ∈ B' := Finset.mem_filter.mpr ⟨hrB₀, hnot⟩
            rw [hB'empty] at hmem
            exact Finset.notMem_empty r hmem
          have hrgen : r ∈ F.generalize r₀ (Kstar : Set K) :=
            (MCFamily.mem_generalize_iff F r₀ r (Kstar : Set K)).mpr
              ⟨hRreal hrR, fun k hk => hagree k hk⟩
          exact hsound r ⟨hrgen, hrB₀⟩ hrsat
        · exact ⟨B₀, hrest, hrB₀⟩
      · simp only [worklistPotential, List.map_cons, List.sum_cons]
        omega

/-- Bounded CEGIS phase (`CEGIS.run` in Algorithm 2, `main.tex:746, 759`), executing up to
`budget` CEGIS steps and returning `(outcome, stepsExecuted)`. -/
noncomputable def cegisPhase [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (φ : ReachProp S) :
    ℕ → List (Finset (K → S)) → StepOutcome (K → S) × ℕ
  | 0, W => (.cont W, 0)
  | _ + 1, [] => (.cont [], 0)
  | n + 1, W@(_ :: _) =>
    match cegisStep F φ W with
    | .sat r => (.sat r, 1)
    | .cont W' =>
      let res := cegisPhase F φ n W'
      (res.1, res.2 + 1)

private lemma cegisPhase_spec [Fintype S] [Fintype K] [DecidableEq K]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (n : ℕ) (W : List (Finset (K → S))) (hW : WorklistValid F R φ W) :
    match cegisPhase F φ n W with
    | (.sat r, k) => r ∈ R ∧ (F.induce r).Satisfies φ ∧ k ≤ worklistPotential W
    | (.cont W', k) =>
        WorklistValid F R φ W' ∧ worklistPotential W' + k ≤ worklistPotential W := by
  induction n generalizing W with
  | zero =>
    simp [cegisPhase, hW]
  | succ n ih =>
    cases W with
    | nil => simp [cegisPhase, hW]
    | cons B rest =>
      have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
      have hpot : 1 ≤ worklistPotential (B :: rest) := by
        simp only [worklistPotential, List.map_cons, List.sum_cons]
        omega
      simp only [cegisPhase]
      cases hstep : cegisStep F φ (B :: rest) with
      | sat r =>
        have hs := cegisStep_sat_sound F R φ hW hstep
        exact ⟨hs.1, hs.2, hpot⟩
      | cont W₁ =>
        dsimp only
        have ⟨hW₁, hlt⟩ := cegisStep_cont_valid_and_lt F R hRreal φ hW (List.cons_ne_nil _ _) hstep
        have hrec := ih W₁ hW₁
        cases hph : cegisPhase F φ n W₁ with
        | mk out k =>
          rw [hph] at hrec
          cases out with
          | sat r =>
            dsimp only at hrec ⊢
            exact ⟨hrec.1, hrec.2.1, by omega⟩
          | cont W₂ =>
            dsimp only at hrec ⊢
            exact ⟨hrec.1, by omega⟩

/-- Auxiliary loop for Hybrid Dual-Oracle Synthesis (Algorithm 2, `alg:hybrid`,
`main.tex:730-760`), returning `(result, totalOracleSteps)`.
`budgetSchedule round` gives the CEGIS step budget after round `round` (e.g., determined by
`t_AR · δ_CEGIS` via `updateDelta`; setting `budgetSchedule = fun _ => 0` yields pure AR). -/
noncomputable def hybridSynthesisAux [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ)
    (round : ℕ) (W : List (Finset (K → S))) (hW : WorklistValid F R φ W) :
    Option (K → S) × ℕ :=
  match W, hW with
  | [], _ => (none, 0)
  | B :: rest, hW =>
    match har : arStep F φ Splt (B :: rest) with
    | .sat r => (some r, 1)
    | .cont W₁ =>
      have h1 := arStep_cont_valid_and_lt F R φ Splt hW (List.cons_ne_nil _ _) har
      match hph : cegisPhase F φ (budgetSchedule round) W₁ with
      | (.sat r, k) => (some r, k + 1)
      | (.cont W₂, k) =>
        have hspec := cegisPhase_spec F R hRreal φ (budgetSchedule round) W₁ h1.1
        have h2 : WorklistValid F R φ W₂ ∧ worklistPotential W₂ + k ≤ worklistPotential W₁ := by
          simpa [hph] using hspec
        have _ : worklistPotential W₂ < worklistPotential (B :: rest) := by omega
        let res := hybridSynthesisAux F R hRreal φ Splt budgetSchedule (round + 1) W₂ h2.1
        (res.1, res.2 + k + 1)
termination_by worklistPotential W

/-- **Algorithm 2 (`alg:hybrid`, `main.tex:730-754`)**: Hybrid Dual-Oracle Synthesis starting from
initial worklist `[R]`. Returns `(result, totalOracleSteps)`. -/
noncomputable def hybridSynthesis [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ) :
    Option (K → S) × ℕ :=
  if hR : R.Nonempty then
    hybridSynthesisAux F R hRreal φ Splt budgetSchedule 0 [R]
      ⟨fun B hB => by
        rw [List.mem_singleton.mp hB]
        exact ⟨hR, Finset.Subset.refl R⟩,
       fun r hr _ => ⟨R, List.mem_singleton_self R, hr⟩⟩
  else
    (none, 0)

/-- Pure Abstraction-Refinement (`AR`), obtained from Algorithm 2 by disabling the CEGIS oracle
(`budgetSchedule = fun _ => 0`, `main.tex:691`). -/
noncomputable def arSynthesis [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) : Option (K → S) × ℕ :=
  hybridSynthesis F R hRreal φ Splt (fun _ => 0)

private lemma hybridSynthesisAux_spec [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ)
    (round : ℕ) (W : List (Finset (K → S))) (hW : WorklistValid F R φ W) :
    (∀ r, (hybridSynthesisAux F R hRreal φ Splt budgetSchedule round W hW).1 = some r →
      r ∈ R ∧ (F.induce r).Satisfies φ) ∧
    ((hybridSynthesisAux F R hRreal φ Splt budgetSchedule round W hW).1 = none →
      ∀ r ∈ R, ¬ (F.induce r).Satisfies φ) ∧
    (hybridSynthesisAux F R hRreal φ Splt budgetSchedule round W hW).2 ≤
      worklistPotential W := by
  cases W with
  | nil =>
    rw [hybridSynthesisAux]
    refine ⟨(fun _ h => by cases h), ?_, Nat.zero_le _⟩
    intro _ r hrR hrsat
    obtain ⟨B, hB, _⟩ := hW.2 r hrR hrsat
    cases hB
  | cons B rest =>
    have hBne : B.Nonempty := (hW.1 B (List.mem_cons_self ..)).1
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
    have hpot_pos : 1 ≤ worklistPotential (B :: rest) := by
      simp only [worklistPotential, List.map_cons, List.sum_cons]
      omega
    rw [hybridSynthesisAux]
    split
    · rename_i r₀ har
      have hs := arStep_sat_sound F R φ Splt hW har
      refine ⟨(fun r hr => by cases hr; exact hs), (fun h => by cases h), hpot_pos⟩
    · rename_i W₁ har
      have h1 := arStep_cont_valid_and_lt F R φ Splt hW (List.cons_ne_nil _ _) har
      split
      · rename_i r₀ k hph
        have hspec := cegisPhase_spec F R hRreal φ (budgetSchedule round) W₁ h1.1
        rw [hph] at hspec
        refine ⟨(fun r hr => by cases hr; exact ⟨hspec.1, hspec.2.1⟩),
          (fun h => by cases h), ?_⟩
        have h12 := h1.2
        have hk := hspec.2.2
        dsimp only
        omega
      · rename_i W₂ k hph
        have hspec := cegisPhase_spec F R hRreal φ (budgetSchedule round) W₁ h1.1
        have h2 : WorklistValid F R φ W₂ ∧ worklistPotential W₂ + k ≤ worklistPotential W₁ := by
          simpa [hph] using hspec
        have _ : worklistPotential W₂ < worklistPotential (B :: rest) := by omega
        have ih := hybridSynthesisAux_spec F R hRreal φ Splt budgetSchedule (round + 1) W₂ h2.1
        have hih2 := ih.2.2
        have h12 := h1.2
        have h22 := h2.2
        refine ⟨ih.1, ih.2.1, ?_⟩
        dsimp only
        omega
termination_by worklistPotential W

/-- **Soundness of Hybrid Dual-Oracle Synthesis (Algorithm 2, `main.tex:730-754`)**:
if `hybridSynthesis` returns `some r`, then `r ∈ R` and `𝒟_r ⊨ φ`. -/
theorem hybridSynthesis_sound [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ)
    {r : K → S} (hres : (hybridSynthesis F R hRreal φ Splt budgetSchedule).1 = some r) :
    r ∈ R ∧ (F.induce r).Satisfies φ := by
  unfold hybridSynthesis at hres
  split_ifs at hres with hR
  exact (hybridSynthesisAux_spec F R hRreal φ Splt budgetSchedule 0 [R] _).1 r hres

/-- **Completeness of Hybrid Dual-Oracle Synthesis (Algorithm 2, `main.tex:730-754`)**:
if `hybridSynthesis` returns `none`, then no realization in `R` satisfies `φ`. -/
theorem hybridSynthesis_complete [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ)
    (hres : (hybridSynthesis F R hRreal φ Splt budgetSchedule).1 = none) :
    ∀ r ∈ R, ¬ (F.induce r).Satisfies φ := by
  unfold hybridSynthesis at hres
  split_ifs at hres with hR
  · exact (hybridSynthesisAux_spec F R hRreal φ Splt budgetSchedule 0 [R] _).2.1 hres
  · intro r hr
    exact (hR ⟨r, hr⟩).elim

/-- **Worst-case total oracle step bound of Algorithm 2**:
`hybridSynthesis` terminates in at most `2 * |R| - 1` (hence `≤ 2 * |R|`) total AR + CEGIS steps. -/
theorem hybridSynthesis_steps_le [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) (budgetSchedule : ℕ → ℕ) :
    (hybridSynthesis F R hRreal φ Splt budgetSchedule).2 ≤ 2 * R.card - 1 := by
  unfold hybridSynthesis
  split_ifs with hR
  · have hW : WorklistValid F R φ [R] :=
      ⟨fun B hB => by rw [List.mem_singleton.mp hB]; exact ⟨hR, Finset.Subset.refl R⟩,
       fun r hr _ => ⟨R, List.mem_singleton_self R, hr⟩⟩
    have h := (hybridSynthesisAux_spec F R hRreal φ Splt budgetSchedule 0 [R] hW).2.2
    simpa [worklistPotential] using h
  · exact Nat.zero_le _

/-- **Worst-case AR bound (`main.tex:684, 691`)**:
pure abstraction-refinement (`arSynthesis`) is sound, complete, and analyzes at most
`2 * |R| - 1` (hence `≤ 2 * |R|`) quotient MDPs. -/
theorem ar_worst_case_bound [Fintype S] [Fintype K] [DecidableEq K] [DecidableEq (K → S)]
    (F : MCFamily S K) (R : Finset (K → S)) (hRreal : (R : Set (K → S)) ⊆ F.realizations)
    (φ : ReachProp S) (Splt : SubfamilySplitter (K → S)) :
    (∀ r, (arSynthesis F R hRreal φ Splt).1 = some r → r ∈ R ∧ (F.induce r).Satisfies φ) ∧
    ((arSynthesis F R hRreal φ Splt).1 = none → ∀ r ∈ R, ¬ (F.induce r).Satisfies φ) ∧
    (arSynthesis F R hRreal φ Splt).2 ≤ 2 * R.card := by
  refine ⟨fun r hr => hybridSynthesis_sound F R hRreal φ Splt (fun _ => 0) hr,
    fun h => hybridSynthesis_complete F R hRreal φ Splt (fun _ => 0) h, ?_⟩
  exact le_trans (hybridSynthesis_steps_le F R hRreal φ Splt (fun _ => 0)) (Nat.sub_le _ _)

end HybridSynthesis

end Papers.arxiv_2101_12683
