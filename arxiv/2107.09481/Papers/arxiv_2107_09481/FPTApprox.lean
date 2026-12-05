module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2107_09481.Defs
public import Papers.arxiv_2107_09481.EuclideanCenters
public import Papers.arxiv_2107_09481.FairAssignment
public import Papers.arxiv_2107_09481.MetricCenters

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPT Approximation Algorithms for Fair Minimum-Load Clustering (Theorem `thm:fpt_approx`)

Combines the $(\alpha, \beta)$-fair assignment approximation algorithm (`FairAssignment.lean`,
Theorem `thm:fairassgn`) with the randomized candidate center-list generators for general metric
spaces (`MetricCenters.lean`, Theorem `thm:metric_centers`) and Euclidean space $\mathbb{R}^d$
(`EuclideanCenters.lean`, Theorem `thm:euclidean_centers`) to formalize Theorem `thm:fpt_approx`
(`main.tex:732–756`) together with FPT candidate-list size bounds.

## Main definitions

* `concatListPMFs`: concatenates independent candidate lists drawn from a list of `PMF`s.
* `bestFairSolutionOnList`: runs `fairAssignApprox` over a list of candidate center sets and
  returns the feasible pair `(C, φ)` minimizing `assignCost`.
* `metricCandidateSetsPMF`, `fptApproxMetric`: randomized $(3 + \epsilon)$-approximation
  algorithm for FMLkC in general metric spaces (`main.tex:735–736, 753–755`).
* `minPairDist`, `zeroCostCandidateSet`, `euclideanCandidateSetsPMF`, `fptApproxEuclidean`:
  randomized $(1 + \epsilon)$-approximation algorithm for FMLkC in $\mathbb{R}^d$
  (`main.tex:732–734, 740–752`).

## Main results

* `fptApproxMetric_spec` (Theorem `thm:fpt_approx`, general metric case, `main.tex:735–736`):
  feasibility in support and probability $\ge 1/2$ of achieving cost
  $\le (3 + \epsilon) \mathrm{OPT}$.
* `fptApproxEuclidean_spec` (Theorem `thm:fpt_approx`, Euclidean case, `main.tex:732–734`):
  feasibility in support and probability $\ge 1/2$ of achieving cost
  $\le (1 + \epsilon) \mathrm{OPT}$.
* `metricCandidateSetsPMF_length_asymptotic` and
  `euclideanCandidateSetsPMF_length_asymptotic`: FPT candidate-list size bounds matching
  `main.tex:749–752`.
-/

public section

namespace Papers.arxiv_2107_09481

open scoped ENNReal
open Cslib.Probability.PMF

section ListCombinators

/-- Concatenates independent candidate lists drawn from a finite list of `PMF`s. -/
noncomputable def concatListPMFs {α : Type*} : List (PMF (List α)) → PMF (List α)
  | [] => PMF.pure []
  | μ :: rest => μ.bind fun L₁ ↦ (concatListPMFs rest).map fun L₂ ↦ L₁ ++ L₂

/-- Every element in a list from `concatListPMFs μs` originates from some component `μ ∈ μs`. -/
theorem concatListPMFs_mem_support {α : Type*} :
    ∀ {μs : List (PMF (List α))} {L : List α}, L ∈ (concatListPMFs μs).support →
      ∀ x ∈ L, ∃ μ ∈ μs, ∃ L' ∈ μ.support, x ∈ L'
  | [], L, hL, x, hx => by
    simp only [concatListPMFs, PMF.support_pure, Set.mem_singleton_iff] at hL
    subst hL
    cases hx
  | μ :: rest, L, hL, x, hx => by
    simp only [concatListPMFs, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hL
    rcases hL with ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact ⟨μ, List.mem_cons_self, L₁, hL₁, hx1⟩
    · obtain ⟨ν, hν, L', hL', hx'⟩ := concatListPMFs_mem_support hL₂ x hx2
      exact ⟨ν, List.mem_cons_of_mem μ hν, L', hL', hx'⟩

/-- Real-valued length bound for `concatListPMFs`. -/
theorem concatListPMFs_length_real_le {α : Type*} {B : ℝ} :
    ∀ {μs : List (PMF (List α))}, (∀ μ ∈ μs, ∀ L ∈ μ.support, (L.length : ℝ) ≤ B) →
      ∀ L ∈ (concatListPMFs μs).support, (L.length : ℝ) ≤ (μs.length : ℝ) * B
  | [], _, L, hL => by
    simp only [concatListPMFs, PMF.support_pure, Set.mem_singleton_iff] at hL
    subst hL
    simp
  | μ :: rest, hB, L, hL => by
    simp only [concatListPMFs, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hL
    rcases hL with ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    have h1 := hB μ List.mem_cons_self L₁ hL₁
    have h2 := concatListPMFs_length_real_le (fun ν hν ↦ hB ν (List.mem_cons_of_mem μ hν)) L₂ hL₂
    simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Monotonicity of existence probability under `concatListPMFs`: for any component `μ ∈ μs` and
predicate `Q`, the concatenated list contains a `Q`-element with probability at least that of `μ`.
-/
theorem concatListPMFs_exists_ge {α : Type*} {Q : α → Prop} :
    ∀ {μs : List (PMF (List α))} {μ : PMF (List α)}, μ ∈ μs →
      μ.toOuterMeasure {L | ∃ x ∈ L, Q x} ≤
        (concatListPMFs μs).toOuterMeasure {L | ∃ x ∈ L, Q x}
  | [], _, hμ => by cases hμ
  | ν :: rest, μ, hμ => by
    simp only [List.mem_cons] at hμ
    unfold concatListPMFs
    rw [PMF.toOuterMeasure_bind_apply]
    rcases hμ with rfl | hrest
    · rw [PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun L₁ ↦ ?_
      by_cases hhit : ∃ x ∈ L₁, Q x
      · have hmem : L₁ ∈ {L : List α | ∃ x ∈ L, Q x} := hhit
        rw [Set.indicator_of_mem hmem]
        have hone : ((concatListPMFs rest).map fun L₂ ↦ L₁ ++ L₂).toOuterMeasure
            {L | ∃ x ∈ L, Q x} = 1 := by
          rw [PMF.toOuterMeasure_map_apply]
          have huniv : ((fun L₂ ↦ L₁ ++ L₂) ⁻¹' {L | ∃ x ∈ L, Q x}) = Set.univ := by
            ext L₂
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            rcases hhit with ⟨x, hx, hQx⟩
            exact ⟨x, List.mem_append_left L₂ hx, hQx⟩
          rw [huniv, PMF.toOuterMeasure_apply_eq_one_iff]
          exact Set.subset_univ _
        rw [hone, mul_one]
      · have hnot : L₁ ∉ {L : List α | ∃ x ∈ L, Q x} := hhit
        rw [Set.indicator_of_notMem hnot]
        exact bot_le
    · have ih := concatListPMFs_exists_ge (Q := Q) hrest
      calc μ.toOuterMeasure {L | ∃ x ∈ L, Q x}
          = 1 * μ.toOuterMeasure {L | ∃ x ∈ L, Q x} := (one_mul _).symm
        _ = (∑' L₁, ν L₁) * μ.toOuterMeasure {L | ∃ x ∈ L, Q x} := by rw [PMF.tsum_coe]
        _ = ∑' L₁, ν L₁ * μ.toOuterMeasure {L | ∃ x ∈ L, Q x} := ENNReal.tsum_mul_right.symm
        _ ≤ ∑' L₁, ν L₁ * ((concatListPMFs rest).map fun L₂ ↦ L₁ ++ L₂).toOuterMeasure
              {L | ∃ x ∈ L, Q x} := by
            refine tsum_le_tsum fun L₁ ↦ mul_le_mul_of_nonneg_left ?_ bot_le
            rw [PMF.toOuterMeasure_map_apply]
            have hsub : {L₂ : List α | ∃ x ∈ L₂, Q x} ⊆
                ((fun L₂ ↦ L₁ ++ L₂) ⁻¹' {L | ∃ x ∈ L, Q x}) := by
              rintro L₂ ⟨x, hx, hQx⟩
              exact ⟨x, List.mem_append_right L₁ hx, hQx⟩
            exact le_trans ih ((concatListPMFs rest).toOuterMeasure.mono hsub)

/-- Evaluates `fairAssignApprox` on every candidate center set `C ∈ L` and returns a feasible pair
`(C, φ)` minimizing `assignCost P C φ` (or `none` if no candidate admits a fair assignment). -/
noncomputable def bestFairSolutionOnList {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {ℓ : ℕ}
    (P : Finset X) (group : X → Fin ℓ) (α β : Fin ℓ → ℝ) (ε₀ : ℝ) :
    List (Finset X) → Option (Finset X × (X → X))
  | [] => none
  | C :: rest =>
    match fairAssignApprox P C group α β ε₀, bestFairSolutionOnList P group α β ε₀ rest with
    | none, best => best
    | some φ, none => some (C, φ)
    | some φ, some (C', φ') =>
      if assignCost P C φ ≤ assignCost P C' φ' then some (C, φ) else some (C', φ')

/-- Soundness of `bestFairSolutionOnList`: every returned `(C, φ)` uses a center set `C ∈ L` and
is $(\alpha, \beta)$-fair. -/
theorem bestFairSolutionOnList_sound {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {ℓ : ℕ}
    {P : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ {L : List (Finset X)} {C : Finset X} {φ : X → X},
      bestFairSolutionOnList P group α β ε₀ L = some (C, φ) →
      C ∈ L ∧ IsFairAssignment P C group α β φ
  | [], _, _, h => by simp [bestFairSolutionOnList] at h
  | C₁ :: rest, C, φ, h => by
    unfold bestFairSolutionOnList at h
    have hspec := fairAssignApprox_spec P C₁ group α β hε₀
    cases h1 : fairAssignApprox P C₁ group α β ε₀ with
    | none =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨hmem, hfair⟩ := bestFairSolutionOnList_sound hε₀ h
      exact ⟨List.mem_cons_of_mem C₁ hmem, hfair⟩
    | some φ₁ =>
      have hfair₁ : IsFairAssignment P C₁ group α β φ₁ := by
        have hex : ∃ ψ, IsFairAssignment P C₁ group α β ψ := by
          by_contra hno
          have := hspec.2 hno
          rw [h1] at this
          cases this
        obtain ⟨ψ, hψ_eq, hψ_fair, _⟩ := hspec.1 hex
        rw [h1] at hψ_eq
        cases Option.some.inj hψ_eq
        exact hψ_fair
      cases h2 : bestFairSolutionOnList P group α β ε₀ rest with
      | none =>
        rw [h1, h2] at h
        dsimp only at h
        have hEq := Option.some.inj h
        cases Prod.mk.inj hEq |>.1
        cases Prod.mk.inj hEq |>.2
        exact ⟨List.mem_cons_self, hfair₁⟩
      | some p =>
        rcases p with ⟨C₂, φ₂⟩
        rw [h1, h2] at h
        dsimp only at h
        split_ifs at h
        · have hEq := Option.some.inj h
          cases Prod.mk.inj hEq |>.1
          cases Prod.mk.inj hEq |>.2
          exact ⟨List.mem_cons_self, hfair₁⟩
        · have hEq := Option.some.inj h
          cases Prod.mk.inj hEq |>.1
          cases Prod.mk.inj hEq |>.2
          obtain ⟨hmem, hfair⟩ := bestFairSolutionOnList_sound hε₀ h2
          exact ⟨List.mem_cons_of_mem C₁ hmem, hfair⟩

/-- Optimality of `bestFairSolutionOnList`: if `C₀ ∈ L` admits a fair assignment, then
`bestFairSolutionOnList` returns `some (C, φ)` with `C ∈ L`, `IsFairAssignment P C group α β φ`,
and `assignCost P C φ ≤ (1 + ε₀) * optFairAssignCost P C₀ group α β`. -/
theorem bestFairSolutionOnList_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {ℓ : ℕ}
    {P : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ {L : List (Finset X)} {C₀ : Finset X}, C₀ ∈ L →
      (∃ ψ, IsFairAssignment P C₀ group α β ψ) →
      ∃ C φ, bestFairSolutionOnList P group α β ε₀ L = some (C, φ) ∧
        C ∈ L ∧ IsFairAssignment P C group α β φ ∧
        assignCost P C φ ≤ (1 + ε₀) * optFairAssignCost P C₀ group α β
  | [], _, hC₀, _ => by cases hC₀
  | C₁ :: rest, C₀, hC₀, hex => by
    simp only [List.mem_cons] at hC₀
    rcases hC₀ with rfl | hrest
    · obtain ⟨φ₁, hφ₁_eq, hφ₁_fair, hφ₁_cost⟩ := (fairAssignApprox_spec P C₀ group α β hε₀).1 hex
      unfold bestFairSolutionOnList
      rw [hφ₁_eq]
      cases h2 : bestFairSolutionOnList P group α β ε₀ rest with
      | none =>
        exact ⟨C₀, φ₁, rfl, List.mem_cons_self, hφ₁_fair, hφ₁_cost⟩
      | some p =>
        rcases p with ⟨C₂, φ₂⟩
        dsimp only
        split_ifs with hle
        · exact ⟨C₀, φ₁, rfl, List.mem_cons_self, hφ₁_fair, hφ₁_cost⟩
        · obtain ⟨hmem₂, hfair₂⟩ := bestFairSolutionOnList_sound hε₀ h2
          exact ⟨C₂, φ₂, rfl, List.mem_cons_of_mem C₀ hmem₂, hfair₂,
            le_trans (le_of_lt (not_le.mp hle)) hφ₁_cost⟩
    · obtain ⟨C₂, φ₂, h2, hmem₂, hfair₂, hcost₂⟩ := bestFairSolutionOnList_le hε₀ hrest hex
      unfold bestFairSolutionOnList
      rw [h2]
      cases h1 : fairAssignApprox P C₁ group α β ε₀ with
      | none =>
        exact ⟨C₂, φ₂, rfl, List.mem_cons_of_mem C₁ hmem₂, hfair₂, hcost₂⟩
      | some φ₁ =>
        dsimp only
        split_ifs with hle
        · have hspec := fairAssignApprox_spec P C₁ group α β hε₀
          have hex₁ : ∃ ψ, IsFairAssignment P C₁ group α β ψ := by
            by_contra hno
            have := hspec.2 hno
            rw [h1] at this
            cases this
          obtain ⟨ψ, hψ_eq, hψ_fair, _⟩ := hspec.1 hex₁
          rw [h1] at hψ_eq
          cases Option.some.inj hψ_eq
          exact ⟨C₁, φ₁, rfl, List.mem_cons_self, hψ_fair, le_trans hle hcost₂⟩
        · exact ⟨C₂, φ₂, rfl, List.mem_cons_of_mem C₁ hmem₂, hfair₂, hcost₂⟩

/-- Helper extracting a fair `k'`-partition and injective center tuple from any feasible FMLkC
solution `(C, φ)` on a nonempty point set `P`. -/
private theorem partition_of_feasible_FMLkC {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {ℓ k : ℕ} {P : Finset X} (hP : P.Nonempty) {F : Set X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {C : Finset X} {φ : X → X}
    (hfeas : IsFeasibleFMLkC P F k group α β C φ) :
    let k' := C.card
    let e := C.equivFin.symm
    let cOpt : Fin k' → X := fun i ↦ (e i).1
    let O : Fin k' → Finset X := fun i ↦ assignedPoints P φ (cOpt i)
    0 < k' ∧ k' ≤ k ∧ Function.Injective cOpt ∧ (∀ i, cOpt i ∈ F) ∧
      IsPartitionOf P O ∧
      (∀ i : Fin k', ∀ g : Fin ℓ,
        β g * ((O i).card : ℝ) ≤ (((O i).filter fun x ↦ group x = g).card : ℝ) ∧
        (((O i).filter fun x ↦ group x = g).card : ℝ) ≤ α g * ((O i).card : ℝ)) ∧
      ∀ hk' : 0 < k',
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk'⟩⟩)
          (fun i ↦ clusterCost (cOpt i) (O i)) = assignCost P C φ := by
  intro k' e cOpt O
  obtain ⟨hCF, hCk, hfair⟩ := isFeasibleFMLkC_iff.mp hfeas
  obtain ⟨hfair_map, hfair_bal⟩ := isFairAssignment_iff.mp hfair
  rcases hP with ⟨x₀, hx₀P⟩
  have hCne : C.Nonempty := ⟨φ x₀, hfair_map x₀ hx₀P⟩
  have hk'_pos : 0 < k' := hCne.card_pos
  have hcOpt_inj : Function.Injective cOpt := fun a b hab ↦ e.injective (Subtype.ext hab)
  have hcOpt_F : ∀ i, cOpt i ∈ F := fun i ↦ hCF (e i).1 (e i).2
  have hpart : IsPartitionOf P O := by
    rw [isPartitionOf_iff]
    refine ⟨fun i j hij ↦ pairwiseDisjoint_assignedPoints P φ fun heq ↦ hij (hcOpt_inj heq),
      fun x ↦ ?_⟩
    constructor
    · intro hxP
      have hφC : φ x ∈ C := hfair_map x hxP
      refine ⟨C.equivFin ⟨φ x, hφC⟩, mem_assignedPoints_iff.mpr ⟨hxP, ?_⟩⟩
      simp [cOpt, e]
    · rintro ⟨i, hi⟩
      exact (mem_assignedPoints_iff.mp hi).1
  have hfairO : ∀ i : Fin k', ∀ g : Fin ℓ,
      β g * ((O i).card : ℝ) ≤ (((O i).filter fun x ↦ group x = g).card : ℝ) ∧
      (((O i).filter fun x ↦ group x = g).card : ℝ) ≤ α g * ((O i).card : ℝ) := by
    intro i g
    have h := hfair_bal (cOpt i) (e i).2 g
    have hfilt : (O i).filter (fun x ↦ group x = g) = assignedGroupPoints P group φ g (cOpt i) := by
      ext x
      simp only [O, Finset.mem_filter, mem_assignedPoints_iff, mem_assignedGroupPoints_iff]
      tauto
    rw [hfilt]
    exact h
  refine ⟨hk'_pos, hCk, hcOpt_inj, hcOpt_F, hpart, hfairO, fun hk' ↦ ?_⟩
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hload : clusterCost (cOpt i) (O i) = assignLoad P φ (cOpt i) := by
      rw [clusterCost_eq_sum, assignLoad_eq_sum]
    rw [hload]
    exact assignLoad_le_assignCost P C φ (e i).2
  · rw [assignCost_le_iff hCne]
    intro c hcC
    let i : Fin k' := C.equivFin ⟨c, hcC⟩
    have hci : cOpt i = c := by simp [cOpt, e, i]
    have hload : assignLoad P φ c = clusterCost (cOpt i) (O i) := by
      rw [assignLoad_eq_sum, clusterCost_eq_sum]
      dsimp only [O]
      rw [hci]
    rw [hload]
    exact Finset.le_sup' (f := fun j ↦ clusterCost (cOpt j) (O j)) (Finset.mem_univ i)

end ListCombinators

section MetricFPTApprox

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- Attainability of `optFMLkCCost` over a finite facility set `F : Finset X`. -/
theorem exists_opt_FMLkC_fin {ℓ k : ℕ} {P F : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ}
    (hfeas : ∃ C φ, IsFeasibleFMLkC P (F : Set X) k group α β C φ) :
    ∃ C φ, IsFeasibleFMLkC P (F : Set X) k group α β C φ ∧
      assignCost P C φ = optFMLkCCost P (F : Set X) k group α β := by
  classical
  set S : Finset (Finset X) :=
    F.powerset.filter fun C ↦ C.card ≤ k ∧ ∃ φ, IsFairAssignment P C group α β φ
  have hSne : S.Nonempty := by
    rcases hfeas with ⟨C, φ, hCφ⟩
    obtain ⟨hCF, hCk, hfair⟩ := isFeasibleFMLkC_iff.mp hCφ
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCF, hCk, φ, hfair⟩⟩
  obtain ⟨Cstar, hCstarS, hmin⟩ :=
    Finset.exists_min_image S (fun C ↦ optFairAssignCost P C group α β) hSne
  have hCstar_mem := Finset.mem_filter.mp hCstarS
  have hCstar_F : ∀ c ∈ Cstar, c ∈ (F : Set X) := Finset.mem_powerset.mp hCstar_mem.1
  have hCstar_k : Cstar.card ≤ k := hCstar_mem.2.1
  have hCstar_ex : ∃ φ, IsFairAssignment P Cstar group α β φ := hCstar_mem.2.2
  obtain ⟨φstar, hφstar_fair, hφstar_cost⟩ := exists_opt_fairAssignment hCstar_ex
  have hfeas_star : IsFeasibleFMLkC P (F : Set X) k group α β Cstar φstar :=
    isFeasibleFMLkC_iff.mpr ⟨hCstar_F, hCstar_k, hφstar_fair⟩
  refine ⟨Cstar, φstar, hfeas_star, le_antisymm ?_ (optFMLkCCost_le hfeas_star)⟩
  refine le_optFMLkCCost hfeas fun C φ hCφ ↦ ?_
  obtain ⟨hCF, hCk, hfair⟩ := isFeasibleFMLkC_iff.mp hCφ
  have hCS : C ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCF, hCk, φ, hfair⟩
  have h1 := hmin C hCS
  have h2 := optFairAssignCost_le hfair
  linarith

/-- Randomized candidate center-set list across all sizes `1 ≤ k' ≤ min k F.card` for general
metric spaces. -/
noncomputable def metricCandidateSetsPMF (P : Finset X) (hP : P.Nonempty) (F : Finset X)
    (k : ℕ) (ε₀ : ℝ) : PMF (List (Finset X)) :=
  let sizes : List ℕ := (List.range (min k F.card)).map (· + 1)
  concatListPMFs <| sizes.map fun k' ↦
    (metricCenterListPMF P hP F k' ε₀).map fun L ↦
      (L.map fun c ↦ Finset.univ.image c).filter fun C ↦
        (∀ x ∈ C, x ∈ F) ∧ C.card ≤ k

/-- **Theorem `thm:fpt_approx` algorithm (general metric case, `main.tex:735–736, 753–755`)**:
draws candidate center sets via `metricCandidateSetsPMF` with `ε₀ = ε / 5` and returns the best
$(\alpha, \beta)$-fair assignment computed by `fairAssignApprox`. -/
noncomputable def fptApproxMetric {ℓ : ℕ} (P : Finset X) (hP : P.Nonempty) (F : Finset X)
    (k : ℕ) (group : X → Fin ℓ) (α β : Fin ℓ → ℝ) (ε : ℝ) :
    PMF (Option (Finset X × (X → X))) :=
  (metricCandidateSetsPMF P hP F k (ε / 5)).map
    (bestFairSolutionOnList P group α β (ε / 5))

/-- Candidate list size bound for `metricCandidateSetsPMF` (`≤ k * (25 * k / ε₀)^(3 * k)`). -/
theorem metricCandidateSetsPMF_length_asymptotic (P : Finset X) (hP : P.Nonempty) (F : Finset X)
    {k : ℕ} (hk : 0 < k) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) :
    ∀ L ∈ (metricCandidateSetsPMF P hP F k ε₀).support,
      (L.length : ℝ) ≤ (k : ℝ) * (25 * (k : ℝ) / ε₀) ^ (3 * k) := by
  intro L hL
  set B : ℝ := (25 * (k : ℝ) / ε₀) ^ (3 * k)
  have hcomp : ∀ μ ∈ ((List.range (min k F.card)).map (· + 1)).map
      (fun k' ↦ (metricCenterListPMF P hP F k' ε₀).map fun L₀ ↦
        (L₀.map fun c ↦ Finset.univ.image c).filter fun C ↦ (∀ x ∈ C, x ∈ F) ∧ C.card ≤ k),
      ∀ L' ∈ μ.support, (L'.length : ℝ) ≤ B := by
    intro μ hμ L' hL'
    simp only [List.mem_map, List.mem_range] at hμ
    rcases hμ with ⟨k', ⟨idx, hidx, rfl⟩, rfl⟩
    simp only [PMF.mem_support_map_iff] at hL'
    rcases hL' with ⟨L₀, hL₀, rfl⟩
    have hfilt : (((L₀.map fun c ↦ Finset.univ.image c).filter
        fun C ↦ (∀ x ∈ C, x ∈ F) ∧ C.card ≤ k).length : ℝ) ≤ (L₀.length : ℝ) := by
      exact_mod_cast le_trans (List.length_filter_le _ _) (by simp)
    have hL₀_le := metricCenterListPMF_length_asymptotic P hP F (Nat.succ_pos idx) hε₀ hε₁ L₀ hL₀
    have hk'_le : idx + 1 ≤ k := by omega
    have hbase_le : 25 * ((idx + 1 : ℕ) : ℝ) / ε₀ ≤ 25 * (k : ℝ) / ε₀ :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 25 hk'_le) hε₀.le
    have hbase_ge1 : (1 : ℝ) ≤ 25 * (k : ℝ) / ε₀ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [one_le_div hε₀]; linarith
    have hpow : (25 * ((idx + 1 : ℕ) : ℝ) / ε₀) ^ (3 * (idx + 1)) ≤ B :=
      le_trans (pow_le_pow_left₀ (by positivity) hbase_le (3 * (idx + 1)))
        (pow_le_pow_right₀ hbase_ge1 (Nat.mul_le_mul_left 3 hk'_le))
    exact le_trans hfilt (le_trans hL₀_le hpow)
  have hcat := concatListPMFs_length_real_le hcomp L hL
  simp only [List.length_map, List.length_range] at hcat
  have hmin_le : ((min k F.card : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_left k F.card
  exact le_trans hcat (mul_le_mul_of_nonneg_right hmin_le (by positivity))

/-- **Theorem `thm:fpt_approx` (general metric case, `main.tex:735–736, 753–755`)**:
for any `0 < ε < 1` and feasible FMLkC instance `(P, F, k, group, α, β)` with nonempty `P`,
1. every returned solution `(C, φ)` in the support of `fptApproxMetric` is feasible;
2. with probability at least $1/2$, `fptApproxMetric` outputs a feasible solution `(C, φ)` with
   `assignCost P C φ ≤ (3 + ε) * optFMLkCCost P (F : Set X) k group α β`. -/
theorem fptApproxMetric_spec {ℓ : ℕ} (P : Finset X) (hP : P.Nonempty) (F : Finset X)
    (k : ℕ) (group : X → Fin ℓ) (α β : Fin ℓ → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ C φ, IsFeasibleFMLkC P (F : Set X) k group α β C φ) :
    (∀ C φ, some (C, φ) ∈ (fptApproxMetric P hP F k group α β ε).support →
      IsFeasibleFMLkC P (F : Set X) k group α β C φ) ∧
    (1 / 2 : ℝ) ≤
      ((fptApproxMetric P hP F k group α β ε).toOuterMeasure
        {res | ∃ C φ, res = some (C, φ) ∧
          IsFeasibleFMLkC P (F : Set X) k group α β C φ ∧
          assignCost P C φ ≤ (3 + ε) * optFMLkCCost P (F : Set X) k group α β}).toReal := by
  classical
  set ε₀ : ℝ := ε / 5
  have hε₀ : 0 < ε₀ := by positivity
  have hε₁ : ε₀ < 1 := by dsimp only [ε₀]; linarith
  have hcand_valid : ∀ L ∈ (metricCandidateSetsPMF P hP F k ε₀).support,
      ∀ C ∈ L, (∀ x ∈ C, x ∈ (F : Set X)) ∧ C.card ≤ k := by
    intro L hL C hCL
    obtain ⟨μ, hμ, L', hL', hCL'⟩ := concatListPMFs_mem_support hL C hCL
    simp only [List.mem_map] at hμ
    rcases hμ with ⟨k', _, rfl⟩
    simp only [PMF.mem_support_map_iff] at hL'
    rcases hL' with ⟨L₀, _, rfl⟩
    have hfilt := (List.mem_filter.mp hCL').2
    simpa only [decide_eq_true_eq, Finset.mem_coe] using hfilt
  constructor
  · intro C φ hmem
    simp only [fptApproxMetric, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨L, hL, hbest⟩
    obtain ⟨hCL, hfair⟩ := bestFairSolutionOnList_sound hε₀ hbest
    obtain ⟨hCF, hCk⟩ := hcand_valid L hL C hCL
    exact isFeasibleFMLkC_iff.mpr ⟨hCF, hCk, hfair⟩
  · obtain ⟨Cstar, φstar, hfeas_star, hopt_eq⟩ := exists_opt_FMLkC_fin hfeas
    set OPT : ℝ := optFMLkCCost P (F : Set X) k group α β
    have hOPT_nn : 0 ≤ OPT := optFMLkCCost_nonneg hfeas
    obtain ⟨hk'_pos, hk'_le, hcOpt_inj, hcOpt_F, hpart, hfairO, hsup_eq⟩ :=
      partition_of_feasible_FMLkC hP hfeas_star
    set k' := Cstar.card
    let e := Cstar.equivFin.symm
    let cOpt : Fin k' → X := fun i ↦ (e i).1
    let O : Fin k' → Finset X := fun i ↦ assignedPoints P φstar (cOpt i)
    have hCstar_sub_F : Cstar ⊆ F := (isFeasibleFMLkC_iff.mp hfeas_star).1
    have hk'_F : k' ≤ F.card := Finset.card_le_card hCstar_sub_F
    have hdist_spec := metricCenterListPMF_distinct_spec P hP F hk'_pos hk'_F hε₀ hε₁
      O hpart cOpt (fun i ↦ hcOpt_F i) hcOpt_inj
    have hsup_opt : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk'_pos⟩⟩)
        (fun i ↦ clusterCost (cOpt i) (O i)) = OPT := by
      rw [hsup_eq hk'_pos, hopt_eq]
    rw [hsup_opt] at hdist_spec
    set Q : Finset X → Prop := fun C ↦
      (∀ x ∈ C, x ∈ (F : Set X)) ∧ C.card ≤ k ∧
        (∃ ψ, IsFairAssignment P C group α β ψ) ∧
        optFairAssignCost P C group α β ≤ (3 + ε₀) * OPT
    set μ_k' : PMF (List (Finset X)) :=
      (metricCenterListPMF P hP F k' ε₀).map fun L ↦
        (L.map fun c ↦ Finset.univ.image c).filter fun C ↦ (∀ x ∈ C, x ∈ F) ∧ C.card ≤ k
    have hμ_mem : μ_k' ∈ ((List.range (min k F.card)).map (· + 1)).map
        (fun m ↦ (metricCenterListPMF P hP F m ε₀).map fun L ↦
          (L.map fun c ↦ Finset.univ.image c).filter fun C ↦ (∀ x ∈ C, x ∈ F) ∧ C.card ≤ k) := by
      refine List.mem_map.mpr ⟨k', List.mem_map.mpr ⟨k' - 1, List.mem_range.mpr ?_, ?_⟩, rfl⟩
      · omega
      · omega
    have hμ_ge : (1 / 2 : ℝ) ≤ (μ_k'.toOuterMeasure {L | ∃ C ∈ L, Q C}).toReal := by
      refine le_trans hdist_spec (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
      dsimp only [μ_k']
      rw [PMF.toOuterMeasure_map_apply]
      refine (metricCenterListPMF P hP F k' ε₀).toOuterMeasure.mono ?_
      rintro L ⟨c, hcL, hc_inj, hcF, hcost_le⟩
      refine ⟨Finset.univ.image c, ?_, ?_⟩
      · refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hcL, rfl⟩, ?_⟩
        simp only [decide_eq_true_eq]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact hcF j
        · exact le_trans Finset.card_image_le (by simpa using hk'_le)
      · obtain ⟨π, hπ⟩ := exists_perm_clusteringCost_eq c O
        obtain ⟨ψ, hψ_fair, hψ_cost⟩ := exists_fairAssignment_of_partition hpart hfairO hc_inj π
        refine ⟨fun x hx ↦ ?_, le_trans Finset.card_image_le (by simpa using hk'_le),
          ⟨ψ, hψ_fair⟩, ?_⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact hcF j
        · exact le_trans (optFairAssignCost_le hψ_fair) (by rw [hψ_cost, ← hπ]; exact hcost_le)
    have hcat_ge : (1 / 2 : ℝ) ≤
        ((metricCandidateSetsPMF P hP F k ε₀).toOuterMeasure {L | ∃ C ∈ L, Q C}).toReal :=
      le_trans hμ_ge (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (concatListPMFs_exists_ge hμ_mem))
    refine le_trans hcat_ge (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
    unfold fptApproxMetric
    rw [PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ ?_
    rintro L ⟨⟨C₀, hC₀L, _, _, hex₀, hopt₀⟩, hLsup⟩
    obtain ⟨C, φ, hbest, hCL, hfair, hcost⟩ := bestFairSolutionOnList_le hε₀ hC₀L hex₀
    obtain ⟨hCF, hCk⟩ := hcand_valid L hLsup C hCL
    refine ⟨C, φ, hbest, isFeasibleFMLkC_iff.mpr ⟨hCF, hCk, hfair⟩, ?_⟩
    have hprod_le : (1 + ε₀) * (3 + ε₀) ≤ 3 + ε := by
      dsimp only [ε₀]
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
    calc assignCost P C φ
        ≤ (1 + ε₀) * optFairAssignCost P C₀ group α β := hcost
      _ ≤ (1 + ε₀) * ((3 + ε₀) * OPT) := mul_le_mul_of_nonneg_left hopt₀ (by positivity)
      _ = ((1 + ε₀) * (3 + ε₀)) * OPT := by ring
      _ ≤ (3 + ε) * OPT := mul_le_mul_of_nonneg_right hprod_le hOPT_nn

end MetricFPTApprox

section EuclideanFPTApprox

/-- Minimum nonzero pairwise distance among points in a finite set `P` (returns `1` if `P` has
at most one point). -/
noncomputable def minPairDist {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (P : Finset X) : ℝ :=
  let pairs : Finset (X × X) := (P ×ˢ P).filter fun q ↦ q.1 ≠ q.2
  if h : pairs.Nonempty then
    pairs.inf' h fun q ↦ dist q.1 q.2
  else
    1

/-- `minPairDist P` is positive whenever `X` is a `MetricSpace`. -/
theorem minPairDist_pos {X : Type*} [MetricSpace X] [DecidableEq X] (P : Finset X) :
    0 < minPairDist P := by
  unfold minPairDist
  dsimp only
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro q hq
    exact dist_pos.mpr (Finset.mem_filter.mp hq).2
  · norm_num

/-- Every pair of distinct points `x ≠ y` in `P` has `minPairDist P ≤ dist x y`. -/
theorem minPairDist_le {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {P : Finset X}
    {x y : X} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    minPairDist P ≤ dist x y := by
  unfold minPairDist
  dsimp only
  have hmem : (x, y) ∈ (P ×ˢ P).filter fun q ↦ q.1 ≠ q.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
  have hne' : ((P ×ˢ P).filter fun q ↦ q.1 ≠ q.2).Nonempty := ⟨(x, y), hmem⟩
  simp only [hne', ↓reduceDIte]
  exact Finset.inf'_le (f := fun q : X × X ↦ dist q.1 q.2) hmem

/-- Constructive deterministic zero-cost candidate set of size `k'` in `ℝ^d` (`d ≥ 1`)
containing all of `P` (when `P.card ≤ k'`), obtained by padding `P` with `k' - P.card` distinct
points lying strictly outside the norm ball of `P`. -/
noncomputable def zeroCostCandidateSet {d : ℕ} (hd : 0 < d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (k' : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let R : ℝ := if hP : P.Nonempty then P.sup' hP (fun x ↦ ‖x‖) + 1 else 1
  let pad : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.range (k' - P.card)).image fun (m : ℕ) ↦
      (R + (m : ℝ)) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  P ∪ pad

/-- Properties of `zeroCostCandidateSet`: it contains `P`, and when `P.card ≤ k'` has exact
cardinality `k'`. -/
theorem zeroCostCandidateSet_spec {d : ℕ} (hd : 0 < d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {k' : ℕ} (hPk : P.card ≤ k') :
    P ⊆ zeroCostCandidateSet hd P k' ∧ (zeroCostCandidateSet hd P k').card = k' := by
  unfold zeroCostCandidateSet
  dsimp only
  set R : ℝ := if hP : P.Nonempty then P.sup' hP (fun x ↦ ‖x‖) + 1 else 1
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
  have hR_pos : 0 < R := by
    dsimp only [R]
    split_ifs with hP
    · obtain ⟨x₀, hx₀⟩ := hP
      have : 0 ≤ P.sup' ⟨x₀, hx₀⟩ (fun x ↦ ‖x‖) :=
        le_trans (norm_nonneg x₀) (Finset.le_sup' (f := fun x ↦ ‖x‖) hx₀)
      linarith
    · norm_num
  set pad : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.range (k' - P.card)).image fun (m : ℕ) ↦ (R + (m : ℝ)) • e0
  have hdisj : Disjoint P pad := by
    rw [Finset.disjoint_left]
    intro x hxP hxpad
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hxpad
    have hPne : P.Nonempty := ⟨(R + (m : ℝ)) • e0, hxP⟩
    have hR_eq : R = P.sup' hPne (fun y ↦ ‖y‖) + 1 := by simp [R, hPne]
    have hle : ‖(R + (m : ℝ)) • e0‖ ≤ P.sup' hPne (fun y ↦ ‖y‖) :=
      Finset.le_sup' (f := fun y ↦ ‖y‖) hxP
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ R + (m : ℝ))] at hle
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hinj : Set.InjOn (fun m : ℕ ↦ (R + (m : ℝ)) • e0) (Finset.range (k' - P.card)) := by
    intro m₁ _ m₂ _ heq
    have hnorm := congrArg (‖·‖) heq
    simp only [norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ R + (m₁ : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ R + (m₂ : ℝ))] at hnorm
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  refine ⟨Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Finset.card_range]
  omega

/-- Zero-cost dichotomy in Euclidean space (`d ≥ 1`): if a feasible FMLkC solution `(C*, φ*)` has
cost strictly less than `minPairDist P`, then every cluster fiber has size at most `1`, so
`P.card ≤ C*.card` and `zeroCostCandidateSet hd P C*.card` admits a fair assignment of cost `0`.
-/
private theorem zeroCost_of_lt_minPairDist {d ℓ k : ℕ} (hd : 0 < d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty)
    {group : EuclideanSpace ℝ (Fin d) → Fin ℓ} {α β : Fin ℓ → ℝ}
    {Cstar : Finset (EuclideanSpace ℝ (Fin d))}
    {φstar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfeas : IsFeasibleFMLkC P Set.univ k group α β Cstar φstar)
    (hlt : assignCost P Cstar φstar < minPairDist P) :
    P.card ≤ Cstar.card ∧
      ∃ ψ, IsFairAssignment P (zeroCostCandidateSet hd P Cstar.card) group α β ψ ∧
        assignCost P (zeroCostCandidateSet hd P Cstar.card) ψ = 0 := by
  classical
  obtain ⟨hk'_pos, _, _, _, hpart, hfairO, hsup_eq⟩ := partition_of_feasible_FMLkC hP hfeas
  set k' := Cstar.card
  let e := Cstar.equivFin.symm
  let cOpt : Fin k' → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  let O : Fin k' → Finset (EuclideanSpace ℝ (Fin d)) := fun i ↦ assignedPoints P φstar (cOpt i)
  have hcard_le1 : ∀ i : Fin k', (O i).card ≤ 1 := by
    intro i
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    have hxP : x ∈ P := hpart.subset i hx
    have hyP : y ∈ P := hpart.subset i hy
    have hdist_ge : minPairDist P ≤ dist x y := minPairDist_le hxP hyP hxy
    have htri : dist x y ≤ dist x (cOpt i) + dist y (cOpt i) := by
      have := dist_triangle x (cOpt i) y
      rwa [dist_comm (cOpt i) y] at this
    have hpair_le : dist x (cOpt i) + dist y (cOpt i) ≤ clusterCost (cOpt i) (O i) := by
      rw [clusterCost_eq_sum]
      have hsub : ({x, y} : Finset (EuclideanSpace ℝ (Fin d))) ⊆ O i := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun (z : EuclideanSpace ℝ (Fin d)) _ _ ↦ dist_nonneg (x := z) (y := cOpt i))
      rwa [Finset.sum_pair hxy] at hsum
    have hcl_le : clusterCost (cOpt i) (O i) ≤ assignCost P Cstar φstar := by
      rw [← hsup_eq hk'_pos]
      exact Finset.le_sup' (f := fun j ↦ clusterCost (cOpt j) (O j)) (Finset.mem_univ i)
    linarith
  have hP_le : P.card ≤ k' := by
    have hPcard : P.card = ∑ i : Fin k', (O i).card := by
      rw [← hpart.biUnion_eq, Finset.card_biUnion]
      intro a _ b _ hab
      exact hpart.disjoint hab
    calc P.card = ∑ i : Fin k', (O i).card := hPcard
      _ ≤ ∑ _i : Fin k', 1 := Finset.sum_le_sum fun i _ ↦ hcard_le1 i
      _ = k' := by simp
  refine ⟨hP_le, ?_⟩
  set C0 := zeroCostCandidateSet hd P k'
  obtain ⟨hPsub, hC0_card⟩ := zeroCostCandidateSet_spec hd P hP_le
  set nonEmptyIdx : Finset (Fin k') := Finset.univ.filter fun i ↦ (O i).Nonempty
  set emptyIdx : Finset (Fin k') := Finset.univ.filter fun i ↦ ¬ (O i).Nonempty
  have hne_card : nonEmptyIdx.card = P.card := by
    have hPcard : P.card = ∑ i : Fin k', (O i).card := by
      rw [← hpart.biUnion_eq, Finset.card_biUnion]
      intro a _ b _ hab; exact hpart.disjoint hab
    have h1 : ∑ i ∈ nonEmptyIdx, (O i).card = nonEmptyIdx.card := by
      calc ∑ i ∈ nonEmptyIdx, (O i).card
          = ∑ _i ∈ nonEmptyIdx, 1 := Finset.sum_congr rfl fun i hi ↦ by
              have hpos : 1 ≤ (O i).card := (Finset.mem_filter.mp hi).2.card_pos
              have hle := hcard_le1 i
              omega
        _ = nonEmptyIdx.card := by simp
    have h2 : ∑ i ∈ emptyIdx, (O i).card = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hi).2, Finset.card_empty]
    have hsum_split : (∑ i ∈ nonEmptyIdx, (O i).card) + (∑ i ∈ emptyIdx, (O i).card) =
        ∑ i : Fin k', (O i).card :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k' ↦ (O i).Nonempty)
        (fun i ↦ (O i).card)
    omega
  have hempty_card : emptyIdx.card = (C0 \ P).card := by
    have hsplit : nonEmptyIdx.card + emptyIdx.card = k' := by
      have hunion : nonEmptyIdx ∪ emptyIdx = Finset.univ := by
        ext i
        simp only [nonEmptyIdx, emptyIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact em _
      have hdisj : Disjoint nonEmptyIdx emptyIdx := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset hPsub, hC0_card]
    omega
  let eEmpty : ↥emptyIdx ≃ ↥(C0 \ P) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hempty_card])
  let c0 : Fin k' → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : (O i).Nonempty then Classical.choose hi
    else (eEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hc0_mem_P : ∀ (i : Fin k') (hi : (O i).Nonempty), c0 i ∈ O i ∧ c0 i ∈ P := by
    intro i hi
    have h1 : c0 i = Classical.choose hi := by simp [c0, hi]
    rw [h1]
    exact ⟨Classical.choose_spec hi, hpart.subset i (Classical.choose_spec hi)⟩
  have hc0_inj : Function.Injective c0 := by
    intro i j hij
    by_cases hi : (O i).Nonempty <;> by_cases hj : (O j).Nonempty
    · have h1 := (hc0_mem_P i hi).1
      have h2 := (hc0_mem_P j hj).1
      rw [hij] at h1
      by_contra hne
      exact Finset.disjoint_left.mp (hpart.disjoint hne) h1 h2
    · exfalso
      have h1 := (hc0_mem_P i hi).2
      have h2 : c0 j ∈ C0 \ P := by
        simp only [c0, hj, ↓reduceDIte]
        exact (eEmpty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩).2
      rw [hij] at h1
      exact (Finset.mem_sdiff.mp h2).2 h1
    · exfalso
      have h1 := (hc0_mem_P j hj).2
      have h2 : c0 i ∈ C0 \ P := by
        simp only [c0, hi, ↓reduceDIte]
        exact (eEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
      rw [← hij] at h1
      exact (Finset.mem_sdiff.mp h2).2 h1
    · simp only [c0, hi, hj, ↓reduceDIte] at hij
      have hsub := eEmpty.injective (Subtype.ext hij)
      exact congrArg Subtype.val hsub
  have hc0_img : Finset.univ.image c0 = C0 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_cases hi : (O i).Nonempty
      · exact hPsub (hc0_mem_P i hi).2
      · simp only [c0, hi, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp
          (eEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).1
    · rw [Finset.card_image_of_injective _ hc0_inj, Finset.card_univ, Fintype.card_fin, hC0_card]
  obtain ⟨ψ, hψ_fair, hψ_cost⟩ :=
    exists_fairAssignment_of_partition hpart hfairO hc0_inj (Equiv.refl (Fin k'))
  rw [hc0_img] at hψ_fair hψ_cost
  refine ⟨ψ, hψ_fair, ?_⟩
  rw [hψ_cost]
  apply le_antisymm _ (clusteringCost_nonneg _ _)
  rw [clusteringCost_le_iff hk'_pos]
  intro i
  change clusterCost (c0 i) (O i) ≤ 0
  by_cases hi : (O i).Nonempty
  · have hmem : c0 i ∈ O i := (hc0_mem_P i hi).1
    have hsing : O i = {c0 i} := by
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ Finset.card_le_one.mp (hcard_le1 i) z hz (c0 i) hmem, fun hz ↦ hz ▸ hmem⟩
    rw [hsing, clusterCost_singleton, dist_self]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hi, clusterCost_empty]

/-- Randomized candidate center-set list across all sizes `1 ≤ k' ≤ k` for Euclidean space
`ℝ^d`: for `d = 0` emits `[P]`; for `d ≥ 1` combines `zeroCostCandidateSet` with perturbed
distinct tuples from `euclideanCenterListPMF` at perturbation radius
`δ = (ε / (12 * P.card)) * minPairDist P`. -/
noncomputable def euclideanCandidateSetsPMF {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (k : ℕ) (ε : ℝ) : PMF (List (Finset (EuclideanSpace ℝ (Fin d)))) :=
  if hd : 0 < d then
    let δ : ℝ := (ε / (12 * (P.card : ℝ))) * minPairDist P
    let sizes : List ℕ := (List.range k).map (· + 1)
    concatListPMFs <| sizes.map fun k' ↦
      (euclideanCenterListPMF P hP k' (ε / 4)).map fun L ↦
        (if P.card ≤ k' then [zeroCostCandidateSet hd P k'] else []) ++
          L.map fun c ↦ Finset.univ.image (perturbTupleDistinct hd c δ)
  else
    PMF.pure [P]

/-- **Theorem `thm:fpt_approx` algorithm (Euclidean case, `main.tex:732–734, 740–752`)**:
draws candidate center sets via `euclideanCandidateSetsPMF` and returns the best
$(\alpha, \beta)$-fair assignment computed by `fairAssignApprox` with parameter `ε / 4`. -/
noncomputable def fptApproxEuclidean {d ℓ : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (k : ℕ) (group : EuclideanSpace ℝ (Fin d) → Fin ℓ)
    (α β : Fin ℓ → ℝ) (ε : ℝ) :
    PMF (Option (Finset (EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))) :=
  (euclideanCandidateSetsPMF P hP k ε).map (bestFairSolutionOnList P group α β (ε / 4))

/-- Candidate list size bound for `euclideanCandidateSetsPMF`:
at most $k \cdot (2^{\tilde{O}(k / \epsilon^4)} + 1)$. -/
theorem euclideanCandidateSetsPMF_length_asymptotic {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nonempty)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ L ∈ (euclideanCandidateSetsPMF P hP k ε).support,
      (L.length : ℝ) ≤
        (k : ℝ) * ((2 : ℝ) ^ (20000000 * ((k : ℝ) / (ε / 4) ^ 4) *
          Real.log (2000 * (k : ℝ) / (ε / 4))) + 1) := by
  intro L hL
  unfold euclideanCandidateSetsPMF at hL
  split_ifs at hL with hd
  · set ε₀ : ℝ := ε / 4
    have hε₀ : 0 < ε₀ := by positivity
    have hε₁ : ε₀ < 1 := by dsimp only [ε₀]; linarith
    set B : ℝ := (2 : ℝ) ^ (20000000 * ((k : ℝ) / ε₀ ^ 4) * Real.log (2000 * (k : ℝ) / ε₀)) + 1
    have hcomp : ∀ μ ∈ ((List.range k).map (· + 1)).map
        (fun k' ↦ (euclideanCenterListPMF P hP k' ε₀).map fun L₀ ↦
          (if P.card ≤ k' then [zeroCostCandidateSet hd P k'] else []) ++
            L₀.map fun c ↦
              Finset.univ.image (perturbTupleDistinct hd c ((ε / (12 * (P.card : ℝ))) *
                minPairDist P))),
        ∀ L' ∈ μ.support, (L'.length : ℝ) ≤ B := by
      intro μ hμ L' hL'
      simp only [List.mem_map, List.mem_range] at hμ
      rcases hμ with ⟨k', ⟨idx, hidx, rfl⟩, rfl⟩
      simp only [PMF.mem_support_map_iff] at hL'
      rcases hL' with ⟨L₀, hL₀, rfl⟩
      have hpre_le :
          ((if P.card ≤ idx + 1 then [zeroCostCandidateSet hd P (idx + 1)] else []).length : ℝ) ≤
            1 := by split_ifs <;> simp
      have hL₀_le := euclideanCenterListPMF_length_asymptotic P hP (Nat.succ_pos idx) hε₀ hε₁ L₀ hL₀
      have hk'_le : ((idx + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : idx + 1 ≤ k)
      have hexp_le : 20000000 * (((idx + 1 : ℕ) : ℝ) / ε₀ ^ 4) *
            Real.log (2000 * ((idx + 1 : ℕ) : ℝ) / ε₀) ≤
          20000000 * ((k : ℝ) / ε₀ ^ 4) * Real.log (2000 * (k : ℝ) / ε₀) := by
        have h1 : 20000000 * (((idx + 1 : ℕ) : ℝ) / ε₀ ^ 4) ≤ 20000000 * ((k : ℝ) / ε₀ ^ 4) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk'_le (by positivity))
            (by norm_num)
        have h2 : Real.log (2000 * ((idx + 1 : ℕ) : ℝ) / ε₀) ≤
            Real.log (2000 * (k : ℝ) / ε₀) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (by linarith) hε₀.le)
        have hge1 : (1 : ℝ) ≤ 2000 * ((idx + 1 : ℕ) : ℝ) / ε₀ := by
          have : (1 : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos idx
          rw [one_le_div hε₀]; linarith
        exact mul_le_mul h1 h2 (Real.log_nonneg hge1) (by positivity)
      have hpow_mono : (2 : ℝ) ^ (20000000 * (((idx + 1 : ℕ) : ℝ) / ε₀ ^ 4) *
            Real.log (2000 * ((idx + 1 : ℕ) : ℝ) / ε₀)) ≤
          (2 : ℝ) ^ (20000000 * ((k : ℝ) / ε₀ ^ 4) * Real.log (2000 * (k : ℝ) / ε₀)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      rw [List.length_append, List.length_map, Nat.cast_add]
      linarith
    have hcat := concatListPMFs_length_real_le hcomp L hL
    simpa only [List.length_map, List.length_range] using hcat
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hL
    subst hL
    simp only [List.length_singleton, Nat.cast_one]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (20000000 * ((k : ℝ) / (ε / 4) ^ 4) *
        Real.log (2000 * (k : ℝ) / (ε / 4))) := by positivity
    nlinarith

/-- **Theorem `thm:fpt_approx` (Euclidean case, `main.tex:732–734, 740–752`)**:
for any `0 < ε < 1` and feasible FMLkC instance `(P, k, group, α, β)` in $\mathbb{R}^d$ with
nonempty `P`,
1. every returned solution `(C, φ)` in the support of `fptApproxEuclidean` is feasible;
2. with probability at least $1/2$, `fptApproxEuclidean` outputs a feasible solution `(C, φ)` with
   `assignCost P C φ ≤ (1 + ε) * optFMLkCCost P Set.univ k group α β`. -/
theorem fptApproxEuclidean_spec {d ℓ : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) {k : ℕ} (hk : 0 < k)
    (group : EuclideanSpace ℝ (Fin d) → Fin ℓ) (α β : Fin ℓ → ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfeas : ∃ C φ, IsFeasibleFMLkC P Set.univ k group α β C φ) :
    (∀ C φ, some (C, φ) ∈ (fptApproxEuclidean P hP k group α β ε).support →
      IsFeasibleFMLkC P Set.univ k group α β C φ) ∧
    (1 / 2 : ℝ) ≤
      ((fptApproxEuclidean P hP k group α β ε).toOuterMeasure
        {res | ∃ C φ, res = some (C, φ) ∧
          IsFeasibleFMLkC P Set.univ k group α β C φ ∧
          assignCost P C φ ≤ (1 + ε) * optFMLkCCost P Set.univ k group α β}).toReal := by
  classical
  set ε₀ : ℝ := ε / 4
  have hε₀ : 0 < ε₀ := by positivity
  have hε₁ : ε₀ < 1 := by dsimp only [ε₀]; linarith
  set OPT : ℝ := optFMLkCCost P Set.univ k group α β
  have hOPT_nn : 0 ≤ OPT := optFMLkCCost_nonneg hfeas
  have hcand_card : ∀ L ∈ (euclideanCandidateSetsPMF P hP k ε).support,
      ∀ C ∈ L, C.card ≤ k := by
    intro L hL C hCL
    unfold euclideanCandidateSetsPMF at hL
    split_ifs at hL with hd
    · obtain ⟨μ, hμ, L', hL', hCL'⟩ := concatListPMFs_mem_support hL C hCL
      simp only [List.mem_map, List.mem_range] at hμ
      rcases hμ with ⟨k', ⟨idx, hidx, rfl⟩, rfl⟩
      simp only [PMF.mem_support_map_iff] at hL'
      rcases hL' with ⟨L₀, _, rfl⟩
      rcases List.mem_append.mp hCL' with hzero | hpert
      · split_ifs at hzero with hPk
        · simp only [List.mem_singleton] at hzero
          rw [hzero, (zeroCostCandidateSet_spec hd P hPk).2]
          omega
        · cases hzero
      · simp only [List.mem_map] at hpert
        rcases hpert with ⟨c, _, rfl⟩
        exact le_trans Finset.card_image_le (by simp; omega)
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hL
      subst hL
      simp only [List.mem_singleton] at hCL
      have hsub : Subsingleton (EuclideanSpace ℝ (Fin d)) := by
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
        subst hd0
        infer_instance
      have hP1 : P.card = 1 := Finset.card_eq_one.mpr <| by
        rcases hP with ⟨x₀, hx₀⟩
        exact ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y _ ↦ Subsingleton.elim y x₀⟩⟩
      rw [hCL, hP1]
      exact hk
  constructor
  · intro C φ hmem
    simp only [fptApproxEuclidean, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨L, hL, hbest⟩
    obtain ⟨hCL, hfair⟩ := bestFairSolutionOnList_sound hε₀ hbest
    exact isFeasibleFMLkC_iff.mpr ⟨fun _ _ ↦ trivial, hcand_card L hL C hCL, hfair⟩
  · by_cases hd : 0 < d
    · set δ : ℝ := (ε / (12 * (P.card : ℝ))) * minPairDist P
      have hdmin_pos : 0 < minPairDist P := minPairDist_pos P
      have hδ_pos : 0 < δ := by
        have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
        positivity
      by_cases hOPT_small : OPT < minPairDist P
      · obtain ⟨Cstar, φstar, hfeas_star, hcost_lt⟩ := exists_feasible_FMLkC_lt hfeas hOPT_small
        obtain ⟨hP_le_k', ψ, hψ_fair, hψ_cost⟩ :=
          zeroCost_of_lt_minPairDist hd hP hfeas_star hcost_lt
        set k' := Cstar.card
        have hk'_pos : 0 < k' := lt_of_lt_of_le hP.card_pos hP_le_k'
        have hk'_le : k' ≤ k := (isFeasibleFMLkC_iff.mp hfeas_star).2.1
        set C0 := zeroCostCandidateSet hd P k'
        set μ_k' : PMF (List (Finset (EuclideanSpace ℝ (Fin d)))) :=
          (euclideanCenterListPMF P hP k' ε₀).map fun L ↦
            (if P.card ≤ k' then [zeroCostCandidateSet hd P k'] else []) ++
              L.map fun c ↦ Finset.univ.image (perturbTupleDistinct hd c δ)
        have hμ_mem : μ_k' ∈ ((List.range k).map (· + 1)).map
            (fun m ↦ (euclideanCenterListPMF P hP m ε₀).map fun L ↦
              (if P.card ≤ m then [zeroCostCandidateSet hd P m] else []) ++
                L.map fun c ↦ Finset.univ.image (perturbTupleDistinct hd c δ)) := by
          refine List.mem_map.mpr ⟨k', List.mem_map.mpr ⟨k' - 1, List.mem_range.mpr ?_, ?_⟩, rfl⟩
          · omega
          · omega
        have hμ_one : μ_k'.toOuterMeasure {L | ∃ C ∈ L, C = C0} = 1 := by
          dsimp only [μ_k']
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
          intro L _
          exact ⟨C0, List.mem_append_left _ (by simp [C0, hP_le_k']), rfl⟩
        have hcat_one : (1 / 2 : ℝ) ≤
            ((euclideanCandidateSetsPMF P hP k ε).toOuterMeasure {L | ∃ C ∈ L, C = C0}).toReal := by
          have hge := concatListPMFs_exists_ge (Q := fun C ↦ C = C0) hμ_mem
          rw [hμ_one] at hge
          have heq1 : (euclideanCandidateSetsPMF P hP k ε).toOuterMeasure
              {L | ∃ C ∈ L, C = C0} = 1 := by
            unfold euclideanCandidateSetsPMF
            simp only [hd, ↓reduceDIte]
            exact le_antisymm (toOuterMeasure_le_one _ _) hge
          rw [heq1, ENNReal.toReal_one]
          norm_num
        refine le_trans hcat_one (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
        unfold fptApproxEuclidean
        rw [PMF.toOuterMeasure_map_apply]
        refine PMF.toOuterMeasure_mono _ ?_
        rintro L ⟨⟨_, hC0L, rfl⟩, hLsup⟩
        obtain ⟨C, φ, hbest, hCL, hfair, hcost⟩ := bestFairSolutionOnList_le hε₀ hC0L ⟨ψ, hψ_fair⟩
        refine ⟨C, φ, hbest, isFeasibleFMLkC_iff.mpr ⟨fun _ _ ↦ trivial,
          hcand_card L hLsup C hCL, hfair⟩, ?_⟩
        have hopt0 : optFairAssignCost P C0 group α β ≤ 0 :=
          hψ_cost ▸ optFairAssignCost_le hψ_fair
        have hcost0 : assignCost P C φ ≤ 0 :=
          le_trans hcost (mul_nonpos_of_nonneg_of_nonpos (by positivity) hopt0)
        exact le_trans hcost0 (mul_nonneg (by positivity) hOPT_nn)
      · push Not at hOPT_small
        have hOPT_pos : 0 < OPT := lt_of_lt_of_le hdmin_pos hOPT_small
        obtain ⟨Cstar, φstar, hfeas_star, hstar_lt⟩ :=
          exists_feasible_FMLkC_lt hfeas (by nlinarith : OPT < (1 + ε / 12) * OPT)
        obtain ⟨hk'_pos, hk'_le, _, _, hpart, hfairO, hsup_eq⟩ :=
          partition_of_feasible_FMLkC hP hfeas_star
        set k' := Cstar.card
        let e := Cstar.equivFin.symm
        let cOpt : Fin k' → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
        let O : Fin k' → Finset (EuclideanSpace ℝ (Fin d)) :=
          fun i ↦ assignedPoints P φstar (cOpt i)
        have hsup_le_star :
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk'_pos⟩⟩)
              (fun i ↦ optClusterCostEuclid (O i)) ≤ assignCost P Cstar φstar := by
          rw [← hsup_eq hk'_pos, Finset.sup'_le_iff]
          intro i _
          exact le_trans (optClusterCostEuclid_le (O i) (cOpt i))
            (Finset.le_sup' (f := fun j ↦ clusterCost (cOpt j) (O j)) (Finset.mem_univ i))
        have heuc_spec := euclideanCenterListPMF_spec P hP hk'_pos hε₀ hε₁ O hpart
        set Q : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun C ↦
          C.card ≤ k ∧ (∃ ψ, IsFairAssignment P C group α β ψ) ∧
          optFairAssignCost P C group α β ≤ ((1 + ε₀) * (1 + ε / 12) + ε / 12) * OPT
        set μ_k' : PMF (List (Finset (EuclideanSpace ℝ (Fin d)))) :=
          (euclideanCenterListPMF P hP k' ε₀).map fun L ↦
            (if P.card ≤ k' then [zeroCostCandidateSet hd P k'] else []) ++
              L.map fun c ↦ Finset.univ.image (perturbTupleDistinct hd c δ)
        have hμ_mem : μ_k' ∈ ((List.range k).map (· + 1)).map
            (fun m ↦ (euclideanCenterListPMF P hP m ε₀).map fun L ↦
              (if P.card ≤ m then [zeroCostCandidateSet hd P m] else []) ++
                L.map fun c ↦ Finset.univ.image (perturbTupleDistinct hd c δ)) := by
          refine List.mem_map.mpr ⟨k', List.mem_map.mpr ⟨k' - 1, List.mem_range.mpr ?_, ?_⟩, rfl⟩
          · omega
          · omega
        have hμ_ge : (1 / 2 : ℝ) ≤ (μ_k'.toOuterMeasure {L | ∃ C ∈ L, Q C}).toReal := by
          refine le_trans heuc_spec (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
          dsimp only [μ_k']
          rw [PMF.toOuterMeasure_map_apply]
          refine (euclideanCenterListPMF P hP k' ε₀).toOuterMeasure.mono ?_
          rintro L ⟨c, hcL, hcost_le⟩
          set c' := perturbTupleDistinct hd c δ
          refine ⟨Finset.univ.image c',
            List.mem_append_right _ (List.mem_map.mpr ⟨c, hcL, rfl⟩), ?_⟩
          have hc'_inj : Function.Injective c' := perturbTupleDistinct_injective hd c hδ_pos
          have hpert_le := permClusteringCost_perturbTupleDistinct_le hk'_pos hd c O
            (fun i ↦ Finset.card_le_card (hpart.subset i)) hδ_pos
          have hPδ : (P.card : ℝ) * δ ≤ (ε / 12) * OPT := by
            have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
            have h1 : (P.card : ℝ) * δ = (ε / 12) * minPairDist P := by
              dsimp only [δ]; field_simp [hPpos.ne']
            rw [h1]
            exact mul_le_mul_of_nonneg_left hOPT_small (by positivity)
          obtain ⟨π, hπ⟩ := exists_perm_clusteringCost_eq c' O
          obtain ⟨ψ, hψ_fair, hψ_cost⟩ := exists_fairAssignment_of_partition hpart hfairO hc'_inj π
          refine ⟨le_trans Finset.card_image_le (by simpa using hk'_le), ⟨ψ, hψ_fair⟩, ?_⟩
          have h1 : permClusteringCost c O ≤ (1 + ε₀) * ((1 + ε / 12) * OPT) := by
            have ha := mul_le_mul_of_nonneg_left hsup_le_star (by positivity : (0 : ℝ) ≤ 1 + ε₀)
            have hb := mul_le_mul_of_nonneg_left hstar_lt.le (by positivity : (0 : ℝ) ≤ 1 + ε₀)
            linarith
          have h2 : assignCost P (Finset.univ.image c') ψ ≤
              ((1 + ε₀) * (1 + ε / 12) + ε / 12) * OPT := by
            rw [hψ_cost, ← hπ]
            linarith
          exact le_trans (optFairAssignCost_le hψ_fair) h2
        have hcat_ge : (1 / 2 : ℝ) ≤
            ((euclideanCandidateSetsPMF P hP k ε).toOuterMeasure {L | ∃ C ∈ L, Q C}).toReal := by
          unfold euclideanCandidateSetsPMF
          simp only [hd, ↓reduceDIte]
          exact le_trans hμ_ge (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (concatListPMFs_exists_ge hμ_mem))
        refine le_trans hcat_ge (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
        unfold fptApproxEuclidean
        rw [PMF.toOuterMeasure_map_apply]
        refine PMF.toOuterMeasure_mono _ ?_
        rintro L ⟨⟨C₀, hC₀L, _, hex₀, hopt₀⟩, hLsup⟩
        obtain ⟨C, φ, hbest, hCL, hfair, hcost⟩ := bestFairSolutionOnList_le hε₀ hC₀L hex₀
        refine ⟨C, φ, hbest, isFeasibleFMLkC_iff.mpr ⟨fun _ _ ↦ trivial,
          hcand_card L hLsup C hCL, hfair⟩, ?_⟩
        have hprod_le : (1 + ε₀) * ((1 + ε₀) * (1 + ε / 12) + ε / 12) ≤ 1 + ε := by
          dsimp only [ε₀]
          have hε2 : ε ^ 2 ≤ ε := by nlinarith
          have hε3 : ε ^ 3 ≤ ε := by nlinarith
          nlinarith
        calc assignCost P C φ
            ≤ (1 + ε₀) * optFairAssignCost P C₀ group α β := hcost
          _ ≤ (1 + ε₀) * (((1 + ε₀) * (1 + ε / 12) + ε / 12) * OPT) :=
              mul_le_mul_of_nonneg_left hopt₀ (by positivity)
          _ = ((1 + ε₀) * ((1 + ε₀) * (1 + ε / 12) + ε / 12)) * OPT := by ring
          _ ≤ (1 + ε) * OPT := mul_le_mul_of_nonneg_right hprod_le hOPT_nn
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      have hP_card : P.card = 1 := Finset.card_eq_one.mpr <| by
        rcases hP with ⟨x₀, hx₀⟩
        exact ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y _ ↦ Subsingleton.elim y x₀⟩⟩
      have hexP : ∃ ψ, IsFairAssignment P P group α β ψ := by
        rcases hfeas with ⟨C, φ, hCφ⟩
        obtain ⟨_, _, hfair⟩ := isFeasibleFMLkC_iff.mp hCφ
        obtain ⟨hfair_map, _⟩ := isFairAssignment_iff.mp hfair
        rcases hP with ⟨x₀, hx₀⟩
        have hCP : C = P := by
          ext y
          have hCne : C.Nonempty := ⟨φ x₀, hfair_map x₀ hx₀⟩
          rcases hCne with ⟨c₀, hc₀⟩
          constructor
          · intro _; exact Subsingleton.elim x₀ y ▸ hx₀
          · intro _; exact Subsingleton.elim c₀ y ▸ hc₀
        exact ⟨φ, hCP ▸ hfair⟩
      obtain ⟨C, φ, hbest, hCL, hfair, _⟩ :=
        bestFairSolutionOnList_le hε₀ (List.mem_singleton_self P) hexP
      have hcost0 : assignCost P C φ = 0 := by
        apply le_antisymm _ (assignCost_nonneg P C φ)
        rcases C.eq_empty_or_nonempty with rfl | hCne
        · rw [assignCost_empty]
        · rw [assignCost_le_iff hCne]
          intro c _
          rw [assignLoad_eq_sum]
          refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)
          rw [Subsingleton.elim x c, dist_self]
      have hhit : bestFairSolutionOnList P group α β ε₀ [P] ∈
          {res | ∃ C φ, res = some (C, φ) ∧
            IsFeasibleFMLkC P Set.univ k group α β C φ ∧
            assignCost P C φ ≤ (1 + ε) * OPT} := by
        refine ⟨C, φ, hbest, isFeasibleFMLkC_iff.mpr ⟨fun _ _ ↦ trivial, ?_, hfair⟩, ?_⟩
        · simp only [List.mem_singleton] at hCL
          rw [hCL, hP_card]
          exact hk
        · rw [hcost0]
          exact mul_nonneg (by positivity) hOPT_nn
      unfold fptApproxEuclidean euclideanCandidateSetsPMF
      simp only [lt_irrefl 0, ↓reduceDIte]
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
      have hmem : [P] ∈ bestFairSolutionOnList P group α β (ε / 4) ⁻¹'
          {res | ∃ C φ, res = some (C, φ) ∧
            IsFeasibleFMLkC P Set.univ k group α β C φ ∧
            assignCost P C φ ≤ (1 + ε) * OPT} := hhit
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      norm_num

end EuclideanFPTApprox

end Papers.arxiv_2107_09481
