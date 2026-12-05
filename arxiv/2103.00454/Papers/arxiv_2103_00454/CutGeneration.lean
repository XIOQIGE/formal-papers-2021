module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Zomer, Nikola Bešinović, Mathijs M.
   de Weerdt, Rob M. P. Goverde, "The Maintenance Scheduling and Location Choice Problem for
   Railway Rolling Stock", arXiv:2103.00454, https://arxiv.org/abs/2103.00454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.IntegerLShaped
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2103_00454.MinCut
public import Papers.arxiv_2103_00454.ShiftAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Benders Cuts and Cut Generation Procedures for MSLCP

Formalizes combinatorial Logic-Based Benders Decomposition (LBBD) cuts and the four shift-level
cut generation procedures (Naive, Basic Heuristic, Binary Search Heuristic, and Min-Cut with
positive time-unit scaling and fallback) for the Maintenance Scheduling and Location Choice Problem
(MSLCP) under standard Lean axioms.

## Main declarations

- **Benders cuts**: `BendersCut`, `bendersCutSlack`, `satisfiesBendersCut`,
  `MLCPSolution.assignVec`, `cutIndicatorVec`, `bendersCutSlack_eq_binaryUpperExclusionSum`,
  `satisfiesBendersCut_iff_exists_zero`, `satisfiesBendersCut_iff_not_cutIndicatorVec_le`,
  `not_satisfiesBendersCut_iff_forall_one`, `satisfiesBendersCut_of_subset`,
  `satisfiesBendersCut_removeRedundantCuts_iff`, `not_satisfiesBendersCut_of_subset_shiftMaintJobs`,
  `IsSoundBendersCut`, `isSoundBendersCut_of_infeasible_subset`,
  `isSoundBendersCut_of_restrict_eq_top`, `exists_strict_bendersCut_dominance`.
- **Naive & Basic Heuristic**: `naiveCutGen`, `naiveShiftCuts`, `naiveShiftCuts_sound`,
  `basicHeuristicLoop`, `basicHeuristicCut`, `appMinTeams_restrict_basicHeuristicCut_eq_top`,
  `basicHeuristicCut_nonempty_and_exists_sdiff_lt_top`, `basicHeuristicMultiCuts`,
  `basicHeuristicMultiCuts_sound`, `basicHeuristicShiftCuts`, `basicHeuristicShiftCuts_sound`.
- **Binary Search Heuristic**: `halfSplit`, `card_halfSplit`, `card_sdiff_halfSplit`,
  `binarySearchStep`, `binarySearchRun`, `binarySearchSteps`, `binarySearchRun_eq_iterate_step`,
  `binarySearchSteps_le_clog`, `binarySearchCut`, `IsBinarySearchLoopInv`, `binarySearchCut_spec`,
  `binarySearchMultiCuts`, `binarySearchMultiShiftCuts`, `binarySearchShiftCuts`,
  `binarySearchShiftCuts_sound`.
- **Scaling & Min-Cut LBBD**: `APPInstance.scalePos`, `appFeasible_scalePos_iff`,
  `appMinTeams_scalePos`, `shiftScaledRAPPInstance`, `minCutShiftCuts`, `minCutShiftCuts_sound`,
  `irredundantMinCutShiftCuts`, `irredundantMinCutShiftCuts_sound`, `minCutWithFallbackShiftCuts`,
  `minCutWithFallbackShiftCuts_sound`, `exists_shift_cut_generation_witness`.

## Source correspondence

Corresponds to Sections 5.2 and 5.3 (`05_MSLCP.tex`, lines 45–57
and 95–285) of `arXiv:2103.00454v1`:

- `05_MSLCP.tex`, lines 45–57 (``), 95–98 (``),
  and 258–283 (``): `BendersCut`, `bendersCutSlack`,
  `satisfiesBendersCut`, `bendersCutSlack_eq_binaryUpperExclusionSum`,
  `satisfiesBendersCut_removeRedundantCuts_iff`, `IsSoundBendersCut`,
  `isSoundBendersCut_of_infeasible_subset`, `exists_strict_bendersCut_dominance`.
- `05_MSLCP.tex`, lines 102–106 (``): `naiveCutGen`, `naiveShiftCuts`,
  `naiveShiftCuts_sound`.
- `05_MSLCP.tex`, lines 108–130 (``,
  ``): `basicHeuristicLoop`, `basicHeuristicCut`,
  `basicHeuristicMultiCuts`, `basicHeuristicShiftCuts`, `basicHeuristicShiftCuts_sound`.
- `05_MSLCP.tex`, lines 133–171 (``,
  ``): `halfSplit`, `binarySearchStep`,
  `binarySearchRun`, `binarySearchSteps`, `binarySearchCut`, `IsBinarySearchLoopInv`,
  `binarySearchMultiCuts`, `binarySearchShiftCuts`, `binarySearchShiftCuts_sound`.
- `05_MSLCP.tex`, lines 173–284 (``): `APPInstance.scalePos`,
  `appFeasible_scalePos_iff`, `appMinTeams_scalePos`, `shiftScaledRAPPInstance`, `minCutShiftCuts`,
  `irredundantMinCutShiftCuts`, `minCutWithFallbackShiftCuts`, `minCutWithFallbackShiftCuts_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_00454

open Optimization (IsBinary IsBinaryVec binaryUpperExclusionSum)

private lemma not_appMinTeams_eq_top_of_isEmpty {Q : Type*} (appInst : APPInstance Q)
    (Nbar : ℕ) (hEmp : IsEmpty Q) : appMinTeams appInst Nbar ≠ ⊤ :=
  ((appMinTeams_lt_top_iff appInst Nbar).mpr (@APPFeasible.empty Q appInst Nbar hEmp)).ne

/-! ### 1. Combinatorial Benders cuts, exclusion-sum bridge, dominance, and LBBD soundness -/

section BendersCuts

/-- Combinatorial Benders cut for the MLCP master problem: a finite set of excluded jobs. -/
abbrev BendersCut (I K : Type*) (J : I → Type*) : Type _ := Finset (MaintJob I K J)

section CutDefinitions

variable {I L K : Type*} {J : I → Type*}

/-- Left-hand side $\sum_{(i, j, K) \in A} \sum_{k \in K} (1 - x_{ijk})$ of the combinatorial
Benders cut inequality evaluated at an MLCP solution `sol` and job set `A`. -/
def bendersCutSlack (sol : MLCPSolution I L K J) (A : Finset (MaintJob I K J)) : ℝ :=
  ∑ a ∈ A, ∑ k ∈ a.acts, (1 - sol.assign a.unit a.mo k)
lemma bendersCutSlack_def (sol : MLCPSolution I L K J) (A : Finset (MaintJob I K J)) :
    bendersCutSlack sol A = ∑ a ∈ A, ∑ k ∈ a.acts, (1 - sol.assign a.unit a.mo k) := by rfl

/-- Nonnegativity of `bendersCutSlack sol A` whenever `∀ i j k, sol.assign i j k ≤ 1`. -/
theorem bendersCutSlack_nonneg {sol : MLCPSolution I L K J}
    (hLeOne : ∀ i j k, sol.assign i j k ≤ 1) (A : Finset (MaintJob I K J)) :
    0 ≤ bendersCutSlack sol A := by
  rw [bendersCutSlack_def]; exact Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hLeOne a.unit a.mo k)

/-- Subset monotonicity of `bendersCutSlack` whenever `sol.assign i j k ≤ 1`. -/
theorem bendersCutSlack_mono_subset {sol : MLCPSolution I L K J}
    (hLeOne : ∀ i j k, sol.assign i j k ≤ 1) {A₁ A₂ : Finset (MaintJob I K J)} (hSub : A₁ ⊆ A₂) :
    bendersCutSlack sol A₁ ≤ bendersCutSlack sol A₂ := by
  rw [bendersCutSlack_def, bendersCutSlack_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun a _ _ ↦
    Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hLeOne a.unit a.mo k)

/-- Satisfaction of the combinatorial Benders cut inequality `1 ≤ bendersCutSlack sol A`. -/
def satisfiesBendersCut (sol : MLCPSolution I L K J) (A : Finset (MaintJob I K J)) : Prop :=
  1 ≤ bendersCutSlack sol A
lemma satisfiesBendersCut_def (sol : MLCPSolution I L K J) (A : Finset (MaintJob I K J)) :
    satisfiesBendersCut sol A = (1 ≤ bendersCutSlack sol A) := by rfl
@[simp, grind =] lemma satisfiesBendersCut_iff (sol : MLCPSolution I L K J)
    (A : Finset (MaintJob I K J)) : satisfiesBendersCut sol A ↔ 1 ≤ bendersCutSlack sol A := by rfl

/-- Flattened assignment vector `((i, j), k) ↦ sol.assign i j k` on `(Σ i : I, J i) × K`. -/
def MLCPSolution.assignVec (sol : MLCPSolution I L K J) : (Σ i : I, J i) × K → ℝ :=
  fun p ↦ sol.assign p.1.1 p.1.2 p.2
lemma MLCPSolution.assignVec_def (sol : MLCPSolution I L K J) :
    sol.assignVec = fun p : (Σ i : I, J i) × K ↦ sol.assign p.1.1 p.1.2 p.2 := by rfl
@[simp, grind =] lemma MLCPSolution.assignVec_apply (sol : MLCPSolution I L K J)
    (p : (Σ i : I, J i) × K) : sol.assignVec p = sol.assign p.1.1 p.1.2 p.2 := by rfl

/-- When all assignment entries of `sol` are binary, `sol.assignVec` is a binary vector. -/
theorem MLCPSolution.isBinaryVec_assignVec {sol : MLCPSolution I L K J}
    (hBin : ∀ i j k, IsBinary (sol.assign i j k)) : IsBinaryVec sol.assignVec := by
  intro p; rw [MLCPSolution.assignVec_apply]; exact hBin p.1.1 p.1.2 p.2

/-- Binary indicator vector on `(Σ i : I, J i) × K` of a cut `A`, equal to `1` on coordinates
`((a.unit, a.mo), k)` with `a ∈ A` and `k ∈ a.acts`, and `0` otherwise. -/
noncomputable def cutIndicatorVec (A : Finset (MaintJob I K J)) : (Σ i : I, J i) × K → ℝ :=
  fun p ↦ @ite ℝ (∃ a ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = p.1 ∧ p.2 ∈ a.acts)
    (Classical.propDecidable _) 1 0
lemma cutIndicatorVec_def (A : Finset (MaintJob I K J)) :
    cutIndicatorVec A = fun p : (Σ i : I, J i) × K ↦
      @ite ℝ (∃ a ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = p.1 ∧ p.2 ∈ a.acts)
        (Classical.propDecidable _) 1 0 := by rfl
@[simp, grind =] lemma cutIndicatorVec_apply (A : Finset (MaintJob I K J))
    (p : (Σ i : I, J i) × K) :
    cutIndicatorVec A p = @ite ℝ (∃ a ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = p.1 ∧ p.2 ∈ a.acts)
      (Classical.propDecidable _) 1 0 := by rfl

/-- For every job set `A`, `cutIndicatorVec A` is a binary vector in `{0, 1}^((Σ i, J i) × K)`. -/
theorem isBinaryVec_cutIndicatorVec (A : Finset (MaintJob I K J)) :
    IsBinaryVec (cutIndicatorVec A) := fun p ↦ by
  rw [cutIndicatorVec_apply]; split_ifs; exacts [Optimization.isBinary_one,
    Optimization.isBinary_zero]

/-- Bridge to `PaperLib`: when distinct jobs in `A` occupy distinct `(unit, mo)` pairs,
`bendersCutSlack sol A = Optimization.binaryUpperExclusionSum (cutIndicatorVec A) sol.assignVec`. -/
theorem bendersCutSlack_eq_binaryUpperExclusionSum [Fintype I] [Fintype K] [∀ i, Fintype (J i)]
    (sol : MLCPSolution I L K J) (A : Finset (MaintJob I K J))
    (hUnique : ∀ a ∈ A, ∀ b ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = ⟨b.unit, b.mo⟩ → a = b) :
    bendersCutSlack sol A = binaryUpperExclusionSum (cutIndicatorVec A) sol.assignVec := by
  classical
  let fiber : MaintJob I K J → Finset ((Σ i : I, J i) × K) := fun a ↦
    a.acts.map ⟨fun k ↦ (⟨a.unit, a.mo⟩, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hDisj : (A : Set (MaintJob I K J)).PairwiseDisjoint fiber := by
    intro a ha b hb hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
    rcases Finset.mem_map.mp hpa with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hpb with ⟨_, _, hEq⟩
    exact hab (hUnique a ha b hb (Prod.mk.inj hEq).1.symm)
  have hMemBiUnion : ∀ p : (Σ i : I, J i) × K, p ∈ A.biUnion fiber ↔
      ∃ a ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = p.1 ∧ p.2 ∈ a.acts := by
    intro p; rw [Finset.mem_biUnion]
    refine ⟨fun ⟨a, ha, hp⟩ ↦ ?_, fun ⟨a, ha, hsig, hk⟩ ↦
      ⟨a, ha, Finset.mem_map.mpr ⟨p.2, hk, Prod.ext hsig rfl⟩⟩⟩
    rcases Finset.mem_map.mp hp with ⟨k, hk, rfl⟩; exact ⟨a, ha, rfl, hk⟩
  have hLhs : bendersCutSlack sol A = ∑ p ∈ A.biUnion fiber, (1 - sol.assignVec p) := by
    rw [Finset.sum_biUnion hDisj, bendersCutSlack_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by
      change 1 - sol.assign a.unit a.mo k = 1 - sol.assignVec (⟨a.unit, a.mo⟩, k)
      rw [MLCPSolution.assignVec_apply]
  rw [hLhs, Optimization.binaryUpperExclusionSum_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMemBiUnion, cutIndicatorVec_apply,
    ite_eq_left_iff, zero_ne_one, imp_false, not_not]

/-- Logical characterization on binary assignments: `satisfiesBendersCut sol A` holds iff some
activity `k ∈ a.acts` of some `a ∈ A` has value `0`. -/
theorem satisfiesBendersCut_iff_exists_zero {sol : MLCPSolution I L K J}
    (hBin : ∀ i j k, IsBinary (sol.assign i j k)) (A : Finset (MaintJob I K J)) :
    satisfiesBendersCut sol A ↔ ∃ a ∈ A, ∃ k ∈ a.acts, sol.assign a.unit a.mo k = 0 := by
  rw [satisfiesBendersCut_iff, bendersCutSlack_def]; constructor
  · intro hGe; by_contra hNone; push Not at hNone
    have hZero : ∑ a ∈ A, ∑ k ∈ a.acts, (1 - sol.assign a.unit a.mo k) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun k hk ↦ by
        rw [(hBin a.unit a.mo k).eq_one_of_ne_zero (hNone a ha k hk), sub_self]
    linarith
  · rintro ⟨a, ha, k, hk, h0⟩
    have hInner : 1 ≤ ∑ k' ∈ a.acts, (1 - sol.assign a.unit a.mo k') :=
      calc (1 : ℝ) = 1 - sol.assign a.unit a.mo k := by rw [h0, sub_zero]
        _ ≤ ∑ k' ∈ a.acts, (1 - sol.assign a.unit a.mo k') :=
          Finset.single_le_sum (fun k' _ ↦ sub_nonneg.mpr (hBin a.unit a.mo k').le_one) hk
    exact hInner.trans <| Finset.single_le_sum
      (fun a' _ ↦ Finset.sum_nonneg fun k' _ ↦ sub_nonneg.mpr (hBin a'.unit a'.mo k').le_one) ha

/-- Coordinatewise dominance characterization: for binary `sol.assign`, `satisfiesBendersCut sol A`
holds iff `¬ (cutIndicatorVec A ≤ sol.assignVec)`. -/
theorem satisfiesBendersCut_iff_not_cutIndicatorVec_le {sol : MLCPSolution I L K J}
    (hBin : ∀ i j k, IsBinary (sol.assign i j k)) (A : Finset (MaintJob I K J)) :
    satisfiesBendersCut sol A ↔ ¬ (cutIndicatorVec A ≤ sol.assignVec) := by
  rw [satisfiesBendersCut_iff_exists_zero hBin]; constructor
  · rintro ⟨a, ha, k, hk, h0⟩ hLe
    have h1 := hLe (⟨a.unit, a.mo⟩, k)
    rw [cutIndicatorVec_apply, ite_eq_left ⟨a, ha, rfl, hk⟩, MLCPSolution.assignVec_apply, h0]
      at h1
    linarith
  · intro hNotLe; by_contra hNo; push Not at hNo; refine hNotLe fun p ↦ ?_
    rw [cutIndicatorVec_apply, MLCPSolution.assignVec_apply]; split_ifs with hp
    · rcases hp with ⟨a, ha, hsig, hk⟩; rcases p with ⟨⟨i, j⟩, k'⟩
      dsimp only at hsig hk ⊢; cases hsig
      rw [(hBin a.unit a.mo k').eq_one_of_ne_zero (hNo a ha k' hk)]
    · exact (hBin p.1.1 p.1.2 p.2).nonneg

/-- Negated logical characterization on binary assignments: `sol` violates cut `A` iff every
activity `k ∈ a.acts` of every job `a ∈ A` is assigned (`sol.assign a.unit a.mo k = 1`). -/
theorem not_satisfiesBendersCut_iff_forall_one {sol : MLCPSolution I L K J}
    (hBin : ∀ i j k, IsBinary (sol.assign i j k)) (A : Finset (MaintJob I K J)) :
    ¬ satisfiesBendersCut sol A ↔ ∀ a ∈ A, ∀ k ∈ a.acts, sol.assign a.unit a.mo k = 1 := by
  rw [satisfiesBendersCut_iff_exists_zero hBin]; push Not
  exact forall₂_congr fun a _ ↦ forall₂_congr fun k _ ↦
    ⟨(hBin a.unit a.mo k).eq_one_of_ne_zero, fun h1 h0 ↦ by linarith⟩

/-- Subset cut dominance on binary assignments: `A₁ ⊆ A₂` implies `satisfiesBendersCut`
monotonicity. -/
theorem satisfiesBendersCut_of_subset {sol : MLCPSolution I L K J}
    (hBin : ∀ i j k, IsBinary (sol.assign i j k))
    {A₁ A₂ : Finset (MaintJob I K J)} (hSub : A₁ ⊆ A₂) (hSat : satisfiesBendersCut sol A₁) :
    satisfiesBendersCut sol A₂ := by
  rw [satisfiesBendersCut_iff] at hSat ⊢
  exact hSat.trans (bendersCutSlack_mono_subset (fun i j k ↦ (hBin i j k).le_one) hSub)

/-- Equivalence of `removeRedundantCuts` for combinatorial Benders cuts on binary assignments. -/
theorem satisfiesBendersCut_removeRedundantCuts_iff [DecidableEq (MaintJob I K J)]
    {sol : MLCPSolution I L K J} (hBin : ∀ i j k, IsBinary (sol.assign i j k))
    (C : List (Finset (MaintJob I K J))) :
    (∀ A ∈ removeRedundantCuts C, satisfiesBendersCut sol A) ↔
      (∀ A ∈ C, satisfiesBendersCut sol A) := by
  refine ⟨fun hIrred A hA ↦ ?_, fun hAll A hA ↦ hAll A (mem_removeRedundantCuts_mem hA)⟩
  obtain ⟨A', hA'Mem, hSub⟩ := forall_mem_exists_subset_removeRedundantCuts C A hA
  exact satisfiesBendersCut_of_subset hBin hSub (hIrred A' hA'Mem)

section ShiftSelfCutoff
variable [Fintype I] [Fintype K] [∀ i, Fintype (J i)]

/-- Self-evaluation on shift maintenance jobs: `A ⊆ shiftMaintJobs inst sol s` gives slack `0`. -/
theorem bendersCutSlack_eq_zero_of_subset_shiftMaintJobs {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J} {s : MaintenanceShift L} {A : Finset (MaintJob I K J)}
    (hSub : A ⊆ shiftMaintJobs inst sol s) : bendersCutSlack sol A = 0 := by
  rw [bendersCutSlack_def]; refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  have hActs := ((mem_shiftMaintJobs_iff inst sol s a).mp (hSub ha)).1
  rw [hActs, MLCPSolution.mem_assignedActs_iff] at hk; rw [hk, sub_self]

/-- Self-cutoff property: any subset `A ⊆ shiftMaintJobs inst sol s` cuts off `sol`. -/
theorem not_satisfiesBendersCut_of_subset_shiftMaintJobs {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J} {s : MaintenanceShift L} {A : Finset (MaintJob I K J)}
    (hSub : A ⊆ shiftMaintJobs inst sol s) : ¬ satisfiesBendersCut sol A := by
  rw [satisfiesBendersCut_iff, bendersCutSlack_eq_zero_of_subset_shiftMaintJobs hSub]; norm_num

section Soundness
variable [Fintype L]

/-- Soundness of a combinatorial Benders cut `A` for the MSLCP over shift set `S` and team budget
`Nbar`: every MLCP-feasible `sol'` with `Nbar`-team APP-feasible shifts on `S` satisfies `A`. -/
def IsSoundBendersCut (inst : MLCPInstance I L K J) (S : Finset (MaintenanceShift L))
    (Nbar : ℕ) (A : Finset (MaintJob I K J)) : Prop :=
  ∀ (sol' : MLCPSolution I L K J) (hfeas' : IsMLCPFeasible inst sol'),
    (∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol' hfeas' s) Nbar) → satisfiesBendersCut sol' A
lemma isSoundBendersCut_def (inst : MLCPInstance I L K J) (S : Finset (MaintenanceShift L))
    (Nbar : ℕ) (A : Finset (MaintJob I K J)) :
    IsSoundBendersCut inst S Nbar A =
      (∀ (sol' : MLCPSolution I L K J) (hfeas' : IsMLCPFeasible inst sol'),
        (∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol' hfeas' s) Nbar) →
          satisfiesBendersCut sol' A) := by rfl
@[grind =] lemma isSoundBendersCut_iff (inst : MLCPInstance I L K J)
    (S : Finset (MaintenanceShift L)) (Nbar : ℕ) (A : Finset (MaintJob I K J)) :
    IsSoundBendersCut inst S Nbar A ↔
      ∀ (sol' : MLCPSolution I L K J) (hfeas' : IsMLCPFeasible inst sol'),
        (∀ s ∈ S, APPFeasible (shiftAPPInstance inst sol' hfeas' s) Nbar) →
          satisfiesBendersCut sol' A := by rfl

/-- Main LBBD cut soundness theorem: if `sol` is MLCP-feasible, `s ∈ S`, `A ⊆ shiftMaintJobs inst
sol s`, and `jobSetAPPInstance A` is infeasible for `Nbar` teams, then `A` is a sound Benders cut
for `(inst, S, Nbar)` and cuts off `sol`. -/
theorem isSoundBendersCut_of_infeasible_subset {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst sol)
    {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L} (hs : s ∈ S) {Nbar : ℕ}
    {A : Finset (MaintJob I K J)} (hSub : A ⊆ shiftMaintJobs inst sol s)
    (hInfeas : ¬ APPFeasible
      (inst.jobSetAPPInstance A ((isValidJobSet_shiftMaintJobs inst sol hfeas s).mono hSub))
      Nbar) :
    IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  refine ⟨fun sol' hfeas' hAllAPP ↦ ?_, not_satisfiesBendersCut_of_subset_shiftMaintJobs hSub⟩
  by_contra hViol
  have hAllOne := (not_satisfiesBendersCut_iff_forall_one hfeas'.assignBin A).mp hViol
  have hUnique : ∀ a ∈ A, ∀ b ∈ A, (⟨a.unit, a.mo⟩ : Σ i, J i) = ⟨b.unit, b.mo⟩ → a = b :=
    fun a ha b hb hsig ↦ eq_of_mem_shiftMaintJobs_of_sigma_eq (hSub ha) (hSub hb) hsig
  have hDom : ∀ a ∈ A, ∃ b ∈ shiftMaintJobs inst sol' s,
      (⟨b.unit, b.mo⟩ : Σ i, J i) = ⟨a.unit, a.mo⟩ ∧ a.acts ⊆ b.acts := by
    intro a ha; obtain ⟨_, hActsNe, hShift⟩ := (mem_shiftMaintJobs_iff inst sol s a).mp (hSub ha)
    have hActsSub : a.acts ⊆ sol'.assignedActs a.unit a.mo := fun k hk ↦
      (sol'.mem_assignedActs_iff a.unit a.mo k).mpr (hAllOne a ha k hk)
    refine ⟨⟨a.unit, a.mo, sol'.assignedActs a.unit a.mo⟩, ?_, rfl, hActsSub⟩
    rw [mem_shiftMaintJobs_iff]; exact ⟨rfl, hActsNe.mono hActsSub, hShift⟩
  have hShiftFeas : APPFeasible (inst.jobSetAPPInstance (shiftMaintJobs inst sol' s)
      (isValidJobSet_shiftMaintJobs inst sol' hfeas' s)) Nbar := by
    rw [← shiftAPPInstance_def]; exact hAllAPP s hs
  exact hInfeas (hShiftFeas.of_jobSet_dominates
    ((isValidJobSet_shiftMaintJobs inst sol hfeas s).mono hSub)
    (isValidJobSet_shiftMaintJobs inst sol' hfeas' s) hUnique hDom)

/-- Subtype-restriction form of LBBD cut soundness: any subset `S_sub` of `shiftMaintJobs` with
`appMinTeams = ⊤` maps via `Subtype.val` to a nonempty sound LBBD cut cutting off `sol`. -/
theorem isSoundBendersCut_of_restrict_eq_top {inst : MLCPInstance I L K J}
    {sol : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst sol)
    {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L} (hs : s ∈ S) {Nbar : ℕ}
    (S_sub : Finset (shiftMaintJobs inst sol s))
    (hTop : appMinTeams ((shiftAPPInstance inst sol hfeas s).restrict S_sub) Nbar = ⊤) :
    let A : Finset (MaintJob I K J) := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
    A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
      IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  intro A
  have hSub : A ⊆ shiftMaintJobs inst sol s := fun a ha ↦ by
    rcases Finset.mem_map.mp ha with ⟨q, _, rfl⟩; exact q.2
  have hNotRestrict : ¬ APPFeasible ((shiftAPPInstance inst sol hfeas s).restrict S_sub) Nbar :=
    (appMinTeams_eq_top_iff _ Nbar).mp hTop
  have hNe : A.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hIsEmp : IsEmpty S_sub := ⟨fun q ↦ by
      have hMemA : q.1.1 ∈ A := Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩
      rw [hEmp] at hMemA; exact Finset.notMem_empty _ hMemA⟩
    exact not_appMinTeams_eq_top_of_isEmpty _ Nbar hIsEmp hTop
  have hNotJobSet : ¬ APPFeasible
      (inst.jobSetAPPInstance A ((isValidJobSet_shiftMaintJobs inst sol hfeas s).mono hSub))
      Nbar := by
    rw [shiftAPPInstance_def, appFeasible_restrict_iff_jobSetAPPInstance inst
      (shiftMaintJobs inst sol s) (isValidJobSet_shiftMaintJobs inst sol hfeas s) S_sub
      ((isValidJobSet_shiftMaintJobs inst sol hfeas s).mono hSub) Nbar] at hNotRestrict
    exact hNotRestrict
  obtain ⟨hSound, hCut⟩ := isSoundBendersCut_of_infeasible_subset hfeas hs hSub hNotJobSet
  exact ⟨hNe, hSub, hSound, hCut⟩

end Soundness
end ShiftSelfCutoff
end CutDefinitions

private noncomputable def demoDaytimeInst (n : ℕ) (d : ℝ) (hd : 0 < d) (_hd2 : d ≤ 2) :
    MLCPInstance (Fin n) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) where
  horizon := 24; loc _ _ := 0; dur _ := d; maxInterval _ := 24; initElapsed _ _ := 0
  startTime _ j := if j = 0 then 8 else 20
  endTime _ j := if j = 0 then 10 else 22
  δD := MLCPInstance.defaultDayStart; δN := MLCPInstance.defaultNightStart
  maxDayLocs := 1; eps := 1 / 1000
  hHorizonPos := by norm_num
  hWindow _ j := by fin_cases j <;> norm_num
  hShift := MLCPInstance.defaultShift_valid
  hDurPos _ := hd
  hMaxIntPos _ := by norm_num
  hEpsPos := by norm_num

private lemma demoDaytimeInst_feasible {n : ℕ} {d : ℝ} {hd : 0 < d} (hd2 : d ≤ 2)
    (pickMO : Fin n → Fin 2) :
    let inst := demoDaytimeInst n d hd hd2
    let sol : MLCPSolution (Fin n) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
      { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
        assign := fun i j _ ↦ if j = pickMO i then 1 else 0 }
    IsMLCPFeasible inst sol := by
  intro inst sol
  refine ⟨fun _ ↦ Optimization.isBinary_one, fun _ ↦ Optimization.isBinary_one,
    fun _ _ _ ↦ by dsimp only [sol]; split_ifs; exacts [Optimization.isBinary_one,
      Optimization.isBinary_zero],
    by simp [sol, inst, demoDaytimeInst],
    fun i j ↦ by
      rw [Fin.sum_univ_one]; dsimp only [sol, inst, demoDaytimeInst]
      fin_cases j <;> split_ifs <;> norm_num <;> linarith,
    fun i j _ ↦ by
      dsimp only [sol]; split_ifs
      · linarith
      · linarith [inst.dayIndicator_nonneg i j, inst.one_sub_dayIndicator_nonneg i j],
    fun i k ↦ by
      fin_cases k
      have hmem : pickMO i ∈ inst.initialWindow i 0 := by
        rw [MLCPInstance.mem_initialWindow_iff]; cases h : pickMO i using Fin.cases with
        | zero => norm_num [inst, demoDaytimeInst]
        | succ m => obtain rfl : m = 0 := Subsingleton.elim m 0; norm_num [inst, demoDaytimeInst]
      simpa [sol] using Finset.single_le_sum (f := fun p ↦ sol.assign i p 0)
        (fun p _ ↦ by dsimp only [sol]; split_ifs <;> norm_num) hmem,
    fun i j _ hhor ↦ by fin_cases j <;> simp [inst, demoDaytimeInst] at hhor <;> linarith⟩

private lemma demoDaytimeInst_moShift_zero {n : ℕ} {d : ℝ} {hd : 0 < d} (hd2 : d ≤ 2) (i : Fin n) :
    (demoDaytimeInst n d hd hd2).isDaytimeMO i 0 ∧
      (demoDaytimeInst n d hd hd2).moShift i 0 = ⟨0, .daytime, 0⟩ := by
  let inst := demoDaytimeInst n d hd hd2
  have hday : inst.isDaytimeMO i 0 := by
    rw [MLCPInstance.isDaytimeMO_iff]; change (7 : ℝ) ≤ mod24 10 ∧ mod24 10 < 19
    rw [mod24_eq_of_mem_Ico ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨hday, ?_⟩; ext
  · simp [MLCPInstance.moShift_loc, demoDaytimeInst]
  · exact (inst.moShift_window_eq_daytime_iff i 0).mpr hday
  · rw [MLCPInstance.moShift_refDay, inst.moRefDay_of_daytime hday]
    exact Int.floor_eq_iff.mpr ⟨by norm_num [inst, demoDaytimeInst],
      by norm_num [inst, demoDaytimeInst]⟩

/-- Strict cut dominance witness: a 3-unit MLCP instance `inst`, three jobs `{a₁, a₂} ⊂ {a₁, a₂,
a₃}` forming 1-team APP-infeasible sound LBBD cuts, and an MLCP-feasible `sol` satisfying
`{a₁, a₂, a₃}` while violating `{a₁, a₂}`. -/
theorem exists_strict_bendersCut_dominance :
    ∃ (inst : MLCPInstance (Fin 3) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (sol : MLCPSolution (Fin 3) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (a₁ a₂ a₃ : MaintJob (Fin 3) (Fin 1) (fun _ ↦ Fin 2)),
      let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
      IsMLCPFeasible inst sol ∧ ({a₁, a₂} : Finset _) ⊂ ({a₁, a₂, a₃} : Finset _) ∧
      IsSoundBendersCut inst {s} 1 {a₁, a₂} ∧ IsSoundBendersCut inst {s} 1 {a₁, a₂, a₃} ∧
      satisfiesBendersCut sol {a₁, a₂, a₃} ∧ ¬ satisfiesBendersCut sol {a₁, a₂} := by
  have hd : (0 : ℝ) < 2 := by norm_num
  let inst := demoDaytimeInst 3 2 hd le_rfl; let pick : Fin 3 → Fin 2 := ![0, 0, 1]
  let solFull : MLCPSolution (Fin 3) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1, assign := fun _ j _ ↦ if j = 0 then 1 else 0 }
  let sol : MLCPSolution (Fin 3) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1,
      assign := fun i j _ ↦ if j = pick i then 1 else 0 }
  have hfeasFull : IsMLCPFeasible inst solFull := demoDaytimeInst_feasible le_rfl (fun _ ↦ 0)
  have hfeas : IsMLCPFeasible inst sol := demoDaytimeInst_feasible le_rfl pick
  let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
  let a₁ : MaintJob (Fin 3) (Fin 1) (fun _ ↦ Fin 2) := ⟨0, 0, {0}⟩
  let a₂ : MaintJob (Fin 3) (Fin 1) (fun _ ↦ Fin 2) := ⟨1, 0, {0}⟩
  let a₃ : MaintJob (Fin 3) (Fin 1) (fun _ ↦ Fin 2) := ⟨2, 0, {0}⟩
  have hMemFull : ({a₁, a₂, a₃} : Finset _) ⊆ shiftMaintJobs inst solFull s := fun x hx ↦ by
    have hacts0 : ∀ i : Fin 3, solFull.assignedActs i 0 = {0} := fun i ↦ by
      ext k; fin_cases k; simp [solFull]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> rw [mem_shiftMaintJobs_iff] <;>
      exact ⟨(hacts0 _).symm, Finset.singleton_nonempty 0,
        (demoDaytimeInst_moShift_zero le_rfl _).2⟩
  have hSub23 : ({a₁, a₂} : Finset _) ⊆ ({a₁, a₂, a₃} : Finset _) := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp
  have hSSub : ({a₁, a₂} : Finset _) ⊂ ({a₁, a₂, a₃} : Finset _) := by
    rw [Finset.ssubset_iff_of_subset hSub23]; refine ⟨a₃, by simp, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by injection h with h0; omega, fun h ↦ by injection h with h0; omega⟩
  have hInfeas12 : ¬ APPFeasible (inst.jobSetAPPInstance {a₁, a₂}
      ((isValidJobSet_shiftMaintJobs inst solFull hfeasFull s).mono
        (hSub23.trans hMemFull))) 1 := by
    rintro ⟨sched, hWin, hDisj⟩
    let q₁ : ({a₁, a₂} : Finset _) := ⟨a₁, by simp⟩
    let q₂ : ({a₁, a₂} : Finset _) := ⟨a₂, by simp⟩
    have hne : q₁ ≠ q₂ := fun h ↦ by injection Subtype.mk.inj h with h0; omega
    have hw₁ := hWin q₁; have hw₂ := hWin q₂
    simp only [Scheduling.isInTimeWindow_iff, MLCPInstance.jobSetAPPInstance_release,
      MLCPInstance.jobSetAPPInstance_deadline, MLCPInstance.jobSetAPPInstance_duration] at hw₁ hw₂
    dsimp only [q₁, q₂, a₁, a₂] at hw₁ hw₂
    rw [inst.moJobRelease_of_daytime (demoDaytimeInst_moShift_zero le_rfl 0).1] at hw₁
    rw [inst.moJobRelease_of_daytime (demoDaytimeInst_moShift_zero le_rfl 1).1] at hw₂
    have hd₁ : inst.jobDuration a₁ = 2 := by simp [a₁, inst, demoDaytimeInst]
    have hd₂ : inst.jobDuration a₂ = 2 := by simp [a₂, inst, demoDaytimeInst]
    change 8 ≤ sched.start q₁ ∧ sched.start q₁ + inst.jobDuration a₁ ≤ 10 at hw₁
    change 8 ≤ sched.start q₂ ∧ sched.start q₂ + inst.jobDuration a₂ ≤ 10 at hw₂
    rcases hDisj q₁ q₂ hne (Subsingleton.elim _ _) with h12 | h21
    · simp only [MLCPInstance.jobSetAPPInstance_duration] at h12; dsimp only [q₁, a₁] at h12
      linarith [hw₁.1, hw₂.2, h12, hd₁, hd₂]
    · simp only [MLCPInstance.jobSetAPPInstance_duration] at h21; dsimp only [q₂, a₂] at h21
      linarith [hw₂.1, hw₁.2, h21, hd₁, hd₂]
  have hInfeas123 : ¬ APPFeasible (inst.jobSetAPPInstance {a₁, a₂, a₃}
      ((isValidJobSet_shiftMaintJobs inst solFull hfeasFull s).mono hMemFull)) 1 :=
    fun hF ↦ hInfeas12 (hF.mono_jobSet hSub23 _ _)
  have hSound12 := (isSoundBendersCut_of_infeasible_subset hfeasFull (Finset.mem_singleton_self s)
    (hSub23.trans hMemFull) hInfeas12).1
  have hSound123 := (isSoundBendersCut_of_infeasible_subset hfeasFull (Finset.mem_singleton_self s)
    hMemFull hInfeas123).1
  have hSat123 : satisfiesBendersCut sol {a₁, a₂, a₃} :=
    (satisfiesBendersCut_iff_exists_zero hfeas.assignBin _).mpr
      ⟨a₃, by simp, 0, by simp [a₃], by simp [sol, pick, a₃]⟩
  have hNotSat12 : ¬ satisfiesBendersCut sol {a₁, a₂} := by
    rw [not_satisfiesBendersCut_iff_forall_one hfeas.assignBin]; intro a ha k _
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> fin_cases k <;> simp [sol, pick, a₁, a₂]
  exact ⟨inst, sol, a₁, a₂, a₃, hfeas, hSSub, hSound12, hSound123, hSat123, hNotSat12⟩

end BendersCuts

/-! ### 2. Naive cut generation (`05_MSLCP.tex`, Section 5.3.1) -/

section NaiveCutGeneration

/-- Naive cut generation on an abstract job set `Q`: returns the singleton cut family `{Q}`. -/
def naiveCutGen {α : Type*} (Q : Finset α) : Finset (Finset α) := {Q}
lemma naiveCutGen_def {α : Type*} (Q : Finset α) : naiveCutGen Q = {Q} := by rfl
@[simp, grind =]
lemma mem_naiveCutGen_iff {α : Type*} {Q A : Finset α} : A ∈ naiveCutGen Q ↔ A = Q := by
  simp [naiveCutGen_def]

/-- `naiveCutGen Q` is always nonempty. -/
theorem naiveCutGen_nonempty {α : Type*} (Q : Finset α) : (naiveCutGen Q).Nonempty := by
  rw [naiveCutGen_def]; exact Finset.singleton_nonempty Q

section ShiftNaive

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype K] [∀ i, Fintype (J i)]

/-- Shift-level naive cut family `{shiftMaintJobs inst sol s}` generated for shift `s`. -/
noncomputable def naiveShiftCuts
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) (s : MaintenanceShift L) :
    Finset (Finset (MaintJob I K J)) := naiveCutGen (shiftMaintJobs inst sol s)
lemma naiveShiftCuts_def
    (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J) (s : MaintenanceShift L) :
    naiveShiftCuts inst sol s = naiveCutGen (shiftMaintJobs inst sol s) := by rfl
@[simp, grind =]
lemma mem_naiveShiftCuts_iff {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    {s : MaintenanceShift L} {A : Finset (MaintJob I K J)} :
    A ∈ naiveShiftCuts inst sol s ↔ A = shiftMaintJobs inst sol s := by
  rw [naiveShiftCuts_def, mem_naiveCutGen_iff]

/-- Soundness of shift-level naive cut generation whenever `appMinTeams = ⊤` on `s ∈ S`. -/
theorem naiveShiftCuts_sound [Fintype L]
    {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst sol)
    {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L} (hs : s ∈ S) {Nbar : ℕ}
    (hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤) :
    (naiveShiftCuts inst sol s).Nonempty ∧ ∀ A ∈ naiveShiftCuts inst sol s,
      A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
        IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  refine ⟨by rw [naiveShiftCuts_def]; exact naiveCutGen_nonempty _, fun A hA ↦ ?_⟩
  rw [mem_naiveShiftCuts_iff] at hA; subst hA
  have hNe : (shiftMaintJobs inst sol s).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hIsEmp : IsEmpty (shiftMaintJobs inst sol s) := ⟨fun q ↦ by
      have hq : q.1 ∈ (∅ : Finset (MaintJob I K J)) := hEmp ▸ q.2
      exact Finset.notMem_empty _ hq⟩
    exact not_appMinTeams_eq_top_of_isEmpty _ Nbar hIsEmp hTop
  have hInfeas : ¬ APPFeasible (shiftAPPInstance inst sol hfeas s) Nbar :=
    (appMinTeams_eq_top_iff _ Nbar).mp hTop
  have hSound := isSoundBendersCut_of_infeasible_subset hfeas hs Finset.Subset.rfl
    (by rwa [← shiftAPPInstance_def])
  exact ⟨hNe, Finset.Subset.rfl, hSound.1, hSound.2⟩

end ShiftNaive
end NaiveCutGeneration

/-! ### 3. Basic Heuristic cut generation (`05_MSLCP.tex`, Section 5.3.2) -/

section BasicHeuristicCutGeneration

private lemma appMinTeams_restrict_empty_lt_top {α : Type*} (appInst : APPInstance α) (Nbar : ℕ) :
    appMinTeams (appInst.restrict ∅) Nbar < ⊤ := by
  have hIsEmp : IsEmpty (↥(∅ : Finset α)) := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
  exact (appMinTeams_lt_top_iff _ Nbar).mpr (@APPFeasible.empty _ (appInst.restrict ∅) Nbar hIsEmp)

section BasicAlpha

variable {α : Type*} [DecidableEq α]

/-- Tail-recursive loop of the Basic Heuristic cut generation procedure: inserts candidate jobs
from `rem` into `acc` while `appMinTeams (appInst.restrict acc) Nbar < ⊤`. -/
noncomputable def basicHeuristicLoop (appInst : APPInstance α) (Nbar : ℕ) (acc : Finset α) :
    List α → Finset α
  | [] => acc
  | q :: qs => @ite (Finset α) (appMinTeams (appInst.restrict acc) Nbar < ⊤)
      (Classical.propDecidable _) (basicHeuristicLoop appInst Nbar (insert q acc) qs) acc
@[simp, grind =]
lemma basicHeuristicLoop_nil (appInst : APPInstance α) (Nbar : ℕ) (acc : Finset α) :
    basicHeuristicLoop appInst Nbar acc [] = acc := by rfl
lemma basicHeuristicLoop_cons (appInst : APPInstance α) (Nbar : ℕ) (acc : Finset α)
    (q : α) (qs : List α) : basicHeuristicLoop appInst Nbar acc (q :: qs) =
      @ite (Finset α) (appMinTeams (appInst.restrict acc) Nbar < ⊤) (Classical.propDecidable _)
        (basicHeuristicLoop appInst Nbar (insert q acc) qs) acc := by rfl

private lemma basicHeuristicLoop_of_not_lt_top {appInst : APPInstance α} {Nbar : ℕ} {acc : Finset α}
    (hNotLt : ¬ appMinTeams (appInst.restrict acc) Nbar < ⊤) (rem : List α) :
    basicHeuristicLoop appInst Nbar acc rem = acc := by
  cases rem with
  | nil => rw [basicHeuristicLoop_nil]
  | cons q qs => rw [basicHeuristicLoop_cons, ite_eq_right hNotLt]

private lemma basicHeuristicLoop_subset_union (appInst : APPInstance α) (Nbar : ℕ)
    (acc : Finset α) (rem : List α) : acc ⊆ basicHeuristicLoop appInst Nbar acc rem ∧
      basicHeuristicLoop appInst Nbar acc rem ⊆ acc ∪ rem.toFinset := by
  induction rem generalizing acc with
  | nil => simp
  | cons q qs ih =>
    rw [basicHeuristicLoop_cons]
    by_cases hlt : appMinTeams (appInst.restrict acc) Nbar < ⊤
    · rw [ite_eq_left hlt]; obtain ⟨h1, h2⟩ := ih (insert q acc)
      refine ⟨(Finset.subset_insert q acc).trans h1, h2.trans fun x hx ↦ ?_⟩
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hx ⊢
      rcases hx with (rfl | hxAcc) | hxQs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxAcc
      · exact Or.inr (Or.inr hxQs)
    · rw [ite_eq_right hlt]; exact ⟨Finset.Subset.rfl, Finset.subset_union_left⟩

private lemma insert_union_toFinset_eq (q : α) (acc : Finset α) (qs : List α) :
    insert q acc ∪ qs.toFinset = acc ∪ (q :: qs).toFinset := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto

private lemma basicHeuristicLoop_eq_top_of_union_eq_top (appInst : APPInstance α) (Nbar : ℕ)
    (acc : Finset α) (rem : List α)
    (hTop : appMinTeams (appInst.restrict (acc ∪ rem.toFinset)) Nbar = ⊤) :
    appMinTeams (appInst.restrict (basicHeuristicLoop appInst Nbar acc rem)) Nbar = ⊤ := by
  induction rem generalizing acc with
  | nil => rw [List.toFinset_nil, Finset.union_empty] at hTop; rwa [basicHeuristicLoop_nil]
  | cons q qs ih =>
    rw [basicHeuristicLoop_cons]
    by_cases hlt : appMinTeams (appInst.restrict acc) Nbar < ⊤
    · rw [ite_eq_left hlt]; exact ih (insert q acc) (by rwa [insert_union_toFinset_eq])
    · rw [ite_eq_right hlt]; exact not_ne_iff.mp (mt WithTop.lt_top_iff_ne_top.mpr hlt)

private lemma basicHeuristicLoop_critical_step (appInst : APPInstance α) (Nbar : ℕ)
    (acc : Finset α) (rem : List α) (hLt : appMinTeams (appInst.restrict acc) Nbar < ⊤)
    (hTop : appMinTeams (appInst.restrict (acc ∪ rem.toFinset)) Nbar = ⊤) :
    (basicHeuristicLoop appInst Nbar acc rem).Nonempty ∧
      ∃ q ∈ basicHeuristicLoop appInst Nbar acc rem,
        appMinTeams (appInst.restrict (basicHeuristicLoop appInst Nbar acc rem \ {q}))
          Nbar < ⊤ := by
  induction rem generalizing acc with
  | nil => rw [List.toFinset_nil, Finset.union_empty] at hTop; exact absurd hTop hLt.ne
  | cons q qs ih =>
    rw [basicHeuristicLoop_cons, ite_eq_left hLt]
    by_cases hNext : appMinTeams (appInst.restrict (insert q acc)) Nbar < ⊤
    · exact ih (insert q acc) hNext (by rwa [insert_union_toFinset_eq])
    · rw [basicHeuristicLoop_of_not_lt_top hNext qs]
      have hqNotMem : q ∉ acc := fun hq ↦ hNext (by rwa [Finset.insert_eq_of_mem hq])
      have hSdiff : insert q acc \ {q} = acc := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne,
          fun hx ↦ ⟨Or.inr hx, fun hEq ↦ hqNotMem (hEq ▸ hx)⟩⟩
      exact ⟨⟨q, Finset.mem_insert_self q acc⟩, q, Finset.mem_insert_self q acc, by rwa [hSdiff]⟩

/-- Basic Heuristic cut generation procedure starting from `∅` along candidate ordering `order`. -/
noncomputable def basicHeuristicCut (appInst : APPInstance α) (Nbar : ℕ) (order : List α) :
    Finset α := basicHeuristicLoop appInst Nbar ∅ order
lemma basicHeuristicCut_def (appInst : APPInstance α) (Nbar : ℕ) (order : List α) :
    basicHeuristicCut appInst Nbar order = basicHeuristicLoop appInst Nbar ∅ order := by rfl

/-- The cut returned by `basicHeuristicCut` is always a subset of `order.toFinset`. -/
theorem basicHeuristicCut_subset (appInst : APPInstance α) (Nbar : ℕ) (order : List α) :
    basicHeuristicCut appInst Nbar order ⊆ order.toFinset := by
  simpa [basicHeuristicCut_def] using (basicHeuristicLoop_subset_union appInst Nbar ∅ order).2

/-- Termination and APP-infeasibility of `basicHeuristicCut` when `order.toFinset` is infeasible. -/
theorem appMinTeams_restrict_basicHeuristicCut_eq_top {appInst : APPInstance α} {Nbar : ℕ}
    {order : List α} (hTop : appMinTeams (appInst.restrict order.toFinset) Nbar = ⊤) :
    appMinTeams (appInst.restrict (basicHeuristicCut appInst Nbar order)) Nbar = ⊤ := by
  rw [basicHeuristicCut_def]
  exact basicHeuristicLoop_eq_top_of_union_eq_top appInst Nbar ∅ order
    (by rwa [Finset.empty_union])

/-- Critical stopping step of `basicHeuristicCut`: whenever `order.toFinset` is APP-infeasible,
the output cut is nonempty and contains the final added job `q` whose removal restores feasibility.
-/
theorem basicHeuristicCut_nonempty_and_exists_sdiff_lt_top {appInst : APPInstance α} {Nbar : ℕ}
    {order : List α} (hTop : appMinTeams (appInst.restrict order.toFinset) Nbar = ⊤) :
    (basicHeuristicCut appInst Nbar order).Nonempty ∧
      ∃ q ∈ basicHeuristicCut appInst Nbar order,
        appMinTeams (appInst.restrict (basicHeuristicCut appInst Nbar order \ {q})) Nbar < ⊤ := by
  rw [basicHeuristicCut_def]
  exact basicHeuristicLoop_critical_step appInst Nbar ∅ order
    (appMinTeams_restrict_empty_lt_top appInst Nbar) (by rwa [Finset.empty_union])

/-- Multi-run Basic Heuristic cut family across candidate job orderings `orders`. -/
noncomputable def basicHeuristicMultiCuts (appInst : APPInstance α) (Nbar : ℕ)
    (orders : List (List α)) : Finset (Finset α) :=
  (orders.map (basicHeuristicCut appInst Nbar)).toFinset
lemma basicHeuristicMultiCuts_def (appInst : APPInstance α) (Nbar : ℕ) (orders : List (List α)) :
    basicHeuristicMultiCuts appInst Nbar orders =
      (orders.map (basicHeuristicCut appInst Nbar)).toFinset := by rfl
@[simp, grind =]
lemma mem_basicHeuristicMultiCuts_iff {appInst : APPInstance α} {Nbar : ℕ}
    {orders : List (List α)} {C : Finset α} :
    C ∈ basicHeuristicMultiCuts appInst Nbar orders ↔
      ∃ ord ∈ orders, basicHeuristicCut appInst Nbar ord = C := by
  simp [basicHeuristicMultiCuts_def]

/-- Whenever `orders` is nonempty, `basicHeuristicMultiCuts` produces at least one cut. -/
theorem basicHeuristicMultiCuts_nonempty (appInst : APPInstance α) (Nbar : ℕ)
    {orders : List (List α)} (hNe : orders ≠ []) :
    (basicHeuristicMultiCuts appInst Nbar orders).Nonempty := by
  cases orders with
  | nil => exact absurd rfl hNe
  | cons ord _ =>
    exact ⟨basicHeuristicCut appInst Nbar ord,
      mem_basicHeuristicMultiCuts_iff.mpr ⟨ord, List.mem_cons_self, rfl⟩⟩

/-- Soundness of `basicHeuristicMultiCuts` when `orders ≠ []` and each ordering enumerates `Q`. -/
theorem basicHeuristicMultiCuts_sound {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    {orders : List (List α)} (hNe : orders ≠ []) (hOrders : ∀ ord ∈ orders, ord.toFinset = Q)
    (hTop : appMinTeams (appInst.restrict Q) Nbar = ⊤) :
    (basicHeuristicMultiCuts appInst Nbar orders).Nonempty ∧
      ∀ C ∈ basicHeuristicMultiCuts appInst Nbar orders,
        C.Nonempty ∧ C ⊆ Q ∧ appMinTeams (appInst.restrict C) Nbar = ⊤ ∧
          ∃ q ∈ C, appMinTeams (appInst.restrict (C \ {q})) Nbar < ⊤ := by
  refine ⟨basicHeuristicMultiCuts_nonempty appInst Nbar hNe, fun C hC ↦ ?_⟩
  rcases mem_basicHeuristicMultiCuts_iff.mp hC with ⟨ord, hOrdMem, rfl⟩
  have hOrdTop : appMinTeams (appInst.restrict ord.toFinset) Nbar = ⊤ := by
    rwa [hOrders ord hOrdMem]
  obtain ⟨hCNe, hCrit⟩ := basicHeuristicCut_nonempty_and_exists_sdiff_lt_top hOrdTop
  exact ⟨hCNe, (basicHeuristicCut_subset appInst Nbar ord).trans_eq (hOrders ord hOrdMem),
    appMinTeams_restrict_basicHeuristicCut_eq_top hOrdTop, hCrit⟩

end BasicAlpha

private lemma appMinTeams_eq_of_appFeasible_iff {Q₁ Q₂ : Type*}
    (inst₁ : APPInstance Q₁) (inst₂ : APPInstance Q₂) (Nbar : ℕ)
    (hIff : ∀ k : ℕ, APPFeasible inst₁ k ↔ APPFeasible inst₂ k) :
    appMinTeams inst₁ Nbar = appMinTeams inst₂ Nbar := by
  by_cases hF : APPFeasible inst₂ Nbar
  · rcases WithTop.ne_top_iff_exists.mp ((appMinTeams_lt_top_iff inst₂ Nbar).mpr hF).ne with
      ⟨k, hk⟩
    obtain ⟨hkN, hFk, hMin⟩ := (appMinTeams_eq_coe_iff inst₂ Nbar k).mp hk.symm
    exact ((appMinTeams_eq_coe_iff inst₁ Nbar k).mpr
      ⟨hkN, (hIff k).mpr hFk, fun m hm ↦ mt (hIff m).mp (hMin m hm)⟩).trans hk
  · rw [(appMinTeams_eq_top_iff inst₂ Nbar).mpr hF,
      (appMinTeams_eq_top_iff inst₁ Nbar).mpr (mt (hIff Nbar).mp hF)]

private lemma appMinTeams_restrict_univ_eq {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (Nbar : ℕ) :
    appMinTeams (appInst.restrict Finset.univ) Nbar = appMinTeams appInst Nbar := by
  refine appMinTeams_eq_of_appFeasible_iff _ _ Nbar fun k ↦
    ⟨fun ⟨sched, hWin, hDisj⟩ ↦ ?_, fun hF ↦ hF.mono_subset Finset.univ⟩
  refine ⟨⟨fun q ↦ sched.team ⟨q, Finset.mem_univ q⟩, fun q ↦ sched.start ⟨q, Finset.mem_univ q⟩⟩,
    fun q ↦ hWin ⟨q, Finset.mem_univ q⟩, fun q₁ q₂ hne hteam ↦ ?_⟩
  exact hDisj ⟨q₁, Finset.mem_univ q₁⟩ ⟨q₂, Finset.mem_univ q₂⟩
    (fun h ↦ hne (Subtype.mk.inj h)) hteam

section ShiftBasic

variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
  [DecidableEq (MaintJob I K J)]

/-- Shift-level multi-run Basic Heuristic Benders cut family on `shiftMaintJobs inst sol s`. -/
noncomputable def basicHeuristicShiftCuts (inst : MLCPInstance I L K J)
    (sol : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L)
    (Nbar : ℕ) (orders : List (List (shiftMaintJobs inst sol s))) :
    Finset (Finset (MaintJob I K J)) :=
  (basicHeuristicMultiCuts (shiftAPPInstance inst sol hfeas s) Nbar orders).image
    (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩)
lemma basicHeuristicShiftCuts_def (inst : MLCPInstance I L K J)
    (sol : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L)
    (Nbar : ℕ) (orders : List (List (shiftMaintJobs inst sol s))) :
    basicHeuristicShiftCuts inst sol hfeas s Nbar orders =
      (basicHeuristicMultiCuts (shiftAPPInstance inst sol hfeas s) Nbar orders).image
        (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-- Soundness of shift-level Basic Heuristic cut generation when `orders ≠ []` enumerate the shift
maintenance jobs and `appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤`. -/
theorem basicHeuristicShiftCuts_sound {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L}
    (hs : s ∈ S) {Nbar : ℕ} {orders : List (List (shiftMaintJobs inst sol s))}
    (hNe : orders ≠ []) (hOrders : ∀ ord ∈ orders, ord.toFinset = Finset.univ)
    (hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤) :
    (basicHeuristicShiftCuts inst sol hfeas s Nbar orders).Nonempty ∧
      ∀ A ∈ basicHeuristicShiftCuts inst sol hfeas s Nbar orders,
        A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
          IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  have hUnivTop : appMinTeams ((shiftAPPInstance inst sol hfeas s).restrict Finset.univ) Nbar = ⊤ :=
    (appMinTeams_restrict_univ_eq _ Nbar).trans hTop
  obtain ⟨hMultiNe, hMultiSpec⟩ := basicHeuristicMultiCuts_sound hNe hOrders hUnivTop
  rw [basicHeuristicShiftCuts_def]; refine ⟨hMultiNe.image _, fun A hA ↦ ?_⟩
  rcases Finset.mem_image.mp hA with ⟨C, hCMem, rfl⟩
  exact isSoundBendersCut_of_restrict_eq_top hfeas hs C (hMultiSpec C hCMem).2.2.1

end ShiftBasic
end BasicHeuristicCutGeneration

/-! ### 4. Binary Search Heuristic cut generation (`05_MSLCP.tex`, Section 5.3.3) -/

section BinarySearchCutGeneration

section BinSearchAlpha

variable {α : Type*} [DecidableEq α]

/-- Left-half split $B_L$ of candidate set `B` along priority ordering `prio`, taking the first
`⌈|B| / 2⌉ = (B.card + 1) / 2` elements of `prio` belonging to `B`. -/
def halfSplit (prio : List α) (B : Finset α) : Finset α :=
  ((prio.filter (· ∈ B)).take ((B.card + 1) / 2)).toFinset
lemma halfSplit_def (prio : List α) (B : Finset α) :
    halfSplit prio B = ((prio.filter (· ∈ B)).take ((B.card + 1) / 2)).toFinset := by rfl

/-- `halfSplit prio B` is always a subset of `B`. -/
theorem halfSplit_subset (prio : List α) (B : Finset α) : halfSplit prio B ⊆ B := fun _ hx ↦ by
  rw [halfSplit_def, List.mem_toFinset] at hx
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2

private lemma halfSplit_card_le (prio : List α) (B : Finset α) :
    (halfSplit prio B).card ≤ (B.card + 1) / 2 := by
  rw [halfSplit_def]; exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

private lemma halfSplit_nonempty_of_subset {prio : List α} {B : Finset α}
    (hSub : B ⊆ prio.toFinset) (hPos : 0 < B.card) : (halfSplit prio B).Nonempty := by
  obtain ⟨b, hbB⟩ := Finset.card_pos.mp hPos
  have hbFilter : b ∈ prio.filter (· ∈ B) :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp (hSub hbB), decide_eq_true hbB⟩
  cases hL : prio.filter (· ∈ B) with
  | nil => rw [hL] at hbFilter; cases hbFilter
  | cons x _ =>
    rcases Nat.exists_eq_add_of_le' (show 1 ≤ (B.card + 1) / 2 by omega) with ⟨m, hm⟩
    exact ⟨x, by rw [halfSplit_def, hL, hm, List.take_succ_cons, List.toFinset_cons]; simp⟩

/-- Exact cardinality `(B.card + 1) / 2` of `halfSplit prio B` when `prio.Nodup` covers `B`. -/
theorem card_halfSplit {prio : List α} {B : Finset α}
    (hNodup : prio.Nodup) (hSub : B ⊆ prio.toFinset) :
    (halfSplit prio B).card = (B.card + 1) / 2 := by
  let L := prio.filter (· ∈ B); have hLNodup : L.Nodup := hNodup.filter _
  have hLFinset : L.toFinset = B := by
    ext x; simp only [L, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.mp (hSub hx), hx⟩⟩
  have hLLen : L.length = B.card := by rw [← List.toFinset_card_of_nodup hLNodup, hLFinset]
  rw [halfSplit_def, List.toFinset_card_of_nodup hLNodup.take, List.length_take, hLLen]; omega

/-- Exact cardinality `B.card - (B.card + 1) / 2` of `B \ halfSplit prio B` when `prio.Nodup`
covers `B`. -/
theorem card_sdiff_halfSplit {prio : List α} {B : Finset α}
    (hNodup : prio.Nodup) (hSub : B ⊆ prio.toFinset) :
    (B \ halfSplit prio B).card = B.card - (B.card + 1) / 2 := by
  rw [Finset.card_sdiff_of_subset (halfSplit_subset prio B), card_halfSplit hNodup hSub]

/-- For `1 < B.card`, `(halfSplit prio B).card < B.card`. -/
theorem card_halfSplit_lt (prio : List α) {B : Finset α} (hCard : 1 < B.card) :
    (halfSplit prio B).card < B.card := by
  have hLe := halfSplit_card_le prio B; omega

/-- For `B ⊆ prio.toFinset` and `1 < B.card`, `(B \ halfSplit prio B).card < B.card`. -/
theorem card_sdiff_halfSplit_lt {prio : List α} {B : Finset α}
    (hSub : B ⊆ prio.toFinset) (hCard : 1 < B.card) : (B \ halfSplit prio B).card < B.card := by
  have hPos := Finset.card_pos.mpr (halfSplit_nonempty_of_subset hSub (by omega))
  rw [Finset.card_sdiff_of_subset (halfSplit_subset prio B)]; omega

/-- Single iteration of the Binary Search Heuristic loop: keeps `(A, BL)` when `A ∪ BL` is already
APP-infeasible (`appMinTeams = ⊤`) and advances to `(A ∪ BL, B \ BL)` otherwise. -/
noncomputable def binarySearchStep (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) : Finset α × Finset α :=
  @ite (Finset α × Finset α) (appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤)
    (Classical.propDecidable _) (A, halfSplit prio B) (A ∪ halfSplit prio B, B \ halfSplit prio B)
lemma binarySearchStep_def (appInst : APPInstance α) (Nbar : ℕ) (prio : List α) (A B : Finset α) :
    binarySearchStep appInst Nbar prio A B =
      @ite (Finset α × Finset α) (appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤)
        (Classical.propDecidable _) (A, halfSplit prio B)
        (A ∪ halfSplit prio B, B \ halfSplit prio B) := by rfl

private lemma binarySearchStep_snd_subset (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) : (binarySearchStep appInst Nbar prio A B).2 ⊆ B := by
  rw [binarySearchStep_def]
  by_cases h : appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤
  · rw [ite_eq_left h]; exact halfSplit_subset prio B
  · rw [ite_eq_right h]; exact Finset.sdiff_subset

private lemma binarySearchStep_snd_card_lt (appInst : APPInstance α) (Nbar : ℕ) {prio : List α}
    (A : Finset α) {B : Finset α} (hSub : B ⊆ prio.toFinset) (hCard : 1 < B.card) :
    (binarySearchStep appInst Nbar prio A B).2.card < B.card := by
  rw [binarySearchStep_def]
  by_cases h : appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤
  · rw [ite_eq_left h]; exact card_halfSplit_lt prio hCard
  · rw [ite_eq_right h]; exact card_sdiff_halfSplit_lt hSub hCard

private lemma binarySearchStep_snd_card_le_half (appInst : APPInstance α) (Nbar : ℕ)
    {prio : List α} (A : Finset α) {B : Finset α} (hNodup : prio.Nodup) (hSub : B ⊆ prio.toFinset) :
    (binarySearchStep appInst Nbar prio A B).2.card ≤ (B.card + 1) / 2 := by
  rw [binarySearchStep_def]
  by_cases h : appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤
  · rw [ite_eq_left h, card_halfSplit hNodup hSub]
  · rw [ite_eq_right h, card_sdiff_halfSplit hNodup hSub]; omega

/-- Well-founded execution of the Binary Search Heuristic loop until `B.card ≤ 1`, returning
`(A_final, B_final)`. -/
noncomputable def binarySearchRun (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) : Finset α × Finset α :=
  if _ : 1 < B.card then
    if _hdec : (binarySearchStep appInst Nbar prio A B).2.card < B.card then
      binarySearchRun appInst Nbar prio
        (binarySearchStep appInst Nbar prio A B).1 (binarySearchStep appInst Nbar prio A B).2
    else (A, B)
  else (A, B)
termination_by B.card

/-- Number of loop iterations executed by `binarySearchRun appInst Nbar prio A B`. -/
noncomputable def binarySearchSteps (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) : ℕ :=
  if _ : 1 < B.card then
    if _hdec : (binarySearchStep appInst Nbar prio A B).2.card < B.card then
      binarySearchSteps appInst Nbar prio
        (binarySearchStep appInst Nbar prio A B).1 (binarySearchStep appInst Nbar prio A B).2 + 1
    else 0
  else 0
termination_by B.card

/-- When `B.card ≤ 1`, `binarySearchRun` terminates immediately and returns `(A, B)`. -/
theorem binarySearchRun_of_card_le_one (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) (hCard : B.card ≤ 1) : binarySearchRun appInst Nbar prio A B = (A, B) := by
  rw [binarySearchRun, dite_eq_right (not_lt.mpr hCard)]

/-- When `B ⊆ prio.toFinset` and `1 < B.card`, `binarySearchRun` steps once and recurses. -/
theorem binarySearchRun_of_one_lt_card (appInst : APPInstance α) (Nbar : ℕ) {prio : List α}
    (A : Finset α) {B : Finset α} (hSub : B ⊆ prio.toFinset) (hCard : 1 < B.card) :
    binarySearchRun appInst Nbar prio A B = binarySearchRun appInst Nbar prio
      (binarySearchStep appInst Nbar prio A B).1 (binarySearchStep appInst Nbar prio A B).2 := by
  rw [binarySearchRun, dite_eq_left hCard,
    dite_eq_left (binarySearchStep_snd_card_lt appInst Nbar A hSub hCard)]

/-- `binarySearchRun` equals `binarySearchSteps`-fold iteration of `binarySearchStep`. -/
theorem binarySearchRun_eq_iterate_step (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (A B : Finset α) : binarySearchRun appInst Nbar prio A B =
      (fun p : Finset α × Finset α ↦ binarySearchStep appInst Nbar prio p.1 p.2)^[
        binarySearchSteps appInst Nbar prio A B] (A, B) := by
  induction hB : B.card using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    subst hB; rw [binarySearchRun, binarySearchSteps]
    by_cases hCard : 1 < B.card
    · rw [dite_eq_left hCard, dite_eq_left hCard]
      by_cases hDec : (binarySearchStep appInst Nbar prio A B).2.card < B.card
      · rw [dite_eq_left hDec, dite_eq_left hDec, Function.iterate_succ_apply]
        exact ih _ hDec _ _ rfl
      · rw [dite_eq_right hDec, dite_eq_right hDec]; rfl
    · rw [dite_eq_right hCard, dite_eq_right hCard]; rfl

/-- Logarithmic iteration bound `binarySearchSteps ≤ Nat.clog 2 B.card` when `prio.Nodup` covers
`B`. -/
theorem binarySearchSteps_le_clog (appInst : APPInstance α) (Nbar : ℕ) {prio : List α}
    (A : Finset α) {B : Finset α} (hNodup : prio.Nodup) (hSub : B ⊆ prio.toFinset) :
    binarySearchSteps appInst Nbar prio A B ≤ Nat.clog 2 B.card := by
  induction hB : B.card using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    subst hB; rw [binarySearchSteps]
    by_cases hCard : 1 < B.card
    · have hDec := binarySearchStep_snd_card_lt appInst Nbar A hSub hCard
      rw [dite_eq_left hCard, dite_eq_left hDec, Nat.clog_of_one_lt (by decide) hCard]
      have hNextSub := (binarySearchStep_snd_subset appInst Nbar prio A B).trans hSub
      have hStepRec := ih _ hDec (binarySearchStep appInst Nbar prio A B).1 hNextSub rfl
      exact Nat.add_le_add_right (hStepRec.trans
        (Nat.clog_mono_right 2 (binarySearchStep_snd_card_le_half appInst Nbar A hNodup hSub))) 1
    · rw [dite_eq_right hCard]; exact Nat.zero_le _

/-- Cut `A_final ∪ B_final` produced by the Binary Search Heuristic starting from `(∅, Q)`. -/
noncomputable def binarySearchCut (appInst : APPInstance α) (Nbar : ℕ) (prio : List α)
    (Q : Finset α) : Finset α :=
  (binarySearchRun appInst Nbar prio ∅ Q).1 ∪ (binarySearchRun appInst Nbar prio ∅ Q).2
lemma binarySearchCut_def (appInst : APPInstance α) (Nbar : ℕ) (prio : List α) (Q : Finset α) :
    binarySearchCut appInst Nbar prio Q =
      (binarySearchRun appInst Nbar prio ∅ Q).1 ∪
        (binarySearchRun appInst Nbar prio ∅ Q).2 := by rfl

/-- Loop invariant of the Binary Search Heuristic: `A` is APP-feasible (`< ⊤`), `A ∪ B` is
APP-infeasible (`= ⊤`), `Disjoint A B`, and `A ∪ B ⊆ Q`. -/
def IsBinarySearchLoopInv (appInst : APPInstance α) (Q : Finset α) (Nbar : ℕ)
    (A B : Finset α) : Prop :=
  appMinTeams (appInst.restrict A) Nbar < ⊤ ∧
    appMinTeams (appInst.restrict (A ∪ B)) Nbar = ⊤ ∧ Disjoint A B ∧ A ∪ B ⊆ Q
lemma isBinarySearchLoopInv_def (appInst : APPInstance α) (Q : Finset α) (Nbar : ℕ)
    (A B : Finset α) : IsBinarySearchLoopInv appInst Q Nbar A B =
      (appMinTeams (appInst.restrict A) Nbar < ⊤ ∧
        appMinTeams (appInst.restrict (A ∪ B)) Nbar = ⊤ ∧ Disjoint A B ∧ A ∪ B ⊆ Q) := by rfl
@[simp, grind =]
lemma isBinarySearchLoopInv_iff (appInst : APPInstance α) (Q : Finset α) (Nbar : ℕ)
    (A B : Finset α) : IsBinarySearchLoopInv appInst Q Nbar A B ↔
      appMinTeams (appInst.restrict A) Nbar < ⊤ ∧
        appMinTeams (appInst.restrict (A ∪ B)) Nbar = ⊤ ∧ Disjoint A B ∧ A ∪ B ⊆ Q := by rfl

/-- Under `IsBinarySearchLoopInv`, the candidate set `B` is necessarily nonempty. -/
theorem IsBinarySearchLoopInv.nonempty_right {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    {A B : Finset α} (hInv : IsBinarySearchLoopInv appInst Q Nbar A B) : B.Nonempty := by
  rw [isBinarySearchLoopInv_iff] at hInv; by_contra hEmp
  have hTop := hInv.2.1; rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.union_empty] at hTop
  exact hInv.1.ne hTop

/-- Initialization of `IsBinarySearchLoopInv` at `(∅, Q)` when `Q` is APP-infeasible. -/
theorem IsBinarySearchLoopInv.init {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    (hTop : appMinTeams (appInst.restrict Q) Nbar = ⊤) : IsBinarySearchLoopInv appInst Q Nbar ∅ Q :=
  (isBinarySearchLoopInv_iff appInst Q Nbar ∅ Q).mpr
    ⟨appMinTeams_restrict_empty_lt_top appInst Nbar, by rwa [Finset.empty_union],
      Finset.disjoint_empty_left Q, by simp⟩

/-- Preservation of `IsBinarySearchLoopInv` across a single `binarySearchStep`. -/
theorem IsBinarySearchLoopInv.step {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    {A B : Finset α} (hInv : IsBinarySearchLoopInv appInst Q Nbar A B) (prio : List α) :
    let next := binarySearchStep appInst Nbar prio A B
    IsBinarySearchLoopInv appInst Q Nbar next.1 next.2 := by
  dsimp only; rw [isBinarySearchLoopInv_iff] at hInv ⊢
  rcases hInv with ⟨hALt, hAUBTop, hDisj, hSubQ⟩; rw [binarySearchStep_def]
  have hBLSub : halfSplit prio B ⊆ B := halfSplit_subset prio B
  by_cases hLeftTop : appMinTeams (appInst.restrict (A ∪ halfSplit prio B)) Nbar = ⊤
  · rw [ite_eq_left hLeftTop]; exact ⟨hALt, hLeftTop, hDisj.mono_right hBLSub,
      (Finset.union_subset_union_right hBLSub).trans hSubQ⟩
  · rw [ite_eq_right hLeftTop]
    have hUnionEq : (A ∪ halfSplit prio B) ∪ (B \ halfSplit prio B) = A ∪ B := by
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hBLSub]
    exact ⟨WithTop.lt_top_iff_ne_top.mpr hLeftTop, by rwa [hUnionEq], Finset.disjoint_union_left.mpr
      ⟨hDisj.mono_right Finset.sdiff_subset, disjoint_sdiff_self_right⟩, by rwa [hUnionEq]⟩

/-- Terminal postcondition of `binarySearchRun`: preserves `IsBinarySearchLoopInv` and terminates
with `res.2.card = 1` (`∃ b ∈ Q, res.2 = {b} ∧ b ∉ res.1`). -/
theorem IsBinarySearchLoopInv.run_post {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    {prio : List α} {A B : Finset α} (hInv : IsBinarySearchLoopInv appInst Q Nbar A B)
    (hSub : B ⊆ prio.toFinset) :
    let res := binarySearchRun appInst Nbar prio A B
    IsBinarySearchLoopInv appInst Q Nbar res.1 res.2 ∧
      res.2.card = 1 ∧ ∃ b ∈ Q, res.2 = {b} ∧ b ∉ res.1 := by
  induction hB : B.card using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    subst hB; by_cases hCard : 1 < B.card
    · rw [binarySearchRun_of_one_lt_card appInst Nbar A hSub hCard]
      exact ih _ (binarySearchStep_snd_card_lt appInst Nbar A hSub hCard)
        (hInv.step prio) ((binarySearchStep_snd_subset appInst Nbar prio A B).trans hSub) rfl
    · rw [binarySearchRun_of_card_le_one appInst Nbar prio A B (not_lt.mp hCard)]
      have hCardOne := le_antisymm (not_lt.mp hCard) (Finset.card_pos.mpr hInv.nonempty_right)
      obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hCardOne
      have hInv' := (isBinarySearchLoopInv_iff appInst Q Nbar A B).mp hInv
      exact ⟨hInv, hCardOne, b,
        hInv'.2.2.2 (Finset.mem_union_right A (hbEq ▸ Finset.mem_singleton_self b)), hbEq,
        fun hbA ↦ Finset.disjoint_left.mp hInv'.2.2.1 hbA (hbEq ▸ Finset.mem_singleton_self b)⟩

/-- Complete correctness specification of `binarySearchCut` when `prio` covers infeasible `Q`. -/
theorem binarySearchCut_spec {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ} {prio : List α}
    (hTop : appMinTeams (appInst.restrict Q) Nbar = ⊤) (hSub : Q ⊆ prio.toFinset) :
    let res := binarySearchRun appInst Nbar prio ∅ Q
    let C := binarySearchCut appInst Nbar prio Q
    res.2.card = 1 ∧ (∃ b ∈ Q, res.2 = {b} ∧ b ∉ res.1) ∧
      appMinTeams (appInst.restrict res.1) Nbar < ⊤ ∧
      C ⊆ Q ∧ C.Nonempty ∧ appMinTeams (appInst.restrict C) Nbar = ⊤ := by
  obtain ⟨hInv, hCardOne, b, hbQ, hbEq, hbNotA⟩ := (IsBinarySearchLoopInv.init hTop).run_post hSub
  rw [isBinarySearchLoopInv_iff] at hInv; rw [binarySearchCut_def]
  exact ⟨hCardOne, ⟨b, hbQ, hbEq, hbNotA⟩, hInv.1, hInv.2.2.2,
    ⟨b, Finset.mem_union_right _ (hbEq ▸ Finset.mem_singleton_self b)⟩, hInv.2.1⟩

/-- Multi-run Binary Search Heuristic cut family across candidate priority lists `prios`. -/
noncomputable def binarySearchMultiCuts (appInst : APPInstance α) (Nbar : ℕ)
    (prios : List (List α)) (Q : Finset α) : Finset (Finset α) :=
  (prios.map (fun prio ↦ binarySearchCut appInst Nbar prio Q)).toFinset
lemma binarySearchMultiCuts_def (appInst : APPInstance α) (Nbar : ℕ) (prios : List (List α))
    (Q : Finset α) : binarySearchMultiCuts appInst Nbar prios Q =
      (prios.map (fun prio ↦ binarySearchCut appInst Nbar prio Q)).toFinset := by rfl
@[simp, grind =]
lemma mem_binarySearchMultiCuts_iff {appInst : APPInstance α} {Nbar : ℕ}
    {prios : List (List α)} {Q C : Finset α} :
    C ∈ binarySearchMultiCuts appInst Nbar prios Q ↔
      ∃ prio ∈ prios, binarySearchCut appInst Nbar prio Q = C := by simp [binarySearchMultiCuts_def]

/-- Soundness of `binarySearchMultiCuts` when `prios ≠ []` cover an infeasible job set `Q`. -/
theorem binarySearchMultiCuts_sound {appInst : APPInstance α} {Q : Finset α} {Nbar : ℕ}
    {prios : List (List α)} (hNe : prios ≠ []) (hCover : ∀ prio ∈ prios, Q ⊆ prio.toFinset)
    (hTop : appMinTeams (appInst.restrict Q) Nbar = ⊤) :
    (binarySearchMultiCuts appInst Nbar prios Q).Nonempty ∧
      ∀ C ∈ binarySearchMultiCuts appInst Nbar prios Q,
        C.Nonempty ∧ C ⊆ Q ∧ appMinTeams (appInst.restrict C) Nbar = ⊤ := by
  have hOutNe : (binarySearchMultiCuts appInst Nbar prios Q).Nonempty := by
    cases prios with
    | nil => exact absurd rfl hNe
    | cons prio _ => exact ⟨binarySearchCut appInst Nbar prio Q,
        mem_binarySearchMultiCuts_iff.mpr ⟨prio, List.mem_cons_self, rfl⟩⟩
  refine ⟨hOutNe, fun C hC ↦ ?_⟩
  rcases mem_binarySearchMultiCuts_iff.mp hC with ⟨prio, hPrioMem, rfl⟩
  obtain ⟨_, _, _, hSub, hCNe, hCTop⟩ := binarySearchCut_spec hTop (hCover prio hPrioMem)
  exact ⟨hCNe, hSub, hCTop⟩

end BinSearchAlpha

section ShiftBinarySearch
variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]
  [DecidableEq (MaintJob I K J)]

/-- Shift-level multi-run Binary Search Heuristic cut family for priority lists `prios`. -/
noncomputable def binarySearchMultiShiftCuts (inst : MLCPInstance I L K J)
    (sol : MLCPSolution I L K J) (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L)
    (Nbar : ℕ) (prios : List (List (shiftMaintJobs inst sol s))) :
    Finset (Finset (MaintJob I K J)) :=
  (binarySearchMultiCuts (shiftAPPInstance inst sol hfeas s) Nbar prios Finset.univ).image
    (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩)
lemma binarySearchMultiShiftCuts_def (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (Nbar : ℕ)
    (prios : List (List (shiftMaintJobs inst sol s))) :
    binarySearchMultiShiftCuts inst sol hfeas s Nbar prios =
      (binarySearchMultiCuts (shiftAPPInstance inst sol hfeas s) Nbar prios Finset.univ).image
        (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-- Soundness of `binarySearchMultiShiftCuts` across any nonempty family of covering lists. -/
theorem binarySearchMultiShiftCuts_sound {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L}
    (hs : s ∈ S) {Nbar : ℕ} {prios : List (List (shiftMaintJobs inst sol s))}
    (hNe : prios ≠ []) (hCover : ∀ prio ∈ prios, Finset.univ ⊆ prio.toFinset)
    (hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤) :
    (binarySearchMultiShiftCuts inst sol hfeas s Nbar prios).Nonempty ∧
      ∀ A ∈ binarySearchMultiShiftCuts inst sol hfeas s Nbar prios,
        A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
          IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  have hUnivTop : appMinTeams ((shiftAPPInstance inst sol hfeas s).restrict Finset.univ) Nbar = ⊤ :=
    (appMinTeams_restrict_univ_eq _ Nbar).trans hTop
  obtain ⟨hMultiNe, hMultiSpec⟩ := binarySearchMultiCuts_sound hNe hCover hUnivTop
  rw [binarySearchMultiShiftCuts_def]; refine ⟨hMultiNe.image _, fun A hA ↦ ?_⟩
  rcases Finset.mem_image.mp hA with ⟨C, hCMem, rfl⟩
  exact isSoundBendersCut_of_restrict_eq_top hfeas hs C (hMultiSpec C hCMem).2.2

/-- Canonical zero-parameter shift-level Binary Search Heuristic cut set via `Finset.toList`. -/
noncomputable def binarySearchShiftCuts (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (Nbar : ℕ) :
    Finset (Finset (MaintJob I K J)) :=
  binarySearchMultiShiftCuts inst sol hfeas s Nbar
    [(Finset.univ : Finset (shiftMaintJobs inst sol s)).toList]
lemma binarySearchShiftCuts_def (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
    (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (Nbar : ℕ) :
    binarySearchShiftCuts inst sol hfeas s Nbar =
      binarySearchMultiShiftCuts inst sol hfeas s Nbar
        [(Finset.univ : Finset (shiftMaintJobs inst sol s)).toList] := by rfl

/-- Unconditional soundness and antichain property of `binarySearchShiftCuts` whenever
`appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤`. -/
theorem binarySearchShiftCuts_sound {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J}
    (hfeas : IsMLCPFeasible inst sol) {S : Finset (MaintenanceShift L)} {s : MaintenanceShift L}
    (hs : s ∈ S) {Nbar : ℕ} (hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) Nbar = ⊤) :
    (binarySearchShiftCuts inst sol hfeas s Nbar).Nonempty ∧
      (∀ A₁ ∈ binarySearchShiftCuts inst sol hfeas s Nbar,
        ∀ A₂ ∈ binarySearchShiftCuts inst sol hfeas s Nbar, A₁ ⊆ A₂ → A₁ = A₂) ∧
      ∀ A ∈ binarySearchShiftCuts inst sol hfeas s Nbar,
        A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
          IsSoundBendersCut inst S Nbar A ∧ ¬ satisfiesBendersCut sol A := by
  have hCover : ∀ prio ∈ [(Finset.univ : Finset (shiftMaintJobs inst sol s)).toList],
      Finset.univ ⊆ prio.toFinset := fun prio hp x hx ↦ by
    rw [List.mem_singleton.mp hp]; exact List.mem_toFinset.mpr (Finset.mem_toList.mpr hx)
  obtain ⟨hNe, hSpec⟩ :=
    binarySearchMultiShiftCuts_sound hfeas hs (List.cons_ne_nil _ _) hCover hTop
  have hCardLeOne : (binarySearchShiftCuts inst sol hfeas s Nbar).card ≤ 1 := by
    rw [binarySearchShiftCuts_def, binarySearchMultiShiftCuts_def, binarySearchMultiCuts_def]
    exact Finset.card_image_le.trans (List.toFinset_card_le _)
  exact ⟨hNe, fun A₁ hA₁ A₂ hA₂ _ ↦ Finset.card_le_one.mp hCardLeOne A₁ hA₁ A₂ hA₂, hSpec⟩

end ShiftBinarySearch
end BinarySearchCutGeneration

/-! ### 5. Positive scaling and Min-Cut LBBD integration (`05_MSLCP.tex`, Section 5.3.4) -/

section MinCutLBBDIntegration

private lemma appFeasible_of_scale_eq {Q : Type*} {inst₁ inst₂ : APPInstance Q} {c : ℝ}
    (hc : 0 < c) {Nbar : ℕ} (hRel : ∀ q, inst₂.release q = c * inst₁.release q)
    (hDead : ∀ q, inst₂.deadline q = c * inst₁.deadline q)
    (hDur : ∀ q, inst₂.duration q = c * inst₁.duration q)
    (hF : APPFeasible inst₁ Nbar) : APPFeasible inst₂ Nbar := by
  rcases hF with ⟨sched, hWin, hDisj⟩
  refine ⟨⟨sched.team, fun q ↦ c * sched.start q⟩, fun q ↦ ?_, fun q₁ q₂ hne hteam ↦ ?_⟩
  · obtain ⟨hLo, hHi⟩ := (Scheduling.isInTimeWindow_iff _ _ _ _).mp (hWin q)
    rw [Scheduling.isInTimeWindow_iff, hRel, hDead, hDur]
    refine ⟨mul_le_mul_of_nonneg_left hLo hc.le, ?_⟩
    calc c * sched.start q + c * inst₁.duration q
        = c * (sched.start q + inst₁.duration q) := (mul_add _ _ _).symm
      _ ≤ c * inst₁.deadline q := mul_le_mul_of_nonneg_left hHi hc.le
  · rw [hDur, hDur]; rcases hDisj q₁ q₂ hne hteam with h12 | h21
    · left; calc c * sched.start q₁ + c * inst₁.duration q₁
          = c * (sched.start q₁ + inst₁.duration q₁) := (mul_add _ _ _).symm
        _ ≤ c * sched.start q₂ := mul_le_mul_of_nonneg_left h12 hc.le
    · right; calc c * sched.start q₂ + c * inst₁.duration q₂
          = c * (sched.start q₂ + inst₁.duration q₂) := (mul_add _ _ _).symm
        _ ≤ c * sched.start q₁ := mul_le_mul_of_nonneg_left h21 hc.le

section ScalePos
variable {Q : Type*} (appInst : APPInstance Q) (c : ℝ) (hc : 0 < c)

/-- Rescale all release times, deadlines, and processing durations of an `APPInstance` by a strictly
positive factor `c > 0` (such as `c = 60` converting hours into minutes). -/
def APPInstance.scalePos : APPInstance Q where
  release q := c * appInst.release q; deadline q := c * appInst.deadline q
  duration q := c * appInst.duration q; hDurPos q := mul_pos hc (appInst.hDurPos q)
  hWindow q := by
    calc c * appInst.release q + c * appInst.duration q
        = c * (appInst.release q + appInst.duration q) := (mul_add _ _ _).symm
      _ ≤ c * appInst.deadline q := mul_le_mul_of_nonneg_left (appInst.hWindow q) hc.le

@[simp, grind =] lemma APPInstance.scalePos_release (q : Q) :
    (appInst.scalePos c hc).release q = c * appInst.release q := by rfl
@[simp, grind =] lemma APPInstance.scalePos_deadline (q : Q) :
    (appInst.scalePos c hc).deadline q = c * appInst.deadline q := by rfl
@[simp, grind =] lemma APPInstance.scalePos_duration (q : Q) :
    (appInst.scalePos c hc).duration q = c * appInst.duration q := by rfl
@[simp, grind =] lemma APPInstance.scalePos_restrict (S : Finset Q) :
    (appInst.scalePos c hc).restrict S = (appInst.restrict S).scalePos c hc := by rfl

/-- Invariance of continuous `APPFeasible` under positive time-unit scaling `c > 0`. -/
@[grind =] theorem appFeasible_scalePos_iff (Nbar : ℕ) :
    APPFeasible (appInst.scalePos c hc) Nbar ↔ APPFeasible appInst Nbar :=
  ⟨appFeasible_of_scale_eq (inv_pos.mpr hc) (fun _ ↦ (inv_mul_cancel_left₀ hc.ne' _).symm)
    (fun _ ↦ (inv_mul_cancel_left₀ hc.ne' _).symm) (fun _ ↦ (inv_mul_cancel_left₀ hc.ne' _).symm),
   appFeasible_of_scale_eq hc (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Invariance of `appMinTeams` under positive time-unit scaling `c > 0`. -/
@[simp, grind =] theorem appMinTeams_scalePos (Nbar : ℕ) :
    appMinTeams (appInst.scalePos c hc) Nbar = appMinTeams appInst Nbar :=
  appMinTeams_eq_of_appFeasible_iff _ _ Nbar (appFeasible_scalePos_iff appInst c hc)

end ScalePos

section ShiftMinCutDefs
variable {I L K : Type*} {J : I → Type*} [Fintype I] [Fintype L] [Fintype K] [∀ i, Fintype (J i)]

section ShiftMinCutFns
variable (inst : MLCPInstance I L K J) (sol : MLCPSolution I L K J)
  (hfeas : IsMLCPFeasible inst sol) (s : MaintenanceShift L) (c : ℝ) (hc : 0 < c)
  (intDur : shiftMaintJobs inst sol s → ℕ)
  (hRel : ∀ q : shiftMaintJobs inst sol s, 0 ≤ (shiftAPPInstance inst sol hfeas s).release q)
  (hDurEq : ∀ q : shiftMaintJobs inst sol s,
    c * (shiftAPPInstance inst sol hfeas s).duration q = (intDur q : ℝ))

/-- Single-team RAPP instance for shift `s` obtained by scaling `shiftAPPInstance inst sol hfeas s`
by `c > 0` and discretizing against integer scaled durations `intDur`. -/
noncomputable def shiftScaledRAPPInstance : RAPPInstance (shiftMaintJobs inst sol s) :=
  ((shiftAPPInstance inst sol hfeas s).scalePos c hc).toRAPPInstance intDur
    (fun q ↦ by rw [APPInstance.scalePos_release]; exact mul_nonneg hc.le (hRel q))
    (fun q ↦ by rw [APPInstance.scalePos_duration]; exact hDurEq q)
lemma shiftScaledRAPPInstance_def :
    shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq =
      ((shiftAPPInstance inst sol hfeas s).scalePos c hc).toRAPPInstance intDur
        (fun q ↦ by rw [APPInstance.scalePos_release]; exact mul_nonneg hc.le (hRel q))
        (fun q ↦ by rw [APPInstance.scalePos_duration]; exact hDurEq q) := by rfl

section WithDecidableEq
variable [DecidableEq (MaintJob I K J)]

/-- Raw shift-level minimum-cut conflict sets mapped back to `Finset (MaintJob I K J)` from an
$s$–$t$ flow `f` on `shiftScaledRAPPInstance`. -/
noncomputable def minCutShiftCuts (f : TauCeti.Flow
    (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq)) .source .sink) :
    Finset (Finset (MaintJob I K J)) :=
  (minCutCuts (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq) f).image
    (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩)
lemma minCutShiftCuts_def (f : TauCeti.Flow
    (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq)) .source .sink) :
    minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f =
      (minCutCuts (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq) f).image
        (fun C ↦ C.map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

/-- Post-processed irredundant shift-level minimum-cut conflict list via `removeRedundantCuts`. -/
noncomputable def irredundantMinCutShiftCuts (f : TauCeti.Flow
    (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq)) .source .sink) :
    List (Finset (MaintJob I K J)) :=
  removeRedundantCuts (minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f).toList
lemma irredundantMinCutShiftCuts_def (f : TauCeti.Flow
    (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq)) .source .sink) :
    irredundantMinCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f =
      removeRedundantCuts (minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f).toList := by
  rfl

/-- Complete single-team shift-level Min-Cut LBBD cut generator with fallback to
`binarySearchShiftCuts` whenever RAPP is feasible while continuous 1-team APP is infeasible. -/
noncomputable def minCutWithFallbackShiftCuts : Finset (Finset (MaintJob I K J)) :=
  @dite (Finset (Finset (MaintJob I K J)))
    (¬ RAPPFeasible (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
    (Classical.propDecidable _)
    (fun _ ↦ (irredundantMinCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq
      (Classical.choose (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink)
        (rappCap_nonneg _)))).toFinset)
    (fun _ ↦ binarySearchShiftCuts inst sol hfeas s 1)
lemma minCutWithFallbackShiftCuts_def :
    minCutWithFallbackShiftCuts inst sol hfeas s c hc intDur hRel hDurEq =
      @dite (Finset (Finset (MaintJob I K J)))
        (¬ RAPPFeasible (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
        (Classical.propDecidable _)
        (fun _ ↦ (irredundantMinCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq
          (Classical.choose (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink)
            (rappCap_nonneg _)))).toFinset)
        (fun _ ↦ binarySearchShiftCuts inst sol hfeas s 1) := by rfl

end WithDecidableEq
end ShiftMinCutFns

section ShiftMinCutTheorems
variable [DecidableEq (MaintJob I K J)]
  {inst : MLCPInstance I L K J} {sol : MLCPSolution I L K J} (hfeas : IsMLCPFeasible inst sol)
  {s : MaintenanceShift L} {c : ℝ} (hc : 0 < c) {intDur : shiftMaintJobs inst sol s → ℕ}
  {hRel : ∀ q : shiftMaintJobs inst sol s, 0 ≤ (shiftAPPInstance inst sol hfeas s).release q}
  {hDurEq : ∀ q : shiftMaintJobs inst sol s,
    c * (shiftAPPInstance inst sol hfeas s).duration q = (intDur q : ℝ)}

/-- Soundness of `minCutShiftCuts` whenever `shiftScaledRAPPInstance` is RAPP-infeasible and `f`
is a maximum flow. -/
theorem minCutShiftCuts_sound {S : Finset (MaintenanceShift L)} (hs : s ∈ S)
    (hInfeas : ¬ RAPPFeasible (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
    {f : TauCeti.Flow (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
      .source .sink} (hf : f.IsMaximum) :
    (minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f).Nonempty ∧
      ∀ A ∈ minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f,
        A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
          IsSoundBendersCut inst S 1 A ∧ ¬ satisfiesBendersCut sol A := by
  have hInfeas' := hInfeas; rw [shiftScaledRAPPInstance_def] at hInfeas'
  obtain ⟨hMinNe, hMinSpec⟩ := exists_minCutCuts_appMinTeams_one_eq_top hInfeas' hf
  rw [minCutShiftCuts_def]; refine ⟨hMinNe.image _, fun A hA ↦ ?_⟩
  rcases Finset.mem_image.mp hA with ⟨C, hCMem, rfl⟩
  have hScaledTop := (hMinSpec C hCMem).2
  rw [APPInstance.scalePos_restrict, appMinTeams_scalePos] at hScaledTop
  exact isSoundBendersCut_of_restrict_eq_top hfeas hs C hScaledTop

/-- Complete specification of `irredundantMinCutShiftCuts`: nonempty, duplicate-free antichain of
nonempty sound LBBD cuts equivalent on binary assignments to `minCutShiftCuts`. -/
theorem irredundantMinCutShiftCuts_sound {S : Finset (MaintenanceShift L)} (hs : s ∈ S)
    (hInfeas : ¬ RAPPFeasible (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
    {f : TauCeti.Flow (rappCap (shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq))
      .source .sink} (hf : f.IsMaximum) :
    let L_cuts := irredundantMinCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f
    L_cuts ≠ [] ∧ L_cuts.Nodup ∧ (∀ A₁ ∈ L_cuts, ∀ A₂ ∈ L_cuts, A₁ ⊆ A₂ → A₁ = A₂) ∧
      (∀ A ∈ L_cuts, A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
        IsSoundBendersCut inst S 1 A ∧ ¬ satisfiesBendersCut sol A) ∧
      (∀ sol' : MLCPSolution I L K J, (∀ i j k, IsBinary (sol'.assign i j k)) →
        ((∀ A ∈ L_cuts, satisfiesBendersCut sol' A) ↔
          ∀ A ∈ minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f,
            satisfiesBendersCut sol' A)) := by
  dsimp only; rw [irredundantMinCutShiftCuts_def]
  obtain ⟨⟨A₀, hA₀⟩, hRawSpec⟩ := minCutShiftCuts_sound hfeas hc hs hInfeas hf
  have hLNe : removeRedundantCuts
      (minCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq f).toList ≠ [] := by
    obtain ⟨A', hA'Mem, _⟩ :=
      forall_mem_exists_subset_removeRedundantCuts _ A₀ (Finset.mem_toList.mpr hA₀)
    intro hNil; rw [hNil] at hA'Mem; exact List.not_mem_nil hA'Mem
  refine ⟨hLNe, removeRedundantCuts_nodup _, removeRedundantCuts_antichain _,
    fun A hA ↦ hRawSpec A (Finset.mem_toList.mp (mem_removeRedundantCuts_mem hA)),
    fun sol' hBin ↦ ?_⟩
  rw [satisfiesBendersCut_removeRedundantCuts_iff hBin]; simp only [Finset.mem_toList]

/-- Unconditional soundness and antichain property of `minCutWithFallbackShiftCuts` whenever
`appMinTeams (shiftAPPInstance inst sol hfeas s) 1 = ⊤` for `s ∈ S`. -/
theorem minCutWithFallbackShiftCuts_sound {S : Finset (MaintenanceShift L)} (hs : s ∈ S)
    (hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) 1 = ⊤) :
    let cuts := minCutWithFallbackShiftCuts inst sol hfeas s c hc intDur hRel hDurEq
    cuts.Nonempty ∧ (∀ A₁ ∈ cuts, ∀ A₂ ∈ cuts, A₁ ⊆ A₂ → A₁ = A₂) ∧ ∀ A ∈ cuts,
      A.Nonempty ∧ A ⊆ shiftMaintJobs inst sol s ∧
        IsSoundBendersCut inst S 1 A ∧ ¬ satisfiesBendersCut sol A := by
  dsimp only; let rapp := shiftScaledRAPPInstance inst sol hfeas s c hc intDur hRel hDurEq
  rw [minCutWithFallbackShiftCuts_def]; by_cases hRappInfeas : ¬ RAPPFeasible rapp
  · rw [dite_eq_left hRappInfeas]
    have hf := Classical.choose_spec
      (TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (rappCap_nonneg rapp))
    obtain ⟨hLNe, _, hLAnti, hLSpec, _⟩ :=
      irredundantMinCutShiftCuts_sound hfeas hc hs hRappInfeas hf
    refine ⟨?_, fun A₁ hA₁ A₂ hA₂ hSub ↦
      hLAnti A₁ (List.mem_toFinset.mp hA₁) A₂ (List.mem_toFinset.mp hA₂) hSub,
      fun A hA ↦ hLSpec A (List.mem_toFinset.mp hA)⟩
    cases hList : irredundantMinCutShiftCuts inst sol hfeas s c hc intDur hRel hDurEq _ with
    | nil => exact absurd hList hLNe
    | cons a _ => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  · rw [dite_eq_right hRappInfeas]; exact binarySearchShiftCuts_sound hfeas hs hTop

end ShiftMinCutTheorems
end ShiftMinCutDefs

/-- End-to-end witness for hours-to-minutes scaling (`c = 60`) and shift-level cut generation on a
feasible 2-unit MLCP instance with `1.5`-hour (`90`-minute) maintenance jobs during `[8, 10]`. -/
theorem exists_shift_cut_generation_witness :
    ∃ (inst : MLCPInstance (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2))
      (hfeas : IsMLCPFeasible inst sol)
      (hRel : ∀ q : shiftMaintJobs inst sol ⟨0, .daytime, 0⟩,
        0 ≤ (shiftAPPInstance inst sol hfeas ⟨0, .daytime, 0⟩).release q)
      (hDurEq : ∀ q : shiftMaintJobs inst sol ⟨0, .daytime, 0⟩,
        60 * (shiftAPPInstance inst sol hfeas ⟨0, .daytime, 0⟩).duration q = ((90 : ℕ) : ℝ)),
      let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
      let hc : (0 : ℝ) < 60 := by norm_num
      ¬ RAPPFeasible (shiftScaledRAPPInstance inst sol hfeas s 60 hc (fun _ ↦ 90) hRel hDurEq) ∧
      appMinTeams (shiftAPPInstance inst sol hfeas s) 1 = ⊤ ∧
      (minCutWithFallbackShiftCuts inst sol hfeas s 60 hc (fun _ ↦ 90) hRel hDurEq).Nonempty ∧
      ∀ A ∈ minCutWithFallbackShiftCuts inst sol hfeas s 60 hc (fun _ ↦ 90) hRel hDurEq,
        A.Nonempty ∧ IsSoundBendersCut inst {s} 1 A ∧ ¬ satisfiesBendersCut sol A := by
  have hd : (0 : ℝ) < 3 / 2 := by norm_num
  have hd2 : (3 / 2 : ℝ) ≤ 2 := by norm_num
  let inst := demoDaytimeInst 2 (3 / 2) hd hd2; let s : MaintenanceShift (Fin 1) := ⟨0, .daytime, 0⟩
  let sol : MLCPSolution (Fin 2) (Fin 1) (Fin 1) (fun _ ↦ Fin 2) :=
    { openDay := fun _ ↦ 1, openNight := fun _ ↦ 1, assign := fun _ j _ ↦ if j = 0 then 1 else 0 }
  have hfeas : IsMLCPFeasible inst sol := demoDaytimeInst_feasible hd2 (fun _ ↦ 0)
  have hacts0 : ∀ i : Fin 2, sol.assignedActs i 0 = {0} := fun i ↦ by ext k; fin_cases k; simp [sol]
  have hacts1 : ∀ i : Fin 2, sol.assignedActs i 1 = ∅ := fun i ↦ by ext k; fin_cases k; simp [sol]
  let a₀ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2) := ⟨0, 0, {0}⟩
  let a₁ : MaintJob (Fin 2) (Fin 1) (fun _ ↦ Fin 2) := ⟨1, 0, {0}⟩
  have hSetEq : shiftMaintJobs inst sol s = {a₀, a₁} := by
    ext ⟨i, j, acts⟩; rw [mem_shiftMaintJobs_iff]; dsimp only
    cases j using Fin.cases with
    | zero =>
      rw [hacts0 i, (demoDaytimeInst_moShift_zero hd2 i).2]
      fin_cases i <;> simp +contextual [a₀, a₁, s]
    | succ m =>
      obtain rfl : m = 0 := Subsingleton.elim m 0
      change (acts = sol.assignedActs i 1 ∧ acts.Nonempty ∧ inst.moShift i 1 = s) ↔ _; rw [hacts1 i]
      refine ⟨fun ⟨hE, hNe, _⟩ ↦ absurd (hE ▸ hNe) Finset.not_nonempty_empty, fun hMem ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with hEq | hEq <;> exact absurd (congrArg MaintJob.mo hEq : (1 : Fin 2) = 0)
        (by decide)
  have hCard : (shiftMaintJobs inst sol s).card = 2 := by
    rw [hSetEq, Finset.card_pair]; intro h; injection h with h0; omega
  have hQMo : ∀ q : shiftMaintJobs inst sol s, q.1.mo = 0 ∧ q.1.acts = {0} := fun q ↦ by
    have hMem : q.1 ∈ ({a₀, a₁} : Finset _) := hSetEq ▸ q.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with hEq | hEq <;> rw [hEq] <;> exact ⟨rfl, rfl⟩
  have hRel : ∀ q : shiftMaintJobs inst sol s,
      0 ≤ (shiftAPPInstance inst sol hfeas s).release q := fun q ↦ by
    simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_release]
    rw [(hQMo q).1, inst.moJobRelease_of_daytime (demoDaytimeInst_moShift_zero hd2 q.1.unit).1]
    norm_num [inst, demoDaytimeInst]
  have hDurEq : ∀ q : shiftMaintJobs inst sol s,
      60 * (shiftAPPInstance inst sol hfeas s).duration q = ((90 : ℕ) : ℝ) := fun q ↦ by
    simp only [shiftAPPInstance_def, MLCPInstance.jobSetAPPInstance_duration,
      MLCPInstance.jobDuration_def, (hQMo q).2]; norm_num [inst, demoDaytimeInst]
  have hc60 : (0 : ℝ) < 60 := by norm_num
  let rapp := shiftScaledRAPPInstance inst sol hfeas s 60 hc60 (fun _ ↦ 90) hRel hDurEq
  have hInstantsSub : (Finset.univ : Finset (shiftMaintJobs inst sol s)).biUnion rapp.jobInstants ⊆
      Finset.Icc 480 600 := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨q, _, hxq⟩
    simp only [rapp, shiftScaledRAPPInstance_def, APPInstance.toRAPPInstance_jobInstants,
      APPInstance.scalePos_release, APPInstance.scalePos_deadline, shiftAPPInstance_def,
      MLCPInstance.jobSetAPPInstance_release, MLCPInstance.jobSetAPPInstance_deadline,
      windowInstants_def] at hxq
    rw [(hQMo q).1, inst.moJobRelease_of_daytime (demoDaytimeInst_moShift_zero hd2 q.1.unit).1]
      at hxq
    have hfl : ⌊(60 : ℝ) * 8⌋₊ = 480 := by norm_num
    have hcl : ⌈(60 : ℝ) * 10⌉₊ = 600 := by norm_num
    rwa [show inst.startTime q.1.unit 0 = 8 from rfl,
      show inst.endTime q.1.unit 0 = 10 from rfl, hfl, hcl] at hxq
  have hNotRapp : ¬ RAPPFeasible rapp := by
    refine (not_rappFeasible_of_card_biUnion_lt (S := Finset.univ) ?_).2
    have hCardLe : ((Finset.univ : Finset (shiftMaintJobs inst sol s)).biUnion
        rapp.jobInstants).card ≤ 121 := (Finset.card_le_card hInstantsSub).trans (by simp)
    have hSumDur : ∑ q ∈ (Finset.univ : Finset (shiftMaintJobs inst sol s)), rapp.intDur q =
        180 := by
      simp only [rapp, shiftScaledRAPPInstance_def, APPInstance.toRAPPInstance_intDur]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hCard]; rfl
    omega
  have hTop : appMinTeams (shiftAPPInstance inst sol hfeas s) 1 = ⊤ := by
    rw [← appMinTeams_scalePos (shiftAPPInstance inst sol hfeas s) 60 hc60 1]
    exact appMinTeams_one_eq_top_of_not_rappFeasible
      (by dsimp only [rapp] at hNotRapp; rwa [shiftScaledRAPPInstance_def] at hNotRapp)
  obtain ⟨hCutsNe, _, hCutsSpec⟩ :=
    minCutWithFallbackShiftCuts_sound hfeas hc60 (intDur := fun _ ↦ 90) (hRel := hRel)
      (hDurEq := hDurEq) (Finset.mem_singleton_self s) hTop
  exact ⟨inst, sol, hfeas, hRel, hDurEq, hNotRapp, hTop, hCutsNe,
    fun A hA ↦ ⟨(hCutsSpec A hA).1, (hCutsSpec A hA).2.2.1, (hCutsSpec A hA).2.2.2⟩⟩

end MinCutLBBDIntegration

end Papers.arxiv_2103_00454
