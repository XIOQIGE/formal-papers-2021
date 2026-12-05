module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Guillot, El-Houssaine Aghezzaf,
   Nour-Eddin El Faouzi, Angelo Furno, "Optimal Subgraph on Disturbed Network", arXiv:2105.02600
   (v1), https://arxiv.org/abs/2105.02600. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02600.Correspondence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Operational Line-Threshold Scenarios and Network Benchmarks

This module formalizes the operational line-selection scenario construction of Section 5.2
(`\label{sec:Analysis}`, lines 388–446) of Guillot, Aghezzaf, El Faouzi, and Furno
(`arXiv:2105.02600v1`), together with concrete intended-domain network witnesses modeled on
Figures 1–4 (`\label{fig:PTN}`–`\label{fig:PTNetVSol.png}`):

1. **Line open-stop fractions and threshold partitions** (line 391): for a transit line
   `l : Finset V`, `remainingOpenFraction vStar l = |vStar ∩ l| / |l|` lies in `[0, 1]` and
   partitions any finite line set `L` into kept lines `L_k^t = {l ∈ L | p_{ros}(l) ≥ t}` and
   deleted lines `L_d^t = {l ∈ L | p_{ros}(l) < t}`.
2. **Scenario stop sets and access-unfeasibility profiles** (lines 393 & 443–445): removing stops
   of deleted lines yields `V_S = vStar \ ⋃_{l ∈ L_d^t} l`, access slack
   `uf(u) = k[u] d_{acc}(u) - d_{acc}^{V_S}(u)`, and violated centroids
   `UF_S = {u ∈ U | uf(u) < 0}`. We prove that `UF_S = ∅` for `t ≤ 0` when `vStar` is feasible,
   that both `|L_d^t|` and `|UF_S|` are monotone non-decreasing in `t`, and that stops outside
   all lines in `L` (such as stops on short lines with `≤ 10` stops omitted from `L`) remain open
   for every `t`.
3. **Intended-domain network witness**: a concrete 6-stop, 3-centroid transit network realizing
   joint feasibility and optimality of OSDNP, the MILP `(P)`, and threshold scenarios.

## Main declarations

- `Papers.«arxiv-2105.02600».SubgraphProblem.remainingOpenFraction`: fraction
  `p_{ros}^{V^*_{sol}}(l) = |V^*_{sol} ∩ l| / |l|` of open stops on a line `l`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.keptLines`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.deletedLines`: threshold partition `(L_k^t, L_d^t)`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.scenarioStops`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.accessSlack`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.unfeasibleCentroids`: scenario stop subset `V_S`,
  slack `uf(u)`, and violated centroid set `UF_S`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.unfeasibleCentroids_mono`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.notMem_unfeasibleCentroids_of_protected_stop`:
  monotonicity of unfeasible centroids with `t` and preservation of centroids served by stops
  outside `L`.
- `Papers.«arxiv-2105.02600».exampleNetwork`, `Papers.«arxiv-2105.02600».exampleProblem`,
  `Papers.«arxiv-2105.02600».exampleProblem_isFeasibleSubgraph`: concrete 6-stop, 3-centroid
  network witness.

## Source correspondence

Compiled source `main.tex` (`arXiv:2105.02600v1`), Section 5.2
(`\label{sec:Analysis}`, lines 388–446) and Figures 1–4 (lines 63–121):

- Line 391 (`p_{ros}^{V^*_{sol}}(l)`, `L_k^t`, `L_d^t`): `remainingOpenFraction`, `keptLines`,
  `deletedLines`, `keptLines_union_deletedLines`, `disjoint_keptLines_deletedLines`,
  `deletedLines_mono`.
- Line 393 (`V_S`, `uf(u)`, `UF_S`): `scenarioStops`, `accessSlack`, `unfeasibleCentroids`.
- Lines 443–445 (residual coverage by short-line stops and monotonic growth of `|L_d^t|` and
  `|UF_S|` with `t`): `unfeasibleCentroids_eq_empty_of_nonpos`, `unfeasibleCentroids_mono`,
  `notMem_unfeasibleCentroids_of_protected_stop`.

## Formalization notes

- In `main.tex` line 391, the percentage of remaining open stops of line `l` is written
  `$p_{ros}^{V^*_{sol}}(l) = \frac{|V^*_{sol}|}{|l|}$` instead of
  `$\frac{|V^*_{sol} \cap l|}{|l|}$`. Here `remainingOpenFraction` uses `(vStar ∩ l).card`.
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_02600

open Finset SimpleGraph

noncomputable section

namespace SubgraphProblem

section LineScenarios

variable {V : Type*} [DecidableEq V]

/-- Fraction `p_{ros}^{V^*_{sol}}(l) = |V^*_{sol} ∩ l| / |l|` of stops of line `l` remaining open
in `vStar` (`0` when `l = ∅`). -/
def remainingOpenFraction (vStar l : Finset V) : ℝ :=
  if l.card = 0 then 0 else ((vStar ∩ l).card : ℝ) / (l.card : ℝ)

/-- Definitional equality for `remainingOpenFraction`. -/
lemma remainingOpenFraction_def (vStar l : Finset V) :
    remainingOpenFraction vStar l =
      if l.card = 0 then 0 else ((vStar ∩ l).card : ℝ) / (l.card : ℝ) :=
  rfl

/-- Evaluation of `remainingOpenFraction` on a nonempty line `l`. -/
lemma remainingOpenFraction_of_nonempty (vStar : Finset V) {l : Finset V} (hl : l.Nonempty) :
    remainingOpenFraction vStar l = ((vStar ∩ l).card : ℝ) / (l.card : ℝ) := by
  simp [remainingOpenFraction_def, hl.card_ne_zero]

/-- `remainingOpenFraction` is always non-negative. -/
lemma remainingOpenFraction_nonneg (vStar l : Finset V) :
    0 ≤ remainingOpenFraction vStar l := by
  dsimp only [remainingOpenFraction]
  split_ifs
  · exact le_refl 0
  · positivity

/-- `remainingOpenFraction` is always at most `1`. -/
lemma remainingOpenFraction_le_one (vStar l : Finset V) :
    remainingOpenFraction vStar l ≤ 1 := by
  dsimp only [remainingOpenFraction]
  split_ifs with hZero
  · exact zero_le_one
  · have hPos : (0 : ℝ) < (l.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hZero)
    rw [div_le_one hPos]
    exact Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)

/-- Kept lines `L_k^t = {l ∈ L | p_{ros}^{V^*_{sol}}(l) ≥ t}` at threshold `t`. -/
def keptLines (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) : Finset (Finset V) :=
  L.filter (fun l ↦ t ≤ remainingOpenFraction vStar l)

/-- Definitional equality for `keptLines`. -/
lemma keptLines_def (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    keptLines L vStar t = L.filter (fun l ↦ t ≤ remainingOpenFraction vStar l) :=
  rfl

/-- Membership characterization for `keptLines`. -/
@[simp, grind =]
lemma mem_keptLines_iff {L : Finset (Finset V)} {vStar : Finset V} {t : ℝ} {l : Finset V} :
    l ∈ keptLines L vStar t ↔ l ∈ L ∧ t ≤ remainingOpenFraction vStar l := by
  simp [keptLines_def]

/-- Deleted lines `L_d^t = {l ∈ L | p_{ros}^{V^*_{sol}}(l) < t}` at threshold `t`. -/
def deletedLines (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) : Finset (Finset V) :=
  L.filter (fun l ↦ remainingOpenFraction vStar l < t)

/-- Definitional equality for `deletedLines`. -/
lemma deletedLines_def (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    deletedLines L vStar t = L.filter (fun l ↦ remainingOpenFraction vStar l < t) :=
  rfl

/-- Membership characterization for `deletedLines`. -/
@[simp, grind =]
lemma mem_deletedLines_iff {L : Finset (Finset V)} {vStar : Finset V} {t : ℝ} {l : Finset V} :
    l ∈ deletedLines L vStar t ↔ l ∈ L ∧ remainingOpenFraction vStar l < t := by
  simp [deletedLines_def]

/-- `keptLines` and `deletedLines` cover `L`. -/
@[simp, grind =]
lemma keptLines_union_deletedLines (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    keptLines L vStar t ∪ deletedLines L vStar t = L := by
  ext l
  simp only [Finset.mem_union, mem_keptLines_iff, mem_deletedLines_iff]
  constructor
  · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  · intro hl
    rcases le_or_gt t (remainingOpenFraction vStar l) with hGe | hLt
    · exact Or.inl ⟨hl, hGe⟩
    · exact Or.inr ⟨hl, hLt⟩

/-- `keptLines` and `deletedLines` are disjoint. -/
lemma disjoint_keptLines_deletedLines (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    Disjoint (keptLines L vStar t) (deletedLines L vStar t) := by
  rw [Finset.disjoint_left]
  intro l hKept hDel
  have hGe := (mem_keptLines_iff.1 hKept).2
  have hLt := (mem_deletedLines_iff.1 hDel).2
  linarith

/-- Cardinality partition `|L_k^t| + |L_d^t| = |L|`. -/
lemma card_keptLines_add_card_deletedLines (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    (keptLines L vStar t).card + (deletedLines L vStar t).card = L.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_keptLines_deletedLines L vStar t),
    keptLines_union_deletedLines]

/-- Increasing the threshold `t` enlarges the set of deleted lines `L_d^t`. -/
lemma deletedLines_mono (L : Finset (Finset V)) (vStar : Finset V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    deletedLines L vStar t₁ ⊆ deletedLines L vStar t₂ := by
  intro l hl
  rcases mem_deletedLines_iff.1 hl with ⟨hlMem, hlLt⟩
  exact mem_deletedLines_iff.2 ⟨hlMem, lt_of_lt_of_le hlLt ht⟩

/-- For `t ≤ 0`, no lines are deleted (`L_d^t = ∅`). -/
lemma deletedLines_eq_empty_of_nonpos (L : Finset (Finset V)) (vStar : Finset V) {t : ℝ}
    (ht : t ≤ 0) :
    deletedLines L vStar t = ∅ := by
  ext l
  simp only [mem_deletedLines_iff, Finset.notMem_empty, iff_false, not_and, not_lt]
  intro _
  exact le_trans ht (remainingOpenFraction_nonneg vStar l)

/-- For `1 < t`, every line in `L` is deleted (`L_d^t = L`). -/
lemma deletedLines_eq_self_of_one_lt (L : Finset (Finset V)) (vStar : Finset V) {t : ℝ}
    (ht : 1 < t) :
    deletedLines L vStar t = L := by
  ext l
  simp only [mem_deletedLines_iff, and_iff_left_iff_imp]
  intro _
  exact lt_of_le_of_lt (remainingOpenFraction_le_one vStar l) ht

/-- Scenario stop subset `V_S = V^*_{sol} \ ⋃_{l ∈ L_d^t} l` obtained by removing stops on
deleted lines. -/
def scenarioStops (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) : Finset V :=
  vStar \ (deletedLines L vStar t).biUnion id

/-- Definitional equality for `scenarioStops`. -/
lemma scenarioStops_def (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    scenarioStops L vStar t = vStar \ (deletedLines L vStar t).biUnion id :=
  rfl

/-- Every scenario stop belongs to `vStar`. -/
lemma scenarioStops_subset (L : Finset (Finset V)) (vStar : Finset V) (t : ℝ) :
    scenarioStops L vStar t ⊆ vStar :=
  Finset.sdiff_subset

/-- Increasing the threshold `t` shrinks `scenarioStops`. -/
lemma scenarioStops_anti (L : Finset (Finset V)) (vStar : Finset V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    scenarioStops L vStar t₂ ⊆ scenarioStops L vStar t₁ := by
  intro v hv
  simp only [scenarioStops_def, Finset.mem_sdiff] at hv ⊢
  exact ⟨hv.1, fun hMem ↦
    hv.2 (Finset.biUnion_subset_biUnion_of_subset_left id (deletedLines_mono L vStar ht) hMem)⟩

/-- For `t ≤ 0`, `scenarioStops L vStar t = vStar`. -/
lemma scenarioStops_eq_of_nonpos (L : Finset (Finset V)) (vStar : Finset V) {t : ℝ} (ht : t ≤ 0) :
    scenarioStops L vStar t = vStar := by
  simp [scenarioStops_def, deletedLines_eq_empty_of_nonpos L vStar ht]

/-- Stops in `vStar` outside every line in `L` (e.g., stops belonging only to short lines omitted
from `L`) remain in `scenarioStops L vStar t` for every threshold `t : ℝ`. -/
lemma subset_scenarioStops_of_disjoint_lines {L : Finset (Finset V)} {vStar vKeep : Finset V}
    (hKeepSub : vKeep ⊆ vStar) (hDisj : ∀ l ∈ L, Disjoint vKeep l) (t : ℝ) :
    vKeep ⊆ scenarioStops L vStar t := by
  intro v hvKeep
  simp only [scenarioStops_def, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, not_exists, not_and]
  refine ⟨hKeepSub hvKeep, fun l hlDel hvLine ↦ ?_⟩
  have hlMem : l ∈ L := (mem_deletedLines_iff.1 hlDel).1
  exact Finset.disjoint_left.1 (hDisj l hlMem) hvKeep hvLine

end LineScenarios

section UnfeasibilityProfile

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Access-time feasibility slack `uf(u) = k[u] d_{acc}(u) - d_{acc}^{V_S}(u)` for centroid `u`
relative to a nonempty stop subset `vS`. -/
def accessSlack (I : SubgraphProblem U V) (vS : Finset V) (hvS : vS.Nonempty) (u : U) : ℝ :=
  I.accessFactor u * I.net.dAcc u - I.net.dAccSubset vS hvS u

/-- Definitional equality for `accessSlack`. -/
lemma accessSlack_def (I : SubgraphProblem U V) (vS : Finset V) (hvS : vS.Nonempty) (u : U) :
    I.accessSlack vS hvS u =
      I.accessFactor u * I.net.dAcc u - I.net.dAccSubset vS hvS u :=
  rfl

/-- Set of violated urban centroids `UF_S = {u ∈ U | uf(u) < 0}` under stop subset `vS`. -/
def unfeasibleCentroids (I : SubgraphProblem U V) (vS : Finset V) (hvS : vS.Nonempty) :
    Finset U :=
  Finset.univ.filter (fun u ↦ I.accessSlack vS hvS u < 0)

/-- Definitional equality for `unfeasibleCentroids`. -/
lemma unfeasibleCentroids_def (I : SubgraphProblem U V) (vS : Finset V) (hvS : vS.Nonempty) :
    I.unfeasibleCentroids vS hvS = Finset.univ.filter (fun u ↦ I.accessSlack vS hvS u < 0) :=
  rfl

/-- Membership characterization for `unfeasibleCentroids`. -/
@[simp, grind =]
lemma mem_unfeasibleCentroids_iff (I : SubgraphProblem U V) (vS : Finset V) (hvS : vS.Nonempty)
    {u : U} :
    u ∈ I.unfeasibleCentroids vS hvS ↔
      I.accessFactor u * I.net.dAcc u < I.net.dAccSubset vS hvS u := by
  simp [unfeasibleCentroids_def, accessSlack_def]

/-- For a feasible subgraph `vStar` and `t ≤ 0`, `UF_S` is empty. -/
theorem unfeasibleCentroids_eq_empty_of_nonpos (I : SubgraphProblem U V) (L : Finset (Finset V))
    {vStar : Finset V} (hFeas : I.IsFeasibleSubgraph vStar) {t : ℝ} (ht : t ≤ 0)
    (hvS : (scenarioStops L vStar t).Nonempty) :
    I.unfeasibleCentroids (scenarioStops L vStar t) hvS = ∅ := by
  ext u
  simp only [mem_unfeasibleCentroids_iff, Finset.notMem_empty, iff_false, not_lt]
  have hEq : scenarioStops L vStar t = vStar := scenarioStops_eq_of_nonpos L vStar ht
  have hAcc := hFeas.access_le u
  simpa only [hEq] using hAcc

/-- Increasing the threshold `t` monotonically enlarges the violated centroid set `UF_S`
(Section 5.2, line 445). -/
theorem unfeasibleCentroids_mono (I : SubgraphProblem U V) (L : Finset (Finset V))
    (vStar : Finset V) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hvS₁ : (scenarioStops L vStar t₁).Nonempty) (hvS₂ : (scenarioStops L vStar t₂).Nonempty) :
    I.unfeasibleCentroids (scenarioStops L vStar t₁) hvS₁ ⊆
      I.unfeasibleCentroids (scenarioStops L vStar t₂) hvS₂ := by
  intro u hu
  rw [mem_unfeasibleCentroids_iff] at hu ⊢
  have hSub := scenarioStops_anti L vStar ht
  exact lt_of_lt_of_le hu (I.net.dAccSubset_anti hvS₂ hvS₁ hSub u)

/-- Any centroid `u` served within `k[u] d_{acc}(u)` by a protected stop subset `vKeep ⊆ vStar`
disjoint from all lines in `L` never becomes unfeasible for any threshold `t : ℝ`
(Section 5.2, line 443). -/
theorem notMem_unfeasibleCentroids_of_protected_stop (I : SubgraphProblem U V)
    (L : Finset (Finset V)) {vStar vKeep : Finset V} (hKeepSub : vKeep ⊆ vStar)
    (hDisj : ∀ l ∈ L, Disjoint vKeep l) {u : U} {v₀ : V} (hv₀ : v₀ ∈ vKeep)
    (hBound : I.net.accessTime u v₀ ≤ I.accessFactor u * I.net.dAcc u) (t : ℝ)
    (hvS : (scenarioStops L vStar t).Nonempty) :
    u ∉ I.unfeasibleCentroids (scenarioStops L vStar t) hvS := by
  rw [mem_unfeasibleCentroids_iff, not_lt]
  have hv₀Mem : v₀ ∈ scenarioStops L vStar t :=
    subset_scenarioStops_of_disjoint_lines hKeepSub hDisj t hv₀
  exact le_trans (I.net.dAccSubset_le hvS u hv₀Mem) hBound

end UnfeasibilityProfile

end SubgraphProblem

/-! ### Concrete Non-Degenerate Intended-Domain Benchmark (6 Stops, 3 Centroids) -/

section ConcreteNetworkWitness

/-- 6-stop public transportation graph `PTN` (`\label{fig:PTN}`) with 7 edges:
`{0,1}`, `{0,2}`, `{1,2}`, `{1,3}`, `{2,4}`, `{3,5}`, `{4,5}`. -/
def examplePtn : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 4), s(3, 5), s(4, 5)}

/-- Concrete 6-stop, 3-centroid transit and urban access network realizing Figures 1–3
(`\label{fig:PTN}`–`\label{fig:PTNetUNetAccess}`). Centroids `0, 1, 2` have nearest stops
`acc(0) = 0`, `acc(1) = 1`, `acc(2) = 2` with `d_{acc}(u) = 2` for every `u : Fin 3`. -/
def exampleNetwork : TransitNetwork (Fin 3) (Fin 6) where
  ptn := examplePtn
  edgeCost _ := 3
  edgeCost_nonneg _ := by norm_num
  shortestPathCost v₁ v₂ := if v₁ = v₂ then 0 else 3
  shortestPathCost_nonneg v₁ v₂ := by
    split_ifs <;> norm_num
  accessTime u v := if u.val = v.val then 2 else 4
  accessTime_nonneg u v := by
    split_ifs <;> norm_num
  demand u₁ u₂ := if u₁ = u₂ then 0 else 10

/-- Minimum access time in `exampleNetwork` equals `2` for every centroid `u : Fin 3`. -/
lemma exampleNetwork_dAcc (u : Fin 3) : exampleNetwork.dAcc u = 2 := by
  refine le_antisymm ?_ ?_
  · let v₀ : Fin 6 := ⟨u.val, by omega⟩
    have hLe := exampleNetwork.dAcc_le u v₀
    have hEq : exampleNetwork.accessTime u v₀ = 2 := by
      simp [exampleNetwork, v₀]
    linarith
  · rw [TransitNetwork.dAcc_def, TransitNetwork.le_dAccSubset_iff]
    intro v _
    simp only [exampleNetwork]
    split_ifs <;> norm_num

/-- Concrete OSDNP instance on `exampleNetwork` with `p_{elim} = 1 / 2`, `α = 2`, and `k[u] = 2`. -/
def exampleProblem : SubgraphProblem (Fin 3) (Fin 6) where
  net := exampleNetwork
  pElim := 1 / 2
  pElim_nonneg := by norm_num
  pElim_le_one := by norm_num
  alpha := 2
  one_lt_alpha := by norm_num
  accessFactor _ := 2
  accessFactor_nonneg _ := by norm_num

/-- 3-stop candidate subgraph `{0, 1, 2}` deleting `50%` of the `6` stops in `exampleProblem`. -/
def exampleSolution : Finset (Fin 6) :=
  {0, 1, 2}

/-- Joint non-vacuity witness: `exampleSolution` satisfies all OSDNP feasibility constraints `A)`,
`B)`, and `C)` on `exampleProblem`. -/
theorem exampleProblem_isFeasibleSubgraph :
    exampleProblem.IsFeasibleSubgraph exampleSolution := by
  have hv : exampleSolution.Nonempty := ⟨0, by simp [exampleSolution]⟩
  refine ⟨hv, fun u ↦ ?_, fun u₁ u₂ ↦ ?_, ?_⟩
  · have hDAcc : exampleProblem.net.dAcc u = 2 := exampleNetwork_dAcc u
    let v₀ : Fin 6 := ⟨u.val, by omega⟩
    have hv₀ : v₀ ∈ exampleSolution := by
      fin_cases u <;> simp [exampleSolution, v₀]
    have hSubLe := exampleProblem.net.dAccSubset_le hv u hv₀
    have hAccEq : exampleProblem.net.accessTime u v₀ = 2 := by
      simp [exampleProblem, exampleNetwork, v₀]
    have hk : exampleProblem.accessFactor u = 2 := rfl
    rw [hk, hDAcc]
    linarith
  · have hDAcc₁ : exampleProblem.net.dAcc u₁ = 2 := exampleNetwork_dAcc u₁
    have hDAcc₂ : exampleProblem.net.dAcc u₂ = 2 := exampleNetwork_dAcc u₂
    let v₁ : Fin 6 := ⟨u₁.val, by omega⟩
    let v₂ : Fin 6 := ⟨u₂.val, by omega⟩
    have hv₁ : v₁ ∈ exampleSolution := by
      fin_cases u₁ <;> simp [exampleSolution, v₁]
    have hv₂ : v₂ ∈ exampleSolution := by
      fin_cases u₂ <;> simp [exampleSolution, v₂]
    have hSub₁ := exampleProblem.net.dAccSubset_le hv u₁ hv₁
    have hSub₂ := exampleProblem.net.dAccSubset_le hv u₂ hv₂
    have hAcc₁ : exampleProblem.net.accessTime u₁ v₁ = 2 := by
      simp [exampleProblem, exampleNetwork, v₁]
    have hAcc₂ : exampleProblem.net.accessTime u₂ v₂ = 2 := by
      simp [exampleProblem, exampleNetwork, v₂]
    have hPcNonneg : 0 ≤ exampleProblem.net.shortestPathCost
        (exampleProblem.net.acc u₁) (exampleProblem.net.acc u₂) :=
      exampleProblem.net.shortestPathCost_nonneg _ _
    simp only [TransitNetwork.optTravelTime_def, TransitNetwork.optTravelTimeFull_eq]
    have hAlpha : exampleProblem.alpha = 2 := rfl
    rw [hAlpha, hDAcc₁, hDAcc₂]
    linarith
  · have hCard : exampleSolution.card = 3 := by decide
    have hTotal : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    have hP : exampleProblem.pElim = 1 / 2 := rfl
    rw [hCard, hTotal, hP]
    norm_num

/-- `exampleProblem` admits both an optimal subgraph for OSDNP and an optimal MILP solution for
`(P)` with upper bound `M = 10`. -/
theorem exists_exampleProblem_optimal_solutions :
    (∃ vStar : Finset (Fin 6), exampleProblem.IsOptimalSubgraph vStar) ∧
    (∃ (xStar : Fin 6 → ℕ) (dStar : Fin 3 → ℝ),
      exampleProblem.IsProgramOptimal 10 xStar dStar) := by
  have hne : ∃ vSol : Finset (Fin 6), exampleProblem.IsFeasibleSubgraph vSol :=
    ⟨exampleSolution, exampleProblem_isFeasibleSubgraph⟩
  have hM : ∀ (u : Fin 3) (v : Fin 6), exampleProblem.net.accessTime u v ≤ 10 := by
    intro u v
    simp only [exampleProblem, exampleNetwork]
    split_ifs <;> norm_num
  exact ⟨exampleProblem.exists_isOptimalSubgraph_of_nonempty hne,
    exampleProblem.exists_isProgramOptimal_of_nonempty hM hne⟩

end ConcreteNetworkWitness

end

end Papers.arxiv_2105_02600
