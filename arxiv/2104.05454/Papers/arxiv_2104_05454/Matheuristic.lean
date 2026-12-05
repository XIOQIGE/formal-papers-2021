module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Relation
public import Papers.arxiv_2104_05454.MasterProblem
public import Papers.arxiv_2104_05454.RandomShrink

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Start Random Shrink and MILP-Relaxed Matheuristic

Formalization of multi-start `Random Shrink` with diversification edge weights, heuristic `MGCSC`
column pricing along random contraction trajectories, starting column pools from connected
partitions, and the MILP-relaxed matheuristic inside `namespace Papers.arxiv_2104_05454`.

## Main declarations

- `IsSeparatedEdge`, `updateEdgeWeights`, `totalEdgeWeight`, `edgeSelectProb`,
  `totalEdgeWeight_pos`, `sum_edgeSelectProb_eq_one`, `edgeSelectProb_updateEdgeWeights_lt`:
  diversification edge weights and normalized selection probabilities across local optima.
- `IsValidShrinkStep`, `finishGreedy`, `updateBestShrink`, `multiStartRS`: random contraction
  trajectories, greedy completion, incumbent selection, and multi-start Random Shrink, together
  with connectivity, cost consistency, local optimality, and objective domination guarantees.
- `neg_reducedCost_of_reachable_initShrinkMGCSC`,
  `exists_neg_reducedCost_of_shrinkMGCSCObj_neg`: heuristic `MGCSC` pricer soundness along valid
  contraction trajectories.
- `IsRestrictedMPFeasible`, `IsRestrictedMPOptimal`, `extendRestrictedMP`,
  `restrictedMPToPartition`, `exists_isRestrictedMPOptimal`,
  `relaxedMPObj_mono_of_isRestrictedMPOptimal`: restricted integral master problem, primal
  soundness, existence of optimal solutions, and column-pool monotonicity.
- `poolOfPartitions`, `partitionToRestrictedMP`, `exists_isRestrictedMPOptimal_le_pool`,
  `matheuristic_strict_improvement_fin4`: starting column pool from connected partitions,
  domination over every input partition, and strict recombination improvement on `Fin 4`.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 4.1 (`Algorithm 4`, ``, lines 648–688): multi-start Random Shrink,
    `Update_Best`, `Update_Weight`, selection probabilities `Pr[i,j] = w_{ij} / W`, and heuristic
    `MGCSC` pricing (lines 614, 621).
  - Section 4.2 (``, lines 689–693): MILP-relaxed matheuristic.
  - Section 5.1 (``, lines 699–703): starting column pools from Random Shrink.
  - Section 6.4 (``, lines 1614–1624): `RS + Matheur.` combination.

## Formalization Notes

None beyond the `shrinkStep` node-cost update inherited from `RandomShrink`; normalized selection
probabilities `edgeSelectProb` explicitly guard against division by zero via
`G.edgeFinset.Nonempty` and positive edge weights.
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section TotalEdgeWeight

variable {V : Type*} [Fintype V]

/-- Total diversification weight summed across all edges in `G.edgeFinset`. -/
def totalEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e
/-- Definitional unfolding of `totalEdgeWeight`. -/
theorem totalEdgeWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    totalEdgeWeight G w = ∑ e ∈ G.edgeFinset, w e := by rw [totalEdgeWeight]
/-- On a nonempty edge set with positive weights, `totalEdgeWeight G w` is strictly positive. -/
theorem totalEdgeWeight_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    0 < totalEdgeWeight G w := by rw [totalEdgeWeight_def]; exact Finset.sum_pos hw hne

end TotalEdgeWeight

section DiversificationWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An unordered pair `e` is separated by `P` when no part in `P.parts` contains all of `e`. -/
def IsSeparatedEdge (P : Finpartition (Finset.univ : Finset V)) (e : Sym2 V) : Prop :=
  ∀ S ∈ P.parts, ¬∀ v ∈ e, v ∈ S
/-- Definitional unfolding of `IsSeparatedEdge`. -/
theorem isSeparatedEdge_def (P : Finpartition (Finset.univ : Finset V)) (e : Sym2 V) :
    IsSeparatedEdge P e = ∀ S ∈ P.parts, ¬∀ v ∈ e, v ∈ S := by rw [IsSeparatedEdge]
/-- Logical characterization of `IsSeparatedEdge`. -/
@[simp, grind =] theorem isSeparatedEdge_iff (P : Finpartition (Finset.univ : Finset V))
    (e : Sym2 V) : IsSeparatedEdge P e ↔ ∀ S ∈ P.parts, ¬∀ v ∈ e, v ∈ S := by
  rw [isSeparatedEdge_def]
/-- Characterization of `IsSeparatedEdge` on an explicit unordered pair `s(u, v)`. -/
theorem isSeparatedEdge_mk_iff (P : Finpartition (Finset.univ : Finset V)) (u v : V) :
    IsSeparatedEdge P s(u, v) ↔ ∀ S ∈ P.parts, ¬(u ∈ S ∧ v ∈ S) := by
  rw [isSeparatedEdge_iff]; exact forall₂_congr fun S _ ↦ not_congr (by simp)

/-- Diversification weight update adding `1` on separated pairs and `0` otherwise. -/
noncomputable def updateEdgeWeights (P : Finpartition (Finset.univ : Finset V))
    (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ := by
  classical exact if IsSeparatedEdge P e then w e + 1 else w e
/-- Unapplied definitional equality for `updateEdgeWeights`. -/
theorem updateEdgeWeights_def (P : Finpartition (Finset.univ : Finset V)) (w : Sym2 V → ℝ) :
    updateEdgeWeights P w = fun e ↦ by
      classical exact if IsSeparatedEdge P e then w e + 1 else w e := by
  ext e; rw [updateEdgeWeights]
/-- Pointwise evaluation formula for `updateEdgeWeights`. -/
@[simp, grind =] theorem updateEdgeWeights_apply (P : Finpartition (Finset.univ : Finset V))
    (w : Sym2 V → ℝ) (e : Sym2 V) : updateEdgeWeights P w e =
      by classical exact if IsSeparatedEdge P e then w e + 1 else w e := by rw [updateEdgeWeights]
/-- Evaluation of `updateEdgeWeights` on a separated edge. -/
theorem updateEdgeWeights_of_isSeparatedEdge {P : Finpartition (Finset.univ : Finset V)}
    {w : Sym2 V → ℝ} {e : Sym2 V} (h : IsSeparatedEdge P e) :
    updateEdgeWeights P w e = w e + 1 := by
  classical rw [updateEdgeWeights_apply]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot
/-- Evaluation of `updateEdgeWeights` on a non-separated edge. -/
theorem updateEdgeWeights_of_not_isSeparatedEdge {P : Finpartition (Finset.univ : Finset V)}
    {w : Sym2 V → ℝ} {e : Sym2 V} (h : ¬IsSeparatedEdge P e) :
    updateEdgeWeights P w e = w e := by
  classical rw [updateEdgeWeights_apply]; exact ite_eq_right_iff.mpr fun hsep ↦ absurd hsep h
/-- `updateEdgeWeights` never decreases edge weights. -/
theorem le_updateEdgeWeights (P : Finpartition (Finset.univ : Finset V)) (w : Sym2 V → ℝ)
    (e : Sym2 V) : w e ≤ updateEdgeWeights P w e := by
  classical rw [updateEdgeWeights_apply]; split_ifs <;> linarith
/-- Updating positive edge weights preserves strict positivity on every edge of `G`. -/
theorem updateEdgeWeights_pos_on_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    ∀ e ∈ G.edgeFinset, 0 < updateEdgeWeights P w e := fun e he ↦
  (hw e he).trans_le (le_updateEdgeWeights P w e)

/-- Normalized edge selection probability `w e / totalEdgeWeight G w` on `G.edgeFinset`. -/
noncomputable def edgeSelectProb (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeFinset then w e / totalEdgeWeight G w else 0
/-- Unapplied definitional equality for `edgeSelectProb`. -/
theorem edgeSelectProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    edgeSelectProb G w = fun e ↦ if e ∈ G.edgeFinset then w e / totalEdgeWeight G w else 0 := by
  ext e; rw [edgeSelectProb]
/-- Pointwise evaluation formula for `edgeSelectProb`. -/
@[simp, grind =] theorem edgeSelectProb_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (e : Sym2 V) :
    edgeSelectProb G w e = if e ∈ G.edgeFinset then w e / totalEdgeWeight G w else 0 := by
  rw [edgeSelectProb]

/-- Under positive edge weights on `G.edgeFinset`, `edgeSelectProb G w` is nonnegative. -/
theorem edgeSelectProb_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) (e : Sym2 V) : 0 ≤ edgeSelectProb G w e := by
  rw [edgeSelectProb_apply]; split_ifs with he
  · exact div_nonneg (hw e he).le (totalEdgeWeight_pos ⟨e, he⟩ hw).le
  · exact le_rfl

/-- Under nonempty `G.edgeFinset` and positive weights, `edgeSelectProb G w` sums to `1`. -/
theorem sum_edgeSelectProb_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 < w e) :
    ∑ e ∈ G.edgeFinset, edgeSelectProb G w e = 1 := by
  have htot : 0 < totalEdgeWeight G w := totalEdgeWeight_pos hne hw
  have hcongr : ∑ e ∈ G.edgeFinset, edgeSelectProb G w e =
      ∑ e ∈ G.edgeFinset, w e / totalEdgeWeight G w :=
    Finset.sum_congr rfl fun e he ↦ by simp [he]
  rw [hcongr, ← Finset.sum_div, ← totalEdgeWeight_def, div_self htot.ne']

/-- Diversification monotonicity: among equal-weight edges `e₁, e₂ ∈ G.edgeFinset`, a separated
edge `e₁` receives strictly larger updated selection probability than an unseparated edge `e₂`. -/
theorem edgeSelectProb_updateEdgeWeights_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finpartition (Finset.univ : Finset V)} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 < w e) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeFinset) (he₂ : e₂ ∈ G.edgeFinset)
    (hsep₁ : IsSeparatedEdge P e₁) (hsep₂ : ¬IsSeparatedEdge P e₂) (heq : w e₁ = w e₂) :
    edgeSelectProb G (updateEdgeWeights P w) e₂ <
      edgeSelectProb G (updateEdgeWeights P w) e₁ := by
  have htot := totalEdgeWeight_pos ⟨e₁, he₁⟩ (updateEdgeWeights_pos_on_edges G P hw)
  have hp₂ : edgeSelectProb G (updateEdgeWeights P w) e₂ =
      w e₂ / totalEdgeWeight G (updateEdgeWeights P w) := by
    rw [edgeSelectProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd he₂ h,
      updateEdgeWeights_of_not_isSeparatedEdge hsep₂]
  have hp₁ : edgeSelectProb G (updateEdgeWeights P w) e₁ =
      (w e₂ + 1) / totalEdgeWeight G (updateEdgeWeights P w) := by
    rw [edgeSelectProb_apply, ite_eq_left_iff.mpr fun h ↦ absurd he₁ h,
      updateEdgeWeights_of_isSeparatedEdge hsep₁, heq]
  rw [hp₂, hp₁]; exact div_lt_div_of_pos_right (by linarith) htot

end DiversificationWeights

section MultiStartRandomShrink

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single valid contraction step merging two distinct active clusters joined in `G`. -/
def IsValidShrinkStep (G : SimpleGraph V) (sg sg' : ShrinkGraph V) : Prop :=
  ∃ (A B : Finset V) (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts) (hne : A ≠ B),
    (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ sg' = shrinkStep sg hA hB hne
/-- Definitional unfolding of `IsValidShrinkStep`. -/
theorem isValidShrinkStep_def (G : SimpleGraph V) (sg sg' : ShrinkGraph V) :
    IsValidShrinkStep G sg sg' =
      ∃ (A B : Finset V) (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts)
        (hne : A ≠ B), (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ sg' = shrinkStep sg hA hB hne := by
  rw [IsValidShrinkStep]
/-- Logical characterization of `IsValidShrinkStep`. -/
@[simp, grind =] theorem isValidShrinkStep_iff (G : SimpleGraph V) (sg sg' : ShrinkGraph V) :
    IsValidShrinkStep G sg sg' ↔
      ∃ (A B : Finset V) (hA : A ∈ sg.partition.parts) (hB : B ∈ sg.partition.parts)
        (hne : A ≠ B), (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ sg' = shrinkStep sg hA hB hne := by
  rw [isValidShrinkStep_def]

/-- A single valid contraction step preserves `IsConnectedPartition G`. -/
theorem IsValidShrinkStep.isConnectedPartition {G : SimpleGraph V} {sg sg' : ShrinkGraph V}
    (hstep : IsValidShrinkStep G sg sg') (hP : IsConnectedPartition G sg.partition) :
    IsConnectedPartition G sg'.partition := by
  obtain ⟨A, B, hA, hB, hne, hAB, rfl⟩ := (isValidShrinkStep_iff G sg sg').1 hstep
  exact shrinkStep_isConnectedPartition hP hA hB hne hAB
/-- A single valid contraction step preserves `IsGCCPConsistent c`. -/
theorem IsValidShrinkStep.isGCCPConsistent [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {sg sg' : ShrinkGraph V} (hstep : IsValidShrinkStep G sg sg') (hsg : IsGCCPConsistent c sg) :
    IsGCCPConsistent c sg' := by
  obtain ⟨A, B, hA, hB, hne, -, rfl⟩ := (isValidShrinkStep_iff G sg sg').1 hstep
  exact shrinkStep_isGCCPConsistent hsg hA hB hne
/-- A single valid contraction step preserves `IsMGCSCConsistent c γ`. -/
theorem IsValidShrinkStep.isMGCSCConsistent [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {γ : V → ℝ} {sg sg' : ShrinkGraph V} (hstep : IsValidShrinkStep G sg sg')
    (hsg : IsMGCSCConsistent c γ sg) : IsMGCSCConsistent c γ sg' := by
  obtain ⟨A, B, hA, hB, hne, -, rfl⟩ := (isValidShrinkStep_iff G sg sg').1 hstep
  exact shrinkStep_isMGCSCConsistent hsg hA hB hne

/-- Any finite sequence of valid contraction steps preserves `IsConnectedPartition G`. -/
theorem reflTransGen_isValidShrinkStep_isConnectedPartition {G : SimpleGraph V}
    {sg sg' : ShrinkGraph V} (hreach : Relation.ReflTransGen (IsValidShrinkStep G) sg sg')
    (hP : IsConnectedPartition G sg.partition) : IsConnectedPartition G sg'.partition := by
  induction hreach with
  | refl => exact hP
  | tail _ hstep ih => exact hstep.isConnectedPartition ih
/-- Any finite sequence of valid contraction steps preserves `IsGCCPConsistent c`. -/
theorem reflTransGen_isValidShrinkStep_isGCCPConsistent [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {sg sg' : ShrinkGraph V}
    (hreach : Relation.ReflTransGen (IsValidShrinkStep G) sg sg')
    (hsg : IsGCCPConsistent c sg) : IsGCCPConsistent c sg' := by
  induction hreach with
  | refl => exact hsg
  | tail _ hstep ih => exact hstep.isGCCPConsistent ih
/-- Any finite sequence of valid contraction steps preserves `IsMGCSCConsistent c γ`. -/
theorem reflTransGen_isValidShrinkStep_isMGCSCConsistent [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {sg sg' : ShrinkGraph V}
    (hreach : Relation.ReflTransGen (IsValidShrinkStep G) sg sg')
    (hsg : IsMGCSCConsistent c γ sg) : IsMGCSCConsistent c γ sg' := by
  induction hreach with
  | refl => exact hsg
  | tail _ hstep ih => exact hstep.isMGCSCConsistent ih

/-- Greedy completion operator iterating `greedyOneStep G` `Fintype.card V` times from `sg`. -/
noncomputable def finishGreedy (G : SimpleGraph V) (sg : ShrinkGraph V) : ShrinkGraph V :=
  (greedyOneStep G)^[Fintype.card V] sg
/-- Definitional unfolding of `finishGreedy`. -/
theorem finishGreedy_def (G : SimpleGraph V) (sg : ShrinkGraph V) :
    finishGreedy G sg = (greedyOneStep G)^[Fintype.card V] sg := by rw [finishGreedy]
/-- Running `finishGreedy` from `initShrinkGCCP c` coincides with `greedyShrink G c`. -/
@[simp] theorem finishGreedy_initShrinkGCCP [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    finishGreedy G (initShrinkGCCP c) = greedyShrink G c := by
  rw [finishGreedy_def, greedyShrink_def]

private lemma iterate_greedyOneStep_inv (G : SimpleGraph V) (P : ShrinkGraph V → Prop)
    (hstep : ∀ s, P s → P (greedyOneStep G s)) {sg : ShrinkGraph V} (h0 : P sg) :
    ∀ k : ℕ, P ((greedyOneStep G)^[k] sg)
  | 0 => h0
  | k + 1 => by
      rw [Function.iterate_succ_apply']; exact hstep _ (iterate_greedyOneStep_inv G P hstep h0 k)

private lemma iterate_greedyOneStep_shrinkGCCPObj_le (G : SimpleGraph V) (sg : ShrinkGraph V) :
    ∀ k : ℕ, shrinkGCCPObj ((greedyOneStep G)^[k] sg) ≤ shrinkGCCPObj sg
  | 0 => le_rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact (greedyOneStep_shrinkGCCPObj_le G _).trans
        (iterate_greedyOneStep_shrinkGCCPObj_le G sg k)

/-- `finishGreedy G sg` is always a fixed point of `greedyOneStep G`. -/
theorem finishGreedy_fixed (G : SimpleGraph V) (sg : ShrinkGraph V) :
    greedyOneStep G (finishGreedy G sg) = finishGreedy G sg := by
  rw [finishGreedy_def]
  exact (greedyOneStep_iterate_stabilizes G sg (Finpartition.card_parts_le_card _)).1
/-- `finishGreedy` preserves `IsConnectedPartition G`. -/
theorem finishGreedy_isConnectedPartition {G : SimpleGraph V} {sg : ShrinkGraph V}
    (hP : IsConnectedPartition G sg.partition) :
    IsConnectedPartition G (finishGreedy G sg).partition := by
  rw [finishGreedy_def]
  exact iterate_greedyOneStep_inv G (fun s ↦ IsConnectedPartition G s.partition)
    (fun _ ↦ greedyOneStep_isConnectedPartition) hP (Fintype.card V)
/-- `finishGreedy` preserves `IsGCCPConsistent c`. -/
theorem finishGreedy_isGCCPConsistent [LinearOrder V] (G : SimpleGraph V) {c : V → V → ℝ}
    {sg : ShrinkGraph V} (hsg : IsGCCPConsistent c sg) :
    IsGCCPConsistent c (finishGreedy G sg) := by
  rw [finishGreedy_def]; exact iterate_greedyOneStep_inv G (IsGCCPConsistent c)
    (fun _ ↦ greedyOneStep_isGCCPConsistent) hsg (Fintype.card V)
/-- `finishGreedy` never increases `shrinkGCCPObj`. -/
theorem finishGreedy_shrinkGCCPObj_le (G : SimpleGraph V) (sg : ShrinkGraph V) :
    shrinkGCCPObj (finishGreedy G sg) ≤ shrinkGCCPObj sg := by
  rw [finishGreedy_def]; exact iterate_greedyOneStep_shrinkGCCPObj_le G sg (Fintype.card V)

/-- For any `sg` reachable from `initShrinkGCCP c`, `finishGreedy G sg` is a fixed point of
`greedyOneStep G`, connected, `GCCP`-consistent, and locally optimal. -/
theorem finishGreedy_of_reachable [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {sg : ShrinkGraph V}
    (hreach : Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) sg) :
    greedyOneStep G (finishGreedy G sg) = finishGreedy G sg ∧
      IsConnectedPartition G (finishGreedy G sg).partition ∧
      IsGCCPConsistent c (finishGreedy G sg) ∧
      ∀ A ∈ (finishGreedy G sg).partition.parts, ∀ B ∈ (finishGreedy G sg).partition.parts,
        A ≠ B → (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ crossClusterCost c A B := by
  have hP0 : IsConnectedPartition G (initShrinkGCCP c).partition := by
    rw [initShrinkGCCP_partition]; exact isConnectedPartition_bot G
  have hP := finishGreedy_isConnectedPartition
    (reflTransGen_isValidShrinkStep_isConnectedPartition hreach hP0)
  have hcons := finishGreedy_isGCCPConsistent G
    (reflTransGen_isValidShrinkStep_isGCCPConsistent hreach (initShrinkGCCP_isGCCPConsistent c))
  have hfix := finishGreedy_fixed G sg
  refine ⟨hfix, hP, hcons, fun A hA B hB hne hAB ↦ ?_⟩
  rw [← (isGCCPConsistent_iff c _).1 hcons |>.2 A hA B hB hne]
  exact (greedyOneStep_eq_self_iff G (finishGreedy G sg)).1 hfix A hA B hB hne hAB

/-- Incumbent selection retaining `cand` when `shrinkGCCPObj cand < shrinkGCCPObj best`. -/
noncomputable def updateBestShrink (best cand : ShrinkGraph V) : ShrinkGraph V :=
  if shrinkGCCPObj cand < shrinkGCCPObj best then cand else best
/-- Definitional unfolding of `updateBestShrink`. -/
theorem updateBestShrink_def (best cand : ShrinkGraph V) :
    updateBestShrink best cand =
      if shrinkGCCPObj cand < shrinkGCCPObj best then cand else best := by rw [updateBestShrink]
/-- `updateBestShrink` returns either `best` or `cand`. -/
theorem updateBestShrink_eq_or_eq (best cand : ShrinkGraph V) :
    updateBestShrink best cand = best ∨ updateBestShrink best cand = cand := by
  rw [updateBestShrink_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
/-- `updateBestShrink` has objective at most that of `best`. -/
theorem shrinkGCCPObj_updateBestShrink_le_left (best cand : ShrinkGraph V) :
    shrinkGCCPObj (updateBestShrink best cand) ≤ shrinkGCCPObj best := by
  rw [updateBestShrink_def]; split_ifs <;> linarith
/-- `updateBestShrink` has objective at most that of `cand`. -/
theorem shrinkGCCPObj_updateBestShrink_le_right (best cand : ShrinkGraph V) :
    shrinkGCCPObj (updateBestShrink best cand) ≤ shrinkGCCPObj cand := by
  rw [updateBestShrink_def]; split_ifs <;> linarith

/-- Multi-start Random Shrink starting at round 1 with `greedyShrink G c` and folding
`finishGreedy G seed` across `randomSeeds` via `updateBestShrink`. -/
noncomputable def multiStartRS [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ)
    (randomSeeds : List (ShrinkGraph V)) : ShrinkGraph V :=
  randomSeeds.foldl (fun best seed ↦ updateBestShrink best (finishGreedy G seed))
    (greedyShrink G c)
/-- Definitional unfolding of `multiStartRS`. -/
theorem multiStartRS_def [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ)
    (randomSeeds : List (ShrinkGraph V)) :
    multiStartRS G c randomSeeds =
      randomSeeds.foldl (fun best seed ↦ updateBestShrink best (finishGreedy G seed))
        (greedyShrink G c) := by rw [multiStartRS]
/-- On an empty seed list, `multiStartRS` reduces to `greedyShrink G c`. -/
@[simp] theorem multiStartRS_nil [LinearOrder V] (G : SimpleGraph V) (c : V → V → ℝ) :
    multiStartRS G c [] = greedyShrink G c := by rw [multiStartRS_def]; rfl

private lemma foldl_updateBestShrink_preserves (G : SimpleGraph V) (P : ShrinkGraph V → Prop) :
    ∀ (seeds : List (ShrinkGraph V)) (init : ShrinkGraph V),
      P init → (∀ seed ∈ seeds, P (finishGreedy G seed)) →
      P (seeds.foldl (fun best seed ↦ updateBestShrink best (finishGreedy G seed)) init)
  | [], _, hinit, _ => hinit
  | seed :: seeds, init, hinit, hseeds => by
      simp only [List.foldl_cons]
      refine foldl_updateBestShrink_preserves G P seeds _ ?_
        (fun s hs ↦ hseeds s (List.mem_cons_of_mem seed hs))
      rcases updateBestShrink_eq_or_eq init (finishGreedy G seed) with h | h <;> rw [h]
      · exact hinit
      · exact hseeds seed List.mem_cons_self

private lemma foldl_updateBestShrink_obj_le_init (G : SimpleGraph V) :
    ∀ (seeds : List (ShrinkGraph V)) (init : ShrinkGraph V),
      shrinkGCCPObj
        (seeds.foldl (fun best seed ↦ updateBestShrink best (finishGreedy G seed)) init) ≤
        shrinkGCCPObj init
  | [], _ => le_rfl
  | seed :: seeds, init => by
      simp only [List.foldl_cons]
      exact (foldl_updateBestShrink_obj_le_init G seeds _).trans
        (shrinkGCCPObj_updateBestShrink_le_left init (finishGreedy G seed))

private lemma foldl_updateBestShrink_obj_le_mem (G : SimpleGraph V) :
    ∀ (seeds : List (ShrinkGraph V)) (init : ShrinkGraph V) {seed : ShrinkGraph V},
      seed ∈ seeds →
      shrinkGCCPObj
        (seeds.foldl (fun best s ↦ updateBestShrink best (finishGreedy G s)) init) ≤
        shrinkGCCPObj (finishGreedy G seed)
  | [], _, _, hmem => absurd hmem List.not_mem_nil
  | s :: seeds, init, seed, hmem => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact (foldl_updateBestShrink_obj_le_init G seeds _).trans
          (shrinkGCCPObj_updateBestShrink_le_right init (finishGreedy G seed))
      · exact foldl_updateBestShrink_obj_le_mem G seeds _ htail

/-- For reachable seeds, `multiStartRS` outputs a connected partition of `G`. -/
theorem multiStartRS_isConnectedPartition [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    IsConnectedPartition G (multiStartRS G c randomSeeds).partition := by
  rw [multiStartRS_def]
  exact foldl_updateBestShrink_preserves G (fun s ↦ IsConnectedPartition G s.partition)
    randomSeeds (greedyShrink G c) (greedyShrink_isConnectedPartition G c)
    fun seed hs ↦ (finishGreedy_of_reachable (hseeds seed hs)).2.1

/-- For reachable seeds, `multiStartRS` satisfies `IsGCCPConsistent c`. -/
theorem multiStartRS_isGCCPConsistent [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    IsGCCPConsistent c (multiStartRS G c randomSeeds) := by
  rw [multiStartRS_def]
  exact foldl_updateBestShrink_preserves G (IsGCCPConsistent c)
    randomSeeds (greedyShrink G c) (greedyShrink_isGCCPConsistent G c)
    fun seed hs ↦ (finishGreedy_of_reachable (hseeds seed hs)).2.2.1

/-- For reachable seeds, `multiStartRS` outputs a locally optimal partition. -/
theorem multiStartRS_locally_optimal [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    ∀ A ∈ (multiStartRS G c randomSeeds).partition.parts,
      ∀ B ∈ (multiStartRS G c randomSeeds).partition.parts,
        A ≠ B → (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ crossClusterCost c A B := by
  rw [multiStartRS_def]
  exact foldl_updateBestShrink_preserves G
    (fun s ↦ ∀ A ∈ s.partition.parts, ∀ B ∈ s.partition.parts,
      A ≠ B → (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) → 0 ≤ crossClusterCost c A B)
    randomSeeds (greedyShrink G c) (greedyShrink_locally_optimal G c)
    fun seed hs ↦ (finishGreedy_of_reachable (hseeds seed hs)).2.2.2

/-- `multiStartRS` achieves `gccpCost` at most that of `greedyShrink G c`. -/
theorem multiStartRS_gccpCost_le_greedyShrink [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    gccpCost c (multiStartRS G c randomSeeds).partition ≤
      gccpCost c (greedyShrink G c).partition := by
  rw [← (multiStartRS_isGCCPConsistent hseeds).shrinkGCCPObj_eq,
    ← (greedyShrink_isGCCPConsistent G c).shrinkGCCPObj_eq, multiStartRS_def]
  exact foldl_updateBestShrink_obj_le_init G randomSeeds (greedyShrink G c)

/-- `multiStartRS` achieves nonpositive `gccpCost`. -/
theorem multiStartRS_gccpCost_le_zero [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    gccpCost c (multiStartRS G c randomSeeds).partition ≤ 0 :=
  (multiStartRS_gccpCost_le_greedyShrink hseeds).trans (greedyShrink_gccpCost_le_zero G c)

/-- `multiStartRS` dominates `finishGreedy G seed` for every `seed ∈ randomSeeds`. -/
theorem multiStartRS_gccpCost_le_finishGreedy [LinearOrder V] {G : SimpleGraph V} {c : V → V → ℝ}
    {randomSeeds : List (ShrinkGraph V)}
    (hseeds : ∀ seed ∈ randomSeeds,
      Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkGCCP c) seed) :
    ∀ seed ∈ randomSeeds, gccpCost c (multiStartRS G c randomSeeds).partition ≤
      gccpCost c (finishGreedy G seed).partition := by
  intro seed hmem
  have hcons_seed := (finishGreedy_of_reachable (hseeds seed hmem)).2.2.1
  rw [← (multiStartRS_isGCCPConsistent hseeds).shrinkGCCPObj_eq, ← hcons_seed.shrinkGCCPObj_eq,
    multiStartRS_def]
  exact foldl_updateBestShrink_obj_le_mem G randomSeeds (greedyShrink G c) hmem

/-- Heuristic `MGCSC` pricer soundness: along any valid contraction trajectory from
`initShrinkMGCSC c γ`, every active part `K` with `sg.nodeCost K < 0` lies in
`connectedClusters G`, has `reducedCost c γ K < 0`, and is absent from dual-feasible pools. -/
theorem neg_reducedCost_of_reachable_initShrinkMGCSC [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {sg : ShrinkGraph V}
    (hreach : Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkMGCSC c γ) sg)
    {K : Finset V} (hK : K ∈ sg.partition.parts) (hneg : sg.nodeCost K < 0) :
    ∃ hKconn : K ∈ connectedClusters G, reducedCost c γ K < 0 ∧
      ∀ Sset : Finset (connectedClusters G), IsDPFeasible G Sset c γ → ⟨K, hKconn⟩ ∉ Sset := by
  have hP0 : IsConnectedPartition G (initShrinkMGCSC c γ).partition := by
    rw [initShrinkMGCSC_partition]; exact isConnectedPartition_bot G
  have hP := reflTransGen_isValidShrinkStep_isConnectedPartition hreach hP0
  have hcons := reflTransGen_isValidShrinkStep_isMGCSCConsistent hreach
    (initShrinkMGCSC_isMGCSCConsistent c γ)
  have hrc : reducedCost c γ K < 0 := by
    rw [reducedCost_eq_mgcscObj, ← (isMGCSCConsistent_iff c γ sg).1 hcons |>.1 K hK]; exact hneg
  exact ⟨hP.mem_connectedClusters hK, hrc, fun _ hγ ↦ notMem_of_reducedCost_neg hγ hrc⟩

/-- Whenever a reachable `MGCSC` contraction state achieves `shrinkMGCSCObj sg < 0`, some active
part yields a connected cluster with strictly negative reduced cost absent from dual-feasible
pools. -/
theorem exists_neg_reducedCost_of_shrinkMGCSCObj_neg [Nonempty V] [LinearOrder V]
    {G : SimpleGraph V} {c : V → V → ℝ} {γ : V → ℝ} {sg : ShrinkGraph V}
    (hreach : Relation.ReflTransGen (IsValidShrinkStep G) (initShrinkMGCSC c γ) sg)
    (hneg : shrinkMGCSCObj sg < 0) :
    ∃ K ∈ sg.partition.parts, ∃ hKconn : K ∈ connectedClusters G, reducedCost c γ K < 0 ∧
      ∀ Sset : Finset (connectedClusters G), IsDPFeasible G Sset c γ → ⟨K, hKconn⟩ ∉ Sset := by
  rw [shrinkMGCSCObj_def] at hneg
  obtain ⟨K, hK, hKeq⟩ := Finset.exists_mem_eq_inf' (parts_nonempty sg.partition) sg.nodeCost
  exact ⟨K, hK, neg_reducedCost_of_reachable_initShrinkMGCSC hreach hK (hKeq.symm.trans_lt hneg)⟩

end MultiStartRandomShrink

section RestrictedMasterMatheuristic

variable {V : Type*} [Fintype V]

private lemma relaxedMPObj_eq_sum [LinearOrder V] {G : SimpleGraph V} (c : V → V → ℝ)
    (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) :
    relaxedMPObj c Sset y = ∑ S : Sset, clusterCost c S.1.1 * y S := by
  rw [relaxedMPObj_eq_dotProduct]; simp [dotProduct]

variable [DecidableEq V]

/-- Feasibility predicate for the restricted integral master problem over `Sset`. -/
def IsRestrictedMPFeasible (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) : Prop :=
  (∀ S : Sset, y S = 0 ∨ y S = 1) ∧ ∀ i : V, ∑ S : Sset with i ∈ S.1.1, y S = 1
/-- Definitional unfolding of `IsRestrictedMPFeasible`. -/
theorem isRestrictedMPFeasible_def (G : SimpleGraph V) (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) : IsRestrictedMPFeasible G Sset y =
      ((∀ S : Sset, y S = 0 ∨ y S = 1) ∧ ∀ i : V, ∑ S : Sset with i ∈ S.1.1, y S = 1) := by
  rw [IsRestrictedMPFeasible]
/-- Logical characterization of `IsRestrictedMPFeasible`. -/
@[simp, grind =] theorem isRestrictedMPFeasible_iff (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) : IsRestrictedMPFeasible G Sset y ↔
      (∀ S : Sset, y S = 0 ∨ y S = 1) ∧ ∀ i : V, ∑ S : Sset with i ∈ S.1.1, y S = 1 := by
  rw [isRestrictedMPFeasible_def]

/-- Every restricted integral feasible solution is feasible for `IsRelaxedMPFeasible`. -/
theorem IsRestrictedMPFeasible.isRelaxedMPFeasible {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRestrictedMPFeasible G Sset y) : IsRelaxedMPFeasible G Sset y := by
  rw [isRelaxedMPFeasible_iff]; refine ⟨hy.2, fun S ↦ ?_⟩; rcases hy.1 S with h | h <;> linarith

/-- Optimality predicate for the restricted integral master problem over `Sset`. -/
def IsRestrictedMPOptimal [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) (y : Sset → ℝ) : Prop :=
  IsRestrictedMPFeasible G Sset y ∧
    ∀ y', IsRestrictedMPFeasible G Sset y' → relaxedMPObj c Sset y ≤ relaxedMPObj c Sset y'
/-- Definitional unfolding of `IsRestrictedMPOptimal`. -/
theorem isRestrictedMPOptimal_def [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) (y : Sset → ℝ) :
    IsRestrictedMPOptimal G Sset c y = (IsRestrictedMPFeasible G Sset y ∧
      ∀ y', IsRestrictedMPFeasible G Sset y' →
        relaxedMPObj c Sset y ≤ relaxedMPObj c Sset y') := by
  rw [IsRestrictedMPOptimal]
/-- Logical characterization of `IsRestrictedMPOptimal`. -/
@[simp, grind =] theorem isRestrictedMPOptimal_iff [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ) (y : Sset → ℝ) :
    IsRestrictedMPOptimal G Sset c y ↔ IsRestrictedMPFeasible G Sset y ∧
      ∀ y', IsRestrictedMPFeasible G Sset y' →
        relaxedMPObj c Sset y ≤ relaxedMPObj c Sset y' := by
  rw [isRestrictedMPOptimal_def]

/-- Zero-extension of a restricted column vector `y : Sset → ℝ` to `connectedClusters G`. -/
noncomputable def extendRestrictedMP {G : SimpleGraph V} (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) (S : connectedClusters G) : ℝ := by
  classical exact if h : S ∈ Sset then y ⟨S, h⟩ else 0
/-- Unapplied definitional equality for `extendRestrictedMP`. -/
theorem extendRestrictedMP_def {G : SimpleGraph V} (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) : extendRestrictedMP Sset y =
      fun S ↦ by classical exact if h : S ∈ Sset then y ⟨S, h⟩ else 0 := by
  ext S; rw [extendRestrictedMP]
/-- Pointwise evaluation formula for `extendRestrictedMP`. -/
@[simp, grind =] theorem extendRestrictedMP_apply {G : SimpleGraph V}
    (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) (S : connectedClusters G) :
    extendRestrictedMP Sset y S =
      by classical exact if h : S ∈ Sset then y ⟨S, h⟩ else 0 := by rw [extendRestrictedMP]

private lemma sum_extendRestrictedMP {G : SimpleGraph V} (Sset : Finset (connectedClusters G))
    (y : Sset → ℝ) (w : connectedClusters G → ℝ) :
    (∑ S : connectedClusters G, w S * extendRestrictedMP Sset y S) = ∑ S : Sset, w S.1 * y S := by
  classical
  have hflt : (∑ S : connectedClusters G, w S * extendRestrictedMP Sset y S) =
      ∑ S ∈ Finset.univ.filter (fun S : connectedClusters G ↦ S ∈ Sset),
        w S * extendRestrictedMP Sset y S := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S ∈ Sset <;> simp [hS]
  rw [hflt]
  exact Finset.sum_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.1 hS).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun b _ ↦ ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun a ha ↦ by have haS := (Finset.mem_filter.1 ha).2; simp [haS])

/-- Extending `IsRestrictedMPFeasible` by `0` outside `Sset` yields an `IsMPFeasible` vector. -/
theorem extendRestrictedMP_isMPFeasible {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRestrictedMPFeasible G Sset y) : IsMPFeasible G (extendRestrictedMP Sset y) := by
  classical rw [isMPFeasible_iff]; refine ⟨fun S ↦ ?_, fun i ↦ ?_⟩
  · rw [extendRestrictedMP_apply]; split_ifs with hS; exacts [hy.1 ⟨S, hS⟩, Or.inl rfl]
  · have hbij := sum_extendRestrictedMP Sset y (fun S ↦ if i ∈ S.1 then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at hbij
    rw [Finset.sum_filter, hbij, ← Finset.sum_filter, hy.2 i]

/-- Zero-extension preserves the master objective: `mpObj = relaxedMPObj`. -/
theorem mpObj_extendRestrictedMP [LinearOrder V] {G : SimpleGraph V} (c : V → V → ℝ)
    (Sset : Finset (connectedClusters G)) (y : Sset → ℝ) :
    mpObj G c (extendRestrictedMP Sset y) = relaxedMPObj c Sset y := by
  rw [mpObj_def, relaxedMPObj_eq_sum]
  exact sum_extendRestrictedMP Sset y (fun S ↦ clusterCost c S.1)

/-- Connected partition of `V` induced by a restricted integral feasible solution `y`. -/
noncomputable def restrictedMPToPartition {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} (y : Sset → ℝ)
    (hy : IsRestrictedMPFeasible G Sset y) : Finpartition (Finset.univ : Finset V) :=
  mpToPartition G (extendRestrictedMP Sset y) (extendRestrictedMP_isMPFeasible hy)
/-- Definitional unfolding of `restrictedMPToPartition`. -/
theorem restrictedMPToPartition_def {G : SimpleGraph V} {Sset : Finset (connectedClusters G)}
    (y : Sset → ℝ) (hy : IsRestrictedMPFeasible G Sset y) : restrictedMPToPartition y hy =
      mpToPartition G (extendRestrictedMP Sset y) (extendRestrictedMP_isMPFeasible hy) := by
  rw [restrictedMPToPartition]
/-- Primal heuristic soundness: `restrictedMPToPartition y hy` is a connected partition of `G`. -/
theorem restrictedMPToPartition_isConnectedPartition {G : SimpleGraph V}
    {Sset : Finset (connectedClusters G)} (y : Sset → ℝ)
    (hy : IsRestrictedMPFeasible G Sset y) :
    IsConnectedPartition G (restrictedMPToPartition y hy) := by
  rw [restrictedMPToPartition_def]; exact mpToPartition_isConnectedPartition G _ _
/-- The `gccpCost` of `restrictedMPToPartition y hy` equals `relaxedMPObj c Sset y`. -/
theorem gccpCost_restrictedMPToPartition [LinearOrder V] {G : SimpleGraph V} (c : V → V → ℝ)
    {Sset : Finset (connectedClusters G)} (y : Sset → ℝ)
    (hy : IsRestrictedMPFeasible G Sset y) :
    gccpCost c (restrictedMPToPartition y hy) = relaxedMPObj c Sset y := by
  rw [restrictedMPToPartition_def, gccpCost_mpToPartition, mpObj_extendRestrictedMP]

/-- Every feasible restricted integral solution upper-bounds the optimal `GCCP` partition cost. -/
theorem gccpCost_le_relaxedMPObj_of_isOptimalGCCPPartition [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {Sset : Finset (connectedClusters G)} {y : Sset → ℝ}
    (hy : IsRestrictedMPFeasible G Sset y) {Popt : Finpartition (Finset.univ : Finset V)}
    (hopt : IsOptimalGCCPPartition G c Popt) :
    gccpCost c Popt ≤ relaxedMPObj c Sset y := by
  rw [← gccpCost_restrictedMPToPartition c y hy]
  exact hopt.le_gccpCost (restrictedMPToPartition_isConnectedPartition y hy)

/-- Existence of an optimal restricted integral solution whenever a feasible solution exists. -/
theorem exists_isRestrictedMPOptimal [LinearOrder V] (G : SimpleGraph V)
    (Sset : Finset (connectedClusters G)) (c : V → V → ℝ)
    (hfeas : ∃ y : Sset → ℝ, IsRestrictedMPFeasible G Sset y) :
    ∃ y : Sset → ℝ, IsRestrictedMPOptimal G Sset c y := by
  classical
  let ind : Finset Sset → (Sset → ℝ) := fun B S ↦ if S ∈ B then 1 else 0
  have hrep : ∀ {y : Sset → ℝ}, IsRestrictedMPFeasible G Sset y →
      ind (Finset.univ.filter fun S : Sset ↦ y S = 1) = y := fun hy ↦ by
    ext S; simp only [ind, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy.1 S with h | h <;> simp [h]
  let feasSets : Finset (Finset Sset) :=
    Finset.univ.filter fun B ↦ IsRestrictedMPFeasible G Sset (ind B)
  obtain ⟨y₀, hy₀⟩ := hfeas
  have hne : feasSets.Nonempty := ⟨Finset.univ.filter (fun S : Sset ↦ y₀ S = 1),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hrep hy₀]⟩⟩
  obtain ⟨Bopt, hBmem, hBmin⟩ :=
    Finset.exists_min_image feasSets (fun B ↦ relaxedMPObj c Sset (ind B)) hne
  refine ⟨ind Bopt, (Finset.mem_filter.1 hBmem).2, fun y' hy' ↦ ?_⟩
  have hle := hBmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hrep hy']⟩)
  rwa [hrep hy'] at hle

/-- Zero-extension of a column vector `y : Sset₁ → ℝ` to a second column pool `Sset₂`. -/
noncomputable def embedRestrictedMP {G : SimpleGraph V}
    (Sset₁ Sset₂ : Finset (connectedClusters G)) (y : Sset₁ → ℝ) (S : Sset₂) : ℝ := by
  classical exact if h : S.1 ∈ Sset₁ then y ⟨S.1, h⟩ else 0
/-- Unapplied definitional equality for `embedRestrictedMP`. -/
theorem embedRestrictedMP_def {G : SimpleGraph V} (Sset₁ Sset₂ : Finset (connectedClusters G))
    (y : Sset₁ → ℝ) : embedRestrictedMP Sset₁ Sset₂ y =
      fun S ↦ by classical exact if h : S.1 ∈ Sset₁ then y ⟨S.1, h⟩ else 0 := by
  ext S; rw [embedRestrictedMP]
/-- Pointwise evaluation formula for `embedRestrictedMP`. -/
@[simp, grind =] theorem embedRestrictedMP_apply {G : SimpleGraph V}
    (Sset₁ Sset₂ : Finset (connectedClusters G)) (y : Sset₁ → ℝ) (S : Sset₂) :
    embedRestrictedMP Sset₁ Sset₂ y S =
      by classical exact if h : S.1 ∈ Sset₁ then y ⟨S.1, h⟩ else 0 := by rw [embedRestrictedMP]

private lemma sum_embedRestrictedMP {G : SimpleGraph V}
    {Sset₁ Sset₂ : Finset (connectedClusters G)} (hsub : Sset₁ ⊆ Sset₂) (y : Sset₁ → ℝ)
    (w : connectedClusters G → ℝ) :
    (∑ S : Sset₂, w S.1 * embedRestrictedMP Sset₁ Sset₂ y S) = ∑ S : Sset₁, w S.1 * y S := by
  classical
  have hflt : (∑ S : Sset₂, w S.1 * embedRestrictedMP Sset₁ Sset₂ y S) =
      ∑ S ∈ Finset.univ.filter (fun S : Sset₂ ↦ S.1 ∈ Sset₁),
        w S.1 * embedRestrictedMP Sset₁ Sset₂ y S := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.1 ∈ Sset₁ <;> simp [hS]
  rw [hflt]
  exact Finset.sum_bij (fun S hS ↦ ⟨S.1, (Finset.mem_filter.1 hS).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Sset₁ → connectedClusters G) h))
    (fun b _ ↦ ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun a ha ↦ by have haS := (Finset.mem_filter.1 ha).2; simp [haS])

/-- Embedding along `Sset₁ ⊆ Sset₂` preserves `IsRestrictedMPFeasible`. -/
theorem embedRestrictedMP_isRestrictedMPFeasible {G : SimpleGraph V}
    {Sset₁ Sset₂ : Finset (connectedClusters G)} (hsub : Sset₁ ⊆ Sset₂) {y : Sset₁ → ℝ}
    (hy : IsRestrictedMPFeasible G Sset₁ y) :
    IsRestrictedMPFeasible G Sset₂ (embedRestrictedMP Sset₁ Sset₂ y) := by
  classical rw [isRestrictedMPFeasible_iff]; refine ⟨fun S ↦ ?_, fun i ↦ ?_⟩
  · rw [embedRestrictedMP_apply]; split_ifs with hS; exacts [hy.1 ⟨S.1, hS⟩, Or.inl rfl]
  · have hbij := sum_embedRestrictedMP hsub y (fun S ↦ if i ∈ S.1 then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at hbij
    rw [Finset.sum_filter, hbij, ← Finset.sum_filter, hy.2 i]

/-- Embedding along `Sset₁ ⊆ Sset₂` preserves `relaxedMPObj`. -/
theorem relaxedMPObj_embedRestrictedMP [LinearOrder V] {G : SimpleGraph V} (c : V → V → ℝ)
    {Sset₁ Sset₂ : Finset (connectedClusters G)} (hsub : Sset₁ ⊆ Sset₂) (y : Sset₁ → ℝ) :
    relaxedMPObj c Sset₂ (embedRestrictedMP Sset₁ Sset₂ y) = relaxedMPObj c Sset₁ y := by
  rw [relaxedMPObj_eq_sum, relaxedMPObj_eq_sum]
  exact sum_embedRestrictedMP hsub y (fun S ↦ clusterCost c S.1)

/-- Pool monotonicity: enlarging `Sset₁ ⊆ Sset₂` never worsens the optimal restricted value. -/
theorem relaxedMPObj_mono_of_isRestrictedMPOptimal [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {Sset₁ Sset₂ : Finset (connectedClusters G)} (hsub : Sset₁ ⊆ Sset₂)
    {y₁ : Sset₁ → ℝ} {y₂ : Sset₂ → ℝ} (hy₁ : IsRestrictedMPOptimal G Sset₁ c y₁)
    (hy₂ : IsRestrictedMPOptimal G Sset₂ c y₂) :
    relaxedMPObj c Sset₂ y₂ ≤ relaxedMPObj c Sset₁ y₁ := by
  rw [← relaxedMPObj_embedRestrictedMP c hsub y₁]
  exact hy₂.2 _ (embedRestrictedMP_isRestrictedMPFeasible hsub hy₁.1)

/-- Starting column pool collecting all parts from a finite family `Ps` of partitions. -/
noncomputable def poolOfPartitions (G : SimpleGraph V)
    (Ps : Finset (Finpartition (Finset.univ : Finset V)))
    (hPs : ∀ P ∈ Ps, IsConnectedPartition G P) : Finset (connectedClusters G) := by
  classical exact Ps.attach.biUnion fun P ↦
    P.1.parts.attach.image fun K ↦ ⟨K.1, (hPs P.1 P.2).mem_connectedClusters K.2⟩
/-- Definitional unfolding of `poolOfPartitions`. -/
theorem poolOfPartitions_def (G : SimpleGraph V)
    (Ps : Finset (Finpartition (Finset.univ : Finset V)))
    (hPs : ∀ P ∈ Ps, IsConnectedPartition G P) : poolOfPartitions G Ps hPs = (by
      classical exact Ps.attach.biUnion fun P ↦
        P.1.parts.attach.image fun K ↦ ⟨K.1, (hPs P.1 P.2).mem_connectedClusters K.2⟩) := by
  rw [poolOfPartitions]
/-- Membership characterization for `poolOfPartitions`. -/
@[simp, grind =] theorem mem_poolOfPartitions_iff (G : SimpleGraph V)
    (Ps : Finset (Finpartition (Finset.univ : Finset V)))
    (hPs : ∀ P ∈ Ps, IsConnectedPartition G P) (S : connectedClusters G) :
    S ∈ poolOfPartitions G Ps hPs ↔ ∃ P ∈ Ps, S.1 ∈ P.parts := by
  classical rw [poolOfPartitions_def]
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image, Subtype.exists]
  exact ⟨fun ⟨P, hP, K, hK, hEq⟩ ↦ ⟨P, hP, congrArg Subtype.val hEq ▸ hK⟩,
    fun ⟨P, hP, hSP⟩ ↦ ⟨P, hP, S.1, hSP, Subtype.ext rfl⟩⟩

/-- Indicator vector of a partition `P` restricted to a column pool `Sset`. -/
def partitionToRestrictedMP {G : SimpleGraph V} (Sset : Finset (connectedClusters G))
    (P : Finpartition (Finset.univ : Finset V)) (S : Sset) : ℝ :=
  if S.1.1 ∈ P.parts then 1 else 0
/-- Unapplied definitional equality for `partitionToRestrictedMP`. -/
theorem partitionToRestrictedMP_def {G : SimpleGraph V} (Sset : Finset (connectedClusters G))
    (P : Finpartition (Finset.univ : Finset V)) :
    partitionToRestrictedMP Sset P = fun S ↦ if S.1.1 ∈ P.parts then 1 else 0 := by
  ext S; rw [partitionToRestrictedMP]
/-- Pointwise evaluation formula for `partitionToRestrictedMP`. -/
@[simp, grind =] theorem partitionToRestrictedMP_apply {G : SimpleGraph V}
    (Sset : Finset (connectedClusters G)) (P : Finpartition (Finset.univ : Finset V)) (S : Sset) :
    partitionToRestrictedMP Sset P S = if S.1.1 ∈ P.parts then 1 else 0 := by
  rw [partitionToRestrictedMP]

/-- A connected partition `P` whose parts lie in `Sset` induces a feasible solution of
`IsRestrictedMPFeasible` and `IsRelaxedMPFeasible` with objective `gccpCost c P`. -/
theorem partitionToRestrictedMP_feasible_and_obj [LinearOrder V] {G : SimpleGraph V}
    (c : V → V → ℝ) {Sset : Finset (connectedClusters G)}
    {P : Finpartition (Finset.univ : Finset V)} (hP : IsConnectedPartition G P)
    (hcov : ∀ (K : Finset V) (hK : K ∈ P.parts),
      (⟨K, hP.mem_connectedClusters hK⟩ : connectedClusters G) ∈ Sset) :
    IsRestrictedMPFeasible G Sset (partitionToRestrictedMP Sset P) ∧
      IsRelaxedMPFeasible G Sset (partitionToRestrictedMP Sset P) ∧
      relaxedMPObj c Sset (partitionToRestrictedMP Sset P) = gccpCost c P := by
  have hfeas : IsRestrictedMPFeasible G Sset (partitionToRestrictedMP Sset P) := by
    rw [isRestrictedMPFeasible_iff]; refine ⟨fun S ↦ ?_, fun i ↦ ?_⟩
    · rw [partitionToRestrictedMP_apply]; split_ifs <;> simp
    · obtain ⟨T, hTparts, hiT⟩ := P.exists_mem (Finset.mem_univ i)
      let T' : Sset := ⟨⟨T, hP.mem_connectedClusters hTparts⟩, hcov T hTparts⟩
      have hT'mem : T' ∈ Finset.univ.filter (fun S : Sset ↦ i ∈ S.1.1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hiT⟩
      rw [Finset.sum_eq_single T']
      · simp [T', hTparts]
      · intro S hS hne
        have hnot : S.1.1 ∉ P.parts := fun hSp ↦ hne (Subtype.ext (Subtype.ext
          (P.eq_of_mem_parts hSp hTparts (Finset.mem_filter.1 hS).2 hiT)))
        simp [hnot]
      · intro hnot; exact absurd hT'mem hnot
  have hobj : relaxedMPObj c Sset (partitionToRestrictedMP Sset P) = gccpCost c P := by
    rw [relaxedMPObj_eq_sum, gccpCost_def]
    have hflt : (∑ S : Sset, clusterCost c S.1.1 * partitionToRestrictedMP Sset P S) =
        ∑ S ∈ Finset.univ.filter (fun S : Sset ↦ S.1.1 ∈ P.parts), clusterCost c S.1.1 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.1.1 ∈ P.parts <;> simp [hS]
    rw [hflt]
    exact Finset.sum_bij (fun S _ ↦ S.1.1) (fun S hS ↦ (Finset.mem_filter.1 hS).2)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun K hK ↦ ⟨⟨⟨K, hP.mem_connectedClusters hK⟩, hcov K hK⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hK⟩, rfl⟩) (fun _ _ ↦ rfl)
  exact ⟨hfeas, hfeas.isRelaxedMPFeasible, hobj⟩

/-- Every `P ∈ Ps` induces a feasible solution on `poolOfPartitions G Ps hPs` of cost
`gccpCost c P`. -/
theorem poolOfPartitions_mem_feasible_and_obj [LinearOrder V] {G : SimpleGraph V}
    (c : V → V → ℝ) {Ps : Finset (Finpartition (Finset.univ : Finset V))}
    (hPs : ∀ P ∈ Ps, IsConnectedPartition G P) {P : Finpartition (Finset.univ : Finset V)}
    (hP : P ∈ Ps) :
    let pool := poolOfPartitions G Ps hPs
    IsRestrictedMPFeasible G pool (partitionToRestrictedMP pool P) ∧
      IsRelaxedMPFeasible G pool (partitionToRestrictedMP pool P) ∧
      relaxedMPObj c pool (partitionToRestrictedMP pool P) = gccpCost c P :=
  partitionToRestrictedMP_feasible_and_obj c (hPs P hP) fun _ hK ↦
    (mem_poolOfPartitions_iff G Ps hPs _).2 ⟨P, hP, hK⟩

/-- Combined `RS + Matheuristic` guarantee: for nonempty `Ps` and `poolOfPartitions G Ps hPs ⊆
Sset`, an optimal restricted solution exists and dominates `gccpCost c P` for every `P ∈ Ps`. -/
theorem exists_isRestrictedMPOptimal_le_pool [LinearOrder V] {G : SimpleGraph V} (c : V → V → ℝ)
    {Ps : Finset (Finpartition (Finset.univ : Finset V))}
    (hPs : ∀ P ∈ Ps, IsConnectedPartition G P) (hne : Ps.Nonempty)
    {Sset : Finset (connectedClusters G)} (hsub : poolOfPartitions G Ps hPs ⊆ Sset) :
    (∃ y : Sset → ℝ, IsRestrictedMPOptimal G Sset c y) ∧
      ∀ {y : Sset → ℝ}, IsRestrictedMPOptimal G Sset c y →
        ∀ P ∈ Ps, relaxedMPObj c Sset y ≤ gccpCost c P := by
  have hcovP : ∀ {P : Finpartition (Finset.univ : Finset V)} (hP : P ∈ Ps) (K : Finset V)
      (hK : K ∈ P.parts),
      (⟨K, (hPs P hP).mem_connectedClusters hK⟩ : connectedClusters G) ∈ Sset :=
    fun hP _ hK ↦ hsub ((mem_poolOfPartitions_iff G Ps hPs _).2 ⟨_, hP, hK⟩)
  obtain ⟨P₀, hP₀⟩ := hne
  have hfeas₀ := (partitionToRestrictedMP_feasible_and_obj c (hPs P₀ hP₀) (hcovP hP₀)).1
  refine ⟨exists_isRestrictedMPOptimal G Sset c ⟨_, hfeas₀⟩, fun hy P hP ↦ ?_⟩
  obtain ⟨hfeasP, -, hobjP⟩ := partitionToRestrictedMP_feasible_and_obj c (hPs P hP) (hcovP hP)
  rw [← hobjP]; exact hy.2 _ hfeasP

private lemma sum_pair_indicator_ge [LinearOrder V] (Q : Finpartition (Finset.univ : Finset V))
    {u v : V} (huv : u < v) {w : ℝ} (hw : w ≤ 0) :
    w ≤ ∑ S ∈ Q.parts, ∑ i ∈ S, ∑ j ∈ S with i < j, if i = u ∧ j = v then w else 0 := by
  obtain ⟨S₀, hS₀, huS₀⟩ := Q.exists_mem (Finset.mem_univ u)
  rw [Finset.sum_eq_single S₀]
  · by_cases hvS₀ : v ∈ S₀
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hju; simp [hju]
        · intro hnot; exact absurd (Finset.mem_filter.2 ⟨hvS₀, huv⟩) hnot
      · intro i _ hiu; exact Finset.sum_eq_zero fun j _ ↦ by simp [hiu]
      · intro hnot; exact absurd huS₀ hnot
    · have h0 : (∑ i ∈ S₀, ∑ j ∈ S₀ with i < j, if i = u ∧ j = v then w else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
          have hjv : j ≠ v := fun h ↦ hvS₀ (h ▸ (Finset.mem_filter.1 hj).1); simp [hjv]
      rwa [h0]
  · intro S hS hne
    have huS : u ∉ S := fun hu ↦ hne (Q.eq_of_mem_parts hS hS₀ hu huS₀)
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hiu : i ≠ u := fun h ↦ huS (h ▸ hi); simp [hiu]
  · intro hnot; exact absurd hS₀ hnot

private def pathGraph4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)

private def pathCost4 (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2 else 5

private lemma pathCost4_symm (i j : Fin 4) : pathCost4 i j = pathCost4 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [pathCost4]

private lemma pathCost4_lb {i j : Fin 4} (hij : i < j) :
    (if i = 0 ∧ j = 1 then (-2 : ℝ) else 0) +
      (if i = 2 ∧ j = 3 then (-2 : ℝ) else 0) ≤ pathCost4 i j := by
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> norm_num [pathCost4]

/-- Strict recombination improvement on the `4`-vertex path graph `0 - 1 - 2 - 3` (`⊥ < G < ⊤`):
from `P₁ = {{0, 1}, {2}, {3}}` (cost `-2`) and `P₂ = {{0}, {1}, {2, 3}}` (cost `-2`), solving
the restricted master over `poolOfPartitions G {P₁, P₂}` recombines `{{0, 1}, {2, 3}}` to attain
`-4 < min (gccpCost c P₁) (gccpCost c P₂)`. -/
theorem matheuristic_strict_improvement_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (c : Fin 4 → Fin 4 → ℝ)
      (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin 4)))
      (hPs : ∀ P ∈ ({P₁, P₂} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))),
        IsConnectedPartition G P),
      ⊥ < G ∧ G < ⊤ ∧ (∀ i, c i i = 0) ∧ (∀ i j, c i j = c j i) ∧
      P₁.parts = {{0, 1}, {2}, {3}} ∧ P₂.parts = {{0}, {1}, {2, 3}} ∧
      gccpCost c P₁ = -2 ∧ gccpCost c P₂ = -2 ∧
      ∃ (Pstar : Finpartition (Finset.univ : Finset (Fin 4)))
        (y : ↥(poolOfPartitions G {P₁, P₂} hPs) → ℝ),
        IsConnectedPartition G Pstar ∧ Pstar.parts = {{0, 1}, {2, 3}} ∧
        y = partitionToRestrictedMP (poolOfPartitions G {P₁, P₂} hPs) Pstar ∧
        IsRestrictedMPOptimal G (poolOfPartitions G {P₁, P₂} hPs) c y ∧
        relaxedMPObj c (poolOfPartitions G {P₁, P₂} hPs) y = -4 ∧
        relaxedMPObj c (poolOfPartitions G {P₁, P₂} hPs) y <
          min (gccpCost c P₁) (gccpCost c P₂) := by
  have hadj01 : pathGraph4.Adj 0 1 := by simp [pathGraph4]
  have hadj23 : pathGraph4.Adj 2 3 := by simp [pathGraph4]
  have hnot03 : ¬pathGraph4.Adj 0 3 := by simp [pathGraph4]
  have hbot_lt : ⊥ < pathGraph4 := lt_of_le_of_ne bot_le fun h ↦
    (show (⊥ : SimpleGraph (Fin 4)).Adj 0 1 from h ▸ hadj01)
  have hlt_top : pathGraph4 < ⊤ := lt_of_le_of_ne le_top fun h ↦
    hnot03 (h ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3))
  let sg0 := initShrinkGCCP pathCost4
  have hmem0 : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ sg0.partition.parts := fun v ↦ by
    rw [initShrinkGCCP_partition, Finpartition.mem_bot_iff]; exact ⟨v, Finset.mem_univ v, rfl⟩
  have hP0 : IsConnectedPartition pathGraph4 sg0.partition := by
    rw [initShrinkGCCP_partition]; exact isConnectedPartition_bot pathGraph4
  have hcons0 : IsGCCPConsistent pathCost4 sg0 := initShrinkGCCP_isGCCPConsistent pathCost4
  let sg1 := shrinkStep sg0 (hmem0 0) (hmem0 1) (by decide)
  let sg2 := shrinkStep sg0 (hmem0 2) (hmem0 3) (by decide)
  have hP₁ : IsConnectedPartition pathGraph4 sg1.partition :=
    shrinkStep_isConnectedPartition hP0 (hmem0 0) (hmem0 1) (by decide)
      ⟨0, Finset.mem_singleton_self 0, 1, Finset.mem_singleton_self 1, hadj01⟩
  have hP₂ : IsConnectedPartition pathGraph4 sg2.partition :=
    shrinkStep_isConnectedPartition hP0 (hmem0 2) (hmem0 3) (by decide)
      ⟨2, Finset.mem_singleton_self 2, 3, Finset.mem_singleton_self 3, hadj23⟩
  have hPs : ∀ P ∈ ({sg1.partition, sg2.partition} :
      Finset (Finpartition (Finset.univ : Finset (Fin 4)))),
      IsConnectedPartition pathGraph4 P := fun P hP ↦ by
    rcases Finset.mem_insert.1 hP with rfl | hP'
    · exact hP₁
    · rw [Finset.mem_singleton.1 hP']; exact hP₂
  have hparts₁ : sg1.partition.parts = {{0, 1}, {2}, {3}} := by
    ext K; dsimp only [sg1]
    rw [shrinkStep_partition, mem_mergeParts_parts_iff, initShrinkGCCP_partition,
      Finpartition.mem_bot_iff]
    refine ⟨?_, fun hK ↦ ?_⟩
    · rintro (rfl | ⟨⟨v, -, rfl⟩, hne0, hne1⟩)
      · decide
      · fin_cases v <;> first | exact absurd rfl hne0 | exact absurd rfl hne1 | decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inr ⟨⟨2, Finset.mem_univ 2, rfl⟩, by decide, by decide⟩
      · exact Or.inr ⟨⟨3, Finset.mem_univ 3, rfl⟩, by decide, by decide⟩
  have hparts₂ : sg2.partition.parts = {{0}, {1}, {2, 3}} := by
    ext K; dsimp only [sg2]
    rw [shrinkStep_partition, mem_mergeParts_parts_iff, initShrinkGCCP_partition,
      Finpartition.mem_bot_iff]
    refine ⟨?_, fun hK ↦ ?_⟩
    · rintro (rfl | ⟨⟨v, -, rfl⟩, hne2, hne3⟩)
      · decide
      · fin_cases v <;> first | exact absurd rfl hne2 | exact absurd rfl hne3 | decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl
      · exact Or.inr ⟨⟨0, Finset.mem_univ 0, rfl⟩, by decide, by decide⟩
      · exact Or.inr ⟨⟨1, Finset.mem_univ 1, rfl⟩, by decide, by decide⟩
      · exact Or.inl (by decide)
  have he01 : sg0.edgeCost {0} {1} = -2 := by
    rw [initShrinkGCCP_edgeCost, crossClusterCost_def, Finset.sum_singleton, Finset.sum_singleton,
      symPairCost_of_lt pathCost4 (by decide : (0 : Fin 4) < 1)]; norm_num [pathCost4]
  have he23 : sg0.edgeCost {2} {3} = -2 := by
    rw [initShrinkGCCP_edgeCost, crossClusterCost_def, Finset.sum_singleton, Finset.sum_singleton,
      symPairCost_of_lt pathCost4 (by decide : (2 : Fin 4) < 3)]; norm_num [pathCost4]
  have h0obj := shrinkGCCPObj_initShrinkGCCP pathCost4; rw [shrinkGCCPObj_def] at h0obj
  have hcost₁ : gccpCost pathCost4 sg1.partition = -2 := by
    linarith [(shrinkStep_gccpCost hcons0 (hmem0 0) (hmem0 1) (by decide)).2, h0obj, he01]
  have hcost₂ : gccpCost pathCost4 sg2.partition = -2 := by
    linarith [(shrinkStep_gccpCost hcons0 (hmem0 2) (hmem0 3) (by decide)).2, h0obj, he23]
  have h2_sg1 : ({2} : Finset (Fin 4)) ∈ sg1.partition.parts := by rw [hparts₁]; decide
  have h3_sg1 : ({3} : Finset (Fin 4)) ∈ sg1.partition.parts := by rw [hparts₁]; decide
  let sgStar := shrinkStep sg1 h2_sg1 h3_sg1 (by decide)
  have hPstar : IsConnectedPartition pathGraph4 sgStar.partition :=
    shrinkStep_isConnectedPartition hP₁ h2_sg1 h3_sg1 (by decide)
      ⟨2, Finset.mem_singleton_self 2, 3, Finset.mem_singleton_self 3, hadj23⟩
  have hparts_star : sgStar.partition.parts = {{0, 1}, {2, 3}} := by
    ext K; dsimp only [sgStar]; rw [shrinkStep_partition, mem_mergeParts_parts_iff, hparts₁]
    refine ⟨?_, fun hK ↦ ?_⟩
    · rintro (rfl | ⟨hK1, hne2, hne3⟩)
      · decide
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hK1
        rcases hK1 with rfl | rfl | rfl
        · decide
        · exact absurd rfl hne2
        · exact absurd rfl hne3
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact Or.inr ⟨by decide, by decide, by decide⟩
      · exact Or.inl (by decide)
  have hcons1 := shrinkStep_isGCCPConsistent hcons0 (hmem0 0) (hmem0 1) (by decide)
  have hcost_star : gccpCost pathCost4 sgStar.partition = -4 := by
    have hsum1 : (∑ K ∈ sg1.partition.parts, sg1.nodeCost K) = -2 := by
      rw [← shrinkGCCPObj_def, hcons1.shrinkGCCPObj_eq]; exact hcost₁
    have he23_1 : sg1.edgeCost {2} {3} = -2 := by
      rw [(isGCCPConsistent_iff pathCost4 sg1).1 hcons1 |>.2 {2} h2_sg1 {3} h3_sg1 (by decide),
        ← initShrinkGCCP_edgeCost pathCost4]; exact he23
    linarith [(shrinkStep_gccpCost hcons1 h2_sg1 h3_sg1 (by decide)).2, hsum1, he23_1]
  let pool := poolOfPartitions pathGraph4 {sg1.partition, sg2.partition} hPs
  have hcov_star : ∀ (K : Finset (Fin 4)) (hK : K ∈ sgStar.partition.parts),
      (⟨K, hPstar.mem_connectedClusters hK⟩ : connectedClusters pathGraph4) ∈ pool := by
    intro K hK; rw [mem_poolOfPartitions_iff]
    have hK' : K = {0, 1} ∨ K = {2, 3} := by
      rw [hparts_star, Finset.mem_insert, Finset.mem_singleton] at hK; exact hK
    rcases hK' with rfl | rfl
    · refine ⟨sg1.partition, Finset.mem_insert_self _ _, ?_⟩; dsimp only; rw [hparts₁]; decide
    · refine ⟨sg2.partition, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      dsimp only; rw [hparts₂]; decide
  let yStar : pool → ℝ := partitionToRestrictedMP pool sgStar.partition
  obtain ⟨hfeas_star, -, hobj_star⟩ :=
    partitionToRestrictedMP_feasible_and_obj pathCost4 hPstar hcov_star
  have hlb : ∀ Q : Finpartition (Finset.univ : Finset (Fin 4)), -4 ≤ gccpCost pathCost4 Q := by
    intro Q
    have hsum_le :
        (∑ S ∈ Q.parts, ∑ i ∈ S, ∑ j ∈ S with i < j, (if i = 0 ∧ j = 1 then (-2 : ℝ) else 0)) +
        (∑ S ∈ Q.parts, ∑ i ∈ S, ∑ j ∈ S with i < j, (if i = 2 ∧ j = 3 then (-2 : ℝ) else 0)) ≤
          gccpCost pathCost4 Q := by
      rw [← Finset.sum_add_distrib, gccpCost_def]; refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [← Finset.sum_add_distrib, clusterCost_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj ↦ pathCost4_lb (Finset.mem_filter.1 hj).2
    linarith [sum_pair_indicator_ge Q (by decide : (0 : Fin 4) < 1) (by norm_num : (-2 : ℝ) ≤ 0),
      sum_pair_indicator_ge Q (by decide : (2 : Fin 4) < 3) (by norm_num : (-2 : ℝ) ≤ 0), hsum_le]
  have hopt_star : IsRestrictedMPOptimal pathGraph4 pool pathCost4 yStar := by
    rw [isRestrictedMPOptimal_iff]; refine ⟨hfeas_star, fun y' hy' ↦ ?_⟩
    rw [hobj_star, hcost_star, ← gccpCost_restrictedMPToPartition pathCost4 y' hy']
    exact hlb (restrictedMPToPartition y' hy')
  refine ⟨pathGraph4, pathCost4, sg1.partition, sg2.partition, hPs, hbot_lt, hlt_top,
    fun i ↦ by simp [pathCost4], pathCost4_symm, hparts₁, hparts₂, hcost₁, hcost₂,
    sgStar.partition, yStar, hPstar, hparts_star, rfl, hopt_star, ?_, ?_⟩
  · rw [hobj_star, hcost_star]
  · rw [hobj_star, hcost_star, hcost₁, hcost₂]; norm_num

end RestrictedMasterMatheuristic

end Papers.arxiv_2104_05454
