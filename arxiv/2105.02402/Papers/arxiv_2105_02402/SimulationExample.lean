module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02402.CollectiveBehaviors
public import Papers.arxiv_2105_02402.Preliminaries
public import Papers.arxiv_2105_02402.RightEigenvector
public import Papers.arxiv_2105_02402.SemisimpleProjection

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simulation Example (Section VI) and Errata Counterexamples

This module formalizes Section VI (`Example 1`, `duwen-v11.tex`, lines 571–623) together with
compiling genuine-carrier counterexamples for all identified source discrepancies in
`arXiv:2105.02402v1` under standard Lean axioms:

1. **Example 1 (`exampleDigraph` on `Fin 13`)**:
   Constructs `exampleDigraph` matching `L_a` (`duwen-v11.tex`, lines 590–605), initial vector
   `exampleInit`, right zero-eigenvector `exampleRightVec` (`ξ^a`), and exact rational terminal
   vector `exampleLimit`. Proves `L_a *ᵥ ξ^a = 0`, `det L_a = 0`, the exact leader set
   `{0, 3, 4, 5, 9}`, structural balance of `{0, 1, 3, 4, 5, 7, 8, 9, 10, 12}` and unbalance of
   `{2, 6, 11}`, failure of quasi-strong connectivity (erratum on line 586), and exact asymptotic
   convergence `exampleDigraph.trajectory exampleInit → exampleLimit` realizing bipartite
   containment tracking (Theorem 5).
2. **Errata counterexamples**:
   * `negCycle2`: strongly connected 2-node negative cycle (`0 → 1 (+1), 1 → 0 (-1)`) with
     `det L = 2 ≠ 0` and all nodes unbalanced that reaches state stability and hence trivially
     satisfies bipartite consensus, interval bipartite consensus, and bipartite containment
     tracking (refuting literal necessity in Theorem 4(1) and Theorem 5(1)).
   * `balancedCycle2`: strongly connected balanced 2-node cycle (`0 → 1 (-1), 1 → 0 (-1)`) where
     the unsigned minor vector `![1, 1]` fails `![1, 1] ᵥ* L = 0`, whereas `![1, -1]` satisfies
     it (illustrating the omitted sign factors `σ_i` on line 303).
   * `containmentWitnessDigraph`: connected non-QSC digraph (`0 → 2 (+1), 1 → 2 (+1)`) admitting
     no nontrivial zero-coupling two-part decomposition (refuting the general disconnected
     block-diagonal reduction claim in eq. (13), lines 517–528).

## Main declarations

* `Papers.arxiv_2105_02402.exampleDigraph`, `Papers.arxiv_2105_02402.exampleInit`,
  `Papers.arxiv_2105_02402.exampleRightVec`, `Papers.arxiv_2105_02402.exampleLimit`.
* `Papers.arxiv_2105_02402.exampleDigraph_laplacian_mulVec_rightVec`,
  `Papers.arxiv_2105_02402.exampleDigraph_not_isQuasiStronglyConnected`,
  `Papers.arxiv_2105_02402.exampleDigraph_isLeader_iff`,
  `Papers.arxiv_2105_02402.exampleDigraph_isStructurallyBalancedNode_iff`,
  `Papers.arxiv_2105_02402.exampleDigraph_tendsto_limit`.
* `Papers.arxiv_2105_02402.negCycle2`,
  `Papers.arxiv_2105_02402.negCycle2_counterexample_theorem4_and_theorem5`.
* `Papers.arxiv_2105_02402.balancedCycle2`,
  `Papers.arxiv_2105_02402.balancedCycle2_unsigned_leftVec_ne_zero`.
* `Papers.arxiv_2105_02402.containmentWitnessDigraph_no_disconnected_split`.

## Source correspondence

* Section VI (`duwen-v11.tex`, lines 571–623, Example 1, `Network_new.PNG`,
  `state_evolution_1115.png`): `exampleDigraph`, `exampleInit`, `exampleRightVec`, `exampleLimit`,
  and associated theorems.
* Section III (`duwen-v11.tex`, line 303) and Section V (`duwen-v11.tex`, lines 482–569,
  Theorems 4 and 5, eq. (13)): errata counterexamples.

## Formalization Notes

* `duwen-v11.tex` line 586 states that `𝒢_a` contains a spanning tree;
  `exampleDigraph_not_isQuasiStronglyConnected` disproves this (`{0, 4, 5}`, `{3}`, `{9}` are
  three mutually unreachable leader components), so convergence follows from Theorem 5 rather than
  Theorem 1/Theorem 2.
* Fig. 1 (`Network_new.PNG`) omits the edge `(v_3, v_7)` (`a_{7,3} = 1`) and the weight label `2`
  on `(v_1, v_6)` (`a_{6,1} = 2`), whereas `L_a` and `state_evolution_1115.png` agree with
  `exampleDigraph` and `exampleLimit`.
* `negCycle2`, `balancedCycle2`, and `containmentWitnessDigraph` document the necessity/sign/block
  discrepancies in Theorems 4(1) and 5(1), line 303, and eq. (13).
-/

public section

namespace Papers.arxiv_2105_02402

open Filter
open scoped Matrix Topology

/-! ### Part 1: Section VI Example 1 (`Fin 13` Signed Digraph `𝒢_a`) -/

section Example1

private noncomputable def exampleAdjWeightFun : ℕ → ℕ → ℝ
  | 0, 4 => -1
  | 1, 0 => 3
  | 2, 1 => 3 / 2
  | 2, 5 => -5 / 2
  | 4, 5 => -1
  | 5, 0 => 2
  | 6, 2 => 1
  | 6, 5 => 2
  | 6, 10 => 1
  | 7, 3 => -2
  | 7, 8 => -1
  | 8, 3 => 1
  | 10, 5 => -1
  | 10, 9 => 4
  | 11, 2 => -1
  | 11, 10 => 3 / 2
  | 11, 12 => -3
  | 12, 8 => 2
  | _, _ => 0

/-- 13-node signed digraph `𝒢_a` from Section VI (`duwen-v11.tex`, lines 584–606), indexed
0-based (`0..12` corresponding to `v_1..v_{13}`). -/
noncomputable def exampleDigraph : SignedDigraph (Fin 13) where
  adjWeight := Matrix.of fun i j ↦ exampleAdjWeightFun i.1 j.1
  loopless i := by fin_cases i <;> rfl

/-- Initial state `x(0)` in Section VI (`duwen-v11.tex`, line 574). -/
def exampleInit : Fin 13 → ℝ :=
  ![1, 2, -1, 2, 1, -2, 1, -1, 1, -1, -3, -2, 2]

/-- Right zero-eigenvector `ξ^a` stated in Section VI (`duwen-v11.tex`, line 610). -/
noncomputable def exampleRightVec : Fin 13 → ℝ :=
  ![-1, -1, 1 / 4, 1, 1, -1, -3 / 16, -1, 1, 1, 1, -7 / 22, 1]

/-- Exact rational terminal state `lim_{t → ∞} x(t)` for `exampleDigraph` from `exampleInit`. -/
noncomputable def exampleLimit : Fin 13 → ℝ :=
  ![-2 / 5, -2 / 5, 1 / 10, 2, 2 / 5, -2 / 5, -71 / 200, -2, 2, -1, -18 / 25, -359 / 275, 2]

private lemma fin13_sum (f : Fin 13 → ℝ) :
    (∑ j : Fin 13, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
    (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) = _
  ring

private lemma exampleDigraph_laplacian_diag (i : Fin 13) :
    exampleDigraph.laplacian i i =
      match i.1 with
      | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 4
      | 7 => 3 | 8 => 1 | 9 => 0 | 10 => 5 | 11 => 11 / 2 | 12 => 2 | _ => 0 := by
  rw [SignedDigraph.laplacian_diag, fin13_sum]
  fin_cases i <;>
    simp [exampleDigraph, exampleAdjWeightFun] <;> norm_num

private lemma exampleDigraph_laplacian_mulVec (v : Fin 13 → ℝ) (i : Fin 13) :
    (exampleDigraph.laplacian *ᵥ v) i =
      match i.1 with
      | 0 => v 0 + v 4
      | 1 => -3 * v 0 + 3 * v 1
      | 2 => -(3 / 2) * v 1 + 4 * v 2 + (5 / 2) * v 5
      | 3 => 0
      | 4 => v 4 + v 5
      | 5 => -2 * v 0 + 2 * v 5
      | 6 => -v 2 - 2 * v 5 + 4 * v 6 - v 10
      | 7 => 2 * v 3 + 3 * v 7 + v 8
      | 8 => -v 3 + v 8
      | 9 => 0
      | 10 => v 5 - 4 * v 9 + 5 * v 10
      | 11 => v 2 - (3 / 2) * v 10 + (11 / 2) * v 11 + 3 * v 12
      | 12 => -2 * v 8 + 2 * v 12
      | _ => 0 := by
  rw [Matrix.mulVec, dotProduct, fin13_sum]
  fin_cases i
  all_goals simp [exampleDigraph, exampleAdjWeightFun, fin13_sum]
  all_goals norm_num
  all_goals ring

/-- Verification that `exampleRightVec` (`ξ^a`) lies in the right kernel of `L_a`. -/
theorem exampleDigraph_laplacian_mulVec_rightVec :
    exampleDigraph.laplacian *ᵥ exampleRightVec = 0 := by
  ext i
  rw [Pi.zero_apply, exampleDigraph_laplacian_mulVec]
  fin_cases i <;> simp [exampleRightVec] <;> norm_num

/-- Determinant of `exampleDigraph.laplacian` vanishes (`det L_a = 0`). -/
theorem exampleDigraph_laplacian_det : exampleDigraph.laplacian.det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨exampleRightVec, ?_,
    exampleDigraph_laplacian_mulVec_rightVec⟩
  intro h0
  have h : exampleRightVec 0 = 0 := congrFun h0 0
  simp [exampleRightVec] at h

private lemma exampleDigraph_hasNoExternalInEdges_closed
    {S : Set (Fin 13)} (h : ∀ j ∉ S, ∀ i ∈ S, exampleAdjWeightFun i.1 j.1 = 0) :
    exampleDigraph.HasNoExternalInEdges S :=
  fun j hj i hi hji ↦ hji (by simpa [exampleDigraph] using h j hj i hi)

private lemma exampleDigraph_not_reflTransGen_into_closed
    {S : Set (Fin 13)} (hclosed : exampleDigraph.HasNoExternalInEdges S)
    {x y : Fin 13} (hx : x ∉ S) (hy : y ∈ S) :
    ¬ Relation.ReflTransGen exampleDigraph.HasEdge x y := by
  intro hrel
  have step : ∀ {a b : Fin 13}, Relation.ReflTransGen exampleDigraph.HasEdge a b →
      b ∈ S → a ∈ S := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hac _ ih =>
      intro hb
      by_contra ha
      exact hclosed _ ha _ (ih hb) hac
  exact hx (step hrel hy)

/-- Exact leader set of `exampleDigraph`: `{0, 3, 4, 5, 9}` (`v_1, v_4, v_5, v_6, v_{10}`). -/
theorem exampleDigraph_isLeader_iff (i : Fin 13) :
    exampleDigraph.IsLeader i ↔ i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9 := by
  let S₁ : Set (Fin 13) := {0, 4, 5}
  have hNoExt₁ : exampleDigraph.HasNoExternalInEdges S₁ := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    have hj' : j ≠ 0 ∧ j ≠ 4 ∧ j ≠ 5 := by simpa [S₁] using hj
    have hi' : i = 0 ∨ i = 4 ∨ i = 5 := hi
    rcases hi' with rfl | rfl | rfl <;> fin_cases j <;>
      first | exact absurd rfl hj'.1 | exact absurd rfl hj'.2.1 |
        exact absurd rfl hj'.2.2 | rfl
  have hSC₁ : (exampleDigraph.induce S₁).IsStronglyConnected := by
    let v0 : S₁ := ⟨0, Or.inl rfl⟩
    let v4 : S₁ := ⟨4, Or.inr (Or.inl rfl)⟩
    let v5 : S₁ := ⟨5, Or.inr (Or.inr rfl)⟩
    have e05 : (exampleDigraph.induce S₁).HasEdge v0 v5 := by
      rw [SignedDigraph.induce_hasEdge_iff, SignedDigraph.hasEdge_iff]
      simp [exampleDigraph, exampleAdjWeightFun, v0, v5]
    have e54 : (exampleDigraph.induce S₁).HasEdge v5 v4 := by
      rw [SignedDigraph.induce_hasEdge_iff, SignedDigraph.hasEdge_iff]
      simp [exampleDigraph, exampleAdjWeightFun, v5, v4]
    have e40 : (exampleDigraph.induce S₁).HasEdge v4 v0 := by
      rw [SignedDigraph.induce_hasEdge_iff, SignedDigraph.hasEdge_iff]
      simp [exampleDigraph, exampleAdjWeightFun, v4, v0]
    have hmem : ∀ a : S₁, a = v0 ∨ a = v4 ∨ a = v5 := fun ⟨a, ha⟩ ↦ by
      rcases ha with ha0 | ha4 | ha5
      · exact Or.inl (Subtype.ext ha0)
      · exact Or.inr (Or.inl (Subtype.ext ha4))
      · exact Or.inr (Or.inr (Subtype.ext ha5))
    intro u w huw
    rcases hmem w with rfl | rfl | rfl <;> rcases hmem u with rfl | rfl | rfl
    · exact absurd rfl huw
    · exact SignedDigraph.HasDirectedPath.of_hasEdge e40
    · exact ⟨[v5, v4, v0], by simp, rfl, rfl, by
        simp [v0, v4, v5, Subtype.ext_iff],
        List.isChain_cons_cons.mpr ⟨e54, List.isChain_pair.mpr e40⟩⟩
    · exact ⟨[v0, v5, v4], by simp, rfl, rfl, by
        simp [v0, v4, v5, Subtype.ext_iff],
        List.isChain_cons_cons.mpr ⟨e05, List.isChain_pair.mpr e54⟩⟩
    · exact absurd rfl huw
    · exact SignedDigraph.HasDirectedPath.of_hasEdge e54
    · exact SignedDigraph.HasDirectedPath.of_hasEdge e05
    · exact ⟨[v4, v0, v5], by simp, rfl, rfl, by
        simp [v0, v4, v5, Subtype.ext_iff],
        List.isChain_cons_cons.mpr ⟨e40, List.isChain_pair.mpr e05⟩⟩
    · exact absurd rfl huw
  let S₂ : Set (Fin 13) := {3}
  have hNoExt₂ : exampleDigraph.HasNoExternalInEdges S₂ := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    rcases hi with rfl; fin_cases j <;> simp [exampleAdjWeightFun]
  have hSC₂ : (exampleDigraph.induce S₂).IsStronglyConnected := fun u w huw ↦
    absurd (Subtype.ext (u.2.trans w.2.symm)) huw.symm
  let S₃ : Set (Fin 13) := {9}
  have hNoExt₃ : exampleDigraph.HasNoExternalInEdges S₃ := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    rcases hi with rfl; fin_cases j <;> simp [exampleAdjWeightFun]
  have hSC₃ : (exampleDigraph.induce S₃).IsStronglyConnected := fun u w huw ↦
    absurd (Subtype.ext (u.2.trans w.2.symm)) huw.symm
  let S_all : Set (Fin 13) := {0, 3, 4, 5, 9}
  have hNoExt_all : exampleDigraph.HasNoExternalInEdges S_all := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    have hj' : j ≠ 0 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 9 := by simpa [S_all] using hj
    have hi' : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 9 := hi
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
      first | exact absurd rfl hj'.1 | exact absurd rfl hj'.2.1 |
        exact absurd rfl hj'.2.2.1 | exact absurd rfl hj'.2.2.2.1 |
        exact absurd rfl hj'.2.2.2.2 | rfl
  constructor
  · intro hi
    by_contra hnot
    have hi_not : i ∉ S_all := hnot
    have hall : ∃ l ∈ S_all, exampleDigraph.HasDirectedPath l i := by
      have p01 : exampleDigraph.HasDirectedPath 0 1 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p52 : exampleDigraph.HasDirectedPath 5 2 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p56 : exampleDigraph.HasDirectedPath 5 6 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p37 : exampleDigraph.HasDirectedPath 3 7 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p38 : exampleDigraph.HasDirectedPath 3 8 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p910 : exampleDigraph.HasDirectedPath 9 10 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p1011 : exampleDigraph.HasDirectedPath 10 11 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      have p812 : exampleDigraph.HasDirectedPath 8 12 :=
        SignedDigraph.HasDirectedPath.of_hasEdge (by
          rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun])
      fin_cases i
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨0, by simp [S_all], p01⟩
      · exact ⟨5, by simp [S_all], p52⟩
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnot
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnot
      · exact ⟨5, by simp [S_all], p56⟩
      · exact ⟨3, by simp [S_all], p37⟩
      · exact ⟨3, by simp [S_all], p38⟩
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnot
      · exact ⟨9, by simp [S_all], p910⟩
      · exact ⟨9, by simp [S_all], p910.trans_of_ne p1011 (by decide)⟩
      · exact ⟨3, by simp [S_all], p38.trans_of_ne p812 (by decide)⟩
    obtain ⟨l, hl, hli⟩ := hall
    have hil := (exampleDigraph.isLeader_iff_forall_parent_path i).mp hi l hli
    exact exampleDigraph_not_reflTransGen_into_closed hNoExt_all hi_not hl hil.reflTransGen
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨S₁, Or.inl rfl, hSC₁, hNoExt₁⟩
    · exact ⟨S₂, rfl, hSC₂, hNoExt₂⟩
    · exact ⟨S₁, Or.inr (Or.inl rfl), hSC₁, hNoExt₁⟩
    · exact ⟨S₁, Or.inr (Or.inr rfl), hSC₁, hNoExt₁⟩
    · exact ⟨S₃, rfl, hSC₃, hNoExt₃⟩

/-- **Source erratum (`duwen-v11.tex`, line 586)**: `exampleDigraph` is not quasi-strongly
connected because `{0, 4, 5}`, `{3}`, and `{9}` are mutually unreachable leader components. -/
theorem exampleDigraph_not_isQuasiStronglyConnected :
    ¬ exampleDigraph.IsQuasiStronglyConnected := by
  rintro ⟨r, hr⟩
  have hNoExt₃ : exampleDigraph.HasNoExternalInEdges ({3} : Set (Fin 13)) := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    rcases hi with rfl; fin_cases j <;> simp [exampleAdjWeightFun]
  have hNoExt₉ : exampleDigraph.HasNoExternalInEdges ({9} : Set (Fin 13)) := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj i hi ↦ ?_
    rcases hi with rfl; fin_cases j <;> simp [exampleAdjWeightFun]
  rcases (exampleDigraph_isLeader_iff r).mp hr.isLeader with
      rfl | rfl | rfl | rfl | rfl
  · exact exampleDigraph_not_reflTransGen_into_closed hNoExt₃ (by decide) rfl
      (hr.reflTransGen 3)
  · exact exampleDigraph_not_reflTransGen_into_closed hNoExt₉ (by decide) rfl
      (hr.reflTransGen 9)
  · exact exampleDigraph_not_reflTransGen_into_closed hNoExt₃ (by decide) rfl
      (hr.reflTransGen 3)
  · exact exampleDigraph_not_reflTransGen_into_closed hNoExt₃ (by decide) rfl
      (hr.reflTransGen 3)
  · exact exampleDigraph_not_reflTransGen_into_closed hNoExt₃ (by decide) rfl
      (hr.reflTransGen 3)

private lemma exampleDigraph_node2_unbalanced :
    exampleDigraph.IsStructurallyUnbalancedNode 2 := by
  rw [SignedDigraph.isStructurallyUnbalancedNode_iff]
  intro hbal
  change (exampleDigraph.induce
    (exampleDigraph.closedAncestorNodes 2)).IsStructurallyBalanced at hbal
  rw [SignedDigraph.isStructurallyBalanced_iff_exists_signVector] at hbal
  rcases hbal with ⟨σ, hσ, hbal⟩
  have hm0 : (0 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 2 := by
    rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen]
    exact Relation.ReflTransGen.head
      (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
        exampleDigraph.HasEdge 0 1)
      (Relation.ReflTransGen.single
        (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
          exampleDigraph.HasEdge 1 2))
  have hm1 : (1 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 2 := by
    rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen]
    exact Relation.ReflTransGen.single
      (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
        exampleDigraph.HasEdge 1 2)
  have hm5 : (5 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 2 := by
    rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen]
    exact Relation.ReflTransGen.single
      (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
        exampleDigraph.HasEdge 5 2)
  have hm2 : (2 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 2 :=
    exampleDigraph.self_mem_closedAncestorNodes 2
  have hw10 : exampleDigraph.adjWeight 1 0 = 3 := rfl
  have hw21 : exampleDigraph.adjWeight 2 1 = 3 / 2 := rfl
  have hw50 : exampleDigraph.adjWeight 5 0 = 2 := rfl
  have hw25 : exampleDigraph.adjWeight 2 5 = -(5 / 2) := by
    simp only [exampleDigraph, Matrix.of_apply, exampleAdjWeightFun]
    norm_num
  have h10' : σ ⟨1, hm1⟩ * σ ⟨0, hm0⟩ = 1 := by
    have h := hbal ⟨1, hm1⟩ ⟨0, hm0⟩
    rw [SignedDigraph.induce_adjWeight, hw10, show |(3 : ℝ)| = 3 by norm_num] at h
    have hm : σ ⟨1, hm1⟩ * 3 * σ ⟨0, hm0⟩ = 3 * (σ ⟨1, hm1⟩ * σ ⟨0, hm0⟩) := by ring
    linarith
  have h21' : σ ⟨2, hm2⟩ * σ ⟨1, hm1⟩ = 1 := by
    have h := hbal ⟨2, hm2⟩ ⟨1, hm1⟩
    rw [SignedDigraph.induce_adjWeight, hw21, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num] at h
    have hm : σ ⟨2, hm2⟩ * (3 / 2) * σ ⟨1, hm1⟩ = (3 / 2) * (σ ⟨2, hm2⟩ * σ ⟨1, hm1⟩) := by ring
    linarith
  have h50' : σ ⟨5, hm5⟩ * σ ⟨0, hm0⟩ = 1 := by
    have h := hbal ⟨5, hm5⟩ ⟨0, hm0⟩
    rw [SignedDigraph.induce_adjWeight, hw50, show |(2 : ℝ)| = 2 by norm_num] at h
    have hm : σ ⟨5, hm5⟩ * 2 * σ ⟨0, hm0⟩ = 2 * (σ ⟨5, hm5⟩ * σ ⟨0, hm0⟩) := by ring
    linarith
  have h25' : -(σ ⟨2, hm2⟩ * σ ⟨5, hm5⟩) = 1 := by
    have h := hbal ⟨2, hm2⟩ ⟨5, hm5⟩
    rw [SignedDigraph.induce_adjWeight, hw25, show |(-(5 / 2) : ℝ)| = 5 / 2 by norm_num] at h
    have hm : σ ⟨2, hm2⟩ * (-(5 / 2)) * σ ⟨5, hm5⟩ =
        (5 / 2) * (-(σ ⟨2, hm2⟩ * σ ⟨5, hm5⟩)) := by ring
    linarith
  have hprod : (σ ⟨1, hm1⟩ * σ ⟨0, hm0⟩) * (σ ⟨2, hm2⟩ * σ ⟨1, hm1⟩) *
      (σ ⟨5, hm5⟩ * σ ⟨0, hm0⟩) * (-(σ ⟨2, hm2⟩ * σ ⟨5, hm5⟩)) =
      -(σ ⟨0, hm0⟩ * σ ⟨0, hm0⟩) * (σ ⟨1, hm1⟩ * σ ⟨1, hm1⟩) *
        (σ ⟨2, hm2⟩ * σ ⟨2, hm2⟩) * (σ ⟨5, hm5⟩ * σ ⟨5, hm5⟩) := by ring
  rw [h10', h21', h50', h25', hσ.mul_self, hσ.mul_self, hσ.mul_self, hσ.mul_self] at hprod
  norm_num at hprod

/-- Structural balance classification of all 13 nodes of `exampleDigraph` (`duwen-v11.tex`, lines
612–613): `2, 6, 11` (`v_3, v_7, v_{12}`) are unbalanced and the other 10 nodes are balanced. -/
theorem exampleDigraph_isStructurallyBalancedNode_iff (i : Fin 13) :
    exampleDigraph.IsStructurallyBalancedNode i ↔ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 11 := by
  classical
  let S_good : Set (Fin 13) := {x | x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 11}
  have hNoExt_good : exampleDigraph.HasNoExternalInEdges S_good := by
    refine exampleDigraph_hasNoExternalInEdges_closed fun j hj x hx ↦ ?_
    have hx' : x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 11 := hx
    have hj' : j = 2 ∨ j = 6 ∨ j = 11 := by
      simp only [S_good, Set.mem_ofPred_eq, not_and, not_not] at hj
      by_cases h2 : j = 2
      · exact Or.inl h2
      · by_cases h6 : j = 6
        · exact Or.inr (Or.inl h6)
        · exact Or.inr (Or.inr (hj h2 h6))
    rcases hj' with rfl | rfl | rfl <;> fin_cases x <;>
      first | exact absurd rfl hx'.1 | exact absurd rfl hx'.2.1 |
        exact absurd rfl hx'.2.2 | rfl
  have step_sub : ∀ (hi : i ∈ S_good) {u : Fin 13},
      u ∈ exampleDigraph.closedAncestorNodes i → u ∈ S_good := by
    intro hi u hu
    rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen] at hu
    by_contra hunot
    exact exampleDigraph_not_reflTransGen_into_closed hNoExt_good hunot hi hu
  constructor
  · intro hbal
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact exampleDigraph_node2_unbalanced hbal
    · rintro rfl
      have h26 : (2 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 6 := by
        rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen]
        exact Relation.ReflTransGen.single
          (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
            exampleDigraph.HasEdge 2 6)
      exact exampleDigraph_node2_unbalanced (hbal.of_mem_closedAncestorNodes h26)
    · rintro rfl
      have h211 : (2 : Fin 13) ∈ exampleDigraph.closedAncestorNodes 11 := by
        rw [SignedDigraph.mem_closedAncestorNodes_iff_reflTransGen]
        exact Relation.ReflTransGen.single
          (by rw [SignedDigraph.hasEdge_iff]; simp [exampleDigraph, exampleAdjWeightFun] :
            exampleDigraph.HasEdge 2 11)
      exact exampleDigraph_node2_unbalanced (hbal.of_mem_closedAncestorNodes h211)
  · intro hi
    let S := exampleDigraph.closedAncestorNodes i
    let τ : S → ℝ := fun u ↦ exampleRightVec u.1
    have hτ : IsSignVector τ := fun ⟨u, huS⟩ ↦ by
      have hu : u ≠ 2 ∧ u ≠ 6 ∧ u ≠ 11 := step_sub hi huS
      fin_cases u <;>
        first | exact absurd rfl hu.1 | exact absurd rfl hu.2.1 |
          exact absurd rfl hu.2.2 | simp [τ, exampleRightVec]
    have hNoExt_S : exampleDigraph.HasNoExternalInEdges S :=
      exampleDigraph.hasNoExternalInEdges_closedAncestorNodes i
    have hLτ : (exampleDigraph.ancestorSubgraph i).laplacian *ᵥ τ = 0 := by
      ext u
      have heq_row : ∑ k : S, |(exampleDigraph.ancestorSubgraph i).adjWeight u k| =
          ∑ k : Fin 13, |exampleDigraph.adjWeight u.1 k| := by
        have hcompl : (∑ k : Fin 13, |exampleDigraph.adjWeight u.1 k|) =
            (∑ k : S, |exampleDigraph.adjWeight u.1 k.1|) +
              ∑ k : (Sᶜ : Set (Fin 13)), |exampleDigraph.adjWeight u.1 k.1| := by
          rw [← Equiv.sum_comp (Equiv.Set.sumCompl S), Fintype.sum_sum_type]; rfl
        have hzero : (∑ k : (Sᶜ : Set (Fin 13)), |exampleDigraph.adjWeight u.1 k.1|) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hne : ¬ exampleDigraph.HasEdge k.1 u.1 := hNoExt_S k.1 k.2 u.1 u.2
            rw [SignedDigraph.hasEdge_iff, not_not] at hne
            simp [hne]
        rw [hzero, add_zero] at hcompl
        exact hcompl.symm
      have hsum : ∑ k : S, (exampleDigraph.ancestorSubgraph i).laplacian u k * τ k =
          ∑ k : Fin 13, exampleDigraph.laplacian u.1 k * exampleRightVec k := by
        calc ∑ k : S, (exampleDigraph.ancestorSubgraph i).laplacian u k * τ k
          _ = ∑ k : S, exampleDigraph.laplacian u.1 k.1 * exampleRightVec k.1 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              by_cases huk : u = k
              · subst huk
                rw [exampleDigraph.laplacian_diag u.1,
                  (exampleDigraph.ancestorSubgraph i).laplacian_diag u, heq_row]
              · have huk' : u.1 ≠ k.1 := Subtype.coe_ne_coe.mpr huk
                rw [exampleDigraph.laplacian_offDiag huk',
                  (exampleDigraph.ancestorSubgraph i).laplacian_offDiag huk]
                rfl
          _ = ∑ k : Fin 13, exampleDigraph.laplacian u.1 k * exampleRightVec k := by
              have hcompl : (∑ k : Fin 13, exampleDigraph.laplacian u.1 k * exampleRightVec k) =
                  (∑ k : S, exampleDigraph.laplacian u.1 k.1 * exampleRightVec k.1) +
                    ∑ k : (Sᶜ : Set (Fin 13)),
                      exampleDigraph.laplacian u.1 k.1 * exampleRightVec k.1 := by
                rw [← Equiv.sum_comp (Equiv.Set.sumCompl S), Fintype.sum_sum_type]; rfl
              have hzero : (∑ k : (Sᶜ : Set (Fin 13)),
                  exampleDigraph.laplacian u.1 k.1 * exampleRightVec k.1) = 0 :=
                Finset.sum_eq_zero fun k _ ↦ by
                  have hne : u.1 ≠ k.1 := fun heq ↦ k.2 (heq ▸ u.2)
                  have hk_edge : ¬ exampleDigraph.HasEdge k.1 u.1 := hNoExt_S k.1 k.2 u.1 u.2
                  rw [SignedDigraph.hasEdge_iff, not_not] at hk_edge
                  simp [exampleDigraph.laplacian_offDiag hne, hk_edge]
              rw [hzero, add_zero] at hcompl
              exact hcompl.symm
      rw [Matrix.mulVec, dotProduct, hsum]
      exact congrFun exampleDigraph_laplacian_mulVec_rightVec u.1
    exact (SignedDigraph.laplacian_mulVec_signVector_abs_eq hτ hLτ).2

private lemma tendsto_dotProduct_const_of_vecMul_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} {η θ : V → ℝ} (hη : η ᵥ* G.laplacian = 0)
    (x₀ : V → ℝ) (hlim : Tendsto (G.trajectory x₀) atTop (𝓝 θ)) :
    η ⬝ᵥ θ = η ⬝ᵥ x₀ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ η ⬝ᵥ G.trajectory x₀ s) 0 t := by
    intro t
    have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ i : V, η i * G.trajectory x₀ s i)
        (∑ i : V, η i * (-(G.laplacian *ᵥ G.trajectory x₀ t) i)) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_pi.mp (G.hasDerivAt_trajectory x₀ t) i).const_mul (η i)
    have hzero : (∑ i : V, η i * (-(G.laplacian *ᵥ G.trajectory x₀ t) i)) = 0 := by
      have hvec : (∑ i : V, η i * (-(G.laplacian *ᵥ G.trajectory x₀ t) i)) =
          -((η ᵥ* G.laplacian) ⬝ᵥ G.trajectory x₀ t) := by
        calc ∑ i : V, η i * (-(G.laplacian *ᵥ G.trajectory x₀ t) i)
          _ = -(η ⬝ᵥ (G.laplacian *ᵥ G.trajectory x₀ t)) := by
              simp only [dotProduct, mul_neg, Finset.sum_neg_distrib]
          _ = -((η ᵥ* G.laplacian) ⬝ᵥ G.trajectory x₀ t) := by
              rw [Matrix.dotProduct_mulVec]
      rw [hvec, hη, zero_dotProduct, neg_zero]
    rw [hzero] at hd_sum
    exact hd_sum
  have hconst : ∀ t : ℝ, η ⬝ᵥ G.trajectory x₀ t = η ⬝ᵥ x₀ := fun t ↦ by
    have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
    simpa using h0
  have htend : Tendsto (fun t : ℝ ↦ η ⬝ᵥ G.trajectory x₀ t) atTop (𝓝 (η ⬝ᵥ θ)) := by
    change Tendsto (fun t : ℝ ↦ ∑ i : V, η i * G.trajectory x₀ t i) atTop
      (𝓝 (∑ i : V, η i * θ i))
    have hsum_t : ∀ s : Finset V,
        Tendsto (fun t : ℝ ↦ ∑ i ∈ s, η i * G.trajectory x₀ t i) atTop
          (𝓝 (∑ i ∈ s, η i * θ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul
          ((continuous_apply a).continuousAt.tendsto.comp hlim)).add ih
    exact hsum_t Finset.univ
  have htend_const : Tendsto (fun t : ℝ ↦ η ⬝ᵥ G.trajectory x₀ t) atTop (𝓝 (η ⬝ᵥ x₀)) := by
    simpa only [hconst] using tendsto_const_nhds
  exact tendsto_nhds_unique htend htend_const

/-- **Asymptotic convergence of Section VI (`Example 1`)**: starting from `exampleInit`,
`exampleDigraph.trajectory exampleInit` converges to `exampleLimit`, matching Fig. 2
(`state_evolution_1115.png`) and achieving bipartite containment tracking inside `[-2, 2]`. -/
theorem exampleDigraph_tendsto_limit :
    Tendsto (exampleDigraph.trajectory exampleInit) atTop (𝓝 exampleLimit) ∧
      (∀ i : Fin 13, ∃ j ∈ exampleDigraph.leaderSet,
        exampleLimit i ∈ Set.Icc (-|exampleLimit j|) |exampleLimit j|) := by
  obtain ⟨P, hP, _⟩ := SignedDigraph.exists_isZeroSpectralProjector exampleDigraph
  set θ : Fin 13 → ℝ := P *ᵥ exampleInit
  have hlim : Tendsto (exampleDigraph.trajectory exampleInit) atTop (𝓝 θ) :=
    exampleDigraph.tendsto_trajectory_of_isZeroSpectralProjector hP exampleInit
  have hLθ : exampleDigraph.laplacian *ᵥ θ = 0 := hP.mul_mulVec_eq_zero exampleInit
  let η₁ : Fin 13 → ℝ := ![2, 0, 0, 0, -2, 1, 0, 0, 0, 0, 0, 0, 0]
  let η₂ : Fin 13 → ℝ := Pi.single 3 1
  let η₃ : Fin 13 → ℝ := Pi.single 9 1
  have hη₁ : η₁ ᵥ* exampleDigraph.laplacian = 0 := by
    ext j
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct, fin13_sum]
    simp only [η₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, Fin.isValue]
    fin_cases j
    all_goals simp [exampleDigraph, exampleAdjWeightFun, fin13_sum]
  have hη₂ : η₂ ᵥ* exampleDigraph.laplacian = 0 := by
    ext j
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, η₂, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj : (3 : Fin 13) = j
    · subst hj; rw [exampleDigraph_laplacian_diag]; rfl
    · rw [exampleDigraph.laplacian_offDiag hj, neg_eq_zero]
      fin_cases j <;> first | exact absurd rfl hj | rfl
  have hη₃ : η₃ ᵥ* exampleDigraph.laplacian = 0 := by
    ext j
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, η₃, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj : (9 : Fin 13) = j
    · subst hj; rw [exampleDigraph_laplacian_diag]; rfl
    · rw [exampleDigraph.laplacian_offDiag hj, neg_eq_zero]
      fin_cases j <;> first | exact absurd rfl hj | rfl
  have hc₁ : 2 * θ 0 - 2 * θ 4 + θ 5 = -2 := by
    have h := tendsto_dotProduct_const_of_vecMul_eq_zero hη₁ exampleInit hlim
    have hL : η₁ ⬝ᵥ θ = 2 * θ 0 - 2 * θ 4 + θ 5 := by
      rw [dotProduct, fin13_sum]; simp [η₁]; ring
    have hR : η₁ ⬝ᵥ exampleInit = -2 := by
      rw [dotProduct, fin13_sum]; simp [η₁, exampleInit]
    linarith
  have hc₂ : θ 3 = 2 := by
    have h := tendsto_dotProduct_const_of_vecMul_eq_zero hη₂ exampleInit hlim
    have hL : η₂ ⬝ᵥ θ = θ 3 := by
      simp only [η₂, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : η₂ ⬝ᵥ exampleInit = 2 := by
      simp only [η₂, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, exampleInit]
      simp
    linarith
  have hc₃ : θ 9 = -1 := by
    have h := tendsto_dotProduct_const_of_vecMul_eq_zero hη₃ exampleInit hlim
    have hL : η₃ ⬝ᵥ θ = θ 9 := by
      simp only [η₃, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : η₃ ⬝ᵥ exampleInit = -1 := by
      simp only [η₃, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, exampleInit]
      simp
    linarith
  have r0 : θ 0 + θ 4 = 0 := by simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 0
  have r1 : -3 * θ 0 + 3 * θ 1 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 1
  have r2 : -(3 / 2) * θ 1 + 4 * θ 2 + (5 / 2) * θ 5 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 2
  have r4 : θ 4 + θ 5 = 0 := by simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 4
  have r5 : -2 * θ 0 + 2 * θ 5 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 5
  have r6 : -θ 2 - 2 * θ 5 + 4 * θ 6 - θ 10 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 6
  have r7 : 2 * θ 3 + 3 * θ 7 + θ 8 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 7
  have r8 : -θ 3 + θ 8 = 0 := by simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 8
  have r10 : θ 5 - 4 * θ 9 + 5 * θ 10 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 10
  have r11 : θ 2 - (3 / 2) * θ 10 + (11 / 2) * θ 11 + 3 * θ 12 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 11
  have r12 : -2 * θ 8 + 2 * θ 12 = 0 := by
    simpa [exampleDigraph_laplacian_mulVec] using congrFun hLθ 12
  have hθ_eq : θ = exampleLimit := by
    ext i
    fin_cases i <;> simp [exampleLimit] <;> linarith
  refine ⟨hθ_eq ▸ hlim, fun i ↦ ⟨3, ?_, ?_⟩⟩
  · rw [SignedDigraph.mem_leaderSet_iff, exampleDigraph_isLeader_iff]
    exact Or.inr (Or.inl rfl)
  · fin_cases i <;> simp [exampleLimit] <;> norm_num

end Example1

/-! ### Part 2: Compiled Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Strongly connected 2-node negative cycle (`0 → 1 (+1)`, `1 → 0 (-1)`): has `det L = 2 ≠ 0`
and all nodes structurally unbalanced, so it achieves state stability and therefore trivially
satisfies bipartite consensus, interval bipartite consensus, and bipartite containment tracking. -/
def negCycle2 : SignedDigraph (Fin 2) where
  adjWeight := Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
  loopless i := by fin_cases i <;> simp

/-- `negCycle2` is strongly connected (and hence quasi-strongly connected). -/
theorem negCycle2_isStronglyConnected : negCycle2.IsStronglyConnected := by
  intro i j hji
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · exact SignedDigraph.HasDirectedPath.of_hasEdge
      (by rw [SignedDigraph.hasEdge_iff]; simp [negCycle2] : negCycle2.HasEdge 0 1)
  · exact SignedDigraph.HasDirectedPath.of_hasEdge
      (by rw [SignedDigraph.hasEdge_iff]; simp [negCycle2] : negCycle2.HasEdge 1 0)
  · exact absurd rfl hji

/-- `negCycle2` is quasi-strongly connected, has `det L = 2 ≠ 0`, every node is structurally
unbalanced, and yet it satisfies state stability, bipartite consensus, interval bipartite
consensus, and bipartite containment tracking (counterexample to necessity in Theorems 4(1) and
5(1)). -/
theorem negCycle2_counterexample_theorem4_and_theorem5 :
    negCycle2.IsQuasiStronglyConnected ∧
      negCycle2.laplacian.det = 2 ∧
      (∀ i : Fin 2, negCycle2.IsStructurallyUnbalancedNode i) ∧
      negCycle2.ReachesStateStability ∧
      negCycle2.ReachesBipartiteConsensus ∧
      negCycle2.ReachesIntervalBipartiteConsensus ∧
      negCycle2.ReachesBipartiteContainmentTracking := by
  have hQSC : negCycle2.IsQuasiStronglyConnected :=
    negCycle2_isStronglyConnected.isQuasiStronglyConnected
  have hL : negCycle2.laplacian = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then -1 else 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [negCycle2, SignedDigraph.laplacian_diag, SignedDigraph.laplacian_offDiag]
  have hdet : negCycle2.laplacian.det = 2 := by
    rw [hL, Matrix.det_fin_two]
    norm_num
  have hunbal_graph : negCycle2.IsStructurallyUnbalanced := by
    rw [SignedDigraph.isStructurallyUnbalanced_iff,
      SignedDigraph.isStructurallyBalanced_iff_exists_signVector]
    rintro ⟨σ, hσ, hbal⟩
    have h01 := hbal 0 1
    have h10 := hbal 1 0
    simp only [negCycle2, Matrix.of_apply] at h01 h10
    norm_num at h01 h10
    have hprod : -(σ 0 * σ 1) * (σ 1 * σ 0) = -(σ 0 * σ 0) * (σ 1 * σ 1) := by ring
    rw [h01, h10, hσ.mul_self 0, hσ.mul_self 1] at hprod
    norm_num at hprod
  have hstab : negCycle2.ReachesStateStability :=
    (SignedDigraph.theorem4_part2 hQSC).mpr (by rw [hdet]; norm_num)
  have hunbal_nodes : ∀ i : Fin 2, negCycle2.IsStructurallyUnbalancedNode i :=
    (SignedDigraph.theorem5_part2 negCycle2).mp hstab
  exact ⟨hQSC, hdet, hunbal_nodes, hstab, hstab.reachesBipartiteConsensus,
    hstab.reachesIntervalBipartiteConsensus, hstab.reachesBipartiteContainmentTracking⟩

/-- Strongly connected balanced 2-node cycle (`0 → 1 (-1)`, `1 → 0 (-1)`), showing that the
sign-free left eigenvector formula `[\det(L_{11}), \det(L_{22})]^\top` on `duwen-v11.tex` line 303
is not a left zero-eigenvector of `L`, whereas `IsStronglyConnected.leftZeroVec` (including `σ_i`)
is. -/
def balancedCycle2 : SignedDigraph (Fin 2) where
  adjWeight := Matrix.of fun i j ↦ if i ≠ j then (-1 : ℝ) else 0
  loopless i := by simp

/-- On `balancedCycle2`, `fun i ↦ L.principalMinor (univ.erase i) = ![1, 1]` fails `η ᵥ* L = 0`,
whereas `IsStronglyConnected.leftZeroVec balancedCycle2 ![1, -1] = ![1, -1]` satisfies
`η ᵥ* L = 0`. -/
theorem balancedCycle2_unsigned_leftVec_ne_zero :
    let ηUnsigned : Fin 2 → ℝ :=
      fun i ↦ balancedCycle2.laplacian.principalMinor (Finset.univ.erase i)
    let ηSigned := SignedDigraph.IsStronglyConnected.leftZeroVec balancedCycle2 ![1, -1]
    ηUnsigned ᵥ* balancedCycle2.laplacian ≠ 0 ∧ ηSigned ᵥ* balancedCycle2.laplacian = 0 := by
  dsimp only
  have hL : balancedCycle2.laplacian = Matrix.of fun i j : Fin 2 ↦ (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [balancedCycle2, SignedDigraph.laplacian_diag, SignedDigraph.laplacian_offDiag]
  have hmin : ∀ i : Fin 2, balancedCycle2.laplacian.principalMinor (Finset.univ.erase i) = 1 := by
    intro i
    have heq : Finset.univ.erase i = {1 - i} := by
      fin_cases i <;> decide
    rw [heq, Matrix.principalMinor_singleton, hL]
    rfl
  refine ⟨?_, ?_⟩
  · intro h0
    have hc := congrFun h0 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hmin, Pi.zero_apply] at hc
    rw [hL] at hc
    norm_num at hc
  · ext j
    fin_cases j <;>
      (simp only [SignedDigraph.IsStronglyConnected.leftZeroVec_apply, hmin,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, Fin.isValue];
       rw [hL]; norm_num)

/-- **Source erratum (`duwen-v11.tex`, eq. (13), lines 517–528)**: `containmentWitnessDigraph`
(`0 → 2 (+1), 1 → 2 (+1)`) is neither quasi-strongly connected nor decomposable into nontrivial
zero-coupling components `S` and `Sᶜ`. -/
theorem containmentWitnessDigraph_no_disconnected_split :
    ¬ containmentWitnessDigraph.IsQuasiStronglyConnected ∧
      ¬ ∃ S : Set (Fin 3), S.Nonempty ∧ Sᶜ.Nonempty ∧
        containmentWitnessDigraph.HasNoExternalInEdges S ∧
        containmentWitnessDigraph.HasNoExternalInEdges Sᶜ := by
  have he02 : containmentWitnessDigraph.HasEdge 0 2 := by
    rw [SignedDigraph.hasEdge_iff]; exact one_ne_zero
  have he12 : containmentWitnessDigraph.HasEdge 1 2 := by
    rw [SignedDigraph.hasEdge_iff]; exact one_ne_zero
  have hNoIn0 : ∀ j : Fin 3, ¬ containmentWitnessDigraph.HasEdge j 0 := fun j ↦ by
    rw [SignedDigraph.hasEdge_iff, not_not]; fin_cases j <;> rfl
  have hNoIn1 : ∀ j : Fin 3, ¬ containmentWitnessDigraph.HasEdge j 1 := fun j ↦ by
    rw [SignedDigraph.hasEdge_iff, not_not]; fin_cases j <;> rfl
  constructor
  · rintro ⟨r, hr⟩
    fin_cases r
    · have h01 : Relation.ReflTransGen containmentWitnessDigraph.HasEdge 0 1 := hr.reflTransGen 1
      rcases Relation.ReflTransGen.cases_tail h01 with h | ⟨b, _, hb1⟩
      · exact absurd h (by decide)
      · exact hNoIn1 b hb1
    · have h10 : Relation.ReflTransGen containmentWitnessDigraph.HasEdge 1 0 := hr.reflTransGen 0
      rcases Relation.ReflTransGen.cases_tail h10 with h | ⟨b, _, hb0⟩
      · exact absurd h (by decide)
      · exact hNoIn0 b hb0
    · have h20 : Relation.ReflTransGen containmentWitnessDigraph.HasEdge 2 0 := hr.reflTransGen 0
      rcases Relation.ReflTransGen.cases_tail h20 with h | ⟨b, _, hb0⟩
      · exact absurd h (by decide)
      · exact hNoIn0 b hb0
  · rintro ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, hS, hSc⟩
    by_cases h2 : (2 : Fin 3) ∈ S
    · have h0 : (0 : Fin 3) ∈ S := by
        by_contra h0not; exact hS 0 h0not 2 h2 he02
      have h1 : (1 : Fin 3) ∈ S := by
        by_contra h1not; exact hS 1 h1not 2 h2 he12
      fin_cases b
      · exact hb h0
      · exact hb h1
      · exact hb h2
    · have h0 : (0 : Fin 3) ∈ Sᶜ := by
        by_contra h0not; exact hSc 0 h0not 2 h2 he02
      have h1 : (1 : Fin 3) ∈ Sᶜ := by
        by_contra h1not; exact hSc 1 h1not 2 h2 he12
      fin_cases a
      · exact h0 ha
      · exact h1 ha
      · exact h2 ha

end ErrataCounterexamples

end Papers.arxiv_2105_02402
