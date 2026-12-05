module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Themistoklis
   Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis, "Distributed Event-Triggered
   Algorithms for Finite-Time Privacy-Preserving Quantized Average Consensus", arXiv:2102.06778
   (v1), https://arxiv.org/abs/2102.06778. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06778.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Privacy Analysis and Non-Vacuity Witnesses (`arXiv:2102.06778v1`)

This module formalizes the initialization sum preservation identity for Algorithm 2, Proposition 2
(`\label{prop_privacy_2}`), the four-vertex network witness from Figure 2
(`\label{prob_form_graph}`), and a three-vertex standing-hypothesis non-vacuity witness for
Algorithm 1, using canonical `Digraph` carriers and standard Lean axioms.

## Source correspondence

- Section V (`\label{sec:distr_algo2}`): initialization mass-sum preservation `alg2YInit_sum`.
- Proposition 2 (`\label{prop_privacy_2}`): topological sufficient condition `prop_privacy_2`
  for Algorithm 2 privacy preservation (`j ∈ Vp`, `D.Adj j l`, `l ∉ Vc`).
- Figure 2 (`\label{prob_form_graph}`): explicit four-vertex strongly connected digraph witness
  `fig2Digraph`, `fig2PortOrder`, `fig2_preservesPrivacyAlg2_one`, and
  `fig2_preservesPrivacyAlg2_two`, and `fig2_preservesPrivacyAlg2_curious_nonzero`.
- Standing-hypothesis non-vacuity for Algorithm 1: `prop1_standing_nonvacuous`.

## Formalization notes

Proposition 2 holds as stated; `prop1_standing_nonvacuous` witnesses joint satisfiability of the
standing network and strict offset hypotheses for Algorithm 1.
-/

public section

namespace Papers.arxiv_2102_06778

/-! ### Algorithm 2 Sum Preservation and Proposition 2 -/

section Algorithm2Privacy

/-- Initialization in Algorithm 2 preserves the global sum of initial node values. -/
theorem alg2YInit_sum {V : Type*} [Fintype V] (D : Digraph V) (uEdge : V → V → ℤ)
    (y₀ : V → ℤ) : ∑ j : V, alg2YInit D uEdge y₀ j = ∑ j : V, y₀ j := by
  classical
  simp_rw [alg2YInit_def, alg2UInit_def, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ if D.Adj i j then uEdge i j else 0)]
  ring

private lemma sum_outEdge_perturb {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (uEdge : V → V → ℤ) {j l : V} (hadj : D.Adj j l) (v : V) :
    (∑ b : V, if D.Adj v b then
        (if v = j ∧ b = l then uEdge j l + 1 else uEdge v b) else 0) =
      (∑ b : V, if D.Adj v b then uEdge v b else 0) + (if v = j then 1 else 0) := by
  have hpoint :
      (fun b : V ↦ if D.Adj v b then
          (if v = j ∧ b = l then uEdge j l + 1 else uEdge v b) else 0) =
        fun b : V ↦ (if D.Adj v b then uEdge v b else 0) +
          (if b = l then (if v = j then 1 else 0) else 0) := by
    funext b
    by_cases hv : v = j <;> by_cases hb : b = l
    · subst hv hb
      simp [hadj]
    · simp [hv, hb]
    · simp [hv, hb]
    · simp [hv, hb]
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma sum_inEdge_perturb {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (uEdge : V → V → ℤ) {j l : V} (hadj : D.Adj j l) (v : V) :
    (∑ a : V, if D.Adj a v then
        (if a = j ∧ v = l then uEdge j l + 1 else uEdge a v) else 0) =
      (∑ a : V, if D.Adj a v then uEdge a v else 0) + (if v = l then 1 else 0) := by
  have hpoint :
      (fun a : V ↦ if D.Adj a v then
          (if a = j ∧ v = l then uEdge j l + 1 else uEdge a v) else 0) =
        fun a : V ↦ (if D.Adj a v then uEdge a v else 0) +
          (if a = j then (if v = l then 1 else 0) else 0) := by
    funext a
    by_cases ha : a = j <;> by_cases hv : v = l
    · subst ha hv
      simp [hadj]
    · simp [ha, hv]
    · simp [ha, hv]
    · simp [ha, hv]
  rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- In Algorithm 2, a privacy-preserving node `j ∈ Vp` with at least one non-curious out-neighbor
`l ∉ Vc` preserves the privacy of its initial value against colluding curious nodes `Vc`. -/
theorem prop_privacy_2 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {D : Digraph V}
    (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) (P : D.OutNeighborOrdering)
    {Vp Vc Vn : Set V} (hpart : IsNodePartition Vp Vc Vn) {uEdge : V → V → ℤ}
    (hu : IsValidAlg2Offsets Vp Vc uEdge) (y₀ : V → ℤ) {j l : V} (hj : j ∈ Vp)
    (hadj : D.Adj j l) (hlc : l ∉ Vc) :
    PreservesPrivacyAlg2 D P hD.outDegree_pos Vp Vc uEdge y₀ j := by
  classical
  have hjl : j ≠ l := hloop.ne_of_adj hadj
  have hjc : j ∉ Vc := hpart.notMem_vc_of_mem_vp hj
  let y₀' : V → ℤ := fun v ↦ if v = j then y₀ j + 1 else if v = l then y₀ l - 1 else y₀ v
  let uEdge' : V → V → ℤ := fun a b ↦ if a = j ∧ b = l then uEdge j l + 1 else uEdge a b
  refine (preservesPrivacyAlg2_iff D P hD.outDegree_pos Vp Vc uEdge y₀ j).mpr
    ⟨uEdge', y₀', ?_, ?_, ?_⟩
  · rw [isValidAlg2Offsets_iff]
    intro i hi b
    have hij : i ≠ j := fun h ↦ hi (Or.inl (h ▸ hj))
    simp [uEdge', hij, (isValidAlg2Offsets_iff Vp Vc uEdge).mp hu i hi b]
  · refine (sameCuriousObsAlg2_iff D P hD.outDegree_pos Vc uEdge y₀ uEdge' y₀').mpr
      ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      have hcj : c ≠ j := fun h ↦ hjc (h ▸ hc)
      have hcl : c ≠ l := fun h ↦ hlc (h ▸ hc)
      simp [y₀', hcj, hcl]
    · have hypt : y₀' = fun v : V ↦
          y₀ v + (if v = j then (1 : ℤ) else 0) + (if v = l then (-1 : ℤ) else 0) := by
        funext v
        by_cases hvj : v = j
        · simp [y₀', hvj, hjl]
        · by_cases hvl : v = l
          · subst hvl
            simp [y₀', hjl.symm, sub_eq_add_neg]
          · simp [y₀', hvj, hvl]
      rw [hypt]
      simp [Finset.sum_add_distrib]
    · intro a b hab
      have hnot : ¬ (a = j ∧ b = l) := by
        rintro ⟨rfl, rfl⟩
        exact hab.elim hjc hlc
      simp [uEdge', hnot]
    · have hyinit : alg2YInit D uEdge' y₀' = alg2YInit D uEdge y₀ := by
        funext v
        rw [alg2YInit_def, alg2YInit_def, alg2UInit_def, alg2UInit_def]
        rw [sum_outEdge_perturb D uEdge hadj v, sum_inEdge_perturb D uEdge hadj v]
        have hyv : y₀' v = y₀ v + (if v = j then (1 : ℤ) else 0) -
            (if v = l then (1 : ℤ) else 0) := by
          by_cases hvj : v = j
          · simp [y₀', hvj, hjl]
          · by_cases hvl : v = l
            · subst hvl
              simp [y₀', hjl.symm]
            · simp [y₀', hvj, hvl]
        rw [hyv]
        ring
      intro k i
      rw [alg2Run_def, alg2Run_def, hyinit]
  · simp [y₀']

end Algorithm2Privacy

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Four-vertex strongly connected digraph (`0 ↦ v_λ`, `1 ↦ v_{j₁}`, `2 ↦ v_{j₂}`, `3 ↦ v_c`)
with directed arcs `0 → 1`, `1 → 2`, `2 → 0`, `2 → 3`, and `3 → 1`. -/
def fig2Digraph : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (2, 3), (3, 1)}

/-- Definitional expansion of `fig2Digraph`. -/
theorem fig2Digraph_def :
    fig2Digraph = Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (2, 3), (3, 1)} := by
  rfl

/-- Characterization of adjacency in `fig2Digraph`. -/
@[simp] theorem fig2Digraph_adj (u v : Fin 4) :
    fig2Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 1) := by
  rw [fig2Digraph_def, Digraph.ofArcSet_adj]
  simp [Prod.ext_iff]

/-- `fig2Digraph` has no self-loops. -/
theorem fig2Digraph_isLoopless : fig2Digraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v
  fin_cases v <;> simp

/-- `fig2Digraph` is strongly connected. -/
theorem fig2Digraph_isStronglyConnected : fig2Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : fig2Digraph.Adj 0 1 := by simp
  have h12 : fig2Digraph.Adj 1 2 := by simp
  have h20 : fig2Digraph.Adj 2 0 := by simp
  have h23 : fig2Digraph.Adj 2 3 := by simp
  have h31 : fig2Digraph.Adj 3 1 := by simp
  have toZero : ∀ u : Fin 4, Relation.ReflTransGen fig2Digraph.Adj u 0 := by
    intro u
    fin_cases u
    · exact .refl
    · exact (Relation.ReflTransGen.single h12).trans (.single h20)
    · exact .single h20
    · exact (Relation.ReflTransGen.single h31).trans
        ((Relation.ReflTransGen.single h12).trans (.single h20))
  have fromZero : ∀ v : Fin 4, Relation.ReflTransGen fig2Digraph.Adj 0 v := by
    intro v
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact (Relation.ReflTransGen.single h01).trans (.single h12)
    · exact ((Relation.ReflTransGen.single h01).trans (.single h12)).trans (.single h23)
  intro u v
  exact (toZero u).trans (fromZero v)

private theorem fig2_outDegree_zero : fig2Digraph.outDegree 0 = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hf : Finset.filter (fun w : Fin 4 ↦ fig2Digraph.Adj 0 w) Finset.univ = {1} := by
    ext w
    fin_cases w <;> simp
  rw [hf, Finset.card_singleton]

private theorem fig2_outDegree_one : fig2Digraph.outDegree 1 = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hf : Finset.filter (fun w : Fin 4 ↦ fig2Digraph.Adj 1 w) Finset.univ = {2} := by
    ext w
    fin_cases w <;> simp
  rw [hf, Finset.card_singleton]

private theorem fig2_outDegree_two : fig2Digraph.outDegree 2 = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hf : Finset.filter (fun w : Fin 4 ↦ fig2Digraph.Adj 2 w) Finset.univ = {0, 3} := by
    ext w
    fin_cases w <;> simp
  rw [hf]
  decide

private theorem fig2_outDegree_three : fig2Digraph.outDegree 3 = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hf : Finset.filter (fun w : Fin 4 ↦ fig2Digraph.Adj 3 w) Finset.univ = {1} := by
    ext w
    fin_cases w <;> simp
  rw [hf, Finset.card_singleton]

/-- Every vertex of `fig2Digraph` has strictly positive out-degree. -/
theorem fig2_outDegree_pos (v : Fin 4) : 0 < fig2Digraph.outDegree v := by
  rw [Digraph.outDegree_pos_iff]
  fin_cases v
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- Three-way node partition `{1, 2} / {3} / {0}` of `fig2Digraph`. -/
theorem fig2_isNodePartition : IsNodePartition ({1, 2} : Set (Fin 4)) {3} {0} := by
  rw [isNodePartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> decide
  · rw [Set.disjoint_left]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> decide
  · rw [Set.disjoint_singleton]
    decide
  · ext x
    fin_cases x <;> simp

private def portEquivZero : Fin 1 ≃ fig2Digraph.outNeighborSet 0 where
  toFun _ := ⟨1, (Digraph.mem_outNeighborSet_iff).mpr (by simp)⟩
  invFun _ := 0
  left_inv k := (Fin.eq_zero k).symm
  right_inv w := by
    rcases w with ⟨w, hw⟩
    rw [Digraph.mem_outNeighborSet_iff] at hw
    fin_cases w <;> simp at hw ⊢

private def portEquivOne : Fin 1 ≃ fig2Digraph.outNeighborSet 1 where
  toFun _ := ⟨2, (Digraph.mem_outNeighborSet_iff).mpr (by simp)⟩
  invFun _ := 0
  left_inv k := (Fin.eq_zero k).symm
  right_inv w := by
    rcases w with ⟨w, hw⟩
    rw [Digraph.mem_outNeighborSet_iff] at hw
    fin_cases w <;> simp at hw ⊢

private def portEquivTwo : Fin 2 ≃ fig2Digraph.outNeighborSet 2 where
  toFun k :=
    if k = 0 then ⟨0, (Digraph.mem_outNeighborSet_iff).mpr (by simp)⟩
    else ⟨3, (Digraph.mem_outNeighborSet_iff).mpr (by simp)⟩
  invFun w := if w.1 = 0 then 0 else 1
  left_inv k := by
    fin_cases k <;> rfl
  right_inv w := by
    rcases w with ⟨w, hw⟩
    rw [Digraph.mem_outNeighborSet_iff] at hw
    fin_cases w <;> simp at hw ⊢

private def portEquivThree : Fin 1 ≃ fig2Digraph.outNeighborSet 3 where
  toFun _ := ⟨1, (Digraph.mem_outNeighborSet_iff).mpr (by simp)⟩
  invFun _ := 0
  left_inv k := (Fin.eq_zero k).symm
  right_inv w := by
    rcases w with ⟨w, hw⟩
    rw [Digraph.mem_outNeighborSet_iff] at hw
    fin_cases w <;> simp at hw ⊢

/-- Concrete round-robin port ordering for `fig2Digraph`. -/
def fig2PortOrder : fig2Digraph.OutNeighborOrdering
  | 0 => (Equiv.cast (congrArg Fin fig2_outDegree_zero)).trans portEquivZero
  | 1 => (Equiv.cast (congrArg Fin fig2_outDegree_one)).trans portEquivOne
  | 2 => (Equiv.cast (congrArg Fin fig2_outDegree_two)).trans portEquivTwo
  | 3 => (Equiv.cast (congrArg Fin fig2_outDegree_three)).trans portEquivThree

/-- Concrete initial states for the four-vertex non-vacuity witness on `fig2Digraph`. -/
def fig2InitY : Fin 4 → ℤ := ![1, 2, 3, 4]

/-- Definitional expansion of `fig2InitY`. -/
theorem fig2InitY_def : fig2InitY = ![1, 2, 3, 4] := by
  rfl

/-- Pointwise evaluation of `fig2InitY`. -/
@[simp] theorem fig2InitY_apply (i : Fin 4) : fig2InitY i = ![1, 2, 3, 4] i := by
  rfl

/-- Node `1 ∈ Vp` preserves its initial privacy in `fig2Digraph` via non-curious out-neighbor `2`.
-/
theorem fig2_preservesPrivacyAlg2_one :
    PreservesPrivacyAlg2 fig2Digraph fig2PortOrder
      fig2Digraph_isStronglyConnected.outDegree_pos {1, 2} {3} 0 fig2InitY 1 := by
  refine prop_privacy_2 fig2Digraph_isLoopless fig2Digraph_isStronglyConnected
    fig2PortOrder fig2_isNodePartition ?_ fig2InitY
    (j := 1) (l := 2) (by simp) (by simp) (by simp)
  rw [isValidAlg2Offsets_iff]
  intro _ _ _
  rfl

/-- Node `2 ∈ Vp` preserves its initial privacy in `fig2Digraph` via non-curious out-neighbor `0`.
-/
theorem fig2_preservesPrivacyAlg2_two :
    PreservesPrivacyAlg2 fig2Digraph fig2PortOrder
      fig2Digraph_isStronglyConnected.outDegree_pos {1, 2} {3} 0 fig2InitY 2 := by
  refine prop_privacy_2 fig2Digraph_isLoopless fig2Digraph_isStronglyConnected
    fig2PortOrder fig2_isNodePartition ?_ fig2InitY
    (j := 2) (l := 0) (by simp) (by simp) (by simp)
  rw [isValidAlg2Offsets_iff]
  intro _ _ _
  rfl

/-- Even when curious node `3 ∈ Vc` runs Algorithm 2 with a nonzero edge offset `uEdge 3 1 = 5`,
node `1 ∈ Vp` in `fig2Digraph` preserves initial privacy via non-curious out-neighbor `2`. -/
theorem fig2_preservesPrivacyAlg2_curious_nonzero :
    PreservesPrivacyAlg2 fig2Digraph fig2PortOrder
      fig2Digraph_isStronglyConnected.outDegree_pos {1, 2} {3}
      (fun a b ↦ if a = 3 ∧ b = 1 then 5 else 0) fig2InitY 1 := by
  refine prop_privacy_2 fig2Digraph_isLoopless fig2Digraph_isStronglyConnected
    fig2PortOrder fig2_isNodePartition ?_ fig2InitY
    (j := 1) (l := 2) (by simp) (by simp) (by simp)
  rw [isValidAlg2Offsets_iff]
  intro i hi b
  have hi3 : i ≠ 3 := fun h ↦ hi (Or.inr (by simp [h]))
  simp [hi3]

/-- Standing-hypothesis non-vacuity witness on `Fin 3` showing that looplessness, strong
connectivity, three-way node partitioning, and valid/strict Algorithm 1 offsets are jointly
satisfiable. -/
theorem prop1_standing_nonvacuous :
    ∃ (D : Digraph (Fin 3)) (_P : D.OutNeighborOrdering) (_hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 3)) (L : Fin 3 → ℕ) (uSeq : Fin 3 → ℕ → ℤ),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        IsValidAlg1Offsets D Vp L uSeq ∧ IsStrictAlg1Offsets D Vp L uSeq := by
  classical
  let D : Digraph (Fin 3) := Digraph.ofArcSet {(0, 1), (1, 2), (2, 0)}
  have hAdj : ∀ u v : Fin 3,
      D.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    intro u v
    rw [Digraph.ofArcSet_adj]
    simp [Prod.ext_iff]
  have hloop : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro v
    fin_cases v <;> simp [hAdj]
  have hD : D.IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    have h01 : D.Adj 0 1 := (hAdj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    have h12 : D.Adj 1 2 := (hAdj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h20 : D.Adj 2 0 := (hAdj 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have toZero : ∀ u : Fin 3, Relation.ReflTransGen D.Adj u 0 := by
      intro u
      fin_cases u
      · exact .refl
      · exact (Relation.ReflTransGen.single h12).trans (.single h20)
      · exact .single h20
    have fromZero : ∀ v : Fin 3, Relation.ReflTransGen D.Adj 0 v := by
      intro v
      fin_cases v
      · exact .refl
      · exact .single h01
      · exact (Relation.ReflTransGen.single h01).trans (.single h12)
    intro u v
    exact (toZero u).trans (fromZero v)
  have h0 : D.outDegree 0 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]
    have hf : Finset.filter (fun w : Fin 3 ↦ D.Adj 0 w) Finset.univ = {1} := by
      ext w; fin_cases w <;> simp [hAdj]
    rw [hf, Finset.card_singleton]
  have h1 : D.outDegree 1 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]
    have hf : Finset.filter (fun w : Fin 3 ↦ D.Adj 1 w) Finset.univ = {2} := by
      ext w; fin_cases w <;> simp [hAdj]
    rw [hf, Finset.card_singleton]
  have h2 : D.outDegree 2 = 1 := by
    rw [Digraph.outDegree_eq_card_filter]
    have hf : Finset.filter (fun w : Fin 3 ↦ D.Adj 2 w) Finset.univ = {0} := by
      ext w; fin_cases w <;> simp [hAdj]
    rw [hf, Finset.card_singleton]
  have hdeg : ∀ v : Fin 3, D.outDegree v = 1 := by
    intro v
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
  have hpos : ∀ v : Fin 3, 0 < D.outDegree v := by
    intro v
    rw [hdeg v]
    decide
  let P : D.OutNeighborOrdering := fun v ↦
    have hcard : Fintype.card (D.outNeighborSet v) = D.outDegree v := by
      rw [Digraph.outDegree_eq_card_filter, Fintype.card_ofFinset]
      simp [Digraph.mem_outNeighborSet_iff]
    (Fintype.equivFinOfCardEq hcard).symm
  let L : Fin 3 → ℕ := fun _ ↦ 1
  let uSeq : Fin 3 → ℕ → ℤ := fun _ l ↦ if l ≤ 1 then 1 else 0
  have hpart : IsNodePartition ({0} : Set (Fin 3)) {1} {2} := by
    rw [isNodePartition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_singleton]; decide
    · rw [Set.disjoint_singleton]; decide
    · rw [Set.disjoint_singleton]; decide
    · ext x; fin_cases x <;> simp
  have hstrict : IsStrictAlg1Offsets D {0} L uSeq := by
    rw [isStrictAlg1Offsets_iff]
    intro j _
    refine ⟨?_, ?_, ?_⟩
    · rw [hdeg j]
    · intro l hl
      change l ≤ 1 at hl
      simp [uSeq, hl]
    · intro l hl
      change 1 < l at hl
      simp [uSeq, Nat.not_le_of_lt hl]
  exact ⟨D, P, hpos, {0}, {1}, {2}, L, uSeq, hloop, hD, hpart, hstrict.isValid, hstrict⟩

end NonVacuity

end Papers.arxiv_2102_06778
