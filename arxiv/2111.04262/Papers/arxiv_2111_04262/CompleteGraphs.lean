module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adam Buzzard, Nathan Shank,
"Vertex and Mixed $k$-Diameter Component Connectivity", arXiv:2111.04262 (v1),
https://arxiv.org/abs/2111.04262. Original paper copyright (c) 2021 Adam Buzzard, Nathan Shank,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_04262.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# $k$-Diameter Component Connectivity of Complete and Complete Bipartite Graphs

This module formalizes the vertex and mixed $k$-diameter component connectivity results for
complete graphs $K_n$ and complete bipartite graphs $K_{a,b}$ from Adam Buzzard and Nathan Shank,
*Vertex and Mixed $k$-Diameter Component Connectivity* (`arXiv:2111.04262v1`), together with the
underlying $2$-diameter edge connectivity formula for $K_{a,b}$ cited from Buzzard and Shank (2018).

For $k \ge 2$, every complete graph has extended diameter at most $1$, hence is already in a
$k$-diameter failure state, yielding $CV_k(K_n) = 0$ and $CM_k(K_n, p) = 0$. For complete
bipartite graphs $K_{a,b}$ modeled on `completeBipartiteGraph (Fin a) (Fin b)`, deleting any vertex
set $V'$ leaves an induced subgraph isomorphic to $K_{r,s}$ on the surviving parts; combined with
the metric characterization of failure states of $K_{a,b}$, this determines $CV_k(K_{a,b})$ for all
$k \ge 2$. Proving directly that $CE_2(K_{a,b}) = \min(a,b)(\max(a,b) - 1) = ab - \min(a,b)$ via
partial matchings and maximum-degree-$1$ subgraphs, we establish that any $p$-element subset of the
smaller part is an optimal $p$-set at $k = 2$ and derive the closed form of $CM_k(K_{a,b}, p)$.

## Main declarations

* Complete graphs:
  `SimpleGraph.isKDiameterFailureState_completeGraph`,
  `SimpleGraph.cvConnectivity_completeGraph`,
  `SimpleGraph.ceConnectivity_completeGraph`,
  `SimpleGraph.cmConnectivity_completeGraph`.
* Induced subgraphs and failure states of complete bipartite graphs:
  `SimpleGraph.completeBipartiteGraphInduceComplIso`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_two_iff`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_iff`.
* Vertex $k$-diameter component connectivity of $K_{a,b}$:
  `SimpleGraph.cvConnectivity_completeBipartiteGraph`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_one_one`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_two_of_two_le_max`.
* Edge $2$-diameter component connectivity of $K_{a,b}$:
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two`,
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two_eq_mul_sub_min`,
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two_of_le`.
* Optimal $p$-sets and mixed $k$-diameter component connectivity of $K_{a,b}$:
  `SimpleGraph.isOptimalPSet_completeBipartiteGraph_two_of_subset_inl`,
  `SimpleGraph.isOptimalPSet_completeBipartiteGraph_two_left`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_one_one`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_two`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_three_five_two_one`.

## Source correspondence

* Section 3.3, Theorem 3.3 (`\label{vertexcomplete}`, lines 214–220):
  `SimpleGraph.isKDiameterFailureState_completeGraph`,
  `SimpleGraph.cvConnectivity_completeGraph`.
* Section 3.4, Theorem 3.4 (`\label{vertexcompbipart}`, lines 223–239):
  `SimpleGraph.completeBipartiteGraphInduceComplIso`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_two_iff`,
  `SimpleGraph.isKDiameterFailureState_completeBipartiteGraph_iff`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_one_one`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.cvConnectivity_completeBipartiteGraph_two_of_two_le_max`.
* Section 4.3, Theorem 4.3 (lines 419–425):
  `SimpleGraph.cmConnectivity_completeGraph`.
* Cited edge-connectivity formula for $K_{a,b}$ at $k = 2$ (Buzzard–Shank 2018, Theorem 3.3,
  used in Section 4.4, lines 447, 451, 463):
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two`,
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two_eq_mul_sub_min`,
  `SimpleGraph.ceConnectivity_completeBipartiteGraph_two_of_le`.
* Section 4.4, optimal $p$-set claim (line 447) and Theorem 4.4 (lines 427–483):
  `SimpleGraph.isOptimalPSet_completeBipartiteGraph_two_of_subset_inl`,
  `SimpleGraph.isOptimalPSet_completeBipartiteGraph_two_left`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_one_one`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_of_two_lt`,
  `SimpleGraph.cmConnectivity_completeBipartiteGraph_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_04262

open SimpleGraph

/-! ### 1. Complete graphs -/

section CompleteGraph

private lemma ediam_completeGraph_le_one (V : Type*) : (completeGraph V).ediam ≤ 1 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rw [edist_le_one_iff_adj_or_eq]
  exact ne_or_eq u v

/-- For every `k ≥ 2`, the complete graph on any vertex type `V` is in a $k$-diameter failure
state because any two distinct vertices are adjacent (extended distance `1 < k`). -/
theorem isKDiameterFailureState_completeGraph (V : Type*) {k : ℕ} (hk : 2 ≤ k) :
    IsKDiameterFailureState (completeGraph V) k := by
  refine isKDiameterFailureState_of_ediam_lt ((ediam_completeGraph_le_one V).trans_lt ?_)
  exact Nat.one_lt_cast.mpr (by omega)

/-- For every `n : ℕ` and `k ≥ 2`, the $k$-diameter component vertex connectivity parameter of the
complete graph `completeGraph (Fin n)` is `0`. -/
theorem cvConnectivity_completeGraph (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    cvConnectivity (completeGraph (Fin n)) k = 0 :=
  cvConnectivity_eq_zero_iff.mpr (isKDiameterFailureState_completeGraph (Fin n) hk)

/-- For every vertex type `V` and `k ≥ 2`, the $k$-diameter component edge connectivity parameter
of `completeGraph V` is `0`. -/
theorem ceConnectivity_completeGraph (V : Type*) {k : ℕ} (hk : 2 ≤ k) :
    ceConnectivity (completeGraph V) k = 0 :=
  ceConnectivity_eq_zero_of_isKDiameterFailureState (isKDiameterFailureState_completeGraph V hk)

/-- For all `n p : ℕ` and `k ≥ 2`, the mixed $k$-diameter component connectivity function of
`completeGraph (Fin n)` satisfies `cmConnectivity (completeGraph (Fin n)) k p = 0`. -/
theorem cmConnectivity_completeGraph (n p : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    cmConnectivity (completeGraph (Fin n)) k p = 0 := by
  by_cases hp : p ≤ n
  · have hp' : p ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hp
    obtain ⟨V', -, hcard⟩ := Finset.exists_subset_card_eq hp'
    refine cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting ⟨V', hcard, ?_⟩
    rw [isKDiameterVertexDisconnecting_iff_failureState, induce_top]
    exact isKDiameterFailureState_completeGraph _ hk
  · have hemp :
        {q : ℕ | ∃ V' : Finset (Fin n),
          V'.card = p ∧ ceConnectivity ((completeGraph (Fin n)).induce {x | x ∉ V'}) k = q} =
          ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V' hcard _
      have hle : V'.card ≤ n := by simpa using Finset.card_le_univ V'
      omega
    rw [cmConnectivity_def, hemp, Nat.sInf_empty]

end CompleteGraph

/-! ### 2. Induced subgraphs and failure states of complete bipartite graphs -/

section CompleteBipartiteFailureState

private def induceCompleteBipartiteGraphSetIso {A B : Type*} (s : Set (A ⊕ B)) :
    (completeBipartiteGraph A B).induce s ≃g
      completeBipartiteGraph {i : A // Sum.inl i ∈ s} {j : B // Sum.inr j ∈ s} where
  toFun x := match x with
    | ⟨Sum.inl i, hi⟩ => Sum.inl ⟨i, hi⟩
    | ⟨Sum.inr j, hj⟩ => Sum.inr ⟨j, hj⟩
  invFun y := match y with
    | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩
    | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
  left_inv x := by obtain ⟨i | j, _⟩ := x <;> rfl
  right_inv y := by obtain ⟨i, _⟩ | ⟨j, _⟩ := y <;> rfl
  map_rel_iff' {x y} := by obtain ⟨i | j, _⟩ := x <;> obtain ⟨i' | j', _⟩ := y <;> simp

/-- Deleting a finite vertex set `V'` from `completeBipartiteGraph (Fin a) (Fin b)` yields an
induced subgraph canonically isomorphic to `completeBipartiteGraph (Fin r) (Fin s)`, where `r` and
`s` are the numbers of surviving vertices in the left and right parts respectively. -/
def completeBipartiteGraphInduceComplIso {a b : ℕ} (V' : Finset (Fin a ⊕ Fin b)) :
    (completeBipartiteGraph (Fin a) (Fin b)).induce {x : Fin a ⊕ Fin b | x ∉ V'} ≃g
      completeBipartiteGraph
        (Fin (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V').card)
        (Fin (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V').card) := by
  let sL : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V'
  let sR : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V'
  let eL : {i : Fin a // Sum.inl i ∈ {x : Fin a ⊕ Fin b | x ∉ V'}} ≃ Fin sL.card :=
    (Equiv.subtypeEquivRight fun i ↦ by simp [sL]).trans (sL.orderIsoOfFin rfl).symm.toEquiv
  let eR : {j : Fin b // Sum.inr j ∈ {x : Fin a ⊕ Fin b | x ∉ V'}} ≃ Fin sR.card :=
    (Equiv.subtypeEquivRight fun j ↦ by simp [sR]).trans (sR.orderIsoOfFin rfl).symm.toEquiv
  exact (induceCompleteBipartiteGraphSetIso {x : Fin a ⊕ Fin b | x ∉ V'}).trans
    (completeBipartiteGraphCongr eL eR)

private lemma card_deleted_parts_completeBipartiteGraph {a b : ℕ}
    (V' : Finset (Fin a ⊕ Fin b)) :
    (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∈ V').card ≤ a ∧
      (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V').card ≤ b ∧
      (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∈ V').card +
        (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V').card = V'.card ∧
      (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V').card =
        a - (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∈ V').card ∧
      (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V').card =
        b - (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V').card := by
  let dL : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∈ V'
  let dR : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V'
  let rL : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V'
  let rR : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V'
  have hsumL : dL.card + rL.card = a := by
    simpa [dL, rL] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
        (fun i : Fin a ↦ Sum.inl i ∈ V')
  have hsumR : dR.card + rR.card = b := by
    simpa [dR, rR] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
        (fun j : Fin b ↦ Sum.inr j ∈ V')
  have hunion :
      V' = dL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ dR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v with
    | inl i => simp [dL]
    | inr j => simp [dR]
  have hdisj :
      Disjoint (dL.map ⟨Sum.inl, Sum.inl_injective⟩) (dR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hvL
    obtain ⟨j, -, hEq⟩ := Finset.mem_map.mp hvR
    cases hEq
  have hVcard : dL.card + dR.card = V'.card := by
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hc
    exact hc.symm
  change dL.card ≤ a ∧ dR.card ≤ b ∧ dL.card + dR.card = V'.card ∧
    rL.card = a - dL.card ∧ rR.card = b - dR.card
  exact ⟨by omega, by omega, hVcard, by omega, by omega⟩

private lemma edist_completeBipartiteGraph_le_two {A B : Type*} {u v : A ⊕ B}
    (hr : (completeBipartiteGraph A B).Reachable u v) :
    (completeBipartiteGraph A B).edist u v ≤ 2 := by
  cases u with
  | inl i₁ =>
    cases v with
    | inl i₂ =>
      obtain ⟨w⟩ := hr
      cases w with
      | nil => simp
      | @cons _ w₁ _ hadj _ =>
        cases w₁ with
        | inl i' => simp at hadj
        | inr j =>
          have h1 : (completeBipartiteGraph A B).Adj (Sum.inl i₁) (Sum.inr j) := by simp
          have h2 : (completeBipartiteGraph A B).Adj (Sum.inr j) (Sum.inl i₂) := by simp
          exact edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    | inr j₂ =>
      have hadj : (completeBipartiteGraph A B).Adj (Sum.inl i₁) (Sum.inr j₂) := by simp
      rw [edist_eq_one_iff_adj.mpr hadj]
      norm_num
  | inr j₁ =>
    cases v with
    | inl i₂ =>
      have hadj : (completeBipartiteGraph A B).Adj (Sum.inr j₁) (Sum.inl i₂) := by simp
      rw [edist_eq_one_iff_adj.mpr hadj]
      norm_num
    | inr j₂ =>
      obtain ⟨w⟩ := hr
      cases w with
      | nil => simp
      | @cons _ w₁ _ hadj _ =>
        cases w₁ with
        | inl i =>
          have h1 : (completeBipartiteGraph A B).Adj (Sum.inr j₁) (Sum.inl i) := by simp
          have h2 : (completeBipartiteGraph A B).Adj (Sum.inl i) (Sum.inr j₂) := by simp
          exact edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
        | inr j' => simp at hadj

/-- For every `k > 2`, any complete bipartite graph `completeBipartiteGraph A B` is in a
$k$-diameter failure state because every pair of mutually reachable vertices is at distance at
most `2`. -/
theorem isKDiameterFailureState_completeBipartiteGraph_of_two_lt (A B : Type*) {k : ℕ}
    (hk : 2 < k) :
    IsKDiameterFailureState (completeBipartiteGraph A B) k := by
  rw [isKDiameterFailureState_iff_forall_edist_lt]
  intro u v hr
  refine (edist_completeBipartiteGraph_le_two hr).trans_lt ?_
  exact_mod_cast hk

private lemma isKDiameterFailureState_completeBipartiteGraph_of_isEmpty_left
    (A B : Type*) [IsEmpty A] {k : ℕ} (hk : 0 < k) :
    IsKDiameterFailureState (completeBipartiteGraph A B) k := by
  rw [isKDiameterFailureState_iff_forall_edist_lt]
  intro u v hr
  obtain ⟨w⟩ := hr
  cases w with
  | nil =>
    rw [edist_self]
    exact Nat.cast_pos.mpr hk
  | @cons _ w₁ _ hadj _ =>
    cases u with
    | inl i => exact (IsEmpty.false i).elim
    | inr _ =>
      cases w₁ with
      | inl i => exact (IsEmpty.false i).elim
      | inr _ => simp at hadj

private lemma isKDiameterFailureState_completeBipartiteGraph_of_isEmpty_right
    (A B : Type*) [IsEmpty B] {k : ℕ} (hk : 0 < k) :
    IsKDiameterFailureState (completeBipartiteGraph A B) k := by
  rw [isKDiameterFailureState_iff_forall_edist_lt]
  intro u v hr
  obtain ⟨w⟩ := hr
  cases w with
  | nil =>
    rw [edist_self]
    exact Nat.cast_pos.mpr hk
  | @cons _ w₁ _ hadj _ =>
    cases u with
    | inl _ =>
      cases w₁ with
      | inl _ => simp at hadj
      | inr j => exact (IsEmpty.false j).elim
    | inr j => exact (IsEmpty.false j).elim

private lemma edist_completeBipartiteGraph_inl_eq_two {A B : Type*} {i₁ i₂ : A} (hne : i₁ ≠ i₂)
    (j : B) :
    (completeBipartiteGraph A B).edist (Sum.inl i₁) (Sum.inl i₂) = 2 := by
  rw [edist_eq_two_iff]
  refine ⟨Sum.inl_injective.ne hne, by simp, ⟨Sum.inr j, ?_⟩⟩
  rw [mem_commonNeighbors]
  simp

private lemma edist_completeBipartiteGraph_inr_eq_two {A B : Type*} {j₁ j₂ : B} (hne : j₁ ≠ j₂)
    (i : A) :
    (completeBipartiteGraph A B).edist (Sum.inr j₁) (Sum.inr j₂) = 2 := by
  rw [edist_eq_two_iff]
  refine ⟨Sum.inr_injective.ne hne, by simp, ⟨Sum.inl i, ?_⟩⟩
  rw [mem_commonNeighbors]
  simp

/-- The complete bipartite graph `completeBipartiteGraph (Fin a) (Fin b)` is in a $2$-diameter
failure state if and only if at least one part is empty or both parts have cardinality `1`. -/
theorem isKDiameterFailureState_completeBipartiteGraph_two_iff {a b : ℕ} :
    IsKDiameterFailureState (completeBipartiteGraph (Fin a) (Fin b)) 2 ↔
      a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) := by
  constructor
  · intro hfail
    by_contra hnot
    rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff] at hfail
    have hcases : (2 ≤ a ∧ 1 ≤ b) ∨ (1 ≤ a ∧ 2 ≤ b) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · let i₀ : Fin a := ⟨0, by omega⟩
      let i₁ : Fin a := ⟨1, by omega⟩
      let j₀ : Fin b := ⟨0, by omega⟩
      have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by norm_num)
      exact hfail ⟨Sum.inl i₀, Sum.inl i₁,
        isKNeighbor_iff.mpr (edist_completeBipartiteGraph_inl_eq_two hne j₀)⟩
    · let i₀ : Fin a := ⟨0, by omega⟩
      let j₀ : Fin b := ⟨0, by omega⟩
      let j₁ : Fin b := ⟨1, by omega⟩
      have hne : j₀ ≠ j₁ := Fin.ne_of_val_ne (by norm_num)
      exact hfail ⟨Sum.inr j₀, Sum.inr j₁,
        isKNeighbor_iff.mpr (edist_completeBipartiteGraph_inr_eq_two hne i₀)⟩
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · exact isKDiameterFailureState_completeBipartiteGraph_of_isEmpty_left (Fin 0) (Fin b)
        (by norm_num)
    · exact isKDiameterFailureState_completeBipartiteGraph_of_isEmpty_right (Fin a) (Fin 0)
        (by norm_num)
    · exact isKDiameterFailureState_of_card_le (by simp)

/-- For `k ≥ 2`, `completeBipartiteGraph (Fin a) (Fin b)` is in a $k$-diameter failure state if and
only if `2 < k`, `a = 0`, `b = 0`, or `a = 1 ∧ b = 1`. -/
theorem isKDiameterFailureState_completeBipartiteGraph_iff {a b k : ℕ} (hk : 2 ≤ k) :
    IsKDiameterFailureState (completeBipartiteGraph (Fin a) (Fin b)) k ↔
      2 < k ∨ a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1) := by
  rcases lt_or_eq_of_le hk with hk2 | rfl
  · exact ⟨fun _ ↦ Or.inl hk2,
      fun _ ↦ isKDiameterFailureState_completeBipartiteGraph_of_two_lt (Fin a) (Fin b) hk2⟩
  · rw [isKDiameterFailureState_completeBipartiteGraph_two_iff]
    simp

end CompleteBipartiteFailureState

/-! ### 3. Vertex $k$-diameter component connectivity of complete bipartite graphs -/

section CompleteBipartiteVertexConnectivity

private lemma cvConnectivity_completeBipartiteGraph_two_le_min (a b : ℕ) :
    cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 ≤ min a b := by
  refine le_min ?_ ?_
  · let leftAll : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hcardL : leftAll.card = a := by simp [leftAll]
    refine (cvConnectivity_le_card_of_induce_failureState
      (G := completeBipartiteGraph (Fin a) (Fin b)) leftAll ?_).trans_eq hcardL
    rw [Iso.isKDiameterFailureState_iff (completeBipartiteGraphInduceComplIso leftAll),
      isKDiameterFailureState_completeBipartiteGraph_two_iff]
    left
    simp [leftAll]
  · let rightAll : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hcardR : rightAll.card = b := by simp [rightAll]
    refine (cvConnectivity_le_card_of_induce_failureState
      (G := completeBipartiteGraph (Fin a) (Fin b)) rightAll ?_).trans_eq hcardR
    rw [Iso.isKDiameterFailureState_iff (completeBipartiteGraphInduceComplIso rightAll),
      isKDiameterFailureState_completeBipartiteGraph_two_iff]
    right; left
    simp [rightAll]

/-- For all `a b : ℕ` and `k ≥ 2`, the $k$-diameter component vertex connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` equals `0` if `a = 1 ∧ b = 1` or `2 < k`, and equals
`min a b` when `k = 2` and `¬ (a = 1 ∧ b = 1)`. -/
theorem cvConnectivity_completeBipartiteGraph (a b : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) k =
      if a = 1 ∧ b = 1 then 0 else if 2 < k then 0 else min a b := by
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simp only [and_self, ↓reduceIte, cvConnectivity_eq_zero_iff]
    exact (isKDiameterFailureState_completeBipartiteGraph_iff hk).mpr
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · simp only [h11, ↓reduceIte]
    rcases lt_or_eq_of_le hk with hk2 | rfl
    · simp only [hk2, ↓reduceIte, cvConnectivity_eq_zero_iff]
      exact isKDiameterFailureState_completeBipartiteGraph_of_two_lt (Fin a) (Fin b) hk2
    · simp only [lt_self_iff_false, ↓reduceIte]
      apply le_antisymm (cvConnectivity_completeBipartiteGraph_two_le_min a b)
      obtain ⟨V', hcard, hdisc⟩ :=
        exists_isKDiameterVertexDisconnecting_card_eq_cvConnectivity
          (completeBipartiteGraph (Fin a) (Fin b)) 2
      rw [← hcard]
      rw [isKDiameterVertexDisconnecting_iff_failureState,
        Iso.isKDiameterFailureState_iff (completeBipartiteGraphInduceComplIso V'),
        isKDiameterFailureState_completeBipartiteGraph_two_iff] at hdisc
      obtain ⟨hxle, hyle, hsum, hrL, hrR⟩ := card_deleted_parts_completeBipartiteGraph V'
      rw [hrL, hrR] at hdisc
      omega

/-- For `k ≥ 2`, the $k$-diameter component vertex connectivity parameter of $K_{1,1}$ is `0`. -/
theorem cvConnectivity_completeBipartiteGraph_one_one {k : ℕ} (hk : 2 ≤ k) :
    cvConnectivity (completeBipartiteGraph (Fin 1) (Fin 1)) k = 0 := by
  simpa using cvConnectivity_completeBipartiteGraph 1 1 hk

/-- For `k > 2` and any `a b : ℕ`, the $k$-diameter component vertex connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` is `0`. -/
theorem cvConnectivity_completeBipartiteGraph_of_two_lt (a b : ℕ) {k : ℕ} (hk : 2 < k) :
    cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) k = 0 := by
  rw [cvConnectivity_completeBipartiteGraph a b hk.le]
  split_ifs <;> rfl

/-- When `2 ≤ max a b`, the $2$-diameter component vertex connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` equals `min a b`. -/
theorem cvConnectivity_completeBipartiteGraph_two_of_two_le_max {a b : ℕ} (hab : 2 ≤ max a b) :
    cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 = min a b := by
  have hne : ¬ (a = 1 ∧ b = 1) := by omega
  rw [cvConnectivity_completeBipartiteGraph a b (le_refl 2)]
  simp [hne]

end CompleteBipartiteVertexConnectivity

/-! ### 4. Edge $2$-diameter component connectivity of complete bipartite graphs -/

section CompleteBipartiteEdgeConnectivity

private def completeBipartiteEdgeEmb (a b : ℕ) : Fin a × Fin b ↪ Sym2 (Fin a ⊕ Fin b) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' p₁ p₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1

private lemma isKDiameterFailureState_two_of_adj_unique {V : Type*} {H : SimpleGraph V}
    (h : ∀ u v w : V, H.Adj u v → H.Adj u w → v = w) :
    IsKDiameterFailureState H 2 := by
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff]
  rintro ⟨v, w, hvw⟩
  have hvw2 : H.edist v w = 2 := by simpa [isKNeighbor_iff] using hvw
  rw [edist_eq_two_iff] at hvw2
  obtain ⟨hne, -, ⟨u, hu⟩⟩ := hvw2
  rw [H.mem_commonNeighbors] at hu
  exact hne (h u v w hu.1.symm hu.2.symm)

private lemma adj_unique_of_le_completeBipartiteGraph_failureState_two {A B : Type*}
    {H : SimpleGraph (A ⊕ B)} (hH : H ≤ completeBipartiteGraph A B)
    (hfail : IsKDiameterFailureState H 2) :
    ∀ u v w : A ⊕ B, H.Adj u v → H.Adj u w → v = w := by
  intro u v w huv huw
  by_contra hne
  have hnadj : ¬ H.Adj v w := by
    intro hvw
    have h1 := hH huv
    have h2 := hH huw
    have h3 := hH hvw
    cases u <;> cases v <;> cases w <;> simp at h1 h2 h3
  have hed : H.edist v w = 2 :=
    edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨u, H.mem_commonNeighbors.mpr ⟨huv.symm, huw.symm⟩⟩⟩
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff] at hfail
  exact hfail ⟨v, w, isKNeighbor_iff.mpr (by simpa using hed)⟩

private lemma ceConnectivity_completeBipartiteGraph_two_le (a b : ℕ) :
    ceConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 ≤ a * b - min a b := by
  let U : Finset (Fin a × Fin b) := Finset.univ.filter fun p ↦ p.1.1 ≠ p.2.1
  let M : Finset (Fin a × Fin b) := Finset.univ.filter fun p ↦ ¬ p.1.1 ≠ p.2.1
  have hsum : U.card + M.card = a * b := by
    simpa [U, M] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin a × Fin b))) (fun p : Fin a × Fin b ↦ p.1.1 ≠ p.2.1)
  let diagEmb : Fin (min a b) ↪ Fin a × Fin b :=
    ⟨fun k ↦ (⟨k.1, k.2.trans_le (Nat.min_le_left a b)⟩,
              ⟨k.1, k.2.trans_le (Nat.min_le_right a b)⟩),
     fun k₁ k₂ hk ↦ Fin.ext (congrArg (fun p : Fin a × Fin b ↦ p.1.1) hk)⟩
  have hM_eq : M = Finset.univ.map diagEmb := by
    ext ⟨i, j⟩
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff, Finset.mem_map]
    refine ⟨fun hij ↦ ⟨⟨i.1, lt_min i.2 (hij ▸ j.2)⟩, ?_⟩, ?_⟩
    · exact Prod.ext (Fin.ext rfl) (Fin.ext hij)
    · rintro ⟨k, hk⟩
      have hk1 : k.1 = i.1 := congrArg (fun p : Fin a × Fin b ↦ p.1.1) hk
      have hk2 : k.1 = j.1 := congrArg (fun p : Fin a × Fin b ↦ p.2.1) hk
      exact hk1.symm.trans hk2
  have hM_card : M.card = min a b := by simp [hM_eq]
  let E' : Finset (Sym2 (Fin a ⊕ Fin b)) := U.map (completeBipartiteEdgeEmb a b)
  have hE'_card : E'.card = a * b - min a b := by
    rw [Finset.card_map]
    omega
  rw [← hE'_card]
  apply ceConnectivity_le_card_of_deleteEdges_failureState
    (G := completeBipartiteGraph (Fin a) (Fin b))
  apply isKDiameterFailureState_two_of_adj_unique
  have hval_eq : ∀ (i : Fin a) (j : Fin b),
      ((completeBipartiteGraph (Fin a) (Fin b)).deleteEdges (E' : Set _)).Adj
        (Sum.inl i) (Sum.inr j) → i.1 = j.1 := by
    intro i j hadj
    rw [deleteEdges_adj] at hadj
    by_contra hne
    apply hadj.2
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
  intro u v w huv huw
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      have h1 := deleteEdges_le _ huv
      simp at h1
    | inr j₁ =>
      cases w with
      | inl i' =>
        have h2 := deleteEdges_le _ huw
        simp at h2
      | inr j₂ =>
        exact congrArg Sum.inr (Fin.ext ((hval_eq i j₁ huv).symm.trans (hval_eq i j₂ huw)))
  | inr j =>
    cases v with
    | inl i₁ =>
      cases w with
      | inl i₂ =>
        exact congrArg Sum.inl
          (Fin.ext ((hval_eq i₁ j huv.symm).trans (hval_eq i₂ j huw.symm).symm))
      | inr j' =>
        have h2 := deleteEdges_le _ huw
        simp at h2
    | inr j' =>
      have h1 := deleteEdges_le _ huv
      simp at h1

private lemma le_ceConnectivity_completeBipartiteGraph_two (a b : ℕ) :
    a * b - min a b ≤ ceConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 := by
  obtain ⟨E', hcard, hdisc⟩ :=
    exists_isKDiameterEdgeDisconnecting_card_eq_ceConnectivity
      (completeBipartiteGraph (Fin a) (Fin b)) (by norm_num : 0 < 2)
  rw [← hcard]
  rw [isKDiameterEdgeDisconnecting_iff_failureState] at hdisc
  obtain ⟨hsub, hfail⟩ := hdisc
  have huniq := adj_unique_of_le_completeBipartiteGraph_failureState_two
    ((completeBipartiteGraph (Fin a) (Fin b)).deleteEdges_le (E' : Set _)) hfail
  let D : Finset (Fin a × Fin b) := Finset.univ.filter fun p ↦ s(Sum.inl p.1, Sum.inr p.2) ∈ E'
  let R : Finset (Fin a × Fin b) := Finset.univ.filter fun p ↦ s(Sum.inl p.1, Sum.inr p.2) ∉ E'
  have hsum : D.card + R.card = a * b := by
    simpa [D, R] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin a × Fin b)))
        (fun p : Fin a × Fin b ↦ s(Sum.inl p.1, Sum.inr p.2) ∈ E')
  have hE'_eq : E' = D.map (completeBipartiteEdgeEmb a b) := by
    ext e
    simp only [D, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      completeBipartiteEdgeEmb]
    refine ⟨fun he ↦ ?_, ?_⟩
    · have hedge : e ∈ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet := hsub he
      refine Sym2.ind (fun u v he_mem hedge_uv ↦ ?_) e he hedge
      rw [mem_edgeSet] at hedge_uv
      cases u with
      | inl i =>
        cases v with
        | inl i' => simp at hedge_uv
        | inr j => exact ⟨(i, j), he_mem, rfl⟩
      | inr j =>
        cases v with
        | inl i =>
          rw [Sym2.eq_swap] at he_mem ⊢
          exact ⟨(i, j), he_mem, rfl⟩
        | inr j' => simp at hedge_uv
    · rintro ⟨p, hp, rfl⟩
      exact hp
  have hD_card : D.card = E'.card := by rw [hE'_eq, Finset.card_map]
  have hadj_of_mem_R : ∀ p ∈ R,
      ((completeBipartiteGraph (Fin a) (Fin b)).deleteEdges (E' : Set _)).Adj
        (Sum.inl p.1) (Sum.inr p.2) := by
    intro p hp
    rw [deleteEdges_adj]
    exact ⟨by simp, Finset.mem_coe.not.mpr (Finset.mem_filter.mp hp).2⟩
  have hR_le_a : R.card ≤ a := by
    have hinj : Set.InjOn Prod.fst (R : Set (Fin a × Fin b)) := by
      intro p₁ hp₁ p₂ hp₂ hf
      have h1 := hadj_of_mem_R p₁ hp₁
      have h2 := hadj_of_mem_R p₂ hp₂
      rw [hf] at h1
      have hinr := huniq (Sum.inl p₂.1) (Sum.inr p₁.2) (Sum.inr p₂.2) h1 h2
      exact Prod.ext hf (Sum.inr.inj hinr)
    simpa using Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj
  have hR_le_b : R.card ≤ b := by
    have hinj : Set.InjOn Prod.snd (R : Set (Fin a × Fin b)) := by
      intro p₁ hp₁ p₂ hp₂ hf
      have h1 := (hadj_of_mem_R p₁ hp₁).symm
      have h2 := (hadj_of_mem_R p₂ hp₂).symm
      rw [hf] at h1
      have hinl := huniq (Sum.inr p₂.2) (Sum.inl p₁.1) (Sum.inl p₂.1) h1 h2
      exact Prod.ext (Sum.inl.inj hinl) hf
    simpa using Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj
  omega

private lemma min_mul_max_sub_one_eq_mul_sub_min (a b : ℕ) :
    min a b * (max a b - 1) = a * b - min a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.min_eq_left hab, Nat.max_eq_right hab, Nat.mul_sub_left_distrib, mul_one]
  · rw [Nat.min_eq_right hba, Nat.max_eq_left hba, Nat.mul_sub_left_distrib, mul_one, mul_comm]

/-- For all `a b : ℕ`, the $2$-diameter component edge connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` equals `a * b - min a b`. -/
theorem ceConnectivity_completeBipartiteGraph_two_eq_mul_sub_min (a b : ℕ) :
    ceConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 = a * b - min a b :=
  le_antisymm (ceConnectivity_completeBipartiteGraph_two_le a b)
    (le_ceConnectivity_completeBipartiteGraph_two a b)

/-- For all `a b : ℕ`, the $2$-diameter component edge connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` equals `min a b * (max a b - 1)`. -/
theorem ceConnectivity_completeBipartiteGraph_two (a b : ℕ) :
    ceConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 = min a b * (max a b - 1) := by
  rw [ceConnectivity_completeBipartiteGraph_two_eq_mul_sub_min,
    min_mul_max_sub_one_eq_mul_sub_min]

/-- When `a ≤ b`, the $2$-diameter component edge connectivity parameter of
`completeBipartiteGraph (Fin a) (Fin b)` equals `a * (b - 1)`. -/
theorem ceConnectivity_completeBipartiteGraph_two_of_le {a b : ℕ} (hab : a ≤ b) :
    ceConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 = a * (b - 1) := by
  rw [ceConnectivity_completeBipartiteGraph_two, Nat.min_eq_left hab, Nat.max_eq_right hab]

end CompleteBipartiteEdgeConnectivity

/-! ### 5. Optimal $p$-sets and mixed $k$-diameter component connectivity of $K_{a,b}$ -/

section CompleteBipartiteMixedConnectivity

private lemma sub_mul_sub_one_le_min_mul_max_sub_one {a b x y p : ℕ} (hab : a ≤ b)
    (hx : x ≤ a) (hy : y ≤ b) (hxy : x + y = p) :
    (a - p) * (b - 1) ≤ min (a - x) (b - y) * (max (a - x) (b - y) - 1) := by
  by_cases hpa : a ≤ p
  · rw [Nat.sub_eq_zero_of_le hpa, zero_mul]
    exact Nat.zero_le _
  · push Not at hpa
    by_cases hy0 : y = 0
    · subst hy0
      have hxp : x = p := by omega
      subst hxp
      have hle : a - x ≤ b := by omega
      rw [Nat.sub_zero, Nat.min_eq_left hle, Nat.max_eq_right hle]
    · have hy1 : 1 ≤ y := by omega
      have hb1 : 1 ≤ b := by omega
      have hp_le_a : p ≤ a := hpa.le
      rcases le_total (a - x) (b - y) with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
        have hby1 : 1 ≤ b - y := by omega
        zify [hp_le_a, hb1, hx, hy, hby1] at hle hxy hab hy1 ⊢
        nlinarith
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]
        have hax1 : 1 ≤ a - x := by omega
        zify [hp_le_a, hb1, hx, hy, hax1] at hle hxy hab hy1 ⊢
        nlinarith

private lemma sub_mul_sub_one_le_cmConnectivity_completeBipartiteGraph_two {a b p : ℕ}
    (hab : a ≤ b) :
    (a - p) * (b - 1) ≤ cmConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 p := by
  by_cases hp : p ≤ a + b
  · have hp_card : p ≤ Fintype.card (Fin a ⊕ Fin b) := by simpa using hp
    obtain ⟨V', hV'card, hopt⟩ :=
      exists_isOptimalPSet (completeBipartiteGraph (Fin a) (Fin b)) 2 hp_card
    rw [hopt, Iso.ceConnectivity_eq (completeBipartiteGraphInduceComplIso V') 2,
      ceConnectivity_completeBipartiteGraph_two]
    obtain ⟨hx, hy, hsum, hrL, hrR⟩ := card_deleted_parts_completeBipartiteGraph V'
    rw [hrL, hrR]
    exact sub_mul_sub_one_le_min_mul_max_sub_one hab hx hy (hsum.trans hV'card)
  · have ha_le_p : a ≤ p := by omega
    rw [Nat.sub_eq_zero_of_le ha_le_p, zero_mul]
    exact Nat.zero_le _

/-- When `a ≤ b`, any subset `V'` of cardinality `p` contained entirely in the left part of
`completeBipartiteGraph (Fin a) (Fin b)` is an optimal $p$-set at $k = 2$. -/
theorem isOptimalPSet_completeBipartiteGraph_two_of_subset_inl {a b p : ℕ}
    {V' : Finset (Fin a ⊕ Fin b)} (hab : a ≤ b) (hcard : V'.card = p)
    (hsub : ∀ v ∈ V', v.isLeft) :
    IsOptimalPSet (completeBipartiteGraph (Fin a) (Fin b)) 2 p V' := by
  rw [isOptimalPSet_iff]
  refine ⟨hcard, le_antisymm
    (cmConnectivity_le_ceConnectivity_induce_of_card_eq
      (G := completeBipartiteGraph (Fin a) (Fin b)) hcard) ?_⟩
  have hdR : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V') = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj
    have hL := hsub (Sum.inr j) hj
    simp at hL
  obtain ⟨hx, -, hsum, hrL, hrR⟩ := card_deleted_parts_completeBipartiteGraph V'
  have hy0 : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V').card = 0 := by simp [hdR]
  have hx_eq : (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∈ V').card = p := by omega
  have hrL_eq : (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V').card = a - p := by omega
  have hrR_eq : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V').card = b := by omega
  rw [Iso.ceConnectivity_eq (completeBipartiteGraphInduceComplIso V') 2, hrL_eq, hrR_eq,
    ceConnectivity_completeBipartiteGraph_two_of_le (Nat.sub_le a p |>.trans hab)]
  exact sub_mul_sub_one_le_cmConnectivity_completeBipartiteGraph_two hab

/-- When `a ≤ b` and `p ≤ a`, the initial segment of `p` vertices in the left part `Fin a` of
`completeBipartiteGraph (Fin a) (Fin b)` is an optimal $p$-set at $k = 2$. -/
theorem isOptimalPSet_completeBipartiteGraph_two_left {a b p : ℕ} (hab : a ≤ b) (hp : p ≤ a) :
    IsOptimalPSet (completeBipartiteGraph (Fin a) (Fin b)) 2 p
      ((Finset.univ.filter fun i : Fin a ↦ i.val < p).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  let initSeg : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ i.val < p
  let segEmb : Fin p ↪ Fin a := ⟨fun k ↦ ⟨k.1, k.2.trans_le hp⟩,
    fun k₁ k₂ hk ↦ Fin.ext (Fin.mk.inj hk)⟩
  have hseg_eq : initSeg = Finset.univ.map segEmb := by
    ext i
    simp only [initSeg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, segEmb]
    refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
    rintro ⟨k, rfl⟩
    exact k.2
  have hcard : (initSeg.map ⟨(Sum.inl : Fin a → Fin a ⊕ Fin b), Sum.inl_injective⟩).card = p := by
    simp [hseg_eq]
  refine isOptimalPSet_completeBipartiteGraph_two_of_subset_inl hab hcard ?_
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
  simp

/-- For `a ≤ b` and `p ≤ a`, the mixed $2$-diameter component connectivity function of
`completeBipartiteGraph (Fin a) (Fin b)` equals `(a - p) * (b - 1)`. -/
theorem cmConnectivity_completeBipartiteGraph_two {a b p : ℕ} (hab : a ≤ b) (hp : p ≤ a) :
    cmConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 p = (a - p) * (b - 1) := by
  let V' : Finset (Fin a ⊕ Fin b) :=
    (Finset.univ.filter fun i : Fin a ↦ i.val < p).map ⟨Sum.inl, Sum.inl_injective⟩
  have hopt := isOptimalPSet_completeBipartiteGraph_two_left (b := b) hab hp
  rw [isOptimalPSet_iff] at hopt
  obtain ⟨hcard, hcm⟩ := hopt
  have hV'card : V'.card = p := hcard
  rw [hcm]
  have hdR : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V') = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨i, -, hEq⟩ := Finset.mem_map.mp hj
    cases hEq
  obtain ⟨-, -, hsum, hrL, hrR⟩ := card_deleted_parts_completeBipartiteGraph V'
  have hy0 : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∈ V').card = 0 := by simp [hdR]
  have hrL_eq : (Finset.univ.filter fun i : Fin a ↦ Sum.inl i ∉ V').card = a - p := by omega
  have hrR_eq : (Finset.univ.filter fun j : Fin b ↦ Sum.inr j ∉ V').card = b := by omega
  rw [Iso.ceConnectivity_eq (completeBipartiteGraphInduceComplIso V') 2, hrL_eq, hrR_eq,
    ceConnectivity_completeBipartiteGraph_two_of_le (Nat.sub_le a p |>.trans hab)]

/-- For all `p : ℕ` and `k ≥ 2`, the mixed $k$-diameter component connectivity function of
$K_{1,1}$ is `0`. -/
theorem cmConnectivity_completeBipartiteGraph_one_one (p : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    cmConnectivity (completeBipartiteGraph (Fin 1) (Fin 1)) k p = 0 := by
  by_cases hp : p ≤ 2
  · have hp_card : p ≤ (Finset.univ : Finset (Fin 1 ⊕ Fin 1)).card := by simpa using hp
    obtain ⟨V', -, hcard⟩ := Finset.exists_subset_card_eq hp_card
    refine cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting ⟨V', hcard, ?_⟩
    rw [isKDiameterVertexDisconnecting_iff_failureState]
    refine isKDiameterFailureState_of_card_le ?_
    calc
      Fintype.card {x : Fin 1 ⊕ Fin 1 | x ∉ V'} ≤ Fintype.card (Fin 1 ⊕ Fin 1) :=
        Fintype.card_subtype_le _
      _ = 2 := by simp
      _ ≤ k := hk
  · have hemp :
        {q : ℕ | ∃ V' : Finset (Fin 1 ⊕ Fin 1), V'.card = p ∧
          ceConnectivity ((completeBipartiteGraph (Fin 1) (Fin 1)).induce {x | x ∉ V'}) k = q} =
          ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V' hcard _
      have hle : V'.card ≤ 2 := by simpa using Finset.card_le_univ V'
      omega
    rw [cmConnectivity_def, hemp, Nat.sInf_empty]

/-- For all `a b p : ℕ` and `k > 2`, the mixed $k$-diameter component connectivity function of
`completeBipartiteGraph (Fin a) (Fin b)` is `0`. -/
theorem cmConnectivity_completeBipartiteGraph_of_two_lt (a b p : ℕ) {k : ℕ} (hk : 2 < k) :
    cmConnectivity (completeBipartiteGraph (Fin a) (Fin b)) k p = 0 := by
  by_cases hp : p ≤ a + b
  · have hp_card : p ≤ (Finset.univ : Finset (Fin a ⊕ Fin b)).card := by simpa using hp
    obtain ⟨V', -, hcard⟩ := Finset.exists_subset_card_eq hp_card
    refine cmConnectivity_eq_zero_of_exists_isKDiameterVertexDisconnecting ⟨V', hcard, ?_⟩
    rw [isKDiameterVertexDisconnecting_iff_failureState,
      Iso.isKDiameterFailureState_iff (completeBipartiteGraphInduceComplIso V')]
    exact isKDiameterFailureState_completeBipartiteGraph_of_two_lt _ _ hk
  · have hemp :
        {q : ℕ | ∃ V' : Finset (Fin a ⊕ Fin b), V'.card = p ∧
          ceConnectivity ((completeBipartiteGraph (Fin a) (Fin b)).induce {x | x ∉ V'}) k = q} =
          ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V' hcard _
      have hle : V'.card ≤ a + b := by simpa using Finset.card_le_univ V'
      omega
    rw [cmConnectivity_def, hemp, Nat.sInf_empty]

/-- For `a ≤ b`, `k ≥ 2`, and `p ≤ (completeBipartiteGraph (Fin a) (Fin b)).cvConnectivity k`,
the mixed $k$-diameter component connectivity function of `completeBipartiteGraph (Fin a) (Fin b)`
equals `0` when `a = 1 ∧ b = 1` or `2 < k`, and equals `(a - p) * (b - 1)` when `k = 2` and
`¬ (a = 1 ∧ b = 1)`. -/
theorem cmConnectivity_completeBipartiteGraph {a b k p : ℕ} (hab : a ≤ b) (hk : 2 ≤ k)
    (hp : p ≤ cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) k) :
    cmConnectivity (completeBipartiteGraph (Fin a) (Fin b)) k p =
      if a = 1 ∧ b = 1 then 0 else if 2 < k then 0 else (a - p) * (b - 1) := by
  by_cases h11 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h11
    simpa using cmConnectivity_completeBipartiteGraph_one_one p hk
  · simp only [h11, ↓reduceIte]
    rcases lt_or_eq_of_le hk with hk2 | rfl
    · simp only [hk2, ↓reduceIte]
      exact cmConnectivity_completeBipartiteGraph_of_two_lt a b p hk2
    · simp only [lt_self_iff_false, ↓reduceIte]
      have hcv : cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2 = a := by
        rw [cvConnectivity_completeBipartiteGraph a b (le_refl 2)]
        simp [h11, Nat.min_eq_left hab]
      have hpa : p ≤ a := hcv ▸ hp
      rcases lt_or_eq_of_le hpa with hplt | hpeq
      · exact cmConnectivity_completeBipartiteGraph_two hab hplt.le
      · subst p
        rw [Nat.sub_self, zero_mul]
        have h0 := cmConnectivity_cvConnectivity (completeBipartiteGraph (Fin a) (Fin b)) 2
        rwa [hcv] at h0

/-- Concrete non-degenerate evaluation on $K_{3,5}$ at $k = 2$ and $p = 1$: $K_{3,5}$ is
operational at $k = 2$, $CV_2(K_{3,5}) = 3$, $CE_2(K_{3,5}) = 12$, $CM_2(K_{3,5}, 1) = 8$, and
`(1, 8)` is a $2$-diameter component connectivity pair of $K_{3,5}$. -/
theorem cmConnectivity_completeBipartiteGraph_three_five_two_one :
    IsKDiameterOperational (completeBipartiteGraph (Fin 3) (Fin 5)) 2 ∧
      cvConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 = 3 ∧
      ceConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 = 12 ∧
      cmConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 1 = 8 ∧
      IsKDiameterConnectivityPair (completeBipartiteGraph (Fin 3) (Fin 5)) 2 (1, 8) := by
  have hop : IsKDiameterOperational (completeBipartiteGraph (Fin 3) (Fin 5)) 2 := by
    by_contra hnop
    have hfail : IsKDiameterFailureState (completeBipartiteGraph (Fin 3) (Fin 5)) 2 :=
      isKDiameterFailureState_iff_not_operational.mpr hnop
    rw [isKDiameterFailureState_completeBipartiteGraph_two_iff] at hfail
    revert hfail
    decide
  have hcv : cvConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 = 3 := by
    rw [cvConnectivity_completeBipartiteGraph_two_of_two_le_max (by decide)]
    decide
  have hce : ceConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 = 12 := by
    rw [ceConnectivity_completeBipartiteGraph_two_of_le (by decide)]
  have hcm : cmConnectivity (completeBipartiteGraph (Fin 3) (Fin 5)) 2 1 = 8 := by
    rw [cmConnectivity_completeBipartiteGraph (by decide : 3 ≤ 5) (le_refl 2) (by omega)]
    decide
  exact ⟨hop, hcv, hce, hcm, isKDiameterConnectivityPair_iff.mpr ⟨by omega, hcm⟩⟩

end CompleteBipartiteMixedConnectivity

end Papers.arxiv_2111_04262
