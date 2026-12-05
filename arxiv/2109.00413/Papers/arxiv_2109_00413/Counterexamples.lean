module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gemma Rosell-Tarragó, Albert Díaz-Guilera,
   "Quasi-symmetries in complex networks: a dynamical model approach", arXiv:2109.00413 (v1),
   https://arxiv.org/abs/2109.00413, DOI: https://doi.org/10.1093/comnet/cnab025. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00413.KuramotoPhases

import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Appendix C, Unconditional Eq. (13), and Inverse Positivity Sharpness

Formalizes concrete finite-graph counterexamples establishing the exact scope and errata of
Rosell-Tarragó & Díaz-Guilera (arXiv:2109.00413v1) under standard Lean axioms:

1. **6-vertex non-regular counterexample (`ce6Graph`)**:
   - Connected graph on `Fin 6` with edges `{0,1}, {0,2}, {0,4}, {0,5}, {1,2}, {1,3}`,
     degree sequence `[4, 3, 2, 1, 1, 1]`, and `avgDegree ce6Graph = 2`.
   - Exact steady state `reducedPhase ce6Graph 1 0 = ![0, 0, 0, 1, 1, 1]` and exact grounded
     Laplacian inverse row sums `[5/3, 4/3, 8/3, 1, 1]` for vertices `1, 2, 3, 4, 5`.
   - Refutes Appendix C Eq. (19) (`ap:biconditional`) at vertex `3` (`1 ≠ 8 / 3`), and refutes
     the Appendix C claim that equal degree and equal steady-state phase imply equal inverse
     row sums or the same `Aut(G)`-orbit (`ce6Graph.degree 3 = ce6Graph.degree 4 = 1`,
     `reducedPhase ce6Graph 1 0 3 = reducedPhase ce6Graph 1 0 4 = 1`, yet row sums are
     `8 / 3 ≠ 1` and `¬ SameOrbit ce6Graph 3 4`).

2. **12-vertex 3-regular Frucht graph counterexample (`fruchtGraph`)**:
   - Connected 3-regular graph with `reducedPhase fruchtGraph α r v = 0` everywhere, yet trivial
     automorphism group (`∀ σ : fruchtGraph ≃g fruchtGraph, σ = .refl`) proved via walk-count
     invariants `(A^3_{ii}, A^4_{ii}, A^5_{ii})` and their neighbor sums.
   - Hence all distinct vertices `u ≠ v` share degree `3` and phase `0` without sharing an orbit.

3. **3-vertex path graph counterexamples (`p3Graph`)**:
   - With `r = 0` and reflection `p3Swap` (`p3Swap 0 = 2 ≠ 0`), passing directly from Eq. (12)
     to Eq. (13) fails for ungrounded steady states (`θ = ![1, 2 / 3, 1]`), and the matrix
     submatrix reductions `L_tilde * P_tilde = (L * P)_tilde` and
     `L_tilde * P_tilde = P_tilde * L_tilde` fail (`p3Graph_eq13_false_of_not_fix`,
     `p3Graph_eq13_submatrix_false_of_not_fix`).
   - With `r = 1`, `(reducedLaplacian p3Graph 1)⁻¹ = 1`, so its off-diagonal entry at `(0, 2)` is
     `0`, showing sharpness of `inv_reducedLaplacian_nonneg`.

## Main declarations

- `Papers.arxiv_2109_00413.ce6Graph`, `ce6Graph_connected`, `ce6Graph_reducedPhase_eq`,
  `ce6Graph_inv_reducedLaplacian_mulVec_one`, `ce6Graph_eq19_false`,
  `ce6Graph_equal_deg_phase_not_rowSum_not_sameOrbit`
- `Papers.arxiv_2109_00413.fruchtGraph`, `fruchtGraph_connected`, `fruchtGraph_regular_three`,
  `fruchtGraph_reducedPhase_zero`, `fruchtGraph_aut_trivial`, `fruchtGraph_not_sameOrbit`,
  `fruchtGraph_regular_equal_deg_phase_not_sameOrbit`
- `Papers.arxiv_2109_00413.p3Graph`, `p3Swap`, `p3Graph_connected`, `p3Graph_reducedPhase_eq`,
  `p3Graph_eq13_false_of_not_fix`, `p3Graph_eq13_submatrix_false_of_not_fix`,
  `p3Graph_inv_reducedLaplacian_offdiag_zero`
-/

public section

namespace Papers.arxiv_2109_00413

open Finset Matrix

section CE6

/-- Boolean adjacency predicate for `ce6Graph`. -/
def ce6Adj (i j : Fin 6) : Bool :=
  let a := min i.1 j.1
  let b := max i.1 j.1
  (a == 0 && (b == 1 || b == 2 || b == 4 || b == 5)) ||
    (a == 1 && (b == 2 || b == 3))

theorem ce6Adj_def (i j : Fin 6) :
    ce6Adj i j =
      ((min i.1 j.1 == 0 &&
          (max i.1 j.1 == 1 || max i.1 j.1 == 2 || max i.1 j.1 == 4 || max i.1 j.1 == 5)) ||
        (min i.1 j.1 == 1 && (max i.1 j.1 == 2 || max i.1 j.1 == 3))) := by
  rfl

private lemma ce6Adj_symm (i j : Fin 6) : ce6Adj i j = ce6Adj j i := by
  simp only [ce6Adj, min_comm, max_comm]

private lemma ce6Adj_irrefl (i : Fin 6) : ce6Adj i i = false := by
  revert i
  decide

/-- The 6-vertex connected graph with edges `{0,1}, {0,2}, {0,4}, {0,5}, {1,2}, {1,3}`
refuting Appendix C Eq. (19) and the equal-degree equal-phase orbit claim. -/
def ce6Graph : SimpleGraph (Fin 6) where
  Adj i j := ce6Adj i j = true
  symm := ⟨fun _ _ h ↦ by rwa [ce6Adj_symm]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true (ce6Adj_irrefl i ▸ h)⟩

instance instDecidableRelCe6GraphAdj : DecidableRel ce6Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (ce6Adj i j = true))

theorem ce6Graph_adj_iff (i j : Fin 6) :
    ce6Graph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(0, 4) ∨
        s(i, j) = s(0, 5) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(1, 3) := by
  revert i j
  decide

theorem ce6Graph_connected : ce6Graph.Connected := by
  have h0 : ∀ v : Fin 6, ce6Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (show ce6Graph.Adj 0 1 by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

theorem ce6Graph_degree (i : Fin 6) :
    ce6Graph.degree i = ![4, 3, 2, 1, 1, 1] i := by
  revert i
  decide

theorem ce6Graph_avgDegree : avgDegree ce6Graph = 2 := by
  rw [avgDegree_def, Fin.sum_univ_six]
  simp only [ce6Graph_degree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fintype.card_fin]
  norm_num

private lemma ce6Graph_neighbor_0 : ce6Graph.neighborFinset 0 = {1, 2, 4, 5} := by decide
private lemma ce6Graph_neighbor_1 : ce6Graph.neighborFinset 1 = {0, 2, 3} := by decide
private lemma ce6Graph_neighbor_2 : ce6Graph.neighborFinset 2 = {0, 1} := by decide
private lemma ce6Graph_neighbor_3 : ce6Graph.neighborFinset 3 = {1} := by decide
private lemma ce6Graph_neighbor_4 : ce6Graph.neighborFinset 4 = {0} := by decide
private lemma ce6Graph_neighbor_5 : ce6Graph.neighborFinset 5 = {0} := by decide

theorem ce6Graph_reducedPhase_eq :
    reducedPhase ce6Graph 1 0 = ![0, 0, 0, 1, 1, 1] := by
  let φ : Fin 6 → ℝ := ![0, 0, 0, 1, 1, 1]
  have hL : ce6Graph.lapMatrix ℝ *ᵥ φ =
      fun i : Fin 6 ↦ 1 * (avgDegree ce6Graph - (ce6Graph.degree i : ℝ)) := by
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply, ce6Graph_avgDegree, one_mul]
    fin_cases i <;> dsimp
    · rw [ce6Graph_neighbor_0, ce6Graph_degree 0]; simp [φ]; norm_num
    · rw [ce6Graph_neighbor_1, ce6Graph_degree 1]; simp [φ]; norm_num
    · rw [ce6Graph_neighbor_2, ce6Graph_degree 2]; simp [φ]
    · rw [ce6Graph_neighbor_3, ce6Graph_degree 3]; simp [φ]; norm_num
    · rw [ce6Graph_neighbor_4, ce6Graph_degree 4]; simp [φ]; norm_num
    · rw [ce6Graph_neighbor_5, ce6Graph_degree 5]; simp [φ]; norm_num
  ext v
  have hsub := steadyState_sub_ref_eq_reducedPhase ce6Graph_connected hL 0 v
  have h0 : φ 0 = 0 := by simp [φ]
  rw [h0, sub_zero] at hsub
  exact hsub.symm

private lemma ce6_sum_subtype (g : {v : Fin 6 // v ≠ 0} → ℝ) :
    (∑ k : {v : Fin 6 // v ≠ 0}, g k) =
      g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ +
        g ⟨4, by decide⟩ + g ⟨5, by decide⟩ := by
  have huniv : (Finset.univ : Finset {v : Fin 6 // v ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩} := by
    decide
  rw [huniv]
  simp [Finset.sum_insert, add_assoc]

private lemma ce6_lapMatrix_apply (a b : Fin 6) :
    ce6Graph.lapMatrix ℝ a b =
      (if a = b then (ce6Graph.degree a : ℝ) else 0) - (if ce6Graph.Adj a b then 1 else 0) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

theorem ce6Graph_inv_reducedLaplacian_mulVec_one (v : {w : Fin 6 // w ≠ 0}) :
    ((reducedLaplacian ce6Graph 0)⁻¹ *ᵥ (1 : {w : Fin 6 // w ≠ 0} → ℝ)) v =
      (![0, 5 / 3, 4 / 3, 8 / 3, 1, 1] : Fin 6 → ℝ) v.1 := by
  let rowSum : {w : Fin 6 // w ≠ 0} → ℝ :=
    fun w ↦ (![0, 5 / 3, 4 / 3, 8 / 3, 1, 1] : Fin 6 → ℝ) w.1
  have hadj :
      ce6Graph.Adj 1 2 ∧ ce6Graph.Adj 1 3 ∧ ce6Graph.Adj 2 1 ∧ ce6Graph.Adj 3 1 ∧
        ¬ ce6Graph.Adj 1 4 ∧ ¬ ce6Graph.Adj 1 5 ∧ ¬ ce6Graph.Adj 2 3 ∧
        ¬ ce6Graph.Adj 2 4 ∧ ¬ ce6Graph.Adj 2 5 ∧ ¬ ce6Graph.Adj 3 2 ∧
        ¬ ce6Graph.Adj 3 4 ∧ ¬ ce6Graph.Adj 3 5 ∧ ¬ ce6Graph.Adj 4 1 ∧
        ¬ ce6Graph.Adj 4 2 ∧ ¬ ce6Graph.Adj 4 3 ∧ ¬ ce6Graph.Adj 4 5 ∧
        ¬ ce6Graph.Adj 5 1 ∧ ¬ ce6Graph.Adj 5 2 ∧ ¬ ce6Graph.Adj 5 3 ∧
        ¬ ce6Graph.Adj 5 4 := by
    decide
  have hmul : reducedLaplacian ce6Graph 0 *ᵥ rowSum = 1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, ce6_sum_subtype, reducedLaplacian_apply,
      ce6_lapMatrix_apply, rowSum]
    obtain ⟨w, hw⟩ := i
    fin_cases w <;> dsimp
    · exact False.elim (hw rfl)
    · simp [ce6Graph_degree, hadj]; norm_num
    · simp [ce6Graph_degree, hadj]; norm_num
    · simp [ce6Graph_degree, hadj]; norm_num
    · simp [ce6Graph_degree, hadj]
    · simp [ce6Graph_degree, hadj]
  have hinv := inv_reducedLaplacian_mulVec_eq ce6Graph_connected 0 hmul
  exact congrFun hinv v

theorem ce6Graph_inv_rowSum_3 :
    ∑ k : {v : Fin 6 // v ≠ 0}, (reducedLaplacian ce6Graph 0)⁻¹ ⟨3, by decide⟩ k = 8 / 3 := by
  have h := ce6Graph_inv_reducedLaplacian_mulVec_one ⟨3, by decide⟩
  simpa [Matrix.mulVec, dotProduct] using h

theorem ce6Graph_inv_rowSum_4 :
    ∑ k : {v : Fin 6 // v ≠ 0}, (reducedLaplacian ce6Graph 0)⁻¹ ⟨4, by decide⟩ k = 1 := by
  have h := ce6Graph_inv_reducedLaplacian_mulVec_one ⟨4, by decide⟩
  simpa [Matrix.mulVec, dotProduct] using h

/-- **Refutation of Appendix C Eq. (19) (`ap:biconditional`)**: at vertex `3` of `ce6Graph` with
`α = 1` and `r = 0`, `φ 3 = 1` whereas `(∑ k, (L_tilde⁻¹)_{3k}) * (⟨d⟩ - d_3) = 8 / 3`. -/
theorem ce6Graph_eq19_false :
    reducedPhase ce6Graph 1 0 3 ≠
      (∑ k : {v : Fin 6 // v ≠ 0}, (reducedLaplacian ce6Graph 0)⁻¹ ⟨3, by decide⟩ k) *
        (avgDegree ce6Graph - (ce6Graph.degree 3 : ℝ)) := by
  rw [ce6Graph_reducedPhase_eq, ce6Graph_inv_rowSum_3, ce6Graph_avgDegree, ce6Graph_degree]
  norm_num

/-- **Refutation of the Appendix C equal-degree / equal-phase row-sum and orbit claim**:
in `ce6Graph`, vertices `3` and `4` have equal degree (`1`) and equal steady-state phase (`1`),
yet their grounded Laplacian inverse row sums differ (`8 / 3 ≠ 1`) and
`¬ SameOrbit ce6Graph 3 4`. -/
theorem ce6Graph_equal_deg_phase_not_rowSum_not_sameOrbit :
    ce6Graph.degree 3 = ce6Graph.degree 4 ∧
      reducedPhase ce6Graph 1 0 3 = reducedPhase ce6Graph 1 0 4 ∧
      (∑ k : {v : Fin 6 // v ≠ 0}, (reducedLaplacian ce6Graph 0)⁻¹ ⟨3, by decide⟩ k) ≠
        (∑ k : {v : Fin 6 // v ≠ 0}, (reducedLaplacian ce6Graph 0)⁻¹ ⟨4, by decide⟩ k) ∧
      ¬ SameOrbit ce6Graph 3 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ce6Graph_degree]
  · rw [ce6Graph_reducedPhase_eq]
    norm_num
  · rw [ce6Graph_inv_rowSum_3, ce6Graph_inv_rowSum_4]
    norm_num
  · rw [sameOrbit_iff]
    rintro ⟨σ, hσ⟩
    have hadj31 : ce6Graph.Adj 3 1 := by decide
    have hadj4 : ce6Graph.Adj 4 (σ 1) := by
      rw [← hσ]
      exact σ.map_adj_iff.mpr hadj31
    have huniq : ∀ j : Fin 6, ce6Graph.Adj 4 j → j = 0 := by decide
    have hσ1 : σ 1 = 0 := huniq (σ 1) hadj4
    have hdeg : ce6Graph.degree 1 = ce6Graph.degree 0 := by
      rw [← hσ1]
      exact (σ.degree_eq 1).symm
    simp [ce6Graph_degree] at hdeg

end CE6

section Frucht

/-- Boolean adjacency predicate for `fruchtGraph`. -/
def fruchtAdj (i j : Fin 12) : Bool :=
  match min i.1 j.1, max i.1 j.1 with
  | 0, 1 | 0, 6 | 0, 7 | 1, 2 | 1, 7 | 2, 3 | 2, 8 => true
  | 3, 4 | 3, 8 | 4, 5 | 4, 9 | 5, 6 | 5, 9 => true
  | 6, 10 | 7, 10 | 8, 11 | 9, 11 | 10, 11 => true
  | _, _ => false

theorem fruchtAdj_def (i j : Fin 12) :
    fruchtAdj i j =
      match min i.1 j.1, max i.1 j.1 with
      | 0, 1 | 0, 6 | 0, 7 | 1, 2 | 1, 7 | 2, 3 | 2, 8 => true
      | 3, 4 | 3, 8 | 4, 5 | 4, 9 | 5, 6 | 5, 9 => true
      | 6, 10 | 7, 10 | 8, 11 | 9, 11 | 10, 11 => true
      | _, _ => false := by
  rfl

private lemma fruchtAdj_symm (i j : Fin 12) : fruchtAdj i j = fruchtAdj j i := by
  simp only [fruchtAdj, min_comm, max_comm]

private lemma fruchtAdj_irrefl (i : Fin 12) : fruchtAdj i i = false := by
  revert i
  decide

/-- The 12-vertex 3-regular Frucht graph: connected and 3-regular with trivial automorphism
group, giving an explicit regular counterexample where all pairs have equal degree and zero
steady-state phase without lying in the same orbit. -/
def fruchtGraph : SimpleGraph (Fin 12) where
  Adj i j := fruchtAdj i j = true
  symm := ⟨fun _ _ h ↦ by rwa [fruchtAdj_symm]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true (fruchtAdj_irrefl i ▸ h)⟩

instance instDecidableRelFruchtGraphAdj : DecidableRel fruchtGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (fruchtAdj i j = true))

theorem fruchtGraph_adj_iff (i j : Fin 12) :
    fruchtGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨
        s(i, j) = s(4, 5) ∨ s(i, j) = s(5, 6) ∨ s(i, j) = s(6, 0) ∨ s(i, j) = s(0, 7) ∨
        s(i, j) = s(1, 7) ∨ s(i, j) = s(2, 8) ∨ s(i, j) = s(3, 8) ∨ s(i, j) = s(4, 9) ∨
        s(i, j) = s(5, 9) ∨ s(i, j) = s(6, 10) ∨ s(i, j) = s(7, 10) ∨ s(i, j) = s(8, 11) ∨
        s(i, j) = s(9, 11) ∨ s(i, j) = s(10, 11) := by
  revert i j
  decide

theorem fruchtGraph_connected : fruchtGraph.Connected := by
  have h01 : fruchtGraph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h02 : fruchtGraph.Reachable 0 2 := h01.trans (SimpleGraph.Adj.reachable (by decide))
  have h03 : fruchtGraph.Reachable 0 3 := h02.trans (SimpleGraph.Adj.reachable (by decide))
  have h04 : fruchtGraph.Reachable 0 4 := h03.trans (SimpleGraph.Adj.reachable (by decide))
  have h05 : fruchtGraph.Reachable 0 5 := h04.trans (SimpleGraph.Adj.reachable (by decide))
  have h06 : fruchtGraph.Reachable 0 6 := SimpleGraph.Adj.reachable (by decide)
  have h08 : fruchtGraph.Reachable 0 8 := h02.trans (SimpleGraph.Adj.reachable (by decide))
  have h0 : ∀ v : Fin 12, fruchtGraph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact h08
    · exact h04.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h06.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h08.trans (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

theorem fruchtGraph_regular_three (i : Fin 12) : fruchtGraph.degree i = 3 := by
  revert i
  decide

theorem fruchtGraph_avgDegree : avgDegree fruchtGraph = 3 := by
  rw [avgDegree_def]
  have hsum : ∑ i : Fin 12, (fruchtGraph.degree i : ℝ) = 36 := by
    simp_rw [fruchtGraph_regular_three]
    norm_num
  rw [hsum, Fintype.card_fin]
  norm_num

theorem fruchtGraph_reducedPhase_zero (α : ℝ) (r v : Fin 12) :
    reducedPhase fruchtGraph α r v = 0 := by
  have hL : fruchtGraph.lapMatrix ℝ *ᵥ (0 : Fin 12 → ℝ) =
      fun i : Fin 12 ↦ α * (avgDegree fruchtGraph - (fruchtGraph.degree i : ℝ)) := by
    ext i
    rw [Matrix.mulVec_zero, Pi.zero_apply, fruchtGraph_avgDegree, fruchtGraph_regular_three]
    norm_num
  have hsub := steadyState_sub_ref_eq_reducedPhase fruchtGraph_connected hL r v
  simpa using hsub.symm

private lemma permMatrix_apply_eq' {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) (i j : V) :
    Equiv.Perm.permMatrix R σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_permMatrix_apply' {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (M : Matrix V V R) (σ : Equiv.Perm V) (i j : V) :
    (M * Equiv.Perm.permMatrix R σ) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : V, M i k * Equiv.Perm.permMatrix R σ k j =
      ∑ k : V, if k = σ.symm j then M i k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMatrix_apply_eq']
    by_cases hk : k = σ.symm j
    · subst hk; simp
    · have hne : σ k ≠ j := fun heq ↦ hk (by rw [← heq, Equiv.symm_apply_apply])
      simp [hk, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma permMatrix_mul_apply' {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : Equiv.Perm V) (M : Matrix V V R) (i j : V) :
    (Equiv.Perm.permMatrix R σ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : V, Equiv.Perm.permMatrix R σ i k * M k j =
      ∑ k : V, if σ i = k then M k j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMatrix_apply_eq']
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq]
  simp

private lemma adjMatrix_pow_mul_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Semiring R] (σ : G ≃g G) (k : ℕ) :
    G.adjMatrix R ^ k * Equiv.Perm.permMatrix R σ.toEquiv =
      Equiv.Perm.permMatrix R σ.toEquiv * G.adjMatrix R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, adjMatrix_mul_permMatrix G σ, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

private lemma adjMatrix_pow_diag_aut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (k : ℕ) (i : V) :
    (G.adjMatrix ℕ ^ k) (σ i) (σ i) = (G.adjMatrix ℕ ^ k) i i := by
  have hcomm := adjMatrix_pow_mul_permMatrix (R := ℕ) G σ k
  have h := congrArg (fun M : Matrix V V ℕ ↦ M i (σ.toEquiv i)) hcomm
  rw [mul_permMatrix_apply', permMatrix_mul_apply', Equiv.symm_apply_apply] at h
  exact h.symm

private lemma sum_neighborFinset_aut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (f : V → ℕ)
    (hf : ∀ v : V, f (σ v) = f v) (i : V) :
    ∑ j ∈ G.neighborFinset (σ i), f j = ∑ j ∈ G.neighborFinset i, f j := by
  refine Finset.sum_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ σ.symm.injective h) (fun j hj ↦ ⟨σ j, ?_, σ.symm_apply_apply j⟩)
    (fun j _ ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    simpa using σ.symm.map_rel_iff.mpr hj
  · rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact σ.map_rel_iff.mpr hj
  · exact ((hf (σ.symm j)).symm.trans (congrArg f (σ.apply_symm_apply j))).symm

private def fruchtAdjMat : Matrix (Fin 12) (Fin 12) ℕ :=
  Matrix.of fun i j ↦ if fruchtAdj i j = true then 1 else 0

private lemma fruchtAdjMat_eq : fruchtGraph.adjMatrix ℕ = fruchtAdjMat := by
  ext i j
  simp only [fruchtAdjMat, SimpleGraph.adjMatrix_apply, Matrix.of_apply]
  rfl

private def matFromList12 (rows : List (List ℕ)) : Matrix (Fin 12) (Fin 12) ℕ :=
  Matrix.of fun i j ↦ (rows.getD i.1 []).getD j.1 0

private def fruchtA2Rows : List (List ℕ) :=
  [ [3,1,1,0,0,1,0,1,0,0,2,0], [1,3,0,1,0,0,1,1,1,0,1,0],
    [1,0,3,1,1,0,0,1,1,0,0,1], [0,1,1,3,0,1,0,0,1,1,0,1],
    [0,0,1,0,3,1,1,0,1,1,0,1], [1,0,0,1,1,3,0,0,0,1,1,1],
    [0,1,0,0,1,0,3,2,0,1,0,1], [1,1,1,0,0,0,2,3,0,0,0,1],
    [0,1,1,1,1,0,0,0,3,1,1,0], [0,0,0,1,1,1,1,0,1,3,1,0],
    [2,1,0,0,0,1,0,0,1,1,3,0], [0,0,1,1,1,1,1,1,0,0,0,3] ]

private def fruchtA3Rows : List (List ℕ) :=
  [ [2,5,1,1,1,0,6,6,1,1,1,2], [5,2,5,1,1,1,2,5,1,0,2,2],
    [1,5,2,5,1,1,1,1,5,2,2,1], [1,1,5,2,5,1,1,1,5,2,1,2],
    [1,1,1,5,2,5,1,0,2,5,2,2], [0,1,1,1,5,2,5,2,2,5,1,2],
    [6,2,1,1,1,5,0,1,1,2,6,1], [6,5,1,1,0,2,1,2,2,1,6,0],
    [1,1,5,5,2,2,1,2,2,1,0,5], [1,0,2,2,5,5,2,1,1,2,1,5],
    [1,2,2,1,2,1,6,6,0,1,0,5], [2,2,1,2,2,2,1,0,5,5,5,0] ]

private lemma frucht_adj_sq :
    fruchtGraph.adjMatrix ℕ ^ 2 = matFromList12 fruchtA2Rows := by
  rw [sq, fruchtAdjMat_eq]
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [fruchtAdjMat, matFromList12, Matrix.of_apply]
  revert i j
  decide

private lemma frucht_adj_cube :
    fruchtGraph.adjMatrix ℕ ^ 3 = matFromList12 fruchtA3Rows := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, frucht_adj_sq, fruchtAdjMat_eq]
  ext i j
  rw [Matrix.mul_apply]
  dsimp only [fruchtAdjMat, matFromList12, Matrix.of_apply]
  revert i j
  decide

private def fruchtD3List : List ℕ := [2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0]
private def fruchtD4List : List ℕ := [17, 15, 15, 15, 15, 15, 17, 17, 15, 15, 17, 15]
private def fruchtD5List : List ℕ := [20, 22, 20, 22, 22, 20, 8, 20, 20, 22, 6, 8]

private lemma frucht_d3_eq (i : Fin 12) :
    (fruchtGraph.adjMatrix ℕ ^ 3) i i = fruchtD3List.getD i.1 0 := by
  rw [frucht_adj_cube]
  dsimp only [matFromList12, Matrix.of_apply]
  revert i; decide

private lemma frucht_d4_eq (i : Fin 12) :
    (fruchtGraph.adjMatrix ℕ ^ 4) i i = fruchtD4List.getD i.1 0 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, frucht_adj_sq, Matrix.mul_apply]
  dsimp only [matFromList12, Matrix.of_apply]
  revert i; decide

private lemma frucht_d5_eq (i : Fin 12) :
    (fruchtGraph.adjMatrix ℕ ^ 5) i i = fruchtD5List.getD i.1 0 := by
  rw [show (5 : ℕ) = 2 + 3 by rfl, pow_add, frucht_adj_sq, frucht_adj_cube, Matrix.mul_apply]
  dsimp only [matFromList12, Matrix.of_apply]
  revert i; decide

private def fruchtWalkSig (i : Fin 12) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (fruchtD3List.getD i.1 0, fruchtD4List.getD i.1 0, fruchtD5List.getD i.1 0,
    ∑ j ∈ fruchtGraph.neighborFinset i, fruchtD3List.getD j.1 0,
    ∑ j ∈ fruchtGraph.neighborFinset i, fruchtD4List.getD j.1 0,
    ∑ j ∈ fruchtGraph.neighborFinset i, fruchtD5List.getD j.1 0)

private lemma fruchtWalkSig_inj : Function.Injective fruchtWalkSig := by
  intro i j hij
  by_contra hne
  have hdist : ∀ a b : Fin 12, a ≠ b → fruchtWalkSig a ≠ fruchtWalkSig b := by decide
  exact hdist i j hne hij

theorem fruchtGraph_aut_trivial (σ : fruchtGraph ≃g fruchtGraph) : σ = .refl := by
  have hd3 : ∀ v : Fin 12, fruchtD3List.getD (σ v).1 0 = fruchtD3List.getD v.1 0 := fun v ↦ by
    rw [← frucht_d3_eq, ← frucht_d3_eq]
    exact adjMatrix_pow_diag_aut fruchtGraph σ 3 v
  have hd4 : ∀ v : Fin 12, fruchtD4List.getD (σ v).1 0 = fruchtD4List.getD v.1 0 := fun v ↦ by
    rw [← frucht_d4_eq, ← frucht_d4_eq]
    exact adjMatrix_pow_diag_aut fruchtGraph σ 4 v
  have hd5 : ∀ v : Fin 12, fruchtD5List.getD (σ v).1 0 = fruchtD5List.getD v.1 0 := fun v ↦ by
    rw [← frucht_d5_eq, ← frucht_d5_eq]
    exact adjMatrix_pow_diag_aut fruchtGraph σ 5 v
  refine RelIso.ext fun i ↦ fruchtWalkSig_inj ?_
  simp only [fruchtWalkSig, hd3 i, hd4 i, hd5 i,
    sum_neighborFinset_aut fruchtGraph σ (fun v ↦ fruchtD3List.getD v.1 0) hd3 i,
    sum_neighborFinset_aut fruchtGraph σ (fun v ↦ fruchtD4List.getD v.1 0) hd4 i,
    sum_neighborFinset_aut fruchtGraph σ (fun v ↦ fruchtD5List.getD v.1 0) hd5 i]
  rfl

theorem fruchtGraph_not_sameOrbit {u v : Fin 12} (huv : u ≠ v) :
    ¬ SameOrbit fruchtGraph u v := by
  rw [sameOrbit_iff]
  rintro ⟨σ, rfl⟩
  rw [fruchtGraph_aut_trivial σ] at huv
  exact huv rfl

/-- **Regular counterexample to Appendix C**: on the 3-regular Frucht graph, every pair of
distinct vertices `u ≠ v` has equal degree (`3`) and equal steady-state phase (`0`), yet never
belongs to the same orbit. -/
theorem fruchtGraph_regular_equal_deg_phase_not_sameOrbit (α : ℝ) (r : Fin 12)
    {u v : Fin 12} (huv : u ≠ v) :
    fruchtGraph.degree u = fruchtGraph.degree v ∧
      reducedPhase fruchtGraph α r u = reducedPhase fruchtGraph α r v ∧
      ¬ SameOrbit fruchtGraph u v := by
  refine ⟨?_, ?_, fruchtGraph_not_sameOrbit huv⟩
  · rw [fruchtGraph_regular_three u, fruchtGraph_regular_three v]
  · rw [fruchtGraph_reducedPhase_zero α r u, fruchtGraph_reducedPhase_zero α r v]

end Frucht

section P3

/-- Boolean adjacency predicate for `p3Graph`. -/
def p3Adj (i j : Fin 3) : Bool :=
  (min i.1 j.1 == 0 && max i.1 j.1 == 1) ||
    (min i.1 j.1 == 1 && max i.1 j.1 == 2)

theorem p3Adj_def (i j : Fin 3) :
    p3Adj i j =
      ((min i.1 j.1 == 0 && max i.1 j.1 == 1) || (min i.1 j.1 == 1 && max i.1 j.1 == 2)) := by
  rfl

private lemma p3Adj_symm (i j : Fin 3) : p3Adj i j = p3Adj j i := by
  simp only [p3Adj, min_comm, max_comm]

private lemma p3Adj_irrefl (i : Fin 3) : p3Adj i i = false := by
  revert i; decide

/-- The 3-vertex path graph `P₃` with edges `(0, 1)` and `(1, 2)`. -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj i j := p3Adj i j = true
  symm := ⟨fun _ _ h ↦ by rwa [p3Adj_symm]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true (p3Adj_irrefl i ▸ h)⟩

instance instDecidableRelP3GraphAdj : DecidableRel p3Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (p3Adj i j = true))

theorem p3Graph_adj_iff (i j : Fin 3) :
    p3Graph.Adj i j ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) := by
  revert i j; decide

theorem p3Graph_connected : p3Graph.Connected := by
  have h01 : p3Graph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h02 : p3Graph.Reachable 0 2 := h01.trans (SimpleGraph.Adj.reachable (by decide))
  have h0 : ∀ v : Fin 3, p3Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h02
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

theorem p3Graph_degree (i : Fin 3) : p3Graph.degree i = ![1, 2, 1] i := by
  revert i; decide

theorem p3Graph_avgDegree : avgDegree p3Graph = 4 / 3 := by
  rw [avgDegree_def, Fin.sum_univ_three]
  simp only [p3Graph_degree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fintype.card_fin]
  norm_num

/-- The reflection automorphism of `p3Graph` swapping endpoints `0 ↔ 2` and fixing `1`. -/
def p3Swap : p3Graph ≃g p3Graph where
  toFun i := 2 - i
  invFun i := 2 - i
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by decide

theorem p3Swap_apply (i : Fin 3) : p3Swap i = 2 - i := by rfl

@[simp]
theorem p3Swap_zero : p3Swap 0 = 2 := by decide

@[simp]
theorem p3Swap_one : p3Swap 1 = 1 := by decide

@[simp]
theorem p3Swap_two : p3Swap 2 = 0 := by decide

theorem p3Graph_sameOrbit_zero_two : SameOrbit p3Graph 0 2 := by
  rw [sameOrbit_iff]
  exact ⟨p3Swap, p3Swap_zero⟩

theorem p3Graph_not_sameOrbit_zero_one : ¬ SameOrbit p3Graph 0 1 := by
  rw [sameOrbit_iff]
  rintro ⟨σ, hσ⟩
  have hdeg := (σ.degree_eq 0).symm
  rw [hσ] at hdeg
  simp [p3Graph_degree] at hdeg

private lemma p3Graph_neighbor_0 : p3Graph.neighborFinset 0 = {1} := by decide
private lemma p3Graph_neighbor_1 : p3Graph.neighborFinset 1 = {0, 2} := by decide
private lemma p3Graph_neighbor_2 : p3Graph.neighborFinset 2 = {1} := by decide

theorem p3Graph_reducedPhase_eq :
    reducedPhase p3Graph 1 0 = ![0, -1 / 3, 0] := by
  let φ : Fin 3 → ℝ := ![0, -1 / 3, 0]
  have hL : p3Graph.lapMatrix ℝ *ᵥ φ =
      fun i : Fin 3 ↦ 1 * (avgDegree p3Graph - (p3Graph.degree i : ℝ)) := by
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply, p3Graph_avgDegree, one_mul]
    fin_cases i <;> dsimp
    · rw [p3Graph_neighbor_0, p3Graph_degree 0]; simp [φ]; norm_num
    · rw [p3Graph_neighbor_1, p3Graph_degree 1]; simp [φ]; norm_num
    · rw [p3Graph_neighbor_2, p3Graph_degree 2]; simp [φ]; norm_num
  ext v
  have hsub := steadyState_sub_ref_eq_reducedPhase p3Graph_connected hL 0 v
  have h0 : φ 0 = 0 := by simp [φ]
  rw [h0, sub_zero] at hsub
  exact hsub.symm

private lemma p3_sum_subtype0 (g : {v : Fin 3 // v ≠ 0} → ℝ) :
    (∑ k : {v : Fin 3 // v ≠ 0}, g k) = g ⟨1, by decide⟩ + g ⟨2, by decide⟩ := by
  have huniv :
      (Finset.univ : Finset {v : Fin 3 // v ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  rw [huniv]
  simp [Finset.sum_insert]

private lemma p3_lapMatrix_apply (a b : Fin 3) :
    p3Graph.lapMatrix ℝ a b =
      (if a = b then (p3Graph.degree a : ℝ) else 0) - (if p3Graph.Adj a b then 1 else 0) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

private lemma p3_permMatrix_swap_apply (a b : Fin 3) :
    Equiv.Perm.permMatrix ℝ p3Swap.toEquiv a b = if p3Swap a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- **Refutation of unconditional Eq. (13) when `σ r ≠ r`**: for `r = 0`, `σ = p3Swap`
(`p3Swap 0 = 2 ≠ 0`), and the genuine steady-state solution `θ = ![1, 2 / 3, 1]` satisfying
both `L θ = ⟨d⟩ 1 - d` and Eq. (12) `L P θ = L θ`, deleting row and column `0` yields
`L_tilde (P_tilde θ_tilde) ≠ L_tilde θ_tilde`. -/
theorem p3Graph_eq13_false_of_not_fix :
    let θ : Fin 3 → ℝ := ![1, 2 / 3, 1]
    p3Swap 0 ≠ 0 ∧
      p3Graph.lapMatrix ℝ *ᵥ θ =
        (fun i : Fin 3 ↦ 1 * (avgDegree p3Graph - (p3Graph.degree i : ℝ))) ∧
      p3Graph.lapMatrix ℝ *ᵥ (Equiv.Perm.permMatrix ℝ p3Swap.toEquiv *ᵥ θ) =
        p3Graph.lapMatrix ℝ *ᵥ θ ∧
      reducedLaplacian p3Graph 0 *ᵥ
          (reducedPermMatrix p3Swap.toEquiv 0 *ᵥ fun w : {w : Fin 3 // w ≠ 0} ↦ θ w.1) ≠
        reducedLaplacian p3Graph 0 *ᵥ fun w : {w : Fin 3 // w ≠ 0} ↦ θ w.1 := by
  intro θ
  have hL : p3Graph.lapMatrix ℝ *ᵥ θ =
      fun i : Fin 3 ↦ 1 * (avgDegree p3Graph - (p3Graph.degree i : ℝ)) := by
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply, p3Graph_avgDegree, one_mul]
    fin_cases i <;> dsimp
    · rw [p3Graph_neighbor_0, p3Graph_degree 0]; simp [θ]; norm_num
    · rw [p3Graph_neighbor_1, p3Graph_degree 1]; simp [θ]; norm_num
    · rw [p3Graph_neighbor_2, p3Graph_degree 2]; simp [θ]; norm_num
  have hLP : p3Graph.lapMatrix ℝ *ᵥ (Equiv.Perm.permMatrix ℝ p3Swap.toEquiv *ᵥ θ) =
      p3Graph.lapMatrix ℝ *ᵥ θ := by
    ext i
    rw [Matrix.permMatrix_mulVec]
    have hPθ : (θ ∘ p3Swap.toEquiv) = θ := by
      ext j
      fin_cases j <;> simp [θ]
    rw [hPθ]
  have hadj12 : p3Graph.Adj 1 2 := by decide
  refine ⟨by decide, hL, hLP, fun heq ↦ ?_⟩
  have h1 := congrFun heq ⟨1, by decide⟩
  simp only [Matrix.mulVec, dotProduct, p3_sum_subtype0, reducedLaplacian_apply,
    reducedPermMatrix_def, Matrix.submatrix_apply, p3_lapMatrix_apply,
    p3_permMatrix_swap_apply] at h1
  norm_num [p3Graph_degree, hadj12, θ] at h1

/-- When `σ r ≠ r` (`r = 0`, `σ = p3Swap`), the matrix submatrix reduction underlying Eq. (13)
and `reducedLaplacian_mulVec_reducedPerm_of_fix` fails:
1. `(L * P)_tilde ≠ L_tilde * P_tilde`,
2. `L_tilde * P_tilde ≠ P_tilde * L_tilde`, and
3. for `v = ![0, 0, 1]` (`v 0 = 0`), `L_tilde (P_tilde v_tilde) ≠ (L (P v))_tilde`. -/
theorem p3Graph_eq13_submatrix_false_of_not_fix :
    p3Swap 0 ≠ 0 ∧
      reducedLaplacian p3Graph 0 * reducedPermMatrix p3Swap.toEquiv 0 ≠
        (p3Graph.lapMatrix ℝ * Equiv.Perm.permMatrix ℝ p3Swap.toEquiv).submatrix
          Subtype.val Subtype.val ∧
      reducedLaplacian p3Graph 0 * reducedPermMatrix p3Swap.toEquiv 0 ≠
        reducedPermMatrix p3Swap.toEquiv 0 * reducedLaplacian p3Graph 0 ∧
      let v : Fin 3 → ℝ := ![0, 0, 1]
      v 0 = 0 ∧
        reducedLaplacian p3Graph 0 *ᵥ
            (reducedPermMatrix p3Swap.toEquiv 0 *ᵥ fun w : {w : Fin 3 // w ≠ 0} ↦ v w.1) ≠
          fun w : {w : Fin 3 // w ≠ 0} ↦
            (p3Graph.lapMatrix ℝ *ᵥ (Equiv.Perm.permMatrix ℝ p3Swap.toEquiv *ᵥ v)) w.1 := by
  have hadj10 : p3Graph.Adj 1 0 := by decide
  have hadj12 : p3Graph.Adj 1 2 := by decide
  refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_, by simp, fun h ↦ ?_⟩
  · have h12 := congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
    simp only [Matrix.mul_apply, p3_sum_subtype0, Fin.sum_univ_three, reducedLaplacian_apply,
      reducedPermMatrix_def, Matrix.submatrix_apply, p3_lapMatrix_apply,
      p3_permMatrix_swap_apply] at h12
    norm_num [p3Graph_degree, hadj10] at h12
  · have h12 := congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
    simp only [Matrix.mul_apply, p3_sum_subtype0, reducedLaplacian_apply,
      reducedPermMatrix_def, Matrix.submatrix_apply, p3_lapMatrix_apply,
      p3_permMatrix_swap_apply] at h12
    norm_num [p3Graph_degree, hadj12] at h12
  · have h1 := congrFun h ⟨1, by decide⟩
    simp only [Matrix.mulVec, dotProduct, p3_sum_subtype0, Fin.sum_univ_three,
      reducedLaplacian_apply, reducedPermMatrix_def, Matrix.submatrix_apply,
      p3_lapMatrix_apply, p3_permMatrix_swap_apply] at h1
    norm_num [p3Graph_degree, hadj10] at h1

/-- **Sharpness of `inv_reducedLaplacian_nonneg`**: grounding `p3Graph` at its middle vertex
`r = 1` gives `reducedLaplacian p3Graph 1 = 1`, so its inverse has off-diagonal entry `0` at
`(⟨0, _⟩, ⟨2, _⟩)`. -/
theorem p3Graph_inv_reducedLaplacian_offdiag_zero :
    (reducedLaplacian p3Graph 1)⁻¹ ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
  have h02 : ¬ p3Graph.Adj 0 2 := by decide
  have h20 : ¬ p3Graph.Adj 2 0 := by decide
  have hid : reducedLaplacian p3Graph 1 = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [reducedLaplacian_apply, p3_lapMatrix_apply]
    fin_cases i <;> fin_cases j <;> dsimp at hi hj ⊢
    · simp [p3Graph_degree]
    · exact False.elim (hj rfl)
    · simp [h02]
    · exact False.elim (hi rfl)
    · exact False.elim (hi rfl)
    · exact False.elim (hi rfl)
    · simp [h20]
    · exact False.elim (hj rfl)
    · simp [p3Graph_degree]
  rw [hid, inv_one, Matrix.one_apply_ne]
  decide

end P3

end Papers.arxiv_2109_00413
