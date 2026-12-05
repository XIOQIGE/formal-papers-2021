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

public import Papers.arxiv_2109_00413.DualNetwork

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# 20-Node Benchmark Network: Orbits, Quotient Graph, Phases, and Dual Centrality

Formalizes the 20-node network `𝒢` analyzed across Figures 1, 2, 3, 11, 14 and Table 1 of
Rosell-Tarragó & Díaz-Guilera (arXiv:2109.00413v1):
- Adjacency, connectedness, vertex degrees, and average degree `⟨d⟩ = 12 / 5` (`fig3Graph`).
- Exact 10-orbit classification (`fig3OrbitIdx`, `fig3Graph_sameOrbit_iff`), fixed-point core
  `V₀ = {3, 4, 7, 8, 15}` (`fig3Graph_mem_fixedCore_iff`), and quotient-graph parameters
  `n = (4, 2, 4, 2, 3, 1, 1, 1, 1, 1)` and `s = (0, 0, 0, 0, 2, 0, 0, 0, 0, 0)` (Figs. 1–2).
- Exact rational steady-state phases `reducedPhase fig3Graph 1 0` and `[0, π]`-scaled phases
  `canonicalScaledPhase fig3Graph 0`, verifying all 20 printed values in Eq. (14) within `0.01`.
- Binarized dual network at threshold `1`
  (`binarizedDualGraph (canonicalScaledPhase fig3Graph 0) 1`), proving that edges recover the
  exact 10 automorphism orbits (Fig. 11(b)).
- Exact rational dual degree centralities `dualDegreeCentrality (canonicalScaledPhase fig3Graph 0)`
  matching all 10 groups in Table 1 within `0.001` and attaining the unique maximum on `{9, 12}`
  and unique minimum on `{0, 1, 2}` (Section 4.1).

## Main declarations

- `Papers.arxiv_2109_00413.fig3Graph`, `fig3Graph_connected`, `fig3Graph_degree`,
  `fig3Graph_avgDegree`
- `Papers.arxiv_2109_00413.fig3OrbitIdx`, `fig3Graph_sameOrbit_iff`,
  `fig3Graph_mem_fixedCore_iff`, `fig3OrbitPartition`
- `Papers.arxiv_2109_00413.fig3ExactPhase`, `fig3Graph_reducedPhase_eq`,
  `fig3Graph_canonicalScaledPhase_eq`, `fig3Graph_scaledPhase_approx_eq14`
- `Papers.arxiv_2109_00413.fig3Graph_binarizedDualGraph_one_adj_iff`,
  `fig3ExactDualDegree`, `fig3Graph_dualDegreeCentrality_eq`,
  `fig3Graph_dualDegreeCentrality_approx_table1`
-/

public section

namespace Papers.arxiv_2109_00413

open Finset Matrix

section Benchmark20

/-- Boolean adjacency predicate for the 20-node network `𝒢` of Figs. 1, 2, 3(a). -/
def fig3Adj (i j : Fin 20) : Bool :=
  match min i.1 j.1, max i.1 j.1 with
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => true
  | 3, 4 => true
  | 4, 5 | 4, 6 | 4, 7 | 5, 7 | 6, 7 => true
  | 7, 8 => true
  | 8, 9 | 9, 10 | 9, 11 => true
  | 8, 12 | 12, 13 | 12, 14 => true
  | 8, 15 | 15, 16 | 15, 17 | 15, 18 | 15, 19 => true
  | _, _ => false

theorem fig3Adj_def (i j : Fin 20) :
    fig3Adj i j =
      match min i.1 j.1, max i.1 j.1 with
      | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => true
      | 3, 4 => true
      | 4, 5 | 4, 6 | 4, 7 | 5, 7 | 6, 7 => true
      | 7, 8 => true
      | 8, 9 | 9, 10 | 9, 11 => true
      | 8, 12 | 12, 13 | 12, 14 => true
      | 8, 15 | 15, 16 | 15, 17 | 15, 18 | 15, 19 => true
      | _, _ => false := by
  rfl

private lemma fig3Adj_symm (i j : Fin 20) : fig3Adj i j = fig3Adj j i := by
  simp only [fig3Adj, min_comm, max_comm]

private lemma fig3Adj_irrefl (i : Fin 20) : fig3Adj i i = false := by
  revert i; decide

/-- The 20-node network `𝒢` from Figs. 1(a), 2, 3(a), 11, and 14. -/
def fig3Graph : SimpleGraph (Fin 20) where
  Adj i j := fig3Adj i j = true
  symm := ⟨fun _ _ h ↦ by rwa [fig3Adj_symm]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true (fig3Adj_irrefl i ▸ h)⟩

instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (fig3Adj i j = true))

theorem fig3Graph_connected : fig3Graph.Connected := by
  have h03 : fig3Graph.Reachable 0 3 := SimpleGraph.Adj.reachable (by decide)
  have h04 : fig3Graph.Reachable 0 4 := h03.trans (SimpleGraph.Adj.reachable (by decide))
  have h07 : fig3Graph.Reachable 0 7 := h04.trans (SimpleGraph.Adj.reachable (by decide))
  have h08 : fig3Graph.Reachable 0 8 := h07.trans (SimpleGraph.Adj.reachable (by decide))
  have h09 : fig3Graph.Reachable 0 9 := h08.trans (SimpleGraph.Adj.reachable (by decide))
  have h012 : fig3Graph.Reachable 0 12 := h08.trans (SimpleGraph.Adj.reachable (by decide))
  have h015 : fig3Graph.Reachable 0 15 := h08.trans (SimpleGraph.Adj.reachable (by decide))
  have h0 : ∀ v : Fin 20, fig3Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact h03
    · exact h04
    · exact h04.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h04.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h07
    · exact h08
    · exact h09
    · exact h09.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h09.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h012
    · exact h012.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h012.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h015
    · exact h015.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h015.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h015.trans (SimpleGraph.Adj.reachable (by decide))
    · exact h015.trans (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- Vertex degree sequence of `fig3Graph`. -/
def fig3DegList : List ℕ :=
  [3, 3, 3, 4, 4, 2, 2, 4, 4, 3, 1, 1, 3, 1, 1, 5, 1, 1, 1, 1]

theorem fig3Graph_degree (i : Fin 20) :
    fig3Graph.degree i = fig3DegList.getD i.1 0 := by
  revert i; decide

theorem fig3Graph_avgDegree : avgDegree fig3Graph = 12 / 5 := by
  rw [avgDegree_def]
  have hsum_nat : ∑ i : Fin 20, fig3Graph.degree i = 48 := by decide
  have hsum : ∑ i : Fin 20, (fig3Graph.degree i : ℝ) = 48 := by exact_mod_cast hsum_nat
  rw [hsum, Fintype.card_fin]
  norm_num

/-- Quotient cluster index `0..9` corresponding to `C₁, …, C₁₀` in Fig. 2:
- `0` (`C₁`): `{10, 11, 13, 14}` (`n₁ = 4, s₁ = 0`)
- `1` (`C₂`): `{9, 12}` (`n₂ = 2, s₂ = 0`)
- `2` (`C₃`): `{16, 17, 18, 19}` (`n₃ = 4, s₃ = 0`)
- `3` (`C₄`): `{5, 6}` (`n₄ = 2, s₄ = 0`)
- `4` (`C₅`): `{0, 1, 2}` (`n₅ = 3, s₅ = 2`)
- `5..9` (`C₆..C₁₀`): fixed points `{8}`, `{15}`, `{7}`, `{4}`, `{3}` (`n_i = 1, s_i = 0`). -/
def fig3OrbitIdx (v : Fin 20) : Fin 10 :=
  match v.1 with
  | 10 | 11 | 13 | 14 => 0
  | 9 | 12 => 1
  | 16 | 17 | 18 | 19 => 2
  | 5 | 6 => 3
  | 0 | 1 | 2 => 4
  | 8 => 5
  | 15 => 6
  | 7 => 7
  | 4 => 8
  | _ => 9

theorem fig3OrbitIdx_def (v : Fin 20) :
    fig3OrbitIdx v =
      match v.1 with
      | 10 | 11 | 13 | 14 => 0
      | 9 | 12 => 1
      | 16 | 17 | 18 | 19 => 2
      | 5 | 6 => 3
      | 0 | 1 | 2 => 4
      | 8 => 5
      | 15 => 6
      | 7 => 7
      | 4 => 8
      | _ => 9 := by
  rfl

private def fig3Perm01 : Equiv.Perm (Fin 20) where
  toFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  invFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm02 : Equiv.Perm (Fin 20) where
  toFun := ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  invFun := ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm56 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm9_12 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 9, 10, 11, 15, 16, 17, 18, 19]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 9, 10, 11, 15, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm10_11 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm16_17 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm16_18 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 17, 16, 19]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 17, 16, 19]
  left_inv := by decide
  right_inv := by decide

private def fig3Perm16_19 : Equiv.Perm (Fin 20) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 17, 18, 16]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 17, 18, 16]
  left_inv := by decide
  right_inv := by decide

private def fig3Aut01 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm01
  map_rel_iff' := by decide

private def fig3Aut02 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm02
  map_rel_iff' := by decide

private def fig3Aut56 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm56
  map_rel_iff' := by decide

private def fig3Aut9_12 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm9_12
  map_rel_iff' := by decide

private def fig3Aut10_11 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm10_11
  map_rel_iff' := by decide

private def fig3Aut16_17 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm16_17
  map_rel_iff' := by decide

private def fig3Aut16_18 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm16_18
  map_rel_iff' := by decide

private def fig3Aut16_19 : fig3Graph ≃g fig3Graph where
  toEquiv := fig3Perm16_19
  map_rel_iff' := by decide

private lemma fig3Graph_sameOrbit_of_orbitIdx_eq {u v : Fin 20}
    (h : fig3OrbitIdx u = fig3OrbitIdx v) :
    SameOrbit fig3Graph u v := by
  have h10_11 : SameOrbit fig3Graph 10 11 := (sameOrbit_iff _).mpr ⟨fig3Aut10_11, by decide⟩
  have h10_13 : SameOrbit fig3Graph 10 13 := (sameOrbit_iff _).mpr ⟨fig3Aut9_12, by decide⟩
  have h10_14 : SameOrbit fig3Graph 10 14 :=
    sameOrbit_trans fig3Graph h10_11 ((sameOrbit_iff _).mpr ⟨fig3Aut9_12, by decide⟩)
  have h9_12 : SameOrbit fig3Graph 9 12 := (sameOrbit_iff _).mpr ⟨fig3Aut9_12, by decide⟩
  have h16_17 : SameOrbit fig3Graph 16 17 := (sameOrbit_iff _).mpr ⟨fig3Aut16_17, by decide⟩
  have h16_18 : SameOrbit fig3Graph 16 18 := (sameOrbit_iff _).mpr ⟨fig3Aut16_18, by decide⟩
  have h16_19 : SameOrbit fig3Graph 16 19 := (sameOrbit_iff _).mpr ⟨fig3Aut16_19, by decide⟩
  have h5_6 : SameOrbit fig3Graph 5 6 := (sameOrbit_iff _).mpr ⟨fig3Aut56, by decide⟩
  have h0_1 : SameOrbit fig3Graph 0 1 := (sameOrbit_iff _).mpr ⟨fig3Aut01, by decide⟩
  have h0_2 : SameOrbit fig3Graph 0 2 := (sameOrbit_iff _).mpr ⟨fig3Aut02, by decide⟩
  have hrep : ∀ w : Fin 20,
      SameOrbit fig3Graph w
        (match fig3OrbitIdx w with
        | 0 => 10 | 1 => 9 | 2 => 16 | 3 => 5 | 4 => 0
        | 5 => 8 | 6 => 15 | 7 => 7 | 8 => 4 | 9 => 3) := by
    intro w
    fin_cases w <;> dsimp [fig3OrbitIdx]
    · exact sameOrbit_refl _ 0
    · exact sameOrbit_symm _ h0_1
    · exact sameOrbit_symm _ h0_2
    · exact sameOrbit_refl _ 3
    · exact sameOrbit_refl _ 4
    · exact sameOrbit_refl _ 5
    · exact sameOrbit_symm _ h5_6
    · exact sameOrbit_refl _ 7
    · exact sameOrbit_refl _ 8
    · exact sameOrbit_refl _ 9
    · exact sameOrbit_refl _ 10
    · exact sameOrbit_symm _ h10_11
    · exact sameOrbit_symm _ h9_12
    · exact sameOrbit_symm _ h10_13
    · exact sameOrbit_symm _ h10_14
    · exact sameOrbit_refl _ 15
    · exact sameOrbit_refl _ 16
    · exact sameOrbit_symm _ h16_17
    · exact sameOrbit_symm _ h16_18
    · exact sameOrbit_symm _ h16_19
  have hu := hrep u
  have hv := hrep v
  rw [h] at hu
  exact sameOrbit_trans fig3Graph hu (sameOrbit_symm _ hv)

/-- Exact rational steady-state phase vector `φ_i` for `fig3Graph` at `α = 1`, `r = 0`
(scaled by `20` as
`[0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302, 330, 330, 330, 330]`). -/
noncomputable def fig3ExactPhase (v : Fin 20) : ℝ :=
  (([0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302,
      330, 330, 330, 330] : List ℕ).getD v.1 0 : ℝ) / 20

theorem fig3ExactPhase_def (v : Fin 20) :
    fig3ExactPhase v =
      (([0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302,
          330, 330, 330, 330] : List ℕ).getD v.1 0 : ℝ) / 20 := by
  rfl

private def fig3ExactPhaseNum (v : Fin 20) : ℕ :=
  ([0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302,
      330, 330, 330, 330] : List ℕ).getD v.1 0

private lemma fig3ExactPhase_eq_num_div (v : Fin 20) :
    fig3ExactPhase v = (fig3ExactPhaseNum v : ℝ) / 20 := by
  rfl

/-- Exact reduced steady-state phase vector `reducedPhase fig3Graph 1 0`. -/
theorem fig3Graph_reducedPhase_eq :
    reducedPhase fig3Graph 1 0 = fig3ExactPhase := by
  have hnat : ∀ i : Fin 20,
      fig3Graph.degree i * fig3ExactPhaseNum i + 20 * fig3Graph.degree i =
        48 + ∑ x : Fin 20, if fig3Graph.Adj i x then fig3ExactPhaseNum x else 0 := by
    decide
  have hnbr (u : Fin 20) : ∑ x ∈ fig3Graph.neighborFinset u, fig3ExactPhase x =
      ∑ x : Fin 20, if fig3Graph.Adj u x then fig3ExactPhase x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  have hL : fig3Graph.lapMatrix ℝ *ᵥ fig3ExactPhase =
      fun i : Fin 20 ↦ 1 * (avgDegree fig3Graph - (fig3Graph.degree i : ℝ)) := by
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply, fig3Graph_avgDegree, one_mul, hnbr i]
    have hreal :
        (fig3Graph.degree i : ℝ) * (fig3ExactPhaseNum i : ℝ) + 20 * (fig3Graph.degree i : ℝ) =
          48 + ∑ x : Fin 20, if fig3Graph.Adj i x then (fig3ExactPhaseNum x : ℝ) else 0 := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) (hnat i)
      push_cast [apply_ite (Nat.cast : ℕ → ℝ)] at hcast
      exact hcast
    have hsum_div :
        (∑ x : Fin 20, if fig3Graph.Adj i x then fig3ExactPhase x else 0) =
          (∑ x : Fin 20, if fig3Graph.Adj i x then (fig3ExactPhaseNum x : ℝ) else 0) / 20 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · rfl
      · simp
    rw [hsum_div, fig3ExactPhase_eq_num_div i]
    linarith
  ext v
  have hsub := steadyState_sub_ref_eq_reducedPhase fig3Graph_connected hL 0 v
  have h0 : fig3ExactPhase 0 = 0 := by simp [fig3ExactPhase_def]
  rw [h0, sub_zero] at hsub
  exact hsub.symm

private lemma fig3ExactPhase_eq_iff (u v : Fin 20) :
    fig3ExactPhase u = fig3ExactPhase v ↔ fig3OrbitIdx u = fig3OrbitIdx v := by
  have hcast : fig3ExactPhase u = fig3ExactPhase v ↔
      fig3ExactPhaseNum u = fig3ExactPhaseNum v := by
    simp only [fig3ExactPhase_def, fig3ExactPhaseNum]
    constructor
    · intro h
      have hmul : (([0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302,
          330, 330, 330, 330] : List ℕ).getD u.1 0 : ℝ) =
          (([0, 0, 0, 12, 80, 107, 107, 126, 242, 286, 314, 314, 286, 314, 314, 302,
          330, 330, 330, 330] : List ℕ).getD v.1 0 : ℝ) := by linarith
      exact Nat.cast_injective hmul
    · intro h
      rw [h]
  have hdec : ∀ a b : Fin 20, fig3ExactPhaseNum a = fig3ExactPhaseNum b ↔
      fig3OrbitIdx a = fig3OrbitIdx b := by decide
  exact hcast.trans (hdec u v)

/-- **Section 2 (`sec:Symmetries`)**: two vertices of `fig3Graph` lie in the same `Aut(fig3Graph)`
orbit if and only if they have the same `fig3OrbitIdx` (`10` orbits total). -/
theorem fig3Graph_sameOrbit_iff (u v : Fin 20) :
    SameOrbit fig3Graph u v ↔ fig3OrbitIdx u = fig3OrbitIdx v := by
  refine ⟨fun horb ↦ ?_, fig3Graph_sameOrbit_of_orbitIdx_eq⟩
  have hφ := reducedPhase_eq_of_sameOrbit fig3Graph_connected 1 0 horb
  rw [fig3Graph_reducedPhase_eq] at hφ
  exact (fig3ExactPhase_eq_iff u v).mp hφ

/-- **Section 2 (`sec:Symmetries`, Eq. 3)**: the asymmetric fixed-point core `V₀` of `fig3Graph`
consists precisely of the five singleton-orbit nodes `{3, 4, 7, 8, 15}`. -/
theorem fig3Graph_mem_fixedCore_iff (v : Fin 20) :
    v ∈ fixedCore fig3Graph ↔ v = 3 ∨ v = 4 ∨ v = 7 ∨ v = 8 ∨ v = 15 := by
  rw [mem_fixedCore_iff]
  constructor
  · intro hv
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h3, h4, h7, h8, h15⟩
    have hex : ∃ w : Fin 20, w ≠ v ∧ fig3OrbitIdx w = fig3OrbitIdx v := by
      fin_cases v <;> simp at h3 h4 h7 h8 h15
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨12, by decide, rfl⟩
      · exact ⟨11, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
      · exact ⟨9, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
      · exact ⟨10, by decide, rfl⟩
      · exact ⟨17, by decide, rfl⟩
      · exact ⟨16, by decide, rfl⟩
      · exact ⟨16, by decide, rfl⟩
      · exact ⟨16, by decide, rfl⟩
    obtain ⟨w, hwne, horb⟩ := hex
    obtain ⟨σ, hσ⟩ := (sameOrbit_iff _).mp ((fig3Graph_sameOrbit_iff v w).mpr horb.symm)
    exact hwne (hσ ▸ hv σ)
  · intro hv σ
    have horb : SameOrbit fig3Graph v (σ v) := (sameOrbit_iff _).mpr ⟨σ, rfl⟩
    have hidx := (fig3Graph_sameOrbit_iff v (σ v)).mp horb
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · have h : ∀ x : Fin 20, fig3OrbitIdx x = fig3OrbitIdx 3 → x = 3 := by decide
      exact h (σ 3) hidx.symm
    · have h : ∀ x : Fin 20, fig3OrbitIdx x = fig3OrbitIdx 4 → x = 4 := by decide
      exact h (σ 4) hidx.symm
    · have h : ∀ x : Fin 20, fig3OrbitIdx x = fig3OrbitIdx 7 → x = 7 := by decide
      exact h (σ 7) hidx.symm
    · have h : ∀ x : Fin 20, fig3OrbitIdx x = fig3OrbitIdx 8 → x = 8 := by decide
      exact h (σ 8) hidx.symm
    · have h : ∀ x : Fin 20, fig3OrbitIdx x = fig3OrbitIdx 15 → x = 15 := by decide
      exact h (σ 15) hidx.symm

/-- **Subsection 2.1 (`fig:structureQ`)**: the 10-cluster equitable partition of `fig3Graph`
indexed by `Fin 10`, with cluster sizes `n = (4, 2, 4, 2, 3, 1, 1, 1, 1, 1)` and intra-cluster
degrees `s = (0, 0, 0, 0, 2, 0, 0, 0, 0, 0)`. -/
def fig3EquitablePartition : EquitablePartition fig3Graph (Fin 10) where
  cluster := fig3OrbitIdx
  surjective i := by
    fin_cases i
    · exact ⟨10, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨16, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨15, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
  weight i j :=
    (Finset.univ.filter fun w : Fin 20 ↦
      fig3Graph.Adj
        (match i with
        | 0 => 10 | 1 => 9 | 2 => 16 | 3 => 5 | 4 => 0
        | 5 => 8 | 6 => 15 | 7 => 7 | 8 => 4 | 9 => 3) w ∧
      fig3OrbitIdx w = j).card
  degree_cluster_eq i j v hv := by
    have hset : ({w : Fin 20 | fig3Graph.Adj v w ∧ fig3OrbitIdx w = j} : Set (Fin 20)) =
        ↑(Finset.univ.filter fun w : Fin 20 ↦ fig3Graph.Adj v w ∧ fig3OrbitIdx w = j) := by
      ext w
      simp
    rw [hset, Set.ncard_coe_finset]
    have hdec : ∀ (a b : Fin 10) (x : Fin 20), fig3OrbitIdx x = a →
        (Finset.univ.filter fun w : Fin 20 ↦ fig3Graph.Adj x w ∧ fig3OrbitIdx w = b).card =
          (Finset.univ.filter fun w : Fin 20 ↦
            fig3Graph.Adj
              (match a with
              | 0 => 10 | 1 => 9 | 2 => 16 | 3 => 5 | 4 => 0
              | 5 => 8 | 6 => 15 | 7 => 7 | 8 => 4 | 9 => 3) w ∧
            fig3OrbitIdx w = b).card := by decide
    exact hdec i j v hv

theorem fig3EquitablePartition_partSize (i : Fin 10) :
    fig3EquitablePartition.partSize i = ([4, 2, 4, 2, 3, 1, 1, 1, 1, 1].getD i.1 0) := by
  have hset : fig3EquitablePartition.clusterSet i =
      ↑(Finset.univ.filter fun v : Fin 20 ↦ fig3OrbitIdx v = i) := by
    ext v
    simp [EquitablePartition.mem_clusterSet, fig3EquitablePartition]
  rw [EquitablePartition.partSize_def, hset, Set.ncard_coe_finset]
  clear hset
  revert i; decide

theorem fig3EquitablePartition_intraDeg (i : Fin 10) :
    fig3EquitablePartition.intraDeg i = ([0, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD i.1 0) := by
  rw [EquitablePartition.intraDeg_def]
  fin_cases i <;> decide

/-- Exact `[0, π]`-scaled steady-state phase
`canonicalScaledPhase fig3Graph 0 v = (2 / 33) π φ_v`. -/
theorem fig3Graph_canonicalScaledPhase_eq (v : Fin 20) :
    canonicalScaledPhase fig3Graph 0 v = (2 / 33 : ℝ) * Real.pi * fig3ExactPhase v := by
  rw [canonicalScaledPhase_apply, scaledPhase_apply, fig3Graph_reducedPhase_eq]
  have hinf : Finset.univ.inf' Finset.univ_nonempty fig3ExactPhase = 0 := by
    apply le_antisymm
    · exact (Finset.inf'_le fig3ExactPhase (Finset.mem_univ 0)).trans_eq
        (by simp [fig3ExactPhase_def])
    · refine Finset.le_inf' _ _ fun w _ ↦ ?_
      fin_cases w <;> simp [fig3ExactPhase_def] <;> norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty fig3ExactPhase = 33 / 2 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun w _ ↦ ?_
      fin_cases w <;> simp [fig3ExactPhase_def] <;> norm_num
    · exact (by simp [fig3ExactPhase_def]; norm_num : (33 / 2 : ℝ) ≤ fig3ExactPhase 16).trans
        (Finset.le_sup' fig3ExactPhase (Finset.mem_univ 16))
  rw [hinf, hsup, sub_zero, sub_zero]
  ring

/-- The 20 printed scaled phase values from Section 2.2, Eq. (14). -/
noncomputable def fig3PrintedScaledPhase (v : Fin 20) : ℝ :=
  (([0, 0, 0, 11, 76, 102, 102, 120, 230, 272, 299, 299, 272, 299, 299, 288,
      314, 314, 314, 314] : List ℕ).getD v.1 0 : ℝ) / 100

/-- **Section 2.2 (Eq. 14, Fig. 3(b))**: every canonical scaled phase of `fig3Graph` matches the
printed two-decimal value in Eq. (14) to within `0.01`. -/
theorem fig3Graph_scaledPhase_approx_eq14 (v : Fin 20) :
    |canonicalScaledPhase fig3Graph 0 v - fig3PrintedScaledPhase v| < 1 / 100 ∧
      canonicalScaledPhase fig3Graph 0 v ∈ Set.Icc 0 Real.pi := by
  refine ⟨?_, canonicalScaledPhase_mem_Icc fig3Graph 0 v⟩
  rw [fig3Graph_canonicalScaledPhase_eq, abs_lt]
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  fin_cases v
  all_goals
    simp only [fig3ExactPhase_def, fig3PrintedScaledPhase, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.cast_ofNat, Nat.cast_zero]
    constructor <;> linarith

/-- **Section 4 (`fig:structureDual`(b))**: the binarized dual network `ℋ_ℬ` of `fig3Graph` at
threshold `1` connects distinct vertices if and only if they belong to the same `Aut(fig3Graph)`
orbit (recovering the exact 10 symmetric clusters). -/
theorem fig3Graph_binarizedDualGraph_one_adj_iff (u v : Fin 20) :
    (binarizedDualGraph (canonicalScaledPhase fig3Graph 0) 1).Adj u v ↔
      u ≠ v ∧ SameOrbit fig3Graph u v := by
  rw [binarizedDualGraph_one_adj_iff, fig3Graph_sameOrbit_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [fig3Graph_canonicalScaledPhase_eq, fig3Graph_canonicalScaledPhase_eq]
  have hpi : (2 / 33 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_right_inj' hpi]
  exact fig3ExactPhase_eq_iff u v

/-- Exact rational dual degree centralities of `fig3Graph` (`6270`-ths):
`[2146, 2146, 2146, 2314, 3130, 3400, 3400, 3514, 3978, 4066, 3986, 3986, 4066, 3986, 3986,
  4034, 3794, 3794, 3794, 3794] / 6270`. -/
noncomputable def fig3ExactDualDegree (v : Fin 20) : ℝ :=
  (([2146, 2146, 2146, 2314, 3130, 3400, 3400, 3514, 3978, 4066, 3986, 3986, 4066, 3986, 3986,
      4034, 3794, 3794, 3794, 3794] : List ℕ).getD v.1 0 : ℝ) / 6270

/-- Exact formula for `dualDegreeCentrality (canonicalScaledPhase fig3Graph 0)` on `fig3Graph`. -/
theorem fig3Graph_dualDegreeCentrality_eq (v : Fin 20) :
    dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) v = fig3ExactDualDegree v := by
  rw [dualDegreeCentrality_eq_sum_sub_one]
  have hw (i j : Fin 20) :
      dualWeight (canonicalScaledPhase fig3Graph 0) i j =
        1 - (2 / 33 : ℝ) * |fig3ExactPhase i - fig3ExactPhase j| := by
    rw [dualWeight_apply, phaseDiff_apply, fig3Graph_canonicalScaledPhase_eq,
      fig3Graph_canonicalScaledPhase_eq, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2 / 33) Real.pi_pos)]
    field_simp [Real.pi_ne_zero]
  simp_rw [hw]
  have hcard : ((20 - 1 : ℕ) : ℝ) = 19 := by norm_num
  rw [Fintype.card_fin, hcard]
  fin_cases v
  all_goals
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      fig3ExactPhase_def, fig3ExactDualDegree, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.cast_ofNat, Nat.cast_zero]
    norm_num

/-- The 20 printed three-decimal dual degree centrality values from Section 4.1, Table 1. -/
noncomputable def fig3TableDegreeCentrality (v : Fin 20) : ℝ :=
  (([342, 342, 342, 369, 499, 542, 542, 560, 634, 648, 636, 636, 648, 636, 636, 643,
      605, 605, 605, 605] : List ℕ).getD v.1 0 : ℝ) / 1000

/-- **Section 4.1 (Table 1, Fig. 14)**: every dual degree centrality of `fig3Graph` matches Table 1
to all three printed decimal places (`< 0.001`), with nodes `9` and `12` maximal (`2033 / 3135`)
and nodes `0, 1, 2` minimal (`113 / 330`). -/
theorem fig3Graph_dualDegreeCentrality_approx_table1 (v : Fin 20) :
    |dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) v - fig3TableDegreeCentrality v| <
        1 / 1000 ∧
      dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) 0 ≤
        dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) v ∧
      dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) v ≤
        dualDegreeCentrality (canonicalScaledPhase fig3Graph 0) 9 := by
  rw [fig3Graph_dualDegreeCentrality_eq, fig3Graph_dualDegreeCentrality_eq,
    fig3Graph_dualDegreeCentrality_eq, abs_lt]
  fin_cases v
  all_goals
    simp only [fig3ExactDualDegree, fig3TableDegreeCentrality, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Nat.cast_ofNat]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

end Benchmark20

end Papers.arxiv_2109_00413
