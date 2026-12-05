module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03872.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multicommodity Flow (F0L), Bellman Distance Equations, and Integral-Distance MILP (F1L)

Formalizes Sections 4.2.1–4.2.2 (`sect_flow`, `sect_f1l`, Problems F0L and F1L, Eqs. (10a)–(10g),
Eq. (11), Eqs. (12a)–(12j), Proposition 3, and the connected-graph and weighted-edge remarks) of
Veremyev and Goubko (`arXiv:2101.03872v1`).

## Main declarations

- **Problem F0L**: `f0lObj`, `f0lObj_def`, `commCost_eq_two_mul_sum_lt`,
  `sum_ne_eq_f0lObj_of_rev_symm`, `IsF0LFeasible`, `isF0LFeasible_def`, `isF0LFeasible_iff`,
  `IsF0LFeasible.symm_x`, `IsF0LFeasible.bin_x`, `IsF0LFeasible.deg_x`, `IsF0LFeasible.flow_le_one`,
  `IsF0LOptimal`, `isF0LOptimal_def`, `isF0LOptimal_iff`, `IsF0LFeasible.reachable`,
  `IsF0LFeasible.connected`, `IsF0LFeasible.dist_le_sum_flow`,
  `IsF0LFeasible.reachable_and_dist_le_flow`, `IsF0LFeasible.commCost_le_f0lObj`,
  `isF0LFeasible_of_connected`, `f0l_validity_connected`, `f0l_validity_forall`,
  `f0l_validity_exists`.
- **Bellman equations**: `connected_exists_neighbor_dist_add_one`, `connected_dist_eq_bellman`,
  `eq_dist_of_bellman`, `eq_bellman_printed_counterexample`.
- **Problem F1L & Proposition 3**: `f1lObj`, `f1lObj_def`, `f1lObj_dist_eq_commCost`,
  `IsF1LRelaxedFeasible`, `isF1LRelaxedFeasible_def`, `isF1LRelaxedFeasible_iff`,
  `IsF1LRelaxedFeasible.symm_x`, `IsF1LRelaxedFeasible.bin_x`, `IsF1LRelaxedFeasible.deg_x`,
  `IsF1LIntFeasible`, `isF1LIntFeasible_def`, `isF1LIntFeasible_iff`, `IsF1LIntFeasible.toRelaxed`,
  `IsF1LRelaxedOptimal`, `isF1LRelaxedOptimal_def`, `isF1LRelaxedOptimal_iff`, `IsF1LIntOptimal`,
  `isF1LIntOptimal_def`, `isF1LIntOptimal_iff`, `IsF1LRelaxedFeasible.connected`,
  `IsF1LRelaxedFeasible.dist_le_D`, `IsF1LRelaxedFeasible.commCost_le_f1lObj`,
  `IsF1LRelaxedFeasible.eq_dist_of_f1lObj_eq_commCost`, `isF1LIntFeasible_of_connected`,
  `prop_f1l_relaxed_connected`, `prop_f1l_int_connected`, `prop_f1l_relaxed`, `prop_f1l_int`,
  `prop_f1l_exists`, `prop_f1l_relaxed_eq_dist_of_pos`, `prop_f1l_int_eq_dist_of_pos`.
- **Errata counterexamples & intended-domain witness**: `f0l_printed_upper_only_counterexample`,
  `f1lPrintedGraph`, `f1lPrintedGraph_def`, `f1lPrintedGraph_adj`,
  `instDecidableRelF1LPrintedGraphAdj`, `f1l_printed_domain_counterexample`,
  `weighted_f1l_printed_lb_counterexample`, `pathGraph_three_f0l_f1l_witness`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`): ``, ``–`` (Problem F0L,
Eqs. (10a)–(10g)); `` (Eq. (11)); ``,
``–`` and `` (Problem F1L in Eqs. (12a)–(12j),
Proposition 3, continuous relaxation, Conclusion bullet 1); and weighted-edge remark Eq. `(12c)'`
(lines 590–594).

## Formalization Notes

- ``–`` (Problem F0L, Eqs. (10a)–(10g), lines 516–524 of
  `arXiv:2101.03872v1`) writes the objective over all `s ≠ t` without a factor of `2`, while
  Eqs. (10b)–(10e) and (10g) constrain `u^{st}_{ij}` only for `s < t`; on `K₂` with `d = (1, 1)` and
  unit off-diagonal `μ`, setting `u^{st}_{ij} = 0` for `s > t` gives objective `1 ≠ 2 = commCost`
  (`f0l_printed_upper_only_counterexample`). Doubling the `s < t` sum (`f0lObj`) or imposing
  reverse-commodity symmetry `u^{ts}_{ji} = u^{st}_{ij}` (`sum_ne_eq_f0lObj_of_rev_symm`) restores
  exact equivalence.
- `` (Eq. (11), lines 534 & 538 of `arXiv:2101.03872v1`) prints `d_{ik}(T)`
  instead of `d_{kj}(T)`; on `pathGraph 4` this evaluates to `2 ≠ 3 = d_{03}`
  (`eq_bellman_printed_counterexample`), whereas the repaired recursion uniquely characterizes
  `H.dist` (`connected_dist_eq_bellman`, `eq_dist_of_bellman`).
- `` (Eq. (12i), line 562 of `arXiv:2101.03872v1`) restricts `d_{ij} = d_{ji}` to
  `(i, j) ∈ E_s`; on `K₄ \ {0—1}` with `d = (1, 1, 2, 2)` and `μ ≡ 1`, `d_{10}` is unconstrained
  and drives `f1lObj` arbitrarily low (`f1l_printed_domain_counterexample`).
- The weighted-edge remark (Eq. `(12c)'`, lines 590–594 of `arXiv:2101.03872v1`) omits
  `d_{ij} ≥ t_{ij} x_{ij}`, allowing `d_{01} = 1 < 2 = t_{01}` on `K₂`
  (`weighted_f1l_printed_lb_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

private lemma sum_neighbor_swap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V → V → ℝ) (hcut : ∀ i ∈ S, ∀ j ∉ S, G.Adj i j → f i j = 0 ∧ f j i = 0) :
    ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f i j = ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, f j i := by
  classical
  have hred : ∀ g : V → V → ℝ, (∀ i ∈ S, ∀ j ∉ S, G.Adj i j → g i j = 0) →
      ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, g i j =
        ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then g i j else 0 := fun g hg ↦
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show ∑ j ∈ G.neighborFinset i, g i j = ∑ j : V, if G.Adj i j then g i j else 0 from by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [G.mem_neighborFinset],
        ← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS; split_ifs with hadj; exacts [hg i hi j hjS hadj, rfl]
  rw [hred f (fun i hi j hj h ↦ (hcut i hi j hj h).1),
    hred (fun i j ↦ f j i) (fun i hi j hj h ↦ (hcut i hi j hj h).2), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [G.adj_comm]

private lemma graphOfBin_ncard_eq_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} {x : V → V → ℝ}
    (hsym : ∀ i j, G.Adj i j → x i j = x j i) (hbin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1)
    (hdeg : ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) (v : V) :
    ((graphOfBin G x hsym).neighborSet v).ncard = d v := by
  have h1 := ncard_neighborSet_graphOfBin_eq_sum G x hsym hbin v
  rw [hdeg v] at h1; exact_mod_cast h1

private lemma graphOfBin_isAdmissibleTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : V → ℕ} (harb : IsArborescent d) {x : V → V → ℝ}
    (hsym : ∀ i j, G.Adj i j → x i j = x j i) (hbin : ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1)
    (hdeg : ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ))
    (hconn : (graphOfBin G x hsym).Connected) : IsAdmissibleTree G d (graphOfBin G x hsym) := by
  classical
  have hncard := graphOfBin_ncard_eq_deg hsym hbin hdeg
  have hdeg' : ∀ v, (graphOfBin G x hsym).degree v = d v := fun v ↦ by
    rw [← (graphOfBin G x hsym).ncard_neighborSet, hncard v]
  exact ⟨graphOfBin_le G x hsym, isTree_of_connected_of_isArborescent hconn
    (by simpa only [isArborescent_iff, hdeg'] using harb), hncard⟩

private lemma exists_optimalTree_of_exists_admissible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {d : V → ℕ} (μ : V → V → ℝ)
    (hex : ∃ T : SimpleGraph V, IsAdmissibleTree G d T) :
    ∃ T : SimpleGraph V, IsOptimalTree G d μ T := by
  classical
  obtain ⟨T₀, hT₀⟩ := hex
  let S : Finset (SimpleGraph V) := (Set.toFinite {T | IsAdmissibleTree G d T}).toFinset
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image S (commCost μ)
    ⟨T₀, (Set.Finite.mem_toFinset _).mpr hT₀⟩
  exact ⟨T, (Set.Finite.mem_toFinset _).mp hT_mem,
    fun T' hT' ↦ hT_min T' ((Set.Finite.mem_toFinset _).mpr hT')⟩

private lemma exists_min_bad {V : Type*} [Finite V] (D : V → V → ℝ) (P : V → V → Prop)
    (hP_refl : ∀ v, P v v) (hbad : ∃ a b, ¬P a b) :
    ∃ i j, i ≠ j ∧ ¬P i j ∧ ∀ x y, D x y < D i j → P x y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨a, b, hab⟩ := hbad
  let S : Finset (V × V) := Finset.univ.filter (fun q ↦ ¬P q.1 q.2)
  obtain ⟨⟨u, v⟩, huv_mem, huv_min⟩ := Finset.exists_min_image S (fun q ↦ D q.1 q.2)
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have huv_bad : ¬P u v := (Finset.mem_filter.mp huv_mem).2
  refine ⟨u, v, fun hEq ↦ huv_bad (hEq ▸ hP_refl u), huv_bad, fun x y hlt ↦ ?_⟩
  by_contra hxy; have := huv_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩); linarith

private lemma exists_min_bad_lt {V : Type*} [Finite V] [LinearOrder V] (D : V → V → ℝ)
    (P : V → V → Prop) (hP_refl : ∀ v, P v v) (hP_symm : ∀ u v, u ≠ v → P u v → P v u)
    (hD_symm : ∀ u v, u ≠ v → D u v = D v u) (hbad : ∃ a b, ¬P a b) :
    ∃ i j, i < j ∧ ¬P i j ∧ ∀ x y, D x y < D i j → P x y := by
  obtain ⟨u, v, huv_ne, huv_bad, hmin⟩ := exists_min_bad D P hP_refl hbad
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · exact ⟨u, v, hlt, huv_bad, hmin⟩
  · refine ⟨v, u, hgt, fun h ↦ huv_bad (hP_symm v u huv_ne.symm h), ?_⟩
    rw [hD_symm v u huv_ne.symm]; exact hmin

/-! ### 1. Problem F0L — Multicommodity Flow Formulation -/

section F0L

/-- When off-diagonal weights `μ` are symmetric, `commCost μ T` equals twice the upper-triangular
sum over ordered pairs `s < t`. -/
theorem commCost_eq_two_mul_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    {μ : V → V → ℝ} (hμ_symm : ∀ s t, s ≠ t → μ s t = μ t s) (T : SimpleGraph V) :
    commCost μ T = 2 * ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ s < t),
      μ s t * (T.dist s t : ℝ) := by
  let f : V → V → ℝ := fun s t ↦ μ s t * (T.dist s t : ℝ)
  have hsplit : ∀ s : V, ∑ t ∈ Finset.univ.erase s, f s t =
      (∑ t ∈ Finset.univ.filter (fun t ↦ s < t), f s t) +
      (∑ t ∈ Finset.univ.filter (fun t ↦ t < s), f s t) := fun s ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1; ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ⟨fun hne ↦ lt_or_gt_of_ne hne.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hlower : ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ t < s), f s t =
      ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ s < t), f s t := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hlt
    · simp only [f, hμ_symm t s (ne_of_gt hlt), T.dist_comm]
    · rfl
  rw [commCost_def]; change ∑ s : V, ∑ t ∈ Finset.univ.erase s, f s t = _
  simp_rw [hsplit, Finset.sum_add_distrib, hlower, two_mul]; rfl

section F0LDefs

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : V → ℕ) (μ : V → V → ℝ) (x : V → V → ℝ) (u : V → V → V → V → ℝ)

/-- Multicommodity flow objective of Problem `F0L`. -/
def f0lObj : ℝ :=
  2 * ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ s < t),
    μ s t * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j

theorem f0lObj_def : f0lObj G μ u = 2 * ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ s < t),
    μ s t * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j := rfl

/-- Feasibility predicate for the multicommodity flow MILP `F0L`. -/
def IsF0LFeasible : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
    (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ ∀ s t, s < t →
      (1 ≤ ∑ j ∈ G.neighborFinset s, u s t s j - ∑ i ∈ G.neighborFinset s, u s t i s) ∧
      (1 ≤ ∑ i ∈ G.neighborFinset t, u s t i t - ∑ j ∈ G.neighborFinset t, u s t t j) ∧
      (∀ i, i ≠ s → i ≠ t → ∑ j ∈ G.neighborFinset i, (u s t i j - u s t j i) = 0) ∧
      (∀ i j, G.Adj i j → 0 ≤ u s t i j ∧ u s t i j ≤ x i j)

theorem isF0LFeasible_def : IsF0LFeasible G d x u =
    ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ ∀ s t, s < t →
        (1 ≤ ∑ j ∈ G.neighborFinset s, u s t s j - ∑ i ∈ G.neighborFinset s, u s t i s) ∧
        (1 ≤ ∑ i ∈ G.neighborFinset t, u s t i t - ∑ j ∈ G.neighborFinset t, u s t t j) ∧
        (∀ i, i ≠ s → i ≠ t → ∑ j ∈ G.neighborFinset i, (u s t i j - u s t j i) = 0) ∧
        (∀ i j, G.Adj i j → 0 ≤ u s t i j ∧ u s t i j ≤ x i j)) := rfl

@[simp, grind =]
theorem isF0LFeasible_iff : IsF0LFeasible G d x u ↔
    (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ ∀ s t, s < t →
        (1 ≤ ∑ j ∈ G.neighborFinset s, u s t s j - ∑ i ∈ G.neighborFinset s, u s t i s) ∧
        (1 ≤ ∑ i ∈ G.neighborFinset t, u s t i t - ∑ j ∈ G.neighborFinset t, u s t t j) ∧
        (∀ i, i ≠ s → i ≠ t → ∑ j ∈ G.neighborFinset i, (u s t i j - u s t j i) = 0) ∧
        (∀ i j, G.Adj i j → 0 ≤ u s t i j ∧ u s t i j ≤ x i j) := Iff.rfl

/-- Optimality predicate for Problem `F0L`. -/
def IsF0LOptimal : Prop :=
  IsF0LFeasible G d x u ∧ ∀ x' u', IsF0LFeasible G d x' u' → f0lObj G μ u ≤ f0lObj G μ u'

theorem isF0LOptimal_def : IsF0LOptimal G d μ x u = (IsF0LFeasible G d x u ∧
    ∀ x' u', IsF0LFeasible G d x' u' → f0lObj G μ u ≤ f0lObj G μ u') := rfl

@[simp, grind =]
theorem isF0LOptimal_iff : IsF0LOptimal G d μ x u ↔ IsF0LFeasible G d x u ∧
    ∀ x' u', IsF0LFeasible G d x' u' → f0lObj G μ u ≤ f0lObj G μ u' := Iff.rfl

end F0LDefs

/-- When off-diagonal requirement weights `μ` are symmetric and reverse-commodity flows satisfy
`u t s j i = u s t i j` on edges of `G` for all `s < t`, the full off-diagonal commodity sum over
`s ≠ t` equals the doubled upper-triangular objective `f0lObj G μ u`. -/
theorem sum_ne_eq_f0lObj_of_rev_symm {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : V → V → ℝ}
    (hμ_symm : ∀ s t, s ≠ t → μ s t = μ t s) {u : V → V → V → V → ℝ}
    (hu_rev : ∀ s t i j, s < t → G.Adj i j → u t s j i = u s t i j) :
    ∑ s : V, ∑ t ∈ Finset.univ.erase s,
        μ s t * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j =
      f0lObj G μ u := by
  let f : V → V → ℝ := fun s t ↦ μ s t * ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j
  have hsplit : ∀ s : V, ∑ t ∈ Finset.univ.erase s, f s t =
      (∑ t ∈ Finset.univ.filter (fun t ↦ s < t), f s t) +
      (∑ t ∈ Finset.univ.filter (fun t ↦ t < s), f s t) := fun s ↦ by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    congr 1; ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ⟨fun hne ↦ lt_or_gt_of_ne hne.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have hlower : ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ t < s), f s t =
      ∑ s : V, ∑ t ∈ Finset.univ.filter (fun t ↦ s < t), f s t := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hlt
    · simp only [f, hμ_symm t s (ne_of_gt hlt)]
      rw [sum_neighbor_swap G Finset.univ (u t s)
        (fun _ _ _ hj _ ↦ absurd (Finset.mem_univ _) hj)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
        hu_rev s t i j hlt ((G.mem_neighborFinset i j).mp hj)
    · rfl
  change ∑ s : V, ∑ t ∈ Finset.univ.erase s, f s t = _
  simp_rw [hsplit, Finset.sum_add_distrib, hlower, ← two_mul, f0lObj_def]; rfl

section F0LTheory

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : V → ℕ} {x : V → V → ℝ} {u : V → V → V → V → ℝ}

/-- Edge-variable symmetry extracted from `IsF0LFeasible`. -/
theorem IsF0LFeasible.symm_x (h : IsF0LFeasible G d x u) : ∀ i j, G.Adj i j → x i j = x j i :=
  fun i j hij ↦ (h.1 i j hij).1

/-- Edge-variable binarity extracted from `IsF0LFeasible`. -/
theorem IsF0LFeasible.bin_x (h : IsF0LFeasible G d x u) :
    ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1 := fun i j hij ↦ (h.1 i j hij).2

/-- Prescribed vertex-degree equations extracted from `IsF0LFeasible`. -/
theorem IsF0LFeasible.deg_x (h : IsF0LFeasible G d x u) :
    ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ) := h.2.1

/-- Every flow variable in an `F0L`-feasible solution is bounded above by `1`. -/
theorem IsF0LFeasible.flow_le_one (h : IsF0LFeasible G d x u) {s t i j : V} (hst : s < t)
    (hij : G.Adj i j) : u s t i j ≤ 1 := by
  have hux := ((h.2.2 s t hst).2.2.2 i j hij).2
  rcases h.bin_x i j hij with h0 | h1 <;> linarith

/-- Every pair of vertices is reachable in the active subgraph of any `F0L`-feasible solution. -/
theorem IsF0LFeasible.reachable (h : IsF0LFeasible G d x u) (s t : V) :
    (graphOfBin G x h.symm_x).Reachable s t := by
  classical
  set H := graphOfBin G x h.symm_x
  have hlt : ∀ a b : V, a < b → H.Reachable a b := fun a b hab ↦ by
    by_contra hnot
    let S : Finset V := Finset.univ.filter (fun v ↦ H.Reachable a v)
    have haS : a ∈ S := by simp [S]
    have hbS : b ∉ S := by simp [S, hnot]
    have hsw := sum_neighbor_swap G S (u a b) fun i hi j hj hij ↦ by
      have hna : ¬H.Adj i j := fun hadj ↦ hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (Finset.mem_filter.mp hi).2.trans hadj.reachable⟩)
      have hx0 : x i j = 0 := (h.bin_x i j hij).resolve_right fun h1 ↦ hna ⟨hij, h1⟩
      have hx0' : x j i = 0 := (h.symm_x i j hij).symm.trans hx0
      obtain ⟨h1a, h1b⟩ := (h.2.2 a b hab).2.2.2 i j hij
      obtain ⟨h2a, h2b⟩ := (h.2.2 a b hab).2.2.2 j i hij.symm
      exact ⟨by linarith, by linarith⟩
    have hzero : ∑ i ∈ S, ∑ j ∈ G.neighborFinset i, (u a b i j - u a b j i) = 0 := by
      simp_rw [Finset.sum_sub_distrib]; linarith
    rw [← Finset.add_sum_erase S _ haS] at hzero
    have hrest : ∑ i ∈ S.erase a, ∑ j ∈ G.neighborFinset i, (u a b i j - u a b j i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ (h.2.2 a b hab).2.2.1 i (Finset.mem_erase.mp hi).1
        (fun hEq ↦ hbS (hEq ▸ (Finset.mem_erase.mp hi).2))
    have hsrc := (h.2.2 a b hab).1; rw [Finset.sum_sub_distrib] at hzero; linarith
  rcases lt_trichotomy s t with h1 | rfl | h2
  exacts [hlt s t h1, Reachable.refl s, (hlt t s h2).symm]

/-- On any nonempty finite vertex set, the active subgraph of an `F0L`-feasible solution is
connected. -/
theorem IsF0LFeasible.connected [Nonempty V] (h : IsF0LFeasible G d x u) :
    (graphOfBin G x h.symm_x).Connected := SimpleGraph.Connected.mk h.reachable

/-- Potential-function distance lower bound for Problem `F0L`: for every `s < t`, the total arc
flow of commodity `(s, t)` is at least `H.dist s t` in the active subgraph. -/
theorem IsF0LFeasible.dist_le_sum_flow (h : IsF0LFeasible G d x u) {s t : V} (hst : s < t) :
    ((graphOfBin G x h.symm_x).dist s t : ℝ) ≤ ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j := by
  have : Nonempty V := ⟨s⟩; set H := graphOfBin G x h.symm_x
  have hconn : H.Connected := h.connected; let φ : V → ℝ := fun v ↦ (H.dist s v : ℝ)
  have hsum_le : ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j * (φ j - φ i) ≤
      ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hij : G.Adj i j := (G.mem_neighborFinset i j).mp hj
    obtain ⟨hu0, hux⟩ := (h.2.2 s t hst).2.2.2 i j hij
    rcases h.bin_x i j hij with hx0 | hx1
    · simp [show u s t i j = 0 by linarith]
    · have htri : (H.dist s j : ℝ) ≤ (H.dist s i : ℝ) + 1 := by
        have h1 := hconn.dist_triangle (u := s) (v := i) (w := j)
        rw [H.dist_eq_one_iff_adj.mpr ⟨hij, hx1⟩] at h1; exact_mod_cast h1
      have : φ j - φ i ≤ 1 := by simp only [φ]; linarith
      nlinarith
  have hswap := sum_neighbor_swap G Finset.univ (fun i j ↦ u s t i j * φ j)
    (fun _ _ _ hj _ ↦ absurd (Finset.mem_univ _) hj)
  have hpot : ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j * (φ j - φ i) =
      ∑ v : V, φ v * (∑ i ∈ G.neighborFinset v, u s t i v -
        ∑ j ∈ G.neighborFinset v, u s t v j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hswap]
    refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun v _ ↦ ?_ <;>
      (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hsingle : ∑ v : V, φ v * (∑ i ∈ G.neighborFinset v, u s t i v -
      ∑ j ∈ G.neighborFinset v, u s t v j) =
      φ t * (∑ i ∈ G.neighborFinset t, u s t i t - ∑ j ∈ G.neighborFinset t, u s t t j) := by
    refine Finset.sum_eq_single t (fun v _ hvt ↦ ?_) (fun ht ↦ absurd (Finset.mem_univ t) ht)
    by_cases hvs : v = s
    · simp [φ, hvs]
    · have hcons := (h.2.2 s t hst).2.2.1 v hvs hvt; rw [Finset.sum_sub_distrib] at hcons
      rw [show ∑ i ∈ G.neighborFinset v, u s t i v - ∑ j ∈ G.neighborFinset v, u s t v j = 0 by
        linarith, mul_zero]
  have hsink := (h.2.2 s t hst).2.1; have hφt : 0 ≤ φ t := Nat.cast_nonneg _; nlinarith

/-- Combined reachability and distance-lower-bound summary for any `F0L`-feasible solution. -/
theorem IsF0LFeasible.reachable_and_dist_le_flow (h : IsF0LFeasible G d x u) {s t : V}
    (hst : s < t) :
    (graphOfBin G x h.symm_x).Reachable s t ∧
      ((graphOfBin G x h.symm_x).dist s t : ℝ) ≤ ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j :=
  ⟨h.reachable s t, h.dist_le_sum_flow hst⟩

/-- For symmetric nonnegative weights `μ`, `commCost μ` of the active subgraph is bounded above by
`f0lObj G μ u`. -/
theorem IsF0LFeasible.commCost_le_f0lObj {μ : V → V → ℝ}
    (hμ : ∀ s t, s ≠ t → 0 ≤ μ s t ∧ μ s t = μ t s) (h : IsF0LFeasible G d x u) :
    commCost μ (graphOfBin G x h.symm_x) ≤ f0lObj G μ u := by
  rw [commCost_eq_two_mul_sum_lt (fun s t hne ↦ (hμ s t hne).2), f0lObj_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦ ?_)
    (by norm_num)
  have hst : s < t := (Finset.mem_filter.mp ht).2
  exact mul_le_mul_of_nonneg_left (h.dist_le_sum_flow hst) (hμ s t (ne_of_lt hst)).1

end F0LTheory

private def pathFlow {V : Type*} [DecidableEq V] {H : SimpleGraph V} {s t : V} (p : H.Walk s t)
    (i j : V) : ℝ :=
  if ∃ r : Fin p.length, p.getVert r.1 = i ∧ p.getVert (r.1 + 1) = j then 1 else 0

private lemma pathFlow_sum_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (m : ℕ) (idx₁ idx₂ : Fin m → V)
    (h1 : Function.Injective idx₁) (hf : ∀ w, (∃ r, idx₁ r = v ∧ idx₂ r = w) → G.Adj v w) :
    ∑ w ∈ G.neighborFinset v, (if ∃ r, idx₁ r = v ∧ idx₂ r = w then (1 : ℝ) else 0) =
      if ∃ r, idx₁ r = v then 1 else 0 := by
  split_ifs with hex
  · obtain ⟨r, hr⟩ := hex; rw [Finset.sum_eq_single (idx₂ r)]
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨r, hr, rfl⟩ hnot
    · intro w _ hne; simp only [ite_eq_right_iff, one_ne_zero]; rintro ⟨r', hr'1, hr'2⟩
      exact hne (hr'2.symm.trans (congrArg idx₂ (h1 (hr'1.trans hr.symm))))
    · exact fun hnot ↦ absurd ((G.mem_neighborFinset v _).mpr (hf _ ⟨r, hr, rfl⟩)) hnot
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero]; rintro ⟨r, hr, -⟩; exact hex ⟨r, hr⟩

section F0LValidity

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : V → ℕ}

/-- Shortest-path unit flow realization for Problem `F0L`: every connected spanning subgraph
`H ≤ G` with degrees `d` yields an `F0L`-feasible flow `(edgeInd H, u)` whose per-commodity total
flow equals `H.dist s t` for every `s < t`. -/
theorem isF0LFeasible_of_connected {H : SimpleGraph V} [DecidableRel H.Adj]
    (hle : H ≤ G) (hconn : H.Connected) (hdeg : ∀ v, H.degree v = d v) :
    ∃ u : V → V → V → V → ℝ, IsF0LFeasible G d (edgeInd H) u ∧
      ∀ s t, s < t → ∑ i : V, ∑ j ∈ G.neighborFinset i, u s t i j = (H.dist s t : ℝ) := by
  choose p hp hlen using fun s t : V ↦ hconn.exists_path_of_dist s t
  have hout_sum : ∀ s t v, ∑ j ∈ G.neighborFinset v, pathFlow (p s t) v j =
      if ∃ r : Fin (p s t).length, (p s t).getVert r.1 = v then 1 else 0 := fun s t v ↦
    pathFlow_sum_step v _ (fun r ↦ (p s t).getVert r.1) (fun r ↦ (p s t).getVert (r.1 + 1))
      (fun r₁ r₂ h ↦ Fin.ext <| (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) h)
      (fun _ ⟨r, hr1, hr2⟩ ↦ hle (by rw [← hr1, ← hr2]; exact (p s t).adj_getVert_succ r.2))
  have hin_sum : ∀ s t v, ∑ i ∈ G.neighborFinset v, pathFlow (p s t) i v =
      if ∃ r : Fin (p s t).length, (p s t).getVert (r.1 + 1) = v then 1 else 0 := fun s t v ↦ by
    simpa only [pathFlow, and_comm] using
      pathFlow_sum_step v _ (fun r ↦ (p s t).getVert (r.1 + 1)) (fun r ↦ (p s t).getVert r.1)
        (fun r₁ r₂ h ↦ Fin.ext <| by
          have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h; omega)
        (fun _ ⟨r, hr1, hr2⟩ ↦
          (hle (by rw [← hr2, ← hr1]; exact (p s t).adj_getVert_succ r.2)).symm)
  refine ⟨fun s t i j ↦ pathFlow (p s t) i j, ⟨fun i j _ ↦ ⟨edgeInd_symm H i j,
    edgeInd_eq_zero_or_one H i j⟩, fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], ?_⟩, ?_⟩
  · intro s t hst
    have hpos : 0 < (p s t).length := by rw [hlen s t]; exact hconn.pos_dist_of_ne (ne_of_lt hst)
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hout_sum, hin_sum]
      have hout : ∃ r : Fin (p s t).length, (p s t).getVert r.1 = s :=
        ⟨⟨0, hpos⟩, Walk.getVert_zero _⟩
      have hin : ¬∃ r : Fin (p s t).length, (p s t).getVert (r.1 + 1) = s := fun ⟨r, hr⟩ ↦ by
        have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]; omega) (hr.trans (Walk.getVert_zero _).symm); omega
      simp [hout, hin]
    · dsimp only; rw [hin_sum, hout_sum]
      have hin : ∃ r : Fin (p s t).length, (p s t).getVert (r.1 + 1) = t :=
        ⟨⟨(p s t).length - 1, by omega⟩, by
          rw [show (p s t).length - 1 + 1 = (p s t).length by omega, Walk.getVert_length]⟩
      have hout : ¬∃ r : Fin (p s t).length, (p s t).getVert r.1 = t := fun ⟨r, hr⟩ ↦ by
        have := (hp s t).getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
          (by rw [Set.mem_ofPred_eq]) (hr.trans (Walk.getVert_length _).symm); omega
      simp [hin, hout]
    · intro i his hit; dsimp only; rw [Finset.sum_sub_distrib, hout_sum, hin_sum]
      have hiff : (∃ r : Fin (p s t).length, (p s t).getVert r.1 = i) ↔
          (∃ r : Fin (p s t).length, (p s t).getVert (r.1 + 1) = i) :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.1 - 1, by omega⟩, by
          have : r.1 ≠ 0 := fun h0 ↦ his (by rw [← hr, h0, Walk.getVert_zero])
          rwa [show r.1 - 1 + 1 = r.1 by omega]⟩,
         fun ⟨r, hr⟩ ↦ ⟨⟨r.1 + 1, by
          have : r.1 + 1 ≠ (p s t).length := fun hl ↦ hit (by rw [← hr, hl, Walk.getVert_length])
          omega⟩, hr⟩⟩
      by_cases h1 : ∃ r : Fin (p s t).length, (p s t).getVert r.1 = i
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    · intro i j _; dsimp only [pathFlow]; split_ifs with hex
      · obtain ⟨r, hr1, hr2⟩ := hex
        rw [edgeInd_of_adj (by rw [← hr1, ← hr2]; exact (p s t).adj_getVert_succ r.2)]
        exact ⟨by norm_num, le_rfl⟩
      · rcases edgeInd_eq_zero_or_one H i j with hx0 | hx1 <;> constructor <;> linarith
  · intro s t _; dsimp only; simp_rw [hout_sum]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← hlen s t]; congr 1
    have hEq : Finset.univ.filter (fun i : V ↦ ∃ r : Fin (p s t).length, (p s t).getVert r.1 = i) =
        Finset.univ.image (fun r : Fin (p s t).length ↦ (p s t).getVert r.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hEq, Finset.card_image_of_injective _ fun r₁ r₂ h ↦ Fin.ext <| (hp s t).getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) h,
      Finset.card_univ, Fintype.card_fin]

private lemma exists_f0l_of_connected_obj {μ : V → V → ℝ}
    (hμ_symm : ∀ s t, s ≠ t → μ s t = μ t s) {H : SimpleGraph V}
    (hle : H ≤ G) (hconn : H.Connected) (hncard : ∀ v, (H.neighborSet v).ncard = d v) :
    ∃ (x : V → V → ℝ) (u : V → V → V → V → ℝ),
      IsF0LFeasible G d x u ∧ f0lObj G μ u = commCost μ H := by
  classical
  obtain ⟨u, hfeas, hflow⟩ := isF0LFeasible_of_connected hle hconn
    (fun v ↦ by rw [← H.ncard_neighborSet, hncard v])
  refine ⟨edgeInd H, u, hfeas, ?_⟩
  rw [f0lObj_def, commCost_eq_two_mul_sum_lt hμ_symm]; congr 1
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t ht ↦ by
    rw [hflow s t (Finset.mem_filter.mp ht).2]

/-- Connected-graph validity of Problem `F0L` (generalizing beyond trees to non-arborescent degree
sequences). -/
theorem f0l_validity_connected [Nonempty V] {μ : V → V → ℝ}
    (hμ : ∀ s t, s ≠ t → 0 ≤ μ s t ∧ μ s t = μ t s)
    {x : V → V → ℝ} {u : V → V → V → V → ℝ} (hopt : IsF0LOptimal G d μ x u) :
    let H := graphOfBin G x hopt.1.symm_x
    H ≤ G ∧ H.Connected ∧ (∀ v, (H.neighborSet v).ncard = d v) ∧ f0lObj G μ u = commCost μ H ∧
      ∀ H' : SimpleGraph V, H' ≤ G → H'.Connected → (∀ v, (H'.neighborSet v).ncard = d v) →
        commCost μ H ≤ commCost μ H' := by
  set H := graphOfBin G x hopt.1.symm_x
  have hncard := graphOfBin_ncard_eq_deg hopt.1.symm_x hopt.1.bin_x hopt.1.deg_x
  have hsym := fun s t hne ↦ (hμ s t hne).2
  obtain ⟨xH, uH, huH_feas, huH_obj⟩ :=
    exists_f0l_of_connected_obj hsym (graphOfBin_le G x hopt.1.symm_x) hopt.1.connected hncard
  have heq : f0lObj G μ u = commCost μ H :=
    le_antisymm (huH_obj ▸ hopt.2 xH uH huH_feas) (hopt.1.commCost_le_f0lObj hμ)
  refine ⟨graphOfBin_le G x hopt.1.symm_x, hopt.1.connected, hncard, heq,
    fun H' hle' hconn' hnc' ↦ ?_⟩
  obtain ⟨x', u', hu'_feas, hu'_obj⟩ := exists_f0l_of_connected_obj hsym hle' hconn' hnc'
  linarith [hopt.2 x' u' hu'_feas]

/-- Validity of Problem `F0L` for degree-constrained spanning trees: every optimal solution
`(x, u)` defines an optimal spanning tree `T* := graphOfBin G x ...` with matching cost. -/
theorem f0l_validity_forall [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hμ : ∀ s t, s ≠ t → 0 ≤ μ s t ∧ μ s t = μ t s)
    {x : V → V → ℝ} {u : V → V → V → V → ℝ} (hopt : IsF0LOptimal G d μ x u) :
    let T := graphOfBin G x hopt.1.symm_x
    IsOptimalTree G d μ T ∧ f0lObj G μ u = commCost μ T := by
  obtain ⟨-, hconn, -, heq, hmin⟩ := f0l_validity_connected hμ hopt
  exact ⟨⟨graphOfBin_isAdmissibleTree harb hopt.1.symm_x hopt.1.bin_x hopt.1.deg_x hconn,
    fun T' hT' ↦ hmin T' hT'.1 hT'.2.1.connected hT'.2.2⟩, heq⟩

/-- Existence of an `F0L`-optimal solution whenever an admissible spanning tree exists. -/
theorem f0l_validity_exists {μ : V → V → ℝ}
    (hμ : ∀ s t, s ≠ t → 0 ≤ μ s t ∧ μ s t = μ t s)
    (hex : ∃ T : SimpleGraph V, IsAdmissibleTree G d T) :
    ∃ (T : SimpleGraph V) (x : V → V → ℝ) (u : V → V → V → V → ℝ),
      IsOptimalTree G d μ T ∧ IsF0LOptimal G d μ x u ∧ f0lObj G μ u = commCost μ T := by
  obtain ⟨T, hT_opt⟩ := exists_optimalTree_of_exists_admissible μ hex
  have : Nonempty V := hT_opt.1.2.1.connected.nonempty
  obtain ⟨x, u, hfeas, hobj⟩ := exists_f0l_of_connected_obj (fun s t hne ↦ (hμ s t hne).2)
    hT_opt.1.1 hT_opt.1.2.1.connected hT_opt.1.2.2
  refine ⟨T, x, u, hT_opt, ⟨hfeas, fun x' u' hfeas' ↦ ?_⟩, hobj⟩
  linarith [hT_opt.2 _ (graphOfBin_isAdmissibleTree hT_opt.1.isArborescent hfeas'.symm_x
    hfeas'.bin_x hfeas'.deg_x hfeas'.connected), hfeas'.commCost_le_f0lObj hμ]

end F0LValidity

end F0L

/-! ### 2. Bellman Distance Equations -/

section Bellman

section BellmanGeneral

variable {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- In any finite connected graph `H`, every distinct pair `i ≠ j` admits a neighbor `k` of `i`
with `H.dist i j = 1 + H.dist k j`, and every neighbor `k` satisfies
`H.dist i j ≤ 1 + H.dist k j`. -/
theorem connected_exists_neighbor_dist_add_one (hconn : H.Connected) {i j : V} (hij : i ≠ j) :
    (∃ k ∈ H.neighborFinset i, H.dist i j = 1 + H.dist k j) ∧
      (∀ k ∈ H.neighborFinset i, H.dist i j ≤ 1 + H.dist k j) := by
  have hle_all : ∀ k ∈ H.neighborFinset i, H.dist i j ≤ 1 + H.dist k j := fun k hk ↦ by
    have h1 := hconn.dist_triangle (u := i) (v := k) (w := j)
    rwa [H.dist_eq_one_iff_adj.mpr ((H.mem_neighborFinset i k).mp hk)] at h1
  refine ⟨?_, hle_all⟩
  obtain ⟨p, -, hlen⟩ := hconn.exists_path_of_dist i j
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hij
  have hk_mem : p.snd ∈ H.neighborFinset i := (H.mem_neighborFinset i p.snd).mpr (p.adj_snd hnil)
  have h1 := hle_all p.snd hk_mem; have h2 := H.dist_le p.tail
  have h3 := p.length_tail_add_one hnil; exact ⟨p.snd, hk_mem, by omega⟩

/-- Bellman shortest-path distance characterization for any finite connected graph `H`: adjacent
vertices have distance `1`, and distinct non-adjacent vertices satisfy
`H.dist i j = 1 + min_{k ∈ N_H(i)} H.dist k j`. -/
theorem connected_dist_eq_bellman (hconn : H.Connected) {i j : V} (hij : i ≠ j) :
    (H.Adj i j → H.dist i j = 1) ∧
      (¬H.Adj i j → ∃ hne : (H.neighborFinset i).Nonempty,
        H.dist i j = 1 + (H.neighborFinset i).inf' hne (fun k ↦ H.dist k j)) := by
  obtain ⟨⟨k, hk_mem, hk_eq⟩, hle_all⟩ := connected_exists_neighbor_dist_add_one hconn hij
  refine ⟨fun hadj ↦ H.dist_eq_one_iff_adj.mpr hadj, fun _ ↦ ⟨⟨k, hk_mem⟩, ?_⟩⟩
  have hinf_le := Finset.inf'_le (fun w ↦ H.dist w j) hk_mem
  have hle_inf := (Finset.le_inf'_iff ⟨k, hk_mem⟩ (a := H.dist i j - 1)
    (f := fun w ↦ H.dist w j)).mpr fun w hw ↦ by have := hle_all w hw; omega
  have hpos := hconn.pos_dist_of_ne hij; omega

/-- Uniqueness of the Bellman distance system: any real matrix `D` vanishing on the diagonal,
equal to `1` on edges, and satisfying the repaired Bellman recursion on a finite connected graph
`H` equals `(H.dist i j : ℝ)` identically. -/
theorem eq_dist_of_bellman (hconn : H.Connected) {D : V → V → ℝ} (hdiag : ∀ i, D i i = 0)
    (hadj : ∀ i j, H.Adj i j → D i j = 1)
    (hbell : ∀ i j, i ≠ j → ¬H.Adj i j →
      (∃ k ∈ H.neighborFinset i, D i j = 1 + D k j) ∧
        ∀ k ∈ H.neighborFinset i, D i j ≤ 1 + D k j) :
    ∀ i j, D i j = (H.dist i j : ℝ) := by
  have hlb : ∀ i j, (H.dist i j : ℝ) ≤ D i j := by
    by_contra hnot; push Not at hnot
    obtain ⟨i, j, hne, hlt, hmin⟩ := exists_min_bad D (fun u v ↦ (H.dist u v : ℝ) ≤ D u v)
      (fun v ↦ by simp [hdiag]) (by obtain ⟨a, b, hab⟩ := hnot; exact ⟨a, b, not_le.mpr hab⟩)
    push Not at hlt
    have hna : ¬H.Adj i j := fun h ↦ by
      rw [hadj i j h, H.dist_eq_one_iff_adj.mpr h, Nat.cast_one] at hlt; exact lt_irrefl 1 hlt
    obtain ⟨k, hk_mem, hk_eq⟩ := (hbell i j hne hna).1
    have hkj_ge := hmin k j (by linarith)
    have htri : (H.dist i j : ℝ) ≤ 1 + (H.dist k j : ℝ) := by
      exact_mod_cast (connected_exists_neighbor_dist_add_one hconn hne).2 k hk_mem
    linarith
  have hub : ∀ n : ℕ, ∀ i j : V, H.dist i j = n → D i j ≤ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => intro i j h0; have hEq := hconn.dist_eq_zero_iff.mp h0; subst hEq; simp [hdiag]
    | succ m ih =>
      intro i j hm
      by_cases hadj_ij : H.Adj i j
      · have hm0 : m = 0 := by have := H.dist_eq_one_iff_adj.mpr hadj_ij; omega
        subst hm0; rw [hadj i j hadj_ij]; norm_num
      · have hne : i ≠ j := fun hEq ↦ by subst hEq; simp at hm
        obtain ⟨k, hk_mem, hk_eq⟩ := (connected_exists_neighbor_dist_add_one hconn hne).1
        have hdk := ih k j (by omega); have hstep := (hbell i j hne hadj_ij).2 k hk_mem
        push_cast; linarith
  exact fun i j ↦ le_antisymm (hub (H.dist i j) i j rfl) (hlb i j)

end BellmanGeneral

/-- Counterexample showing that replacing `d_{kj}` by `d_{ik}` in the Bellman recursion fails on
`pathGraph 4`: `(0, 3)` are non-adjacent at distance `3`, whereas `1 + min_{k ∈ N(0)} d_{0k} = 2`.
-/
theorem eq_bellman_printed_counterexample :
    (pathGraph 4).Connected ∧ ¬(pathGraph 4).Adj 0 3 ∧ (pathGraph 4).dist 0 3 = 3 ∧
      ∃ hne : ((pathGraph 4).neighborFinset 0).Nonempty,
        1 + ((pathGraph 4).neighborFinset 0).inf' hne (fun k ↦ (pathGraph 4).dist 0 k) = 2 ∧
        1 + ((pathGraph 4).neighborFinset 0).inf' hne (fun k ↦ (pathGraph 4).dist 0 k) ≠
          (pathGraph 4).dist 0 3 := by
  have hconn : (pathGraph 4).Connected := (isTree_pathGraph_add_one 3).connected
  have hdist : (pathGraph 4).dist 0 3 = 3 := by
    have hub : (pathGraph 4).dist 0 3 ≤ 3 :=
      ((pathGraph 4).dist_le (Walk.cons (by decide : (pathGraph 4).Adj 0 1)
        (Walk.cons (by decide : (pathGraph 4).Adj 1 2)
          (Walk.cons (by decide : (pathGraph 4).Adj 2 3) .nil)))).trans_eq rfl
    have hwalk : ∀ {u v : Fin 4} (p : (pathGraph 4).Walk u v), v.1 ≤ u.1 + p.length := fun p ↦ by
      induction p with
      | nil => omega
      | cons hadj _ ih => rw [pathGraph_adj] at hadj; rw [Walk.length_cons]; omega
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 3
    have hlb := hwalk p; simp only [Fin.val_zero, zero_add, hp] at hlb; omega
  have hN0 : (pathGraph 4).neighborFinset 0 = {1} := by decide
  have hne : ((pathGraph 4).neighborFinset 0).Nonempty := ⟨1, by rw [hN0]; simp⟩
  have hval : 1 + ((pathGraph 4).neighborFinset 0).inf' hne
      (fun k ↦ (pathGraph 4).dist 0 k) = 2 := by
    have hinf : ((pathGraph 4).neighborFinset 0).inf' hne (fun k ↦ (pathGraph 4).dist 0 k) =
        (pathGraph 4).dist 0 1 := by simp [hN0]
    rw [hinf, (pathGraph 4).dist_eq_one_iff_adj.mpr (by decide)]
  exact ⟨hconn, by decide, hdist, hne, hval, by omega⟩

end Bellman

/-! ### 3. Problem F1L and Proposition 3 -/

section F1L

/-- Objective function of Problem `F1L`. -/
def f1lObj {V : Type*} [Fintype V] [DecidableEq V] (μ D : V → V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D i j

theorem f1lObj_def {V : Type*} [Fintype V] [DecidableEq V] (μ D : V → V → ℝ) :
    f1lObj μ D = ∑ i : V, ∑ j ∈ Finset.univ.erase i, μ i j * D i j := rfl

/-- Evaluating `f1lObj μ` on the distance matrix of `T` recovers `commCost μ T`. -/
@[simp]
theorem f1lObj_dist_eq_commCost {V : Type*} [Fintype V] [DecidableEq V] (μ : V → V → ℝ)
    (T : SimpleGraph V) : f1lObj μ (fun i j ↦ (T.dist i j : ℝ)) = commCost μ T := rfl

section F1LDefs

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : V → ℕ) (L : ℕ) (M : ℝ) (μ : V → V → ℝ) (x D : V → V → ℝ) (y : V → V → V → ℝ)

/-- Feasibility predicate for continuously-relaxed Problem `F1L` (with continuous `D i j ∈ [1, L]`
and universal off-diagonal symmetry/bound domain `i ≠ j`). -/
def IsF1LRelaxedFeasible : Prop :=
  (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
    (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
    (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
    (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
    (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
    (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + 1 - M * (1 - y i k j) ≤ D i j)

theorem isF1LRelaxedFeasible_def : IsF1LRelaxedFeasible G d L M x D y =
    ((∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
      (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + 1 - M * (1 - y i k j) ≤ D i j)) := rfl

@[simp, grind =]
theorem isF1LRelaxedFeasible_iff : IsF1LRelaxedFeasible G d L M x D y ↔
    (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ (L : ℝ)) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j = 0 ∨ y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → y i k j ≤ x i k) ∧
      (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → D k j + 1 - M * (1 - y i k j) ≤ D i j) := Iff.rfl

/-- Feasibility predicate for integral Problem `F1L` (`D i j ∈ {1, ..., L}` for `i ≠ j`). -/
def IsF1LIntFeasible : Prop :=
  IsF1LRelaxedFeasible G d L M x D y ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)

theorem isF1LIntFeasible_def : IsF1LIntFeasible G d L M x D y = (IsF1LRelaxedFeasible G d L M x D y
    ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)) := rfl

@[simp, grind =]
theorem isF1LIntFeasible_iff : IsF1LIntFeasible G d L M x D y ↔ IsF1LRelaxedFeasible G d L M x D y
    ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ) := Iff.rfl

/-- Optimality predicate for the continuously-relaxed Problem `F1L`. -/
def IsF1LRelaxedOptimal : Prop :=
  IsF1LRelaxedFeasible G d L M x D y ∧
    ∀ x' D' y', IsF1LRelaxedFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D'

theorem isF1LRelaxedOptimal_def : IsF1LRelaxedOptimal G d L M μ x D y =
    (IsF1LRelaxedFeasible G d L M x D y ∧
      ∀ x' D' y', IsF1LRelaxedFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D') := rfl

@[simp, grind =]
theorem isF1LRelaxedOptimal_iff : IsF1LRelaxedOptimal G d L M μ x D y ↔
    IsF1LRelaxedFeasible G d L M x D y ∧
      ∀ x' D' y', IsF1LRelaxedFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D' := Iff.rfl

/-- Optimality predicate for the integral Problem `F1L`. -/
def IsF1LIntOptimal : Prop :=
  IsF1LIntFeasible G d L M x D y ∧
    ∀ x' D' y', IsF1LIntFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D'

theorem isF1LIntOptimal_def : IsF1LIntOptimal G d L M μ x D y = (IsF1LIntFeasible G d L M x D y ∧
    ∀ x' D' y', IsF1LIntFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D') := rfl

@[simp, grind =]
theorem isF1LIntOptimal_iff : IsF1LIntOptimal G d L M μ x D y ↔ IsF1LIntFeasible G d L M x D y ∧
    ∀ x' D' y', IsF1LIntFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D' := Iff.rfl

end F1LDefs

section F1LTheory

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : V → ℕ} {L : ℕ} {M : ℝ} {x D : V → V → ℝ} {y : V → V → V → ℝ}

/-- Edge-variable symmetry extracted from `IsF1LRelaxedFeasible`. -/
theorem IsF1LRelaxedFeasible.symm_x (h : IsF1LRelaxedFeasible G d L M x D y) :
    ∀ i j, G.Adj i j → x i j = x j i := fun i j hij ↦ (h.1 i j hij).1

/-- Edge-variable binarity extracted from `IsF1LRelaxedFeasible`. -/
theorem IsF1LRelaxedFeasible.bin_x (h : IsF1LRelaxedFeasible G d L M x D y) :
    ∀ i j, G.Adj i j → x i j = 0 ∨ x i j = 1 := fun i j hij ↦ (h.1 i j hij).2

/-- Prescribed vertex-degree equations extracted from `IsF1LRelaxedFeasible`. -/
theorem IsF1LRelaxedFeasible.deg_x (h : IsF1LRelaxedFeasible G d L M x D y) :
    ∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ) := h.2.1

/-- Every integral `F1L`-feasible solution is continuously relaxed `F1L`-feasible. -/
theorem IsF1LIntFeasible.toRelaxed (h : IsF1LIntFeasible G d L M x D y) :
    IsF1LRelaxedFeasible G d L M x D y := h.1

private lemma IsF1LRelaxedFeasible.exists_step (h : IsF1LRelaxedFeasible G d L M x D y) {i j : V}
    (hij : i < j) (hna : ¬(graphOfBin G x h.symm_x).Adj i j) :
    ∃ k : V, (graphOfBin G x h.symm_x).Adj i k ∧ D k j + 1 ≤ D i j := by
  have hsum : ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 := by
    by_cases hadj : G.Adj i j
    · have hx0 : x i j = 0 := (h.bin_x i j hadj).resolve_right fun h1 ↦ hna ⟨hadj, h1⟩
      rw [h.2.2.2.2.2.2.1 i j hij hadj, hx0]; norm_num
    · exact h.2.2.2.2.2.2.2.1 i j hij hadj
  have hne : ∑ k ∈ (G.neighborFinset i).erase j, y i k j ≠ 0 := by rw [hsum]; norm_num
  obtain ⟨k, hk_mem, hky_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
  have hik : G.Adj i k := (G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk_mem).2
  have hky1 : y i k j = 1 := (h.2.2.2.2.1 i j k hij hik hkj).resolve_left hky_ne
  have hxik1 : x i k = 1 := by
    have hle := h.2.2.2.2.2.1 i j k hij hik hkj; rcases h.bin_x i k hik with h0 | h1 <;> linarith
  have hbig := h.2.2.2.2.2.2.2.2 i j k hij hik hkj; rw [hky1] at hbig
  exact ⟨k, ⟨hik, hxik1⟩, by linarith⟩

/-- On any nonempty finite vertex set, every continuously-relaxed `F1L`-feasible solution defines
a connected active subgraph `graphOfBin G x h.symm_x`. -/
theorem IsF1LRelaxedFeasible.connected [Nonempty V] (h : IsF1LRelaxedFeasible G d L M x D y) :
    (graphOfBin G x h.symm_x).Connected := by
  set H := graphOfBin G x h.symm_x; refine SimpleGraph.Connected.mk ?_
  by_contra hnot; unfold SimpleGraph.Preconnected at hnot; push Not at hnot
  obtain ⟨i, j, hij, hnr, hmin⟩ := exists_min_bad_lt D H.Reachable Reachable.refl
    (fun _ _ _ hr ↦ hr.symm) (fun u v huv ↦ (h.2.2.2.1 u v huv).1) hnot
  obtain ⟨k, hik, _⟩ := h.exists_step hij (fun hadj ↦ hnr hadj.reachable)
  exact hnr (hik.reachable.trans (hmin k j (by linarith)))

/-- Every continuously-relaxed `F1L`-feasible solution satisfies `H.dist a b ≤ D a b` for all
vertices `a, b` in the active subgraph `H = graphOfBin G x h.symm_x`. -/
theorem IsF1LRelaxedFeasible.dist_le_D (h : IsF1LRelaxedFeasible G d L M x D y) (a b : V) :
    ((graphOfBin G x h.symm_x).dist a b : ℝ) ≤ D a b := by
  have : Nonempty V := ⟨a⟩; set H := graphOfBin G x h.symm_x
  have hconn : H.Connected := h.connected; by_contra hnot
  obtain ⟨i, j, hij, hlt, hmin⟩ := exists_min_bad_lt D (fun u v ↦ (H.dist u v : ℝ) ≤ D u v)
    (fun v ↦ by simp [h.2.2.1])
    (fun u v huv hle ↦ by rw [H.dist_comm, (h.2.2.2.1 v u huv.symm).1]; exact hle)
    (fun u v huv ↦ (h.2.2.2.1 u v huv).1) ⟨a, b, hnot⟩
  push Not at hlt
  have hna : ¬H.Adj i j := fun hadj ↦ by
    rw [H.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one] at hlt
    linarith [(h.2.2.2.1 i j (ne_of_lt hij)).2.1]
  obtain ⟨k, hik, hstep⟩ := h.exists_step hij hna; have hkj_ge := hmin k j (by linarith)
  have htri : (H.dist i j : ℝ) ≤ 1 + (H.dist k j : ℝ) := by
    have h1 := hconn.dist_triangle (u := i) (v := k) (w := j)
    rw [H.dist_eq_one_iff_adj.mpr hik] at h1; exact_mod_cast h1
  linarith

/-- Under nonnegative off-diagonal weights `μ`, `commCost μ H ≤ f1lObj μ D`. -/
theorem IsF1LRelaxedFeasible.commCost_le_f1lObj {μ : V → V → ℝ} (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (h : IsF1LRelaxedFeasible G d L M x D y) :
    commCost μ (graphOfBin G x h.symm_x) ≤ f1lObj μ D :=
  sum_mul_mono_dist hμ fun i j _ ↦ h.dist_le_D i j

/-- Under strictly positive off-diagonal weights `μ`, `f1lObj μ D = commCost μ H` forces
`D i j = (H.dist i j : ℝ)` for all `(i, j)`. -/
theorem IsF1LRelaxedFeasible.eq_dist_of_f1lObj_eq_commCost {μ : V → V → ℝ}
    (hμ : ∀ i j, i ≠ j → 0 < μ i j) (h : IsF1LRelaxedFeasible G d L M x D y)
    (heq : f1lObj μ D = commCost μ (graphOfBin G x h.symm_x)) (i j : V) :
    D i j = ((graphOfBin G x h.symm_x).dist i j : ℝ) := by
  set H := graphOfBin G x h.symm_x
  by_cases hij : i = j
  · subst hij; simp [h.2.2.1]
  · have hzero : ∑ u : V, ∑ v ∈ Finset.univ.erase u, μ u v * (D u v - (H.dist u v : ℝ)) = 0 := by
      have hdiff : f1lObj μ D - commCost μ H = 0 := sub_eq_zero.mpr heq
      rw [f1lObj_def, commCost_def, ← Finset.sum_sub_distrib] at hdiff
      convert hdiff using 2 with u; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hnn : ∀ u : V, ∀ v ∈ Finset.univ.erase u, 0 ≤ μ u v * (D u v - (H.dist u v : ℝ)) :=
      fun u v hv ↦ mul_nonneg (hμ u v (Finset.mem_erase.mp hv).1.symm).le
        (sub_nonneg.mpr (h.dist_le_D u v))
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg (hnn u)).mp hzero i (Finset.mem_univ i)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (hnn i)).mp hrow j
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hμ i j hij)))

/-- Canonical integral realization for Problem `F1L`: every connected spanning subgraph `H ≤ G`
with degrees `d` and pairwise distances bounded by `L ≤ M` is integral `F1L`-feasible. -/
theorem isF1LIntFeasible_of_connected {H : SimpleGraph V} [DecidableRel H.Adj]
    (hle : H ≤ G) (hconn : H.Connected) (hdeg : ∀ v, H.degree v = d v)
    (hdiam : ∀ i j, H.dist i j ≤ L) (hM : (L : ℝ) ≤ M) :
    ∃ y : V → V → V → ℝ,
      IsF1LIntFeasible G d L M (edgeInd H) (fun i j ↦ (H.dist i j : ℝ)) y := by
  classical
  let nextV : ∀ i j : V, i ≠ j → V := fun i j hij ↦
    ((connected_exists_neighbor_dist_add_one hconn hij).1).choose
  have hmem : ∀ i j (hij : i ≠ j), nextV i j hij ∈ H.neighborFinset i := fun i j hij ↦
    ((connected_exists_neighbor_dist_add_one hconn hij).1).choose_spec.1
  have hdist : ∀ i j (hij : i ≠ j), H.dist i j = 1 + H.dist (nextV i j hij) j := fun i j hij ↦
    ((connected_exists_neighbor_dist_add_one hconn hij).1).choose_spec.2
  let y : V → V → V → ℝ := fun i k j ↦
    if h : i ≠ j ∧ ¬H.Adj i j then (if k = nextV i j h.1 then 1 else 0) else 0
  have hsum_na : ∀ i j, i < j → ¬H.Adj i j →
      ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 := fun i j hij hna ↦ by
    have hne : i ≠ j := ne_of_lt hij; let k₀ := nextV i j hne
    have hk₀_H : H.Adj i k₀ := (H.mem_neighborFinset i k₀).mp (hmem i j hne)
    rw [Finset.sum_eq_single k₀]
    · simp [y, hne, hna, k₀]
    · intro k _ hkne; simp [y, hne, hna, k₀, hkne]
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr
        ⟨fun (hEq : k₀ = j) ↦ hna (hEq ▸ hk₀_H), (G.mem_neighborFinset i k₀).mpr (hle hk₀_H)⟩) hnot
  refine ⟨y, ⟨⟨fun i j _ ↦ ⟨edgeInd_symm H i j, edgeInd_eq_zero_or_one H i j⟩,
    fun i ↦ by rw [sum_edgeInd_eq_degree hle i, hdeg i], fun _ ↦ by simp, ?_,
    fun _ _ _ _ _ _ ↦ by simp only [y]; split_ifs <;> simp, ?_, ?_,
    fun i j hij hna_G ↦ hsum_na i j hij fun h ↦ hna_G (hle h), ?_⟩,
    fun i j hij ↦ ⟨H.dist i j, hconn.pos_dist_of_ne hij, hdiam i j, rfl⟩⟩⟩
  · intro i j hij; dsimp only
    exact ⟨by rw [H.dist_comm], by exact_mod_cast hconn.pos_dist_of_ne hij,
      by exact_mod_cast hdiam i j⟩
  · intro i j k _ _ _; simp only [y]; split_ifs with h1 h2
    · rw [h2, edgeInd_of_adj ((H.mem_neighborFinset i _).mp (hmem i j h1.1))]
    · rcases edgeInd_eq_zero_or_one H i k with h0 | h1 <;> linarith
    · rcases edgeInd_eq_zero_or_one H i k with h0 | h1 <;> linarith
  · intro i j hij _
    by_cases hadj_H : H.Adj i j
    · rw [edgeInd_of_adj hadj_H, sub_self]; exact Finset.sum_eq_zero fun k _ ↦ by simp [y, hadj_H]
    · rw [edgeInd_of_not_adj hadj_H, sub_zero]; exact hsum_na i j hij hadj_H
  · intro i j k hij _ _; dsimp only
    have h1 : (1 : ℝ) ≤ (H.dist i j : ℝ) := by exact_mod_cast hconn.pos_dist_of_ne (ne_of_lt hij)
    have hkL : (H.dist k j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiam k j
    simp only [y]; split_ifs with h1' h2'
    · have hEq : (H.dist i j : ℝ) = 1 + (H.dist k j : ℝ) := by
        rw [h2']; exact_mod_cast hdist i j h1'.1
      linarith
    · linarith
    · linarith

private lemma prop_f1l_connected_core [Nonempty V] {μ : V → V → ℝ}
    (hL : ∀ H : SimpleGraph V, H ≤ G → H.Connected → (∀ v, (H.neighborSet v).ncard = d v) →
      ∀ i j, H.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hfeas : IsF1LRelaxedFeasible G d L M x D y)
    (hmin_int : ∀ x' D' y', IsF1LIntFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D') :
    let H := graphOfBin G x hfeas.symm_x
    H ≤ G ∧ H.Connected ∧ (∀ v, (H.neighborSet v).ncard = d v) ∧ f1lObj μ D = commCost μ H ∧
      ∀ H' : SimpleGraph V, H' ≤ G → H'.Connected → (∀ v, (H'.neighborSet v).ncard = d v) →
        commCost μ H ≤ commCost μ H' := by
  classical
  set H := graphOfBin G x hfeas.symm_x
  have hncard := graphOfBin_ncard_eq_deg hfeas.symm_x hfeas.bin_x hfeas.deg_x
  obtain ⟨yH, hyH⟩ := isF1LIntFeasible_of_connected (graphOfBin_le G x hfeas.symm_x) hfeas.connected
    (fun v ↦ by rw [← H.ncard_neighborSet, hncard v])
    (hL H (graphOfBin_le G x hfeas.symm_x) hfeas.connected hncard) hM
  have heq : f1lObj μ D = commCost μ H :=
    le_antisymm (by simpa [f1lObj_dist_eq_commCost] using hmin_int (edgeInd H) _ yH hyH)
      (hfeas.commCost_le_f1lObj hμ)
  refine ⟨graphOfBin_le G x hfeas.symm_x, hfeas.connected, hncard, heq,
    fun H' hle' hconn' hnc' ↦ ?_⟩
  obtain ⟨y', hy'⟩ := isF1LIntFeasible_of_connected hle' hconn'
    (fun v ↦ by rw [← H'.ncard_neighborSet, hnc' v]) (hL H' hle' hconn' hnc') hM
  have hle' := hmin_int (edgeInd H') _ y' hy'; rw [f1lObj_dist_eq_commCost] at hle'; linarith

/-- Connected-graph validity of continuously-relaxed Problem `F1L` (Conclusion bullet 1). -/
theorem prop_f1l_relaxed_connected [Nonempty V] {μ : V → V → ℝ}
    (hL : ∀ H : SimpleGraph V, H ≤ G → H.Connected → (∀ v, (H.neighborSet v).ncard = d v) →
      ∀ i j, H.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hopt : IsF1LRelaxedOptimal G d L M μ x D y) :
    let H := graphOfBin G x hopt.1.symm_x
    H ≤ G ∧ H.Connected ∧ (∀ v, (H.neighborSet v).ncard = d v) ∧ f1lObj μ D = commCost μ H ∧
      ∀ H' : SimpleGraph V, H' ≤ G → H'.Connected → (∀ v, (H'.neighborSet v).ncard = d v) →
        commCost μ H ≤ commCost μ H' :=
  prop_f1l_connected_core hL hM hμ hopt.1 fun x' D' y' hf ↦ hopt.2 x' D' y' hf.toRelaxed

/-- Connected-graph validity of integral Problem `F1L` (Conclusion bullet 1). -/
theorem prop_f1l_int_connected [Nonempty V] {μ : V → V → ℝ}
    (hL : ∀ H : SimpleGraph V, H ≤ G → H.Connected → (∀ v, (H.neighborSet v).ncard = d v) →
      ∀ i j, H.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hopt : IsF1LIntOptimal G d L M μ x D y) :
    let H := graphOfBin G x hopt.1.toRelaxed.symm_x
    H ≤ G ∧ H.Connected ∧ (∀ v, (H.neighborSet v).ncard = d v) ∧ f1lObj μ D = commCost μ H ∧
      ∀ H' : SimpleGraph V, H' ≤ G → H'.Connected → (∀ v, (H'.neighborSet v).ncard = d v) →
        commCost μ H ≤ commCost μ H' :=
  prop_f1l_connected_core hL hM hμ hopt.1.toRelaxed hopt.2

private lemma prop_f1l_tree_core [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hfeas : IsF1LRelaxedFeasible G d L M x D y)
    (hmin_int : ∀ x' D' y', IsF1LIntFeasible G d L M x' D' y' → f1lObj μ D ≤ f1lObj μ D') :
    let T := graphOfBin G x hfeas.symm_x
    IsOptimalTree G d μ T ∧ f1lObj μ D = commCost μ T := by
  classical
  have hL' : ∀ H : SimpleGraph V, H ≤ G → H.Connected → (∀ v, (H.neighborSet v).ncard = d v) →
      ∀ i j, H.dist i j ≤ L := fun H hle hconn hncard ↦ by
    have hdeg : ∀ v, H.degree v = d v := fun v ↦ by rw [← H.ncard_neighborSet, hncard v]
    exact hL H ⟨hle, isTree_of_connected_of_isArborescent hconn
      (by simpa only [isArborescent_iff, hdeg] using harb), hncard⟩
  obtain ⟨-, hconn, -, heq, hmin⟩ := prop_f1l_connected_core hL' hM hμ hfeas hmin_int
  exact ⟨⟨graphOfBin_isAdmissibleTree harb hfeas.symm_x hfeas.bin_x hfeas.deg_x hconn,
    fun T' hT' ↦ hmin T' hT'.1 hT'.2.1.connected hT'.2.2⟩, heq⟩

/-- Every optimal solution `(x, D, y)` of continuously-relaxed Problem `F1L` under an arborescent
degree sequence `d`, diameter bound `L`, big-`M` bound `L ≤ M`, and nonnegative off-diagonal
requirements `μ` defines an optimal spanning tree `T` with `f1lObj μ D = commCost μ T`. -/
theorem prop_f1l_relaxed [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hopt : IsF1LRelaxedOptimal G d L M μ x D y) :
    let T := graphOfBin G x hopt.1.symm_x
    IsOptimalTree G d μ T ∧ f1lObj μ D = commCost μ T :=
  prop_f1l_tree_core harb hL hM hμ hopt.1 fun x' D' y' hf ↦ hopt.2 x' D' y' hf.toRelaxed

/-- Every optimal solution `(x, D, y)` of integral Problem `F1L` under an arborescent degree
sequence `d`, diameter bound `L`, big-`M` bound `L ≤ M`, and nonnegative off-diagonal requirements
`μ` defines an optimal spanning tree `T` with `f1lObj μ D = commCost μ T`. -/
theorem prop_f1l_int [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j)
    (hopt : IsF1LIntOptimal G d L M μ x D y) :
    let T := graphOfBin G x hopt.1.toRelaxed.symm_x
    IsOptimalTree G d μ T ∧ f1lObj μ D = commCost μ T :=
  prop_f1l_tree_core harb hL hM hμ hopt.1.toRelaxed hopt.2

/-- Existence of a solution simultaneously optimal for integral and relaxed `F1L`. -/
theorem prop_f1l_exists {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L) (hM : (L : ℝ) ≤ M)
    (hμ : ∀ i j, i ≠ j → 0 ≤ μ i j) (hex : ∃ T : SimpleGraph V, IsAdmissibleTree G d T) :
    ∃ (T : SimpleGraph V) (x D : V → V → ℝ) (y : V → V → V → ℝ),
      IsOptimalTree G d μ T ∧ IsF1LIntOptimal G d L M μ x D y ∧
        IsF1LRelaxedOptimal G d L M μ x D y ∧ f1lObj μ D = commCost μ T := by
  classical
  obtain ⟨T, hT_opt⟩ := exists_optimalTree_of_exists_admissible μ hex
  have : Nonempty V := hT_opt.1.2.1.connected.nonempty
  obtain ⟨y, hy_int⟩ := isF1LIntFeasible_of_connected hT_opt.1.1 hT_opt.1.2.1.connected
    (fun v ↦ by rw [← T.ncard_neighborSet, hT_opt.1.2.2 v]) (hL T hT_opt.1) hM
  have hrel_min : ∀ x' D' y', IsF1LRelaxedFeasible G d L M x' D' y' →
      f1lObj μ (fun i j ↦ (T.dist i j : ℝ)) ≤ f1lObj μ D' := fun x' D' y' hfeas' ↦ by
    rw [f1lObj_dist_eq_commCost]
    exact (hT_opt.2 _ (graphOfBin_isAdmissibleTree hT_opt.1.isArborescent hfeas'.symm_x
      hfeas'.bin_x hfeas'.deg_x hfeas'.connected)).trans (hfeas'.commCost_le_f1lObj hμ)
  exact ⟨T, edgeInd T, fun i j ↦ (T.dist i j : ℝ), y, hT_opt,
    ⟨hy_int, fun x' D' y' hf ↦ hrel_min x' D' y' hf.toRelaxed⟩,
    ⟨hy_int.toRelaxed, hrel_min⟩, rfl⟩

/-- Under strictly positive off-diagonal `μ`, any relaxed-optimal `F1L` solution satisfies
`D i j = (T*.dist i j : ℝ)` identically. -/
theorem prop_f1l_relaxed_eq_dist_of_pos [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 < μ i j)
    (hopt : IsF1LRelaxedOptimal G d L M μ x D y) :
    ∀ i j, D i j = ((graphOfBin G x hopt.1.symm_x).dist i j : ℝ) :=
  hopt.1.eq_dist_of_f1lObj_eq_commCost hμ
    (prop_f1l_relaxed harb hL hM (fun i j hij ↦ (hμ i j hij).le) hopt).2

/-- Under strictly positive off-diagonal `μ`, any integral-optimal `F1L` solution satisfies
`D i j = (T*.dist i j : ℝ)` identically. -/
theorem prop_f1l_int_eq_dist_of_pos [Nonempty V] (harb : IsArborescent d) {μ : V → V → ℝ}
    (hL : ∀ T, IsAdmissibleTree G d T → ∀ i j, T.dist i j ≤ L)
    (hM : (L : ℝ) ≤ M) (hμ : ∀ i j, i ≠ j → 0 < μ i j)
    (hopt : IsF1LIntOptimal G d L M μ x D y) :
    ∀ i j, D i j = ((graphOfBin G x hopt.1.toRelaxed.symm_x).dist i j : ℝ) :=
  hopt.1.toRelaxed.eq_dist_of_f1lObj_eq_commCost hμ
    (prop_f1l_int harb hL hM (fun i j hij ↦ (hμ i j hij).le) hopt).2

end F1LTheory

end F1L

/-! ### 4. Printed-Domain and Weighted-Edge Counterexamples -/

section F1LErrata

/-- The graph `K₄ \ {0—1}` on `Fin 4`, in which leaves `0` and `1` are non-adjacent. -/
def f1lPrintedGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬(i = 0 ∧ j = 1) ∧ ¬(i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2.2 ⟨h'.2, h'.1⟩, fun h' ↦ h.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem f1lPrintedGraph_def : f1lPrintedGraph =
    { Adj := fun i j ↦ i ≠ j ∧ ¬(i = 0 ∧ j = 1) ∧ ¬(i = 1 ∧ j = 0)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2.2 ⟨h'.2, h'.1⟩, fun h' ↦ h.2.1 ⟨h'.2, h'.1⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem f1lPrintedGraph_adj (i j : Fin 4) :
    f1lPrintedGraph.Adj i j ↔ i ≠ j ∧ ¬(i = 0 ∧ j = 1) ∧ ¬(i = 1 ∧ j = 0) := Iff.rfl

/-- Decidable adjacency instance for `f1lPrintedGraph`. -/
instance instDecidableRelF1LPrintedGraphAdj : DecidableRel f1lPrintedGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ¬(i = 0 ∧ j = 1) ∧ ¬(i = 1 ∧ j = 0)))

/-- Counterexample showing that restricting `D i j = D j i ∈ {1, ..., L}` in `F1L` to host-graph
edges `(i, j) ∈ E_s` fails on `K₄ \ {0—1}` with `d = ![1, 1, 2, 2]` and `μ ≡ 1`: the non-edge entry
`D 1 0` is unconstrained, driving `f1lObj` arbitrarily low. -/
theorem f1l_printed_domain_counterexample :
    let G : SimpleGraph (Fin 4) := f1lPrintedGraph
    let d : Fin 4 → ℕ := ![1, 1, 2, 2]
    let L : ℕ := maxDiameter d
    IsArborescent d ∧ (∀ i j, d i = 1 → d j = 1 → ¬G.Adj i j) ∧
      (∃ T : SimpleGraph (Fin 4), IsAdmissibleTree G d T) ∧
      ∀ B : ℝ, ∃ (x D : Fin 4 → Fin 4 → ℝ) (y : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
        (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
        (∀ i j, G.Adj i j → i < j →
          D i j = D j i ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ L ∧ D i j = (m : ℝ)) ∧
        (∀ i j k, i < j → G.Adj i k → k ≠ j → (y i k j = 0 ∨ y i k j = 1) ∧ y i k j ≤ x i k ∧
          D k j + 1 - (L : ℝ) * (1 - y i k j) ≤ D i j) ∧
        (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
        (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
        f1lObj (fun _ _ ↦ (1 : ℝ)) D < B := by
  classical
  let d : Fin 4 → ℕ := ![1, 1, 2, 2]
  let T : SimpleGraph (Fin 4) := (pathGraph 4).comap (Equiv.swap (1 : Fin 4) 3)
  let iso : T ≃g pathGraph 4 := { toEquiv := Equiv.swap 1 3, map_rel_iff' := Iff.rfl }
  have htree : T.IsTree := (SimpleGraph.Iso.isTree_iff iso).mpr (isTree_pathGraph_add_one 3)
  have hle : T ≤ f1lPrintedGraph := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hdeg : ∀ v : Fin 4, T.degree v = d v := fun v ↦ by
    rw [← T.card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have hadm : IsAdmissibleTree f1lPrintedGraph d T :=
    (isAdmissibleTree_iff_degree f1lPrintedGraph d T).mpr ⟨hle, htree, hdeg⟩
  refine ⟨hadm.isArborescent, fun i j hi hj ↦ by
    fin_cases i <;> fin_cases j <;> simp [f1lPrintedGraph_adj] at hi hj ⊢, ⟨T, hadm⟩, fun B ↦ ?_⟩
  obtain ⟨y, hy⟩ := isF1LIntFeasible_of_connected hle htree.connected hdeg
    (fun i j ↦ hadm.dist_le_maxDiameter i j) le_rfl
  let c : ℝ := |B| + commCost (fun _ _ ↦ (1 : ℝ)) T + 1
  let D : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then -c else (T.dist i j : ℝ)
  refine ⟨edgeInd T, D, y, hy.1.1, hy.1.2.1, fun i ↦ by
    simp only [D]; split_ifs with h
    · exact absurd (h.1.symm.trans h.2) (by decide)
    · simp, fun i j hadj hij ↦ by
    simp only [D, hadj.2.2, show ¬(j = 1 ∧ i = 0) from fun h ↦ hadj.2.1 ⟨h.2, h.1⟩, ↓reduceIte]
    exact ⟨by rw [T.dist_comm], hy.2 i j (ne_of_lt hij)⟩, fun i j k hij hik hkj ↦ by
    have hj0 : j ≠ 0 := fun hj ↦ by subst hj; exact Fin.not_lt_zero i hij
    refine ⟨hy.1.2.2.2.2.1 i j k hij hik hkj, hy.1.2.2.2.2.2.1 i j k hij hik hkj, ?_⟩
    simp only [D, show ¬(i = 1 ∧ j = 0) from fun h ↦ hj0 h.2,
      show ¬(k = 1 ∧ j = 0) from fun h ↦ hj0 h.2, ↓reduceIte]
    exact hy.1.2.2.2.2.2.2.2.2 i j k hij hik hkj,
    hy.1.2.2.2.2.2.2.1, hy.1.2.2.2.2.2.2.2.1, ?_⟩
  have hdiff : f1lObj (fun _ _ ↦ (1 : ℝ)) D - commCost (fun _ _ ↦ (1 : ℝ)) T =
      -c - (T.dist 1 0 : ℝ) := by
    rw [f1lObj_def, commCost_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : Fin 4)]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : Fin 4)]
      · simp [D]
      · intro j _ hj0; simp [D, hj0]
      · exact fun h0 ↦ absurd (by decide : (0 : Fin 4) ∈ Finset.univ.erase 1) h0
    · intro i _ hi1; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [D, hi1]
    · exact fun h1 ↦ absurd (Finset.mem_univ 1) h1
  have hdist_nn : (0 : ℝ) ≤ (T.dist 1 0 : ℝ) := Nat.cast_nonneg _
  have hB : -|B| ≤ B := neg_abs_le B; linarith

/-- Counterexample showing that omitting the active-edge lower bound `t i j * x i j ≤ D i j` in
weighted `F1L` fails on `K₂` with `t ≡ 2`: `D 0 1 = D 1 0 = 1 < 2 = t 0 1` satisfies the weighted
big-`M` step and `1 ≤ D i j ≤ L` yet underestimates the edge length `2` and weighted cost `4`. -/
theorem weighted_f1l_printed_lb_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let d : Fin 2 → ℕ := ![1, 1]
    let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let x : Fin 2 → Fin 2 → ℝ := edgeInd G
    let D : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let y : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    IsArborescent d ∧ (∀ i j, G.Adj i j → x i j = x j i ∧ (x i j = 0 ∨ x i j = 1)) ∧
      (∀ i, ∑ j ∈ G.neighborFinset i, x i j = (d i : ℝ)) ∧ (∀ i, D i i = 0) ∧
      (∀ i j, i ≠ j → D i j = D j i ∧ 1 ≤ D i j ∧ D i j ≤ 2) ∧
      (∀ i j k, i < j → G.Adj i k → k ≠ j → (y i k j = 0 ∨ y i k j = 1) ∧ y i k j ≤ x i k ∧
        D k j + t i k - 2 * (1 - y i k j) ≤ D i j) ∧
      (∀ i j, i < j → G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1 - x i j) ∧
      (∀ i j, i < j → ¬G.Adj i j → ∑ k ∈ (G.neighborFinset i).erase j, y i k j = 1) ∧
      x 0 1 = 1 ∧ D 0 1 = 1 ∧ D 0 1 < t 0 1 ∧ f1lObj (fun _ _ ↦ (1 : ℝ)) D = 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  let d : Fin 2 → ℕ := ![1, 1]
  let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let D : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  refine ⟨by rw [isArborescent_iff]; decide,
    fun i j _ ↦ ⟨edgeInd_symm G i j, edgeInd_eq_zero_or_one G i j⟩, fun i ↦ by
      rw [sum_edgeInd_eq_degree le_rfl i, ← G.card_neighborFinset_eq_degree]
      exact_mod_cast (by fin_cases i <;> decide : (G.neighborFinset i).card = d i),
    fun _ ↦ by simp, fun _ _ hij ↦ by simp [hij, hij.symm], fun i j k hij hik hkj ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hkj,
    fun i j hij _ ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun i j hij hna ↦ absurd (ne_of_lt hij) hna,
    edgeInd_of_adj (by decide : G.Adj 0 1), by norm_num [D], by norm_num [D, t], by
      rw [f1lObj_def]; simp [Fin.sum_univ_two]; norm_num⟩

/-- Counterexample on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with `d = ![1, 1]` and unit off-diagonal
weights `μ` showing that when flow conservation and arc-capacity constraints are imposed only on
ordered pairs `s < t`, setting `u 0 1 0 1 = 1` and `0` elsewhere satisfies `IsF0LFeasible G d x u`
and `0 ≤ u s t i j ≤ 1` for all quadruples, yet the un-doubled off-diagonal sum over `s ≠ t`
evaluates to `1` whereas `commCost μ G = 2` (and `f0lObj G μ u = 2`). -/
theorem f0l_printed_upper_only_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let d : Fin 2 → ℕ := ![1, 1]
    let μ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let x : Fin 2 → Fin 2 → ℝ := edgeInd G
    let u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun s t i j ↦ if s = 0 ∧ t = 1 ∧ i = 0 ∧ j = 1 then 1 else 0
    IsAdmissibleTree G d G ∧
      (∀ s t, 0 ≤ μ s t ∧ μ s t = μ t s) ∧
      IsF0LFeasible G d x u ∧
      (∀ s t i j, 0 ≤ u s t i j ∧ u s t i j ≤ 1) ∧
      (∑ s : Fin 2, ∑ t ∈ Finset.univ.erase s,
        μ s t * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i, u s t i j = 1) ∧
      commCost μ G = 2 ∧
      f0lObj G μ u = 2 ∧
      (∑ s : Fin 2, ∑ t ∈ Finset.univ.erase s,
        μ s t * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i, u s t i j ≠ commCost μ G) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let d : Fin 2 → ℕ := ![1, 1]
  let μ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let x : Fin 2 → Fin 2 → ℝ := edgeInd G
  let u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun s t i j ↦ if s = 0 ∧ t = 1 ∧ i = 0 ∧ j = 1 then 1 else 0
  have htree : G.IsTree := by
    have heq : G = pathGraph 2 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [heq]; exact isTree_pathGraph_add_one 1
  have hadm : IsAdmissibleTree G d G :=
    (isAdmissibleTree_iff_degree G d G).mpr ⟨le_rfl, htree, fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree]; fin_cases v <;> decide⟩
  have hN0 : G.neighborFinset 0 = {1} := by decide
  have hN1 : G.neighborFinset 1 = {0} := by decide
  have hfeas : IsF0LFeasible G d x u := by
    refine ⟨fun i j _ ↦ ⟨edgeInd_symm G i j, edgeInd_eq_zero_or_one G i j⟩, fun i ↦ by
      rw [sum_edgeInd_eq_degree le_rfl i, ← G.card_neighborFinset_eq_degree]
      exact_mod_cast (by fin_cases i <;> decide : (G.neighborFinset i).card = d i), ?_⟩
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact absurd hst (lt_irrefl 0)
    · dsimp only; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      refine ⟨by rw [hN0]; norm_num [u], by rw [hN1]; norm_num [u],
        fun i hi0 hi1 ↦ by fin_cases i <;> contradiction, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [G, x, u] at hij ⊢
    · exact absurd hst (by decide)
    · exact absurd hst (lt_irrefl 1)
  have hub : ∀ s t i j, 0 ≤ u s t i j ∧ u s t i j ≤ 1 := fun s t i j ↦ by
    dsimp only [u]; split_ifs <;> norm_num
  have hE0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hE1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hsum : ∑ s : Fin 2, ∑ t ∈ Finset.univ.erase s,
      μ s t * ∑ i : Fin 2, ∑ j ∈ G.neighborFinset i, u s t i j = 1 := by
    simp only [Fin.sum_univ_two, hE0, hE1, hN0, hN1, Finset.sum_singleton]
    norm_num [μ, u]
  have hd01 : G.dist 0 1 = 1 := G.dist_eq_one_iff_adj.mpr (by decide)
  have hd10 : G.dist 1 0 = 1 := G.dist_eq_one_iff_adj.mpr (by decide)
  have hcost : commCost μ G = 2 := by
    rw [commCost_eq_sum_univ]
    simp only [Fin.sum_univ_two, G.dist_self, hd01, hd10]
    norm_num [μ]
  have hF0 : (Finset.univ : Finset (Fin 2)).filter (fun t ↦ 0 < t) = {1} := by decide
  have hF1 : (Finset.univ : Finset (Fin 2)).filter (fun t ↦ 1 < t) = ∅ := by decide
  have hf0l : f0lObj G μ u = 2 := by
    rw [f0lObj_def]
    simp only [Fin.sum_univ_two, hF0, hF1, hN0, hN1, Finset.sum_singleton, Finset.sum_empty]
    norm_num [μ, u]
  exact ⟨hadm, fun s t ↦ by fin_cases s <;> fin_cases t <;> norm_num [μ], hfeas, hub, hsum,
    hcost, hf0l, by rw [hsum, hcost]; norm_num⟩

end F1LErrata

/-! ### 5. Intended-Domain Non-Vacuity Witness (`pathGraph 3`, `d = ![1, 2, 1]`) -/

section F0LF1LWitness

private lemma eq_pathGraph_three_of_isAdmissibleTree {T : SimpleGraph (Fin 3)}
    (hT : IsAdmissibleTree ⊤ ![1, 2, 1] T) : T = pathGraph 3 := by
  classical
  obtain ⟨-, -, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ ![1, 2, 1] T).mp hT
  have hsub : T.neighborFinset 1 ⊆ {0, 2} := fun v hv ↦ by
    have hne : v ≠ 1 := (T.ne_of_adj ((T.mem_neighborFinset 1 v).mp hv)).symm
    fin_cases v <;> simp at hne ⊢
  have h1 : T.neighborFinset 1 = {0, 2} := Finset.eq_of_subset_of_card_le hsub <| by
    rw [T.card_neighborFinset_eq_degree, hdeg 1]; decide
  have hadj10 : T.Adj 1 0 := (T.mem_neighborFinset 1 0).mp (by rw [h1]; decide)
  have hadj12 : T.Adj 1 2 := (T.mem_neighborFinset 1 2).mp (by rw [h1]; decide)
  have hna02 : ¬T.Adj 0 2 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  have hna20 : ¬T.Adj 2 0 := hT.not_adj_leaves (by decide) (by decide) (by decide)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, pathGraph_adj,
      hadj10, hadj10.symm, hadj12, hadj12.symm, hna02, hna20, T.loopless.irrefl] <;>
    decide

/-- Concrete witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`) with arborescent degree sequence
`d = ![1, 2, 1]` and diameter parameter `L = maxDiameter d` verifying joint satisfiability and
exact optimality of `pathGraph 3` across `IsOptimalTree`, `IsF0LOptimal`, `IsF1LIntOptimal`, and
`IsF1LRelaxedOptimal`, with common optimal objective value `44`. -/
theorem pathGraph_three_f0l_f1l_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let d : Fin 3 → ℕ := ![1, 2, 1]
    let L : ℕ := maxDiameter d
    let M : ℝ := (L : ℝ)
    let μ : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ if (pathGraph 3).Adj i j then 10 else if i = j then 0 else 1
    ∃ (x : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
      (D : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → Fin 3 → Fin 3 → ℝ),
      IsOptimalTree G d μ (pathGraph 3) ∧
        IsF0LOptimal G d μ x u ∧
        IsF1LIntOptimal G d L M μ x D y ∧
        IsF1LRelaxedOptimal G d L M μ x D y ∧
        f0lObj G μ u = 44 ∧ f1lObj μ D = 44 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let d : Fin 3 → ℕ := ![1, 2, 1]
  let L : ℕ := maxDiameter d
  let M : ℝ := (L : ℝ)
  let μ : Fin 3 → Fin 3 → ℝ :=
    fun i j ↦ if (pathGraph 3).Adj i j then 10 else if i = j then 0 else 1
  have hadm : IsAdmissibleTree G d (pathGraph 3) := pathGraph_three_hub_leaf_neighbors.1
  have hdeg : ∀ v, (pathGraph 3).degree v = d v :=
    ((isAdmissibleTree_iff_degree G d (pathGraph 3)).mp hadm).2.2
  have hopt : IsOptimalTree G d μ (pathGraph 3) :=
    ⟨hadm, fun T' hT' ↦ by rw [eq_pathGraph_three_of_isAdmissibleTree hT']⟩
  have hμ : ∀ s t : Fin 3, s ≠ t → 0 ≤ μ s t ∧ μ s t = μ t s := fun s t _ ↦ by
    fin_cases s <;> fin_cases t <;> norm_num [μ, pathGraph_adj]
  have hcost : commCost μ (pathGraph 3) = 44 := by
    have hD_eval : ∀ i j : Fin 3, ((pathGraph 3).dist i j : ℝ) =
        (((i : ℤ) - (j : ℤ)).natAbs : ℝ) := fun i j ↦ (goubko_pathGraph_three_witness.2 i j).symm
    rw [commCost_eq_sum_univ]
    simp_rw [hD_eval, Fin.sum_univ_three]
    norm_num [μ, pathGraph_adj]
  obtain ⟨u, hu_feas, hu_flow⟩ :=
    isF0LFeasible_of_connected (G := G) le_top (isTree_pathGraph_add_one 2).connected hdeg
  have hf0l_val : f0lObj G μ u = 44 := by
    rw [← hcost, f0lObj_def, commCost_eq_two_mul_sum_lt (fun s t hne ↦ (hμ s t hne).2)]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t ht ↦ by
      rw [hu_flow s t (Finset.mem_filter.mp ht).2]
  have hf0l_opt : IsF0LOptimal G d μ (edgeInd (pathGraph 3)) u :=
    ⟨hu_feas, fun x' u' hf' ↦ by
      linarith [hf0l_val, hcost,
        hopt.2 _ (graphOfBin_isAdmissibleTree hadm.isArborescent hf'.symm_x hf'.bin_x
          hf'.deg_x hf'.connected),
        hf'.commCost_le_f0lObj hμ]⟩
  obtain ⟨y, hy_int⟩ := isF1LIntFeasible_of_connected (G := G) (L := L) (M := M) le_top
    (isTree_pathGraph_add_one 2).connected hdeg (fun i j ↦ hadm.dist_le_maxDiameter i j) le_rfl
  have hrel_min : ∀ x' D' y', IsF1LRelaxedFeasible G d L M x' D' y' →
      f1lObj μ (fun i j ↦ ((pathGraph 3).dist i j : ℝ)) ≤ f1lObj μ D' :=
    fun x' D' y' hf' ↦ by
      rw [f1lObj_dist_eq_commCost]
      exact (hopt.2 _ (graphOfBin_isAdmissibleTree hadm.isArborescent hf'.symm_x hf'.bin_x
        hf'.deg_x hf'.connected)).trans (hf'.commCost_le_f1lObj fun i j hij ↦ (hμ i j hij).1)
  exact ⟨edgeInd (pathGraph 3), u, fun i j ↦ ((pathGraph 3).dist i j : ℝ), y, hopt, hf0l_opt,
    ⟨hy_int, fun x' D' y' hf' ↦ hrel_min x' D' y' hf'.toRelaxed⟩,
    ⟨hy_int.toRelaxed, hrel_min⟩, hf0l_val, hcost⟩

end F0LF1LWitness

end Papers.arxiv_2101_03872
