module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2104_13098.PathDP

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm `DynRandom`, Probabilistic Walk Amplification, and Refutation of `thm:dyn-approx-ratio`

Formalization of the cycle-free alternating random-walk procedure of Section 3.1
(`main.tex:512-558`), the probabilistic amplification bound of `main.tex:1168-1170` (also reused
for Henzinger et al.'s `lemma:rw` in `DynLevel.lean`), and the **refutation of Theorem
`thm:dyn-approx-ratio` (`main.tex:571-574`)**: on `N` disjoint copies of `C_4` with strictly
positive integer weights `{a, 2a - 1}` and constant maximum degree `Δ = 2`, after inserting the
`4N` edges from the empty graph, every cycle-free path satisfying the `\dynrand` isolation
invariant (`main.tex:524`) yields zero improvement under path DP (`algo:dynprog`), so for every
`ε ∈ (0, 1)` and `N ≥ 1`, `\dynrand` fails to maintain a `(1 + ε)`-approximate MWM with
probability `1`.

## Main definitions

* `Papers.«arxiv-2104.13098».alternatingWalkPMF`: cycle-free alternating random-walk distribution
  (`main.tex:513-525`) constructed with `Cslib.Probability.PMF.uniformOfFinset`.
* `Papers.«arxiv-2104.13098».repeatTrialsPMF`: `λ` independent repetitions of a `PMF`.
* `Papers.«arxiv-2104.13098».dynRandCounterGraph`, `dynRandCounterWeight`,
  `dynRandCounterMatching`, `dynRandCounterOptMatching`: family of `N` disjoint weighted `C_4`
  copies (`n = 4N`, `Δ = 2`) refuting Theorem `thm:dyn-approx-ratio`.

## Main results

* `Papers.«arxiv-2104.13098».alternatingWalkPMF_support_isolated_path`: every path in the support
  of `alternatingWalkPMF` is a cycle-free simple path satisfying `IsPathIsolatedFromMatching`
  (`main.tex:524`).
* `Papers.«arxiv-2104.13098».alternatingWalkPMF_augPath_prob_ge`: hit probability lower bound
  `(1 / Δ) ^ p.length` for any unweighted augmenting path `p` (`main.tex:658`, `1168-1169`).
* `Papers.«arxiv-2104.13098».repeatTrialsPMF_miss_prob_le_inv_n`: `λ ≥ Δ^L log n` independent
  trials miss a target event of probability `≥ 1/Δ^L` with probability
  `≤ (1 - 1/Δ^L)^λ ≤ exp(-λ/Δ^L) ≤ 1/n`.
* `Papers.«arxiv-2104.13098».thm_dyn_approx_ratio_refuted`: refutation of Theorem
  `thm:dyn-approx-ratio` (`main.tex:571-574`) for every `ε ∈ (0, 1)` and `N ≥ 1`.
* `Papers.«arxiv-2104.13098».dynRand_nonvacuity`: standing-hypothesis non-vacuity witness on a
  weighted 4-vertex path where `alternatingWalkPMF` finds an improving path with probability `1`.
-/

public section

open SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Cycle-Free Alternating Random Walk PMF (`main.tex:513-525`) -/

/-- Auxiliary recursion for the cycle-free alternating random walk (`main.tex:513-525`):
starting from vertex `u` with ineligible set `vis` (`u ∈ vis`) and remaining edge budget `budget`:
- if `u` has an eligible mate `v ∉ vis` (`M.Adj u v`), deterministically traverse `{u, v}`
  (even at `budget = 0`, preserving the path-isolation invariant `main.tex:524`);
- otherwise (when `u` is free or its mate was just traversed), if `budget > 0` and `u` has at
  least one eligible neighbor `w ∉ vis`, sample `w` uniformly at random via
  `Cslib.Probability.PMF.uniformOfFinset` and continue with `budget - 1`. -/
noncomputable def alternatingWalkAux [Fintype V] (G : SimpleGraph V) (M : G.Subgraph) :
    ℕ → V → Finset V → PMF (List V)
  | 0, u, vis =>
      let _ : DecidablePred (fun v : V ↦ M.Adj u v ∧ v ∉ vis) :=
        Classical.decPred fun v : V ↦ M.Adj u v ∧ v ∉ vis
      if h : ∃ v, M.Adj u v ∧ v ∉ vis then
        PMF.pure [u, Classical.choose h]
      else
        PMF.pure [u]
  | budget + 1, u, vis =>
      let _ : DecidablePred (fun v : V ↦ M.Adj u v ∧ v ∉ vis) :=
        Classical.decPred fun v : V ↦ M.Adj u v ∧ v ∉ vis
      if h : ∃ v, M.Adj u v ∧ v ∉ vis then
        let v := Classical.choose h
        (alternatingWalkAux G M budget v (by classical exact insert v vis)).map (u :: ·)
      else
        let _ : DecidablePred (fun w : V ↦ G.Adj u w ∧ w ∉ vis) :=
          Classical.decPred fun w : V ↦ G.Adj u w ∧ w ∉ vis
        let N : Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ vis
        if hN : N.Nonempty then
          (Cslib.Probability.PMF.uniformOfFinset N hN).bind fun w ↦
            (alternatingWalkAux G M budget w (by classical exact insert w vis)).map (u :: ·)
        else
          PMF.pure [u]

/-- Cycle-free alternating random walk starting at `u` with edge budget `budget`
(`main.tex:513-525`). -/
noncomputable def alternatingWalkPMF [Fintype V] (G : SimpleGraph V) (M : G.Subgraph)
    (budget : ℕ) (u : V) : PMF (List V) :=
  alternatingWalkAux G M budget u {u}

/-- Every list in the support of `alternatingWalkAux G M budget u vis` starts with `u`. -/
private lemma alternatingWalkAux_support_head [Fintype V] {G : SimpleGraph V} {M : G.Subgraph} :
    ∀ (budget : ℕ) (u : V) (vis : Finset V) (l : List V),
      l ∈ (alternatingWalkAux G M budget u vis).support → ∃ tl, l = u :: tl
  | 0, u, vis, l, hl => by
      simp only [alternatingWalkAux] at hl
      split_ifs at hl <;> simp only [PMF.mem_support_pure_iff] at hl
      · exact ⟨_, hl⟩
      · exact ⟨[], hl⟩
  | budget + 1, u, vis, l, hl => by
      simp only [alternatingWalkAux] at hl
      split_ifs at hl with h1 h2
      · rw [PMF.mem_support_map_iff] at hl
        rcases hl with ⟨_, _, rfl⟩
        exact ⟨_, rfl⟩
      · rw [PMF.mem_support_bind_iff] at hl
        rcases hl with ⟨w, _, hw⟩
        rw [PMF.mem_support_map_iff] at hw
        rcases hw with ⟨_, _, rfl⟩
        exact ⟨_, rfl⟩
      · simp only [PMF.mem_support_pure_iff] at hl
        exact ⟨[], hl⟩

/-- Every output of `alternatingWalkAux` realizes a simple path in `G` disjoint from `vis \ {u}`
whose internal matched edges all lie on the path (`main.tex:524`). -/
private lemma alternatingWalkAux_support_valid [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    ∀ (budget : ℕ) (u : V) (vis : Finset V),
      u ∈ vis →
      (∀ x ∈ vis, ∀ y, M.Adj x y → y ∈ vis ∨ x = u) →
      ∀ l ∈ (alternatingWalkAux G M budget u vis).support,
        ∃ (v : V) (p : G.Walk u v),
          p.support = l ∧ p.IsPath ∧
          (∀ x ∈ l, x = u ∨ x ∉ vis) ∧
          (∀ x ∈ p.support, ∀ y, M.Adj x y → p.toSubgraph.Adj x y ∨ (x = u ∧ y ∈ vis)) := by
  intro budget
  induction budget with
  | zero =>
    intro u vis _ _ l hl
    simp only [alternatingWalkAux] at hl
    split_ifs at hl with h
    · rw [PMF.mem_support_pure_iff] at hl
      subst hl
      set w := Classical.choose h
      have hw : M.Adj u w ∧ w ∉ vis := Classical.choose_spec h
      have huw : G.Adj u w := M.adj_sub hw.1
      refine ⟨w, Walk.cons huw Walk.nil, rfl, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def]; simp [G.ne_of_adj huw]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hw.2
      · intro x hx y hxy
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl
        · left
          have hyw : y = w := hM.eq_of_adj_left hxy hw.1
          subst hyw
          exact (Walk.cons huw Walk.nil).adj_toSubgraph_iff_mem_edges.mpr (by simp)
        · left
          have hyu : y = u := hM.eq_of_adj_left hxy hw.1.symm
          subst hyu
          exact ((Walk.cons huw Walk.nil).adj_toSubgraph_iff_mem_edges.mpr (by simp)).symm
    · rw [PMF.mem_support_pure_iff] at hl
      subst hl
      refine ⟨u, Walk.nil, rfl, Walk.IsPath.nil, ?_, ?_⟩
      · intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl hx
      · intro x hx y hxy
        simp only [Walk.support_nil, List.mem_singleton] at hx
        subst hx
        right
        refine ⟨rfl, ?_⟩
        by_contra hny
        exact h ⟨y, hxy, hny⟩
  | succ k ih =>
    intro u vis hu hcl l hl
    simp only [alternatingWalkAux] at hl
    split_ifs at hl with h hN
    · rw [PMF.mem_support_map_iff] at hl
      rcases hl with ⟨rest, hrest, rfl⟩
      set w := Classical.choose h
      have hw : M.Adj u w ∧ w ∉ vis := Classical.choose_spec h
      have huw : G.Adj u w := M.adj_sub hw.1
      let vis' : Finset V := by classical exact insert w vis
      have hw_in : w ∈ vis' := by simp [vis']
      have hcl' : ∀ x ∈ vis', ∀ y, M.Adj x y → y ∈ vis' ∨ x = w := by
        intro x hx y hxy
        by_cases hxw : x = w
        · exact Or.inr hxw
        · have hxv : x ∈ vis := by
            simp only [vis', Finset.mem_insert] at hx; exact hx.resolve_left hxw
          rcases hcl x hxv y hxy with hyvis | rfl
          · exact Or.inl (by simp [vis', hyvis])
          · have hyw : y = w := hM.eq_of_adj_left hxy hw.1
            exact Or.inl (by simp [vis', hyw])
      obtain ⟨v, q, hqsupp, hqpath, hqdisj, hqiso⟩ := ih w vis' hw_in hcl' rest hrest
      have hu_not_q : u ∉ q.support := by
        intro huq
        rw [hqsupp] at huq
        rcases hqdisj u huq with huw_eq | hunot
        · exact G.loopless.irrefl u (huw_eq ▸ huw)
        · exact hunot (by simp [vis', hu])
      refine ⟨v, Walk.cons huw q, by simp [hqsupp], Walk.IsPath.cons hqpath hu_not_q, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hqdisj x hx' with rfl | hxnot
          · exact Or.inr hw.2
          · exact Or.inr fun hxv ↦ hxnot (by simp [vis', hxv])
      · intro x hx y hxy
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · left
          have hyw : y = w := hM.eq_of_adj_left hxy hw.1
          subst hyw
          exact (Walk.cons huw q).adj_toSubgraph_iff_mem_edges.mpr (by simp)
        · rcases hqiso x hxq y hxy with hqadj | ⟨rfl, _⟩
          · left
            exact (Walk.cons huw q).adj_toSubgraph_iff_mem_edges.mpr
              (List.mem_cons_of_mem _ (q.adj_toSubgraph_iff_mem_edges.mp hqadj))
          · left
            have hyu : y = u := hM.eq_of_adj_left hxy hw.1.symm
            subst hyu
            exact ((Walk.cons huw q).adj_toSubgraph_iff_mem_edges.mpr (by simp)).symm
    · rw [PMF.mem_support_bind_iff] at hl
      rcases hl with ⟨w, hwN, hrest_map⟩
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hwN
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwN
      rw [PMF.mem_support_map_iff] at hrest_map
      rcases hrest_map with ⟨rest, hrest, rfl⟩
      let vis' : Finset V := by classical exact insert w vis
      have hw_in : w ∈ vis' := by simp [vis']
      have hcl' : ∀ x ∈ vis', ∀ y, M.Adj x y → y ∈ vis' ∨ x = w := by
        intro x hx y hxy
        by_cases hxw : x = w
        · exact Or.inr hxw
        · have hxv : x ∈ vis := by
            simp only [vis', Finset.mem_insert] at hx; exact hx.resolve_left hxw
          rcases hcl x hxv y hxy with hyvis | rfl
          · exact Or.inl (by simp [vis', hyvis])
          · left
            have hyvis : y ∈ vis := by
              by_contra hny; exact h ⟨y, hxy, hny⟩
            simp [vis', hyvis]
      obtain ⟨v, q, hqsupp, hqpath, hqdisj, hqiso⟩ := ih w vis' hw_in hcl' rest hrest
      have hu_not_q : u ∉ q.support := by
        intro huq
        rw [hqsupp] at huq
        rcases hqdisj u huq with rfl | hunot
        · exact hwN.2 hu
        · exact hunot (by simp [vis', hu])
      refine ⟨v, Walk.cons hwN.1 q, by simp [hqsupp], Walk.IsPath.cons hqpath hu_not_q, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · rcases hqdisj x hx' with rfl | hxnot
          · exact Or.inr hwN.2
          · exact Or.inr fun hxv ↦ hxnot (by simp [vis', hxv])
      · intro x hx y hxy
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · right
          refine ⟨rfl, ?_⟩
          by_contra hny; exact h ⟨y, hxy, hny⟩
        · rcases hqiso x hxq y hxy with hqadj | ⟨hxw, hyvis'⟩
          · left
            exact (Walk.cons hwN.1 q).adj_toSubgraph_iff_mem_edges.mpr
              (List.mem_cons_of_mem _ (q.adj_toSubgraph_iff_mem_edges.mp hqadj))
          · exfalso
            subst hxw
            have hyx : y ≠ x := G.ne_of_adj (M.adj_sub hxy.symm)
            have hyvis : y ∈ vis := by
              simp only [vis', Finset.mem_insert] at hyvis'; exact hyvis'.resolve_left hyx
            rcases hcl y hyvis x hxy.symm with hxvis | rfl
            · exact hwN.2 hxvis
            · exact h ⟨x, hxy.symm, hwN.2⟩
    · rw [PMF.mem_support_pure_iff] at hl
      subst hl
      refine ⟨u, Walk.nil, rfl, Walk.IsPath.nil, ?_, ?_⟩
      · intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl hx
      · intro x hx y hxy
        simp only [Walk.support_nil, List.mem_singleton] at hx
        subst hx
        right
        refine ⟨rfl, ?_⟩
        by_contra hny; exact h ⟨y, hxy, hny⟩

/-- **Path-isolation guarantee of `\dynrand` (`main.tex:524`)**: every list in the support of
`alternatingWalkPMF G M budget u` is the vertex sequence of a cycle-free simple path `p` in `G`
starting at `u` such that no vertex on `p` is incident to a matched edge outside `p`. -/
theorem alternatingWalkPMF_support_isolated_path [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (budget : ℕ) (u : V) {l : List V}
    (hl : l ∈ (alternatingWalkPMF G M budget u).support) :
    ∃ (v : V) (p : G.Walk u v),
      p.support = l ∧ p.IsPath ∧ IsPathIsolatedFromMatching M p := by
  have hcl : ∀ x ∈ ({u} : Finset V), ∀ y, M.Adj x y → y ∈ ({u} : Finset V) ∨ x = u :=
    fun x hx _ _ ↦ Or.inr (Finset.mem_singleton.mp hx)
  obtain ⟨v, p, hsupp, hpath, _, hiso⟩ :=
    alternatingWalkAux_support_valid hM budget u {u} (Finset.mem_singleton_self u) hcl l hl
  refine ⟨v, p, hsupp, hpath, isPathIsolatedFromMatching_iff.mpr fun x hx y hxy ↦ ?_⟩
  rcases hiso x hx y hxy with hadj | ⟨rfl, hyu⟩
  · exact hadj
  · exact (G.loopless.irrefl x (M.adj_sub (Finset.mem_singleton.mp hyu ▸ hxy))).elim

/-! ### Hit Probability Lower Bound & Independent Trial Amplification (`main.tex:658, 1168-1170`) -/

/-- General prefix-hit probability lower bound for `alternatingWalkAux` on any `M`-compatible
simple alternating path `p` of length `≤ budget`. -/
private lemma alternatingWalkAux_prefix_prob_ge [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {Δ : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) :
    ∀ {u v : V} (p : G.Walk u v) (budget : ℕ) (vis : Finset V),
      p.IsPath → p.length ≤ budget →
      u ∈ vis →
      (∀ x ∈ p.support, x = u ∨ x ∉ vis) →
      (∀ i < p.length,
        (∃ z, M.Adj (p.getVert i) z ∧ z ∉ vis ∧ ∀ j ≤ i, p.getVert j ≠ z) →
          M.Adj (p.getVert i) (p.getVert (i + 1))) →
      ((Δ : ℝ≥0∞)⁻¹) ^ p.length ≤
        (alternatingWalkAux G M budget u vis).toOuterMeasure {l | p.support <+: l} := by
  rintro _ _ p
  induction p with
  | @nil u =>
    intro budget vis _ _ _ _ _
    simp only [Walk.length_nil, pow_zero, Walk.support_nil]
    have huniv : ∀ l ∈ (alternatingWalkAux G M budget u vis).support, [u] <+: l := by
      intro l hl
      obtain ⟨tl, rfl⟩ := alternatingWalkAux_support_head budget u vis l hl
      exact ⟨tl, rfl⟩
    have hcompl : (alternatingWalkAux G M budget u vis).toOuterMeasure {l | [u] <+: l}ᶜ = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_eq_zero_iff.mpr fun l ↦ ?_
      by_cases hl : l ∈ (alternatingWalkAux G M budget u vis).support
      · have hmem : l ∉ ({l | [u] <+: l}ᶜ : Set (List V)) := fun h ↦ h (huniv l hl)
        simp [Set.indicator_of_notMem hmem]
      · rw [PMF.mem_support_iff, not_not] at hl
        simp [hl]
    have hsum := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
      (alternatingWalkAux G M budget u vis) {l | [u] <+: l}
    rw [hcompl, add_zero] at hsum
    exact le_of_eq hsum.symm
  | @cons u w v hadj tail ih =>
    intro budget vis hpath hlen hu hdisj hcompat
    cases budget with
    | zero => simp at hlen
    | succ k =>
      have hw_not_vis : w ∉ vis := by
        rcases hdisj w (by simp) with hwu | hwn
        · exact (G.ne_of_adj hadj hwu.symm).elim
        · exact hwn
      have htail_path : tail.IsPath := hpath.of_cons
      have htail_len : tail.length ≤ k := by simpa using hlen
      let vis' : Finset V := by classical exact insert w vis
      have htail_disj : ∀ x ∈ tail.support, x = w ∨ x ∉ vis' := by
        intro x hx
        by_cases hxw : x = w
        · exact Or.inl hxw
        · right
          intro hxv'
          have hxv : x ∈ vis := by
            simp only [vis', Finset.mem_insert] at hxv'; exact hxv'.resolve_left hxw
          rcases hdisj x (List.mem_cons_of_mem _ hx) with rfl | hxnv
          · have hnd := hpath.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hx
          · exact hxnv hxv
      have htail_compat : ∀ i (hi : i < tail.length),
          (∃ z, M.Adj (tail.getVert i) z ∧ z ∉ vis' ∧ ∀ j ≤ i, tail.getVert j ≠ z) →
            M.Adj (tail.getVert i) (tail.getVert (i + 1)) := by
        intro i hi ⟨z, hMz, hz_not', hz_prev⟩
        have hz_not : z ∉ vis := fun hzv ↦ hz_not' (by simp [vis', hzv])
        have hcompat' := hcompat (i + 1) (by simpa using hi)
        refine hcompat' ⟨z, hMz, hz_not, fun j hj ↦ ?_⟩
        cases j with
        | zero =>
          simp only [Walk.getVert_zero]
          intro huz; subst huz; exact hz_not hu
        | succ m =>
          exact hz_prev m (by omega)
      have hih := ih k vis' htail_path htail_len (by simp [vis']) htail_disj htail_compat
      have hΔ_le : (Δ : ℝ≥0∞)⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]
        exact_mod_cast hΔ1
      simp only [alternatingWalkAux]
      split_ifs with hM_ex hN
      · -- Deterministic matched step: `Classical.choose hM_ex` must be `w`
        obtain ⟨z₀, hMz₀, hz₀_nv⟩ := hM_ex
        have hMuw : M.Adj u w := by
          have hc0 := hcompat 0 (by simp)
          simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at hc0
          exact hc0 ⟨z₀, hMz₀, hz₀_nv, fun j hj ↦ by
            have hj0 : j = 0 := by omega
            subst hj0; simp only [Walk.getVert_zero]
            intro heq; subst heq; exact hz₀_nv hu⟩
        have hch : Classical.choose (⟨z₀, hMz₀, hz₀_nv⟩ : ∃ z, M.Adj u z ∧ z ∉ vis) = w :=
          hM.eq_of_adj_left (Classical.choose_spec (⟨z₀, hMz₀, hz₀_nv⟩ :
            ∃ z, M.Adj u z ∧ z ∉ vis)).1 hMuw
        have hmap_eq : (alternatingWalkAux G M k (Classical.choose (⟨z₀, hMz₀, hz₀_nv⟩ :
            ∃ z, M.Adj u z ∧ z ∉ vis))
            (by classical exact insert (Classical.choose (⟨z₀, hMz₀, hz₀_nv⟩ :
              ∃ z, M.Adj u z ∧ z ∉ vis)) vis)).map (u :: ·) =
            (alternatingWalkAux G M k w vis').map (u :: ·) := by
          simp only [hch, vis']
        rw [hmap_eq, PMF.toOuterMeasure_map_apply]
        have hpre : {rest | tail.support <+: rest} ⊆
            (u :: ·) ⁻¹' {l | (Walk.cons hadj tail).support <+: l} := by
          intro rest ⟨s, hs⟩
          exact ⟨s, by simp [Walk.support_cons, ← hs]⟩
        calc ((Δ : ℝ≥0∞)⁻¹) ^ (Walk.cons hadj tail).length
            = ((Δ : ℝ≥0∞)⁻¹) ^ tail.length * (Δ : ℝ≥0∞)⁻¹ := by
              rw [Walk.length_cons, pow_succ]
          _ ≤ ((Δ : ℝ≥0∞)⁻¹) ^ tail.length * 1 := by gcongr
          _ = ((Δ : ℝ≥0∞)⁻¹) ^ tail.length := mul_one _
          _ ≤ (alternatingWalkAux G M k w vis').toOuterMeasure {rest | tail.support <+: rest} := hih
          _ ≤ (alternatingWalkAux G M k w vis').toOuterMeasure
                ((u :: ·) ⁻¹' {l | (Walk.cons hadj tail).support <+: l}) :=
              (alternatingWalkAux G M k w vis').toOuterMeasure.mono hpre
      · -- Random non-matching step: `w` is an eligible neighbor, chosen with prob `≥ Δ⁻¹`
        let _ : DecidablePred (fun x : V ↦ G.Adj u x ∧ x ∉ vis) :=
          Classical.decPred fun x : V ↦ G.Adj u x ∧ x ∉ vis
        let N : Finset V := Finset.univ.filter fun x ↦ G.Adj u x ∧ x ∉ vis
        have hN' : N.Nonempty := hN
        have hwN : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj, hw_not_vis⟩
        have hNcard : N.card ≤ Δ := by
          have hsub : (N : Set V) ⊆ G.neighborSet u := fun x hx ↦
            (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
          have hnc : N.card ≤ (G.neighborSet u).ncard := by
            rw [← Set.ncard_coe_finset N]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          exact hnc.trans (hΔ u)
        have hprob_w : (Δ : ℝ≥0∞)⁻¹ ≤
            (Cslib.Probability.PMF.uniformOfFinset N hN').toOuterMeasure {w} := by
          rw [PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFinset_apply]
          simp only [hwN, ↓reduceIte]
          exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hNcard)
        have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal
          (Cslib.Probability.PMF.uniformOfFinset N hN')
          (fun x ↦ (alternatingWalkAux G M k x (by classical exact insert x vis)).map (u :: ·))
          {w} {l | (Walk.cons hadj tail).support <+: l}
          (s₂ := ((Δ : ℝ≥0∞)⁻¹) ^ tail.length) hprob_w (fun x _ hxw ↦ by
            simp only [Set.mem_singleton_iff] at hxw
            subst hxw
            rw [PMF.toOuterMeasure_map_apply]
            have hpre : {rest | tail.support <+: rest} ⊆
                (u :: ·) ⁻¹' {l | (Walk.cons hadj tail).support <+: l} := by
              intro rest ⟨s, hs⟩; exact ⟨s, by simp [Walk.support_cons, ← hs]⟩
            exact hih.trans ((alternatingWalkAux G M k x vis').toOuterMeasure.mono hpre))
        rw [Walk.length_cons, pow_succ']
        exact hbind
      · -- Contradiction: `w` IS an eligible neighbor, so `N` is nonempty
        exfalso
        let _ : DecidablePred (fun x : V ↦ G.Adj u x ∧ x ∉ vis) :=
          Classical.decPred fun x : V ↦ G.Adj u x ∧ x ∉ vis
        exact hN ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj, hw_not_vis⟩⟩

/-- **Hit-probability bound for unweighted augmenting paths (`main.tex:658`, `1168-1169`)**:
on a finite graph of maximum degree `≤ Δ` (`1 ≤ Δ`), starting `alternatingWalkPMF` at the free
start endpoint `u` of any unweighted augmenting path `p` (`M.IsAugmentingPath p`) with edge budget
`budget ≥ p.length` hits `p` as a prefix with probability at least `(1 / Δ) ^ p.length`. -/
theorem alternatingWalkPMF_augPath_prob_ge [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {Δ : ℕ} (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    {u v : V} {p : G.Walk u v} (hp : M.IsAugmentingPath p)
    {budget : ℕ} (hbud : p.length ≤ budget) :
    ((Δ : ℝ≥0∞)⁻¹) ^ p.length ≤
      (alternatingWalkPMF G M budget u).toOuterMeasure {l | p.support <+: l} := by
  refine alternatingWalkAux_prefix_prob_ge hM hΔ1 hΔ p budget {u} hp.isPath hbud
    (Finset.mem_singleton_self u) (fun x _ ↦ by
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr (by simp [hxu])) (fun i hi ⟨z, hMz, hz_nu, hz_prev⟩ ↦ ?_)
  -- Every vertex `p.getVert i` with `i = 0` is free (`start_notMem`), so `1 ≤ i < p.length`.
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [Walk.getVert_zero] at hMz
    exact hp.start_notMem (M.edge_vert hMz)
  -- At internal vertex `p.getVert i`, `p` has two distinct edges: `(i-1, i)` and `(i, i+1)`.
  have h1 := Walk.getElem_edges (p := p) (i := i - 1) (by rw [p.length_edges]; omega)
  have h2 := Walk.getElem_edges (p := p) (i := i) (by rw [p.length_edges]; omega)
  have hidx : i - 1 + 1 = i := by omega
  rw [hidx] at h1
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
    have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) heq
    omega
  have ha := hp.isAlternating hne
    (p.adj_toSubgraph_iff_mem_edges.mpr (h1 ▸ List.getElem_mem _)).symm
    (p.adj_toSubgraph_iff_mem_edges.mpr (h2 ▸ List.getElem_mem _))
  simp only [Subgraph.spanningCoe_adj] at ha
  -- Since `z ≠ p.getVert (i - 1)` (by `hz_prev`), the previous edge `(i-1, i)` is NOT in `M`,
  -- so by alternation `(i, i+1)` IS in `M`!
  have hprev_notM : ¬M.Adj (p.getVert i) (p.getVert (i - 1)) := fun hMp ↦
    hz_prev (i - 1) (by omega) (hM.eq_of_adj_left hMp hMz)
  by_contra hnext_notM
  exact hprev_notM (ha.mpr hnext_notM)

/-- Independent repetition of a `PMF` for `k` trials, returning the list of `k` outcomes. -/
noncomputable def repeatTrialsPMF {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | k + 1 => μ.bind fun x ↦ (repeatTrialsPMF μ k).map (x :: ·)

/-- Exact miss probability across `k` independent trials:
`P(∀ x ∈ xs, x ∉ good) = P(X ∉ good) ^ k`. -/
theorem repeatTrialsPMF_miss_eq {α : Type*} (μ : PMF α) (good : Set α) :
    ∀ k : ℕ,
      (repeatTrialsPMF μ k).toOuterMeasure {xs | ∀ x ∈ xs, x ∉ good} =
        (μ.toOuterMeasure goodᶜ) ^ k
  | 0 => by
      simp [repeatTrialsPMF, PMF.toOuterMeasure_pure_apply]
  | k + 1 => by
      rw [repeatTrialsPMF, PMF.toOuterMeasure_bind_apply, pow_succ']
      have hterm : ∀ x : α,
          μ x * ((repeatTrialsPMF μ k).map (x :: ·)).toOuterMeasure {xs | ∀ y ∈ xs, y ∉ good} =
            (μ x * goodᶜ.indicator (1 : α → ℝ≥0∞) x) * (μ.toOuterMeasure goodᶜ) ^ k := by
        intro x
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hx : x ∈ good
        · have hpre : (x :: ·) ⁻¹' {xs | ∀ y ∈ xs, y ∉ good} = ∅ := by
            ext xs; simp [hx]
          have hnc : x ∉ goodᶜ := fun h ↦ h hx
          simp [hpre, Set.indicator_of_notMem hnc]
        · have hpre : (x :: ·) ⁻¹' {xs | ∀ y ∈ xs, y ∉ good} = {xs | ∀ y ∈ xs, y ∉ good} := by
            ext xs; simp [hx]
          have hc : x ∈ goodᶜ := hx
          rw [hpre, repeatTrialsPMF_miss_eq μ good k, Set.indicator_of_mem hc, Pi.one_apply,
            mul_one]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

/-- Pure analytic inequality from `main.tex:1169`: for `Δ ≥ 1`, `n ≥ 1`, `L : ℕ`, and
`λ ≥ Δ^L * log n`, we have `(1 - 1 / Δ^L)^λ ≤ exp(-λ / Δ^L) ≤ 1 / n`. -/
theorem one_sub_inv_pow_le_inv_n {Δ L n lam : ℕ} (hΔ : 1 ≤ Δ) (hn : 1 ≤ n)
    (hlam : (Δ : ℝ) ^ L * Real.log (n : ℝ) ≤ (lam : ℝ)) :
    (1 - 1 / (Δ : ℝ) ^ L) ^ lam ≤ Real.exp (-(lam : ℝ) / (Δ : ℝ) ^ L) ∧
    Real.exp (-(lam : ℝ) / (Δ : ℝ) ^ L) ≤ 1 / (n : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔL_pos : (0 : ℝ) < (Δ : ℝ) ^ L := pow_pos hΔ_pos L
  have hΔL_ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast hΔ)
  have hbase_nn : 0 ≤ 1 - 1 / (Δ : ℝ) ^ L := by
    have : 1 / (Δ : ℝ) ^ L ≤ 1 := (div_le_one hΔL_pos).mpr hΔL_ge1
    linarith
  have hstep : 1 - 1 / (Δ : ℝ) ^ L ≤ Real.exp (-(1 / (Δ : ℝ) ^ L)) := by
    have h := Real.add_one_le_exp (-(1 / (Δ : ℝ) ^ L))
    linarith
  constructor
  · calc (1 - 1 / (Δ : ℝ) ^ L) ^ lam
        ≤ (Real.exp (-(1 / (Δ : ℝ) ^ L))) ^ lam := pow_le_pow_left₀ hbase_nn hstep lam
      _ = Real.exp ((lam : ℝ) * (-(1 / (Δ : ℝ) ^ L))) := (Real.exp_nat_mul _ lam).symm
      _ = Real.exp (-(lam : ℝ) / (Δ : ℝ) ^ L) := by ring_nf
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le : Real.log (n : ℝ) ≤ (lam : ℝ) / (Δ : ℝ) ^ L := by
      rw [le_div_iff₀ hΔL_pos, mul_comm]
      exact hlam
    calc Real.exp (-(lam : ℝ) / (Δ : ℝ) ^ L)
        ≤ Real.exp (-Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div]
          linarith
      _ = (Real.exp (Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = 1 / (n : ℝ) := by rw [Real.exp_log hn_pos, one_div]

/-- **Probabilistic amplification bound (`main.tex:658`, `1168-1170`)**: if a single trial hits
`good` with probability at least `(1 / Δ)^L` (`Δ ≥ 1`), then `lam ≥ Δ^L * log n` (`n ≥ 1`)
independent trials all miss `good` with real probability at most `1 / n`. -/
theorem repeatTrialsPMF_miss_prob_le_inv_n {α : Type*} (μ : PMF α) (good : Set α)
    {Δ L n lam : ℕ} (hΔ : 1 ≤ Δ) (hn : 1 ≤ n)
    (hhit : ((Δ : ℝ≥0∞)⁻¹) ^ L ≤ μ.toOuterMeasure good)
    (hlam : (Δ : ℝ) ^ L * Real.log (n : ℝ) ≤ (lam : ℝ)) :
    ((repeatTrialsPMF μ lam).toOuterMeasure {xs | ∀ x ∈ xs, x ∉ good}).toReal ≤
      (1 - 1 / (Δ : ℝ) ^ L) ^ lam ∧
    (1 - 1 / (Δ : ℝ) ^ L) ^ lam ≤ 1 / (n : ℝ) := by
  have hcompl_eq : ((repeatTrialsPMF μ lam).toOuterMeasure {xs | ∀ x ∈ xs, x ∉ good}).toReal =
      ((μ.toOuterMeasure goodᶜ).toReal) ^ lam := by
    rw [repeatTrialsPMF_miss_eq μ good lam, ENNReal.toReal_pow]
  have hcompl_le : (μ.toOuterMeasure goodᶜ).toReal ≤ 1 - 1 / (Δ : ℝ) ^ L := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ good
    have hhit_real : 1 / (Δ : ℝ) ^ L ≤ (μ.toOuterMeasure good).toReal := by
      have hne : μ.toOuterMeasure good ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top μ good
      have hle := ENNReal.toReal_mono hne hhit
      rwa [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div,
        one_div_pow] at hle
    linarith
  have h1 := one_sub_inv_pow_le_inv_n hΔ hn hlam
  refine ⟨?_, h1.1.trans h1.2⟩
  rw [hcompl_eq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hcompl_le lam

/-! ### Refutation of Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`) -/

/-- Family of `N` disjoint 4-cycles on `Fin N × Fin 4` (`n = 4N` vertices, constant maximum
degree `Δ = 2`) refuting Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`). -/
def dynRandCounterGraph (N : ℕ) : SimpleGraph (Fin N × Fin 4) where
  Adj u v := u.1 = v.1 ∧ ((u.2.val + 1) % 4 = v.2.val ∨ (v.2.val + 1) % 4 = u.2.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by rcases h.2 with h1 | h1 <;> omega⟩

/-- Strictly positive integer edge weights `{a, 2a - 1}` (`a ≥ 2`) on `N` disjoint copies of `C_4`:
matched edges `{0, 1}` and `{2, 3}` have weight `a`; alternate edges `{1, 2}` and `{3, 0}` have
weight `2a - 1`. -/
def dynRandCounterWeight (N a : ℕ) : Sym2 (Fin N × Fin 4) → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if (u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0) ∨
       (u.2.val = 2 ∧ v.2.val = 3) ∨ (u.2.val = 3 ∧ v.2.val = 2)
    then (a : ℝ) else (2 * (a : ℝ) - 1),
    fun u v ↦ by
      dsimp only
      by_cases h : (u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0) ∨
          (u.2.val = 2 ∧ v.2.val = 3) ∨ (u.2.val = 3 ∧ v.2.val = 2)
      · have h' : (v.2.val = 0 ∧ u.2.val = 1) ∨ (v.2.val = 1 ∧ u.2.val = 0) ∨
            (v.2.val = 2 ∧ u.2.val = 3) ∨ (v.2.val = 3 ∧ u.2.val = 2) := by tauto
        simp only [h, h', ↓reduceIte]
      · have h' : ¬((v.2.val = 0 ∧ u.2.val = 1) ∨ (v.2.val = 1 ∧ u.2.val = 0) ∨
            (v.2.val = 2 ∧ u.2.val = 3) ∨ (v.2.val = 3 ∧ u.2.val = 2)) := by tauto
        simp only [h, h', ↓reduceIte]⟩

/-- The trapped matching `M` on `N` disjoint 4-cycles: edges `{(i, 0), (i, 1)}` and
`{(i, 2), (i, 3)}` in every copy `i : Fin N` (weight `2aN`). -/
def dynRandCounterMatching (N : ℕ) : (dynRandCounterGraph N).Subgraph where
  verts := Set.univ
  Adj u v := u.1 = v.1 ∧
    ((u.2.val = 0 ∧ v.2.val = 1) ∨ (u.2.val = 1 ∧ v.2.val = 0) ∨
     (u.2.val = 2 ∧ v.2.val = 3) ∨ (u.2.val = 3 ∧ v.2.val = 2))
  adj_sub := by
    intro u v ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩

/-- The unique maximum weight matching `M*` on `N` disjoint 4-cycles: edges `{(i, 1), (i, 2)}` and
`{(i, 3), (i, 0)}` in every copy `i : Fin N` (weight `(4a - 2)N`). -/
def dynRandCounterOptMatching (N : ℕ) : (dynRandCounterGraph N).Subgraph where
  verts := Set.univ
  Adj u v := u.1 = v.1 ∧
    ((u.2.val = 1 ∧ v.2.val = 2) ∨ (u.2.val = 2 ∧ v.2.val = 1) ∨
     (u.2.val = 3 ∧ v.2.val = 0) ∨ (u.2.val = 0 ∧ v.2.val = 3))
  adj_sub := by
    intro u v ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩

private lemma dynRandCounterGraph_deg_eq_two (N : ℕ) (u : Fin N × Fin 4) :
    ((dynRandCounterGraph N).neighborSet u).ncard = 2 := by
  classical
  rcases u with ⟨i, c⟩
  have hset : (dynRandCounterGraph N).neighborSet (i, c) =
      {(i, ⟨(c.val + 1) % 4, Nat.mod_lt _ (by omega)⟩),
       (i, ⟨(c.val + 3) % 4, Nat.mod_lt _ (by omega)⟩)} := by
    ext ⟨j, d⟩
    simp only [SimpleGraph.mem_neighborSet, dynRandCounterGraph, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h | h⟩
      · left; exact ⟨rfl, Fin.ext h.symm⟩
      · right; exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
    · rintro (⟨rfl, hd⟩ | ⟨rfl, hd⟩)
      · have hv := congrArg Fin.val hd; dsimp only at hv; exact ⟨rfl, Or.inl hv.symm⟩
      · have hv := congrArg Fin.val hd; dsimp only at hv; exact ⟨rfl, Or.inr (by omega)⟩
  have hne : ((i, ⟨(c.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) : Fin N × Fin 4) ≠
      (i, ⟨(c.val + 3) % 4, Nat.mod_lt _ (by omega)⟩) := by
    intro h
    have hv := congrArg (fun p : Fin N × Fin 4 ↦ p.2.val) h
    dsimp only at hv; omega
  rw [hset, Set.ncard_pair hne]

private lemma dynRandCounterMatching_isMatching (N : ℕ) :
    (dynRandCounterMatching N).IsMatching := by
  rintro ⟨i, c⟩ _
  fin_cases c
  · refine ⟨(i, 1), ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 0), ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 3), ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 2), ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all

private lemma dynRandCounterOptMatching_isMatching (N : ℕ) :
    (dynRandCounterOptMatching N).IsMatching := by
  rintro ⟨i, c⟩ _
  fin_cases c
  · refine ⟨(i, 3), ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 2), ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 1), ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all
  · refine ⟨(i, 0), ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, fun ⟨j, d⟩ ⟨hij, h⟩ ↦ ?_⟩
    subst hij; fin_cases d <;> simp_all

private lemma dynRandCounter_weights_exact (N a : ℕ) :
    matchingWeight (dynRandCounterWeight N a) (dynRandCounterMatching N) =
      2 * (a : ℝ) * (N : ℝ) ∧
    matchingWeight (dynRandCounterWeight N a) (dynRandCounterOptMatching N) =
      (4 * (a : ℝ) - 2) * (N : ℝ) := by
  classical
  let fM : Fin N × Bool → Sym2 (Fin N × Fin 4) := fun ⟨i, b⟩ ↦
    if b then s((i, 0), (i, 1)) else s((i, 2), (i, 3))
  let fO : Fin N × Bool → Sym2 (Fin N × Fin 4) := fun ⟨i, b⟩ ↦
    if b then s((i, 1), (i, 2)) else s((i, 3), (i, 0))
  have hfM_inj : Function.Injective fM := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp only [fM, ↓reduceIte, Bool.false_eq_true] at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg (·, false) (congrArg Prod.fst h1)
      · simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg (·, true) (congrArg Prod.fst h1)
      · simp at h1
  have hfO_inj : Function.Injective fO := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    cases b₁ <;> cases b₂ <;> simp only [fO, ↓reduceIte, Bool.false_eq_true] at h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg (·, false) (congrArg Prod.fst h1)
      · simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg (·, true) (congrArg Prod.fst h1)
      · simp at h1
  have hM_edge : (dynRandCounterMatching N).edgeSet = (Finset.univ.image fM : Set _) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨i, c⟩; rcases v with ⟨j, d⟩
      simp only [Subgraph.mem_edgeSet, dynRandCounterMatching, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool, fM, ↓reduceIte,
          Bool.false_eq_true]
      constructor
      · rintro ⟨rfl, h⟩
        refine ⟨i, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · right; rw [Sym2.eq_swap]; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · left; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · left; rw [Sym2.eq_swap]; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
      · rintro ⟨k, h | h⟩ <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hO_edge : (dynRandCounterOptMatching N).edgeSet = (Finset.univ.image fO : Set _) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨i, c⟩; rcases v with ⟨j, d⟩
      simp only [Subgraph.mem_edgeSet, dynRandCounterOptMatching, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool, fO, ↓reduceIte,
          Bool.false_eq_true]
      constructor
      · rintro ⟨rfl, h⟩
        refine ⟨i, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · right; rw [Sym2.eq_swap]; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · left; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
        · left; rw [Sym2.eq_swap]; congr 1
          · exact Prod.ext rfl (Fin.ext h1.symm)
          · exact Prod.ext rfl (Fin.ext h2.symm)
      · rintro ⟨k, h | h⟩ <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  constructor
  · rw [matchingWeight_eq_edgeSetWeight, hM_edge, edgeSetWeight_eq_sum_finset,
      Finset.sum_image (fun x _ y _ h ↦ hfM_inj h)]
    have hconst : ∀ x ∈ (Finset.univ : Finset (Fin N × Bool)),
        dynRandCounterWeight N a (fM x) = (a : ℝ) := fun ⟨i, b⟩ _ ↦ by
      cases b <;> simp [fM, dynRandCounterWeight]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [matchingWeight_eq_edgeSetWeight, hO_edge, edgeSetWeight_eq_sum_finset,
      Finset.sum_image (fun x _ y _ h ↦ hfO_inj h)]
    have hconst : ∀ x ∈ (Finset.univ : Finset (Fin N × Bool)),
        dynRandCounterWeight N a (fO x) = 2 * (a : ℝ) - 1 := fun ⟨i, b⟩ _ ↦ by
      cases b <;> simp [fO, dynRandCounterWeight]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

private lemma dynRandCounterOptMatching_isMaximum {N a : ℕ} (ha : 1 ≤ a) :
    IsMaximumWeightMatching (dynRandCounterWeight N a) (dynRandCounterOptMatching N) := by
  classical
  refine ⟨dynRandCounterOptMatching_isMatching N, fun M' hM' ↦ ?_⟩
  rw [(dynRandCounter_weights_exact N a).2, matchingWeight_eq_edgeSetWeight,
    edgeSetWeight_eq_sum_toFinset _ (Set.toFinite _)]
  have hle : ∀ e ∈ (Set.toFinite M'.edgeSet).toFinset,
      dynRandCounterWeight N a e ≤ 2 * (a : ℝ) - 1 := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [dynRandCounterWeight, Sym2.lift_mk]
      split_ifs <;> linarith [show (1 : ℝ) ≤ a by exact_mod_cast ha]
  have hcard : M'.edgeSet.ncard ≤ 2 * N := by
    have h2m := hM'.ncard_verts_eq_two_mul
    have hv : M'.verts.ncard ≤ 4 * N := by
      calc M'.verts.ncard ≤ (Set.univ : Set (Fin N × Fin 4)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 4 * N := by
            rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]; omega
    omega
  calc ∑ e ∈ (Set.toFinite M'.edgeSet).toFinset, dynRandCounterWeight N a e
      ≤ ∑ _e ∈ (Set.toFinite M'.edgeSet).toFinset, (2 * (a : ℝ) - 1) := Finset.sum_le_sum hle
    _ = ((Set.toFinite M'.edgeSet).toFinset.card : ℝ) * (2 * (a : ℝ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) * (2 * (a : ℝ) - 1) := by
        have hc : ((Set.toFinite M'.edgeSet).toFinset.card : ℝ) ≤ 2 * (N : ℝ) := by
          rw [← Set.ncard_eq_toFinset_card M'.edgeSet (Set.toFinite M'.edgeSet)]
          exact_mod_cast hcard
        nlinarith [show (1 : ℝ) ≤ a by exact_mod_cast ha]
    _ = (4 * (a : ℝ) - 2) * (N : ℝ) := by ring

/-- **Core Structural Impossibility Lemma**: on `N` disjoint weighted `C_4` copies with `a ≥ 1`,
for EVERY simple path `p` satisfying `\dynrand`'s isolation invariant `IsPathIsolatedFromMatching`
(`main.tex:524`), replacing the matching along `p` by the optimal path DP matching (`algo:dynprog`)
cannot increase the matching weight. -/
theorem dynRandCounter_no_improving_isolated_path {N a : ℕ} (ha : 1 ≤ a)
    {u v : Fin N × Fin 4} (p : (dynRandCounterGraph N).Walk u v) (hp : p.IsPath)
    (hiso : IsPathIsolatedFromMatching (dynRandCounterMatching N) p) :
    matchingWeight (dynRandCounterWeight N a)
        (replaceOnPath (dynRandCounterMatching N) (dynRandCounterWeight N a) p) ≤
      matchingWeight (dynRandCounterWeight N a) (dynRandCounterMatching N) := by
  classical
  let G := dynRandCounterGraph N
  let w := dynRandCounterWeight N a
  let M := dynRandCounterMatching N
  have hM : M.IsMatching := dynRandCounterMatching_isMatching N
  have hiso' := isPathIsolatedFromMatching_iff.mp hiso
  have hw_nn : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [w, dynRandCounterWeight, Sym2.lift_mk]
      split_ifs <;> linarith [show (1 : ℝ) ≤ a by exact_mod_cast ha]
  -- By `replaceOnPath_weight_gt_iff`, it suffices to show `w(pathDPSubgraph w p) ≤ w(M ∩ p)`.
  by_contra hgt
  push Not at hgt
  have hdp_gt' := (replaceOnPath_weight_gt_iff M w p).mp hgt
  have hinter_eq : (M ⊓ p.toSubgraph).edgeSet = M.edgeSet ∩ p.toSubgraph.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y => simp [Subgraph.mem_edgeSet]
  have hdp_gt : edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) <
      matchingWeight w (pathDPSubgraph w p) := by
    rwa [matchingWeight_eq_edgeSetWeight, hinter_eq] at hdp_gt'
  -- All vertices of `p` lie in a single copy `u.1 : Fin N`
  have hsame : ∀ {a₁ b₁ : Fin N × Fin 4} (q : G.Walk a₁ b₁), ∀ x ∈ q.support, x.1 = a₁.1 := by
    intro a₁ b₁ q
    induction q with
    | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; rfl
    | @cons x₁ x₂ y₁ hadj tail ih =>
      intro x hx
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact (ih x hx').trans hadj.1.symm
  -- Since `p` is a simple path inside a 4-vertex component, `p.length ≤ 3`
  have hlen_le : p.length ≤ 3 := by
    have hsub : p.support.toFinset ⊆ Finset.univ.image (fun c : Fin 4 ↦ (u.1, c)) := by
      intro x hx
      have hfst := hsame p x (List.mem_toFinset.mp hx)
      exact Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, Prod.ext hfst.symm rfl⟩
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hp.support_nodup,
      Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_fin, Walk.length_support] at h1
    omega
  -- Every vertex in `p.support` is matched in `M`, so its `M`-edge lies on `p` by `hiso`!
  -- In particular, `p` cannot have length `0` or `2` (every `M`-pair `{0,1}` or `{2,3}` is either
  -- completely inside or completely outside `p.support`, so `|p.support|` is even!).
  have hlen_1_or_3 : p.length = 1 ∨ p.length = 3 := by
    -- Show `p.length ≠ 0`: `u ∈ p.support` has an `M`-mate `y`, so `p.toSubgraph.Adj u y`
    have hne0 : p.length ≠ 0 := by
      intro h0
      obtain ⟨y, hyM, _⟩ := hM (show u ∈ M.verts from trivial)
      have hp_adj := hiso' u p.start_mem_support y hyM
      have hmem := p.adj_toSubgraph_iff_mem_edges.mp hp_adj
      have : p.edges = [] := List.eq_nil_of_length_eq_zero (by rw [p.length_edges, h0])
      rw [this] at hmem; simp at hmem
    -- Show `p.length ≠ 2`: if `p.length = 2`, `p.support` has 3 distinct vertices, impossible since
    -- `p.support` is closed under the fixed-point-free involution `M`-mate!
    have hne2 : p.length ≠ 2 := by
      intro h2
      have hcard3 : p.support.toFinset.card = 3 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, h2]
      let S := p.support.toFinset
      have hclosed : ∀ c : Fin 4, (u.1, c) ∈ S →
          (u.1, match c.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) ∈ S := by
        intro c hc
        have hmem : (u.1, c) ∈ p.support := List.mem_toFinset.mp hc
        have hMadj : M.Adj (u.1, c)
            (u.1, match c.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := by
          fin_cases c <;> simp [M, dynRandCounterMatching]
        have hp_a := hiso' _ hmem _ hMadj
        exact List.mem_toFinset.mpr (p.mem_support_of_adj_toSubgraph hp_a.symm)
      have hsub4 : S ⊆ {(u.1, 0), (u.1, 1), (u.1, 2), (u.1, 3)} := by
        intro x hx
        have hfst := hsame p x (List.mem_toFinset.mp hx)
        rcases x with ⟨j, c⟩; dsimp only at hfst; subst hfst
        fin_cases c <;> simp
      -- Either `(u.1, 0) ∈ S ↔ (u.1, 1) ∈ S` and `(u.1, 2) ∈ S ↔ (u.1, 3) ∈ S`, so `S.card` is
      -- even!
      have h01 : (u.1, (0 : Fin 4)) ∈ S ↔ (u.1, (1 : Fin 4)) ∈ S :=
        ⟨fun h ↦ hclosed 0 h, fun h ↦ hclosed 1 h⟩
      have h23 : (u.1, (2 : Fin 4)) ∈ S ↔ (u.1, (3 : Fin 4)) ∈ S :=
        ⟨fun h ↦ hclosed 2 h, fun h ↦ hclosed 3 h⟩
      have hcard_even : Even S.card := by
        by_cases h0 : (u.1, (0 : Fin 4)) ∈ S <;> by_cases h2' : (u.1, (2 : Fin 4)) ∈ S
        · have heq : S = {(u.1, 0), (u.1, 1), (u.1, 2), (u.1, 3)} := by
            refine Finset.Subset.antisymm hsub4 ?_
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact h0
            · exact h01.mp h0
            · exact h2'
            · exact h23.mp h2'
          rw [heq]
          have hc4 :
              ({(u.1, 0), (u.1, 1), (u.1, 2), (u.1, 3)} : Finset (Fin N × Fin 4)).card = 4 := by
            simp
          rw [hc4]; exact ⟨2, rfl⟩
        · have heq : S = {(u.1, 0), (u.1, 1)} := by
            ext x; constructor
            · intro hx
              have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (h2' hx).elim
              · exact (h2' (h23.mpr hx)).elim
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact h0
              · exact h01.mp h0
          rw [heq]; simp
        · have heq : S = {(u.1, 2), (u.1, 3)} := by
            ext x; constructor
            · intro hx
              have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl
              · exact (h0 hx).elim
              · exact (h0 (h01.mpr hx)).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact h2'
              · exact h23.mp h2'
          rw [heq]; simp
        · have heq : S = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl | rfl
            · exact h0 hx
            · exact h0 (h01.mpr hx)
            · exact h2' hx
            · exact h2' (h23.mpr hx)
          rw [heq]; simp
      rcases hcard_even with ⟨m, hm⟩
      change p.support.toFinset.card = m + m at hm
      omega
    omega
  -- Now evaluate `pathDPSubgraph w p` vs `M ∩ p` in both cases (`p.length = 1` or `p.length = 3`)!
  let D := pathDPSubgraph w p
  have hD_match : D.IsMatching := pathDPSubgraph_isMatching w hp
  have hD_sub : D ≤ p.toSubgraph := pathDPSubgraph_le_toSubgraph w p
  rcases hlen_1_or_3 with h1 | h3
  · -- Length 1: `p` has a single edge `e₀`, which MUST be an `M`-edge (weight `a`),
    -- so `D.edgeSet ⊆ {e₀} = M.edgeSet ∩ p.toSubgraph.edgeSet`, hence `w(D) ≤ w(M ∩ p)`!
    have hM_sub : p.toSubgraph.edgeSet ⊆ M.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨z, hzM, _⟩ := hM (show x ∈ M.verts from trivial)
        have hpxz := hiso' x (p.mem_support_of_adj_toSubgraph he) z hzM
        have he_l : s(x, y) ∈ p.edges := p.adj_toSubgraph_iff_mem_edges.mp he
        have hz_l : s(x, z) ∈ p.edges := p.adj_toSubgraph_iff_mem_edges.mp hpxz
        have hlen_e : p.edges.length = 1 := by rw [p.length_edges, h1]
        obtain ⟨e₀, he₀⟩ := List.length_eq_one_iff.mp hlen_e
        rw [he₀, List.mem_singleton] at he_l hz_l
        rw [he_l, ← hz_l]
        exact hzM
    have hD_le : D.edgeSet ⊆ M.edgeSet ∩ p.toSubgraph.edgeSet := fun e he ↦
      ⟨hM_sub (Subgraph.edgeSet_monotone hD_sub he), Subgraph.edgeSet_monotone hD_sub he⟩
    have hle : matchingWeight w D ≤ edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) := by
      rw [matchingWeight_eq_edgeSetWeight]
      exact edgeSetWeight_mono (Set.toFinite _) hD_le fun e he ↦ hw_nn e (M.edgeSet_subset he.1)
    linarith
  · -- Length 3: `p` visits all 4 vertices of copy `u.1`, so `eM1 = {(u.1,0),(u.1,1)}`
    -- and `eM2 = {(u.1,2),(u.1,3)}` lie in `M ∩ p` (weight `2a`), while `p` has only 3 edges total:
    -- `eM1` (wt `a`), `eM2` (wt `a`), and one non-`M` edge `eO` (wt `2a - 1`).
    -- Since `D` is a matching on `p` (at most 2 edges), either `eO ∉ D` (so `D ⊆ {eM1, eM2}`,
    -- wt `≤ 2a`) or `eO ∈ D` (`eO` meets both `eM1` and `eM2`, forcing `D = {eO}`, wt `= 2a - 1`).
    have hall4 : ∀ c : Fin 4, (u.1, c) ∈ p.support := by
      intro c
      by_contra hnc
      have hsub3 : p.support.toFinset ⊆
          (Finset.univ.erase c).image (fun d : Fin 4 ↦ (u.1, d)) := by
        intro x hx
        have hfst := hsame p x (List.mem_toFinset.mp hx)
        have hne : x.2 ≠ c := by
          intro heq
          have hx_eq : x = (u.1, c) := Prod.ext hfst heq
          exact hnc (hx_eq ▸ List.mem_toFinset.mp hx)
        exact Finset.mem_image.mpr ⟨x.2, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
          Prod.ext hfst.symm rfl⟩
      have h1 := Finset.card_le_card hsub3
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, h3,
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin] at h1
      omega
    let eM1 : Sym2 (Fin N × Fin 4) := s((u.1, 0), (u.1, 1))
    let eM2 : Sym2 (Fin N × Fin 4) := s((u.1, 2), (u.1, 3))
    have heM1_p : eM1 ∈ p.toSubgraph.edgeSet :=
      hiso' (u.1, 0) (hall4 0) (u.1, 1) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    have heM2_p : eM2 ∈ p.toSubgraph.edgeSet :=
      hiso' (u.1, 2) (hall4 2) (u.1, 3) ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have heM1_M : eM1 ∈ M.edgeSet := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    have heM2_M : eM2 ∈ M.edgeSet := ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have hneM : eM1 ≠ eM2 := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
    have hMp_ge : 2 * (a : ℝ) ≤ edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) := by
      have hsub : ({eM1, eM2} : Set _) ⊆ M.edgeSet ∩ p.toSubgraph.edgeSet := by
        intro e he; rcases he with rfl | rfl
        · exact ⟨heM1_M, heM1_p⟩
        · exact ⟨heM2_M, heM2_p⟩
      have hdisj : Disjoint ({eM1} : Set _) {eM2} := Set.disjoint_singleton.mpr hneM
      have h2a : edgeSetWeight w ({eM1, eM2} : Set _) = 2 * (a : ℝ) := by
        have hun : ({eM1, eM2} : Set _) = {eM1} ∪ {eM2} := rfl
        rw [hun, edgeSetWeight_union_disjoint _ (Set.finite_singleton _) (Set.finite_singleton _)
          hdisj, edgeSetWeight_singleton, edgeSetWeight_singleton]
        simp [w, dynRandCounterWeight, eM1, eM2]
        ring
      rw [← h2a]
      exact edgeSetWeight_mono (Set.toFinite _) hsub fun e he ↦ hw_nn e (M.edgeSet_subset he.1)
    -- Every edge of `D` lies in copy `u.1`, so `D.edgeSet ⊆ {eM1, eM2, eO1, eO2}`
    let eO1 : Sym2 (Fin N × Fin 4) := s((u.1, 1), (u.1, 2))
    let eO2 : Sym2 (Fin N × Fin 4) := s((u.1, 3), (u.1, 0))
    have hD_edges_sub : ∀ e ∈ D.edgeSet, e = eM1 ∨ e = eM2 ∨ e = eO1 ∨ e = eO2 := by
      intro e he
      have hep : e ∈ p.toSubgraph.edgeSet := Subgraph.edgeSet_monotone hD_sub he
      induction e using Sym2.ind with
      | _ x y =>
        have hfx := hsame p x (p.mem_support_of_adj_toSubgraph hep)
        have hfy := hsame p y (p.mem_support_of_adj_toSubgraph hep.symm)
        have hadj := p.toSubgraph.adj_sub hep
        rcases x with ⟨ix, cx⟩; rcases y with ⟨iy, cy⟩
        dsimp only at hfx hfy; subst hfx; subst hfy
        fin_cases cx <;> fin_cases cy <;> simp [dynRandCounterGraph] at hadj
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl Sym2.eq_swap)
    -- Note `eO1` and `eO2` CANNOT both lie in `p.toSubgraph.edgeSet` (since `p` has only 3 edges
    -- and already contains `eM1` and `eM2`!)
    have hnot_both_O : ¬(eO1 ∈ D.edgeSet ∧ eO2 ∈ D.edgeSet) := by
      rintro ⟨h1, h2⟩
      have h4_sub : ({eM1, eM2, eO1, eO2} : Finset _) ⊆ p.edges.toFinset := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        have hep : e ∈ p.toSubgraph.edgeSet := by
          rcases he with rfl | rfl | rfl | rfl
          · exact heM1_p
          · exact heM2_p
          · exact Subgraph.edgeSet_monotone hD_sub h1
          · exact Subgraph.edgeSet_monotone hD_sub h2
        induction e using Sym2.ind with
        | _ x y => exact List.mem_toFinset.mpr (p.adj_toSubgraph_iff_mem_edges.mp hep)
      have hcard4 : ({eM1, eM2, eO1, eO2} : Finset _).card = 4 := by
        have h12 : eM1 ≠ eM2 := hneM
        have h13 : eM1 ≠ eO1 :=
          fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        have h14 : eM1 ≠ eO2 :=
          fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        have h23 : eM2 ≠ eO1 :=
          fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        have h24 : eM2 ≠ eO2 :=
          fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        have h34 : eO1 ≠ eO2 :=
          fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
        simp [h12, h13, h14, h23, h24, h34]
      have hle := Finset.card_le_card h4_sub
      rw [hcard4, List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges, h3] at hle
      omega
    -- Moreover, if `eO1 ∈ D.edgeSet`, then neither `eM1` nor `eM2` can be in `D` (since `D` is a
    -- matching!)
    have hD_le_2a : matchingWeight w D ≤ 2 * (a : ℝ) := by
      rw [matchingWeight_eq_edgeSetWeight]
      by_cases hO1 : eO1 ∈ D.edgeSet
      · have hDeq : D.edgeSet = {eO1} := by
          ext e; constructor
          · intro he
            rcases hD_edges_sub e he with rfl | rfl | rfl | rfl
            · have := hD_match.eq_of_adj_left (Subgraph.mem_edgeSet.mp he).symm
                (Subgraph.mem_edgeSet.mp hO1)
              simp at this
            · have := hD_match.eq_of_adj_left (Subgraph.mem_edgeSet.mp he)
                (Subgraph.mem_edgeSet.mp hO1).symm
              simp at this
            · rfl
            · exact (hnot_both_O ⟨hO1, he⟩).elim
          · rintro rfl; exact hO1
        rw [hDeq, edgeSetWeight_singleton]
        simp only [w, dynRandCounterWeight, eO1, Sym2.lift_mk]
        split_ifs <;> linarith
      · by_cases hO2 : eO2 ∈ D.edgeSet
        · have hDeq : D.edgeSet = {eO2} := by
            ext e; constructor
            · intro he
              rcases hD_edges_sub e he with rfl | rfl | rfl | rfl
              · have := hD_match.eq_of_adj_left (Subgraph.mem_edgeSet.mp he)
                  (Subgraph.mem_edgeSet.mp hO2).symm
                simp at this
              · have := hD_match.eq_of_adj_left (Subgraph.mem_edgeSet.mp he).symm
                  (Subgraph.mem_edgeSet.mp hO2)
                simp at this
              · exact (hO1 he).elim
              · rfl
            · rintro rfl; exact hO2
          rw [hDeq, edgeSetWeight_singleton]
          simp only [w, dynRandCounterWeight, eO2, Sym2.lift_mk]
          split_ifs <;> linarith
        · have hDsub : D.edgeSet ⊆ {eM1, eM2} := by
            intro e he
            rcases hD_edges_sub e he with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hO1 he).elim
            · exact (hO2 he).elim
          have hdisj : Disjoint ({eM1} : Set _) {eM2} := Set.disjoint_singleton.mpr hneM
          have h2a : edgeSetWeight w ({eM1, eM2} : Set _) = 2 * (a : ℝ) := by
            have hun : ({eM1, eM2} : Set _) = {eM1} ∪ {eM2} := rfl
            rw [hun, edgeSetWeight_union_disjoint _ (Set.finite_singleton _)
              (Set.finite_singleton _) hdisj, edgeSetWeight_singleton, edgeSetWeight_singleton]
            simp [w, dynRandCounterWeight, eM1, eM2]
            ring
          rw [← h2a]
          exact edgeSetWeight_mono (Set.toFinite _) hDsub fun e he ↦ by
            rcases he with rfl | rfl
            · exact hw_nn _ (M.edgeSet_subset heM1_M)
            · exact hw_nn _ (M.edgeSet_subset heM2_M)
    linarith

/-- **Refutation of Theorem `thm:dyn-approx-ratio` (`main.tex:571-574`)**: for every `ε ∈ (0, 1)`
and every `N ≥ 1`, taking `a = ⌈1 / (1 - ε)⌉₊ + 1` on `N` disjoint weighted 4-cycles (`n = 4N`
vertices, constant maximum degree `Δ = 2`, strictly positive integer weights `{a, 2a - 1}`):
1. `M = dynRandCounterMatching N` is a matching and `M* = dynRandCounterOptMatching N` is a
   maximum weight matching;
2. every isolated cycle-free path `p` (in particular, with probability `1`, every path produced by
   `alternatingWalkPMF G M budget u` from ANY starting vertex `u` with ANY walk budget `budget`,
   including `⌈2 / ε + 3⌉₊`, across ANY number of repeated trials) yields zero improvement under
   `replaceOnPath` (`algo:dynprog`);
3. yet `(1 + ε) * w(M) < w(M*)` (hence `¬IsApproxMWM w (1 + ε) M`, failure probability `1 > 1/n`).
Documented in `Papers/arxiv-2104.13098/README.md` (`## Refuted Key Results` and
`## Formalization Notes`). -/
theorem thm_dyn_approx_ratio_refuted {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {N : ℕ} (hN : 1 ≤ N) :
    let a := ⌈1 / (1 - ε)⌉₊ + 1
    let G := dynRandCounterGraph N
    let w := dynRandCounterWeight N a
    let M := dynRandCounterMatching N
    let Mstar := dynRandCounterOptMatching N
    Fintype.card (Fin N × Fin 4) = 4 * N ∧
    (∀ u : Fin N × Fin 4, (G.neighborSet u).ncard = 2) ∧
    (∀ e ∈ G.edgeSet, 0 < w e) ∧
    M.IsMatching ∧
    IsMaximumWeightMatching w Mstar ∧
    (∀ (u v : Fin N × Fin 4) (p : G.Walk u v), p.IsPath → IsPathIsolatedFromMatching M p →
      matchingWeight w (replaceOnPath M w p) ≤ matchingWeight w M) ∧
    (∀ (budget : ℕ) (u : Fin N × Fin 4) (l : List (Fin N × Fin 4)),
      l ∈ (alternatingWalkPMF G M budget u).support →
        ∃ (v : Fin N × Fin 4) (p : G.Walk u v),
          p.support = l ∧ p.IsPath ∧ IsPathIsolatedFromMatching M p ∧
          matchingWeight w (replaceOnPath M w p) ≤ matchingWeight w M) ∧
    (1 + ε) * matchingWeight w M < matchingWeight w Mstar ∧
    ¬IsApproxMWM w (1 + ε) M := by
  intro a G w M Mstar
  have ha1 : 1 ≤ a := by omega
  have ha_gt : 1 / (1 - ε) < (a : ℝ) := by
    have hle : 1 / (1 - ε) ≤ (⌈1 / (1 - ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (a : ℝ) = (⌈1 / (1 - ε)⌉₊ : ℝ) + 1 := by simp [a]
    linarith
  have hM : M.IsMatching := dynRandCounterMatching_isMatching N
  have hpos : ∀ e ∈ G.edgeSet, 0 < w e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [w, dynRandCounterWeight, Sym2.lift_mk]
      split_ifs <;> linarith [show (1 : ℝ) ≤ a by exact_mod_cast ha1]
  have hno_imp : ∀ (u v : Fin N × Fin 4) (p : G.Walk u v), p.IsPath →
      IsPathIsolatedFromMatching M p →
        matchingWeight w (replaceOnPath M w p) ≤ matchingWeight w M :=
    fun _ _ p hp hiso ↦ dynRandCounter_no_improving_isolated_path ha1 p hp hiso
  have hstrict : (1 + ε) * matchingWeight w M < matchingWeight w Mstar := by
    have hwt := dynRandCounter_weights_exact N a
    rw [hwt.1, hwt.2]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1me_pos : (0 : ℝ) < 1 - ε := by linarith
    have h1_lt : 1 < (a : ℝ) * (1 - ε) := (div_lt_iff₀ h1me_pos).mp ha_gt
    nlinarith
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring,
    dynRandCounterGraph_deg_eq_two N, hpos, hM, dynRandCounterOptMatching_isMaximum ha1,
    hno_imp, fun budget u l hl ↦ ?_, hstrict, fun happrox ↦ ?_⟩
  · obtain ⟨v, p, hsupp, hpath, hiso⟩ :=
      alternatingWalkPMF_support_isolated_path hM budget u hl
    exact ⟨v, p, hsupp, hpath, hiso, hno_imp u v p hpath hiso⟩
  · have hle := happrox.approx Mstar (dynRandCounterOptMatching_isMatching N)
    linarith

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate standing-hypothesis witness for `alternatingWalkPMF`, `replaceOnPath`, and
`alternatingWalkPMF_augPath_prob_ge`: on `pathGraph 4` (`0 - 1 - 2 - 3`) with strictly positive
weights `w(0,1) = 2, w(1,2) = 3, w(2,3) = 2` and matching `M = {{1, 2}}`, starting
`alternatingWalkPMF` at free vertex `0` with budget `3` produces the full path `[0, 1, 2, 3]`
with probability `1`, and `replaceOnPath` strictly increases matching weight from `3` to `4`. -/
theorem dynRand_nonvacuity :
    let G : SimpleGraph (Fin 4) := pathGraph 4
    let w : Sym2 (Fin 4) → ℝ :=
      Sym2.lift ⟨fun x y ↦
        if (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) then 3 else 2,
        fun x y ↦ by
          by_cases h : (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1)
          · have h' : (y.val = 1 ∧ x.val = 2) ∨ (y.val = 2 ∧ x.val = 1) := by tauto
            simp [h, h']
          · have h' : ¬((y.val = 1 ∧ x.val = 2) ∨ (y.val = 2 ∧ x.val = 1)) := by tauto
            simp [h, h']⟩
    let M : G.Subgraph :=
      subgraphOfEdges G (SimpleGraph.fromEdgeSet {s((1 : Fin 4), (2 : Fin 4))}) (by
        intro x y h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        rcases Sym2.eq_iff.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [G, pathGraph_adj])
    (∀ e ∈ G.edgeSet, 0 < w e) ∧
    M.IsMatching ∧
    ∃ (p : G.Walk (0 : Fin 4) (3 : Fin 4)),
      p.IsPath ∧ IsPathIsolatedFromMatching M p ∧
      ((2 : ℝ≥0∞)⁻¹) ^ 3 ≤
        (alternatingWalkPMF G M 3 (0 : Fin 4)).toOuterMeasure {l | p.support <+: l} ∧
      matchingWeight w M < matchingWeight w (replaceOnPath M w p) := by
  intro G w M
  have hpos : ∀ e ∈ G.edgeSet, 0 < w e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ x y => simp only [w, Sym2.lift_mk]; split_ifs <;> norm_num
  have hM : M.IsMatching := by
    rw [isMatching_subgraphOfEdges_iff]
    intro x y z hxy hxz
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy hxz
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hxz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have h01 : G.Adj (0 : Fin 4) 1 := by simp [G, pathGraph_adj]
  have h12 : G.Adj (1 : Fin 4) 2 := by simp [G, pathGraph_adj]
  have h23 : G.Adj (2 : Fin 4) 3 := by simp [G, pathGraph_adj]
  let p : G.Walk (0 : Fin 4) 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p]
  have hiso : IsPathIsolatedFromMatching M p := by
    rw [isPathIsolatedFromMatching_iff]
    intro x _ y hxy
    simp only [M, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
    rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])
    · exact (p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])).symm
  have haug : M.IsAugmentingPath p := by
    refine ⟨hp, by decide, ?_, ?_, ?_⟩
    · intro h0
      rw [subgraphOfEdges_verts] at h0
      rcases h0 with ⟨y, hy⟩
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hy
      rcases Sym2.eq_iff.mp hy.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · intro h3
      rw [subgraphOfEdges_verts] at h3
      rcases h3 with ⟨y, hy⟩
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hy
      rcases Sym2.eq_iff.mp hy.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · intro x y z hyz hxy hxz
      rw [Subgraph.spanningCoe_adj, p.adj_toSubgraph_iff_mem_edges] at hxy hxz
      simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hxy hxz
      simp only [Subgraph.spanningCoe_adj, M, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff]
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  have hΔ : ∀ v : Fin 4, (G.neighborSet v).ncard ≤ 2 := by
    intro v
    have hsub : G.neighborSet v ⊆ ((Finset.univ.filter fun u : Fin 4 ↦ G.Adj v u) : Set (Fin 4)) :=
      fun u hu ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    calc (G.neighborSet v).ncard
        ≤ ((Finset.univ.filter fun u : Fin 4 ↦ G.Adj v u) : Set (Fin 4)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (Finset.univ.filter fun u : Fin 4 ↦ G.Adj v u).card := Set.ncard_coe_finset _
      _ ≤ 2 := by fin_cases v <;> decide
  have hprob : ((2 : ℝ≥0∞)⁻¹) ^ 3 ≤
      (alternatingWalkPMF G M 3 (0 : Fin 4)).toOuterMeasure {l | p.support <+: l} :=
    alternatingWalkPMF_augPath_prob_ge hM (by omega) hΔ haug le_rfl
  have hwt : matchingWeight w M < matchingWeight w (replaceOnPath M w p) := by
    rw [replaceOnPath_weight_gt_iff M w p]
    have hinter_eq : (M ⊓ p.toSubgraph).edgeSet = M.edgeSet ∩ p.toSubgraph.edgeSet := by
      ext e; induction e using Sym2.ind with | _ x y => simp [Subgraph.mem_edgeSet]
    rw [matchingWeight_eq_edgeSetWeight, hinter_eq]
    -- `M ∩ p = {{1, 2}}` has weight `3`, while `{{0, 1}, {2, 3}}` is a matching of `p` of weight
    -- `4`!
    let N : G.Subgraph :=
      subgraphOfEdges G (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}) (by
        intro x y h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [G, pathGraph_adj])
    have hN_match : N.IsMatching := by
      rw [isMatching_subgraphOfEdges_iff]
      intro x y z hxy hxz
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hxy hxz
      rcases hxy.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hxz.1 with h2 | h2 <;> rcases Sym2.eq_iff.mp h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        simp_all
    have hN_le : N ≤ p.toSubgraph := by
      constructor
      · intro x hx
        rw [subgraphOfEdges_verts] at hx
        rcases hx with ⟨y, hy⟩
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [p]
      · intro x y hxy
        simp only [N, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxy
        rcases hxy.1 with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])
        · exact (p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])).symm
        · exact p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])
        · exact (p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])).symm
    have hopt := pathDPSubgraph_optimal (fun e he ↦ le_of_lt (hpos e he)) hp hN_match hN_le
    have hMp : M.edgeSet ∩ p.toSubgraph.edgeSet = {s((1 : Fin 4), 2)} := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_inter_iff, Subgraph.mem_edgeSet, M, subgraphOfEdges_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, _⟩, _⟩; exact h1
        · rintro h1
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])
            · exact (p.adj_toSubgraph_iff_mem_edges.mpr (by simp [p])).symm
    have hN_edges : N.edgeSet = {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases h with h1 | h1 <;> rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hM_w : edgeSetWeight w (M.edgeSet ∩ p.toSubgraph.edgeSet) = 3 := by
      rw [hMp, edgeSetWeight_singleton]; simp [w]
    have hN_w : matchingWeight w N = 4 := by
      rw [matchingWeight_eq_edgeSetWeight, hN_edges]
      have hdisj : Disjoint ({s((0 : Fin 4), 1)} : Set _) {s((2 : Fin 4), 3)} :=
        Set.disjoint_singleton.mpr (by decide)
      have hun : ({s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Set _) =
          {s((0 : Fin 4), 1)} ∪ {s((2 : Fin 4), 3)} := rfl
      rw [hun, edgeSetWeight_union_disjoint _ (Set.finite_singleton _) (Set.finite_singleton _)
        hdisj, edgeSetWeight_singleton, edgeSetWeight_singleton]
      simp [w]; norm_num
    linarith
  exact ⟨hpos, hM, p, hp, hiso, hprob, hwt⟩

end Papers.arxiv_2104_13098
