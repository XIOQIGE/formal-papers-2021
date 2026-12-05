module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.SuperStablePolytope

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Strongly Stable Matching Polytope (Hall's Theorem Proof)

This module formalizes Section 5.3 (`main.tex:438-496`) of Changyong Hu and Vijay K. Garg,
*Characterization of Super-stable Matchings* (`arXiv:2105.09602`), giving their direct
Hall's-theorem proof (avoiding LP duality) of Kunysz's (2018) polyhedral characterization of
strongly stable matchings:

* **Lemma (`lem:ssm-equal`, `main.tex:462-464`)**: for every `x ∈ SSM(G)`, `u ∈ V⁺`, and
  `v ∈ N*(u)`, we have `u ∈ N_*(v)`, `∑_{j ∈ N(v)} x_{j,v} = 1`, and
  `∑_{k =_u v} x_{u,k} ≥ ∑_{k =_v u} x_{k,v}` (`mem_minimal_and_sum_ge_ssm`).
* **Theorem (`thm:ssm`, Kunysz 2018, `main.tex:441-452`)**: the linear system (6a)–(6d) equals
  the convex hull of the `{0, 1}` incidence vectors of strongly stable matchings, and its extreme
  points are precisely those incidence vectors (`extremePoints_fractionalStronglyStable`,
  `fractionalStronglyStable_eq_convexHull`).

## Main definitions

* `Papers.arxiv_2105_09602.SMTIInstance.IsFractionalStronglyStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.fractionalStronglyStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.minManNeighbors`,
  `Papers.arxiv_2105_09602.SMTIInstance.minWomanNeighbors`.

## Main results

* `Papers.arxiv_2105_09602.SMTIInstance.mem_minimal_and_sum_ge_ssm`.
* `Papers.arxiv_2105_09602.SMTIInstance.extremePoints_fractionalStronglyStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.fractionalStronglyStable_eq_convexHull`.
-/

public section

namespace Papers.arxiv_2105_09602

private theorem matchingVec_filter_pair_bounds {A B : Type*} [Fintype A] [Fintype B]
    (K : A ≃. B) (u : A) (w : B) (P : B → Prop) (Q : A → Prop)
    [DecidablePred P] [DecidablePred Q] :
    0 ≤ (∑ i ∈ Finset.univ.filter P, matchingVec K (u, i)) +
        (∑ j ∈ Finset.univ.filter Q, matchingVec K (j, w)) ∧
    (∑ i ∈ Finset.univ.filter P, matchingVec K (u, i)) +
        (∑ j ∈ Finset.univ.filter Q, matchingVec K (j, w)) ≤ 2 := by
  rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w]
  cases K u <;> cases K.symm w <;> dsimp only <;> (try split_ifs) <;> norm_num

private theorem tight_balance_general {A B : Type*} [Fintype A] [Fintype B]
    {x : A × B → ℝ} (hnn : ∀ u w, 0 ≤ x (u, w))
    (hrow_le : ∀ u, ∑ w, x (u, w) ≤ 1) (hcol_le : ∀ w, ∑ u, x (u, w) ≤ 1)
    (hrow1 : ∀ u ∈ posMen x, ∑ w, x (u, w) = 1)
    (hcol1 : ∀ w ∈ posWomen x, ∑ u, x (u, w) = 1)
    {M N : A ≃. B}
    (hM_pos : ∀ a b, M a = some b → 0 < x (a, b))
    (hN_pos : ∀ a b, N a = some b → 0 < x (a, b))
    (hM_coverA : ∀ u ∈ posMen x, ∃ w, M u = some w)
    (hN_coverA : ∀ u ∈ posMen x, ∃ w, N u = some w)
    (hM_coverB : ∀ w ∈ posWomen x, ∃ u, M u = some w)
    (hN_coverB : ∀ w ∈ posWomen x, ∃ u, N u = some w)
    {u : A} {w : B} (P : B → Prop) (Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (hP_up : ∀ wM i, M u = some wM → 0 < x (u, i) → P i → P wM)
    (hP_dn : ∀ wN i, N u = some wN → 0 < x (u, i) → ¬ P i → ¬ P wN)
    (hQ_up : ∀ uN j, N uN = some w → 0 < x (j, w) → Q j → Q uN)
    (hQ_dn : ∀ uM j, M uM = some w → 0 < x (j, w) → ¬ Q j → ¬ Q uM)
    (hsum1 : (∑ i ∈ Finset.univ.filter P, x (u, i)) +
             (∑ j ∈ Finset.univ.filter Q, x (j, w)) = 1) :
    (∑ i ∈ Finset.univ.filter P, matchingVec M (u, i)) +
    (∑ j ∈ Finset.univ.filter Q, matchingVec M (j, w)) =
    (∑ i ∈ Finset.univ.filter P, matchingVec N (u, i)) +
    (∑ j ∈ Finset.univ.filter Q, matchingVec N (j, w)) := by
  have := Classical.decEq A
  have := Classical.decEq B
  rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w,
    sum_filter_matchingVec_u, sum_filter_matchingVec_w]
  set Au := ∑ i ∈ Finset.univ.filter P, x (u, i)
  set Bw := ∑ j ∈ Finset.univ.filter Q, x (j, w)
  have hAu_nn : 0 ≤ Au := Finset.sum_nonneg fun i _ => hnn u i
  have hBw_nn : 0 ≤ Bw := Finset.sum_nonneg fun j _ => hnn j w
  by_cases hAu0 : Au = 0
  · have hBw1 : Bw = 1 := by linarith
    have hno_u : ∀ i, 0 < x (u, i) → ¬ P i := fun i hipos hPi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn u k).1 hAu0 i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
      linarith
    have hall_w : ∀ j, 0 < x (j, w) → Q j := fun j hjpos => by
      by_contra hnot
      have hsplit : ∑ k : A, x (k, w) = Bw +
          ∑ k ∈ Finset.univ \ Finset.univ.filter Q, x (k, w) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter Q, x (k, w) = 0 := by
        have hnn' : 0 ≤ ∑ k ∈ Finset.univ \ Finset.univ.filter Q, x (k, w) :=
          Finset.sum_nonneg fun k _ => hnn k w
        linarith [hcol_le w]
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k w).1 hrem0 j
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, fun h => hnot (Finset.mem_filter.1 h).2⟩)
      linarith
    have hw_pos : w ∈ posWomen x := by
      have : ∃ j ∈ Finset.univ.filter Q, 0 < x (j, w) := by
        by_contra hno; push Not at hno
        have : Bw = 0 := Finset.sum_eq_zero fun j hj => le_antisymm (hno j hj) (hnn j w)
        linarith
      obtain ⟨j, -, hjpos⟩ := this
      exact mem_posWomen.2 ⟨j, hjpos⟩
    obtain ⟨uM, huM⟩ := hM_coverB w hw_pos
    obtain ⟨uN, huN⟩ := hN_coverB w hw_pos
    rw [M.eq_some_iff.2 huM, N.eq_some_iff.2 huN]
    cases hMu : M u <;> cases hNu : N u <;> dsimp only
    · rw [ite_eq_left (hall_w uM (hM_pos uM w huM)), ite_eq_left (hall_w uN (hN_pos uN w huN))]
    · rename_i wN
      rw [ite_eq_right (hno_u wN (hN_pos u wN hNu)),
        ite_eq_left (hall_w uM (hM_pos uM w huM)), ite_eq_left (hall_w uN (hN_pos uN w huN))]
    · rename_i wM
      rw [ite_eq_right (hno_u wM (hM_pos u wM hMu)),
        ite_eq_left (hall_w uM (hM_pos uM w huM)), ite_eq_left (hall_w uN (hN_pos uN w huN))]
    · rename_i wM wN
      rw [ite_eq_right (hno_u wM (hM_pos u wM hMu)), ite_eq_right (hno_u wN (hN_pos u wN hNu)),
        ite_eq_left (hall_w uM (hM_pos uM w huM)), ite_eq_left (hall_w uN (hN_pos uN w huN))]
  · by_cases hBw0 : Bw = 0
    · have hAu1 : Au = 1 := by linarith
      have hno_w : ∀ j, 0 < x (j, w) → ¬ Q j := fun j hjpos hQj => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k w).1 hBw0 j
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQj⟩)
        linarith
      have hall_u : ∀ i, 0 < x (u, i) → P i := fun i hipos => by
        by_contra hnot
        have hsplit : ∑ k : B, x (u, k) = Au +
            ∑ k ∈ Finset.univ \ Finset.univ.filter P, x (u, k) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter P, x (u, k) = 0 := by
          have hnn' : 0 ≤ ∑ k ∈ Finset.univ \ Finset.univ.filter P, x (u, k) :=
            Finset.sum_nonneg fun k _ => hnn u k
          linarith [hrow_le u]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn u k).1 hrem0 i
          (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, fun h => hnot (Finset.mem_filter.1 h).2⟩)
        linarith
      have hu_pos : u ∈ posMen x := by
        have : ∃ i ∈ Finset.univ.filter P, 0 < x (u, i) := by
          by_contra hno; push Not at hno
          have : Au = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (hnn u i)
          linarith
        obtain ⟨i, -, hipos⟩ := this
        exact mem_posMen.2 ⟨i, hipos⟩
      obtain ⟨wM, hwM⟩ := hM_coverA u hu_pos
      obtain ⟨wN, hwN⟩ := hN_coverA u hu_pos
      rw [hwM, hwN]
      cases hMw : M.symm w <;> cases hNw : N.symm w <;> dsimp only
      · rw [ite_eq_left (hall_u wM (hM_pos u wM hwM)), ite_eq_left (hall_u wN (hN_pos u wN hwN))]
      · rename_i uN
        rw [ite_eq_right (hno_w uN (hN_pos uN w (N.eq_some_iff.1 hNw))),
          ite_eq_left (hall_u wM (hM_pos u wM hwM)), ite_eq_left (hall_u wN (hN_pos u wN hwN))]
      · rename_i uM
        rw [ite_eq_right (hno_w uM (hM_pos uM w (M.eq_some_iff.1 hMw))),
          ite_eq_left (hall_u wM (hM_pos u wM hwM)), ite_eq_left (hall_u wN (hN_pos u wN hwN))]
      · rename_i uM uN
        rw [ite_eq_right (hno_w uM (hM_pos uM w (M.eq_some_iff.1 hMw))),
          ite_eq_right (hno_w uN (hN_pos uN w (N.eq_some_iff.1 hNw))),
          ite_eq_left (hall_u wM (hM_pos u wM hwM)), ite_eq_left (hall_u wN (hN_pos u wN hwN))]
    · have hAu_pos : 0 < Au := lt_of_le_of_ne hAu_nn (Ne.symm hAu0)
      have hBw_pos : 0 < Bw := lt_of_le_of_ne hBw_nn (Ne.symm hBw0)
      obtain ⟨i₀, hi₀, hi₀_pos⟩ : ∃ i, P i ∧ 0 < x (u, i) := by
        by_contra hno; push Not at hno
        have : Au = 0 := Finset.sum_eq_zero fun i hi =>
          le_antisymm (hno i (Finset.mem_filter.1 hi).2) (hnn u i)
        linarith
      have hu_pos : u ∈ posMen x := mem_posMen.2 ⟨i₀, hi₀_pos⟩
      obtain ⟨i₁, hi₁_not, hi₁_pos⟩ : ∃ i, ¬ P i ∧ 0 < x (u, i) := by
        by_contra hno; push Not at hno
        have hsplit : ∑ k : B, x (u, k) = Au +
            ∑ k ∈ Finset.univ \ Finset.univ.filter P, x (u, k) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter P, x (u, k) = 0 :=
          Finset.sum_eq_zero fun k hk => le_antisymm (hno k fun h =>
            (Finset.mem_sdiff.1 hk).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (hnn u k)
        linarith [hrow1 u hu_pos]
      obtain ⟨j₀, hj₀, hj₀_pos⟩ : ∃ j, Q j ∧ 0 < x (j, w) := by
        by_contra hno; push Not at hno
        have : Bw = 0 := Finset.sum_eq_zero fun j hj =>
          le_antisymm (hno j (Finset.mem_filter.1 hj).2) (hnn j w)
        linarith
      have hw_pos : w ∈ posWomen x := mem_posWomen.2 ⟨j₀, hj₀_pos⟩
      obtain ⟨j₁, hj₁_not, hj₁_pos⟩ : ∃ j, ¬ Q j ∧ 0 < x (j, w) := by
        by_contra hno; push Not at hno
        have hsplit : ∑ k : A, x (k, w) = Bw +
            ∑ k ∈ Finset.univ \ Finset.univ.filter Q, x (k, w) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        have hrem0 : ∑ k ∈ Finset.univ \ Finset.univ.filter Q, x (k, w) = 0 :=
          Finset.sum_eq_zero fun k hk => le_antisymm (hno k fun h =>
            (Finset.mem_sdiff.1 hk).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (hnn k w)
        linarith [hcol1 w hw_pos]
      obtain ⟨wM, hwM⟩ := hM_coverA u hu_pos
      obtain ⟨wN, hwN⟩ := hN_coverA u hu_pos
      obtain ⟨uM, huM⟩ := hM_coverB w hw_pos
      obtain ⟨uN, huN⟩ := hN_coverB w hw_pos
      rw [hwM, hwN, M.eq_some_iff.2 huM, N.eq_some_iff.2 huN]
      dsimp only
      rw [ite_eq_left (hP_up wM i₀ hwM hi₀_pos hi₀),
        ite_eq_right (hQ_dn uM j₁ huM hj₁_pos hj₁_not),
        ite_eq_right (hP_dn wN i₁ hwN hi₁_pos hi₁_not),
        ite_eq_left (hQ_up uN j₀ huN hj₀_pos hj₀)]
      ring

private theorem sum_filter_rank_eq_of_tied {α : Type*} [Fintype α]
    (rk : α → ℕ) (f g : α → ℝ) (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ k, 0 ≤ g k)
    (hsupp : ∀ k, 0 < f k → 0 < g k) (hsum : ∑ k, f k = ∑ k, g k)
    (hconst : ∀ k₁ k₂, 0 < g k₁ → 0 < g k₂ → rk k₁ = rk k₂)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.univ.filter fun k => P (rk k), f k) =
      ∑ k ∈ Finset.univ.filter fun k => P (rk k), g k := by
  classical
  by_cases hex : ∃ k₀, 0 < g k₀
  · obtain ⟨k₀, hk₀⟩ := hex
    have hpos_f : ∀ k, f k ≠ 0 → 0 < g k := fun k h => hsupp k (lt_of_le_of_ne (hf_nn k) h.symm)
    have hpos_g : ∀ k, g k ≠ 0 → 0 < g k := fun k h => lt_of_le_of_ne (hg_nn k) h.symm
    by_cases hP : P (rk k₀)
    · have hL : ∑ k ∈ Finset.univ.filter (fun k => P (rk k)), f k = ∑ k, f k :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => by
          by_contra h
          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ k, hconst k k₀ (hpos_f k h) hk₀ ▸ hP⟩)
      have hR : ∑ k ∈ Finset.univ.filter (fun k => P (rk k)), g k = ∑ k, g k :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => by
          by_contra h
          exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ k, hconst k k₀ (hpos_g k h) hk₀ ▸ hP⟩)
      rw [hL, hR, hsum]
    · have hL : ∑ k ∈ Finset.univ.filter (fun k => P (rk k)), f k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          by_contra h; exact hP (hconst k k₀ (hpos_f k h) hk₀ ▸ (Finset.mem_filter.1 hk).2)
      have hR : ∑ k ∈ Finset.univ.filter (fun k => P (rk k)), g k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          by_contra h; exact hP (hconst k k₀ (hpos_g k h) hk₀ ▸ (Finset.mem_filter.1 hk).2)
      rw [hL, hR]
  · push Not at hex
    rw [Finset.sum_eq_zero fun k _ => by
          by_contra h; linarith [hex k, hsupp k (lt_of_le_of_ne (hf_nn k) (Ne.symm h))],
      Finset.sum_eq_zero fun k _ => le_antisymm (hex k) (hg_nn k)]

private theorem continuous_finset_sum_real' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

namespace SMTIInstance

variable {A B : Type*} [Fintype A] [Fintype B] (I : SMTIInstance A B)

/-- Linear system (6a)–(6d) for fractional strongly stable matchings (`main.tex:444-449`). -/
@[expose] def IsFractionalStronglyStable (x : A × B → ℝ) : Prop := by
  classical
  exact (∀ u w, ¬ I.adj u w → x (u, w) = 0) ∧
    (∀ u w, 0 ≤ x (u, w)) ∧
    (∀ u : A, ∑ w : B, x (u, w) ≤ 1) ∧
    (∀ w : B, ∑ u : A, x (u, w) ≤ 1) ∧
    (∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k w, x (u, k))) ∧
    (∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff w k u, x (k, w)))

/-- The fractional strongly stable matching polytope `SSM(G)` (`main.tex:441-452`). -/
@[expose] def fractionalStronglyStable : Set (A × B → ℝ) :=
  {x | I.IsFractionalStronglyStable x}

/-- Minimal elements `N_*(u)` of `{w : x(u, w) > 0}` under `u`'s preferences. -/
noncomputable def minManNeighbors (x : A × B → ℝ) (u : A) : Finset B := by
  classical
  exact Finset.univ.filter fun w => 0 < x (u, w) ∧ ∀ i : B, I.ManPref u w i → x (u, i) ≤ 0

/-- Minimal elements `N_*(w)` of `{u : x(u, w) > 0}` under `w`'s preferences. -/
noncomputable def minWomanNeighbors (x : A × B → ℝ) (w : B) : Finset A := by
  classical
  exact Finset.univ.filter fun u => 0 < x (u, w) ∧ ∀ j : A, I.WomanPref w u j → x (j, w) ≤ 0

/-- Every entry of `x ∈ I.fractionalStronglyStable` is at most `1`. -/
theorem entry_le_one_of_mem_fractionalStronglyStable {x : A × B → ℝ}
    (hx : x ∈ I.fractionalStronglyStable) (u : A) (w : B) : x (u, w) ≤ 1 := by
  calc x (u, w) ≤ ∑ w' : B, x (u, w') :=
      Finset.single_le_sum (fun w' _ => hx.2.1 u w') (Finset.mem_univ w)
    _ ≤ 1 := hx.2.2.1 u

/-- Swap symmetry of `IsFractionalStronglyStable`. -/
theorem isFractionalStronglyStable_swap {x : A × B → ℝ} (hx : I.IsFractionalStronglyStable x) :
    I.swap.IsFractionalStronglyStable (fun e => x (e.2, e.1)) := by
  classical
  rcases hx with ⟨hsupp, hnn, hrow, hcol, hstab1, hstab2⟩
  refine ⟨fun w u hna => hsupp u w hna, fun w u => hnn u w, hcol, hrow, fun w u hadj => ?_,
    fun w u hadj => ?_⟩
  · have h := hstab2 u w hadj
    have h1 : (∑ i ∈ Finset.univ.filter (fun i => I.swap.ManPref w i u), x (i, w)) =
        ∑ j ∈ Finset.univ.filter (fun j => I.WomanPref w j u), x (j, w) :=
      Finset.sum_congr (by ext i; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    have h2 : (∑ j ∈ Finset.univ.filter (fun j => I.swap.WomanPref u j w), x (u, j)) =
        ∑ i ∈ Finset.univ.filter (fun i => I.ManPref u i w), x (u, i) :=
      Finset.sum_congr (by ext i; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    have h3 : (∑ k ∈ Finset.univ.filter (fun k => I.swap.ManIndiff w k u), x (k, w)) =
        ∑ k ∈ Finset.univ.filter (fun k => I.WomanIndiff w k u), x (k, w) :=
      Finset.sum_congr (by ext k; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    rw [h1, h2, h3]; linarith
  · have h := hstab1 u w hadj
    have h1 : (∑ i ∈ Finset.univ.filter (fun i => I.swap.ManPref w i u), x (i, w)) =
        ∑ j ∈ Finset.univ.filter (fun j => I.WomanPref w j u), x (j, w) :=
      Finset.sum_congr (by ext i; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    have h2 : (∑ j ∈ Finset.univ.filter (fun j => I.swap.WomanPref u j w), x (u, j)) =
        ∑ i ∈ Finset.univ.filter (fun i => I.ManPref u i w), x (u, i) :=
      Finset.sum_congr (by ext i; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    have h3 : (∑ k ∈ Finset.univ.filter (fun k => I.swap.WomanIndiff u k w), x (u, k)) =
        ∑ k ∈ Finset.univ.filter (fun k => I.ManIndiff u k w), x (u, k) :=
      Finset.sum_congr (by ext k; rw [Finset.mem_filter, Finset.mem_filter]; rfl) fun _ _ => rfl
    rw [h1, h2, h3]; linarith

/-- The fractional strongly stable matching polytope is convex. -/
theorem convex_fractionalStronglyStable : Convex ℝ I.fractionalStronglyStable := by
  classical
  rintro x ⟨hxs, hxnn, hxrow, hxcol, hx1, hx2⟩ y ⟨hys, hynn, hyrow, hycol, hy1, hy2⟩
    a b ha hb hab
  refine ⟨fun u w hna => by simp [hxs u w hna, hys u w hna],
    fun u w => add_nonneg (mul_nonneg ha (hxnn u w)) (mul_nonneg hb (hynn u w)),
    fun u => ?_, fun w => ?_, fun u w hadj => ?_, fun u w hadj => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxrow u, hyrow u]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxcol w, hycol w]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx1 u w hadj, hy1 u w hadj]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx2 u w hadj, hy2 u w hadj]

/-- The fractional strongly stable matching polytope is compact. -/
private theorem isCompact_fractionalStronglyStable : IsCompact I.fractionalStronglyStable := by
  classical
  have hsub : I.fractionalStronglyStable ⊆ Set.pi Set.univ fun _ : A × B => Set.Icc (0 : ℝ) 1 :=
    fun x hx e _ => ⟨hx.2.1 e.1 e.2, I.entry_le_one_of_mem_fractionalStronglyStable hx e.1 e.2⟩
  refine (isCompact_univ_pi fun _ : A × B => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {x : A × B → ℝ | ∀ u w, ¬ I.adj u w → x (u, w) = 0} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply (u, w)) continuous_const
  have h2 : IsClosed {x : A × B → ℝ | ∀ u w, 0 ≤ x (u, w)} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w =>
      isClosed_le continuous_const (continuous_apply (u, w))
  have h3 : IsClosed {x : A × B → ℝ | ∀ u : A, ∑ w : B, x (u, w) ≤ 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      (continuous_finset_sum_real' Finset.univ (fun w (x : A × B → ℝ) => x (u, w))
        fun w _ => continuous_apply (u, w)) continuous_const
  have h4 : IsClosed {x : A × B → ℝ | ∀ w : B, ∑ u : A, x (u, w) ≤ 1} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le
      (continuous_finset_sum_real' Finset.univ (fun u (x : A × B → ℝ) => x (u, w))
        fun u _ => continuous_apply (u, w)) continuous_const
  have h5 : IsClosed {x : A × B → ℝ | ∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k w, x (u, k))} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const
        (((continuous_finset_sum_real' _ (fun i (x : A × B → ℝ) => x (u, i))
            fun i _ => continuous_apply (u, i)).add
          (continuous_finset_sum_real' _ (fun j (x : A × B → ℝ) => x (j, w))
            fun j _ => continuous_apply (j, w))).add
          (continuous_finset_sum_real' _ (fun k (x : A × B → ℝ) => x (u, k))
            fun k _ => continuous_apply (u, k)))
  have h6 : IsClosed {x : A × B → ℝ | ∀ u w, I.adj u w →
      1 ≤ (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff w k u, x (k, w))} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const
        (((continuous_finset_sum_real' _ (fun i (x : A × B → ℝ) => x (u, i))
            fun i _ => continuous_apply (u, i)).add
          (continuous_finset_sum_real' _ (fun j (x : A × B → ℝ) => x (j, w))
            fun j _ => continuous_apply (j, w))).add
          (continuous_finset_sum_real' _ (fun k (x : A × B → ℝ) => x (k, w))
            fun k _ => continuous_apply (k, w)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private theorem stab1_of_isStronglyStable {A' B' : Type*} [Fintype A'] [Fintype B']
    (J : SMTIInstance A' B') (K : A' ≃. B') (hss : J.IsStronglyStable K) (u : A') (w : B')
    (hadj : J.adj u w) : (by
      classical
      exact 1 ≤ (∑ i ∈ Finset.univ.filter fun i => J.ManPref u i w, matchingVec K (u, i)) +
        (∑ j ∈ Finset.univ.filter fun j => J.WomanPref w j u, matchingVec K (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => J.ManIndiff u k w, matchingVec K (u, k))) := by
  classical
  rcases hss with ⟨_, hnb⟩
  rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w, sum_filter_matchingVec_u]
  by_cases hMw : K u = some w
  · have hind : J.ManIndiff u w w := rfl
    rw [hMw]; dsimp only; rw [ite_eq_left hind]
    cases K.symm w <;> dsimp only <;> split_ifs <;> norm_num
  · cases hMu : K u with
    | none =>
      cases hMsw : K.symm w with
      | none =>
        exact False.elim (hnb u w ⟨hadj, hMw, Or.inl ⟨by rw [hMu]; trivial, by rw [hMsw]; trivial⟩⟩)
      | some u' =>
        by_cases hlt : J.WomanPref w u' u
        · simp [hlt]
        · exact False.elim (hnb u w ⟨hadj, hMw, Or.inl ⟨by rw [hMu]; trivial,
            by rw [hMsw]; exact Nat.le_of_not_lt hlt⟩⟩)
    | some w' =>
      rcases lt_trichotomy (J.manRank u w') (J.manRank u w) with hlt | heq | hgt
      · simp only [manPref_iff, hlt, ↓reduceIte]
        cases K.symm w <;> dsimp only <;> split_ifs <;> norm_num
      · simp only [manIndiff_iff, heq, ↓reduceIte]
        cases K.symm w <;> dsimp only <;> split_ifs <;> norm_num
      · cases hMsw : K.symm w with
        | none =>
          exact False.elim (hnb u w ⟨hadj, hMw, Or.inl ⟨by rw [hMu]; exact hgt,
            by rw [hMsw]; trivial⟩⟩)
        | some u' =>
          by_cases hlt : J.WomanPref w u' u
          · simp only [hlt, ↓reduceIte]
            split_ifs <;> norm_num
          · exact False.elim (hnb u w ⟨hadj, hMw, Or.inl ⟨by rw [hMu]; exact hgt,
              by rw [hMsw]; exact Nat.le_of_not_lt hlt⟩⟩)

/-- The `{0, 1}` incidence vector `matchingVec M` lies in `I.fractionalStronglyStable` iff `M` is
strongly stable in `I`. -/
theorem matchingVec_mem_fractionalStronglyStable_iff (M : A ≃. B) :
    matchingVec M ∈ I.fractionalStronglyStable ↔ I.IsStronglyStable M := by
  classical
  have hnn : ∀ u w, 0 ≤ matchingVec M (u, w) := fun u w => by
    rw [matchingVec_eq_ite]; split_ifs <;> norm_num
  constructor
  · rintro ⟨hsupp, -, -, -, hstab1, hstab2⟩
    refine ⟨fun u w hMw => ?_, fun u w ⟨hadj, hne, hblk⟩ => ?_⟩
    · by_contra hna
      have h0 := hsupp u w hna
      simp [matchingVec_eq_ite, hMw] at h0
    · rcases hblk with ⟨hm_strict, hw_weak⟩ | ⟨hm_weak, hw_strict⟩
      · have h := hstab1 u w hadj
        rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w, sum_filter_matchingVec_u] at h
        cases hMu : M u <;> cases hMsw : M.symm w <;>
          simp only [hMu, hMsw, manPrefOpt_none, manPrefOpt_some, womanWeakPrefOpt_none,
            womanWeakPrefOpt_some] at hm_strict hw_weak <;> simp only [hMu, hMsw] at h
        · linarith
        · rename_i u'
          rw [ite_eq_right (show ¬ I.WomanPref w u' u from Nat.not_lt.2 hw_weak)] at h; linarith
        · rename_i w'
          rw [ite_eq_right (show ¬ I.ManPref u w' w from by change ¬ _ < _; omega),
            ite_eq_right (show ¬ I.ManIndiff u w' w from by change ¬ _ = _; omega)] at h; linarith
        · rename_i w' u'
          rw [ite_eq_right (show ¬ I.ManPref u w' w from by change ¬ _ < _; omega),
            ite_eq_right (show ¬ I.ManIndiff u w' w from by change ¬ _ = _; omega),
            ite_eq_right (show ¬ I.WomanPref w u' u from Nat.not_lt.2 hw_weak)] at h; linarith
      · have h := hstab2 u w hadj
        rw [sum_filter_matchingVec_u, sum_filter_matchingVec_w, sum_filter_matchingVec_w] at h
        cases hMu : M u <;> cases hMsw : M.symm w <;>
          simp only [hMu, hMsw, manWeakPrefOpt_none, manWeakPrefOpt_some, womanPrefOpt_none,
            womanPrefOpt_some] at hm_weak hw_strict <;> simp only [hMu, hMsw] at h
        · linarith
        · rename_i u'
          rw [ite_eq_right (show ¬ I.WomanPref w u' u from by change ¬ _ < _; omega),
            ite_eq_right (show ¬ I.WomanIndiff w u' u from by change ¬ _ = _; omega)] at h; linarith
        · rename_i w'
          rw [ite_eq_right (show ¬ I.ManPref u w' w from Nat.not_lt.2 hm_weak)] at h; linarith
        · rename_i w' u'
          rw [ite_eq_right (show ¬ I.ManPref u w' w from Nat.not_lt.2 hm_weak),
            ite_eq_right (show ¬ I.WomanPref w u' u from by change ¬ _ < _; omega),
            ite_eq_right (show ¬ I.WomanIndiff w u' u from by change ¬ _ = _; omega)] at h; linarith
  · intro hss
    have hvalid := hss.1
    refine ⟨fun u w hna => by
        rw [matchingVec_eq_ite, ite_eq_right fun h => hna (hvalid u w h)],
      hnn, fun u => ?_, fun w => ?_, stab1_of_isStronglyStable I M hss, fun u w hadj => ?_⟩
    · have h := sum_filter_matchingVec_u M u (fun _ => True)
      simp only [Finset.filter_true, ↓reduceIte] at h
      rw [h]; cases M u <;> norm_num
    · have h := sum_filter_matchingVec_w M w (fun _ => True)
      simp only [Finset.filter_true, ↓reduceIte] at h
      rw [h]; cases M.symm w <;> norm_num
    · have hsw := stab1_of_isStronglyStable I.swap M.symm ((I.isStronglyStable_swap_iff M).2 hss)
        w u hadj
      have hvec : ∀ a b, matchingVec M.symm (b, a) = matchingVec M (a, b) := fun a b => by
        rw [matchingVec_eq_ite, matchingVec_eq_ite]; simp [M.eq_some_iff]
      simp_rw [hvec] at hsw
      have h1 : (∑ i ∈ Finset.univ.filter (fun i => I.swap.ManPref w i u), matchingVec M (i, w)) =
          ∑ j ∈ Finset.univ.filter (fun j => I.WomanPref w j u), matchingVec M (j, w) :=
        Finset.sum_congr (by ext j; simp [manPref_swap_iff]) fun _ _ => rfl
      have h2 : (∑ j ∈ Finset.univ.filter (fun j => I.swap.WomanPref u j w), matchingVec M (u, j)) =
          ∑ i ∈ Finset.univ.filter (fun i => I.ManPref u i w), matchingVec M (u, i) :=
        Finset.sum_congr (by ext i; simp [womanPref_swap_iff]) fun _ _ => rfl
      have h3 : (∑ k ∈ Finset.univ.filter (fun k => I.swap.ManIndiff w k u), matchingVec M (k, w)) =
          ∑ k ∈ Finset.univ.filter (fun k => I.WomanIndiff w k u), matchingVec M (k, w) :=
        Finset.sum_congr (by ext k; simp [manIndiff_swap_iff]) fun _ _ => rfl
      rw [h1, h2, h3] at hsw
      linarith

/-- **Lemma (`lem:ssm-equal`, `main.tex:462-464`)**: for every `x ∈ SSM(G)`, every `u : A`, and
every `v ∈ N*(u)`, we have `u ∈ N_*(v)`, `∑_{j} x(j, v) = 1`, and
`∑_{k =_u v} x(u, k) ≥ ∑_{k =_v u} x(k, v)`. -/
theorem mem_minimal_and_sum_ge_ssm {x : A × B → ℝ} (hx : x ∈ I.fractionalStronglyStable)
    {u : A} {v : B} (hv : v ∈ I.toSMPO.maxManNeighbors x u) :
    u ∈ I.minWomanNeighbors x v ∧
    (∑ j : A, x (j, v) = 1) ∧
    (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff v k u, x (k, v)) ≤
      ∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k v, x (u, k) := by
  classical
  rcases hx with ⟨hsupp, hnn, -, hcol, hstab1, hstab2⟩
  obtain ⟨-, hpos, hmax⟩ := Finset.mem_filter.1 hv
  have hadj : I.adj u v := by
    by_contra hna
    linarith [hsupp u v hna]
  have hman_zero : (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i v, x (u, i)) = 0 :=
    Finset.sum_eq_zero fun i hi => le_antisymm (hmax i (Finset.mem_filter.1 hi).2) (hnn u i)
  let Sgt := Finset.univ.filter fun j => I.WomanPref v j u
  let Seq := Finset.univ.filter fun j => I.WomanIndiff v j u
  let Slt := Finset.univ.filter fun j => I.WomanPref v u j
  have hdisj1 : Disjoint Sgt Seq := Finset.disjoint_left.2 fun j h1 h2 => by
    have a : I.womanRank v j < I.womanRank v u := (Finset.mem_filter.1 h1).2
    have b : I.womanRank v j = I.womanRank v u := (Finset.mem_filter.1 h2).2
    omega
  have hdisj2 : Disjoint (Sgt ∪ Seq) Slt := Finset.disjoint_left.2 fun j h1 h2 => by
    have c : I.womanRank v u < I.womanRank v j := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with ha | hb
    · have a : I.womanRank v j < I.womanRank v u := (Finset.mem_filter.1 ha).2; omega
    · have b : I.womanRank v j = I.womanRank v u := (Finset.mem_filter.1 hb).2; omega
  have huniv : (Sgt ∪ Seq) ∪ Slt = Finset.univ := by
    ext j
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true, womanPref_iff, womanIndiff_iff]
    rcases lt_trichotomy (I.womanRank v j) (I.womanRank v u) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hpart : (∑ j : A, x (j, v)) =
      (∑ j ∈ Sgt, x (j, v)) + (∑ j ∈ Seq, x (j, v)) + (∑ j ∈ Slt, x (j, v)) := by
    rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hSlt_nn : 0 ≤ ∑ j ∈ Slt, x (j, v) := Finset.sum_nonneg fun j _ => hnn j v
  have h2 := hstab2 u v hadj
  have h1 := hstab1 u v hadj
  have hcol_v := hcol v
  have hSlt_zero : ∑ j ∈ Slt, x (j, v) = 0 := by linarith
  have hcol_eq : ∑ j : A, x (j, v) = 1 := by linarith
  have hgt_eq : ∑ j ∈ Sgt, x (j, v) = 1 - ∑ j ∈ Seq, x (j, v) := by linarith
  have hmin : u ∈ I.minWomanNeighbors x v := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ u, hpos, fun j hjlt => ?_⟩
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k v).1 hSlt_zero j
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjlt⟩)
    linarith
  exact ⟨hmin, hcol_eq, by linarith⟩

private theorem maxManNeighbors_eq_indiff {x : A × B → ℝ} (hx : x ∈ I.fractionalStronglyStable)
    {u : A} {v : B} (hv : v ∈ I.toSMPO.maxManNeighbors x u) :
    ∑ k ∈ I.toSMPO.maxManNeighbors x u, x (u, k) =
      ∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k v, x (u, k) := by
  classical
  have hv_pos : 0 < x (u, v) := (Finset.mem_filter.1 hv).2.1
  have hv_max : ∀ i, I.ManPref u i v → x (u, i) ≤ 0 := (Finset.mem_filter.1 hv).2.2
  have hsub : I.toSMPO.maxManNeighbors x u ⊆ Finset.univ.filter fun k => I.ManIndiff u k v := by
    intro k hk
    have hk_pos : 0 < x (u, k) := (Finset.mem_filter.1 hk).2.1
    have hk_max : ∀ i, I.ManPref u i k → x (u, i) ≤ 0 := (Finset.mem_filter.1 hk).2.2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
    rcases lt_trichotomy (I.manRank u k) (I.manRank u v) with hlt | heq | hgt
    · linarith [hv_max k hlt]
    · exact heq
    · linarith [hk_max v hgt]
  refine Finset.sum_subset hsub fun k hk hknot => ?_
  have hkeq : I.manRank u k = I.manRank u v := (Finset.mem_filter.1 hk).2
  have hnn := hx.2.1 u k
  by_contra hne0
  have hk_pos : 0 < x (u, k) := lt_of_le_of_ne hnn (Ne.symm hne0)
  exact hknot (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_pos, fun i hik =>
    hv_max i (by change I.manRank u i < I.manRank u v; rw [← hkeq]; exact hik)⟩)

private theorem minWomanNeighbors_eq_indiff {x : A × B → ℝ} (hx : x ∈ I.fractionalStronglyStable)
    {u : A} {v : B} (hu : u ∈ I.minWomanNeighbors x v) :
    ∑ k ∈ I.minWomanNeighbors x v, x (k, v) =
      ∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff v k u, x (k, v) := by
  classical
  have hu_pos : 0 < x (u, v) := (Finset.mem_filter.1 hu).2.1
  have hu_min : ∀ j, I.WomanPref v u j → x (j, v) ≤ 0 := (Finset.mem_filter.1 hu).2.2
  have hsub : I.minWomanNeighbors x v ⊆ Finset.univ.filter fun k => I.WomanIndiff v k u := by
    intro k hk
    have hk_pos : 0 < x (k, v) := (Finset.mem_filter.1 hk).2.1
    have hk_min : ∀ j, I.WomanPref v k j → x (j, v) ≤ 0 := (Finset.mem_filter.1 hk).2.2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
    rcases lt_trichotomy (I.womanRank v k) (I.womanRank v u) with hlt | heq | hgt
    · linarith [hk_min u hlt]
    · exact heq
    · linarith [hu_min k hgt]
  refine Finset.sum_subset hsub fun k hk hknot => ?_
  have hkeq : I.womanRank v k = I.womanRank v u := (Finset.mem_filter.1 hk).2
  have hnn := hx.2.1 k v
  by_contra hne0
  have hk_pos : 0 < x (k, v) := lt_of_le_of_ne hnn (Ne.symm hne0)
  exact hknot (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_pos, fun j hkj =>
    hu_min j (by change I.womanRank v u < I.womanRank v j; rw [← hkeq]; exact hkj)⟩)

/-- Hall's theorem step (`main.tex:478-492`): for `x ∈ SSM(G)`, `|U ∩ V⁺| = |F_W(x)|`, there is a
perfect matching `M` in `E*(x)` between `U ∩ V⁺` and `F_W(x)`, and every `v ∈ F_W(x)` and
`k ∈ N_*(v)` satisfies `v ∈ N*(k)`. -/
private theorem exists_perfectMatching_topEdges_ssm {x : A × B → ℝ}
    (hx : x ∈ I.fractionalStronglyStable) :
    (I.toSMPO.fwSet x).card = (posMen x).card ∧
    (∃ f : {u // u ∈ posMen x} → {w // w ∈ I.toSMPO.fwSet x},
      Function.Bijective f ∧ ∀ u, (f u).1 ∈ I.toSMPO.maxManNeighbors x u.1) ∧
    (∀ w ∈ I.toSMPO.fwSet x, ∀ k ∈ I.minWomanNeighbors x w,
      w ∈ I.toSMPO.maxManNeighbors x k) := by
  classical
  let Upos := posMen x
  let Nstar (u : A) := I.toSMPO.maxManNeighbors x u
  have hNstar_ne : ∀ u ∈ Upos, (Nstar u).Nonempty :=
    fun u hu => I.toSMPO.maxManNeighbors_nonempty hu
  -- Prove Hall's condition `∀ S ⊆ Upos, S.card ≤ (S.biUnion Nstar).card`.
  have hHall : ∀ S : Finset {u // u ∈ Upos},
      S.card ≤ (S.biUnion fun u => Nstar u.1).card := by
    by_contra hnot
    push Not at hnot
    let defic (S : Finset {u // u ∈ Upos}) : ℤ :=
      (S.card : ℤ) - ((S.biUnion fun u => Nstar u.1).card : ℤ)
    obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset {u // u ∈ Upos}))
      defic ⟨∅, Finset.mem_univ _⟩
    obtain ⟨S₀, hS₀_lt⟩ := hnot
    have hdef_pos : 0 < defic S := by
      have hle := hSmax S₀ (Finset.mem_univ S₀)
      dsimp only [defic] at hle ⊢
      omega
    let NS : Finset B := S.biUnion fun u => Nstar u.1
    have hNS_eq : NS.card = (S.biUnion fun u => Nstar u.1).card := rfl
    have hNS_lt : NS.card < S.card := by dsimp only [defic] at hdef_pos; omega
    -- Hall's condition from `NS` into `S` holds by maximality of `defic S`!
    let revN (v : {w // w ∈ NS}) : Finset {u // u ∈ Upos} :=
      S.filter fun u => v.1 ∈ Nstar u.1
    have hHall_rev : ∀ R : Finset {w // w ∈ NS}, R.card ≤ (R.biUnion revN).card := by
      intro R
      let T : Finset {u // u ∈ Upos} := S \ (R.biUnion revN)
      have hsub_S : R.biUnion revN ⊆ S :=
        Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
      have hNT_sub : (T.biUnion fun u => Nstar u.1) ⊆ NS \ (R.image Subtype.val) := by
        intro w hw
        obtain ⟨u, huT, hwu⟩ := Finset.mem_biUnion.1 hw
        obtain ⟨huS, huNot⟩ := Finset.mem_sdiff.1 huT
        refine Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨u, huS, hwu⟩, fun hwR => ?_⟩
        obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.1 hwR
        exact huNot (Finset.mem_biUnion.2 ⟨v, hvR, Finset.mem_filter.2 ⟨huS, hwu⟩⟩)
      have hRimg_sub : R.image Subtype.val ⊆ NS := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
        exact v.2
      have hRimg_card : (R.image Subtype.val).card = R.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hT_card : T.card + (R.biUnion revN).card = S.card :=
        Finset.card_sdiff_add_card_eq_card hsub_S
      have hNT_card : (T.biUnion fun u => Nstar u.1).card + R.card ≤ NS.card := by
        have h1 := Finset.card_le_card hNT_sub
        have h2 := Finset.card_sdiff_add_card_eq_card hRimg_sub
        omega
      have hmaxT := hSmax T (Finset.mem_univ T)
      dsimp only [defic] at hmaxT
      omega
    obtain ⟨g, hg_inj, hg_mem⟩ := HallMarriageTheorem.hall_hard_inductive hHall_rev
    let S' : Finset {u // u ∈ Upos} := Finset.univ.image g
    have hS'_sub : S' ⊆ S := by
      intro u hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
      exact (Finset.mem_filter.1 (hg_mem v)).1
    have hS'_card : S'.card = NS.card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
    have hstep1 : ∑ u ∈ S', ∑ k ∈ Nstar u.1, x (u.1, k) ≥
        ∑ v : {w // w ∈ NS}, ∑ k ∈ I.minWomanNeighbors x v.1, x (k, v.1) := by
      rw [Finset.sum_image (fun a _ b _ h => hg_inj h)]
      refine Finset.sum_le_sum fun v _ => ?_
      have hv_in : v.1 ∈ Nstar (g v).1 := (Finset.mem_filter.1 (hg_mem v)).2
      obtain ⟨hmin, -, hge⟩ := I.mem_minimal_and_sum_ge_ssm hx hv_in
      rw [I.maxManNeighbors_eq_indiff hx hv_in, I.minWomanNeighbors_eq_indiff hx hmin]
      exact hge
    have hstep2 : ∑ u ∈ S, ∑ k ∈ Nstar u.1, x (u.1, k) ≤
        ∑ v : {w // w ∈ NS}, ∑ k ∈ I.minWomanNeighbors x v.1, x (k, v.1) := by
      have hsub_min : ∀ v : {w // w ∈ NS},
          (S.filter fun u => v.1 ∈ Nstar u.1).image Subtype.val ⊆ I.minWomanNeighbors x v.1 := by
        intro v a ha
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
        exact (I.mem_minimal_and_sum_ge_ssm hx (Finset.mem_filter.1 hu).2).1
      have hle_v : ∀ v : {w // w ∈ NS},
          (∑ u ∈ S.filter fun u => v.1 ∈ Nstar u.1, x (u.1, v.1)) ≤
          ∑ k ∈ I.minWomanNeighbors x v.1, x (k, v.1) := fun v => by
        rw [← Finset.sum_image (f := fun k => x (k, v.1)) (g := Subtype.val)
          (fun _ _ _ _ h => Subtype.ext h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_min v) fun k _ _ => hx.2.1 k v.1
      calc ∑ u ∈ S, ∑ k ∈ Nstar u.1, x (u.1, k)
          = ∑ u ∈ S, ∑ v : {w // w ∈ NS}, if v.1 ∈ Nstar u.1 then x (u.1, v.1) else 0 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [← Finset.sum_filter]
            have hbi : (Finset.univ.filter fun v : {w // w ∈ NS} =>
                v.1 ∈ Nstar u.1).image Subtype.val = Nstar u.1 := by
              ext w
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Subtype.exists]
              exact ⟨fun ⟨w', _, hw', heq⟩ => heq ▸ hw',
                fun hw => ⟨w, Finset.mem_biUnion.2 ⟨u, hu, hw⟩, hw, rfl⟩⟩
            conv_lhs => rw [← hbi]
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        _ = ∑ v : {w // w ∈ NS}, ∑ u ∈ S, if v.1 ∈ Nstar u.1 then x (u.1, v.1) else 0 :=
            Finset.sum_comm
        _ = ∑ v : {w // w ∈ NS}, ∑ u ∈ S.filter fun u => v.1 ∈ Nstar u.1, x (u.1, v.1) := by
            refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
        _ ≤ ∑ v : {w // w ∈ NS}, ∑ k ∈ I.minWomanNeighbors x v.1, x (k, v.1) :=
            Finset.sum_le_sum fun v _ => hle_v v
    have hdiff_ne : (S \ S').Nonempty := Finset.sdiff_nonempty.2 fun hsub => by
      have := Finset.card_le_card hsub; omega
    obtain ⟨u₀, hu₀⟩ := hdiff_ne
    obtain ⟨w₀, hw₀⟩ := hNstar_ne u₀.1 u₀.2
    have hu₀_pos : 0 < ∑ k ∈ Nstar u₀.1, x (u₀.1, k) :=
      lt_of_lt_of_le (Finset.mem_filter.1 hw₀).2.1
        (Finset.single_le_sum (fun k _ => hx.2.1 u₀.1 k) hw₀)
    have hstrict : ∑ u ∈ S', ∑ k ∈ Nstar u.1, x (u.1, k) <
        ∑ u ∈ S, ∑ k ∈ Nstar u.1, x (u.1, k) := by
      rw [← Finset.sum_sdiff hS'_sub]
      have hpos_diff : 0 < ∑ u ∈ S \ S', ∑ k ∈ Nstar u.1, x (u.1, k) :=
        lt_of_lt_of_le hu₀_pos
          (Finset.single_le_sum (f := fun u : {u // u ∈ Upos} => ∑ k ∈ Nstar u.1, x (u.1, k))
            (fun u _ => Finset.sum_nonneg fun k _ => hx.2.1 u.1 k) hu₀)
      linarith
    linarith
  obtain ⟨f₀, hf₀_inj, hf₀_mem⟩ := HallMarriageTheorem.hall_hard_inductive hHall
  have hf₀_fw : ∀ u : {u // u ∈ Upos}, f₀ u ∈ I.toSMPO.fwSet x := fun u =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, u.1, u.2, hf₀_mem u⟩
  let f : {u // u ∈ Upos} → {w // w ∈ I.toSMPO.fwSet x} := fun u => ⟨f₀ u, hf₀_fw u⟩
  have hf_inj : Function.Injective f := fun a b h => hf₀_inj (congrArg Subtype.val h)
  have hcard_le1 : Upos.card ≤ (I.toSMPO.fwSet x).card := by
    have := Fintype.card_le_of_injective f hf_inj
    simpa only [Fintype.card_coe] using this
  have hfw_sum_one : ∀ w ∈ I.toSMPO.fwSet x, ∑ u : A, x (u, w) = 1 := by
    intro w hw
    obtain ⟨u, -, hwu⟩ := (Finset.mem_filter.1 hw).2
    exact (I.mem_minimal_and_sum_ge_ssm hx hwu).2.1
  have hsum_Upos : ∀ w : B, (∑ u : A, x (u, w)) = ∑ u ∈ Upos, x (u, w) := fun w => by
    refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => ?_).symm
    have hnn := hx.2.1 u w
    have hle : x (u, w) ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hu_not (mem_posMen.2 ⟨w, hpos⟩)
    linarith
  have hcalc : ((I.toSMPO.fwSet x).card : ℝ) ≤ (Upos.card : ℝ) := by
    calc ((I.toSMPO.fwSet x).card : ℝ)
        = ∑ w ∈ I.toSMPO.fwSet x, (1 : ℝ) := by simp
      _ = ∑ w ∈ I.toSMPO.fwSet x, ∑ u : A, x (u, w) :=
          Finset.sum_congr rfl fun w hw => (hfw_sum_one w hw).symm
      _ = ∑ w ∈ I.toSMPO.fwSet x, ∑ u ∈ Upos, x (u, w) :=
          Finset.sum_congr rfl fun w _ => hsum_Upos w
      _ = ∑ u ∈ Upos, ∑ w ∈ I.toSMPO.fwSet x, x (u, w) := Finset.sum_comm
      _ ≤ ∑ u ∈ Upos, ∑ w : B, x (u, w) :=
          Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => hx.2.1 u w
      _ ≤ ∑ _u ∈ Upos, (1 : ℝ) := Finset.sum_le_sum fun u _ => hx.2.2.1 u
      _ = (Upos.card : ℝ) := by simp
  have hcard_le2 : (I.toSMPO.fwSet x).card ≤ Upos.card := by exact_mod_cast hcalc
  have hcard_eq : (I.toSMPO.fwSet x).card = Upos.card := le_antisymm hcard_le2 hcard_le1
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by simp [hcard_eq]⟩
  have heq_min_max : ∀ w ∈ I.toSMPO.fwSet x, ∀ k ∈ I.minWomanNeighbors x w,
      w ∈ Nstar k := by
    let e := Equiv.ofBijective f hf_bij
    have hsum_top : ∑ u : {u // u ∈ Upos}, ∑ k ∈ Nstar u.1, x (u.1, k) =
        ∑ w : {w // w ∈ I.toSMPO.fwSet x},
          ∑ k ∈ Upos.filter (fun u => w.1 ∈ Nstar u), x (k, w.1) := by
      calc ∑ u : {u // u ∈ Upos}, ∑ k ∈ Nstar u.1, x (u.1, k)
          = ∑ u : {u // u ∈ Upos}, ∑ w : {w // w ∈ I.toSMPO.fwSet x},
              if w.1 ∈ Nstar u.1 then x (u.1, w.1) else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            have hbi : (Finset.univ.filter fun w : {w // w ∈ I.toSMPO.fwSet x} =>
                w.1 ∈ Nstar u.1).image Subtype.val = Nstar u.1 := by
              ext w
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Subtype.exists]
              exact ⟨fun ⟨w', _, hw', heq⟩ => heq ▸ hw',
                fun hw => ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, u.1, u.2, hw⟩, hw, rfl⟩⟩
            conv_lhs => rw [← hbi]
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        _ = ∑ w : {w // w ∈ I.toSMPO.fwSet x}, ∑ u : {u // u ∈ Upos},
              if w.1 ∈ Nstar u.1 then x (u.1, w.1) else 0 := Finset.sum_comm
        _ = ∑ w : {w // w ∈ I.toSMPO.fwSet x},
              ∑ k ∈ Upos.filter (fun u => w.1 ∈ Nstar u), x (k, w.1) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_filter]
            have hbi : (Finset.univ.filter fun u : {u // u ∈ Upos} =>
                w.1 ∈ Nstar u.1).image Subtype.val = Upos.filter (fun u => w.1 ∈ Nstar u) := by
              ext u
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Subtype.exists]
              exact ⟨fun ⟨u', hu', hwu', heq⟩ => heq ▸ ⟨hu', hwu'⟩,
                fun ⟨hu, hwu⟩ => ⟨u, hu, hwu, rfl⟩⟩
            conv_rhs => rw [← hbi]
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    have hge1 : ∑ u : {u // u ∈ Upos}, ∑ k ∈ Nstar u.1, x (u.1, k) ≥
        ∑ w : {w // w ∈ I.toSMPO.fwSet x}, ∑ k ∈ I.minWomanNeighbors x w.1, x (k, w.1) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_le_sum fun w _ => ?_
      have hw_mem : w.1 ∈ Nstar (e.symm w).1 := by
        have hfe : f (e.symm w) = w := e.apply_symm_apply w
        have hval : f₀ (e.symm w) = w.1 := congrArg Subtype.val hfe
        exact hval ▸ hf₀_mem (e.symm w)
      obtain ⟨hmin, -, hge⟩ := I.mem_minimal_and_sum_ge_ssm hx hw_mem
      rw [I.maxManNeighbors_eq_indiff hx hw_mem, I.minWomanNeighbors_eq_indiff hx hmin]
      exact hge
    have hsub_w : ∀ w : {w // w ∈ I.toSMPO.fwSet x},
        Upos.filter (fun u => w.1 ∈ Nstar u) ⊆ I.minWomanNeighbors x w.1 := fun w u hu =>
      (I.mem_minimal_and_sum_ge_ssm hx (Finset.mem_filter.1 hu).2).1
    have hle_w : ∀ w : {w // w ∈ I.toSMPO.fwSet x},
        (∑ k ∈ Upos.filter (fun u => w.1 ∈ Nstar u), x (k, w.1)) ≤
        ∑ k ∈ I.minWomanNeighbors x w.1, x (k, w.1) := fun w =>
      Finset.sum_le_sum_of_subset_of_nonneg (hsub_w w) fun k _ _ => hx.2.1 k w.1
    have hsum_eq_w : ∑ w : {w // w ∈ I.toSMPO.fwSet x},
        ∑ k ∈ Upos.filter (fun u => w.1 ∈ Nstar u), x (k, w.1) =
        ∑ w : {w // w ∈ I.toSMPO.fwSet x}, ∑ k ∈ I.minWomanNeighbors x w.1, x (k, w.1) :=
      le_antisymm (Finset.sum_le_sum fun w _ => hle_w w) (by linarith)
    intro w hw k hk
    by_contra hnot
    have hk_pos : 0 < x (k, w) := (Finset.mem_filter.1 hk).2.1
    have hstrict_w :
        (∑ u ∈ Upos.filter (fun u => w ∈ Nstar u), x (u, w)) <
        ∑ u ∈ I.minWomanNeighbors x w, x (u, w) := by
      rw [← Finset.sum_sdiff (hsub_w ⟨w, hw⟩)]
      have hk_in : k ∈ I.minWomanNeighbors x w \ Upos.filter (fun u => w ∈ Nstar u) :=
        Finset.mem_sdiff.2 ⟨hk, fun hm => hnot (Finset.mem_filter.1 hm).2⟩
      have hpos_sd :
          0 < ∑ u ∈ I.minWomanNeighbors x w \ Upos.filter (fun u => w ∈ Nstar u), x (u, w) :=
        lt_of_lt_of_le hk_pos (Finset.single_le_sum (fun u _ => hx.2.1 u w) hk_in)
      linarith
    have hlt := Finset.sum_lt_sum (fun w' _ => hle_w w') ⟨⟨w, hw⟩, Finset.mem_univ _, hstrict_w⟩
    linarith
  exact ⟨hcard_eq, ⟨f, hf_bij, hf₀_mem⟩, heq_min_max⟩

/-- **Theorem (`thm:ssm`, Kunysz 2018, extreme points, `main.tex:441-496`)**:
the extreme points of the strongly stable matching polytope `SSM(G)` defined by (6a)–(6d) are
precisely the `{0, 1}` incidence vectors of strongly stable matchings of `I`. -/
theorem extremePoints_fractionalStronglyStable :
    I.fractionalStronglyStable.extremePoints ℝ =
      matchingVec '' {M : A ≃. B | I.IsStronglyStable M} := by
  classical
  ext x
  constructor
  · intro ⟨hx, hext⟩
    obtain ⟨hfw_card, ⟨fM, hfM_bij, hfM_mem⟩, -⟩ :=
      I.exists_perfectMatching_topEdges_ssm hx
    obtain ⟨hfu_card, ⟨fN, hfN_bij, hfN_mem⟩, -⟩ :=
      I.swap.exists_perfectMatching_topEdges_ssm
        (show (fun e => x (e.2, e.1)) ∈ I.swap.fractionalStronglyStable from
          I.isFractionalStronglyStable_swap hx)
    have hfw_sub : I.toSMPO.fwSet x ⊆ posWomen x := fun w hw => by
      obtain ⟨u, -, hwu⟩ := (Finset.mem_filter.1 hw).2
      exact mem_posWomen.2 ⟨u, (Finset.mem_filter.1 hwu).2.1⟩
    have hfu_sub : I.toSMPO.fuSet x ⊆ posMen x := fun u hu => by
      obtain ⟨w, -, huw⟩ := (Finset.mem_filter.1 hu).2
      exact mem_posMen.2 ⟨w, (Finset.mem_filter.1 huw).2.1⟩
    have hpos_swap : posMen (fun e => x (e.2, e.1)) = posWomen x := by
      ext w; simp [mem_posMen, mem_posWomen]
    have hmax_swap : ∀ w u, u ∈ I.swap.toSMPO.maxManNeighbors (fun e => x (e.2, e.1)) w ↔
        u ∈ I.toSMPO.maxWomanNeighbors x w := fun w u => by
      rw [SMPOInstance.mem_maxManNeighbors, SMPOInstance.mem_maxWomanNeighbors]
      rfl
    have hfu_swap : I.swap.toSMPO.fwSet (fun e => x (e.2, e.1)) = I.toSMPO.fuSet x := by
      ext u
      simp only [SMPOInstance.mem_fwSet, SMPOInstance.mem_fuSet, hpos_swap, hmax_swap]
    have hfu_card' : (I.toSMPO.fuSet x).card = (posWomen x).card := by
      rwa [hfu_swap, hpos_swap] at hfu_card
    have hle1 := Finset.card_le_card hfw_sub
    have hle2 := Finset.card_le_card hfu_sub
    have hfw_eq : I.toSMPO.fwSet x = posWomen x :=
      Finset.eq_of_subset_of_card_le hfw_sub (by omega)
    have hfu_eq : I.toSMPO.fuSet x = posMen x :=
      Finset.eq_of_subset_of_card_le hfu_sub (by omega)
    have hcol1 : ∀ w ∈ posWomen x, ∑ u : A, x (u, w) = 1 := fun w hw => by
      rw [← hfw_eq] at hw
      obtain ⟨u, -, hwu⟩ := (Finset.mem_filter.1 hw).2
      exact (I.mem_minimal_and_sum_ge_ssm hx hwu).2.1
    have hrow1 : ∀ u ∈ posMen x, ∑ w : B, x (u, w) = 1 := fun u hu => by
      rw [← hfu_eq] at hu
      obtain ⟨w, -, huw⟩ := (Finset.mem_filter.1 hu).2
      exact (I.swap.mem_minimal_and_sum_ge_ssm
        (show (fun e => x (e.2, e.1)) ∈ I.swap.fractionalStronglyStable from
          I.isFractionalStronglyStable_swap hx)
        ((hmax_swap w u).2 huw)).2.1
    -- Build matchings `M` (from `fM`) and `N` (from `fN`).
    let mFun : A → Option B := fun u =>
      if hu : u ∈ posMen x then some (fM ⟨u, hu⟩).1 else none
    have hmFun_inj : ∀ u₁ u₂ w, mFun u₁ = some w → mFun u₂ = some w → u₁ = u₂ := by
      intro u₁ u₂ w h₁ h₂
      dsimp only [mFun] at h₁ h₂
      split_ifs at h₁ with hu₁
      split_ifs at h₂ with hu₂
      have heq : fM ⟨u₁, hu₁⟩ = fM ⟨u₂, hu₂⟩ :=
        Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      exact congrArg Subtype.val (hfM_bij.1 heq)
    let M : A ≃. B := pequivOfInjOn mFun hmFun_inj
    let nFun : B → Option A := fun w =>
      if hw : w ∈ posWomen x then some (fN ⟨w, hpos_swap.symm ▸ hw⟩).1 else none
    have hnFun_inj : ∀ w₁ w₂ u, nFun w₁ = some u → nFun w₂ = some u → w₁ = w₂ := by
      intro w₁ w₂ u h₁ h₂
      dsimp only [nFun] at h₁ h₂
      split_ifs at h₁ with hw₁
      split_ifs at h₂ with hw₂
      have heq : fN ⟨w₁, hpos_swap.symm ▸ hw₁⟩ = fN ⟨w₂, hpos_swap.symm ▸ hw₂⟩ :=
        Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      exact congrArg Subtype.val (hfN_bij.1 heq)
    let N : A ≃. B := (pequivOfInjOn nFun hnFun_inj).symm
    have hM_max : ∀ u w, M u = some w → w ∈ I.toSMPO.maxManNeighbors x u := by
      intro u w hMu
      rw [pequivOfInjOn_apply] at hMu
      dsimp only [mFun] at hMu
      split_ifs at hMu with hu
      rw [← Option.some.inj hMu]
      exact hfM_mem ⟨u, hu⟩
    have hM_min : ∀ u w, M u = some w → u ∈ I.minWomanNeighbors x w := fun u w h =>
      (I.mem_minimal_and_sum_ge_ssm hx (hM_max u w h)).1
    have hN_max : ∀ u w, N u = some w → u ∈ I.toSMPO.maxWomanNeighbors x w := by
      intro u w hNu
      have hNw : N.symm w = some u := N.eq_some_iff.2 hNu
      simp only [N, PEquiv.symm_symm, pequivOfInjOn_apply, nFun] at hNw
      split_ifs at hNw with hw
      rw [← Option.some.inj hNw]
      exact (hmax_swap w _).1 (hfN_mem ⟨w, hpos_swap.symm ▸ hw⟩)
    have hN_min : ∀ u w, N u = some w → w ∈ I.minManNeighbors x u := fun u w h => by
      have h' := (I.swap.mem_minimal_and_sum_ge_ssm
        (show (fun e => x (e.2, e.1)) ∈ I.swap.fractionalStronglyStable from
          I.isFractionalStronglyStable_swap hx)
        ((hmax_swap w u).2 (hN_max u w h))).1
      rw [minManNeighbors, Finset.mem_filter]
      rw [minWomanNeighbors, Finset.mem_filter] at h'
      exact h'
    have hM_pos : ∀ a b, M a = some b → 0 < x (a, b) := fun a b h =>
      (Finset.mem_filter.1 (hM_max a b h)).2.1
    have hN_pos : ∀ a b, N a = some b → 0 < x (a, b) := fun a b h =>
      (Finset.mem_filter.1 (hN_max a b h)).2.1
    have hM_coverA : ∀ u ∈ posMen x, ∃ w, M u = some w := fun u hu =>
      ⟨(fM ⟨u, hu⟩).1, by simp only [M, pequivOfInjOn_apply, mFun, hu, ↓reduceDIte]⟩
    have hM_coverB : ∀ w ∈ posWomen x, ∃ u, M u = some w := fun w hw => by
      have hfw : w ∈ I.toSMPO.fwSet x := hfw_eq ▸ hw
      obtain ⟨⟨u, hu⟩, hfu⟩ := hfM_bij.2 ⟨w, hfw⟩
      exact ⟨u, by
        simp only [M, pequivOfInjOn_apply, mFun, hu, ↓reduceDIte, congrArg Subtype.val hfu]⟩
    have hN_coverB : ∀ w ∈ posWomen x, ∃ u, N u = some w := fun w hw =>
      ⟨(fN ⟨w, hpos_swap.symm ▸ hw⟩).1, N.eq_some_iff.1 (by
        simp only [N, PEquiv.symm_symm, pequivOfInjOn_apply, nFun, hw, ↓reduceDIte])⟩
    have hN_coverA : ∀ u ∈ posMen x, ∃ w, N u = some w := fun u hu => by
      have hfu : u ∈ I.swap.toSMPO.fwSet (fun e => x (e.2, e.1)) := hfu_swap.symm ▸ hfu_eq.symm ▸ hu
      obtain ⟨⟨w, hw⟩, hfw⟩ := hfN_bij.2 ⟨u, hfu⟩
      have hw' : w ∈ posWomen x := hpos_swap ▸ hw
      exact ⟨w, N.eq_some_iff.1 (by
        simp only [N, PEquiv.symm_symm, pequivOfInjOn_apply, nFun, hw', ↓reduceDIte,
          congrArg Subtype.val hfw])⟩
    -- Perturb `x` along `± ε (χ^M - χ^N)` to prove `M = N`.
    let slack1 (u : A) (w : B) : ℝ :=
      (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
      (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
      (∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k w, x (u, k)) - 1
    let slack2 (u : A) (w : B) : ℝ :=
      (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, x (u, i)) +
      (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, x (j, w)) +
      (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff w k u, x (k, w)) - 1
    have hex_pos_min : ∀ (S : Finset (A × B)) (f : A × B → ℝ), (∀ e ∈ S, 0 < f e) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ S, δ ≤ f e := fun S f hf => by
      by_cases h : S.Nonempty
      · refine ⟨(S.image f).min' (h.image f), ?_, fun e he =>
          Finset.min'_le _ _ (Finset.mem_image.2 ⟨e, he, rfl⟩)⟩
        obtain ⟨e, he, heq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image f))
        exact heq ▸ hf e he
      · exact ⟨1, by norm_num, fun e he => False.elim (h ⟨e, he⟩)⟩
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hex_pos_min (Finset.univ.filter fun e => 0 < x e) x
      (fun _ he => (Finset.mem_filter.1 he).2)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := hex_pos_min
      (Finset.univ.filter fun e => I.adj e.1 e.2 ∧ 0 < slack1 e.1 e.2)
      (fun e => slack1 e.1 e.2) (fun _ he => (Finset.mem_filter.1 he).2.2)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hex_pos_min
      (Finset.univ.filter fun e => I.adj e.1 e.2 ∧ 0 < slack2 e.1 e.2)
      (fun e => slack2 e.1 e.2) (fun _ he => (Finset.mem_filter.1 he).2.2)
    let ε : ℝ := min ε₀ (min (δ₁ / 2) (δ₂ / 2))
    have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min (by linarith) (by linarith))
    have hε_pos_le : ∀ u w, 0 < x (u, w) → ε ≤ x (u, w) := fun u w hpos =>
      (min_le_left _ _).trans (hε₀_le (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩))
    have hε_s1_le : ∀ u w, I.adj u w → 0 < slack1 u w → 2 * ε ≤ slack1 u w := fun u w ha hp => by
      have := hδ₁_le (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hp⟩)
      have := (min_le_right ε₀ (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_left (δ₁ / 2) (δ₂ / 2))
      linarith
    have hε_s2_le : ∀ u w, I.adj u w → 0 < slack2 u w → 2 * ε ≤ slack2 u w := fun u w ha hp => by
      have := hδ₂_le (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hp⟩)
      have := (min_le_right ε₀ (min (δ₁ / 2) (δ₂ / 2))).trans (min_le_right (δ₁ / 2) (δ₂ / 2))
      linarith
    have hsplitM : ∀ (y : A × B → ℝ) (u : A) (w : B),
        (∑ i ∈ Finset.univ.filter fun i => I.ManPref u i w, y (u, i)) +
        (∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k w, y (u, k)) =
        ∑ i ∈ Finset.univ.filter fun i => I.ManWeakPref u i w, y (u, i) := by
      intro y u w
      have hdisj : Disjoint (Finset.univ.filter fun i => I.ManPref u i w)
          (Finset.univ.filter fun k => I.ManIndiff u k w) :=
        Finset.disjoint_left.2 fun i h1 h2 => by
          have a : I.manRank u i < I.manRank u w := (Finset.mem_filter.1 h1).2
          have b : I.manRank u i = I.manRank u w := (Finset.mem_filter.1 h2).2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, manPref_iff, manIndiff_iff, manWeakPref_iff]
      omega
    have hsplitW : ∀ (y : A × B → ℝ) (u : A) (w : B),
        (∑ j ∈ Finset.univ.filter fun j => I.WomanPref w j u, y (j, w)) +
        (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff w k u, y (k, w)) =
        ∑ j ∈ Finset.univ.filter fun j => I.WomanWeakPref w j u, y (j, w) := by
      intro y u w
      have hdisj : Disjoint (Finset.univ.filter fun j => I.WomanPref w j u)
          (Finset.univ.filter fun k => I.WomanIndiff w k u) :=
        Finset.disjoint_left.2 fun j h1 h2 => by
          have a : I.womanRank w j < I.womanRank w u := (Finset.mem_filter.1 h1).2
          have b : I.womanRank w j = I.womanRank w u := (Finset.mem_filter.1 h2).2; omega
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, womanPref_iff, womanIndiff_iff, womanWeakPref_iff]
      omega
    have hpert_ineq : ∀ (s : ℝ) (_hs : |s| ≤ ε) (u : A) (w : B)
        (P : B → Prop) (Q : A → Prop) [DecidablePred P] [DecidablePred Q]
        (hge : 1 ≤ (∑ i ∈ Finset.univ.filter P, x (u, i)) +
          (∑ j ∈ Finset.univ.filter Q, x (j, w)))
        (hslack_pos : 0 < (∑ i ∈ Finset.univ.filter P, x (u, i)) +
          (∑ j ∈ Finset.univ.filter Q, x (j, w)) - 1 →
          2 * ε ≤ (∑ i ∈ Finset.univ.filter P, x (u, i)) +
            (∑ j ∈ Finset.univ.filter Q, x (j, w)) - 1)
        (htight : (∑ i ∈ Finset.univ.filter P, x (u, i)) +
          (∑ j ∈ Finset.univ.filter Q, x (j, w)) = 1 →
          (∑ i ∈ Finset.univ.filter P, matchingVec M (u, i)) +
          (∑ j ∈ Finset.univ.filter Q, matchingVec M (j, w)) =
          (∑ i ∈ Finset.univ.filter P, matchingVec N (u, i)) +
          (∑ j ∈ Finset.univ.filter Q, matchingVec N (j, w))),
        1 ≤ (∑ i ∈ Finset.univ.filter P,
              (x (u, i) + s * (matchingVec M (u, i) - matchingVec N (u, i)))) +
            (∑ j ∈ Finset.univ.filter Q,
              (x (j, w) + s * (matchingVec M (j, w) - matchingVec N (j, w)))) := by
      intro s hs u w P Q _ _ hge hsl_le htight
      let sl := (∑ i ∈ Finset.univ.filter P, x (u, i)) + (∑ j ∈ Finset.univ.filter Q, x (j, w)) - 1
      let cM := (∑ i ∈ Finset.univ.filter P, matchingVec M (u, i)) +
        (∑ j ∈ Finset.univ.filter Q, matchingVec M (j, w))
      let cN := (∑ i ∈ Finset.univ.filter P, matchingVec N (u, i)) +
        (∑ j ∈ Finset.univ.filter Q, matchingVec N (j, w))
      have hrew : (∑ i ∈ Finset.univ.filter P,
            (x (u, i) + s * (matchingVec M (u, i) - matchingVec N (u, i)))) +
          (∑ j ∈ Finset.univ.filter Q,
            (x (j, w) + s * (matchingVec M (j, w) - matchingVec N (j, w)))) =
          1 + sl + s * (cM - cN) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sl, cM, cN]
        ring
      rw [hrew]
      by_cases hpos_sl : 0 < sl
      · have hM_b := matchingVec_filter_pair_bounds M u w P Q
        have hN_b := matchingVec_filter_pair_bounds N u w P Q
        have hdiff : |cM - cN| ≤ 2 := abs_le.2
          ⟨by linarith [hM_b.1, hN_b.2], by linarith [hM_b.2, hN_b.1]⟩
        have hbound : -(s * (cM - cN)) ≤ 2 * ε := by
          calc -(s * (cM - cN)) ≤ |s * (cM - cN)| := neg_le_abs _
            _ = |s| * |cM - cN| := abs_mul _ _
            _ ≤ ε * 2 := mul_le_mul hs hdiff (abs_nonneg _) hε_pos.le
            _ = 2 * ε := mul_comm _ _
        linarith [hsl_le hpos_sl]
      · have hsl0 : sl = 0 := le_antisymm (le_of_not_gt hpos_sl) (sub_nonneg.2 hge)
        have hbal := htight (by dsimp only [sl] at hsl0; linarith)
        dsimp only [cM, cN]
        rw [hsl0, hbal, sub_self, mul_zero, add_zero, add_zero]
    have hpert : ∀ s : ℝ, |s| ≤ ε →
        (fun e => x e + s * (matchingVec M e - matchingVec N e)) ∈ I.fractionalStronglyStable := by
      intro s hs
      refine ⟨fun u w hna => ?_, fun u w => ?_, fun u => ?_, fun w => ?_,
        fun u w hadj => ?_, fun u w hadj => ?_⟩
      · have hx0 := hx.1 u w hna
        have hM0 : matchingVec M (u, w) = 0 := by
          rw [matchingVec_eq_ite, ite_eq_right fun h => by linarith [hM_pos u w h]]
        have hN0 : matchingVec N (u, w) = 0 := by
          rw [matchingVec_eq_ite, ite_eq_right fun h => by linarith [hN_pos u w h]]
        simp [hx0, hM0, hN0]
      · by_cases hpos : 0 < x (u, w)
        · have hle := hε_pos_le u w hpos
          have hdiff : |matchingVec M (u, w) - matchingVec N (u, w)| ≤ 1 := by
            rw [matchingVec_eq_ite, matchingVec_eq_ite]; split_ifs <;> norm_num
          have hmul : -(s * (matchingVec M (u, w) - matchingVec N (u, w))) ≤ ε := by
            calc -(s * (matchingVec M (u, w) - matchingVec N (u, w)))
                ≤ |s * (matchingVec M (u, w) - matchingVec N (u, w))| := neg_le_abs _
              _ = |s| * |matchingVec M (u, w) - matchingVec N (u, w)| := abs_mul _ _
              _ ≤ ε * 1 := mul_le_mul hs hdiff (abs_nonneg _) hε_pos.le
              _ = ε := mul_one _
          linarith
        · have hx0 : x (u, w) = 0 := le_antisymm (le_of_not_gt hpos) (hx.2.1 u w)
          have hM0 : matchingVec M (u, w) = 0 := by
            rw [matchingVec_eq_ite, ite_eq_right fun h => by linarith [hM_pos u w h]]
          have hN0 : matchingVec N (u, w) = 0 := by
            rw [matchingVec_eq_ite, ite_eq_right fun h => by linarith [hN_pos u w h]]
          simp [hx0, hM0, hN0]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        by_cases hu : u ∈ posMen x
        · obtain ⟨wM, hwM⟩ := hM_coverA u hu
          obtain ⟨wN, hwN⟩ := hN_coverA u hu
          have hsM : ∑ w : B, matchingVec M (u, w) = 1 := by
            simpa [hwM] using sum_filter_matchingVec_u M u (fun _ => True)
          have hsN : ∑ w : B, matchingVec N (u, w) = 1 := by
            simpa [hwN] using sum_filter_matchingVec_u N u (fun _ => True)
          rw [hsM, hsN, sub_self, mul_zero, add_zero]; exact hx.2.2.1 u
        · have hsM : ∑ w : B, matchingVec M (u, w) = 0 := Finset.sum_eq_zero fun w _ => by
            rw [matchingVec_eq_ite, ite_eq_right fun h => hu (mem_posMen.2 ⟨w, hM_pos u w h⟩)]
          have hsN : ∑ w : B, matchingVec N (u, w) = 0 := Finset.sum_eq_zero fun w _ => by
            rw [matchingVec_eq_ite, ite_eq_right fun h => hu (mem_posMen.2 ⟨w, hN_pos u w h⟩)]
          rw [hsM, hsN, sub_self, mul_zero, add_zero]; exact hx.2.2.1 u
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        by_cases hw : w ∈ posWomen x
        · obtain ⟨uM, huM⟩ := hM_coverB w hw
          obtain ⟨uN, huN⟩ := hN_coverB w hw
          have hsM : ∑ u : A, matchingVec M (u, w) = 1 := by
            simpa [M.eq_some_iff.2 huM] using sum_filter_matchingVec_w M w (fun _ => True)
          have hsN : ∑ u : A, matchingVec N (u, w) = 1 := by
            simpa [N.eq_some_iff.2 huN] using sum_filter_matchingVec_w N w (fun _ => True)
          rw [hsM, hsN, sub_self, mul_zero, add_zero]; exact hx.2.2.2.1 w
        · have hsM : ∑ u : A, matchingVec M (u, w) = 0 := Finset.sum_eq_zero fun u _ => by
            rw [matchingVec_eq_ite, ite_eq_right fun h => hw (mem_posWomen.2 ⟨u, hM_pos u w h⟩)]
          have hsN : ∑ u : A, matchingVec N (u, w) = 0 := Finset.sum_eq_zero fun u _ => by
            rw [matchingVec_eq_ite, ite_eq_right fun h => hw (mem_posWomen.2 ⟨u, hN_pos u w h⟩)]
          rw [hsM, hsN, sub_self, mul_zero, add_zero]; exact hx.2.2.2.1 w
      · let y : A × B → ℝ := fun e => x e + s * (matchingVec M e - matchingVec N e)
        have hrew := hsplitM y u w
        have hrewx := hsplitM x u w
        have hmain := hpert_ineq s hs u w (I.ManWeakPref u · w) (I.WomanPref w · u)
          (by linarith [hx.2.2.2.2.1 u w hadj])
          (fun hp => by
            have : 0 < slack1 u w := by unfold slack1; linarith
            have := hε_s1_le u w hadj this; unfold slack1 at this; linarith)
          (tight_balance_general hx.2.1 hx.2.2.1 hx.2.2.2.1 hrow1 hcol1 hM_pos hN_pos
            hM_coverA hN_coverA hM_coverB hN_coverB (I.ManWeakPref u · w) (I.WomanPref w · u)
            (fun wM i hwM hi_pos hi => by
              have hmax := (Finset.mem_filter.1 (hM_max u wM hwM)).2.2
              exact le_trans (by by_contra hlt; push Not at hlt; linarith [hmax i hlt]) hi)
            (fun wN i hwN hi_pos hnot => by
              have hmin := (Finset.mem_filter.1 (hN_min u wN hwN)).2.2
              have hge : I.manRank u i ≤ I.manRank u wN := by
                by_contra hlt; push Not at hlt; linarith [hmin i hlt]
              exact fun h => hnot (le_trans hge h))
            (fun uN j huN hj_pos hj => by
              have hmax := (Finset.mem_filter.1 (hN_max uN w huN)).2.2
              exact lt_of_le_of_lt (by by_contra hlt; push Not at hlt; linarith [hmax j hlt]) hj)
            (fun uM j huM hj_pos hnot => by
              have hmin := (Finset.mem_filter.1 (hM_min uM w huM)).2.2
              have hge : I.womanRank w j ≤ I.womanRank w uM := by
                by_contra hlt; push Not at hlt; linarith [hmin j hlt]
              exact fun h => hnot (lt_of_le_of_lt hge h)))
        dsimp only [y] at hrew; linarith
      · let y : A × B → ℝ := fun e => x e + s * (matchingVec M e - matchingVec N e)
        have hrew := hsplitW y u w
        have hrewx := hsplitW x u w
        have hmain := hpert_ineq s hs u w (I.ManPref u · w) (I.WomanWeakPref w · u)
          (by linarith [hx.2.2.2.2.2 u w hadj])
          (fun hp => by
            have : 0 < slack2 u w := by unfold slack2; linarith
            have := hε_s2_le u w hadj this; unfold slack2 at this; linarith)
          (tight_balance_general hx.2.1 hx.2.2.1 hx.2.2.2.1 hrow1 hcol1 hM_pos hN_pos
            hM_coverA hN_coverA hM_coverB hN_coverB (I.ManPref u · w) (I.WomanWeakPref w · u)
            (fun wM i hwM hi_pos hi => by
              have hmax := (Finset.mem_filter.1 (hM_max u wM hwM)).2.2
              exact lt_of_le_of_lt (by by_contra hlt; push Not at hlt; linarith [hmax i hlt]) hi)
            (fun wN i hwN hi_pos hnot => by
              have hmin := (Finset.mem_filter.1 (hN_min u wN hwN)).2.2
              have hge : I.manRank u i ≤ I.manRank u wN := by
                by_contra hlt; push Not at hlt; linarith [hmin i hlt]
              exact fun h => hnot (lt_of_le_of_lt hge h))
            (fun uN j huN hj_pos hj => by
              have hmax := (Finset.mem_filter.1 (hN_max uN w huN)).2.2
              exact le_trans (by by_contra hlt; push Not at hlt; linarith [hmax j hlt]) hj)
            (fun uM j huM hj_pos hnot => by
              have hmin := (Finset.mem_filter.1 (hM_min uM w huM)).2.2
              have hge : I.womanRank w j ≤ I.womanRank w uM := by
                by_contra hlt; push Not at hlt; linarith [hmin j hlt]
              exact fun h => hnot (le_trans hge h)))
        dsimp only [y] at hrew; linarith
    -- Extremality yields `M = N`.
    let x₁ : A × B → ℝ := fun e => x e + ε * (matchingVec M e - matchingVec N e)
    let x₂ : A × B → ℝ := fun e => x e + (-ε) * (matchingVec M e - matchingVec N e)
    have hx₁ : x₁ ∈ I.fractionalStronglyStable := hpert ε (by rw [abs_of_pos hε_pos])
    have hx₂ : x₂ ∈ I.fractionalStronglyStable := hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    have hmid : x ∈ openSegment ℝ x₁ x₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext e; simp only [x₁, x₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hx₁_eq : x₁ = x := hext hx₁ hx₂ hmid
    have hMN : M = N := matchingVec_injective (by
      ext e
      have h := congrFun hx₁_eq e
      dsimp only [x₁] at h
      have hmul : ε * (matchingVec M e - matchingVec N e) = 0 := by linarith
      rcases mul_eq_zero.1 hmul with h0 | h0 <;> linarith)
    -- Every positive neighbor of `u ∈ posMen x` is tied with `M u` (and symmetrically for `w`).
    have hall_tied_u : ∀ u k₁ k₂, 0 < x (u, k₁) → 0 < x (u, k₂) →
        I.manRank u k₁ = I.manRank u k₂ := by
      intro u k₁ k₂ h1 h2
      obtain ⟨w, hMu⟩ := hM_coverA u (mem_posMen.2 ⟨k₁, h1⟩)
      have hmax := (Finset.mem_filter.1 (hM_max u w hMu)).2.2
      have hmin := (Finset.mem_filter.1 (hN_min u w (hMN ▸ hMu))).2.2
      have hb : ∀ k, 0 < x (u, k) → I.manRank u k = I.manRank u w := fun k hk => le_antisymm
        (by by_contra h; push Not at h; linarith [hmin k h])
        (by by_contra h; push Not at h; linarith [hmax k h])
      exact (hb k₁ h1).trans (hb k₂ h2).symm
    have hall_tied_w : ∀ w k₁ k₂, 0 < x (k₁, w) → 0 < x (k₂, w) →
        I.womanRank w k₁ = I.womanRank w k₂ := by
      intro w k₁ k₂ h1 h2
      obtain ⟨u, hMu⟩ := hM_coverB w (mem_posWomen.2 ⟨k₁, h1⟩)
      have hmax := (Finset.mem_filter.1 (hN_max u w (hMN ▸ hMu))).2.2
      have hmin := (Finset.mem_filter.1 (hM_min u w hMu)).2.2
      have hb : ∀ k, 0 < x (k, w) → I.womanRank w k = I.womanRank w u := fun k hk => le_antisymm
        (by by_contra h; push Not at h; linarith [hmin k h])
        (by by_contra h; push Not at h; linarith [hmax k h])
      exact (hb k₁ h1).trans (hb k₂ h2).symm
    -- Reindex `x` on `posMen x × posWomen x` to a doubly stochastic matrix and apply Birkhoff.
    let eM : {u // u ∈ posMen x} ≃ {w // w ∈ posWomen x} :=
      (Equiv.ofBijective fM hfM_bij).trans
        { toFun := fun w => ⟨w.1, hfw_eq ▸ w.2⟩
          invFun := fun w => ⟨w.1, hfw_eq.symm ▸ w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let X : Matrix {u // u ∈ posMen x} {u // u ∈ posMen x} ℝ :=
      fun u₁ u₂ => x (u₁.1, (eM u₂).1)
    have hX_ds : X ∈ doublyStochastic ℝ {u // u ∈ posMen x} := by
      rw [mem_doublyStochastic]
      refine ⟨fun u₁ u₂ => hx.2.1 u₁.1 (eM u₂).1, ?_, ?_⟩
      · ext u₁
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, X]
        rw [Equiv.sum_comp eM (fun w => x (u₁.1, w.1))]
        have hfull : ∑ w : {w // w ∈ posWomen x}, x (u₁.1, w.1) = ∑ w : B, x (u₁.1, w) := by
          rw [Finset.sum_coe_sort (posWomen x) (fun w => x (u₁.1, w))]
          refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not => ?_
          by_contra hne0
          exact hw_not (mem_posWomen.2 ⟨u₁.1, lt_of_le_of_ne (hx.2.1 u₁.1 w) (Ne.symm hne0)⟩)
        rw [hfull]; exact hrow1 u₁.1 u₁.2
      · ext u₂
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, X]
        have hfull : ∑ u₁ : {u // u ∈ posMen x}, x (u₁.1, (eM u₂).1) =
            ∑ u₁ : A, x (u₁, (eM u₂).1) := by
          rw [Finset.sum_coe_sort (posMen x) (fun u => x (u, (eM u₂).1))]
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => by
            by_contra hne0
            exact hu_not (mem_posMen.2
              ⟨(eM u₂).1, lt_of_le_of_ne (hx.2.1 u (eM u₂).1) (Ne.symm hne0)⟩)
        rw [hfull]; exact hcol1 (eM u₂).1 (eM u₂).2
    have hX_ds' : X ∈ (doublyStochastic ℝ {u // u ∈ posMen x} : Set _) := hX_ds
    rw [doublyStochastic_eq_convexHull_permMatrix, convexHull_eq] at hX_ds'
    obtain ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hX_comb⟩ := hX_ds'
    have ht_pos_ne : ∃ i ∈ t, 0 < w i := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (hw_nn i hi)]
    let liftMat (Z : Matrix {u // u ∈ posMen x} {u // u ∈ posMen x} ℝ) : A × B → ℝ := fun e =>
      if h : e.1 ∈ posMen x ∧ e.2 ∈ posWomen x then
        Z ⟨e.1, h.1⟩ (eM.symm ⟨e.2, h.2⟩)
      else 0
    have hlift_X : liftMat X = x := by
      ext ⟨u, v⟩; dsimp only [liftMat, X]; split_ifs with h
      · simp
      · push Not at h; by_contra hne0
        have hpos : 0 < x (u, v) := lt_of_le_of_ne (hx.2.1 u v) hne0
        exact h (mem_posMen.2 ⟨v, hpos⟩) (mem_posWomen.2 ⟨u, hpos⟩)
    have hlift_comb : t.centerMass w (fun i => liftMat (z i)) = x := by
      rw [← hlift_X, ← hX_comb]; ext ⟨u, v⟩
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, liftMat]
      split_ifs <;> simp
    have hlift_mem : ∀ i ∈ t, 0 < w i → liftMat (z i) ∈ I.fractionalStronglyStable := by
      intro i hi hwi_pos
      obtain ⟨σ, hσ⟩ := hz_mem i hi
      have hZ_ds : z i ∈ doublyStochastic ℝ {u // u ∈ posMen x} :=
        hσ ▸ permMatrix_mem_doublyStochastic
      have hsupp_pos : ∀ u v, 0 < liftMat (z i) (u, v) → 0 < x (u, v) := by
        intro u v hpos; by_contra hle; push Not at hle
        have hcomb0 := congrFun hlift_comb (u, v)
        rw [le_antisymm hle (hx.2.1 u v)] at hcomb0
        simp only [Finset.centerMass, hw_sum, inv_one, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, one_mul] at hcomb0
        have hterm_nn : ∀ j ∈ t, 0 ≤ w j * liftMat (z j) (u, v) := fun j hj => by
          refine mul_nonneg (hw_nn j hj) ?_; dsimp only [liftMat]; split_ifs
          · obtain ⟨τ, hτ⟩ := hz_mem j hj
            exact (mem_doublyStochastic.1 (hτ ▸ permMatrix_mem_doublyStochastic)).1 _ _
          · exact le_rfl
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hcomb0 i hi
        nlinarith
      have hZ_nn : ∀ u v, 0 ≤ liftMat (z i) (u, v) := fun u v => by
        dsimp only [liftMat]; split_ifs
        · exact (mem_doublyStochastic.1 hZ_ds).1 _ _
        · exact le_rfl
      have hZ_row : ∀ u : A, ∑ v : B, liftMat (z i) (u, v) = if u ∈ posMen x then 1 else 0 := by
        intro u; split_ifs with hu
        · have hsub : ∑ v : B, liftMat (z i) (u, v) =
              ∑ v : {w // w ∈ posWomen x}, z i ⟨u, hu⟩ (eM.symm v) := by
            rw [← Finset.sum_subset (Finset.subset_univ (posWomen x))
              (fun v _ hnot => by simp only [liftMat, hnot, and_false, ↓reduceDIte]),
              ← Finset.sum_coe_sort (posWomen x)]
            exact Finset.sum_congr rfl fun v _ => by
              simp only [liftMat, hu, v.2, and_self, ↓reduceDIte]
          rw [hsub, Equiv.sum_comp eM.symm (fun u₂ => z i ⟨u, hu⟩ u₂)]
          simpa [Matrix.mulVec, dotProduct] using
            congrFun (mem_doublyStochastic.1 hZ_ds).2.1 ⟨u, hu⟩
        · exact Finset.sum_eq_zero fun v _ => by simp only [liftMat, hu, false_and, ↓reduceDIte]
      have hZ_col : ∀ v : B, ∑ u : A, liftMat (z i) (u, v) = if v ∈ posWomen x then 1 else 0 := by
        intro v; split_ifs with hv
        · have hsub : ∑ u : A, liftMat (z i) (u, v) =
              ∑ u : {u // u ∈ posMen x}, z i u (eM.symm ⟨v, hv⟩) := by
            rw [← Finset.sum_subset (Finset.subset_univ (posMen x))
              (fun u _ hnot => by simp only [liftMat, hnot, false_and, ↓reduceDIte]),
              ← Finset.sum_coe_sort (posMen x)]
            exact Finset.sum_congr rfl fun u _ => by
              simp only [liftMat, u.2, hv, and_self, ↓reduceDIte]
          rw [hsub]
          simpa [Matrix.vecMul, dotProduct] using
            congrFun (mem_doublyStochastic.1 hZ_ds).2.2 (eM.symm ⟨v, hv⟩)
        · exact Finset.sum_eq_zero fun u _ => by simp only [liftMat, hv, and_false, ↓reduceDIte]
      have hrow_eq : ∀ u : A, ∑ v : B, liftMat (z i) (u, v) = ∑ v : B, x (u, v) := fun u => by
        rw [hZ_row u]
        split_ifs with hu
        · exact (hrow1 u hu).symm
        · exact (Finset.sum_eq_zero fun v _ => by
            by_contra hne0
            exact hu (mem_posMen.2 ⟨v, lt_of_le_of_ne (hx.2.1 u v) (Ne.symm hne0)⟩)).symm
      have hcol_eq : ∀ v : B, ∑ u : A, liftMat (z i) (u, v) = ∑ u : A, x (u, v) := fun v => by
        rw [hZ_col v]
        split_ifs with hv
        · exact (hcol1 v hv).symm
        · exact (Finset.sum_eq_zero fun u _ => by
            by_contra hne0
            exact hv (mem_posWomen.2 ⟨u, lt_of_le_of_ne (hx.2.1 u v) (Ne.symm hne0)⟩)).symm
      have hfilt_u : ∀ (u : A) (P : ℕ → Prop) [DecidablePred P],
          (∑ k ∈ Finset.univ.filter fun k => P (I.manRank u k), liftMat (z i) (u, k)) =
          ∑ k ∈ Finset.univ.filter fun k => P (I.manRank u k), x (u, k) := fun u P _ =>
        sum_filter_rank_eq_of_tied (I.manRank u) (fun k => liftMat (z i) (u, k)) (fun k => x (u, k))
          (hZ_nn u) (hx.2.1 u) (hsupp_pos u) (hrow_eq u) (hall_tied_u u) P
      have hfilt_w : ∀ (w : B) (P : ℕ → Prop) [DecidablePred P],
          (∑ k ∈ Finset.univ.filter fun k => P (I.womanRank w k), liftMat (z i) (k, w)) =
          ∑ k ∈ Finset.univ.filter fun k => P (I.womanRank w k), x (k, w) := fun w P _ =>
        sum_filter_rank_eq_of_tied (I.womanRank w) (fun k => liftMat (z i) (k, w))
          (fun k => x (k, w)) (fun k => hZ_nn k w) (fun k => hx.2.1 k w) (fun k => hsupp_pos k w)
          (hcol_eq w) (hall_tied_w w) P
      have hfilt_mp : ∀ u v,
          (∑ k ∈ Finset.univ.filter fun k => I.ManPref u k v, liftMat (z i) (u, k)) =
          ∑ k ∈ Finset.univ.filter fun k => I.ManPref u k v, x (u, k) :=
        fun u v => hfilt_u u (· < I.manRank u v)
      have hfilt_wp : ∀ u v,
          (∑ k ∈ Finset.univ.filter fun k => I.WomanPref v k u, liftMat (z i) (k, v)) =
          ∑ k ∈ Finset.univ.filter fun k => I.WomanPref v k u, x (k, v) :=
        fun u v => hfilt_w v (· < I.womanRank v u)
      have hfilt_mi : ∀ u v,
          (∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k v, liftMat (z i) (u, k)) =
          ∑ k ∈ Finset.univ.filter fun k => I.ManIndiff u k v, x (u, k) :=
        fun u v => hfilt_u u (· = I.manRank u v)
      have hfilt_wi : ∀ u v,
          (∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff v k u, liftMat (z i) (k, v)) =
          ∑ k ∈ Finset.univ.filter fun k => I.WomanIndiff v k u, x (k, v) :=
        fun u v => hfilt_w v (· = I.womanRank v u)
      refine ⟨fun u v hna => by
          by_contra hne0
          linarith [hx.1 u v hna, hsupp_pos u v (lt_of_le_of_ne (hZ_nn u v) (Ne.symm hne0))],
        hZ_nn, fun u => by rw [hZ_row u]; split_ifs <;> norm_num,
        fun v => by rw [hZ_col v]; split_ifs <;> norm_num,
        fun u v hadj => by rw [hfilt_mp, hfilt_wp, hfilt_mi]; exact hx.2.2.2.2.1 u v hadj,
        fun u v hadj => by rw [hfilt_mp, hfilt_wp, hfilt_wi]; exact hx.2.2.2.2.2 u v hadj⟩
    obtain ⟨i₀, hi₀, hwi₀_pos⟩ := ht_pos_ne
    have hx_eq_i₀ : x = liftMat (z i₀) := by
      let tPos := t.filter fun j => 0 < w j
      have hzero : ∀ j ∈ t, j ∉ tPos → w j = 0 := fun j hj hnot => le_antisymm
        (by by_contra h; push Not at h; exact hnot (Finset.mem_filter.2 ⟨hj, h⟩)) (hw_nn j hj)
      have htPos_sum : ∑ j ∈ tPos, w j = 1 :=
        (Finset.sum_subset (Finset.filter_subset _ _) hzero).trans hw_sum
      have htPos_comb : tPos.centerMass w (fun j => liftMat (z j)) = x := by
        rw [← hlift_comb]; simp only [Finset.centerMass, hw_sum, htPos_sum, inv_one, one_smul]
        exact Finset.sum_subset (Finset.filter_subset _ _)
          fun j hj hn => by rw [hzero j hj hn, zero_smul]
      have hi₀_pos : i₀ ∈ tPos := Finset.mem_filter.2 ⟨hi₀, hwi₀_pos⟩
      by_cases hwi₀_one : w i₀ = 1
      · have hsum_er : ∑ k ∈ tPos.erase i₀, w k = 0 := by
          linarith [Finset.add_sum_erase tPos w hi₀_pos]
        rw [← htPos_comb]; simp only [Finset.centerMass, htPos_sum, inv_one, one_smul]
        rw [Finset.sum_eq_single i₀ (fun j hj hne => by
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
            hw_nn k (Finset.mem_filter.1 (Finset.mem_of_mem_erase hk)).1).1 hsum_er j
            (Finset.mem_erase.2 ⟨hne, hj⟩), zero_smul]) (fun h => False.elim (h hi₀_pos)),
          hwi₀_one, one_smul]
      · have hwi₀_lt1 : w i₀ < 1 := lt_of_le_of_ne
          (by rw [← htPos_sum]; exact Finset.single_le_sum (fun k hk => hw_nn k
            (Finset.mem_filter.1 hk).1) hi₀_pos) hwi₀_one
        have hb : 0 < 1 - w i₀ := sub_pos.2 hwi₀_lt1
        have hsum_t' : ∑ j ∈ tPos.erase i₀, w j = 1 - w i₀ := by
          linarith [Finset.add_sum_erase tPos w hi₀_pos]
        let y_rest := (tPos.erase i₀).centerMass w (fun j => liftMat (z j))
        have hy_rest_mem : y_rest ∈ I.fractionalStronglyStable :=
          I.convex_fractionalStronglyStable.centerMass_mem
            (fun j hj => hw_nn j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).1)
            (by rw [hsum_t']; exact hb)
            (fun j hj => hlift_mem j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).1
              (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2)
        have hseg : x ∈ openSegment ℝ (liftMat (z i₀)) y_rest := by
          refine ⟨w i₀, 1 - w i₀, hwi₀_pos, hb, by ring, ?_⟩
          rw [← htPos_comb]
          simp only [y_rest, Finset.centerMass, htPos_sum, hsum_t', inv_one, one_smul]
          rw [← Finset.add_sum_erase tPos _ hi₀_pos, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
        exact (hext (hlift_mem i₀ hi₀ hwi₀_pos) hy_rest_mem hseg).symm
    obtain ⟨σ, hσ⟩ := hz_mem i₀ hi₀
    let pFun : A → Option B := fun u =>
      if hu : u ∈ posMen x then some (eM (σ ⟨u, hu⟩)).1 else none
    have hpFun_inj : ∀ u₁ u₂ w, pFun u₁ = some w → pFun u₂ = some w → u₁ = u₂ := by
      intro u₁ u₂ w h₁ h₂; dsimp only [pFun] at h₁ h₂
      split_ifs at h₁ with hu₁; split_ifs at h₂ with hu₂
      have heq : eM (σ ⟨u₁, hu₁⟩) = eM (σ ⟨u₂, hu₂⟩) :=
        Subtype.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      exact congrArg Subtype.val (σ.injective (eM.injective heq))
    let P : A ≃. B := pequivOfInjOn pFun hpFun_inj
    have hx_eq_P : x = matchingVec P := by
      rw [hx_eq_i₀]; ext ⟨u, v⟩; dsimp only [liftMat]; rw [← hσ]
      rw [matchingVec_eq_ite, pequivOfInjOn_apply]; dsimp only [pFun]
      by_cases hu : u ∈ posMen x
      · by_cases hv : v ∈ posWomen x
        · simp only [hu, hv, and_self, ↓reduceDIte, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq]
          have hiff : σ ⟨u, hu⟩ = eM.symm ⟨v, hv⟩ ↔ (eM (σ ⟨u, hu⟩)).1 = v :=
            ⟨fun h => by rw [h, Equiv.apply_symm_apply],
             fun h => by have hs : eM (σ ⟨u, hu⟩) = ⟨v, hv⟩ := Subtype.ext h
                         rw [← hs, Equiv.symm_apply_apply]⟩
          simp only [hiff]
        · simp only [hu, hv, and_false, ↓reduceDIte, Option.some.injEq]
          have hne : (eM (σ ⟨u, hu⟩)).1 ≠ v := fun h => hv (h ▸ (eM (σ ⟨u, hu⟩)).2)
          rw [ite_eq_right hne]
      · simp [hu]
    exact ⟨P, (I.matchingVec_mem_fractionalStronglyStable_iff P).1 (hx_eq_P ▸ hx), hx_eq_P.symm⟩
  · rintro ⟨M, hM, rfl⟩
    refine ⟨(I.matchingVec_mem_fractionalStronglyStable_iff M).2 hM, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hseg⟩
    ext ⟨u, w⟩
    have hval := congrFun hseg (u, w)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchingVec_eq_ite] at hval ⊢
    split_ifs at hval ⊢ <;> nlinarith [hx₁.2.1 u w, hx₂.2.1 u w,
      I.entry_le_one_of_mem_fractionalStronglyStable hx₁ u w,
      I.entry_le_one_of_mem_fractionalStronglyStable hx₂ u w]

/-- **Theorem (`thm:ssm`, Kunysz 2018, polytope integrality, `main.tex:441-496`)**:
the linear system (6a)–(6d) equals the convex hull of the `{0, 1}` incidence vectors of strongly
stable matchings of `I`. -/
theorem fractionalStronglyStable_eq_convexHull :
    I.fractionalStronglyStable =
      convexHull ℝ (matchingVec '' {M : A ≃. B | I.IsStronglyStable M}) := by
  have hfin_pequiv : Finite (A ≃. B) :=
    Finite.of_injective (fun M : A ≃. B => (M : A → Option B))
      (fun _ _ h => PEquiv.ext fun a => congrFun h a)
  have hcl : IsClosed (convexHull ℝ (matchingVec '' {M : A ≃. B | I.IsStronglyStable M})) :=
    (((Set.toFinite _).image matchingVec).isCompact_convexHull ℝ).isClosed
  have hkm := closure_convexHull_extremePoints I.isCompact_fractionalStronglyStable
    I.convex_fractionalStronglyStable
  rw [I.extremePoints_fractionalStronglyStable, hcl.closure_eq] at hkm
  exact hkm.symm

end SMTIInstance

end Papers.arxiv_2105_09602
