module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.Reduction

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Vehicle Generalization of the $L_p$-TSP Reduction (`main.tex:781-799`)

This module formalizes Section 5 of Farhadi–Toriello–Tetali (`arXiv:2107.10454`), extending the
reduction from $L_p$-TSP to Segmented-TSP (`Lemma \ref{lem:loss}` and `Theorem \ref{thm:reduction}`)
to `m ≥ 1` vehicles dispatching from arbitrary starting locations `starts : Fin m → V`:

* `MultiVehicleRoute`, `mvVisitTime`, `mvLpCost`, `mvOptLp`, and `exists_mvOptLp`.
* `MultiVehicleSegmentedTSPInstance`, `MVSatisfiesDeadlines`, and
  `MultiVehicleSegmentedTSPSolver`.
* `multiVehicle_lemma_loss`: synchronized random shift `j ∈ Fin k` putting all `m` vehicles back
  at their starting hubs simultaneously at `3 λ_i` with expected $p$-th power loss `≤ 1 + ε`.
* `mvReductionQueries`, `multiVehicle_reduction_query_count`, and
  `multiVehicle_reduction_approx`: strongly polynomial query count (independent of metric aspect
  ratio) and constructive `(1 + ε) * α`-approximation for all `1 ≤ p ≤ ∞`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Multi-Vehicle Routes, Visit Times, and Optimal $L_p$ Objective -/

section MultiVehicleDefs

variable {V : Type*} [PseudoMetricSpace V]

private theorem dist_le_walkLen_of_head_getLast {w : List V} {a b : V}
    (hhd : w.head? = some a) (hgl : w.getLast? = some b) : dist a b ≤ walkLen w := by
  cases w with
  | nil => simp at hhd
  | cons x tl =>
    have hxa : x = a := by simpa using hhd
    subst hxa
    have hgb : (x :: tl).getLast (List.cons_ne_nil x tl) = b := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x tl)] at hgl
      exact Option.some.inj hgl
    exact dist_le_walkLen_of_cons x tl b hgb

/-- A multi-vehicle routing solution for `m` vehicles starting at hubs `starts : Fin m → V`: each
vehicle `q` follows a walk `walks q` starting at `starts q`, and every destination `v : V` is
visited by at least one vehicle (`main.tex:783-791`). -/
@[ext]
structure MultiVehicleRoute (V : Type*) {m : ℕ} (starts : Fin m → V) where
  /-- Walk traversed by each vehicle `q : Fin m`. -/
  walks : Fin m → List V
  /-- Each vehicle starts at its assigned depot `starts q`. -/
  head_eq : ∀ q : Fin m, (walks q).head? = some (starts q)
  /-- Every destination is visited by at least one vehicle. -/
  covers : ∀ v : V, ∃ q : Fin m, v ∈ walks q

theorem mv_exists_first_split {α : Type*} (l : List α) {v : α} (hv : v ∈ l) :
    ∃ p q : List α, l = p ++ v :: q ∧ v ∉ p := by
  induction l with
  | nil => cases hv
  | cons a tl ih =>
    by_cases hva : v = a
    · exact ⟨[], tl, by simp [hva], by simp⟩
    · obtain ⟨p, q, rfl, hvp⟩ := ih ((List.mem_cons.mp hv).resolve_left hva)
      exact ⟨a :: p, q, rfl, by simp [hva, hvp]⟩

/-- First arrival time of vertex `v` along walk `w` (`0` if `v ∉ w`). -/
noncomputable def mvWalkFirstTime (w : List V) (v : V) : ℝ := by
  classical
  exact if hv : v ∈ w then
    walkLen ((mv_exists_first_split w hv).choose ++ [v])
  else 0

theorem mvWalkFirstTime_nonneg (w : List V) (v : V) : 0 ≤ mvWalkFirstTime w v := by
  classical
  unfold mvWalkFirstTime
  split_ifs
  · exact walkLen_nonneg _
  · exact le_rfl

private theorem first_split_prefix_unique {α : Type*} {v : α} :
    ∀ {p₁ p₂ q₁ q₂ : List α}, p₁ ++ v :: q₁ = p₂ ++ v :: q₂ → v ∉ p₁ → v ∉ p₂ → p₁ = p₂ := by
  intro p₁
  induction p₁ with
  | nil =>
    intro p₂ q₁ q₂ h _ hvp₂
    cases p₂ with
    | nil => rfl
    | cons a t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (by intro hEq; exact hvp₂ (hEq ▸ List.mem_cons_self))
  | cons a t ih =>
    intro p₂ q₁ q₂ h hvp₁ hvp₂
    cases p₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by intro hEq; exact hvp₁ (hEq ▸ List.mem_cons_self))
    | cons b s =>
      simp only [List.cons_append, List.cons.injEq] at h
      have ht := ih h.2 (fun hv ↦ hvp₁ (List.mem_cons_of_mem a hv))
        (fun hv ↦ hvp₂ (List.mem_cons_of_mem b hv))
      rw [h.1, ht]

theorem mvWalkFirstTime_eq_of_first_split {w : List V} {v : V} {p q : List V}
    (hpq : w = p ++ v :: q) (hvp : v ∉ p) :
    mvWalkFirstTime w v = walkLen (p ++ [v]) := by
  classical
  have hv : v ∈ w := hpq ▸ List.mem_append_right p List.mem_cons_self
  unfold mvWalkFirstTime
  simp only [hv, ↓reduceDIte]
  let hsp := mv_exists_first_split w hv
  obtain ⟨q', hpq', hvp'⟩ := hsp.choose_spec
  have huniq : hsp.choose = p := first_split_prefix_unique (hpq'.symm.trans hpq) hvp' hvp
  rw [huniq]

theorem mvWalkFirstTime_le_of_prefix {w pre suf : List V} {v : V}
    (hsplit : w = pre ++ suf) (hv : v ∈ pre) :
    mvWalkFirstTime w v ≤ walkLen pre := by
  classical
  have hv_w : v ∈ w := hsplit ▸ List.mem_append_left suf hv
  obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w hv_w
  rw [mvWalkFirstTime_eq_of_first_split hpq hvp]
  obtain ⟨p1, q1, hpq1, _⟩ := mv_exists_first_split pre hv
  have hpre_eq : p ++ v :: q = p1 ++ v :: (q1 ++ suf) := by
    rw [← hpq, hsplit, hpq1]; simp [List.append_assoc]
  have hlen_le : p.length ≤ p1.length := by
    by_contra hgt
    push Not at hgt
    have hv_at : (p ++ v :: q)[p1.length]? = some v := by
      rw [hpre_eq, List.getElem?_append_right le_rfl]; simp
    rw [List.getElem?_append_left hgt] at hv_at
    exact hvp (List.mem_of_getElem? hv_at)
  have hprefix : ∃ r, p1 = p ++ r := by
    have htake : p1.take p.length = p := by
      refine List.ext_getElem? fun i ↦ ?_
      by_cases hi : i < p.length
      · rw [List.getElem?_take_of_lt hi]
        have h1 : (p ++ v :: q)[i]? = (p1 ++ v :: (q1 ++ suf))[i]? := congrArg (·[i]?) hpre_eq
        rw [List.getElem?_append_left hi, List.getElem?_append_left (lt_of_lt_of_le hi hlen_le)]
          at h1
        exact h1.symm
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    exact ⟨p1.drop p.length, by
      conv_lhs => rw [← List.take_append_drop p.length p1]
      rw [htake]⟩
  obtain ⟨r, rfl⟩ := hprefix
  have hv_le : walkLen (p ++ [v]) ≤ walkLen (p ++ r ++ [v]) := by
    cases hr : r with
    | nil => simp
    | cons a rt =>
      cases hp : p with
      | nil =>
        simp only [List.nil_append, walkLen_singleton]
        exact walkLen_nonneg _
      | cons b bt =>
        have hne : b :: bt ≠ [] := List.cons_ne_nil b bt
        have hgl := (List.dropLast_append_getLast hne).symm
        set x := (b :: bt).getLast hne
        have h1 : b :: bt ++ [v] = (b :: bt).dropLast ++ x :: [v] := by
          conv_lhs => rw [hgl]
          simp [List.append_assoc]
        have h2 : b :: bt ++ (a :: rt) ++ [v] = (b :: bt).dropLast ++ x :: (a :: rt ++ [v]) := by
          conv_lhs => rw [hgl]
          simp [List.append_assoc]
        rw [h1, h2, walkLen_append_cons ((b :: bt).dropLast) x [v],
          walkLen_append_cons ((b :: bt).dropLast) x (a :: rt ++ [v])]
        have htail : dist x v ≤ walkLen (x :: (a :: rt ++ [v])) := by
          have hhd : (x :: (a :: rt ++ [v])).head? = some x := rfl
          have hlast : (x :: (a :: rt ++ [v])).getLast? = some v := by
            rw [show x :: (a :: rt ++ [v]) = (x :: a :: rt) ++ [v] by rfl,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]
            simp
          exact dist_le_walkLen_of_head_getLast hhd hlast
        have hxv : walkLen [x, v] = dist x v := by simp [walkLen_cons_cons]
        linarith
  have hpre_ge : walkLen (p ++ r ++ [v]) ≤ walkLen pre := by
    rw [hpq1, show p ++ r ++ v :: q1 = (p ++ r) ++ v :: q1 by rfl,
      walkLen_append_cons (p ++ r) v q1]
    linarith [walkLen_nonneg (v :: q1)]
  exact hv_le.trans hpre_ge

theorem mvWalkFirstTime_le_walkLen {w : List V} {v : V} (hv : v ∈ w) :
    mvWalkFirstTime w v ≤ walkLen w :=
  mvWalkFirstTime_le_of_prefix (suf := []) (by simp) hv

theorem mvWalkFirstTime_append_left {w₁ w₂ : List V} {v : V} (hv : v ∈ w₁) :
    mvWalkFirstTime (w₁ ++ w₂) v ≤ mvWalkFirstTime w₁ v := by
  obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w₁ hv
  rw [mvWalkFirstTime_eq_of_first_split hpq hvp]
  exact mvWalkFirstTime_le_of_prefix (pre := p ++ [v]) (suf := q ++ w₂)
    (by rw [hpq]; simp [List.append_assoc]) (by simp)

theorem dist_head_le_mvWalkFirstTime {w : List V} {s₀ v : V}
    (hhd : w.head? = some s₀) (hv : v ∈ w) :
    dist s₀ v ≤ mvWalkFirstTime w v := by
  obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w hv
  rw [mvWalkFirstTime_eq_of_first_split hpq hvp]
  have hhd_p : (p ++ [v]).head? = some s₀ := by
    cases p with
    | nil => simp only [List.nil_append] at hpq ⊢; rw [hpq] at hhd; simpa using hhd
    | cons a pt => simp only [List.cons_append] at hpq ⊢; rw [hpq] at hhd; simpa using hhd
  have hgl_p : (p ++ [v]).getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]; simp
  exact dist_le_walkLen_of_head_getLast hhd_p hgl_p

private theorem mvWalkFirstTime_firstVisits_le [DecidableEq V] (w : List V) (v : V) :
    mvWalkFirstTime (firstVisits w) v ≤ mvWalkFirstTime w v := by
  by_cases hv : v ∈ w
  · obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w hv
    rw [mvWalkFirstTime_eq_of_first_split hpq hvp]
    obtain ⟨r, hfv_eq, hsub⟩ := firstVisits_prefix_sublist p v q hvp
    have hpre : firstVisits w = (firstVisits p ++ [v]) ++ r := by
      rw [hpq, hfv_eq]; simp [List.append_assoc]
    exact (mvWalkFirstTime_le_of_prefix hpre (by simp)).trans (walkLen_sublist_le hsub)
  · have hv_fv : v ∉ firstVisits w := fun h ↦ hv (mem_firstVisits_iff.mp h)
    unfold mvWalkFirstTime
    simp [hv, hv_fv]

/-- Visit time of destination `v` under multi-vehicle route `R`: the earliest arrival time across
all vehicles visiting `v` (`main.tex:787-791`). -/
noncomputable def mvVisitTime {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) (v : V) : ℝ := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun q ↦ v ∈ R.walks q
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := R.covers v
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  exact S.inf' hne fun q ↦ mvWalkFirstTime (R.walks q) v

theorem mvVisitTime_nonneg {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) (v : V) : 0 ≤ mvVisitTime R v := by
  classical
  unfold mvVisitTime
  rw [Finset.le_inf'_iff]
  intro q _
  exact mvWalkFirstTime_nonneg _ _

theorem mvVisitTime_le_of_mem {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) {q : Fin m} {v : V} (hv : v ∈ R.walks q) :
    mvVisitTime R v ≤ mvWalkFirstTime (R.walks q) v := by
  classical
  unfold mvVisitTime
  exact Finset.inf'_le (f := fun q ↦ mvWalkFirstTime (R.walks q) v)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

theorem exists_vehicle_mvVisitTime {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) (v : V) :
    ∃ q : Fin m, v ∈ R.walks q ∧ mvVisitTime R v = mvWalkFirstTime (R.walks q) v := by
  classical
  unfold mvVisitTime
  set S : Finset (Fin m) := Finset.univ.filter fun q ↦ v ∈ R.walks q
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := R.covers v
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  obtain ⟨q, hqS, hq_eq⟩ := Finset.exists_mem_eq_inf' hne (fun q ↦ mvWalkFirstTime (R.walks q) v)
  exact ⟨q, (Finset.mem_filter.mp hqS).2, hq_eq⟩

/-- The $L_p$ objective of a multi-vehicle route `R`: `‖WithLp.toLp p (mvVisitTime R)‖`. -/
noncomputable def mvLpCost [Fintype V] (p : ℝ≥0∞) {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) : ℝ :=
  ‖WithLp.toLp p (mvVisitTime R)‖

theorem mvLpCost_nonneg [Fintype V] (p : ℝ≥0∞) {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) : 0 ≤ mvLpCost p R := by
  unfold mvLpCost
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]; positivity
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]
      by_cases hne : Nonempty V
      · exact Real.sSup_nonneg fun r hr ↦ by obtain ⟨v, rfl⟩ := hr; exact norm_nonneg _
      · simp [not_nonempty_iff.mp hne]
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt)]; positivity

theorem mvLpCost_top_eq_ciSup [Fintype V] {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) :
    mvLpCost ⊤ R = ⨆ v : V, mvVisitTime R v := by
  unfold mvLpCost
  rw [PiLp.norm_eq_ciSup]
  exact iSup_congr fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (mvVisitTime_nonneg R v)]

theorem mvLpCost_rpow_eq_sum [Fintype V] {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    {m : ℕ} {starts : Fin m → V} (R : MultiVehicleRoute V starts) :
    (mvLpCost p R) ^ p.toReal = ∑ v : V, (mvVisitTime R v) ^ p.toReal := by
  unfold mvLpCost
  rw [PiLp.norm_eq_sum hp0]
  have hsum_nn : 0 ≤ ∑ v : V, ‖mvVisitTime R v‖ ^ p.toReal :=
    Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun v _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mvVisitTime_nonneg R v)]

theorem mvLpCost_zero_of_eq_zero [Fintype V] (p : ℝ≥0∞) {m : ℕ} {starts : Fin m → V}
    {R : MultiVehicleRoute V starts} (h0 : ∀ v : V, mvVisitTime R v = 0) :
    mvLpCost p R = 0 := by
  unfold mvLpCost
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]; simp [h0]
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]
      by_cases hne : Nonempty V
      · simp [h0]
      · simp [not_nonempty_iff.mp hne]
    · have hp_pos := ENNReal.toReal_pos hp0 hpt
      rw [PiLp.norm_eq_sum hp_pos]
      simp [h0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_ne_zero hp_pos.ne')]

/-- Optimal multi-vehicle $L_p$-TSP objective value for depots `starts : Fin m → V`. -/
noncomputable def mvOptLp [Fintype V] (p : ℝ≥0∞) {m : ℕ} (starts : Fin m → V) : ℝ :=
  sInf { c : ℝ | ∃ R : MultiVehicleRoute V starts, mvLpCost p R = c }

/-- Shortcutting every vehicle's walk in `R` via `firstVisits` produces a nodup multi-vehicle
route with no larger visit time at any vertex. -/
def MultiVehicleRoute.shortcut [DecidableEq V] {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) : MultiVehicleRoute V starts where
  walks q := firstVisits (R.walks q)
  head_eq q := by
    cases hw : R.walks q with
    | nil => have := R.head_eq q; rw [hw] at this; simp at this
    | cons a tl =>
      have := R.head_eq q; rw [hw, List.head?_cons] at this
      rw [firstVisits_cons_head]; exact this
  covers v := by
    obtain ⟨q, hq⟩ := R.covers v
    exact ⟨q, mem_firstVisits_iff.mpr hq⟩

theorem mvVisitTime_shortcut_le [DecidableEq V] {m : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts) (v : V) :
    mvVisitTime R.shortcut v ≤ mvVisitTime R v := by
  obtain ⟨q, hq, hq_eq⟩ := exists_vehicle_mvVisitTime R v
  have hq' : v ∈ R.shortcut.walks q := mem_firstVisits_iff.mpr hq
  calc mvVisitTime R.shortcut v
      ≤ mvWalkFirstTime (R.shortcut.walks q) v := mvVisitTime_le_of_mem R.shortcut hq'
    _ ≤ mvWalkFirstTime (R.walks q) v := mvWalkFirstTime_firstVisits_le (R.walks q) v
    _ = mvVisitTime R v := hq_eq.symm

theorem mvLpCost_le_of_visitTime_le [Fintype V] {p : ℝ≥0∞} {m : ℕ} {starts : Fin m → V}
    {R₁ R₂ : MultiVehicleRoute V starts} (hle : ∀ v, mvVisitTime R₁ v ≤ mvVisitTime R₂ v) :
    mvLpCost p R₁ ≤ mvLpCost p R₂ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · unfold mvLpCost
    rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    refine Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)
    have hv' : mvVisitTime R₁ v ≠ 0 := by simpa using hv
    have hne2 : mvVisitTime R₂ v ≠ 0 := fun h2 ↦
      hv' (le_antisymm ((hle v).trans_eq h2) (mvVisitTime_nonneg R₁ v))
    simpa using hne2
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [mvLpCost_top_eq_ciSup, mvLpCost_top_eq_ciSup]
      by_cases hne : Nonempty V
      · exact ciSup_mono (Set.Finite.bddAbove (Set.finite_range _)) hle
      · simp [not_nonempty_iff.mp hne]
    · have hp_pos := ENNReal.toReal_pos hp0 hpt
      unfold mvLpCost
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      refine Real.rpow_le_rpow
        (Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (one_div_nonneg.mpr hp_pos.le)
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mvVisitTime_nonneg R₁ v), abs_of_nonneg (mvVisitTime_nonneg R₂ v)]
      exact Real.rpow_le_rpow (mvVisitTime_nonneg R₁ v) (hle v) hp_pos.le

/-- For `0 < m`, `mvOptLp p starts` is attained by a nodup multi-vehicle route. -/
theorem exists_mvOptLp [Fintype V] (p : ℝ≥0∞) {m : ℕ} (hm : 0 < m) (starts : Fin m → V) :
    ∃ R : MultiVehicleRoute V starts,
      (∀ q : Fin m, (R.walks q).Nodup) ∧
      mvLpCost p R = mvOptLp p starts ∧
      ∀ R' : MultiVehicleRoute V starts, mvLpCost p R ≤ mvLpCost p R' := by
  classical
  let NodupRoute := { R : MultiVehicleRoute V starts // ∀ q, (R.walks q).Nodup }
  have hfin : Finite NodupRoute := by
    let enc : NodupRoute → (Fin m → Fin (Fintype.card V + 1) → Option V) := fun R q i ↦
      (R.1.walks q)[i.val]?
    have hinj : Function.Injective enc := by
      intro R₁ R₂ hEq
      apply Subtype.ext
      apply MultiVehicleRoute.ext
      funext q
      have hlen1 : (R₁.1.walks q).length ≤ Fintype.card V := List.Nodup.length_le_card (R₁.2 q)
      have hlen2 : (R₂.1.walks q).length ≤ Fintype.card V := List.Nodup.length_le_card (R₂.2 q)
      have hget : ∀ i : ℕ, (R₁.1.walks q)[i]? = (R₂.1.walks q)[i]? := fun i ↦ by
        by_cases hi : i < Fintype.card V + 1
        · exact congrFun (congrFun hEq q) ⟨i, hi⟩
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact List.ext_getElem? hget
    exact Finite.of_injective enc hinj
  have hne : Nonempty NodupRoute := by
    let R0 : MultiVehicleRoute V starts :=
      { walks := fun q ↦ starts q :: (Finset.univ : Finset V).toList
        head_eq := fun _ ↦ rfl
        covers := fun v ↦ ⟨⟨0, hm⟩,
          List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_univ v))⟩ }
    exact ⟨⟨R0.shortcut, fun q ↦ nodup_firstVisits _⟩⟩
  obtain ⟨Rbest, hRbest⟩ := Finite.exists_min fun R : NodupRoute ↦ mvLpCost p R.1
  have hmin : ∀ R' : MultiVehicleRoute V starts, mvLpCost p Rbest.1 ≤ mvLpCost p R' := fun R' ↦ by
    have h1 : mvLpCost p Rbest.1 ≤ mvLpCost p R'.shortcut :=
      hRbest ⟨R'.shortcut, fun q ↦ nodup_firstVisits _⟩
    exact h1.trans (mvLpCost_le_of_visitTime_le (mvVisitTime_shortcut_le R'))
  refine ⟨Rbest.1, Rbest.2, ?_, hmin⟩
  unfold mvOptLp
  exact le_antisymm (le_csInf ⟨mvLpCost p Rbest.1, Rbest.1, rfl⟩ fun c ⟨R', hR'⟩ ↦ hR' ▸ hmin R')
    (csInf_le ⟨0, fun c ⟨R', hR'⟩ ↦ hR' ▸ mvLpCost_nonneg p R'⟩ ⟨Rbest.1, rfl⟩)

theorem mvOptLp_nonneg [Fintype V] (p : ℝ≥0∞) {m : ℕ} (hm : 0 < m) (starts : Fin m → V) :
    0 ≤ mvOptLp p starts := by
  obtain ⟨R, _, hEq, _⟩ := exists_mvOptLp p hm starts
  rw [← hEq]; exact mvLpCost_nonneg p R

end MultiVehicleDefs

/-! ### Multi-Vehicle Segmented-TSP (`main.tex:791`) -/

section MultiVehicleSegmentedTSP

/-- A `k`-segment multi-vehicle segmented-TSP instance on `(V, starts)`: monotone destination
counts `counts r ≤ |V|` and monotone nonnegative deadlines `deadlines r` (`main.tex:791`). -/
@[ext]
structure MultiVehicleSegmentedTSPInstance (V : Type*) [Fintype V] {m : ℕ}
    (starts : Fin m → V) (k : ℕ) where
  /-- Required total number of distinct destinations visited (by at least one vehicle). -/
  counts : Fin k → ℕ
  /-- Deadline for each segment. -/
  deadlines : Fin k → ℝ
  /-- Target counts are non-decreasing. -/
  counts_mono : Monotone counts
  /-- Target counts do not exceed `|V|`. -/
  counts_le : ∀ i, counts i ≤ Fintype.card V
  /-- Deadlines are non-decreasing. -/
  deadlines_mono : Monotone deadlines
  /-- Deadlines are nonnegative. -/
  deadlines_nonneg : ∀ i, 0 ≤ deadlines i

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Multi-vehicle route `R` satisfies `inst` with deadline relaxation factor `α` if for every
segment `i`, at least `inst.counts i` distinct vertices are visited (by at least one vehicle) by
time `α * inst.deadlines i` (`main.tex:791`). -/
@[expose] def MVSatisfiesDeadlines {m k : ℕ} {starts : Fin m → V}
    (R : MultiVehicleRoute V starts)
    (inst : MultiVehicleSegmentedTSPInstance V starts k) (α : ℝ) : Prop :=
  ∀ i : Fin k, inst.counts i ≤
    (Finset.univ.filter fun v : V ↦ mvVisitTime R v ≤ α * inst.deadlines i).card

/-- Feasibility of a multi-vehicle segmented-TSP instance (factor `1`). -/
@[expose] def MultiVehicleSegmentedTSPInstance.IsFeasible {m k : ℕ} {starts : Fin m → V}
    (inst : MultiVehicleSegmentedTSPInstance V starts k) : Prop :=
  ∃ R : MultiVehicleRoute V starts, MVSatisfiesDeadlines R inst 1

end MultiVehicleSegmentedTSP

/-- An `α`-approximate solver for `k`-segment multi-vehicle segmented TSP (`main.tex:791`). -/
structure MultiVehicleSegmentedTSPSolver (V : Type*) [Fintype V] [PseudoMetricSpace V]
    {m : ℕ} (starts : Fin m → V) (k : ℕ) (α : ℝ) where
  /-- Underlying solver map. -/
  solve : MultiVehicleSegmentedTSPInstance V starts k → Option (MultiVehicleRoute V starts)
  /-- Returns a route on every feasible instance. -/
  complete : ∀ inst, inst.IsFeasible → (solve inst).isSome
  /-- Every returned route satisfies the `α`-relaxed deadlines. -/
  sound : ∀ inst R, solve inst = some R → MVSatisfiesDeadlines R inst α

/-! ### Synchronized Prefix Subtours & Multi-Vehicle `Lemma \ref{lem:loss}` (`main.tex:787`) -/

section MultiVehicleLoss

variable {V : Type*} [PseudoMetricSpace V]

/-- Longest prefix of `w` of length at most `T` (returning `[s₀]` if empty). -/
noncomputable def walkPrefixLe (w : List V) (s₀ : V) (T : ℝ) : List V := by
  classical
  let valid : Finset (Fin (w.length + 1)) :=
    Finset.univ.filter fun d ↦ 0 < d.val ∧ walkLen (w.take d.val) ≤ T
  exact if hne : valid.Nonempty then
    w.take (valid.max' hne).val
  else [s₀]

theorem walkPrefixLe_spec {w : List V} {s₀ : V} {T : ℝ}
    (hhd : w.head? = some s₀) (hT : 0 ≤ T) :
    let pre := walkPrefixLe w s₀ T
    pre.head? = some s₀ ∧
    walkLen pre ≤ T ∧
    (∃ suf, w = pre ++ suf) ∧
    (∀ v ∈ w, mvWalkFirstTime w v ≤ T → v ∈ pre ∧ mvWalkFirstTime pre v ≤ mvWalkFirstTime w v) := by
  classical
  have hw_ne : w ≠ [] := by intro h; rw [h] at hhd; simp at hhd
  have hw_len : 0 < w.length := List.length_pos_of_ne_nil hw_ne
  let valid : Finset (Fin (w.length + 1)) :=
    Finset.univ.filter fun d ↦ 0 < d.val ∧ walkLen (w.take d.val) ≤ T
  have h1_mem : (⟨1, by omega⟩ : Fin (w.length + 1)) ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one, ?_⟩
    cases w with
    | nil => cases hw_ne rfl
    | cons a tl => simp [hT]
  have hne : valid.Nonempty := ⟨⟨1, by omega⟩, h1_mem⟩
  set dMax := valid.max' hne
  have hdMax_mem := (Finset.mem_filter.mp (Finset.max'_mem valid hne)).2
  have hpre_eq : walkPrefixLe w s₀ T = w.take dMax.val := by
    unfold walkPrefixLe
    dsimp only
    split_ifs with hne'
    · rfl
    · exact absurd hne hne'
  rw [hpre_eq]
  refine ⟨?_, hdMax_mem.2, ⟨w.drop dMax.val, (List.take_append_drop dMax.val w).symm⟩, ?_⟩
  · have h0 : (w.take dMax.val)[0]? = w[0]? := by
      rw [List.getElem?_take_of_lt hdMax_mem.1]
    simpa [List.head?_eq_getElem?] using h0.trans (by simpa [List.head?_eq_getElem?] using hhd)
  · intro v hv hle
    obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w hv
    have hft : mvWalkFirstTime w v = walkLen (p ++ [v]) :=
      mvWalkFirstTime_eq_of_first_split hpq hvp
    have hplen : p.length + 1 ≤ w.length := by
      rw [hpq]; simp
    have htake_eq : w.take (p.length + 1) = p ++ [v] := by
      rw [hpq, List.take_append, List.take_of_length_le (by omega),
        show p.length + 1 - p.length = 1 by omega]
      simp
    have hmem_v : (⟨p.length + 1, by omega⟩ : Fin (w.length + 1)) ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, ?_⟩
      rw [htake_eq, ← hft]; exact hle
    have hle_d : p.length + 1 ≤ dMax.val := Finset.le_max' valid _ hmem_v
    have hsplit_pre : w.take dMax.val = (p ++ [v]) ++ (w.take dMax.val).drop (p.length + 1) := by
      have h1 : (w.take dMax.val).take (p.length + 1) = p ++ [v] := by
        rw [List.take_take, min_eq_left hle_d, htake_eq]
      rw [← h1, List.take_append_drop]
    have hv_in : v ∈ w.take dMax.val := hsplit_pre ▸ List.mem_append_left _ (by simp)
    refine ⟨hv_in, ?_⟩
    rw [hft]
    exact mvWalkFirstTime_le_of_prefix hsplit_pre (by simp)

/-- Closed prefix subtour for a single vehicle walk `w` starting at `s₀` within prefix budget `T`:
traverses `walkPrefixLe w s₀ T` and returns to `s₀` (length `≤ 2 * T`). -/
noncomputable def walkPrefixClosed (w : List V) (s₀ : V) (T : ℝ) : List V :=
  walkPrefixLe w s₀ T ++ [s₀]

theorem walkPrefixClosed_eq (w : List V) (s₀ : V) (T : ℝ) :
    walkPrefixClosed w s₀ T = walkPrefixLe w s₀ T ++ [s₀] := by
  unfold walkPrefixClosed; rfl

theorem walkPrefixClosed_spec {w : List V} {s₀ : V} {T : ℝ}
    (hhd : w.head? = some s₀) (hT : 0 ≤ T) :
    let cw := walkPrefixClosed w s₀ T
    cw.head? = some s₀ ∧
    cw.getLast? = some s₀ ∧
    walkLen cw ≤ 2 * T ∧
    (∃ suf, cw = walkPrefixLe w s₀ T ++ suf) := by
  have hsp := walkPrefixLe_spec hhd hT
  refine ⟨?_, ?_, ?_, ⟨[s₀], rfl⟩⟩
  · unfold walkPrefixClosed
    cases hp : walkPrefixLe w s₀ T with
    | nil => rw [hp] at hsp; simp at hsp
    | cons a tl =>
      have h1 := hsp.1; rw [hp] at h1; simpa using h1
  · unfold walkPrefixClosed
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s₀ [])]; simp
  · unfold walkPrefixClosed
    have hne : walkPrefixLe w s₀ T ≠ [] := by
      intro h; have h1 := hsp.1; rw [h] at h1; simp at h1
    set pre := walkPrefixLe w s₀ T
    set x := pre.getLast hne
    have hsplit := (List.dropLast_append_getLast hne).symm
    have hret : dist x s₀ ≤ walkLen pre := by
      rw [dist_comm]
      exact dist_le_walkLen_of_head_getLast hsp.1 (List.getLast?_eq_some_getLast hne)
    have h1 : pre ++ [s₀] = pre.dropLast ++ x :: [s₀] := by
      conv_lhs => rw [hsplit]
      simp [List.append_assoc, x]
    rw [h1, walkLen_append_cons pre.dropLast x [s₀], ← hsplit, walkLen_cons_cons,
      walkLen_singleton, add_zero]
    linarith [hsp.2.1]

/-- Sandwich lemma for a nodup walk `w` starting at `s₀`: if `mvWalkFirstTime w v > 0`, there is
`u : V` with `0 < dist s₀ u`, `dist s₀ u ≤ mvWalkFirstTime w v ≤ 2 * |V| * dist s₀ u`. -/
theorem exists_dist_sandwich_nodupWalk [Fintype V] {w : List V} {s₀ v : V}
    (hhd : w.head? = some s₀) (hnd : w.Nodup) (hv : v ∈ w) (hpos : 0 < mvWalkFirstTime w v) :
    ∃ u : V, 0 < dist s₀ u ∧
      dist s₀ u ≤ mvWalkFirstTime w v ∧
      mvWalkFirstTime w v ≤ 2 * (Fintype.card V : ℝ) * dist s₀ u := by
  classical
  obtain ⟨p, q, hpq, hvp⟩ := mv_exists_first_split w hv
  have hft : mvWalkFirstTime w v = walkLen (p ++ [v]) :=
    mvWalkFirstTime_eq_of_first_split hpq hvp
  set pv := p ++ [v]
  have hpv_nd : pv.Nodup := by
    have hsub : List.Sublist pv w := by
      rw [hpq]; exact (List.Sublist.refl p).append (List.Sublist.cons_cons v (List.nil_sublist q))
    exact hnd.sublist hsub
  have hpv_len : pv.length ≤ Fintype.card V := List.Nodup.length_le_card hpv_nd
  have hpv_ne : pv ≠ [] := by simp [pv]
  have hne_set : pv.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (by simp [pv])⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image pv.toFinset (fun x ↦ dist s₀ x) hne_set
  have hu_le_ft : dist s₀ u ≤ mvWalkFirstTime w v := by
    have hu_in : u ∈ pv := List.mem_toFinset.mp hu_mem
    have hpre : w = pv ++ q := by rw [hpq]; simp [pv, List.append_assoc]
    calc dist s₀ u ≤ mvWalkFirstTime w u :=
          dist_head_le_mvWalkFirstTime hhd (hpre ▸ List.mem_append_left q hu_in)
      _ ≤ walkLen pv := mvWalkFirstTime_le_of_prefix hpre hu_in
      _ = mvWalkFirstTime w v := hft.symm
  have hwalk_le : walkLen pv ≤ 2 * (pv.length : ℝ) * dist s₀ u := by
    have hbound : ∀ l : List V, (∀ x ∈ l, dist s₀ x ≤ dist s₀ u) →
        walkLen l ≤ 2 * (l.length : ℝ) * dist s₀ u := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hall
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [walkLen_cons_cons]
          have ih' := ih fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
          have htri : dist a b ≤ dist s₀ a + dist s₀ b := by
            rw [dist_comm s₀ a]; exact dist_triangle a s₀ b
          have ha := hall a List.mem_cons_self
          have hb := hall b (List.mem_cons_of_mem a List.mem_cons_self)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
          linarith
    exact hbound pv fun x hx ↦ hu_max x (List.mem_toFinset.mpr hx)
  have hu_pos : 0 < dist s₀ u := by
    by_contra hle; push Not at hle
    have h0 : dist s₀ u = 0 := le_antisymm hle dist_nonneg
    rw [h0, mul_zero] at hwalk_le
    linarith [hft]
  refine ⟨u, hu_pos, hu_le_ft, ?_⟩
  rw [hft]
  calc walkLen pv ≤ 2 * (pv.length : ℝ) * dist s₀ u := hwalk_le
    _ ≤ 2 * (Fintype.card V : ℝ) * dist s₀ u := by
        have h1 : (pv.length : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hpv_len
        nlinarith [hu_pos]

/-- Combined active stage set across all `m` depots `starts : Fin m → V` (`main.tex:787-791`). -/
noncomputable def mvActiveStageSet [Fintype V] {m : ℕ} (starts : Fin m → V)
    (b₀ ε : ℝ) (k : ℕ) (j : Fin k) : Finset ℤ :=
  Finset.univ.biUnion fun q : Fin m ↦ activeStageSet (starts q) b₀ ε k j

theorem mem_mvActiveStageSet [Fintype V] {m : ℕ} {starts : Fin m → V}
    {b₀ ε : ℝ} {k : ℕ} {j : Fin k} {i : ℤ} :
    i ∈ mvActiveStageSet starts b₀ ε k j ↔
      ∃ q : Fin m, i ∈ activeStageSet (starts q) b₀ ε k j := by
  unfold mvActiveStageSet; simp

theorem card_mvActiveStageSet_le [Fintype V] {m : ℕ} (starts : Fin m → V)
    (b₀ ε : ℝ) (k : ℕ) (j : Fin k) :
    (mvActiveStageSet starts b₀ ε k j).card ≤
      m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5) := by
  unfold mvActiveStageSet
  calc _ ≤ ∑ q : Fin m, (activeStageSet (starts q) b₀ ε k j).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : Fin m,
          Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5) :=
        Finset.sum_le_sum fun q _ ↦ card_activeStageSet_le (starts q) b₀ ε k j
    _ = m * Fintype.card V * (⌈Real.log (2 * (Fintype.card V : ℝ)) / Real.log 3⌉₊ + 5) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Multi-vehicle `Lemma \ref{lem:loss}` (`main.tex:787`)**: Given any multi-vehicle route `R`,
`1 ≤ p < ∞`, and `ε > 0`, synchronizing all `m` vehicles with a single uniform random shift
`j ∈ Fin (lossK p.toReal ε)` produces synchronized prefix-subtour multi-vehicle routes `R' j`
(where all `m` vehicles simultaneously return to their hubs `starts q` at each `3 λ_i`) satisfying
`(1 / k) * ∑ j, (mvLpCost p (R' j)) ^ p.toReal ≤ (1 + ε) * (mvLpCost p R) ^ p.toReal`. -/
theorem multiVehicle_lemma_loss [Fintype V] {m : ℕ} {starts : Fin m → V}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (R : MultiVehicleRoute V starts) :
    let k := lossK p.toReal ε
    ∃ R' : Fin k → MultiVehicleRoute V starts,
      (∑ j : Fin k, (mvLpCost p (R' j)) ^ p.toReal) / (k : ℝ) ≤
        (1 + ε) * (mvLpCost p R) ^ p.toReal := by
  classical
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top Fact.out
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  let k := lossK p.toReal ε
  have hc3 : 3 ≤ (1 + ε) ^ k := three_le_one_add_pow_lossK hε
  -- Work with the nodup shortcutted route `R0 := R.shortcut`.
  let R0 := R.shortcut
  have hR0_nd : ∀ q, (R0.walks q).Nodup := fun q ↦ nodup_firstVisits _
  have hR0_le : mvLpCost p R0 ≤ mvLpCost p R :=
    mvLpCost_le_of_visitTime_le (mvVisitTime_shortcut_le R)
  by_cases hpos : ∃ v : V, 0 < mvVisitTime R0 v
  · set b₀ : ℝ := 1
    have hb₀ : (0 : ℝ) < b₀ := zero_lt_one
    let stages : Fin k → List ℤ := fun j ↦ (mvActiveStageSet starts b₀ ε k j).sort (· ≤ ·)
    -- For each shift `j` and vehicle `q`, concatenate `zeroClusterWalk (starts q)` and prefix
    -- closed subtours at all active stages, plus a final cover of `R0.walks q`.
    let subtours (j : Fin k) (q : Fin m) : List (List V) :=
      zeroClusterWalk (starts q) ::
        (stages j).map fun i ↦ walkPrefixClosed (R0.walks q) (starts q)
          (stageThreshold b₀ ε k j i)
    have hall : ∀ (j : Fin k) (q : Fin m), ∀ u ∈ subtours j q,
        u.head? = some (starts q) ∧ u.getLast? = some (starts q) := by
      intro j q u hu
      rcases List.mem_cons.mp hu with rfl | hm_u
      · exact ⟨(zeroClusterWalk_spec (starts q)).1, (zeroClusterWalk_spec (starts q)).2.1⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm_u
        have hs := walkPrefixClosed_spec (R0.head_eq q) (stageThreshold_pos hb₀ hε j i).le
        exact ⟨hs.1, hs.2.1⟩
    let mkRoute (j : Fin k) : MultiVehicleRoute V starts :=
      { walks := fun q ↦ joinClosedWalks (starts q) (subtours j q) ++ (R0.walks q).tail
        head_eq := fun q ↦ by
          have hhd := joinClosedWalks_head (starts q) (subtours j q) fun u hu ↦ (hall j q u hu).1
          cases hw : joinClosedWalks (starts q) (subtours j q) with
          | nil => rw [hw] at hhd; simp at hhd
          | cons a tl => rw [hw] at hhd; simpa using hhd
        covers := fun v ↦ by
          obtain ⟨q, hq⟩ := R0.covers v
          refine ⟨q, ?_⟩
          cases hw : R0.walks q with
          | nil => rw [hw] at hq; cases hq
          | cons a tl =>
            have ha : a = starts q := by
              have := R0.head_eq q; rw [hw] at this; simpa using this
            rw [hw] at hq
            rcases List.mem_cons.mp hq with rfl | htl
            · refine List.mem_append_left _ ?_
              have hhd := joinClosedWalks_head (starts q) (subtours j q)
                fun u hu ↦ (hall j q u hu).1
              rw [ha]
              exact List.mem_of_head? hhd
            · exact List.mem_append_right _ (by simpa [hw] using htl) }
    refine ⟨mkRoute, ?_⟩
    have hcost_eq : ∀ j : Fin k,
        (mvLpCost p (mkRoute j)) ^ p.toReal = ∑ v : V, (mvVisitTime (mkRoute j) v) ^ p.toReal :=
      fun j ↦ mvLpCost_rpow_eq_sum hp0 (mkRoute j)
    have hR0_eq : (mvLpCost p R0) ^ p.toReal = ∑ v : V, (mvVisitTime R0 v) ^ p.toReal :=
      mvLpCost_rpow_eq_sum hp0 R0
    have hR_ge : (mvLpCost p R0) ^ p.toReal ≤ (mvLpCost p R) ^ p.toReal :=
      Real.rpow_le_rpow (mvLpCost_nonneg p R0) hR0_le hp0.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR_ge (by linarith))
    simp_rw [hcost_eq]
    rw [Finset.sum_comm, Finset.sum_div, hR0_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_vehicle_mvVisitTime R0 v
    rcases (mvVisitTime_nonneg R0 v).eq_or_lt with hvt0 | hvt_pos
    · have hzero_v : ∀ j : Fin k, mvVisitTime (mkRoute j) v = 0 := by
        intro j
        have hd0 : dist (starts q) v = 0 := by
          have h1 := dist_head_le_mvWalkFirstTime (R0.head_eq q) hq_mem
          linarith [dist_nonneg (x := starts q) (y := v)]
        have hv_zc : v ∈ zeroClusterWalk (starts q) :=
          (zeroClusterWalk_spec (starts q)).2.2.1 v hd0
        have hzc_all : ∀ u ∈ [zeroClusterWalk (starts q)],
            u.head? = some (starts q) ∧ u.getLast? = some (starts q) := by
          intro u hu; simp only [List.mem_singleton] at hu; subst hu
          exact ⟨(zeroClusterWalk_spec (starts q)).1, (zeroClusterWalk_spec (starts q)).2.1⟩
        obtain ⟨suf, hsuf, hlen⟩ := walkLen_joinClosedWalks_take_prefix (starts q)
          [zeroClusterWalk (starts q)]
          ((stages j).map fun i ↦
            walkPrefixClosed (R0.walks q) (starts q) (stageThreshold b₀ ε k j i))
          hzc_all (fun u hu ↦ hall j q u (List.mem_cons_of_mem _ hu))
        have hv_pre : v ∈ joinClosedWalks (starts q) [zeroClusterWalk (starts q)] :=
          mem_joinClosedWalks_of_mem (starts q) [zeroClusterWalk (starts q)] hzc_all
            List.mem_cons_self hv_zc
        have hsplit_q : (mkRoute j).walks q =
            joinClosedWalks (starts q) [zeroClusterWalk (starts q)] ++
              (suf ++ (R0.walks q).tail) := by
          change joinClosedWalks (starts q)
            ([zeroClusterWalk (starts q)] ++
              (stages j).map fun i ↦
                walkPrefixClosed (R0.walks q) (starts q) (stageThreshold b₀ ε k j i)) ++
            (R0.walks q).tail = _
          rw [hsuf, List.append_assoc]
        have hle1 : mvVisitTime (mkRoute j) v ≤ mvWalkFirstTime ((mkRoute j).walks q) v :=
          mvVisitTime_le_of_mem (mkRoute j) (hsplit_q ▸ List.mem_append_left _ hv_pre)
        have hle2 : mvWalkFirstTime ((mkRoute j).walks q) v ≤
            walkLen (joinClosedWalks (starts q) [zeroClusterWalk (starts q)]) :=
          mvWalkFirstTime_le_of_prefix hsplit_q hv_pre
        rw [hlen] at hle2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          (zeroClusterWalk_spec (starts q)).2.2.2] at hle2
        exact le_antisymm (hle1.trans hle2) (mvVisitTime_nonneg _ _)
      simp [hzero_v, ← hvt0, Real.zero_rpow hp0.ne']
    · -- `mvVisitTime R0 v > 0`: sandwich via vehicle `q`, pick active stage `iOf j`.
      have hft_pos : 0 < mvWalkFirstTime (R0.walks q) v := hq_eq ▸ hvt_pos
      obtain ⟨u, hu_pos, hlo, hhi⟩ := exists_dist_sandwich_nodupWalk (R0.head_eq q) (hR0_nd q)
        hq_mem hft_pos
      rw [← hq_eq] at hlo hhi
      have hex_i : ∀ j : Fin k, ∃ i ∈ mvActiveStageSet starts b₀ ε k j,
          stageThreshold b₀ ε k j (i - 1) < mvVisitTime R0 v ∧
          mvVisitTime R0 v ≤ stageThreshold b₀ ε k j i := by
        intro j
        obtain ⟨i, hi_mem, hi_gt, hi_le⟩ :=
          exists_stage_mem_activeStageSet (s := starts q) hb₀ hε hc3 j hu_pos hlo hhi
        exact ⟨i, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hi_mem⟩, hi_gt, hi_le⟩
      let iOf : Fin k → ℤ := fun j ↦ (hex_i j).choose
      have hi_mem : ∀ j, iOf j ∈ mvActiveStageSet starts b₀ ε k j := fun j ↦ (hex_i j).choose_spec.1
      have hi_gt : ∀ j, stageThreshold b₀ ε k j (iOf j - 1) < mvVisitTime R0 v :=
        fun j ↦ (hex_i j).choose_spec.2.1
      have hi_le : ∀ j, mvVisitTime R0 v ≤ stageThreshold b₀ ε k j (iOf j) :=
        fun j ↦ (hex_i j).choose_spec.2.2
      have hvt_bound : ∀ j : Fin k,
          mvVisitTime (mkRoute j) v ≤
            mvVisitTime R0 v + 3 * stageThreshold b₀ ε k j (iOf j - 1) := by
        intro j
        have hmem_st : iOf j ∈ stages j := (Finset.mem_sort (· ≤ ·)).mpr (hi_mem j)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_st
        have hst_lt : (stages j).Pairwise (· < ·) :=
          ((Finset.pairwise_sort (mvActiveStageSet starts b₀ ε k j) (· ≤ ·)).and
            (Finset.sort_nodup (mvActiveStageSet starts b₀ ε k j) (· ≤ ·))).imp fun h ↦
              lt_of_le_of_ne h.1 h.2
        set wI := walkPrefixClosed (R0.walks q) (starts q) (stageThreshold b₀ ε k j (iOf j))
        set mapped := (stages j).map fun i ↦
          walkPrefixClosed (R0.walks q) (starts q) (stageThreshold b₀ ε k j i)
        set wsPref := zeroClusterWalk (starts q) :: mapped.take idx
        set wsSuf := mapped.drop (idx + 1)
        have hsub_split : subtours j q = (wsPref ++ [wI]) ++ wsSuf := by
          have hmlen : mapped.length = (stages j).length := List.length_map _
          have hmget : mapped[idx]'(by omega) = wI := by simp [mapped, wI, hidx_eq]
          have h1 := List.take_append_drop idx mapped
          have h2 : mapped.drop idx = mapped[idx]'(by omega) :: mapped.drop (idx + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [h2, hmget] at h1
          simp only [subtours, wsPref, wsSuf, List.cons_append, List.append_assoc]
          congr 1; exact h1.symm
        have hpref_all : ∀ u ∈ wsPref, u.head? = some (starts q) ∧ u.getLast? = some (starts q) :=
          fun u hu ↦ hall j q u (hsub_split ▸ List.mem_append_left _ (List.mem_append_left _ hu))
        have hwI_all : wI.head? = some (starts q) ∧ wI.getLast? = some (starts q) :=
          hall j q wI (hsub_split ▸
            List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
        have hsuf_all : ∀ u ∈ wsSuf, u.head? = some (starts q) ∧ u.getLast? = some (starts q) :=
          fun u hu ↦ hall j q u (hsub_split ▸ List.mem_append_right _ hu)
        -- Prefix subtours sum to `≤ 3 * λ(j, iOf j - 1)`.
        have hpref_sum_le : (wsPref.map walkLen).sum ≤
            3 * stageThreshold b₀ ε k j (iOf j - 1) := by
          rw [List.map_cons, List.sum_cons, (zeroClusterWalk_spec (starts q)).2.2.2, zero_add]
          have htake_eq : mapped.take idx = ((stages j).take idx).map fun i ↦
              walkPrefixClosed (R0.walks q) (starts q) (stageThreshold b₀ ε k j i) := by
            simp [mapped, List.map_take]
          rw [htake_eq, List.map_map]
          have hlt_take : ∀ z ∈ (stages j).take idx, z ≤ iOf j - 1 := by
            intro z hz
            obtain ⟨t, ht_lt, ht_eq⟩ := List.getElem_of_mem hz
            rw [List.length_take, min_eq_left hidx_lt.le] at ht_lt
            rw [List.getElem_take] at ht_eq
            have hlt_m := List.pairwise_iff_getElem.mp hst_lt t idx (by omega) hidx_lt ht_lt
            rw [ht_eq, hidx_eq] at hlt_m; omega
          set L := ((stages j).take idx).length
          have hlist_sum : (((stages j).take idx).map fun i ↦
              walkLen (walkPrefixClosed (R0.walks q) (starts q)
                (stageThreshold b₀ ε k j i))).sum ≤
              ∑ t : Fin L, 2 * stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)) := by
            have h1 : (((stages j).take idx).map fun i ↦
                walkLen (walkPrefixClosed (R0.walks q) (starts q)
                  (stageThreshold b₀ ε k j i))).sum =
                ∑ t : Fin L, walkLen (walkPrefixClosed (R0.walks q) (starts q)
                  (stageThreshold b₀ ε k j (((stages j).take idx)[t.val]'t.isLt))) := by
              rw [← List.sum_ofFn]; congr 1
              refine List.ext_getElem (by simp [L]) fun _ _ _ ↦ by simp
            rw [h1]
            let rev : Equiv.Perm (Fin L) := Fin.revPerm
            rw [← Equiv.sum_comp rev (fun t : Fin L ↦
              2 * stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)))]
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hsp_t := walkPrefixClosed_spec (R0.head_eq q)
              (stageThreshold_pos hb₀ hε j (((stages j).take idx)[t.val]'t.isLt)).le
            refine hsp_t.2.2.1.trans (mul_le_mul_of_nonneg_left (stageThreshold_mono hb₀ hε j ?_)
              (by norm_num))
            have hgap : ∀ (r' : ℕ) (hr' : t.val + r' < L),
                ((stages j).take idx)[t.val]'t.isLt + (r' : ℤ) ≤
                  ((stages j).take idx)[t.val + r']'hr' := by
              intro r'
              induction r' with
              | zero => intro _; simp
              | succ r' ih =>
                intro hr'
                have hprev := ih (by omega)
                have hstep_lt : ((stages j).take idx)[t.val + r']'(by omega) <
                    ((stages j).take idx)[t.val + (r' + 1)]'hr' :=
                  List.pairwise_iff_getElem.mp (hst_lt.sublist (List.take_sublist _ _))
                    (t.val + r') (t.val + (r' + 1)) (by omega) hr' (by omega)
                omega
            have hL_pos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
            have hlast_le := hlt_take (((stages j).take idx)[L - 1]'(by omega))
              (List.getElem_mem (by omega))
            have hg := hgap (L - 1 - t.val) (by omega)
            have hidx_sum : t.val + (L - 1 - t.val) = L - 1 := by omega
            simp only [hidx_sum] at hg
            have hrev_val : (rev t).val = L - 1 - t.val := by
              rw [show rev t = t.rev from rfl, Fin.val_rev]; omega
            rw [hrev_val]; omega
          refine hlist_sum.trans ?_
          set c := (1 + ε) ^ k
          have hgeom_eq : ∀ t : Fin L,
              stageThreshold b₀ ε k j (iOf j - 1 - (t.val : ℤ)) =
                stageThreshold b₀ ε k j (iOf j - 1) * (c⁻¹ ^ t.val) := by
            intro t
            rw [stageThreshold_eq, stageThreshold_eq]
            dsimp only [c]
            have hexp : (k : ℤ) * (iOf j - 1 - (t.val : ℤ)) - (j.val : ℤ) =
                ((k : ℤ) * (iOf j - 1) - (j.val : ℤ)) + -((k : ℤ) * (t.val : ℤ)) := by ring
            rw [hexp, zpow_add₀ (by linarith : (1 + ε) ≠ 0), zpow_neg, zpow_mul, zpow_natCast,
              zpow_natCast, inv_pow]; ring
          simp_rw [hgeom_eq, ← mul_assoc, ← Finset.mul_sum]
          have hgs : ∑ t : Fin L, c⁻¹ ^ t.val ≤ 3 / 2 := by
            rw [Fin.sum_univ_eq_sum_range]
            have hne : c⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
            rw [geom_sum_eq hne]
            have hden : 1 - c⁻¹ ≥ 2 / 3 := by
              have : c⁻¹ ≤ 1 / 3 := by
                rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hc3
              linarith
            have hpow_nn : 0 ≤ c⁻¹ ^ L := by positivity
            rw [show (c⁻¹ ^ L - 1) / (c⁻¹ - 1) = (1 - c⁻¹ ^ L) / (1 - c⁻¹) by
              rw [← neg_div_neg_eq]; ring_nf]
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have hlam_nn := (stageThreshold_pos hb₀ hε j (iOf j - 1)).le
          have hmul := mul_le_mul_of_nonneg_left hgs
            (show 0 ≤ 2 * stageThreshold b₀ ε k j (iOf j - 1) by linarith)
          linarith
        -- Vehicle `q` visits `v` inside `wI` at offset `≤ mvVisitTime R0 v`.
        have hpreI := walkPrefixLe_spec (R0.head_eq q) (stageThreshold_pos hb₀ hε j (iOf j)).le
        obtain ⟨hv_preI, hft_preI⟩ := hpreI.2.2.2 v hq_mem (hq_eq ▸ hi_le j)
        set preI := walkPrefixLe (R0.walks q) (starts q) (stageThreshold b₀ ε k j (iOf j))
        obtain ⟨pv0, qv0, hpvq0, hvp0⟩ := mv_exists_first_split preI hv_preI
        have hwI_split : wI = (pv0 ++ [v]) ++ (qv0 ++ [starts q]) := by
          dsimp only [wI]
          rw [walkPrefixClosed_eq]
          change preI ++ [starts q] = _
          rw [hpvq0]; simp [List.append_assoc]
        have hpv0_hd : (pv0 ++ [v]).head? = some (starts q) := by
          have hhd_preI : preI.head? = some (starts q) := hpreI.1
          cases pv0 with
          | nil =>
            simp only [List.nil_append] at hpvq0 ⊢; rw [hpvq0] at hhd_preI; simpa using hhd_preI
          | cons a pt =>
            simp only [List.cons_append] at hpvq0 ⊢; rw [hpvq0] at hhd_preI; simpa using hhd_preI
        obtain ⟨sufOuter, houter_eq, _⟩ := walkLen_joinClosedWalks_take_prefix (starts q)
          (wsPref ++ [wI]) wsSuf
          (fun u hu ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hpref_all u h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hwI_all)
          hsuf_all
        obtain ⟨tailI, hinner_eq, hlen_inner⟩ := exists_prefix_joinClosedWalks_append wsPref wI
          (pv0 ++ [v]) (qv0 ++ [starts q]) hpref_all hwI_all hpv0_hd hwI_split
        have hfull_split : (mkRoute j).walks q =
            ((joinClosedWalks (starts q) wsPref).dropLast ++ (pv0 ++ [v])) ++
              ((tailI ++ sufOuter) ++ (R0.walks q).tail) := by
          dsimp only [mkRoute]
          rw [hsub_split, houter_eq, hinner_eq]
          simp only [List.append_assoc]
        have hv_in_pre : v ∈ (joinClosedWalks (starts q) wsPref).dropLast ++ (pv0 ++ [v]) :=
          List.mem_append_right _ (by simp)
        have hle1 : mvVisitTime (mkRoute j) v ≤ mvWalkFirstTime ((mkRoute j).walks q) v :=
          mvVisitTime_le_of_mem (mkRoute j) (hfull_split ▸ List.mem_append_left _ hv_in_pre)
        have hle2 : mvWalkFirstTime ((mkRoute j).walks q) v ≤
            walkLen ((joinClosedWalks (starts q) wsPref).dropLast ++ (pv0 ++ [v])) :=
          mvWalkFirstTime_le_of_prefix hfull_split hv_in_pre
        have hft_eq0 : walkLen (pv0 ++ [v]) = mvWalkFirstTime preI v :=
          (mvWalkFirstTime_eq_of_first_split hpvq0 hvp0).symm
        rw [hlen_inner, hft_eq0] at hle2
        linarith [hpref_sum_le, hft_preI, hq_eq]
      have hsum_le : ∑ j : Fin k, (mvVisitTime (mkRoute j) v) ^ p.toReal ≤
          ∑ j : Fin k, (mvVisitTime R0 v + 3 * stageThreshold b₀ ε k j (iOf j - 1)) ^ p.toReal :=
        Finset.sum_le_sum fun j _ ↦
          Real.rpow_le_rpow (mvVisitTime_nonneg _ _) (hvt_bound j) hp0.le
      exact (div_le_div_of_nonneg_right hsum_le (by positivity)).trans
        (randomShift_perValue_bound hb₀ hε hp1 hvt_pos iOf hi_gt)
  · -- Degenerate case: all visit times are `0`, so `R' := fun _ ↦ R0` trivially works.
    refine ⟨fun _ ↦ R0, ?_⟩
    have hzero : ∀ v : V, mvVisitTime R0 v = 0 := fun v ↦ by
      by_contra hne
      exact hpos ⟨v, lt_of_le_of_ne (mvVisitTime_nonneg R0 v) (Ne.symm hne)⟩
    have hcost0 : mvLpCost p R0 = 0 := by
      have hr : (mvLpCost p R0) ^ p.toReal = 0 := by
        rw [mvLpCost_rpow_eq_sum hp0]
        exact Finset.sum_eq_zero fun v _ ↦ by rw [hzero v, Real.zero_rpow hp0.ne']
      exact (Real.rpow_eq_zero (mvLpCost_nonneg p R0) hp0.ne').mp hr
    have hR_nn : 0 ≤ (mvLpCost p R) ^ p.toReal := Real.rpow_nonneg (mvLpCost_nonneg p R) _
    simp only [hcost0, Real.zero_rpow hp0.ne', Finset.sum_const_zero, zero_div]
    positivity

end MultiVehicleLoss

end Papers.arxiv_2107_10454

end
