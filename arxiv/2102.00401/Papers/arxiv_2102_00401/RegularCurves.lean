module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie,
   "Sensitive group actions on regular curves of almost $\leq n$ order", arXiv:2102.00401v1,
   https://arxiv.org/abs/2102.00401v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.RegularCurve
public import Papers.arxiv_2102_00401.Preliminaries

import PaperLib.Topology.Hyperspace.ConnectedLimits

/-!
# Topology of Regular Curves: Large Connected Open Subsets and Subsequence Extraction

This module formalizes Section 3 of Wang, Shi, Xu, and Xie (`arXiv:2102.00401v1`):
1. **Lemma 3.1 (`exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge`)**: In a regular curve
   `X` (compact connected metric space with `TopologicalSpace.IsRegularCurve X`), if `U ⊆ X` is a
   connected open set whose boundary `frontier U` has positive finite cardinality `n` and
   `Metric.diam U > ε > 0`, then there exists a nonempty connected open subset `V ⊆ U` separated
   from `frontier U` by distance at least `ε / (4 * n)` and having `Metric.diam V ≥ ε / (4 * n)`.
2. **Proposition 3.2 (`exists_isOpen_frequently_subset_of_regularCurve`)**: In a regular curve `X`,
   if `(U_i)` is a sequence of connected open subsets with `|frontier U_i| = n` (`n > 0`) and
   `Metric.diam U_i > ε > 0` for all `i`, then there exists a nonempty open subset `W ⊆ X`
   contained in `U_i` for infinitely many `i`.

## Main declarations

- `Papers.«arxiv-2102.00401».exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge`.
- `Papers.«arxiv-2102.00401».exists_isOpen_frequently_subset_of_regularCurve`.

## Source correspondence

- `sensitive-nilpotent-group.tex` (`arXiv:2102.00401v1`):
  - Section 3, Lemma 3.1 (`\label{large subcontinua}`, `L309-330`):
    `exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge`.
  - Section 3, Proposition 3.2 (`\label{convergence continua}`, `L338-349`):
    `exists_isOpen_frequently_subset_of_regularCurve`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00401

open Filter Set Topology TopologicalSpace

section RegularCurveLemmas

private def IsAdjChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R a b ∧ IsAdjChain R (b :: t)

private lemma isAdjChain_append {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, IsAdjChain R l₁ → IsAdjChain R l₂ →
      (∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) → IsAdjChain R (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | [_], [], h₁, _, _ => h₁
  | [_], _ :: _, _, h₂, hlink => ⟨hlink _ rfl _ rfl, h₂⟩
  | _ :: _ :: _, _, ⟨hab, hbs⟩, h₂, hlink =>
      ⟨hab, isAdjChain_append hbs h₂ hlink⟩

private lemma isAdjChain_of_append {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, IsAdjChain R (l₁ ++ l₂) → IsAdjChain R l₁ ∧ IsAdjChain R l₂
  | [], _, h => ⟨trivial, h⟩
  | [_], [], _ => ⟨trivial, trivial⟩
  | [_], _ :: _, ⟨_, h₂⟩ => ⟨trivial, h₂⟩
  | _ :: _ :: _, _, ⟨hab, hbs⟩ =>
      let ⟨h₁, h₂⟩ := isAdjChain_of_append hbs
      ⟨⟨hab, h₁⟩, h₂⟩

private lemma isAdjChain_last_rel {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {u : α}, IsAdjChain R (l ++ [u]) → ∀ x ∈ l.getLast?, R x u
  | [], _, _, _, hx => by simp at hx
  | [_], _, ⟨hau, _⟩, _, hx => by
      rw [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ hau
  | _ :: b :: s, u, ⟨_, hbs⟩, x, hx =>
      isAdjChain_last_rel (l := b :: s) hbs x hx

private def IsBallChain {X : Type*} [PseudoMetricSpace X] {F : Set X} (r : ℝ)
    (e₀ e₁ : F) (l : List F) : Prop :=
  l.head? = some e₀ ∧ l.getLast? = some e₁ ∧
    IsAdjChain (fun u v : F ↦ (Metric.ball (u : X) r ∩ Metric.ball (v : X) r).Nonempty) l

private lemma isBallChain_singleton {X : Type*} [PseudoMetricSpace X] {F : Set X} (r : ℝ)
    (e : F) : IsBallChain r e e [e] :=
  ⟨rfl, rfl, trivial⟩

private lemma isBallChain_append_singleton {X : Type*} [PseudoMetricSpace X] {F : Set X}
    {r : ℝ} {e₀ e₁ e₂ : F} {l : List F} (hl : IsBallChain r e₀ e₁ l)
    (hinter : (Metric.ball (e₁ : X) r ∩ Metric.ball (e₂ : X) r).Nonempty) :
    IsBallChain r e₀ e₂ (l ++ [e₂]) := by
  rcases hl with ⟨hhead, hlast, hchain⟩
  have hne : l ≠ [] := fun hemp ↦ by simp [hemp] at hhead
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
  · simp
  · refine isAdjChain_append hchain trivial fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hx hlast hy
    exact hinter

private lemma exists_nodup_isBallChain {X : Type*} [PseudoMetricSpace X] {F : Set X}
    {r : ℝ} {e₀ e₁ : F} (h : ∃ l : List F, IsBallChain r e₀ e₁ l) :
    ∃ l : List F, l.Nodup ∧ IsBallChain r e₀ e₁ l := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ l : List F, l.length = m ∧ IsBallChain r e₀ e₁ l
  have hex : ∃ m, P m := let ⟨l, hl⟩ := h; ⟨l.length, l, rfl, hl⟩
  obtain ⟨l, hlen, hhead, hlast, hchain⟩ := Nat.find_spec hex
  refine ⟨l, ?_, hhead, hlast, hchain⟩
  by_contra hnot_nodup
  rw [List.nodup_iff_sublist] at hnot_nodup
  push Not at hnot_nodup
  obtain ⟨u, hsub⟩ := hnot_nodup
  obtain ⟨l₁, l₂₃, h_eq, hu₁, hu₂₃⟩ := List.cons_sublist_iff.mp hsub
  obtain ⟨l₀, l₁', rfl⟩ := List.append_of_mem hu₁
  obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem (List.singleton_sublist.mp hu₂₃)
  subst h_eq
  let l' : List F := l₀ ++ u :: l₃
  have hlen' : l'.length < ((l₀ ++ u :: l₁') ++ (l₂ ++ u :: l₃)).length := by
    simp [l', List.length_append]
    omega
  have hhead' : l'.head? = some e₀ := by
    cases l₀ with
    | nil => simpa [l'] using hhead
    | cons a t => simpa [l'] using hhead
  have hlast' : l'.getLast? = some e₁ := by
    have h1 : ((l₀ ++ u :: l₁') ++ (l₂ ++ u :: l₃)).getLast? =
        (((l₀ ++ u :: l₁') ++ l₂) ++ u :: l₃).getLast? := by
      simp [List.append_assoc]
    rw [h1] at hlast
    have hne : (u :: l₃) ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast?_append_of_ne_nil _ hne] at hlast
    simpa [l'] using (List.getLast?_append_of_ne_nil l₀ hne).trans hlast
  have hchain' : IsAdjChain
      (fun a b : F ↦ (Metric.ball (a : X) r ∩ Metric.ball (b : X) r).Nonempty) l' := by
    have h1 : (l₀ ++ u :: l₁') ++ (l₂ ++ u :: l₃) =
        (l₀ ++ [u]) ++ (l₁' ++ l₂ ++ (u :: l₃)) := by
      simp [List.append_assoc]
    rw [h1] at hchain
    rcases isAdjChain_of_append hchain with ⟨hc_left, hc_rest⟩
    rcases isAdjChain_of_append hc_rest with ⟨_, hc_right⟩
    refine isAdjChain_append (isAdjChain_of_append hc_left).1 hc_right fun x hx y hy ↦ ?_
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact isAdjChain_last_rel hc_left x hx
  exact Nat.find_min hex (hlen ▸ hlen') ⟨l', rfl, hhead', hlast', hchain'⟩

private lemma dist_le_of_isBallChain {X : Type*} [PseudoMetricSpace X] {F : Set X}
    {r : ℝ} {e₀ e₁ : F} {l : List F} (hl : IsBallChain r e₀ e₁ l) :
    dist (e₀ : X) (e₁ : X) ≤ ((l.length - 1 : ℕ) : ℝ) * (2 * r) := by
  rcases hl with ⟨hhead, hlast, hchain⟩
  induction l generalizing e₀ with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons b s =>
      rcases hchain with ⟨⟨z, hza, hzb⟩, hchain_bs⟩
      have hlast_bs : (b :: s).getLast? = some e₁ := by simpa using hlast
      have hih := ih rfl hlast_bs hchain_bs
      have hstep : dist (a : X) (b : X) ≤ 2 * r := by
        have h1 : dist (a : X) z < r := by
          rw [dist_comm]; exact Metric.mem_ball.mp hza
        have h2 : dist z (b : X) < r := Metric.mem_ball.mp hzb
        linarith [dist_triangle (a : X) z (b : X)]
      have hlen : ((a :: b :: s).length - 1 : ℕ) = ((b :: s).length - 1) + 1 := by simp
      rw [hlen, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [dist_triangle (a : X) (b : X) (e₁ : X)]

private lemma exists_mem_dist_frontier_ge {X : Type*} [MetricSpace X]
    {U : Set X} (hU_conn : IsConnected U) {n : ℕ} (hn_pos : 0 < n)
    (hU_card : (frontier U).encard = n) {ε : ℝ} (hε : 0 < ε) (hU_diam : ε < Metric.diam U) :
    ∃ x ∈ U, ∀ e ∈ frontier U, ε / (2 * (n : ℝ)) ≤ dist x e := by
  by_contra h_all_lt
  push Not at h_all_lt
  have hfr_fin : (frontier U).Finite := Set.finite_of_encard_eq_coe hU_card
  have _ : Fintype (frontier U) := hfr_fin.fintype
  have hcard_eq : Fintype.card (frontier U) = n := by
    apply ENat.natCast_inj.mp
    rw [← hU_card, hfr_fin.encard_eq_coe_toFinset_card]
    simp [Set.toFinset_card]
  let r : ℝ := ε / (2 * (n : ℝ))
  have hr : 0 < r := div_pos hε (by positivity)
  have hdist_le : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ ε := by
    intro a haU b hbU
    obtain ⟨e₀, he₀_fr, ha_lt⟩ := h_all_lt a haU
    let f₀ : frontier U := ⟨e₀, he₀_fr⟩
    let Reach : Set (frontier U) := {f | ∃ l : List (frontier U), IsBallChain r f₀ f l}
    let O₁ : Set X := ⋃ f ∈ Reach, Metric.ball (f : X) r
    let O₂ : Set X := ⋃ f ∈ Reachᶜ, Metric.ball (f : X) r
    have hO₁ : IsOpen O₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hO₂ : IsOpen O₂ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hcov : U ⊆ O₁ ∪ O₂ := by
      intro x hxU
      obtain ⟨e, he_fr, hx_lt⟩ := h_all_lt x hxU
      let f : frontier U := ⟨e, he_fr⟩
      have hx_ball : x ∈ Metric.ball (f : X) r := Metric.mem_ball.mpr hx_lt
      by_cases hf : f ∈ Reach
      · exact Or.inl (mem_biUnion hf hx_ball)
      · exact Or.inr (mem_biUnion hf hx_ball)
    have hdisj : Disjoint O₁ O₂ := by
      refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      simp only [O₁, O₂, mem_iUnion, exists_prop] at hz₁ hz₂
      obtain ⟨f₁, ⟨l₁, hl₁⟩, hzf₁⟩ := hz₁
      obtain ⟨f₂, hf₂_not, hzf₂⟩ := hz₂
      exact hf₂_not ⟨l₁ ++ [f₂], isBallChain_append_singleton hl₁ ⟨z, hzf₁, hzf₂⟩⟩
    have ha_O₁ : a ∈ O₁ :=
      mem_biUnion ⟨[f₀], isBallChain_singleton r f₀⟩ (Metric.mem_ball.mpr ha_lt)
    have hU_sub_O₁ : U ⊆ O₁ :=
      hU_conn.isPreconnected.subset_left_of_subset_union hO₁ hO₂ hdisj hcov ⟨a, haU, ha_O₁⟩
    have hb_O₁ : b ∈ O₁ := hU_sub_O₁ hbU
    simp only [O₁, mem_iUnion, exists_prop] at hb_O₁
    obtain ⟨f₁, hreach₁, hbf₁⟩ := hb_O₁
    obtain ⟨l, hnodup, hl⟩ := exists_nodup_isBallChain hreach₁
    have hlen_le : l.length ≤ n := hcard_eq ▸ hnodup.length_le_card
    have hchain_dist := dist_le_of_isBallChain hl
    have hlen_sub : ((l.length - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : l.length - 1 ≤ n - 1 := Nat.sub_le_sub_right hlen_le 1
      have h2 : ((l.length - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_sub hn_pos] at h2
      simpa using h2
    have hchain_bound : dist (f₀ : X) (f₁ : X) ≤ ((n : ℝ) - 1) * (2 * r) :=
      hchain_dist.trans (mul_le_mul_of_nonneg_right hlen_sub (by positivity))
    have hb_lt : dist (f₁ : X) b < r := by
      rw [dist_comm]; exact Metric.mem_ball.mp hbf₁
    have htri : dist a b ≤ dist a (f₀ : X) + dist (f₀ : X) (f₁ : X) + dist (f₁ : X) b := by
      linarith [dist_triangle a (f₀ : X) (f₁ : X), dist_triangle a (f₁ : X) b]
    have hsum_eq : r + ((n : ℝ) - 1) * (2 * r) + r = ε := by
      dsimp only [r]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
      field_simp [hn_ne]
      ring
    linarith
  have hdiam_le : Metric.diam U ≤ ε :=
    Metric.diam_le_of_forall_dist_le hε.le hdist_le
  linarith

/-- **Lemma 3.1**: Let `X` be a regular curve and `U` be a connected open subset of `X` with
`|frontier U| = n` for some positive integer `n`. If `Metric.diam U > ε` for some `ε > 0`, then
there is a nonempty connected open subset `V ⊆ U` such that `dist(V, frontier U) ≥ ε / (4 * n)` and
`Metric.diam V ≥ ε / (4 * n)`. -/
theorem exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (hreg : TopologicalSpace.IsRegularCurve X)
    {U : Set X} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {n : ℕ} (hn_pos : 0 < n) (hU_card : (frontier U).encard = n)
    {ε : ℝ} (hε : 0 < ε) (hU_diam : ε < Metric.diam U) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ IsConnected V ∧ V ⊆ U ∧
      (∀ x ∈ V, ∀ e ∈ frontier U, ε / (4 * (n : ℝ)) ≤ dist x e) ∧
      ε / (4 * (n : ℝ)) ≤ Metric.diam V := by
  have _ : LocallyConnectedSpace X := hreg.locallyConnectedSpace
  obtain ⟨x, hxU, hx_far⟩ := exists_mem_dist_frontier_ge hU_conn hn_pos hU_card hε hU_diam
  let ρ : ℝ := ε / (4 * (n : ℝ))
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have h2ρ : 2 * ρ = ε / (2 * (n : ℝ)) := by
    dsimp only [ρ]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    field_simp [hn_ne]
    ring
  have hball_far : ∀ y ∈ Metric.closedBall x ρ, ∀ e ∈ frontier U, ρ ≤ dist y e := by
    intro y hy e he
    have hxy : dist x y ≤ ρ := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hy
    have hxe : 2 * ρ ≤ dist x e := h2ρ ▸ hx_far e he
    linarith [dist_triangle x y e]
  let W : Set X := U ∩ Metric.ball x ρ
  have hW_open : IsOpen W := hU_open.inter Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxU, Metric.mem_ball_self hρ⟩
  have hW_ne_univ : W ≠ Set.univ := by
    intro hW_univ
    have hU_diam_le : Metric.diam U ≤ 2 * ρ := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a _ b _ ↦ ?_
      have ha : a ∈ Metric.ball x ρ := (hW_univ ▸ mem_univ a : a ∈ W).2
      have hb : b ∈ Metric.ball x ρ := (hW_univ ▸ mem_univ b : b ∈ W).2
      rw [Metric.mem_ball] at ha hb
      rw [dist_comm] at hb
      linarith [dist_triangle a x b]
    have h2ρ_le_ε : 2 * ρ ≤ ε := by
      rw [h2ρ]
      refine div_le_self hε.le ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      linarith
    linarith
  let V : Set X := connectedComponentIn W x
  have hV_open : IsOpen V := hW_open.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxW
  have hV_sub_W : V ⊆ W := connectedComponentIn_subset W x
  have hV_ne_univ : V ≠ Set.univ := fun hV_univ ↦
    hW_ne_univ (eq_univ_of_univ_subset (hV_univ ▸ hV_sub_W))
  refine ⟨V, hV_open, ⟨x, hxV⟩, isConnected_connectedComponentIn_iff.mpr hxW,
    hV_sub_W.trans Set.inter_subset_left, ?_, ?_⟩
  · intro y hyV e he
    have hy_ball : y ∈ Metric.closedBall x ρ :=
      Metric.ball_subset_closedBall ((hV_sub_W hyV).2)
    exact hball_far y hy_ball e he
  · obtain ⟨z, _, hz_frV⟩ := boundaryBumping hV_open hV_ne_univ (subset_closure hxV)
    rw [hV_open.frontier_eq] at hz_frV
    have hz_not_W : z ∉ W := by
      intro hzW
      have hcomp_open : IsOpen (connectedComponentIn W z) := hW_open.connectedComponentIn
      obtain ⟨y, hy_comp, hyV⟩ :=
        mem_closure_iff.mp hz_frV.1 (connectedComponentIn W z) hcomp_open
          (mem_connectedComponentIn hzW)
      have hcomp_eq : connectedComponentIn W z = V :=
        (connectedComponentIn_eq hy_comp).trans (connectedComponentIn_eq hyV).symm
      exact hz_frV.2 (hcomp_eq ▸ mem_connectedComponentIn hzW)
    have hz_clW : z ∈ closure W := closure_mono hV_sub_W hz_frV.1
    have hz_clU : z ∈ closure U := closure_mono Set.inter_subset_left hz_clW
    have hz_cball : z ∈ Metric.closedBall x ρ :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr
        (Set.inter_subset_right.trans Metric.ball_subset_closedBall) hz_clW
    have hzU : z ∈ U := by
      by_contra hz_notU
      have hz_frU : z ∈ frontier U := by
        rw [hU_open.frontier_eq]
        exact ⟨hz_clU, hz_notU⟩
      have hρ_le : ρ ≤ dist z z := hball_far z hz_cball z hz_frU
      rw [dist_self] at hρ_le
      linarith
    have hz_not_ball : z ∉ Metric.ball x ρ := fun hz_ball ↦ hz_not_W ⟨hzU, hz_ball⟩
    have hxz_ge : ρ ≤ dist x z := by
      rw [Metric.mem_ball, dist_comm, not_lt] at hz_not_ball
      exact hz_not_ball
    rw [← Metric.diam_closure]
    exact hxz_ge.trans (Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
      (subset_closure hxV) hz_frV.1)

private lemma exists_small_connected_nhd_finite_frontier {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (hreg : TopologicalSpace.IsRegularCurve X)
    (z : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Set X, IsOpen Q ∧ z ∈ Q ∧ IsConnected Q ∧ (frontier Q).Finite ∧ Metric.diam Q < δ := by
  have _ : LocallyConnectedSpace X := hreg.locallyConnectedSpace
  obtain ⟨Q₀, hQ₀_open, hzQ₀, hQ₀_sub, hQ₀_fin⟩ :=
    hreg z (Metric.ball z (δ / 3)) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  let Q : Set X := connectedComponentIn Q₀ z
  have hQ_sub_Q₀ : Q ⊆ Q₀ := connectedComponentIn_subset Q₀ z
  have hQ_open : IsOpen Q := hQ₀_open.connectedComponentIn
  have hfr_sub : frontier Q ⊆ frontier Q₀ := by
    intro w hw
    rw [hQ_open.frontier_eq] at hw
    rw [hQ₀_open.frontier_eq]
    refine ⟨closure_mono hQ_sub_Q₀ hw.1, fun hwQ₀ ↦ ?_⟩
    obtain ⟨y, hyw, hyQ⟩ :=
      mem_closure_iff.mp hw.1 (connectedComponentIn Q₀ w) hQ₀_open.connectedComponentIn
        (mem_connectedComponentIn hwQ₀)
    have hcomp_eq : connectedComponentIn Q₀ w = Q :=
      (connectedComponentIn_eq hyw).trans (connectedComponentIn_eq hyQ).symm
    exact hw.2 (hcomp_eq ▸ mem_connectedComponentIn hwQ₀)
  have hQ_diam : Metric.diam Q ≤ 2 * (δ / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    have ha' : a ∈ Metric.ball z (δ / 3) := hQ₀_sub (hQ_sub_Q₀ ha)
    have hb' : b ∈ Metric.ball z (δ / 3) := hQ₀_sub (hQ_sub_Q₀ hb)
    rw [Metric.mem_ball] at ha' hb'
    rw [dist_comm] at hb'
    linarith [dist_triangle a z b]
  exact ⟨Q, hQ_open, mem_connectedComponentIn hzQ₀, isConnected_connectedComponentIn_iff.mpr hzQ₀,
    hQ₀_fin.subset hfr_sub, hQ_diam.trans_lt (by linarith)⟩

/-- **Proposition 3.2**: Let `X` be a regular curve and let `(U_i)_{i=1}^\infty` be a sequence of
connected open subsets of `X` with `|frontier U_i| = n` for some positive integer `n` and each `i`.
If `Metric.diam U_i > ε` for some `ε > 0` and all `i`, then there exist a nonempty open subset
`W ⊆ X` and infinitely many `i` such that `W ⊆ U_i`. -/
theorem exists_isOpen_frequently_subset_of_regularCurve {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (hreg : TopologicalSpace.IsRegularCurve X)
    {U : ℕ → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_conn : ∀ i, IsConnected (U i))
    {n : ℕ} (hn_pos : 0 < n) (hU_card : ∀ i, (frontier (U i)).encard = n)
    {ε : ℝ} (hε : 0 < ε) (hU_diam : ∀ i, ε < Metric.diam (U i)) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ {i : ℕ | W ⊆ U i}.Infinite := by
  let ρ : ℝ := ε / (4 * (n : ℝ))
  have hρ : 0 < ρ := div_pos hε (by positivity)
  choose W hW_open hW_ne hW_conn hW_sub hW_far hW_diam using fun i : ℕ ↦
    exists_connected_isOpen_subset_dist_frontier_ge_and_diam_ge hreg (hU_open i) (hU_conn i)
      hn_pos (hU_card i) hε (hU_diam i)
  have hfr_ne : ∀ i : ℕ, (frontier (U i)).Nonempty := by
    intro i
    rw [← Set.encard_ne_zero, hU_card i]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  let Wc : ℕ → NonemptyCompacts X := fun i ↦
    ⟨⟨closure (W i), isClosed_closure.isCompact⟩, (hW_ne i).closure⟩
  let Fc : ℕ → NonemptyCompacts X := fun i ↦
    ⟨⟨frontier (U i), isClosed_frontier.isCompact⟩, hfr_ne i⟩
  obtain ⟨A, φ₁, _, hφ₁_mono, hWc_tend⟩ :=
    NonemptyCompacts.exists_subseq_tendsto_of_subset_isCompact isCompact_univ
      (K := Wc) (fun _ ↦ Set.subset_univ _)
  obtain ⟨E, φ₂, _, hφ₂_mono, hFc_tend⟩ :=
    NonemptyCompacts.exists_subseq_tendsto_of_subset_isCompact isCompact_univ
      (K := Fc ∘ φ₁) (fun _ ↦ Set.subset_univ _)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hWc_sub_tend :
      Tendsto (fun k ↦ Metric.hausdorffDist (closure (W (φ k))) (A : Set X)) atTop (𝓝 0) :=
    NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp
      (hWc_tend.comp hφ₂_mono.tendsto_atTop)
  have hFc_sub_tend :
      Tendsto (fun k ↦ Metric.hausdorffDist (frontier (U (φ k))) (E : Set X)) atTop (𝓝 0) :=
    NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp hFc_tend
  have h_edist_ne_top : ∀ {S T : Set X}, S.Nonempty → T.Nonempty → Metric.hausdorffEDist S T ≠ ⊤ :=
    fun hS hT ↦ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
      (isCompact_univ.isBounded.subset (Set.subset_univ _))
  obtain ⟨z, hzA⟩ := A.nonempty
  obtain ⟨Q, hQ_open, hzQ, _, hQ_fin, hQ_diam⟩ :=
    exists_small_connected_nhd_finite_frontier hreg z hρ
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hQ_open z hzQ
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hWc_sub_tend δ hδ_pos)
  obtain ⟨K₂, hK₂⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hFc_sub_tend (ρ / 2) (half_pos hρ))
  let K₀ : ℕ := max K₁ K₂
  have hW_hits_frQ : ∀ k : ℕ, K₀ ≤ k → (W (φ k) ∩ frontier Q).Nonempty := by
    intro k hk
    have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
    have hhd_lt : Metric.hausdorffDist (A : Set X) (closure (W (φ k))) < δ := by
      rw [Metric.hausdorffDist_comm]
      have h1 := hK₁ k hk₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h1
      exact h1
    obtain ⟨w, hw_cl, hzw⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hzA hhd_lt
        (h_edist_ne_top A.nonempty (hW_ne (φ k)).closure)
    have hwQ : w ∈ Q := hδ_ball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hzw))
    have hWQ_ne : (W (φ k) ∩ Q).Nonempty :=
      Set.inter_comm Q (W (φ k)) ▸ mem_closure_iff.mp hw_cl Q hQ_open hwQ
    have hW_not_sub : ¬ (W (φ k) ⊆ Q) := fun hsub ↦ by
      have hd := Metric.diam_mono hsub (isCompact_univ.isBounded.subset (Set.subset_univ _))
      linarith [hW_diam (φ k)]
    by_contra hno_fr
    rw [not_nonempty_iff_eq_empty] at hno_fr
    have hcov_Q : W (φ k) ⊆ Q ∪ (closure Q)ᶜ := by
      intro y hyW
      by_cases hyQ : y ∈ Q
      · exact Or.inl hyQ
      · refine Or.inr fun hy_clQ ↦ ?_
        have hy_frQ : y ∈ frontier Q := by
          rw [hQ_open.frontier_eq]; exact ⟨hy_clQ, hyQ⟩
        have : y ∈ W (φ k) ∩ frontier Q := ⟨hyW, hy_frQ⟩
        rw [hno_fr] at this
        exact this
    have hsub_Q : W (φ k) ⊆ Q :=
      (hW_conn (φ k)).isPreconnected.subset_left_of_subset_union hQ_open
        isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_closure))
        hcov_Q hWQ_ne
    exact hW_not_sub hsub_Q
  let idx : Type := {k : ℕ // K₀ ≤ k}
  have _ : Infinite idx := Infinite.of_injective (fun n : ℕ ↦ ⟨K₀ + n, Nat.le_add_right K₀ n⟩)
    (fun _ _ h ↦ Nat.add_left_cancel (Subtype.ext_iff.mp h))
  have _ : Finite (frontier Q) := hQ_fin.to_subtype
  choose p_seq hp_seq using fun k : idx ↦ hW_hits_frQ k.1 k.2
  let f_idx : idx → frontier Q := fun k ↦ ⟨p_seq k, (hp_seq k).2⟩
  obtain ⟨⟨p, hp_frQ⟩, hinf_fiber⟩ := Finite.exists_infinite_fiber f_idx
  obtain ⟨k₀, hk₀_mem⟩ := hinf_fiber.nonempty
  have hk₀_ge : K₀ ≤ k₀.1 := k₀.2
  have hp_k₀ : p ∈ W (φ k₀.1) := by
    have heq : (f_idx k₀).1 = p := congrArg Subtype.val hk₀_mem
    exact heq ▸ (hp_seq k₀).1
  refine ⟨W (φ k₀.1), hW_open (φ k₀.1), hW_ne (φ k₀.1), ?_⟩
  have hsub_inf : ((fun k : idx ↦ φ k.1) '' (f_idx ⁻¹' {⟨p, hp_frQ⟩})).Infinite :=
    Set.Infinite.image (fun a _ b _ hab ↦ Subtype.ext (hφ_mono.injective hab))
      (Set.infinite_coe_iff.mp hinf_fiber)
  refine hsub_inf.mono ?_
  rintro _ ⟨k, hk_fib, rfl⟩
  have hk_ge : K₀ ≤ k.1 := k.2
  have hp_k : p ∈ W (φ k.1) := by
    have heq : (f_idx k).1 = p := congrArg Subtype.val hk_fib
    exact heq ▸ (hp_seq k).1
  by_contra hnot_sub
  have hW_hits_Uk : (W (φ k₀.1) ∩ U (φ k.1)).Nonempty :=
    ⟨p, hp_k₀, hW_sub (φ k.1) hp_k⟩
  have hW_hits_frUk : (W (φ k₀.1) ∩ frontier (U (φ k.1))).Nonempty := by
    by_contra hno_frU
    rw [not_nonempty_iff_eq_empty] at hno_frU
    have hcov_U : W (φ k₀.1) ⊆ U (φ k.1) ∪ (closure (U (φ k.1)))ᶜ := by
      intro y hyW
      by_cases hyU : y ∈ U (φ k.1)
      · exact Or.inl hyU
      · refine Or.inr fun hy_clU ↦ ?_
        have hy_frU : y ∈ frontier (U (φ k.1)) := by
          rw [(hU_open (φ k.1)).frontier_eq]; exact ⟨hy_clU, hyU⟩
        have : y ∈ W (φ k₀.1) ∩ frontier (U (φ k.1)) := ⟨hyW, hy_frU⟩
        rw [hno_frU] at this
        exact this
    have hsub_Uk : W (φ k₀.1) ⊆ U (φ k.1) :=
      (hW_conn (φ k₀.1)).isPreconnected.subset_left_of_subset_union (hU_open (φ k.1))
        isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_closure))
        hcov_U hW_hits_Uk
    exact hnot_sub hsub_Uk
  obtain ⟨e, heW₀, he_frUk⟩ := hW_hits_frUk
  have hhd_k : Metric.hausdorffDist (frontier (U (φ k.1))) (E : Set X) < ρ / 2 := by
    have h1 := hK₂ k.1 ((le_max_right K₁ K₂).trans hk_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h1
    exact h1
  have hhd_k₀ : Metric.hausdorffDist (E : Set X) (frontier (U (φ k₀.1))) < ρ / 2 := by
    rw [Metric.hausdorffDist_comm]
    have h1 := hK₂ k₀.1 ((le_max_right K₁ K₂).trans hk₀_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at h1
    exact h1
  have hhd_kk₀ : Metric.hausdorffDist (frontier (U (φ k.1))) (frontier (U (φ k₀.1))) < ρ := by
    have htri := Metric.hausdorffDist_triangle
      (h_edist_ne_top (hfr_ne (φ k.1)) E.nonempty)
      (u := frontier (U (φ k₀.1)))
    linarith
  obtain ⟨e', he'_frUk₀, hee'⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt he_frUk hhd_kk₀
      (h_edist_ne_top (hfr_ne (φ k.1)) (hfr_ne (φ k₀.1)))
  have hfar := hW_far (φ k₀.1) e heW₀ e' he'_frUk₀
  linarith

end RegularCurveLemmas

end Papers.arxiv_2102_00401
