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

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Sensitivity and Transitive Open Subsystems on Regular Curves

This module formalizes Section 4 of Wang, Shi, Xu, and Xie (`arXiv:2102.00401v1`):
1. **Lemma 4.1 (`exists_finite_sep_connectedComponent_diam_le`)**: For every regular curve `X`
   (compact connected metric space with `TopologicalSpace.IsRegularCurve X`) and every constant
   `c > 0`, there exists a finite subset `A ⊆ X` such that every connected component of `X \ A`
   has diameter at most `c`.
2. **Proposition 4.2 (`exists_invariant_isOpen_isTopologicallyTransitive`)**: If a group `G` acts
   continuously and sensitively on a regular curve `X`, then there exists a nonempty `G`-invariant
   open subset `V ⊆ X` such that the restricted action `(V, G|_V)` is topologically transitive.

## Main declarations

- `Papers.«arxiv-2102.00401».exists_finite_sep_connectedComponent_diam_le`.
- `Papers.«arxiv-2102.00401».exists_invariant_isOpen_isTopologicallyTransitive`.

## Source correspondence

- `sensitive-nilpotent-group.tex` (`arXiv:2102.00401v1`):
  - Section 4, Lemma 4.1 (`\label{regular curve}`, `L356-362`):
    `exists_finite_sep_connectedComponent_diam_le`.
  - Section 4, Proposition 4.2 (`\label{transitive open set}`, `L366-378`):
    `exists_invariant_isOpen_isTopologicallyTransitive`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00401

open Set Topology TopologicalSpace

section SensitivityTransitivity

/-- **Lemma 4.1**: Let `X` be a regular curve. Then for every constant `c > 0` there is a finite
set `A ⊆ X` such that the diameter of each connected component of `X \ A` is at most `c`. -/
theorem exists_finite_sep_connectedComponent_diam_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (hreg : TopologicalSpace.IsRegularCurve X) {c : ℝ} (hc : 0 < c) :
    ∃ A : Set X, A.Finite ∧ ∀ x ∈ Aᶜ, Metric.diam (connectedComponentIn Aᶜ x) ≤ c := by
  choose V hV_open hxV hV_ball hV_fin using fun x : X ↦
    hreg x (Metric.ball x (c / 3)) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  let A : Set X := ⋃ x ∈ t, frontier (V x)
  have hA_fin : A.Finite := t.finite_toSet.biUnion fun x _ ↦ hV_fin x
  refine ⟨A, hA_fin, fun x hxA ↦ ?_⟩
  have hx_cov : x ∈ ⋃ y ∈ t, V y := ht_cov (mem_univ x)
  simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨y, hyt, hxy⟩ := hx_cov
  have hcomp_sub : connectedComponentIn Aᶜ x ⊆ V y := by
    have hdisj_fr : Disjoint (connectedComponentIn Aᶜ x) (frontier (V y)) := by
      refine disjoint_left.mpr fun z hz_comp hz_fr ↦ connectedComponentIn_subset Aᶜ x hz_comp ?_
      exact mem_biUnion hyt hz_fr
    have hcov_V : connectedComponentIn Aᶜ x ⊆ V y ∪ (closure (V y))ᶜ := by
      intro z hz
      by_cases hzV : z ∈ V y
      · exact Or.inl hzV
      · refine Or.inr fun hz_cl ↦ disjoint_left.mp hdisj_fr hz ?_
        rw [(hV_open y).frontier_eq]
        exact ⟨hz_cl, hzV⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (hV_open y)
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.mpr subset_closure))
      hcov_V ⟨x, mem_connectedComponentIn hxA, hxy⟩
  have hVy_diam : Metric.diam (V y) ≤ 2 * (c / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    have ha' := Metric.mem_ball.mp (hV_ball y ha)
    have hb' := Metric.mem_ball.mp (hV_ball y hb)
    rw [dist_comm] at hb'
    linarith [dist_triangle a y b]
  exact (Metric.diam_mono hcomp_sub (isCompact_univ.isBounded.subset (Set.subset_univ _))).trans
    (hVy_diam.trans (by linarith))

/-- **Proposition 4.2**: Let `X` be a regular curve and let `G` be a group acting continuously and
sensitively on `X`. Then there exists a nonempty `G`-invariant open subset `V ⊆ X` such that the
restricted action `(V, G|_V)` is topologically transitive. -/
theorem exists_invariant_isOpen_isTopologicallyTransitive {G X : Type*} [Group G] [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hreg : TopologicalSpace.IsRegularCurve X) (hsens : IsSensitive G X) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧
      (∀ (g : G) {x : X}, x ∈ V → g • x ∈ V) ∧
      IsTopologicallyTransitiveOn G V := by
  have _ : LocallyConnectedSpace X := hreg.locallyConnectedSpace
  have _ : Nonempty X := hsens.nontrivial.to_nonempty
  obtain ⟨c, hc, hsens_c⟩ := hsens
  obtain ⟨A, hA_fin, hA_diam⟩ := exists_finite_sep_connectedComponent_diam_le hreg hc
  let F : Set X := ⋃ a ∈ A, closure (MulAction.orbit G a)
  have hF_closed : IsClosed F := hA_fin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hA_sub_F : A ⊆ F := fun a ha ↦
    mem_biUnion ha (subset_closure ⟨1, one_smul G a⟩)
  have hF_inv : ∀ (g : G) {x : X}, x ∈ F → g • x ∈ F := by
    intro g x hxF
    simp only [F, mem_iUnion, exists_prop] at hxF ⊢
    obtain ⟨a, ha, hxa⟩ := hxF
    refine ⟨a, ha, ?_⟩
    have himg : (fun y ↦ g • y) '' closure (MulAction.orbit G a) =
        closure ((fun y ↦ g • y) '' MulAction.orbit G a) :=
      (Homeomorph.smul g).image_closure _
    have horb : (fun y ↦ g • y) '' MulAction.orbit G a = MulAction.orbit G a := by
      ext z
      simp only [mem_image, MulAction.mem_orbit_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨g * h, mul_smul g h a⟩
      · rintro ⟨h, rfl⟩
        exact ⟨(g⁻¹ * h) • a, ⟨g⁻¹ * h, rfl⟩, by simp [mul_smul]⟩
    rw [← horb, ← himg]
    exact ⟨x, hxa, rfl⟩
  have hF_int_ne : (interior F).Nonempty := by
    by_contra hF_int_empty
    rw [not_nonempty_iff_eq_empty] at hF_int_empty
    have hFc_dense : Dense Fᶜ := by
      rw [dense_iff_closure_eq, closure_compl, hF_int_empty, compl_empty]
    obtain ⟨x₀, hx₀⟩ := hFc_dense.nonempty
    let U : Set X := connectedComponentIn Fᶜ x₀
    have hU_open : IsOpen U := hF_closed.isOpen_compl.connectedComponentIn
    have hU_ne : U.Nonempty := ⟨x₀, mem_connectedComponentIn hx₀⟩
    obtain ⟨g, hg_diam⟩ := hsens_c U hU_open hU_ne
    have hgU_conn : IsConnected ((fun x ↦ g • x) '' U) :=
      (isConnected_connectedComponentIn_iff.mpr hx₀).image _
        (continuous_const_smul g).continuousOn
    have hgU_sub_Ac : (fun x ↦ g • x) '' U ⊆ Aᶜ := by
      rintro _ ⟨z, hzU, rfl⟩ hgzA
      have hzFc : z ∈ Fᶜ := connectedComponentIn_subset Fᶜ x₀ hzU
      exact hzFc (by simpa [mul_smul] using hF_inv g⁻¹ (hA_sub_F hgzA))
    have hgx₀_Ac : g • x₀ ∈ Aᶜ := hgU_sub_Ac ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩
    have hgU_sub_comp : (fun x ↦ g • x) '' U ⊆ connectedComponentIn Aᶜ (g • x₀) :=
      hgU_conn.isPreconnected.subset_connectedComponentIn
        ⟨x₀, mem_connectedComponentIn hx₀, rfl⟩ hgU_sub_Ac
    have hdiam_le : Metric.diam ((fun x ↦ g • x) '' U) ≤ c :=
      (Metric.diam_mono hgU_sub_comp (isCompact_univ.isBounded.subset (Set.subset_univ _))).trans
        (hA_diam _ hgx₀_Ac)
    linarith
  have hex_a : ∃ a ∈ A, (interior (closure (MulAction.orbit G a))).Nonempty := by
    by_contra hall_empty
    push Not at hall_empty
    have hFc_dense : Dense Fᶜ := by
      have hFc_eq : Fᶜ = ⋂ a ∈ A, (closure (MulAction.orbit G a))ᶜ := by
        simp [F]
      rw [hFc_eq]
      exact dense_biInter_of_isOpen (fun _ _ ↦ isClosed_closure.isOpen_compl) hA_fin.countable
        fun a ha ↦ dense_iff_closure_eq.mpr (by rw [closure_compl, hall_empty a ha, compl_empty])
    have hF_int_empty : interior F = ∅ := by
      have hcl : closure Fᶜ = Set.univ := hFc_dense.closure_eq
      rw [closure_compl] at hcl
      simpa using hcl
    exact hF_int_ne.ne_empty hF_int_empty
  obtain ⟨a, _, ha_int_ne⟩ := hex_a
  let V : Set X := interior (closure (MulAction.orbit G a))
  have hV_open : IsOpen V := isOpen_interior
  have hV_inv : ∀ (g : G) {x : X}, x ∈ V → g • x ∈ V := by
    intro g x hxV
    have himg : (fun y ↦ g • y) '' V = V := by
      dsimp only [V]
      change (Homeomorph.smul g) '' _ = _
      rw [(Homeomorph.smul g).image_interior, (Homeomorph.smul g).image_closure]
      congr 2
      ext z
      simp only [mem_image, MulAction.mem_orbit_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨g * h, mul_smul g h a⟩
      · rintro ⟨h, rfl⟩
        exact ⟨(g⁻¹ * h) • a, ⟨g⁻¹ * h, rfl⟩, by simp [mul_smul]⟩
    rw [← himg]
    exact ⟨x, hxV, rfl⟩
  refine ⟨V, hV_open, ha_int_ne, hV_inv, ?_⟩
  intro U₁ U₂ hU₁ ⟨y₁, hy₁U₁, hy₁V⟩ hU₂ ⟨y₂, hy₂U₂, hy₂V⟩
  have hy₁_cl : y₁ ∈ closure (MulAction.orbit G a) := interior_subset hy₁V
  have hy₂_cl : y₂ ∈ closure (MulAction.orbit G a) := interior_subset hy₂V
  obtain ⟨_, ⟨hy₁'U₁, hy₁'V⟩, g₁, rfl⟩ :=
    mem_closure_iff.mp hy₁_cl (U₁ ∩ V) (hU₁.inter hV_open) ⟨hy₁U₁, hy₁V⟩
  obtain ⟨_, ⟨hy₂'U₂, hy₂'V⟩, g₂, rfl⟩ :=
    mem_closure_iff.mp hy₂_cl (U₂ ∩ V) (hU₂.inter hV_open) ⟨hy₂U₂, hy₂V⟩
  refine ⟨g₂ * g₁⁻¹, g₂ • a, ⟨g₁ • a, ⟨hy₁'U₁, hy₁'V⟩, ?_⟩, ⟨hy₂'U₂, hy₂'V⟩⟩
  simp [mul_smul]

end SensitivityTransitivity

end Papers.arxiv_2102_00401
