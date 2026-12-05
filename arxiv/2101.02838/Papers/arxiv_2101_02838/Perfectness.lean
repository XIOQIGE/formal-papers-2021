module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Feng, Xuanlong Ma, Huiling Xu,
   "Completeness-resolvable graphs", arXiv:2101.02838, https://arxiv.org/abs/2101.02838, DOI:
   https://doi.org/10.1007/s00373-021-02447-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02838.MainTheorem
public import Papers.arxiv_2101_02838.PosetBExamples
public import Papers.arxiv_2101_02838.PosetCExtremal

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Diameters of $\mathcal{B}_k$ and $\mathcal{C}_k$ and Perfectness-Resolvable Graphs

This module formalizes Section 5 of Min Feng, Xuanlong Ma, and Huiling Xu,
*Completeness-resolvable graphs* (`arXiv:2101.02838`):

1. **Diameter bounds on $\mathcal{B}_k$ and $\mathcal{C}_k$ (Prop. 5.1)**: `diam_mem_familyB`,
   `diam_mem_familyC`.
2. **Exact extremal diameters (Rem. 5.2)**: `diam_circGraph_top_top`,
   `diam_circGraph_top_graphU_two`, `diam_circGraph_bot_graphGamma`,
   `diam_circGraph_bot_graphQ_two`, `diam_circGraph_bot_graphT_two`.
3. **Perfectness-resolvable graphs (Obs. 5.3)**: path and complete graphs
   (`isPerfectnessResolvable_pathGraph`, `isPerfectnessResolvable_of_iso_pathGraph`,
   `isPerfectnessResolvable_top`), two genuine counterexamples in $\mathcal{K}$
   (`exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`,
   `exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`), and both sharp repairs
   (`isPerfectnessResolvable_and_has_universal_iff`,
   `exists_isMetricBasis_and_isKM_one_right_iff_eq_top`).
4. **Diameter criteria (Prop. 5.4)**: via `card_le_metricDim_add_diam_pow`,
   `isPerfectnessResolvable_of_mem_familyB_of_diam_eq_two` and
   `isPerfectnessResolvable_of_mem_familyC_of_diam_eq_three`.

## Main declarations

* `diam_mem_familyB`, `diam_mem_familyC`, `diam_circGraph_top_top`,
  `diam_circGraph_top_graphU_two`, `diam_circGraph_bot_graphGamma`,
  `diam_circGraph_bot_graphQ_two`, `diam_circGraph_bot_graphT_two`.
* `isCompletenessResolvingSet_pathGraph_zero`, `isPerfectnessResolvable_pathGraph`,
  `isPerfectnessResolvable_of_iso_pathGraph`, `isPerfectnessResolvable_top`,
  `exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`,
  `exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`,
  `isPerfectnessResolvable_and_has_universal_iff`,
  `exists_isMetricBasis_and_isKM_one_right_iff_eq_top`.
* `isPerfectnessResolvable_of_mem_familyB_of_diam_eq_two`,
  `isPerfectnessResolvable_of_mem_familyC_of_diam_eq_three`.

## Source correspondence

`main.tex`, Section 5 (`lines 960–1009`):
* Prop. 5.1 (`lines 964–980`): `diam_mem_familyB`, `diam_mem_familyC`.
* Rem. 5.2 (`lines 982–986`): `diam_circGraph_top_top`, `diam_circGraph_top_graphU_two`,
  `diam_circGraph_bot_graphGamma`, `diam_circGraph_bot_graphQ_two`, `diam_circGraph_bot_graphT_two`.
* Obs. 5.3 (`lines 990–994`): `isPerfectnessResolvable_pathGraph`,
  `isPerfectnessResolvable_of_iso_pathGraph`, `isPerfectnessResolvable_top`,
  `exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`,
  `exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`,
  `isPerfectnessResolvable_and_has_universal_iff`,
  `exists_isMetricBasis_and_isKM_one_right_iff_eq_top`.
* Prop. 5.4 (`lines 996–1002`): `isPerfectnessResolvable_of_mem_familyB_of_diam_eq_two`,
  `isPerfectnessResolvable_of_mem_familyC_of_diam_eq_three`.

## Formalization notes

* `main.tex` (`arXiv:2101.02838`), Observation 5.3(ii)
  (`line 993`): the paper states that a graph in $\mathcal{K}$ (admitting a universal vertex) is
  perfectness-resolvable if and only if it is complete. Only the "if" direction holds
  (`isPerfectnessResolvable_top`). The "only if" direction fails because a non-complete graph in
  $\mathcal{K}$ can admit a smaller metric basis that is also a completeness-resolving set with
  radius at least `2`:
  1. `pathGraph 3` has universal vertex `1`, perfect metric basis `{0}` of cardinality `1 < 2`,
     and `pathGraph 3 ≠ ⊤` (`exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`);
  2. `circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))` lies in `familyB 2`
     (not isomorphic to `pathGraph 6`), has universal vertex `.inr (fun _ ↦ 0)`, diameter `2`,
     perfect metric basis `inlFinset 2 (Fin 2 → Fin 2)` of cardinality `2 < 5`, and `≠ ⊤`
     (`exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`).
  The sharp classification for $\mathcal{K}$ is `isPerfectnessResolvable_and_has_universal_iff`,
  and requiring a `(k, 1)`-completeness-resolving metric basis recovers `G = ⊤`
  (`exists_isMetricBasis_and_isKM_one_right_iff_eq_top`).
-/

public section

namespace Papers.arxiv_2101_02838

open Finset SimpleGraph

/-! ### Shared diameter and perfectness-resolvability helpers -/

section Helpers

private lemma diam_le_of_dist_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {d : ℕ} (hle : ∀ u v : V, G.dist u v ≤ d) : G.diam ≤ d := by
  have hediam : G.ediam ≤ d := ediam_le_of_edist_le fun u v ↦ by
    rw [← (hconn u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hle u v)
  exact (ENat.toNat_le_toNat hediam (by simp)).trans_eq (ENat.toNat_natCast d)

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.diam = H.diam := by
  have h : G.ediam = H.ediam := by
    simp only [ediam_eq_iSup_iSup_edist]
    refine le_antisymm (iSup₂_le fun u v ↦ ?_) (iSup₂_le fun u v ↦ ?_)
    · rw [← f.edist_eq u v]
      exact le_iSup₂ (f := H.edist) (f u) (f v)
    · rw [← f.symm.edist_eq u v]
      exact le_iSup₂ (f := G.edist) (f.symm u) (f.symm v)
  rw [diam, diam, h]

private lemma diam_le_two_of_isUniversal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) : G.diam ≤ 2 := by
  have : Nonempty V := ⟨u⟩
  have hconn : G.Connected := Connected.of_isUniversal hu
  refine diam_le_of_dist_le hconn fun x y ↦ ?_
  have hle_u : ∀ z : V, G.dist z u ≤ 1 := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; simp
    · exact (dist_eq_one_iff_adj.mpr (hu (Ne.symm hzu)).symm).le
  have htri : G.dist x y ≤ G.dist x u + G.dist u y := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (G := G) (u := u) (v := y)] at htri
  have hx := hle_u x; have hy := hle_u y
  omega

private lemma le_of_add_pow_le_add_pow {m k r : ℕ} (hm : 1 ≤ m)
    (h : k + m ^ k ≤ r + m ^ r) : k ≤ r := by
  by_contra hlt
  have hpow : m ^ r ≤ m ^ k := Nat.pow_le_pow_right hm (by omega)
  omega

private lemma dist_inl_inl_le_two_of_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) (i j : Fin k) :
    H.dist (.inl i) (.inl j) ≤ 2 := by
  have hconn := connected_of_mem_familyB hk hH
  let z₀ : Fin k → Fin 2 := fun _ ↦ 0
  have htri : H.dist (.inl i) (.inl j) ≤
      H.dist (.inl i) (.inr z₀) + H.dist (.inr z₀) (.inl j) := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (G := H) (u := .inr z₀), dist_of_mem_familyB hk hH i z₀,
    dist_of_mem_familyB hk hH j z₀] at htri
  dsimp [z₀] at htri
  omega

private lemma dist_inl_inl_le_two_of_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) (i j : Fin k) :
    H.dist (.inl i) (.inl j) ≤ 2 := by
  have hconn := connected_of_mem_familyC hk hH
  let z₀ : Fin k → Fin 3 := fun _ ↦ 0
  have htri : H.dist (.inl i) (.inl j) ≤
      H.dist (.inl i) (.inr z₀) + H.dist (.inr z₀) (.inl j) := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (G := H) (u := .inr z₀), dist_of_mem_familyC hk hH i z₀,
    dist_of_mem_familyC hk hH j z₀] at htri
  dsimp [z₀] at htri
  omega

private lemma three_le_dist_of_nbrs {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {S T : Set V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hS : ∀ w, G.Adj u w → w ∈ S) (hT : ∀ w, G.Adj v w → w ∈ T)
    (hdisj : Disjoint S T) : 3 ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  suffices ∀ {a b : V} (q : G.Walk a b), a = u → b = v → 3 ≤ q.length from this p rfl rfl
  intro a b q ha hb
  cases q with
  | nil => exact absurd (ha.symm.trans hb) huv
  | @cons _ w₁ _ h₁ q₁ =>
    cases q₁ with
    | nil => exact absurd (ha ▸ hb ▸ h₁) hnadj
    | @cons _ w₂ _ h₂ q₂ =>
      cases q₂ with
      | nil => exact absurd (hT w₁ (hb ▸ h₂.symm)) (Set.disjoint_left.mp hdisj (hS w₁ (ha ▸ h₁)))
      | cons _ _ => simp only [Walk.length_cons]; omega

private lemma four_le_dist_of_nbrs {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {S T : Set V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hS : ∀ w, G.Adj u w → w ∈ S) (hT : ∀ w, G.Adj v w → w ∈ T)
    (hsep : ∀ a ∈ S, ∀ b ∈ T, a ≠ b ∧ ¬ G.Adj a b) : 4 ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  suffices ∀ {a b : V} (q : G.Walk a b), a = u → b = v → 4 ≤ q.length from this p rfl rfl
  intro a b q ha hb
  cases q with
  | nil => exact absurd (ha.symm.trans hb) huv
  | @cons _ w₁ _ h₁ q₁ =>
    cases q₁ with
    | nil => exact absurd (ha ▸ hb ▸ h₁) hnadj
    | @cons _ w₂ _ h₂ q₂ =>
      cases q₂ with
      | nil => exact absurd rfl (hsep w₁ (hS w₁ (ha ▸ h₁)) w₁ (hT w₁ (hb ▸ h₂.symm))).1
      | @cons _ w₃ _ h₃ q₃ =>
        cases q₃ with
        | nil => exact absurd h₂ (hsep w₁ (hS w₁ (ha ▸ h₁)) w₂ (hT w₂ (hb ▸ h₃.symm))).2
        | cons _ _ => simp only [Walk.length_cons]; omega

private lemma isPerfectnessResolvable_familyB_two {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) (hdiam : H.diam = 2) :
    IsPerfectnessResolvable H := by
  have hconn : H.Connected := connected_of_mem_familyB hk hH
  have hcard_ge : 2 ≤ Fintype.card (Fin k ⊕ (Fin k → Fin 2)) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun]; omega
  have : Nontrivial (Fin k ⊕ (Fin k → Fin 2)) := Fintype.one_lt_card_iff_nontrivial.mp hcard_ge
  have hbound := card_le_metricDim_add_diam_pow hconn
  rw [hdiam] at hbound; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun] at hbound
  have hdim_ge : k ≤ H.metricDim := le_of_add_pow_le_add_pow (m := 2) (by decide) hbound
  have hcrs := isKMCompletenessResolvingSet_inlFinset_of_mem_familyB hk hH
  have hdim_le : H.metricDim ≤ k :=
    (metricDim_le_of_isMetricGenerator hcrs.1.isMetricGenerator).trans_eq (card_inlFinset k _)
  refine ⟨inlFinset k (Fin k → Fin 2), ⟨hcrs.1.isMetricGenerator, ?_⟩, hcrs.1⟩
  rw [card_inlFinset]
  exact le_antisymm hdim_ge hdim_le

private lemma isPerfectnessResolvable_familyC_three {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) (hdiam : H.diam = 3) :
    IsPerfectnessResolvable H := by
  have hconn : H.Connected := connected_of_mem_familyC hk hH
  have hcard_ge : 2 ≤ Fintype.card (Fin k ⊕ (Fin k → Fin 3)) := by
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun]; omega
  have : Nontrivial (Fin k ⊕ (Fin k → Fin 3)) := Fintype.one_lt_card_iff_nontrivial.mp hcard_ge
  have hbound := card_le_metricDim_add_diam_pow hconn
  rw [hdiam] at hbound; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun] at hbound
  have hdim_ge : k ≤ H.metricDim := le_of_add_pow_le_add_pow (m := 3) (by decide) hbound
  have hcrs := isKMCompletenessResolvingSet_inlFinset_of_mem_familyC hk hH
  have hdim_le : H.metricDim ≤ k :=
    (metricDim_le_of_isMetricGenerator hcrs.1.isMetricGenerator).trans_eq (card_inlFinset k _)
  refine ⟨inlFinset k (Fin k → Fin 3), ⟨hcrs.1.isMetricGenerator, ?_⟩, hcrs.1⟩
  rw [card_inlFinset]
  exact le_antisymm hdim_ge hdim_le

end Helpers

/-! ### 1. Proposition 5.1: Diameter Bounds for $\mathcal{B}_k$ and $\mathcal{C}_k$ -/

section FamilyDiameters

/-- Every graph in `familyB k` (`1 ≤ k`) has diameter `2` or `3`. -/
theorem diam_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) :
    H.diam = 2 ∨ H.diam = 3 := by
  have hconn : H.Connected := connected_of_mem_familyB hk hH
  have : Nonempty (Fin k ⊕ (Fin k → Fin 2)) := ⟨.inl ⟨0, hk⟩⟩
  have hediam : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hge : 2 ≤ H.diam :=
    (dist_of_mem_familyB hk hH ⟨0, hk⟩ (fun _ ↦ 1)).symm.trans_le (dist_le_diam hediam)
  have hle : H.diam ≤ 3 := by
    refine diam_le_of_dist_le hconn fun u v ↦ ?_
    rcases u with i | x <;> rcases v with j | y
    · exact (dist_inl_inl_le_two_of_mem_familyB hk hH i j).trans (by decide)
    · rw [dist_of_mem_familyB hk hH i y]; have := (y i).isLt; omega
    · rw [SimpleGraph.dist_comm, dist_of_mem_familyB hk hH j x]; have := (x j).isLt; omega
    · by_cases hxy : x = y
      · subst hxy; simp
      · obtain ⟨t, hxt⟩ := Function.ne_iff.mp hxy
        have htri : H.dist (.inr x) (.inr y) ≤
            H.dist (.inr x) (.inl t) + H.dist (.inl t) (.inr y) := hconn.dist_triangle
        rw [SimpleGraph.dist_comm (G := H) (u := .inr x) (v := .inl t),
          dist_of_mem_familyB hk hH t x, dist_of_mem_familyB hk hH t y] at htri
        have hxlt := (x t).isLt; have hylt := (y t).isLt
        have hval : (x t).val ≠ (y t).val := fun h ↦ hxt (Fin.ext h)
        omega
  omega

/-- Every graph in `familyC k` (`1 ≤ k`) has diameter `3`, `4`, or `5`. -/
theorem diam_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) :
    H.diam = 3 ∨ H.diam = 4 ∨ H.diam = 5 := by
  have hconn : H.Connected := connected_of_mem_familyC hk hH
  have : Nonempty (Fin k ⊕ (Fin k → Fin 3)) := ⟨.inl ⟨0, hk⟩⟩
  have hediam : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hge : 3 ≤ H.diam :=
    (dist_of_mem_familyC hk hH ⟨0, hk⟩ (fun _ ↦ 2)).symm.trans_le (dist_le_diam hediam)
  have hle : H.diam ≤ 5 := by
    refine diam_le_of_dist_le hconn fun u v ↦ ?_
    rcases u with i | x <;> rcases v with j | y
    · exact (dist_inl_inl_le_two_of_mem_familyC hk hH i j).trans (by decide)
    · rw [dist_of_mem_familyC hk hH i y]; have := (y i).isLt; omega
    · rw [SimpleGraph.dist_comm, dist_of_mem_familyC hk hH j x]; have := (x j).isLt; omega
    · by_cases hxy : x = y
      · subst hxy; simp
      · obtain ⟨t, hxt⟩ := Function.ne_iff.mp hxy
        have htri : H.dist (.inr x) (.inr y) ≤
            H.dist (.inr x) (.inl t) + H.dist (.inl t) (.inr y) := hconn.dist_triangle
        rw [SimpleGraph.dist_comm (G := H) (u := .inr x) (v := .inl t),
          dist_of_mem_familyC hk hH t x, dist_of_mem_familyC hk hH t y] at htri
        have hxlt := (x t).isLt; have hylt := (y t).isLt
        have hval : (x t).val ≠ (y t).val := fun h ↦ hxt (Fin.ext h)
        omega
  omega

end FamilyDiameters

/-! ### 2. Remark 5.2: Explicit Extremal Diameters -/

section RemarkDiameters

/-- For `1 ≤ k`, the maximum graph `circGraph ⊤ ⊤` in `familyB k` has diameter `2`. -/
theorem diam_circGraph_top_top {k : ℕ} (hk : 1 ≤ k) :
    (circGraph (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k → Fin 2))).diam = 2 := by
  let H := circGraph (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k → Fin 2))
  have hmem : H ∈ familyB k := circGraph_top_top_mem_familyB k
  have hconn : H.Connected := connected_of_mem_familyB hk hmem
  have : Nonempty (Fin k ⊕ (Fin k → Fin 2)) := ⟨.inl ⟨0, hk⟩⟩
  have hge : 2 ≤ H.diam := by rcases diam_mem_familyB hk hmem with h2 | h3 <;> omega
  have hle : H.diam ≤ 2 := by
    refine diam_le_of_dist_le hconn fun u v ↦ ?_
    rcases u with i | x <;> rcases v with j | y
    · by_cases hij : i = j
      · subst hij; simp
      · exact (dist_eq_one_iff_adj.mpr (by simp [H, hij])).le.trans (by decide)
    · rw [dist_of_mem_familyB hk hmem i y]; have := (y i).isLt; omega
    · rw [SimpleGraph.dist_comm, dist_of_mem_familyB hk hmem j x]; have := (x j).isLt; omega
    · by_cases hxy : x = y
      · subst hxy; simp
      · exact (dist_eq_one_iff_adj.mpr (by simp [H, hxy])).le.trans (by decide)
  exact le_antisymm hle hge

private lemma adj_circGraph_top_graphU_two_01 {w : Fin 2 ⊕ (Fin 2 → Fin 2)}
    (h : (circGraph (⊤ : SimpleGraph (Fin 2)) (graphU 2)).Adj (.inr ![0, 1]) w) :
    w = .inl 0 := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h
    fin_cases i
    · rfl
    · simp at h
  · rw [circGraph_adj_inr_inr, graphU_adj] at h
    rcases h.1 with ⟨h0, _⟩ | ⟨h1, _⟩
    · have := congrFun h0 1; simp at this
    · have := congrFun h1 0; simp at this

private lemma adj_circGraph_top_graphU_two_10 {w : Fin 2 ⊕ (Fin 2 → Fin 2)}
    (h : (circGraph (⊤ : SimpleGraph (Fin 2)) (graphU 2)).Adj (.inr ![1, 0]) w) :
    w = .inl 1 := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h
    fin_cases i
    · simp at h
    · rfl
  · rw [circGraph_adj_inr_inr, graphU_adj] at h
    rcases h.1 with ⟨h0, _⟩ | ⟨h1, _⟩
    · have := congrFun h0 0; simp at this
    · have := congrFun h1 1; simp at this

/-- `circGraph (⊤ : SimpleGraph (Fin 2)) (graphU 2)` has diameter `3`. -/
theorem diam_circGraph_top_graphU_two :
    (circGraph (⊤ : SimpleGraph (Fin 2)) (graphU 2)).diam = 3 := by
  let H := circGraph (⊤ : SimpleGraph (Fin 2)) (graphU 2)
  have hmem : H ∈ familyB 2 := ((isBMinimalFor_iff _ _).mp (isBMinimalFor_top_graphU 2)).1
  have hconn : H.Connected := connected_of_mem_familyB (by decide) hmem
  have : Nonempty (Fin 2 ⊕ (Fin 2 → Fin 2)) := ⟨.inl 0⟩
  have hle : H.diam ≤ 3 := by rcases diam_mem_familyB (by decide) hmem with h2 | h3 <;> omega
  have hne : (Sum.inr ![0, 1] : Fin 2 ⊕ (Fin 2 → Fin 2)) ≠ .inr ![1, 0] := fun h ↦ by
    have := congrFun (Sum.inr.inj h) 0; simp at this
  have hnadj : ¬ H.Adj (.inr ![0, 1]) (.inr ![1, 0]) := fun h ↦ by
    have := adj_circGraph_top_graphU_two_01 h; simp at this
  have hge : 3 ≤ H.diam := by
    refine (three_le_dist_of_nbrs hconn hne hnadj (S := {.inl 0}) (T := {.inl 1})
      (fun w hw ↦ adj_circGraph_top_graphU_two_01 hw)
      (fun w hw ↦ adj_circGraph_top_graphU_two_10 hw) ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    simp
  exact le_antisymm hle hge

/-- For `1 ≤ k`, the maximum graph `circGraph ⊥ (graphGamma k)` in `familyC k` has diameter `3`. -/
theorem diam_circGraph_bot_graphGamma {k : ℕ} (hk : 1 ≤ k) :
    (circGraph (⊥ : SimpleGraph (Fin k)) (graphGamma k)).diam = 3 := by
  let H := circGraph (⊥ : SimpleGraph (Fin k)) (graphGamma k)
  have hmem : H ∈ familyC k := circGraph_bot_graphGamma_mem_familyC k
  have hconn : H.Connected := connected_of_mem_familyC hk hmem
  have : Nonempty (Fin k ⊕ (Fin k → Fin 3)) := ⟨.inl ⟨0, hk⟩⟩
  have hge : 3 ≤ H.diam := by rcases diam_mem_familyC hk hmem with h3 | h4 | h5 <;> omega
  have hle : H.diam ≤ 3 := by
    refine diam_le_of_dist_le hconn fun u v ↦ ?_
    rcases u with i | x <;> rcases v with j | y
    · exact (dist_inl_inl_le_two_of_mem_familyC hk hmem i j).trans (by decide)
    · rw [dist_of_mem_familyC hk hmem i y]; have := (y i).isLt; omega
    · rw [SimpleGraph.dist_comm, dist_of_mem_familyC hk hmem j x]; have := (x j).isLt; omega
    · let z : Fin k → Fin 3 := fun i ↦ ⟨((x i).val + (y i).val) / 2, by omega⟩
      have hmid : ∀ a b : Fin k → Fin 3, (∀ i, Int.natAbs ((a i : ℤ) - (b i : ℤ)) ≤ 1) →
          H.dist (.inr a) (.inr b) ≤ 1 := fun a b hd ↦ by
        by_cases heq : a = b
        · subst heq; simp
        · exact (dist_eq_one_iff_adj.mpr
            ((circGraph_adj_inr_inr _ _ _ _).mpr (graphGamma_adj.mpr ⟨heq, hd⟩))).le
      have hxz : H.dist (.inr x) (.inr z) ≤ 1 := hmid x z fun i ↦ by
        have hx := (x i).isLt; have hy := (y i).isLt; dsimp [z]; omega
      have hzy : H.dist (.inr z) (.inr y) ≤ 1 := hmid z y fun i ↦ by
        have hx := (x i).isLt; have hy := (y i).isLt; dsimp [z]; omega
      have htri : H.dist (.inr x) (.inr y) ≤
          H.dist (.inr x) (.inr z) + H.dist (.inr z) (.inr y) := hconn.dist_triangle
      omega
  exact le_antisymm hle hge

private lemma adj_circGraph_bot_graphQ_two_02 {w : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (h : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).Adj (.inr ![0, 2]) w) :
    w ∈ ({.inl 0, .inr ![1, 2]} : Set (Fin 2 ⊕ (Fin 2 → Fin 3))) := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h
    fin_cases i <;> simp at h ⊢
  · rw [circGraph_adj_inr_inr, graphQ_adj] at h
    obtain ⟨⟨i, hi_adj, hrest⟩, hforb⟩ := h
    rw [pathGraph_adj] at hi_adj
    fin_cases i
    · have hy1 : y 1 = 2 := (hrest 1 (by decide)).symm
      have hy0 : y 0 = 1 := by
        rcases hi_adj with hlt | hgt <;> [exact Fin.ext (by simp at hlt; omega); simp at hgt]
      exact .inr (congrArg Sum.inr (funext fun j ↦ by fin_cases j <;> simp [hy0, hy1]))
    · have hy0 : y 0 = 0 := (hrest 0 (by decide)).symm
      have hy1 : y 1 = 1 := by
        have h1' := (y 1).isLt
        rcases hi_adj with hlt | hgt
        · simp at hlt; omega
        · exact Fin.ext (by simp at hgt; omega)
      exact False.elim ((hforb 1 0 rfl hy0).2 rfl hy1)

private lemma adj_circGraph_bot_graphQ_two_20 {w : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (h : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).Adj (.inr ![2, 0]) w) :
    w ∈ ({.inl 1, .inr ![2, 1]} : Set (Fin 2 ⊕ (Fin 2 → Fin 3))) := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h
    fin_cases i <;> simp at h ⊢
  · rw [circGraph_adj_inr_inr, graphQ_adj] at h
    obtain ⟨⟨i, hi_adj, hrest⟩, hforb⟩ := h
    rw [pathGraph_adj] at hi_adj
    fin_cases i
    · have hy1 : y 1 = 0 := (hrest 1 (by decide)).symm
      have hy0 : y 0 = 1 := by
        have h0' := (y 0).isLt
        rcases hi_adj with hlt | hgt
        · simp at hlt; omega
        · exact Fin.ext (by simp at hgt; omega)
      exact False.elim ((hforb 0 1 rfl hy1).2 rfl hy0)
    · have hy0 : y 0 = 2 := (hrest 0 (by decide)).symm
      have hy1 : y 1 = 1 := by
        rcases hi_adj with hlt | hgt <;> [exact Fin.ext (by simp at hlt; omega); simp at hgt]
      exact .inr (congrArg Sum.inr (funext fun j ↦ by fin_cases j <;> simp [hy0, hy1]))

private lemma dist_graphQ_two_le_two_of_sliceX
    (hconn : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).Connected)
    {w : Fin 2 → Fin 3} (hw : ∀ j : Fin 2, w j = 1 ∨ w j = 2) :
    (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist (.inr w) (.inr ![1, 1]) ≤ 2 := by
  have h12 : (graphQ 2).Adj ![1, 2] ![1, 1] := by
    rw [graphQ_adj]
    exact ⟨⟨1, pathGraph_adj.mpr (.inr rfl), fun j hj ↦ by fin_cases j <;> simp_all⟩,
      fun i j hj0 _ ↦ by fin_cases j <;> simp at hj0⟩
  have h21 : (graphQ 2).Adj ![2, 1] ![1, 1] := by
    rw [graphQ_adj]
    exact ⟨⟨0, pathGraph_adj.mpr (.inr rfl), fun j hj ↦ by fin_cases j <;> simp_all⟩,
      fun i j hj0 _ ↦ by fin_cases j <;> simp at hj0⟩
  have h22 : (graphQ 2).Adj ![2, 2] ![1, 2] := by
    rw [graphQ_adj]
    exact ⟨⟨0, pathGraph_adj.mpr (.inr rfl), fun j hj ↦ by fin_cases j <;> simp_all⟩,
      fun i j hj0 _ ↦ by fin_cases j <;> simp at hj0⟩
  rcases hw 0 with hw0 | hw0 <;> rcases hw 1 with hw1 | hw1
  · have hweq : w = ![1, 1] := funext fun j ↦ by fin_cases j <;> simp [hw0, hw1]
    subst hweq; simp
  · have hweq : w = ![1, 2] := funext fun j ↦ by fin_cases j <;> simp [hw0, hw1]
    subst hweq; exact (dist_eq_one_iff_adj.mpr (by simpa using h12)).le.trans (by decide)
  · have hweq : w = ![2, 1] := funext fun j ↦ by fin_cases j <;> simp [hw0, hw1]
    subst hweq; exact (dist_eq_one_iff_adj.mpr (by simpa using h21)).le.trans (by decide)
  · have hweq : w = ![2, 2] := funext fun j ↦ by fin_cases j <;> simp [hw0, hw1]
    subst hweq
    have htri : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist
        (.inr ![2, 2]) (.inr ![1, 1]) ≤
          (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist (.inr ![2, 2]) (.inr ![1, 2]) +
            (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist (.inr ![1, 2]) (.inr ![1, 1]) :=
      hconn.dist_triangle
    have ha : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist
        (.inr ![2, 2]) (.inr ![1, 2]) = 1 := dist_eq_one_iff_adj.mpr (by simpa using h22)
    have hb : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).dist
        (.inr ![1, 2]) (.inr ![1, 1]) = 1 := dist_eq_one_iff_adj.mpr (by simpa using h12)
    omega

/-- `circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)` has diameter `4`. -/
theorem diam_circGraph_bot_graphQ_two :
    (circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)).diam = 4 := by
  let H := circGraph (⊥ : SimpleGraph (Fin 2)) (graphQ 2)
  have hmem : H ∈ familyC 2 := graphQ_mem_familyC 2
  have hconn : H.Connected := connected_of_mem_familyC (by decide) hmem
  have : Nonempty (Fin 2 ⊕ (Fin 2 → Fin 3)) := ⟨.inl 0⟩
  have hge : 4 ≤ H.diam := by
    have hne : (Sum.inr ![0, 2] : Fin 2 ⊕ (Fin 2 → Fin 3)) ≠ .inr ![2, 0] := fun h ↦ by
      have := congrFun (Sum.inr.inj h) 0; simp at this
    have hnadj : ¬ H.Adj (.inr ![0, 2]) (.inr ![2, 0]) := fun h ↦ by
      rcases adj_circGraph_bot_graphQ_two_02 h with h' | h'
      · simp at h'
      · have := congrFun (Sum.inr.inj h') 0; simp at this
    refine (four_le_dist_of_nbrs hconn hne hnadj
      (S := {.inl 0, .inr ![1, 2]}) (T := {.inl 1, .inr ![2, 1]})
      (fun w hw ↦ adj_circGraph_bot_graphQ_two_02 hw)
      (fun w hw ↦ adj_circGraph_bot_graphQ_two_20 hw) ?_).trans
      (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    rintro a (rfl | rfl) b (rfl | rfl) <;> exact ⟨by simp, by simp [H]⟩
  have hle : H.diam ≤ 4 := by
    refine diam_le_of_dist_le hconn fun u v ↦ ?_
    rcases u with i | x <;> rcases v with j | y
    · exact (dist_inl_inl_le_two_of_mem_familyC (by decide) hmem i j).trans (by decide)
    · rw [dist_of_mem_familyC (by decide) hmem i y]; have := (y i).isLt; omega
    · rw [SimpleGraph.dist_comm, dist_of_mem_familyC (by decide) hmem j x]
      have := (x j).isLt; omega
    · by_cases hx0 : ∃ t : Fin 2, (x t).val = 0
      · obtain ⟨t, hxt⟩ := hx0
        have htri := hconn.dist_triangle (u := .inr x) (v := .inl t) (w := .inr y)
        rw [SimpleGraph.dist_comm (G := H) (u := .inr x) (v := .inl t),
          dist_of_mem_familyC (by decide) hmem t x, dist_of_mem_familyC (by decide) hmem t y]
          at htri
        have := (y t).isLt; omega
      · by_cases hy0 : ∃ t : Fin 2, (y t).val = 0
        · obtain ⟨t, hyt⟩ := hy0
          have htri := hconn.dist_triangle (u := .inr x) (v := .inl t) (w := .inr y)
          rw [SimpleGraph.dist_comm (G := H) (u := .inr x) (v := .inl t),
            dist_of_mem_familyC (by decide) hmem t x, dist_of_mem_familyC (by decide) hmem t y]
            at htri
          have := (x t).isLt; omega
        · push Not at hx0 hy0
          have hxX : ∀ j : Fin 2, x j = 1 ∨ x j = 2 := fun j ↦ by
            have hne := hx0 j; have hlt := (x j).isLt
            rcases (by omega : (x j).val = 1 ∨ (x j).val = 2) with h | h <;>
              [exact .inl (Fin.ext h); exact .inr (Fin.ext h)]
          have hyX : ∀ j : Fin 2, y j = 1 ∨ y j = 2 := fun j ↦ by
            have hne := hy0 j; have hlt := (y j).isLt
            rcases (by omega : (y j).val = 1 ∨ (y j).val = 2) with h | h <;>
              [exact .inl (Fin.ext h); exact .inr (Fin.ext h)]
          have htri := hconn.dist_triangle (u := .inr x) (v := .inr ![1, 1]) (w := .inr y)
          have hx11 := dist_graphQ_two_le_two_of_sliceX hconn hxX
          have hy11 := dist_graphQ_two_le_two_of_sliceX hconn hyX
          rw [SimpleGraph.dist_comm (G := H) (u := .inr ![1, 1])] at htri
          dsimp only [H] at htri ⊢; omega
  exact le_antisymm hle hge

private lemma adj_circGraph_bot_graphT_two_22 {w : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (h : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)).Adj (.inr ![2, 2]) w) :
    w = .inr ![1, 1] := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h; fin_cases i <;> simp at h
  · rw [circGraph_adj_inr_inr, graphT_adj_iff_slices] at h
    rcases h.2 with (⟨_, hs⟩ | ⟨_, hs⟩) | ⟨hxZ, _⟩
    · exact congrArg Sum.inr (funext fun j ↦ Fin.ext (by
        have h0 := hs j; fin_cases j <;> simp at h0 ⊢ <;> omega))
    · have h0 := hs 0; have := (y 0).isLt; simp at h0; omega
    · obtain ⟨⟨i, hi⟩, _⟩ := mem_sliceZ.mp hxZ; fin_cases i <;> simp at hi

private lemma adj_circGraph_bot_graphT_two_11 {w : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (h : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)).Adj (.inr ![1, 1]) w) :
    w = .inr ![0, 0] ∨ w = .inr ![2, 2] := by
  rcases w with i | y
  · rw [circGraph_adj_inr_inl] at h; fin_cases i <;> simp at h
  · rw [circGraph_adj_inr_inr, graphT_adj_iff_slices] at h
    rcases h.2 with (⟨_, hs⟩ | ⟨_, hs⟩) | ⟨hxZ, _⟩
    · exact .inl (congrArg Sum.inr (funext fun j ↦ Fin.ext (by
        have h0 := hs j; fin_cases j <;> simp at h0 ⊢ <;> omega)))
    · exact .inr (congrArg Sum.inr (funext fun j ↦ Fin.ext (by
        have h0 := hs j; fin_cases j <;> simp at h0 ⊢ <;> omega)))
    · obtain ⟨⟨i, hi⟩, _⟩ := mem_sliceZ.mp hxZ; fin_cases i <;> simp at hi

private lemma adj_circGraph_bot_graphT_two_00 {w : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (h : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)).Adj (.inr ![0, 0]) w) :
    w = .inl 0 ∨ w = .inl 1 ∨ w = .inr ![1, 1] := by
  rcases w with i | y
  · fin_cases i <;> simp
  · rw [circGraph_adj_inr_inr, graphT_adj_iff_slices] at h
    rcases h.2 with (⟨hxX, _⟩ | ⟨_, hs⟩) | ⟨hxZ, _⟩
    · have := mem_sliceX.mp hxX 0; simp at this
    · exact .inr (.inr (congrArg Sum.inr (funext fun j ↦ Fin.ext (by
        have h0 := hs j; fin_cases j <;> simp at h0 ⊢ <;> omega))))
    · obtain ⟨_, ⟨i, hi⟩⟩ := mem_sliceZ.mp hxZ; fin_cases i <;> simp at hi

private lemma walk_len_ge_two_circGraph_bot_graphT_two_11 {a b : Fin 2 ⊕ (Fin 2 → Fin 3)}
    (q : (circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)).Walk a b)
    (ha : a = .inr ![1, 1]) (hb : b = .inr ![1, 2]) : 2 ≤ q.length := by
  cases q with
  | nil => have := congrFun (Sum.inr.inj (ha.symm.trans hb)) 1; simp at this
  | @cons _ w _ h q' =>
    cases q' with
    | nil =>
      rcases adj_circGraph_bot_graphT_two_11 (ha ▸ h) with h0 | h2 <;>
        [have := congrFun (Sum.inr.inj (h0.symm.trans hb)) 0;
         have := congrFun (Sum.inr.inj (h2.symm.trans hb)) 0] <;> simp at this
    | cons _ _ => simp only [Walk.length_cons]; omega

/-- `circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)` has diameter `5`. -/
theorem diam_circGraph_bot_graphT_two :
    (circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)).diam = 5 := by
  let H := circGraph (⊥ : SimpleGraph (Fin 2)) (graphT 2)
  have hmem : H ∈ familyC 2 := (isCMinimal_graphT (by decide : 1 ≤ 2)).1
  have hconn : H.Connected := connected_of_mem_familyC (by decide) hmem
  have : Nonempty (Fin 2 ⊕ (Fin 2 → Fin 3)) := ⟨.inl 0⟩
  have hle : H.diam ≤ 5 := by rcases diam_mem_familyC (by decide) hmem with h3 | h4 | h5 <;> omega
  have hge : 5 ≤ H.diam := by
    suffices hdist : 5 ≤ H.dist (.inr ![2, 2]) (.inr ![1, 2]) from
      hdist.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inr ![2, 2]) (.inr ![1, 2])
    rw [← hp]
    suffices ∀ {a b : Fin 2 ⊕ (Fin 2 → Fin 3)} (q : H.Walk a b),
        a = .inr ![2, 2] → b = .inr ![1, 2] → 5 ≤ q.length from this p rfl rfl
    intro a b q ha hb
    cases q with
    | nil => have := congrFun (Sum.inr.inj (ha.symm.trans hb)) 0; simp at this
    | @cons _ w₁ _ h₁ q₁ =>
      have hw₁ := adj_circGraph_bot_graphT_two_22 (ha ▸ h₁)
      cases q₁ with
      | nil => have := congrFun (Sum.inr.inj (hw₁.symm.trans hb)) 1; simp at this
      | @cons _ w₂ _ h₂ q₂ =>
        rcases adj_circGraph_bot_graphT_two_11 (hw₁ ▸ h₂) with hw₂ | hw₂
        · cases q₂ with
          | nil => have := congrFun (Sum.inr.inj (hw₂.symm.trans hb)) 0; simp at this
          | @cons _ w₃ _ h₃ q₃ =>
            rcases adj_circGraph_bot_graphT_two_00 (hw₂ ▸ h₃) with hw₃ | hw₃ | hw₃
            · subst hw₃; subst hb
              have hd : H.dist (.inl 0) (.inr ![1, 2]) = 2 := by
                rw [dist_of_mem_familyC (by decide) hmem 0 ![1, 2]]; decide
              have hle' := dist_le q₃; simp only [Walk.length_cons]; omega
            · subst hw₃; subst hb
              have hd : H.dist (.inl 1) (.inr ![1, 2]) = 3 := by
                rw [dist_of_mem_familyC (by decide) hmem 1 ![1, 2]]; decide
              have hle' := dist_le q₃; simp only [Walk.length_cons]; omega
            · have h2le := walk_len_ge_two_circGraph_bot_graphT_two_11 q₃ hw₃ hb
              simp only [Walk.length_cons]; omega
        · cases q₂ with
          | nil => have := congrFun (Sum.inr.inj (hw₂.symm.trans hb)) 0; simp at this
          | @cons _ w₃ _ h₃ q₃ =>
            have hw₃ := adj_circGraph_bot_graphT_two_22 (hw₂ ▸ h₃)
            have h2le := walk_len_ge_two_circGraph_bot_graphT_two_11 q₃ hw₃ hb
            simp only [Walk.length_cons]; omega
  exact le_antisymm hle hge

end RemarkDiameters

/-! ### 3. Observation 5.3: Paths, Complete Graphs, Counterexamples, and Sharp Repairs -/

section ObservationThree

/-- For `2 ≤ n`, the singleton `{0}` is a completeness-resolving set of `pathGraph n`. -/
theorem isCompletenessResolvingSet_pathGraph_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsCompletenessResolvingSet (pathGraph n) {(0 : Fin n)} := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  let W : Finset (Fin n) := {0}
  have hrad : distRadius (pathGraph n) W = n - 1 := by
    refine le_antisymm ?_ ?_
    · refine distRadius_le_iff.mpr fun w hw u _ ↦ ?_
      obtain rfl : w = 0 := Finset.mem_singleton.mp hw
      rw [dist_pathGraph]; simp only [Fin.val_zero]; omega
    · let um : Fin n := ⟨n - 1, by omega⟩
      have hum : um ∉ W := by simp [W, um, Fin.ext_iff]; omega
      have hle := dist_le_distRadius (G := pathGraph n) (W := W) (Finset.mem_singleton_self 0) hum
      rw [dist_pathGraph] at hle; simpa [um] using hle
  refine (connected_isCompletenessResolvingSet_iff hconn).mpr
    ⟨Finset.singleton_nonempty 0, fun heq ↦ ?_, ?_⟩
  · have h1 : (⟨1, by omega⟩ : Fin n) ∈ ({0} : Finset (Fin n)) := by
      rw [heq]; exact Finset.mem_univ _
    simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_zero] at h1; omega
  · constructor
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ hvec
      have h0 := congrArg Subtype.val (congrFun hvec ⟨0, Finset.mem_singleton_self 0⟩)
      rw [distCodeVec_apply_val, distCodeVec_apply_val, dist_pathGraph, dist_pathGraph] at h0
      change Int.natAbs (((0 : Fin n).val : ℤ) - (u.val : ℤ)) =
        Int.natAbs (((0 : Fin n).val : ℤ) - (v.val : ℤ)) at h0
      simp only [Fin.val_zero] at h0; refine Subtype.ext (Fin.ext ?_); dsimp; omega
    · intro y
      let d := (y ⟨0, Finset.mem_singleton_self 0⟩).1
      have hd1 : 1 ≤ d := (y ⟨0, Finset.mem_singleton_self 0⟩).2.1
      have hd2 : d ≤ n - 1 := le_trans (y ⟨0, Finset.mem_singleton_self 0⟩).2.2 hrad.le
      let u : Fin n := ⟨d, by omega⟩
      refine ⟨⟨u, by simp [u, Fin.ext_iff]; omega⟩, ?_⟩
      ext ⟨w, hw⟩; obtain rfl : w = 0 := Finset.mem_singleton.mp hw
      simp only [distCodeVec_apply_val, dist_pathGraph, Fin.val_zero, u]
      have hc : (⟨0, hw⟩ : W) = ⟨0, Finset.mem_singleton_self 0⟩ := rfl
      dsimp [d]; omega

/-- Every path graph `pathGraph n` (`2 ≤ n`) is perfectness-resolvable. -/
theorem isPerfectnessResolvable_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsPerfectnessResolvable (pathGraph n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨{(0 : Fin n)}, ⟨?_, ?_⟩, isCompletenessResolvingSet_pathGraph_zero hn⟩
  · simpa using isMetricGenerator_pathGraph_zero hn
  · rw [Finset.card_singleton, metricDim_pathGraph hn]

/-- Any nontrivial finite graph isomorphic to a path graph is perfectness-resolvable. -/
theorem isPerfectnessResolvable_of_iso_pathGraph {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (h : Nonempty (G ≃g pathGraph (Fintype.card V))) :
    IsPerfectnessResolvable G := by
  obtain ⟨f⟩ := h
  exact (iso_isPerfectnessResolvable_iff f).mp
    (isPerfectnessResolvable_pathGraph Fintype.one_lt_card)

private lemma isKMCompletenessResolvingSet_univ_erase_of_isUniversal {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {u : V} (hu : G.IsUniversal u) :
    IsKMCompletenessResolvingSet G (Fintype.card V - 1) 1 (Finset.univ.erase u) := by
  let W : Finset V := Finset.univ.erase u
  have hconn : G.Connected := Connected.of_isUniversal hu
  have hWne : W.Nonempty :=
    let ⟨w, hw⟩ := exists_ne u; ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
  have hWnu : W ≠ Finset.univ := fun h ↦
    Finset.notMem_erase u Finset.univ (by change u ∈ W; rw [h]; exact Finset.mem_univ u)
  have hWcard : W.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hnot_mem : ∀ v ∉ W, v = u := fun v hv ↦ by
    by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
  have hrad : distRadius G W = 1 := by
    refine le_antisymm (distRadius_le_iff.mpr fun w hw v hv ↦ ?_) ?_
    · have hwu : w ≠ u := Finset.ne_of_mem_erase hw
      rw [hnot_mem v hv]; exact (dist_eq_one_iff_adj.mpr (hu hwu.symm).symm).le
    · obtain ⟨w, hw⟩ := hWne; have hwu : w ≠ u := Finset.ne_of_mem_erase hw
      exact (dist_eq_one_iff_adj.mpr (hu hwu.symm).symm) ▸
        dist_le_distRadius hw (Finset.notMem_erase u Finset.univ)
  refine ⟨(connected_isCompletenessResolvingSet_iff hconn).mpr ⟨hWne, hWnu, ?_⟩, hWcard, hrad⟩
  constructor
  · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ _
    exact Subtype.ext ((hnot_mem v₁ hv₁).trans (hnot_mem v₂ hv₂).symm)
  · intro y
    refine ⟨⟨u, Finset.notMem_erase u Finset.univ⟩, ?_⟩
    ext ⟨w, hw⟩
    have h1 : 1 ≤ (y ⟨w, hw⟩).1 := (y ⟨w, hw⟩).2.1
    have h2 : (y ⟨w, hw⟩).1 ≤ 1 := le_trans (y ⟨w, hw⟩).2.2 hrad.le
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    simp only [distCodeVec_apply_val, dist_eq_one_iff_adj.mpr (hu hwu.symm).symm]
    omega

/-- A nontrivial finite graph `G` with a universal vertex admits a metric basis that is also a
`(k, 1)`-completeness-resolving set if and only if `G = ⊤`. -/
theorem exists_isMetricBasis_and_isKM_one_right_iff_eq_top {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hu : ∃ u : V, G.IsUniversal u) :
    (∃ W : Finset V, IsMetricBasis G W ∧ ∃ k : ℕ, IsKMCompletenessResolvingSet G k 1 W) ↔
      G = ⊤ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, ⟨_, hcard⟩, k, hkm⟩
    have hverts := hkm.card_verts
    rw [one_pow] at hverts
    have hdim : G.metricDim = Fintype.card V - 1 := by rw [← hcard, hkm.2.1]; omega
    exact (metricDim_eq_card_sub_one_iff_eq_top hkm.1.connected).mp hdim
  · rintro rfl
    classical
    obtain ⟨u, hu'⟩ := hu
    have hkm := isKMCompletenessResolvingSet_univ_erase_of_isUniversal hu'
    have hdim : (⊤ : SimpleGraph V).metricDim = Fintype.card V - 1 :=
      (metricDim_eq_card_sub_one_iff_eq_top hkm.1.connected).mpr rfl
    refine ⟨Finset.univ.erase u, ⟨hkm.1.isMetricGenerator, ?_⟩, Fintype.card V - 1, hkm⟩
    rw [hkm.2.1, hdim]

/-- Every nontrivial finite complete graph is perfectness-resolvable. -/
theorem isPerfectnessResolvable_top {V : Type*} [Fintype V] [Nontrivial V] :
    IsPerfectnessResolvable (⊤ : SimpleGraph V) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  have hu : (⊤ : SimpleGraph V).IsUniversal u := fun _ hne ↦ hne
  obtain ⟨W, hbasis, _, hkm⟩ :=
    (exists_isMetricBasis_and_isKM_one_right_iff_eq_top ⟨u, hu⟩).mpr rfl
  exact ⟨W, hbasis, hkm.1⟩

/-- `pathGraph 3` admits a universal vertex (`1`), is perfectness-resolvable, and is not complete
(`pathGraph 3 ≠ ⊤`), refuting the necessity of completeness in $\mathcal{K}$. -/
theorem exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph :
    ∃ u : Fin 3, (pathGraph 3).IsUniversal u ∧
      IsPerfectnessResolvable (pathGraph 3) ∧ (pathGraph 3) ≠ ⊤ := by
  refine ⟨1, ?_, isPerfectnessResolvable_pathGraph_three, ?_⟩
  · intro w hw
    fin_cases w <;> simp_all [pathGraph_adj]
  · intro htop
    have hadj : (pathGraph 3).Adj 0 2 := by rw [htop]; decide
    revert hadj; decide

/-- `circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))` belongs to `familyB 2`,
admits a universal vertex (`.inr (fun _ ↦ 0)`), is perfectness-resolvable, is not complete, and
is not isomorphic to `pathGraph 6`. -/
theorem exists_isUniversal_isPerfectnessResolvable_ne_top_familyB :
    circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2)) ∈ familyB 2 ∧
      (∃ u : Fin 2 ⊕ (Fin 2 → Fin 2),
        (circGraph (⊤ : SimpleGraph (Fin 2))
          (⊤ : SimpleGraph (Fin 2 → Fin 2))).IsUniversal u) ∧
      IsPerfectnessResolvable
        (circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))) ∧
      circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2)) ≠ ⊤ ∧
      ¬ Nonempty
        (circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2)) ≃g
          pathGraph 6) := by
  let H := circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))
  have hmem : H ∈ familyB 2 := circGraph_top_top_mem_familyB 2
  have hdiam : H.diam = 2 := diam_circGraph_top_top (by decide : 1 ≤ 2)
  have hperf : IsPerfectnessResolvable H :=
    isPerfectnessResolvable_familyB_two (by decide) hmem hdiam
  refine ⟨hmem, ⟨.inr (fun _ ↦ 0), fun w hw ↦ ?_⟩, hperf, ?_, ?_⟩
  · rcases w with i | y
    · simp
    · have hne : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ y := fun h ↦ hw (congrArg Sum.inr h)
      simpa [H] using hne
  · intro htop
    have hadj : (circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))).Adj
        (.inl 0) (.inr (fun _ ↦ 1)) := by rw [htop]; decide
    simp at hadj
  · rintro ⟨f⟩
    let u₀ : Fin 2 ⊕ (Fin 2 → Fin 2) := .inr (fun _ ↦ 0)
    let v₁ : Fin 2 ⊕ (Fin 2 → Fin 2) := .inl 0
    let v₂ : Fin 2 ⊕ (Fin 2 → Fin 2) := .inl 1
    let v₃ : Fin 2 ⊕ (Fin 2 → Fin 2) := .inr ![0, 1]
    have ha₁ : (pathGraph 6).Adj (f u₀) (f v₁) := f.map_rel_iff.mpr (by simp [u₀, v₁])
    have ha₂ : (pathGraph 6).Adj (f u₀) (f v₂) := f.map_rel_iff.mpr (by simp [u₀, v₂])
    have ha₃ : (pathGraph 6).Adj (f u₀) (f v₃) :=
      f.map_rel_iff.mpr (by
        simp only [u₀, v₃, circGraph_adj_inr_inr, top_adj]
        intro heq; have := congrFun heq 1; simp at this)
    have h12 : (f v₁).val ≠ (f v₂).val := fun h ↦ by
      have := f.injective (Fin.ext h); simp [v₁, v₂] at this
    have h13 : (f v₁).val ≠ (f v₃).val := fun h ↦ by
      have := f.injective (Fin.ext h); simp [v₁, v₃] at this
    have h23 : (f v₂).val ≠ (f v₃).val := fun h ↦ by
      have := f.injective (Fin.ext h); simp [v₂, v₃] at this
    rw [pathGraph_adj] at ha₁ ha₂ ha₃
    omega

/-- A nontrivial finite graph `G` with a universal vertex is perfectness-resolvable if and only
if `G = ⊤`, `G` is isomorphic to `pathGraph 3`, or `G` is isomorphic to a graph in `familyB k`
(`k ≥ 2`) admitting a universal vertex. -/
theorem isPerfectnessResolvable_and_has_universal_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hu : ∃ u : V, G.IsUniversal u) :
    IsPerfectnessResolvable G ↔
      G = ⊤ ∨ Nonempty (G ≃g pathGraph 3) ∨
        ∃ k ≥ 2, ∃ H ∈ familyB k, (∃ v, H.IsUniversal v) ∧ Nonempty (G ≃g H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, ⟨_, hcard⟩, hcrs⟩
    obtain ⟨k, m, hkm⟩ := isCompletenessResolvingSet_iff_exists_km.mp hcrs
    have hk_pos := hkm.pos_k; have hm_pos := hkm.pos_m
    have hdim : G.metricDim = k := hcard.symm.trans hkm.2.1
    obtain ⟨u, hu'⟩ := hu
    have hdiam : G.diam ≤ 2 := diam_le_two_of_isUniversal hu'
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · obtain ⟨hVcard, ⟨f⟩⟩ := isKMCompletenessResolvable_one_left_iff.mp ⟨W, hkm⟩
      have hconnP : (pathGraph (m + 1)).Connected := connected_pathGraph.mpr (by omega)
      have : Nonempty (Fin (m + 1)) := ⟨0⟩
      have hd : (pathGraph (m + 1)).dist 0 ⟨m, Nat.lt_succ_self m⟩ = m := by
        rw [dist_pathGraph]; simp
      have hm_le_diam : m ≤ (pathGraph (m + 1)).diam :=
        hd.symm.trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp hconnP))
      rw [← iso_diam_eq f] at hm_le_diam
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · exact .inl ((metricDim_eq_card_sub_one_iff_eq_top hkm.1.connected).mp (by omega))
      · exact .inr (.inl ⟨f⟩)
    · rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · obtain ⟨hVcard, _⟩ := isKMCompletenessResolvable_one_right_iff.mp ⟨W, hkm⟩
        exact .inl ((metricDim_eq_card_sub_one_iff_eq_top hkm.1.connected).mp (by omega))
      · rcases eq_two_or_three_of_isKMCompletenessResolvable hk2 hm2 ⟨W, hkm⟩ with rfl | rfl
        · obtain ⟨H, hH, ⟨f⟩⟩ := (isKMCompletenessResolvable_two_iff_mem_familyB hk2).mp ⟨W, hkm⟩
          have hv : H.IsUniversal (f u) := fun w hw ↦ by
            have hne : u ≠ f.symm w := fun h ↦ hw (by rw [h, f.apply_symm_apply])
            simpa using f.map_rel_iff.mpr (hu' hne)
          exact .inr (.inr ⟨k, hk2, H, hH, ⟨f u, hv⟩, ⟨f⟩⟩)
        · obtain ⟨H, hH, ⟨f⟩⟩ :=
            (isKMCompletenessResolvable_three_iff_mem_familyC hk2).mp ⟨W, hkm⟩
          have hHdiam : H.diam ≤ 2 := (iso_diam_eq f).symm.trans_le hdiam
          rcases diam_mem_familyC (by omega) hH with h3 | h4 | h5 <;> omega
  · rintro (rfl | hpath | ⟨k, hk2, H, hH, ⟨v, hv⟩, ⟨f⟩⟩)
    · exact isPerfectnessResolvable_top
    · obtain ⟨f⟩ := hpath
      exact (iso_isPerfectnessResolvable_iff f).mp isPerfectnessResolvable_pathGraph_three
    · have hHle : H.diam ≤ 2 := diam_le_two_of_isUniversal hv
      have hHdiam : H.diam = 2 := by
        rcases diam_mem_familyB (by omega) hH with h2 | h3 <;> omega
      exact (iso_isPerfectnessResolvable_iff f).mp
        (isPerfectnessResolvable_familyB_two (by omega) hH hHdiam)

end ObservationThree

/-! ### 4. Proposition 5.4: Diameter Criteria for $\mathcal{B}_k$ and $\mathcal{C}_k$ -/

section DiameterCriteria

/-- Every graph in `familyB k` (`1 ≤ k`) of diameter `2` is perfectness-resolvable. -/
theorem isPerfectnessResolvable_of_mem_familyB_of_diam_eq_two {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) (hdiam : H.diam = 2) :
    IsPerfectnessResolvable H :=
  isPerfectnessResolvable_familyB_two hk hH hdiam

/-- Every graph in `familyC k` (`1 ≤ k`) of diameter `3` is perfectness-resolvable. -/
theorem isPerfectnessResolvable_of_mem_familyC_of_diam_eq_three {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) (hdiam : H.diam = 3) :
    IsPerfectnessResolvable H :=
  isPerfectnessResolvable_familyC_three hk hH hdiam

end DiameterCriteria

end Papers.arxiv_2101_02838
