module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# General Degree Lower Bounds for Spum and Sum-Diameter

Formalization of Lemma 2.5, Remark 7.8, Theorem 7.7, and Theorem 7.9 of Rupert Li,
*"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `sumLabeling_degree_lower_bound_and_equality`: core bound and `[a₁, 2a₁] ⊆ S` equality lemma
- `sumDiameter_ge_degree_bound` (Theorem 7.7) and `spum_ge_degree_bound`
- `mem_Icc_of_sumLabeling_range_eq` (Lemma 2.5 and Remark 7.8)
- `integralSumLabeling_degree_lower_bound`, `integralSumDiameter_ge_degree_bound` (Theorem 7.9),
  and `ispum_ge_degree_bound`
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

private lemma max_of_subset_ge_min_add_card {S F : Finset ℤ} (hFS : F ⊆ S) (hF : F.Nonempty)
    (a : ℤ) (hal : ∀ x ∈ S, a ≤ x) :
    a + (F.card : ℤ) - 1 ≤ F.max' hF := by
  have hsub : F ⊆ Finset.Icc a (F.max' hF) :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨hal x (hFS hx), F.le_max' x hx⟩
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have ha_le : a ≤ F.max' hF := hal _ (hFS (F.max'_mem hF))
  have hcast : ((F.max' hF + 1 - a).toNat : ℤ) = F.max' hF + 1 - a :=
    Int.toNat_of_nonneg (by omega)
  omega

/-- **Core lower bound (`Theorem 7.7` & `Lemma 2.5` / `Remark 7.8`)**:
For any graph `G` without isolated vertices (`[Nonempty V]`, `n = Fintype.card V`) and any positive
sum labeling `L` inducing `G` (with vertex labels `S = vertexLabels e`, `a₁ = S.min'`):
1. `2 * n - (Δ - δ) - 2 ≤ labelRange L` (`Theorem 7.7`);
2. if `labelRange L = 2 * n - (Δ - δ) - 2`, then `Finset.Icc a₁ (2 * a₁) ⊆ S` (`Lemma 2.5`/`7.8`).
-/
theorem sumLabeling_degree_lower_bound_and_equality {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) :
    let S := vertexLabels e
    have hS : S.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    (2 * (Fintype.card V : ℤ) - ((G.maxDegree : ℤ) - (G.minDegree : ℤ)) - 2 ≤ labelRange L) ∧
      ((labelRange L : ℤ) =
        2 * (Fintype.card V : ℤ) - ((G.maxDegree : ℤ) - (G.minDegree : ℤ)) - 2 →
        Finset.Icc (S.min' hS) (2 * S.min' hS) ⊆ S) := by
  classical
  intro S hS
  obtain ⟨hp', k', _, e', he'⟩ := filter_ge_min_vertexLabel hp e
  let L' := L.filter ((vertexLabels e).min' hS ≤ ·)
  have hS_eq : vertexLabels e' = S := by
    ext x
    rw [vertexLabels_def, Finset.mem_image]
    constructor
    · rintro ⟨v, _, rfl⟩
      rw [he' v]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    · intro hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨v, Finset.mem_univ v, he' v⟩
  have hL'_sub : L' ⊆ L := Finset.filter_subset _ _
  have hL' : L'.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨_, Finset.mem_filter.mpr ⟨(e (Sum.inl v)).2,
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩⟩
  have hrange_le : labelRange L' ≤ labelRange L := labelRange_mono hL' hL'_sub
  let a₁ := S.min' hS
  let aₙ := S.max' hS
  have ha₁_mem : a₁ ∈ S := S.min'_mem hS
  have haₙ_mem : aₙ ∈ S := S.max'_mem hS
  have ha₁_pos : 0 < a₁ :=
    hp' a₁ (Finset.mem_filter.mpr ⟨vertexLabels_subset e ha₁_mem, le_rfl⟩)
  have hSL' : S ⊆ L' := hS_eq ▸ vertexLabels_subset e'
  have hcardS : S.card = Fintype.card V := card_vertexLabels e
  obtain ⟨v₁, _, hv₁⟩ :=
    Finset.mem_image.mp (hS_eq.symm ▸ ha₁_mem : a₁ ∈ vertexLabels e')
  obtain ⟨vₙ, _, hvₙ⟩ :=
    Finset.mem_image.mp (hS_eq.symm ▸ haₙ_mem : aₙ ∈ vertexLabels e')
  have hδ_pos : 1 ≤ G.minDegree := minDegree_pos_of_no_isolated G hno
  let S₁ := S ∩ Finset.Icc a₁ (2 * a₁)
  let S₂ := S \ Finset.Icc a₁ (2 * a₁)
  let S₃ := S₂.image (· - a₁)
  let T := Finset.Icc a₁ aₙ \ S
  have hS₁_sub : S₁ ⊆ Finset.Icc a₁ (2 * a₁) := Finset.inter_subset_right
  have hS₁_card_le : (S₁.card : ℤ) ≤ a₁ + 1 := by
    have hc := Finset.card_le_card hS₁_sub
    rw [Int.card_Icc] at hc
    have hcast : ((2 * a₁ + 1 - a₁).toNat : ℤ) = 2 * a₁ + 1 - a₁ :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hS₂_card : (S₂.card : ℤ) = (Fintype.card V : ℤ) - S₁.card := by
    have hc := Finset.card_sdiff_add_card_inter S (Finset.Icc a₁ (2 * a₁))
    zify at hc hcardS ⊢
    linarith
  have hS₃_card : S₃.card = S₂.card :=
    Finset.card_image_of_injective _ (fun x y h ↦ by omega)
  have hS₃_sub_Icc : S₃ ⊆ Finset.Icc (a₁ + 1) (aₙ - a₁) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hx_not_Icc : x ∉ Finset.Icc a₁ (2 * a₁) := (Finset.mem_sdiff.mp hx).2
    have hx_ge : a₁ ≤ x := S.min'_le x hxS
    have hx_le : x ≤ aₙ := S.le_max' x hxS
    have hx_gt : 2 * a₁ < x := by
      by_contra hle
      exact hx_not_Icc (Finset.mem_Icc.mpr ⟨hx_ge, by omega⟩)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₃_sub_interval : S₃ ⊆ Finset.Icc a₁ aₙ := by
    intro y hy
    have := Finset.mem_Icc.mp (hS₃_sub_Icc hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₃_split : S₃.card = (S₃ ∩ S).card + (S₃ ∩ T).card := by
    have hunion : S₃ ∩ S ∪ S₃ ∩ T = S₃ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_sdiff]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · intro hy
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hy, hyS⟩
        · exact Or.inr ⟨hy, hS₃_sub_interval hy, hyS⟩
    have hdisj : Disjoint (S₃ ∩ S) (S₃ ∩ T) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy₂).2).2 (Finset.mem_inter.mp hy₁).2
    calc S₃.card = (S₃ ∩ S ∪ S₃ ∩ T).card := congrArg Finset.card hunion.symm
      _ = (S₃ ∩ S).card + (S₃ ∩ T).card := Finset.card_union_of_disjoint hdisj
  have hv₁_adj_of_mem : ∀ y ∈ S₃ ∩ S, ∃ w : V, G.Adj v₁ w ∧ (e' (Sum.inl w)).1 = y := by
    intro y hy
    obtain ⟨hy₃, hyS⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hx₂, hxEq⟩ := Finset.mem_image.mp hy₃
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx₂).1
    have hyIcc := Finset.mem_Icc.mp (hS₃_sub_Icc hy₃)
    have hne : a₁ ≠ y := by omega
    have hsum : a₁ + y ∈ L' := by
      have : a₁ + y = x := by omega
      rw [this]; exact hSL' hxS
    obtain ⟨w, _, hw⟩ :=
      Finset.mem_image.mp (hS_eq.symm ▸ hyS : y ∈ vertexLabels e')
    have hadjL' : (inducedSumGraph L').Adj (e' (Sum.inl v₁)) (e' (Sum.inl w)) := by
      rw [inducedSumGraph_adj, hv₁, hw]; exact ⟨hne, hsum⟩
    have hadjG : G.Adj v₁ w := addIsolated_adj_inl_inl.mp (e'.map_adj_iff.mp hadjL')
    exact ⟨w, hadjG, hw⟩
  have hS₃S_le_deg : (S₃ ∩ S).card ≤ G.degree v₁ := by
    have himg : S₃ ∩ S ⊆ (G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1) := by
      intro y hy
      obtain ⟨w, hadj, hw⟩ := hv₁_adj_of_mem y hy
      exact Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v₁ w).mpr hadj, hw⟩
    calc (S₃ ∩ S).card ≤ ((G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1)).card :=
          Finset.card_le_card himg
      _ ≤ (G.neighborFinset v₁).card := Finset.card_image_le
      _ = G.degree v₁ := G.card_neighborFinset_eq_degree v₁
  have hS₃S_le_Δ : (S₃ ∩ S).card ≤ G.maxDegree :=
    hS₃S_le_deg.trans (G.degree_le_maxDegree v₁)
  have ha₁_le_aₙ : a₁ ≤ aₙ := S.min'_le aₙ haₙ_mem
  have hT_card : (T.card : ℤ) = (aₙ - a₁ + 1) - Fintype.card V := by
    have hS_sub : S ⊆ Finset.Icc a₁ aₙ :=
      fun x hx ↦ Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hc := Finset.card_sdiff_add_card_eq_card hS_sub
    rw [Int.card_Icc] at hc
    have hcast : ((aₙ + 1 - a₁).toNat : ℤ) = aₙ + 1 - a₁ := Int.toNat_of_nonneg (by omega)
    zify at hc hcardS
    linarith
  have hS₃T_le_T : (S₃ ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have hvₙ_deg : G.minDegree ≤ (G.neighborFinset vₙ).card := by
    rw [G.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree vₙ
  let Nₙ : Finset ℤ := (G.neighborFinset vₙ).image (fun w ↦ (e' (Sum.inl w)).1)
  have hNₙ_card : Nₙ.card = (G.neighborFinset vₙ).card := by
    refine Finset.card_image_of_injective _ fun u w h ↦ ?_
    exact Sum.inl.inj (e'.injective (Subtype.ext h))
  have hNₙ_sub : Nₙ ⊆ S := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← hS_eq]
    exact Finset.mem_image_of_mem (fun w ↦ (e' (Sum.inl w)).1) (Finset.mem_univ w)
  have hNₙ_ne : Nₙ.Nonempty := by
    rw [← Finset.card_pos, hNₙ_card]; omega
  let y_max := Nₙ.max' hNₙ_ne
  have hy_max_mem : y_max ∈ Nₙ := Nₙ.max'_mem hNₙ_ne
  obtain ⟨w_max, hw_max_N, hw_max_eq⟩ := Finset.mem_image.mp hy_max_mem
  have hsum_max_mem : aₙ + y_max ∈ L' := by
    have hadjG : G.Adj vₙ w_max := (G.mem_neighborFinset vₙ w_max).mp hw_max_N
    have hadjL' := e'.map_adj_iff.mpr (SimpleGraph.sum_adj_inl.mpr hadjG)
    rw [inducedSumGraph_adj, hvₙ, hw_max_eq] at hadjL'
    exact hadjL'.2
  have hmaxL'_ge : aₙ + y_max ≤ L'.max' hL' := L'.le_max' _ hsum_max_mem
  have hminL'_eq : L'.min' hL' = a₁ := by
    refine le_antisymm ?_ (Finset.le_min' L' hL' _ fun x hx ↦ (Finset.mem_filter.mp hx).2)
    exact L'.min'_le _ (hSL' ha₁_mem)
  have hrangeL'_ge : aₙ + y_max - a₁ ≤ (labelRange L' : ℤ) := by
    rw [intCast_labelRange hL', hminL'_eq]; linarith
  have hy_max_ge : a₁ + (G.minDegree : ℤ) - 1 ≤ y_max := by
    have h1 := max_of_subset_ge_min_add_card hNₙ_sub hNₙ_ne a₁ (fun x hx ↦ S.min'_le x hx)
    have h2 : (G.minDegree : ℤ) ≤ Nₙ.card := by zify at hvₙ_deg hNₙ_card ⊢; omega
    linarith
  have h_not_adj_y_max : ¬ G.Adj v₁ vₙ → a₁ + (G.minDegree : ℤ) ≤ y_max := by
    intro hnot
    have ha₁_not_N : a₁ ∉ Nₙ := by
      intro hmem
      obtain ⟨w, hwN, hw⟩ := Finset.mem_image.mp hmem
      have : e' (Sum.inl w) = e' (Sum.inl v₁) := Subtype.ext (by rw [hw, hv₁])
      have hweq : w = v₁ := Sum.inl.inj (e'.injective this)
      rw [hweq] at hwN
      exact hnot ((G.mem_neighborFinset vₙ v₁).mp hwN).symm
    let Nₙ' := insert a₁ Nₙ
    have hNₙ'_sub : Nₙ' ⊆ S := Finset.insert_subset_iff.mpr ⟨ha₁_mem, hNₙ_sub⟩
    have hNₙ'_ne : Nₙ'.Nonempty := ⟨a₁, Finset.mem_insert_self _ _⟩
    have hNₙ'_card : Nₙ'.card = Nₙ.card + 1 := Finset.card_insert_of_notMem ha₁_not_N
    have hmax'_eq : Nₙ'.max' hNₙ'_ne = y_max := by
      refine le_antisymm ?_ (Finset.le_max' Nₙ' _ (Finset.mem_insert_of_mem hy_max_mem))
      refine Finset.max'_le Nₙ' hNₙ'_ne _ fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact S.min'_le _ (hNₙ_sub hy_max_mem)
      · exact Nₙ.le_max' x hxN
    have h1 := max_of_subset_ge_min_add_card hNₙ'_sub hNₙ'_ne a₁ (fun x hx ↦ S.min'_le x hx)
    rw [hmax'_eq, hNₙ'_card] at h1
    have h2 : (G.minDegree : ℤ) ≤ Nₙ.card := by zify at hvₙ_deg hNₙ_card ⊢; omega
    push_cast at h1
    linarith
  have hbound_of_S₁ : ∀ B : ℤ, (S₁.card : ℤ) ≤ B →
      (2 * (Fintype.card V : ℤ) - ((G.maxDegree : ℤ) - (G.minDegree : ℤ)) - 2) +
        (a₁ + 1 - B) ≤ labelRange L' := by
    intro B hB
    by_cases hfull : (S₃ ∩ S).card = G.maxDegree
    · have hv₁_not_vₙ : ¬ G.Adj v₁ vₙ := by
        intro hadj
        have hmem_N₁ : aₙ ∈ (G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1) :=
          Finset.mem_image.mpr ⟨vₙ, (G.mem_neighborFinset v₁ vₙ).mpr hadj, hvₙ⟩
        have hdisj : aₙ ∉ S₃ ∩ S := by
          intro hmem
          have := Finset.mem_Icc.mp (hS₃_sub_Icc (Finset.mem_inter.mp hmem).1)
          omega
        have himg_sub : S₃ ∩ S ⊆ (G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1) := by
          intro y hy
          obtain ⟨w, hadj', hw⟩ := hv₁_adj_of_mem y hy
          exact Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v₁ w).mpr hadj', hw⟩
        have hssub : S₃ ∩ S ⊂ (G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq ↦ hdisj (heq ▸ hmem_N₁)⟩
        have hlt := Finset.card_lt_card hssub
        have hcard_le : ((G.neighborFinset v₁).image (fun w ↦ (e' (Sum.inl w)).1)).card ≤
            G.maxDegree :=
          Finset.card_image_le.trans
            ((G.card_neighborFinset_eq_degree v₁).symm ▸ G.degree_le_maxDegree v₁)
        omega
      have hy_ge := h_not_adj_y_max hv₁_not_vₙ
      have hT_ge : (Fintype.card V : ℤ) - B - G.maxDegree ≤ T.card := by
        zify at hS₃_split hS₃_card hS₃T_le_T ⊢
        linarith
      have haₙ_ge : 2 * (Fintype.card V : ℤ) - G.maxDegree - B + a₁ - 1 ≤ aₙ := by
        linarith
      linarith
    · have hlt_Δ : ((S₃ ∩ S).card : ℤ) ≤ G.maxDegree - 1 := by
        zify at hS₃S_le_Δ hfull ⊢; omega
      have hT_ge : (Fintype.card V : ℤ) - B - (G.maxDegree - 1) ≤ T.card := by
        zify at hS₃_split hS₃_card hS₃T_le_T ⊢
        linarith
      have haₙ_ge : 2 * (Fintype.card V : ℤ) - G.maxDegree - B + a₁ ≤ aₙ := by
        linarith
      linarith
  have hpart1 : 2 * (Fintype.card V : ℤ) - ((G.maxDegree : ℤ) - (G.minDegree : ℤ)) - 2 ≤
      labelRange L := by
    have h := hbound_of_S₁ (a₁ + 1) hS₁_card_le
    have : (labelRange L' : ℤ) ≤ labelRange L := by exact_mod_cast hrange_le
    linarith
  refine ⟨hpart1, fun hEq ↦ ?_⟩
  by_contra hnot
  have hssub : S₁ ⊂ Finset.Icc a₁ (2 * a₁) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, fun heq ↦ hnot ?_⟩
    rw [← heq]
    exact Finset.inter_subset_left
  have hlt := Finset.card_lt_card hssub
  rw [Int.card_Icc] at hlt
  have hcast : ((2 * a₁ + 1 - a₁).toNat : ℤ) = 2 * a₁ + 1 - a₁ :=
    Int.toNat_of_nonneg (by omega)
  have hS₁_lt : (S₁.card : ℤ) ≤ a₁ := by omega
  have h := hbound_of_S₁ a₁ hS₁_lt
  have : (labelRange L' : ℤ) ≤ labelRange L := by exact_mod_cast hrange_le
  linarith

/-- **Theorem 7.7** (`lemma: uspum lower bound degrees`): for any finite nonempty graph `G`
without isolated vertices, `2 * n - (Δ - δ) - 2 ≤ sumDiameter G`. -/
theorem sumDiameter_ge_degree_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v) :
    2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2 ≤ sumDiameter G := by
  refine le_sumDiameter_of_forall fun L ⟨hp, k, ⟨e⟩⟩ ↦ ?_
  have h := (sumLabeling_degree_lower_bound_and_equality G hno hp e).1
  omega

/-- `spum G ≥ 2 * n - (Δ - δ) - 2` (`[Singla et al. 2021, Theorem 2.1]`). -/
theorem spum_ge_degree_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v) :
    2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2 ≤ spum G :=
  (sumDiameter_ge_degree_bound G hno).trans (sumDiameter_le_spum G)

/-- **Lemma 2.5 and Remark 7.8**: if a positive sum labeling `L` of a graph `G` without isolated
vertices attains `labelRange L = 2 * n - (Δ - δ) - 2`, then `[a₁, 2 * a₁] ⊆ S`. -/
theorem mem_Icc_of_sumLabeling_range_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L)
    (hEq : labelRange L = 2 * Fintype.card V - (G.maxDegree - G.minDegree) - 2) :
    have hS : (vertexLabels e).Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    Finset.Icc ((vertexLabels e).min' hS) (2 * (vertexLabels e).min' hS) ⊆ vertexLabels e := by
  intro hS
  have h2 := (sumLabeling_degree_lower_bound_and_equality G hno hp e).2
  apply h2
  have hδΔ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hδ_pos : 1 ≤ G.minDegree := minDegree_pos_of_no_isolated G hno
  have hΔ_lt : G.maxDegree < Fintype.card V := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact G.degree_lt_card_verts v
  have hcard2 : 2 ≤ Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 1 ≤ G.degree v := hδ_pos.trans (G.minDegree_le_degree v)
    have hlt := G.degree_lt_card_verts v
    omega
  omega

private def negIso (L : Finset ℤ) :
    inducedSumGraph L ≃g inducedSumGraph (L.image (-·)) where
  toFun x := ⟨-x.1, Finset.mem_image_of_mem _ x.2⟩
  invFun y := ⟨-y.1, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := Subtype.ext (neg_neg y.1)
  map_rel_iff' {u v} := by
    simp only [inducedSumGraph_adj, Equiv.coe_fn_mk, ne_eq, neg_inj]
    constructor
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, ?_⟩
      obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hmem
      have : u.1 + v.1 = w := by linarith
      exact this ▸ hw
    · rintro ⟨hne, hmem⟩
      refine ⟨hne, ?_⟩
      rw [← neg_add]
      exact Finset.mem_image_of_mem _ hmem

private lemma filter_pos_of_vertexLabels_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L)
    (hall : ∀ x ∈ vertexLabels e, 0 < x) :
    let L' := L.filter (0 < ·)
    IsPositiveLabels L' ∧ ∃ k' ≤ k, Nonempty (addIsolated G k' ≃g inducedSumGraph L') := by
  classical
  intro L'
  have hSL : vertexLabels e ⊆ L := vertexLabels_subset e
  have hSL' : vertexLabels e ⊆ L' := fun x hx ↦ Finset.mem_filter.mpr ⟨hSL hx, hall x hx⟩
  refine ⟨fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
  let remFin := (Finset.univ : Finset (Fin k)).filter (fun i ↦ 0 < (e (Sum.inr i)).1)
  let k' := remFin.card
  have hk' : k' ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  let eqRem := remFin.equivFin
  let fFun : V ⊕ Fin k' → L' := Sum.elim
    (fun v ↦ ⟨(e (Sum.inl v)).1, hSL' (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩)
    (fun j ↦ ⟨(e (Sum.inr (eqRem.symm j).1)).1,
      Finset.mem_filter.mpr ⟨(e (Sum.inr _)).2, (Finset.mem_filter.mp (eqRem.symm j).2).2⟩⟩)
  have hf_inj : Function.Injective fFun := by
    rintro (u | j₁) (v | j₂) hEq
    · have hval : (fFun (Sum.inl u)).1 = (fFun (Sum.inl v)).1 := congrArg Subtype.val hEq
      exact congrArg Sum.inl (Sum.inl.inj (e.injective (Subtype.ext hval)))
    · have hval : (fFun (Sum.inl u)).1 = (fFun (Sum.inr j₂)).1 := congrArg Subtype.val hEq
      exact absurd (e.injective (Subtype.ext hval)) Sum.inl_ne_inr
    · have hval : (fFun (Sum.inr j₁)).1 = (fFun (Sum.inl v)).1 := congrArg Subtype.val hEq
      exact absurd (e.injective (Subtype.ext hval)) Sum.inr_ne_inl
    · have hval : (fFun (Sum.inr j₁)).1 = (fFun (Sum.inr j₂)).1 := congrArg Subtype.val hEq
      have := Sum.inr.inj (e.injective (Subtype.ext hval))
      exact congrArg Sum.inr (eqRem.symm.injective (Subtype.ext this))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨x, hx⟩
    obtain ⟨hxL, hxpos⟩ := Finset.mem_filter.mp hx
    obtain ⟨w, hw⟩ := e.toEquiv.surjective ⟨x, hxL⟩
    rcases w with v | i
    · have hval : (e (Sum.inl v)).1 = x := congrArg Subtype.val hw
      exact ⟨Sum.inl v, Subtype.ext hval⟩
    · have hval : (e (Sum.inr i)).1 = x := congrArg Subtype.val hw
      have hi : i ∈ remFin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hval ▸ hxpos⟩
      refine ⟨Sum.inr (eqRem ⟨i, hi⟩), Subtype.ext ?_⟩
      dsimp [fFun]; rw [eqRem.symm_apply_apply]; exact hval
  let eqv := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  have heqv_inl : ∀ v : V, (eqv (Sum.inl v)).1 = (e (Sum.inl v)).1 := fun _ ↦ rfl
  have heqv_inr : ∀ j : Fin k', (eqv (Sum.inr j)).1 = (e (Sum.inr (eqRem.symm j).1)).1 :=
    fun _ ↦ rfl
  have hadj : ∀ a b : V ⊕ Fin k',
      (inducedSumGraph L').Adj (eqv a) (eqv b) ↔ (addIsolated G k').Adj a b := by
    rintro (u | j₁) (v | j₂)
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inl, addIsolated_adj_inl_inl]
      have he_adj : (inducedSumGraph L).Adj (e (Sum.inl u)) (e (Sum.inl v)) ↔ G.Adj u v := by
        simpa only [addIsolated_adj_inl_inl] using e.map_adj_iff (v := Sum.inl u) (w := Sum.inl v)
      rw [← he_adj, inducedSumGraph_adj]
      constructor
      · rintro ⟨hne, hmem⟩; exact ⟨hne, (Finset.mem_filter.mp hmem).1⟩
      · rintro ⟨hne, hmem⟩
        refine ⟨hne, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
        have hu := hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        have hv := hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        linarith
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inr]
      simp only [addIsolated_adj_inl_inr, iff_false, not_and]
      intro hne hmem
      have hadj'' := e.map_adj_iff.mp (⟨hne, (Finset.mem_filter.mp hmem).1⟩ :
        (inducedSumGraph L).Adj (e (Sum.inl u)) (e (Sum.inr (eqRem.symm j₂).1)))
      exact addIsolated_adj_inl_inr hadj''
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inl]
      simp only [addIsolated_adj_inr_inl, iff_false, not_and]
      intro hne hmem
      have hadj'' := e.map_adj_iff.mp (⟨hne, (Finset.mem_filter.mp hmem).1⟩ :
        (inducedSumGraph L).Adj (e (Sum.inr (eqRem.symm j₁).1)) (e (Sum.inl v)))
      exact addIsolated_adj_inr_inl hadj''
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inr]
      simp only [addIsolated_adj_inr_inr, iff_false, not_and]
      intro hne hmem
      have hadj'' := e.map_adj_iff.mp (⟨hne, (Finset.mem_filter.mp hmem).1⟩ :
        (inducedSumGraph L).Adj (e (Sum.inr (eqRem.symm j₁).1))
          (e (Sum.inr (eqRem.symm j₂).1)))
      exact addIsolated_adj_inr_inr hadj''
  exact ⟨k', hk', ⟨⟨eqv, fun {a b} ↦ hadj a b⟩⟩⟩

/-- **Core integral degree lower bound (`Theorem 7.9`)**:
for any graph `G` without isolated vertices (`[Nonempty V]`) and any integral sum labeling `L`
inducing `G` (`addIsolated G k ≃g inducedSumGraph L`),
`2 * n - Δ - 3 ≤ labelRange L`. -/
theorem integralSumLabeling_degree_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hno : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) :
    2 * (Fintype.card V : ℤ) - (G.maxDegree : ℤ) - 3 ≤ labelRange L := by
  classical
  have hL : L.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, (e (Sum.inl v)).2⟩
  let S := vertexLabels e
  have hS : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hSL : S ⊆ L := vertexLabels_subset e
  have hcardS : S.card = Fintype.card V := card_vertexLabels e
  have hδ_pos : 1 ≤ G.minDegree := minDegree_pos_of_no_isolated G hno
  have hΔ_ge : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  by_cases hall_pos : ∀ x ∈ S, 0 < x
  · obtain ⟨hpL', k', _, ⟨e'⟩⟩ := filter_pos_of_vertexLabels_pos e hall_pos
    have hpos_bd := (sumLabeling_degree_lower_bound_and_equality G hno hpL' e').1
    have hSL' : S ⊆ L.filter (0 < ·) := fun x hx ↦ Finset.mem_filter.mpr ⟨hSL hx, hall_pos x hx⟩
    have hL'_ne : (L.filter (0 < ·)).Nonempty := hS.mono hSL'
    have hrange_mono : (labelRange (L.filter (0 < ·)) : ℤ) ≤ labelRange L := by
      exact_mod_cast labelRange_mono hL'_ne (Finset.filter_subset _ _)
    linarith
  by_cases hall_neg : ∀ x ∈ S, x < 0
  · let e_full : addIsolated G k ≃g inducedSumGraph (L.image (-·)) := e.trans (negIso L)
    have he_full_val : ∀ v : V, (e_full (Sum.inl v)).1 = -(e (Sum.inl v)).1 := fun _ ↦ rfl
    have hall_pos_neg : ∀ x ∈ vertexLabels e_full, 0 < x := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      have hxS : (e (Sum.inl v)).1 ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ v)
      have hneg := hall_neg _ hxS
      rw [he_full_val]
      linarith
    obtain ⟨hpL', k', _, ⟨e'⟩⟩ := filter_pos_of_vertexLabels_pos e_full hall_pos_neg
    have hpos_bd := (sumLabeling_degree_lower_bound_and_equality G hno hpL' e').1
    have hL'_ne : ((L.image (-·)).filter (0 < ·)).Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨(e_full (Sum.inl v)).1, Finset.mem_filter.mpr
        ⟨(e_full (Sum.inl v)).2, hall_pos_neg _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩⟩
    have hrange_mono : (labelRange ((L.image (-·)).filter (0 < ·)) : ℤ) ≤
        labelRange (L.image (-·)) := by
      exact_mod_cast labelRange_mono hL'_ne (Finset.filter_subset _ _)
    have hrange_eq : labelRange (L.image (-·)) = labelRange L := labelRange_neg L
    linarith
  by_cases hzS : (0 : ℤ) ∈ S
  · have hrange_ge_card : (Fintype.card V : ℤ) - 1 ≤ labelRange L := by
      have hc := card_le_labelRange_add_one L hL
      have hcard_le := card_eq_add_isolated e
      zify at hc hcard_le ⊢; omega
    obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hzS
    have hv₀_deg : Fintype.card V - 1 ≤ G.degree v₀ := by
      have hall_adj : ∀ w : V, w ≠ v₀ → G.Adj v₀ w := by
        intro w hne
        have hadjL : (inducedSumGraph L).Adj (e (Sum.inl v₀)) (e (Sum.inl w)) := by
          refine ⟨fun h ↦ hne (Sum.inl.inj (e.injective (Subtype.ext h))).symm, ?_⟩
          rw [hv₀, zero_add]; exact (e (Sum.inl w)).2
        exact addIsolated_adj_inl_inl.mp (e.map_adj_iff.mp hadjL)
      have hsub : (Finset.univ : Finset V).erase v₀ ⊆ G.neighborFinset v₀ := by
        intro w hw
        exact (G.mem_neighborFinset v₀ w).mpr (hall_adj w (Finset.ne_of_mem_erase hw))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
        G.card_neighborFinset_eq_degree] at hc
      exact hc
    have hΔ_ge' : Fintype.card V - 1 ≤ G.maxDegree := hv₀_deg.trans (G.degree_le_maxDegree v₀)
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    zify [hcard_pos] at hΔ_ge'
    linarith
  suffices hmain : ∀ (L₀ : Finset ℤ) (e₀ : addIsolated G k ≃g inducedSumGraph L₀),
      (0 : ℤ) ∉ vertexLabels e₀ →
      (∃ x ∈ vertexLabels e₀, x < 0) → (∃ x ∈ vertexLabels e₀, 0 < x) →
      (∀ (hpos : ((vertexLabels e₀).filter (0 < ·)).Nonempty)
         (hneg : ((vertexLabels e₀).filter (· < 0)).Nonempty),
        ((vertexLabels e₀).filter (0 < ·)).min' hpos ≤
          -(((vertexLabels e₀).filter (· < 0)).max' hneg)) →
      2 * (Fintype.card V : ℤ) - (G.maxDegree : ℤ) - 3 ≤ labelRange L₀ by
    have hex_neg : ∃ x ∈ S, x < 0 := by
      push Not at hall_pos
      obtain ⟨x, hx, hxle⟩ := hall_pos
      exact ⟨x, hx, lt_of_le_of_ne hxle (fun h ↦ hzS (h ▸ hx))⟩
    have hex_pos : ∃ x ∈ S, 0 < x := by
      push Not at hall_neg
      obtain ⟨x, hx, hxge⟩ := hall_neg
      exact ⟨x, hx, lt_of_le_of_ne hxge (fun h ↦ hzS (h.symm ▸ hx))⟩
    let Spos := S.filter (0 < ·)
    let Sneg := S.filter (· < 0)
    have hSpos : Spos.Nonempty :=
      let ⟨x, hx, hp⟩ := hex_pos; ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩
    have hSneg : Sneg.Nonempty :=
      let ⟨x, hx, hn⟩ := hex_neg; ⟨x, Finset.mem_filter.mpr ⟨hx, hn⟩⟩
    by_cases hle : Spos.min' hSpos ≤ -(Sneg.max' hSneg)
    · exact hmain L e hzS hex_neg hex_pos (fun _ _ ↦ hle)
    · let e₁ : addIsolated G k ≃g inducedSumGraph (L.image (-·)) := e.trans (negIso L)
      have he₁_val : ∀ v : V, (e₁ (Sum.inl v)).1 = -(e (Sum.inl v)).1 := fun _ ↦ rfl
      have hS₁_eq : vertexLabels e₁ = S.image (-·) := by
        ext y
        simp only [vertexLabels_def, S, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨(e (Sum.inl v)).1, ⟨v, rfl⟩, (he₁_val v).symm⟩
        · rintro ⟨x, ⟨v, rfl⟩, rfl⟩
          exact ⟨v, he₁_val v⟩
      have hz₁ : (0 : ℤ) ∉ vertexLabels e₁ := by
        rw [hS₁_eq]; simp [hzS]
      have hneg₁ : ∃ y ∈ vertexLabels e₁, y < 0 := by
        obtain ⟨x, hx, hxp⟩ := hex_pos
        exact ⟨-x, hS₁_eq ▸ Finset.mem_image_of_mem _ hx, by linarith⟩
      have hpos₁ : ∃ y ∈ vertexLabels e₁, 0 < y := by
        obtain ⟨x, hx, hxn⟩ := hex_neg
        exact ⟨-x, hS₁_eq ▸ Finset.mem_image_of_mem _ hx, by linarith⟩
      have hrng : labelRange (L.image (-·)) = labelRange L := labelRange_neg L
      rw [← hrng]
      refine hmain (L.image (-·)) e₁ hz₁ hneg₁ hpos₁ fun hpos' hneg' ↦ ?_
      have hmin' : ((vertexLabels e₁).filter (0 < ·)).min' hpos' = -(Sneg.max' hSneg) := by
        refine le_antisymm ?_ ?_
        · refine Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hS₁_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mp (Sneg.max'_mem hSneg)).1, ?_⟩)
          have := (Finset.mem_filter.mp (Sneg.max'_mem hSneg)).2; linarith
        · refine Finset.le_min' _ hpos' _ fun y hy ↦ ?_
          obtain ⟨hy₁, _⟩ := Finset.mem_filter.mp hy
          rw [hS₁_eq] at hy₁
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy₁
          have hxy := (Finset.mem_filter.mp hy).2
          have hx_mem_neg : x ∈ Sneg := Finset.mem_filter.mpr ⟨hxS, by linarith⟩
          exact neg_le_neg (Sneg.le_max' x hx_mem_neg)
      have hmax' : ((vertexLabels e₁).filter (· < 0)).max' hneg' = -(Spos.min' hSpos) := by
        refine le_antisymm ?_ ?_
        · refine Finset.max'_le _ hneg' _ fun y hy ↦ ?_
          obtain ⟨hy₁, _⟩ := Finset.mem_filter.mp hy
          rw [hS₁_eq] at hy₁
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy₁
          have hxy := (Finset.mem_filter.mp hy).2
          have hx_mem_pos : x ∈ Spos := Finset.mem_filter.mpr ⟨hxS, by linarith⟩
          exact neg_le_neg (Spos.min'_le x hx_mem_pos)
        · refine Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hS₁_eq ▸ Finset.mem_image_of_mem _
            (Finset.mem_filter.mp (Spos.min'_mem hSpos)).1, ?_⟩)
          have := (Finset.mem_filter.mp (Spos.min'_mem hSpos)).2; linarith
      rw [hmin', hmax']
      linarith
  intro L₀ e₀ hz₀ ⟨xn, hxn, hxn_lt⟩ ⟨xp, hxp, hxp_gt⟩ hbal
  let S₀ := vertexLabels e₀
  let S₁ := S₀.filter (· < 0)
  let S₂ := S₀.filter (0 < ·)
  have hS₁_ne : S₁.Nonempty := ⟨xn, Finset.mem_filter.mpr ⟨hxn, hxn_lt⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨xp, Finset.mem_filter.mpr ⟨hxp, hxp_gt⟩⟩
  let p := S₂.min' hS₂_ne
  let q := S₁.max' hS₁_ne
  have hp_mem : p ∈ S₂ := S₂.min'_mem hS₂_ne
  have hq_mem : q ∈ S₁ := S₁.max'_mem hS₁_ne
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp_mem).2
  have hq_neg : q < 0 := (Finset.mem_filter.mp hq_mem).2
  have hp_le_neg_q : p ≤ -q := hbal hS₂_ne hS₁_ne
  have hp_mem_S₀ : p ∈ S₀ := (Finset.mem_filter.mp hp_mem).1
  obtain ⟨v_p, _, hv_p⟩ := Finset.mem_image.mp hp_mem_S₀
  let S₃ := S₁.image (· + p)
  let S₄ := S₂.image (· - p)
  have hS₁₂_card : S₁.card + S₂.card = Fintype.card V := by
    have hunion : S₁ ∪ S₂ = S₀ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inl ⟨hx, h⟩
        · exact absurd hx hz₀
        · exact Or.inr ⟨hx, h⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have := (Finset.mem_filter.mp hx₁).2
      have := (Finset.mem_filter.mp hx₂).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact card_vertexLabels e₀
  have hS₃_card : S₃.card = S₁.card := Finset.card_image_of_injective _ (fun a b h ↦ by omega)
  have hS₄_card : S₄.card = S₂.card := Finset.card_image_of_injective _ (fun a b h ↦ by omega)
  have hS₁_bound : ∀ x ∈ S₁, S₁.min' hS₁_ne ≤ x ∧ x < 0 :=
    fun x hx ↦ ⟨S₁.min'_le x hx, (Finset.mem_filter.mp hx).2⟩
  have hS₂_bound : ∀ x ∈ S₂, p ≤ x ∧ x ≤ S₂.max' hS₂_ne :=
    fun x hx ↦ ⟨S₂.min'_le x hx, S₂.le_max' x hx⟩
  have hS₃_bound : ∀ y ∈ S₃, S₁.min' hS₁_ne < y ∧ y ≤ 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := (hS₁_bound x hx).1
    have := S₁.le_max' x hx
    omega
  have hS₄_bound : ∀ y ∈ S₄, 0 ≤ y ∧ y < S₂.max' hS₂_ne := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := (hS₂_bound x hx).1
    have := (hS₂_bound x hx).2
    omega
  have hL₀_ne : L₀.Nonempty := ⟨p, vertexLabels_subset e₀ hp_mem_S₀⟩
  have hmin_le : L₀.min' hL₀_ne ≤ S₁.min' hS₁_ne :=
    L₀.min'_le _ (vertexLabels_subset e₀ (Finset.mem_filter.mp (S₁.min'_mem hS₁_ne)).1)
  have hmax_ge : S₂.max' hS₂_ne ≤ L₀.max' hL₀_ne :=
    L₀.le_max' _ (vertexLabels_subset e₀ (Finset.mem_filter.mp (S₂.max'_mem hS₂_ne)).1)
  have hU_sub : S₁ ∪ S₂ ∪ S₃ ∪ S₄ ⊆ Finset.Icc (L₀.min' hL₀_ne) (L₀.max' hL₀_ne) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy123 | hy4
    · rcases Finset.mem_union.mp hy123 with hy12 | hy3
      · rcases Finset.mem_union.mp hy12 with hy1 | hy2
        · have := hS₁_bound y hy1
          have := S₂.le_max' p hp_mem
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have := hS₂_bound y hy2
          have := S₁.min'_le q hq_mem
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := hS₃_bound y hy3
        have := S₂.le_max' p hp_mem
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := hS₄_bound y hy4
      have := S₁.min'_le q hq_mem
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS₁₂_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (hS₁_bound x h1).2; have := (hS₂_bound x h2).1; omega
  have hS₁₄_disj : Disjoint S₁ S₄ := by
    rw [Finset.disjoint_left]; intro x h1 h4
    have := (hS₁_bound x h1).2; have := (hS₄_bound x h4).1; omega
  have hS₂₃_disj : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro x h2 h3
    have := (hS₂_bound x h2).1; have := (hS₃_bound x h3).2; omega
  have hS₃₄_card : (S₃ ∩ S₄).card ≤ 1 := by
    have hsub : S₃ ∩ S₄ ⊆ {0} := by
      intro x hx
      have h3 := (hS₃_bound x (Finset.mem_inter.mp hx).1).2
      have h4 := (hS₄_bound x (Finset.mem_inter.mp hx).2).1
      exact Finset.mem_singleton.mpr (by omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  have h_adj_map : ∀ x ∈ (S₁ ∩ S₃) ∪ (S₂ ∩ S₄), x = p ∨
      ∃ w ∈ G.neighborFinset v_p,
        (x ∈ S₁ ∩ S₃ ∧ (e₀ (Sum.inl w)).1 = x - p) ∨
        (x ∈ S₂ ∩ S₄ ∧ (e₀ (Sum.inl w)).1 = x) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx13 | hx24
    · obtain ⟨hx1, hx3⟩ := Finset.mem_inter.mp hx13
      obtain ⟨y, hy1, hyEq⟩ := Finset.mem_image.mp hx3
      have hx_neg := (hS₁_bound x hx1).2
      have hy_S₀ : y ∈ S₀ := (Finset.mem_filter.mp hy1).1
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hy_S₀
      have hne : (e₀ (Sum.inl v_p)).1 ≠ (e₀ (Sum.inl w)).1 := by
        rw [hv_p, hw]; have := (hS₁_bound y hy1).2; omega
      have hsum : (e₀ (Sum.inl v_p)).1 + (e₀ (Sum.inl w)).1 ∈ L₀ := by
        rw [hv_p, hw]
        have : p + y = x := by omega
        rw [this]
        exact vertexLabels_subset e₀ (Finset.mem_filter.mp hx1).1
      have hadjG : G.Adj v_p w := by
        have hadjL := e₀.map_adj_iff.mp (⟨hne, hsum⟩ :
          (inducedSumGraph L₀).Adj (e₀ (Sum.inl v_p)) (e₀ (Sum.inl w)))
        exact addIsolated_adj_inl_inl.mp hadjL
      exact Or.inr ⟨w, (G.mem_neighborFinset v_p w).mpr hadjG,
        Or.inl ⟨Finset.mem_inter.mpr ⟨hx1, hx3⟩, by rw [hw]; omega⟩⟩
    · by_cases hxp : x = p
      · exact Or.inl hxp
      · obtain ⟨hx2, hx4⟩ := Finset.mem_inter.mp hx24
        obtain ⟨y, hy2, hyEq⟩ := Finset.mem_image.mp hx4
        have hx_S₀ : x ∈ S₀ := (Finset.mem_filter.mp hx2).1
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx_S₀
        have hne : (e₀ (Sum.inl v_p)).1 ≠ (e₀ (Sum.inl w)).1 := by
          rw [hv_p, hw]; exact Ne.symm hxp
        have hsum : (e₀ (Sum.inl v_p)).1 + (e₀ (Sum.inl w)).1 ∈ L₀ := by
          rw [hv_p, hw]
          have : p + x = y := by omega
          rw [this]
          exact vertexLabels_subset e₀ (Finset.mem_filter.mp hy2).1
        have hadjG : G.Adj v_p w := by
          have hadjL := e₀.map_adj_iff.mp (⟨hne, hsum⟩ :
            (inducedSumGraph L₀).Adj (e₀ (Sum.inl v_p)) (e₀ (Sum.inl w)))
          exact addIsolated_adj_inl_inl.mp hadjL
        exact Or.inr ⟨w, (G.mem_neighborFinset v_p w).mpr hadjG,
          Or.inr ⟨Finset.mem_inter.mpr ⟨hx2, hx4⟩, hw⟩⟩
  have h13_24_bound : ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card ≤ G.degree v_p + 1 := by
    let phi : V → Finset ℤ := fun w ↦
      if (e₀ (Sum.inl w)).1 < 0 then {(e₀ (Sum.inl w)).1 + p} else {(e₀ (Sum.inl w)).1}
    have hsub : (S₁ ∩ S₃) ∪ (S₂ ∩ S₄) ⊆
        insert p ((G.neighborFinset v_p).biUnion phi) := by
      intro x hx
      rcases h_adj_map x hx with rfl | ⟨w, hwN, hcases⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hwN, ?_⟩)
        rcases hcases with ⟨hx13, hw_eq⟩ | ⟨hx24, hw_eq⟩
        · have hx1 := (Finset.mem_inter.mp hx13).1
          have hxneg := (hS₁_bound x hx1).2
          have hwneg : (e₀ (Sum.inl w)).1 < 0 := by omega
          simp only [phi, hwneg, ↓reduceIte, Finset.mem_singleton]
          omega
        · have hx2 := (Finset.mem_inter.mp hx24).1
          have hxp := (hS₂_bound x hx2).1
          have hwnot : ¬ (e₀ (Sum.inl w)).1 < 0 := by omega
          simp only [phi, hwnot, ↓reduceIte, Finset.mem_singleton]
          exact hw_eq.symm
    have hcard_bi : ((G.neighborFinset v_p).biUnion phi).card ≤ G.degree v_p := by
      calc ((G.neighborFinset v_p).biUnion phi).card
          ≤ ∑ w ∈ G.neighborFinset v_p, (phi w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ G.neighborFinset v_p, 1 := Finset.sum_le_sum fun w _ ↦ by
            dsimp [phi]; split_ifs <;> simp
        _ = (G.neighborFinset v_p).card := by simp
        _ = G.degree v_p := G.card_neighborFinset_eq_degree v_p
    calc ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card
        ≤ (insert p ((G.neighborFinset v_p).biUnion phi)).card := Finset.card_le_card hsub
      _ ≤ ((G.neighborFinset v_p).biUnion phi).card + 1 := Finset.card_insert_le _ _
      _ ≤ G.degree v_p + 1 := Nat.add_le_add_right hcard_bi 1
  have h13_24_le_Δ : ((S₁ ∩ S₃) ∪ (S₂ ∩ S₄)).card ≤ G.maxDegree + 1 :=
    h13_24_bound.trans (Nat.add_le_add_right (G.degree_le_maxDegree v_p) 1)
  have hU_card : 2 * Fintype.card V ≤ (S₁ ∪ S₂ ∪ S₃ ∪ S₄).card + G.maxDegree + 2 := by
    have h12 : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hS₁₂_disj
    have h34 : (S₃ ∪ S₄).card + (S₃ ∩ S₄).card = S₃.card + S₄.card :=
      Finset.card_union_add_card_inter S₃ S₄
    have h12_34 : ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card + ((S₁ ∪ S₂) ∩ (S₃ ∪ S₄)).card =
        (S₁ ∪ S₂).card + (S₃ ∪ S₄).card :=
      Finset.card_union_add_card_inter (S₁ ∪ S₂) (S₃ ∪ S₄)
    have hinter_eq : (S₁ ∪ S₂) ∩ (S₃ ∪ S₄) = (S₁ ∩ S₃) ∪ (S₂ ∩ S₄) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hx3 | hx4⟩
        · exact Or.inl ⟨hx1, hx3⟩
        · exact absurd hx4 (Finset.disjoint_left.mp hS₁₄_disj hx1)
        · exact absurd hx3 (Finset.disjoint_left.mp hS₂₃_disj hx2)
        · exact Or.inr ⟨hx2, hx4⟩
      · rintro (⟨hx1, hx3⟩ | ⟨hx2, hx4⟩)
        · exact ⟨Or.inl hx1, Or.inl hx3⟩
        · exact ⟨Or.inr hx2, Or.inr hx4⟩
    have hunion_assoc : S₁ ∪ S₂ ∪ S₃ ∪ S₄ = (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
      ext x; simp only [Finset.mem_union, or_assoc]
    rw [hinter_eq] at h12_34
    rw [hunion_assoc]
    omega
  have hIcc_card := Finset.card_le_card hU_sub
  rw [Int.card_Icc] at hIcc_card
  have hmin_max : L₀.min' hL₀_ne ≤ L₀.max' hL₀_ne := L₀.min'_le _ (L₀.max'_mem hL₀_ne)
  have hcast : ((L₀.max' hL₀_ne + 1 - L₀.min' hL₀_ne).toNat : ℤ) =
      L₀.max' hL₀_ne + 1 - L₀.min' hL₀_ne := Int.toNat_of_nonneg (by omega)
  rw [intCast_labelRange hL₀_ne]
  omega

/-- **Theorem 7.9** (`lemma: iuspum lower bound degrees`): for any finite nonempty graph `G`
without isolated vertices, `2 * n - Δ - 3 ≤ integralSumDiameter G`. -/
theorem integralSumDiameter_ge_degree_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v) :
    2 * Fintype.card V - G.maxDegree - 3 ≤ integralSumDiameter G := by
  refine le_integralSumDiameter_of_forall fun L ⟨k, ⟨e⟩⟩ ↦ ?_
  have h := integralSumLabeling_degree_lower_bound G hno e
  omega

/-- `ispum G ≥ 2 * n - Δ - 3` (`[Singla et al. 2021, Theorem 2.2]`). -/
theorem ispum_ge_degree_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v) :
    2 * Fintype.card V - G.maxDegree - 3 ≤ ispum G :=
  (integralSumDiameter_ge_degree_bound G hno).trans (integralSumDiameter_le_ispum G)

end Papers.arxiv_2107_09025
