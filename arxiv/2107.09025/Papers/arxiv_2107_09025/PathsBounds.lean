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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Degree Properties and Algebraic Reduction for Path Spum

Formalization of the basic invariants of `SimpleGraph.pathGraph n` and the algebraic parameter
reduction used in Theorem 3.5 (`theorem: spum path lower bound`) of Rupert Li, *"The spum and
sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `pathGraph_not_isIsolated`, `pathGraph_degree_le_two`, `pathGraph_minDegree`,
  `pathGraph_maxDegree`: vertex degrees and non-isolation of `SimpleGraph.pathGraph n`.
- `path_label_deg_bounds`, `card_shift_add_filter_le_two`, `apSeg`, `apSeg_card_le`,
  `apSeg_residue_cover_card_le`: sum-degree bounds and residue-class block bounds.
- `validPairNat`, `pathGraph_ext_pair_exists`: if a `1`-isolated positive sum labeling of
  `SimpleGraph.pathGraph n` (`n ≥ 7`) had range `< 2 * n - 2`, then `n ≤ 19` and `(n, a₁)`
  would satisfy `validPairNat n a₁ = true`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Basic Properties of `SimpleGraph.pathGraph n` -/

/-- For `n ≥ 2`, `SimpleGraph.pathGraph n` has no isolated vertices. -/
lemma pathGraph_not_isIsolated {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ¬ (SimpleGraph.pathGraph n).IsIsolated v := by
  intro hv; by_cases hlt : v.1 + 1 < n
  · exact hv ⟨v.1 + 1, hlt⟩ (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  · exact hv ⟨v.1 - 1, by omega⟩ (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega)))

/-- Every vertex in `SimpleGraph.pathGraph n` has degree at most `2`. -/
lemma pathGraph_degree_le_two {n : ℕ} (v : Fin n) : (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  let leftS : Finset (Fin n) := if h : 0 < v.1 then {⟨v.1 - 1, by omega⟩} else ∅
  let rightS : Finset (Fin n) := if h : v.1 + 1 < n then {⟨v.1 + 1, h⟩} else ∅
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v ⊆ leftS ∪ rightS := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    rcases hw with h1 | h2
    · refine Finset.mem_union_right _ ?_
      simp only [rightS, show v.1 + 1 < n from h1 ▸ w.2, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext h1.symm
    · refine Finset.mem_union_left _ ?_
      simp only [leftS, show 0 < v.1 by omega, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
  have hl : leftS.card ≤ 1 := by dsimp [leftS]; split_ifs <;> simp
  have hr : rightS.card ≤ 1 := by dsimp [rightS]; split_ifs <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

/-- For `n ≥ 2`, `(SimpleGraph.pathGraph n).minDegree = 1`. -/
lemma pathGraph_minDegree {n : ℕ} (hn : 2 ≤ n) : (SimpleGraph.pathGraph n).minDegree = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge := minDegree_pos_of_no_isolated _ (pathGraph_not_isIsolated hn)
  let v0 : Fin n := ⟨0, by omega⟩
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v0 ⊆ {⟨1, by omega⟩} := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
    rw [Finset.mem_singleton]; rcases hw with h1 | h2
    · exact Fin.ext (by dsimp [v0] at h1 ⊢; omega)
    · exfalso; dsimp [v0] at h2; omega
  have hdeg0 : (SimpleGraph.pathGraph n).degree v0 ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hle := ((SimpleGraph.pathGraph n).minDegree_le_degree v0).trans hdeg0; omega

/-- For `n ≥ 3`, `(SimpleGraph.pathGraph n).maxDegree = 2`. -/
lemma pathGraph_maxDegree {n : ℕ} (hn : 3 ≤ n) : (SimpleGraph.pathGraph n).maxDegree = 2 := by
  have hle : (SimpleGraph.pathGraph n).maxDegree ≤ 2 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 pathGraph_degree_le_two
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
  have hsub : {v0, v2} ⊆ (SimpleGraph.pathGraph n).neighborFinset v1 := Finset.insert_subset_iff.mpr
    ⟨(SimpleGraph.mem_neighborFinset _ v1 v0).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)),
     Finset.singleton_subset_iff.mpr
       ((SimpleGraph.mem_neighborFinset _ v1 v2).mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))⟩
  have hne : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
  have hcard : 2 ≤ (SimpleGraph.pathGraph n).degree v1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
  have hge := hcard.trans ((SimpleGraph.pathGraph n).degree_le_maxDegree v1); omega

/-! ### 2. Structural Properties of Optimal `2n - 3` Labelings of `pathGraph n` -/

private lemma path_ext_setup {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hrange : labelRange L = 2 * n - 3) :
    let S := vertexLabels e
    have hS : S.Nonempty :=
      ⟨(e (Sum.inl ⟨0, by omega⟩)).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let a₁ := S.min' hS; let b := (e (Sum.inr 0)).1
    b ∉ S ∧ L = insert b S ∧ (∀ x ∈ L, x ≤ b) ∧ (∀ x ∈ L, a₁ ≤ x) ∧
      b = a₁ + 2 * n - 3 ∧ Finset.Icc a₁ (2 * a₁) ⊆ S ∧
      (∀ x ∈ S, x ≤ 2 * n - 3) ∧ S.card = n ∧ 1 ≤ a₁ ∧ a₁ ≤ n - 2 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hno := pathGraph_not_isIsolated (by omega : 2 ≤ n); intro S hS a₁ b
  have hbL : b ∈ L := (e (Sum.inr 0)).2; have hSL : S ⊆ L := vertexLabels_subset e
  have hcardS : S.card = n := by simpa [Fintype.card_fin] using card_vertexLabels e
  have hcardL : L.card = n + 1 := by simpa [Fintype.card_fin] using card_eq_add_isolated e
  have hbS : b ∉ S := fun hm ↦ by
    obtain ⟨_, _, hv⟩ := Finset.mem_image.mp hm; exact Sum.inl_ne_inr (e.injective (Subtype.ext hv))
  have hL_eq : L = insert b S := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hbL, hSL⟩)
    (by rw [Finset.card_insert_of_notMem hbS, hcardS, hcardL])).symm
  have hLne : L.Nonempty := ⟨b, hbL⟩
  have hb_max : b = L.max' hLne := by
    have hiso := isIsolated_max_inducedSumGraph hLne hp
    obtain ⟨w, hw⟩ := e.toEquiv.surjective ⟨L.max' hLne, Finset.max'_mem L hLne⟩
    rcases w with v | i
    · exfalso; rw [← hw] at hiso; exact hno v fun u hadj ↦
        hiso (e (Sum.inl u)) (e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj))
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact congrArg Subtype.val hw
  have hle_b : ∀ x ∈ L, x ≤ b := fun x hx ↦ hb_max ▸ L.le_max' x hx
  have ha₁_le : ∀ x ∈ L, a₁ ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp (hL_eq ▸ hx : x ∈ insert b S) with rfl | hxS
    · exact hle_b a₁ (hSL (S.min'_mem hS))
    · exact S.min'_le x hxS
  have hb_eq : b = a₁ + 2 * n - 3 := by
    have hm : a₁ = L.min' hLne :=
      le_antisymm (Finset.le_min' L hLne a₁ ha₁_le) (L.min'_le a₁ (hSL (S.min'_mem hS)))
    have hrng := intCast_labelRange hLne; rw [← hb_max, ← hm] at hrng; omega
  have hIcc : Finset.Icc a₁ (2 * a₁) ⊆ S := by
    refine mem_Icc_of_sumLabeling_range_eq (SimpleGraph.pathGraph n) hno hp e ?_
    rw [Fintype.card_fin, pathGraph_maxDegree hn, pathGraph_minDegree (by omega)]; omega
  have hle_2n3 : ∀ x ∈ S, x ≤ 2 * n - 3 := fun x hxS ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hxS
    obtain ⟨u, hu⟩ : ∃ u : Fin n, (SimpleGraph.pathGraph n).Adj v u := by
      by_contra hnone; push Not at hnone; exact hno v hnone
    have hadjL := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hu)
    rw [inducedSumGraph_adj, hv] at hadjL
    have := hle_b _ hadjL.2; have := S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    omega
  have ha₁_pos : 1 ≤ a₁ := by have := hp a₁ (hSL (S.min'_mem hS)); omega
  have ha₁_ub : a₁ ≤ n - 2 := by
    have hc := Finset.card_le_card (fun x hx ↦
      Finset.mem_Icc.mpr ⟨S.min'_le x hx, hle_2n3 x hx⟩ : S ⊆ Finset.Icc a₁ (2 * n - 3))
    rw [Int.card_Icc, hcardS] at hc; omega
  exact ⟨hbS, hL_eq, hle_b, ha₁_le, hb_eq, hIcc, hle_2n3, hcardS, ha₁_pos, ha₁_ub⟩

/-- Every vertex label in a `1`-isolated labeling of `SimpleGraph.pathGraph n` (`n ≥ 3`) has
sum-degree `1` or `2` inside `vertexLabels e`. -/
lemma path_label_deg_bounds {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ} {b : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) {x : ℤ} (hx : x ∈ vertexLabels e) :
    let S := vertexLabels e
    1 ≤ (S.filter fun y ↦ y ≠ x ∧ (x + y = b ∨ x + y ∈ S)).card ∧
      (S.filter fun y ↦ y ≠ x ∧ (x + y = b ∨ x + y ∈ S)).card ≤ 2 := by
  classical
  intro S; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx
  let nb := S.filter fun y ↦ y ≠ x ∧ (x + y = b ∨ x + y ∈ S)
  have hnb_eq : nb = ((inducedSumGraph L).neighborFinset (e (Sum.inl v))).image Subtype.val := by
    ext y; simp only [nb, Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset,
      inducedSumGraph_adj]; constructor
    · rintro ⟨hyS, hyx, hsum⟩; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hyS
      refine ⟨e (Sum.inl w), ⟨by rw [hv, hw]; exact Ne.symm hyx, ?_⟩, hw⟩
      rw [hv, hw, hL_eq]; rcases hsum with h1 | h2
      · exact h1 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem h2
    · rintro ⟨⟨z, hzL⟩, ⟨hne, hsum⟩, rfl⟩; obtain ⟨u, hu⟩ := e.toEquiv.surjective ⟨z, hzL⟩
      rcases u with w | i
      · have hzw : (e (Sum.inl w)).1 = z := congrArg Subtype.val hu
        exact ⟨hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w), by rw [← hv]; exact Ne.symm hne,
          Finset.mem_insert.mp (by rw [← hL_eq, ← hv]; exact hsum)⟩
      · exfalso; have hzu : e (Sum.inr i) = ⟨z, hzL⟩ := hu
        exact addIsolated_adj_inl_inr (e.map_adj_iff.mp (by rw [hzu]; exact ⟨hne, hsum⟩))
  rw [show nb.card = (SimpleGraph.pathGraph n).degree v by
    rw [hnb_eq, Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree, degree_in_inducedSumGraph_eq]]
  exact ⟨(pathGraph_minDegree (by omega : 2 ≤ n)) ▸
    (SimpleGraph.pathGraph n).minDegree_le_degree v, pathGraph_degree_le_two v⟩

private lemma card_image_adj_le_two {S : Finset ℤ} {b z : ℤ}
    (hdeg : (S.filter fun y ↦ y ≠ z ∧ (z + y = b ∨ z + y ∈ S)).card ≤ 2)
    {α : Type*} (A : Finset α) (f : α → ℤ) (hinj : Set.InjOn f A)
    (hmem : ∀ a ∈ A, f a ∈ S ∧ f a ≠ z ∧ (z + f a = b ∨ z + f a ∈ S)) : A.card ≤ 2 := by
  classical
  have himg : A.image f ⊆ S.filter fun y ↦ y ≠ z ∧ (z + y = b ∨ z + y ∈ S) := fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_filter.mpr (hmem a ha)
  rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card himg).trans hdeg

/-- Shifted-sum degree bound on `S`: if `Icc a₁ (2 * a₁) ⊆ S` and `k ∈ S` has sum-degree `≤ 2`,
then `A.card + B.card ≤ 2` when `A - k ⊆ [a₁, 2a₁]` and `B ⊆ (2a₁, ∞)` with `B + k ⊆ S`. -/
lemma card_shift_add_filter_le_two {S : Finset ℤ} {b a₁ k : ℤ}
    (hIcc : Finset.Icc a₁ (2 * a₁) ⊆ S)
    (hdeg : (S.filter fun y ↦ y ≠ k ∧ (k + y = b ∨ k + y ∈ S)).card ≤ 2) {A B : Finset ℤ}
    (hA : ∀ u ∈ A, u ∈ S ∧ a₁ ≤ u - k ∧ u - k ≤ 2 * a₁ ∧ u - k ≠ k)
    (hB : ∀ v ∈ B, v ∈ S ∧ 2 * a₁ < v ∧ v ≠ k ∧ v + k ∈ S) : A.card + B.card ≤ 2 := by
  classical
  let A' := A.image (· - k)
  have hdisj : Disjoint A' B := Finset.disjoint_left.mpr fun y hyA hyB ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hyA
    have := (hA u hu).2.2.1; have := (hB (u - k) hyB).2.1; omega
  have hsub : A' ∪ B ⊆ S.filter fun y ↦ y ≠ k ∧ (k + y = b ∨ k + y ∈ S) := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hyA | hyB
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hyA; obtain ⟨huS, hlo, hhi, hne⟩ := hA u hu
      exact Finset.mem_filter.mpr ⟨hIcc (Finset.mem_Icc.mpr ⟨hlo, hhi⟩), hne,
        Or.inr (by rw [show k + (u - k) = u by omega]; exact huS)⟩
    · obtain ⟨hvS, _, hne, hsum⟩ := hB y hyB
      exact Finset.mem_filter.mpr ⟨hvS, hne, Or.inr (by rw [add_comm]; exact hsum)⟩
  have hAc : A'.card = A.card := Finset.card_image_of_injective A (fun _ _ h ↦ by omega)
  rw [← hAc, ← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_card hsub).trans hdeg

private lemma path_boundary_dart_elim {n : ℕ} (hn : 3 ≤ n) {L : Finset ℤ} {b : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (C : Finset ℤ)
    (hC_ne : (C ∩ vertexLabels e).Nonempty) (hSC_ne : (vertexLabels e \ C).Nonempty) :
    ∃ x ∈ C ∩ vertexLabels e, ∃ y ∈ vertexLabels e \ C,
      x + y = b ∨ x + y ∈ vertexLabels e := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC_ne; obtain ⟨y₀, hy₀⟩ := hSC_ne
  obtain ⟨u₀, _, hu₀⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx₀).2
  obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hy₀).1
  let U : Set (Fin n) := {v : Fin n | (e (Sum.inl v)).1 ∈ C}
  have hu₀U : u₀ ∈ U := by simpa [U, hu₀] using (Finset.mem_inter.mp hx₀).1
  have hw₀U : w₀ ∉ U := by simpa [U, hw₀] using (Finset.mem_sdiff.mp hy₀).2
  obtain ⟨w⟩ := (SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)).preconnected u₀ w₀
  obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart U hu₀U hw₀U
  have hadjL := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr d.adj)
  rw [inducedSumGraph_adj] at hadjL
  exact ⟨(e (Sum.inl d.fst)).1, Finset.mem_inter.mpr
    ⟨hd1, Finset.mem_image_of_mem _ (Finset.mem_univ d.fst)⟩,
    (e (Sum.inl d.snd)).1, Finset.mem_sdiff.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ d.snd), hd2⟩,
    Finset.mem_insert.mp (hL_eq ▸ hadjL.2)⟩

/-! ### 3. Algebraic Eliminations (`a₁ = 1`, `a₁ = n - 2`, `a₁ = n - 3`, `a₁ > (2n-5)/3`) -/

private lemma elim_a1_eq_one {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ} {b : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (hbS : b ∉ vertexLabels e)
    (hb_eq : b = 1 + 2 * n - 3) (hle_b : ∀ x ∈ L, x ≤ b) (hle_1 : ∀ x ∈ L, 1 ≤ x)
    (hIcc : Finset.Icc (1 : ℤ) 2 ⊆ vertexLabels e) (hcardS : (vertexLabels e).card = n) :
    False := by
  classical
  let S := vertexLabels e
  have h1S : (1 : ℤ) ∈ S := hIcc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h2S : (2 : ℤ) ∈ S := hIcc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  let L' := L.erase 1
  have hcardL' : L'.card = n := by
    rw [Finset.card_erase_of_mem (hL_eq ▸ Finset.mem_insert_of_mem h1S), hL_eq,
      Finset.card_insert_of_notMem hbS, hcardS]; omega
  let z := L'.orderEmbOfFin hcardL'
  have hz_mem : ∀ i : Fin n, z i ∈ L' := fun i ↦ L'.orderEmbOfFin_mem hcardL' i
  have hz0 : z ⟨0, by omega⟩ = 2 := by
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le L' _ (Finset.mem_erase.mpr
      ⟨by omega, hL_eq ▸ Finset.mem_insert_of_mem h2S⟩)) (Finset.le_min' L' _ 2 fun x hx ↦ by
      have := hle_1 x (Finset.mem_erase.mp hx).2; have := (Finset.mem_erase.mp hx).1; omega)
  have hzn : z ⟨n - 1, by omega⟩ = b := by
    rw [Finset.orderEmbOfFin_last hcardL' (by omega)]
    exact le_antisymm (Finset.max'_le L' _ b fun x hx ↦ hle_b x (Finset.mem_erase.mp hx).2)
      (Finset.le_max' L' b (Finset.mem_erase.mpr ⟨by omega, hL_eq ▸ Finset.mem_insert_self _ _⟩))
  let zNat : ℕ → ℤ := fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0
  let d : Fin (n - 1) → ℤ := fun i ↦ z ⟨i.1 + 1, by omega⟩ - z ⟨i.1, by omega⟩
  have hsum_d : ∑ i : Fin (n - 1), d i = 2 * n - 4 := by
    have h1 : (∑ i : Fin (n - 1), d i) = ∑ i : Fin (n - 1), (zNat (i.1 + 1) - zNat i.1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [d, zNat, show i.1 < n by omega, show i.1 + 1 < n by omega, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ zNat (k + 1) - zNat k) (n - 1),
      Finset.sum_range_sub zNat]
    simp only [zNat, show (0 : ℕ) < n by omega, show n - 1 < n by omega, ↓reduceDIte]
    rw [hz0, hzn]; omega
  have hd_pos : ∀ i : Fin (n - 1), 1 ≤ d i := fun i ↦ by
    have := z.strictMono (by simp [Fin.lt_def] : (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩)
    dsimp [d]; omega
  let F1 := Finset.univ.filter fun i : Fin (n - 1) ↦ d i = 1
  let F2 := Finset.univ.filter fun i : Fin (n - 1) ↦ d i = 2
  have h_gap_mem : ∀ (i : Fin (n - 1)) (c : ℤ), d i = c → z ⟨i.1, by omega⟩ ∈ S ∧
      z ⟨i.1, by omega⟩ ≠ 1 ∧ (c + z ⟨i.1, by omega⟩ = b ∨ c + z ⟨i.1, by omega⟩ ∈ S) := by
    intro i c hdi; have hziL := Finset.mem_erase.mp (hz_mem ⟨i.1, by omega⟩)
    have hzi_lt_b : z ⟨i.1, by omega⟩ < b := by
      have hlt : z ⟨i.1, by omega⟩ < z ⟨i.1 + 1, by omega⟩ := z.strictMono (by simp [Fin.lt_def])
      have hle := hle_b _ (Finset.mem_erase.mp (hz_mem ⟨i.1 + 1, by omega⟩)).2; omega
    have hziS : z ⟨i.1, by omega⟩ ∈ S := by
      have hm' : z ⟨i.1, by omega⟩ ∈ insert b S := by rw [← hL_eq]; exact hziL.2
      rcases Finset.mem_insert.mp hm' with h | h
      · exfalso; omega
      · exact h
    have hnext' : z ⟨i.1 + 1, by omega⟩ ∈ insert b S := by
      rw [← hL_eq]; exact (Finset.mem_erase.mp (hz_mem ⟨i.1 + 1, by omega⟩)).2
    refine ⟨hziS, hziL.1, ?_⟩
    rw [show c + z ⟨i.1, by omega⟩ = z ⟨i.1 + 1, by omega⟩ by dsimp [d] at hdi; omega]
    exact Finset.mem_insert.mp hnext'
  have hinj_z : ∀ T : Finset (Fin (n - 1)), Set.InjOn (fun i : Fin (n - 1) ↦ z ⟨i.1, by omega⟩) T :=
    fun _ i _ j _ hij ↦ Fin.ext (by simpa [Fin.ext_iff] using z.injective hij)
  have hF1_le : F1.card ≤ 2 := card_image_adj_le_two
    (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq h1S).2 F1 _ (hinj_z F1)
    (fun i hi ↦ h_gap_mem i 1 (Finset.mem_filter.mp hi).2)
  have hF2_le : F2.card ≤ 3 := by
    let F2' := F2.filter fun i : Fin (n - 1) ↦ z ⟨i.1, by omega⟩ ≠ 2
    have hF2'_le : F2'.card ≤ 2 := card_image_adj_le_two
      (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq h2S).2 F2' _ (hinj_z F2')
      fun i hi ↦ let hf := Finset.mem_filter.mp hi
        let hm := h_gap_mem i 2 (Finset.mem_filter.mp hf.1).2; ⟨hm.1, hf.2, hm.2.2⟩
    have hF2_sub : F2 ⊆ insert ⟨0, by omega⟩ F2' := fun i hi ↦ by
      by_cases hi0 : i.1 = 0
      · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, fun h2 ↦ ?_⟩)
        rw [← hz0] at h2; have := z.injective h2; simp [Fin.ext_iff] at this; omega
    exact ((Finset.card_le_card hF2_sub).trans (Finset.card_insert_le _ _)).trans (by omega)
  have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n - 1)))) ↦
    (by have := hd_pos i; split_ifs <;> omega :
      (3 : ℤ) ≤ d i + (if d i = 1 then 2 else 0) + (if d i = 2 then 1 else 0))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum_ge
  have hcnt : ∀ c v : ℤ, ∑ i : Fin (n - 1), (if d i = c then v else 0) =
      ((Finset.univ.filter fun i : Fin (n - 1) ↦ d i = c).card : ℤ) * v := by
    intro c v; rw [← Finset.sum_filter]; simp [mul_comm]
  rw [hsum_d, hcnt 1 2, hcnt 2 1] at hsum_ge; dsimp only [F1, F2] at hF1_le hF2_le; omega

private lemma elim_a1_eq_n_sub_2 {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ} {b : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (hb_eq : b = ((n : ℤ) - 2) + 2 * n - 3)
    (hS_sub : vertexLabels e ⊆ Finset.Icc ((n : ℤ) - 2) (2 * n - 3))
    (hcardS : (vertexLabels e).card = n) : False := by
  have hS_eq : vertexLabels e = Finset.Icc ((n : ℤ) - 2) (2 * n - 3) :=
    Finset.eq_of_subset_of_card_le hS_sub (by rw [Int.card_Icc, hcardS]; omega)
  let C : Finset ℤ := {2 * (n : ℤ) - 3, (n : ℤ) - 2, (n : ℤ) - 1, 2 * (n : ℤ) - 4}
  obtain ⟨x, hxCS, y, hySC, hsum⟩ := path_boundary_dart_elim (by omega : 3 ≤ n) e hL_eq C
    ⟨(n : ℤ) - 2, Finset.mem_inter.mpr
      ⟨by simp [C], hS_eq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    ⟨(n : ℤ), Finset.mem_sdiff.mpr
      ⟨hS_eq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [C]; omega⟩⟩
  have hxC := (Finset.mem_inter.mp hxCS).1; have hyC := (Finset.mem_sdiff.mp hySC).2
  have hy_bd := Finset.mem_Icc.mp (hS_eq ▸ (Finset.mem_sdiff.mp hySC).1)
  simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hxC hyC
  rcases hsum with h | h
  · rcases hxC with rfl | rfl | rfl | rfl <;> omega
  · have := Finset.mem_Icc.mp (hS_eq ▸ h); rcases hxC with rfl | rfl | rfl | rfl <;> omega

private lemma elim_a1_eq_n_sub_3 {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ} {b : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (hb_eq : b = ((n : ℤ) - 3) + 2 * n - 3)
    (hS_sub : vertexLabels e ⊆ Finset.Icc ((n : ℤ) - 3) (2 * n - 3))
    (hIcc : Finset.Icc ((n : ℤ) - 3) (2 * ((n : ℤ) - 3)) ⊆ vertexLabels e)
    (hcardS : (vertexLabels e).card = n) : False := by
  classical
  let S := vertexLabels e
  by_cases htop : (2 * (n : ℤ) - 3) ∈ S
  · have hdeg := (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq
      (hIcc (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).2
    let P := Finset.Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 3)
    have hdiff : (P \ S).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
      change (P \ S).card + S.card = P.card at h1
      have hPc : P.card = n + 1 := by rw [Int.card_Icc]; omega
      rw [hPc, hcardS] at h1; omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff
    have hmem : ∀ z : ℤ, (n : ℤ) - 3 ≤ z → z ≤ 2 * (n : ℤ) - 3 → z ≠ k → z ∈ S :=
      fun z hz1 hz2 hzk ↦ by
        by_contra hzS
        have hmem' : z ∈ P \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hz2⟩, hzS⟩
        rw [hk, Finset.mem_singleton] at hmem'; exact hzk hmem'
    let N := S.filter fun y ↦ y ≠ (n : ℤ) - 3 ∧ ((n : ℤ) - 3 + y = b ∨ (n : ℤ) - 3 + y ∈ S)
    have hpair : ∀ y₁ y₂ : ℤ, (n : ℤ) - 2 ≤ y₁ → y₁ < y₂ → y₂ ≤ n → y₁ ≠ k → y₂ ≠ k →
        (n : ℤ) - 3 + y₁ ≠ k → (n : ℤ) - 3 + y₂ ≠ k → False := fun y₁ y₂ _ _ _ h1 h2 hs1 hs2 ↦ by
      have hsub3 : ({2 * (n : ℤ) - 3, y₁, y₂} : Finset ℤ) ⊆ N := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨htop, by omega, Or.inl (by omega)⟩
        · rcases Finset.mem_insert.mp hz' with hy1 | hz''
          · rw [hy1]; exact Finset.mem_filter.mpr ⟨hmem y₁ (by omega) (by omega) h1, by omega,
              Or.inr (hmem _ (by omega) (by omega) hs1)⟩
          · rw [Finset.mem_singleton.mp hz'']
            exact Finset.mem_filter.mpr ⟨hmem y₂ (by omega) (by omega) h2, by omega,
              Or.inr (hmem _ (by omega) (by omega) hs2)⟩
      have hc3 : ({2 * (n : ℤ) - 3, y₁, y₂} : Finset ℤ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp <;> omega
      have hc := Finset.card_le_card hsub3; change N.card ≤ 2 at hdeg; omega
    by_cases h1 : k = (n : ℤ) - 2 ∨ k = 2 * (n : ℤ) - 5
    · rcases h1 with rfl | rfl <;> exact hpair ((n : ℤ) - 1) n (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · by_cases h2 : k = (n : ℤ) - 1 ∨ k = 2 * (n : ℤ) - 4
      · rcases h2 with rfl | rfl <;> exact hpair ((n : ℤ) - 2) n (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
      · push Not at h1 h2
        exact hpair ((n : ℤ) - 2) ((n : ℤ) - 1) (by omega) (by omega) (by omega)
          h1.1.symm h2.1.symm (by omega) (by omega)
  · have hS_eq : vertexLabels e = Finset.Icc ((n : ℤ) - 3) (2 * (n : ℤ) - 4) := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Int.card_Icc, hcardS]; omega)
      have hx' := Finset.mem_Icc.mp (hS_sub hx); refine Finset.mem_Icc.mpr ⟨hx'.1, ?_⟩
      by_contra hgt; rw [show x = 2 * (n : ℤ) - 3 by omega] at hx; exact htop hx
    let C : Finset ℤ := {2 * (n : ℤ) - 4, (n : ℤ) - 2, (n : ℤ) - 3, (n : ℤ) - 1, 2 * (n : ℤ) - 5}
    obtain ⟨x, hxCS, y, hySC, hsum⟩ := path_boundary_dart_elim (by omega : 3 ≤ n) e hL_eq C
      ⟨(n : ℤ) - 3, Finset.mem_inter.mpr
        ⟨by simp [C], hS_eq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      ⟨(n : ℤ), Finset.mem_sdiff.mpr
        ⟨hS_eq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [C]; omega⟩⟩
    have hxC := (Finset.mem_inter.mp hxCS).1; have hyC := (Finset.mem_sdiff.mp hySC).2
    have hy_bd := Finset.mem_Icc.mp (hS_eq ▸ (Finset.mem_sdiff.mp hySC).1)
    simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hxC hyC
    rcases hsum with h | h
    · rcases hxC with rfl | rfl | rfl | rfl | rfl <;> omega
    · have := Finset.mem_Icc.mp (hS_eq ▸ h)
      rcases hxC with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma x_y_and_3a1_bounds {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ} {b a₁ : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (hb_eq : b = a₁ + 2 * n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_le : a₁ ≤ (n : ℤ) - 4)
    (hIcc : Finset.Icc a₁ (2 * a₁) ⊆ vertexLabels e)
    (hS_sub : vertexLabels e ⊆ Finset.Icc a₁ (2 * n - 3))
    (hcardS : (vertexLabels e).card = n) :
    let S := vertexLabels e; let X₁ := S ∩ Finset.Icc (2 * a₁ + 1) (3 * a₁)
    (X₁.card = 2 → ∀ v ∈ S, v ≤ 2 * (n : ℤ) - 4) ∧ 3 * a₁ ≤ 2 * (n : ℤ) - 5 := by
  classical
  intro S X₁
  have hdeg_a₁ := (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq
    (hIcc (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).2
  have hex_adj : ∀ v ∈ S, ∃ w ∈ S, w ≠ v ∧ (v + w = b ∨ v + w ∈ S) ∧ v + w ≤ b := fun v hvS ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq hvS).1
    obtain ⟨hwS, hwne, hwsum⟩ := Finset.mem_filter.mp hw
    refine ⟨w, hwS, hwne, hwsum, ?_⟩
    rcases hwsum with h | h
    · omega
    · have := (Finset.mem_Icc.mp (hS_sub h)).2; omega
  have hx1_le : X₁.card ≤ 2 := by
    simpa using card_shift_add_filter_le_two hIcc hdeg_a₁ (A := X₁) (B := ∅)
      (fun u hu ↦ by have := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
                     exact ⟨(Finset.mem_inter.mp hu).1, by omega, by omega, by omega⟩)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
  have hx2_max : X₁.card = 2 → ∀ v ∈ S, v ≤ 2 * (n : ℤ) - 4 := fun hx2 v hvS ↦ by
    have hv_bd := Finset.mem_Icc.mp (hS_sub hvS)
    by_cases hv_le : v ≤ 2 * a₁
    · omega
    · let N₁ := S.filter fun y ↦ y ≠ a₁ ∧ (a₁ + y = b ∨ a₁ + y ∈ S)
      have hM₁_eq : X₁.image (· - a₁) = N₁ := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          have := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
          exact Finset.mem_filter.mpr ⟨hIcc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega,
            Or.inr (by rw [show a₁ + (u - a₁) = u by omega]; exact (Finset.mem_inter.mp hu).1)⟩)
        (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hx2]; exact hdeg_a₁)
      have hv_not_N₁ : v ∉ N₁ := fun hmem ↦ by
        rw [← hM₁_eq] at hmem; obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hmem
        have := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2; omega
      obtain ⟨w, hwS, hwne, hwsum, hsum_le_b⟩ := hex_adj v hvS
      have hwa₁ : w ≠ a₁ := fun hwa ↦ by
        subst hwa; refine hv_not_N₁ (Finset.mem_filter.mpr ⟨hvS, by omega, ?_⟩)
        rcases hwsum with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by rw [add_comm]; exact h)
      have hw_ge : a₁ + 1 ≤ w := by have := (Finset.mem_Icc.mp (hS_sub hwS)).1; omega
      omega
  have h3a₁ : 3 * a₁ ≤ 2 * (n : ℤ) - 5 := by
    let B₂ := S \ Finset.Icc a₁ (3 * a₁)
    have hlow_sub : S ∩ Finset.Icc a₁ (3 * a₁) ⊆ Finset.Icc a₁ (2 * a₁) ∪ X₁ := fun v hv ↦ by
      obtain ⟨hvS, hvI⟩ := Finset.mem_inter.mp hv; have hv_bd := Finset.mem_Icc.mp hvI
      by_cases h1 : v ≤ 2 * a₁
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hv_bd.1, h1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hvS, Finset.mem_Icc.mpr ⟨by omega, hv_bd.2⟩⟩)
    have hlow_card : ((S ∩ Finset.Icc a₁ (3 * a₁)).card : ℤ) ≤ a₁ + 1 + X₁.card := by
      have hc := (Finset.card_le_card hlow_sub).trans (Finset.card_union_le _ _)
      rw [Int.card_Icc] at hc; zify at hc; omega
    have hB₂_card : (3 : ℤ) - X₁.card ≤ B₂.card := by
      have hc := Finset.card_sdiff_add_card_inter S (Finset.Icc a₁ (3 * a₁))
      change B₂.card + (S ∩ Finset.Icc a₁ (3 * a₁)).card = S.card at hc
      rw [hcardS] at hc; zify at hc; omega
    have hB₂_ne : B₂.Nonempty := by rw [← Finset.card_pos]; omega
    let vmax := B₂.max' hB₂_ne
    have hvmax_S : vmax ∈ S := (Finset.mem_sdiff.mp (B₂.max'_mem hB₂_ne)).1
    have hvmax_ge : 3 * a₁ + (B₂.card : ℤ) ≤ vmax := by
      have hsub : B₂ ⊆ Finset.Icc (3 * a₁ + 1) vmax := fun v hv ↦ by
        have hv_bd := Finset.mem_Icc.mp (hS_sub (Finset.mem_sdiff.mp hv).1)
        refine Finset.mem_Icc.mpr ⟨?_, B₂.le_max' v hv⟩
        by_contra hle; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_Icc.mpr ⟨hv_bd.1, by omega⟩)
      have hc := Finset.card_le_card hsub; rw [Int.card_Icc] at hc
      have h3 : 3 * a₁ + 1 ≤ vmax := by
        have hv_bd := Finset.mem_Icc.mp (hS_sub hvmax_S)
        by_contra hle
        exact (Finset.mem_sdiff.mp (B₂.max'_mem hB₂_ne)).2 (Finset.mem_Icc.mpr ⟨hv_bd.1, by omega⟩)
      zify at hc; omega
    by_cases hx2 : X₁.card = 2
    · have := hx2_max hx2 vmax hvmax_S; omega
    · obtain ⟨w, hwS, _, _, hsum_le⟩ := hex_adj vmax hvmax_S
      have hwa₁ : a₁ ≤ w := (Finset.mem_Icc.mp (hS_sub hwS)).1; omega
  exact ⟨hx2_max, h3a₁⟩

/-! ### 4. Residue-Class Lower Bound (`n ≤ 19` and `validPairNat`) -/

/-- Sum of `⌈|I_r| / 3⌉` over residue classes `r < a1` in `[4 * a1, M]`. -/
def sumCeilNat (M a1 : ℕ) : ℕ :=
  (List.range a1).foldl (fun acc r ↦
    if 4 * a1 + r ≤ M then acc + (((M - (4 * a1 + r)) / a1 + 1) + 2) / 3 else acc) 0

/-- Executable filter capturing all parameter pairs `(n, a1)` not eliminated by the algebraic
and residue-class lower bounds for `2 * n - 3`. -/
def validPairNat (n a1 : ℕ) : Bool :=
  decide (2 ≤ a1 ∧ a1 + 4 ≤ n ∧ 3 * a1 ≤ 2 * n - 5) &&
  (if 4 * a1 - 1 ≥ 2 * n - 3 then decide (n - a1 - 1 ≤ 4)
   else decide (n - a1 - 5 ≤ sumCeilNat (2 * n - 3) a1))

private lemma sumCeilNat_eq_sum (M a1 : ℕ) :
    sumCeilNat M a1 = ∑ r ∈ Finset.range a1,
      (if 4 * a1 + r ≤ M then (((M - (4 * a1 + r)) / a1 + 1) + 2) / 3 else 0) := by
  let g : ℕ → ℕ := fun r ↦ if 4 * a1 + r ≤ M then (((M - (4 * a1 + r)) / a1 + 1) + 2) / 3 else 0
  have hgen : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun s r ↦
      if 4 * a1 + r ≤ M then s + (((M - (4 * a1 + r)) / a1 + 1) + 2) / 3 else s) acc =
      acc + (l.map g).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, g]
      split_ifs <;> omega
  rw [sumCeilNat, hgen, zero_add, ← List.sum_toFinset _ List.nodup_range]
  simp [g, List.toFinset_range]

private lemma block_card_le {S : Finset ℤ} {z₀ a : ℤ} (ha : 0 < a) :
    let B : Finset ℤ := {z₀, z₀ + a, z₀ + 2 * a}
    (S ∩ B).card ≤ 1 + ((S ∩ B).filter (· + a ∈ S)).card +
      ((S ∩ B).filter (· + 2 * a ∈ S)).card := by
  classical
  intro B; let F1 := (S ∩ B).filter (· + a ∈ S); let F2 := (S ∩ B).filter (· + 2 * a ∈ S)
  have hB3 : (S ∩ B).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  by_cases hc1 : (S ∩ B).card ≤ 1
  · omega
  by_cases hc2 : (S ∩ B).card = 2
  · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ B).card)
    wlog hlt : x < y generalizing x y
    · exact this y hy x hx hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    have hxB := (Finset.mem_inter.mp hx).2; have hyB := (Finset.mem_inter.mp hy).2
    have hxy : y = x + a ∨ y = x + 2 * a := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB hyB
      rcases hxB with rfl | rfl | rfl <;> rcases hyB with rfl | rfl | rfl <;> omega
    rcases hxy with rfl | rfl
    · have : 1 ≤ F1.card := Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_inter.mp hy).1⟩⟩
      change (S ∩ B).card ≤ 1 + F1.card + F2.card; omega
    · have : 1 ≤ F2.card := Finset.card_pos.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_inter.mp hy).1⟩⟩
      change (S ∩ B).card ≤ 1 + F1.card + F2.card; omega
  · have hB_sub : B ⊆ S ∩ B := (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
      have hBc : B.card = 3 := by
        dsimp [B]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton] <;> simp <;> omega
      omega)).symm.subset
    have hsub1 : {z₀, z₀ + a} ⊆ F1 := fun z hz ↦ by
      have hz1 : z₀ + a ∈ S := (Finset.mem_inter.mp (hB_sub (by simp [B]))).1
      have hz2 : z₀ + 2 * a ∈ S := (Finset.mem_inter.mp (hB_sub (by simp [B]))).1
      rcases Finset.mem_insert.mp hz with rfl | h'
      · exact Finset.mem_filter.mpr ⟨hB_sub (by simp [B]), hz1⟩
      · rw [Finset.mem_singleton.mp h']; refine Finset.mem_filter.mpr ⟨hB_sub (by simp [B]), ?_⟩
        rw [show z₀ + a + a = z₀ + 2 * a by ring]; exact hz2
    have hf1 : 2 ≤ F1.card :=
      (Finset.card_pair (by omega : z₀ ≠ z₀ + a)).symm ▸ Finset.card_le_card hsub1
    change (S ∩ B).card ≤ 1 + F1.card + F2.card; omega

/-- Arithmetic progression segment `z₀ + i * a` for `i < L`. -/
def apSeg (z₀ a : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.range L).image fun i : ℕ ↦ z₀ + (i : ℤ) * a

private lemma apSeg_filter_add {S B seg' A : Finset ℤ} (hA : A = B ∪ seg')
    (hdisj : Disjoint B seg') (P : ℤ → Prop) [DecidablePred P] :
    ((S ∩ B).filter P).card + ((S ∩ seg').filter P).card = ((S ∩ A).filter P).card := by
  rw [hA, Finset.inter_union_distrib_left, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hxB hxS ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_inter.mp (Finset.mem_filter.mp hxB).1).2
    (Finset.mem_inter.mp (Finset.mem_filter.mp hxS).1).2

/-- On any arithmetic progression of step `a > 0` and length `L`, a set `S` captures at most
`⌈L / 3⌉` elements plus internal `+a` and `+2a` sum-edges. -/
lemma apSeg_card_le {S : Finset ℤ} {a : ℤ} (ha : 0 < a) :
    ∀ (L : ℕ) (z₀ : ℤ), (S ∩ apSeg z₀ a L).card ≤ (L + 2) / 3 +
      ((S ∩ apSeg z₀ a L).filter fun v ↦ v + a ∈ S).card +
      ((S ∩ apSeg z₀ a L).filter fun v ↦ v + 2 * a ∈ S).card := by
  classical
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro z₀; rcases L with _ | _ | _ | m
    · simp [apSeg]
    · have hsub : S ∩ apSeg z₀ a 1 ⊆ {z₀} := fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        rw [Finset.mem_range] at hi; rcases i with _ | _ <;> [simp; omega]
      have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton z₀)
      change (S ∩ apSeg z₀ a 1).card ≤ _; omega
    · have hsub : S ∩ apSeg z₀ a 2 ⊆ {z₀, z₀ + a} := fun z hz ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
        rw [Finset.mem_range] at hi; rcases i with _ | _ | _ <;> [simp; simp; omega]
      change (S ∩ apSeg z₀ a 2).card ≤ 1 + ((S ∩ apSeg z₀ a 2).filter _).card +
        ((S ∩ apSeg z₀ a 2).filter _).card
      by_cases hboth : z₀ ∈ S ∧ z₀ + a ∈ S
      · have h1 : 1 ≤ ((S ∩ apSeg z₀ a 2).filter fun v ↦ v + a ∈ S).card := Finset.card_pos.mpr
          ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hboth.1,
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩, hboth.2⟩⟩
        have h2 := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      · have hle1 : (S ∩ apSeg z₀ a 2).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          have hxS := (Finset.mem_inter.mp hx).1; have hyS := (Finset.mem_inter.mp hy).1
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1 <;>
            rcases Finset.mem_insert.mp (hsub hy) with rfl | hy1
          · rfl
          · rw [Finset.mem_singleton.mp hy1] at hyS ⊢; exact absurd ⟨hxS, hyS⟩ hboth
          · rw [Finset.mem_singleton.mp hx1] at hxS ⊢; exact absurd ⟨hyS, hxS⟩ hboth
          · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1]
        omega
    · rw [show m + 1 + 1 + 1 = m + 3 from rfl]
      let B : Finset ℤ := {z₀, z₀ + a, z₀ + 2 * a}; let seg' := apSeg (z₀ + 3 * a) a m
      have hseg_eq : apSeg z₀ a (m + 3) = B ∪ seg' := by
        ext z; simp only [apSeg, B, seg', Finset.mem_union, Finset.mem_image, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton]; constructor
        · rintro ⟨i, hi, rfl⟩; rcases i with _ | _ | _ | j
          · exact Or.inl (Or.inl (by simp))
          · exact Or.inl (Or.inr (Or.inl (by push_cast; ring)))
          · exact Or.inl (Or.inr (Or.inr (by push_cast; ring)))
          · exact Or.inr ⟨j, by omega, by push_cast; ring⟩
        · rintro ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩)
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨1, by omega, by simp⟩
          · exact ⟨2, by omega, by simp [mul_comm]⟩
          · exact ⟨j + 3, by omega, by push_cast; ring⟩
      have hdisj : Disjoint B seg' := by
        rw [Finset.disjoint_left]; intro z hzB hzS; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzS
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
        rcases hzB with h | h | h <;> nlinarith
      have hB_card := block_card_le (S := S) (z₀ := z₀) ha; have hih := ih m (by omega) (z₀ + 3 * a)
      have hsplit : (S ∩ apSeg z₀ a (m + 3)).card = (S ∩ B).card + (S ∩ seg').card := by
        rw [hseg_eq, Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
      have hf1 := apSeg_filter_add (S := S) hseg_eq hdisj (· + a ∈ S)
      have hf2 := apSeg_filter_add (S := S) hseg_eq hdisj (· + 2 * a ∈ S)
      dsimp only [B, seg'] at hsplit hf1 hf2
      have hdiv3 : 1 + (m + 2) / 3 = (m + 3 + 2) / 3 := by omega
      omega

/-- Residue-class covering bound on `[lo, M]` (`lo ≥ 4 * a1`), giving both the `⌈L_r / 3⌉`
cardinality bound for `S ∩ [lo, M]` and `∑ L_r ≤ |[lo, M]|`. -/
lemma apSeg_residue_cover_card_le {S : Finset ℤ} {a1 M lo : ℕ} (ha : 0 < a1) (hlo : 4 * a1 ≤ lo) :
    let start : ℕ → ℕ := fun r ↦
      if 4 * a1 + r < lo then 4 * a1 + r + ((lo - (4 * a1 + r) + a1 - 1) / a1) * a1
      else 4 * a1 + r
    let Lr : ℕ → ℕ := fun r ↦ if start r ≤ M then (M - start r) / a1 + 1 else 0
    (S ∩ Finset.Icc (lo : ℤ) M).card ≤ (∑ r ∈ Finset.range a1, (Lr r + 2) / 3) +
      ((S ∩ Finset.Icc (lo : ℤ) M).filter fun v ↦ v + (a1 : ℤ) ∈ S).card +
      ((S ∩ Finset.Icc (lo : ℤ) M).filter fun v ↦ v + 2 * (a1 : ℤ) ∈ S).card ∧
      ∑ r ∈ Finset.range a1, Lr r ≤ (Finset.Icc (lo : ℤ) M).card := by
  classical
  intro start Lr
  let I := Finset.Icc (lo : ℤ) M; let segR : ℕ → Finset ℤ := fun r ↦ apSeg (start r) a1 (Lr r)
  have hstart_ge : ∀ r, lo ≤ start r := fun r ↦ by
    dsimp [start]; split_ifs with h
    · have hdm := Nat.div_add_mod (lo - (4 * a1 + r) + a1 - 1) a1
      have hm := Nat.mod_lt (lo - (4 * a1 + r) + a1 - 1) ha; rw [mul_comm] at hdm; omega
    · omega
  have hstart_mod : ∀ r, (start r : ℤ) % a1 = ((4 * a1 + r : ℕ) : ℤ) % a1 := fun r ↦ by
    dsimp [start]; split_ifs
    · push_cast; rw [Int.add_mul_emod_self_right]
    · rfl
  have hsegR_sub : ∀ r ∈ Finset.range a1, segR r ⊆ I := fun r _ z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz; have ht_lt := Finset.mem_range.mp ht
    have hsm : start r ≤ M := by
      dsimp [Lr] at ht_lt; split_ifs at ht_lt with h
      · exact h
      · omega
    have hmul : t * a1 ≤ M - start r := (Nat.le_div_iff_mul_le ha).mp (by
      dsimp [Lr] at ht_lt; simp only [hsm, ↓reduceIte] at ht_lt; omega)
    have hlo_r := hstart_ge r
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · zify at hlo_r; nlinarith
    · zify [hsm] at hmul; linarith
  have hsegR_disj : (Finset.range a1 : Set ℕ).PairwiseDisjoint segR := by
    intro r₁ hr₁ r₂ hr₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨t₂, _, heq⟩ := Finset.mem_image.mp hz2
    have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂
    have hm := congrArg (· % (a1 : ℤ)) heq
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, hstart_mod, hstart_mod] at hm
    push_cast at hm
    rw [show (4 : ℤ) * a1 + r₁ = r₁ + 4 * a1 by ring, show (4 : ℤ) * a1 + r₂ = r₂ + 4 * a1 by ring,
      Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
    exact hne (by omega)
  have hSI_cov : S ∩ I ⊆ (Finset.range a1).biUnion fun r ↦ S ∩ segR r := by
    intro z hz; obtain ⟨hzS, hzI⟩ := Finset.mem_inter.mp hz; have hz_bd := Finset.mem_Icc.mp hzI
    let d0 : ℕ := (z - 4 * a1).toNat
    have hd0 : (d0 : ℤ) = z - 4 * a1 := Int.toNat_of_nonneg (by omega)
    let r := d0 % a1; let k := d0 / a1; have hk : d0 = a1 * k + r := (Nat.div_add_mod d0 a1).symm
    have hkz : z = (4 * a1 + r : ℕ) + (k : ℤ) * a1 := by push_cast; linarith
    have hzkM : 4 * a1 + r + k * a1 ≤ M := by zify; linarith
    let q := if 4 * a1 + r < lo then (lo - (4 * a1 + r) + a1 - 1) / a1 else 0
    have hq_le : q ≤ k := by
      dsimp [q]; split_ifs with h
      · have hmul := Nat.div_mul_le_self (lo - (4 * a1 + r) + a1 - 1) a1
        have hloz : lo ≤ 4 * a1 + r + k * a1 := by zify; linarith
        by_contra hlt
        have hge : (k + 1) * a1 ≤ (lo - (4 * a1 + r) + a1 - 1) / a1 * a1 :=
          Nat.mul_le_mul_right a1 (by omega)
        rw [add_mul, one_mul] at hge; omega
      · exact Nat.zero_le _
    have hstart_eq : start r = 4 * a1 + r + q * a1 := by dsimp [start, q]; split_ifs <;> omega
    have hsm : start r ≤ M := by rw [hstart_eq]; nlinarith
    have ht_lt : k - q < Lr r := by
      dsimp [Lr]; simp only [hsm, ↓reduceIte]
      refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr ?_)
      rw [Nat.sub_mul, hstart_eq]; have : q * a1 ≤ k * a1 := Nat.mul_le_mul_right a1 hq_le; omega
    have hz_eq : (start r : ℤ) + ((k - q : ℕ) : ℤ) * a1 = z := by
      rw [hstart_eq, Nat.cast_sub hq_le]; push_cast; linarith
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.mod_lt d0 ha),
      Finset.mem_inter.mpr ⟨hzS, Finset.mem_image.mpr ⟨k - q, Finset.mem_range.mpr ht_lt, hz_eq⟩⟩⟩
  have hsum_F : ∀ (P : ℤ → Prop) [DecidablePred P],
      ∑ r ∈ Finset.range a1, ((S ∩ segR r).filter P).card ≤ ((S ∩ I).filter P).card := fun P _ ↦ by
    rw [← Finset.card_biUnion (hsegR_disj.mono fun r x hx ↦
      (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2)]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨r, hr, hvr⟩ := Finset.mem_biUnion.mp hv; obtain ⟨hvS, hva⟩ := Finset.mem_filter.mp hvr
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvS).1,
      hsegR_sub r hr (Finset.mem_inter.mp hvS).2⟩, hva⟩
  refine ⟨?_, ?_⟩
  · calc (S ∩ I).card ≤ ((Finset.range a1).biUnion fun r ↦ S ∩ segR r).card :=
          Finset.card_le_card hSI_cov
      _ ≤ ∑ r ∈ Finset.range a1, (S ∩ segR r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.range a1, ((Lr r + 2) / 3 +
            ((S ∩ segR r).filter fun v ↦ v + (a1 : ℤ) ∈ S).card +
            ((S ∩ segR r).filter fun v ↦ v + 2 * (a1 : ℤ) ∈ S).card) :=
          Finset.sum_le_sum fun r _ ↦ apSeg_card_le (by omega) (Lr r) (start r)
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib]
          exact Nat.add_le_add (Nat.add_le_add_left (hsum_F _) _) (hsum_F _)
  · have hsc : ∀ r, Lr r = (segR r).card := fun r ↦ by
      have hinj : Function.Injective (fun i : ℕ ↦ (start r : ℤ) + (i : ℤ) * a1) := fun x y h ↦ by
        have := (mul_eq_zero.mp (by linarith : ((x : ℤ) - y) * a1 = 0)).resolve_right (by omega)
        omega
      rw [show segR r = (Finset.range (Lr r)).image _ from rfl,
        Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [Finset.sum_congr rfl fun r _ ↦ hsc r, ← Finset.card_biUnion hsegR_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hsegR_sub)

private lemma residue_class_bound {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ} {b a₁ : ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L)
    (hL_eq : L = insert b (vertexLabels e)) (hb_eq : b = a₁ + 2 * n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_le : a₁ ≤ (n : ℤ) - 4)
    (hIcc : Finset.Icc a₁ (2 * a₁) ⊆ vertexLabels e)
    (hS_sub : vertexLabels e ⊆ Finset.Icc a₁ (2 * n - 3))
    (hcardS : (vertexLabels e).card = n) :
    n ≤ 19 ∧ validPairNat n a₁.toNat = true := by
  classical
  let S := vertexLabels e
  obtain ⟨hx2_max, h3a₁⟩ := x_y_and_3a1_bounds hn e hL_eq hb_eq ha₁_ge ha₁_le hIcc hS_sub hcardS
  let X₁ := S ∩ Finset.Icc (2 * a₁ + 1) (3 * a₁); let X₂ := S ∩ Finset.Icc (3 * a₁ + 1) (4 * a₁ - 1)
  have hdeg_a₁ := (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq
    (hIcc (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).2
  have hdeg_2a₁ := (path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq
    (hIcc (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2
  let M : ℤ := if X₁.card = 2 then 2 * (n : ℤ) - 4 else 2 * (n : ℤ) - 3
  have hS_M : ∀ v ∈ S, v ≤ M := fun v hv ↦ by
    dsimp [M]; split_ifs with h
    · exact hx2_max h v hv
    · exact (Finset.mem_Icc.mp (hS_sub hv)).2
  have ha₁_nat : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg (by omega)
  let I := Finset.Icc (4 * a₁) M
  have hS_split : S ⊆ Finset.Icc a₁ (2 * a₁) ∪ X₁ ∪ X₂ ∪ (S ∩ I) := fun v hv ↦ by
    have hv_ge := (Finset.mem_Icc.mp (hS_sub hv)).1; have hv_le := hS_M v hv
    by_cases h1 : v ≤ 2 * a₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hv_ge, h1⟩)))
    · by_cases h2 : v ≤ 3 * a₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hv, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩)))
      · by_cases h3 : v ≤ 4 * a₁ - 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hv, Finset.mem_Icc.mpr ⟨by omega, h3⟩⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hv, Finset.mem_Icc.mpr ⟨by omega, hv_le⟩⟩)
  have hSI_ge : (n : ℤ) - a₁ - 1 ≤ X₁.card + X₂.card + (S ∩ I).card := by
    have hc := Finset.card_le_card hS_split; rw [hcardS] at hc
    have hc1 := Finset.card_union_le (Finset.Icc a₁ (2 * a₁) ∪ X₁ ∪ X₂) (S ∩ I)
    have hc2 := Finset.card_union_le (Finset.Icc a₁ (2 * a₁) ∪ X₁) X₂
    have hc3 := Finset.card_union_le (Finset.Icc a₁ (2 * a₁)) X₁
    rw [Int.card_Icc] at hc3; zify at hc hc1 hc2 hc3; omega
  let N1_I := (S ∩ I).filter fun v ↦ v + a₁ ∈ S; let N2_I := (S ∩ I).filter fun v ↦ v + 2 * a₁ ∈ S
  have hN1_le : X₁.card + N1_I.card ≤ 2 := card_shift_add_filter_le_two hIcc hdeg_a₁
    (fun u hu ↦ by have := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
                   exact ⟨(Finset.mem_inter.mp hu).1, by omega, by omega, by omega⟩)
    (fun v hv ↦ by
      have hv' := Finset.mem_filter.mp hv; have := Finset.mem_Icc.mp (Finset.mem_inter.mp hv'.1).2
      exact ⟨(Finset.mem_inter.mp hv'.1).1, by omega, by omega, hv'.2⟩)
  have hN2_le : X₂.card + N2_I.card ≤ 2 := card_shift_add_filter_le_two hIcc hdeg_2a₁
    (fun u hu ↦ by have := Finset.mem_Icc.mp (Finset.mem_inter.mp hu).2
                   exact ⟨(Finset.mem_inter.mp hu).1, by omega, by omega, by omega⟩)
    (fun v hv ↦ by
      have hv' := Finset.mem_filter.mp hv; have := Finset.mem_Icc.mp (Finset.mem_inter.mp hv'.1).2
      exact ⟨(Finset.mem_inter.mp hv'.1).1, by omega, by omega, hv'.2⟩)
  by_cases hM4 : M < 4 * a₁
  · have hI_e : I = ∅ := Finset.Icc_eq_empty (by omega : ¬ 4 * a₁ ≤ M)
    rw [hI_e, Finset.inter_empty, Finset.card_empty] at hSI_ge
    have h4a₁_ge : 2 * (n : ℤ) - 3 ≤ 4 * a₁ - 1 := by dsimp [M] at hM4; split_ifs at hM4 <;> omega
    refine ⟨by omega, ?_⟩; simp only [validPairNat, Bool.and_eq_true, decide_eq_true_eq]
    have h4_nat : 4 * a₁.toNat - 1 ≥ 2 * n - 3 := by omega
    simp only [h4_nat, ↓reduceIte, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · have h4M : 4 * a₁ ≤ M := le_of_not_gt hM4
    have hI_card : (I.card : ℤ) = M - 4 * a₁ + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have hM_cast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by omega)
    have hcov := apSeg_residue_cover_card_le (S := S) (a1 := a₁.toNat) (M := M.toNat)
      (lo := 4 * a₁.toNat) (by omega) le_rfl
    simp only [show ∀ r : ℕ, ¬ (4 * a₁.toNat + r < 4 * a₁.toNat) from fun _ ↦ by omega,
      ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, ha₁_nat, hM_cast] at hcov
    let Lr : ℕ → ℕ := fun r ↦
      if 4 * a₁.toNat + r ≤ M.toNat then (M.toNat - (4 * a₁.toNat + r)) / a₁.toNat + 1 else 0
    let Q := ∑ r ∈ Finset.range a₁.toNat, (Lr r + 2) / 3
    have hSI_leZ : ((S ∩ I).card : ℤ) ≤ Q + N1_I.card + N2_I.card := by
      have h1 : (S ∩ I).card ≤ Q + N1_I.card + N2_I.card := hcov.1; exact_mod_cast h1
    have hN1_leZ : (X₁.card : ℤ) + N1_I.card ≤ 2 := by exact_mod_cast hN1_le
    have hN2_leZ : (X₂.card : ℤ) + N2_I.card ≤ 2 := by exact_mod_cast hN2_le
    have hQ_ge : (n : ℤ) - a₁ - 5 ≤ Q := by omega
    have hLr_sum_le : ∑ r ∈ Finset.range a₁.toNat, Lr r ≤ I.card := hcov.2
    have h3Q_le : 3 * Q ≤ (∑ r ∈ Finset.range a₁.toNat, Lr r) + 2 * a₁.toNat := by
      dsimp [Q]; rw [Finset.mul_sum]
      calc ∑ r ∈ Finset.range a₁.toNat, 3 * ((Lr r + 2) / 3)
          ≤ ∑ r ∈ Finset.range a₁.toNat, (Lr r + 2) := Finset.sum_le_sum fun r _ ↦ by omega
        _ = (∑ r ∈ Finset.range a₁.toNat, Lr r) + 2 * a₁.toNat := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    have hM_le : M ≤ 2 * (n : ℤ) - 3 := by dsimp [M]; split_ifs <;> omega
    have hn19 : n ≤ 19 := by
      by_cases hm_le : M - 4 * a₁ + 1 ≤ a₁
      · have hSI_le : ((S ∩ I).card : ℤ) ≤ M - 4 * a₁ + 1 := by
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := I))
          zify at this; omega
        have h3a₁_n2 : 3 * a₁ ≤ (n : ℤ) + 2 := by
          dsimp [M] at hSI_le; split_ifs at hSI_le with hx2
          · omega
          · have : (X₁.card : ℤ) ≤ 1 := by omega
            omega
        dsimp [M] at hm_le; split_ifs at hm_le <;> omega
      · have hm_gt : a₁ < M - 4 * a₁ + 1 := lt_of_not_ge hm_le
        have hn20 : n ≤ 20 := by zify at h3Q_le hLr_sum_le; rw [ha₁_nat] at h3Q_le; omega
        by_contra hgt; have hn_eq : n = 20 := by omega
        subst hn_eq
        have ha₁_nat7 : a₁.toNat = 7 := by zify at h3Q_le hLr_sum_le; rw [ha₁_nat] at h3Q_le; omega
        have hsum7 : Q ≤ a₁.toNat := by
          have h1 : ∀ r ∈ Finset.range a₁.toNat, (Lr r + 2) / 3 ≤ 1 := fun r _ ↦ by
            dsimp [Lr]; rw [ha₁_nat7]; split_ifs with h <;> omega
          simpa using Finset.sum_le_sum h1
        omega
    have hsum_le_ceil : Q ≤ sumCeilNat (2 * n - 3) a₁.toNat := by
      rw [sumCeilNat_eq_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      dsimp [Lr]; split_ifs with h1 h2
      · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 3)
      · exfalso; omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    refine ⟨hn19, ?_⟩; simp only [validPairNat, Bool.and_eq_true, decide_eq_true_eq]
    have hnot4 : ¬ (4 * a₁.toNat - 1 ≥ 2 * n - 3) := by
      dsimp [M] at h4M; split_ifs at h4M <;> omega
    simp only [hnot4, ↓reduceIte, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩

/-- If a `1`-isolated positive sum labeling of `SimpleGraph.pathGraph n` (`n ≥ 7`) had range
`< 2 * n - 2`, then `n ≤ 19` and the minimum vertex label `a₁` would satisfy `validPairNat`. -/
theorem pathGraph_ext_pair_exists {n : ℕ} (hn : 7 ≤ n) {L : Finset ℤ}
    (hL : IsSumLabelingWith (SimpleGraph.pathGraph n) 1 L) (hlt : labelRange L < 2 * n - 2) :
    ∃ a₁ : ℕ, 2 ≤ a₁ ∧ a₁ + 4 ≤ n ∧ n ≤ 19 ∧ validPairNat n a₁ = true ∧
      ∃ e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L,
        let S := vertexLabels e
        Finset.Icc (a₁ : ℤ) (2 * a₁) ⊆ S ∧ S ⊆ Finset.Icc (a₁ : ℤ) (2 * n - 3) ∧
          L = insert ((a₁ : ℤ) + 2 * n - 3) S ∧ S.card = n := by
  obtain ⟨hp, ⟨e⟩⟩ := hL; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hno := pathGraph_not_isIsolated (by omega : 2 ≤ n)
  have hdeg_lb := (sumLabeling_degree_lower_bound_and_equality (SimpleGraph.pathGraph n) hno hp e).1
  rw [Fintype.card_fin, pathGraph_maxDegree (by omega), pathGraph_minDegree (by omega)] at hdeg_lb
  have hrange : labelRange L = 2 * n - 3 := by omega
  obtain ⟨hbS, hL_eq, hle_b, ha₁_leL, hb_eq, hIcc, hle_2n3, hcardS, ha₁_pos, ha₁_ub⟩ :=
    path_ext_setup (by omega : 3 ≤ n) hp e hrange
  set S := vertexLabels e
  have hS : S.Nonempty :=
    ⟨(e (Sum.inl ⟨0, by omega⟩)).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  set a₁ := S.min' hS
  have hS_sub : S ⊆ Finset.Icc a₁ (2 * n - 3) :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨S.min'_le x hx, hle_2n3 x hx⟩
  by_cases ha1 : a₁ = 1
  · rw [ha1] at hb_eq hIcc
    exact (elim_a1_eq_one hn e hL_eq hbS hb_eq hle_b (ha1 ▸ ha₁_leL) hIcc hcardS).elim
  by_cases han2 : a₁ = (n : ℤ) - 2
  · rw [han2] at hb_eq hS_sub; exact (elim_a1_eq_n_sub_2 hn e hL_eq hb_eq hS_sub hcardS).elim
  by_cases han3 : a₁ = (n : ℤ) - 3
  · rw [han3] at hb_eq hS_sub hIcc
    exact (elim_a1_eq_n_sub_3 hn e hL_eq hb_eq hS_sub hIcc hcardS).elim
  have ha₁_ge2 : 2 ≤ a₁ := by omega
  have ha₁_le4 : a₁ ≤ (n : ℤ) - 4 := by omega
  obtain ⟨hn19, hvalid⟩ := residue_class_bound hn e hL_eq hb_eq ha₁_ge2 ha₁_le4 hIcc hS_sub hcardS
  have ha₁_nat : (a₁.toNat : ℤ) = a₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨a₁.toNat, by omega, by omega, hn19, hvalid, e, ?_⟩
  rw [ha₁_nat]; exact ⟨hIcc, hS_sub, hb_eq ▸ hL_eq, hcardS⟩

end Papers.arxiv_2107_09025
