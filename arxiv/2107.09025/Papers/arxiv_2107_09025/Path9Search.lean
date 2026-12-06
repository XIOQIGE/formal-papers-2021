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
public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.PathsBounds
public import Papers.arxiv_2107_09025.PathsSearch
public import Papers.arxiv_2107_09025.Paths
public import Papers.arxiv_2107_09025.Path9SearchEngine
public import Papers.arxiv_2107_09025.Path9SearchSound

import Mathlib.Data.Finset.Sort

/-!
# Exact Value $\mathrm{spum}(P_9) = 19$

Proof of `spum_pathGraph_nine : spum (SimpleGraph.pathGraph 9) = 19`, establishing the strictness
witness in Example 7.5 (`\label{example: uspum < spum}`, Section 7) of Rupert Li, *"The spum and
sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Exact Value $\mathrm{spum}(P_9) = 19$ -/

private lemma path9_no_range_le_18 {r : ℕ} (hr16 : 16 ≤ r) (hr18 : r ≤ 18)
    {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated (SimpleGraph.pathGraph 9) 1 ≃g inducedSumGraph L)
    (hrng_eq : labelRange L = r)
    (hmin_L : ∀ z ∈ L,
      (vertexLabels e).min' ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 9))⟩ ≤ z) :
    False := by
  classical
  let S := vertexLabels e
  have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 9))⟩
  have hL : L.Nonempty := ⟨_, (e (Sum.inl (0 : Fin 9))).2⟩
  let a₁ := S.min' hS
  let b := (e (Sum.inr 0)).1
  have hbL : b ∈ L := (e (Sum.inr 0)).2
  have hSL : S ⊆ L := vertexLabels_subset e
  have hcardS : S.card = 9 := by simpa [Fintype.card_fin] using card_vertexLabels e
  have hcardL : L.card = 10 := by simpa [Fintype.card_fin] using card_eq_add_isolated e
  have hbS : b ∉ S := fun hm ↦ by
    obtain ⟨_, _, hv⟩ := mem_image.mp hm; exact Sum.inl_ne_inr (e.injective (Subtype.ext hv))
  have hL_eq : L = insert b S := (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hbL, hSL⟩)
    (by rw [card_insert_of_notMem hbS, hcardS, hcardL])).symm
  have hb_max : b = L.max' hL := by
    have hiso := isIsolated_max_inducedSumGraph hL hp
    obtain ⟨w, hw⟩ := e.toEquiv.surjective ⟨L.max' hL, L.max'_mem hL⟩
    rcases w with v | i
    · exfalso; rw [← hw] at hiso
      exact pathGraph_not_isIsolated (by decide : 2 ≤ 9) v fun u hadj ↦
        hiso (e (Sum.inl u)) (e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hadj))
    · have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact congrArg Subtype.val hw
  have hmin_eq : a₁ = L.min' hL :=
    le_antisymm (le_min' L hL a₁ hmin_L) (L.min'_le a₁ (hSL (S.min'_mem hS)))
  have hb_eq : b = a₁ + r := by
    have := intCast_labelRange hL; rw [← hb_max, ← hmin_eq, hrng_eq] at this; omega
  have hS_le_r : ∀ x ∈ S, x ≤ (r : ℤ) := fun x hxS ↦ by
    obtain ⟨v, _, hv⟩ := mem_image.mp hxS
    have hnot : ¬ (SimpleGraph.pathGraph 9).IsIsolated v :=
      pathGraph_not_isIsolated (by decide : 2 ≤ 9) v
    change ¬ ∀ w : Fin 9, ¬ (SimpleGraph.pathGraph 9).Adj v w at hnot
    push Not at hnot; obtain ⟨u, hu⟩ := hnot
    have hadjL := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hu)
    rw [inducedSumGraph_adj, hv] at hadjL
    have hle := L.le_max' _ hadjL.2
    have hge := S.min'_le _ (mem_image_of_mem _ (mem_univ u))
    omega
  have ha₁_pos : 1 ≤ a₁ := hp a₁ (hSL (S.min'_mem hS))
  have ha₁_ub : a₁ + 8 ≤ (r : ℤ) := by
    have hc := card_le_card (fun x hx ↦ mem_Icc.mpr ⟨S.min'_le x hx, hS_le_r x hx⟩ :
      S ⊆ Icc a₁ (r : ℤ))
    rw [Int.card_Icc, hcardS] at hc; omega
  obtain ⟨a1n, ha1n⟩ : ∃ a1n : ℕ, (a1n : ℤ) = a₁ := ⟨a₁.toNat, Int.toNat_of_nonneg (by omega)⟩
  let init : List ℕ := [a1n]
  let S_hi : Finset ℤ := S \ {a₁}
  let tail : List ℕ := (S_hi.image Int.toNat).sort (· ≤ ·)
  have hS_hi_card : S_hi.card = 8 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (S.min'_mem hS)), card_singleton, hcardS]
  have hS_hi_inj : Set.InjOn Int.toNat (S_hi : Set ℤ) := fun x hx y hy hxy ↦ by
    have hx0 := hp x (hSL (mem_sdiff.mp hx).1)
    have hy0 := hp y (hSL (mem_sdiff.mp hy).1)
    omega
  have htail_len : tail.length = 8 := by
    rw [Finset.length_sort, Finset.card_image_of_injOn hS_hi_inj, hS_hi_card]
  have hmem_xs : ∀ x : ℕ, x ∈ init ++ tail ↔ (x : ℤ) ∈ S := fun x ↦ by
    rw [List.mem_append]
    dsimp only [init, tail, S_hi]
    simp only [List.mem_singleton, Finset.mem_sort, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro (hx_eq | ⟨z, ⟨hzS, _⟩, hzx⟩)
      · rw [hx_eq, ha1n]; exact S.min'_mem hS
      · have hz0 := hp z (hSL hzS)
        have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
        rw [hzx] at hcast; rwa [hcast]
    · intro hxS; by_cases hxa : (x : ℤ) = a₁
      · exact Or.inl (by omega)
      · exact Or.inr ⟨(x : ℤ), ⟨hxS, hxa⟩, Int.toNat_natCast x⟩
  have hxs_pw : (init ++ tail).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_singleton _ _, ?_, ?_⟩
    · exact (((S_hi.image Int.toNat).pairwise_sort (· ≤ ·)).and
        ((S_hi.image Int.toNat).sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    · intro u hu w hw
      rw [List.mem_singleton.mp hu]
      rw [Finset.mem_sort, Finset.mem_image] at hw; obtain ⟨z, hz, rfl⟩ := hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
      have := S.min'_le z hz.1
      omega
  have hxs_nd : (init ++ tail).Nodup := hxs_pw.imp fun h ↦ ne_of_lt h
  have hxs_perm : ((init ++ tail).map (Nat.cast : ℕ → ℤ)).Perm S.toList := by
    refine List.perm_ext_iff_of_nodup (hxs_nd.map fun _ _ h ↦ Nat.cast_injective h)
      (Finset.nodup_toList S) |>.mpr fun z ↦ ?_
    rw [List.mem_map, Finset.mem_toList]; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmem_xs x).mp hx
    · intro hz; have hz0 := hp z (hSL hz)
      have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      exact ⟨z.toNat, (hmem_xs _).mpr (hcast.symm ▸ hz), hcast⟩
  let degS (u : ℤ) : ℕ := (S.filter fun y ↦ y ≠ u ∧ (u + y = b ∨ u + y ∈ S)).card
  have hdeg_xs_eq : ∀ u ∈ init ++ tail,
      degIn (a1n + r) (init ++ tail) u = degS (u : ℤ) := fun u _ ↦ by
    have hperm_f : ((init ++ tail).filter (adjTo (a1n + r) (init ++ tail) u)).Perm
        ((S.filter fun y ↦ y ≠ (u : ℤ) ∧
          ((u : ℤ) + y = b ∨ (u : ℤ) + y ∈ S)).toList.map Int.toNat) := by
      refine List.perm_ext_iff_of_nodup (hxs_nd.filter _)
        ((Finset.nodup_toList _).map_on fun x hx y hy hxy ↦ by
          simp only [Finset.mem_toList, Finset.mem_filter] at hx hy
          have hx0 := hp x (hSL hx.1); have hy0 := hp y (hSL hy.1); omega) |>.mpr fun w ↦ ?_
      simp only [List.mem_filter, adjTo_eq_true9, hmem_xs, List.mem_map, Finset.mem_toList,
        Finset.mem_filter]
      constructor
      · rintro ⟨hwS, hwu, hsum⟩
        refine ⟨(w : ℤ), ⟨hwS, by exact_mod_cast hwu, ?_⟩, Int.toNat_natCast w⟩
        rcases hsum with h1 | h2
        · left; omega
        · right; exact_mod_cast h2
      · rintro ⟨y, ⟨hyS, hyu, hsum⟩, rfl⟩
        have hy0 := hp y (hSL hyS)
        have hcast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
        refine ⟨hcast.symm ▸ hyS, by omega, ?_⟩
        rcases hsum with h1 | h2
        · left; omega
        · right; convert h2 using 1; omega
    rw [degIn_def9, hperm_f.length_eq, List.length_map, Finset.length_toList]
  have hdeg_init : ([0] : List ℕ) = degList (a1n + r) init := by
    have h0 : degIn (a1n + r) init a1n = 0 := by
      rw [degIn_def9, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hw; rw [List.mem_singleton.mp hw]; simp [adjTo_def9]
    simp [degList_def9, init, h0]
  have hsum_deg_xs : (degList (a1n + r) (init ++ tail)).sum = 16 := by
    have hperm_m : (degList (a1n + r) (init ++ tail)).Perm (S.toList.map degS) := by
      have h1 : (degList (a1n + r) (init ++ tail)).Perm
          (((init ++ tail).map (Nat.cast : ℕ → ℤ)).map degS) := by
        rw [List.map_map, degList_def9]
        refine List.Perm.of_eq (List.map_congr_left fun u hu ↦ ?_)
        simpa [Function.comp_apply] using hdeg_xs_eq u hu
      exact h1.trans (hxs_perm.map degS)
    rw [hperm_m.sum_eq, ← List.sum_toFinset _ (Finset.nodup_toList S), Finset.toList_toFinset]
    have hdeg_v : ∑ u ∈ S, degS u =
        ∑ v : Fin 9, (SimpleGraph.pathGraph 9).degree v := by
      have hbij : S = Finset.univ.image (fun v : Fin 9 ↦ (e (Sum.inl v)).1) := rfl
      rw [hbij, Finset.sum_image (fun u _ v _ h ↦ Sum.inl.inj (e.injective (Subtype.ext h)))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      let nb := S.filter fun y ↦ y ≠ (e (Sum.inl v)).1 ∧
        ((e (Sum.inl v)).1 + y = b ∨ (e (Sum.inl v)).1 + y ∈ S)
      have hnb_eq : nb =
          ((inducedSumGraph L).neighborFinset (e (Sum.inl v))).image Subtype.val := by
        ext y; simp only [nb, Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset,
          inducedSumGraph_adj]; constructor
        · rintro ⟨hyS, hyx, hsum⟩; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hyS
          refine ⟨e (Sum.inl w), ⟨by rw [hw]; exact Ne.symm hyx, ?_⟩, hw⟩
          rw [hw]
          exact (Finset.ext_iff.mp hL_eq _).mpr (Finset.mem_insert.mpr hsum)
        · rintro ⟨⟨z, hzL⟩, ⟨hne, hsum⟩, rfl⟩; obtain ⟨u, hu⟩ := e.toEquiv.surjective ⟨z, hzL⟩
          rcases u with w | i
          · have hzw : (e (Sum.inl w)).1 = z := congrArg Subtype.val hu
            exact ⟨hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w), Ne.symm hne,
              Finset.mem_insert.mp (hL_eq ▸ hsum)⟩
          · exfalso
            have hadj_zi : (inducedSumGraph L).Adj (e (Sum.inl v)) (e.toEquiv (Sum.inr i)) := by
              rw [hu]; exact ⟨hne, hsum⟩
            exact addIsolated_adj_inl_inr (e.map_adj_iff.mp hadj_zi)
      change nb.card = (SimpleGraph.pathGraph 9).degree v
      rw [hnb_eq, Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree, degree_in_inducedSumGraph_eq]
    rw [hdeg_v]
    have hdeg_f : ∀ i : Fin 9, (SimpleGraph.pathGraph 9).degree i =
        if i.1 = 0 ∨ i.1 = 8 then 1 else 2 := fun i ↦ by
      fin_cases i <;> decide
    simp only [hdeg_f]; decide
  have hL_eq_nat : L = insert ((a1n + r : ℕ) : ℤ) (vertexLabels e) := by
    have hcast : ((a1n + r : ℕ) : ℤ) = b := by rw [hb_eq, ← ha1n]; push_cast; rfl
    rw [hcast]; exact hL_eq
  have hconn : isConnected9 (a1n + r) (init ++ tail) = true :=
    isConnected9_true_of_labeling e hL_eq_nat
      (fun x hx ↦ (hp x (hSL hx)).le) (by simp [init]) hmem_xs
  have hchk := checkPair9_all hr16 hr18 (by omega : 1 ≤ a1n) (by omega : a1n + 8 ≤ r)
  exact searchLoop9_sound (by omega : r < a1n + r) 20 init [0] (a1n + 1) 8 tail hchk
    (by omega) (by omega) hdeg_init (by simp [init]) (List.pairwise_singleton _ _)
    (fun u hu ↦ by rw [List.mem_singleton.mp hu]; omega) (List.pairwise_append.mp hxs_pw).2.1
    htail_len (fun w hw ↦ by
      rw [Finset.mem_sort, Finset.mem_image] at hw; obtain ⟨z, hz, rfl⟩ := hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
      have := S.min'_le z hz.1; have := hS_le_r z hz.1; omega)
    (fun u hu ↦ by
      rw [hdeg_xs_eq u hu]; dsimp only [degS]
      exact path_label_deg_bounds (by decide : 3 ≤ 9) e hL_eq ((hmem_xs u).mp hu))
    hsum_deg_xs
    (fun u hu w hw _ hsum ↦ by
      rcases hsum with h1 | h2
      · omega
      · have := hS_le_r _ ((hmem_xs (u + w)).mp h2); omega)
    hconn (by simp [init, htail_len])

/-- Exact spum of the `9`-vertex path graph: `spum (SimpleGraph.pathGraph 9) = 19` (Table 1 and
Example 7.5 of `arXiv:2107.09025`). -/
theorem spum_pathGraph_nine : spum (SimpleGraph.pathGraph 9) = 19 := by
  classical
  have hle19 := spum_pathGraph_table1_and_remarks.2.2.1
  have hge16 : 16 ≤ spum (SimpleGraph.pathGraph 9) := le_spum_pathGraph (by decide : 7 ≤ 9)
  refine le_antisymm hle19 ?_
  by_contra hlt
  have hlt19 : spum (SimpleGraph.pathGraph 9) < 19 := by omega
  set r := spum (SimpleGraph.pathGraph 9)
  have hr16 : 16 ≤ r := hge16
  have hr18 : r ≤ 18 := by omega
  have hσ9 : sumNumber (SimpleGraph.pathGraph 9) = 1 := sumNumber_pathGraph (by decide : 3 ≤ 9)
  obtain ⟨L₀, hL₀, hr₀⟩ := exists_spum_labeling (SimpleGraph.pathGraph 9)
  rw [hσ9] at hL₀
  obtain ⟨hp₀, ⟨e₀⟩⟩ := hL₀
  obtain ⟨hp, k', hk', e_sub, he_eq⟩ := filter_ge_min_vertexLabel hp₀ e₀
  have hS₀ : (vertexLabels e₀).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 9))⟩
  let L := L₀.filter ((vertexLabels e₀).min' hS₀ ≤ ·)
  have hk1 : k' = 1 := by
    have hk_ge := sumNumber_le_of_isSumLabelingWith (G := SimpleGraph.pathGraph 9) ⟨hp, ⟨e_sub⟩⟩
    omega
  let e : addIsolated (SimpleGraph.pathGraph 9) 1 ≃g inducedSumGraph L :=
    ({ toEquiv := Equiv.sumCongr (.refl (Fin 9)) (finCongr hk1.symm)
       map_rel_iff' := by rintro (u | i) (v | j) <;> simp [addIsolated_def] } :
      addIsolated (SimpleGraph.pathGraph 9) 1 ≃g addIsolated (SimpleGraph.pathGraph 9) k').trans
      e_sub
  have hL : L.Nonempty := ⟨_, (e (Sum.inl (0 : Fin 9))).2⟩
  have hS_eq : vertexLabels e = vertexLabels e₀ := by
    ext z; simp only [mem_vertexLabels_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (he_eq v).symm.trans hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, (he_eq v).trans hv⟩⟩
  have hrng_eq : labelRange L = r := by
    refine le_antisymm ((labelRange_mono hL (Finset.filter_subset _ _)).trans hr₀.le) ?_
    exact spum_le_of_labeling ⟨hp, hσ9 ▸ ⟨e⟩⟩
  have hmin_L : ∀ z ∈ L,
      (vertexLabels e).min' ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 9))⟩ ≤ z := fun z hz ↦ by
    have hz' : (vertexLabels e₀).min' hS₀ ≤ z := (mem_filter.mp hz).2
    have hm_eq :
        (vertexLabels e).min' ⟨_, mem_image_of_mem _ (mem_univ (0 : Fin 9))⟩ =
          (vertexLabels e₀).min' hS₀ := by
      simp only [hS_eq]
    omega
  exact path9_no_range_le_18 hr16 hr18 hp e hrng_eq hmin_L

end Papers.arxiv_2107_09025
