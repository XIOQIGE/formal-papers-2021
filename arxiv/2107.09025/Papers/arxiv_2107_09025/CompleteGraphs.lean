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
public import Papers.arxiv_2107_09025.DegreeBounds

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sum-Diameter, Spum, and Integral Variants for Complete Graphs

Formalization of Section 8 (`\label{section: uspum K_n}`, Proposition 8.1, Lemmas 8.2–8.3,
Theorem 8.4, and Remark 8.5) of Rupert Li, *"The spum and sum-diameter of graphs: labelings of
sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `completeGraph_not_isIsolated`, `completeGraph_degree`, `completeGraph_minDegree`,
  `completeGraph_maxDegree`: non-isolation and regularity of `(⊤ : SimpleGraph (Fin n))`
- `sumNumber_top_le`, `spum_top_le`: constructive upper bounds for `K_n`
- `completeGraph_vertexLabels_sumFree_of_three_pos`: self-contained Chen disjointness and full
  sum-freeness ($n \ge 4$, $\ge 3$ positive labels)
- `completeGraph_all_spums_eq_of_five_le` (Proposition 8.1): $4n - 6$ for all $n \ge 5$
- `completeGraph_two_three_eq` (Lemma 8.2): exact values for $K_2$ and $K_3$
- `completeGraph_four_eq` (Lemma 8.3 & Remark 8.5): exact value $10$ for $K_4$
- `sumDiameter_completeGraph_eq_spum`, `integralSumDiameter_completeGraph_eq_ispum` (Theorem 8.4),
  `sumNumber_completeGraph`, `integralSumNumber_completeGraph`: exact values for all $n \ge 2$

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

open Finset

/-! ### 1. Basic Graph Invariants and Constructive Upper Bounds -/

/-- For `n ≥ 2`, `(⊤ : SimpleGraph (Fin n))` has no isolated vertices. -/
lemma completeGraph_not_isIsolated {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsIsolated v := fun hv ↦ by
  by_cases hv0 : v.1 = 0
  · exact hv ⟨1, by omega⟩ ((SimpleGraph.top_adj v _).mpr (Fin.ne_of_val_ne (by dsimp; omega)))
  · exact hv ⟨0, by omega⟩ ((SimpleGraph.top_adj v _).mpr (Fin.ne_of_val_ne (by dsimp; omega)))

/-- Every vertex of `(⊤ : SimpleGraph (Fin n))` has degree `n - 1`. -/
lemma completeGraph_degree {n : ℕ} (v : Fin n) : (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  have hnb : (⊤ : SimpleGraph (Fin n)).neighborFinset v = univ.erase v := by ext w; simp [ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin]

/-- For `n ≥ 1`, `(⊤ : SimpleGraph (Fin n))` has minimum degree `n - 1`. -/
lemma completeGraph_minDegree {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).minDegree = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin n)).exists_minimal_degree_vertex
  rw [hv, completeGraph_degree]

/-- For `n ≥ 1`, `(⊤ : SimpleGraph (Fin n))` has maximum degree `n - 1`. -/
lemma completeGraph_maxDegree {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin n)).exists_maximal_degree_vertex
  rw [hv, completeGraph_degree]

private noncomputable def topIsoOfBij {n k : ℕ} {L : Finset ℤ}
    (f : Fin n ⊕ Fin k → ℤ) (hmem : ∀ x, f x ∈ L) (hinj : Function.Injective f)
    (hsurj : ∀ y ∈ L, ∃ x, f x = y)
    (h1 : ∀ i i' : Fin n, (f (Sum.inl i) ≠ f (Sum.inl i') ∧
      f (Sum.inl i) + f (Sum.inl i') ∈ L) ↔ i ≠ i')
    (h2 : ∀ i (j : Fin k), ¬ (f (Sum.inl i) ≠ f (Sum.inr j) ∧ f (Sum.inl i) + f (Sum.inr j) ∈ L))
    (h3 : ∀ (j j' : Fin k), ¬ (f (Sum.inr j) ≠ f (Sum.inr j') ∧
      f (Sum.inr j) + f (Sum.inr j') ∈ L)) :
    addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L where
  toEquiv := Equiv.ofBijective (fun x ↦ ⟨f x, hmem x⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hsurj y hy; ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' {x y} := inducedSumGraph_adj.trans <| match x, y with
    | Sum.inl i, Sum.inl i' =>
        (h1 i i').trans (addIsolated_adj_inl_inl.trans (SimpleGraph.top_adj i i')).symm
    | Sum.inl i, Sum.inr j => iff_of_false (h2 i j) addIsolated_adj_inl_inr
    | Sum.inr j, Sum.inl i => iff_of_false
        (fun ⟨hne, hs⟩ ↦ h2 i j ⟨hne.symm, add_comm (f (Sum.inl i)) (f (Sum.inr j)) ▸ hs⟩)
        addIsolated_adj_inr_inl
    | Sum.inr j, Sum.inr j' => iff_of_false (h3 j j') addIsolated_adj_inr_inr

private lemma completeGraph_small_upper :
    (∃ L : Finset ℤ, IsSumLabelingWith (⊤ : SimpleGraph (Fin 2)) 1 L ∧ labelRange L = 2) ∧
    (∃ L : Finset ℤ, IsSumLabelingWith (⊤ : SimpleGraph (Fin 3)) 2 L ∧ labelRange L = 6) ∧
    (∃ L : Finset ℤ, IsIntegralSumLabelingWith (⊤ : SimpleGraph (Fin 2)) 0 L ∧ labelRange L = 1) ∧
    (∃ L : Finset ℤ, IsIntegralSumLabelingWith (⊤ : SimpleGraph (Fin 3)) 0 L ∧
      labelRange L = 2) :=
  ⟨⟨{1, 2, 3}, ⟨(isPositiveLabels_def _).mpr (by decide),
      ⟨topIsoOfBij (Sum.elim (fun i : Fin 2 ↦ (i.1 : ℤ) + 1) (fun _ : Fin 1 ↦ 3))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩,
      labelRange_of_nonempty (L := {1, 2, 3}) ⟨1, by decide⟩ ▸ by decide⟩,
    ⟨{1, 3, 4, 5, 7}, ⟨(isPositiveLabels_def _).mpr (by decide),
      ⟨topIsoOfBij (Sum.elim (fun i : Fin 3 ↦ if i.1 = 0 then 1 else if i.1 = 1 then 3 else 4)
        (fun j : Fin 2 ↦ if j.1 = 0 then 5 else 7))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩,
      labelRange_of_nonempty (L := {1, 3, 4, 5, 7}) ⟨1, by decide⟩ ▸ by decide⟩,
    ⟨{0, 1}, ⟨topIsoOfBij (Sum.elim (fun i : Fin 2 ↦ (i.1 : ℤ)) Fin.elim0)
      (by decide) (by decide) (by decide) (by decide) (fun _ j ↦ Fin.elim0 j)
      (fun j _ ↦ Fin.elim0 j)⟩, labelRange_of_nonempty (L := {0, 1}) ⟨0, by decide⟩ ▸ by decide⟩,
    ⟨{-1, 0, 1}, ⟨topIsoOfBij (Sum.elim (fun i : Fin 3 ↦ (i.1 : ℤ) - 1) Fin.elim0)
      (by decide) (by decide) (by decide) (by decide) (fun _ j ↦ Fin.elim0 j)
      (fun j _ ↦ Fin.elim0 j)⟩,
      labelRange_of_nonempty (L := {-1, 0, 1}) ⟨0, by decide⟩ ▸ by decide⟩⟩

private lemma completeGraph_upper_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ L : Finset ℤ, IsSumLabelingWith (⊤ : SimpleGraph (Fin n)) (2 * n - 3) L ∧
      labelRange L = 4 * n - 6 := by
  let L : Finset ℤ :=
    Icc (2 * (n : ℤ) - 3) (3 * (n : ℤ) - 4) ∪ Icc (4 * (n : ℤ) - 5) (6 * (n : ℤ) - 9)
  let lbl : Fin n ⊕ Fin (2 * n - 3) → ℤ :=
    Sum.elim (fun i ↦ 2 * (n : ℤ) - 3 + i.1) (fun j ↦ 4 * (n : ℤ) - 5 + j.1)
  have hbd : ∀ z ∈ L, 2 * (n : ℤ) - 3 ≤ z ∧ z ≤ 6 * (n : ℤ) - 9 := fun z hz ↦ by
    rcases mem_union.mp hz with h | h <;> rw [mem_Icc] at h <;> omega
  have hrng := labelRange_eq_of_bounds (L := L)
    ⟨2 * (n : ℤ) - 3, mem_union_left _ (mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
    (a := 2 * (n : ℤ) - 3) (b := 6 * (n : ℤ) - 9)
    (mem_union_left _ (mem_Icc.mpr ⟨le_rfl, by omega⟩)) (fun z hz ↦ (hbd z hz).1)
    (mem_union_right _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)) (fun z hz ↦ (hbd z hz).2)
  refine ⟨L, ⟨fun z hz ↦ by have := (hbd z hz).1; omega, ⟨topIsoOfBij lbl ?_ ?_ ?_ ?_ ?_ ?_⟩⟩,
    by omega⟩
  · rintro (i | j)
    · exact mem_union_left _ (mem_Icc.mpr ⟨by dsimp [lbl]; omega,
        by have := i.2; dsimp [lbl]; omega⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by dsimp [lbl]; omega,
        by have := j.2; dsimp [lbl]; omega⟩)
  · rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by dsimp [lbl] at hEq; omega))
    · have := i₁.2; have := j₂.2; dsimp [lbl] at hEq; omega
    · have := j₁.2; have := i₂.2; dsimp [lbl] at hEq; omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp [lbl] at hEq; omega))
  · intro y hy; rcases mem_union.mp hy with h | h <;> rw [mem_Icc] at h
    · exact ⟨Sum.inl ⟨(y - (2 * n - 3)).toNat, by omega⟩, by dsimp [lbl]; omega⟩
    · exact ⟨Sum.inr ⟨(y - (4 * n - 5)).toNat, by omega⟩, by dsimp [lbl]; omega⟩
  · intro i i'
    refine ⟨fun ⟨hne, _⟩ h ↦ hne (congrArg (fun u : Fin n ↦ lbl (Sum.inl u)) h), fun hne ↦ ?_⟩
    have := i.2; have := i'.2; have := Fin.val_ne_of_ne hne
    exact ⟨by dsimp [lbl]; omega, mem_union_right _ (mem_Icc.mpr (by dsimp [lbl]; omega))⟩
  · intro i j ⟨_, hs⟩; have h := (hbd _ hs).2; have := i.2; have := j.2; dsimp [lbl] at h; omega
  · intro j j' ⟨_, hs⟩; have h := (hbd _ hs).2; have := j.2; have := j'.2; dsimp [lbl] at h; omega

/-- For `n ≥ 2`, `sumNumber (⊤ : SimpleGraph (Fin n)) ≤ if n = 3 then 2 else 2 * n - 3`. -/
lemma sumNumber_top_le {n : ℕ} (hn : 2 ≤ n) :
    sumNumber (⊤ : SimpleGraph (Fin n)) ≤ if n = 3 then 2 else 2 * n - 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨_, hL, _⟩ := completeGraph_small_upper.1
    simpa using sumNumber_le_of_isSumLabelingWith hL
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · obtain ⟨_, hL, _⟩ := completeGraph_small_upper.2.1
    simpa using sumNumber_le_of_isSumLabelingWith hL
  · obtain ⟨_, hL, _⟩ := completeGraph_upper_ge_four hn4
    simp only [show n ≠ 3 by omega, ↓reduceIte]; exact sumNumber_le_of_isSumLabelingWith hL

/-! ### 2. Label Order Helpers, Isolation, Non-Vanishing, and Chen Disjointness -/

private def negIso (L : Finset ℤ) : inducedSumGraph L ≃g inducedSumGraph (L.image (-·)) where
  toFun x := ⟨-x.1, mem_image_of_mem _ x.2⟩
  invFun y := ⟨-y.1, by obtain ⟨x, hx, hxy⟩ := mem_image.mp y.2; simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := Subtype.ext (neg_neg y.1)
  map_rel_iff' {u v} := by
    simp only [inducedSumGraph_adj, Equiv.coe_fn_mk, ne_eq, neg_inj]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun ⟨hne, hm⟩ ↦ ⟨hne, neg_add u.1 v.1 ▸ mem_image_of_mem _ hm⟩⟩
    obtain ⟨w, hw, _⟩ := mem_image.mp hm; exact ⟨hne, (by linarith : u.1 + v.1 = w) ▸ hw⟩

private lemma mem_S_of_add_mem_L {n k : ℕ} {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L) {x s : ℤ}
    (hx : x ∈ L) (hs : s ∈ vertexLabels e) (hne : x ≠ s) (hsum : x + s ∈ L) :
    x ∈ vertexLabels e := by
  obtain ⟨u, _, hu⟩ := mem_image.mp hs
  have hadj : (addIsolated (⊤ : SimpleGraph (Fin n)) k).Adj (e.symm ⟨x, hx⟩) (Sum.inl u) := by
    rw [← e.map_adj_iff, e.apply_symm_apply, inducedSumGraph_adj, hu]; exact ⟨hne, hsum⟩
  rcases hw : e.symm ⟨x, hx⟩ with v | i
  · exact mem_image.mpr ⟨v, mem_univ v, by simpa using (congrArg (fun z ↦ (e z).1) hw).symm⟩
  · rw [hw] at hadj; exact absurd hadj addIsolated_adj_inr_inl

private lemma card_neighbors_le_of_adj {n k : ℕ} {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L) {x : ℤ} (hx : x ∈ L)
    (T : Finset ℤ) (hT : ∀ y ∈ T, y ∈ L ∧ x ≠ y ∧ x + y ∈ L) : T.card ≤ n - 1 := by
  have hc := (card_le_card (fun y hy ↦ mem_image.mpr ⟨⟨y, (hT y hy).1⟩,
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (inducedSumGraph_adj.mpr (hT y hy).2), rfl⟩ :
    T ⊆ ((inducedSumGraph L).neighborFinset ⟨x, hx⟩).image Subtype.val)).trans card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc; refine hc.trans ?_
  rcases hw : e.symm ⟨x, hx⟩ with v | i
  · rw [show (⟨x, hx⟩ : L) = e (Sum.inl v) from (hw ▸ e.apply_symm_apply ⟨x, hx⟩).symm,
      degree_in_inducedSumGraph_eq e v, completeGraph_degree]
  · have hnb : (inducedSumGraph L).neighborFinset ⟨x, hx⟩ = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy ↦ by
        rw [SimpleGraph.mem_neighborFinset, ← e.apply_symm_apply ⟨x, hx⟩, hw,
          ← e.apply_symm_apply y, e.map_adj_iff] at hy
        rcases hy' : e.symm y with w | j <;> rw [hy'] at hy
        exacts [addIsolated_adj_inr_inl hy, addIsolated_adj_inr_inr hy]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, card_empty]; exact Nat.zero_le _

private lemma vertexLabels_sorted {n k : ℕ} {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L) :
    ∃ a : Fin n → ℤ, StrictMono a ∧ (∀ i, a i ∈ vertexLabels e) ∧
      (∀ x ∈ vertexLabels e, ∃ i, a i = x) ∧ (∀ {i j}, i ≠ j → a i + a j ∈ L) := by
  have hcard : (vertexLabels e).card = n := by simpa [Fintype.card_fin] using card_vertexLabels e
  let a := (vertexLabels e).orderEmbOfFin hcard
  have ha_mem : ∀ i, a i ∈ vertexLabels e := (vertexLabels e).orderEmbOfFin_mem hcard
  have ha_img : univ.image a = vertexLabels e := eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨j, _, hj⟩ := mem_image.mp hx; hj ▸ ha_mem j)
    (by rw [card_image_of_injective _ a.injective, card_univ, Fintype.card_fin, hcard])
  refine ⟨a, a.strictMono, ha_mem, fun x hx ↦ let ⟨i, _, hi⟩ := mem_image.mp (ha_img ▸ hx); ⟨i, hi⟩,
    fun {i j} hij ↦ ?_⟩
  obtain ⟨u, _, hu⟩ := mem_image.mp (ha_mem i); obtain ⟨v, _, hv⟩ := mem_image.mp (ha_mem j)
  have hadj := e.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr
    ((SimpleGraph.top_adj u v).mpr fun h ↦ a.injective.ne hij (by rw [← hu, ← hv, h])))
  rw [inducedSumGraph_adj, hu, hv] at hadj; exact hadj.2

private lemma range_ge_of_disjoint_Icc {L B' : Finset ℤ} (hL : L.Nonempty)
    (hdisj : Disjoint B' L) (hsub : B' ⊆ Icc (L.min' hL) (L.max' hL)) :
    L.card + B'.card ≤ labelRange L + 1 := by
  have hc := card_le_card (union_subset hsub
    fun x hx ↦ mem_Icc.mpr ⟨L.min'_le x hx, L.le_max' x hx⟩)
  rw [card_union_of_disjoint hdisj, Int.card_Icc] at hc
  have := L.min'_le _ (L.max'_mem hL)
  have : ((L.max' hL + 1 - L.min' hL).toNat : ℤ) = L.max' hL + 1 - L.min' hL :=
    Int.toNat_of_nonneg (by omega)
  have := intCast_labelRange hL; omega

private lemma completeGraph_zero_notMem_of_four_le {n k : ℕ} (hn : 4 ≤ n) {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L) : (0 : ℤ) ∉ L := by
  have hk : 1 ≤ k := by
    by_contra hlt; have hk0 : k = 0 := by omega
    subst hk0
    have hS : (vertexLabels e).card = n := by simpa [Fintype.card_fin] using card_vertexLabels e
    have hL : L.card = n := by simpa [Fintype.card_fin] using card_eq_add_isolated e
    have hSL : vertexLabels e = L := eq_of_subset_of_card_le (vertexLabels_subset e) (by omega)
    obtain ⟨a, ha_mono, _, ha_surj, ha_add⟩ := vertexLabels_sorted e
    have := ha_mono (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩)
    have := ha_mono (Fin.lt_def.mpr (by dsimp; omega) : (⟨1, by omega⟩ : Fin n) < ⟨2, by omega⟩)
    have := ha_mono (Fin.lt_def.mpr (by dsimp; omega) : (⟨2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩)
    have hle : ∀ i : Fin n, a ⟨0, by omega⟩ ≤ a i ∧ a i ≤ a ⟨n - 1, by omega⟩ := fun i ↦
      ⟨ha_mono.monotone (Fin.le_def.mpr (by dsimp; omega)),
       ha_mono.monotone (Fin.le_def.mpr (by have := i.2; dsimp; omega))⟩
    by_cases hpos : 0 < a ⟨2, by omega⟩
    · have hm : a ⟨2, by omega⟩ + a ⟨n - 1, by omega⟩ ∈ vertexLabels e :=
        hSL.symm ▸ ha_add (Fin.ne_of_val_ne (by dsimp; omega))
      obtain ⟨i, hi⟩ := ha_surj _ hm; have := (hle i).2; omega
    · have hm : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ∈ vertexLabels e :=
        hSL.symm ▸ ha_add (Fin.ne_of_val_ne (by dsimp; omega))
      obtain ⟨j, hj⟩ := ha_surj _ hm; have := (hle j).1; omega
  intro hz
  have hcardL : L.card = n + k := by simpa [Fintype.card_fin] using card_eq_add_isolated e
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hz]; omega : 0 < (L.erase 0).card)
  refine not_isIsolated_zero_of_exists_ne hz ⟨y, (mem_erase.mp hy).2, (mem_erase.mp hy).1⟩
    ⟨e (Sum.inr ⟨0, hk⟩), fun z hadj ↦ ?_⟩
  rw [← e.apply_symm_apply z, e.map_adj_iff] at hadj
  rcases hz' : e.symm z with w | j <;> rw [hz'] at hadj
  exacts [addIsolated_adj_inr_inl hadj, addIsolated_adj_inr_inr hadj]

private lemma chen_three_pos_core {n k : ℕ} (hn : 4 ≤ n) {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L)
    (h3 : 3 ≤ ((vertexLabels e).filter (0 < ·)).card) :
    2 * n - 3 ≤ k ∧ 4 * n - 6 ≤ labelRange L ∧
      (∀ u v : Fin n, u ≠ v → (e (Sum.inl u)).1 + (e (Sum.inl v)).1 ∈ L \ vertexLabels e) := by
  have hz := completeGraph_zero_notMem_of_four_le hn e
  obtain ⟨a, ha_mono, ha_mem, ha_surj, ha_add⟩ := vertexLabels_sorted e
  let i0 : Fin n := ⟨0, by omega⟩; let il : Fin n := ⟨n - 1, by omega⟩
  let im2 : Fin n := ⟨n - 2, by omega⟩; let im3 : Fin n := ⟨n - 3, by omega⟩
  have hpos3 : 0 < a im3 := by
    by_contra hle
    have hsub : (vertexLabels e).filter (0 < ·) ⊆ {a im2, a il} := fun x hx ↦ by
      obtain ⟨hxS, hxpos⟩ := mem_filter.mp hx; obtain ⟨i, rfl⟩ := ha_surj x hxS
      have hlt : im3 < i := by by_contra hge; have := ha_mono.monotone (not_lt.mp hge); omega
      have : n - 3 < i.1 := by simpa [im3] using Fin.lt_def.mp hlt
      have := i.2
      by_cases h1 : i.1 = n - 2
      · rw [show i = im2 from Fin.ext h1]; exact mem_insert_self _ _
      · rw [show i = il from Fin.ext (by dsimp [il]; omega)]
        exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card hsub).trans card_le_two; omega
  have hle_last : ∀ u : Fin n, a u ≤ a il :=
    fun u ↦ ha_mono.monotone (Fin.le_def.mpr (by have := u.2; dsimp [il]; omega))
  have hgt_last_nS : ∀ {x : ℤ}, a il < x → x ∉ vertexLabels e := fun hgt hm ↦ by
    obtain ⟨u, hu⟩ := ha_surj _ hm; have := hle_last u; omega
  have han1_pos : 0 < a il := lt_trans hpos3 (ha_mono (Fin.lt_def.mpr (by dsimp [im3, il]; omega)))
  have not_add_last : ∀ {i : Fin n}, i.1 < n - 1 → a i + a il ∉ vertexLabels e := fun {i} hi hm ↦ by
    obtain ⟨k0, hk0⟩ := ha_surj _ hm
    have := ha_mono (Fin.lt_def.mpr (by dsimp [il]; omega) : i < il); have := hle_last k0
    have : a i ≠ 0 := fun h0 ↦ hz (vertexLabels_subset e (h0 ▸ ha_mem i))
    let m : Fin n := if k0 = im3 then im2 else im3
    have hm_ne_k : m ≠ k0 := fun h ↦ by
      dsimp [m] at h; split_ifs at h with hk
      · rw [hk] at h; exact absurd (congrArg Fin.val h) (by dsimp [im2, im3]; omega)
      · exact hk h.symm
    have hm_ne_l : m ≠ il := fun h ↦ by
      dsimp [m] at h; split_ifs at h <;>
        exact absurd (congrArg Fin.val h) (by dsimp [im2, im3, il]; omega)
    have : 0 < a m := by
      have := ha_mono (Fin.lt_def.mpr (by dsimp [im3, im2]; omega) : im3 < im2)
      dsimp [m]; split_ifs <;> omega
    exact hgt_last_nS (by omega) (mem_S_of_add_mem_L e (ha_add hm_ne_l) (ha_mem i) (by omega)
      (by rw [show (a m + a il) + a i = a m + a k0 by linarith [hk0]]; exact ha_add hm_ne_k))
  let A := ((univ : Finset (Fin n)).erase i0).image (fun j ↦ a j + a i0)
  let B := (((univ : Finset (Fin n)).erase i0).erase il).image (fun j ↦ a j + a il)
  have hA_sub : A ⊆ L := fun _ hy ↦
    let ⟨_, hj, h⟩ := mem_image.mp hy; h ▸ ha_add (mem_erase.mp hj).1
  have hB_sub : B ⊆ L := fun _ hy ↦
    let ⟨_, hj, h⟩ := mem_image.mp hy; h ▸ ha_add (mem_erase.mp hj).1
  have hBS : Disjoint B (vertexLabels e) := disjoint_left.mpr fun _ hyB hyS ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyB
    have : j.1 ≠ n - 1 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
    exact not_add_last (by have := j.2; omega) hyS
  have hAB : Disjoint A B := disjoint_left.mpr fun _ hyA hyB ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.mp hyA; obtain ⟨j, hj, hj_eq⟩ := mem_image.mp hyB
    have : j.1 ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
    have := ha_mono (Fin.lt_def.mpr (by dsimp [i0]; omega) : i0 < j); have := hle_last i; omega
  have ha0_nz : a i0 ≠ 0 := fun h0 ↦ hz (vertexLabels_subset e (h0 ▸ ha_mem i0))
  have hAS : Disjoint A (vertexLabels e) := disjoint_left.mpr fun _ hyA hyS ↦ by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyA
    have hj0 : j.1 ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
    by_cases hj1 : j = il
    · rw [hj1, add_comm] at hyS; exact not_add_last (by dsimp [i0]; omega) hyS
    · have hj_lt : j.1 < n - 1 := by
        have : j.1 ≠ n - 1 := fun h ↦ hj1 (Fin.ext h); have := j.2; omega
      obtain ⟨k0, hk0⟩ := ha_surj _ hyS
      rcases lt_or_gt_of_ne ha0_nz with ha0_neg | ha0_pos
      · have : a j < a il := ha_mono (Fin.lt_def.mpr (by dsimp [il]; exact hj_lt))
        have hk_lt : k0 < il := ha_mono.lt_iff_lt.mp (by omega)
        have := ha_mono (Fin.lt_def.mpr (by dsimp [i0]; omega) : i0 < j)
        exact not_add_last hj_lt (mem_S_of_add_mem_L e (ha_add hj1) (ha_mem i0) (by omega)
          (by rw [show (a j + a il) + a i0 = a il + a k0 by linarith [hk0]]
              exact ha_add hk_lt.ne'))
      · by_cases hk_last : k0 = il
        · let m : Fin n := if j.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
          have hm_ne_j : m ≠ j := fun h ↦ by
            dsimp [m] at h; split_ifs at h with hj_one
            · exact absurd (congrArg Fin.val h) (by dsimp; omega)
            · exact hj_one (congrArg Fin.val h).symm
          have hm0 : i0 < m := by
            dsimp [m]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp [i0]; omega)
          have hm_l : m ≠ il := fun h ↦ by
            dsimp [m] at h; split_ifs at h <;>
              exact absurd (congrArg Fin.val h) (by dsimp [il]; omega)
          have := ha_mono hm0; have := hle_last i0
          have hj_eq : a j + a i0 = a il := by rw [← hk0, hk_last]
          exact hgt_last_nS (by omega) (mem_S_of_add_mem_L e (ha_add hm_ne_j.symm) (ha_mem i0)
            (by omega) (by rw [show (a j + a m) + a i0 = a il + a m by linarith]
                           exact ha_add hm_l.symm))
        · exact hgt_last_nS (x := a i0 + a il) (by omega) (mem_S_of_add_mem_L e
            (ha_add (Fin.ne_of_val_ne (by dsimp [i0, il]; omega))) (ha_mem j)
            (by have := hle_last j; omega)
            (by rw [show (a i0 + a il) + a j = a il + a k0 by linarith [hk0]]
                exact ha_add (Ne.symm hk_last)))
  have hA_card : A.card = n - 1 := by
    rw [card_image_of_injective _ (fun _ _ h ↦ ha_mono.injective (by omega)),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hB_card : B.card = n - 2 := by
    have hm : il ∈ (univ : Finset (Fin n)).erase i0 :=
      mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i0, il]; omega), mem_univ _⟩
    rw [card_image_of_injective _ (fun _ _ h ↦ ha_mono.injective (by omega)),
      card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  have hS_card : (vertexLabels e).card = n := by simpa [Fintype.card_fin] using card_vertexLabels e
  have hL_eq : L.card = n + k := by simpa [Fintype.card_fin] using card_eq_add_isolated e
  have hL_card : 3 * n - 3 ≤ L.card := by
    have hc := card_le_card (union_subset (union_subset (vertexLabels_subset e) hA_sub) hB_sub)
    rw [union_assoc, card_union_of_disjoint (disjoint_union_right.mpr ⟨hAS.symm, hBS.symm⟩),
      card_union_of_disjoint hAB, hS_card, hA_card, hB_card] at hc; omega
  have hrange : 4 * n - 6 ≤ labelRange L := by
    have hLne : L.Nonempty := card_pos.mp (by omega)
    let B' := B.image (fun x ↦ x - |a i0|)
    have : B'.card = n - 2 := by rw [card_image_of_injective _ (fun _ _ h ↦ by omega), hB_card]
    have hdisj : Disjoint B' L := disjoint_left.mpr fun _ hyB' hyL ↦ by
      obtain ⟨x, hxB, rfl⟩ := mem_image.mp hyB'; obtain ⟨i, hi, rfl⟩ := mem_image.mp hxB
      have : i.1 ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h)
      rcases lt_or_gt_of_ne ha0_nz with ha0_neg | ha0_pos
      · rw [abs_of_neg ha0_neg, sub_neg_eq_add] at hyL; have hx_nS := disjoint_left.mp hBS hxB
        exact hx_nS (mem_S_of_add_mem_L e (hB_sub hxB) (ha_mem i0)
          (fun h ↦ hx_nS (h ▸ ha_mem i0)) hyL)
      · rw [abs_of_pos ha0_pos] at hyL
        have := ha_mono (Fin.lt_def.mpr (by dsimp [i0]; omega) : i0 < i)
        have := ha_mono (Fin.lt_def.mpr (by dsimp [i0, il]; omega) : i0 < il)
        exact hgt_last_nS (by omega) (mem_S_of_add_mem_L e hyL (ha_mem i0) (by omega)
          (by rw [sub_add_cancel]; exact ha_add (mem_erase.mp hi).1))
    have hsub : B' ⊆ Icc (L.min' hLne) (L.max' hLne) := fun _ hyB' ↦ by
      obtain ⟨_, hxB, rfl⟩ := mem_image.mp hyB'; obtain ⟨i, hi, rfl⟩ := mem_image.mp hxB
      have : i.1 ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h)
      have : i.1 ≠ n - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
      rcases lt_or_gt_of_ne ha0_nz with ha0_neg | ha0_pos
      · rw [abs_of_neg ha0_neg, sub_neg_eq_add]
        have := ha_mono.monotone (Fin.le_def.mpr (by dsimp; omega) : ⟨1, by omega⟩ ≤ i)
        have := ha_mono.monotone (Fin.le_def.mpr (by have := i.2; dsimp [im2]; omega) : i ≤ im2)
        have := L.min'_le _ (ha_add (Fin.ne_of_val_ne (by dsimp [i0]; omega) : i0 ≠ ⟨1, by omega⟩))
        have := L.le_max' _ (ha_add (Fin.ne_of_val_ne (by dsimp [im2, il]; omega) : im2 ≠ il))
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [abs_of_pos ha0_pos]
        have := ha_mono (Fin.lt_def.mpr (by dsimp [i0]; omega) : i0 < i)
        have := L.min'_le _ (vertexLabels_subset e (ha_mem il))
        have := L.le_max' _ (hB_sub (mem_image_of_mem _ hi))
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have := range_ge_of_disjoint_Icc hLne hdisj hsub; omega
  have hsum_free : ∀ i j : Fin n, i < j → a i + a j ∈ L \ vertexLabels e := fun i j hij ↦ by
    refine mem_sdiff.mpr ⟨ha_add hij.ne, ?_⟩
    by_cases hi0 : i = i0
    · exact disjoint_left.mp hAS (mem_image.mpr
        ⟨j, mem_erase.mpr ⟨(hi0 ▸ hij).ne', mem_univ _⟩, by rw [hi0, add_comm]⟩)
    · by_cases hj1 : j = il
      · rw [hj1]
        exact not_add_last (by have := Fin.lt_def.mp (hj1 ▸ hij); dsimp [il] at this; exact this)
      · intro hm; obtain ⟨k0, hk0⟩ := ha_surj _ hm
        have hj_ne0 : j ≠ i0 := fun h ↦ by
          have := Fin.lt_def.mp hij; have := congrArg Fin.val h; dsimp [i0] at this; omega
        by_cases hk_last : k0 = il
        · have hyA : a i0 + a j ∈ A :=
            mem_image.mpr ⟨j, mem_erase.mpr ⟨hj_ne0, mem_univ _⟩, add_comm _ _⟩
          have hy_nS := disjoint_left.mp hAS hyA
          exact hy_nS (mem_S_of_add_mem_L e (hA_sub hyA) (ha_mem i) (fun h ↦ hy_nS (h ▸ ha_mem i))
            (by rw [hk_last] at hk0; rw [show (a i0 + a j) + a i = a i0 + a il by linarith]
                exact ha_add (Fin.ne_of_val_ne (by dsimp [i0, il]; omega))))
        · have hyB : a j + a il ∈ B :=
            mem_image.mpr ⟨j, mem_erase.mpr ⟨hj1, mem_erase.mpr ⟨hj_ne0, mem_univ _⟩⟩, rfl⟩
          have hy_nS := disjoint_left.mp hBS hyB
          exact hy_nS (mem_S_of_add_mem_L e (hB_sub hyB) (ha_mem i) (fun h ↦ hy_nS (h ▸ ha_mem i))
            (by rw [show (a j + a il) + a i = a il + a k0 by linarith [hk0]]
                exact ha_add (Ne.symm hk_last)))
  refine ⟨by omega, hrange, fun u v huv ↦ ?_⟩
  obtain ⟨i, hi⟩ := ha_surj _ (mem_image_of_mem _ (mem_univ u))
  obtain ⟨j, hj⟩ := ha_surj _ (mem_image_of_mem _ (mem_univ v))
  have hij : i ≠ j := fun h ↦ huv (Sum.inl.inj (e.injective (Subtype.ext (by rw [← hi, ← hj, h]))))
  rcases lt_or_gt_of_ne hij with h | h
  · rw [← hi, ← hj]; exact hsum_free i j h
  · rw [← hi, ← hj, add_comm]; exact hsum_free j i h

/-- For `n ≥ 4`, if an integral sum labeling of `(⊤ : SimpleGraph (Fin n))` assigns at least `3`
positive labels to vertices of `K_n`, then at least `2 * n - 3` isolated vertices are needed and
all vertex pair sums lie in `L \ vertexLabels e`. -/
theorem completeGraph_vertexLabels_sumFree_of_three_pos {n k : ℕ} (hn : 4 ≤ n) {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L)
    (h3 : 3 ≤ ((vertexLabels e).filter (0 < ·)).card) :
    2 * n - 3 ≤ k ∧
      ∀ u v : Fin n, u ≠ v → (e (Sum.inl u)).1 + (e (Sum.inl v)).1 ∈ L \ vertexLabels e :=
  let ⟨hk, _, hsf⟩ := chen_three_pos_core hn e h3; ⟨hk, hsf⟩

/-! ### 3. Lemma 8.2 (`n = 2, 3`) -/

private lemma sumNumber_three_ge_two : 2 ≤ sumNumber (⊤ : SimpleGraph (Fin 3)) := by
  have hmem : ∃ L : Finset ℤ,
      IsSumLabelingWith (⊤ : SimpleGraph (Fin 3)) (sumNumber (⊤ : SimpleGraph (Fin 3))) L :=
    Nat.sInf_mem (s := {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith (⊤ : SimpleGraph (Fin 3)) k L})
      (let ⟨L₀, hL₀, _⟩ := completeGraph_small_upper.2.1; ⟨2, L₀, hL₀⟩)
  obtain ⟨L, hp, ⟨e⟩⟩ := hmem
  obtain ⟨a, ha_mono, ha_mem, ha_surj, ha_add⟩ := vertexLabels_sorted e
  have := hp _ (vertexLabels_subset e (ha_mem 0))
  have := ha_mono (by decide : (0 : Fin 3) < 1); have := ha_mono (by decide : (1 : Fin 3) < 2)
  have nmem : ∀ {x : ℤ}, a 2 < x → x ∉ vertexLabels e := fun hgt hm ↦ by
    obtain ⟨j, rfl⟩ := ha_surj _ hm
    have := ha_mono.monotone (by fin_cases j <;> decide : j ≤ 2); omega
  have hc := card_le_card (insert_subset_iff.mpr
    ⟨mem_sdiff.mpr ⟨ha_add (by decide), nmem (by omega)⟩,
     singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ha_add (by decide), nmem (by omega)⟩)⟩ :
    ({a 0 + a 2, a 1 + a 2} : Finset ℤ) ⊆ L \ vertexLabels e)
  rw [card_pair (by omega)] at hc
  have := card_sdiff_add_card_eq_card (vertexLabels_subset e)
  have : (vertexLabels e).card = 3 := by simpa [Fintype.card_fin] using card_vertexLabels e
  have : L.card = 3 + sumNumber (⊤ : SimpleGraph (Fin 3)) := by
    simpa [Fintype.card_fin] using card_eq_add_isolated e
  omega

/-- **Lemma 8.2**: exact spum, sum-diameter, integral spum, and integral sum-diameter for
`K_2` and `K_3`. -/
theorem completeGraph_two_three_eq :
    (sumDiameter (⊤ : SimpleGraph (Fin 2)) = 2 ∧ spum (⊤ : SimpleGraph (Fin 2)) = 2) ∧
    (sumDiameter (⊤ : SimpleGraph (Fin 3)) = 6 ∧ spum (⊤ : SimpleGraph (Fin 3)) = 6) ∧
    (integralSumDiameter (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      ispum (⊤ : SimpleGraph (Fin 2)) = 1) ∧
    (integralSumDiameter (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      ispum (⊤ : SimpleGraph (Fin 3)) = 2) := by
  obtain ⟨⟨L₂, hL₂, hr₂⟩, ⟨L₃, hL₃, hr₃⟩, ⟨Li₂, hLi₂, hri₂⟩, ⟨Li₃, hLi₃, hri₃⟩⟩ :=
    completeGraph_small_upper
  have hσ₂ : sumNumber (⊤ : SimpleGraph (Fin 2)) = 1 := le_antisymm
    (sumNumber_le_of_isSumLabelingWith hL₂)
    (sumNumber_pos_of_no_isolated (completeGraph_not_isIsolated (by decide)))
  have hσ₃ : sumNumber (⊤ : SimpleGraph (Fin 3)) = 2 :=
    le_antisymm (sumNumber_le_of_isSumLabelingWith hL₃) sumNumber_three_ge_two
  have hζ₂ : integralSumNumber (⊤ : SimpleGraph (Fin 2)) = 0 :=
    Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith hLi₂)
  have hζ₃ : integralSumNumber (⊤ : SimpleGraph (Fin 3)) = 0 :=
    Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith hLi₃)
  have hspum₂_le : spum (⊤ : SimpleGraph (Fin 2)) ≤ 2 := by
    rw [← hσ₂] at hL₂; have := spum_le_of_labeling hL₂; omega
  have hspum₃_le : spum (⊤ : SimpleGraph (Fin 3)) ≤ 6 := by
    rw [← hσ₃] at hL₃; have := spum_le_of_labeling hL₃; omega
  have hispum₂_le : ispum (⊤ : SimpleGraph (Fin 2)) ≤ 1 := by
    rw [← hζ₂] at hLi₂; have := ispum_le_of_labeling hLi₂; omega
  have hispum₃_le : ispum (⊤ : SimpleGraph (Fin 3)) ≤ 2 := by
    rw [← hζ₃] at hLi₃; have := ispum_le_of_labeling hLi₃; omega
  have hsd₂_ge : 2 ≤ sumDiameter (⊤ : SimpleGraph (Fin 2)) := by
    have h := sumDiameter_ge_degree_bound (⊤ : SimpleGraph (Fin 2))
      (completeGraph_not_isIsolated (by decide))
    rw [Fintype.card_fin, completeGraph_maxDegree (by decide),
      completeGraph_minDegree (by decide)] at h; exact h
  have hsd₃_ge : 6 ≤ sumDiameter (⊤ : SimpleGraph (Fin 3)) :=
    le_sumDiameter_of_forall fun L ⟨hp, k, ⟨e⟩⟩ ↦ by
      obtain ⟨a, ha_mono, ha_mem, ha_surj, ha_add⟩ := vertexLabels_sorted e
      have := hp _ (vertexLabels_subset e (ha_mem 0))
      have := ha_mono (by decide : (0 : Fin 3) < 1); have := ha_mono (by decide : (1 : Fin 3) < 2)
      have hs01 := ha_add (by decide : (0 : Fin 3) ≠ 1)
      have hs02 := ha_add (by decide : (0 : Fin 3) ≠ 2)
      have hs12 := ha_add (by decide : (1 : Fin 3) ≠ 2)
      have hLne : L.Nonempty := ⟨a 0, vertexLabels_subset e (ha_mem 0)⟩
      let m := L.min' hLne
      have := hp m (L.min'_mem hLne); have := L.min'_le _ (vertexLabels_subset e (ha_mem 0))
      have := L.le_max' _ hs12; have := intCast_labelRange hLne; by_contra hlt
      rcases (by omega : a 0 = 1 ∨ a 0 = 2) with ha0_1 | ha0_2
      · have h1L : (1 : ℤ) ∈ L := ha0_1 ▸ vertexLabels_subset e (ha_mem 0)
        have h2345 : (2 : ℤ) ∈ L ∧ (3 : ℤ) ∈ L ∧ (4 : ℤ) ∈ L ∧ (5 : ℤ) ∈ L := by
          rcases (by omega : (a 1 = 2 ∧ a 2 = 3) ∨ (a 1 = 2 ∧ a 2 = 4)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ vertexLabels_subset e (ha_mem 1), h2 ▸ vertexLabels_subset e (ha_mem 2),
              by rw [ha0_1, h2] at hs02; exact hs02, by rw [h1, h2] at hs12; exact hs12⟩
          · exact ⟨h1 ▸ vertexLabels_subset e (ha_mem 1), by rw [ha0_1, h1] at hs01; exact hs01,
              h2 ▸ vertexLabels_subset e (ha_mem 2), by rw [ha0_1, h2] at hs02; exact hs02⟩
        exact absurd (card_neighbors_le_of_adj e h1L {2, 3, 4} fun y hy ↦ by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact ⟨by tauto, by omega, by tauto⟩) (by decide)
      · by_cases hm1 : m = 1
        · have h1_nS : (1 : ℤ) ∉ vertexLabels e := fun h1S ↦ by
            obtain ⟨j, hj⟩ := ha_surj 1 h1S; have := ha_mono.monotone (Fin.zero_le j); omega
          have h3_nL : (3 : ℤ) ∉ L := fun h3L ↦ h1_nS (mem_S_of_add_mem_L e
            (hm1 ▸ L.min'_mem hLne) (ha_mem 0) (by omega) (by rw [ha0_2]; exact h3L))
          have : a 1 ≠ 3 := fun h ↦ h3_nL (vertexLabels_subset e (h ▸ ha_mem 1)); omega
        · have h1 : a 1 = 3 := by omega
          have h2 : a 2 = 4 := by omega
          have h2L : (2 : ℤ) ∈ L := ha0_2 ▸ vertexLabels_subset e (ha_mem 0)
          have h3L : (3 : ℤ) ∈ L := h1 ▸ vertexLabels_subset e (ha_mem 1)
          have h4L : (4 : ℤ) ∈ L := h2 ▸ vertexLabels_subset e (ha_mem 2)
          have h5L : (5 : ℤ) ∈ L := by rw [ha0_2, h1] at hs01; exact hs01
          have h6L : (6 : ℤ) ∈ L := by rw [ha0_2, h2] at hs02; exact hs02
          have h7L : (7 : ℤ) ∈ L := by rw [h1, h2] at hs12; exact hs12
          exact absurd (card_neighbors_le_of_adj e h2L {3, 4, 5} fun y hy ↦ by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> exact ⟨by assumption, by omega, by assumption⟩)
            (by decide)
  have hisd_ge {m : ℕ} (hm : 1 ≤ m) : m - 1 ≤ integralSumDiameter (⊤ : SimpleGraph (Fin m)) :=
    le_integralSumDiameter_of_forall fun L ⟨k, ⟨e⟩⟩ ↦ by
      have : L.card = m + k := by simpa [Fintype.card_fin] using card_eq_add_isolated e
      have := card_le_labelRange_add_one L (card_pos.mp (by omega)); omega
  have := hisd_ge (m := 2) (by decide); have := hisd_ge (m := 3) (by decide)
  have := sumDiameter_le_spum (⊤ : SimpleGraph (Fin 2))
  have := sumDiameter_le_spum (⊤ : SimpleGraph (Fin 3))
  have := integralSumDiameter_le_ispum (⊤ : SimpleGraph (Fin 2))
  have := integralSumDiameter_le_ispum (⊤ : SimpleGraph (Fin 3))
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ### 4. Proposition 8.1, Lemma 8.3, and Remark 8.5 (`n ≥ 4`) -/

private lemma completeGraph_four_le_isol_and_range {n k : ℕ} (hn : 4 ≤ n) {L : Finset ℤ}
    (e : addIsolated (⊤ : SimpleGraph (Fin n)) k ≃g inducedSumGraph L) :
    2 * n - 3 ≤ k ∧ 4 * n - 6 ≤ labelRange L := by
  have hz := completeGraph_zero_notMem_of_four_le hn e
  have hcard : (vertexLabels e).card = n := by simpa [Fintype.card_fin] using card_vertexLabels e
  have hzS : (0 : ℤ) ∉ vertexLabels e := fun h ↦ hz (vertexLabels_subset e h)
  have hdisjS : Disjoint ((vertexLabels e).filter (0 < ·)) ((vertexLabels e).filter (· < 0)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunionS : (vertexLabels e).filter (0 < ·) ∪ (vertexLabels e).filter (· < 0) =
      vertexLabels e := by
    ext x; simp only [mem_union, mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hx ↦ ?_⟩
    rcases lt_trichotomy x 0 with h | rfl | h
    exacts [Or.inr ⟨hx, h⟩, absurd hx hzS, Or.inl ⟨hx, h⟩]
  have hsum : ((vertexLabels e).filter (0 < ·)).card + ((vertexLabels e).filter (· < 0)).card = n :=
    by rw [← card_union_of_disjoint hdisjS, hunionS, hcard]
  by_cases hpos3 : 3 ≤ ((vertexLabels e).filter (0 < ·)).card
  · let ⟨hk, hr, _⟩ := chen_three_pos_core hn e hpos3; exact ⟨hk, hr⟩
  by_cases hneg3 : 3 ≤ ((vertexLabels e).filter (· < 0)).card
  · let e' := e.trans (negIso L)
    have hV' : ((vertexLabels e').filter (0 < ·)) =
        ((vertexLabels e).filter (· < 0)).image (-·) := by
      ext y; simp only [e', vertexLabels_def, mem_filter, mem_image, mem_univ, true_and,
        RelIso.trans_apply]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨v, hv⟩, hy⟩
        exact ⟨(e (Sum.inl v)).1, ⟨⟨v, rfl⟩, by dsimp [negIso] at hv; omega⟩, hv⟩
      · rintro ⟨_, ⟨⟨v, rfl⟩, hv⟩, rfl⟩; exact ⟨⟨v, rfl⟩, by omega⟩
    have h3' : 3 ≤ ((vertexLabels e').filter (0 < ·)).card := by
      rw [hV', card_image_of_injective _ (fun _ _ h ↦ by omega)]; exact hneg3
    let ⟨hk, hr, _⟩ := chen_three_pos_core hn e' h3'; exact ⟨hk, labelRange_neg L ▸ hr⟩
  have hn4 : n = 4 := by omega
  subst hn4
  obtain ⟨a, ha_mono, ha_mem, ha_surj, ha_add⟩ := vertexLabels_sorted e
  have ha_nz : ∀ i : Fin 4, a i ≠ 0 := fun i h ↦ hzS (h ▸ ha_mem i)
  have := ha_mono (by decide : (0 : Fin 4) < 1); have := ha_mono (by decide : (1 : Fin 4) < 2)
  have := ha_mono (by decide : (2 : Fin 4) < 3)
  have hneg1 : a 1 < 0 := by
    by_contra hge
    have hc := card_le_card (fun _ hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hi
      refine mem_filter.mpr ⟨ha_mem i, ?_⟩
      rcases hi with rfl | rfl | rfl
      exacts [lt_of_le_of_ne (not_lt.mp hge) (ha_nz 1).symm, by omega, by omega] :
      ({1, 2, 3} : Finset (Fin 4)).image a ⊆ (vertexLabels e).filter (0 < ·))
    rw [card_image_of_injective _ ha_mono.injective] at hc
    exact hpos3 ((by decide : 3 ≤ ({1, 2, 3} : Finset (Fin 4)).card).trans hc)
  have hpos2 : 0 < a 2 := by
    by_contra hle
    have hc := card_le_card (fun _ hx ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; simp only [mem_insert, mem_singleton] at hi
      refine mem_filter.mpr ⟨ha_mem i, ?_⟩
      rcases hi with rfl | rfl | rfl
      exacts [by omega, hneg1, lt_of_le_of_ne (not_lt.mp hle) (ha_nz 2)] :
      ({0, 1, 2} : Finset (Fin 4)).image a ⊆ (vertexLabels e).filter (· < 0))
    rw [card_image_of_injective _ ha_mono.injective] at hc
    exact hneg3 ((by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans hc)
  have hs01 : a 0 + a 1 ∉ vertexLabels e := fun hm ↦ by
    obtain ⟨j, hj⟩ := ha_surj _ hm; have := ha_mono.monotone (Fin.zero_le j); omega
  have hs12 : a 1 + a 2 ∉ vertexLabels e := fun hm ↦ by
    obtain ⟨j, hj⟩ := ha_surj _ hm; fin_cases j <;> simp at hj <;> omega
  have hs23 : a 2 + a 3 ∉ vertexLabels e := fun hm ↦ by
    obtain ⟨j, hj⟩ := ha_surj _ hm
    have := ha_mono.monotone (by fin_cases j <;> decide : j ≤ 3); omega
  have hs02 : a 0 + a 2 ∉ vertexLabels e := fun hm ↦ by
    obtain ⟨j, hj⟩ := ha_surj _ hm
    have : a 0 + a 2 = a 1 := by fin_cases j <;> simp at hj <;> omega
    exact hs23 (mem_S_of_add_mem_L e (ha_add (by decide)) (ha_mem 0) (by omega)
      (by rw [show (a 2 + a 3) + a 0 = a 1 + a 3 by linarith]; exact ha_add (by decide)))
  have hs13 : a 1 + a 3 ∉ vertexLabels e := fun hm ↦ by
    obtain ⟨j, hj⟩ := ha_surj _ hm
    have : a 1 + a 3 = a 2 := by fin_cases j <;> simp at hj <;> omega
    exact hs01 (mem_S_of_add_mem_L e (ha_add (by decide)) (ha_mem 3) (by omega)
      (by rw [show (a 0 + a 1) + a 3 = a 0 + a 2 by linarith]; exact ha_add (by decide)))
  have hk_ge : 5 ≤ k := by
    let F : Finset ℤ := {a 0 + a 1, a 0 + a 2, a 1 + a 2, a 1 + a 3, a 2 + a 3}
    have hF_sub : F ⊆ L \ vertexLabels e := fun x hx ↦ by
      simp only [F, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_sdiff.mpr
        ⟨ha_add (by decide), by assumption⟩
    have hF_card : F.card = 5 := by
      dsimp [F]; rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_singleton]
    have := card_sdiff_add_card_eq_card (vertexLabels_subset e)
    have : L.card = 4 + k := by simpa [Fintype.card_fin] using card_eq_add_isolated e
    have := card_le_card hF_sub; omega
  refine ⟨hk_ge, ?_⟩
  have hL_card : 9 ≤ L.card := by have := card_eq_add_isolated e; simp at this; omega
  have hLne : L.Nonempty := card_pos.mp (by omega)
  have h0_lo : L.min' hLne ≤ 0 := by have := L.min'_le _ (vertexLabels_subset e (ha_mem 0)); omega
  have h0_hi : 0 ≤ L.max' hLne := by have := L.le_max' _ (vertexLabels_subset e (ha_mem 3)); omega
  have hr_ge9 := range_ge_of_disjoint_Icc hLne (disjoint_singleton_left.mpr hz)
    (singleton_subset_iff.mpr (mem_Icc.mpr ⟨h0_lo, h0_hi⟩))
  rw [card_singleton] at hr_ge9; by_contra hlt
  have hL9 : L.card = 9 := by omega
  have hr9 : labelRange L = 9 := by omega
  let x := L.min' hLne
  have hy_eq : L.max' hLne = x + 9 := by have := intCast_labelRange hLne; omega
  have h_eq : insert 0 L = Icc x (x + 9) := eq_of_subset_of_card_le (fun z hz' ↦ by
    rcases mem_insert.mp hz' with rfl | hzL
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · exact mem_Icc.mpr ⟨L.min'_le z hzL, hy_eq ▸ L.le_max' z hzL⟩)
    (by rw [card_insert_of_notMem hz, hL9, Int.card_Icc]; omega)
  have hx_neg : x ≤ -2 := by have := L.min'_le _ (vertexLabels_subset e (ha_mem 0)); omega
  have hx_pos : 2 ≤ x + 9 := by have := L.le_max' _ (vertexLabels_subset e (ha_mem 3)); omega
  have memL : ∀ z : ℤ, z ≠ 0 → x ≤ z → z ≤ x + 9 → z ∈ L := fun z hnz hlo hhi ↦
    (mem_insert.mp (h_eq ▸ mem_Icc.mpr ⟨hlo, hhi⟩)).resolve_left hnz
  by_cases hx4 : -4 ≤ x
  · exact absurd (card_neighbors_le_of_adj e (memL 1 (by omega) (by omega) (by omega))
      {-2, 2, 3, 4} fun y hy ↦ by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          exact ⟨memL _ (by omega) (by omega) (by omega), by omega,
            memL _ (by omega) (by omega) (by omega)⟩) (by decide)
  · exact absurd (card_neighbors_le_of_adj e (memL (-1) (by omega) (by omega) (by omega))
      {2, -2, -3, -4} fun y hy ↦ by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          exact ⟨memL _ (by omega) (by omega) (by omega), by omega,
            memL _ (by omega) (by omega) (by omega)⟩) (by decide)

private lemma completeGraph_all_spums_eq_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    integralSumDiameter (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      sumDiameter (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      ispum (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      spum (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 := by
  obtain ⟨L₀, hL₀, hr₀⟩ := completeGraph_upper_ge_four hn
  have hσ_le := sumNumber_le_of_isSumLabelingWith hL₀
  have hζ_ge : 2 * n - 3 ≤ integralSumNumber (⊤ : SimpleGraph (Fin n)) := by
    obtain ⟨_, ⟨e⟩, _⟩ := exists_ispum_labeling (⊤ : SimpleGraph (Fin n))
    exact (completeGraph_four_le_isol_and_range hn e).1
  have hζ_le := integralSumNumber_le_sumNumber (⊤ : SimpleGraph (Fin n))
  have hσ_eq : sumNumber (⊤ : SimpleGraph (Fin n)) = 2 * n - 3 := by omega
  have hζ_eq : integralSumNumber (⊤ : SimpleGraph (Fin n)) = 2 * n - 3 := by omega
  have hspum_le : spum (⊤ : SimpleGraph (Fin n)) ≤ 4 * n - 6 := by
    rw [← hσ_eq] at hL₀; have := spum_le_of_labeling hL₀; omega
  have hispum_le : ispum (⊤ : SimpleGraph (Fin n)) ≤ 4 * n - 6 := by
    have hi := hL₀.2; rw [← hζ_eq] at hi; have := ispum_le_of_labeling hi; omega
  have hisd_ge : 4 * n - 6 ≤ integralSumDiameter (⊤ : SimpleGraph (Fin n)) :=
    le_integralSumDiameter_of_forall fun _ ⟨_, ⟨e⟩⟩ ↦ (completeGraph_four_le_isol_and_range hn e).2
  have := integralSumDiameter_le_ispum (⊤ : SimpleGraph (Fin n))
  have := integralSumDiameter_le_sumDiameter (⊤ : SimpleGraph (Fin n))
  have := sumDiameter_le_spum (⊤ : SimpleGraph (Fin n))
  omega

/-- For `n ≥ 2`, `spum (⊤ : SimpleGraph (Fin n)) ≤ 4 * n - 6`. -/
lemma spum_top_le {n : ℕ} (hn : 2 ≤ n) : spum (⊤ : SimpleGraph (Fin n)) ≤ 4 * n - 6 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact completeGraph_two_three_eq.1.2.le
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · exact completeGraph_two_three_eq.2.1.2.le
  · exact (completeGraph_all_spums_eq_of_four_le hn4).2.2.2.le

/-- **Proposition 8.1**: for all `n ≥ 5`,
`integralSumDiameter K_n = sumDiameter K_n = ispum K_n = spum K_n = 4 * n - 6`. -/
theorem completeGraph_all_spums_eq_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    integralSumDiameter (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      sumDiameter (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      ispum (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      spum (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 :=
  completeGraph_all_spums_eq_of_four_le (by omega)

/-- **Lemma 8.3**: for `n = 4`,
`integralSumDiameter K_4 = sumDiameter K_4 = ispum K_4 = spum K_4 = 10`. -/
theorem completeGraph_four_eq :
    integralSumDiameter (⊤ : SimpleGraph (Fin 4)) = 10 ∧
      sumDiameter (⊤ : SimpleGraph (Fin 4)) = 10 ∧
      ispum (⊤ : SimpleGraph (Fin 4)) = 10 ∧
      spum (⊤ : SimpleGraph (Fin 4)) = 10 :=
  completeGraph_all_spums_eq_of_four_le (n := 4) (by decide)

/-! ### 5. Theorem 8.4: Sum-Diameter, Spum, and Sum Numbers for All `K_n` (`n ≥ 2`) -/

/-- Exact sum number $\sigma(K_n)$ for all `n ≥ 2`: `2` if `n = 3`, else `2 * n - 3`. -/
theorem sumNumber_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    sumNumber (⊤ : SimpleGraph (Fin n)) = if n = 3 then 2 else 2 * n - 3 := by
  have hle := sumNumber_top_le hn
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have := sumNumber_pos_of_no_isolated (completeGraph_not_isIsolated (n := 2) (by decide))
    simp at hle ⊢; omega
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · have := sumNumber_three_ge_two; simp at hle ⊢; omega
  simp only [show n ≠ 3 by omega, ↓reduceIte] at hle ⊢
  have := integralSumNumber_le_sumNumber (⊤ : SimpleGraph (Fin n))
  obtain ⟨_, ⟨e⟩, _⟩ := exists_ispum_labeling (⊤ : SimpleGraph (Fin n))
  have := (completeGraph_four_le_isol_and_range hn4 e).1; omega

/-- Exact integral sum number $\zeta(K_n)$ for all `n ≥ 2`: `0` if `n ≤ 3`, else `2 * n - 3`. -/
theorem integralSumNumber_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    integralSumNumber (⊤ : SimpleGraph (Fin n)) = if n ≤ 3 then 0 else 2 * n - 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨_, hL, _⟩ := completeGraph_small_upper.2.2.1
    simpa using Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith hL)
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · obtain ⟨_, hL, _⟩ := completeGraph_small_upper.2.2.2
    simpa using Nat.le_zero.mp (integralSumNumber_le_of_isIntegralSumLabelingWith hL)
  simp only [show ¬ n ≤ 3 by omega, ↓reduceIte]
  have hσ_le := sumNumber_top_le (by omega : 2 ≤ n)
  simp only [show n ≠ 3 by omega, ↓reduceIte] at hσ_le
  have := (integralSumNumber_le_sumNumber (⊤ : SimpleGraph (Fin n))).trans hσ_le
  obtain ⟨_, ⟨e⟩, _⟩ := exists_ispum_labeling (⊤ : SimpleGraph (Fin n))
  have := (completeGraph_four_le_isol_and_range hn4 e).1; omega

/-- **Theorem 8.4 (Part 1)**: for all `n ≥ 2`, `sumDiameter K_n = spum K_n = 4 * n - 6`. -/
theorem sumDiameter_completeGraph_eq_spum {n : ℕ} (hn : 2 ≤ n) :
    sumDiameter (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 ∧
      spum (⊤ : SimpleGraph (Fin n)) = 4 * n - 6 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact completeGraph_two_three_eq.1
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · exact completeGraph_two_three_eq.2.1
  · have h := completeGraph_all_spums_eq_of_four_le hn4; exact ⟨h.2.1, h.2.2.2⟩

/-- **Theorem 8.4 (Part 2)**: for all `n ≥ 2`,
`integralSumDiameter K_n = ispum K_n = if n ≤ 3 then n - 1 else 4 * n - 6`. -/
theorem integralSumDiameter_completeGraph_eq_ispum {n : ℕ} (hn : 2 ≤ n) :
    integralSumDiameter (⊤ : SimpleGraph (Fin n)) = (if n ≤ 3 then n - 1 else 4 * n - 6) ∧
      ispum (⊤ : SimpleGraph (Fin n)) = (if n ≤ 3 then n - 1 else 4 * n - 6) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using completeGraph_two_three_eq.2.2.1
  rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
  · simpa using completeGraph_two_three_eq.2.2.2
  simp only [show ¬ n ≤ 3 by omega, ↓reduceIte]
  have h := completeGraph_all_spums_eq_of_four_le hn4; exact ⟨h.1, h.2.2.1⟩

end Papers.arxiv_2107_09025
