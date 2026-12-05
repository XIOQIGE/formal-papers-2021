module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2102_08432.CompleteMultipartite

import Mathlib.Data.Set.Card

/-!
# Main Bounds for $\chi_{POC}(G; t)$ on Complete Multipartite and General Graphs

This module formalizes the exact lower bound and repaired Proposition `\ref{p2}`, Corollary
`\ref{cor}`, Theorem `\ref{mainth}` (cleared-denominator, guarded `ℝ`-ratio, and weaker
Section 1 bounds), the clique lower bound remark, and sharpness on complete multipartite graphs
from Fujita–Kitaev–Sato–Tong (`arXiv:2102.08432`), proved under standard Lean axioms.

## Main declarations

- `exists_isMOCPathSubgraph_cost_le`, `repairedMultipartiteG`, `repairedMultipartiteH`,
  `chiPOC_completeMultipartiteGraph_eq_repairedMultipartiteG`,
  `chiPOCBound_completeMultipartiteGraph_eq_repairedMultipartiteH`: exact MOC-path cost lower bound
  and repaired Proposition `\ref{p2}`.
- `chiPOCBound_completeMultipartiteGraph_le`, `chiPOCBound_completeMultipartiteGraph_fin_le`:
  Corollary `\ref{cor}`.
- `chiPOCBound_le_chromaticNumber_sub_one_mul_add_one`,
  `chiPOCBound_sub_one_div_chromaticNumber_sub_one_le`, `chiPOC_le_mul_chromaticNumber`,
  `chiPOCBound_le_mul_chromaticNumber`, `chiPOCBound_div_chromaticNumber_le`,
  `card_le_chiPOCBound_of_isClique`: Theorem `\ref{mainth}` and Section 1 / Section 4 remarks.
- `exists_weight_sharp_completeMultipartiteGraph`,
  `chiPOCBound_completeMultipartiteGraph_eq_of_le_card`,
  `chiPOCBound_sub_one_div_chromaticNumber_sub_one_completeMultipartiteGraph_eq`: sharpness on
  complete multipartite graphs with `∀ r, t ≤ Fintype.card (P r)`.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 118, 120–131): Theorem `\ref{mainth}` and weaker `t * χ(G)` bound.
  - Section 3 (lines 263–297): Proposition `\ref{p2}` and Corollary `\ref{cor}`.
  - Section 4 (lines 300–308, 366): proof of Theorem `\ref{mainth}`, sharpness, clique remark.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2102_08432

section Helpers

variable {V ι : Type*} {P : ι → Type*}

private lemma moc_ocf {t : ℕ} {w : (Σ r, P r) → Fin t} {H : Fin t → Finset (Σ r, P r)}
    (hH : IsMOC P w H) : IsOrderedCliqueFamily P w H := (isMOC_iff.mp hH).1

private lemma ocf_w_eq {t : ℕ} {w : (Σ r, P r) → Fin t} {H : Fin t → Finset (Σ r, P r)}
    (hH : IsOrderedCliqueFamily P w H) {i : Fin t} {x : Σ r, P r} (hx : x ∈ H i) : w x = i :=
  ((isOrderedCliqueFamily_iff.mp hH) i).2 x hx

private lemma chiPOCBound_zero [Finite V] (G : SimpleGraph V) : chiPOCBound G 0 = 0 := by
  by_cases hem : IsEmpty V
  · rw [chiPOCBound_of_isEmpty]
  · have _ : Nonempty V := not_isEmpty_iff.mp hem
    have h0 : {k : ℕ | ∃ w : V → Fin 0, chiPOC G w = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun w _ ↦ Fin.elim0 (w (Classical.arbitrary V))
    rw [chiPOCBound_def, h0, csSup_empty, Nat.bot_eq_zero]

private lemma exists_surj_weight_eq_chiPOCBound [Finite V] [Nonempty V] (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) : ∃ (t' : ℕ) (w' : V → Fin t'),
      1 ≤ t' ∧ t' ≤ t ∧ Surjective w' ∧ chiPOC G w' = chiPOCBound G t := by
  obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G ht
  have hrange : (Set.range w).ncard ≤ t :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp [Set.ncard_univ])
  obtain ⟨t', w', ht'le, hw'surj, heq, -⟩ := exists_surj_fin_weight_of_ncard_le G w hrange
  refine ⟨t', w', Nat.pos_of_ne_zero fun h0 ↦ ?_, ht'le, hw'surj, heq.trans hw⟩
  subst h0; exact Fin.elim0 (w' (Classical.arbitrary V))

private lemma list_sum_map_length_pos {Ps : List (List (Σ r, P r))}
    {t : ℕ} {w : (Σ r, P r) → Fin t} {H : Fin t → Finset (Σ r, P r)}
    (hPs : IsMOCPathSystem P w H Ps) : Ps.length ≤ (Ps.map List.length).sum := by
  have h1 : ∀ L ∈ Ps, 1 ≤ L.length := fun L hL ↦ by
    have := (isMOCPath_iff.mp ((isMOCPathSystem_iff.mp hPs).1 L hL)).1; omega
  clear hPs; induction Ps with
  | nil => simp
  | cons L Ps' ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h1 L List.mem_cons_self
    have := ih fun L' hL' ↦ h1 L' (List.mem_cons_of_mem L hL')
    omega

private lemma mocPathSystem_verts_sum_le {t : ℕ} {w : (Σ r, P r) → Fin t}
    {H : Fin t → Finset (Σ r, P r)} (hH : IsOrderedCliqueFamily P w H)
    {Ps : List (List (Σ r, P r))} (hPs : IsMOCPathSystem P w H Ps) :
    (Ps.map List.length).sum ≤ ∑ i, #(H i) := by
  classical
  rw [← mocPathSubgraph_verts_ncard hPs]
  let U : Finset (Σ r, P r) := Finset.univ.biUnion H
  have hsub : (mocPathSubgraph P Ps).verts ⊆ (U : Set (Σ r, P r)) := fun x hx ↦ by
    rw [mocPathSubgraph_verts, Set.mem_ofPred_eq] at hx; obtain ⟨L, hL, hxL⟩ := hx
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨w x, Finset.mem_univ _,
      (isMOCPath_iff.mp ((isMOCPathSystem_iff.mp hPs).1 L hL)).2.2.2.1 x hxL⟩)
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet U)).trans_eq
    (by rw [Set.ncard_coe_finset, Finset.card_biUnion fun i _ j _ hij ↦ hH.disjoint hij])

private lemma mocPathSystem_cost_eq {t : ℕ} {w : (Σ r, P r) → Fin t}
    {H : Fin t → Finset (Σ r, P r)} (hH : IsMOC P w H) {Ps : List (List (Σ r, P r))}
    (hPs : IsMOCPathSystem P w H Ps) :
    ∑ i, #(H i) - (mocPathSubgraph P Ps).verts.ncard +
      Nat.card (mocPathSubgraph P Ps).coe.ConnectedComponent =
      ∑ i, #(H i) - ((Ps.map List.length).sum - Ps.length) := by
  rw [mocPathSubgraph_verts_ncard hPs, mocPathSubgraph_comp_card hPs]
  have := list_sum_map_length_pos hPs; have := mocPathSystem_verts_sum_le (moc_ocf hH) hPs; omega

private lemma isMOCPath_pair {t : ℕ} {w : (Σ r, P r) → Fin t}
    {H : Fin t → Finset (Σ r, P r)} (hH : IsOrderedCliqueFamily P w H)
    {u v : Σ r, P r} {i j : Fin t} (hu : u ∈ H i) (hv : v ∈ H j)
    (hpart : v.1 = u.1) (hw : j.val = i.val + 1) : IsMOCPath P w H [u, v] := by
  have hwu := ocf_w_eq hH hu; have hwv := ocf_w_eq hH hv
  have hne : u ≠ v := fun h ↦ by
    have := congrArg (fun x ↦ (w x).val) h; rw [hwu, hwv] at this; omega
  rw [isMOCPath_iff]
  refine ⟨by simp, by simp [hne], ⟨u.1, fun x hx ↦ ?_⟩, fun x hx ↦ ?_, fun k hk ↦ ?_,
    fun h2 ↦ by simp at h2⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl; exacts [rfl, hpart]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl; exacts [hwu ▸ hu, hwv ▸ hv]
  · simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simp [hwu, hwv, hw]

private lemma isMOCPath_snoc {t : ℕ} {w : (Σ r, P r) → Fin t}
    {H : Fin t → Finset (Σ r, P r)} (hH : IsOrderedCliqueFamily P w H)
    {L : List (Σ r, P r)} (hL : IsMOCPath P w H L) {u v : Σ r, P r} {i j : Fin t}
    (hu : u ∈ H i) (hv : v ∈ H j) (hlast : L[L.length - 1]'(by
      have := (isMOCPath_iff.mp hL).1; omega) = u)
    (hpart : v.1 = u.1) (hw : j.val = i.val + 1) (hsng : ∀ x ∈ H i, x = u)
    (hnot : v ∉ L) : IsMOCPath P w H (L ++ [v]) := by
  have hL' := isMOCPath_iff.mp hL; have hwu := ocf_w_eq hH hu; have hwv := ocf_w_eq hH hv
  obtain ⟨r₀, hr₀⟩ := hL'.2.2.1; have huL : u ∈ L := hlast ▸ List.getElem_mem (by omega)
  rw [isMOCPath_iff]
  refine ⟨by simp; omega, List.nodup_append.mpr ⟨hL'.2.1, List.nodup_singleton _,
      fun a ha b hb heq ↦ by rw [List.mem_singleton.mp hb] at heq; exact hnot (heq ▸ ha)⟩,
    ⟨r₀, fun x hx ↦ (List.mem_append.mp hx).elim (hr₀ x) fun hx' ↦ by
      rw [List.mem_singleton.mp hx']; exact hpart.trans (hr₀ u huL)⟩,
    fun x hx ↦ (List.mem_append.mp hx).elim (hL'.2.2.2.1 x) fun hx' ↦ by
      rw [List.mem_singleton.mp hx', hwv]; exact hv, fun k hk ↦ ?_, fun _ k hk h1k x hx ↦ ?_⟩
  · have hlen : (L ++ [v]).length = L.length + 1 := by simp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hk)) with hkL | hkL
    · have h1 : (L ++ [v])[k] = L[k] := List.getElem_append_left (by omega)
      have h2 : (L ++ [v])[k + 1] = L[k + 1] := List.getElem_append_left hkL
      rw [h1, h2]; exact hL'.2.2.2.2.1 k hkL
    · have hk_eq : k = L.length - 1 := by omega
      have h1 : (L ++ [v])[k] = u := by
        rw [List.getElem_append_left (by omega)]; simp only [hk_eq]; exact hlast
      have h2 : (L ++ [v])[k + 1] = v := by
        rw [List.getElem_append_right (by omega)]; simp [hk_eq]
      rw [h1, h2, hwu, hwv, hw]
  · have hlen : (L ++ [v]).length = L.length + 1 := by simp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hk)) with hkL | hkL
    · rw [List.getElem_append_left (by omega)] at hx ⊢
      exact hL'.2.2.2.2.2 (by omega) k hkL h1k x hx
    · have hk_eq : k = L.length - 1 := by omega
      have h1 : (L ++ [v])[k] = u := by
        rw [List.getElem_append_left (by omega)]; simp only [hk_eq]; exact hlast
      rw [h1, hwu] at hx; rw [h1]; exact hsng x hx

end Helpers

section ContiguousBlocks

private lemma exists_gt_notMem (E : Finset ℕ) (L : ℕ) : ∃ m : ℕ, L < m ∧ m ∉ E :=
  ⟨max L (E.sup id) + 1, by omega, fun hm ↦ by
    have hle : id (max L (E.sup id) + 1) ≤ E.sup id := Finset.le_sup (f := id) hm
    dsimp at hle; omega⟩

private noncomputable def blockPairs (E : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (E.filter fun L ↦ L = 0 ∨ L - 1 ∉ E).image fun L ↦ (L, Nat.find (exists_gt_notMem E L))

private lemma mem_blockPairs_spec {E : Finset ℕ} {b : ℕ × ℕ} (hb : b ∈ blockPairs E) :
    b.1 < b.2 ∧ (∀ k, b.1 ≤ k → k < b.2 → k ∈ E) ∧ (b.1 = 0 ∨ b.1 - 1 ∉ E) ∧ b.2 ∉ E := by
  classical
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hLE, hL0⟩ := Finset.mem_filter.mp hL
  have hspec := Nat.find_spec (exists_gt_notMem E L)
  refine ⟨hspec.1, fun k hk1 hk2 ↦ (eq_or_lt_of_le hk1).elim (· ▸ hLE) fun hlt ↦
    by_contra fun hnot ↦ (Nat.find_min (exists_gt_notMem E L) hk2) ⟨hlt, hnot⟩, hL0, hspec.2⟩

private lemma exists_blockPairs_mem {E : Finset ℕ} {k : ℕ} (hk : k ∈ E) :
    ∃ b ∈ blockPairs E, b.1 ≤ k ∧ k < b.2 := by
  classical
  let S : Finset ℕ := (Finset.Iic k).filter fun m ↦ ∀ j, m ≤ j → j ≤ k → j ∈ E
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, fun j h1 h2 ↦
    le_antisymm h2 h1 ▸ hk⟩
  let L := S.min' ⟨k, hkS⟩
  have hLS := Finset.mem_filter.mp (S.min'_mem ⟨k, hkS⟩)
  have hLk : L ≤ k := Finset.mem_Iic.mp hLS.1
  have hL0 : L = 0 ∨ L - 1 ∉ E := by
    by_contra hnot; push Not at hnot
    have hmS : L - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega),
      fun j hj1 hj2 ↦ (eq_or_lt_of_le hj1).elim (· ▸ hnot.2) fun hlt ↦ hLS.2 j (by omega) hj2⟩
    have := S.min'_le (L - 1) hmS; omega
  let R := Nat.find (exists_gt_notMem E L)
  have hkR : k < R := by
    by_contra hnot; push Not at hnot
    exact (Nat.find_spec (exists_gt_notMem E L)).2
      (hLS.2 R (Nat.find_spec (exists_gt_notMem E L)).1.le hnot)
  exact ⟨(L, R), Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨hLS.2 L le_rfl hLk, hL0⟩, rfl⟩,
    hLk, hkR⟩

private lemma blockPairs_sep {E : Finset ℕ} {b₁ b₂ : ℕ × ℕ} (hb₁ : b₁ ∈ blockPairs E)
    (hb₂ : b₂ ∈ blockPairs E) (hne : b₁ ≠ b₂) : b₁.2 < b₂.1 ∨ b₂.2 < b₁.1 := by
  classical
  obtain ⟨_, hm₁, h0₁, _⟩ := mem_blockPairs_spec hb₁
  obtain ⟨_, hm₂, h0₂, _⟩ := mem_blockPairs_spec hb₂
  have hfst : b₁.1 ≠ b₂.1 := fun heq ↦ by
    obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨L₂, _, rfl⟩ := Finset.mem_image.mp hb₂
    exact hne (by dsimp at heq; subst heq; rfl)
  rcases lt_or_gt_of_ne hfst with hlt | hlt
  · left; by_contra hle; push Not at hle
    exact h0₂.elim (by omega) fun hnot ↦ hnot (hm₁ (b₂.1 - 1) (by omega) (by omega))
  · right; by_contra hle; push Not at hle
    exact h0₁.elim (by omega) fun hnot ↦ hnot (hm₂ (b₁.1 - 1) (by omega) (by omega))

private lemma blockPairs_sum_sub (E : Finset ℕ) :
    ∑ b ∈ blockPairs E, (b.2 - b.1) = #E := by
  have heq : E = (blockPairs E).biUnion fun b ↦ Finset.Ico b.1 b.2 := by
    ext k; simp only [Finset.mem_biUnion, Finset.mem_Ico]
    exact ⟨exists_blockPairs_mem, fun ⟨b, hb, h1, h2⟩ ↦ (mem_blockPairs_spec hb).2.1 k h1 h2⟩
  have hdisj : (blockPairs E : Set (ℕ × ℕ)).PairwiseDisjoint fun b ↦ Finset.Ico b.1 b.2 :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      simp only [Finset.mem_Ico] at hk₁ hk₂
      rcases blockPairs_sep hb₁ hb₂ hne with h | h <;> omega
  conv_rhs => rw [heq]
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun b _ ↦ (Nat.card_Ico b.1 b.2).symm

end ContiguousBlocks

section ExactLowerBound

variable {ι : Type*} {P : ι → Type*}

/-- Exact color-class lower bound: for a surjective weighting `w : (Σ r, P r) → Fin t'`, any MOC
`H`, and any `θ`-POC `c`, there exists an `(H₁, ..., Hₜ)`-path subgraph `S` of cost at most `θ`. -/
theorem exists_isMOCPathSubgraph_cost_le [Finite ι] {t' θ : ℕ}
    {w : (Σ r, P r) → Fin t'} (hw : Surjective w) {H : Fin t' → Finset (Σ r, P r)}
    (hH : IsMOC P w H) {c : (Σ r, P r) → Fin θ}
    (hc : IsPOC (completeMultipartiteGraph P) w c) :
    ∃ S : (completeMultipartiteGraph P)ᶜ.Subgraph, IsMOCPathSubgraph P w H S ∧
      ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent ≤ θ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hOCF := moc_ocf hH
  rcases Nat.eq_zero_or_pos t' with rfl | ht'
  · exact ⟨⊥, isMOCPathSubgraph_bot P w H, by simp⟩
  have hneV : Nonempty (Σ r, P r) := let ⟨x, _⟩ := hw ⟨0, ht'⟩; ⟨x⟩
  let U : Finset (Σ r, P r) := Finset.univ.biUnion H
  have hU_mem : ∀ x, x ∈ U ↔ x ∈ H (w x) := fun x ↦
    ⟨fun hx ↦ let ⟨_, _, hxi⟩ := Finset.mem_biUnion.mp hx; ocf_w_eq hOCF hxi ▸ hxi,
     fun hx ↦ Finset.mem_biUnion.mpr ⟨w x, Finset.mem_univ _, hx⟩⟩
  have hU_card : #U = ∑ i, #(H i) := Finset.card_biUnion fun _ _ _ _ hij ↦ hOCF.disjoint hij
  let C (a : Fin θ) : Finset (Σ r, P r) := U.filter fun x ↦ c x = a
  let A : Finset (Fin θ) := Finset.univ.filter fun a ↦ 2 ≤ #(C a)
  have hpart_ex : ∀ a ∈ A, ∃ r : ι, ∀ x ∈ C a, x.1 = r := fun a ha ↦ by
    have := (Finset.mem_filter.mp ha).2
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #(C a))
    exact ⟨x₀.1, fun y hy ↦ by_contra fun hne ↦ hc.ne_of_adj (Ne.symm hne)
      ((Finset.mem_filter.mp hx₀).2.trans (Finset.mem_filter.mp hy).2.symm)⟩
  let partOf (a : Fin θ) : ι := if h : a ∈ A then (hpart_ex a h).choose else hneV.some.1
  have hpartOf : ∀ {a}, a ∈ A → ∀ x ∈ C a, x.1 = partOf a := fun {a} ha x hx ↦ by
    dsimp [partOf]; split_ifs; exact (hpart_ex a ha).choose_spec x hx
  let W (a : Fin θ) : Finset ℕ := (C a).image fun x ↦ (w x).val
  have hW_card : ∀ a, #(W a) = #(C a) := fun a ↦ Finset.card_image_of_injOn fun x hx y hy heq ↦
    by_contra fun hne ↦ hc.ne_of_adj (fun hf ↦ hne (hOCF.fst_injOn (w x)
      ((hU_mem x).mp (Finset.mem_filter.mp hx).1)
      (Fin.ext heq ▸ (hU_mem y).mp (Finset.mem_filter.mp hy).1) hf))
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hW_ne : ∀ {a}, a ∈ A → (W a).Nonempty := fun ha ↦ by
    rw [← Finset.card_pos, hW_card]; have := (Finset.mem_filter.mp ha).2; omega
  let L (a : Fin θ) : ℕ := if h : a ∈ A then (W a).min' (hW_ne h) else 0
  let R (a : Fin θ) : ℕ := if h : a ∈ A then (W a).max' (hW_ne h) else 0
  have hLR_spec : ∀ {a}, a ∈ A → L a ∈ W a ∧ R a ∈ W a ∧ L a < R a ∧ R a < t' ∧
      ∀ k ∈ W a, L a ≤ k ∧ k ≤ R a := fun {a} ha ↦ by
    have hLmem : L a ∈ W a := by dsimp [L]; split_ifs; exact Finset.min'_mem _ _
    have hRmem : R a ∈ W a := by dsimp [R]; split_ifs; exact Finset.max'_mem _ _
    have hbnd : ∀ k ∈ W a, L a ≤ k ∧ k ≤ R a := fun k hk ↦ by
      dsimp [L, R]; split_ifs; exact ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
    have hne : L a ≠ R a := fun heq ↦ by
      have hcard2 : 2 ≤ #(W a) := by rw [hW_card]; exact (Finset.mem_filter.mp ha).2
      have hsub : W a ⊆ {L a} := fun k hk ↦ Finset.mem_singleton.mpr (by have := hbnd k hk; omega)
      have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this; omega
    obtain ⟨xR, _, hxR⟩ := Finset.mem_image.mp hRmem
    exact ⟨hLmem, hRmem, lt_of_le_of_ne (hbnd _ hRmem).1 hne, hxR ▸ (w xR).isLt, hbnd⟩
  have hmid : ∀ {a}, a ∈ A → ∀ {j : ℕ}, L a < j → j < R a →
      ∀ (hj : j < t') (z : Σ r, P r), z ∈ H ⟨j, hj⟩ → z.1 = partOf a :=
    fun {a} ha {j} hj1 hj2 _ z hz ↦ by
      obtain ⟨hLmem, hRmem, _, _, _⟩ := hLR_spec ha
      obtain ⟨xL, hxL, hwL⟩ := Finset.mem_image.mp hLmem
      obtain ⟨xR, hxR, hwR⟩ := Finset.mem_image.mp hRmem
      by_contra hne; have hwz := ocf_w_eq hOCF hz
      have hc1 := hc.lt_of_adj (fun h ↦ hne (h ▸ hpartOf ha xL hxL))
        (by change (w xL).val < (w z).val; rw [hwz, hwL]; exact hj1)
      have hc2 := hc.lt_of_adj (fun h ↦ hne (h.trans (hpartOf ha xR hxR)))
        (by change (w z).val < (w xR).val; rw [hwz, hwR]; exact hj2)
      have := (Finset.mem_filter.mp hxL).2.trans (Finset.mem_filter.mp hxR).2.symm; omega
  have hsep_diff : ∀ {a b}, a ∈ A → b ∈ A → partOf a ≠ partOf b →
      R a ≤ L b ∨ R b ≤ L a := fun {a b} ha hb hpart ↦ by
    have step : ∀ {a b}, a ∈ A → b ∈ A → partOf a ≠ partOf b → a < b → R a ≤ L b :=
      fun {a b} ha hb hp hab ↦ by
        obtain ⟨xR, hxR, hwR⟩ := Finset.mem_image.mp (hLR_spec ha).2.1
        obtain ⟨yL, hyL, hwL⟩ := Finset.mem_image.mp (hLR_spec hb).1
        by_contra hlt; push Not at hlt
        have hadj : (completeMultipartiteGraph P).Adj yL xR := by
          simp only [comap_adj, top_adj, ne_eq]
          rw [hpartOf hb yL hyL, hpartOf ha xR hxR]; exact hp.symm
        have hclt := hc.lt_of_adj hadj (by change (w yL).val < (w xR).val; rw [hwL, hwR]; exact hlt)
        rw [(Finset.mem_filter.mp hyL).2, (Finset.mem_filter.mp hxR).2] at hclt
        exact absurd hclt (not_lt_of_gt hab)
    exact (lt_or_gt_of_ne fun h : a = b ↦ hpart (congrArg partOf h)).imp
      (step ha hb hpart) (step hb ha hpart.symm)
  have hdisj_same : ∀ {a b}, a ∈ A → b ∈ A → a ≠ b → partOf a = partOf b →
      Disjoint (W a) (W b) := fun {a b} ha hb hab hp ↦ Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp hk1; obtain ⟨y, hy, hwy⟩ := Finset.mem_image.mp hk2
    have hxeq : x = y := hOCF.fst_injOn (w x) ((hU_mem x).mp (Finset.mem_filter.mp hx).1)
      (Fin.ext (hwx.trans hwy.symm) ▸ (hU_mem y).mp (Finset.mem_filter.mp hy).1)
      ((hpartOf ha x hx).trans (hp.trans (hpartOf hb y hy).symm))
    exact hab ((Finset.mem_filter.mp hx).2.symm.trans (hxeq ▸ (Finset.mem_filter.mp hy).2))
  let E (r : ι) : Finset ℕ :=
    (A.filter fun a ↦ partOf a = r).biUnion fun a ↦ Finset.Ico (L a) (R a)
  have hE_disj : ∀ {r₁ r₂}, r₁ ≠ r₂ → Disjoint (E r₁) (E r₂) := fun hr ↦
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk₁
      obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk₂
      simp only [Finset.mem_Ico] at hka hkb
      rcases hsep_diff (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2 ▸ (Finset.mem_filter.mp hb).2 ▸ hr) with h | h <;> omega
  have hE_bound : ∑ a ∈ A, (#(C a) - 1) ≤ ∑ r : ι, #(E r) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := partOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    let f (a : Fin θ) : Finset ℕ := (W a).erase (R a)
    have hf_sub : (A.filter fun a ↦ partOf a = r).biUnion f ⊆ E r := fun k hk ↦ by
      obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨haA, har⟩ := Finset.mem_filter.mp ha; obtain ⟨hneR, hkW⟩ := Finset.mem_erase.mp hka
      have hb := (hLR_spec haA).2.2.2.2 k hkW
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, har⟩,
        Finset.mem_Ico.mpr ⟨hb.1, lt_of_le_of_ne hb.2 hneR⟩⟩
    have hf_disj : ((A.filter fun a ↦ partOf a = r) : Set (Fin θ)).PairwiseDisjoint f :=
      fun a ha b hb hab ↦ Finset.disjoint_left.mpr fun k hka hkb ↦ Finset.disjoint_left.mp
        (hdisj_same (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
        (Finset.erase_subset _ _ hka) (Finset.erase_subset _ _ hkb)
    calc
      ∑ a ∈ A.filter (fun a ↦ partOf a = r), (#(C a) - 1)
          = ∑ a ∈ A.filter (fun a ↦ partOf a = r), #(f a) := Finset.sum_congr rfl fun a ha ↦ by
            rw [Finset.card_erase_of_mem (hLR_spec (Finset.mem_filter.mp ha).1).2.1, hW_card]
      _ ≤ #(E r) := (Finset.card_biUnion hf_disj).symm.trans_le (Finset.card_le_card hf_sub)
  have hE_lt : ∀ {r k}, k ∈ E r → k + 1 < t' := fun hk ↦ by
    obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk
    have := (hLR_spec (Finset.mem_filter.mp ha).1).2.2.2.1; rw [Finset.mem_Ico] at hka; omega
  have hblock_vert : ∀ {r L₀ R₀}, (L₀, R₀) ∈ blockPairs (E r) →
      ∀ {j}, L₀ ≤ j → j ≤ R₀ → ∃ (hj : j < t') (x : Σ r', P r'), x ∈ H ⟨j, hj⟩ ∧ x.1 = r :=
    fun {r L₀ R₀} hb {j} hj1 hj2 ↦ by
      obtain ⟨hlt, hmem, _, _⟩ := mem_blockPairs_spec hb
      have hj_lt : j < t' := by have := hE_lt (hmem (R₀ - 1) (by omega) (by omega)); omega
      refine ⟨hj_lt, ?_⟩
      rcases lt_or_eq_of_le hj2 with hltR | rfl
      · obtain ⟨a, ha, hja⟩ := Finset.mem_biUnion.mp (hmem j hj1 hltR)
        obtain ⟨haA, har⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_Ico] at hja
        rcases eq_or_lt_of_le hja.1 with rfl | hgt
        · obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp (hLR_spec haA).1
          exact ⟨x, (Fin.ext hwx : w x = ⟨L a, hj_lt⟩) ▸
            (hU_mem x).mp (Finset.mem_filter.mp hx).1, (hpartOf haA x hx).trans har⟩
        · obtain ⟨z, hz⟩ := hH.nonempty_of_surjective hw ⟨j, hj_lt⟩
          exact ⟨z, hz, (hmid haA hgt hja.2 hj_lt z hz).trans har⟩
      · obtain ⟨a, ha, hja⟩ := Finset.mem_biUnion.mp (hmem (j - 1) (by omega) (by omega))
        obtain ⟨haA, har⟩ := Finset.mem_filter.mp ha; rw [Finset.mem_Ico] at hja
        rcases lt_or_eq_of_le (by omega : j ≤ R a) with hltR | heqR
        · obtain ⟨z, hz⟩ := hH.nonempty_of_surjective hw ⟨j, hj_lt⟩
          exact ⟨z, hz, (hmid haA (by omega : L a < j) hltR hj_lt z hz).trans har⟩
        · obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp (hLR_spec haA).2.1
          exact ⟨x, (Fin.ext (hwx.trans heqR.symm) : w x = ⟨j, hj_lt⟩) ▸
            (hU_mem x).mp (Finset.mem_filter.mp hx).1, (hpartOf haA x hx).trans har⟩
  have hblock_mid : ∀ {r L₀ R₀}, (L₀, R₀) ∈ blockPairs (E r) →
      ∀ {j}, L₀ < j → j < R₀ → ∀ (hj : j < t') (z : Σ r', P r'), z ∈ H ⟨j, hj⟩ →
      ∀ z' ∈ H ⟨j, hj⟩, z' = z := fun {r L₀ R₀} hb {j} hj1 hj2 hj z hz z' hz' ↦ by
    obtain ⟨_, hmem, _, _⟩ := mem_blockPairs_spec hb
    obtain ⟨a, ha, hja⟩ := Finset.mem_biUnion.mp (hmem (j - 1) (by omega) (by omega))
    obtain ⟨b, hb', hjb⟩ := Finset.mem_biUnion.mp (hmem j (by omega) hj2)
    obtain ⟨haA, har⟩ := Finset.mem_filter.mp ha; obtain ⟨hbA, hbr⟩ := Finset.mem_filter.mp hb'
    rw [Finset.mem_Ico] at hja hjb
    refine hOCF.fst_injOn ⟨j, hj⟩ hz' hz ?_
    rcases lt_or_eq_of_le (by omega : j ≤ R a) with hltR | heqR
    · exact (hmid haA (by omega : L a < j) hltR hj z' hz').trans
        (hmid haA (by omega : L a < j) hltR hj z hz).symm
    · have hne_Lb : L b ≠ R a := fun heq ↦ Finset.disjoint_left.mp
        (hdisj_same haA hbA (fun h ↦ by subst h; omega) (har.trans hbr.symm))
        (hLR_spec haA).2.1 (heq ▸ (hLR_spec hbA).1)
      exact (hmid hbA (lt_of_le_of_ne hjb.1 (by omega)) hjb.2 hj z' hz').trans
        (hmid hbA (lt_of_le_of_ne hjb.1 (by omega)) hjb.2 hj z hz).symm
  let pick (r : ι) (j : Fin t') : Σ r', P r' :=
    if h : ∃ x ∈ H j, x.1 = r then h.choose else hneV.some
  have hpick : ∀ {r : ι} {j : Fin t'}, (∃ x ∈ H j, x.1 = r) →
      pick r j ∈ H j ∧ (pick r j).1 = r := fun h ↦ by dsimp [pick]; split_ifs; exact h.choose_spec
  let mkPath (p : Σ r : ι, ℕ × ℕ) : List (Σ r, P r) :=
    (List.range (p.2.2 + 1 - p.2.1)).map fun k ↦
      if hk : p.2.1 + k < t' then pick p.1 ⟨p.2.1 + k, hk⟩ else hneV.some
  let S_idx : Finset (Σ r : ι, ℕ × ℕ) := Finset.univ.sigma fun r ↦ blockPairs (E r)
  let Ps : List (List (Σ r, P r)) := S_idx.toList.map mkPath
  have hmk_spec : ∀ {p : Σ r : ι, ℕ × ℕ}, p ∈ S_idx →
      IsMOCPath P w H (mkPath p) ∧ (mkPath p).length = p.2.2 + 1 - p.2.1 ∧
      (∀ x ∈ mkPath p, x.1 = p.1) ∧
      ∀ i : Fin t', (∃ x ∈ mkPath p, x ∈ H i) ↔ p.2.1 ≤ i.val ∧ i.val ≤ p.2.2 := by
    intro ⟨r, L₀, R₀⟩ hp; dsimp only
    have hb : (L₀, R₀) ∈ blockPairs (E r) := (Finset.mem_sigma.mp hp).2
    obtain ⟨hlt, hmem, _, _⟩ := mem_blockPairs_spec hb
    have hRlt : R₀ < t' := by have := hE_lt (hmem (R₀ - 1) (by omega) (by omega)); omega
    have hlen : (mkPath ⟨r, L₀, R₀⟩).length = R₀ + 1 - L₀ := by simp [mkPath]
    have hget : ∀ (k : ℕ) (hk : k < R₀ + 1 - L₀),
        (mkPath ⟨r, L₀, R₀⟩)[k]'(hlen ▸ hk) = pick r ⟨L₀ + k, by omega⟩ := fun k hk ↦ by
      simp [mkPath, show L₀ + k < t' by omega]
    have hmem_get : ∀ (k : ℕ) (hk : k < R₀ + 1 - L₀),
        pick r ⟨L₀ + k, by omega⟩ ∈ H ⟨L₀ + k, by omega⟩ ∧
          (pick r ⟨L₀ + k, by omega⟩).1 = r := fun k hk ↦
      let ⟨_, x, hxH, hxr⟩ := hblock_vert hb (by omega : L₀ ≤ L₀ + k) (by omega : L₀ + k ≤ R₀)
      hpick ⟨x, hxH, hxr⟩
    have hw_get : ∀ (k : ℕ) (hk : k < R₀ + 1 - L₀),
        w ((mkPath ⟨r, L₀, R₀⟩)[k]'(hlen ▸ hk)) = ⟨L₀ + k, by omega⟩ := fun k hk ↦ by
      rw [hget k hk]; exact ocf_w_eq hOCF (hmem_get k hk).1
    have hnodup : (mkPath ⟨r, L₀, R₀⟩).Nodup :=
      List.pairwise_iff_getElem.mpr fun i j hi hj _ heq ↦ by
        have hw := congrArg (fun x ↦ (w x).val) heq
        rw [hw_get i (hlen ▸ hi), hw_get j (hlen ▸ hj)] at hw; dsimp at hw; omega
    have hpart : ∀ x ∈ mkPath ⟨r, L₀, R₀⟩, x.1 = r := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [hget k (hlen ▸ hk)]; exact (hmem_get k (hlen ▸ hk)).2
    have hHmem : ∀ x ∈ mkPath ⟨r, L₀, R₀⟩, x ∈ H (w x) := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [hw_get k (hlen ▸ hk), hget k (hlen ▸ hk)]; exact (hmem_get k (hlen ▸ hk)).1
    refine ⟨isMOCPath_iff.mpr ⟨by omega, hnodup, ⟨r, hpart⟩, hHmem, fun j hj ↦ ?_,
        fun _ j hj h1j x hx ↦ ?_⟩, hlen, hpart, fun i ↦ ⟨?_, ?_⟩⟩
    · have hj0 : j < R₀ + 1 - L₀ := by omega
      rw [hw_get (j + 1) (hlen ▸ hj), hw_get j hj0]; dsimp; omega
    · have hj0 : j < R₀ + 1 - L₀ := by omega
      rw [hw_get j hj0] at hx; rw [hget j hj0]
      exact hblock_mid hb (by omega : L₀ < L₀ + j) (by omega : L₀ + j < R₀)
        (by omega) _ (hmem_get j hj0).1 x hx
    · rintro ⟨x, hxL, hxH⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
      have hwi := ocf_w_eq hOCF hxH; rw [hw_get k (hlen ▸ hk)] at hwi
      have hv := congrArg Fin.val hwi; dsimp at hv; omega
    · rintro ⟨h1, h2⟩
      have hk : i.val - L₀ < R₀ + 1 - L₀ := by omega
      have hmemx : (mkPath ⟨r, L₀, R₀⟩)[i.val - L₀]'(hlen ▸ hk) ∈ mkPath ⟨r, L₀, R₀⟩ :=
        List.getElem_mem _
      have hwx : w ((mkPath ⟨r, L₀, R₀⟩)[i.val - L₀]'(hlen ▸ hk)) = i := by
        rw [hw_get _ hk]; exact Fin.ext (by dsimp; omega)
      refine ⟨_, hmemx, ?_⟩; convert hHmem _ hmemx; exact hwx.symm
  have hSys : IsMOCPathSystem P w H Ps := by
    rw [isMOCPathSystem_iff]
    refine ⟨fun L hL ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL; exact (hmk_spec (Finset.mem_toList.mp hp)).1
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList S_idx).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne x hx₁ hx₂ ↦ ?_
      have hp₁' := Finset.mem_toList.mp hp₁; have hp₂' := Finset.mem_toList.mp hp₂
      rcases eq_or_ne p₁.1 p₂.1 with hr | hr
      · have hbne : p₁.2 ≠ p₂.2 := fun hb ↦ hne (Sigma.ext hr (heq_of_eq hb))
        have hi₁ := ((hmk_spec hp₁').2.2.2 (w x)).mp
          ⟨x, hx₁, (isMOCPath_iff.mp (hmk_spec hp₁').1).2.2.2.1 x hx₁⟩
        have hi₂ := ((hmk_spec hp₂').2.2.2 (w x)).mp
          ⟨x, hx₂, (isMOCPath_iff.mp (hmk_spec hp₂').1).2.2.2.1 x hx₂⟩
        rcases blockPairs_sep (Finset.mem_sigma.mp hp₁').2
          (hr ▸ (Finset.mem_sigma.mp hp₂').2) hbne with h | h <;> omega
      · exact hr (((hmk_spec hp₁').2.2.1 x hx₁).symm.trans ((hmk_spec hp₂').2.2.1 x hx₂))
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList S_idx).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne ↦ ?_
      have hp₁' := Finset.mem_toList.mp hp₁; have hp₂' := Finset.mem_toList.mp hp₂
      let I : Set (Fin t') := {i | (∃ x ∈ mkPath p₁, x ∈ H i) ∧ ∃ y ∈ mkPath p₂, y ∈ H i}
      rw [Set.ncard_le_one (Set.toFinite I)]
      intro i₁ hi₁ i₂ hi₂
      simp only [I, Set.mem_ofPred_eq, (hmk_spec hp₁').2.2.2, (hmk_spec hp₂').2.2.2] at hi₁ hi₂
      rcases eq_or_ne p₁.1 p₂.1 with hr | hr
      · have hbne : p₁.2 ≠ p₂.2 := fun hb ↦ hne (Sigma.ext hr (heq_of_eq hb))
        rcases blockPairs_sep (Finset.mem_sigma.mp hp₁').2 (hr ▸ (Finset.mem_sigma.mp hp₂').2)
          hbne with h | h <;> omega
      · have hIco_disj : Disjoint (Finset.Ico p₁.2.1 p₁.2.2) (Finset.Ico p₂.2.1 p₂.2.2) :=
          Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ Finset.disjoint_left.mp (hE_disj hr)
            ((mem_blockPairs_spec (Finset.mem_sigma.mp hp₁').2).2.1 k
              (Finset.mem_Ico.mp hk₁).1 (Finset.mem_Ico.mp hk₁).2)
            ((mem_blockPairs_spec (Finset.mem_sigma.mp hp₂').2).2.1 k
              (Finset.mem_Ico.mp hk₂).1 (Finset.mem_Ico.mp hk₂).2)
        have hlt₁ := (mem_blockPairs_spec (Finset.mem_sigma.mp hp₁').2).1
        have hlt₂ := (mem_blockPairs_spec (Finset.mem_sigma.mp hp₂').2).1
        have hsep : p₁.2.2 ≤ p₂.2.1 ∨ p₂.2.2 ≤ p₁.2.1 := by
          by_contra hnot; push Not at hnot
          exact Finset.disjoint_left.mp hIco_disj
            (Finset.mem_Ico.mpr ⟨le_max_left p₁.2.1 p₂.2.1, max_lt hlt₁ hnot.1⟩)
            (Finset.mem_Ico.mpr ⟨le_max_right p₁.2.1 p₂.2.1, max_lt hnot.2 hlt₂⟩)
        exact Fin.ext (by rcases hsep with h | h <;> omega)
    · have hr₁_ex : ∃ r₁ : ι, ∀ r : ι, i.val ∈ E r → r = r₁ :=
        if h : ∃ r : ι, i.val ∈ E r then
          ⟨h.choose, fun r hr ↦ by_contra fun hne ↦
            Finset.disjoint_left.mp (hE_disj hne) hr h.choose_spec⟩
        else ⟨hneV.some.1, fun r hr ↦ (h ⟨r, hr⟩).elim⟩
      have hr₂_ex : ∃ r₂ : ι, ∀ r : ι, 1 ≤ i.val ∧ i.val - 1 ∈ E r → r = r₂ :=
        if h : ∃ r : ι, 1 ≤ i.val ∧ i.val - 1 ∈ E r then
          ⟨h.choose, fun r hr ↦ by_contra fun hne ↦
            Finset.disjoint_left.mp (hE_disj hne) hr.2 h.choose_spec.2⟩
        else ⟨hneV.some.1, fun r hr ↦ (h ⟨r, hr⟩).elim⟩
      obtain ⟨r₁, hr₁⟩ := hr₁_ex; obtain ⟨r₂, hr₂⟩ := hr₂_ex
      let T : Set (Σ r, P r) := {x | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L}
      have hsub' : (Sigma.fst '' T) ⊆ ({r₁, r₂} : Set ι) := by
        rintro _ ⟨x, ⟨hxH, L₀, hL₀, hxL₀⟩, rfl⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL₀; have hp' := Finset.mem_toList.mp hp
        obtain ⟨_, hmem, _, _⟩ := mem_blockPairs_spec (Finset.mem_sigma.mp hp').2
        have hi_bnd := ((hmk_spec hp').2.2.2 i).mp ⟨x, hxL₀, hxH⟩
        have hxr := (hmk_spec hp').2.2.1 x hxL₀
        exact (lt_or_eq_of_le hi_bnd.2).imp
          (fun hltR ↦ hxr.trans (hr₁ p.1 (hmem i.val hi_bnd.1 hltR)))
          (fun _ ↦ hxr.trans (hr₂ p.1 ⟨by omega, hmem (i.val - 1) (by omega) (by omega)⟩))
      exact (((hOCF.fst_injOn i).mono (fun _ h ↦ h.1 : T ⊆ _)).ncard_image).symm.trans_le
        ((Set.ncard_le_ncard hsub' (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp)))
  have hsum_sub_eq : (Ps.map List.length).sum - Ps.length = ∑ r : ι, #(E r) := by
    have h1 : (Ps.map List.length).sum = ∑ p ∈ S_idx, (p.2.2 + 1 - p.2.1) := by
      rw [show Ps.map List.length = S_idx.toList.map (fun p ↦ (mkPath p).length) by
        simp [Ps, List.map_map], Finset.sum_map_toList]
      exact Finset.sum_congr rfl fun p hp ↦ (hmk_spec hp).2.1
    have h2 : Ps.length = #S_idx := by simp [Ps, Finset.length_toList]
    have ha : (∑ p ∈ S_idx, (p.2.2 - p.2.1)) + #S_idx = ∑ p ∈ S_idx, (p.2.2 + 1 - p.2.1) := by
      rw [show #S_idx = ∑ _p ∈ S_idx, 1 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp ↦ by
        have := (mem_blockPairs_spec (Finset.mem_sigma.mp hp).2).1; omega
    rw [h1, h2, show (∑ p ∈ S_idx, (p.2.2 + 1 - p.2.1)) - #S_idx = ∑ p ∈ S_idx, (p.2.2 - p.2.1)
      by omega]
    dsimp only [S_idx]; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun r _ ↦ blockPairs_sum_sub (E r)
  refine ⟨mocPathSubgraph P Ps, isMOCPathSubgraph_iff.mpr ⟨Ps, hSys, rfl⟩, ?_⟩
  rw [mocPathSystem_cost_eq hH hSys, hsum_sub_eq]
  have hU_split :
      #U = (∑ a ∈ A, (#(C a) - 1)) + #(Finset.univ.filter fun a : Fin θ ↦ 1 ≤ #(C a)) := by
    have hC_sum : #U = ∑ a : Fin θ, #(C a) := by
      have hs := Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.univ) (g := c)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hs.symm
    have hA_eq : ∑ a ∈ A, (#(C a) - 1) = ∑ a : Fin θ, (#(C a) - 1) := by
      have h0 : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ 2 ≤ #(C a)), (#(C a) - 1) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by have := (Finset.mem_filter.mp ha).2; omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ 2 ≤ #(C a)), h0, add_zero]
    rw [hC_sum, hA_eq, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> omega
  have hpos_le : #(Finset.univ.filter fun a : Fin θ ↦ 1 ≤ #(C a)) ≤ θ :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin θ)
  have hsub_le : ∑ r : ι, #(E r) ≤ ∑ i, #(H i) := by
    have := mocPathSystem_verts_sum_le hOCF hSys; have := list_sum_map_length_pos hSys; omega
  omega

end ExactLowerBound

section RepairedProp2

variable {ι : Type*} (P : ι → Type*)

/-- Repaired multipartite invariant `g(n₁, ..., nₖ, t; w)` on complete multipartite graphs: the
minimum POC cost `∑ i, #(H i) - |V(S)| + q(S)` over all MOCs `H` and `(H₁, ..., Hₜ)`-path
subgraphs `S` of `(completeMultipartiteGraph P)ᶜ`. -/
noncomputable def repairedMultipartiteG {t : ℕ} (w : (Σ r, P r) → Fin t) : ℕ :=
  sInf {k : ℕ | ∃ (H : Fin t → Finset (Σ r, P r))
    (S : (completeMultipartiteGraph P)ᶜ.Subgraph),
    IsMOC P w H ∧ IsMOCPathSubgraph P w H S ∧
      k = ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent}

lemma repairedMultipartiteG_def {t : ℕ} (w : (Σ r, P r) → Fin t) :
    repairedMultipartiteG P w =
      sInf {k : ℕ | ∃ (H : Fin t → Finset (Σ r, P r))
        (S : (completeMultipartiteGraph P)ᶜ.Subgraph),
        IsMOC P w H ∧ IsMOCPathSubgraph P w H S ∧
          k = ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent} := by
  rfl

/-- Repaired multipartite invariant `h(n₁, ..., nₖ, t)` maximizing `repairedMultipartiteG` over
all surjective weightings `w' : (Σ r, P r) → Fin t'` with `1 ≤ t' ≤ t`. -/
noncomputable def repairedMultipartiteH (t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (t' : ℕ) (w' : (Σ r, P r) → Fin t'),
    1 ≤ t' ∧ t' ≤ t ∧ Surjective w' ∧ repairedMultipartiteG P w' = k}

lemma repairedMultipartiteH_def (t : ℕ) :
    repairedMultipartiteH P t =
      sSup {k : ℕ | ∃ (t' : ℕ) (w' : (Σ r, P r) → Fin t'),
        1 ≤ t' ∧ t' ≤ t ∧ Surjective w' ∧ repairedMultipartiteG P w' = k} := by
  rfl

/-- Exact MOC-path characterization for a single surjective weighting `w : (Σ r, P r) → Fin t`:
$\chi_{POC}(K_{n_1, \dots, n_k}, w)$ equals `repairedMultipartiteG P w`. -/
theorem chiPOC_completeMultipartiteGraph_eq_repairedMultipartiteG [Finite ι] [∀ r, Finite (P r)]
    {t : ℕ} {w : (Σ r, P r) → Fin t} (hw : Surjective w) :
    chiPOC (completeMultipartiteGraph P) w = repairedMultipartiteG P w := by
  refine le_antisymm ?_ ?_
  · rw [repairedMultipartiteG_def]
    obtain ⟨H, hH⟩ := exists_isMOC P w
    refine le_csInf ⟨_, H, ⊥, hH, isMOCPathSubgraph_bot P w H, rfl⟩ ?_
    rintro k ⟨H', S', hH', hS', rfl⟩
    exact chiPOC_completeMultipartiteGraph_le_of_isMOCPathSubgraph hH' hS'
  · obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC (completeMultipartiteGraph P) w)
    obtain ⟨H, hH⟩ := exists_isMOC P w
    obtain ⟨S, hS, hle⟩ := exists_isMOCPathSubgraph_cost_le hw hH hc
    have hle' : repairedMultipartiteG P w ≤
        ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent := by
      rw [repairedMultipartiteG_def]; exact Nat.sInf_le ⟨H, S, hH, hS, rfl⟩
    exact hle'.trans hle

/-- Exact MOC-path characterization of $\chi_{POC}(K_{n_1, \dots, n_k}; t)$: for
`2 ≤ Fintype.card ι`, nonempty parts, and `1 ≤ t`,
`chiPOCBound (completeMultipartiteGraph P) t = repairedMultipartiteH P t`. -/
theorem chiPOCBound_completeMultipartiteGraph_eq_repairedMultipartiteH [Fintype ι]
    [∀ r, Finite (P r)] {t : ℕ} (hk : 2 ≤ Fintype.card ι) (hP : ∀ r, Nonempty (P r))
    (ht : 1 ≤ t) :
    chiPOCBound (completeMultipartiteGraph P) t = repairedMultipartiteH P t := by
  let _ : ∀ r, Fintype (P r) := fun r ↦ Fintype.ofFinite (P r)
  have hneι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty (Σ r, P r) := ⟨⟨hneι.some, (hP hneι.some).some⟩⟩
  have hbdd : BddAbove {k : ℕ | ∃ (t' : ℕ) (w' : (Σ r, P r) → Fin t'),
      1 ≤ t' ∧ t' ≤ t ∧ Surjective w' ∧ repairedMultipartiteG P w' = k} :=
    ⟨Fintype.card (Σ r, P r), fun _ ⟨_, w', _, _, hw', h⟩ ↦
      h ▸ (chiPOC_completeMultipartiteGraph_eq_repairedMultipartiteG P hw').symm.trans_le
        (chiPOC_le_card (completeMultipartiteGraph P) w')⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨t', w', ht'pos, ht'le, hw'surj, hw'eq⟩ :=
      exists_surj_weight_eq_chiPOCBound (completeMultipartiteGraph P) ht
    rw [← hw'eq, chiPOC_completeMultipartiteGraph_eq_repairedMultipartiteG P hw'surj,
      repairedMultipartiteH_def]
    exact le_csSup hbdd ⟨t', w', ht'pos, ht'le, hw'surj, rfl⟩
  · rw [repairedMultipartiteH_def]
    refine csSup_le' fun k ⟨t', w', _, ht'le, hw'surj, hk_eq⟩ ↦ ?_
    have hstrict : StrictMono (Fin.castLE ht'le) := fun _ _ h ↦ h
    rw [← hk_eq, ← chiPOC_completeMultipartiteGraph_eq_repairedMultipartiteG P hw'surj,
      ← chiPOC_comp_strictMono (completeMultipartiteGraph P) w' hstrict]
    exact chiPOC_le_chiPOCBound (completeMultipartiteGraph P) (Fin.castLE ht'le ∘ w')

/-- `Fin k` specialization of the exact MOC-path formula for
$\chi_{POC}(K_{n_1, \dots, n_k}; t)$. -/
theorem chiPOCBound_completeMultipartiteGraph_fin_eq_repairedMultipartiteH {k : ℕ} (n : Fin k → ℕ)
    (hk : 2 ≤ k) (hn : ∀ r, 1 ≤ n r) {t : ℕ} (ht : 1 ≤ t) :
    chiPOCBound (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))) t =
      repairedMultipartiteH (fun r : Fin k ↦ Fin (n r)) t :=
  chiPOCBound_completeMultipartiteGraph_eq_repairedMultipartiteH
    (fun r : Fin k ↦ Fin (n r)) (by simpa using hk) (fun r ↦ ⟨⟨0, hn r⟩⟩) ht

end RepairedProp2

section CorollaryCor

variable {ι : Type*} {P : ι → Type*}

private lemma exists_isMOCPathSystem_bound [Fintype ι] {t' : ℕ}
    (ht' : 1 ≤ t') (hk : 1 ≤ Fintype.card ι) {w : (Σ r, P r) → Fin t'} (hw : Surjective w)
    {H : Fin t' → Finset (Σ r, P r)} (hH : IsMOC P w H) :
    ∀ (T : ℕ) (hT1 : 1 ≤ T) (hTt' : T ≤ t'), ∃ Ps : List (List (Σ r, P r)),
      IsMOCPathSystem P w H Ps ∧
      (∀ L ∈ Ps, ∀ x ∈ L, (w x).val < T) ∧
      ({x : Σ r, P r | x ∈ H ⟨T - 1, by omega⟩ ∧ ∃ L ∈ Ps, x ∈ L}).ncard ≤ 1 ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin t' ↦ i.val < T), #(H i) + Ps.length ≤
        (Ps.map List.length).sum + ((Fintype.card ι - 1) * T + 1) := by
  classical
  have hOCF := moc_ocf hH
  intro T hT1 hTt'
  induction T with
  | zero => omega
  | succ T ih =>
    rcases eq_or_lt_of_le hT1 with h1 | hgt1
    · obtain rfl : T = 0 := by omega
      refine ⟨[], isMOCPathSystem_iff.mpr ⟨fun _ h ↦ absurd h (List.not_mem_nil),
        .nil, .nil, fun _ ↦ by simp⟩, fun _ h ↦ absurd h (List.not_mem_nil), by simp, ?_⟩
      have hf : Finset.univ.filter (fun i : Fin t' ↦ i.val < 1) = {⟨0, ht'⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton]; have := hOCF.card_le_card ⟨0, ht'⟩; simp; omega
    · obtain ⟨Ps, hPs, hltT, hlast, hcost⟩ := ih (by omega) (by omega)
      have hPs' := isMOCPathSystem_iff.mp hPs
      let i_prev : Fin t' := ⟨T - 1, by omega⟩
      let i_cur : Fin t' := ⟨T, by omega⟩
      have hf_succ : Finset.univ.filter (fun i : Fin t' ↦ i.val < T + 1) =
          insert i_cur (Finset.univ.filter fun i : Fin t' ↦ i.val < T) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        exact ⟨fun h ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp h)).imp id id,
          fun h ↦ h.elim (fun heq ↦ by dsimp [i_cur] at heq; omega) (by omega)⟩
      have hsum_succ : ∑ i ∈ Finset.univ.filter (fun i : Fin t' ↦ i.val < T + 1), #(H i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t' ↦ i.val < T), #(H i) + #(H i_cur) := by
        rw [hf_succ, Finset.sum_insert (by simp [i_cur]), add_comm]
      have hmul_succ : (Fintype.card ι - 1) * (T + 1) + 1 =
          (Fintype.card ι - 1) * T + 1 + (Fintype.card ι - 1) := by ring
      have hno_cur : ∀ L ∈ Ps, ∀ y ∈ L, y ∉ H i_cur := fun L hL y hyL hyH ↦ by
        have := hltT L hL y hyL; rw [ocf_w_eq hOCF hyH] at this; dsimp [i_cur] at this; omega
      by_cases hsmall : #(H i_cur) ≤ Fintype.card ι - 1
      · refine ⟨Ps, hPs, fun L hL x hx ↦ (hltT L hL x hx).trans (Nat.lt_succ_self T), ?_, ?_⟩
        · have hem : {x : Σ r, P r | x ∈ H i_cur ∧ ∃ L ∈ Ps, x ∈ L} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
              not_exists]; exact fun hxH L hL hxL ↦ hno_cur L hL x hxL hxH
          change ({x : Σ r, P r | x ∈ H i_cur ∧ ∃ L ∈ Ps, x ∈ L}).ncard ≤ 1
          rw [hem, Set.ncard_empty]; exact Nat.zero_le 1
        · rw [hsum_succ, hmul_succ]; omega
      · have hfull : #(H i_cur) = Fintype.card ι :=
          le_antisymm (hOCF.card_le_card i_cur) (by omega)
        have hsurj_part : ∀ r : ι, ∃ v ∈ H i_cur, v.1 = r := fun r ↦ by
          have himg : (H i_cur).image Sigma.fst = Finset.univ := Finset.eq_univ_of_card _ (by
            rw [Finset.card_image_of_injOn (hOCF.fst_injOn i_cur), hfull])
          exact Finset.mem_image.mp (himg ▸ Finset.mem_univ r)
        let S_prev : Set (Σ r, P r) := {x | x ∈ H i_prev ∧ ∃ L ∈ Ps, x ∈ L}
        have hS_fin : S_prev.Finite := (Finset.finite_toSet (H i_prev)).subset fun _ h ↦ h.1
        have hprev_cur_ne : i_prev ≠ i_cur := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i_prev, i_cur] at hv; omega
        have make_pair_step : ∀ {u : Σ r, P r}, u ∈ H i_prev → (∀ L ∈ Ps, u ∉ L) →
            ∃ Ps' : List (List (Σ r, P r)), IsMOCPathSystem P w H Ps' ∧
              (∀ L ∈ Ps', ∀ x ∈ L, (w x).val < T + 1) ∧
              ({x : Σ r, P r | x ∈ H i_cur ∧ ∃ L ∈ Ps', x ∈ L}).ncard ≤ 1 ∧
              ∑ i ∈ Finset.univ.filter (fun i : Fin t' ↦ i.val < T + 1), #(H i) + Ps'.length ≤
                (Ps'.map List.length).sum + ((Fintype.card ι - 1) * (T + 1) + 1) :=
          fun {u} huH hu_not ↦ by
            obtain ⟨v, hvH, hvu⟩ := hsurj_part u.1
            have hwu := ocf_w_eq hOCF huH; have hwv := ocf_w_eq hOCF hvH
            have huv_path := isMOCPath_pair hOCF huH hvH hvu (by dsimp [i_prev, i_cur]; omega)
            have hdisj : ∀ L ∈ Ps, List.Disjoint [u, v] L := fun L hL x hx1 hx2 ↦ by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx1
              exact hx1.elim (fun hxu ↦ hu_not L hL (hxu ▸ hx2))
                (fun hxv ↦ hno_cur L hL v (hxv ▸ hx2) hvH)
            have hpair : ∀ L ∈ Ps, ({i : Fin t' | (∃ x ∈ [u, v], x ∈ H i) ∧
                ∃ y ∈ L, y ∈ H i}).ncard ≤ 1 := fun L hL ↦ by
              have hsub : {i : Fin t' | (∃ x ∈ [u, v], x ∈ H i) ∧ ∃ y ∈ L, y ∈ H i} ⊆
                  {i_prev} := fun i ⟨⟨x, hx1, hxH⟩, ⟨y, hyL, hyH⟩⟩ ↦ by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx1
                exact hx1.elim (fun hxu ↦ (ocf_w_eq hOCF (hxu ▸ hxH)).symm.trans hwu) fun hxv ↦
                  (hno_cur L hL y hyL (((ocf_w_eq hOCF (hxv ▸ hxH)).symm.trans hwv) ▸ hyH)).elim
              exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
            have hcur_sub : {x : Σ r, P r | x ∈ H i_cur ∧ ∃ L ∈ ([u, v] :: Ps), x ∈ L} ⊆ {v} := by
              rintro x ⟨hxH, L, hL, hxL⟩
              rcases List.mem_cons.mp hL with rfl | hL'
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxL
                exact hxL.elim (fun hxu ↦ absurd (hwu.symm.trans (ocf_w_eq hOCF (hxu ▸ hxH)))
                  hprev_cur_ne) id
              · exact (hno_cur L hL' x hxL hxH).elim
            have hlayer : ∀ i : Fin t',
                ({x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ ([u, v] :: Ps), x ∈ L}).ncard ≤ 2 := fun i ↦ by
              rcases eq_or_ne i i_cur with rfl | hi_cur
              · exact (Set.ncard_le_ncard hcur_sub (Set.toFinite _)).trans (by simp)
              · rcases eq_or_ne i i_prev with rfl | hi_prev
                · have hsub : {x : Σ r, P r | x ∈ H i_prev ∧ ∃ L ∈ ([u, v] :: Ps), x ∈ L} ⊆
                      insert u S_prev := fun x ⟨hxH, L, hL, hxL⟩ ↦ by
                    rcases List.mem_cons.mp hL with rfl | hL'
                    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxL
                      exact hxL.elim (fun hxu ↦ hxu ▸ Set.mem_insert u S_prev) fun hxv ↦
                        absurd (hwv.symm.trans (ocf_w_eq hOCF (hxv ▸ hxH))) hprev_cur_ne.symm
                    · exact Set.mem_insert_of_mem u ⟨hxH, L, hL', hxL⟩
                  exact (Set.ncard_le_ncard hsub (hS_fin.insert u)).trans
                    ((Set.ncard_insert_le u S_prev).trans
                      (by have : S_prev.ncard ≤ 1 := hlast; omega))
                · have heq : {x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ ([u, v] :: Ps), x ∈ L} =
                      {x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L} := by
                    ext x; simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
                    refine ⟨fun ⟨hxH, h⟩ ↦ ⟨hxH, h.elim (fun h1 ↦ ?_) id⟩,
                      fun ⟨hxH, h⟩ ↦ ⟨hxH, .inr h⟩⟩
                    simp only [List.mem_nil_iff, or_false] at h1
                    exact h1.elim
                      (fun hxu ↦ absurd ((hwu.symm.trans (ocf_w_eq hOCF (hxu ▸ hxH))).symm) hi_prev)
                      (fun hxv ↦ absurd ((hwv.symm.trans (ocf_w_eq hOCF (hxv ▸ hxH))).symm) hi_cur)
                  rw [heq]; exact hPs'.2.2.2 i
            refine ⟨[u, v] :: Ps, isMOCPathSystem_iff.mpr ⟨fun L hL ↦
              (List.mem_cons.mp hL).elim (· ▸ huv_path) (hPs'.1 L),
              List.pairwise_cons.mpr ⟨hdisj, hPs'.2.1⟩,
              List.pairwise_cons.mpr ⟨hpair, hPs'.2.2.1⟩, hlayer⟩, fun L hL x hx ↦ ?_,
              (Set.ncard_le_ncard hcur_sub (Set.toFinite _)).trans (by simp), ?_⟩
            · rcases List.mem_cons.mp hL with rfl | hL'
              · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                rcases hx with hxu | hxv
                · rw [hxu, hwu]; dsimp [i_prev]; omega
                · rw [hxv, hwv]; dsimp [i_cur]; omega
              · exact (hltT L hL' x hx).trans (Nat.lt_succ_self T)
            · rw [hsum_succ, hmul_succ]
              simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]; omega
        by_cases hS_ne : S_prev.Nonempty
        · obtain ⟨u₀, hu₀H, L₀, hL₀, hu₀L₀⟩ := hS_ne
          by_cases hcard1 : #(H i_prev) = 1
          · obtain ⟨v₀, hv₀H, hv₀u₀⟩ := hsurj_part u₀.1
            have hwu₀ := ocf_w_eq hOCF hu₀H; have hwv₀ := ocf_w_eq hOCF hv₀H
            have hL₀_path := isMOCPath_iff.mp (hPs'.1 L₀ hL₀)
            have hL₀_last : L₀[L₀.length - 1]'(by have := hL₀_path.1; omega) = u₀ := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu₀L₀
              by_cases hj1 : j + 1 < L₀.length
              · have h1 := hL₀_path.2.2.2.2.1 j hj1
                have h2 := hltT L₀ hL₀ _ (List.getElem_mem hj1)
                rw [hwu₀] at h1; dsimp [i_prev] at h1; omega
              · congr 1; omega
            have hv₀_not : ∀ L ∈ Ps, v₀ ∉ L := fun L hL hvL ↦ hno_cur L hL v₀ hvL hv₀H
            have huniq : ∀ x ∈ H i_prev, x = u₀ := fun x hx ↦ by
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
              exact (Finset.mem_singleton.mp (ha ▸ hx)).trans
                (Finset.mem_singleton.mp (ha ▸ hu₀H)).symm
            have hL₀'_path := isMOCPath_snoc hOCF (hPs'.1 L₀ hL₀) hu₀H hv₀H hL₀_last hv₀u₀
              (by dsimp [i_prev, i_cur]; omega) huniq (hv₀_not L₀ hL₀)
            let L₀' : List (Σ r, P r) := L₀ ++ [v₀]
            obtain ⟨Ps₁, Ps₂, rfl⟩ := List.append_of_mem hL₀
            let Ps' : List (List (Σ r, P r)) := Ps₁ ++ L₀' :: Ps₂
            have hcur_sub : {x : Σ r, P r | x ∈ H i_cur ∧ ∃ L ∈ Ps', x ∈ L} ⊆ {v₀} := by
              rintro x ⟨hxH, L, hL, hxL⟩
              rcases List.mem_append.mp hL with h1 | h2
              · exact (hno_cur L (by simp [h1]) x hxL hxH).elim
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact (List.mem_append.mp hxL).elim
                    (fun hx' ↦ (hno_cur L₀ (by simp) x hx' hxH).elim) List.mem_singleton.mp
                · exact (hno_cur L (by simp [h3]) x hxL hxH).elim
            have hPs'_sys : IsMOCPathSystem P w H Ps' := by
              obtain ⟨hdisj1, hdisjR, hdisj12⟩ := List.pairwise_append.mp hPs'.2.1
              obtain ⟨hdisjL₀, hdisj2⟩ := List.pairwise_cons.mp hdisjR
              obtain ⟨hpair1, hpairR, hpair12⟩ := List.pairwise_append.mp hPs'.2.2.1
              obtain ⟨hpairL₀, hpair2⟩ := List.pairwise_cons.mp hpairR
              rw [isMOCPathSystem_iff]
              refine ⟨fun L hL ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
              · rcases List.mem_append.mp hL with h1 | h2
                · exact hPs'.1 L (by simp [h1])
                · exact (List.mem_cons.mp h2).elim (· ▸ hL₀'_path)
                    (fun h3 ↦ hPs'.1 L (by simp [h3]))
              · rw [List.pairwise_append, List.pairwise_cons]
                refine ⟨hdisj1, ⟨fun L hL x hxL' hxL ↦ ?_, hdisj2⟩,
                    fun L₁ hL₁ L₂ hL₂ x hx₁ hx₂ ↦ ?_⟩
                · exact (List.mem_append.mp hxL').elim (fun hx ↦ hdisjL₀ L hL hx hxL)
                    (fun hx ↦ hv₀_not L (by simp [hL]) (List.mem_singleton.mp hx ▸ hxL))
                · rcases List.mem_cons.mp hL₂ with rfl | hL₂'
                  · exact (List.mem_append.mp hx₂).elim (hdisj12 L₁ hL₁ L₀ (by simp) hx₁)
                      (fun hx ↦ hv₀_not L₁ (by simp [hL₁]) (List.mem_singleton.mp hx ▸ hx₁))
                  · exact hdisj12 L₁ hL₁ L₂ (by simp [hL₂']) hx₁ hx₂
              · rw [List.pairwise_append, List.pairwise_cons]
                have hsub_pair : ∀ L ∈ Ps₁ ++ L₀ :: Ps₂,
                    {i : Fin t' | (∃ x ∈ L₀', x ∈ H i) ∧ ∃ y ∈ L, y ∈ H i} ⊆
                    {i : Fin t' | (∃ x ∈ L₀, x ∈ H i) ∧ ∃ y ∈ L, y ∈ H i} :=
                  fun L hL i ⟨⟨x, hx, hxH⟩, ⟨y, hyL, hyH⟩⟩ ↦
                    (List.mem_append.mp hx).elim (fun hx' ↦ ⟨⟨x, hx', hxH⟩, ⟨y, hyL, hyH⟩⟩)
                      fun hx' ↦ (hno_cur L hL y hyL
                        (((ocf_w_eq hOCF (List.mem_singleton.mp hx' ▸ hxH)).symm.trans hwv₀) ▸
                          hyH)).elim
                refine ⟨hpair1, ⟨fun L hL ↦ (Set.ncard_le_ncard (hsub_pair L (by simp [hL]))
                    (Set.toFinite _)).trans (hpairL₀ L hL), hpair2⟩, fun L₁ hL₁ L₂ hL₂ ↦ ?_⟩
                rcases List.mem_cons.mp hL₂ with rfl | hL₂'
                · have hsub' : {i : Fin t' | (∃ x ∈ L₁, x ∈ H i) ∧ ∃ y ∈ L₀', y ∈ H i} ⊆
                      {i : Fin t' | (∃ x ∈ L₁, x ∈ H i) ∧ ∃ y ∈ L₀, y ∈ H i} := fun i hi ↦
                    let hi' := hsub_pair L₁ (by simp [hL₁]) ⟨hi.2, hi.1⟩; ⟨hi'.2, hi'.1⟩
                  exact (Set.ncard_le_ncard hsub' (Set.toFinite _)).trans
                    (hpair12 L₁ hL₁ L₀ (by simp))
                · exact hpair12 L₁ hL₁ L₂ (by simp [hL₂'])
              · rcases eq_or_ne i i_cur with rfl | hicur
                · exact (Set.ncard_le_ncard hcur_sub (Set.toFinite _)).trans (by simp)
                · have heq : {x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps', x ∈ L} =
                      {x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps₁ ++ L₀ :: Ps₂, x ∈ L} := by
                    ext x; simp only [Set.mem_ofPred_eq, Ps', List.mem_append, List.mem_cons]
                    refine ⟨fun ⟨hxH, L, hL, hxL⟩ ↦ ⟨hxH, ?_⟩, fun ⟨hxH, L, hL, hxL⟩ ↦ ⟨hxH, ?_⟩⟩
                    · rcases hL with h1 | rfl | h2
                      · exact ⟨L, .inl h1, hxL⟩
                      · exact (List.mem_append.mp hxL).elim (fun hx' ↦ ⟨L₀, .inr (.inl rfl), hx'⟩)
                          fun hx' ↦ absurd
                            ((ocf_w_eq hOCF (List.mem_singleton.mp hx' ▸ hxH)).symm.trans hwv₀)
                            hicur
                      · exact ⟨L, .inr (.inr h2), hxL⟩
                    · rcases hL with h1 | rfl | h2
                      · exact ⟨L, .inl h1, hxL⟩
                      · exact ⟨L₀', .inr (.inl rfl), List.mem_append.mpr (.inl hxL)⟩
                      · exact ⟨L, .inr (.inr h2), hxL⟩
                  rw [heq]; exact hPs'.2.2.2 i
            refine ⟨Ps', hPs'_sys, fun L hL x hx ↦ ?_,
              (Set.ncard_le_ncard hcur_sub (Set.toFinite _)).trans (by simp), ?_⟩
            · rcases List.mem_append.mp hL with h1 | h2
              · exact (hltT L (by simp [h1]) x hx).trans (Nat.lt_succ_self T)
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact (List.mem_append.mp hx).elim
                    (fun hx' ↦ (hltT L₀ (by simp) x hx').trans (Nat.lt_succ_self T))
                    fun hx' ↦ by rw [List.mem_singleton.mp hx', hwv₀]; dsimp [i_cur]; omega
                · exact (hltT L (by simp [h3]) x hx).trans (Nat.lt_succ_self T)
            · rw [hsum_succ, hmul_succ,
                show Ps'.length = (Ps₁ ++ L₀ :: Ps₂).length by simp [Ps'],
                show (Ps'.map List.length).sum = ((Ps₁ ++ L₀ :: Ps₂).map List.length).sum + 1 by
                  simp [Ps', L₀']; ring]
              omega
          · obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by
              have := Finset.card_pos.mpr ⟨u₀, hu₀H⟩; rw [Finset.card_erase_of_mem hu₀H]; omega :
              0 < #((H i_prev).erase u₀))
            obtain ⟨hne_u, hu₁H⟩ := Finset.mem_erase.mp hu₁
            refine make_pair_step hu₁H fun L hL hu₁L ↦ ?_
            have hsub : ({u₀, u₁} : Set (Σ r, P r)) ⊆ S_prev := fun x hx ↦ by
              rcases hx with rfl | rfl; exacts [⟨hu₀H, L₀, hL₀, hu₀L₀⟩, ⟨hu₁H, L, hL, hu₁L⟩]
            have hle2 :=
              (Set.ncard_pair hne_u.symm).symm.trans_le (Set.ncard_le_ncard hsub hS_fin)
            have hS_le : S_prev.ncard ≤ 1 := hlast; omega
        · have hem : S_prev = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_ne
          obtain ⟨u, huH⟩ := hH.nonempty_of_surjective hw i_prev
          exact make_pair_step huH fun L hL huL ↦ by
            have : u ∈ S_prev := ⟨huH, L, hL, huL⟩; rw [hem] at this; exact this

/-- Complete-multipartite upper bound: for any finite complete multipartite graph with `k ≥ 2`
parts and `t : ℕ`, $\chi_{POC}(K_{n_1, \dots, n_k}; t) \le (k - 1) t + 1$. -/
theorem chiPOCBound_completeMultipartiteGraph_le [Fintype ι] [∀ r, Finite (P r)]
    (hk : 2 ≤ Fintype.card ι) (t : ℕ) :
    chiPOCBound (completeMultipartiteGraph P) t ≤ (Fintype.card ι - 1) * t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [chiPOCBound_zero]; exact Nat.zero_le _
  · by_cases hem : IsEmpty (Σ r, P r)
    · rw [chiPOCBound_of_isEmpty]; exact Nat.zero_le _
    · have _ : Nonempty (Σ r, P r) := not_isEmpty_iff.mp hem
      obtain ⟨t', w', ht'pos, ht'le, hw'surj, hw'eq⟩ :=
        exists_surj_weight_eq_chiPOCBound (completeMultipartiteGraph P) ht
      obtain ⟨H, hH⟩ := exists_isMOC P w'
      obtain ⟨Ps, hPs, _, _, hcost⟩ :=
        exists_isMOCPathSystem_bound ht'pos (by omega) hw'surj hH t' ht'pos le_rfl
      rw [show Finset.univ.filter (fun i : Fin t' ↦ i.val < t') = Finset.univ by
        ext i; simp] at hcost
      have := list_sum_map_length_pos hPs; have := mocPathSystem_verts_sum_le (moc_ocf hH) hPs
      have := chiPOC_le (pocColorable_completeMultipartiteGraph_of_isMOCPathSystem hH hPs)
      have := Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card ι - 1) ht'le) 1
      omega

/-- `Fin k` specialization of the `(k - 1) * t + 1` upper bound on complete multipartite graphs. -/
theorem chiPOCBound_completeMultipartiteGraph_fin_le {k : ℕ} (n : Fin k → ℕ)
    (hk : 2 ≤ k) (hn : ∀ r, 1 ≤ n r) (t : ℕ) :
    chiPOCBound (completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))) t ≤ (k - 1) * t + 1 := by
  have _ : ∀ r, Nonempty (Fin (n r)) := fun r ↦ ⟨⟨0, hn r⟩⟩
  simpa using chiPOCBound_completeMultipartiteGraph_le
    (P := fun r : Fin k ↦ Fin (n r)) (by simpa using hk) t

end CorollaryCor

section MainTheoremAndRemarks

variable {V : Type*}

/-- Cleared-denominator `ℕ` upper bound for general graphs: for every finite simple graph `G` and
`t : ℕ`, $\chi_{POC}(G; t) \le (\chi(G) - 1) t + 1$. -/
theorem chiPOCBound_le_chromaticNumber_sub_one_mul_add_one [Finite V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t ≤ (G.chromaticNumber.toNat - 1) * t + 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hem : IsEmpty V
  · rw [chiPOCBound_of_isEmpty]; exact Nat.zero_le _
  · have _ : Nonempty V := not_isEmpty_iff.mp hem
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [chiPOCBound_zero]; exact Nat.zero_le _
    · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G ht
      rw [← hw]
      let k := G.chromaticNumber.toNat
      obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
      by_cases hk : k ≤ 1
      · have hbot : G = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; intro huv
          have _ : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
          exact C.valid huv (Subsingleton.elim (C u) (C v))
        subst hbot
        exact (chiPOC_le (pocColorable_iff.mpr ⟨fun _ ↦ 0, isPOC_bot w _⟩)).trans
          (Nat.le_add_left 1 _)
      · have hk2 : 2 ≤ k := by omega
        let P : Fin k → Type _ := fun c ↦ {v : V // C v = c}
        let φ : G →g completeMultipartiteGraph P := ⟨fun v ↦ ⟨C v, ⟨v, rfl⟩⟩, fun huv ↦ C.valid huv⟩
        let inv : (Σ c : Fin k, P c) → V := fun ⟨_, x⟩ ↦ x.1
        have hcomp : (w ∘ inv) ∘ φ = w := by ext v; rfl
        have hle1 : chiPOC G w ≤ chiPOC (completeMultipartiteGraph P) (w ∘ inv) := by
          have h := chiPOC_comp_hom_le φ (w ∘ inv); rwa [hcomp] at h
        have hle3 := chiPOCBound_completeMultipartiteGraph_le (P := P) (by simpa using hk2) t
        simp only [Fintype.card_fin] at hle3
        exact hle1.trans ((chiPOC_le_chiPOCBound (completeMultipartiteGraph P) (w ∘ inv)).trans
          hle3)

/-- Guarded `ℝ`-ratio bound for general graphs with `2 ≤ G.chromaticNumber`:
$(\chi_{POC}(G; t) - 1) / (\chi(G) - 1) \le t$. -/
theorem chiPOCBound_sub_one_div_chromaticNumber_sub_one_le [Finite V] (G : SimpleGraph V) (t : ℕ)
    (hχ : 2 ≤ G.chromaticNumber) :
    ((chiPOCBound G t : ℝ) - 1) / ((G.chromaticNumber.toNat : ℝ) - 1) ≤ (t : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hk2 : 2 ≤ G.chromaticNumber.toNat :=
    Nat.cast_le.mp ((ENat.natCast_toNat hne_top).symm ▸ hχ)
  have hden_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast hk2
    linarith
  rw [div_le_iff₀ hden_pos]
  have hreal : (chiPOCBound G t : ℝ) ≤ (((G.chromaticNumber.toNat - 1) * t + 1 : ℕ) : ℝ) := by
    exact_mod_cast chiPOCBound_le_chromaticNumber_sub_one_mul_add_one G t
  push_cast [Nat.cast_sub (by omega : 1 ≤ G.chromaticNumber.toNat)] at hreal; linarith

/-- Layer-block POC upper bound for a single weighting `w : V → Fin t`:
$\chi_{POC}(G, w) \le t \cdot \chi(G)$. -/
theorem chiPOC_le_mul_chromaticNumber [Finite V] (G : SimpleGraph V) {t : ℕ} (w : V → Fin t) :
    chiPOC G w ≤ t * G.chromaticNumber.toNat := by
  by_cases hem : IsEmpty V
  · rw [(chiPOC_eq_zero_iff G w).mpr hem]; exact Nat.zero_le _
  · have _ : Nonempty V := not_isEmpty_iff.mp hem
    let k := G.chromaticNumber.toNat
    obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    let c : V → Fin (t * k) := fun v ↦ ⟨(w v).val * k + (C v).val, by
      have := (w v).isLt; have := (C v).isLt; nlinarith⟩
    refine chiPOC_le (pocColorable_iff.mpr ⟨c, isPOC_iff_proper_and_lt.mpr ⟨?_, ?_⟩⟩)
    · intro u v huv heq
      have hval := congrArg Fin.val heq; dsimp [c] at hval
      rcases lt_trichotomy (w u).val (w v).val with hlt | heqw | hgt
      · have : (w u).val * k + (C u).val < (w v).val * k := by have := (C u).isLt; nlinarith
        omega
      · exact C.valid huv (Fin.ext (by nlinarith))
      · have : (w v).val * k + (C v).val < (w u).val * k := by have := (C v).isLt; nlinarith
        omega
    · intro u v _ hwlt
      change (w u).val * k + (C u).val < (w v).val * k + (C v).val
      have := (C u).isLt; have : (w u).val < (w v).val := hwlt; nlinarith

/-- Unrefined product bound: $\chi_{POC}(G; t) \le t \cdot \chi(G)$. -/
theorem chiPOCBound_le_mul_chromaticNumber [Finite V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t ≤ t * G.chromaticNumber.toNat := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [chiPOCBound_zero]; exact Nat.zero_le _
  · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G ht
    exact hw ▸ chiPOC_le_mul_chromaticNumber G w

/-- Guarded `ℝ`-ratio form of the product bound (`[Nonempty V]`):
$\chi_{POC}(G; t) / \chi(G) \le t$. -/
theorem chiPOCBound_div_chromaticNumber_le [Finite V] [Nonempty V] (G : SimpleGraph V) (t : ℕ) :
    (chiPOCBound G t : ℝ) / (G.chromaticNumber.toNat : ℝ) ≤ (t : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  have hpos := (G.colorable_chromaticNumber_of_fintype).chromaticNumber_pos
  have hk_pos : 0 < G.chromaticNumber.toNat :=
    Nat.cast_pos.mp ((ENat.natCast_toNat hne_top).symm ▸ hpos)
  rw [div_le_iff₀ (by exact_mod_cast hk_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ))]
  exact_mod_cast chiPOCBound_le_mul_chromaticNumber G t

/-- Clique lower bound: any clique `s` of `G` has cardinality at most $\chi_{POC}(G; t)$ whenever
`1 ≤ t`. -/
theorem card_le_chiPOCBound_of_isClique [Finite V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique (s : Set V)) {t : ℕ} (ht : 1 ≤ t) : #s ≤ chiPOCBound G t := by
  let w : V → Fin t := fun _ ↦ ⟨0, ht⟩
  exact (Nat.cast_le.mp (hs.card_le_chromaticNumber.trans (chromaticNumber_le_chiPOC G w))).trans
    (chiPOC_le_chiPOCBound G w)

end MainTheoremAndRemarks

section Sharpness

variable {ι : Type*} {P : ι → Type*}

/-- Sharpness construction on complete multipartite graphs: when `2 ≤ Fintype.card ι`, `1 ≤ t`, and
every part has size `≥ t`, there exists a surjective weighting `w` attaining all `t` weights in
every part such that every MOC `H` satisfies
`∃ S, IsMaxMOCPathSubgraph P w H S ∧ S.verts.ncard = 2 * t - 2` (and in fact every maximum
path subgraph has `2 * t - 2` vertices) and
`chiPOC (completeMultipartiteGraph P) w = (k - 1) * t + 1`. -/
theorem exists_weight_sharp_completeMultipartiteGraph [Fintype ι] [∀ r, Fintype (P r)]
    (hk : 2 ≤ Fintype.card ι) {t : ℕ} (ht : 1 ≤ t) (hcard : ∀ r : ι, t ≤ Fintype.card (P r)) :
    ∃ w : (Σ r, P r) → Fin t, Surjective w ∧
      (∀ r : ι, ∀ i : Fin t, ∃ y : P r, w ⟨r, y⟩ = i) ∧
      (∀ H : Fin t → Finset (Σ r, P r), IsMOC P w H →
        (∃ S, IsMaxMOCPathSubgraph P w H S ∧ S.verts.ncard = 2 * t - 2) ∧
        ∀ S, IsMaxMOCPathSubgraph P w H S → S.verts.ncard = 2 * t - 2) ∧
      chiPOC (completeMultipartiteGraph P) w = (Fintype.card ι - 1) * t + 1 := by
  classical
  let e : ∀ r : ι, P r ≃ Fin (Fintype.card (P r)) := fun r ↦ Fintype.equivFin (P r)
  let w : (Σ r, P r) → Fin t := fun ⟨r, y⟩ ↦ ⟨min (e r y).val (t - 1), by omega⟩
  have hpart : ∀ r : ι, ∀ i : Fin t, ∃ y : P r, w ⟨r, y⟩ = i := fun r i ↦ by
    refine ⟨(e r).symm ⟨i.val, i.isLt.trans_le (hcard r)⟩, Fin.ext ?_⟩
    change min (e r _).val (t - 1) = i.val
    rw [Equiv.apply_symm_apply]; exact min_eq_left (Nat.le_pred_of_lt i.isLt)
  have hneι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsurj : Surjective w := fun i ↦ let ⟨y, hy⟩ := hpart hneι.some i; ⟨⟨hneι.some, y⟩, hy⟩
  obtain ⟨r₀, r₁, hr01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hMOC_prop : ∀ H : Fin t → Finset (Σ r, P r), IsMOC P w H →
      ((∃ S, IsMaxMOCPathSubgraph P w H S ∧ S.verts.ncard = 2 * t - 2) ∧
       ∀ S, IsMaxMOCPathSubgraph P w H S → S.verts.ncard = 2 * t - 2) ∧
      ∀ S, IsMOCPathSubgraph P w H S →
        (Fintype.card ι - 1) * t + 1 ≤
          ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent := by
    intro H hH
    have hOCF := moc_ocf hH
    have hHcard : ∀ i : Fin t, #(H i) = Fintype.card ι := fun i ↦ by
      rw [(hH.card_eq i).1, show Finset.univ.filter (fun r : ι ↦ ∃ y : P r, w ⟨r, y⟩ = i) =
        Finset.univ by ext r; simp [hpart r i], Finset.card_univ]
    have hlen2 : ∀ {Ps : List (List (Σ r, P r))}, IsMOCPathSystem P w H Ps →
        ∀ L ∈ Ps, L.length = 2 := fun hPs L hL ↦ by
      have hpath := isMOCPath_iff.mp ((isMOCPathSystem_iff.mp hPs).1 L hL)
      by_contra hne2
      have hsing := hpath.2.2.2.2.2 (by have := hpath.1; omega) 1 (by omega) le_rfl
      have hle1 : #(H (w L[1])) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        (hsing a ha).trans (hsing b hb).symm
      have := hHcard (w L[1]); omega
    have hcost_ge : ∀ S, IsMOCPathSubgraph P w H S →
        (Fintype.card ι - 1) * t + 1 ≤
          ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent := by
      rintro S hS
      have hverts_le := hS.verts_ncard_le_two_mul_sub_two hOCF
      obtain ⟨Ps, hPs, rfl⟩ := isMOCPathSubgraph_iff.mp hS
      rw [mocPathSubgraph_verts_ncard hPs, mocPathSubgraph_comp_card hPs]
      have hrep : Ps.map List.length = List.replicate Ps.length 2 :=
        List.eq_replicate_iff.mpr ⟨by simp, fun _ hn ↦ by
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hn; exact hlen2 hPs L hL⟩
      have hsum2 : (Ps.map List.length).sum = 2 * Ps.length := by
        rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
      have h2le : 2 * Ps.length ≤ 2 * t - 2 := by
        rwa [← hsum2, ← mocPathSubgraph_verts_ncard hPs]
      rw [hsum2, show ∑ i : Fin t, #(H i) = Fintype.card ι * t by
        simp [hHcard, Finset.sum_const, smul_eq_mul, mul_comm], Nat.sub_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_left t (by omega : 0 < Fintype.card ι); omega
    have hex_max : ∃ S, IsMaxMOCPathSubgraph P w H S ∧ S.verts.ncard = 2 * t - 2 := by
      rcases eq_or_lt_of_le ht with rfl | ht2
      · refine ⟨⊥, isMaxMOCPathSubgraph_iff.mpr ⟨isMOCPathSubgraph_bot P w H, fun S' hS' ↦ ?_⟩,
          by simp⟩
        have := hS'.verts_ncard_le_two_mul_sub_two hOCF; simp at this ⊢; omega
      · let partVert (r : ι) (i : Fin t) : Σ r', P r' :=
          ⟨r, ((hH.part_mem_iff r i).1.mp (hpart r i)).choose⟩
        have hpartVert : ∀ r i, partVert r i ∈ H i ∧ (partVert r i).1 = r := fun r i ↦
          ⟨((hH.part_mem_iff r i).1.mp (hpart r i)).choose_spec, rfl⟩
        have hw_pv : ∀ r i, w (partVert r i) = i := fun r i ↦ ocf_w_eq hOCF (hpartVert r i).1
        let mkPair (j : Fin (t - 1)) : List (Σ r, P r) :=
          let r := if j.val % 2 = 0 then r₀ else r₁
          [partVert r ⟨j.val, by omega⟩, partVert r ⟨j.val + 1, by omega⟩]
        let Ps : List (List (Σ r, P r)) := (List.finRange (t - 1)).map mkPair
        have hPs_sys : IsMOCPathSystem P w H Ps := by
          rw [isMOCPathSystem_iff]
          refine ⟨fun L hL ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
            exact isMOCPath_pair hOCF (hpartVert _ _).1 (hpartVert _ _).1 rfl rfl
          · rw [List.pairwise_iff_getElem]; intro j₁ j₂ hj₁ hj₂ hlt
            simp only [Ps, List.length_map, List.length_finRange] at hj₁ hj₂
            simp only [Ps, List.getElem_map, List.getElem_finRange, mkPair]
            intro x hx₁ hx₂; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx₁ hx₂
            rcases eq_or_ne j₂ (j₁ + 1) with rfl | hne1
            · have hr_ne : (if j₁ % 2 = 0 then r₀ else r₁) ≠
                  (if (j₁ + 1) % 2 = 0 then r₀ else r₁) := by
                split_ifs with h1 h2 <;> [omega; exact hr01; exact hr01.symm; omega]
              rcases hx₁ with h | h <;> rcases hx₂ with h' | h' <;>
                exact hr_ne (by simpa [partVert] using congrArg Sigma.fst (h.symm.trans h'))
            · rcases hx₁ with h | h <;> rcases hx₂ with h' | h' <;>
                [have hw := congrArg (fun z ↦ (w z).val) (h.symm.trans h');
                 have hw := congrArg (fun z ↦ (w z).val) (h.symm.trans h');
                 have hw := congrArg (fun z ↦ (w z).val) (h.symm.trans h');
                 have hw := congrArg (fun z ↦ (w z).val) (h.symm.trans h')] <;>
                rw [hw_pv, hw_pv] at hw <;> dsimp at hw <;> omega
          · rw [List.pairwise_iff_getElem]; intro j₁ j₂ hj₁ hj₂ hlt
            simp only [Ps, List.length_map, List.length_finRange] at hj₁ hj₂
            simp only [Ps, List.getElem_map, List.getElem_finRange, Fin.cast_mk, mkPair]
            rw [Set.ncard_le_one (Set.toFinite _)]; intro i₁ hi₁ i₂ hi₂
            have hmp : ∀ {a r i} (ha : a + 1 < t),
                (∃ x ∈ [partVert r ⟨a, by omega⟩, partVert r ⟨a + 1, ha⟩], x ∈ H i) →
                i.val = a ∨ i.val = a + 1 := fun ha ⟨x, hx, hxH⟩ ↦ by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
              rcases hx with rfl | rfl <;> [left; right] <;>
                exact congrArg Fin.val ((ocf_w_eq hOCF hxH).symm.trans (hw_pv _ _))
            have := hmp (by omega) hi₁.1; have := hmp (by omega) hi₁.2
            have := hmp (by omega) hi₂.1; have := hmp (by omega) hi₂.2
            exact Fin.ext (by omega)
          · have hsub : {x : Σ r, P r | x ∈ H i ∧ ∃ L ∈ Ps, x ∈ L} ⊆
                {partVert (if i.val % 2 = 0 then r₀ else r₁) i,
                 partVert (if (i.val - 1) % 2 = 0 then r₀ else r₁) i} := by
              rintro x ⟨hxH, L, hL, hxL⟩; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL
              simp only [mkPair, List.mem_cons, List.mem_nil_iff, or_false] at hxL
              have hwi := ocf_w_eq hOCF hxH
              rcases hxL with rfl | rfl <;> rw [hw_pv] at hwi <;> subst hwi
              · exact .inl rfl
              · exact .inr (by simp)
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
              ((Set.ncard_insert_le _ _).trans (by simp))
        have hlen_sum : (Ps.map List.length).sum = 2 * t - 2 := by
          have hs : Ps.map List.length = List.replicate (t - 1) 2 :=
            List.eq_replicate_iff.mpr ⟨by simp [Ps], fun n hn ↦ by
              obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hn
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hL; rfl⟩
          rw [hs, List.sum_replicate, smul_eq_mul]; omega
        refine ⟨mocPathSubgraph P Ps, isMaxMOCPathSubgraph_iff.mpr
            ⟨isMOCPathSubgraph_iff.mpr ⟨Ps, hPs_sys, rfl⟩, fun S' hS' ↦ ?_⟩, ?_⟩ <;>
          rw [mocPathSubgraph_verts_ncard hPs_sys, hlen_sum]
        exact hS'.verts_ncard_le_two_mul_sub_two hOCF
    refine ⟨⟨hex_max, fun S hS ↦ ?_⟩, hcost_ge⟩
    obtain ⟨S₀, hS₀, hS₀_card⟩ := hex_max; have hS' := isMaxMOCPathSubgraph_iff.mp hS
    exact le_antisymm (hS'.1.verts_ncard_le_two_mul_sub_two hOCF)
      (hS₀_card ▸ hS'.2 S₀ (isMaxMOCPathSubgraph_iff.mp hS₀).1)
  refine ⟨w, hsurj, hpart, fun H hH ↦ (hMOC_prop H hH).1, le_antisymm ?_ ?_⟩
  · exact (chiPOC_le_chiPOCBound (completeMultipartiteGraph P) w).trans
      (chiPOCBound_completeMultipartiteGraph_le hk t)
  · obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC (completeMultipartiteGraph P) w)
    obtain ⟨H, hH⟩ := exists_isMOC P w
    obtain ⟨S, hS, hle⟩ := exists_isMOCPathSubgraph_cost_le hsurj hH hc
    exact ((hMOC_prop H hH).2 S hS).trans hle

/-- Sharpness of the complete-multipartite upper bound: when `2 ≤ Fintype.card ι`, `1 ≤ t`, and
`∀ r : ι, t ≤ Fintype.card (P r)`, $\chi_{POC}(K_P; t) = (k - 1) t + 1$. -/
theorem chiPOCBound_completeMultipartiteGraph_eq_of_le_card [Fintype ι] [∀ r, Fintype (P r)]
    (hk : 2 ≤ Fintype.card ι) {t : ℕ} (ht : 1 ≤ t) (hcard : ∀ r : ι, t ≤ Fintype.card (P r)) :
    chiPOCBound (completeMultipartiteGraph P) t = (Fintype.card ι - 1) * t + 1 := by
  obtain ⟨w, -, -, -, hchi⟩ := exists_weight_sharp_completeMultipartiteGraph hk ht hcard
  exact le_antisymm (chiPOCBound_completeMultipartiteGraph_le hk t)
    (hchi ▸ chiPOC_le_chiPOCBound (completeMultipartiteGraph P) w)

/-- Sharpness of the `ℝ`-ratio upper bound on complete multipartite graphs with
`∀ r : ι, t ≤ Fintype.card (P r)`. -/
theorem chiPOCBound_sub_one_div_chromaticNumber_sub_one_completeMultipartiteGraph_eq [Fintype ι]
    [∀ r, Fintype (P r)] (hk : 2 ≤ Fintype.card ι) {t : ℕ} (ht : 1 ≤ t)
    (hcard : ∀ r : ι, t ≤ Fintype.card (P r)) :
    ((chiPOCBound (completeMultipartiteGraph P) t : ℝ) - 1) /
      (((completeMultipartiteGraph P).chromaticNumber.toNat : ℝ) - 1) = (t : ℝ) := by
  have hne : ∀ r : ι, Nonempty (P r) := fun r ↦
    Fintype.card_pos_iff.mp (lt_of_lt_of_le ht (hcard r))
  have hchrom : (completeMultipartiteGraph P).chromaticNumber = Fintype.card ι :=
    SimpleGraph.completeMultipartiteGraph.chromaticNumber P (fun r ↦ (hne r).some)
  have htoNat : (completeMultipartiteGraph P).chromaticNumber.toNat = Fintype.card ι := by
    rw [hchrom]; simp
  rw [chiPOCBound_completeMultipartiteGraph_eq_of_le_card hk ht hcard, htoNat]
  have hden_ne : ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
    linarith
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hden_ne]

end Sharpness

end Papers.arxiv_2102_08432
