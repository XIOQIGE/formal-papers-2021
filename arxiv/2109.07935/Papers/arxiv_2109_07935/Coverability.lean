module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vojtěch Dvořák, Harry Metrebian, "A new upper bound for the Ramsey number of fans",
arXiv:2109.07935 (v1), https://arxiv.org/abs/2109.07935 (DOI:
https://doi.org/10.1016/j.ejc.2022.103680). Original paper copyright (c) 2021-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and Section 5
thereof). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2109_07935.HallAndMatching

/-!
# Bipartite Clique–Independent-Set Fans, Witness Sets, and Coverability

Formalizes Lemma 2.3, witness sets (Observation 2.4), coverability (Definition 2.5,
Observation 2.6), and 3-coverable extractions from Dvořák–Metrebian,
*A new upper bound for the Ramsey number of fans* (`arXiv:2109.07935v1`).

## Main declarations

- Bipartite fan (Lemma 2.3, `156-158`): `Papers.arxiv_2109_07935.bipartite_clique_indep_fan`,
  `Papers.arxiv_2109_07935.bipartite_clique_indep_fan_of_subsets`,
  `Papers.arxiv_2109_07935.nat_ceil_three_fourths_sub_three_halves`
- Witness sets (Observation 2.4, `178-194`): `Papers.arxiv_2109_07935.exists_fanWitnessS`,
  `Papers.arxiv_2109_07935.fanWitnessS`, `Papers.arxiv_2109_07935.fanWitnessC`,
  `Papers.arxiv_2109_07935.fanWitnessS_card_ge`, `Papers.arxiv_2109_07935.fanWitnessC_card_le`
- Coverability (Definition 2.5, Observation 2.6, `198-218`):
  `Papers.arxiv_2109_07935.IsGreedyCoveringSeq`, `Papers.arxiv_2109_07935.IsTCoverable`,
  `Papers.arxiv_2109_07935.exists_isTCoverable`,
  `Papers.arxiv_2109_07935.isGreedyCoveringSeq_antitone_step`,
  `Papers.arxiv_2109_07935.isGreedyCoveringSeq_prefix_sum_mul`,
  `Papers.arxiv_2109_07935.isGreedyCoveringSeq_disjoint_fanWitnessS`,
  `Papers.arxiv_2109_07935.le_of_isTCoverable_of_card_gt`,
  `Papers.arxiv_2109_07935.friendshipGraph_compl_of_fanWitnessS_sum`
- Subsection 4.3 / 4.4 (`335-365`, `438-460`):
  `Papers.arxiv_2109_07935.exists_black_clique_T_of_coverable3`,
  `Papers.arxiv_2109_07935.IsRemovalIndepSet`,
  `Papers.arxiv_2109_07935.exists_white_clique_C_large`,
  `Papers.arxiv_2109_07935.exists_max_isRemovalIndepSet`

## Source correspondence (`septemberv1.tex`)

- Formalization note (`166`): Hall on $N(z) \cap B \to A \setminus \{z\}$ gives
  $|N(U) \cap (A \setminus \{z\})| < |U| - (d - k/2)$, so $|N(U) \cap A| \le |U| - (d - k/2)$
  with $z$; `bipartite_clique_indep_fan` uses $2\lfloor(3k-3)/4\rfloor + 1 - k$ ($k \ge 3$).
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

section MatchingHelpers

variable {V : Type*}

private def covAddEdge [DecidableEq V] (m : V → Option V) (u v : V) : V → Option V :=
  fun x ↦ if x = u then some v else if x = v then some u else m x

private lemma card_filter_isSome_add_none {S : Finset V} (M : V → Option V) :
    (S.filter fun x ↦ (M x).isSome).card + (S.filter fun x ↦ M x = none).card = S.card := by
  classical
  have h := card_filter_add_card_filter_not (s := S) (fun x ↦ (M x).isSome)
  rwa [show S.filter (fun x ↦ ¬(M x).isSome) = S.filter fun x ↦ M x = none from
    by ext x; simp] at h

private lemma isMatchOn_covAddEdge [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {m : V → Option V} (hm : H.IsMatchOn S m) {u v : V} (huS : u ∈ S) (hvS : v ∈ S)
    (hadj : H.Adj u v) (hu : m u = none) (hv : m v = none) :
    H.IsMatchOn S (covAddEdge m u v) := by
  have hm_p := (isMatchOn_def H S m).mp hm; have hne := H.ne_of_adj hadj; rw [isMatchOn_def]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;> simp only [covAddEdge] at hxy ⊢
  · split_ifs at hxy with h1 h2
    · cases hxy; exact ⟨h1 ▸ huS, hvS, h1 ▸ hadj⟩
    · cases hxy; exact ⟨h2 ▸ hvS, huS, h2 ▸ hadj.symm⟩
    · exact hm_p.1 x y hxy
  · split_ifs at hxy with h1 h2
    · cases hxy; simp [hne.symm, h1]
    · cases hxy; simp [h2]
    · have hyu : y ≠ u := fun h ↦ by have hmy := hm_p.2 x y hxy; rw [h, hu] at hmy; cases hmy
      have hyv : y ≠ v := fun h ↦ by have hmy := hm_p.2 x y hxy; rw [h, hv] at hmy; cases hmy
      simp [hyu, hyv, hm_p.2 x y hxy]

private lemma matchedOn_covAddEdge [DecidableEq V] {S : Finset V} {m : V → Option V}
    {u v : V} (huS : u ∈ S) (hvS : v ∈ S) (hne : u ≠ v) (hu : m u = none) (hv : m v = none) :
    matchedOn S (covAddEdge m u v) = matchedOn S m + 2 := by
  rw [matchedOn_def, matchedOn_def, show S.filter (fun x ↦ (covAddEdge m u v x).isSome) =
      insert u (insert v (S.filter fun x ↦ (m x).isSome)) from by
    ext x; simp only [mem_filter, mem_insert]; by_cases hxu : x = u
    · subst hxu; simp [covAddEdge, huS]
    · by_cases hxv : x = v <;> simp [covAddEdge, hxu, hxv, hvS, hne.symm],
    card_insert_of_notMem (by simp [hne, hu]), card_insert_of_notMem (by simp [hv])]

private lemma isMatchOn_filter_isSome_self {H : SimpleGraph V} {S : Finset V}
    {M : V → Option V} (hM : H.IsMatchOn S M) :
    H.IsMatchOn (S.filter fun x ↦ (M x).isSome) M ∧
      matchedOn (S.filter fun x ↦ (M x).isSome) M = matchedOn S M := by
  classical
  have hprop := (isMatchOn_def H S M).mp hM
  have hMf : H.IsMatchOn (S.filter fun x ↦ (M x).isSome) M := by
    rw [isMatchOn_def]; refine ⟨fun x y hxy ↦ ?_, hprop.2⟩; have hxy' := hprop.1 x y hxy
    exact ⟨mem_filter.mpr ⟨hxy'.1, by simp [hxy]⟩,
      mem_filter.mpr ⟨hxy'.2.1, by simp [hprop.2 x y hxy]⟩, hxy'.2.2⟩
  exact ⟨hMf, matchedOn_eq_of_isMatchOn hMf (filter_subset _ S)⟩

private lemma isMatchOn_max_unmatched_split (H : SimpleGraph V) (R : Finset V) :
    ∃ (M : V → Option V) (m : ℕ), H.IsMatchOn (R.filter fun x ↦ (M x).isSome) M ∧
      matchedOn (R.filter fun x ↦ (M x).isSome) M = 2 * m ∧
      H.IsIndepSet ((R.filter fun x ↦ !(M x).isSome) : Set V) ∧
      2 * m + (R.filter fun x ↦ !(M x).isSome).card = R.card := by
  classical
  obtain ⟨M, hM, hMmax⟩ := H.exists_isMatchOn_maxMatchedOn R; obtain ⟨m, hm⟩ := even_matchedOn hM
  obtain ⟨hMr, hMrc⟩ := isMatchOn_filter_isSome_self hM
  have hInd : H.IsIndepSet ((R.filter fun x ↦ !(M x).isSome) : Set V) := fun x hx y hy hxy ↦ by
    by_contra hadj; obtain ⟨hxR, hMx⟩ := mem_filter.mp (mem_coe.mp hx)
    obtain ⟨hyR, hMy⟩ := mem_filter.mp (mem_coe.mp hy)
    have hMx' := Option.not_isSome_iff_eq_none.mp (by simpa using hMx)
    have hMy' := Option.not_isSome_iff_eq_none.mp (by simpa using hMy)
    have hle := matchedOn_le_maxMatchedOn (isMatchOn_covAddEdge hM hxR hyR hadj hMx' hMy')
    rw [matchedOn_covAddEdge hxR hyR hxy hMx' hMy', hMmax] at hle; omega
  have hadd := card_filter_isSome_add_none (S := R) M; have hm_eq := matchedOn_def R M
  have hfilt : R.filter (fun x ↦ !(M x).isSome) = R.filter (fun x ↦ M x = none) := by ext x; simp
  exact ⟨M, m, hMr, by rw [hMrc, hm]; omega, hInd, by rw [hfilt]; omega⟩

private lemma isMatchOn_bipartite_restrict [DecidableEq V] {H : SimpleGraph V} {X Y : Finset V}
    {M : V → Option V} (hdisj : Disjoint X Y) (hM : H.IsMatchOn (X ∪ Y) M)
    (hcross : ∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    let Xm := X.filter fun x ↦ (M x).isSome; let Ym := Y.filter fun y ↦ (M y).isSome
    H.IsMatchOn (Xm ∪ Ym) M ∧ Xm.card = Ym.card ∧
      matchedOn (Xm ∪ Ym) M = 2 * Ym.card ∧ matchedOn (X ∪ Y) M = 2 * Ym.card := by
  intro Xm Ym; have hMp := (isMatchOn_def H (X ∪ Y) M).mp hM
  have hfilt : (X ∪ Y).filter (fun v ↦ (M v).isSome) = Xm ∪ Ym := by
    ext v; simp only [mem_filter, mem_union, Xm, Ym]; tauto
  obtain ⟨hMf, hMfc⟩ := isMatchOn_filter_isSome_self hM; rw [hfilt] at hMf hMfc
  have hcard_eq : Xm.card = Ym.card := Finset.card_bij (fun x _ ↦ (M x).getD x)
    (fun x hx ↦ by
      obtain ⟨hxX, hmx⟩ := mem_filter.mp hx; obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hmx
      simpa [Ym, hxy] using ⟨(hcross x y hxy).elim And.right fun h ↦
        (Finset.disjoint_left.mp hdisj hxX h.1).elim, by simp [hMp.2 x y hxy]⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hx₁).2
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hx₂).2
      simp only [hy₁, hy₂, Option.getD_some] at heq; subst heq
      exact Option.some.inj ((hMp.2 x₁ y₁ hy₁).symm.trans (hMp.2 x₂ y₁ hy₂)))
    (fun y hy ↦ by
      obtain ⟨hyY, hmy⟩ := mem_filter.mp hy; obtain ⟨x, hyx⟩ := Option.isSome_iff_exists.mp hmy
      have hxy := hMp.2 y x hyx; exact ⟨x, mem_filter.mpr ⟨(hcross y x hyx).elim (fun h ↦
        (Finset.disjoint_right.mp hdisj hyY h.1).elim) And.right, by simp [hxy]⟩, by simp [hxy]⟩)
  have hmatched_m : matchedOn (Xm ∪ Ym) M = 2 * Ym.card := by
    rw [matchedOn_def, show (Xm ∪ Ym).filter (fun v ↦ (M v).isSome) = Xm ∪ Ym from by
      ext v; simp only [mem_filter, mem_union, Xm, Ym]; tauto,
      card_union_of_disjoint (hdisj.mono (filter_subset _ X) (filter_subset _ Y))]
    dsimp only [Xm, Ym] at hcard_eq ⊢; omega
  exact ⟨hMf, hcard_eq, hmatched_m, hMfc.symm.trans hmatched_m⟩

private lemma exists_isMatchOn_bipartite_plus_two_cliques [DecidableEq V] {H : SimpleGraph V}
    {X Y₁ Y₂ : Finset V} (hXY₁ : Disjoint X Y₁) (hXY₂ : Disjoint X Y₂) (hY : Disjoint Y₁ Y₂)
    (hY₁cq : H.IsClique (Y₁ : Set V)) (hY₂cq : H.IsClique (Y₂ : Set V)) {M : V → Option V}
    (hM : H.IsMatchOn (X ∪ (Y₁ ∪ Y₂)) M)
    (hcross : ∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y₁ ∪ Y₂) ∨ (u ∈ Y₁ ∪ Y₂ ∧ v ∈ X)) :
    ∃ S ⊆ X ∪ (Y₁ ∪ Y₂), ∃ (M' : V → Option V) (r₁ r₂ : ℕ), r₁ ≤ Y₁.card ∧ r₂ ≤ Y₂.card ∧
      matchedOn (X ∪ (Y₁ ∪ Y₂)) M = 2 * (r₁ + r₂) ∧ H.IsMatchOn S M' ∧
      matchedOn S M' = 2 * (r₁ + r₂) + 2 * ((Y₁.card - r₁) / 2) + 2 * ((Y₂.card - r₂) / 2) := by
  let Xm := X.filter fun x ↦ (M x).isSome; let Ym := (Y₁ ∪ Y₂).filter fun y ↦ (M y).isSome
  obtain ⟨hMr, _, hMrc, hMeq⟩ :=
    isMatchOn_bipartite_restrict (disjoint_union_right.mpr ⟨hXY₁, hXY₂⟩) hM hcross
  let Y₁r := Y₁ \ Ym; let Y₂r := Y₂ \ Ym; have hYm_sub : Ym ⊆ Y₁ ∪ Y₂ := filter_subset _ _
  obtain ⟨M₁, hM₁, hMc₁⟩ := isMatchOn_pair_clique (hY₁cq.subset sdiff_subset)
  obtain ⟨M₂, hM₂, hMc₂⟩ := isMatchOn_pair_clique (hY₂cq.subset sdiff_subset)
  obtain ⟨M₁', hM₁', hMc₁'⟩ := isMatchOn_union_disjoint (S₂ := Y₁r) (disjoint_union_left.mpr
    ⟨hXY₁.mono (filter_subset _ X) sdiff_subset, disjoint_sdiff_self_right⟩) hMr hM₁
  obtain ⟨M', hM', hMc'⟩ := isMatchOn_union_disjoint (S₂ := Y₂r) (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hXY₂.mono (filter_subset _ X) sdiff_subset,
      disjoint_sdiff_self_right⟩, hY.mono sdiff_subset sdiff_subset⟩) hM₁' hM₂
  have hYm_split : (Y₁ ∩ Ym).card + (Y₂ ∩ Ym).card = Ym.card := by
    rw [← card_union_of_disjoint (hY.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right, inter_eq_right.mpr hYm_sub]
  change matchedOn (Xm ∪ Ym) M = 2 * Ym.card at hMrc
  change matchedOn (X ∪ (Y₁ ∪ Y₂)) M = 2 * Ym.card at hMeq
  change matchedOn Y₁r M₁ = 2 * (Y₁r.card / 2) at hMc₁
  change matchedOn Y₂r M₂ = 2 * (Y₂r.card / 2) at hMc₂
  refine ⟨(Xm ∪ Ym) ∪ Y₁r ∪ Y₂r, fun u hu ↦ by
      simp only [Xm, Ym, Y₁r, Y₂r, mem_union, mem_sdiff, mem_filter] at hu ⊢; tauto,
    M', (Y₁ ∩ Ym).card, (Y₂ ∩ Ym).card, card_le_card inter_subset_left,
    card_le_card inter_subset_left, by rw [hMeq, hYm_split], hM', by rw [hMc', hMc₁', hMrc, hMc₁,
      hMc₂, hYm_split, card_sdiff, card_sdiff, inter_comm Ym Y₁, inter_comm Ym Y₂]⟩

private lemma exists_isMatchOn_bipartite_plus_clique [DecidableEq V] {H : SimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y) (hYcq : H.IsClique (Y : Set V)) {M : V → Option V}
    (hM : H.IsMatchOn (X ∪ Y) M)
    (hcross : ∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    ∃ S ⊆ X ∪ Y, ∃ (M' : V → Option V) (ym : ℕ), ym ≤ Y.card ∧
      matchedOn (X ∪ Y) M = 2 * ym ∧ H.IsMatchOn S M' ∧
      matchedOn S M' = 2 * ym + 2 * ((Y.card - ym) / 2) := by
  obtain ⟨S, hS, M', r₁, r₂, hr₁, hr₂, hMeq, hM', hMc'⟩ :=
    exists_isMatchOn_bipartite_plus_two_cliques hdisj (disjoint_empty_right X)
      (disjoint_empty_right Y) hYcq (by simp) (by simpa using hM) (by simpa using hcross)
  simp only [union_empty, card_empty, Nat.le_zero] at hS hMeq hr₂ hMc'
  subst hr₂; exact ⟨S, hS, M', r₁, hr₁, hMeq, hM', by simpa using hMc'⟩

private lemma friendshipGraph_isContained_of_isMatchOn_neighbors {H : SimpleGraph V}
    {v : V} {S : Finset V} {M : V → Option V} {l : ℕ}
    (hS : ∀ u ∈ S, H.Adj v u) (hM : H.IsMatchOn S M) (hl : 2 * l ≤ matchedOn S M) :
    friendshipGraph l ⊑ H := friendshipGraph_isContained_iff.mpr
  ⟨v, cliqueUnion_two_isContained_induce_mono hS (cliqueUnion_two_isContained_of_isMatchOn hM hl)⟩

private lemma mem_neighborsIn_singleton_adj {H : SimpleGraph V} {Y : Finset V} {v u : V}
    (hu : u ∈ H.neighborsIn Y {v}) : H.Adj v u := by
  obtain ⟨_, w, hw, hwu⟩ := mem_neighborsIn.mp hu; rwa [mem_singleton.mp hw] at hwu

private lemma exists_complete_bipartite_isMatchOn [DecidableEq V] {H : SimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y) {k : ℕ} (hX : k ≤ X.card) (hY : k ≤ Y.card)
    (hadj : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y) :
    ∃ X₁ Y₁ : Finset V, X₁ ⊆ X ∧ Y₁ ⊆ Y ∧ X₁.card = k ∧ Y₁.card = k ∧ Disjoint X₁ Y₁ ∧
      ∃ M : V → Option V, H.IsMatchOn (X₁ ∪ Y₁) M ∧ matchedOn (X₁ ∪ Y₁) M = 2 * k := by
  obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq hX
  obtain ⟨Y₁, hY₁, hY₁c⟩ := exists_subset_card_eq hY
  let eX := X₁.equivFin.trans (finCongr hX₁c); let eY := (Y₁.equivFin.trans (finCongr hY₁c)).symm
  let f : V → V := fun x ↦ if hx : x ∈ X₁ then (eY (eX ⟨x, hx⟩)).1 else x
  have hinj : Set.InjOn f X₁ := fun x hx y hy hxy ↦ by
    dsimp only [f] at hxy; split_ifs at hxy with hx' hy'
    exacts [congrArg Subtype.val (eX.injective (eY.injective (Subtype.ext hxy))),
      (hy' hy).elim, (hx' hx).elim, (hx' hx).elim]
  have hf : ∀ x ∈ X₁, f x ∈ Y₁ ∧ H.Adj x (f x) := fun x hx ↦ by
    dsimp only [f]; split_ifs; have hm := (eY (eX ⟨x, hx⟩)).2
    exact ⟨hm, hadj x (hX₁ hx) _ (hY₁ hm)⟩
  obtain ⟨M, hM, hMc, _⟩ := isMatchOn_of_bipartite_injOn (hdisj.mono hX₁ hY₁) Subset.rfl hinj hf
  rw [hX₁c] at hMc; exact ⟨X₁, Y₁, hX₁, hY₁, hX₁c, hY₁c, hdisj.mono hX₁ hY₁, M, hM, hMc⟩

private lemma exists_isMatchOn_biUnion_of_isClique [DecidableEq V] {H : SimpleGraph V}
    {ι : Type*} (I : Finset ι) (S : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint S) (hcq : ∀ i ∈ I, H.IsClique (S i : Set V)) :
    ∃ M : V → Option V, H.IsMatchOn (I.biUnion S) M ∧
      matchedOn (I.biUnion S) M = ∑ i ∈ I, 2 * ((S i).card / 2) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨fun _ ↦ none, H.isMatchOn_none _, by simp⟩
  | @insert i₀ I' hi₀ ih =>
    obtain ⟨M', hM', hMc'⟩ := ih (hdisj.subset (coe_subset.mpr (subset_insert i₀ I')))
      fun i hi ↦ hcq i (mem_insert_of_mem hi)
    obtain ⟨M₀, hM₀, hMc₀⟩ := isMatchOn_pair_clique (hcq i₀ (mem_insert_self i₀ I'))
    obtain ⟨M, hM, hMc⟩ := isMatchOn_union_disjoint (Finset.disjoint_left.mpr fun x hx hbi ↦
      let ⟨j, hj, hxj⟩ := mem_biUnion.mp hbi; Finset.disjoint_left.mp (hdisj
        (mem_insert_self i₀ I') (mem_insert_of_mem hj) fun h ↦ hi₀ (h ▸ hj)) hx hxj) hM₀ hM'
    rw [biUnion_insert, sum_insert hi₀]; exact ⟨M, hM, by rw [hMc, hMc₀, hMc']⟩

end MatchingHelpers

/-! ### 1. Bipartite Clique–Independent-Set Fan Lemma -/

section BipartiteCliqueIndepFan

/-- Integer evaluation of `Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2)` for `1 ≤ k`. -/
theorem nat_ceil_three_fourths_sub_three_halves {k : ℕ} (hk : 1 ≤ k) :
    Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2) = (3 * k - 3) / 4 := by
  have hq3 : ((3 * k - 3 : ℕ) : ℚ) = 3 * (k : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdiv : 3 * k - 3 ≤ 4 * ((3 * k - 3) / 4) + 3 := by omega
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hle : ((3 * k - 3 : ℕ) : ℚ) ≤ 4 * (((3 * k - 3) / 4 : ℕ) : ℚ) + 3 := by exact_mod_cast hdiv
    linarith
  · by_cases hm : (3 * k - 3) / 4 = 0
    · simp [hm]
    · have hlt : 4 * (((3 * k - 3) / 4 - 1 : ℕ) : ℚ) < 3 * (k : ℚ) - 6 := by
        have hq6 : ((3 * k - 6 : ℕ) : ℚ) = 3 * (k : ℚ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← hq6]; exact_mod_cast (show 4 * ((3 * k - 3) / 4 - 1) < 3 * k - 6 by omega)
      have hceil : (3 * k - 3) / 4 - 1 < Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2) :=
        Nat.lt_ceil.mpr (by linarith)
      omega

private lemma bipartite_clique_indep_fan_ordered {W : Type*}
    (H : SimpleGraph W) {k d : ℕ} (hk3 : 3 ≤ k) {A B : Finset W}
    (hdisj : Disjoint A B) (hA : A.card = k) (hB : B.card = k)
    (hAcq : H.IsClique (A : Set W)) (hBind : H.IsIndepSet (B : Set W))
    {z : W} (hzA : z ∈ A) (hzd : (H.neighborsIn B {z}).card = d)
    (hAmax : ∀ v ∈ A, (H.neighborsIn B {v}).card ≤ d)
    (hBmax : ∀ w ∈ B, (Hᶜ.neighborsIn A {w}).card ≤ d) :
    friendshipGraph ((3 * k - 3) / 4) ⊑ H ∨ friendshipGraph ((3 * k - 3) / 4) ⊑ Hᶜ := by
  classical
  let l := (3 * k - 3) / 4; have h2d : k ≤ 2 * d := by
    have hsum_adj : ∑ v ∈ A, (H.neighborsIn B {v}).card +
        ∑ w ∈ B, (Hᶜ.neighborsIn A {w}).card = A.card * B.card := by
      rw [show (∑ v ∈ A, (H.neighborsIn B {v}).card) = ∑ v ∈ A, ∑ w ∈ B, if H.Adj v w then 1 else 0
          from sum_congr rfl fun v _ ↦ by rw [show H.neighborsIn B {v} = B.filter (H.Adj v ·) from
            by ext w; simp [mem_neighborsIn], card_filter],
        show (∑ w ∈ B, (Hᶜ.neighborsIn A {w}).card) = ∑ w ∈ B, ∑ v ∈ A, if Hᶜ.Adj v w then 1 else 0
          from sum_congr rfl fun w _ ↦ by
            rw [show Hᶜ.neighborsIn A {w} = A.filter fun v ↦ Hᶜ.Adj v w from by
              ext v; simp only [mem_neighborsIn, mem_singleton, exists_eq_left, mem_filter]
              exact and_congr_right fun _ ↦ Hᶜ.adj_comm w v, card_filter],
        sum_comm (s := B) (t := A), ← sum_add_distrib, show (∑ v ∈ A,
          (∑ w ∈ B, (if H.Adj v w then 1 else 0) + ∑ w ∈ B, if Hᶜ.Adj v w then 1 else 0)) =
            ∑ v ∈ A, ∑ w ∈ B, 1 from sum_congr rfl fun v hv ↦ by
          rw [← sum_add_distrib]; exact sum_congr rfl fun w hw ↦ by
            have hne : v ≠ w := fun h ↦ Finset.disjoint_left.mp hdisj hv (h ▸ hw)
            by_cases hadj : H.Adj v w
            · simp [hadj, show ¬ Hᶜ.Adj v w from fun hc ↦ ((compl_adj _ _ _).mp hc).2 hadj]
            · simp [hadj, (compl_adj _ _ _).mpr ⟨hne, hadj⟩]]; simp
    have hle1 := (sum_le_sum fun v hv ↦ hAmax v hv).trans (by simp : ∑ _ ∈ A, d ≤ A.card * d)
    have hle2 := (sum_le_sum fun w hw ↦ hBmax w hw).trans (by simp : ∑ _ ∈ B, d ≤ B.card * d)
    rw [hA] at hle1; rw [hB] at hle2; rw [hA, hB] at hsum_adj
    have hmul2 : k * (2 * d) = 2 * (k * d) := by ring
    exact Nat.le_of_mul_le_mul_left (by omega : k * k ≤ k * (2 * d)) (by omega)
  let m_min := 2 * l + 1 - k; have hm_min_add : k ≤ 2 * l + 1 := by omega
  have hm_min_lt : m_min < d := by omega
  let X := H.neighborsIn B {z}; let Y := A.erase z
  have hXsub : X ⊆ B := neighborsIn_subset H B {z}; have hYsub : Y ⊆ A := erase_subset z A
  have hdisjXY : Disjoint X Y := hdisj.symm.mono hXsub hYsub
  have hXcard : X.card = d := hzd; have hYcard : Y.card = k - 1 := by rw [card_erase_of_mem hzA, hA]
  by_cases hMatch : ∃ M : W → Option W, H.IsMatchOn (X ∪ Y) M ∧
      (∀ u v, M u = some v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      2 * X.card ≤ matchedOn (X ∪ Y) M + 2 * (d - m_min)
  · obtain ⟨M₁, hM₁, hcross₁, hMc₁⟩ := hMatch
    obtain ⟨S, hSsub, M, ym, hym, hMeq, hM, hMc⟩ :=
      exists_isMatchOn_bipartite_plus_clique hdisjXY (hAcq.subset hYsub) hM₁ hcross₁
    exact Or.inl (friendshipGraph_isContained_of_isMatchOn_neighbors (v := z) (fun u hu ↦
      (mem_union.mp (hSsub hu)).elim mem_neighborsIn_singleton_adj
        fun huY ↦ hAcq hzA (hYsub huY) (ne_of_mem_erase huY).symm) hM (by omega))
  · rw [hall_isMatchOn_deficiency_iff hdisjXY (d - m_min)] at hMatch; push Not at hMatch
    obtain ⟨U, hUX, hUviol⟩ := hMatch; obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < U.card)
    have hNU_card : (H.neighborsIn A U).card = (H.neighborsIn Y U).card + 1 := by
      rw [show H.neighborsIn A U = insert z (H.neighborsIn Y U) from by
        ext a; simp only [mem_neighborsIn, mem_insert, Y, mem_erase]
        exact ⟨fun ⟨ha, x, hx, hxa⟩ ↦ if h : a = z then Or.inl h else Or.inr ⟨⟨h, ha⟩, x, hx, hxa⟩,
          by rintro (rfl | ⟨⟨_, ha⟩, x, hx, hxa⟩); exacts
            [⟨hzA, u, huU, (mem_neighborsIn_singleton_adj (hUX huU)).symm⟩, ⟨ha, x, hx, hxa⟩]⟩,
        card_insert_of_notMem fun h ↦ (mem_erase.mp (mem_neighborsIn.mp h).1).1 rfl]
    have huB : u ∈ B := hXsub (hUX huU)
    have hA_split : (H.neighborsIn A {u}).card + (Hᶜ.neighborsIn A {u}).card = A.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun a ha1 ha2 ↦
        ((compl_adj _ _ _).mp (mem_neighborsIn_singleton_adj ha2)).2
          (mem_neighborsIn_singleton_adj ha1))]
      congr 1; ext a; simp only [mem_union, mem_neighborsIn, mem_singleton, exists_eq_left]
      exact ⟨fun h ↦ h.elim And.left And.left, fun haA ↦ by
        by_cases hadj : H.Adj u a; exacts [Or.inl ⟨haA, hadj⟩, Or.inr ⟨haA,
          (compl_adj _ _ _).mpr ⟨fun h ↦ Finset.disjoint_right.mp hdisj huB (h ▸ haA), hadj⟩⟩]⟩
    have hNu_le := card_le_card (neighborsIn_mono_right (G := H) (Y := A)
      (singleton_subset_iff.mpr huU))
    have hNu_c := hBmax u huB; have hU_d : U.card ≤ d := hXcard ▸ card_le_card hUX
    have hNU_le : (H.neighborsIn A U).card ≤ m_min := by omega
    let A₀ := A \ H.neighborsIn A U; let U' := U.erase u; let s := min A₀.card U'.card
    have hA₀ : k - m_min ≤ A₀.card := by
      rw [card_sdiff_of_subset (neighborsIn_subset H A U), hA]; omega
    have hU' : k - m_min - 1 ≤ U'.card := by rw [card_erase_of_mem huU]; omega
    have hs_ge : k - m_min - 1 ≤ s := le_min (by omega) hU'
    have hU'_Bu : U' ⊆ B.erase u := fun x hx ↦
      mem_erase.mpr ⟨(mem_erase.mp hx).1, hXsub (hUX (erase_subset u U hx))⟩
    have hadj_A₀U : ∀ a ∈ A₀, ∀ b ∈ U, Hᶜ.Adj a b := fun a ha b hb ↦ (compl_adj _ _ _).mpr
      ⟨fun h ↦ Finset.disjoint_left.mp hdisj (sdiff_subset ha) (h ▸ hXsub (hUX hb)),
        fun hadj ↦ (mem_sdiff.mp ha).2 (mem_neighborsIn.mpr ⟨sdiff_subset ha, b, hb, hadj.symm⟩)⟩
    obtain ⟨A₁, U₁, hA₁, hU₁, _, hU₁c, _, M₁, hM₁, hMc₁⟩ := exists_complete_bipartite_isMatchOn
      (hdisj.mono sdiff_subset (fun x hx ↦ hXsub (hUX (erase_subset u U hx))))
      (min_le_left _ _) (min_le_right _ _) (fun a ha b hb ↦ hadj_A₀U a ha b (erase_subset u U hb))
    have hU₁_Bu : U₁ ⊆ B.erase u := hU₁.trans hU'_Bu; let B_rem := B.erase u \ U₁
    have hB_rem : B_rem.card = k - 1 - s := by
      rw [card_sdiff_of_subset hU₁_Bu, card_erase_of_mem huB, hB, hU₁c]
    obtain ⟨M₂, hM₂, hMc₂⟩ := isMatchOn_pair_clique
      ((H.isClique_compl.mpr hBind).subset (fun x hx ↦ erase_subset u B (sdiff_subset hx)))
    change Hᶜ.IsMatchOn B_rem M₂ at hM₂; change matchedOn B_rem M₂ = 2 * (B_rem.card / 2) at hMc₂
    obtain ⟨M, hM, hMc⟩ := isMatchOn_union_disjoint (S₂ := B_rem) (disjoint_union_left.mpr
      ⟨hdisj.mono (hA₁.trans sdiff_subset) (fun x hx ↦ erase_subset u B (sdiff_subset hx)),
        disjoint_sdiff_self_right⟩) hM₁ hM₂
    have hs_le : s ≤ k - 1 :=
      (min_le_right _ _).trans ((card_le_card hU'_Bu).trans (by rw [card_erase_of_mem huB, hB]))
    change matchedOn (A₁ ∪ U₁) M₁ = 2 * s at hMc₁
    have hBu : ∀ x ∈ B.erase u, Hᶜ.Adj u x := fun x hx ↦ (compl_adj _ _ _).mpr
      ⟨(ne_of_mem_erase hx).symm, fun hadj ↦ hBind huB (erase_subset u B hx)
        (ne_of_mem_erase hx).symm hadj⟩
    exact Or.inr (friendshipGraph_isContained_of_isMatchOn_neighbors (v := u) (fun x hx ↦
      (mem_union.mp hx).elim (fun hx1 ↦ (mem_union.mp hx1).elim
        (fun hxA ↦ (hadj_A₀U x (hA₁ hxA) u huU).symm) (fun hxU ↦ hBu x (hU₁_Bu hxU)))
        (fun hx2 ↦ hBu x (sdiff_subset hx2))) hM (by rw [hMc, hMc₁, hMc₂, hB_rem]; omega))

private lemma bipartite_clique_indep_fan_core {W : Type*} (H : SimpleGraph W) {k : ℕ}
    (hk : 1 ≤ k) {A B : Finset W} (hdisj : Disjoint A B) (hA : A.card = k) (hB : B.card = k)
    (hAcq : H.IsClique (A : Set W)) (hBind : H.IsIndepSet (B : Set W)) :
    friendshipGraph ((3 * k - 3) / 4) ⊑ H ∨ friendshipGraph ((3 * k - 3) / 4) ⊑ Hᶜ := by
  classical
  by_cases hk3 : k ≤ 2
  · rw [show (3 * k - 3) / 4 = 0 by omega]
    exact Or.inl (friendshipGraph_isContained_of_isClique hAcq (by omega))
  · obtain ⟨z, hzA, hzmax⟩ := exists_max_image A (fun v ↦ (H.neighborsIn B {v}).card)
      (card_pos.mp (by omega))
    obtain ⟨w, hwB, hwmax⟩ := exists_max_image B (fun u ↦ (Hᶜ.neighborsIn A {u}).card)
      (card_pos.mp (by omega))
    by_cases hcmp : (Hᶜ.neighborsIn A {w}).card ≤ (H.neighborsIn B {z}).card
    · exact bipartite_clique_indep_fan_ordered H (by omega) hdisj hA hB hAcq hBind hzA rfl hzmax
        fun u hu ↦ (hwmax u hu).trans hcmp
    · have hres := bipartite_clique_indep_fan_ordered Hᶜ (by omega) hdisj.symm hB hA
        (H.isClique_compl.mpr hBind) (Hᶜ.isClique_compl.mp (by simpa using hAcq)) hwB rfl hwmax
        fun v hv ↦ by rw [compl_compl]; exact (hzmax v hv).trans (by omega)
      rw [compl_compl] at hres; exact hres.symm

/-- Bipartite clique–independent-set fan lemma: if `A` is a `k`-clique and `B` is a disjoint
`k`-independent set (`1 ≤ k`) in a simple graph `H`, then `H` or `Hᶜ` contains
`friendshipGraph (Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2))`. -/
theorem bipartite_clique_indep_fan {W : Type*} (H : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k)
    {A B : Finset W} (hdisj : Disjoint A B) (hA : A.card = k) (hB : B.card = k)
    (hAcq : H.IsClique (A : Set W)) (hBind : H.IsIndepSet (B : Set W)) :
    friendshipGraph (Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2)) ⊑ H ∨
      friendshipGraph (Nat.ceil ((3 : ℚ) / 4 * k - 3 / 2)) ⊑ Hᶜ := by
  rw [nat_ceil_three_fourths_sub_three_halves hk]
  exact bipartite_clique_indep_fan_core H hk hdisj hA hB hAcq hBind

/-- Subset form of `Papers.arxiv_2109_07935.bipartite_clique_indep_fan` for disjoint cliques `A` in
`G` and `B` in `Gᶜ` of size at least `k`. -/
theorem bipartite_clique_indep_fan_of_subsets {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    {k : ℕ} (hk : 1 ≤ k) (hdisj : Disjoint A B) (hA : k ≤ A.card) (hB : k ≤ B.card)
    (hAcq : G.IsClique (A : Set V)) (hBcq : Gᶜ.IsClique (B : Set V)) :
    friendshipGraph ((3 * k - 3) / 4) ⊑ G ∨ friendshipGraph ((3 * k - 3) / 4) ⊑ Gᶜ := by
  obtain ⟨A', hA'sub, hA'c⟩ := exists_subset_card_eq hA
  obtain ⟨B', hB'sub, hB'c⟩ := exists_subset_card_eq hB
  exact bipartite_clique_indep_fan_core G hk (hdisj.mono hA'sub hB'sub) hA'c hB'c
    (hAcq.subset hA'sub) ((G.isClique_compl.mp hBcq).mono hB'sub)

end BipartiteCliqueIndepFan

/-! ### 2. Witness Sets $S(v, A)$ and $C(v, A)$ -/

section WitnessSets

variable {V : Type*}

/-- Existence of a witness independent set `S ⊆ G.neighborsIn Finset.univ {v} \ A` satisfying
`(G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n`. -/
theorem exists_fanWitnessS [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    ∃ S : Finset V, S ⊆ G.neighborsIn Finset.univ {v} \ A ∧ G.IsIndepSet (S : Set V) ∧
      (G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n := by
  let N := G.neighborsIn Finset.univ {v}; let R := N \ A; let Y := A.erase v
  change 2 * n < N.card at hdeg; have hYsubN : Y ⊆ N := fun u hu ↦ mem_neighborsIn.mpr
    ⟨mem_univ u, v, mem_singleton_self v, hAcq hvA (erase_subset v A hu) (ne_of_mem_erase hu).symm⟩
  have hv_notN : v ∉ N := fun hv ↦ G.ne_of_adj (mem_neighborsIn_singleton_adj hv) rfl
  have hR_card : R.card + (A.card - 1) = N.card := by
    rw [show R = N \ Y from by ext u; simp only [R, mem_sdiff, Y, mem_erase]; exact ⟨fun ⟨hN, hA⟩ ↦
        ⟨hN, fun h ↦ hA h.2⟩, fun ⟨hN, hY⟩ ↦ ⟨hN, fun hA ↦ hY ⟨fun h ↦ hv_notN (h ▸ hN), hA⟩⟩⟩,
      ← card_erase_of_mem hvA]; exact card_sdiff_add_card_eq_card hYsubN
  obtain ⟨M, m, hMr, hMrc, hI_ind, hR_split⟩ := isMatchOn_max_unmatched_split G R
  let I := R.filter fun x ↦ !(M x).isSome; let Rm := R.filter fun x ↦ (M x).isSome
  change G.IsMatchOn Rm M at hMr; change matchedOn Rm M = 2 * m at hMrc
  change G.IsIndepSet (I : Set V) at hI_ind; change 2 * m + I.card = R.card at hR_split
  have hdisj_IY : Disjoint I Y :=
    disjoint_sdiff_self_left.mono (filter_subset _ R) (erase_subset _ A)
  have hno_match : ¬ ∃ M' : V → Option V, G.IsMatchOn (I ∪ Y) M' ∧
      (∀ u v, M' u = some v → (u ∈ I ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ I)) ∧
      2 * I.card ≤ matchedOn (I ∪ Y) M' + 2 * (N.card - 2 * n) := by
    rintro ⟨M', hM', hcross', hMc'⟩
    obtain ⟨S, hSsub, M'', ym, hym, hMeq, hM'', hMc''⟩ :=
      exists_isMatchOn_bipartite_plus_clique hdisj_IY (hAcq.subset (erase_subset v A)) hM' hcross'
    obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint (Disjoint.mono_right hSsub
      (disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; simp [h1] at h2,
        disjoint_sdiff_self_left.mono (filter_subset _ R) (erase_subset v A)⟩)) hMr hM''
    have hYcard : Y.card = A.card - 1 := card_erase_of_mem hvA
    have hlt_2n : matchedOn (Rm ∪ S) Mall < 2 * n := by
      by_contra! hge; exact hNo (friendshipGraph_isContained_of_isMatchOn_neighbors (v := v)
        (fun u hu ↦ mem_neighborsIn_singleton_adj ((mem_union.mp hu).elim
          (fun h ↦ (mem_sdiff.mp (filter_subset _ R h)).1) fun h ↦ (mem_union.mp (hSsub h)).elim
            (fun hi ↦ (mem_sdiff.mp (filter_subset _ R hi)).1) (fun hy ↦ hYsubN hy))) hMall hge)
    have hAne : 1 ≤ A.card := card_pos.mpr ⟨v, hvA⟩; rw [hMcall, hMrc, hMc''] at hlt_2n; omega
  rw [hall_isMatchOn_deficiency_iff hdisj_IY (N.card - 2 * n)] at hno_match; push Not at hno_match
  obtain ⟨S, hSI, hSviol⟩ := hno_match; have hSR : S ⊆ R := hSI.trans (filter_subset _ R)
  obtain ⟨s, hsS⟩ := card_pos.mp (by omega : 0 < S.card)
  have hNA_card : (G.neighborsIn A S).card = (G.neighborsIn Y S).card + 1 := by
    rw [show G.neighborsIn A S = insert v (G.neighborsIn Y S) from by
      ext a; simp only [mem_neighborsIn, mem_insert, Y, mem_erase]
      exact ⟨fun ⟨ha, x, hx, hxa⟩ ↦ if h : a = v then Or.inl h else Or.inr ⟨⟨h, ha⟩, x, hx, hxa⟩,
        by rintro (rfl | ⟨⟨_, ha⟩, x, hx, hxa⟩); exacts
          [⟨hvA, s, hsS, (mem_neighborsIn_singleton_adj (mem_sdiff.mp (hSR hsS)).1).symm⟩,
            ⟨ha, x, hx, hxa⟩]⟩,
      card_insert_of_notMem fun h ↦ (mem_erase.mp (mem_neighborsIn.mp h).1).1 rfl]
  refine ⟨S, hSR, hI_ind.mono (coe_subset.mpr hSI), ?_⟩
  change (G.neighborsIn A S).card + N.card ≤ S.card + 2 * n; omega

/-- Canonical witness independent set `S(v, A)` inside `G.neighborsIn Finset.univ {v} \ A`. -/
noncomputable def fanWitnessS [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V)
    (v : V) : Finset V := by
  classical
  exact if h : ∃ S : Finset V, S ⊆ G.neighborsIn Finset.univ {v} ∧ Disjoint S A ∧
      G.IsIndepSet (S : Set V) ∧
      (G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n
    then h.choose else ∅

/-- Definitional unfolding of `Papers.arxiv_2109_07935.fanWitnessS`. -/
theorem fanWitnessS_def [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V)
    [Decidable (∃ S : Finset V, S ⊆ G.neighborsIn Finset.univ {v} ∧ Disjoint S A ∧
      G.IsIndepSet (S : Set V) ∧
      (G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n)] :
    fanWitnessS G n A v =
      if h : ∃ S : Finset V, S ⊆ G.neighborsIn Finset.univ {v} ∧ Disjoint S A ∧
          G.IsIndepSet (S : Set V) ∧
          (G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n
        then h.choose else ∅ := by
  classical
  dsimp only [fanWitnessS]; split_ifs <;> rfl

/-- Neighborhood overlap `C(v, A) = G.neighborsIn A (fanWitnessS G n A v)` inside `A`. -/
noncomputable def fanWitnessC [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V)
    (v : V) : Finset V := G.neighborsIn A (fanWitnessS G n A v)

/-- Definitional unfolding of `Papers.arxiv_2109_07935.fanWitnessC`. -/
theorem fanWitnessC_def [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V) :
    fanWitnessC G n A v = G.neighborsIn A (fanWitnessS G n A v) := rfl

/-- `fanWitnessS G n A v` is always contained in `G.neighborsIn Finset.univ {v}`. -/
theorem fanWitnessS_subset [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V) :
    fanWitnessS G n A v ⊆ G.neighborsIn Finset.univ {v} := by
  classical
  rw [fanWitnessS_def]; split_ifs with h; exacts [h.choose_spec.1, empty_subset _]

/-- `fanWitnessS G n A v` is always disjoint from `A`. -/
theorem disjoint_fanWitnessS [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V) :
    Disjoint (fanWitnessS G n A v) A := by
  classical
  rw [fanWitnessS_def]; split_ifs with h; exacts [h.choose_spec.2.1, disjoint_empty_left A]

/-- `fanWitnessS G n A v` is always contained in `G.neighborsIn Finset.univ {v} \ A`. -/
theorem fanWitnessS_subset_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ)
    (A : Finset V) (v : V) :
    fanWitnessS G n A v ⊆ G.neighborsIn Finset.univ {v} \ A :=
  subset_sdiff.mpr ⟨fanWitnessS_subset G n A v, disjoint_fanWitnessS G n A v⟩

/-- `fanWitnessS G n A v` is always an independent set in `G`. -/
theorem fanWitnessS_isIndepSet [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V) :
    G.IsIndepSet (fanWitnessS G n A v : Set V) := by
  classical
  rw [fanWitnessS_def]; split_ifs with h; exacts [h.choose_spec.2.2.1, by simp]

/-- `fanWitnessC G n A v` is always contained in `A`. -/
theorem fanWitnessC_subset [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (v : V) :
    fanWitnessC G n A v ⊆ A := neighborsIn_subset G A (fanWitnessS G n A v)

private lemma exists_fanWitnessS_clean [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    ∃ S : Finset V, S ⊆ G.neighborsIn Finset.univ {v} ∧ Disjoint S A ∧
      G.IsIndepSet (S : Set V) ∧
      (G.neighborsIn A S).card + (G.neighborsIn Finset.univ {v}).card ≤ S.card + 2 * n := by
  classical
  obtain ⟨S, hSsub, hSind, hScard⟩ := exists_fanWitnessS hNo hAcq hvA hdeg
  obtain ⟨hS1, hS2⟩ := subset_sdiff.mp hSsub; exact ⟨S, hS1, hS2, hSind, hScard⟩

/-- Lower bound relating `|(fanWitnessS G n A v)|` and `|(fanWitnessC G n A v)|`. -/
theorem fanWitnessS_card_ge [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    (fanWitnessC G n A v).card + (G.neighborsIn Finset.univ {v}).card ≤
      (fanWitnessS G n A v).card + 2 * n := by
  classical
  have hex := exists_fanWitnessS_clean hNo hAcq hvA hdeg
  rw [fanWitnessC_def, fanWitnessS_def]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2.2.2

/-- `fanWitnessS G n A v` is nonempty under the degree and `F_n`-freeness hypotheses. -/
theorem fanWitnessS_nonempty [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    (fanWitnessS G n A v).Nonempty :=
  card_pos.mp (by have := fanWitnessS_card_ge hNo hAcq hvA hdeg; omega)

/-- Every vertex `v ∈ A` belongs to its own witness neighborhood `fanWitnessC G n A v`. -/
theorem mem_fanWitnessC_self [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    v ∈ fanWitnessC G n A v := by
  obtain ⟨x, hx⟩ := fanWitnessS_nonempty hNo hAcq hvA hdeg; exact mem_neighborsIn.mpr
    ⟨hvA, x, hx, (mem_neighborsIn_singleton_adj (fanWitnessS_subset G n A v hx)).symm⟩

/-- Cardinality upper bound on `C(v, A)`: `(fanWitnessC G n A v).card ≤ 2 * n + 1 - A.card`. -/
theorem fanWitnessC_card_le [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hNo : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    {v : V} (hvA : v ∈ A) (hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    (fanWitnessC G n A v).card ≤ 2 * n + 1 - A.card := by
  classical
  have hge := fanWitnessS_card_ge hNo hAcq hvA hdeg
  have hcard_le : (fanWitnessS G n A v).card + (A.erase v).card ≤
      (G.neighborsIn Finset.univ {v}).card := by
    rw [← card_union_of_disjoint ((disjoint_fanWitnessS G n A v).mono_right (erase_subset v A))]
    exact card_le_card (union_subset (fanWitnessS_subset G n A v) fun u hu ↦ mem_neighborsIn.mpr
      ⟨mem_univ u, v, mem_singleton_self v,
        hAcq hvA (erase_subset v A hu) (ne_of_mem_erase hu).symm⟩)
  rw [card_erase_of_mem hvA] at hcard_le; have hAne := card_pos.mpr ⟨v, hvA⟩; omega

end WitnessSets

/-! ### 3. Coverability and Covering Properties -/

section Coverability

variable {V : Type*}

/-- A sequence `vs : Fin t → V` of vertices of `A` is a greedy covering sequence if the
witness sets `fanWitnessC G n A (vs i)` cover `A`, each `vs i` avoids earlier `fanWitnessC` sets,
and each `vs i` maximizes the newly covered subset of `A` among remaining uncovered vertices. -/
def IsGreedyCoveringSeq [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (t : ℕ)
    (vs : Fin t → V) : Prop :=
  (∀ i : Fin t, vs i ∈ A) ∧ (∀ a ∈ A, ∃ i : Fin t, a ∈ fanWitnessC G n A (vs i)) ∧
  (∀ i j : Fin t, j < i → vs i ∉ fanWitnessC G n A (vs j)) ∧
  (∀ i : Fin t, ∀ z ∈ A, (∀ j : Fin t, j < i → z ∉ fanWitnessC G n A (vs j)) →
    Nat.card {a : V // a ∈ fanWitnessC G n A z ∧
      ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)} ≤
    Nat.card {a : V // a ∈ fanWitnessC G n A (vs i) ∧
      ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)})

/-- Definitional unfolding of `Papers.arxiv_2109_07935.IsGreedyCoveringSeq`. -/
theorem isGreedyCoveringSeq_def [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V)
    (t : ℕ) (vs : Fin t → V) :
    IsGreedyCoveringSeq G n A t vs =
      ((∀ i : Fin t, vs i ∈ A) ∧ (∀ a ∈ A, ∃ i : Fin t, a ∈ fanWitnessC G n A (vs i)) ∧
       (∀ i j : Fin t, j < i → vs i ∉ fanWitnessC G n A (vs j)) ∧
       (∀ i : Fin t, ∀ z ∈ A, (∀ j : Fin t, j < i → z ∉ fanWitnessC G n A (vs j)) →
         Nat.card {a : V // a ∈ fanWitnessC G n A z ∧
           ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)} ≤
         Nat.card {a : V // a ∈ fanWitnessC G n A (vs i) ∧
           ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)})) := rfl

/-- Logical characterization of `Papers.arxiv_2109_07935.IsGreedyCoveringSeq`. -/
@[simp, grind =]
theorem isGreedyCoveringSeq_iff [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V)
    (t : ℕ) (vs : Fin t → V) :
    IsGreedyCoveringSeq G n A t vs ↔
      (∀ i : Fin t, vs i ∈ A) ∧ (∀ a ∈ A, ∃ i : Fin t, a ∈ fanWitnessC G n A (vs i)) ∧
      (∀ i j : Fin t, j < i → vs i ∉ fanWitnessC G n A (vs j)) ∧
      (∀ i : Fin t, ∀ z ∈ A, (∀ j : Fin t, j < i → z ∉ fanWitnessC G n A (vs j)) →
        Nat.card {a : V // a ∈ fanWitnessC G n A z ∧
          ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)} ≤
        Nat.card {a : V // a ∈ fanWitnessC G n A (vs i) ∧
          ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)}) := Iff.rfl

private lemma card_sdiff_biUnion_eq_natCard [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V} {t : ℕ} {vs : Fin t → V} (i : Fin t) (x : V) :
    (fanWitnessC G n A x \
      (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))).card =
      Nat.card {a : V // a ∈ fanWitnessC G n A x ∧
        ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)} := by
  let e : ↥(fanWitnessC G n A x \
      (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))) ≃
      {a : V // a ∈ fanWitnessC G n A x ∧ ∀ j : Fin t, j < i → a ∉ fanWitnessC G n A (vs j)} :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, (mem_sdiff.mp ha).1, fun j hj hm ↦
        (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hm⟩)⟩,
      fun ⟨a, ha, hn⟩ ↦ ⟨a, mem_sdiff.mpr ⟨ha, fun hm ↦
        let ⟨j, hj, haj⟩ := mem_biUnion.mp hm; hn j (mem_filter.mp hj).2 haj⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- `Finset`-union characterization of `Papers.arxiv_2109_07935.IsGreedyCoveringSeq`. -/
theorem isGreedyCoveringSeq_iff_finset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (A : Finset V) (t : ℕ) (vs : Fin t → V) :
    IsGreedyCoveringSeq G n A t vs ↔
      (∀ i : Fin t, vs i ∈ A) ∧
      (Finset.univ.biUnion (fun i : Fin t ↦ fanWitnessC G n A (vs i)) = A) ∧
      (∀ i : Fin t,
        vs i ∉ (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))) ∧
      (∀ i : Fin t, ∀ z ∈ A,
        z ∉ (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j)) →
        (fanWitnessC G n A z \
          (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))).card ≤
        (fanWitnessC G n A (vs i) \
          (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))).card) := by
  rw [isGreedyCoveringSeq_iff]; refine and_congr_right fun _ ↦ and_congr
    ⟨fun h ↦ Subset.antisymm (biUnion_subset.mpr fun i _ ↦ fanWitnessC_subset G n A (vs i))
        fun a ha ↦ let ⟨i, hi⟩ := h a ha; mem_biUnion.mpr ⟨i, mem_univ i, hi⟩,
      fun h a ha ↦ by rw [← h] at ha; obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha; exact ⟨i, hi⟩⟩
    (and_congr
      ⟨fun h i hm ↦ let ⟨j, hj, hv⟩ := mem_biUnion.mp hm; h i j (mem_filter.mp hj).2 hv,
        fun h i j hj hm ↦ h i (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hm⟩)⟩
      ⟨fun h i z hz hnot ↦ by
        rw [card_sdiff_biUnion_eq_natCard, card_sdiff_biUnion_eq_natCard]
        exact h i z hz fun j hj hm ↦
          hnot (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, hm⟩),
      fun h i z hz hnot ↦ by
        rw [← card_sdiff_biUnion_eq_natCard, ← card_sdiff_biUnion_eq_natCard]
        exact h i z hz fun hm ↦
          let ⟨j, hj, hz'⟩ := mem_biUnion.mp hm; hnot j (mem_filter.mp hj).2 hz'⟩)

/-- A clique `A` is `t`-coverable if `1 ≤ t` is the minimum length of a greedy covering sequence
for `A` in `G`. -/
def IsTCoverable [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (t : ℕ) : Prop :=
  1 ≤ t ∧ (∃ vs : Fin t → V, IsGreedyCoveringSeq G n A t vs) ∧
  ∀ s : ℕ, 1 ≤ s → (∃ vs : Fin s → V, IsGreedyCoveringSeq G n A s vs) → t ≤ s

/-- Definitional unfolding of `Papers.arxiv_2109_07935.IsTCoverable`. -/
theorem isTCoverable_def [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (t : ℕ) :
    IsTCoverable G n A t = (1 ≤ t ∧ (∃ vs : Fin t → V, IsGreedyCoveringSeq G n A t vs) ∧
      ∀ s : ℕ, 1 ≤ s → (∃ vs : Fin s → V, IsGreedyCoveringSeq G n A s vs) → t ≤ s) := rfl

/-- Logical characterization of `Papers.arxiv_2109_07935.IsTCoverable`. -/
@[simp, grind =]
theorem isTCoverable_iff [Fintype V] (G : SimpleGraph V) (n : ℕ) (A : Finset V) (t : ℕ) :
    IsTCoverable G n A t ↔ 1 ≤ t ∧ (∃ vs : Fin t → V, IsGreedyCoveringSeq G n A t vs) ∧
      ∀ s : ℕ, 1 ≤ s → (∃ vs : Fin s → V, IsGreedyCoveringSeq G n A s vs) → t ≤ s := Iff.rfl

private lemma exists_greedy_covering_seq_aux [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V}
    (hNo : ¬ friendshipGraph n ⊑ G) (hAcq : G.IsClique (A : Set V))
    (hAne : A.Nonempty) (hdeg : ∀ v ∈ A, 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    ∀ k (m : ℕ) (vs : Fin m → V), (∀ i : Fin m, vs i ∈ A) →
      (∀ i j : Fin m, j < i → vs i ∉ fanWitnessC G n A (vs j)) →
      (∀ i : Fin m, ∀ z ∈ A, z ∉ (Finset.univ.filter (· < i)).biUnion
          (fun j ↦ fanWitnessC G n A (vs j)) →
        (fanWitnessC G n A z \ (Finset.univ.filter (· < i)).biUnion
          (fun j ↦ fanWitnessC G n A (vs j))).card ≤
        (fanWitnessC G n A (vs i) \ (Finset.univ.filter (· < i)).biUnion
          (fun j ↦ fanWitnessC G n A (vs j))).card) →
      (A \ Finset.univ.biUnion (fun i : Fin m ↦ fanWitnessC G n A (vs i))).card = k →
      ∃ t : ℕ, 1 ≤ t ∧ ∃ vs' : Fin t → V, IsGreedyCoveringSeq G n A t vs' := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m vs hmem hnot hmax hRc
    let U := Finset.univ.biUnion (fun i : Fin m ↦ fanWitnessC G n A (vs i)); let R := A \ U
    change R.card = k at hRc
    by_cases hk0 : k = 0
    · have hR0 : R = ∅ := card_eq_zero.mp (hRc.trans hk0)
      have hm_pos : 1 ≤ m := by
        by_contra! hm0; obtain rfl : m = 0 := by omega
        have hU0 : U = ∅ := by simp [U]
        dsimp only [R] at hR0; rw [hU0, sdiff_empty] at hR0; exact hAne.ne_empty hR0
      exact ⟨m, hm_pos, vs, (isGreedyCoveringSeq_iff_finset G n A m vs).mpr ⟨hmem, Subset.antisymm
        (biUnion_subset.mpr fun i _ ↦ fanWitnessC_subset G n A (vs i)) fun a ha ↦ by
          by_contra haU; exact notMem_empty a (hR0 ▸ mem_sdiff.mpr ⟨ha, haU⟩),
        fun i hp ↦ let ⟨j, hj, hij⟩ := mem_biUnion.mp hp; hnot i j (mem_filter.mp hj).2 hij, hmax⟩⟩
    · obtain ⟨vm, hvmR, hvm_max⟩ := exists_max_image R
        (fun z ↦ (fanWitnessC G n A z ∩ R).card) (card_pos.mp (by omega))
      have hvmA : vm ∈ A := (mem_sdiff.mp hvmR).1; have hvmU : vm ∉ U := (mem_sdiff.mp hvmR).2
      let vs1 : Fin (m + 1) → V := Fin.snoc vs vm
      let U1 := Finset.univ.biUnion (fun i : Fin (m + 1) ↦ fanWitnessC G n A (vs1 i))
      have hlt : (A \ U1).card < k := hRc ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset_sdiff Subset.rfl fun x hx ↦ let ⟨j, _, hxj⟩ := mem_biUnion.mp hx
          mem_biUnion.mpr ⟨j.castSucc, mem_univ _, by simpa [vs1] using hxj⟩,
          fun heq ↦ (mem_sdiff.mp (heq ▸ hvmR)).2 (mem_biUnion.mpr ⟨Fin.last m, mem_univ _, by
            simpa [vs1] using mem_fanWitnessC_self hNo hAcq hvmA (hdeg vm hvmA)⟩)⟩)
      have hprev_last : (Finset.univ.filter (· < Fin.last m)).biUnion
          (fun j ↦ fanWitnessC G n A (vs1 j)) = U := by
        ext x; simp only [mem_biUnion, mem_filter, mem_univ, true_and, U]
        exact ⟨fun ⟨j, hj, hxj⟩ ↦ let j' : Fin m := ⟨j.val, hj⟩; let h : j'.castSucc = j := rfl
          ⟨j', by rw [← h] at hxj; simpa [vs1] using hxj⟩,
          fun ⟨j', hxj⟩ ↦ ⟨j'.castSucc, j'.castSucc_lt_last, by simpa [vs1] using hxj⟩⟩
      have hprev_cast (i' : Fin m) : (Finset.univ.filter (· < i'.castSucc)).biUnion
          (fun j ↦ fanWitnessC G n A (vs1 j)) =
          (Finset.univ.filter (· < i')).biUnion (fun j ↦ fanWitnessC G n A (vs j)) := by
        ext x; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hj, hxj⟩ ↦ let j' : Fin m := ⟨j.val, Nat.lt_trans hj i'.isLt⟩
          let h : j'.castSucc = j := rfl
          ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj, by rw [← h] at hxj; simpa [vs1] using hxj⟩,
          fun ⟨j', hjlt, hxj⟩ ↦ ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hjlt,
            by simpa [vs1] using hxj⟩⟩
      refine ih (A \ U1).card hlt (m + 1) vs1
        (Fin.lastCases (by simpa [vs1] using hvmA) fun j ↦ by simpa [vs1] using hmem j)
        (fun i ↦ Fin.lastCases (fun j hj ↦ by
          let j' : Fin m := ⟨j.val, hj⟩; have h : j'.castSucc = j := rfl
          rw [← h]; dsimp only [vs1]; rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact fun h' ↦ hvmU (mem_biUnion.mpr ⟨j', mem_univ _, h'⟩))
          (fun i' j hj ↦ by
            let j' : Fin m := ⟨j.val, Nat.lt_trans hj i'.isLt⟩; have h : j'.castSucc = j := rfl
            rw [← h] at hj ⊢; dsimp only [vs1]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hnot i' j' (Fin.castSucc_lt_castSucc_iff.mp hj)) i)
        (fun i ↦ Fin.lastCases (fun z hzA hz_not ↦ by
          rw [hprev_last] at hz_not ⊢
          have hEq (w : V) : fanWitnessC G n A w \ U = fanWitnessC G n A w ∩ R := by
            ext a; simp only [mem_sdiff, mem_inter, R]
            exact ⟨fun ⟨ha, hu⟩ ↦ ⟨ha, fanWitnessC_subset G n A w ha, hu⟩,
              fun ⟨ha, _, hu⟩ ↦ ⟨ha, hu⟩⟩
          rw [hEq z, hEq (vs1 (Fin.last m))]; dsimp only [vs1]; rw [Fin.snoc_last]
          exact hvm_max z (mem_sdiff.mpr ⟨hzA, hz_not⟩))
          (fun i' z hzA hz_not ↦ by
            rw [hprev_cast i'] at hz_not ⊢; simpa [vs1] using hmax i' z hzA hz_not) i) rfl

/-- Existence of `t` such that `IsTCoverable G n A t` whenever `A` is a clique of size
`n < A.card` in an `F_n`-free graph where every vertex of `A` has degree `> 2 * n`. -/
theorem exists_isTCoverable [Fintype V] {G : SimpleGraph V} {n : ℕ} {A : Finset V}
    (hNo : ¬ friendshipGraph n ⊑ G) (hAcq : G.IsClique (A : Set V)) (hgt : n < A.card)
    (hdeg : ∀ v ∈ A, 2 * n < (G.neighborsIn Finset.univ {v}).card) :
    ∃ t : ℕ, IsTCoverable G n A t := by
  classical
  have hex := exists_greedy_covering_seq_aux hNo hAcq (card_pos.mp (by omega)) hdeg A.card 0
    Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (by simp)
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun s hs hvs ↦ Nat.find_min' hex ⟨hs, hvs⟩⟩

/-- For `j₁ < j₂` in a greedy covering sequence, the newly covered count at step `j₁` is at least
that of `vs j₂` against `< j₁`. -/
theorem isGreedyCoveringSeq_antitone_step [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V} {t : ℕ} {vs : Fin t → V}
    (hvs : IsGreedyCoveringSeq G n A t vs) {j₁ j₂ : Fin t} (hj : j₁ < j₂) :
    (fanWitnessC G n A (vs j₂) \
      (Finset.univ.filter (· < j₁)).biUnion (fun i ↦ fanWitnessC G n A (vs i))).card ≤
    (fanWitnessC G n A (vs j₁) \
      (Finset.univ.filter (· < j₁)).biUnion (fun i ↦ fanWitnessC G n A (vs i))).card := by
  have hfin := (isGreedyCoveringSeq_iff_finset G n A t vs).mp hvs
  refine hfin.2.2.2 j₁ (vs j₂) (hfin.1 j₂) fun hmem ↦ ?_
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hmem
  exact ((isGreedyCoveringSeq_iff G n A t vs).mp hvs).2.2.1 j₂ i ((mem_filter.mp hi).2.trans hj) hv

/-- Distinct vertices `vs j₁`, `vs j₂` in a greedy covering sequence have disjoint witness sets
`fanWitnessS G n A (vs j₁)` and `fanWitnessS G n A (vs j₂)`. -/
theorem isGreedyCoveringSeq_disjoint_fanWitnessS [Fintype V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V} {t : ℕ} {vs : Fin t → V}
    (hvs : IsGreedyCoveringSeq G n A t vs) {j₁ j₂ : Fin t} (hj : j₁ ≠ j₂) :
    Disjoint (fanWitnessS G n A (vs j₁)) (fanWitnessS G n A (vs j₂)) := by
  have haux (a b : Fin t) (hab : a < b) :
      Disjoint (fanWitnessS G n A (vs a)) (fanWitnessS G n A (vs b)) :=
    Finset.disjoint_left.mpr fun x hxa hxb ↦ by
      have hprop := (isGreedyCoveringSeq_iff G n A t vs).mp hvs
      exact hprop.2.2.1 b a hab (mem_neighborsIn.mpr ⟨hprop.1 b, x, hxa,
        (mem_neighborsIn_singleton_adj (fanWitnessS_subset G n A (vs b) hxb)).symm⟩)
  exact (lt_or_gt_of_ne hj).elim (haux j₁ j₂) (fun h ↦ (haux j₂ j₁ h).symm)

/-- Lower bound on coverability: if `(k - 1) * (2 * n + 1) < k * A.card` and `A` is
`t`-coverable, then `k ≤ t`. -/
theorem le_of_isTCoverable_of_card_gt [Fintype V] {G : SimpleGraph V} {n : ℕ} {A : Finset V}
    {t k : ℕ} (hNo : ¬ friendshipGraph n ⊑ G) (hAcq : G.IsClique (A : Set V))
    (hdeg : ∀ v ∈ A, 2 * n < (G.neighborsIn Finset.univ {v}).card)
    (ht : IsTCoverable G n A t) (hk : (k - 1) * (2 * n + 1) < k * A.card) : k ≤ t := by
  classical
  obtain ⟨_, ⟨vs, hvs⟩, _⟩ := (isTCoverable_iff G n A t).mp ht
  have hfin := (isGreedyCoveringSeq_iff_finset G n A t vs).mp hvs
  have hcov : A.card ≤ ∑ i : Fin t, (fanWitnessC G n A (vs i)).card :=
    (by rw [hfin.2.1] : A.card = (Finset.univ.biUnion
      fun i : Fin t ↦ fanWitnessC G n A (vs i)).card).trans_le card_biUnion_le
  have hbound : ∑ i : Fin t, (fanWitnessC G n A (vs i)).card ≤ t * (2 * n + 1 - A.card) :=
    (sum_le_sum fun i _ ↦ fanWitnessC_card_le hNo hAcq (hfin.1 i) (hdeg _ (hfin.1 i))).trans
      (by simp)
  have hAle : A.card ≤ 2 * n := by
    by_contra! hgt; exact hNo (friendshipGraph_isContained_of_isClique hAcq hgt)
  have hstep : (t + 1) * A.card ≤ t * (2 * n + 1) := by
    have := Nat.sub_add_cancel (by omega : A.card ≤ 2 * n + 1); nlinarith
  by_contra! htk; have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk
  have hd := Nat.mul_le_mul_left (k - 1 - t) (by omega : A.card ≤ 2 * n + 1)
  have hadd : ((t + 1) + (k - 1 - t)) * A.card ≤ (t + (k - 1 - t)) * (2 * n + 1) := by nlinarith
  rw [show t + 1 + (k - 1 - t) = k by omega, show t + (k - 1 - t) = k - 1 by omega] at hadd; omega

/-- Prefix coverage inequality for greedy covering sequences: for any `m ≤ t`,
`m * A.card ≤ t * ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < m),
(fanWitnessC G n A (vs i)).card`. -/
theorem isGreedyCoveringSeq_prefix_sum_mul [Fintype V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V} {t : ℕ} {vs : Fin t → V}
    (hvs : IsGreedyCoveringSeq G n A t vs) {m : ℕ} (hm : m ≤ t) :
    m * A.card ≤ t * ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.val < m),
      (fanWitnessC G n A (vs i)).card := by
  classical
  let D (i : Fin t) := fanWitnessC G n A (vs i) \
    (Finset.univ.filter (· < i)).biUnion (fun j ↦ fanWitnessC G n A (vs j))
  have hD_disj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint D :=
    fun i _ j _ h ↦ let haux (a b : Fin t) (hab : a < b) : Disjoint (D a) (D b) :=
      Finset.disjoint_left.mpr fun x hxa hxb ↦ (mem_sdiff.mp hxb).2 (mem_biUnion.mpr
        ⟨a, mem_filter.mpr ⟨mem_univ a, hab⟩, (mem_sdiff.mp hxa).1⟩)
    (lt_or_gt_of_ne h).elim (haux i j) (fun h' ↦ (haux j i h').symm)
  have hD_union : Finset.univ.biUnion D = A := Subset.antisymm
    (biUnion_subset.mpr fun i _ ↦ sdiff_subset.trans (fanWitnessC_subset G n A (vs i)))
    fun a ha ↦ by
      have hS : (Finset.univ.filter fun i : Fin t ↦ a ∈ fanWitnessC G n A (vs i)).Nonempty :=
        let ⟨i, hi⟩ := ((isGreedyCoveringSeq_iff G n A t vs).mp hvs).2.1 a ha
        ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      let i₀ := (Finset.univ.filter fun i : Fin t ↦ a ∈ fanWitnessC G n A (vs i)).min' hS
      exact mem_biUnion.mpr ⟨i₀, mem_univ i₀, mem_sdiff.mpr ⟨(mem_filter.mp (min'_mem _ hS)).2,
        fun hm ↦ let ⟨j, hj, haj⟩ := mem_biUnion.mp hm
          (not_le_of_gt (mem_filter.mp hj).2) (min'_le _ j (mem_filter.mpr ⟨mem_univ j, haj⟩))⟩⟩
  have hD_anti : ∀ {i₁ i₂ : Fin t}, i₁ < i₂ → (D i₂).card ≤ (D i₁).card := fun {i₁ i₂} hij ↦
    (card_le_card fun x hx ↦ mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hm ↦ (mem_sdiff.mp hx).2
      (let ⟨j, hj, hxj⟩ := mem_biUnion.mp hm; mem_biUnion.mpr
        ⟨j, mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.trans hij⟩, hxj⟩)⟩).trans
      (isGreedyCoveringSeq_antitone_step hvs hij)
  let P := Finset.univ.filter fun i : Fin t ↦ i.val < m
  let Q := Finset.univ.filter fun i : Fin t ↦ ¬ i.val < m; have hP_card : P.card = m := by
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    exact Eq.symm (Finset.card_bij (fun i _ ↦ Fin.castLE hm i) (fun i _ ↦ mem_filter.mpr
      ⟨mem_univ _, by simp⟩) (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
      fun j hj ↦ ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩)
  have hPQ : P.card + Q.card = t := by
    have h := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun i : Fin t ↦ i.val < m); rw [card_univ, Fintype.card_fin] at h; exact h
  have hcross_sum : m * ∑ j ∈ Q, (D j).card ≤ (t - m) * ∑ i ∈ P, (D i).card := by
    rw [← hP_card, show t - P.card = Q.card by omega]
    calc P.card * ∑ j ∈ Q, (D j).card = ∑ _ ∈ P, ∑ j ∈ Q, (D j).card := by simp
      _ ≤ ∑ i ∈ P, ∑ _ ∈ Q, (D i).card := sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
          hD_anti (Fin.lt_def.mpr (by
            have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega))
      _ = Q.card * ∑ i ∈ P, (D i).card := by simp [sum_const, smul_eq_mul, ← sum_mul, mul_comm]
  have hA_split : A.card = ∑ i ∈ P, (D i).card + ∑ j ∈ Q, (D j).card := by
    rw [← hD_union, card_biUnion fun i hi j hj hne ↦ hD_disj hi hj hne]
    exact (sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun i : Fin t ↦ i.val < m) (fun i ↦ (D i).card)).symm
  calc m * A.card = m * ∑ i ∈ P, (D i).card + m * ∑ j ∈ Q, (D j).card := by rw [hA_split, mul_add]
    _ ≤ (m + (t - m)) * ∑ i ∈ P, (D i).card := by rw [add_mul]; omega
    _ = t * ∑ i ∈ P, (D i).card := by rw [Nat.add_sub_cancel' hm]
    _ ≤ t * ∑ i ∈ P, (fanWitnessC G n A (vs i)).card :=
      Nat.mul_le_mul_left t (sum_le_sum fun i _ ↦ card_le_card sdiff_subset)

private lemma fanWitnessS_subset_compl_neighbors [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {A : Finset V} {t : ℕ} {vs : Fin t → V} (hvs : IsGreedyCoveringSeq G n A t vs)
    {i j : Fin t} (hij : i < j) :
    fanWitnessS G n A (vs i) ⊆ Gᶜ.neighborsIn Finset.univ {vs j} := fun x hx ↦ by
  have hprop := (isGreedyCoveringSeq_iff G n A t vs).mp hvs
  exact mem_neighborsIn.mpr ⟨mem_univ x, vs j, mem_singleton_self _, (compl_adj _ _ _).mpr
    ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_fanWitnessS G n A (vs i)) hx (heq ▸ hprop.1 j),
      fun hadj ↦ hprop.2.2.1 j i hij (mem_neighborsIn.mpr ⟨hprop.1 j, x, hx, hadj.symm⟩)⟩⟩

/-- If `I` is a set of indices strictly preceding `i₀` in a greedy covering sequence and the sum
of `|(fanWitnessS G n A (vs i))|` over `i ∈ I` is at least `2 * n + I.card`, then `Gᶜ`
contains `friendshipGraph n`. -/
theorem friendshipGraph_compl_of_fanWitnessS_sum [Fintype V]
    {G : SimpleGraph V} {n : ℕ} {A : Finset V} {t : ℕ} {vs : Fin t → V}
    (hvs : IsGreedyCoveringSeq G n A t vs) (i₀ : Fin t)
    {I : Finset (Fin t)} (hI : I ⊆ Finset.univ.filter (· < i₀))
    (hsum : 2 * n + I.card ≤ ∑ i ∈ I, (fanWitnessS G n A (vs i)).card) :
    friendshipGraph n ⊑ Gᶜ := by
  classical
  let S : Fin t → Finset V := fun i ↦ fanWitnessS G n A (vs i)
  obtain ⟨M, hM, hMc⟩ := exists_isMatchOn_biUnion_of_isClique I S
    (fun i _ j _ hij ↦ isGreedyCoveringSeq_disjoint_fanWitnessS hvs hij)
    fun i _ ↦ G.isClique_compl.mpr (fanWitnessS_isIndepSet G n A (vs i))
  have hcard_sum : ∑ i ∈ I, (S i).card ≤ ∑ i ∈ I, (2 * ((S i).card / 2) + 1) :=
    sum_le_sum fun i _ ↦ by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← hMc] at hcard_sum
  change 2 * n + I.card ≤ ∑ i ∈ I, (S i).card at hsum
  exact friendshipGraph_isContained_of_isMatchOn_neighborsIn (biUnion_subset.mpr fun i hi ↦
    fanWitnessS_subset_compl_neighbors hvs (mem_filter.mp (hI hi)).2) hM
    (by change 2 * n ≤ matchedOn (I.biUnion S) M; omega)

end Coverability

/-! ### 4. Shared 3-Coverable $T$ and $C$ Extraction Helpers -/

section CoverableThreeExtractions

variable {V : Type*}

/-- Shared 3-coverable black-clique extraction: given a 3-covering `vs` of `A` in an
`F_n`-free complement graph `Gᶜ` with `2 * n + 2 + k ≤ (Gᶜ.neighborsIn Finset.univ {vs 2}).card`,
there exists a black clique `T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \ (S₀ ∪ S₁)` satisfying
`(Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + k < T.card`. -/
theorem exists_black_clique_T_of_coverable3 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n k : ℕ} {A : Finset V} {vs : Fin 3 → V}
    (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ) (hvs : IsGreedyCoveringSeq G n A 3 vs)
    (hNW : 2 * n + 2 + k ≤ (Gᶜ.neighborsIn Finset.univ {vs 2}).card) :
    ∃ T : Finset V,
      T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \
        (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) ∧
      G.IsClique (T : Set V) ∧
      (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card + k <
        T.card := by
  let S₀ := fanWitnessS G n A (vs 0); let S₁ := fanWitnessS G n A (vs 1)
  let NW := Gᶜ.neighborsIn Finset.univ {vs 2}; change 2 * n + 2 + k ≤ NW.card at hNW
  have hS₀₁ : S₀ ∪ S₁ ⊆ NW := union_subset
    (fanWitnessS_subset_compl_neighbors hvs (by decide : (0 : Fin 3) < 2))
    (fanWitnessS_subset_compl_neighbors hvs (by decide : (1 : Fin 3) < 2))
  have hdisjS := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide : (0 : Fin 3) ≠ 1)
  let T' := NW \ (S₀ ∪ S₁); have hNW_card : T'.card + (S₀.card + S₁.card) = NW.card := by
    rw [← card_union_of_disjoint hdisjS]; exact card_sdiff_add_card_eq_card hS₀₁
  obtain ⟨M, m, hMr, hMrc, hT₀_ind, hT'_split⟩ := isMatchOn_max_unmatched_split Gᶜ T'
  let T₀ := T'.filter fun x ↦ !(M x).isSome; let Tm' := T'.filter fun x ↦ (M x).isSome
  change Gᶜ.IsMatchOn Tm' M at hMr; change matchedOn Tm' M = 2 * m at hMrc
  change Gᶜ.IsIndepSet (T₀ : Set V) at hT₀_ind; change 2 * m + T₀.card = T'.card at hT'_split
  have hT₀_sub : T₀ ⊆ T' := filter_subset _ T'
  have hdisj_T₀S : Disjoint T₀ (S₀ ∪ S₁) := disjoint_sdiff_self_left.mono_left hT₀_sub
  by_cases hMatch : ∃ M' : V → Option V, Gᶜ.IsMatchOn (T₀ ∪ (S₀ ∪ S₁)) M' ∧
      (∀ u v, M' u = some v → (u ∈ T₀ ∧ v ∈ S₀ ∪ S₁) ∨ (u ∈ S₀ ∪ S₁ ∧ v ∈ T₀)) ∧
      2 * T₀.card ≤ matchedOn (T₀ ∪ (S₀ ∪ S₁)) M' + 2 * k
  · obtain ⟨M', hM', hcross', hMc'⟩ := hMatch
    obtain ⟨S, hSsub, M'', r₁, r₂, hr₁, hr₂, hMeq, hM'', hMc''⟩ :=
      exists_isMatchOn_bipartite_plus_two_cliques
        (disjoint_sdiff_self_left.mono hT₀_sub subset_union_left)
        (disjoint_sdiff_self_left.mono hT₀_sub subset_union_right) hdisjS
        (G.isClique_compl.mpr (fanWitnessS_isIndepSet G n A (vs 0)))
        (G.isClique_compl.mpr (fanWitnessS_isIndepSet G n A (vs 1))) hM' hcross'
    obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint (Disjoint.mono_right hSsub
      (disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; simp [h1] at h2,
        disjoint_sdiff_self_left.mono_left (filter_subset _ T')⟩)) hMr hM''
    exact False.elim (hNoGc (friendshipGraph_isContained_of_isMatchOn_neighborsIn (fun u hu ↦
      (mem_union.mp hu).elim (fun h ↦ sdiff_subset (filter_subset _ T' h)) fun h ↦
        (mem_union.mp (hSsub h)).elim (fun ht ↦ sdiff_subset (hT₀_sub ht)) (fun hs ↦ hS₀₁ hs))
      hMall (by rw [hMcall, hMrc, hMc'']; omega)))
  · rw [hall_isMatchOn_deficiency_iff (H := Gᶜ) hdisj_T₀S k] at hMatch; push Not at hMatch
    obtain ⟨T, hTT₀, hTviol⟩ := hMatch; exact ⟨T, hTT₀.trans hT₀_sub, fun x hx y hy hne ↦ by
      by_contra hn; exact hT₀_ind (hTT₀ hx) (hTT₀ hy) hne ((compl_adj _ _ _).mpr ⟨hne, hn⟩),
      hTviol⟩

private lemma card_sdiff_union_filter_le [DecidableEq V] {S NT C₀ C₁ C : Finset V} {m : ℕ}
    (M : V → Option V) (hC : C = C₀ ∪ C₁)
    (hmem : ∀ x ∈ S \ NT, M x = none → x ∈ C₀ ∨ x ∈ C₁)
    (hm : ((S \ NT).filter fun x ↦ (M x).isSome).card ≤ m) :
    (S \ C).card ≤ NT.card + m := by
  refine ((card_le_card fun x hx ↦ ?_).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_le_card (inter_subset_right : S ∩ NT ⊆ NT)) hm)
  obtain ⟨hxS, hxC⟩ := mem_sdiff.mp hx; by_cases hxNT : x ∈ NT
  · exact mem_union_left _ (mem_inter.mpr ⟨hxS, hxNT⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxNT⟩, ?_⟩)
    cases h : M x with
    | none => rw [hC, mem_union] at hxC; exact (hxC (hmem x (mem_sdiff.mpr ⟨hxS, hxNT⟩) h)).elim
    | some _ => rfl

/-- `IsRemovalIndepSet G S₀ S₁ k C` holds when `C` is obtained from `S₀ ∪ S₁` by removing a
`k`-element subset `U ⊆ S₀ ∪ S₁` and then removing the matched vertices of a maximal bipartite
`G`-matching between `S₀ \ U` and `S₁ \ U`. -/
def IsRemovalIndepSet [DecidableEq V] (G : SimpleGraph V) (S₀ S₁ : Finset V) (k : ℕ)
    (C : Finset V) : Prop :=
  ∃ U ⊆ S₀ ∪ S₁, U.card = k ∧
    ∃ M : V → Option V,
      G.IsMatchOn ((S₀ \ U) ∪ (S₁ \ U)) M ∧
      (∀ u v, M u = some v → (u ∈ S₀ \ U ∧ v ∈ S₁ \ U) ∨ (u ∈ S₁ \ U ∧ v ∈ S₀ \ U)) ∧
      (∀ x ∈ (S₀ \ U).filter (fun x ↦ M x = none),
        ∀ y ∈ (S₁ \ U).filter (fun y ↦ M y = none), ¬ G.Adj x y) ∧
      C = ((S₀ \ U).filter fun x ↦ M x = none) ∪ ((S₁ \ U).filter fun y ↦ M y = none)

/-- Definitional unfolding of `Papers.arxiv_2109_07935.IsRemovalIndepSet`. -/
theorem isRemovalIndepSet_def [DecidableEq V] (G : SimpleGraph V) (S₀ S₁ : Finset V) (k : ℕ)
    (C : Finset V) :
    IsRemovalIndepSet G S₀ S₁ k C =
      (∃ U ⊆ S₀ ∪ S₁, U.card = k ∧
        ∃ M : V → Option V,
          G.IsMatchOn ((S₀ \ U) ∪ (S₁ \ U)) M ∧
          (∀ u v, M u = some v → (u ∈ S₀ \ U ∧ v ∈ S₁ \ U) ∨ (u ∈ S₁ \ U ∧ v ∈ S₀ \ U)) ∧
          (∀ x ∈ (S₀ \ U).filter (fun x ↦ M x = none),
            ∀ y ∈ (S₁ \ U).filter (fun y ↦ M y = none), ¬ G.Adj x y) ∧
          C = ((S₀ \ U).filter fun x ↦ M x = none) ∪
            ((S₁ \ U).filter fun y ↦ M y = none)) := rfl

/-- Logical characterization of `Papers.arxiv_2109_07935.IsRemovalIndepSet`. -/
@[simp, grind =]
theorem isRemovalIndepSet_iff [DecidableEq V] (G : SimpleGraph V) (S₀ S₁ : Finset V) (k : ℕ)
    (C : Finset V) :
    IsRemovalIndepSet G S₀ S₁ k C ↔
      ∃ U ⊆ S₀ ∪ S₁, U.card = k ∧
        ∃ M : V → Option V,
          G.IsMatchOn ((S₀ \ U) ∪ (S₁ \ U)) M ∧
          (∀ u v, M u = some v → (u ∈ S₀ \ U ∧ v ∈ S₁ \ U) ∨ (u ∈ S₁ \ U ∧ v ∈ S₀ \ U)) ∧
          (∀ x ∈ (S₀ \ U).filter (fun x ↦ M x = none),
            ∀ y ∈ (S₁ \ U).filter (fun y ↦ M y = none), ¬ G.Adj x y) ∧
          C = ((S₀ \ U).filter fun x ↦ M x = none) ∪
            ((S₁ \ U).filter fun y ↦ M y = none) := Iff.rfl

/-- Any set `C` satisfying `IsRemovalIndepSet G S₀ S₁ k C` is contained in `S₀ ∪ S₁`. -/
theorem IsRemovalIndepSet.subset [DecidableEq V] {G : SimpleGraph V} {S₀ S₁ C : Finset V}
    {k : ℕ} (hC : IsRemovalIndepSet G S₀ S₁ k C) : C ⊆ S₀ ∪ S₁ := by
  obtain ⟨U, _, _, _, _, _, _, rfl⟩ := hC
  exact union_subset ((filter_subset _ _).trans (sdiff_subset.trans subset_union_left))
    ((filter_subset _ _).trans (sdiff_subset.trans subset_union_right))

/-- Any set `C` satisfying `IsRemovalIndepSet G S₀ S₁ k C` for independent sets `S₀, S₁` is
itself an independent set in `G`. -/
theorem IsRemovalIndepSet.isIndepSet [DecidableEq V] {G : SimpleGraph V} {S₀ S₁ C : Finset V}
    {k : ℕ} (hS₀ : G.IsIndepSet (S₀ : Set V)) (hS₁ : G.IsIndepSet (S₁ : Set V))
    (hC : IsRemovalIndepSet G S₀ S₁ k C) : G.IsIndepSet (C : Set V) := by
  obtain ⟨U, _, _, _, _, _, hmax, rfl⟩ := hC
  intro x hx y hy hne
  rcases mem_union.mp (mem_coe.mp hx) with hx0 | hx1 <;>
    rcases mem_union.mp (mem_coe.mp hy) with hy0 | hy1
  exacts [hS₀ (sdiff_subset (filter_subset _ _ hx0)) (sdiff_subset (filter_subset _ _ hy0)) hne,
    hmax x hx0 y hy1, fun hadj ↦ hmax y hy0 x hx1 hadj.symm,
    hS₁ (sdiff_subset (filter_subset _ _ hx1)) (sdiff_subset (filter_subset _ _ hy1)) hne]

private lemma isRemovalIndepSet_bounds_of_card_le [DecidableEq V] {G : SimpleGraph V}
    {S₀ S₁ C C₀ : Finset V} {k n t : ℕ} (hdisj : Disjoint S₀ S₁)
    (hS₀ind : G.IsIndepSet (S₀ : Set V)) (hS₁ind : G.IsIndepSet (S₁ : Set V))
    (hrem : IsRemovalIndepSet G S₀ S₁ k C) (ht : t ≤ n + 3) (hC₀ : C₀.card ≤ C.card)
    (hcard₀ : S₀.card + S₁.card + 2 * t ≤ C₀.card + k + 2 * n + 6) :
    C ⊆ S₀ ∪ S₁ ∧ G.IsIndepSet (C : Set V) ∧
      S₀.card + S₁.card + 2 * t ≤ C.card + k + 2 * n + 6 ∧
      (S₀ \ C).card ≤ k + n + 3 - t ∧ (S₁ \ C).card ≤ k + n + 3 - t := by
  have hCsub := hrem.subset; have hCind := hrem.isIndepSet hS₀ind hS₁ind
  obtain ⟨U, hUsub, hUcard, M, hM, hcross, _, hCeq⟩ := hrem
  let S₀' := S₀ \ U; let S₁' := S₁ \ U
  have hdisj' : Disjoint S₀' S₁' := hdisj.mono sdiff_subset sdiff_subset
  let C₀' := S₀'.filter fun x ↦ M x = none; let C₁' := S₁'.filter fun y ↦ M y = none
  let S₀m := S₀'.filter fun x ↦ (M x).isSome; let S₁m := S₁'.filter fun y ↦ (M y).isSome
  obtain ⟨_, hcard_eq, _, _⟩ := isMatchOn_bipartite_restrict hdisj' hM hcross
  change S₀m.card = S₁m.card at hcard_eq
  have hS₀'_split : S₁m.card + C₀'.card = S₀'.card := by
    have h := card_filter_isSome_add_none (S := S₀') M
    change S₀m.card + C₀'.card = S₀'.card at h; omega
  have hS₁'_split : S₁m.card + C₁'.card = S₁'.card := card_filter_isSome_add_none (S := S₁') M
  have hS'_sum : S₀'.card + S₁'.card + U.card = S₀.card + S₁.card := by
    rw [← card_union_of_disjoint hdisj', show S₀' ∪ S₁' = (S₀ ∪ S₁) \ U from
      (union_sdiff_distrib S₀ S₁ U).symm, card_sdiff_add_card_eq_card hUsub,
      card_union_of_disjoint hdisj]
  have hC_card : C.card = C₀'.card + C₁'.card := by
    rw [hCeq]
    exact card_union_of_disjoint (hdisj'.mono (filter_subset _ S₀') (filter_subset _ S₁'))
  have hm_le : S₁m.card ≤ n + 3 - t := by omega
  have hS₀_sdiff := card_sdiff_union_filter_le (C := C) (m := n + 3 - t) M hCeq
    (fun x hx hMx ↦ Or.inl (mem_filter.mpr ⟨hx, hMx⟩)) (by change S₀m.card ≤ n + 3 - t; omega)
  have hS₁_sdiff := card_sdiff_union_filter_le (C := C) (m := n + 3 - t) M hCeq
    (fun x hx hMx ↦ Or.inr (mem_filter.mpr ⟨hx, hMx⟩)) (by change S₁m.card ≤ n + 3 - t; omega)
  exact ⟨hCsub, hCind, by omega, by omega, by omega⟩

private lemma exists_white_clique_C_large_aux [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {T S₀ S₁ : Finset V} (hNoG : ¬ friendshipGraph n ⊑ G)
    (hTcq : G.IsClique (T : Set V)) (hTne : T.Nonempty)
    (hS₀ind : G.IsIndepSet (S₀ : Set V)) (hS₁ind : G.IsIndepSet (S₁ : Set V))
    (hdisjS : Disjoint S₀ S₁) (hdisjT : Disjoint T (S₀ ∪ S₁))
    (h1 : T.card ≤ n + 3 →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 2 < T.card + S₀.card + S₁.card)
    (h2 : n + 3 < T.card →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n ≤ S₀.card + S₁.card) :
    T.card ≤ n + 3 ∧
      ∃ C : Finset V, IsRemovalIndepSet G S₀ S₁ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card C ∧
        C ⊆ S₀ ∪ S₁ ∧ G.IsIndepSet (C : Set V) ∧
        S₀.card + S₁.card + 2 * T.card ≤
          C.card + (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 6 ∧
        (S₀ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card ∧
        (S₁ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card := by
  let NT := Gᶜ.neighborsIn (S₀ ∪ S₁) T; have hNT_sub : NT ⊆ S₀ ∪ S₁ := neighborsIn_subset Gᶜ _ T
  have hadj_T_rem : ∀ t ∈ T, ∀ s ∈ (S₀ ∪ S₁) \ NT, G.Adj t s := fun t ht s hs ↦ by
    obtain ⟨hsS, hsNT⟩ := mem_sdiff.mp hs; by_contra hnot
    exact hsNT (mem_neighborsIn.mpr ⟨hsS, t, ht, (compl_adj _ _ _).mpr
      ⟨fun h ↦ Finset.disjoint_left.mp hdisjT ht (h ▸ hsS), hnot⟩⟩)
  have hT_le_n : T.card ≤ n := by
    by_contra! hnT; obtain ⟨z, hzT⟩ := hTne
    have hNT_n : NT.card + n ≤ S₀.card + S₁.card :=
      if hle : T.card ≤ n + 3 then by have h1' := h1 hle; dsimp only [NT]; omega else h2 (by omega)
    obtain ⟨X₁, Y₁, hX₁, hY₁, _, _, _, M, hM, _⟩ := exists_complete_bipartite_isMatchOn
      (k := n) (hdisjT.mono (erase_subset z T) sdiff_subset) (by rw [card_erase_of_mem hzT]; omega)
      (by rw [card_sdiff_of_subset hNT_sub, card_union_of_disjoint hdisjS]; omega)
      fun x hx y hy ↦ hadj_T_rem x (erase_subset z T hx) y hy
    exact hNoG (friendshipGraph_isContained_of_isMatchOn_neighbors (v := z) (fun u hu ↦
      (mem_union.mp hu).elim (fun hx ↦ hTcq hzT (erase_subset z T (hX₁ hx))
        (ne_of_mem_erase (hX₁ hx)).symm) (fun hy ↦ hadj_T_rem z hzT u (hY₁ hy))) hM (by omega))
  let S₀' := S₀ \ NT; let S₁' := S₁ \ NT
  have hdisj_S' : Disjoint S₀' S₁' := hdisjS.mono sdiff_subset sdiff_subset
  obtain ⟨M, hM, hcross, hmax⟩ := isMatchOn_bipartite_maximal G hdisj_S'
  let C₀ := S₀'.filter fun x ↦ M x = none; let C₁ := S₁'.filter fun y ↦ M y = none
  let C := C₀ ∪ C₁
  have hCrem : IsRemovalIndepSet G S₀ S₁ NT.card C := ⟨NT, hNT_sub, rfl, M, hM, hcross, hmax, rfl⟩
  let S₀m := S₀'.filter fun x ↦ (M x).isSome; let S₁m := S₁'.filter fun y ↦ (M y).isSome
  obtain ⟨_, hcard_eq, _, hMc_eq⟩ := isMatchOn_bipartite_restrict hdisj_S' hM hcross
  change S₀m.card = S₁m.card at hcard_eq; change matchedOn (S₀' ∪ S₁') M = 2 * S₁m.card at hMc_eq
  have hS₀'_split : S₁m.card + C₀.card = S₀'.card := by
    have h := card_filter_isSome_add_none (S := S₀') M
    change S₀m.card + C₀.card = S₀'.card at h; omega
  have hS₁'_split : S₁m.card + C₁.card = S₁'.card := card_filter_isSome_add_none (S := S₁') M
  have hS'_union : S₀' ∪ S₁' = (S₀ ∪ S₁) \ NT := (union_sdiff_distrib S₀ S₁ NT).symm
  have hS'_sum : S₀'.card + S₁'.card + NT.card = S₀.card + S₁.card := by
    rw [← card_union_of_disjoint hdisj_S', hS'_union, card_sdiff_add_card_eq_card hNT_sub,
      card_union_of_disjoint hdisjS]
  have hC_card : C.card = C₀.card + C₁.card :=
    card_union_of_disjoint (hdisj_S'.mono (filter_subset _ S₀') (filter_subset _ S₁'))
  have hm_le : S₁m.card ≤ n - T.card := by
    by_contra! hm_gt; let m₀ := n + 1 - T.card
    obtain ⟨M₀, hM₀, hMc₀⟩ := isMatchOn_truncate hM
      (by rw [hMc_eq]; dsimp only [m₀]; omega : 2 * m₀ ≤ matchedOn (S₀' ∪ S₁') M)
    let VM₀ := (S₀' ∪ S₁').filter fun x ↦ (M₀ x).isSome; let R_rest := (S₀' ∪ S₁') \ VM₀
    obtain ⟨hM₀f, hMc₀f⟩ := isMatchOn_filter_isSome_self hM₀
    change matchedOn VM₀ M₀ = matchedOn (S₀' ∪ S₁') M₀ at hMc₀f
    have hR_rest : R_rest.card + 2 * m₀ = S₀'.card + S₁'.card := by
      have hVM : VM₀.card = 2 * m₀ := by rw [← hMc₀, ← matchedOn_def]
      rw [← hVM, ← card_union_of_disjoint hdisj_S']
      exact card_sdiff_add_card_eq_card (filter_subset _ (S₀' ∪ S₁'))
    have hT1 := hTne.card_pos; have h1_res := h1 (by omega); dsimp only [NT] at hS'_sum
    obtain ⟨z, hzT⟩ := hTne; have hX_card : (T.erase z).card = T.card - 1 := card_erase_of_mem hzT
    obtain ⟨X₁, R₁, hX₁, hR₁, _, _, _, M₁, hM₁, hMc₁⟩ := exists_complete_bipartite_isMatchOn
      (Y := R_rest) (k := T.card - 1) (hdisjT.mono (erase_subset z T) (sdiff_subset.trans
        (by rw [hS'_union]; exact sdiff_subset))) (by omega) (by dsimp only [m₀] at hR_rest; omega)
      fun x hx y hy ↦ hadj_T_rem x (erase_subset z T hx) y (hS'_union ▸ sdiff_subset hy)
    obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint (disjoint_union_right.mpr
      ⟨hdisjT.symm.mono ((filter_subset _ (S₀' ∪ S₁')).trans
        (by rw [hS'_union]; exact sdiff_subset)) (hX₁.trans (erase_subset z T)),
        disjoint_sdiff_self_right.mono_right hR₁⟩) hM₀f hM₁
    exact hNoG (friendshipGraph_isContained_of_isMatchOn_neighbors (v := z) (fun u hu ↦
      (mem_union.mp hu).elim (fun hv ↦ hadj_T_rem z hzT u (hS'_union ▸ filter_subset _ _ hv))
        fun hxr ↦ (mem_union.mp hxr).elim (fun hx ↦ hTcq hzT (erase_subset z T (hX₁ hx))
          (ne_of_mem_erase (hX₁ hx)).symm)
          (fun hr ↦ hadj_T_rem z hzT u (hS'_union ▸ sdiff_subset (hR₁ hr)))) hMall
      (by rw [hMcall, hMc₀f, hMc₀, hMc₁]; dsimp only [m₀]; omega))
  obtain ⟨hCsub, hC_ind, hCcard, hS₀_sdiff, hS₁_sdiff⟩ := isRemovalIndepSet_bounds_of_card_le
    hdisjS hS₀ind hS₁ind hCrem (by omega : T.card ≤ n + 3) le_rfl (by dsimp only [NT] at *; omega)
  exact ⟨by omega, C, hCrem, hCsub, hC_ind, hCcard, hS₀_sdiff, hS₁_sdiff⟩

/-- Shared 3-coverable white-clique extraction: given a nonempty black clique `T` disjoint from
disjoint independent sets `S₀, S₁` in an `F_n`-free graph `G` satisfying the two Case 3 / Case 4
threshold hypotheses for `N_T := Gᶜ.neighborsIn (S₀ ∪ S₁) T`, we obtain `T.card ≤ n + 3` and
a white clique `C ⊆ S₀ ∪ S₁` with `S₀.card + S₁.card + 2 * T.card ≤ C.card + N_T.card + 2 * n + 6`
and `(S₀ \ C).card, (S₁ \ C).card ≤ N_T.card + n + 3 - T.card`. -/
theorem exists_white_clique_C_large [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {T S₀ S₁ : Finset V} (hNoG : ¬ friendshipGraph n ⊑ G)
    (hTcq : G.IsClique (T : Set V)) (hTne : T.Nonempty)
    (hS₀ind : G.IsIndepSet (S₀ : Set V)) (hS₁ind : G.IsIndepSet (S₁ : Set V))
    (hdisjS : Disjoint S₀ S₁) (hdisjT : Disjoint T (S₀ ∪ S₁))
    (h1 : T.card ≤ n + 3 →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 2 < T.card + S₀.card + S₁.card)
    (h2 : n + 3 < T.card →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n ≤ S₀.card + S₁.card) :
    T.card ≤ n + 3 ∧
      ∃ C ⊆ S₀ ∪ S₁, G.IsIndepSet (C : Set V) ∧
        S₀.card + S₁.card + 2 * T.card ≤
          C.card + (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 6 ∧
        (S₀ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card ∧
        (S₁ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card := by
  obtain ⟨hTle, C, _, hCsub, hCind, hCcard, hS₀, hS₁⟩ :=
    exists_white_clique_C_large_aux hNoG hTcq hTne hS₀ind hS₁ind hdisjS hdisjT h1 h2
  exact ⟨hTle, C, hCsub, hCind, hCcard, hS₀, hS₁⟩

/-- Shared 3-coverable maximum removal white-clique theorem: under the hypotheses of
`Papers.arxiv_2109_07935.exists_white_clique_C_large`, a largest `C` satisfying
`IsRemovalIndepSet G S₀ S₁ |N_T| C` exists, and every such largest `C` is a white clique in
`S₀ ∪ S₁` satisfying `S₀.card + S₁.card + 2 * T.card ≤ C.card + |N_T| + 2 * n + 6` and erasing at
most `|N_T| + n + 3 - T.card` vertices from each of `S₀` and `S₁`. -/
theorem exists_max_isRemovalIndepSet [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {T S₀ S₁ : Finset V} (hNoG : ¬ friendshipGraph n ⊑ G)
    (hTcq : G.IsClique (T : Set V)) (hTne : T.Nonempty)
    (hS₀ind : G.IsIndepSet (S₀ : Set V)) (hS₁ind : G.IsIndepSet (S₁ : Set V))
    (hdisjS : Disjoint S₀ S₁) (hdisjT : Disjoint T (S₀ ∪ S₁))
    (h1 : T.card ≤ n + 3 →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 2 < T.card + S₀.card + S₁.card)
    (h2 : n + 3 < T.card →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n ≤ S₀.card + S₁.card) :
    T.card ≤ n + 3 ∧
      (∃ C, IsRemovalIndepSet G S₀ S₁ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card C ∧
        ∀ C', IsRemovalIndepSet G S₀ S₁ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card C' → C'.card ≤ C.card) ∧
      ∀ C, IsRemovalIndepSet G S₀ S₁ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card C →
        (∀ C', IsRemovalIndepSet G S₀ S₁ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card C' →
          C'.card ≤ C.card) →
        C ⊆ S₀ ∪ S₁ ∧ G.IsIndepSet (C : Set V) ∧
          S₀.card + S₁.card + 2 * T.card ≤
            C.card + (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 6 ∧
          (S₀ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card ∧
          (S₁ \ C).card ≤ (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n + 3 - T.card := by
  classical
  obtain ⟨hTle, C₀, hC₀rem, hC₀sub, _, hC₀card, _, _⟩ :=
    exists_white_clique_C_large_aux hNoG hTcq hTne hS₀ind hS₁ind hdisjS hdisjT h1 h2
  let k := (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card
  let F := (S₀ ∪ S₁).powerset.filter fun C ↦ IsRemovalIndepSet G S₀ S₁ k C
  obtain ⟨Cmax, hCmaxF, hCmax⟩ := exists_max_image F Finset.card
    ⟨C₀, mem_filter.mpr ⟨mem_powerset.mpr hC₀sub, hC₀rem⟩⟩
  refine ⟨hTle, ⟨Cmax, (mem_filter.mp hCmaxF).2, fun C' hC' ↦
    hCmax C' (mem_filter.mpr ⟨mem_powerset.mpr hC'.subset, hC'⟩)⟩, fun C hCrem hCmax' ↦ ?_⟩
  exact isRemovalIndepSet_bounds_of_card_le hdisjS hS₀ind hS₁ind hCrem hTle (hCmax' C₀ hC₀rem)
    hC₀card

end CoverableThreeExtractions

end Papers.arxiv_2109_07935
