module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.StrongIndep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_14358.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weak Exchange Set-Systems: Rank Tightness and Subexponential Size Bounds

This module formalizes Section 2 (along with Theorem 1, its Section 1 Remark generalization to
`HasEqualCardUnionExchange`, and its `aakMinCard` consequence) of *Exchange properties of finite
set-systems* (Frankl, Pach, and Pálvölgyi) inside `namespace Papers.arxiv_2103_14358`:

1. **Staircase partition families & Lemma 2.1 sharpness**: `le_setSystemRank_fin_of_choose_two_lt*`,
   `staircasePart`, `staircasePiece`, `staircaseFamily`, `weakExchangeStaircaseFamily`,
   `exists_weakExchange_choose_two_setSystemRank_eq`, and
   `exists_weakExchange_gt_choose_two_setSystemRank_eq`.
2. **Nearest-integer `round` & Theorem 1(ii)**: `round_sqrt_two_mul_zero`,
   `round_sqrt_two_mul_eq_iff`, `isGreatest_choose_two_lt_iff_round`,
   `exists_weakExchange_fin_setSystemRank_eq_round`,
   `round_sqrt_two_mul*_setSystemRank*_of_hasEqualCardUnionExchange`, and
   `two_zpow_round_sqrt_two_mul*_of_isLowerSet*`.
3. **Katona–Nemetz–Simonovits covering & denominator notes**:
   `not_choose_div_choose_unshifted_le_disjointPairsFin4`,
   `not_forall_choose_div_choose_unshifted_le_card_edges`,
   `not_choose_div_choose_le_empty_fin3_at_card`, and
   `choose_div_choose_le_card_edges_real_of_strongIndepNum_le`.
4. **Hypergraph slice reductions & Theorem 1(i)**: `exactSliceHypergraph`, `uniformSliceHypergraph`,
   `strongIndepNum_exactSliceHypergraph_le`,
   `choose_div_choose_le_card_of_hasEqualCardUnionExchange`,
   `pow_div_le_card_of_hasEqualCardUnionExchange`,
   `mul_log_two_lt_two_mul_exp_neg_one_div_sqrt_two`,
   `exists_tendsto_zero_exp_and_two_rpow_le_card*`, `eventually_*_card*`, and `aakMinCard` bounds.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 1 (line 140) & Section 2 (lines 231–232): `round_sqrt_two_mul_eq_iff`,
  `isGreatest_choose_two_lt_iff_round`, `exists_isGreatest_choose_two_lt_and_round_eq`.
* Section 1 (Theorem 1(i), lines 143–145), Remark (lines 155–163), & Section 2 (lines 239–253):
  `exactSliceHypergraph`, `uniformSliceHypergraph`,
  `choose_div_choose_le_card_of_hasEqualCardUnionExchange`,
  `choose_div_choose_le_card_of_hasWeakExchange`,
  `pow_div_le_card_of_hasEqualCardUnionExchange`, `pow_div_le_card_of_hasWeakExchange`,
  `mul_log_two_lt_two_mul_exp_neg_one_div_sqrt_two`,
  `exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasEqualCardUnionExchange`,
  `exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasWeakExchange`,
  `eventually_exp_mul_sqrt_le_card_of_hasEqualCardUnionExchange`,
  `eventually_exp_mul_sqrt_le_card_of_hasWeakExchange`,
  `eventually_two_rpow_mul_sqrt_le_card_of_hasEqualCardUnionExchange`,
  `eventually_two_rpow_mul_sqrt_le_card_of_hasWeakExchange`.
* Section 1 (Theorem 1(ii), lines 143–147), Remark (lines 155–163), & Section 2 (lines 231–236):
  `round_sqrt_two_mul_card_le_setSystemRank_of_hasEqualCardUnionExchange`,
  `round_sqrt_two_mul_card_le_setSystemRank`,
  `round_sqrt_two_mul_le_setSystemRank_fin_of_hasEqualCardUnionExchange`,
  `round_sqrt_two_mul_le_setSystemRank_fin`, `exists_weakExchange_fin_setSystemRank_eq_round`.
* Section 1 (lines 145, 151) & Section 2 (lines 251–253):
  `two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet_of_hasEqualCardUnionExchange`,
  `two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet`,
  `two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet_of_hasEqualCardUnionExchange`,
  `two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet`, `eventually_exp_mul_sqrt_le_aakMinCard`,
  `eventually_two_rpow_mul_sqrt_le_aakMinCard`, `exists_tendsto_zero_two_rpow_le_aakMinCard`.
* Section 2 (Lemma 2.1 & Eq. (2.5), lines 207–225):
  `le_setSystemRank_fin_of_choose_two_lt_of_hasEqualCardUnionExchange`,
  `le_setSystemRank_fin_of_choose_two_lt`, `weakExchangeStaircaseFamily`,
  `setSystemRank_weakExchangeStaircaseFamily`, `exists_weakExchange_choose_two_setSystemRank_eq`,
  `exists_weakExchange_gt_choose_two_setSystemRank_eq`.
* Section 2 (Lemma 2.2, line 248):
  `choose_div_choose_le_card_edges_real_of_strongIndepNum_le`.

## Formalization notes

* **Note 1 (Lemma 2.2 KNS denominator)**: In `main.tex` (Section 2, Lemma 2.2, line 248), the
  Katona–Nemetz–Simonovits covering bound writes `\binom{\alpha}{k}` instead of
  `\binom{\alpha + 1}{k}`. Under `1 ≤ k ≤ α < n`, this unshifted bound fails on `Fin 4` at `k = 2,
  α = 2` for `TauCeti.UniformHypergraph.disjointPairsFin4` (`strongIndepNum = 2`, `#edges = 2 < 6`,
  see `not_choose_div_choose_unshifted_le_disjointPairsFin4` and
  `not_forall_choose_div_choose_unshifted_le_card_edges`). Replacing `\binom{\alpha}{k}` by
  `\binom{\alpha + 1}{k}` under `1 ≤ k` and `α < n` yields
  `choose_div_choose_le_card_edges_real_of_strongIndepNum_le`, and all Theorem 1(i) asymptotics
  follow unchanged since `\binom{k}{2} + 1 ≤ k^2 / 2` for `k ≥ 2` (with boundary sharpness at
  `α = n = 3` in `not_choose_div_choose_le_empty_fin3_at_card`).
-/

public section

namespace Papers.arxiv_2103_14358

open Finset

/-! ### 1. Staircase Partition Construction and Rank Sharpness -/

section StaircaseConstruction

/-- On `Fin n`, if `1 ≤ k` and `k.choose 2 < n`, then every atomic set-system satisfying
`HasEqualCardUnionExchange` has rank at least `k`. -/
theorem le_setSystemRank_fin_of_choose_two_lt_of_hasEqualCardUnionExchange {n k : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hk : 1 ≤ k) (hn : k.choose 2 < n)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    k ≤ setSystemRank ℱ :=
  le_setSystemRank_of_choose_two_lt_of_hasEqualCardUnionExchange hk
    (by simpa [Fintype.card_fin] using hn) hatom hex

/-- On `Fin n`, if `1 ≤ k` and `k.choose 2 < n`, then every atomic set-system satisfying weak
exchange has rank at least `k`. -/
theorem le_setSystemRank_fin_of_choose_two_lt {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hk : 1 ≤ k) (hn : k.choose 2 < n) (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    k ≤ setSystemRank ℱ :=
  le_setSystemRank_fin_of_choose_two_lt_of_hasEqualCardUnionExchange hk hn hatom
    hex.hasEqualCardUnionExchange

private lemma choose_two_succ (i : ℕ) : (i + 1).choose 2 = i.choose 2 + i := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

private lemma choose_two_mono : Monotone fun k : ℕ ↦ k.choose 2 := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    dsimp only
    rw [choose_two_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- The `i`-th triangular interval block `{x : Fin n | i.choose 2 ≤ x.1 ∧ x.1 < (i + 1).choose 2}`
on `Fin n`. -/
@[expose] def staircasePart (n i : ℕ) : Finset (Fin n) :=
  univ.filter fun x ↦ i.choose 2 ≤ x.1 ∧ x.1 < (i + 1).choose 2

/-- Definitional unfolding of `staircasePart`. -/
theorem staircasePart_def (n i : ℕ) :
    staircasePart n i = univ.filter fun x ↦ i.choose 2 ≤ x.1 ∧ x.1 < (i + 1).choose 2 := by
  rfl

@[simp, grind =]
theorem mem_staircasePart_iff {n i : ℕ} {x : Fin n} :
    x ∈ staircasePart n i ↔ i.choose 2 ≤ x.1 ∧ x.1 < (i + 1).choose 2 := by
  simp [staircasePart_def]

/-- For all `n` and `i`, `#(staircasePart n i) ≤ i`. -/
theorem card_staircasePart_le (n i : ℕ) : #(staircasePart n i) ≤ i := by
  have hsub : (staircasePart n i).map Fin.valEmbedding ⊆
      Ico (i.choose 2) ((i + 1).choose 2) := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hm
    exact mem_Ico.mpr (mem_staircasePart_iff.mp hx)
  calc
    #(staircasePart n i) = #((staircasePart n i).map Fin.valEmbedding) := (card_map _).symm
    _ ≤ #(Ico (i.choose 2) ((i + 1).choose 2)) := card_le_card hsub
    _ = (i + 1).choose 2 - i.choose 2 := Nat.card_Ico _ _
    _ = i := by rw [choose_two_succ, Nat.add_sub_cancel_left]

/-- Whenever `(i + 1).choose 2 ≤ n`, the `i`-th staircase part on `Fin n` has exact cardinality
`i`. -/
theorem card_staircasePart_of_le {n i : ℕ} (hi : (i + 1).choose 2 ≤ n) :
    #(staircasePart n i) = i := by
  have hmap : (staircasePart n i).map Fin.valEmbedding =
      Ico (i.choose 2) ((i + 1).choose 2) := by
    ext m
    simp only [mem_map, Fin.valEmbedding_apply, mem_staircasePart_iff, mem_Ico]
    refine ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun hm ↦ ?_⟩
    exact ⟨⟨m, hm.2.trans_le hi⟩, hm, rfl⟩
  calc
    #(staircasePart n i) = #((staircasePart n i).map Fin.valEmbedding) := (card_map _).symm
    _ = #(Ico (i.choose 2) ((i + 1).choose 2)) := by rw [hmap]
    _ = (i + 1).choose 2 - i.choose 2 := Nat.card_Ico _ _
    _ = i := by rw [choose_two_succ, Nat.add_sub_cancel_left]

/-- When `m.choose 2 ≤ n ≤ (m + 1).choose 2`, the `m`-th staircase part on `Fin n` has exact
cardinality `n - m.choose 2`. -/
theorem card_staircasePart_last {n m : ℕ} (hlo : m.choose 2 ≤ n) (hhi : n ≤ (m + 1).choose 2) :
    #(staircasePart n m) = n - m.choose 2 := by
  have hmap : (staircasePart n m).map Fin.valEmbedding = Ico (m.choose 2) n := by
    ext r
    simp only [mem_map, Fin.valEmbedding_apply, mem_staircasePart_iff, mem_Ico]
    refine ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨hxr ▸ hx.1, hxr ▸ x.2⟩, fun hr ↦ ?_⟩
    exact ⟨⟨r, hr.2⟩, ⟨hr.1, hr.2.trans_le hhi⟩, rfl⟩
  have hsum : #(Ico (m.choose 2) n) + m.choose 2 = n := by
    rw [Nat.card_Ico, Nat.sub_add_cancel hlo]
  have hcard : #(staircasePart n m) = #(Ico (m.choose 2) n) := by
    rw [← card_map Fin.valEmbedding, hmap]
  omega

private lemma disjoint_staircasePart_of_lt {n i j : ℕ} (hij : i < j) :
    Disjoint (staircasePart n i) (staircasePart n j) := by
  rw [disjoint_left]
  intro x hxi hxj
  have hle : (i + 1).choose 2 ≤ j.choose 2 := choose_two_mono hij
  have hi' := (mem_staircasePart_iff.mp hxi).2
  have hj' := (mem_staircasePart_iff.mp hxj).1
  omega

/-- Distinct staircase parts on `Fin n` are pairwise disjoint. -/
theorem pairwiseDisjoint_staircasePart (n : ℕ) (s : Set ℕ) :
    s.PairwiseDisjoint (staircasePart n) := by
  intro i _ j _ hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_staircasePart_of_lt hlt
  · exact (hij rfl).elim
  · exact (disjoint_staircasePart_of_lt hgt).symm

/-- Whenever `n ≤ (m + 1).choose 2`, the blocks `staircasePart n i` for `1 ≤ i ≤ m` cover
`Fin n`. -/
theorem biUnion_staircasePart_eq_univ {n m : ℕ} (hn : n ≤ (m + 1).choose 2) :
    (Icc 1 m).biUnion (staircasePart n) = univ := by
  ext x
  simp only [mem_biUnion, mem_Icc, mem_staircasePart_iff, mem_univ, iff_true]
  have hxm : x.1 < (m + 1).choose 2 := x.2.trans_le hn
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero] at hxm
    simp at hxm
  let S : Finset ℕ := (Icc 1 m).filter fun i ↦ i.choose 2 ≤ x.1
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hm1⟩, by simp⟩
  let i : ℕ := S.max' ⟨1, h1S⟩
  have hiS : i ∈ S := max'_mem S ⟨1, h1S⟩
  obtain ⟨hi_Icc, hi_le⟩ := mem_filter.mp hiS
  obtain ⟨hi1, him⟩ := mem_Icc.mp hi_Icc
  refine ⟨i, ⟨hi1, him⟩, hi_le, ?_⟩
  by_contra! hge
  rcases eq_or_lt_of_le him with h_eq | hilt
  · rw [h_eq] at hge
    omega
  · have hsuccS : i + 1 ∈ S :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hilt⟩, hge⟩
    have hle_max : i + 1 ≤ i := le_max' S (i + 1) hsuccS
    omega

/-- The `i`-th piece of the staircase construction on `Fin n` with `m` parts: subsets `F ⊆ Fin n`
disjoint from `staircasePart n j` for `1 ≤ j < i` and intersecting `staircasePart n j` in at most
one element for `i < j ≤ m`. -/
@[expose] def staircasePiece (n m i : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun F : Finset (Fin n) ↦
    (∀ j ∈ Finset.Ico (1 : ℕ) i, Disjoint F (staircasePart n j)) ∧
      ∀ j ∈ Finset.Ioc i m, #(F ∩ staircasePart n j) ≤ (1 : ℕ)

/-- Definitional unfolding of `staircasePiece`. -/
theorem staircasePiece_def (n m i : ℕ) :
    staircasePiece n m i = univ.filter fun F : Finset (Fin n) ↦
      (∀ j ∈ Finset.Ico (1 : ℕ) i, Disjoint F (staircasePart n j)) ∧
        ∀ j ∈ Finset.Ioc i m, #(F ∩ staircasePart n j) ≤ (1 : ℕ) := by
  rfl

@[simp, grind =]
theorem mem_staircasePiece_iff {n m i : ℕ} {F : Finset (Fin n)} :
    F ∈ staircasePiece n m i ↔
      (∀ j ∈ Finset.Ico 1 i, Disjoint F (staircasePart n j)) ∧
        ∀ j ∈ Finset.Ioc i m, #(F ∩ staircasePart n j) ≤ 1 := by
  simp [staircasePiece_def]

/-- The generalized staircase weak-exchange family `{∅} ∪ ⋃_{i=1}^m staircasePiece n m i` on
`Fin n`. -/
@[expose] def staircaseFamily (n m : ℕ) : Finset (Finset (Fin n)) :=
  insert ∅ ((Icc 1 m).biUnion (staircasePiece n m))

/-- Definitional unfolding of `staircaseFamily`. -/
theorem staircaseFamily_def (n m : ℕ) :
    staircaseFamily n m = insert ∅ ((Icc 1 m).biUnion (staircasePiece n m)) := by
  rfl

@[simp, grind =]
theorem mem_staircaseFamily_iff {n m : ℕ} {F : Finset (Fin n)} :
    F ∈ staircaseFamily n m ↔
      F = ∅ ∨ ∃ i ∈ Icc 1 m, F ∈ staircasePiece n m i := by
  simp [staircaseFamily_def]

@[simp]
theorem staircaseFamily_zero (n : ℕ) : staircaseFamily n 0 = {∅} := by
  simp [staircaseFamily_def]

/-- When `1 ≤ m`, `∅` already lies in `staircasePiece n m 1`, so `staircaseFamily n m` equals
`(Icc 1 m).biUnion (staircasePiece n m)`. -/
theorem staircaseFamily_eq_biUnion {n m : ℕ} (hm : 1 ≤ m) :
    staircaseFamily n m = (Icc 1 m).biUnion (staircasePiece n m) := by
  rw [staircaseFamily_def, insert_eq_of_mem]
  refine mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
  simp [mem_staircasePiece_iff]

/-- Whenever `n ≤ (m + 1).choose 2`, `staircaseFamily n m` is atomic. -/
theorem isAtomicFamily_staircaseFamily {n m : ℕ} (hn : n ≤ (m + 1).choose 2) :
    IsAtomicFamily (staircaseFamily n m) := by
  rw [isAtomicFamily_iff]
  refine ⟨mem_staircaseFamily_iff.mpr (Or.inl rfl), fun a ↦ ?_⟩
  have hcov : a ∈ (Icc 1 m).biUnion (staircasePart n) := by
    rw [biUnion_staircasePart_eq_univ hn]
    exact mem_univ a
  obtain ⟨i, hi, hai⟩ := mem_biUnion.mp hcov
  refine mem_staircaseFamily_iff.mpr (Or.inr ⟨i, hi, mem_staircasePiece_iff.mpr ⟨?_, ?_⟩⟩)
  · intro j hj
    have hij : i ≠ j := by
      have hj' := mem_Ico.mp hj
      omega
    have hdisj := pairwiseDisjoint_staircasePart n Set.univ (Set.mem_univ i) (Set.mem_univ j) hij
    exact disjoint_singleton_left.mpr (disjoint_left.mp hdisj hai)
  · intro j _
    exact (card_le_card inter_subset_left).trans (by simp)

/-- For all `n` and `m`, `staircaseFamily n m` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_staircaseFamily (n m : ℕ) :
    IsLowerSet ((staircaseFamily n m : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A B hBA hA
  rw [mem_coe, mem_staircaseFamily_iff] at hA ⊢
  rcases hA with rfl | ⟨i, hi, hAi⟩
  · exact Or.inl (subset_empty.mp hBA)
  · obtain ⟨hdisj, hle⟩ := mem_staircasePiece_iff.mp hAi
    refine Or.inr ⟨i, hi, mem_staircasePiece_iff.mpr ⟨?_, ?_⟩⟩
    · exact fun j hj ↦ Disjoint.mono_left hBA (hdisj j hj)
    · exact fun j hj ↦ (card_le_card (inter_subset_inter_right hBA)).trans (hle j hj)

private lemma exists_min_part_staircasePiece {n m : ℕ} (hn : n ≤ (m + 1).choose 2)
    {A : Finset (Fin n)} (hAmem : A ∈ staircaseFamily n m) (hAne : A.Nonempty) :
    ∃ i ∈ Icc 1 m, A ∈ staircasePiece n m i ∧ (A ∩ staircasePart n i).Nonempty := by
  rcases mem_staircaseFamily_iff.mp hAmem with rfl | ⟨i₀, hi₀, hAi₀⟩
  · exact (not_nonempty_empty hAne).elim
  obtain ⟨x, hxA⟩ := hAne
  have hcov : x ∈ (Icc 1 m).biUnion (staircasePart n) := by
    rw [biUnion_staircasePart_eq_univ hn]
    exact mem_univ x
  obtain ⟨ix, hix, hxpart⟩ := mem_biUnion.mp hcov
  let S : Finset ℕ := (Icc 1 m).filter fun j ↦ (A ∩ staircasePart n j).Nonempty
  have hS_ne : S.Nonempty := ⟨ix, mem_filter.mpr ⟨hix, ⟨x, mem_inter.mpr ⟨hxA, hxpart⟩⟩⟩⟩
  let i : ℕ := S.min' hS_ne
  have hiS : i ∈ S := min'_mem S hS_ne
  obtain ⟨hi_Icc, hi_inter⟩ := mem_filter.mp hiS
  obtain ⟨hdisj₀, hle₀⟩ := mem_staircasePiece_iff.mp hAi₀
  have hi₀_le : i₀ ≤ i := by
    by_contra! hlt
    have hi_Ico : i ∈ Ico 1 i₀ := mem_Ico.mpr ⟨(mem_Icc.mp hi_Icc).1, hlt⟩
    obtain ⟨y, hy⟩ := hi_inter
    obtain ⟨hyA, hyp⟩ := mem_inter.mp hy
    exact disjoint_left.mp (hdisj₀ i hi_Ico) hyA hyp
  refine ⟨i, hi_Icc, mem_staircasePiece_iff.mpr ⟨?_, ?_⟩, hi_inter⟩
  · intro j hj
    obtain ⟨hj1, hji⟩ := mem_Ico.mp hj
    have hj_Icc : j ∈ Icc 1 m := mem_Icc.mpr ⟨hj1, hji.le.trans (mem_Icc.mp hi_Icc).2⟩
    by_contra hnotdisj
    have hj_ne : (A ∩ staircasePart n j).Nonempty := not_disjoint_iff_nonempty_inter.mp hnotdisj
    have hjS : j ∈ S := mem_filter.mpr ⟨hj_Icc, hj_ne⟩
    have hmin_le : i ≤ j := min'_le S j hjS
    omega
  · intro j hj
    obtain ⟨hij, hjm⟩ := mem_Ioc.mp hj
    exact hle₀ j (mem_Ioc.mpr ⟨hi₀_le.trans_lt hij, hjm⟩)

private lemma insert_mem_staircasePiece_self {n m i : ℕ} {F : Finset (Fin n)} {x : Fin n}
    (hF : F ∈ staircasePiece n m i) (hx : x ∈ staircasePart n i) :
    insert x F ∈ staircasePiece n m i := by
  obtain ⟨hdisj, hle⟩ := mem_staircasePiece_iff.mp hF
  refine mem_staircasePiece_iff.mpr ⟨?_, ?_⟩
  · intro j hj
    have hij : i ≠ j := by
      have hj' := mem_Ico.mp hj
      omega
    have hxp : x ∉ staircasePart n j :=
      disjoint_left.mp (pairwiseDisjoint_staircasePart n Set.univ
        (Set.mem_univ i) (Set.mem_univ j) hij) hx
    exact disjoint_insert_left.mpr ⟨hxp, hdisj j hj⟩
  · intro j hj
    have hij : i ≠ j := by
      have hj' := mem_Ioc.mp hj
      omega
    have hxp : x ∉ staircasePart n j :=
      disjoint_left.mp (pairwiseDisjoint_staircasePart n Set.univ
        (Set.mem_univ i) (Set.mem_univ j) hij) hx
    rw [insert_inter_of_notMem hxp]
    exact hle j hj

private lemma weakExchange_step_of_le {n m i i' : ℕ} {A B : Finset (Fin n)}
    (hi : i ∈ Icc 1 m) (hi' : i' ∈ Icc 1 m) (hle_idx : i ≤ i')
    (hA : A ∈ staircasePiece n m i) (hB : B ∈ staircasePiece n m i')
    (hBne : (B ∩ staircasePart n i').Nonempty) :
    (∃ a ∈ A, insert a B ∈ staircaseFamily n m) ∨
      (∃ b ∈ B, insert b A ∈ staircaseFamily n m) := by
  obtain ⟨b, hb_inter⟩ := hBne
  obtain ⟨hbB, hb_part⟩ := mem_inter.mp hb_inter
  rcases eq_or_lt_of_le hle_idx with rfl | hilt
  · exact Or.inr ⟨b, hbB, mem_staircaseFamily_iff.mpr
      (Or.inr ⟨i, hi, insert_mem_staircasePiece_self hA hb_part⟩)⟩
  · by_cases hAdisj : Disjoint A (staircasePart n i')
    · refine Or.inr ⟨b, hbB, mem_staircaseFamily_iff.mpr (Or.inr ⟨i, hi, ?_⟩)⟩
      obtain ⟨hdisjA, hleA⟩ := mem_staircasePiece_iff.mp hA
      refine mem_staircasePiece_iff.mpr ⟨?_, ?_⟩
      · intro j hj
        have hij' : i' ≠ j := by
          have hj' := mem_Ico.mp hj
          omega
        have hbp : b ∉ staircasePart n j :=
          disjoint_left.mp (pairwiseDisjoint_staircasePart n Set.univ
            (Set.mem_univ i') (Set.mem_univ j) hij') hb_part
        exact disjoint_insert_left.mpr ⟨hbp, hdisjA j hj⟩
      · intro j hj
        by_cases hji' : j = i'
        · subst hji'
          have hinter : A ∩ staircasePart n j = ∅ := disjoint_iff_inter_eq_empty.mp hAdisj
          rw [insert_inter_of_mem hb_part, hinter]
          simp
        · have hij' : i' ≠ j := Ne.symm hji'
          have hbp : b ∉ staircasePart n j :=
            disjoint_left.mp (pairwiseDisjoint_staircasePart n Set.univ
              (Set.mem_univ i') (Set.mem_univ j) hij') hb_part
          rw [insert_inter_of_notMem hbp]
          exact hleA j hj
    · obtain ⟨a, haA, ha_part⟩ := not_disjoint_iff.mp hAdisj
      exact Or.inl ⟨a, haA, mem_staircaseFamily_iff.mpr
        (Or.inr ⟨i', hi', insert_mem_staircasePiece_self hB ha_part⟩)⟩

/-- Whenever `n ≤ (m + 1).choose 2`, `staircaseFamily n m` satisfies weak exchange. -/
theorem hasWeakExchange_staircaseFamily {n m : ℕ} (hn : n ≤ (m + 1).choose 2) :
    HasWeakExchange (staircaseFamily n m) := by
  rw [hasWeakExchange_iff]
  intro A hA B hB hAne hBne _
  obtain ⟨i, hi, hAi, hAinter⟩ := exists_min_part_staircasePiece hn hA hAne
  obtain ⟨i', hi', hBi', hBinter⟩ := exists_min_part_staircasePiece hn hB hBne
  rcases le_total i i' with hle | hle
  · exact weakExchange_step_of_le hi hi' hle hAi hBi' hBinter
  · exact (weakExchange_step_of_le hi' hi hle hBi' hAi hAinter).symm

/-- Whenever `n ≤ (m + 1).choose 2`, every member of `staircaseFamily n m` has cardinality at most
`m`, so `setSystemRank (staircaseFamily n m) ≤ m`. -/
theorem setSystemRank_staircaseFamily_le {n m : ℕ} (hn : n ≤ (m + 1).choose 2) :
    setSystemRank (staircaseFamily n m) ≤ m := by
  rw [setSystemRank_le_iff]
  intro F hF
  rcases mem_staircaseFamily_iff.mp hF with rfl | ⟨i, hi, hFi⟩
  · simp
  obtain ⟨hi1, him⟩ := mem_Icc.mp hi
  obtain ⟨hdisj, hle⟩ := mem_staircasePiece_iff.mp hFi
  have hcov : F = (Icc 1 m).biUnion fun j ↦ F ∩ staircasePart n j := by
    ext x
    simp only [mem_biUnion, mem_inter]
    refine ⟨fun hxF ↦ ?_, fun ⟨_, _, hxF, _⟩ ↦ hxF⟩
    have hx_univ : x ∈ (Icc 1 m).biUnion (staircasePart n) := by
      rw [biUnion_staircasePart_eq_univ hn]
      exact mem_univ x
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx_univ
    exact ⟨j, hj, hxF, hxj⟩
  have hpw : (Icc 1 m : Set ℕ).PairwiseDisjoint fun j ↦ F ∩ staircasePart n j := by
    intro j₁ _ j₂ _ hj₁₂
    exact Disjoint.mono inter_subset_right inter_subset_right
      (pairwiseDisjoint_staircasePart n Set.univ (Set.mem_univ j₁) (Set.mem_univ j₂) hj₁₂)
  have hcard_sum : #F = ∑ j ∈ Icc 1 m, #(F ∩ staircasePart n j) := by
    conv_lhs => rw [hcov]
    exact card_biUnion hpw
  have hsplit : Icc 1 m = Ico 1 i ∪ ({i} ∪ Ioc i m) := by
    ext j
    simp only [mem_Icc, mem_union, mem_Ico, mem_singleton, mem_Ioc]
    omega
  have hdisj1 : Disjoint (Ico 1 i) ({i} ∪ Ioc i m) := by
    rw [disjoint_left]
    intro j hj1 hj2
    simp only [mem_Ico, mem_union, mem_singleton, mem_Ioc] at hj1 hj2
    omega
  have hdisj2 : Disjoint ({i} : Finset ℕ) (Ioc i m) := by
    simp [mem_Ioc]
  have hsum1 : ∑ j ∈ Ico 1 i, #(F ∩ staircasePart n j) = 0 :=
    sum_eq_zero fun j hj ↦ card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (hdisj j hj))
  have hsum2 : #(F ∩ staircasePart n i) ≤ i :=
    (card_le_card inter_subset_right).trans (card_staircasePart_le n i)
  have hsum3 : ∑ j ∈ Ioc i m, #(F ∩ staircasePart n j) ≤ m - i := by
    calc
      ∑ j ∈ Ioc i m, #(F ∩ staircasePart n j) ≤ ∑ _j ∈ Ioc i m, 1 := sum_le_sum hle
      _ = #(Ioc i m) := by simp
      _ = m - i := Nat.card_Ioc i m
  rw [hcard_sum, hsplit, sum_union hdisj1, sum_union hdisj2, sum_singleton, hsum1, zero_add]
  omega

/-- When `1 ≤ m` and `m.choose 2 < n ≤ (m + 1).choose 2`, `staircaseFamily n m` has exact rank
`m`. -/
theorem setSystemRank_staircaseFamily_eq {n m : ℕ} (hm : 1 ≤ m) (hlo : m.choose 2 < n)
    (hhi : n ≤ (m + 1).choose 2) :
    setSystemRank (staircaseFamily n m) = m :=
  le_antisymm (setSystemRank_staircaseFamily_le hhi)
    (le_setSystemRank_fin_of_choose_two_lt hm hlo
      (isAtomicFamily_staircaseFamily hhi) (hasWeakExchange_staircaseFamily hhi))

/-- The explicit staircase partition family on `Fin (k.choose 2)` with `k - 1` parts of sizes
`1, ..., k - 1`, equal to `{∅}` at `k = 1` and `⋃_{i=1}^{k-1} staircasePiece (k.choose 2) (k - 1) i`
for `k ≥ 2`. -/
@[expose] def weakExchangeStaircaseFamily (k : ℕ) : Finset (Finset (Fin (k.choose 2))) :=
  staircaseFamily (k.choose 2) (k - 1)

/-- Definitional unfolding of `weakExchangeStaircaseFamily`. -/
theorem weakExchangeStaircaseFamily_def (k : ℕ) :
    weakExchangeStaircaseFamily k = staircaseFamily (k.choose 2) (k - 1) := by
  rfl

@[simp]
theorem weakExchangeStaircaseFamily_one : weakExchangeStaircaseFamily 1 = {∅} := by
  simp [weakExchangeStaircaseFamily_def]

/-- For `2 ≤ k`, `weakExchangeStaircaseFamily k` equals the indexed union of
`staircasePiece (k.choose 2) (k - 1) i` over `1 ≤ i ≤ k - 1`. -/
theorem weakExchangeStaircaseFamily_eq_biUnion {k : ℕ} (hk : 2 ≤ k) :
    weakExchangeStaircaseFamily k =
      (Icc 1 (k - 1)).biUnion (staircasePiece (k.choose 2) (k - 1)) := by
  rw [weakExchangeStaircaseFamily_def]
  exact staircaseFamily_eq_biUnion (by omega)

private lemma choose_two_le_pred_succ {k : ℕ} (hk : 1 ≤ k) :
    k.choose 2 ≤ (k - 1 + 1).choose 2 := by
  rw [Nat.sub_add_cancel hk]

/-- For every `1 ≤ k`, `weakExchangeStaircaseFamily k` on `Fin (k.choose 2)` is atomic. -/
theorem isAtomicFamily_weakExchangeStaircaseFamily {k : ℕ} (hk : 1 ≤ k) :
    IsAtomicFamily (weakExchangeStaircaseFamily k) :=
  isAtomicFamily_staircaseFamily (choose_two_le_pred_succ hk)

/-- For every `k : ℕ`, `weakExchangeStaircaseFamily k` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_weakExchangeStaircaseFamily (k : ℕ) :
    IsLowerSet ((weakExchangeStaircaseFamily k : Finset (Finset (Fin (k.choose 2)))) :
      Set (Finset (Fin (k.choose 2)))) :=
  isLowerSet_staircaseFamily (k.choose 2) (k - 1)

/-- For every `1 ≤ k`, `weakExchangeStaircaseFamily k` satisfies weak exchange. -/
theorem hasWeakExchange_weakExchangeStaircaseFamily {k : ℕ} (hk : 1 ≤ k) :
    HasWeakExchange (weakExchangeStaircaseFamily k) :=
  hasWeakExchange_staircaseFamily (choose_two_le_pred_succ hk)

/-- For every `1 ≤ k`, `weakExchangeStaircaseFamily k` on `Fin (k.choose 2)` has exact rank
`k - 1`. -/
theorem setSystemRank_weakExchangeStaircaseFamily {k : ℕ} (hk : 1 ≤ k) :
    setSystemRank (weakExchangeStaircaseFamily k) = k - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp [weakExchangeStaircaseFamily_one]
  · rw [weakExchangeStaircaseFamily_def]
    refine setSystemRank_staircaseFamily_eq (by omega) ?_ (choose_two_le_pred_succ hk)
    have hsucc : k = k - 1 + 1 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hsucc, choose_two_succ]
    omega

/-- Sharpness of the hypothesis `k.choose 2 < n` in the weak-exchange rank lower bound: for every
`1 ≤ k`, there exists an atomic, downward-closed set-system on `Fin (k.choose 2)` satisfying weak
exchange whose rank equals `k - 1`. -/
theorem exists_weakExchange_choose_two_setSystemRank_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ ℱ : Finset (Finset (Fin (k.choose 2))),
      IsAtomicFamily ℱ ∧
        IsLowerSet (ℱ : Set (Finset (Fin (k.choose 2)))) ∧
        HasWeakExchange ℱ ∧
        setSystemRank ℱ = k - 1 :=
  ⟨weakExchangeStaircaseFamily k,
    isAtomicFamily_weakExchangeStaircaseFamily hk,
    isLowerSet_weakExchangeStaircaseFamily k,
    hasWeakExchange_weakExchangeStaircaseFamily hk,
    setSystemRank_weakExchangeStaircaseFamily hk⟩

/-- Sharpness of the conclusion `rk(ℱ) = k` in Lemma 2.1 (`arXiv:2103.14358v3`, line 209): for
every `1 ≤ k`, at `n = (k + 1).choose 2` we have `k.choose 2 < n`, and
`weakExchangeStaircaseFamily (k + 1)` is atomic, downward closed, satisfies weak exchange, and has
exact rank `k`. -/
theorem exists_weakExchange_gt_choose_two_setSystemRank_eq {k : ℕ} (hk : 1 ≤ k) :
    k.choose 2 < (k + 1).choose 2 ∧
      ∃ ℱ : Finset (Finset (Fin ((k + 1).choose 2))),
        IsAtomicFamily ℱ ∧
          IsLowerSet (ℱ : Set (Finset (Fin ((k + 1).choose 2)))) ∧
          HasWeakExchange ℱ ∧
          setSystemRank ℱ = k := by
  refine ⟨?_, weakExchangeStaircaseFamily (k + 1),
    isAtomicFamily_weakExchangeStaircaseFamily (by omega),
    isLowerSet_weakExchangeStaircaseFamily (k + 1),
    hasWeakExchange_weakExchangeStaircaseFamily (by omega), ?_⟩
  · rw [choose_two_succ]
    omega
  · simpa using setSystemRank_weakExchangeStaircaseFamily (k := k + 1) (by omega)

end StaircaseConstruction

/-! ### 2. Nearest-Integer `round` Characterization and Extremal Weak-Exchange Rank -/

section RoundAndRankBound

/-- At zero, the nearest-integer formula `round (Real.sqrt (2 * 0))` evaluates to `0`. -/
theorem round_sqrt_two_mul_zero : round (Real.sqrt (2 * (0 : ℝ))) = 0 := by
  simp

private lemma two_mul_choose_two_cast (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [choose_two_succ, Nat.cast_add, mul_add, ih]
    push_cast
    ring

private lemma two_mul_succ_choose_two_cast (k : ℕ) :
    2 * ((k + 1).choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  have h := two_mul_choose_two_cast (k + 1)
  push_cast at h ⊢
  linarith

private lemma sub_half_sq_eq (k : ℕ) :
    ((k : ℝ) - 1 / 2) ^ 2 = 2 * (k.choose 2 : ℝ) + 1 / 4 := by
  linarith [two_mul_choose_two_cast k, sq ((k : ℝ) - 1 / 2)]

/-- For all `n, k : ℕ`, `((k : ℝ) - 1 / 2) ^ 2 < 2 * (n : ℝ)` holds if and only if
`k.choose 2 < n`. -/
theorem sub_half_sq_lt_two_mul_iff_choose_two_lt {n k : ℕ} :
    ((k : ℝ) - 1 / 2) ^ 2 < 2 * (n : ℝ) ↔ k.choose 2 < n := by
  rw [sub_half_sq_eq]
  refine ⟨fun h ↦ Nat.cast_lt.mp (show (k.choose 2 : ℝ) < (n : ℝ) by linarith), fun h ↦ ?_⟩
  have hcast : ((k.choose 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
  push_cast at hcast
  linarith

private lemma sub_half_sq_le_two_mul_iff_choose_two_lt {n k : ℕ} :
    ((k : ℝ) - 1 / 2) ^ 2 ≤ 2 * (n : ℝ) ↔ k.choose 2 < n := by
  refine ⟨fun h ↦ ?_, fun h ↦ (sub_half_sq_lt_two_mul_iff_choose_two_lt.mpr h).le⟩
  rw [sub_half_sq_eq] at h
  exact Nat.cast_lt.mp (show (k.choose 2 : ℝ) < (n : ℝ) by linarith)

/-- For all `n, k : ℕ`, `2 * (n : ℝ) < ((k : ℝ) + 1 / 2) ^ 2` holds if and only if
`n ≤ (k + 1).choose 2`. -/
theorem two_mul_lt_add_half_sq_iff_le_choose_two {n k : ℕ} :
    2 * (n : ℝ) < ((k : ℝ) + 1 / 2) ^ 2 ↔ n ≤ (k + 1).choose 2 := by
  have hsq : ((k : ℝ) + 1 / 2) ^ 2 = 2 * ((k + 1).choose 2 : ℝ) + 1 / 4 := by
    have h2 := two_mul_succ_choose_two_cast k
    linarith [sq ((k : ℝ) + 1 / 2)]
  rw [hsq]
  constructor
  · intro hlt
    by_contra! hgt
    have hle_nat : (k + 1).choose 2 + 1 ≤ n := hgt
    have hle_cast : (((k + 1).choose 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle_nat
    push_cast at hle_cast
    linarith
  · intro hle
    have hle_cast : (n : ℝ) ≤ ((k + 1).choose 2 : ℝ) := Nat.cast_le.mpr hle
    linarith

/-- For `1 ≤ n` and `k : ℕ`, the nearest integer `round (Real.sqrt (2 * n))` equals `k` if and
only if `1 ≤ k`, `k.choose 2 < n`, and `n ≤ (k + 1).choose 2`. -/
theorem round_sqrt_two_mul_eq_iff {n k : ℕ} (hn : 1 ≤ n) :
    round (Real.sqrt (2 * (n : ℝ))) = (k : ℤ) ↔
      1 ≤ k ∧ k.choose 2 < n ∧ n ≤ (k + 1).choose 2 := by
  rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero, zero_sub, zero_add, nonpos_iff_eq_zero, one_ne_zero, false_and,
      iff_false, not_and]
    intro _ hlt
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsq := Real.lt_sq_of_sqrt_lt hlt
    linarith
  · have hk1 : 1 ≤ k := hkpos
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hlo_pos : (0 : ℝ) ≤ (k : ℝ) - 1 / 2 := by linarith
    have hhi_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
    have h2n_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    rw [Real.le_sqrt hlo_pos h2n_nonneg, Real.sqrt_lt' hhi_pos,
      sub_half_sq_le_two_mul_iff_choose_two_lt,
      two_mul_lt_add_half_sq_iff_le_choose_two]
    exact ⟨fun h ↦ ⟨hk1, h⟩, fun h ↦ h.2⟩

/-- For `1 ≤ n`, `k` is the greatest natural number with `k.choose 2 < n` if and only if
`round (Real.sqrt (2 * n)) = (k : ℤ)`. -/
theorem isGreatest_choose_two_lt_iff_round {n k : ℕ} (hn : 1 ≤ n) :
    IsGreatest {m : ℕ | m.choose 2 < n} k ↔
      round (Real.sqrt (2 * (n : ℝ))) = (k : ℤ) := by
  rw [round_sqrt_two_mul_eq_iff hn]
  constructor
  · rintro ⟨hk_mem, hk_ub⟩
    have h1_mem : (1 : ℕ) ∈ {m : ℕ | m.choose 2 < n} := by
      simpa using Nat.zero_lt_of_ne_zero (by omega)
    have hk1 : 1 ≤ k := hk_ub h1_mem
    have hnot_succ : ¬ (k + 1).choose 2 < n := fun hsucc ↦ by
      have hle : k + 1 ≤ k := hk_ub hsucc
      omega
    exact ⟨hk1, hk_mem, not_lt.mp hnot_succ⟩
  · rintro ⟨_, hk_lt, hn_le⟩
    refine ⟨hk_lt, fun m hm_lt ↦ ?_⟩
    by_contra! hgt
    have hchoose_le : (k + 1).choose 2 ≤ m.choose 2 := choose_two_mono hgt
    have hlt' : (k + 1).choose 2 < n := hchoose_le.trans_lt hm_lt
    omega

/-- For `1 ≤ n`, there exists a natural number `k` which is simultaneously the greatest element of
`{m : ℕ | m.choose 2 < n}` and satisfies `round (Real.sqrt (2 * n)) = (k : ℤ)`. -/
theorem exists_isGreatest_choose_two_lt_and_round_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, IsGreatest {m : ℕ | m.choose 2 < n} k ∧
      round (Real.sqrt (2 * (n : ℝ))) = (k : ℤ) := by
  have hnonneg : 0 ≤ round (Real.sqrt (2 * (n : ℝ))) := by
    rw [round_eq]
    exact Int.floor_nonneg.mpr (by positivity)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnonneg
  exact ⟨k, (isGreatest_choose_two_lt_iff_round hn).mpr hk, hk⟩

/-- Every atomic set-system `ℱ` on a finite type `α` satisfying `HasEqualCardUnionExchange` has
rank at least `round (Real.sqrt (2 * Fintype.card α))`. -/
theorem round_sqrt_two_mul_card_le_setSystemRank_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    round (Real.sqrt (2 * (Fintype.card α : ℝ))) ≤ (setSystemRank ℱ : ℤ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · rw [h0]
    simp
  · obtain ⟨k, -, hround⟩ := exists_isGreatest_choose_two_lt_and_round_eq hpos
    obtain ⟨hk1, hk_lt, -⟩ := (round_sqrt_two_mul_eq_iff hpos).mp hround
    rw [hround]
    exact Nat.cast_le.mpr
      (le_setSystemRank_of_choose_two_lt_of_hasEqualCardUnionExchange hk1 hk_lt hatom hex)

/-- Every atomic set-system `ℱ` on a finite type `α` satisfying weak exchange has rank at least
`round (Real.sqrt (2 * Fintype.card α))`. -/
theorem round_sqrt_two_mul_card_le_setSystemRank {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    round (Real.sqrt (2 * (Fintype.card α : ℝ))) ≤ (setSystemRank ℱ : ℤ) :=
  round_sqrt_two_mul_card_le_setSystemRank_of_hasEqualCardUnionExchange hatom
    hex.hasEqualCardUnionExchange

/-- Every atomic set-system `ℱ` on `Fin n` satisfying `HasEqualCardUnionExchange` has rank at least
`round (Real.sqrt (2 * n))`. -/
theorem round_sqrt_two_mul_le_setSystemRank_fin_of_hasEqualCardUnionExchange
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    round (Real.sqrt (2 * (n : ℝ))) ≤ (setSystemRank ℱ : ℤ) := by
  simpa [Fintype.card_fin] using
    round_sqrt_two_mul_card_le_setSystemRank_of_hasEqualCardUnionExchange hatom hex

/-- Every atomic set-system `ℱ` on `Fin n` satisfying weak exchange has rank at least
`round (Real.sqrt (2 * n))`. -/
theorem round_sqrt_two_mul_le_setSystemRank_fin {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    round (Real.sqrt (2 * (n : ℝ))) ≤ (setSystemRank ℱ : ℤ) :=
  round_sqrt_two_mul_le_setSystemRank_fin_of_hasEqualCardUnionExchange hatom
    hex.hasEqualCardUnionExchange

/-- All-`n` tightness of the `round (Real.sqrt (2 * n))` rank lower bound: for every `n : ℕ`,
there exists an atomic, downward-closed set-system on `Fin n` satisfying weak exchange whose rank
equals `round (Real.sqrt (2 * n))`. -/
theorem exists_weakExchange_fin_setSystemRank_eq_round (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ ∧
        IsLowerSet (ℱ : Set (Finset (Fin n))) ∧
        HasWeakExchange ℱ ∧
        (setSystemRank ℱ : ℤ) = round (Real.sqrt (2 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨staircaseFamily 0 0, isAtomicFamily_staircaseFamily (by simp),
      isLowerSet_staircaseFamily 0 0, hasWeakExchange_staircaseFamily (by simp), ?_⟩
    simp
  · obtain ⟨k, -, hround⟩ := exists_isGreatest_choose_two_lt_and_round_eq hpos
    obtain ⟨hk1, hk_lt, hn_le⟩ := (round_sqrt_two_mul_eq_iff hpos).mp hround
    refine ⟨staircaseFamily n k, isAtomicFamily_staircaseFamily hn_le,
      isLowerSet_staircaseFamily n k, hasWeakExchange_staircaseFamily hn_le, ?_⟩
    rw [setSystemRank_staircaseFamily_eq hk1 hk_lt hn_le, hround]

/-- Every downward-closed, atomic set-system `ℱ` on a finite type `α` satisfying
`HasEqualCardUnionExchange` has cardinality at least
`(2 : ℝ) ^ round (Real.sqrt (2 * Fintype.card α))`. -/
theorem two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) (hlow : IsLowerSet (ℱ : Set (Finset α)))
    (hex : HasEqualCardUnionExchange ℱ) :
    (2 : ℝ) ^ round (Real.sqrt (2 * (Fintype.card α : ℝ))) ≤ (#ℱ : ℝ) := by
  have hrank := round_sqrt_two_mul_card_le_setSystemRank_of_hasEqualCardUnionExchange hatom hex
  have hcard_nat : 2 ^ setSystemRank ℱ ≤ #ℱ :=
    two_pow_setSystemRank_le_card_of_isLowerSet hatom.nonempty hlow
  calc
    (2 : ℝ) ^ round (Real.sqrt (2 * (Fintype.card α : ℝ)))
      ≤ (2 : ℝ) ^ (setSystemRank ℱ : ℤ) := zpow_le_zpow_right₀ (by norm_num) hrank
    _ = ((2 ^ setSystemRank ℱ : ℕ) : ℝ) := by norm_cast
    _ ≤ (#ℱ : ℝ) := Nat.cast_le.mpr hcard_nat

/-- Every downward-closed, atomic set-system `ℱ` on a finite type `α` satisfying weak exchange has
cardinality at least `(2 : ℝ) ^ round (Real.sqrt (2 * Fintype.card α))`. -/
theorem two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)}
    (hatom : IsAtomicFamily ℱ) (hlow : IsLowerSet (ℱ : Set (Finset α)))
    (hex : HasWeakExchange ℱ) :
    (2 : ℝ) ^ round (Real.sqrt (2 * (Fintype.card α : ℝ))) ≤ (#ℱ : ℝ) :=
  two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet_of_hasEqualCardUnionExchange
    hatom hlow hex.hasEqualCardUnionExchange

/-- On `Fin n`, every downward-closed, atomic set-system `ℱ` satisfying
`HasEqualCardUnionExchange` has cardinality at least `(2 : ℝ) ^ round (Real.sqrt (2 * n))`. -/
theorem two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet_of_hasEqualCardUnionExchange
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hatom : IsAtomicFamily ℱ) (hlow : IsLowerSet (ℱ : Set (Finset (Fin n))))
    (hex : HasEqualCardUnionExchange ℱ) :
    (2 : ℝ) ^ round (Real.sqrt (2 * (n : ℝ))) ≤ (#ℱ : ℝ) := by
  simpa [Fintype.card_fin] using
    two_zpow_round_sqrt_two_mul_card_le_card_of_isLowerSet_of_hasEqualCardUnionExchange
      hatom hlow hex

/-- On `Fin n`, every downward-closed, atomic set-system `ℱ` satisfying weak exchange has
cardinality at least `(2 : ℝ) ^ round (Real.sqrt (2 * n))`. -/
theorem two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hatom : IsAtomicFamily ℱ) (hlow : IsLowerSet (ℱ : Set (Finset (Fin n))))
    (hex : HasWeakExchange ℱ) :
    (2 : ℝ) ^ round (Real.sqrt (2 * (n : ℝ))) ≤ (#ℱ : ℝ) :=
  two_zpow_round_sqrt_two_mul_le_card_fin_of_isLowerSet_of_hasEqualCardUnionExchange
    hatom hlow hex.hasEqualCardUnionExchange

end RoundAndRankBound

/-! ### 3. Katona–Nemetz–Simonovits Covering Bound, Formalization Notes, and Boundary Sharpness

In `main.tex` (Section 2, Lemma 2.2, line 248), the Katona–Nemetz–Simonovits covering bound is
written with the unshifted denominator `\binom{\alpha}{k}` instead of `\binom{\alpha + 1}{k}`,
which fails on `Fin 4` under `1 ≤ k ≤ α < n`. Separately,
`not_choose_div_choose_le_empty_fin3_at_card` records a boundary sharpness remark at `α = n = 3`
showing why `α < Fintype.card V` is required in
`choose_div_choose_le_card_edges_real_of_strongIndepNum_le`. -/

section HypergraphCoveringAndNotes

/-- On `Fin 4` with `k = 2` and `α = 2` (`1 ≤ k ≤ α < 4`), the `2`-edge matching
`disjointPairsFin4` satisfies `strongIndepNum = 2 ≤ 2`, yet violates the unshifted real covering
bound `((Fintype.card (Fin 4)).choose 2 : ℝ) / ((2 : ℕ).choose 2 : ℝ) ≤ (#edges : ℝ)`. -/
theorem not_choose_div_choose_unshifted_le_disjointPairsFin4 :
    TauCeti.UniformHypergraph.disjointPairsFin4.strongIndepNum = 2 ∧
      TauCeti.UniformHypergraph.disjointPairsFin4.strongIndepNum ≤ 2 ∧
      ¬ (((Fintype.card (Fin 4)).choose 2 : ℝ) / ((2 : ℕ).choose 2 : ℝ) ≤
        (#TauCeti.UniformHypergraph.disjointPairsFin4.edges : ℝ)) := by
  refine ⟨TauCeti.UniformHypergraph.strongIndepNum_disjointPairsFin4,
    TauCeti.UniformHypergraph.strongIndepNum_disjointPairsFin4.le, ?_⟩
  have h4 : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  have h2 : (2 : ℕ).choose 2 = 1 := by decide
  rw [TauCeti.UniformHypergraph.card_edges_disjointPairsFin4, h4, h2]
  norm_num

/-- Universal disproof of the unshifted hypergraph covering bound: it is not the case that every
`k`-uniform hypergraph `H` on `Fin n` with `1 ≤ k ≤ α < n` and `H.strongIndepNum ≤ α` satisfies
`(n.choose k : ℝ) / (α.choose k : ℝ) ≤ (#H.edges : ℝ)`. -/
theorem not_forall_choose_div_choose_unshifted_le_card_edges :
    ¬ (∀ (n k α : ℕ) (H : TauCeti.UniformHypergraph k (Fin n)),
      1 ≤ k → k ≤ α → H.strongIndepNum ≤ α → α < n →
        (n.choose k : ℝ) / (α.choose k : ℝ) ≤ (#H.edges : ℝ)) := by
  intro h
  have hbad := h 4 2 2 TauCeti.UniformHypergraph.disjointPairsFin4
    (by decide) (by decide : 2 ≤ 2)
    TauCeti.UniformHypergraph.strongIndepNum_disjointPairsFin4.le (by decide)
  exact not_choose_div_choose_unshifted_le_disjointPairsFin4.2.2
    (by simpa [Fintype.card_fin] using hbad)

/-- Boundary sharpness remark at `α = Fintype.card (Fin 3) = 3`: on the empty `2`-uniform
hypergraph on `Fin 3`, `strongIndepNum = 3 ≤ 3` and there are `0` hyperedges, violating both
`((Fintype.card (Fin 3)).choose 2 : ℝ) / ((3 : ℕ).choose 2 : ℝ) ≤ 0` and the shifted ratio
`((Fintype.card (Fin 3)).choose 2 : ℝ) / ((3 + 1 : ℕ).choose 2 : ℝ) ≤ 0`. This shows why the
strict inequality `α < Fintype.card V` is required in
`choose_div_choose_le_card_edges_real_of_strongIndepNum_le`. -/
theorem not_choose_div_choose_le_empty_fin3_at_card :
    (TauCeti.UniformHypergraph.empty 2 (Fin 3)).strongIndepNum = 3 ∧
      ¬ (((Fintype.card (Fin 3)).choose 2 : ℝ) / ((3 : ℕ).choose 2 : ℝ) ≤
        (#(TauCeti.UniformHypergraph.empty 2 (Fin 3)).edges : ℝ)) ∧
      ¬ (((Fintype.card (Fin 3)).choose 2 : ℝ) / ((3 + 1 : ℕ).choose 2 : ℝ) ≤
        (#(TauCeti.UniformHypergraph.empty 2 (Fin 3)).edges : ℝ)) := by
  have hnum : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  have hden1 : (3 : ℕ).choose 2 = 3 := by decide
  have hden2 : (3 + 1 : ℕ).choose 2 = 6 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.UniformHypergraph.strongIndepNum_empty (by decide : 1 ≤ 2), Fintype.card_fin]
  · rw [TauCeti.UniformHypergraph.edges_empty, card_empty, hnum, hden1]
    norm_num
  · rw [TauCeti.UniformHypergraph.edges_empty, card_empty, hnum, hden2]
    norm_num

/-- Real-valued Katona–Nemetz–Simonovits covering lower bound: for any `k`-uniform hypergraph `H`
on a finite vertex type `V` with `1 ≤ k` and `H.strongIndepNum ≤ α < Fintype.card V`,
`((Fintype.card V).choose k : ℝ) / ((α + 1).choose k : ℝ) ≤ (#H.edges : ℝ)`. -/
theorem choose_div_choose_le_card_edges_real_of_strongIndepNum_le
    {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} {α : ℕ}
    (hk : 1 ≤ k) (hα : H.strongIndepNum ≤ α) (hαV : α < Fintype.card V) :
    ((Fintype.card V).choose k : ℝ) / ((α + 1).choose k : ℝ) ≤ (#H.edges : ℝ) := by
  have hpos_nat : 0 < (α + 1).choose k :=
    (TauCeti.UniformHypergraph.le_succ_and_choose_pos_of_strongIndepNum_le hk hα hαV).2
  have hpos : (0 : ℝ) < ((α + 1).choose k : ℝ) := by exact_mod_cast hpos_nat
  rw [div_le_iff₀ hpos]
  exact_mod_cast
    TauCeti.UniformHypergraph.choose_le_card_edges_mul_choose_of_strongIndepNum_le hk hα hαV

end HypergraphCoveringAndNotes

/-! ### 4. Uniform and Exact-Slice Hypergraph Reductions -/

section UniformHypergraphReduction

/-- The `k`-uniform hypergraph `{F ∈ ℱ : #F = k}` consisting of all `k`-element members of a
set-system `ℱ` (Section 2 of `arXiv:2103.14358v3`). -/
def exactSliceHypergraph {α : Type*} (k : ℕ) (ℱ : Finset (Finset α)) :
    TauCeti.UniformHypergraph k α where
  edges := ℱ.filter fun F ↦ #F = k
  edge_card _ hF := (mem_filter.mp hF).2

/-- Definitional unfolding of the hyperedge set of `exactSliceHypergraph`. -/
theorem exactSliceHypergraph_def {α : Type*} (k : ℕ) (ℱ : Finset (Finset α)) :
    (exactSliceHypergraph k ℱ).edges = ℱ.filter fun F ↦ #F = k := by
  unfold exactSliceHypergraph
  rfl

@[simp, grind =]
theorem mem_edges_exactSliceHypergraph_iff {α : Type*} {k : ℕ} {ℱ : Finset (Finset α)}
    {F : Finset α} :
    F ∈ (exactSliceHypergraph k ℱ).edges ↔ F ∈ ℱ ∧ #F = k := by
  simp [exactSliceHypergraph_def]

/-- Selecting only the `k`-element members of `ℱ` produces at most `#ℱ` hyperedges. -/
theorem card_edges_exactSliceHypergraph_le {α : Type*} (k : ℕ) (ℱ : Finset (Finset α)) :
    #(exactSliceHypergraph k ℱ).edges ≤ #ℱ := by
  rw [exactSliceHypergraph_def]
  exact card_filter_le _ _

/-- For any atomic set-system `ℱ` on a finite type `α` satisfying `HasEqualCardUnionExchange`
and any `1 ≤ k`, the exact `k`-slice hypergraph `exactSliceHypergraph k ℱ` has strong
independence number at most `k.choose 2`. -/
theorem strongIndepNum_exactSliceHypergraph_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    (exactSliceHypergraph k ℱ).strongIndepNum ≤ k.choose 2 := by
  rw [(exactSliceHypergraph k ℱ).strongIndepNum_le_iff hk]
  intro I hI
  by_contra! hlt
  obtain ⟨F, hF, hFI, hkF⟩ :=
    exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange hk hlt hatom hex
  have hFe : F ∈ (exactSliceHypergraph k ℱ).edges :=
    mem_edges_exactSliceHypergraph_iff.mpr ⟨hF, hkF⟩
  exact (TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI) F hFe hFI

/-- A `k`-uniform hypergraph extracted from a set-system `ℱ` on `α` by selecting one `k`-element
subset from each member `F ∈ ℱ` satisfying `k ≤ #F`. -/
noncomputable def uniformSliceHypergraph {α : Type*} [DecidableEq α] (k : ℕ)
    (ℱ : Finset (Finset α)) : TauCeti.UniformHypergraph k α where
  edges := (ℱ.filter fun F ↦ k ≤ #F).image fun F : Finset α ↦
    if h : k ≤ #F then (exists_subset_card_eq h).choose else ∅
  edge_card e he := by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp he
    have hkF : k ≤ #F := (mem_filter.mp hF).2
    simp only [hkF, ↓reduceDIte]
    exact (exists_subset_card_eq hkF).choose_spec.2

/-- Definitional unfolding of the hyperedge set of `uniformSliceHypergraph`. -/
theorem uniformSliceHypergraph_def {α : Type*} [DecidableEq α] (k : ℕ)
    (ℱ : Finset (Finset α)) :
    (uniformSliceHypergraph k ℱ).edges =
      (ℱ.filter fun F ↦ k ≤ #F).image fun F : Finset α ↦
        if h : k ≤ #F then (exists_subset_card_eq h).choose else ∅ := by
  rfl

/-- Selecting at most one `k`-element subset per member of `ℱ` produces at most `#ℱ` hyperedges. -/
theorem card_edges_uniformSliceHypergraph_le {α : Type*} [DecidableEq α] (k : ℕ)
    (ℱ : Finset (Finset α)) :
    #(uniformSliceHypergraph k ℱ).edges ≤ #ℱ := by
  rw [uniformSliceHypergraph_def]
  exact card_image_le.trans (card_filter_le _ _)

private lemma exists_mem_edges_uniformSliceHypergraph_subset {α : Type*} [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} {F : Finset α} (hF : F ∈ ℱ) (hkF : k ≤ #F) :
    ∃ e ∈ (uniformSliceHypergraph k ℱ).edges, e ⊆ F := by
  have hmem : F ∈ ℱ.filter (fun G ↦ k ≤ #G) := mem_filter.mpr ⟨hF, hkF⟩
  refine ⟨(exists_subset_card_eq hkF).choose, ?_, (exists_subset_card_eq hkF).choose_spec.1⟩
  rw [uniformSliceHypergraph_def]
  refine mem_image.mpr ⟨F, hmem, ?_⟩
  simp only [hkF, ↓reduceDIte]

/-- For any atomic set-system `ℱ` on a finite type `α` satisfying `HasEqualCardUnionExchange`
and any `1 ≤ k`, the extracted `k`-uniform hypergraph `uniformSliceHypergraph k ℱ` has strong
independence number at most `k.choose 2`. -/
theorem strongIndepNum_uniformSliceHypergraph_le_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    (uniformSliceHypergraph k ℱ).strongIndepNum ≤ k.choose 2 := by
  rw [(uniformSliceHypergraph k ℱ).strongIndepNum_le_iff hk]
  intro I hI
  by_contra! hlt
  obtain ⟨F, hF, hFI, hkF⟩ :=
    exists_mem_subset_card_eq_of_choose_two_lt_of_hasEqualCardUnionExchange hk hlt hatom hex
  obtain ⟨e, he, heF⟩ := exists_mem_edges_uniformSliceHypergraph_subset hF hkF.ge
  exact (TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI) e he (heF.trans hFI)

/-- For any atomic set-system `ℱ` on a finite type `α` satisfying weak exchange and any `1 ≤ k`,
the extracted `k`-uniform hypergraph `uniformSliceHypergraph k ℱ` has strong independence number at
most `k.choose 2`. -/
theorem strongIndepNum_uniformSliceHypergraph_le {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    (uniformSliceHypergraph k ℱ).strongIndepNum ≤ k.choose 2 :=
  strongIndepNum_uniformSliceHypergraph_le_of_hasEqualCardUnionExchange hk hatom
    hex.hasEqualCardUnionExchange

/-- Non-asymptotic binomial-ratio lower bound on `#ℱ` for atomic `HasEqualCardUnionExchange`
set-systems: if `1 ≤ k` and `k.choose 2 < Fintype.card α`, then
`((Fintype.card α).choose k : ℝ) / ((k.choose 2 + 1).choose k : ℝ) ≤ (#ℱ : ℝ)`. -/
theorem choose_div_choose_le_card_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    ((Fintype.card α).choose k : ℝ) / ((k.choose 2 + 1).choose k : ℝ) ≤ (#ℱ : ℝ) := by
  have hind := strongIndepNum_exactSliceHypergraph_le hk hatom hex
  have hcov := choose_div_choose_le_card_edges_real_of_strongIndepNum_le hk hind hn
  exact hcov.trans (Nat.cast_le.mpr (card_edges_exactSliceHypergraph_le k ℱ))

/-- Non-asymptotic binomial-ratio lower bound on `#ℱ` for atomic weak-exchange set-systems: if
`1 ≤ k` and `k.choose 2 < Fintype.card α`, then
`((Fintype.card α).choose k : ℝ) / ((k.choose 2 + 1).choose k : ℝ) ≤ (#ℱ : ℝ)`. -/
theorem choose_div_choose_le_card_of_hasWeakExchange {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    ((Fintype.card α).choose k : ℝ) / ((k.choose 2 + 1).choose k : ℝ) ≤ (#ℱ : ℝ) :=
  choose_div_choose_le_card_of_hasEqualCardUnionExchange hk hn hatom
    hex.hasEqualCardUnionExchange

/-- Non-asymptotic power-ratio lower bound on `#ℱ` for atomic `HasEqualCardUnionExchange`
set-systems: if `1 ≤ k` and `k.choose 2 < Fintype.card α`, then
`(((Fintype.card α - k : ℕ) : ℝ) / ((k.choose 2 + 1 : ℕ) : ℝ)) ^ k ≤ (#ℱ : ℝ)`. -/
theorem pow_div_le_card_of_hasEqualCardUnionExchange
    {α : Type*} [Fintype α] [DecidableEq α] {ℱ : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasEqualCardUnionExchange ℱ) :
    (((Fintype.card α - k : ℕ) : ℝ) / ((k.choose 2 + 1 : ℕ) : ℝ)) ^ k ≤ (#ℱ : ℝ) := by
  have hind := strongIndepNum_exactSliceHypergraph_le hk hatom hex
  have hpow := TauCeti.UniformHypergraph.pow_div_le_card_edges_of_strongIndepNum_le hk hind hn
  exact hpow.trans (Nat.cast_le.mpr (card_edges_exactSliceHypergraph_le k ℱ))

/-- Non-asymptotic power-ratio lower bound on `#ℱ` for atomic weak-exchange set-systems: if
`1 ≤ k` and `k.choose 2 < Fintype.card α`, then
`(((Fintype.card α - k : ℕ) : ℝ) / ((k.choose 2 + 1 : ℕ) : ℝ)) ^ k ≤ (#ℱ : ℝ)`. -/
theorem pow_div_le_card_of_hasWeakExchange {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hn : k.choose 2 < Fintype.card α)
    (hatom : IsAtomicFamily ℱ) (hex : HasWeakExchange ℱ) :
    (((Fintype.card α - k : ℕ) : ℝ) / ((k.choose 2 + 1 : ℕ) : ℝ)) ^ k ≤ (#ℱ : ℝ) :=
  pow_div_le_card_of_hasEqualCardUnionExchange hk hn hatom hex.hasEqualCardUnionExchange

end UniformHypergraphReduction

/-! ### 5. Asymptotic Cardinality Lower Bounds and Consequence for `aakMinCard` -/

section AsymptoticLowerBounds

/-- Strict numerical comparison `(1.42 : ℝ) * Real.log 2 < 2 * Real.exp (-1 / Real.sqrt 2)`
underlying the base-`2` exponent `1.42` in the weak-exchange size lower bound. -/
theorem mul_log_two_lt_two_mul_exp_neg_one_div_sqrt_two :
    (1.42 : ℝ) * Real.log 2 < 2 * Real.exp (-1 / Real.sqrt 2) := by
  have hsqrt : (250 / 177 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdiv : 1 / Real.sqrt 2 < (177 / 250 : ℝ) := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have hexp_up : Real.exp (177 / 250 : ℝ) < (2031 / 1000 : ℝ) := by
    have hb := Real.exp_bound' (x := (177 / 250 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by decide)
    refine hb.trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_lo : (1000 / 2031 : ℝ) < Real.exp (-1 / Real.sqrt 2) := by
    have hneg_lt : -(177 / 250 : ℝ) < -1 / Real.sqrt 2 := by
      rw [neg_div]
      linarith
    have hmono : Real.exp (-(177 / 250 : ℝ)) < Real.exp (-1 / Real.sqrt 2) :=
      Real.exp_lt_exp.mpr hneg_lt
    rw [Real.exp_neg] at hmono
    have hinv : (1000 / 2031 : ℝ) < (Real.exp (177 / 250 : ℝ))⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      exact hexp_up.trans_le (by norm_num)
    exact hinv.trans hmono
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

private noncomputable def optCoeff : ℝ :=
  Real.sqrt 2 * Real.exp (-1 / Real.sqrt 2)

private lemma optCoeff_pos : 0 < optCoeff := by
  dsimp only [optCoeff]
  positivity

private lemma optCoeff_lt_one : optCoeff < 1 := by
  dsimp only [optCoeff]
  have hsqrt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_lo : Real.sqrt 2 < 2 := by linarith
  have hneg : -1 / Real.sqrt 2 < -(1 / 2 : ℝ) := by
    rw [neg_div, neg_lt_neg_iff,
      one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact hsqrt_lo
  have hexp12 : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (x := (1 / 2 : ℝ)) (by norm_num)]
  have hexp_neg : Real.exp (-1 / Real.sqrt 2) < (2 / 3 : ℝ) := by
    have hlt := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_neg] at hlt
    have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ < (2 / 3 : ℝ) := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      exact lt_of_le_of_lt (by norm_num) hexp12
    exact hlt.trans hinv
  have hexp_pos : 0 ≤ Real.exp (-1 / Real.sqrt 2) := (Real.exp_pos _).le
  nlinarith

private lemma two_div_optCoeff_sq :
    2 / optCoeff ^ 2 = Real.exp (2 / Real.sqrt 2) := by
  dsimp only [optCoeff]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp_sq : Real.exp (-1 / Real.sqrt 2) ^ 2 = Real.exp (-2 / Real.sqrt 2) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [mul_pow, hsq2, hexp_sq, div_mul_eq_div_div, div_self (by norm_num : (2 : ℝ) ≠ 0),
    one_div, ← Real.exp_neg, neg_div, neg_neg]

private lemma optCoeff_mul_two_div_sqrt_two :
    optCoeff * (2 / Real.sqrt 2) = 2 * Real.exp (-1 / Real.sqrt 2) := by
  dsimp only [optCoeff]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]

private noncomputable def optSliceSize (n : ℕ) : ℕ :=
  ⌊optCoeff * Real.sqrt (n : ℝ)⌋₊

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
  refine (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_).comp tendsto_natCast_atTop_atTop
  refine ⟨max 0 (b ^ 2), fun x hx ↦ ?_⟩
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (Real.sqrt_nonneg x)
  · calc
      b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_max_le_right hx)

private lemma tendsto_inv_sqrt_natCast :
    Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  Filter.Tendsto.inv_tendsto_atTop tendsto_sqrt_natCast_atTop

private lemma tendsto_optSliceSize_div_sqrt :
    Filter.Tendsto (fun n : ℕ ↦ (optSliceSize n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds optCoeff) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ optCoeff - (Real.sqrt (n : ℝ))⁻¹)
      Filter.atTop (nhds optCoeff) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_sqrt_natCast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hlt : optCoeff * Real.sqrt (n : ℝ) - 1 ≤ (optSliceSize n : ℝ) :=
      (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le
    have hdiv := div_le_div_of_nonneg_right hlt hsqrt_pos.le
    rwa [sub_div, mul_div_cancel_right₀ _ hsqrt_pos.ne', one_div] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hle : (optSliceSize n : ℝ) ≤ optCoeff * Real.sqrt (n : ℝ) :=
      Nat.floor_le (mul_nonneg optCoeff_pos.le hsqrt_pos.le)
    exact (div_le_iff₀ hsqrt_pos).mpr hle

private lemma choose_two_add_one_le_sq_div_two {k : ℕ} (hk : 2 ≤ k) :
    ((k.choose 2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
  have h2 := two_mul_choose_two_cast k
  have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  linarith [sq ((k : ℝ) - 1)]

private noncomputable def approxBase (n : ℕ) : ℝ :=
  2 * ((n : ℝ) - (optSliceSize n : ℝ)) / (optSliceSize n : ℝ) ^ 2

private lemma tendsto_approxBase :
    Filter.Tendsto approxBase Filter.atTop (nhds (Real.exp (2 / Real.sqrt 2))) := by
  have hratio := tendsto_optSliceSize_div_sqrt
  have hk_div_n : Filter.Tendsto
      (fun n : ℕ ↦ (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using hratio.mul tendsto_inv_sqrt_natCast
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (1 - (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹))
      Filter.atTop (nhds 2) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hk_div_n).const_mul 2
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ ((optSliceSize n : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
      Filter.atTop (nhds (optCoeff ^ 2)) :=
    hratio.pow 2
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦
        2 * (1 - (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹) /
          ((optSliceSize n : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
      Filter.atTop (nhds (Real.exp (2 / Real.sqrt 2))) := by
    rw [← two_div_optCoeff_sq]
    exact hnum.div hden (pow_ne_zero 2 optCoeff_pos.ne')
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  dsimp only [approxBase]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hmul_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  have hterm :
      (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
        (optSliceSize n : ℝ) / (n : ℝ) := by
    rw [← div_eq_mul_inv, div_div, hmul_sqrt]
  rw [hterm, one_sub_div hn_pos.ne', div_pow, hsq, mul_div_assoc',
    div_div_div_cancel_right₀ hn_pos.ne']

private noncomputable def asympCoeff (n : ℕ) : ℝ :=
  (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * Real.log (approxBase n)

private lemma tendsto_asympCoeff :
    Filter.Tendsto asympCoeff Filter.atTop (nhds (2 * Real.exp (-1 / Real.sqrt 2))) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (approxBase n))
      Filter.atTop (nhds (2 / Real.sqrt 2)) := by
    have hcont : Filter.Tendsto (fun n : ℕ ↦ Real.log (approxBase n))
        Filter.atTop (nhds (Real.log (Real.exp (2 / Real.sqrt 2)))) :=
      (Real.continuousAt_log (Real.exp_pos (2 / Real.sqrt 2)).ne').tendsto.comp
        tendsto_approxBase
    rwa [Real.log_exp] at hcont
  rw [← optCoeff_mul_two_div_sqrt_two]
  exact tendsto_optSliceSize_div_sqrt.mul hlog

private lemma optCoeff_sq_lt_one : optCoeff ^ 2 < 1 := by
  rw [sq]
  calc
    optCoeff * optCoeff < optCoeff * 1 := mul_lt_mul_of_pos_left optCoeff_lt_one optCoeff_pos
    _ = optCoeff := mul_one optCoeff
    _ < 1 := optCoeff_lt_one

private lemma slice_bounds_of_ge {n : ℕ} (hn4 : 4 ≤ n)
    (hsq_ge : (2 : ℝ) / optCoeff ≤ Real.sqrt (n : ℝ)) :
    2 ≤ optSliceSize n ∧ optSliceSize n ≤ n ∧ (optSliceSize n).choose 2 < n := by
  have hn_pos_nat : 0 < n := Nat.zero_lt_of_lt hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hk2 : 2 ≤ optSliceSize n := by
    dsimp only [optSliceSize]
    exact Nat.le_floor ((div_le_iff₀' optCoeff_pos).mp hsq_ge)
  have hk_le_real : (optSliceSize n : ℝ) ≤ optCoeff * Real.sqrt (n : ℝ) :=
    Nat.floor_le (mul_nonneg optCoeff_pos.le hsqrt_pos.le)
  have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_of_lt hn4)
    rw [Real.sqrt_le_left hn_pos.le, sq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hn_pos.le
  have hk_lt_n_real : (optSliceSize n : ℝ) < (n : ℝ) := by
    calc
      (optSliceSize n : ℝ) ≤ optCoeff * Real.sqrt (n : ℝ) := hk_le_real
      _ < 1 * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_right optCoeff_lt_one hsqrt_pos
      _ = Real.sqrt (n : ℝ) := one_mul _
      _ ≤ (n : ℝ) := hsqrt_le_n
  have hk_le_n : optSliceSize n ≤ n := Nat.cast_le.mp hk_lt_n_real.le
  have hchoose_lt_n : (optSliceSize n).choose 2 < n := by
    have h1 := choose_two_add_one_le_sq_div_two hk2
    have hsq_lt : (optSliceSize n : ℝ) ^ 2 / 2 < (n : ℝ) := by
      calc
        (optSliceSize n : ℝ) ^ 2 / 2 ≤ (optSliceSize n : ℝ) ^ 2 :=
          div_le_self (sq_nonneg _) (by norm_num)
        _ ≤ (optCoeff * Real.sqrt (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_real 2
        _ = optCoeff ^ 2 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt hn_pos.le]
        _ < 1 * (n : ℝ) := mul_lt_mul_of_pos_right optCoeff_sq_lt_one hn_pos
        _ = (n : ℝ) := one_mul _
    exact Nat.lt_of_succ_lt (Nat.cast_lt.mp (h1.trans_lt hsq_lt))
  exact ⟨hk2, hk_le_n, hchoose_lt_n⟩

private lemma eventually_exp_asympCoeff_le_card :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasEqualCardUnionExchange ℱ →
        Real.exp (asympCoeff n * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) := by
  have hev_sqrt : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) / optCoeff ≤ Real.sqrt (n : ℝ) :=
    tendsto_sqrt_natCast_atTop.eventually_ge_atTop (2 / optCoeff)
  have hev_base : ∀ᶠ n : ℕ in Filter.atTop, 0 < approxBase n :=
    tendsto_approxBase.eventually (lt_mem_nhds (Real.exp_pos _))
  filter_upwards [Filter.eventually_ge_atTop 4, hev_sqrt, hev_base] with n hn4 hsq_ge hbase_pos
    ℱ hatom hex
  obtain ⟨hk2, hk_le_n, hchoose_lt_n⟩ := slice_bounds_of_ge hn4 hsq_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn4)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpow_card :
      (((n - optSliceSize n : ℕ) : ℝ) / (((optSliceSize n).choose 2 + 1 : ℕ) : ℝ)) ^
        optSliceSize n ≤ (#ℱ : ℝ) := by
    have h := pow_div_le_card_of_hasEqualCardUnionExchange (Nat.one_le_of_lt hk2)
      (by rwa [Fintype.card_fin]) hatom hex
    rwa [Fintype.card_fin] at h
  have hbase_le_frac :
      approxBase n ≤
        ((n - optSliceSize n : ℕ) : ℝ) / (((optSliceSize n).choose 2 + 1 : ℕ) : ℝ) := by
    dsimp only [approxBase]
    rw [Nat.cast_sub hk_le_n]
    have hnum_nonneg : 0 ≤ (n : ℝ) - (optSliceSize n : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr hk_le_n)
    have hden_pos : (0 : ℝ) < (((optSliceSize n).choose 2 + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have hden_le := choose_two_add_one_le_sq_div_two hk2
    have hrewrite :
        2 * ((n : ℝ) - (optSliceSize n : ℝ)) / (optSliceSize n : ℝ) ^ 2 =
          ((n : ℝ) - (optSliceSize n : ℝ)) / ((optSliceSize n : ℝ) ^ 2 / 2) := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [hrewrite]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hexp_eq :
      Real.exp (asympCoeff n * Real.sqrt (n : ℝ)) = approxBase n ^ optSliceSize n := by
    dsimp only [asympCoeff]
    have hexp_arg :
        (optSliceSize n : ℝ) / Real.sqrt (n : ℝ) * Real.log (approxBase n) * Real.sqrt (n : ℝ) =
          (optSliceSize n : ℝ) * Real.log (approxBase n) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hsqrt_pos.ne']
    rw [hexp_arg, Real.exp_nat_mul, Real.exp_log hbase_pos]
  rw [hexp_eq]
  exact (pow_le_pow_left₀ hbase_pos.le hbase_le_frac (optSliceSize n)).trans hpow_card

/-- Explicit `o(1)` sequence form of the size lower bound under `HasEqualCardUnionExchange`:
there exist `o₁, o₂ : ℕ → ℝ` tending to `0` such that eventually every atomic set-system `ℱ` on
`Fin n` with `HasEqualCardUnionExchange` satisfies
`Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) + o₁ n) * Real.sqrt n) ≤ (#ℱ : ℝ)` and
`≥ (2 : ℝ) ^ ((1.42 + o₂ n) * Real.sqrt n)`. -/
theorem exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasEqualCardUnionExchange :
    ∃ o₁ o₂ : ℕ → ℝ,
      Filter.Tendsto o₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto o₂ Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
        IsAtomicFamily ℱ → HasEqualCardUnionExchange ℱ →
          Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) + o₁ n) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) ∧
          Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) + o₁ n) * Real.sqrt (n : ℝ)) ≥
            (2 : ℝ) ^ ((1.42 + o₂ n) * Real.sqrt (n : ℝ)) := by
  let c₀ : ℝ := 2 * Real.exp (-1 / Real.sqrt 2)
  let o₁ : ℕ → ℝ := fun n ↦ asympCoeff n - c₀
  let o₂ : ℕ → ℝ := fun n ↦ o₁ n / Real.log 2
  have ho₁ : Filter.Tendsto o₁ Filter.atTop (nhds 0) := by
    simpa [o₁, c₀] using tendsto_asympCoeff.sub_const c₀
  have ho₂ : Filter.Tendsto o₂ Filter.atTop (nhds 0) := by
    simpa [o₂] using ho₁.div_const (Real.log 2)
  refine ⟨o₁, o₂, ho₁, ho₂, ?_⟩
  filter_upwards [eventually_exp_asympCoeff_le_card] with n hn ℱ hatom hex
  have hsum : c₀ + o₁ n = asympCoeff n := add_sub_cancel c₀ (asympCoeff n)
  refine ⟨?_, ?_⟩
  · simpa [c₀, hsum] using hn ℱ hatom hex
  · rw [ge_iff_le, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlin : Real.log 2 * ((1.42 + o₂ n) * Real.sqrt (n : ℝ)) =
        (1.42 * Real.log 2 + o₁ n) * Real.sqrt (n : ℝ) := by
      dsimp only [o₂]
      field_simp [hlog_ne]
    rw [hlin]
    exact mul_le_mul_of_nonneg_right
      (by linarith [mul_log_two_lt_two_mul_exp_neg_one_div_sqrt_two])
      (Real.sqrt_nonneg _)

/-- Explicit `o(1)` sequence form of the weak-exchange size lower bound. -/
theorem exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasWeakExchange :
    ∃ o₁ o₂ : ℕ → ℝ,
      Filter.Tendsto o₁ Filter.atTop (nhds 0) ∧
      Filter.Tendsto o₂ Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
        IsAtomicFamily ℱ → HasWeakExchange ℱ →
          Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) + o₁ n) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) ∧
          Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) + o₁ n) * Real.sqrt (n : ℝ)) ≥
            (2 : ℝ) ^ ((1.42 + o₂ n) * Real.sqrt (n : ℝ)) := by
  obtain ⟨o₁, o₂, ho₁, ho₂, hev⟩ :=
    exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasEqualCardUnionExchange
  refine ⟨o₁, o₂, ho₁, ho₂, ?_⟩
  filter_upwards [hev] with n hn ℱ hatom hex
  exact hn ℱ hatom hex.hasEqualCardUnionExchange

/-- Universal `ε`-form of the size lower bound under `HasEqualCardUnionExchange`: for every
`ε > 0`, eventually every atomic set-system `ℱ` on `Fin n` with `HasEqualCardUnionExchange` has
cardinality at least `Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt n)`. -/
theorem eventually_exp_mul_sqrt_le_card_of_hasEqualCardUnionExchange (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasEqualCardUnionExchange ℱ →
        Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) := by
  have hev_gt : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.exp (-1 / Real.sqrt 2) - ε < asympCoeff n :=
    tendsto_asympCoeff.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev_gt, eventually_exp_asympCoeff_le_card] with n hgt hcard ℱ hatom hex
  have hexp_le :
      Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt (n : ℝ)) ≤
        Real.exp (asympCoeff n * Real.sqrt (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgt.le (Real.sqrt_nonneg _))
  exact hexp_le.trans (hcard ℱ hatom hex)

/-- Universal `ε`-form of the weak-exchange size lower bound. -/
theorem eventually_exp_mul_sqrt_le_card_of_hasWeakExchange (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasWeakExchange ℱ →
        Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) := by
  filter_upwards [eventually_exp_mul_sqrt_le_card_of_hasEqualCardUnionExchange ε hε] with
    n hn ℱ hatom hex
  exact hn ℱ hatom hex.hasEqualCardUnionExchange

/-- Unconditional base-`2` exponential lower bound under `HasEqualCardUnionExchange`: eventually
every atomic set-system `ℱ` on `Fin n` with `HasEqualCardUnionExchange` obeys
`(2 : ℝ) ^ (1.42 * Real.sqrt n) ≤ (#ℱ : ℝ)`. -/
theorem eventually_two_rpow_mul_sqrt_le_card_of_hasEqualCardUnionExchange :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasEqualCardUnionExchange ℱ →
        (2 : ℝ) ^ ((1.42 : ℝ) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) := by
  let ε : ℝ := 2 * Real.exp (-1 / Real.sqrt 2) - (1.42 : ℝ) * Real.log 2
  have hε : 0 < ε := sub_pos.mpr mul_log_two_lt_two_mul_exp_neg_one_div_sqrt_two
  filter_upwards [eventually_exp_mul_sqrt_le_card_of_hasEqualCardUnionExchange ε hε] with
    n hn ℱ hatom hex
  have hrpow : (2 : ℝ) ^ ((1.42 : ℝ) * Real.sqrt (n : ℝ)) =
      Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [ε]
    ring
  rw [hrpow]
  exact hn ℱ hatom hex

/-- Unconditional base-`2` exponential lower bound on weak-exchange families. -/
theorem eventually_two_rpow_mul_sqrt_le_card_of_hasWeakExchange :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ → HasWeakExchange ℱ →
        (2 : ℝ) ^ ((1.42 : ℝ) * Real.sqrt (n : ℝ)) ≤ (#ℱ : ℝ) := by
  filter_upwards [eventually_two_rpow_mul_sqrt_le_card_of_hasEqualCardUnionExchange] with
    n hn ℱ hatom hex
  exact hn ℱ hatom hex.hasEqualCardUnionExchange

/-- Universal `ε`-form of the subexponential lower bound on `aakMinCard`: for every `ε > 0`,
eventually `Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt n) ≤ (aakMinCard n : ℝ)`. -/
theorem eventually_exp_mul_sqrt_le_aakMinCard (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((2 * Real.exp (-1 / Real.sqrt 2) - ε) * Real.sqrt (n : ℝ)) ≤
        (aakMinCard n : ℝ) := by
  filter_upwards [eventually_exp_mul_sqrt_le_card_of_hasWeakExchange ε hε] with n hn
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAAKSystem_card_eq_aakMinCard n
  simpa [hcard] using hn ℱ hℱ.isAtomicFamily hℱ.hasWeakExchange

/-- Unconditional `(2 : ℝ) ^ (1.42 * Real.sqrt n)` lower bound on `aakMinCard`. -/
theorem eventually_two_rpow_mul_sqrt_le_aakMinCard :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((1.42 : ℝ) * Real.sqrt (n : ℝ)) ≤ (aakMinCard n : ℝ) := by
  filter_upwards [eventually_two_rpow_mul_sqrt_le_card_of_hasWeakExchange] with n hn
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAAKSystem_card_eq_aakMinCard n
  simpa [hcard] using hn ℱ hℱ.isAtomicFamily hℱ.hasWeakExchange

/-- Explicit `o(1)` sequence form of the lower bound on `aakMinCard`: there exists a sequence
`o : ℕ → ℝ` tending to `0` such that eventually
`(2 : ℝ) ^ ((1.42 + o n) * Real.sqrt n) ≤ (aakMinCard n : ℝ)`. -/
theorem exists_tendsto_zero_two_rpow_le_aakMinCard :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (2 : ℝ) ^ ((1.42 + o n) * Real.sqrt (n : ℝ)) ≤ (aakMinCard n : ℝ) := by
  obtain ⟨o₁, o₂, -, ho₂, hev⟩ :=
    exists_tendsto_zero_exp_and_two_rpow_le_card_of_hasWeakExchange
  refine ⟨o₂, ho₂, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isAAKSystem_card_eq_aakMinCard n
  obtain ⟨hcard_le, hrpow_le⟩ := hn ℱ hℱ.isAtomicFamily hℱ.hasWeakExchange
  exact hrpow_le.le.trans (by simpa [hcard] using hcard_le)

end AsymptoticLowerBounds

end Papers.arxiv_2103_14358
