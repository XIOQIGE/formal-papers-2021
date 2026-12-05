module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Siew, Kun Guo, Desmond Cai, Lingxiang
   Li, Tony Q. S. Quek, "Let's Share VMs: Optimal Placement and Pricing across Base Stations in
   MEC Systems", arXiv:2101.06129 (v1), https://arxiv.org/abs/2101.06129. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06129.PuffMechanism

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired 4-Competitiveness of `PUFF`

Formalizes the repaired 4-competitiveness theorem of the `PUFF` auction mechanism against the
two-winner benchmark `bsOptRevTwo` under unit VM requests `r i = 1`, nonnegative valuations, and
supply floor `2 ≤ v`, for both uniform independent coin-flip partitions (`puffExpectedRevCoin`)
and uniform equal-size partitions (`puffExpectedRevEqual`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_06129.four_competitive_puff_coin`: repaired 4-competitiveness under
  uniform coin-flip partitioning (`bsOptRevTwo U r u v / 4 ≤ puffExpectedRevCoin U r u v`).
- `Papers.arxiv_2101_06129.four_competitive_puff_equal`: repaired 4-competitiveness under
  uniform equal-size partitioning (`bsOptRevTwo U r u v / 4 ≤ puffExpectedRevEqual U r u v`).
- `Papers.arxiv_2101_06129.quarter_le_puffExpectedRevCoin_div`: ratio form under uniform
  coin-flip partitioning (`1 / 4 ≤ puffExpectedRevCoin U r u v / bsOptRevTwo U r u v`).
- `Papers.arxiv_2101_06129.quarter_le_puffExpectedRevEqual_div`: ratio form under uniform
  equal-size partitioning (`1 / 4 ≤ puffExpectedRevEqual U r u v / bsOptRevTwo U r u v`).
- `Papers.arxiv_2101_06129.unitReqUserCount`, `Papers.arxiv_2101_06129.unitReqVal`,
  `Papers.arxiv_2101_06129.unitReqVal_apply`,
  `Papers.arxiv_2101_06129.unitReqMECNetwork`,
  `Papers.arxiv_2101_06129.unitReqMECNetwork_val`,
  `Papers.arxiv_2101_06129.unitReqMECNetwork_req`,
  `Papers.arxiv_2101_06129.unitReqMECNetwork_four_competitive_witness`: concrete unit-request
  `MECNetwork` witness jointly instantiating all hypotheses of `four_competitive_puff_coin`,
  `four_competitive_puff_equal`, and `puff_dsic_*` with strictly positive benchmark.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Subsection V-C):
  - Theorem 6 (`Rev / OptRev^{\ge 2} \ge 1/4` when `r_{k,i} = 1`): `four_competitive_puff_coin`,
    `four_competitive_puff_equal`.

## Formalization Notes

- Theorem 6 in `arXiv:2101.06129v1` omits the supply floor `v \ge 2` (when `v = 1` and excess
  demand holds, `\lfloor v / 2 \rfloor = 0` yields zero `PUFF` revenue) and uses a reversed
  expectation inequality on `\min(\lfloor v/2 \rfloor, \cdot)` in inequality `(c)`; restricting to
  a bounded witness subset `W₀` of size `\min(|U^*|, v)` yields the repaired bound under `v \ge 2`
  for both coin-flip and equal-size partitions.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

section Competitiveness

variable {ι : Type*}

private lemma card_inter_add_card_sdiff [DecidableEq ι] (W₀ S₁ : Finset ι) :
    (W₀ ∩ S₁).card + (W₀ \ S₁).card = W₀.card := by
  have h := Finset.card_sdiff_add_card_inter W₀ S₁
  omega

private lemma mul_le_sub_one_mul_min {a b M : ℕ} (hab : a + b = M) :
    a * b ≤ (M - 1) * min a b := by
  by_cases h0 : min a b = 0
  · rw [h0, mul_zero]
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb <;> omega
  · have h1 : 1 ≤ min a b := Nat.pos_of_ne_zero h0
    rcases le_total a b with h | h
    · have hb : b ≤ M - 1 := by omega
      rw [min_eq_left h]
      calc a * b ≤ a * (M - 1) := Nat.mul_le_mul_left a hb
        _ = (M - 1) * a := Nat.mul_comm a (M - 1)
    · have ha : a ≤ M - 1 := by omega
      rw [min_eq_right h]
      exact Nat.mul_le_mul_right b ha

private lemma mul_choose_pred (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      rw [Nat.choose_succ_succ, mul_add, ih k]
      cases k with
      | zero => simp; ring
      | succ j =>
          have ihj := ih j
          rw [Nat.choose_succ_succ] at ihj ⊢
          rw [Nat.add_mul (j + 1) 1 _, one_mul, ihj]
          ring

private lemma mul_sub_mul_choose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    k * (n - k) * n.choose k = n * (n - 1) * (n - 2).choose (k - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have h1 := mul_choose_pred (n' + 1) k'
  have hnk : n' + 2 - (k' + 1) = n' - k' + 1 := by omega
  have h2_symm1 : (n' + 1).choose k' = (n' + 1).choose (n' - k' + 1) := by
    rw [← Nat.choose_symm (by omega : k' ≤ n' + 1)]
    congr 1
    omega
  have h2_symm2 : n'.choose k' = n'.choose (n' - k') :=
    (Nat.choose_symm (by omega : k' ≤ n')).symm
  have h2 := mul_choose_pred n' (n' - k')
  rw [hnk]
  calc (k' + 1) * (n' - k' + 1) * (n' + 2).choose (k' + 1)
      = (n' - k' + 1) * ((k' + 1) * (n' + 2).choose (k' + 1)) := by ring
    _ = (n' - k' + 1) * ((n' + 2) * (n' + 1).choose k') := by rw [h1]
    _ = (n' + 2) * ((n' - k' + 1) * (n' + 1).choose (n' - k' + 1)) := by rw [h2_symm1]; ring
    _ = (n' + 2) * ((n' + 1) * n'.choose (n' - k')) := by rw [h2]
    _ = (n' + 2) * (n' + 2 - 1) * (n' + 2 - 2).choose k' := by rw [← h2_symm2]; simp; ring

private lemma choose_le_four_mul_choose_pred {n : ℕ} (hn : 2 ≤ n) :
    n.choose (n / 2) ≤ 4 * (n - 2).choose (n / 2 - 1) := by
  let k := n / 2
  have hk1 : 1 ≤ k := by omega
  have hid := mul_sub_mul_choose hk1 (by omega : k + 1 ≤ n)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hk1
  have hquad : n * (n - 1) ≤ 4 * k * (n - k) := by
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have h1 : n = 2 * q + 2 := by omega
      have h2 : n - 1 = 2 * q + 1 := by omega
      have h3 : n - k = q + 1 := by omega
      rw [h2, h3, h1, hq]
      nlinarith
    · have h1 : n = 2 * q + 3 := by omega
      have h2 : n - 1 = 2 * q + 2 := by omega
      have h3 : n - k = q + 2 := by omega
      rw [h2, h3, h1, hq]
      nlinarith
  have hpos : 0 < n * (n - 1) :=
    Nat.mul_pos (lt_of_lt_of_le (by decide) hn) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hn))
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc n * (n - 1) * n.choose k ≤ 4 * k * (n - k) * n.choose k := Nat.mul_le_mul_right _ hquad
    _ = 4 * (k * (n - k) * n.choose k) := by ring
    _ = 4 * (n * (n - 1) * (n - 2).choose (k - 1)) := by rw [hid]
    _ = n * (n - 1) * (4 * (n - 2).choose (k - 1)) := by ring

private lemma card_inter_mul_sdiff_eq_sum_offDiag [DecidableEq ι] (W₀ S₁ : Finset ι) :
    (W₀ ∩ S₁).card * (W₀ \ S₁).card =
      ∑ p ∈ W₀.offDiag, if p.1 ∈ S₁ ∧ p.2 ∉ S₁ then 1 else 0 := by
  rw [← Finset.card_product, ← Finset.card_filter]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_offDiag]
  exact ⟨fun ⟨⟨hxW, hxS⟩, ⟨hyW, hyS⟩⟩ ↦ ⟨⟨hxW, hyW, fun h ↦ hyS (h ▸ hxS)⟩, hxS, hyS⟩,
    fun ⟨⟨hxW, hyW, _⟩, hxS, hyS⟩ ↦ ⟨⟨hxW, hxS⟩, ⟨hyW, hyS⟩⟩⟩

private lemma card_filter_mem_notMem_eq [DecidableEq ι] (ℱ 𝒢 : Finset (Finset ι)) (x : ι)
    (h_erase : ∀ S₁ ∈ ℱ, x ∈ S₁ → S₁.erase x ∈ 𝒢)
    (h_insert : ∀ T ∈ 𝒢, insert x T ∈ ℱ ∧ x ∉ T) :
    (ℱ.filter (fun S₁ ↦ x ∈ S₁)).card = 𝒢.card := by
  refine Finset.card_bij' (fun S₁ _ ↦ S₁.erase x) (fun T _ ↦ insert x T) ?_ ?_ ?_ ?_
  · intro S₁ hS₁; rw [Finset.mem_filter] at hS₁; exact h_erase S₁ hS₁.1 hS₁.2
  · intro T hT; rw [Finset.mem_filter]; exact ⟨(h_insert T hT).1, Finset.mem_insert_self x T⟩
  · exact fun S₁ hS₁ ↦ Finset.insert_erase (Finset.mem_filter.mp hS₁).2
  · exact fun T hT ↦ Finset.erase_insert (h_insert T hT).2

private lemma card_sdiff_pair_eq [DecidableEq ι] {U : Finset ι} {x y : ι}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) : (U \ {x, y}).card = U.card - 2 := by
  have hsub : ({x, y} : Finset ι) ⊆ U := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy]

private lemma card_powerset_mem_notMem [DecidableEq ι] {U : Finset ι} {x y : ι}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (U.powerset.filter (fun S₁ ↦ x ∈ S₁ ∧ y ∉ S₁)).card = 2 ^ (U.card - 2) := by
  have hfilter : U.powerset.filter (fun S₁ ↦ x ∈ S₁ ∧ y ∉ S₁) =
      (U.powerset.filter (fun S₁ ↦ y ∉ S₁)).filter (fun S₁ ↦ x ∈ S₁) := by
    ext S₁; simp only [Finset.mem_filter]; tauto
  rw [hfilter, card_filter_mem_notMem_eq _ ((U \ {x, y}).powerset) x ?_ ?_,
    Finset.card_powerset, card_sdiff_pair_eq hx hy hxy]
  · intro S₁ hS₁ hxS₁
    rw [Finset.mem_filter, Finset.mem_powerset] at hS₁
    rw [Finset.mem_powerset]
    intro z hz
    rw [Finset.mem_erase] at hz
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hS₁.1 hz.2, fun h ↦ h.elim (fun h1 ↦ hz.1 h1) (fun h2 ↦ hS₁.2 (h2 ▸ hz.2))⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hxT : x ∉ T := fun h ↦ by simpa using (Finset.mem_sdiff.mp (hT h)).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hT.trans Finset.sdiff_subset⟩, ?_⟩, hxT⟩
    intro hy_ins
    rcases Finset.mem_insert.mp hy_ins with rfl | hyT
    · exact hxy rfl
    · exact (Finset.mem_sdiff.mp (hT hyT)).2 (by simp)

private lemma card_powersetCard_mem_notMem [DecidableEq ι] {U : Finset ι} {k : ℕ}
    (hk : 1 ≤ k) {x y : ι} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ((U.powersetCard k).filter (fun S₁ ↦ x ∈ S₁ ∧ y ∉ S₁)).card =
      (U.card - 2).choose (k - 1) := by
  have hfilter : (U.powersetCard k).filter (fun S₁ ↦ x ∈ S₁ ∧ y ∉ S₁) =
      ((U.powersetCard k).filter (fun S₁ ↦ y ∉ S₁)).filter (fun S₁ ↦ x ∈ S₁) := by
    ext S₁; simp only [Finset.mem_filter]; tauto
  rw [hfilter, card_filter_mem_notMem_eq _ ((U \ {x, y}).powersetCard (k - 1)) x ?_ ?_,
    Finset.card_powersetCard, card_sdiff_pair_eq hx hy hxy]
  · intro S₁ hS₁ hxS₁
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS₁
    rw [Finset.mem_powersetCard]
    refine ⟨fun z hz ↦ ?_, by rw [Finset.card_erase_of_mem hxS₁, hS₁.1.2]⟩
    rw [Finset.mem_erase] at hz
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hS₁.1.1 hz.2, fun h ↦ h.elim (fun h1 ↦ hz.1 h1) (fun h2 ↦ hS₁.2 (h2 ▸ hz.2))⟩
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hxT : x ∉ T := fun h ↦ by simpa using (Finset.mem_sdiff.mp (hT.1 h)).2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hT.1.trans Finset.sdiff_subset⟩,
      by rw [Finset.card_insert_of_notMem hxT, hT.2]; omega⟩, ?_⟩, hxT⟩
    intro hy_ins
    rcases Finset.mem_insert.mp hy_ins with rfl | hyT
    · exact hxy rfl
    · exact (Finset.mem_sdiff.mp (hT.1 hyT)).2 (by simp)

private lemma mul_le_sum_min_of_offDiag_const [DecidableEq ι] {W₀ : Finset ι}
    (ℱ : Finset (Finset ι)) (hM : 2 ≤ W₀.card) (C : ℕ)
    (hconst : ∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y →
      (ℱ.filter (fun S₁ ↦ x ∈ S₁ ∧ y ∉ S₁)).card = C) :
    W₀.card * C ≤ ∑ S₁ ∈ ℱ, min (W₀ ∩ S₁).card (W₀ \ S₁).card := by
  let M := W₀.card
  have hprod : ∑ S₁ ∈ ℱ, (W₀ ∩ S₁).card * (W₀ \ S₁).card = M * (M - 1) * C := by
    simp_rw [card_inter_mul_sdiff_eq_sum_offDiag]
    rw [Finset.sum_comm]
    have hsum_c : ∀ p ∈ W₀.offDiag, (∑ S₁ ∈ ℱ, if p.1 ∈ S₁ ∧ p.2 ∉ S₁ then 1 else 0) = C := by
      intro ⟨x, y⟩ hp
      rw [Finset.mem_offDiag] at hp
      rw [← Finset.card_filter]
      exact hconst x hp.1 y hp.2.1 hp.2.2
    rw [Finset.sum_congr rfl hsum_c, Finset.sum_const, smul_eq_mul, Finset.offDiag_card]
    have hsq : M * M - M = M * (M - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    change (M * M - M) * C = M * (M - 1) * C
    rw [hsq]
  have hle : M * (M - 1) * C ≤ (M - 1) * ∑ S₁ ∈ ℱ, min (W₀ ∩ S₁).card (W₀ \ S₁).card := by
    rw [← hprod, Finset.mul_sum]
    exact Finset.sum_le_sum fun S₁ _ ↦ mul_le_sub_one_mul_min (card_inter_add_card_sdiff W₀ S₁)
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < M - 1)
  calc M * C * (M - 1) = M * (M - 1) * C := by ring
    _ ≤ (M - 1) * ∑ S₁ ∈ ℱ, min (W₀ ∩ S₁).card (W₀ \ S₁).card := hle
    _ = (∑ S₁ ∈ ℱ, min (W₀ ∩ S₁).card (W₀ \ S₁).card) * (M - 1) := by ring

private lemma sum_min_coin_ge [DecidableEq ι] {U W₀ : Finset ι} (hW₀ : W₀ ⊆ U)
    (hM : 2 ≤ W₀.card) : W₀.card * 2 ^ (U.card - 2) ≤
      ∑ S₁ ∈ U.powerset, min (W₀ ∩ S₁).card (W₀ \ S₁).card :=
  mul_le_sum_min_of_offDiag_const U.powerset hM (2 ^ (U.card - 2))
    fun _ hx _ hy hxy ↦ card_powerset_mem_notMem (hW₀ hx) (hW₀ hy) hxy

private lemma sum_min_equal_ge [DecidableEq ι] {U W₀ : Finset ι} (hW₀ : W₀ ⊆ U)
    (hM : 2 ≤ W₀.card) : W₀.card * U.card.choose (U.card / 2) ≤
      4 * ∑ S₁ ∈ U.powersetCard (U.card / 2), min (W₀ ∩ S₁).card (W₀ \ S₁).card := by
  let M := W₀.card
  let k := U.card / 2
  have hn : 2 ≤ U.card := hM.trans (Finset.card_le_card hW₀)
  have hchoose : M * (U.card - 2).choose (k - 1) ≤
      ∑ S₁ ∈ U.powersetCard k, min (W₀ ∩ S₁).card (W₀ \ S₁).card :=
    mul_le_sum_min_of_offDiag_const (U.powersetCard k) hM ((U.card - 2).choose (k - 1))
      fun _ hx _ hy hxy ↦ card_powersetCard_mem_notMem (by omega) (hW₀ hx) (hW₀ hy) hxy
  calc M * U.card.choose k ≤ M * (4 * (U.card - 2).choose (k - 1)) :=
        Nat.mul_le_mul_left M (choose_le_four_mul_choose_pred hn)
    _ = 4 * (M * (U.card - 2).choose (k - 1)) := by ring
    _ ≤ 4 * ∑ S₁ ∈ U.powersetCard k, min (W₀ ∩ S₁).card (W₀ \ S₁).card :=
        Nat.mul_le_mul_left 4 hchoose

private lemma bsDemand_unitReq_eq_card {S : Finset ι} {r : ι → ℕ}
    (hr : ∀ i ∈ S, r i = 1) (u : ι → ℝ) (p : ℝ) :
    bsDemand S r u p = ((@Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) S).card : ℝ) := by
  classical
  rw [bsDemand_def, ← Finset.sum_filter]
  have h1 : ∀ i ∈ S.filter (fun i ↦ p ≤ u i), (r i : ℝ) = 1 :=
    fun i hi ↦ by rw [hr i (Finset.filter_subset _ S hi), Nat.cast_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma price_mul_min_le_puffRevenueOnSplit [DecidableEq ι] (U : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} {p : ℝ} (hp : 0 ≤ p) {W₀ : Finset ι} (hW₀U : W₀ ⊆ U)
    (hW₀_acc : ∀ i ∈ W₀, p ≤ u i) (hW₀_card : W₀.card ≤ v)
    {S₁ : Finset ι} (hS₁ : S₁ ⊆ U) :
    p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) ≤
      puffRevenueOnSplit U r u v S₁ := by
  classical
  let c₁ := puffCap₁ U r v
  let c₂ := puffCap₂ U r v
  have hr₁ : ∀ i ∈ S₁, r i = 1 := fun i hi ↦ hr i (hS₁ hi)
  have hr₂ : ∀ i ∈ U \ S₁, r i = 1 := fun i hi ↦ hr i (Finset.sdiff_subset hi)
  have hu₁ : ∀ i ∈ S₁, 0 ≤ u i := fun i hi ↦ hu i (hS₁ hi)
  have hu₂ : ∀ i ∈ U \ S₁, 0 ≤ u i := fun i hi ↦ hu i (Finset.sdiff_subset hi)
  have hcard₁ : ((W₀ ∩ S₁).card : ℝ) ≤ bsDemand S₁ r u p := by
    rw [bsDemand_unitReq_eq_card hr₁ u p, Nat.cast_le]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp hi).2, hW₀_acc i (Finset.mem_inter.mp hi).1⟩
  have hcard₂ : ((W₀ \ S₁).card : ℝ) ≤ bsDemand (U \ S₁) r u p := by
    rw [bsDemand_unitReq_eq_card hr₂ u p, Nat.cast_le]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hW₀U (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩,
        hW₀_acc i (Finset.mem_sdiff.mp hi).1⟩
  have hmin_nat : min (W₀ ∩ S₁).card (W₀ \ S₁).card ≤ c₁ := by
    have hsum := card_inter_add_card_sdiff W₀ S₁
    have hhalf : min (W₀ ∩ S₁).card (W₀ \ S₁).card ≤ W₀.card / 2 := by omega
    have hhalf_v : W₀.card / 2 ≤ v / 2 := Nat.div_le_div_right hW₀_card
    change min (W₀ ∩ S₁).card (W₀ \ S₁).card ≤ puffCap₁ U r v
    rw [puffCap₁_def]
    split_ifs <;> omega
  have hle_opa₁ : p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) ≤ opaRevenue S₁ r u c₁ :=
    calc p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ)
        ≤ p * min (bsDemand S₁ r u p) (c₁ : ℝ) := mul_le_mul_of_nonneg_left
            (le_min (le_trans (Nat.cast_le.mpr (min_le_left _ _)) hcard₁)
              (Nat.cast_le.mpr hmin_nat)) hp
      _ = bsRevenue S₁ r u c₁ p := (bsRevenue_def S₁ r u c₁ p).symm
      _ ≤ bsOptRev S₁ r u c₁ := bsRevenue_le_bsOptRev S₁ r u c₁ p
      _ = opaRevenue S₁ r u c₁ := (opaRevenue_eq_bsOptRev S₁ r hu₁ c₁).symm
  have hle_opa₂ : p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) ≤
      opaRevenue (U \ S₁) r u c₂ :=
    calc p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ)
        ≤ p * min (bsDemand (U \ S₁) r u p) (c₂ : ℝ) := mul_le_mul_of_nonneg_left
            (le_min (le_trans (Nat.cast_le.mpr (min_le_right _ _)) hcard₂)
              (Nat.cast_le.mpr (hmin_nat.trans (puffCap₁_le_puffCap₂ U r v)))) hp
      _ = bsRevenue (U \ S₁) r u c₂ p := (bsRevenue_def (U \ S₁) r u c₂ p).symm
      _ ≤ bsOptRev (U \ S₁) r u c₂ := bsRevenue_le_bsOptRev (U \ S₁) r u c₂ p
      _ = opaRevenue (U \ S₁) r u c₂ := (opaRevenue_eq_bsOptRev (U \ S₁) r hu₂ c₂).symm
  exact (le_min hle_opa₁ hle_opa₂).trans (min_le_puffRevenueOnSplit U r hu v hS₁)

private lemma exists_witness_subset_of_bsOptRevTwo_pos (U : Finset ι)
    (r : ι → ℕ) (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} (hv : 2 ≤ v) (hpos : 0 < bsOptRevTwo U r u v) :
    ∃ p : ℝ, 0 ≤ p ∧ ∃ W₀ : Finset ι, W₀ ⊆ U ∧ 2 ≤ W₀.card ∧ W₀.card ≤ v ∧
      (∀ i ∈ W₀, p ≤ u i) ∧ bsOptRevTwo U r u v = p * (W₀.card : ℝ) := by
  classical
  rw [bsOptRevTwo_def] at hpos
  split_ifs at hpos with hne
  · obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup' hne (bsRevenue U r u v)
    have hopt_eq : bsOptRevTwo U r u v = bsRevenue U r u v p := by
      rw [bsOptRevTwo_def, dite_eq_left hne, hp_eq]
    rw [mem_twoWinnerPrices] at hp_mem
    obtain ⟨hp_cand, hp_card⟩ := hp_mem
    have hp_nn : 0 ≤ p := by
      rw [candidatePrices_def] at hp_cand
      rcases Finset.mem_insert.mp hp_cand with rfl | himg
      · exact le_rfl
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg; exact hu i hi
    let WStar := U.filter (fun i ↦ p ≤ u i)
    have hWStar_card : 2 ≤ WStar.card := by simpa [WStar] using hp_card
    obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := Finset.exists_subset_card_eq (min_le_left WStar.card v)
    refine ⟨p, hp_nn, W₀, hW₀_sub.trans (Finset.filter_subset _ U),
      hW₀_card ▸ le_min hWStar_card hv, hW₀_card ▸ min_le_right _ _,
      fun i hi ↦ (Finset.mem_filter.mp (hW₀_sub hi)).2, ?_⟩
    rw [hopt_eq, bsRevenue_def, bsDemand_unitReq_eq_card hr u p, hW₀_card]
    change p * min (WStar.card : ℝ) (v : ℝ) = p * ((min WStar.card v : ℕ) : ℝ)
    rw [Nat.cast_min]
  · exact absurd hpos (lt_irrefl 0)

/-- Repaired 4-competitiveness of `PUFF` under uniform coin-flip partitioning: when all users in
`U` have unit VM requests `r i = 1`, nonnegative valuations, and supply satisfies `2 ≤ v`, the
expected revenue of `PUFF` is at least `bsOptRevTwo U r u v / 4`. -/
theorem four_competitive_puff_coin [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} (hv : 2 ≤ v) : bsOptRevTwo U r u v / 4 ≤ puffExpectedRevCoin U r u v := by
  by_cases hpos : 0 < bsOptRevTwo U r u v
  · obtain ⟨p, hp_nn, W₀, hW₀U, hW₀_ge, hW₀_le, hW₀_acc, hopt_eq⟩ :=
      exists_witness_subset_of_bsOptRevTwo_pos U r hr hu hv hpos
    have hn : 2 ≤ U.card := hW₀_ge.trans (Finset.card_le_card hW₀U)
    have hpow : (2 ^ U.card : ℝ) = 4 * (2 ^ (U.card - 2) : ℝ) := by
      rw [← Nat.sub_add_cancel hn, pow_add]; norm_num; ring
    have hsum_real : (W₀.card : ℝ) * (2 ^ (U.card - 2) : ℝ) ≤
        ∑ S₁ ∈ U.powerset, ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) := by
      exact_mod_cast sum_min_coin_ge hW₀U hW₀_ge
    rw [puffExpectedRevCoin_def, hopt_eq, le_div_iff₀ (by positivity)]
    calc p * (W₀.card : ℝ) / 4 * (2 ^ U.card : ℝ)
        = p * ((W₀.card : ℝ) * (2 ^ (U.card - 2) : ℝ)) := by rw [hpow]; ring
      _ ≤ p * ∑ S₁ ∈ U.powerset, ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_real hp_nn
      _ = ∑ S₁ ∈ U.powerset, p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ S₁ ∈ U.powerset, puffRevenueOnSplit U r u v S₁ :=
          Finset.sum_le_sum fun _ hS₁ ↦
            price_mul_min_le_puffRevenueOnSplit U r hr hu hp_nn hW₀U hW₀_acc hW₀_le
              (Finset.mem_powerset.mp hS₁)
  · push Not at hpos
    exact (by linarith : bsOptRevTwo U r u v / 4 ≤ 0).trans (puffExpectedRevCoin_nonneg U r hu v)

/-- Repaired 4-competitiveness of `PUFF` under uniform equal-size partitioning: when all users in
`U` have unit VM requests `r i = 1`, nonnegative valuations, and supply satisfies `2 ≤ v`, the
expected revenue of `PUFF` is at least `bsOptRevTwo U r u v / 4`. -/
theorem four_competitive_puff_equal [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} (hv : 2 ≤ v) : bsOptRevTwo U r u v / 4 ≤ puffExpectedRevEqual U r u v := by
  by_cases hpos : 0 < bsOptRevTwo U r u v
  · obtain ⟨p, hp_nn, W₀, hW₀U, hW₀_ge, hW₀_le, hW₀_acc, hopt_eq⟩ :=
      exists_witness_subset_of_bsOptRevTwo_pos U r hr hu hv hpos
    have hsum_real : (W₀.card : ℝ) * ((U.card.choose (U.card / 2) : ℕ) : ℝ) / 4 ≤
        ∑ S₁ ∈ U.powersetCard (U.card / 2),
          ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) := by
      have hcast : (W₀.card : ℝ) * ((U.card.choose (U.card / 2) : ℕ) : ℝ) ≤
          4 * ∑ S₁ ∈ U.powersetCard (U.card / 2),
            ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) := by
        exact_mod_cast sum_min_equal_ge hW₀U hW₀_ge
      linarith
    have hchoose_pos : (0 : ℝ) < ((U.card.choose (U.card / 2) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self U.card 2))
    rw [puffExpectedRevEqual_def, hopt_eq, le_div_iff₀ hchoose_pos]
    calc p * (W₀.card : ℝ) / 4 * ((U.card.choose (U.card / 2) : ℕ) : ℝ)
        = p * ((W₀.card : ℝ) * ((U.card.choose (U.card / 2) : ℕ) : ℝ) / 4) := by ring
      _ ≤ p * ∑ S₁ ∈ U.powersetCard (U.card / 2),
            ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_real hp_nn
      _ = ∑ S₁ ∈ U.powersetCard (U.card / 2),
            p * ((min (W₀ ∩ S₁).card (W₀ \ S₁).card : ℕ) : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ S₁ ∈ U.powersetCard (U.card / 2), puffRevenueOnSplit U r u v S₁ :=
          Finset.sum_le_sum fun _ hS₁ ↦
            price_mul_min_le_puffRevenueOnSplit U r hr hu hp_nn hW₀U hW₀_acc hW₀_le
              (Finset.mem_powersetCard.mp hS₁).1
  · push Not at hpos
    exact (by linarith : bsOptRevTwo U r u v / 4 ≤ 0).trans (puffExpectedRevEqual_nonneg U r hu v)

/-- Ratio form of repaired 4-competitiveness of `PUFF` under uniform coin-flip partitioning:
when `0 < bsOptRevTwo U r u v`, unit requests `r i = 1`, nonnegative valuations, and `2 ≤ v`,
`1 / 4 ≤ puffExpectedRevCoin U r u v / bsOptRevTwo U r u v`. -/
theorem quarter_le_puffExpectedRevCoin_div [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} (hv : 2 ≤ v) (hpos : 0 < bsOptRevTwo U r u v) :
    (1 / 4 : ℝ) ≤ puffExpectedRevCoin U r u v / bsOptRevTwo U r u v := by
  rw [le_div_iff₀ hpos]
  linarith [four_competitive_puff_coin U r hr hu hv]

/-- Ratio form of repaired 4-competitiveness of `PUFF` under uniform equal-size partitioning:
when `0 < bsOptRevTwo U r u v`, unit requests `r i = 1`, nonnegative valuations, and `2 ≤ v`,
`1 / 4 ≤ puffExpectedRevEqual U r u v / bsOptRevTwo U r u v`. -/
theorem quarter_le_puffExpectedRevEqual_div [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (hr : ∀ i ∈ U, r i = 1) {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i)
    {v : ℕ} (hv : 2 ≤ v) (hpos : 0 < bsOptRevTwo U r u v) :
    (1 / 4 : ℝ) ≤ puffExpectedRevEqual U r u v / bsOptRevTwo U r u v := by
  rw [le_div_iff₀ hpos]
  linarith [four_competitive_puff_equal U r hr hu hv]

end Competitiveness

section Witness

/-- Per-base-station user counts `(4, 2)` for the unit-request MEC network witness. -/
def unitReqUserCount : Fin 2 → ℕ := ![4, 2]

/-- User valuations for the unit-request MEC network witness. -/
noncomputable def unitReqVal (k : Fin 2) (i : Fin (unitReqUserCount k)) : ℝ :=
  match k.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 4 / 5
  | 0, 2 => 3 / 5
  | 0, 3 => 2 / 5
  | 1, 0 => 3 / 4
  | 1, 1 => 1 / 2
  | _, _ => 0

/-- Evaluation of `unitReqVal` on concrete indices. -/
lemma unitReqVal_apply (k : Fin 2) (i : Fin (unitReqUserCount k)) :
    unitReqVal k i =
      match k.val, i.val with
      | 0, 0 => 1
      | 0, 1 => 4 / 5
      | 0, 2 => 3 / 5
      | 0, 3 => 2 / 5
      | 1, 0 => 3 / 4
      | 1, 1 => 1 / 2
      | _, _ => 0 :=
  rfl

/-- Concrete unit-request 2-base-station, 4-VM MEC network where base station `0` has `4` users
each requesting `1` VM with valuations `1, 4/5, 3/5, 2/5`. -/
noncomputable def unitReqMECNetwork : MECNetwork 2 where
  totalVMs := 4
  User k := Fin (unitReqUserCount k)
  users _ := Finset.univ
  req _ _ := 1
  val := unitReqVal
  val_nonneg k i _ := by fin_cases k <;> fin_cases i <;> norm_num [unitReqVal]
  val_le_one k i _ := by fin_cases k <;> fin_cases i <;> norm_num [unitReqVal]

/-- Request count of `unitReqMECNetwork` is `1` for every user. -/
lemma unitReqMECNetwork_req (k : Fin 2) (i : unitReqMECNetwork.User k) :
    unitReqMECNetwork.req k i = 1 :=
  rfl

/-- Valuation of `unitReqMECNetwork` at base station `k` and user `i`. -/
lemma unitReqMECNetwork_val (k : Fin 2) (i : unitReqMECNetwork.User k) :
    unitReqMECNetwork.val k i = unitReqVal k i :=
  rfl

/-- Non-vacuity witness for repaired 4-competitiveness of `PUFF` on `unitReqMECNetwork` (`v = 3`):
all hypotheses of `four_competitive_puff_coin`, `four_competitive_puff_equal`, `puff_dsic_coin`,
`puff_dsic_equal`, and `min_le_puffRevenueOnSplit` hold jointly with strictly positive benchmark
`0 < bsOptRevTwo U r u v / 4`. -/
theorem unitReqMECNetwork_four_competitive_witness :
    let k : Fin 2 := ⟨0, by omega⟩
    let U := unitReqMECNetwork.users k
    let r := unitReqMECNetwork.req k
    let u := unitReqMECNetwork.val k
    let v : ℕ := 3
    (0 < bsOptRevTwo U r u v / 4) ∧
    (bsOptRevTwo U r u v / 4 ≤ puffExpectedRevCoin U r u v) ∧
    (bsOptRevTwo U r u v / 4 ≤ puffExpectedRevEqual U r u v) ∧
    (∀ i b_i', puffExpectedPayoffCoin U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffCoin U r u (Function.update u i (u i)) v i) ∧
    (∀ i b_i', puffExpectedPayoffEqual U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffEqual U r u (Function.update u i (u i)) v i) := by
  dsimp only
  let k : Fin 2 := ⟨0, by omega⟩
  let U := unitReqMECNetwork.users k
  let r := unitReqMECNetwork.req k
  let u := unitReqMECNetwork.val k
  let v : ℕ := 3
  let i0 : unitReqMECNetwork.User k := ⟨0, by decide⟩
  let i1 : unitReqMECNetwork.User k := ⟨1, by decide⟩
  let i2 : unitReqMECNetwork.User k := ⟨2, by decide⟩
  have hr : ∀ i ∈ U, r i = 1 := fun _ _ ↦ rfl
  have hu : ∀ i ∈ U, 0 ≤ u i := unitReqMECNetwork.val_nonneg k
  have hv : 2 ≤ v := by norm_num [v]
  have hi0_val : u i0 = 1 := by dsimp only [u]; rw [unitReqMECNetwork_val, unitReqVal_apply]; rfl
  have hi1_val : u i1 = 4 / 5 := by
    dsimp only [u]; rw [unitReqMECNetwork_val, unitReqVal_apply]; rfl
  have hi2_val : u i2 = 3 / 5 := by
    dsimp only [u]; rw [unitReqMECNetwork_val, unitReqVal_apply]; rfl
  have hi0_req : r i0 = 1 := rfl
  have hi1_req : r i1 = 1 := rfl
  have hrev_pos : 0 < bsOptRevTwo U r u v / 4 := by
    have h := bsOptRevTwo_ge_of_pair U r u 2 (Finset.mem_univ i0) (Finset.mem_univ i1)
      (Finset.mem_univ i2) (Fin.ne_of_val_ne (by decide))
      (by rw [hi2_val, hi0_val]; norm_num) (by rw [hi2_val, hi1_val]; norm_num)
      (by rw [hi0_req, hi1_req])
    have hle_v : bsOptRevTwo U r u 2 ≤ bsOptRevTwo U r u v := by
      rw [bsOptRevTwo_def, bsOptRevTwo_def]
      split_ifs with hne
      · refine Finset.sup'_le hne _ fun p hp ↦ ?_
        have h1 : bsRevenue U r u 2 p ≤ bsRevenue U r u v p := by
          rw [bsRevenue_def, bsRevenue_def]
          have hp_nn : 0 ≤ p := by
            have hcand := twoWinnerPrices_subset U u hp
            rw [candidatePrices_def] at hcand
            rcases Finset.mem_insert.mp hcand with rfl | himg
            · exact le_rfl
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp himg; exact hu x hx
          exact mul_le_mul_of_nonneg_left (min_le_min_left _ (by norm_num [v])) hp_nn
        exact h1.trans (Finset.le_sup' (bsRevenue U r u v) hp)
      · exact le_rfl
    rw [hi2_val] at h
    norm_num at h
    linarith
  exact ⟨hrev_pos, four_competitive_puff_coin U r hr hu hv,
    four_competitive_puff_equal U r hr hu hv,
    fun i b_i' ↦ puff_dsic_coin U r u u v (fun j hj _ ↦ hu j hj) b_i',
    fun i b_i' ↦ puff_dsic_equal U r u u v (fun j hj _ ↦ hu j hj) b_i'⟩

end Witness

end Papers.arxiv_2101_06129
