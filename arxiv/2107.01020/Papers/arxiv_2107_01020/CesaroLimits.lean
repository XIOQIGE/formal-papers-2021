module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cesàro Limits of Binary Sequences (Section 2)

This module formalizes Section 2 (`\ref{F_and_nu}`) of `arXiv:2107.01020`:

- Non-countable additivity of `cesaroLimit` (`cesaroLimit_not_countably_additive`), residue-class
  and multiple sets (`cesaroLimit_mod`, `cesaroLimit_mul`), rational limits, and the greedy
  inductive construction for every `s ∈ [0, 1]` (`exists_cesaroLimit_eq`).
- Alternating-block sets (`blockCum`, `blockSet`), the non-convergent example with `ν⁺ = 2/3` and
  `ν⁻ = 1/3`, and `B, C ∈ cesaroFamily` with `B ∩ C ∉ cesaroFamily`
  (`exists_not_mem_cesaroFamily_pair_inter`).
- Lemma `useful_lemma` (`useful_lemma_one`, `useful_lemma_two`) and its polynomial-block
  sharpness (`useful_lemma_one_sharp`, `useful_lemma_one_not_isLittleO`).
- Lemma `calFproperties`, items (1)–(10) (`calFproperties_1` through `calFproperties_10`).
- Concluding dyadic-odd example `dyadicOddSet` illustrating item (9) and nullity of `2^k`.

## Source correspondence

- `main.tex` (`arXiv:2107.01020`, Section 2):
  - Lines 174–199: `cesaroLimit_not_countably_additive`, `cesaroLimit_mod`, `cesaroLimit_mul`,
    `exists_cesaroLimit_eq`, `exists_not_mem_cesaroFamily_pair_inter`
  - `lem:useful_lemma`: `useful_lemma_one`, `useful_lemma_two`, `useful_lemma_one_sharp`
  - `lem:calFproperties`: `calFproperties_1`–`calFproperties_10`
  - Line 361: `dyadicOddSet_mem_cesaroFamily`, `iUnion_dyadicOddSet_mem_cesaroFamily`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Function Set
open scoped Topology

/-! ### Section 2 Examples: Non-Additivity, Residue Classes, Greedy Construction -/

/-- The Cesàro limit `cesaroLimit` is not countably additive: singletons `{k}` lie in
`cesaroFamily` with `cesaroLimit {k} = 0`, whereas `⋃ k, {k} = Set.univ` has `cesaroLimit = 1`. -/
theorem cesaroLimit_not_countably_additive :
    (∀ k : ℕ, ({k} : Set ℕ) ∈ cesaroFamily ∧ cesaroLimit ({k} : Set ℕ) = 0) ∧
      (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ ∧
      (∑' k : ℕ, cesaroLimit ({k} : Set ℕ)) = 0 ∧
      cesaroLimit (⋃ k : ℕ, ({k} : Set ℕ)) = 1 := by
  have hsing : ∀ k : ℕ, ({k} : Set ℕ) ∈ cesaroFamily ∧ cesaroLimit ({k} : Set ℕ) = 0 := fun k ↦
    let hd := ProbabilityTheory.hasAsymptoticDensity_singleton k
    ⟨⟨0, hd⟩, hd.setAsymptoticDensity_eq⟩
  have hunion : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by ext k; simp
  refine ⟨hsing, hunion, ?_, ?_⟩
  · simp [fun k ↦ (hsing k).2]
  · rw [hunion, cesaroLimit_univ]

/-- Residue classes `{n : ℕ | n % m = r % m}` (`m ≠ 0`) lie in `cesaroFamily` with limit
`1 / m`. -/
theorem cesaroLimit_mod {m : ℕ} (hm : m ≠ 0) (r : ℕ) :
    {n : ℕ | n % m = r % m} ∈ cesaroFamily ∧
      cesaroLimit {n : ℕ | n % m = r % m} = 1 / (m : ℝ) :=
  let hd := ProbabilityTheory.hasAsymptoticDensity_mod hm r
  ⟨⟨1 / (m : ℝ), hd⟩, hd.setAsymptoticDensity_eq⟩

/-- Multiples `{n : ℕ | m ∣ n}` (`m ≠ 0`) lie in `cesaroFamily` with limit `1 / m`. -/
theorem cesaroLimit_mul {m : ℕ} (hm : m ≠ 0) :
    {n : ℕ | m ∣ n} ∈ cesaroFamily ∧ cesaroLimit {n : ℕ | m ∣ n} = 1 / (m : ℝ) := by
  have heq : {n : ℕ | m ∣ n} = {n : ℕ | n % m = 0 % m} := by
    ext n; simp [Nat.dvd_iff_mod_eq_zero]
  exact heq ▸ cesaroLimit_mod hm 0

/-- Every rational `q ∈ [0, 1]` is realized as `cesaroLimit` of a finite disjoint union of
residue classes modulo the denominator. -/
theorem exists_cesaroLimit_eq_rat {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ A ∈ cesaroFamily, cesaroLimit A = (q : ℝ) := by
  let p : ℕ := q.num.toNat
  let m : ℕ := q.den
  have hm : m ≠ 0 := q.den_nz
  have hp_eq : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  have hq_eq : (q : ℝ) = (p : ℝ) / (m : ℝ) := by rw [Rat.cast_def, ← hp_eq]; simp [m]
  have hpm : p ≤ m := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hq_le1 : (p : ℝ) / (m : ℝ) ≤ 1 := by
      calc (p : ℝ) / (m : ℝ) = (q : ℝ) := hq_eq.symm
        _ ≤ 1 := by exact_mod_cast hq1
    exact_mod_cast (div_le_one hmpos).mp hq_le1
  let S : Finset ℕ := Finset.range p
  let R : ℕ → Set ℕ := fun r ↦ {n : ℕ | n % m = r % m}
  have hdisj : (S : Set ℕ).PairwiseDisjoint R := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [onFun, Set.disjoint_left]
    intro n hn₁ hn₂
    have h1 : r₁ < m := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hr₁)) hpm
    have h2 : r₂ < m := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hr₂)) hpm
    rw [Set.mem_ofPred_eq, Nat.mod_eq_of_lt h1] at hn₁
    rw [Set.mem_ofPred_eq, Nat.mod_eq_of_lt h2] at hn₂
    exact hne (hn₁.symm.trans hn₂)
  have hd := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint S hdisj
    (fun r _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod hm r)
  have hsum : (∑ _r ∈ S, (1 / (m : ℝ))) = (q : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq_eq]; ring
  rw [hsum] at hd
  exact ⟨⋃ r ∈ S, R r, ⟨(q : ℝ), hd⟩, hd.setAsymptoticDensity_eq⟩

private noncomputable def greedyFinset (s : ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | n + 2 => if ((greedyFinset s (n + 1)).card : ℝ) / ((n + 1 : ℕ) : ℝ) < s then
      insert (n + 2) (greedyFinset s (n + 1)) else greedyFinset s (n + 1)

private lemma greedyFinset_succ_succ (s : ℝ) (n : ℕ) : greedyFinset s (n + 2) =
    if ((greedyFinset s (n + 1)).card : ℝ) / ((n + 1 : ℕ) : ℝ) < s then
      insert (n + 2) (greedyFinset s (n + 1)) else greedyFinset s (n + 1) := rfl

private lemma greedyFinset_mem_Icc {s : ℝ} :
    ∀ N x : ℕ, x ∈ greedyFinset s N → 1 ≤ x ∧ x ≤ N
  | 0, _, hx => by simp [greedyFinset] at hx
  | 1, x, hx => by simp only [greedyFinset, Finset.mem_singleton] at hx; omega
  | n + 2, x, hx => by
      rw [greedyFinset_succ_succ] at hx
      split_ifs at hx
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · have := greedyFinset_mem_Icc (n + 1) x hx'; omega
      · have := greedyFinset_mem_Icc (n + 1) x hx; omega

private lemma greedyFinset_mono {s : ℝ} {N M : ℕ} (hNM : N ≤ M) :
    greedyFinset s N ⊆ greedyFinset s M := by
  induction hNM with
  | refl => exact Subset.rfl
  | @step m _ ih =>
      intro x hx
      cases m with
      | zero => exact (Finset.notMem_empty x (by simpa [greedyFinset] using ih hx)).elim
      | succ n =>
          have hmem := ih hx
          rw [greedyFinset_succ_succ]
          split_ifs <;> [exact Finset.mem_insert_of_mem hmem; exact hmem]

private lemma greedyFinset_mem_of_le {s : ℝ} {N M k : ℕ} (hNM : N ≤ M)
    (hkM : k ∈ greedyFinset s M) (hkN : k ≤ N) : k ∈ greedyFinset s N := by
  induction hNM with
  | refl => exact hkM
  | @step m hNm ih =>
      apply ih
      cases m with
      | zero =>
          have h1 := (greedyFinset_mem_Icc 1 k hkM).1
          have hN0 : N = 0 := Nat.le_zero.mp hNm
          omega
      | succ n =>
          rw [greedyFinset_succ_succ] at hkM
          split_ifs at hkM
          · rcases Finset.mem_insert.mp hkM with hkt | hk'
            · exfalso
              have hNle : N ≤ n + 1 := hNm
              omega
            · exact hk'
          · exact hkM

private lemma greedyFinset_card_bound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ N : ℕ, 1 ≤ N →
      s * (N : ℝ) - 1 ≤ ((greedyFinset s N).card : ℝ) ∧
        ((greedyFinset s N).card : ℝ) ≤ s * (N : ℝ) + 1
  | 0, hN => by omega
  | 1, _ => by
      simp only [greedyFinset, Finset.card_singleton, Nat.cast_one, mul_one]
      constructor <;> linarith
  | n + 2, _ => by
      have ih := greedyFinset_card_bound hs0 hs1 (n + 1) (by omega)
      set m : ℕ := n + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnotmem : n + 2 ∉ greedyFinset s m := fun hmem ↦ by
        have := (greedyFinset_mem_Icc m (n + 2) hmem).2; omega
      have hscast : s * ((n + 2 : ℕ) : ℝ) = s * (m : ℝ) + s := by
        have : ((n + 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast [m]; ring
        rw [this]; ring
      rw [greedyFinset_succ_succ]
      split_ifs with hlt
      · change ((greedyFinset s m).card : ℝ) / (m : ℝ) < s at hlt
        rw [div_lt_iff₀ hmpos] at hlt
        have hcard : ((insert (n + 2) (greedyFinset s m)).card : ℝ) =
            ((greedyFinset s m).card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one]
        rw [hcard, hscast]
        constructor <;> linarith [ih.1, ih.2]
      · rw [not_lt] at hlt
        change s ≤ ((greedyFinset s m).card : ℝ) / (m : ℝ) at hlt
        rw [le_div_iff₀ hmpos] at hlt
        change s * ((n + 2 : ℕ) : ℝ) - 1 ≤ ((greedyFinset s m).card : ℝ) ∧
          ((greedyFinset s m).card : ℝ) ≤ s * ((n + 2 : ℕ) : ℝ) + 1
        rw [hscast]
        constructor <;> linarith [ih.1, ih.2]

/-- Every `s ∈ [0, 1]` is realized as `cesaroLimit A` by the greedy inductive sequence starting
from `A₁ = {1}` (`main.tex:174`). -/
theorem exists_cesaroLimit_eq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ A ∈ cesaroFamily, cesaroLimit A = s := by
  let A : Set ℕ := ⋃ N : ℕ, (greedyFinset s N : Set ℕ)
  have hinter : ∀ N : ℕ, A ∩ Set.Icc 1 N = (greedyFinset s N : Set ℕ) := fun N ↦ by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_Icc, A]
    refine ⟨fun ⟨⟨M, hxM⟩, _, hxN⟩ ↦ greedyFinset_mem_of_le (le_max_right M N)
      (greedyFinset_mono (le_max_left M N) hxM) hxN,
      fun hxN ↦ ⟨⟨N, hxN⟩, greedyFinset_mem_Icc N x hxN⟩⟩
  have havg : ∀ N : ℕ, partialAvg A N = ((greedyFinset s N).card : ℝ) / (N : ℝ) := fun N ↦ by
    rw [partialAvg_def, Dynamics.prefixCardIcc_def, hinter N, Set.ncard_coe_finset]
  have hbound : ∀ N : ℕ, 1 ≤ N → |partialAvg A N - s| ≤ 1 / (N : ℝ) := fun N hN ↦ by
    have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    obtain ⟨hlo, hhi⟩ := greedyFinset_card_bound hs0 hs1 N hN
    rw [havg N, abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      have h1 : s ≤ ((greedyFinset s N).card : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        rw [← add_div, le_div_iff₀ hpos]; linarith
      linarith
    · rw [sub_le_iff_le_add]
      have h2 : ((greedyFinset s N).card : ℝ) / (N : ℝ) ≤ (1 + s * (N : ℝ)) / (N : ℝ) := by
        rw [div_le_div_iff_of_pos_right hpos]; linarith
      have h3 : (1 + s * (N : ℝ)) / (N : ℝ) = 1 / (N : ℝ) + s := by field_simp [hpos.ne']
      linarith [h2.trans_eq h3]
  have htend : Tendsto (partialAvg A) atTop (𝓝 s) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    exact eventually_atTop.mpr ⟨1, fun N hN ↦ by simpa [Real.norm_eq_abs] using hbound N hN⟩
  exact ⟨A, (mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto htend).1,
    (mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto htend).2⟩

/-! ### Alternating-Block Construction and Counterexample to Boolean Closure -/

/-- Cumulative sum $Z_n := \sum_{j=1}^n z_j$ for the alternating-block construction. -/
@[expose] def blockCum (z : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, z j

/-- Unfolding formula for `blockCum`. -/
lemma blockCum_def (z : ℕ → ℕ) (n : ℕ) : blockCum z n = ∑ j ∈ Finset.Icc 1 n, z j := rfl

@[simp] lemma blockCum_zero (z : ℕ → ℕ) : blockCum z 0 = 0 := by simp [blockCum_def]

/-- Recurrence `Z_{n+1} = Z_n + z_{n+1}` for `blockCum`. -/
lemma blockCum_succ (z : ℕ → ℕ) (n : ℕ) : blockCum z (n + 1) = blockCum z n + z (n + 1) := by
  rw [blockCum_def, blockCum_def, Finset.sum_Icc_succ_top (by omega)]

/-- Alternating-block set $A$ consisting of $z_1$ zeros, $z_2$ ones, $z_3$ zeros, etc. -/
@[expose] def blockSet (z : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, blockCum z (2 * k + 1) + 1 ≤ n ∧ n ≤ blockCum z (2 * k + 2)}

/-- Unfolding formula for `blockSet`. -/
lemma blockSet_def (z : ℕ → ℕ) :
    blockSet z =
      {n : ℕ | ∃ k : ℕ, blockCum z (2 * k + 1) + 1 ≤ n ∧ n ≤ blockCum z (2 * k + 2)} := rfl

@[simp] lemma mem_blockSet_iff (z : ℕ → ℕ) (n : ℕ) :
    n ∈ blockSet z ↔ ∃ k : ℕ, blockCum z (2 * k + 1) + 1 ≤ n ∧ n ≤ blockCum z (2 * k + 2) :=
  Iff.rfl

private lemma blockCum_strictMono {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) :
    StrictMono (blockCum z) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [blockCum_succ]; exact Nat.lt_add_of_pos_right (hz (n + 1) (by omega))

private lemma blockSet_inter_Icc_even {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) (M : ℕ) :
    blockSet z ∩ Set.Icc 1 (blockCum z (2 * M)) =
      ⋃ k ∈ Finset.range M, Set.Icc (blockCum z (2 * k + 1) + 1) (blockCum z (2 * k + 2)) := by
  have hmono := (blockCum_strictMono hz).monotone
  ext n
  simp only [Set.mem_inter_iff, mem_blockSet_iff, Set.mem_Icc, Set.mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨⟨k, hk1, hk2⟩, _, hnM⟩ ↦ ⟨k, ?_, hk1, hk2⟩,
    fun ⟨k, hkM, hk1, hk2⟩ ↦ ⟨⟨k, hk1, hk2⟩, by omega, hk2.trans (hmono (by omega))⟩⟩
  by_contra hge
  have hlt := Nat.lt_succ_of_le (hmono (show 2 * M ≤ 2 * k + 1 by omega))
  omega

private lemma blockSet_inter_Icc_odd {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) (M : ℕ) :
    blockSet z ∩ Set.Icc 1 (blockCum z (2 * M + 1)) =
      blockSet z ∩ Set.Icc 1 (blockCum z (2 * M)) := by
  have hmono := (blockCum_strictMono hz).monotone
  ext n
  simp only [Set.mem_inter_iff, mem_blockSet_iff, Set.mem_Icc]
  refine ⟨fun ⟨⟨k, hk1, hk2⟩, hn1, hnM⟩ ↦ ⟨⟨k, hk1, hk2⟩, hn1, ?_⟩,
    fun ⟨hnA, hn1, hnM⟩ ↦ ⟨hnA, hn1, hnM.trans (hmono (by omega))⟩⟩
  by_cases hkM : k < M
  · exact hk2.trans (hmono (by omega))
  · have hlt := Nat.lt_succ_of_le (hmono (show 2 * M + 1 ≤ 2 * k + 1 by omega))
    omega

private lemma prefixCardIcc_blockSet_even {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) (M : ℕ) :
    Dynamics.prefixCardIcc (blockSet z) (blockCum z (2 * M)) =
      ∑ k ∈ Finset.range M, z (2 * k + 2) := by
  have hstrict := blockCum_strictMono hz
  rw [Dynamics.prefixCardIcc_def, blockSet_inter_Icc_even hz M]
  have heq : (⋃ k ∈ Finset.range M,
      Set.Icc (blockCum z (2 * k + 1) + 1) (blockCum z (2 * k + 2)) : Set ℕ) =
      ((Finset.range M).biUnion
        (fun k ↦ Finset.Icc (blockCum z (2 * k + 1) + 1) (blockCum z (2 * k + 2))) : Finset ℕ) := by
    ext x; simp
  rw [heq, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.card_Icc, blockCum_succ z (2 * k + 1), show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    omega
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict (show 2 * k₁ + 2 < 2 * k₂ + 1 by omega); omega
    · have := hstrict (show 2 * k₂ + 2 < 2 * k₁ + 1 by omega); omega

private lemma prefixCardIcc_blockSet_odd {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) (M : ℕ) :
    Dynamics.prefixCardIcc (blockSet z) (blockCum z (2 * M + 1)) =
      ∑ k ∈ Finset.range M, z (2 * k + 2) := by
  rw [Dynamics.prefixCardIcc_def, blockSet_inter_Icc_odd hz M, ← Dynamics.prefixCardIcc_def,
    prefixCardIcc_blockSet_even hz M]

private lemma partialAvg_blockSet_between_even_odd {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j)
    {M N : ℕ} (hlo : blockCum z (2 * M) ≤ N) (hhi : N ≤ blockCum z (2 * M + 1)) :
    partialAvg (blockSet z) (blockCum z (2 * M + 1)) ≤ partialAvg (blockSet z) N ∧
      (1 ≤ M → partialAvg (blockSet z) N ≤ partialAvg (blockSet z) (blockCum z (2 * M))) := by
  have hcard : Dynamics.prefixCardIcc (blockSet z) N =
      Dynamics.prefixCardIcc (blockSet z) (blockCum z (2 * M)) := by
    have heq : blockSet z ∩ Set.Icc 1 N = blockSet z ∩ Set.Icc 1 (blockCum z (2 * M)) :=
      Subset.antisymm ((Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hhi)).trans
        (blockSet_inter_Icc_odd hz M).subset)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hlo))
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, heq]
  have hcard_odd : Dynamics.prefixCardIcc (blockSet z) (blockCum z (2 * M + 1)) =
      Dynamics.prefixCardIcc (blockSet z) (blockCum z (2 * M)) := by
    rw [prefixCardIcc_blockSet_odd hz M, prefixCardIcc_blockSet_even hz M]
  constructor
  · rcases eq_or_ne N 0 with rfl | hN0
    · have hM0 : M = 0 := by
        by_contra hMne
        have := blockCum_strictMono hz (show 0 < 2 * M by omega)
        omega
      subst hM0
      have hsub0 : Dynamics.prefixCardIcc (blockSet z) (blockCum z 1) = 0 := by
        simpa using prefixCardIcc_blockSet_odd hz 0
      rw [partialAvg_zero, partialAvg_def, hsub0, Nat.cast_zero, zero_div]
    · rw [partialAvg_def, partialAvg_def, hcard, hcard_odd]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) (Nat.cast_le.mpr hhi)
  · intro hM
    have hLpos : 0 < blockCum z (2 * M) := by
      simpa using blockCum_strictMono hz (show 0 < 2 * M by omega)
    rw [partialAvg_def, partialAvg_def, hcard]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hLpos)
      (Nat.cast_le.mpr hlo)

private lemma partialAvg_blockSet_between_odd_even {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j)
    {M N : ℕ} (hlo : blockCum z (2 * M + 1) ≤ N) (hhi : N ≤ blockCum z (2 * M + 2)) :
    partialAvg (blockSet z) (blockCum z (2 * M + 1)) ≤ partialAvg (blockSet z) N ∧
      partialAvg (blockSet z) N ≤ partialAvg (blockSet z) (blockCum z (2 * M + 2)) := by
  set L : ℕ := blockCum z (2 * M + 1)
  set R : ℕ := blockCum z (2 * M + 2)
  have hLpos : 0 < L := by simpa [L] using blockCum_strictMono hz (show 0 < 2 * M + 1 by omega)
  have hmem : ∀ K : ℕ, L ≤ K → K ≤ R →
      Dynamics.prefixCardIcc (blockSet z) K = Dynamics.prefixCardIcc (blockSet z) L + (K - L) := by
    intro K hLK hKR
    have heq : blockSet z ∩ Set.Icc 1 K = (blockSet z ∩ Set.Icc 1 L) ∪ Set.Icc (L + 1) K := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union]
      refine ⟨fun ⟨hxA, hx1, hxK⟩ ↦ if hxL : x ≤ L then Or.inl ⟨hxA, hx1, hxL⟩ else
        Or.inr ⟨by omega, hxK⟩, fun h ↦ h.elim (fun ⟨hxA, hx1, hxL⟩ ↦ ⟨hxA, hx1, hxL.trans hLK⟩)
        fun ⟨hxL, hxK⟩ ↦ ⟨⟨M, hxL, hxK.trans hKR⟩, by omega, hxK⟩⟩
    have hdisj : Disjoint (blockSet z ∩ Set.Icc 1 L) (Set.Icc (L + 1) K) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by simp at hx₁ hx₂; omega
    have hfin1 : (blockSet z ∩ Set.Icc 1 L).Finite :=
      (Set.finite_Icc 1 L).subset Set.inter_subset_right
    rw [Dynamics.prefixCardIcc_def, heq, Set.ncard_union_eq hdisj hfin1 (Set.finite_Icc _ _),
      ← Dynamics.prefixCardIcc_def, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hstep : ∀ K₁ K₂ : ℕ, L ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ R →
      partialAvg (blockSet z) K₁ ≤ partialAvg (blockSet z) K₂ := fun K₁ K₂ h1 h12 h2 ↦ by
    have hK1pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK2pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [partialAvg_def, partialAvg_def, hmem K₁ h1 (h12.trans h2), hmem K₂ (h1.trans h12) h2,
      div_le_div_iff₀ hK1pos hK2pos]
    set a : ℝ := (Dynamics.prefixCardIcc (blockSet z) L : ℝ)
    have haR : a ≤ (L : ℝ) := Nat.cast_le.mpr (Dynamics.prefixCardIcc_le _ _)
    have hK12 : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr h12
    push_cast
    rw [Nat.cast_sub h1, Nat.cast_sub (h1.trans h12)]
    nlinarith
  exact ⟨hstep L N le_rfl hlo hhi, hstep N R hlo hhi le_rfl⟩

private lemma exists_blockCum_interval {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j)
    {N : ℕ} (hN : blockCum z 1 ≤ N) :
    (∃ M : ℕ, 1 ≤ M ∧ blockCum z (2 * M) ≤ N ∧ N ≤ blockCum z (2 * M + 1)) ∨
      (∃ M : ℕ, blockCum z (2 * M + 1) ≤ N ∧ N ≤ blockCum z (2 * M + 2)) := by
  have hstrict := blockCum_strictMono hz
  have hex : ∃ m : ℕ, 1 ≤ m ∧ N ≤ blockCum z (m + 1) := by
    obtain ⟨m, hm⟩ := hstrict.tendsto_atTop.eventually_ge_atTop N |>.exists
    exact ⟨max 1 m, le_max_left 1 m, hm.trans (hstrict.monotone (by omega))⟩
  classical
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm_min : blockCum z m ≤ N := by
    rcases eq_or_lt_of_le hm.1 with hm1 | hmgt
    · simpa [m, ← hm1] using hN
    · have hnot : ¬ (1 ≤ m - 1 ∧ N ≤ blockCum z (m - 1 + 1)) := Nat.find_min hex (by omega)
      by_contra hlt
      exact hnot ⟨by omega, by rw [Nat.sub_add_cancel hm.1]; exact (not_le.mp hlt).le⟩
  rcases Nat.even_or_odd' m with ⟨M, hmM | hmM⟩
  · have h1M : 1 ≤ M := by have := hm.1; omega
    have hhi : N ≤ blockCum z (2 * M + 1) := by
      have h2 := hm.2
      change N ≤ blockCum z (m + 1) at h2
      rwa [hmM] at h2
    exact Or.inl ⟨M, h1M, hmM ▸ hm_min, hhi⟩
  · have hhi : N ≤ blockCum z (2 * M + 2) := by
      have h2 := hm.2
      change N ≤ blockCum z (m + 1) at h2
      rw [hmM, Nat.add_assoc] at h2
      exact h2
    exact Or.inr ⟨M, hmM ▸ hm_min, hhi⟩

private lemma upperCesaro_blockSet_le {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) {b : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      partialAvg (blockSet z) (blockCum z (2 * M)) ≤ b + ε) :
    upperCesaro (blockSet z) ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hb ε hε)
  refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc
    (eventually_atTop.mpr ⟨blockCum z (2 * max 1 M₀), fun N hN ↦ ?_⟩)
  rw [← partialAvg_def]
  have hstrict := blockCum_strictMono hz
  have h1N : blockCum z 1 ≤ N := (hstrict.monotone (by omega)).trans hN
  rcases exists_blockCum_interval hz h1N with ⟨M, hM1, hlo, hhi⟩ | ⟨M, hlo, hhi⟩
  · have hMge : max 1 M₀ ≤ M := by
      by_contra hlt; have := hstrict (show 2 * M + 1 < 2 * max 1 M₀ by omega); omega
    exact (partialAvg_blockSet_between_even_odd hz hlo hhi).2 hM1 |>.trans
      (hM₀ M ((le_max_right 1 M₀).trans hMge))
  · have hMge : max 1 M₀ ≤ M + 1 := by
      by_contra hlt; have := hstrict (show 2 * M + 2 < 2 * max 1 M₀ by omega); omega
    have h2 : 2 * M + 2 = 2 * (M + 1) := by ring
    exact (partialAvg_blockSet_between_odd_even hz hlo hhi).2.trans
      (h2 ▸ hM₀ (M + 1) ((le_max_right 1 M₀).trans hMge))

private lemma le_lowerCesaro_blockSet {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) {a : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      a - ε ≤ partialAvg (blockSet z) (blockCum z (2 * M + 1))) :
    a ≤ lowerCesaro (blockSet z) := by
  refine le_of_forall_pos_lt_add' fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ha (ε / 2) (half_pos hε))
  have hev : ∀ᶠ N : ℕ in atTop, a - ε / 2 ≤ partialAvg (blockSet z) N := by
    refine eventually_atTop.mpr ⟨blockCum z (2 * M₀ + 1), fun N hN ↦ ?_⟩
    have hstrict := blockCum_strictMono hz
    have h1N : blockCum z 1 ≤ N := (hstrict.monotone (by omega)).trans hN
    rcases exists_blockCum_interval hz h1N with ⟨M, _, hlo, hhi⟩ | ⟨M, hlo, hhi⟩
    · have hMge : M₀ ≤ M := by
        by_contra hlt; have := hstrict (show 2 * M + 1 < 2 * M₀ + 1 by omega); omega
      exact (hM₀ M hMge).trans (partialAvg_blockSet_between_even_odd hz hlo hhi).1
    · have hMge : M₀ ≤ M := by
        by_contra hlt
        have h1 : N < blockCum z (2 * M₀ + 1) := lt_of_le_of_lt hhi (hstrict (by omega))
        omega
      exact (hM₀ M hMge).trans (partialAvg_blockSet_between_odd_even hz hlo hhi).1
  rw [lowerCesaro_eq_liminf_partialAvg]
  linarith [Filter.le_liminf_of_le (isCoboundedUnder_ge_partialAvg _) hev]

private lemma two_pow_sum_eq (M : ℕ) : ∑ j ∈ Finset.Icc 1 M, 2 ^ (j - 1) = 2 ^ M - 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      simp only [Nat.add_sub_cancel]; omega

private lemma two_pow_even_sum_eq (M : ℕ) :
    3 * ∑ k ∈ Finset.range M, 2 ^ (2 * k + 1) = 2 * (2 ^ (2 * M) - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ 2 (by omega)
      have h2 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by rw [mul_add, pow_add]; ring
      have h3 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_add, pow_one]; ring
      omega

/-- Alternating-block example ($z_n = 2^{n-1}$) with $\nu^+(A) = 2/3$ and $\nu^-(A) = 1/3$,
together with $B, C \in \mathcal{F}$ ($\nu(B) = \nu(C) = 1/2$) satisfying
$B \cap C \notin \mathcal{F}$ (`main.tex:183-199`). -/
theorem exists_not_mem_cesaroFamily_pair_inter :
    ∃ A B C : Set ℕ,
      upperCesaro A = 2 / 3 ∧ lowerCesaro A = 1 / 3 ∧ A ∉ cesaroFamily ∧
      B ∈ cesaroFamily ∧ cesaroLimit B = 1 / 2 ∧
      C ∈ cesaroFamily ∧ cesaroLimit C = 1 / 2 ∧
      B ∩ C ∉ cesaroFamily := by
  let z : ℕ → ℕ := fun n ↦ 2 ^ (n - 1)
  have hz : ∀ j, 1 ≤ j → 0 < z j := fun j _ ↦ pow_pos (by omega) _
  let A : Set ℕ := blockSet z
  have hZ : ∀ n : ℕ, blockCum z n = 2 ^ n - 1 := fun n ↦ by
    rw [blockCum_def]; exact two_pow_sum_eq n
  have hA_even : ∀ M : ℕ, 1 ≤ M → partialAvg A (blockCum z (2 * M)) = 2 / 3 := fun M hM ↦ by
    rw [partialAvg_def, prefixCardIcc_blockSet_even hz M, hZ (2 * M)]
    have hpow : 1 < 2 ^ (2 * M) := one_lt_pow₀ (by norm_num) (by omega)
    have hcast : (3 : ℝ) * ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) =
        2 * ((2 ^ (2 * M) - 1 : ℕ) : ℝ) := by exact_mod_cast two_pow_even_sum_eq M
    have hne : ((2 ^ (2 * M) - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]; linarith
  have hA_odd_tend :
      Tendsto (fun M : ℕ ↦ partialAvg A (blockCum z (2 * M + 1))) atTop (𝓝 (1 / 3)) := by
    have hform : ∀ M : ℕ, partialAvg A (blockCum z (2 * M + 1)) =
        (2 / 3) * (((4 : ℝ) ^ M - 1) / (2 * (4 : ℝ) ^ M - 1)) := fun M ↦ by
      rw [partialAvg_def, prefixCardIcc_blockSet_odd hz M, hZ (2 * M + 1)]
      have h1 : 1 ≤ 2 ^ (2 * M) := Nat.one_le_pow _ 2 (by omega)
      have h2 : 1 ≤ 2 ^ (2 * M + 1) := Nat.one_le_pow _ 2 (by omega)
      have hpow4 : ((2 ^ (2 * M) : ℕ) : ℝ) = (4 : ℝ) ^ M := by
        push_cast; rw [pow_mul]; norm_num
      have hcast : (3 : ℝ) * ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) =
          2 * ((4 : ℝ) ^ M - 1) := by
        have h' : (3 : ℝ) * ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) =
            2 * ((2 ^ (2 * M) - 1 : ℕ) : ℝ) := by exact_mod_cast two_pow_even_sum_eq M
        rw [Nat.cast_sub h1, Nat.cast_one, hpow4] at h'; exact h'
      have hden : ((2 ^ (2 * M + 1) - 1 : ℕ) : ℝ) = 2 * (4 : ℝ) ^ M - 1 := by
        rw [Nat.cast_sub h2, Nat.cast_one, pow_succ', Nat.cast_mul, Nat.cast_ofNat, hpow4]
      have hne : 2 * (4 : ℝ) ^ M - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ M := one_le_pow₀ (by norm_num)
        linarith
      rw [hden]; field_simp [hne]; linarith
    simp_rw [hform]
    have hinv : Tendsto (fun M : ℕ ↦ ((4 : ℝ) ^ M)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
    have hratio :
        Tendsto (fun M : ℕ ↦ ((4 : ℝ) ^ M - 1) / (2 * (4 : ℝ) ^ M - 1)) atTop (𝓝 (1 / 2)) := by
      have hnum : Tendsto (fun M : ℕ ↦ (1 : ℝ) - ((4 : ℝ) ^ M)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      have hden : Tendsto (fun M : ℕ ↦ (2 : ℝ) - ((4 : ℝ) ^ M)⁻¹) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub hinv
      have hdiv : Tendsto (fun M : ℕ ↦ ((1 : ℝ) - ((4 : ℝ) ^ M)⁻¹) / ((2 : ℝ) - ((4 : ℝ) ^ M)⁻¹))
          atTop (𝓝 ((1 - 0) / (2 - 0))) := hnum.div hden (by norm_num)
      rw [sub_zero, sub_zero] at hdiv
      refine hdiv.congr fun M ↦ ?_
      have hpos : (4 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hpos]
    have hmul : Tendsto (fun M : ℕ ↦ (2 / 3 : ℝ) * (((4 : ℝ) ^ M - 1) / (2 * (4 : ℝ) ^ M - 1)))
        atTop (𝓝 ((2 / 3 : ℝ) * (1 / 2))) := tendsto_const_nhds.mul hratio
    rwa [show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num] at hmul
  have hA_upper : upperCesaro A = 2 / 3 := by
    refine le_antisymm (upperCesaro_blockSet_le hz fun ε hε ↦ eventually_atTop.mpr
      ⟨1, fun M hM ↦ by linarith [hA_even M hM]⟩) ?_
    have hsub : Tendsto (fun M : ℕ ↦ partialAvg A (blockCum z (2 * M))) atTop (𝓝 (2 / 3)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ (hA_even M hM).symm⟩)
    have hseq : Tendsto (fun M : ℕ ↦ blockCum z (2 * M)) atTop atTop :=
      ((blockCum_strictMono hz).comp (fun ⦃a b⦄ h ↦ by omega)).tendsto_atTop
    rw [upperCesaro_def]
    exact Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq hsub.liminf_eq.symm.le
  have hA_lower : lowerCesaro A = 1 / 3 := by
    refine le_antisymm ?_ (le_lowerCesaro_blockSet hz fun ε hε ↦
      (hA_odd_tend.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le)
    refine le_of_forall_pos_lt_add' fun ε hε ↦ ?_
    have hfreq : ∃ᶠ N : ℕ in atTop, partialAvg A N ≤ 1 / 3 + ε / 2 := by
      rw [frequently_atTop]
      intro N₀
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hA_odd_tend.eventually (Iio_mem_nhds
        (show (1 / 3 : ℝ) < 1 / 3 + ε / 2 by linarith)))
      have hseq : Tendsto (fun M : ℕ ↦ blockCum z (2 * M + 1)) atTop atTop :=
        ((blockCum_strictMono hz).comp (fun ⦃a b⦄ h ↦ by omega)).tendsto_atTop
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hseq.eventually_ge_atTop N₀)
      exact ⟨blockCum z (2 * max M₀ M₁ + 1), hM₁ _ (le_max_right _ _),
        (hM₀ _ (le_max_left _ _)).le⟩
    rw [lowerCesaro_eq_liminf_partialAvg]
    exact (Filter.liminf_le_of_frequently_le hfreq (isBoundedUnder_ge_partialAvg A)).trans_lt
      (by linarith)
  have hA_not : A ∉ cesaroFamily := fun hmem ↦ by
    have := mem_cesaroFamily_iff_lower_eq_upper.mp hmem; linarith
  let B : Set ℕ := {n : ℕ | Even n}
  let C : Set ℕ := {n : ℕ | (Even n ∧ n / 2 ∈ A) ∨ (Odd n ∧ (n + 1) / 2 ∉ A)}
  have hB : B ∈ cesaroFamily ∧ cesaroLimit B = 1 / 2 :=
    let hd := ProbabilityTheory.hasAsymptoticDensity_even
    ⟨⟨1 / 2, hd⟩, hd.setAsymptoticDensity_eq⟩
  have hC_count : ∀ M : ℕ, Dynamics.prefixCardIcc C (2 * M) = M := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
        have hsplit : C ∩ Set.Icc 1 (2 * (m + 1)) =
            (C ∩ Set.Icc 1 (2 * m)) ∪ (C ∩ {2 * m + 1, 2 * m + 2}) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hxC, hx1, hx2⟩
            by_cases hle : x ≤ 2 * m
            · exact Or.inl ⟨hxC, hx1, hle⟩
            · exact Or.inr ⟨hxC, by omega⟩
          · rintro (⟨hxC, hx1, hx2⟩ | ⟨hxC, hx | hx⟩)
            · exact ⟨hxC, hx1, by omega⟩
            · exact ⟨hxC, by omega, by omega⟩
            · exact ⟨hxC, by omega, by omega⟩
        have hdisj : Disjoint (C ∩ Set.Icc 1 (2 * m)) (C ∩ {2 * m + 1, 2 * m + 2}) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by simp at h1 h2; omega
        have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
        have hodd : Odd (2 * m + 1) := ⟨m, by ring⟩
        have hc1 : (2 * m + 1) ∈ C ↔ m + 1 ∉ A := by
          simp [C, Nat.not_even_iff_odd.mpr hodd, hodd, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
        have hc2 : (2 * m + 2) ∈ C ↔ m + 1 ∈ A := by
          simp [C, heven, Nat.not_odd_iff_even.mpr heven, show (2 * m + 2) / 2 = m + 1 by omega]
        have hpair : (C ∩ {2 * m + 1, 2 * m + 2}).ncard = 1 := by
          by_cases hm : m + 1 ∈ A
          · have hset : C ∩ {2 * m + 1, 2 * m + 2} = {2 * m + 2} := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨fun ⟨hxC, h⟩ ↦ h.elim (fun h1 ↦ (hc1.mp (h1 ▸ hxC) hm).elim) id, ?_⟩
              rintro rfl; exact ⟨hc2.mpr hm, Or.inr rfl⟩
            rw [hset, Set.ncard_singleton]
          · have hset : C ∩ {2 * m + 1, 2 * m + 2} = {2 * m + 1} := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨fun ⟨hxC, h⟩ ↦ h.elim id (fun h2 ↦ (hm (hc2.mp (h2 ▸ hxC))).elim), ?_⟩
              rintro rfl; exact ⟨hc1.mpr hm, Or.inl rfl⟩
            rw [hset, Set.ncard_singleton]
        rw [Dynamics.prefixCardIcc_def, hsplit, Set.ncard_union_eq hdisj
          ((Set.finite_Icc 1 _).subset Set.inter_subset_right)
          (((Set.finite_singleton _).insert _).subset Set.inter_subset_right),
          ← Dynamics.prefixCardIcc_def, ih, hpair]
  have hC_tend : Tendsto (partialAvg C) atTop (𝓝 (1 / 2)) := by
    have hbound : ∀ N : ℕ, 1 ≤ N → |partialAvg C N - 1 / 2| ≤ 1 / (N : ℝ) := fun N hN ↦ by
      have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      let M := N / 2
      have hfin : (C ∩ Set.Icc 1 (2 * (M + 1))).Finite :=
        (Set.finite_Icc 1 (2 * (M + 1))).subset Set.inter_subset_right
      have hlo : M ≤ Dynamics.prefixCardIcc C N := by
        rw [← hC_count M, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
        exact Set.ncard_le_ncard
          (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right (by omega)))
          ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
      have hhi : Dynamics.prefixCardIcc C N ≤ M + 1 := by
        rw [← hC_count (M + 1), Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
        exact Set.ncard_le_ncard
          (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right (by omega)))
          hfin
      have hM : (M : ℝ) ≤ (Dynamics.prefixCardIcc C N : ℝ) ∧
          (Dynamics.prefixCardIcc C N : ℝ) ≤ (M : ℝ) + 1 :=
        ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      have hN2 : (N : ℝ) = 2 * (M : ℝ) ∨ (N : ℝ) = 2 * (M : ℝ) + 1 := by
        rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; have hk : M = k := by omega
          exact_mod_cast (show k + k = 2 * M by omega)
        · right; have hk : M = k := by omega
          exact_mod_cast (show 2 * k + 1 = 2 * M + 1 by omega)
      set c : ℝ := (Dynamics.prefixCardIcc C N : ℝ)
      have hc_lo : (N : ℝ) / 2 - 1 ≤ c := by
        rcases hN2 with h2M | h2M1 <;> linarith [hM.1]
      have hc_hi : c ≤ (N : ℝ) / 2 + 1 := by
        rcases hN2 with h2M | h2M1 <;> linarith [hM.2]
      rw [partialAvg_def]
      change |c / (N : ℝ) - 1 / 2| ≤ 1 / (N : ℝ)
      rw [abs_le]
      constructor
      · have hmul : -1 ≤ c - (N : ℝ) / 2 := by linarith
        have hdiv : (-1 : ℝ) / (N : ℝ) ≤ (c - (N : ℝ) / 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right hmul hpos.le
        have hsub : (c - (N : ℝ) / 2) / (N : ℝ) = c / (N : ℝ) - 1 / 2 := by
          field_simp [hpos.ne']
        linarith [hdiv.trans_eq hsub, show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring]
      · have hmul : c - (N : ℝ) / 2 ≤ 1 := by linarith
        have hdiv : (c - (N : ℝ) / 2) / (N : ℝ) ≤ 1 / (N : ℝ) :=
          div_le_div_of_nonneg_right hmul hpos.le
        have hsub : (c - (N : ℝ) / 2) / (N : ℝ) = c / (N : ℝ) - 1 / 2 := by
          field_simp [hpos.ne']
        exact hsub ▸ hdiv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    exact eventually_atTop.mpr ⟨1, fun N hN ↦ by simpa [Real.norm_eq_abs] using hbound N hN⟩
  have hC : C ∈ cesaroFamily ∧ cesaroLimit C = 1 / 2 :=
    mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto hC_tend
  have hBC_avg : ∀ N : ℕ, partialAvg (B ∩ C) (2 * N) = (1 / 2) * partialAvg A N := fun N ↦ by
    have heq : (B ∩ C) ∩ Set.Icc 1 (2 * N) = (fun k ↦ 2 * k) '' (A ∩ Set.Icc 1 N) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_image, Set.mem_ofPred_eq, B, C]
      constructor
      · rintro ⟨⟨hE, hC'⟩, _, hn2N⟩
        rcases hC' with ⟨_, hnA⟩ | ⟨hO, _⟩
        · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hE
          have hpos : 1 ≤ k := by omega
          exact ⟨k, ⟨by simpa using hnA, hpos, by omega⟩, rfl⟩
        · exact (Nat.not_odd_iff_even.mpr hE hO).elim
      · rintro ⟨k, ⟨hkA, hk1, hkN⟩, rfl⟩
        have hE : Even (2 * k) := ⟨k, by ring⟩
        refine ⟨⟨hE, Or.inl ⟨hE, ?_⟩⟩, by omega, by omega⟩
        simpa [Nat.mul_div_right k (by omega : 0 < 2)] using hkA
    rw [partialAvg_def, Dynamics.prefixCardIcc_def, heq,
      Set.ncard_image_of_injective _ (fun a b h ↦ by omega), ← Dynamics.prefixCardIcc_def,
      partialAvg_def]
    push_cast; ring
  have hBC_not : B ∩ C ∉ cesaroFamily := fun hmem ↦ by
    have htend := tendsto_partialAvg_cesaroLimit hmem
    have hseq1 : Tendsto (fun M : ℕ ↦ 2 * blockCum z (2 * M)) atTop atTop :=
      (StrictMono.comp (fun ⦃a b⦄ h ↦ by omega)
        ((blockCum_strictMono hz).comp (fun ⦃a b⦄ h ↦ by omega))).tendsto_atTop
    have hseq2 : Tendsto (fun M : ℕ ↦ 2 * blockCum z (2 * M + 1)) atTop atTop :=
      (StrictMono.comp (fun ⦃a b⦄ h ↦ by omega)
        ((blockCum_strictMono hz).comp (fun ⦃a b⦄ h ↦ by omega))).tendsto_atTop
    have ht1 :
        Tendsto (fun M : ℕ ↦ partialAvg (B ∩ C) (2 * blockCum z (2 * M))) atTop (𝓝 (1 / 3)) :=
      tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨1, fun M hM ↦ by
          change (1 / 3 : ℝ) = partialAvg (B ∩ C) (2 * blockCum z (2 * M))
          rw [hBC_avg (blockCum z (2 * M)), hA_even M hM]; norm_num⟩)
    have ht2 : Tendsto (fun M : ℕ ↦ partialAvg (B ∩ C) (2 * blockCum z (2 * M + 1))) atTop
        (𝓝 (1 / 6)) := by
      simp_rw [hBC_avg]
      have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hA_odd_tend
      rwa [show (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 by norm_num] at hmul
    linarith [tendsto_nhds_unique (htend.comp hseq1) ht1,
      tendsto_nhds_unique (htend.comp hseq2) ht2]
  exact ⟨A, B, C, hA_upper, hA_lower, hA_not, hB.1, hB.2, hC.1, hC.2, hBC_not⟩

/-! ### Lemma `useful_lemma` and Polynomial-Block Sharpness -/

private lemma nextOneGap_tendsto_of_cesaro_pos {F : Set ℕ} (hF : F ∈ cesaroFamily)
    (hpos : 0 < cesaroLimit F) :
    (∀ N : ℕ, nextOneGap F N < ⊤) ∧
      Tendsto (fun N : ℕ ↦ ((nextOneGap F N).toNat : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hFinf : F.Infinite := Dynamics.infinite_of_upperNaturalDensity_pos
    (by rw [← upperCesaro_def, ← cesaroLimit_eq_upperCesaro hF]; exact hpos)
  have hfin : ∀ N : ℕ, nextOneGap F N < ⊤ := fun N ↦ nextOneGap_lt_top_of_infinite hFinf N
  refine ⟨hfin, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  set d := cesaroLimit F
  let ε := min (d / 2) (d * δ / 16)
  have hε_pos : 0 < ε := lt_min (half_pos hpos) (by positivity)
  have hde_pos : 0 < d - ε := by linarith [min_le_left (d / 2) (d * δ / 16)]
  have hε_bound : 2 * ε / (d - ε) < δ / 2 := by
    have hde : d / 2 ≤ d - ε := by linarith [min_le_left (d / 2) (d * δ / 16)]
    have h1 : 2 * ε ≤ d * δ / 8 := by linarith [min_le_right (d / 2) (d * δ / 16)]
    calc 2 * ε / (d - ε) ≤ (d * δ / 8) / (d / 2) :=
          div_le_div₀ (by positivity) h1 (by positivity) hde
      _ = δ / 4 := by field_simp [hpos.ne']; ring
      _ < δ / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_partialAvg_cesaroLimit hF) ε hε_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hδ)
  refine ⟨max (max N₀ 1) (N₁ + 1), fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left N₀ 1).trans ((le_max_left _ _).trans hN)
  have hN_ge1 : 1 ≤ N := (le_max_right N₀ 1).trans ((le_max_left _ _).trans hN)
  have hN1_lt : N₁ + 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hk_cast : ((nextOneGap F N).toNat : ℕ∞) = nextOneGap F N := ENat.natCast_toNat (hfin N).ne
  set k : ℕ := (nextOneGap F N).toNat
  obtain ⟨hkpos, _, hno⟩ := nextOneGap_spec hk_cast.symm
  have hinter : F ∩ Set.Icc 1 (N + (k - 1)) = F ∩ Set.Icc 1 N := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨hxF, hx1, hxk⟩ ↦ ⟨hxF, hx1, ?_⟩, fun ⟨hxF, hx1, hxN⟩ ↦ ⟨hxF, hx1, by omega⟩⟩
    by_contra hgt
    have hbad := hno (x - N) (by omega) (by omega)
    rw [Nat.add_sub_of_le (not_le.mp hgt).le] at hbad
    exact hbad hxF
  have hcard : Dynamics.prefixCardIcc F (N + (k - 1)) = Dynamics.prefixCardIcc F N := by
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, hinter]
  have hlo : d - ε < partialAvg F (N + (k - 1)) := by
    linarith [(abs_sub_lt_iff.mp (hN₀ (N + (k - 1)) (by omega))).2]
  have hhi : partialAvg F N < d + ε := by
    linarith [(abs_sub_lt_iff.mp (hN₀ N hNN₀)).1]
  have hprod :
      partialAvg F (N + (k - 1)) * ((N : ℝ) + ((k - 1 : ℕ) : ℝ)) = partialAvg F N * (N : ℝ) := by
    have hcast : ((N + (k - 1) : ℕ) : ℝ) = (N : ℝ) + ((k - 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← hcast, partialAvg_def, partialAvg_def, hcard]
    have hMne : ((N + (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hMne, div_mul_cancel₀ _ hNpos.ne']
  have hineq : (d - ε) * ((N : ℝ) + ((k - 1 : ℕ) : ℝ)) < (d + ε) * (N : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlo (by positivity : (0 : ℝ) < (N : ℝ) + ((k - 1 : ℕ) : ℝ))
    have h2 := mul_lt_mul_of_pos_right hhi hNpos
    linarith [h1.trans_eq hprod |>.trans h2]
  have hk1_div : ((k - 1 : ℕ) : ℝ) / (N : ℝ) < δ / 2 := by
    have hlin : ((k - 1 : ℕ) : ℝ) * (d - ε) < 2 * ε * (N : ℝ) := by linarith
    have hmul : ((k - 1 : ℕ) : ℝ) < (2 * ε / (d - ε)) * (N : ℝ) := by
      have hdiv : ((k - 1 : ℕ) : ℝ) < (2 * ε * (N : ℝ)) / (d - ε) := (lt_div_iff₀ hde_pos).mpr hlin
      calc ((k - 1 : ℕ) : ℝ) < (2 * ε * (N : ℝ)) / (d - ε) := hdiv
        _ = (2 * ε / (d - ε)) * (N : ℝ) := by ring
    exact ((div_lt_iff₀ hNpos).mpr hmul).trans hε_bound
  have h1_div : 1 / (N : ℝ) < δ / 2 := by
    have hN1_real : ((N₁ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN1_lt
    exact (one_div_le_one_div_of_le (by positivity) hN1_real).trans_lt hN₁
  have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hk_eq, add_div]
  linarith

/-- **Lemma `useful_lemma` (Part 1)**: If $F \subseteq A$ with $F \in \mathcal{F}$ and
$\nu(F) > 0$, then $\nu^-(A) > 0$, $P_A(N) < \top$ for all $N$, and $P_A(N) / N \to 0$. -/
theorem useful_lemma_one {A F : Set ℕ} (hFA : F ⊆ A) (hF : F ∈ cesaroFamily)
    (hpos : 0 < cesaroLimit F) :
    0 < lowerCesaro A ∧ (∀ N : ℕ, nextOneGap A N < ⊤) ∧
      Tendsto (fun N : ℕ ↦ ((nextOneGap A N).toNat : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hlow : 0 < lowerCesaro A :=
    hpos.trans_le ((cesaroLimit_eq_lowerCesaro hF).symm ▸ lowerCesaro_mono hFA)
  obtain ⟨hfinF, htendF⟩ := nextOneGap_tendsto_of_cesaro_pos hF hpos
  refine ⟨hlow, fun N ↦ lt_of_le_of_lt (nextOneGap_antitone_set hFA N) (hfinF N), ?_⟩
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ div_le_div_of_nonneg_right ?_
    (Nat.cast_nonneg N)) htendF
  exact_mod_cast ENat.toNat_le_of_le_natCast
    ((nextOneGap_antitone_set hFA N).trans (ENat.natCast_toNat (hfinF N).ne).symm.le)

/-- Asymptotic $o(N)$ phrasing of Lemma `useful_lemma` (Part 1). -/
theorem useful_lemma_one_isLittleO {A F : Set ℕ} (hFA : F ⊆ A) (hF : F ∈ cesaroFamily)
    (hpos : 0 < cesaroLimit F) :
    (fun N : ℕ ↦ ((nextOneGap A N).toNat : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa using (useful_lemma_one hFA hF hpos).2.2
  · exact eventually_atTop.mpr ⟨1, fun N hN h0 ↦ by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; linarith⟩

/-- **Lemma `useful_lemma` (Part 2)**: If $A \subseteq F$ with $F \in \mathcal{F}$ and
$\nu(F) < 1$, then $\nu^+(A) < 1$, $Q_A(N) < \top$ for all $N$, and $Q_A(N) / N \to 0$. -/
theorem useful_lemma_two {A F : Set ℕ} (hAF : A ⊆ F) (hF : F ∈ cesaroFamily)
    (hlt : cesaroLimit F < 1) :
    upperCesaro A < 1 ∧ (∀ N : ℕ, nextZeroGap A N < ⊤) ∧
      Tendsto (fun N : ℕ ↦ ((nextZeroGap A N).toNat : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hlow, hfin, htend⟩ := useful_lemma_one (Set.compl_subset_compl.mpr hAF)
    (compl_mem_cesaroFamily hF) (by rw [cesaroLimit_compl hF]; linarith)
  simp_rw [nextZeroGap_eq_nextOneGap_compl]
  exact ⟨by rw [lowerCesaro_compl] at hlow; linarith, hfin, htend⟩

/-- Asymptotic $o(N)$ phrasing of Lemma `useful_lemma` (Part 2). -/
theorem useful_lemma_two_isLittleO {A F : Set ℕ} (hAF : A ⊆ F) (hF : F ∈ cesaroFamily)
    (hlt : cesaroLimit F < 1) :
    (fun N : ℕ ↦ ((nextZeroGap A N).toNat : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · simpa using (useful_lemma_two hAF hF hlt).2.2
  · exact eventually_atTop.mpr ⟨1, fun N hN h0 ↦ by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; linarith⟩

private lemma pow_succ_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hba : b - a = 1) (q : ℕ) :
    ((q : ℝ) + 1) * a ^ q ≤ b ^ (q + 1) - a ^ (q + 1) ∧
      b ^ (q + 1) - a ^ (q + 1) ≤ ((q : ℝ) + 1) * b ^ q := by
  have hab : a ≤ b := by linarith
  have hb0 : 0 ≤ b := ha.trans hab
  have hgeom := geom_sum₂_mul b a (q + 1)
  rw [hba, mul_one] at hgeom
  rw [← hgeom]
  have hlo : ∑ _ ∈ Finset.range (q + 1), a ^ q ≤
      ∑ i ∈ Finset.range (q + 1), b ^ i * a ^ (q - i) := Finset.sum_le_sum fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    calc a ^ q = a ^ i * a ^ (q - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ b ^ i * a ^ (q - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (by positivity)
  have hhi : ∑ i ∈ Finset.range (q + 1), b ^ i * a ^ (q - i) ≤
      ∑ _ ∈ Finset.range (q + 1), b ^ q := Finset.sum_le_sum fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    calc b ^ i * a ^ (q - i) ≤ b ^ i * b ^ (q - i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb0 i)
      _ = b ^ q := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hcard1 : ((q : ℝ) + 1) * a ^ q = ∑ _ ∈ Finset.range (q + 1), a ^ q := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hcard2 : ∑ _ ∈ Finset.range (q + 1), b ^ q = ((q : ℝ) + 1) * b ^ q := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  exact ⟨hcard1 ▸ hlo, hhi.trans_eq hcard2⟩

private lemma sum_Icc_pow_bounds (q N : ℕ) :
    (N : ℝ) ^ (q + 1) / ((q : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ q ∧
      ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ q ≤ ((N : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  induction N with
  | zero =>
      have h0 : ((0 : ℕ) : ℝ) ^ (q + 1) / ((q : ℝ) + 1) = 0 := by simp
      have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 0, (j : ℝ) ^ q = 0 := by
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rw [h0, hsum]
      exact ⟨le_rfl, by positivity⟩
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 := (pow_succ_sub_bounds (Nat.cast_nonneg n) (by ring : ((n : ℝ) + 1) - n = 1) q).2
      have h2 := (pow_succ_sub_bounds (by positivity) (by ring : ((n : ℝ) + 2) - (n + 1) = 1) q).1
      push_cast
      constructor
      · have : ((n : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1) - (n : ℝ) ^ (q + 1) / ((q : ℝ) + 1) ≤
            ((n : ℝ) + 1) ^ q := by rw [← sub_div, div_le_iff₀ hqpos]; linarith
        linarith [ih.1]
      · have : ((n : ℝ) + 1) ^ q ≤ ((n : ℝ) + 2) ^ (q + 1) / ((q : ℝ) + 1) -
            ((n : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1) := by
          rw [← sub_div, le_div_iff₀ hqpos]; linarith
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; linarith [ih.2]

private lemma nextOneGap_blockSet_even {z : ℕ → ℕ} (hz : ∀ j, 1 ≤ j → 0 < z j) (M : ℕ) :
    nextOneGap (blockSet z) (blockCum z (2 * M)) = ((z (2 * M + 1) + 1 : ℕ) : ℕ∞) := by
  have hmem : blockCum z (2 * M) + (z (2 * M + 1) + 1) ∈ blockSet z := by
    refine ⟨M, ?_, ?_⟩
    · rw [blockCum_succ]; omega
    · rw [blockCum_succ (z := z) (2 * M + 1), blockCum_succ (z := z) (2 * M),
        show 2 * M + 1 + 1 = 2 * M + 2 by ring]
      have := hz (2 * M + 2) (by omega); omega
  refine le_antisymm (nextOneGap_le_of_mem (by omega) hmem) ?_
  rw [nextOneGap_def, le_sInf_iff]
  rintro _ ⟨j, ⟨hj0, ⟨m, hm1, hm2⟩⟩, rfl⟩
  rw [Nat.cast_le]
  by_contra hlt
  have hstrict := blockCum_strictMono hz
  by_cases hmM : m < M
  · have := hstrict.monotone (show 2 * m + 2 ≤ 2 * M by omega); omega
  · have := hstrict.monotone (show 2 * M + 1 ≤ 2 * m + 1 by omega)
    rw [blockCum_succ] at this; omega

/-- **Sharpness of Lemma `useful_lemma`** (`main.tex:234`): for every $q \ge 1$, the
alternating-block set with $z_n = n^q$ lies in $\mathcal{F}$ with $\nu(A) = 1/2$, while along
$Z_{2N}$ we have $P_A(Z_{2N}) \ge c \cdot Z_{2N}^{q/(q+1)}$ with $c > 0$. -/
theorem useful_lemma_one_sharp {q : ℕ} (hq : 0 < q) :
    ∃ (A : Set ℕ) (Z : ℕ → ℕ) (c : ℝ),
      A ∈ cesaroFamily ∧ cesaroLimit A = 1 / 2 ∧ StrictMono Z ∧ 0 < c ∧
        ∀ N : ℕ,
          c * ((Z N : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1))) ≤ ((nextOneGap A (Z N)).toNat : ℝ) := by
  let z : ℕ → ℕ := fun n ↦ n ^ q
  have hz : ∀ j, 1 ≤ j → 0 < z j := fun j hj ↦ pow_pos (by omega) q
  let A : Set ℕ := blockSet z
  let Z : ℕ → ℕ := fun N ↦ blockCum z (2 * (N + 1))
  have hZ_pow : ∀ n : ℕ, (n : ℝ) ^ (q + 1) / ((q : ℝ) + 1) ≤ (blockCum z n : ℝ) ∧
      (blockCum z n : ℝ) ≤ ((n : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1) := fun n ↦ by
    have hcast : (blockCum z n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ q := by
      rw [blockCum_def]; push_cast [z]; rfl
    simpa [hcast] using sum_Icc_pow_bounds q n
  have hsum_even : ∀ M : ℕ, ∑ k ∈ Finset.range M, z (2 * k + 2) = 2 ^ q * blockCum z M := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, blockCum_succ, mul_add]; congr 1
        dsimp [z]; rw [show 2 * m + 2 = 2 * (m + 1) by ring, mul_pow]
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have heven_le : ∀ M : ℕ, 1 ≤ M → partialAvg A (blockCum z (2 * M)) ≤
      (1 / 2 : ℝ) * (((M : ℝ) + 1) / (M : ℝ)) ^ (q + 1) := fun M hM ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hnum : ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ q * (((M : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1)) := by
      rw [hsum_even M]; push_cast; exact mul_le_mul_of_nonneg_left (hZ_pow M).2 (by positivity)
    rw [partialAvg_def, prefixCardIcc_blockSet_even hz M]
    calc ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) / (blockCum z (2 * M) : ℝ)
        ≤ ((2 : ℝ) ^ q * (((M : ℝ) + 1) ^ (q + 1) / ((q : ℝ) + 1))) /
            (((2 * M : ℕ) : ℝ) ^ (q + 1) / ((q : ℝ) + 1)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hZ_pow (2 * M)).1
      _ = (1 / 2 : ℝ) * (((M : ℝ) + 1) / (M : ℝ)) ^ (q + 1) := by
          push_cast; rw [mul_pow, pow_succ (2 : ℝ) q, div_pow]; field_simp [hqpos.ne', hMpos.ne']
  have hodd_ge : ∀ M : ℕ, 1 ≤ M → (1 / 2 : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) ^ (q + 1) ≤
      partialAvg A (blockCum z (2 * M + 1)) := fun M _ ↦ by
    have hnum : (2 : ℝ) ^ q * ((M : ℝ) ^ (q + 1) / ((q : ℝ) + 1)) ≤
        ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) := by
      rw [hsum_even M]; push_cast; exact mul_le_mul_of_nonneg_left (hZ_pow M).1 (by positivity)
    have hden : (blockCum z (2 * M + 1) : ℝ) ≤ (2 * (M : ℝ) + 2) ^ (q + 1) / ((q : ℝ) + 1) := by
      have h' := (hZ_pow (2 * M + 1)).2; push_cast at h'
      rwa [show 2 * (M : ℝ) + 1 + 1 = 2 * (M : ℝ) + 2 by ring] at h'
    have hden_pos : 0 < (blockCum z (2 * M + 1) : ℝ) :=
      Nat.cast_pos.mpr (by simpa using blockCum_strictMono hz (show 0 < 2 * M + 1 by omega))
    rw [partialAvg_def, prefixCardIcc_blockSet_odd hz M]
    calc (1 / 2 : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) ^ (q + 1)
        = ((2 : ℝ) ^ q * ((M : ℝ) ^ (q + 1) / ((q : ℝ) + 1))) /
            ((2 * (M : ℝ) + 2) ^ (q + 1) / ((q : ℝ) + 1)) := by
          rw [show 2 * (M : ℝ) + 2 = 2 * ((M : ℝ) + 1) by ring, mul_pow, pow_succ (2 : ℝ) q,
            div_pow]
          field_simp [hqpos.ne']
      _ ≤ ((∑ k ∈ Finset.range M, z (2 * k + 2) : ℕ) : ℝ) / (blockCum z (2 * M + 1) : ℝ) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
  have hratio_up : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * (((M : ℝ) + 1) / (M : ℝ)) ^ (q + 1))
      atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      exact hadd.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ by
        have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [this]⟩)
    have hpow := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.pow (q + 1))
    rwa [one_pow, mul_one] at hpow
  have hratio_lo : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * ((M : ℝ) / ((M : ℝ) + 1)) ^ (q + 1))
      atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [sub_zero] at hsub
      refine hsub.congr fun M ↦ ?_
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      rw [one_sub_div hM1, add_sub_cancel_right]
    have hpow := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.pow (q + 1))
    rwa [one_pow, mul_one] at hpow
  have hup_le : upperCesaro A ≤ 1 / 2 := upperCesaro_blockSet_le hz fun ε hε ↦ by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hratio_up.eventually (Iio_mem_nhds (show (1 / 2 : ℝ) < 1 / 2 + ε by linarith)))
    exact eventually_atTop.mpr ⟨max 1 M₀, fun M hM ↦
      (heven_le M ((le_max_left 1 M₀).trans hM)).trans (hM₀ M ((le_max_right 1 M₀).trans hM)).le⟩
  have hlo_ge : 1 / 2 ≤ lowerCesaro A := le_lowerCesaro_blockSet hz fun ε hε ↦ by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hratio_lo.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) - ε < 1 / 2 by linarith)))
    exact eventually_atTop.mpr ⟨max 1 M₀, fun M hM ↦ (hM₀ M ((le_max_right 1 M₀).trans hM)).le.trans
      (hodd_ge M ((le_max_left 1 M₀).trans hM))⟩
  have hAmem : A ∈ cesaroFamily := mem_cesaroFamily_iff_lower_eq_upper.mpr
    (le_antisymm (lowerCesaro_le_upperCesaro A) (hup_le.trans hlo_ge))
  have hAlim : cesaroLimit A = 1 / 2 := by
    rw [cesaroLimit_eq_upperCesaro hAmem]
    exact le_antisymm hup_le ((lowerCesaro_le_upperCesaro A).trans' hlo_ge)
  let c : ℝ := ((q : ℝ) + 1) ^ ((q : ℝ) / ((q : ℝ) + 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨A, Z, c, hAmem, hAlim, (blockCum_strictMono hz).comp (fun ⦃a b⦄ h ↦ by omega), hc_pos,
    fun N ↦ ?_⟩
  have htoNat : ((nextOneGap A (Z N)).toNat : ℝ) = (2 * ((N : ℝ) + 1) + 1) ^ q + 1 := by
    rw [nextOneGap_blockSet_even hz (N + 1), ENat.toNat_natCast]; push_cast [z]; ring
  have hZ_bound : (Z N : ℝ) ≤ (2 * ((N : ℝ) + 1) + 1) ^ (q + 1) / ((q : ℝ) + 1) := by
    have h' := (hZ_pow (2 * (N + 1))).2; push_cast [Z] at h' ⊢; exact h'
  have hrpow1 :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hZ_bound (by positivity : 0 ≤ (q : ℝ) / ((q : ℝ) + 1))
  have hrpow2 : ((2 * ((N : ℝ) + 1) + 1) ^ (q + 1) / ((q : ℝ) + 1)) ^ ((q : ℝ) / ((q : ℝ) + 1)) =
      (2 * ((N : ℝ) + 1) + 1) ^ q / c := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ (q + 1),
      ← Real.rpow_mul (by positivity), show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; ring,
      mul_div_cancel₀ _ hqpos.ne', Real.rpow_natCast]
  have hmul : c * ((Z N : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1))) ≤ (2 * ((N : ℝ) + 1) + 1) ^ q :=
    (mul_le_mul_of_nonneg_left (hrpow1.trans_eq hrpow2) hc_pos.le).trans_eq
      (mul_div_cancel₀ _ hc_pos.ne')
  linarith [hmul, htoNat]

/-- For every $\varepsilon > 0$, $P_A(N)$ in Lemma `useful_lemma` cannot be sharpened to
$o(N^{1-\varepsilon})$. -/
theorem useful_lemma_one_not_isLittleO {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ cesaroFamily, cesaroLimit A = 1 / 2 ∧
      ¬ ((fun N : ℕ ↦ ((nextOneGap A N).toNat : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (1 - ε))) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 0 < q ∧ 1 - ε < (q : ℝ) / ((q : ℝ) + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n + 1, by omega, ?_⟩
    have hq1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hlt : 1 / ((n + 1 : ℕ) : ℝ) < ε := hcast ▸ hn
    have hle : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have heq : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) =
        1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by field_simp [hq1.ne']; ring
    linarith
  obtain ⟨A, Z, c, hAmem, hAlim, hZ, hc, hbound⟩ := useful_lemma_one_sharp hq.1
  refine ⟨A, hAmem, hAlim, fun ho ↦ ?_⟩
  have hZ_tend : Tendsto Z atTop atTop := hZ.tendsto_atTop
  have hcomp := (Asymptotics.isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨1, fun N hN h0 ↦
    ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) (1 - ε)).ne' h0).elim⟩)).mp ho
  have htend0 := hcomp.comp hZ_tend
  have hdiff_pos : 0 < (q : ℝ) / ((q : ℝ) + 1) - (1 - ε) := by linarith [hq.2]
  have hrpow_tend := Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hdiff_pos).comp
    (tendsto_natCast_atTop_atTop.comp hZ_tend))
  have hle : ∀ᶠ N : ℕ in atTop,
      c * ((Z N : ℝ) ^ ((q : ℝ) / ((q : ℝ) + 1) - (1 - ε))) ≤
        ((nextOneGap A (Z N)).toNat : ℝ) / ((Z N : ℝ) ^ (1 - ε)) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ by
      have hZpos : 0 < (Z N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hZ hN))
      rw [Real.rpow_sub hZpos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hbound N) (Real.rpow_pos_of_pos hZpos _).le⟩
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' atTop hle hrpow_tend) 0 htend0

/-! ### Lemma `calFproperties` (Items 1–10) -/

/-- **Lemma `calFproperties` (Item 1)**: $\emptyset, \mathbb{N} \in \mathcal{F}$ with
$\nu(\emptyset) = 0$ and $\nu(\mathbb{N}) = 1$. -/
theorem calFproperties_1 :
    (∅ : Set ℕ) ∈ cesaroFamily ∧ (Set.univ : Set ℕ) ∈ cesaroFamily ∧
      cesaroLimit ∅ = 0 ∧ cesaroLimit Set.univ = 1 :=
  ⟨empty_mem_cesaroFamily, univ_mem_cesaroFamily, cesaroLimit_empty, cesaroLimit_univ⟩

/-- **Lemma `calFproperties` (Item 2)**: For $A \in \mathcal{F}$, $A^c \in \mathcal{F}$ and
$\nu(A^c) = 1 - \nu(A)$. -/
theorem calFproperties_2 {A : Set ℕ} (hA : A ∈ cesaroFamily) :
    Aᶜ ∈ cesaroFamily ∧ cesaroLimit Aᶜ = 1 - cesaroLimit A :=
  ⟨compl_mem_cesaroFamily hA, cesaroLimit_compl hA⟩

/-- **Lemma `calFproperties` (Item 3)**: For $A, B \in \mathcal{F}$, $A \cup B \in \mathcal{F}
\iff A \cap B \in \mathcal{F}$, with $\nu(A \cup B) = \nu(A) + \nu(B) - \nu(A \cap B)$. -/
theorem calFproperties_3 {A B : Set ℕ} (hA : A ∈ cesaroFamily) (hB : B ∈ cesaroFamily) :
    (A ∪ B ∈ cesaroFamily ↔ A ∩ B ∈ cesaroFamily) ∧
      ((A ∪ B ∈ cesaroFamily ∨ A ∩ B ∈ cesaroFamily) →
        cesaroLimit (A ∪ B) = cesaroLimit A + cesaroLimit B - cesaroLimit (A ∩ B)) := by
  have h1 : A ∪ B ∈ cesaroFamily →
      A ∩ B ∈ cesaroFamily ∧ cesaroLimit (A ∪ B) =
        cesaroLimit A + cesaroLimit B - cesaroLimit (A ∩ B) := fun hU ↦ by
    have ht : Tendsto (partialAvg (A ∩ B)) atTop
        (𝓝 (cesaroLimit A + cesaroLimit B - cesaroLimit (A ∪ B))) :=
      (((tendsto_partialAvg_cesaroLimit hA).add (tendsto_partialAvg_cesaroLimit hB)).sub
        (tendsto_partialAvg_cesaroLimit hU)).congr fun N ↦ by
          have := partialAvg_union_add_inter A B N; linarith
    obtain ⟨hI, hIlim⟩ := mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto ht
    exact ⟨hI, by linarith⟩
  have h2 : A ∩ B ∈ cesaroFamily →
      A ∪ B ∈ cesaroFamily ∧ cesaroLimit (A ∪ B) =
        cesaroLimit A + cesaroLimit B - cesaroLimit (A ∩ B) := fun hI ↦
    mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto
      ((((tendsto_partialAvg_cesaroLimit hA).add (tendsto_partialAvg_cesaroLimit hB)).sub
        (tendsto_partialAvg_cesaroLimit hI)).congr fun N ↦ by
          have := partialAvg_union_add_inter A B N; linarith)
  exact ⟨⟨fun hU ↦ (h1 hU).1, fun hI ↦ (h2 hI).1⟩, fun h ↦ h.elim (fun hU ↦ (h1 hU).2)
    (fun hI ↦ (h2 hI).2)⟩

/-- **Lemma `calFproperties` (Item 4)**: Subadditivity $\nu^+(A \cup B) \le \nu^+(A) + \nu^+(B)$,
and $\nu(A \cup B) \le \nu(A) + \nu(B)$ when $A, B, A \cup B \in \mathcal{F}$. -/
theorem calFproperties_4 (A B : Set ℕ) :
    upperCesaro (A ∪ B) ≤ upperCesaro A + upperCesaro B ∧
      (A ∈ cesaroFamily → B ∈ cesaroFamily → A ∪ B ∈ cesaroFamily →
        cesaroLimit (A ∪ B) ≤ cesaroLimit A + cesaroLimit B) :=
  ⟨upperCesaro_union_le A B, fun hA hB hU ↦ by
    rw [cesaroLimit_eq_upperCesaro hU, cesaroLimit_eq_upperCesaro hA,
      cesaroLimit_eq_upperCesaro hB]
    exact upperCesaro_union_le A B⟩

/-- **Lemma `calFproperties` (Item 5a–5d)**: For $A \subseteq B$, monotonicity of $\nu^+$ and
$\nu^-$ and difference inequalities for $B \setminus A$. -/
theorem calFproperties_5_upper_lower {A B : Set ℕ} (hAB : A ⊆ B) :
    upperCesaro A ≤ upperCesaro B ∧ upperCesaro B - upperCesaro A ≤ upperCesaro (B \ A) ∧
      lowerCesaro A ≤ lowerCesaro B ∧ lowerCesaro (B \ A) ≤ lowerCesaro B - lowerCesaro A :=
  ⟨upperCesaro_mono hAB, upperCesaro_sdiff_ge hAB, lowerCesaro_mono hAB, lowerCesaro_sdiff_le hAB⟩

/-- **Lemma `calFproperties` (Item 5e–5h)**: For $A \subseteq B$ with $A, B \in \mathcal{F}$,
$\nu(A) \le \nu(B)$, $B \setminus A \in \mathcal{F}$, $\nu(B \setminus A) = \nu(B) - \nu(A)$,
and $\nu(A) = \nu(B) \iff B \setminus A \in \mathcal{N}$. -/
theorem calFproperties_5_cesaro {A B : Set ℕ} (hAB : A ⊆ B) (hA : A ∈ cesaroFamily)
    (hB : B ∈ cesaroFamily) :
    cesaroLimit A ≤ cesaroLimit B ∧ B \ A ∈ cesaroFamily ∧
      cesaroLimit (B \ A) = cesaroLimit B - cesaroLimit A ∧
      (cesaroLimit A = cesaroLimit B ↔ B \ A ∈ nullSets) := by
  have hsdiff := sdiff_mem_cesaroFamily hAB hA hB
  have hlim := cesaroLimit_sdiff hAB hA hB
  refine ⟨cesaroLimit_mono hA hB hAB, hsdiff, hlim, ?_⟩
  rw [mem_nullSets_iff_mem_and_limit_zero, hlim]
  exact ⟨fun heq ↦ ⟨hsdiff, sub_eq_zero.mpr heq.symm⟩, fun ⟨_, h0⟩ ↦ (sub_eq_zero.mp h0).symm⟩

/-- **Lemma `calFproperties` (Item 6)**: Hereditary closure of $\mathcal{N}$, invariance of
$\nu^+$ under null-set operations, and preservation of $\mathcal{F}$. -/
theorem calFproperties_6 {A : Set ℕ} (hA : A ∈ nullSets) :
    (∀ {B : Set ℕ}, B ⊆ A → B ∈ nullSets) ∧
      (∀ C : Set ℕ, A ∩ C ∈ nullSets ∧ A \ C ∈ nullSets) ∧
      (∀ C : Set ℕ, upperCesaro (A ∪ C) = upperCesaro C ∧
        upperCesaro (C \ A) = upperCesaro C) ∧
      (∀ {C : Set ℕ}, C ∈ cesaroFamily → A ∪ C ∈ cesaroFamily ∧ C \ A ∈ cesaroFamily) :=
  ⟨fun hBA ↦ mem_nullSets_subset hA hBA,
    fun C ↦ ⟨inter_mem_nullSets_left hA C, sdiff_mem_nullSets_left hA C⟩,
    fun C ↦ ⟨upperCesaro_union_null hA C, upperCesaro_sdiff_null hA C⟩,
    fun hC ↦ ⟨union_mem_cesaroFamily_of_null hA hC, sdiff_mem_cesaroFamily_of_null hA hC⟩⟩

/-- Finite disjoint additivity of `partialAvg`. -/
lemma partialAvg_biUnion_disjoint {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hd : (s : Set ι).PairwiseDisjoint A) (N : ℕ) :
    partialAvg (⋃ i ∈ s, A i) N = ∑ i ∈ s, partialAvg (A i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      have hdisj : Disjoint (A a) (⋃ i ∈ t, A i) := Set.disjoint_iUnion₂_right.mpr fun i hit ↦
        hd (by simp) (by simp [hit]) (ne_of_mem_of_not_mem hit hat).symm
      rw [show (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i by ext x; simp,
        Finset.sum_insert hat]
      exact (partialAvg_union_disjoint hdisj N).trans (congrArg _ (ih (hd.subset (by simp))))

/-- **Lemma `calFproperties` (Item 7)**: Finite pairwise disjoint unions of sets in $\mathcal{F}$
lie in $\mathcal{F}$ with $\nu$ equal to the sum. -/
theorem calFproperties_7 {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hd : (s : Set ι).PairwiseDisjoint A) (hF : ∀ i ∈ s, A i ∈ cesaroFamily) :
    (⋃ i ∈ s, A i) ∈ cesaroFamily ∧
      cesaroLimit (⋃ i ∈ s, A i) = ∑ i ∈ s, cesaroLimit (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using empty_mem_cesaroFamily, by simp⟩
  | @insert a t hat ih =>
      obtain ⟨ht_mem, ht_lim⟩ := ih (hd.subset (by simp))
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have ha_mem := hF a (Finset.mem_insert_self a t)
      have hdisj : Disjoint (A a) (⋃ i ∈ t, A i) := Set.disjoint_iUnion₂_right.mpr fun i hit ↦
        hd (by simp) (by simp [hit]) (ne_of_mem_of_not_mem hit hat).symm
      rw [show (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i by ext x; simp,
        Finset.sum_insert hat]
      exact ⟨union_mem_cesaroFamily_of_disjoint hdisj ha_mem ht_mem,
        (cesaroLimit_union_of_disjoint hdisj ha_mem ht_mem).trans (congrArg _ ht_lim)⟩

/-- Finite-index (`Fin K`) specialization of `calFproperties_7`. -/
theorem calFproperties_7_fin {K : ℕ} {A : Fin K → Set ℕ} (hd : Pairwise (Disjoint on A))
    (hF : ∀ k : Fin K, A k ∈ cesaroFamily) :
    (⋃ k : Fin K, A k) ∈ cesaroFamily ∧
      cesaroLimit (⋃ k : Fin K, A k) = ∑ k : Fin K, cesaroLimit (A k) := by
  rw [show (⋃ k : Fin K, A k) = ⋃ k ∈ Finset.univ, A k by ext x; simp]
  exact calFproperties_7 Finset.univ (fun a _ b _ hab ↦ hd hab) (fun k _ ↦ hF k)

/-- **Lemma `calFproperties` (Item 8)**: Superadditivity / supremum lower bound for $\nu^-$ on
arbitrary unions and countable pairwise disjoint unions. -/
theorem calFproperties_8 :
    (∀ C : Set (Set ℕ), unitSup (lowerCesaro '' C) ≤ lowerCesaro (⋃₀ C)) ∧
      (∀ {A : ℕ → Set ℕ}, Pairwise (Disjoint on A) → (∀ k, A k ∈ cesaroFamily) →
        Summable (fun k ↦ cesaroLimit (A k)) ∧
          ∑' k, cesaroLimit (A k) ≤ lowerCesaro (⋃ k, A k)) := by
  refine ⟨fun C ↦ unitSup_le (lowerCesaro_nonneg _) ?_, fun {A} hd hF ↦ ?_⟩
  · rintro _ ⟨A, hAC, rfl⟩
    exact lowerCesaro_mono (Set.subset_sUnion_of_mem hAC)
  · have hpart : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, cesaroLimit (A k) ≤ lowerCesaro (⋃ k, A k) := fun n ↦ by
      obtain ⟨hmem, hlim⟩ := calFproperties_7 (Finset.range n)
        (fun a _ b _ hab ↦ hd hab) (fun k _ ↦ hF k)
      rw [← hlim, cesaroLimit_eq_lowerCesaro hmem]
      exact lowerCesaro_mono (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion A k)
    have hsum := summable_of_sum_range_le (fun k ↦ cesaroLimit_nonneg (A k))
      fun n ↦ (hpart n).trans (lowerCesaro_le_one _)
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma chain_sUnion_inter_Icc_eq {C : Set (Set ℕ)} (hne : C.Nonempty)
    (hC : IsChain (· ⊆ ·) C) (N : ℕ) :
    ∃ A ∈ C, (⋃₀ C) ∩ Set.Icc 1 N = A ∩ Set.Icc 1 N := by
  have hfin : ((⋃₀ C) ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hcover : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ ⋃₀ C → ∃ A ∈ C, (F : Set ℕ) ⊆ A := fun F hFC ↦ by
    induction F using Finset.induction_on with
    | empty => obtain ⟨A, hA⟩ := hne; exact ⟨A, hA, by simp⟩
    | @insert x t hxt ih =>
        have hxmem : x ∈ (insert x t : Finset ℕ) := Finset.mem_insert_self x t
        obtain ⟨Ax, hAxC, hxAx⟩ := Set.mem_sUnion.mp (hFC (Finset.mem_coe.mpr hxmem))
        obtain ⟨At, hAtC, htAt⟩ :=
          ih ((Finset.coe_subset.mpr (Finset.subset_insert x t)).trans hFC)
        by_cases hEq : Ax = At
        · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
          · rw [hxy]; exact hxAx
          · exact hEq ▸ htAt hyt
        · rcases hC.total hAxC hAtC with hsub | hsub
          · refine ⟨At, hAtC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hsub hxAx
            · exact htAt hyt
          · refine ⟨Ax, hAxC, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hxy | hyt
            · rw [hxy]; exact hxAx
            · exact hsub (htAt hyt)
  obtain ⟨A, hAC, hsub⟩ := hcover hfin.toFinset (by simp)
  exact ⟨A, hAC, Subset.antisymm (fun x hx ↦ ⟨hsub (by simpa using hx), hx.2⟩)
    (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hAC))⟩

/-- **Lemma `calFproperties` (Item 9a–9b)**: On any chain $\mathcal{C}$ with
$\nu_N(A) \le \nu^+(A)$ for all $A \in \mathcal{C}$ and $N \in \mathbb{N}$,
$\nu^+(\bigcup \mathcal{C}) = \sup_{A \in \mathcal{C}} \nu^+(A)$, and if
$\mathcal{C} \subseteq \mathcal{F}$ then $\bigcup \mathcal{C} \in \mathcal{F}$ with
$\nu(\bigcup \mathcal{C}) = \sup_{A \in \mathcal{C}} \nu(A)$. -/
theorem calFproperties_9 {C : Set (Set ℕ)} (hC : IsChain (· ⊆ ·) C)
    (hle : ∀ A ∈ C, ∀ N : ℕ, partialAvg A N ≤ upperCesaro A) :
    upperCesaro (⋃₀ C) = unitSup (upperCesaro '' C) ∧
      (C ⊆ cesaroFamily →
        ⋃₀ C ∈ cesaroFamily ∧ cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C)) := by
  have hup : upperCesaro (⋃₀ C) = unitSup (upperCesaro '' C) := by
    by_cases hne : C.Nonempty
    · refine le_antisymm (Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc
        (Eventually.of_forall fun N ↦ ?_)) (unitSup_le (upperCesaro_nonneg _)
        (by rintro _ ⟨A, hAC, rfl⟩; exact upperCesaro_mono (Set.subset_sUnion_of_mem hAC)))
      rw [← partialAvg_def]
      obtain ⟨A, hAC, hinter⟩ := chain_sUnion_inter_Icc_eq hne hC N
      have hbdd : BddAbove (upperCesaro '' C) :=
        ⟨1, by rintro _ ⟨B, _, rfl⟩; exact upperCesaro_le_one B⟩
      exact (partialAvg_eq_of_inter_Icc_eq hinter).trans_le
        ((hle A hAC N).trans (le_unitSup hbdd (Set.mem_image_of_mem _ hAC)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  refine ⟨hup, fun hF ↦ ?_⟩
  have himg_lo : lowerCesaro '' C = cesaroLimit '' C := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_lowerCesaro (hF hAC))⟩,
      fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_lowerCesaro (hF hAC)).symm⟩⟩
  have himg_hi : upperCesaro '' C = cesaroLimit '' C := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_upperCesaro (hF hAC))⟩,
      fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_upperCesaro (hF hAC)).symm⟩⟩
  have hup_eq : upperCesaro (⋃₀ C) = unitSup (cesaroLimit '' C) :=
    hup.trans (congrArg unitSup himg_hi)
  have heq : lowerCesaro (⋃₀ C) = upperCesaro (⋃₀ C) :=
    le_antisymm (lowerCesaro_le_upperCesaro _) (hup_eq.symm ▸ himg_lo ▸ calFproperties_8.1 C)
  have hmem := mem_cesaroFamily_iff_lower_eq_upper.mpr heq
  exact ⟨hmem, (cesaroLimit_eq_upperCesaro hmem).trans hup_eq⟩

/-- **Lemma `calFproperties` (Item 9, countable disjoint union)**: If $\{A_k\} \subseteq
\mathcal{F}$ are pairwise disjoint with $\nu_N(A_k) \le \nu(A_k)$ for all $k, N$, then
$\bigcup_k A_k \in \mathcal{F}$ and $\nu(\bigcup_k A_k) = \sum_{k=0}^\infty \nu(A_k)$. -/
theorem calFproperties_9_countable {A : ℕ → Set ℕ} (hd : Pairwise (Disjoint on A))
    (hF : ∀ k : ℕ, A k ∈ cesaroFamily)
    (hle : ∀ k N : ℕ, partialAvg (A k) N ≤ cesaroLimit (A k)) :
    (⋃ k : ℕ, A k) ∈ cesaroFamily ∧
      cesaroLimit (⋃ k : ℕ, A k) = ∑' k : ℕ, cesaroLimit (A k) := by
  let B : ℕ → Set ℕ := fun k ↦ ⋃ i ∈ Finset.Iic k, A i
  have hB_chain : IsChain (· ⊆ ·) (Set.range B) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    rcases le_total a b with hab | hba
    · exact Or.inl (Set.iUnion₂_subset fun i hi ↦ Set.subset_biUnion_of_mem
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hab)))
    · exact Or.inr (Set.iUnion₂_subset fun i hi ↦ Set.subset_biUnion_of_mem
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hba)))
  have hB_props : ∀ k : ℕ, B k ∈ cesaroFamily ∧
      cesaroLimit (B k) = ∑ i ∈ Finset.Iic k, cesaroLimit (A i) := fun k ↦
    calFproperties_7 (Finset.Iic k) (fun a _ b _ hab ↦ hd hab) (fun i _ ↦ hF i)
  have hB_le : ∀ C ∈ Set.range B, ∀ N : ℕ, partialAvg C N ≤ upperCesaro C := by
    rintro _ ⟨k, rfl⟩ N
    rw [partialAvg_biUnion_disjoint (Finset.Iic k) (fun a _ b _ hab ↦ hd hab) N,
      ← cesaroLimit_eq_upperCesaro (hB_props k).1, (hB_props k).2]
    exact Finset.sum_le_sum fun i _ ↦ hle i N
  obtain ⟨hU_mem, hU_lim⟩ :=
    (calFproperties_9 hB_chain hB_le).2 (by rintro _ ⟨k, rfl⟩; exact (hB_props k).1)
  have hU_eq : ⋃₀ Set.range B = ⋃ k : ℕ, A k := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_iUnion, B]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl⟩, hx⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨i, _, hxi⟩
      exact ⟨i, hxi⟩
    · rintro ⟨k, hxk⟩
      exact ⟨B k, ⟨k, rfl⟩, Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Iic.mpr le_rfl, hxk⟩⟩
  have hsum := (calFproperties_8.2 hd hF).1
  have hsup_eq : unitSup (cesaroLimit '' Set.range B) = ∑' k : ℕ, cesaroLimit (A k) := by
    refine le_antisymm (unitSup_le (tsum_nonneg fun k ↦ cesaroLimit_nonneg (A k)) ?_) ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [(hB_props k).2, show Finset.Iic k = Finset.range (k + 1) by ext; simp]
      exact hsum.sum_le_tsum (Finset.range (k + 1)) fun j _ ↦ cesaroLimit_nonneg (A j)
    · have ht := ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        change ∑ i ∈ Finset.range (k + 1), cesaroLimit (A i) = cesaroLimit (B k)
        rw [(hB_props k).2]; congr 1; ext x; simp
      refine le_of_tendsto ht (Eventually.of_forall fun k ↦ le_unitSup
        ⟨1, by rintro _ ⟨X, _, rfl⟩; exact cesaroLimit_le_one X⟩ ⟨B k, ⟨k, rfl⟩, rfl⟩)
  rw [hU_eq] at hU_mem hU_lim
  exact ⟨hU_mem, hU_lim.trans hsup_eq⟩

/-- **Lemma `calFproperties` (Item 10)**: If $\mathcal{C} \subseteq \mathcal{F}$ and
$\sup_{A \in \mathcal{C}} \nu(A) = 1$, then $\bigcup \mathcal{C} \in \mathcal{F}$ with limit $1$;
likewise for countable pairwise disjoint $A_k \in \mathcal{F}$ with $\sum_k \nu(A_k) = 1$. -/
theorem calFproperties_10 :
    (∀ {C : Set (Set ℕ)}, C ⊆ cesaroFamily → unitSup (cesaroLimit '' C) = 1 →
      ⋃₀ C ∈ cesaroFamily ∧ cesaroLimit (⋃₀ C) = 1) ∧
      (∀ {A : ℕ → Set ℕ}, Pairwise (Disjoint on A) → (∀ k, A k ∈ cesaroFamily) →
        ∑' k, cesaroLimit (A k) = 1 →
        (⋃ k, A k) ∈ cesaroFamily ∧ cesaroLimit (⋃ k, A k) = 1) := by
  refine ⟨fun {C} hF hsup ↦ ?_, fun {A} hd hF htsum ↦ ?_⟩
  · have himg : lowerCesaro '' C = cesaroLimit '' C := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_lowerCesaro (hF hAC))⟩,
        fun ⟨A, hAC, hy⟩ ↦ ⟨A, hAC, hy ▸ (cesaroLimit_eq_lowerCesaro (hF hAC)).symm⟩⟩
    have hlow : 1 ≤ lowerCesaro (⋃₀ C) := hsup ▸ himg ▸ calFproperties_8.1 C
    have hmem := mem_cesaroFamily_iff_lower_eq_upper.mpr
      (le_antisymm (lowerCesaro_le_upperCesaro _) ((upperCesaro_le_one _).trans hlow))
    exact ⟨hmem, (cesaroLimit_eq_lowerCesaro hmem).trans (le_antisymm (lowerCesaro_le_one _) hlow)⟩
  · have hlow : 1 ≤ lowerCesaro (⋃ k, A k) := htsum ▸ (calFproperties_8.2 hd hF).2
    have hmem := mem_cesaroFamily_iff_lower_eq_upper.mpr
      (le_antisymm (lowerCesaro_le_upperCesaro _) ((upperCesaro_le_one _).trans hlow))
    exact ⟨hmem, (cesaroLimit_eq_lowerCesaro hmem).trans (le_antisymm (lowerCesaro_le_one _) hlow)⟩

/-! ### Concluding Example for Property 9 (`dyadicOddSet`) -/

/-- The dyadic-odd set $D_k := \{2^k m : m \text{ odd},\, m \ge 3\}$ (`main.tex:361`). -/
@[expose] def dyadicOddSet (k : ℕ) : Set ℕ :=
  {n : ℕ | ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ n = 2 ^ k * m}

/-- Unfolding formula for `dyadicOddSet`. -/
lemma dyadicOddSet_def (k : ℕ) :
    dyadicOddSet k = {n : ℕ | ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ n = 2 ^ k * m} := rfl

/-- Characterization of `dyadicOddSet k` as a punctured residue class modulo $2^{k+1}$. -/
lemma dyadicOddSet_eq_mod_sdiff (k : ℕ) :
    dyadicOddSet k = {n : ℕ | n % 2 ^ (k + 1) = 2 ^ k % 2 ^ (k + 1)} \ {2 ^ k} := by
  have hpow : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; linarith [Nat.one_le_pow k 2 (by omega)]
  have hmod : 2 ^ k % 2 ^ (k + 1) = 2 ^ k := Nat.mod_eq_of_lt hpow
  ext n
  simp only [dyadicOddSet_def, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hmod]
  constructor
  · rintro ⟨m, ⟨t, rfl⟩, hm3, rfl⟩
    have hmul : 2 ^ k * (2 * t + 1) = 2 ^ (k + 1) * t + 2 ^ k := by rw [pow_succ]; ring
    refine ⟨by rw [hmul, Nat.mul_add_mod_self_left, hmod], fun heq ↦ ?_⟩
    have := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) k)
      (by simpa using heq : 2 ^ k * (2 * t + 1) = 2 ^ k * 1)
    omega
  · rintro ⟨hrem, hne⟩
    let t := n / 2 ^ (k + 1)
    have hdiv : 2 ^ (k + 1) * t + 2 ^ k = n := by
      have hdm := Nat.div_add_mod n (2 ^ (k + 1)); dsimp [t]; rw [hrem] at hdm; exact hdm
    have ht1 : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
      rw [ht0, mul_zero, zero_add] at hdiv; exact hne hdiv.symm
    exact ⟨2 * t + 1, ⟨t, rfl⟩, by omega, by rw [← hdiv, pow_succ]; ring⟩

/-- Each $D_k \in \mathcal{F}$ with $\nu(D_k) = 2^{-(k+1)}$ and $\nu_N(D_k) \le \nu(D_k)$ for all
$N$. -/
theorem dyadicOddSet_mem_cesaroFamily (k : ℕ) :
    dyadicOddSet k ∈ cesaroFamily ∧
      cesaroLimit (dyadicOddSet k) = 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ∧
      ∀ N : ℕ, partialAvg (dyadicOddSet k) N ≤ cesaroLimit (dyadicOddSet k) := by
  have hne_pow : 2 ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by decide)
  obtain ⟨hmod_mem, hmod_lim⟩ := cesaroLimit_mod hne_pow (2 ^ k)
  have hsing : ({2 ^ k} : Set ℕ) ∈ nullSets := finite_mem_nullSets (Set.finite_singleton _)
  have hsub : {2 ^ k} ⊆ {n : ℕ | n % 2 ^ (k + 1) = 2 ^ k % 2 ^ (k + 1)} := by simp
  have hmem : dyadicOddSet k ∈ cesaroFamily :=
    (dyadicOddSet_eq_mod_sdiff k).symm ▸ sdiff_mem_cesaroFamily_of_null hsing hmod_mem
  have hlim : cesaroLimit (dyadicOddSet k) = 1 / ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [dyadicOddSet_eq_mod_sdiff, cesaroLimit_sdiff hsub
      (mem_nullSets_iff_mem_and_limit_zero.mp hsing).1 hmod_mem, hmod_lim,
      (mem_nullSets_iff_mem_and_limit_zero.mp hsing).2, sub_zero]
  refine ⟨hmem, hlim, fun N ↦ ?_⟩
  rw [hlim, partialAvg_def]
  have hsub_img : dyadicOddSet k ∩ Set.Icc 1 N ⊆
      (fun t : ℕ ↦ 2 ^ (k + 1) * t + 2 ^ k) '' Set.Icc 1 (N / 2 ^ (k + 1)) := by
    rintro n ⟨⟨m, ⟨t, rfl⟩, hm3, rfl⟩, _, hnN⟩
    have hmul : 2 ^ k * (2 * t + 1) = 2 ^ (k + 1) * t + 2 ^ k := by rw [pow_succ]; ring
    refine ⟨t, ⟨by omega, (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr ?_⟩, hmul.symm⟩
    have hle_sum : 2 ^ (k + 1) * t ≤ 2 ^ k * (2 * t + 1) := by rw [hmul]; exact Nat.le_add_right _ _
    rw [mul_comm]; exact hle_sum.trans hnN
  have hfin := Set.finite_Icc 1 (N / 2 ^ (k + 1))
  have hcard : Dynamics.prefixCardIcc (dyadicOddSet k) N ≤ N / 2 ^ (k + 1) := by
    rw [Dynamics.prefixCardIcc_def]
    calc (dyadicOddSet k ∩ Set.Icc 1 N).ncard
        ≤ ((fun t : ℕ ↦ 2 ^ (k + 1) * t + 2 ^ k) '' Set.Icc 1 (N / 2 ^ (k + 1))).ncard :=
          Set.ncard_le_ncard hsub_img (hfin.image _)
      _ ≤ (Set.Icc 1 (N / 2 ^ (k + 1))).ncard := Set.ncard_image_le hfin
      _ = N / 2 ^ (k + 1) := by simp [← Finset.coe_Icc, Nat.card_Icc]
  have hcast : (Dynamics.prefixCardIcc (dyadicOddSet k) N : ℝ) ≤
      (N : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := (Nat.cast_le.mpr hcard).trans
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (2 ^ (k + 1))))
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)) (by positivity), one_mul]
    rw [le_div_iff₀ (by positivity)] at hcast; linarith

/-- Pairwise disjointness and union identity for `dyadicOddSet`, giving
$\bigcup_{k=0}^\infty D_k \in \mathcal{F}$ with $\nu = 1$ via Property 9 and showing that the
powers of $2$ form a null set. -/
theorem iUnion_dyadicOddSet_mem_cesaroFamily :
    Pairwise (Disjoint on dyadicOddSet) ∧
      (⋃ k : ℕ, dyadicOddSet k) = {n : ℕ | 0 < n} \ Set.range (2 ^ ·) ∧
      (⋃ k : ℕ, dyadicOddSet k) ∈ cesaroFamily ∧
      cesaroLimit (⋃ k : ℕ, dyadicOddSet k) = 1 ∧
      Set.range (2 ^ ·) ∈ nullSets := by
  have hd : Pairwise (Disjoint on dyadicOddSet) := fun a b hab ↦ by
    rw [onFun, Set.disjoint_left]
    rintro n ⟨m₁, hm₁O, hm₁3, rfl⟩ ⟨m₂, hm₂O, hm₂3, heq⟩
    have aux : ∀ a b m₁ m₂ : ℕ, a < b → Odd m₁ → 2 ^ a * m₁ = 2 ^ b * m₂ → False := by
      intro a b m₁ m₂ hlt hm₁ heq'
      have hpow : 2 ^ b = 2 ^ a * (2 * 2 ^ (b - (a + 1))) := by
        calc 2 ^ b = 2 ^ (a + 1 + (b - (a + 1))) := by rw [Nat.add_sub_cancel' hlt]
          _ = 2 ^ a * (2 * 2 ^ (b - (a + 1))) := by rw [pow_add, pow_add, pow_one, mul_assoc]
      rw [hpow, mul_assoc] at heq'
      have hm1 : m₁ = 2 * 2 ^ (b - (a + 1)) * m₂ := by
        simpa [mul_assoc] using Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) a) heq'
      exact Nat.not_even_iff_odd.mpr hm₁ ⟨2 ^ (b - (a + 1)) * m₂, by rw [hm1]; ring⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact aux a b m₁ m₂ hlt hm₁O heq
    · exact aux b a m₂ m₁ hgt hm₂O heq.symm
  have hunion : (⋃ k : ℕ, dyadicOddSet k) = {n : ℕ | 0 < n} \ Set.range (2 ^ ·) := by
    ext n
    simp only [Set.mem_iUnion, dyadicOddSet_def, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro ⟨k, m, hmO, hm3, rfl⟩
      refine ⟨mul_pos (pow_pos (by omega) k) (by omega), fun ⟨j, hj⟩ ↦ ?_⟩
      by_cases hjk : j ≤ k
      · have heq : 2 ^ j * 1 = 2 ^ j * (2 ^ (k - j) * m) := by
          rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hjk, hj]
        have h1 : 1 = 2 ^ (k - j) * m := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) j) heq
        have h2 : 1 ≤ 2 ^ (k - j) := Nat.one_le_pow (k - j) 2 (by omega)
        nlinarith
      · have hklt : k < j := lt_of_not_ge hjk
        have hpow : 2 ^ j = 2 ^ k * (2 * 2 ^ (j - (k + 1))) := by
          calc 2 ^ j = 2 ^ (k + 1 + (j - (k + 1))) := by rw [Nat.add_sub_cancel' hklt]
            _ = 2 ^ k * (2 * 2 ^ (j - (k + 1))) := by rw [pow_add, pow_add, pow_one, mul_assoc]
        have hm : 2 * 2 ^ (j - (k + 1)) = m := by
          have hmul : 2 ^ k * (2 * 2 ^ (j - (k + 1))) = 2 ^ k * m := hpow ▸ hj
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) k) hmul
        exact Nat.not_even_iff_odd.mpr hmO ⟨2 ^ (j - (k + 1)), by rw [← hm]; ring⟩
    · intro ⟨hnpos, hnotpow⟩
      induction n using Nat.strong_induction_on with
      | _ n ih =>
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | hnO
          · obtain ⟨k, m, hmO, hm3, htm⟩ := ih t (by omega) (by omega)
              fun ⟨j, hj⟩ ↦ hnotpow ⟨j + 1, by rw [pow_succ', hj]; ring⟩
            exact ⟨k + 1, m, hmO, hm3, by rw [pow_succ', mul_assoc, ← htm]; ring⟩
          · have hn1 : n ≠ 1 := fun h1 ↦ hnotpow ⟨0, by simpa using h1.symm⟩
            rcases hnO with ⟨t, rfl⟩; exact ⟨0, 2 * t + 1, ⟨t, rfl⟩, by omega, by simp⟩
  obtain ⟨hmem, hlim⟩ := calFproperties_9_countable hd
    (fun k ↦ (dyadicOddSet_mem_cesaroFamily k).1)
    (fun k N ↦ (dyadicOddSet_mem_cesaroFamily k).2.2 N)
  have htsum : (∑' k : ℕ, cesaroLimit (dyadicOddSet k)) = 1 := by
    have hfun : (fun k : ℕ ↦ cesaroLimit (dyadicOddSet k)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
      rw [(dyadicOddSet_mem_cesaroFamily k).2.1]
      push_cast; rw [pow_succ', one_div, one_div, inv_pow, mul_inv, mul_comm]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hlim1 : cesaroLimit (⋃ k : ℕ, dyadicOddSet k) = 1 := hlim.trans htsum
  have hpos_set : {n : ℕ | 0 < n} ∈ cesaroFamily ∧ cesaroLimit {n : ℕ | 0 < n} = 1 := by
    have heq : {n : ℕ | 0 < n} = (Set.univ : Set ℕ) \ {0} := by ext x; simp; omega
    have h0 : ({0} : Set ℕ) ∈ nullSets := finite_mem_nullSets (Set.finite_singleton 0)
    rw [heq]
    exact ⟨sdiff_mem_cesaroFamily_of_null h0 univ_mem_cesaroFamily, by
      rw [cesaroLimit_sdiff (Set.subset_univ _) (mem_nullSets_iff_mem_and_limit_zero.mp h0).1
        univ_mem_cesaroFamily, cesaroLimit_univ, (mem_nullSets_iff_mem_and_limit_zero.mp h0).2,
        sub_zero]⟩
  have hdiff_null := (calFproperties_5_cesaro (hunion ▸ Set.sdiff_subset) hmem hpos_set.1).2.2.2.mp
    (hlim1.trans hpos_set.2.symm)
  have hpow_eq : {n : ℕ | 0 < n} \ (⋃ k : ℕ, dyadicOddSet k) = Set.range (2 ^ ·) := by
    rw [hunion]; ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_range, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ ↦ h hx, fun ⟨k, hk⟩ ↦ ⟨hk ▸ pow_pos (by omega) k, fun _ ↦ ⟨k, hk⟩⟩⟩
  exact ⟨hd, hunion, hmem, hlim1, hpow_eq ▸ hdiff_null⟩

end Papers.arxiv_2107_01020
