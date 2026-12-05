module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.NaturalGrammar
public import Papers.arxiv_2102_02777.RationalInflation
public import Mathlib.RingTheory.PowerSeries.Basic

import Papers.arxiv_2102_02777.PermutedAndFactorization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Bertrand
import TauCeti.NumberTheory.PrimeCounting

/-!
# OEIS A082582, Generating Function, and Natural RPF Stripes

Unconditional formalization of `thm:A082582` (Section 2.8) and Section 5.1 of Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), under standard
Lean axioms.

## Main declarations

* `oeisA082582`, `oeisA082582_add_two_add`, `oeisA082582_first_fourteen`: recurrence, positivity,
  and initial terms of OEIS sequence A082582.
* `stdMinNatWords`, `mem_stdMinNatWords_iff`, `card_stdMinNatWords`,
  `ncard_stdMinNatRPFLang_conjecture_5_1`, `stdMinNatWords_three`: unconditional proof of
  `thm:A082582` enumerating `𝒟_{r_min}` by semilength / length.
* `stdMinNatGF`, `stdMinNatGF_quadratic_eq`, `stdMinNatGF_discriminant_eq`: algebraic generating
  function in `PowerSeries ℚ`.
* `powerTowerTwo`, `rpfNatEval_le_powerTowerTwo`, `rpfNatSpellWord_powerTowerTwo`: Bertrand-based
  power-tower bound showing finiteness of every stripe.
* `stripe`, `IsTrivialStripe`, `mem_stripe_iff`, `stripe_length_le_of_subseq`, `length_stripe`,
  `stripe_zero`–`stripe_five`: stripes `θ(k)` and exact values for `k ≤ 5`.
* `head_stripe_eq_nthPrime`, `not_entails_of_mem_stripe`,
  `not_exists_mem_stripe_entails_nthPrime`, `getLast_stripe_eq_powerTowerTwo`: unconditional proofs
  of all three Section 5.1 stripe pattern observations for every `k ≥ 2`.

## Source correspondence & notes

* `RPFs.tex` Section 2.8 (`thm:A082582`, lines 1183–1190) and Section 5.1 (`def:Stripe`, lines
  1777–1796).
* Source notes: `thm:A082582` and all three Section 5.1 stripe patterns hold unconditionally.
-/

public section

namespace Papers.arxiv_2102_02777

/-! ### Part 1: OEIS A082582 and enumeration of `𝒟_{r_min}` -/

private lemma list_range_map_sum_eq_finset_sum (r : ℕ) (f : ℕ → ℕ) :
    ((List.range r).map f).sum = ∑ i ∈ Finset.range r, f i := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Sequence OEIS A082582 (0-indexed so `oeisA082582 k` counts minimal natural RPF words of
semilength `k`, corresponding to `a_{k+1}` in 1-based indexing). -/
def oeisA082582 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    ((List.range (k + 2)).attach.map fun i ↦
      oeisA082582 i.1 * oeisA082582 (k + 1 - i.1)).sum - oeisA082582 k
termination_by n => n
decreasing_by
  · exact List.mem_range.mp i.2
  · have := List.mem_range.mp i.2; omega
  · omega

@[simp] theorem oeisA082582_zero : oeisA082582 0 = 1 := by rw [oeisA082582]
@[simp] theorem oeisA082582_one : oeisA082582 1 = 1 := by rw [oeisA082582]

private lemma oeisA082582_add_two_eq (k : ℕ) :
    oeisA082582 (k + 2) =
      (∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i)) -
        oeisA082582 k := by
  conv_lhs => rw [oeisA082582]
  have hmap :
      ((List.range (k + 2)).attach.map fun i ↦ oeisA082582 i.1 * oeisA082582 (k + 1 - i.1)) =
        (List.range (k + 2)).map fun i ↦ oeisA082582 i * oeisA082582 (k + 1 - i) := by
    refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hmap, list_range_map_sum_eq_finset_sum]

private lemma oeisA082582_pos_and_le :
    ∀ n : ℕ, 0 < oeisA082582 n ∧
      (∀ k, n = k + 2 →
        oeisA082582 k < ∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact ⟨by simp, fun _ h ↦ by omega⟩
    · exact ⟨by simp, fun _ h ↦ by omega⟩
    · have hk1 : 0 < oeisA082582 (k + 1) := (ih (k + 1) (by omega)).1
      have hsplit :
          (∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i)) =
            (∑ i ∈ Finset.range k, oeisA082582 i * oeisA082582 (k + 1 - i)) +
              oeisA082582 k * oeisA082582 1 + oeisA082582 (k + 1) * oeisA082582 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]; simp
      have hlt : oeisA082582 k <
          ∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i) := by
        rw [hsplit, oeisA082582_zero, oeisA082582_one, mul_one, mul_one]; omega
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [oeisA082582_add_two_eq]; omega
      · obtain rfl : m = k := by omega
        exact hlt

/-- Every term `oeisA082582 k` is strictly positive. -/
theorem oeisA082582_pos (k : ℕ) : 0 < oeisA082582 k :=
  (oeisA082582_pos_and_le k).1

/-- Additive quadratic recurrence for OEIS A082582. -/
theorem oeisA082582_add_two_add (k : ℕ) :
    oeisA082582 (k + 2) + oeisA082582 k =
      ∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i) := by
  have hlt := (oeisA082582_pos_and_le (k + 2)).2 k rfl
  rw [oeisA082582_add_two_eq]
  exact Nat.sub_add_cancel hlt.le

private def oeisPrefix14 : List ℕ :=
  [1, 1, 1, 2, 5, 13, 35, 97, 275, 794, 2327, 6905, 20705, 62642]

private lemma oeisPrefix14_rec :
    ∀ k ∈ List.range 12,
      oeisPrefix14[k + 2]?.getD 0 + oeisPrefix14[k]?.getD 0 =
        ((List.range (k + 2)).map fun i ↦
          oeisPrefix14[i]?.getD 0 * oeisPrefix14[k + 1 - i]?.getD 0).sum := by
  decide

private lemma oeisA082582_eq_oeisPrefix14 :
    ∀ k : ℕ, k < 14 → oeisA082582 k = oeisPrefix14[k]?.getD 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | m
    · simp [oeisPrefix14]
    · simp [oeisPrefix14]
    · change oeisA082582 (m + 2) = oeisPrefix14[m + 2]?.getD 0
      have hm : m < 12 := by omega
      have hrec := oeisA082582_add_two_add m
      have hsum :
          (∑ i ∈ Finset.range (m + 2), oeisA082582 i * oeisA082582 (m + 1 - i)) =
            ∑ i ∈ Finset.range (m + 2),
              oeisPrefix14[i]?.getD 0 * oeisPrefix14[m + 1 - i]?.getD 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [ih i (by omega) (by omega), ih (m + 1 - i) (by omega) (by omega)]
      have hlist := oeisPrefix14_rec m (List.mem_range.mpr hm)
      rw [list_range_map_sum_eq_finset_sum] at hlist
      rw [ih m (by omega) (by omega), hsum, ← hlist] at hrec
      omega

/-- First 14 terms of OEIS A082582 (`RPFs.tex` Section 2.8, `thm:A082582`; `v1` Section 5.1). -/
theorem oeisA082582_first_fourteen :
    List.map oeisA082582 (List.range 14) =
      [1, 1, 1, 2, 5, 13, 35, 97, 275, 794, 2327, 6905, 20705, 62642] := by
  have h1 : List.map oeisA082582 (List.range 14) =
      (List.range 14).map fun i ↦ oeisPrefix14[i]?.getD 0 :=
    List.map_congr_left fun i hi ↦ oeisA082582_eq_oeisPrefix14 i (List.mem_range.mp hi)
  rw [h1]
  decide

/-- Finite set of all `DyckWord`s of semilength `k` whose underlying list belongs to
`stdMinNatRPFLang`. -/
def stdMinNatWords : ℕ → Finset DyckWord
  | 0 => {0}
  | 1 => {emptyPair}
  | k + 2 =>
    (Finset.range (k + 2)).attach.biUnion fun i ↦
      ((stdMinNatWords i.1) ×ˢ
        (if k + 1 - i.1 = 1 then ∅ else stdMinNatWords (k + 1 - i.1))).image
          fun uv ↦ uv.1.nest + uv.2
termination_by n => n
decreasing_by
  · exact Finset.mem_range.mp i.2
  · have := Finset.mem_range.mp i.2; omega

private lemma stdMinNatWords_zero : stdMinNatWords 0 = {0} := by rw [stdMinNatWords]
private lemma stdMinNatWords_one : stdMinNatWords 1 = {emptyPair} := by rw [stdMinNatWords]

private lemma stdMinNatWords_add_two (k : ℕ) :
    stdMinNatWords (k + 2) =
      (Finset.range (k + 2)).biUnion fun i ↦
        ((stdMinNatWords i) ×ˢ
          (if k + 1 - i = 1 then ∅ else stdMinNatWords (k + 1 - i))).image
            fun uv ↦ uv.1.nest + uv.2 := by
  conv_lhs => rw [stdMinNatWords]
  ext d; simp

/-- `d ∈ stdMinNatWords k` holds iff `d.toList ∈ stdMinNatRPFLang` and `d.semilength = k`. -/
@[simp]
theorem mem_stdMinNatWords_iff (k : ℕ) (d : DyckWord) :
    d ∈ stdMinNatWords k ↔ d.toList ∈ stdMinNatRPFLang ∧ d.semilength = k := by
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [stdMinNatWords_zero, Finset.mem_singleton, dyckWord_semilength_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h ▸ rpfNatSpellWord_zero ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 0, h⟩,
        fun h ↦ h.2⟩
    · rw [stdMinNatWords_one, Finset.mem_singleton, dyckWord_semilength_eq_one_iff, emptyPair_def]
      exact ⟨fun h ↦ ⟨h ▸ rpfNatSpellWord_one ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 1, h⟩,
        fun h ↦ h.2⟩
    · rw [stdMinNatWords_add_two, Finset.mem_biUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, himg⟩
        rw [Finset.mem_range] at hi
        rcases Finset.mem_image.mp himg with ⟨⟨u, v⟩, huv, rfl⟩
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        by_cases h1 : k + 1 - i = 1
        · simp [h1] at hv
        · simp only [h1, ↓reduceIte] at hv
          obtain ⟨hu_lang, hu_sem⟩ := (ih i hi u).mp hu
          obtain ⟨hv_lang, hv_sem⟩ := (ih (k + 1 - i) (by omega) v).mp hv
          have hd_sem : (u.nest + v).semilength = k + 2 := by
            simp [DyckWord.semilength_add, DyckWord.semilength_nest, hu_sem, hv_sem]; omega
          have hd_sem2 : 2 ≤ (u.nest + v).semilength := by rw [hd_sem]; omega
          refine ⟨?_, hd_sem⟩
          rw [toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength hd_sem2,
            DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
            DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
          refine ⟨hu_lang, ?_⟩
          rcases (by omega : v.semilength = 0 ∨ 2 ≤ v.semilength) with hv0 | hv2
          · exact Or.inl ((dyckWord_semilength_eq_zero_iff v).mp hv0)
          · exact Or.inr ⟨hv2, hv_lang⟩
      · rintro ⟨hd_lang, hd_sem⟩
        have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd_sem
        have hd_sem2 : 2 ≤ d.semilength := by rw [hd_sem]; omega
        obtain ⟨hin_lang, hout_cases⟩ :=
          (toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength hd_sem2).mp hd_lang
        have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hd0
        set i := d.insidePart.semilength
        have hi : i < k + 2 := by omega
        have hout_sem : d.outsidePart.semilength = k + 1 - i := by omega
        have hne1 : k + 1 - i ≠ 1 := by
          rcases hout_cases with hout0 | ⟨hout2, _⟩
          · simp [hout0] at hout_sem; omega
          · omega
        have hout_lang : d.outsidePart.toList ∈ stdMinNatRPFLang := by
          rcases hout_cases with hout0 | ⟨_, hout_lang⟩
          · rw [hout0, ← rpfNatSpellWord_zero]; exact rpfNatSpellWord_mem_stdMinNatRPFLang 0
          · exact hout_lang
        refine ⟨i, Finset.mem_range.mpr hi, Finset.mem_image.mpr ⟨(d.insidePart, d.outsidePart),
          Finset.mem_product.mpr ⟨(ih i hi d.insidePart).mpr ⟨hin_lang, rfl⟩, ?_⟩,
          DyckWord.nest_insidePart_add_outsidePart hd0⟩⟩
        simp only [hne1, ↓reduceIte]
        exact (ih (k + 1 - i) (by omega) d.outsidePart).mpr ⟨hout_lang, hout_sem⟩

/-- The number of minimal natural RPF words of semilength `k` equals `oeisA082582 k`. -/
theorem card_stdMinNatWords (k : ℕ) : (stdMinNatWords k).card = oeisA082582 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [stdMinNatWords_zero]
    · simp [stdMinNatWords_one]
    · rw [show k + 1 + 1 = k + 2 from rfl] at ih ⊢
      rw [stdMinNatWords_add_two]
      have hdisj : Set.PairwiseDisjoint (Finset.range (k + 2) : Set ℕ) fun i ↦
          ((stdMinNatWords i) ×ˢ
            (if k + 1 - i = 1 then ∅ else stdMinNatWords (k + 1 - i))).image
              fun uv ↦ uv.1.nest + uv.2 := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro d hdi hdj
        rcases Finset.mem_image.mp hdi with ⟨⟨u₁, v₁⟩, huv₁, rfl⟩
        rcases Finset.mem_image.mp hdj with ⟨⟨u₂, v₂⟩, huv₂, heq⟩
        have hu₁_sem : u₁.semilength = i :=
          ((mem_stdMinNatWords_iff i u₁).mp (Finset.mem_product.mp huv₁).1).2
        have hu₂_sem : u₂.semilength = j :=
          ((mem_stdMinNatWords_iff j u₂).mp (Finset.mem_product.mp huv₂).1).2
        have hin_eq := congrArg DyckWord.insidePart heq
        simp only [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest]
          at hin_eq
        exact hij (hu₁_sem.symm.trans (hin_eq ▸ hu₂_sem))
      have hinj : Function.Injective (fun uv : DyckWord × DyckWord ↦ uv.1.nest + uv.2) := by
        rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
        have hin := congrArg DyckWord.insidePart heq
        have hout := congrArg DyckWord.outsidePart heq
        simp only [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
          DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_nest, zero_add]
          at hin hout
        exact Prod.ext hin hout
      rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
      have hterm : ∀ i ∈ Finset.range (k + 2),
          (((stdMinNatWords i) ×ˢ
            (if k + 1 - i = 1 then ∅ else stdMinNatWords (k + 1 - i))).image
              fun uv ↦ uv.1.nest + uv.2).card =
            if i = k then 0 else oeisA082582 i * oeisA082582 (k + 1 - i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
        by_cases hik : i = k
        · subst hik; simp
        · have hne1 : k + 1 - i ≠ 1 := by omega
          simp only [hik, ↓reduceIte, hne1]
          rw [ih i (by omega), ih (k + 1 - i) (by omega)]
      rw [Finset.sum_congr rfl hterm]
      have hadd : (∑ i ∈ Finset.range (k + 2),
          if i = k then 0 else oeisA082582 i * oeisA082582 (k + 1 - i)) + oeisA082582 k =
          ∑ i ∈ Finset.range (k + 2), oeisA082582 i * oeisA082582 (k + 1 - i) := by
        have hk_mem : k ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hk_mem,
          ← Finset.add_sum_erase (Finset.range (k + 2))
            (fun i ↦ oeisA082582 i * oeisA082582 (k + 1 - i)) hk_mem]
        simp only [↓reduceIte, Nat.add_sub_cancel_left, oeisA082582_one, mul_one, zero_add]
        have hsub : (∑ x ∈ (Finset.range (k + 2)).erase k,
            if x = k then 0 else oeisA082582 x * oeisA082582 (k + 1 - x)) =
            ∑ x ∈ (Finset.range (k + 2)).erase k, oeisA082582 x * oeisA082582 (k + 1 - x) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
        rw [hsub, add_comm]
      have hrec := oeisA082582_add_two_add k
      omega

/-- Exact count of minimal natural RPF words of string length `2 * k`. -/
theorem ncard_stdMinNatRPFLang_length_two_mul (k : ℕ) :
    { w : List DyckStep | w ∈ stdMinNatRPFLang ∧ w.length = 2 * k }.ncard = oeisA082582 k := by
  have himg :
      { w : List DyckStep | w ∈ stdMinNatRPFLang ∧ w.length = 2 * k } =
        DyckWord.toList '' (stdMinNatWords k : Set DyckWord) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_stdMinNatWords_iff]
    refine ⟨fun ⟨hw, hlen⟩ ↦ ?_, fun ⟨d, ⟨hd_lang, hd_sem⟩, hd_eq⟩ ↦ ?_⟩
    · have hdyck : w ∈ dyckLanguage := stdMinNatRPFLang_le_dyckLanguage hw
      rw [dyckLanguage_def] at hdyck
      rcases hdyck with ⟨d, rfl⟩
      have h2 := d.two_mul_semilength_eq_length
      exact ⟨d, ⟨hw, by omega⟩, rfl⟩
    · rw [← hd_eq]; refine ⟨hd_lang, ?_⟩
      rw [← d.two_mul_semilength_eq_length, hd_sem]
  rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ DyckWord.ext h), Set.ncard_coe_finset,
    card_stdMinNatWords]

/-- Unconditional proof of `thm:A082582` (`RPFs.tex:1183`; `v1` Conjecture 5.1,
`cnj:OeisA082582GivesLengthOfStripes`): for every `n ≥ 1`, there are `oeisA082582 (n - 1)` words
of length `2 * n - 2` in `𝒟_{r_min}`. -/
theorem ncard_stdMinNatRPFLang_conjecture_5_1 {n : ℕ} (hn : 1 ≤ n) :
    { w : List DyckStep | w ∈ stdMinNatRPFLang ∧ w.length = 2 * n - 2 }.ncard =
      oeisA082582 (n - 1) := by
  have hlen : 2 * n - 2 = 2 * (n - 1) := by omega
  rw [hlen]
  exact ncard_stdMinNatRPFLang_length_two_mul (n - 1)

/-- Remark in Section 5.1: the two minimal natural RPF words of length `6` (semilength `3`) are
`()(())` and `((()))`. -/
theorem stdMinNatWords_three :
    stdMinNatWords 3 = {emptyPair + emptyPair.nest, emptyPair.nest.nest} := by
  have h2 : stdMinNatWords 2 = {emptyPair.nest} := by
    rw [stdMinNatWords_add_two 0]
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ⟨1, by omega, (emptyPair, 0), by simp [stdMinNatWords_one,
      stdMinNatWords_zero], by simp [h]⟩⟩
    rintro ⟨i, hi, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp at hv
    · rw [show 0 + 1 - 1 = 0 by omega] at hv
      simp only [zero_ne_one, ↓reduceIte, stdMinNatWords_one, stdMinNatWords_zero,
        Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
  rw [stdMinNatWords_add_two 1]
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [show 1 + 1 - 0 = 2 by omega] at hv
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, stdMinNatWords_zero, h2,
        Finset.mem_singleton] at hu hv
      subst hu; subst hv; left; simp [emptyPair_def]
    · rw [show 1 + 1 - 1 = 1 by omega] at hv; simp at hv
    · rw [show 1 + 1 - 2 = 0 by omega] at hv
      simp only [zero_ne_one, ↓reduceIte, h2, stdMinNatWords_zero,
        Finset.mem_singleton] at hu hv
      subst hu; subst hv; right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, (0, emptyPair.nest), by simp [stdMinNatWords_zero, h2],
        by simp [emptyPair_def]⟩
    · exact ⟨2, by omega, (emptyPair.nest, 0), by simp [h2, stdMinNatWords_zero], by simp⟩

/-! ### Algebraic generating function of OEIS A082582 in `PowerSeries ℚ` -/

/-- Formal power series `∑_{k ≥ 0} oeisA082582 k * X ^ k` in `PowerSeries ℚ`. -/
noncomputable def stdMinNatGF : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (oeisA082582 k : ℚ)

theorem stdMinNatGF_def :
    stdMinNatGF = PowerSeries.mk fun k ↦ (oeisA082582 k : ℚ) := by rfl

@[simp]
theorem coeff_stdMinNatGF (k : ℕ) :
    PowerSeries.coeff k stdMinNatGF = (oeisA082582 k : ℚ) := by
  rw [stdMinNatGF_def, PowerSeries.coeff_mk]

/-- Quadratic functional equation `X * F^2 - (1 + X^2) * F + 1 = 0` for `stdMinNatGF`. -/
theorem stdMinNatGF_quadratic_eq :
    PowerSeries.X * stdMinNatGF ^ 2 - (1 + PowerSeries.X ^ 2) * stdMinNatGF + 1 = 0 := by
  have hc0 : PowerSeries.constantCoeff stdMinNatGF = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stdMinNatGF]; simp
  have hc1 : PowerSeries.coeff 1 stdMinNatGF = 1 := by
    rw [coeff_stdMinNatGF]; simp
  ext n
  rcases n with _ | _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0]
  · rw [map_add, map_sub, map_zero, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, hc1]
  · rw [map_add, map_sub, map_zero, add_mul, one_mul, map_add]
    have hmul :
        PowerSeries.coeff (k + 2) (PowerSeries.X * stdMinNatGF ^ 2) =
          ∑ i ∈ Finset.range (k + 2),
            (oeisA082582 i : ℚ) * (oeisA082582 (k + 1 - i) : ℚ) := by
      rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ PowerSeries.coeff a stdMinNatGF * PowerSeries.coeff b stdMinNatGF)]
      simp
    have hx2 : PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * stdMinNatGF) =
        (oeisA082582 k : ℚ) := by
      rw [PowerSeries.coeff_X_pow_mul, coeff_stdMinNatGF]
    have h1 : PowerSeries.coeff (k + 2) (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hrec : (oeisA082582 (k + 2) : ℚ) + (oeisA082582 k : ℚ) =
        ∑ i ∈ Finset.range (k + 2),
          (oeisA082582 i : ℚ) * (oeisA082582 (k + 1 - i) : ℚ) := by
      exact_mod_cast oeisA082582_add_two_add k
    change PowerSeries.coeff (k + 2) (PowerSeries.X * stdMinNatGF ^ 2) -
      (PowerSeries.coeff (k + 2) stdMinNatGF +
        PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * stdMinNatGF)) +
      PowerSeries.coeff (k + 2) (1 : PowerSeries ℚ) = 0
    rw [hmul, hx2, coeff_stdMinNatGF, h1]
    linarith

/-- Discriminant identity matching `(1 + x^2 - √(1 - 4x + 2x^2 + x^4)) / (2x)`. -/
theorem stdMinNatGF_discriminant_eq :
    (1 + PowerSeries.X ^ 2 - 2 * PowerSeries.X * stdMinNatGF) ^ 2 =
      1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  linear_combination 4 * PowerSeries.X * stdMinNatGF_quadratic_eq

/-- Constant coefficient normalization selecting the `1 - √(...)` branch of the quadratic. -/
theorem constantCoeff_discriminant_factor :
    PowerSeries.constantCoeff (1 + PowerSeries.X ^ 2 - 2 * PowerSeries.X * stdMinNatGF) =
      (1 : ℚ) := by
  simp

/-! ### Part 2: Power-tower bound, stripes `θ(k)`, and Section 5.1 pattern proofs -/

/-- Power tower `2 ↑↑ (k - 1)` with `powerTowerTwo 0 = 0`, `powerTowerTwo 1 = 1`, and
`powerTowerTwo (k + 2) = 2 ^ powerTowerTwo (k + 1)`. -/
def powerTowerTwo : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ powerTowerTwo (k + 1)

@[simp] theorem powerTowerTwo_zero : powerTowerTwo 0 = 0 := by rw [powerTowerTwo]
@[simp] theorem powerTowerTwo_one : powerTowerTwo 1 = 1 := by rw [powerTowerTwo]
@[simp] theorem powerTowerTwo_add_two (k : ℕ) :
    powerTowerTwo (k + 2) = 2 ^ powerTowerTwo (k + 1) := by rw [powerTowerTwo]

theorem powerTowerTwo_succ_of_pos {k : ℕ} (hk : 0 < k) :
    powerTowerTwo (k + 1) = 2 ^ powerTowerTwo k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact powerTowerTwo_add_two m

theorem powerTowerTwo_pos {k : ℕ} (hk : 0 < k) : 0 < powerTowerTwo k := by
  rcases k with _ | _ | m
  · omega
  · simp
  · rw [powerTowerTwo_add_two]; positivity

theorem powerTowerTwo_strictMono : StrictMono powerTowerTwo := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [powerTowerTwo_add_two (k + 1), powerTowerTwo_add_two k]
      exact Nat.pow_lt_pow_right (by norm_num) ih

theorem powerTowerTwo_mono : Monotone powerTowerTwo :=
  powerTowerTwo_strictMono.monotone

private lemma add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ']; omega

private lemma two_mul_le_two_pow {b : ℕ} (hb : 1 ≤ b) : 2 * b ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases b with _ | b
    · simp
    · have h2 : 2 ≤ 2 ^ (b + 1) :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hih := ih (by omega)
      rw [pow_succ']; omega

theorem id_le_powerTowerTwo (k : ℕ) : k ≤ powerTowerTwo k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · calc k + 2 ≤ 2 ^ (k + 1) := add_one_le_two_pow (k + 1)
        _ ≤ 2 ^ powerTowerTwo (k + 1) := Nat.pow_le_pow_right (by norm_num) ih
        _ = powerTowerTwo (k + 2) := (powerTowerTwo_add_two k).symm

private lemma powerTowerTwo_add_le (K s : ℕ) :
    powerTowerTwo K + powerTowerTwo s ≤ powerTowerTwo (K + s) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · induction s with
    | zero => simp
    | succ s ih =>
      rcases s with _ | s
      · rw [powerTowerTwo_one, powerTowerTwo_succ_of_pos hK]
        exact add_one_le_two_pow (powerTowerTwo K)
      · have hs : 0 < s + 1 := by omega
        have hKs : 0 < K + (s + 1) := by omega
        rw [powerTowerTwo_succ_of_pos hs, show K + (s + 1 + 1) = K + (s + 1) + 1 by omega,
          powerTowerTwo_succ_of_pos hKs]
        have h1 : powerTowerTwo K + 1 ≤ 2 ^ powerTowerTwo K := add_one_le_two_pow _
        have h2 : 2 ≤ 2 ^ powerTowerTwo (s + 1) :=
          le_trans (by norm_num : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) (powerTowerTwo_pos hs))
        have hu : 1 ≤ powerTowerTwo K := powerTowerTwo_pos hK
        have hu2 : powerTowerTwo K ≤ powerTowerTwo K * 2 ^ powerTowerTwo (s + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        calc powerTowerTwo K + 2 ^ powerTowerTwo (s + 1)
            ≤ (powerTowerTwo K + 1) * 2 ^ powerTowerTwo (s + 1) := by rw [add_mul, one_mul]; omega
          _ ≤ 2 ^ powerTowerTwo K * 2 ^ powerTowerTwo (s + 1) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (powerTowerTwo K + powerTowerTwo (s + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ powerTowerTwo (K + (s + 1)) := Nat.pow_le_pow_right (by norm_num) ih

theorem powerTowerTwo_step (K s : ℕ) :
    powerTowerTwo K + (K + 2) * powerTowerTwo s ≤ powerTowerTwo (K + s + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [powerTowerTwo_zero, mul_zero, add_zero]; exact powerTowerTwo_mono (by omega)
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [powerTowerTwo_zero, zero_add]
      rw [powerTowerTwo_succ_of_pos hs]
      exact two_mul_le_two_pow (powerTowerTwo_pos hs)
    · have hKs : 0 < K + s := by omega
      rw [powerTowerTwo_succ_of_pos hKs]
      have ha : 1 ≤ powerTowerTwo K := powerTowerTwo_pos hK
      have hb : 1 ≤ powerTowerTwo s := powerTowerTwo_pos hs
      have hK_le : K + 2 ≤ powerTowerTwo K + 2 := Nat.add_le_add_right (id_le_powerTowerTwo K) 2
      have h1 : powerTowerTwo K + 1 ≤ 2 ^ powerTowerTwo K := add_one_le_two_pow _
      have h2 : 2 * powerTowerTwo s ≤ 2 ^ powerTowerTwo s := two_mul_le_two_pow hb
      have hmul : powerTowerTwo K ≤ powerTowerTwo K * powerTowerTwo s :=
        Nat.le_mul_of_pos_right _ hb
      have halg : powerTowerTwo K + (powerTowerTwo K + 2) * powerTowerTwo s ≤
          (powerTowerTwo K + 1) * (2 * powerTowerTwo s) := by
        have : (powerTowerTwo K + 1) * (2 * powerTowerTwo s) =
            powerTowerTwo K * powerTowerTwo s + (powerTowerTwo K + 2) * powerTowerTwo s := by ring
        omega
      calc powerTowerTwo K + (K + 2) * powerTowerTwo s
          ≤ powerTowerTwo K + (powerTowerTwo K + 2) * powerTowerTwo s :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hK_le) _
        _ ≤ (powerTowerTwo K + 1) * (2 * powerTowerTwo s) := halg
        _ ≤ 2 ^ powerTowerTwo K * 2 ^ powerTowerTwo s := Nat.mul_le_mul h1 h2
        _ = 2 ^ (powerTowerTwo K + powerTowerTwo s) := (pow_add _ _ _).symm
        _ ≤ 2 ^ powerTowerTwo (K + s) :=
          Nat.pow_le_pow_right (by norm_num) (powerTowerTwo_add_le K s)

/-- Bertrand prime doubling step: `p_{i+1} ≤ 2 * p_i`. -/
theorem nthPrime_succ_le_two_mul (i : ℕ) :
    Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  have hp := Nat.prime_nth_prime i
  obtain ⟨q, hq, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  have hcount_p : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (Nat.nth_count hp)
  have hlt_count : i < Nat.count Nat.Prime q := by
    rw [← hcount_p, ← (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt,
      Nat.nth_count hp, Nat.nth_count hq]
    exact hgt
  have hnth_le : Nat.nth Nat.Prime (i + 1) ≤ q := by
    rw [← Nat.nth_count hq]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hlt_count
  exact le_trans hnth_le hle

/-- Exponential upper bound `p_i ≤ 2 ^ (i + 1)`. -/
theorem nthPrime_le_two_pow_succ (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    calc Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := nthPrime_succ_le_two_mul i
      _ ≤ 2 * 2 ^ (i + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (i + 2) := (pow_succ' 2 (i + 1)).symm

private lemma semilength_sum_eq (cs : List DyckWord) :
    cs.sum.semilength = (cs.map DyckWord.semilength).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [List.sum_cons, DyckWord.semilength_add, ih]

private lemma two_pow_powerTowerTwo_sub_one {m : ℕ} (hm : 0 < m) :
    2 ^ powerTowerTwo (m - 1) = powerTowerTwo m := by
  rcases m with _ | _ | k
  · omega
  · simp
  · simp

private lemma weighted_powerTowerTwo_sum_le :
    ∀ l : List ℕ, l ≠ [] →
      (∑ i : Fin l.length, (i.1 + 1) * powerTowerTwo l[i]) ≤
        powerTowerTwo ((l.map (· + 1)).sum - 1) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton xs s ih =>
    intro _
    by_cases hxs : xs = []
    · subst hxs; simp
    · set M := (xs.map (· + 1)).sum
      have hxs_len_le : xs.length ≤ M := by
        have h : ∀ ys : List ℕ, ys.length ≤ (ys.map (· + 1)).sum := fun ys ↦ by
          induction ys with
          | nil => simp
          | cons y ys ihy => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact h xs
      have hM_pos : 0 < M := lt_of_lt_of_le (List.length_pos_iff.mpr hxs) hxs_len_le
      set K := M - 1
      have hsplit :
          (∑ i : Fin (xs ++ [s]).length, (i.1 + 1) * powerTowerTwo (xs ++ [s])[i]) =
            (∑ i : Fin xs.length, (i.1 + 1) * powerTowerTwo xs[i]) +
              (xs.length + 1) * powerTowerTwo s := by
        have hlen : (xs ++ [s]).length = xs.length + 1 := by simp
        let e : Fin (xs ++ [s]).length ≃ Fin (xs.length + 1) := (Fin.castOrderIso hlen).toEquiv
        have h1 :
            (∑ i : Fin (xs ++ [s]).length, (i.1 + 1) * powerTowerTwo (xs ++ [s])[i]) =
              ∑ i : Fin (xs.length + 1),
                (i.1 + 1) * powerTowerTwo ((xs ++ [s])[i.1]'(hlen.symm ▸ i.2)) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [h1, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [List.getElem_append_left i.2]
        · simp
      have hsum_map : ((xs ++ [s]).map (· + 1)).sum = M + s + 1 := by
        dsimp only [M]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        omega
      have hsum_eq : ((xs ++ [s]).map (· + 1)).sum - 1 = K + s + 1 := by
        rw [hsum_map]
        omega
      rw [hsplit, hsum_eq]
      calc (∑ i : Fin xs.length, (i.1 + 1) * powerTowerTwo xs[i]) +
              (xs.length + 1) * powerTowerTwo s
          ≤ powerTowerTwo K + (K + 2) * powerTowerTwo s :=
            Nat.add_le_add (ih hxs) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ powerTowerTwo (K + s + 1) := powerTowerTwo_step K s

/-- Upper bound `α_{ℕ_r}(d) ≤ powerTowerTwo d.semilength` for every `DyckWord` `d`. -/
theorem rpfNatEval_le_powerTowerTwo (d : DyckWord) :
    rpfNatEval d ≤ powerTowerTwo d.semilength := by
  have main : ∀ m : ℕ, ∀ d : DyckWord, d.semilength = m →
      rpfNatEval d ≤ powerTowerTwo d.semilength := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro d hm; subst hm
      by_cases hd0 : d = 0
      · subst hd0; simp
      · set cs := dyckChunks d
        have hcs_ne : cs ≠ [] := by simpa [cs] using hd0
        have hd_pos : 0 < d.semilength := by
          by_contra h0; exact hd0 ((dyckWord_semilength_eq_zero_iff d).mp (by omega))
        have hle_prod :
            rpfNatEval d ≤ ∏ i : Fin cs.length,
              2 ^ ((i.1 + 1) * powerTowerTwo cs[i].insidePart.semilength) := by
          rw [rpfNatEval_of_ne_zero hd0]
          change (∏ i : Fin cs.length,
            (Nat.nth Nat.Prime i.1) ^ rpfNatEval cs[i].insidePart) ≤ _
          refine Finset.prod_le_prod fun i _ ↦ ?_
          have hmem : cs[i] ∈ dyckChunks d := List.getElem_mem i.2
          have hc_sem : cs[i].semilength ≤ d.semilength := by
            have := semilength_mem_sum_le_of_mem hmem
            rwa [dyckChunks_sum d] at this
          have hin_lt : cs[i].insidePart.semilength < d.semilength :=
            lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem)) hc_sem
          calc (Nat.nth Nat.Prime i.1) ^ rpfNatEval cs[i].insidePart
              ≤ (2 ^ (i.1 + 1)) ^ rpfNatEval cs[i].insidePart :=
                Nat.pow_le_pow_left (nthPrime_le_two_pow_succ i.1) _
            _ ≤ (2 ^ (i.1 + 1)) ^ powerTowerTwo cs[i].insidePart.semilength :=
                Nat.pow_le_pow_right (by positivity) (ih _ hin_lt cs[i].insidePart rfl)
            _ = 2 ^ ((i.1 + 1) * powerTowerTwo cs[i].insidePart.semilength) :=
                (pow_mul 2 _ _).symm
        set ss := cs.map fun c ↦ c.insidePart.semilength
        have hss_ne : ss ≠ [] := by simp [ss, hcs_ne]
        have hss_sum : (ss.map (· + 1)).sum = d.semilength := by
          have hsem_sum : d.semilength = (cs.map DyckWord.semilength).sum := by
            conv_lhs => rw [← dyckChunks_sum d]
            exact semilength_sum_eq cs
          rw [hsem_sum]
          dsimp only [ss]
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun c hc ↦ ?_
          conv_rhs => rw [chunk_eq_insidePart_nest (w := d) (c := c) hc]
          simp
        have hwt := weighted_powerTowerTwo_sum_le ss hss_ne
        rw [hss_sum] at hwt
        have hsum_eq :
            (∑ i : Fin cs.length, (i.1 + 1) * powerTowerTwo cs[i].insidePart.semilength) =
              ∑ i : Fin ss.length, (i.1 + 1) * powerTowerTwo ss[i] := by
          have hlen : cs.length = ss.length := by simp [ss]
          let e : Fin cs.length ≃ Fin ss.length := Fin.castOrderIso hlen |>.toEquiv
          refine Fintype.sum_equiv e _ _ fun i ↦ by simp [e, ss]
        calc rpfNatEval d
            ≤ 2 ^ ∑ i : Fin cs.length, (i.1 + 1) * powerTowerTwo cs[i].insidePart.semilength :=
              hle_prod.trans_eq (Finset.prod_pow_eq_pow_sum _ _ _)
          _ = 2 ^ ∑ i : Fin ss.length, (i.1 + 1) * powerTowerTwo ss[i] := by rw [hsum_eq]
          _ ≤ 2 ^ powerTowerTwo (d.semilength - 1) := Nat.pow_le_pow_right (by norm_num) hwt
          _ = powerTowerTwo d.semilength := two_pow_powerTowerTwo_sub_one hd_pos
  exact main d.semilength d rfl

private lemma rpfNatSpellWord_two_pow {e : ℕ} (he : 0 < e) :
    rpfNatSpellWord (2 ^ e) = (rpfNatSpellWord e).nest := by
  have h := rpfNatSpellWord_prod_nthPrime (exps := [e]) (by simp) (by simp [he.ne'])
  have hp : (∏ i : Fin ([e] : List ℕ).length, (Nat.nth Nat.Prime i.1) ^ ([e] : List ℕ)[i]) =
      2 ^ e := by simp [Nat.nth_prime_zero_eq_two]
  rw [hp] at h
  simpa using h

/-- The RPF natural spelling of `powerTowerTwo k` is the `k`-fold nesting `(((0)))`. -/
theorem rpfNatSpellWord_powerTowerTwo (k : ℕ) :
    rpfNatSpellWord (powerTowerTwo k) = Nat.iterate DyckWord.nest k 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [powerTowerTwo_add_two, rpfNatSpellWord_two_pow (powerTowerTwo_pos (by omega)), ih]
      exact (Function.iterate_succ_apply' DyckWord.nest (k + 1) 0).symm

/-- The semilength of `rpfNatSpellWord (powerTowerTwo k)` equals `k`. -/
@[simp]
theorem semilength_rpfNatSpellWord_powerTowerTwo (k : ℕ) :
    (rpfNatSpellWord (powerTowerTwo k)).semilength = k := by
  rw [rpfNatSpellWord_powerTowerTwo]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', DyckWord.semilength_nest, ih]

/-! ### Stripes `θ(k)` and exact values for `0 ≤ k ≤ 5` -/

/-- Finite set of all natural numbers whose RPF spelling has semilength `k`. -/
noncomputable def stripeFinset (k : ℕ) : Finset ℕ :=
  (stdMinNatWords k).image rpfNatEval

theorem stripeFinset_def (k : ℕ) : stripeFinset k = (stdMinNatWords k).image rpfNatEval := by rfl

theorem mem_stripeFinset_iff_semilength (k n : ℕ) :
    n ∈ stripeFinset k ↔ (rpfNatSpellWord n).semilength = k := by
  rw [stripeFinset_def, Finset.mem_image]
  refine ⟨?_, fun hn ↦ ⟨rpfNatSpellWord n, (mem_stdMinNatWords_iff k _).mpr
      ⟨rpfNatSpellWord_mem_stdMinNatRPFLang n, hn⟩, rpfNatEval_rpfNatSpellWord n⟩⟩
  rintro ⟨d, hd, rfl⟩
  rw [mem_stdMinNatWords_iff] at hd
  rw [rpfNatSpellWord_rpfNatEval hd.1, hd.2]

@[simp]
theorem mem_stripeFinset_iff (k n : ℕ) :
    n ∈ stripeFinset k ↔ (rpfNatSpellWord n).toList.length = 2 * k := by
  rw [mem_stripeFinset_iff_semilength, ← DyckWord.two_mul_semilength_eq_length]; omega

theorem card_stripeFinset (k : ℕ) : (stripeFinset k).card = oeisA082582 k := by
  rw [stripeFinset_def, Finset.card_image_of_injOn, card_stdMinNatWords]
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe, mem_stdMinNatWords_iff] at hd₁ hd₂
  rw [← rpfNatSpellWord_rpfNatEval hd₁.1, heq, rpfNatSpellWord_rpfNatEval hd₂.1]

/-- The stripe `θ(k)` of semilength `k` (`Def 5.1`), sorted in strictly ascending order. -/
noncomputable def stripe (k : ℕ) : List ℕ :=
  (stripeFinset k).sort (· ≤ ·)

theorem stripe_def (k : ℕ) : stripe k = (stripeFinset k).sort (· ≤ ·) := by rfl

/-- Stripes `θ(0)` and `θ(1)` are trivial (`Def 5.1`). -/
def IsTrivialStripe (k : ℕ) : Prop := k = 0 ∨ k = 1

theorem isTrivialStripe_def (k : ℕ) : IsTrivialStripe k = (k = 0 ∨ k = 1) := by rfl

@[simp]
theorem isTrivialStripe_iff (k : ℕ) : IsTrivialStripe k ↔ k = 0 ∨ k = 1 := by rfl

private lemma pairwise_lt_of_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd =>
    let ⟨ha_le, has_le⟩ := List.pairwise_cons.mp hle
    let ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_le_of_ne (ha_le b hb) (fun heq ↦ ha_not (heq ▸ hb)),
      pairwise_lt_of_le_of_nodup has_le has_nd⟩

/-- Every stripe `θ(k)` is strictly ascending. -/
theorem stripe_pairwise_lt (k : ℕ) : (stripe k).Pairwise (· < ·) := by
  rw [stripe_def]
  exact pairwise_lt_of_le_of_nodup (Finset.pairwise_sort _ (· ≤ ·)) (Finset.sort_nodup _ (· ≤ ·))

theorem mem_stripe_iff_semilength (k n : ℕ) :
    n ∈ stripe k ↔ (rpfNatSpellWord n).semilength = k := by
  rw [stripe_def, Finset.mem_sort, mem_stripeFinset_iff_semilength]

/-- `n ∈ stripe k` holds iff `|(γ_{ℕ_r}(n))| = 2 * k`. -/
@[simp]
theorem mem_stripe_iff (k n : ℕ) :
    n ∈ stripe k ↔ (rpfNatSpellWord n).toList.length = 2 * k := by
  rw [stripe_def, Finset.mem_sort, mem_stripeFinset_iff]

/-- Length of `stripe k` equals `oeisA082582 k`. -/
@[simp]
theorem length_stripe (k : ℕ) : (stripe k).length = oeisA082582 k := by
  rw [stripe_def, Finset.length_sort, card_stripeFinset]

/-- Every stripe `θ(k)` is nonempty. -/
theorem stripe_ne_nil (k : ℕ) : stripe k ≠ [] := by
  rw [← List.length_pos_iff, length_stripe]
  exact oeisA082582_pos k

/-- Maximality of `stripe k`: any strictly ascending list `s` of natural numbers whose spellings all
have length `2 * k` has length at most `(stripe k).length`. -/
theorem stripe_length_le_of_subseq {k : ℕ} {s : List ℕ} (hinc : s.Pairwise (· < ·))
    (hs : ∀ n ∈ s, (rpfNatSpellWord n).toList.length = 2 * k) :
    s.length ≤ (stripe k).length := by
  have hnd : s.Nodup := hinc.imp ne_of_lt
  have hsub : s.toFinset ⊆ stripeFinset k := fun n hn ↦
    (mem_stripeFinset_iff k n).mpr (hs n (List.mem_toFinset.mp hn))
  rw [← List.toFinset_card_of_nodup hnd, length_stripe, ← card_stripeFinset]
  exact Finset.card_le_card hsub

private lemma stripe_eq_of_spec {k : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hmem : ∀ n ∈ l, (rpfNatSpellWord n).semilength = k) (hlen : l.length = oeisA082582 k) :
    stripe k = l := by
  have hnd : l.Nodup := hl.imp ne_of_lt
  have hsub : l.toFinset ⊆ stripeFinset k := fun n hn ↦
    (mem_stripeFinset_iff_semilength k n).mpr (hmem n (List.mem_toFinset.mp hn))
  have hcard : (stripeFinset k).card ≤ l.toFinset.card := by
    rw [card_stripeFinset, List.toFinset_card_of_nodup hnd, hlen]
  have hfin_eq : l.toFinset = stripeFinset k := Finset.eq_of_subset_of_card_le hsub hcard
  rw [stripe_def, ← hfin_eq]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hl.imp le_of_lt)

private lemma semilength_prod_eq (exps : List ℕ) (hne : exps ≠ []) (hlast : exps.getLast hne ≠ 0)
    (n : ℕ) (hn : (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]) = n) :
    (rpfNatSpellWord n).semilength =
      (exps.map fun e ↦ (rpfNatSpellWord e).semilength + 1).sum := by
  rw [← hn, rpfNatSpellWord_prod_nthPrime hne hlast, semilength_sum_eq, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ ↦ by simp

private lemma semilength_two_pow {e k : ℕ} (he : 0 < e)
    (hk : (rpfNatSpellWord e).semilength = k) :
    (rpfNatSpellWord (2 ^ e)).semilength = k + 1 := by
  rw [rpfNatSpellWord_two_pow he, DyckWord.semilength_nest, hk]

private lemma stripe_first_six_oeis :
    oeisA082582 0 = 1 ∧ oeisA082582 1 = 1 ∧ oeisA082582 2 = 1 ∧
      oeisA082582 3 = 2 ∧ oeisA082582 4 = 5 ∧ oeisA082582 5 = 13 := by
  have h := oeisA082582_first_fourteen
  simp only [List.range_succ, List.range_zero, List.map_nil, List.nil_append, List.map_cons,
    List.cons_append, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Explicit trivial stripe `θ(0) = [0]`. -/
theorem stripe_zero : stripe 0 = [0] :=
  stripe_eq_of_spec (by decide) (fun n hn ↦ by obtain rfl := List.mem_singleton.mp hn; simp)
    (by simp [stripe_first_six_oeis.1])

/-- Explicit trivial stripe `θ(1) = [1]`. -/
theorem stripe_one : stripe 1 = [1] :=
  stripe_eq_of_spec (by decide) (fun n hn ↦ by obtain rfl := List.mem_singleton.mp hn; simp)
    (by simp [stripe_first_six_oeis.2.1])

/-- Explicit stripe `θ(2) = [2]`. -/
theorem stripe_two : stripe 2 = [2] := by
  have hs2 : (rpfNatSpellWord 2).semilength = 2 := by
    simpa using semilength_two_pow (by omega : 0 < 1) (by simp)
  exact stripe_eq_of_spec (by decide)
    (fun n hn ↦ by obtain rfl := List.mem_singleton.mp hn; exact hs2)
    (by simp [stripe_first_six_oeis.2.2.1])

/-- Explicit stripe `θ(3) = [3, 4]`. -/
theorem stripe_three : stripe 3 = [3, 4] := by
  have hs2 : (rpfNatSpellWord 2).semilength = 2 :=
    (mem_stripe_iff_semilength 2 2).mp (by simp [stripe_two])
  have hs3 : (rpfNatSpellWord 3).semilength = 3 := by
    have h := semilength_prod_eq [0, 1] (by simp) (by simp) 3 (by simp [Fin.prod_univ_two])
    simpa [hs2] using h
  have hs4 : (rpfNatSpellWord 4).semilength = 3 := by
    simpa [show (2 ^ 2 : ℕ) = 4 by norm_num] using semilength_two_pow (by omega : 0 < 2) hs2
  refine stripe_eq_of_spec (by decide) (fun n hn ↦ ?_) (by simp [stripe_first_six_oeis.2.2.2.1])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> assumption

/-- Explicit stripe `θ(4) = [5, 6, 8, 9, 16]`. -/
theorem stripe_four : stripe 4 = [5, 6, 8, 9, 16] := by
  have hs2 : (rpfNatSpellWord 2).semilength = 2 :=
    (mem_stripe_iff_semilength 2 2).mp (by simp [stripe_two])
  have hs3 : (rpfNatSpellWord 3).semilength = 3 :=
    (mem_stripe_iff_semilength 3 3).mp (by simp [stripe_three])
  have hs4 : (rpfNatSpellWord 4).semilength = 3 :=
    (mem_stripe_iff_semilength 3 4).mp (by simp [stripe_three])
  have hs5 : (rpfNatSpellWord 5).semilength = 4 := by
    simpa using semilength_prod_eq [0, 0, 1] (by simp) (by simp) 5 (by simp [Fin.prod_univ_three])
  have hs6 : (rpfNatSpellWord 6).semilength = 4 := by
    simpa using semilength_prod_eq [1, 1] (by simp) (by simp) 6
      (by simp [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two])
  have hs8 : (rpfNatSpellWord 8).semilength = 4 := by
    simpa [show (2 ^ 3 : ℕ) = 8 by norm_num] using semilength_two_pow (by omega : 0 < 3) hs3
  have hs9 : (rpfNatSpellWord 9).semilength = 4 := by
    have h := semilength_prod_eq [0, 2] (by simp) (by simp) 9 (by simp [Fin.prod_univ_two])
    simpa [hs2] using h
  have hs16 : (rpfNatSpellWord 16).semilength = 4 := by
    simpa [show (2 ^ 4 : ℕ) = 16 by norm_num] using semilength_two_pow (by omega : 0 < 4) hs4
  refine stripe_eq_of_spec (by decide) (fun n hn ↦ ?_) (by simp [stripe_first_six_oeis.2.2.2.2.1])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Explicit stripe `θ(5) = [7, 10, 12, 15, 18, 25, 27, 32, 64, 81, 256, 512, 65536]`. -/
theorem stripe_five :
    stripe 5 = [7, 10, 12, 15, 18, 25, 27, 32, 64, 81, 256, 512, 65536] := by
  have hs2 : (rpfNatSpellWord 2).semilength = 2 :=
    (mem_stripe_iff_semilength 2 2).mp (by simp [stripe_two])
  have hs3 : (rpfNatSpellWord 3).semilength = 3 :=
    (mem_stripe_iff_semilength 3 3).mp (by simp [stripe_three])
  have hs4 : (rpfNatSpellWord 4).semilength = 3 :=
    (mem_stripe_iff_semilength 3 4).mp (by simp [stripe_three])
  have hs5 : (rpfNatSpellWord 5).semilength = 4 :=
    (mem_stripe_iff_semilength 4 5).mp (by simp [stripe_four])
  have hs6 : (rpfNatSpellWord 6).semilength = 4 :=
    (mem_stripe_iff_semilength 4 6).mp (by simp [stripe_four])
  have hs8 : (rpfNatSpellWord 8).semilength = 4 :=
    (mem_stripe_iff_semilength 4 8).mp (by simp [stripe_four])
  have hs9 : (rpfNatSpellWord 9).semilength = 4 :=
    (mem_stripe_iff_semilength 4 9).mp (by simp [stripe_four])
  have hs16 : (rpfNatSpellWord 16).semilength = 4 :=
    (mem_stripe_iff_semilength 4 16).mp (by simp [stripe_four])
  have hs7 : (rpfNatSpellWord 7).semilength = 5 := by
    simpa using semilength_prod_eq [0, 0, 0, 1] (by simp) (by simp) 7 (by simp [Fin.prod_univ_four])
  have hs10 : (rpfNatSpellWord 10).semilength = 5 := by
    simpa using semilength_prod_eq [1, 0, 1] (by simp) (by simp) 10
      (by simp [Fin.prod_univ_three, Nat.nth_prime_zero_eq_two])
  have hs12 : (rpfNatSpellWord 12).semilength = 5 := by
    have h := semilength_prod_eq [2, 1] (by simp) (by simp) 12
      (by simp [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two])
    simpa [hs2] using h
  have hs15 : (rpfNatSpellWord 15).semilength = 5 := by
    simpa using semilength_prod_eq [0, 1, 1] (by simp) (by simp) 15 (by simp [Fin.prod_univ_three])
  have hs18 : (rpfNatSpellWord 18).semilength = 5 := by
    have h := semilength_prod_eq [1, 2] (by simp) (by simp) 18
      (by simp [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two])
    simpa [hs2] using h
  have hs25 : (rpfNatSpellWord 25).semilength = 5 := by
    have h := semilength_prod_eq [0, 0, 2] (by simp) (by simp) 25
      (by simp [Fin.prod_univ_three])
    simpa [hs2] using h
  have hs27 : (rpfNatSpellWord 27).semilength = 5 := by
    have h := semilength_prod_eq [0, 3] (by simp) (by simp) 27 (by simp [Fin.prod_univ_two])
    simpa [hs3] using h
  have hs32 : (rpfNatSpellWord 32).semilength = 5 := by
    simpa [show (2 ^ 5 : ℕ) = 32 by norm_num] using semilength_two_pow (by omega : 0 < 5) hs5
  have hs64 : (rpfNatSpellWord 64).semilength = 5 := by
    simpa [show (2 ^ 6 : ℕ) = 64 by norm_num] using semilength_two_pow (by omega : 0 < 6) hs6
  have hs81 : (rpfNatSpellWord 81).semilength = 5 := by
    have h := semilength_prod_eq [0, 4] (by simp) (by simp) 81 (by simp [Fin.prod_univ_two])
    simpa [hs4] using h
  have hs256 : (rpfNatSpellWord 256).semilength = 5 := by
    simpa [show (2 ^ 8 : ℕ) = 256 by norm_num] using semilength_two_pow (by omega : 0 < 8) hs8
  have hs512 : (rpfNatSpellWord 512).semilength = 5 := by
    simpa [show (2 ^ 9 : ℕ) = 512 by norm_num] using semilength_two_pow (by omega : 0 < 9) hs9
  have hs65536 : (rpfNatSpellWord 65536).semilength = 5 := by
    simpa [show (2 ^ 16 : ℕ) = 65536 by norm_num] using
      semilength_two_pow (by omega : 0 < 16) hs16
  refine stripe_eq_of_spec (by decide) (fun n hn ↦ ?_) (by simp [stripe_first_six_oeis.2.2.2.2.2])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

/-! ### Unconditional proofs of all three Section 5.1 stripe patterns (`k ≥ 2`) -/

private lemma semilength_rpfNatSpellWord_of_one_lt {n : ℕ} (hn : 1 < n) :
    (rpfNatSpellWord n).semilength =
      ∑ i ∈ Finset.range (maxPrimeCount n),
        ((rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).semilength + 1) := by
  rw [rpfNatSpellWord_of_one_lt hn, semilength_sum_eq, List.map_map,
    list_range_map_sum_eq_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma prod_nthPrime_pow_ge_sum_add_one (r : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ Finset.range r, a i) + 1 ≤ ∏ i ∈ Finset.range r, (Nat.nth Nat.Prime i) ^ a i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hpow : a r + 1 ≤ (Nat.nth Nat.Prime r) ^ a r := by
      rcases Nat.eq_zero_or_pos (a r) with h0 | hpos
      · simp [h0]
      · exact (add_one_le_two_pow (a r)).trans
          (Nat.pow_le_pow_left (Nat.prime_nth_prime r).two_le _)
    have hmul : (∑ i ∈ Finset.range r, a i) + a r + 1 ≤
        ((∑ i ∈ Finset.range r, a i) + 1) * (a r + 1) := by
      have : ((∑ i ∈ Finset.range r, a i) + 1) * (a r + 1) =
          (∑ i ∈ Finset.range r, a i) * a r + (∑ i ∈ Finset.range r, a i) + a r + 1 := by ring
      omega
    exact hmul.trans (Nat.mul_le_mul ih hpow)

private lemma add_two_le_nthPrime (i : ℕ) : i + 2 ≤ Nat.nth Nat.Prime i := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    change Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) at hlt
    omega

/-- For every `n : ℕ`, the semilength of `rpfNatSpellWord n` is at most `n`. -/
theorem semilength_rpfNatSpellWord_le (n : ℕ) :
    (rpfNatSpellWord n).semilength ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · have : n = 0 := by omega
      subst this; simp
    · simp
    · set m := maxPrimeCount n
      have hm_pos : 0 < m := maxPrimeCount_pos_of_one_lt hn1
      set a : ℕ → ℕ := fun i ↦ n.factorization (Nat.nth Nat.Prime i)
      have hsa : ∀ i, (rpfNatSpellWord (a i)).semilength ≤ a i := fun i ↦
        ih _ (factorization_lt_self hn1)
      have hsum_le : (rpfNatSpellWord n).semilength ≤
          (∑ i ∈ Finset.range (m - 1), a i) + m + a (m - 1) := by
        rw [semilength_rpfNatSpellWord_of_one_lt hn1]
        calc ∑ i ∈ Finset.range m, ((rpfNatSpellWord (a i)).semilength + 1)
            ≤ ∑ i ∈ Finset.range m, (a i + 1) :=
              Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (hsa i) 1
          _ = (∑ i ∈ Finset.range m, a i) + m := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          _ = (∑ i ∈ Finset.range (m - 1), a i) + m + a (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
              omega
      have ha_last : 1 ≤ a (m - 1) :=
        Nat.pos_of_ne_zero (last_prime_factorization_ne_zero hn1)
      have hA := prod_nthPrime_pow_ge_sum_add_one (m - 1) a
      have hpow_ge : a (m - 1) ≤ 2 ^ (a (m - 1) - 1) := by
        calc a (m - 1) = (a (m - 1) - 1) + 1 := by omega
          _ ≤ 2 ^ (a (m - 1) - 1) := add_one_le_two_pow _
      have h1_le : 1 ≤ 2 ^ (a (m - 1) - 1) := Nat.one_le_pow _ _ (by norm_num)
      have hm1_le : m ≤ m * 2 ^ (a (m - 1) - 1) := Nat.le_mul_of_pos_right m h1_le
      have hB : m + a (m - 1) ≤ (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
        calc m + a (m - 1)
            ≤ (m + 1) * 2 ^ (a (m - 1) - 1) := by rw [add_mul, one_mul]; omega
          _ ≤ (Nat.nth Nat.Prime (m - 1)) * 2 ^ (a (m - 1) - 1) :=
              Nat.mul_le_mul_right _ (by have := add_two_le_nthPrime (m - 1); omega)
          _ ≤ (Nat.nth Nat.Prime (m - 1)) * (Nat.nth Nat.Prime (m - 1)) ^ (a (m - 1) - 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_nth_prime (m - 1)).two_le _)
          _ = (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
              conv_rhs => rw [show a (m - 1) = (a (m - 1) - 1) + 1 by omega, pow_succ']
      have hn_prod : n = (∏ i ∈ Finset.range (m - 1), (Nat.nth Nat.Prime i) ^ a i) *
          (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
        conv_lhs => rw [← prod_nthPrime_pow_factorization (by omega : n ≠ 0),
          show maxPrimeCount n = (m - 1) + 1 by omega, Finset.prod_range_succ]
      have hS1 : ∑ i ∈ Finset.range (m - 1), a i ≤
          (∑ i ∈ Finset.range (m - 1), a i) * (m + a (m - 1)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hmul_S : (∑ i ∈ Finset.range (m - 1), a i) + m + a (m - 1) ≤
          ((∑ i ∈ Finset.range (m - 1), a i) + 1) * (m + a (m - 1)) := by
        rw [add_mul, one_mul]; omega
      exact hsum_le.trans (hmul_S.trans (hn_prod ▸ Nat.mul_le_mul hA hB))

private lemma nthPrime_add_le_two_pow_mul (a b : ℕ) :
    Nat.nth Nat.Prime (a + b) ≤ 2 ^ b * Nat.nth Nat.Prime a := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc Nat.nth Nat.Prime (a + (b + 1)) = Nat.nth Nat.Prime ((a + b) + 1) := by ring_nf
      _ ≤ 2 * Nat.nth Nat.Prime (a + b) := nthPrime_succ_le_two_mul (a + b)
      _ ≤ 2 * (2 ^ b * Nat.nth Nat.Prime a) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1) * Nat.nth Nat.Prime a := by rw [pow_succ']; ring

/-- Every member of `stripe k` (`k ≥ 2`) is at least the prime `p_{k-1} = Nat.nth Nat.Prime
(k - 2)`. -/
theorem nthPrime_sub_two_le_of_mem_stripe {k n : ℕ} (hk : 2 ≤ k) (hn : n ∈ stripe k) :
    Nat.nth Nat.Prime (k - 2) ≤ n := by
  rw [mem_stripe_iff_semilength] at hn
  have hn1 : 1 < n := by
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · have : n = 0 := by omega
      subst this; simp at hn; omega
    · simp at hn; omega
    · exact hn1
  set m := maxPrimeCount n
  have hm_pos : 0 < m := maxPrimeCount_pos_of_one_lt hn1
  set a : ℕ → ℕ := fun i ↦ n.factorization (Nat.nth Nat.Prime i)
  set s : ℕ → ℕ := fun i ↦ (rpfNatSpellWord (a i)).semilength
  have hsa : ∀ i, s i ≤ a i := fun i ↦ semilength_rpfNatSpellWord_le (a i)
  set d := ∑ i ∈ Finset.range m, s i
  have hk_eq : k = m + d := by
    rw [← hn, semilength_rpfNatSpellWord_of_one_lt hn1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one, add_comm]
  have ha_last : 1 ≤ a (m - 1) := Nat.pos_of_ne_zero (last_prime_factorization_ne_zero hn1)
  have hs_last : 1 ≤ s (m - 1) := by
    by_contra h0
    dsimp only [s] at h0
    have hspell0 : rpfNatSpellWord (a (m - 1)) = 0 :=
      (dyckWord_semilength_eq_zero_iff _).mp (by omega)
    have : a (m - 1) = 0 := (rpfNatSpellWord_eq_zero_iff _).mp hspell0
    omega
  have hd_pos : 1 ≤ d := le_trans hs_last
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  set d' := ∑ i ∈ Finset.range (m - 1), s i
  have hd_split : d = d' + s (m - 1) := by
    dsimp [d, d']; conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
  have hd_sub : d - 1 = d' + (s (m - 1) - 1) := by omega
  have hprefix : 2 ^ d' ≤ ∏ i ∈ Finset.range (m - 1), (Nat.nth Nat.Prime i) ^ a i := by
    rw [show (2 ^ d') = ∏ i ∈ Finset.range (m - 1), 2 ^ s i from
      (Finset.prod_pow_eq_pow_sum _ _ _).symm]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    exact (Nat.pow_le_pow_right (by norm_num) (hsa i)).trans
      (Nat.pow_le_pow_left (Nat.prime_nth_prime i).two_le _)
  have hlast_fac : Nat.nth Nat.Prime (m - 1) * 2 ^ (s (m - 1) - 1) ≤
      (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
    calc Nat.nth Nat.Prime (m - 1) * 2 ^ (s (m - 1) - 1)
        ≤ Nat.nth Nat.Prime (m - 1) * 2 ^ (a (m - 1) - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by have := hsa (m - 1); omega))
      _ ≤ Nat.nth Nat.Prime (m - 1) * (Nat.nth Nat.Prime (m - 1)) ^ (a (m - 1) - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_nth_prime (m - 1)).two_le _)
      _ = (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
          conv_rhs => rw [show a (m - 1) = (a (m - 1) - 1) + 1 by omega, pow_succ']
  have hn_prod : n = (∏ i ∈ Finset.range (m - 1), (Nat.nth Nat.Prime i) ^ a i) *
      (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := by
    conv_lhs => rw [← prod_nthPrime_pow_factorization (by omega : n ≠ 0),
      show maxPrimeCount n = (m - 1) + 1 by omega, Finset.prod_range_succ]
  calc Nat.nth Nat.Prime (k - 2)
      = Nat.nth Nat.Prime ((m - 1) + (d - 1)) := by rw [show k - 2 = (m - 1) + (d - 1) by omega]
    _ ≤ 2 ^ (d - 1) * Nat.nth Nat.Prime (m - 1) := nthPrime_add_le_two_pow_mul (m - 1) (d - 1)
    _ = 2 ^ d' * (Nat.nth Nat.Prime (m - 1) * 2 ^ (s (m - 1) - 1)) := by
        rw [hd_sub, pow_add]; ring
    _ ≤ (∏ i ∈ Finset.range (m - 1), (Nat.nth Nat.Prime i) ^ a i) *
          (Nat.nth Nat.Prime (m - 1)) ^ a (m - 1) := Nat.mul_le_mul hprefix hlast_fac
    _ = n := hn_prod.symm

/-- First Section 5.1 pattern proved unconditionally: for every `k ≥ 2`, the first term of
`stripe k` is the prime `Nat.nth Nat.Prime (k - 2)`. -/
theorem head_stripe_eq_nthPrime {k : ℕ} (hk : 2 ≤ k) :
    (stripe k).head (stripe_ne_nil k) = Nat.nth Nat.Prime (k - 2) := by
  have hp_mem : Nat.nth Nat.Prime (k - 2) ∈ stripe k := by
    rw [mem_stripe_iff_semilength, rpfNatSpellWord_nthPrime]
    have hnsmul : ∀ m : ℕ, (m • (0 : DyckWord).nest).semilength = m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => simp [succ_nsmul, DyckWord.semilength_add, ih]
    simp only [DyckWord.semilength_add, hnsmul, DyckWord.semilength_nest, DyckWord.semilength_zero]
    omega
  have hhead_le : (stripe k).head (stripe_ne_nil k) ≤ Nat.nth Nat.Prime (k - 2) := by
    have hpw := (stripe_pairwise_lt k).imp le_of_lt
    obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp_mem
    rw [List.head_eq_getElem (stripe_ne_nil k), ← hp_eq]
    exact hpw.rel_get_of_le (Fin.mk_le_mk.mpr (Nat.zero_le i))
  exact le_antisymm hhead_le
    (nthPrime_sub_two_le_of_mem_stripe hk (List.head_mem (stripe_ne_nil k)))

/-- Every entailment descendant under `rpfNatSpellChildren` has strictly smaller spelling
semilength. -/
theorem semilength_lt_of_entails {a b : ℕ} (h : Entails rpfNatSpellChildren a b) :
    (rpfNatSpellWord b).semilength < (rpfNatSpellWord a).semilength := by
  have hdirect : ∀ {x y : ℕ}, y ∈ rpfNatSpellChildren x →
      (rpfNatSpellWord y).semilength < (rpfNatSpellWord x).semilength := by
    intro x y hy
    rw [rpfNatSpellChildren_def] at hy
    split_ifs at hy with hx
    · simp at hy
    · simp only [List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, hi, rfl⟩
      have hmem : (rpfNatSpellWord (x.factorization (Nat.nth Nat.Prime i))).nest ∈
          (List.range (maxPrimeCount x)).map fun j ↦
            (rpfNatSpellWord (x.factorization (Nat.nth Nat.Prime j))).nest :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      have hle := semilength_mem_sum_le_of_mem hmem
      rw [← rpfNatSpellWord_of_one_lt (by omega : 1 < x), DyckWord.semilength_nest] at hle
      omega
  rw [entails_def] at h
  induction h with
  | single hxy => exact hdirect hxy
  | tail _ hbc ih => exact lt_trans (hdirect hbc) ih

/-- Second Section 5.1 pattern proved unconditionally: no member of a stripe entails any member of
the same stripe under `rpfNatSpellChildren`. -/
theorem not_entails_of_mem_stripe {k m n : ℕ} (hm : m ∈ stripe k) (hn : n ∈ stripe k) :
    ¬ Entails rpfNatSpellChildren m n := by
  intro hent
  have hlt := semilength_lt_of_entails hent
  rw [mem_stripe_iff_semilength] at hm hn
  omega

/-- No member of `stripe k` (`k ≥ 2`) has a spelling entailing the spelling of the first prime
`Nat.nth Nat.Prime (k - 2)` in `stripe k`. -/
theorem not_exists_mem_stripe_entails_nthPrime {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ m ∈ stripe k, Entails rpfNatSpellChildren m (Nat.nth Nat.Prime (k - 2)) := by
  rintro ⟨m, hm, hent⟩
  have hp_mem : Nat.nth Nat.Prime (k - 2) ∈ stripe k :=
    head_stripe_eq_nthPrime hk ▸ List.head_mem (stripe_ne_nil k)
  exact not_entails_of_mem_stripe hm hp_mem hent

/-- Third Section 5.1 pattern proved unconditionally: for every `k : ℕ` (in particular for `k ≥ 2`),
the last term of `stripe k` is the power tower `powerTowerTwo k` (`2 ↑↑ (k - 1)`). -/
theorem getLast_stripe_eq_powerTowerTwo (k : ℕ) :
    (stripe k).getLast (stripe_ne_nil k) = powerTowerTwo k := by
  have hpt_mem : powerTowerTwo k ∈ stripe k :=
    (mem_stripe_iff_semilength k _).mpr (semilength_rpfNatSpellWord_powerTowerTwo k)
  have hpt_le : powerTowerTwo k ≤ (stripe k).getLast (stripe_ne_nil k) := by
    have hpw := (stripe_pairwise_lt k).imp le_of_lt
    obtain ⟨i, hi, hget_pt⟩ := List.mem_iff_getElem.mp hpt_mem
    rw [List.getLast_eq_getElem (stripe_ne_nil k), ← hget_pt]
    exact hpw.rel_get_of_le (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))
  have hlast_mem := List.getLast_mem (stripe_ne_nil k)
  rw [mem_stripe_iff_semilength] at hlast_mem
  have hle_pt :=
    rpfNatEval_le_powerTowerTwo (rpfNatSpellWord ((stripe k).getLast (stripe_ne_nil k)))
  rw [rpfNatEval_rpfNatSpellWord, hlast_mem] at hle_pt
  exact le_antisymm hle_pt hpt_le

end Papers.arxiv_2102_02777
