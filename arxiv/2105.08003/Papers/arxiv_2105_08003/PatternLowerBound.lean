module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2105_08003.Defs
public import Papers.arxiv_2105_08003.SignPatterns
public import Papers.arxiv_2105_08003.TotientAsymptotics

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Unconditional Multi-Gap Pattern Distribution Lower Bound via Bonferroni Inequalities

This module establishes the unconditional asymptotic lower bound on the count of length-`ℓ`
binary patterns `(a_0, …, a_{ℓ-1}) ∈ (ZMod 2)^ℓ` in `primRootDiffSeq p`, together with its
immediate corollary that `primRootDiffSeq p` is eventually nonconstant.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.bonferroni_odd_le_prod_one_sub`: odd-degree Bonferroni inequality.
* `Papers.arxiv_2105_08003.pow_one_sub_sub_alt_sum_le`: alternating binomial tail upper bound.
* `Papers.arxiv_2105_08003.signPatternCount_multiGapSignPattern_ge_bonferroni`:
  Bonferroni lower bound for `signPatternCount p (multiGapSignPattern gaps)`.
* `Papers.arxiv_2105_08003.eventually_patternCount_ge`:
  unconditional asymptotic lower bound on `patternCount (p : ℕ) a` for `1 ≤ ℓ`.
* `Papers.arxiv_2105_08003.eventually_primRootDiffSeq_nonconstant_of_lower`:
  eventual nonconstancy of `primRootDiffSeq (p : ℕ)`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §2.2 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

open scoped Papers.arxiv_2105_08003

/-! ### 1. Odd-degree Bonferroni inequality and alternating binomial tail bound -/

private lemma alt_sum_choose_eq (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, ∑ t ∈ Finset.range (m + 1), (-1 : ℝ) ^ t * (Nat.choose k t : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (k - 1) m : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, alt_sum_choose_eq k hk m]
    have hpas : (Nat.choose k (m + 1) : ℝ) =
        (Nat.choose (k - 1) m : ℝ) + (Nat.choose (k - 1) (m + 1) : ℝ) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk).symm, Nat.choose_succ_succ]
      push_cast; ring
    rw [hpas, pow_succ (-1 : ℝ) m]; ring

/-- Odd-degree Bonferroni inequality for `{0, 1}`-valued weights on a finite set `U`. -/
theorem bonferroni_odd_le_prod_one_sub {α : Type*} (U : Finset α) (x : α → ℝ)
    (hx : ∀ u ∈ U, x u = 0 ∨ x u = 1) (r : ℕ) :
    ∑ t ∈ Finset.range (2 * r + 2),
      (-1 : ℝ) ^ t * ∑ D ∈ U.powersetCard t, ∏ u ∈ D, x u ≤
      ∏ u ∈ U, (1 - x u) := by
  classical
  set S : Finset α := U.filter (fun u ↦ x u = 1)
  have hS_sub : S ⊆ U := Finset.filter_subset _ _
  have hcard : ∀ t : ℕ, ∑ D ∈ U.powersetCard t, ∏ u ∈ D, x u = (Nat.choose S.card t : ℝ) := by
    intro t
    have hterm : ∀ D ∈ U.powersetCard t, (∏ u ∈ D, x u) = if D ⊆ S then (1 : ℝ) else 0 := by
      intro D hD
      have hDU := (Finset.mem_powersetCard.mp hD).1
      split_ifs with hDS
      · exact Finset.prod_eq_one fun u hu ↦ (Finset.mem_filter.mp (hDS hu)).2
      · obtain ⟨u, huD, huS⟩ := Finset.not_subset.mp hDS
        exact Finset.prod_eq_zero huD ((hx u (hDU huD)).resolve_right fun h ↦
          huS (Finset.mem_filter.mpr ⟨hDU huD, h⟩))
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    have hfilt : (U.powersetCard t).filter (fun D ↦ D ⊆ S) = S.powersetCard t := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hDS⟩ ↦ ⟨hDS, hc⟩, fun ⟨hDS, hc⟩ ↦ ⟨⟨hDS.trans hS_sub, hc⟩, hDS⟩⟩
    rw [hfilt, Finset.card_powersetCard]
  simp_rw [hcard]
  rcases S.eq_empty_or_nonempty with hS | ⟨u₀, hu₀⟩
  · have hlhs : ∑ t ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ t * (Nat.choose S.card t : ℝ) = 1 := by
      rw [Finset.card_eq_zero.mpr hS, Finset.sum_eq_single 0]
      · simp
      · intro t _ ht0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    have hrhs : ∏ u ∈ U, (1 - x u) = 1 := Finset.prod_eq_one fun u hu ↦ by
      have hx1 : x u ≠ 1 := fun h ↦ Finset.notMem_empty u (hS ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
      rw [(hx u hu).resolve_right hx1, sub_zero]
    rw [hlhs, hrhs]
  · have hrhs : ∏ u ∈ U, (1 - x u) = 0 :=
      Finset.prod_eq_zero (hS_sub hu₀) (by rw [(Finset.mem_filter.mp hu₀).2, sub_self])
    have hlhs := alt_sum_choose_eq S.card (Finset.Nonempty.card_pos ⟨u₀, hu₀⟩) (2 * r + 1)
    rw [show (2 * r + 1) + 1 = 2 * r + 2 by omega, Odd.neg_one_pow ⟨r, rfl⟩] at hlhs
    rw [hlhs, hrhs, neg_one_mul, neg_nonpos]; positivity

private lemma alt_sum_nonincreasing_le :
    ∀ d : ℕ, ∀ b : ℕ → ℝ,
      (∀ j < d, 0 ≤ b j) → (∀ j, j + 1 < d → b (j + 1) ≤ b j) →
      ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j * b j ≤ if d = 0 then 0 else b 0
  | 0, _, _, _ => by simp
  | 1, b, _, _ => by simp
  | d + 2, b, hb_nonneg, hb_anti => by
    have hsum_split : ∑ j ∈ Finset.range (d + 2), (-1 : ℝ) ^ j * b j =
        b 0 - b 1 + ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j * b (j + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, one_mul, pow_one, neg_one_mul]
      have hshift : ∑ k ∈ Finset.range d, (-1 : ℝ) ^ (k + 1 + 1) * b (k + 1 + 1) =
          ∑ k ∈ Finset.range d, (-1 : ℝ) ^ k * b (k + 2) := Finset.sum_congr rfl fun k _ ↦ by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
      rw [hshift]; ring
    have hrec := alt_sum_nonincreasing_le d (fun j ↦ b (j + 2))
      (fun j hj ↦ hb_nonneg (j + 2) (by omega)) (fun j hj ↦ hb_anti (j + 2) (by omega))
    rw [hsum_split]; simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      linarith only [hb_nonneg 1 (by omega)]
    · simp only [hd0, ↓reduceIte] at hrec; linarith only [hrec, hb_anti 1 (by omega)]

/-- Alternating binomial tail bound for `(1 - η)^n`: when `0 ≤ η ≤ 1` and
`n * η ≤ L ≤ 2 * r + 2`, the remainder past degree `2 * r + 1` is at most
`L ^ (2 * r + 2) / (2 * r + 2)!`. -/
theorem pow_one_sub_sub_alt_sum_le {η L : ℝ} (hη0 : 0 ≤ η) (_hη1 : η ≤ 1)
    {n r : ℕ} (hnη : (n : ℝ) * η ≤ L) (hLr : L ≤ (2 * r + 2 : ℝ)) :
    (1 - η) ^ n -
      ∑ t ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ t * (Nat.choose n t : ℝ) * η ^ t ≤
      L ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ) := by
  have hL0 : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg n) hη0).trans hnη
  have hbinom : (1 - η) ^ n =
      ∑ t ∈ Finset.range (n + 1), (-1 : ℝ) ^ t * (Nat.choose n t : ℝ) * η ^ t := by
    rw [show 1 - η = -η + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_pow, mul_one, show -η = (-1 : ℝ) * η by ring, mul_pow]; ring
  rcases lt_or_ge n (2 * r + 2) with hlt | hle
  · have hzero : ∀ t ∈ Finset.range (2 * r + 2), t ∉ Finset.range (n + 1) →
        (-1 : ℝ) ^ t * (Nat.choose n t : ℝ) * η ^ t = 0 := fun t _ ht ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, not_lt] using ht),
        Nat.cast_zero, mul_zero, zero_mul]
    rw [hbinom, Finset.sum_subset (Finset.range_mono (by omega)) hzero, sub_self]; positivity
  · let M : ℕ := 2 * r + 2
    let a : ℕ → ℝ := fun t ↦ (Nat.choose n t : ℝ) * η ^ t
    have ha_nonneg : ∀ t : ℕ, 0 ≤ a t := fun t ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη0 t)
    have ha_anti : ∀ t : ℕ, M ≤ t → a (t + 1) ≤ a t := fun t ht ↦ by
      have hch : (Nat.choose n (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) =
          (Nat.choose n t : ℝ) * ((n - t : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n t
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have hprod_le : ((n - t : ℕ) : ℝ) * η ≤ ((t + 1 : ℕ) : ℝ) :=
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n t) hη0).trans hnη).trans
          (hLr.trans (by exact_mod_cast (by omega : 2 * r + 2 ≤ t + 1)))
      have ha_succ : a (t + 1) = a t * (((n - t : ℕ) : ℝ) * η / ((t + 1 : ℕ) : ℝ)) := by
        calc a (t + 1) = ((Nat.choose n (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ)) * η ^ (t + 1) /
              ((t + 1 : ℕ) : ℝ) := by dsimp [a]; field_simp [ht1_pos.ne']
          _ = a t * (((n - t : ℕ) : ℝ) * η / ((t + 1 : ℕ) : ℝ)) := by
              rw [hch, pow_succ]; dsimp [a]; ring
      rw [ha_succ]
      exact mul_le_of_le_one_right (ha_nonneg t) ((div_le_one ht1_pos).mpr hprod_le)
    have hsplit : (1 - η) ^ n -
        ∑ t ∈ Finset.range M, (-1 : ℝ) ^ t * (Nat.choose n t : ℝ) * η ^ t =
        ∑ j ∈ Finset.range (n + 1 - M), (-1 : ℝ) ^ j * a (M + j) := by
      have hsdiff : Finset.range (n + 1) \ Finset.range M = Finset.Ico M (n + 1) := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
      have hIco : Finset.Ico M (n + 1) = (Finset.range (n + 1 - M)).image (M + ·) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨hMt, htn⟩ ↦ ⟨t - M, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
      rw [hbinom, ← Finset.sum_sdiff (Finset.range_mono (by dsimp [M]; omega : M ≤ n + 1)),
        hsdiff, add_sub_cancel_right, hIco, Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heven : (-1 : ℝ) ^ (M + j) = (-1 : ℝ) ^ j := by
        rw [add_comm, pow_add, show M = 2 * (r + 1) by dsimp [M]; omega, pow_mul]; norm_num
      dsimp [a]; rw [heven]; ring
    have halt := alt_sum_nonincreasing_le (n + 1 - M) (fun j ↦ a (M + j))
      (fun j _ ↦ ha_nonneg (M + j)) (fun j _ ↦ ha_anti (M + j) (by omega))
    simp only [show n + 1 - M ≠ 0 by dsimp [M]; omega, ↓reduceIte, add_zero] at halt
    have haM_le : a M ≤ L ^ M / (M.factorial : ℝ) := by
      have hdesc : (M.factorial : ℝ) * (Nat.choose n M : ℝ) ≤ (n : ℝ) ^ M := by exact_mod_cast
        (Nat.descFactorial_eq_factorial_mul_choose n M ▸ Nat.descFactorial_le_pow n M)
      have hfact_pos : (0 : ℝ) < (M.factorial : ℝ) := by positivity
      have hch_le : (Nat.choose n M : ℝ) ≤ (n : ℝ) ^ M / (M.factorial : ℝ) :=
        (le_div_iff₀ hfact_pos).mpr (by linarith only [hdesc])
      exact ((mul_le_mul_of_nonneg_right hch_le (pow_nonneg hη0 M)).trans_eq
        (by rw [mul_pow]; ring)).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hη0) hnη M) hfact_pos.le)
    exact (hsplit ▸ halt).trans haM_le

/-! ### 2. Bonferroni lower bound for `signPatternCount p (multiGapSignPattern gaps)` -/

private lemma card_checkpoints_eq {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    (Finset.univ.image (fun i : Fin (ℓ + 1) ↦
      (⟨gapCheckpoint gaps i, gapCheckpoint_lt gaps i⟩ :
        Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1)))).card = ℓ + 1 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦
      (gapCheckpoint_strictMono gaps).injective (congrArg Fin.val h)),
    Finset.card_univ, Fintype.card_fin]

/-- Bonferroni lower bound for `signPatternCount p (multiGapSignPattern gaps)` in terms of
`subsetPrimRootCount`. -/
theorem signPatternCount_multiGapSignPattern_ge_bonferroni {p : ℕ} [Fact p.Prime] {ℓ : ℕ}
    (gaps : Fin ℓ → ℕ) (r : ℕ) :
    let s : ℕ := (∑ i : Fin ℓ, gaps i) + ℓ + 1
    let P : Finset (Fin s) :=
      Finset.univ.image
        (fun i : Fin (ℓ + 1) ↦ ⟨gapCheckpoint gaps i, gapCheckpoint_lt gaps i⟩)
    let U : Finset (Fin s) := Finset.univ \ P
    ∑ t ∈ Finset.range (2 * r + 2),
      (-1 : ℝ) ^ t * ∑ D ∈ U.powersetCard t, (subsetPrimRootCount p s (P ∪ D) : ℝ) ≤
      (signPatternCount p (multiGapSignPattern gaps) : ℝ) := by
  classical
  dsimp only
  set s : ℕ := (∑ i : Fin ℓ, gaps i) + ℓ + 1
  set P : Finset (Fin s) :=
    Finset.univ.image (fun i : Fin (ℓ + 1) ↦ ⟨gapCheckpoint gaps i, gapCheckpoint_lt gaps i⟩)
  set U : Finset (Fin s) := Finset.univ \ P
  let x : ℕ → Fin s → ℝ := fun j u ↦
    if ((j + u.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p) then 1 else 0
  have hx_bool : ∀ j u, x j u = 0 ∨ x j u = 1 := fun j u ↦ by dsimp [x]; split_ifs <;> simp
  have hprod_eq : ∀ j : ℕ, ∀ C : Finset (Fin s), (∏ u ∈ C, x j u) =
      if ∀ u ∈ C, ((j + u.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
      then (1 : ℝ) else 0 := fun j C ↦ by
    by_cases hall : ∀ u ∈ C, ((j + u.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      exact Finset.prod_eq_one fun u hu ↦ by
        dsimp [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd (hall u hu) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      push Not at hall; obtain ⟨u₀, hu₀, hnot⟩ := hall
      exact Finset.prod_eq_zero hu₀
        (by dsimp [x]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  have hsubset_sum : ∀ C : Finset (Fin s),
      ∑ j ∈ Finset.Icc 1 (p - s), (∏ u ∈ C, x j u) = (subsetPrimRootCount p s C : ℝ) := by
    intro C; simp_rw [hprod_eq]; rw [Finset.sum_boole, subsetPrimRootCount_def]
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hind_eq : ∀ j : ℕ, (∏ u ∈ P, x j u) * (∏ u ∈ U, (1 - x j u)) =
      if ∀ u : Fin s, primRootSign p ((j + u.1 : ℕ) : ZMod p) = multiGapSignPattern gaps u
      then (1 : ℝ) else 0 := fun j ↦ by
    have hU_prod : (∏ u ∈ U, (1 - x j u)) =
        if ∀ u ∈ U, ((j + u.1 : ℕ) : ZMod p) ∉ primitiveRoots (p - 1) (ZMod p)
        then (1 : ℝ) else 0 := by
      by_cases hall : ∀ u ∈ U, ((j + u.1 : ℕ) : ZMod p) ∉ primitiveRoots (p - 1) (ZMod p)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        exact Finset.prod_eq_one fun u hu ↦ by
          dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hall u hu), sub_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall; obtain ⟨u₀, hu₀, hmem⟩ := hall
        exact Finset.prod_eq_zero hu₀ (by
          dsimp [x]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, sub_self])
    rw [hprod_eq j P, hU_prod]
    have huP_iff : ∀ u : Fin s, u ∈ P ↔ multiGapSignPattern gaps u = 1 := fun u ↦ by
      simp only [P, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
        multiGapSignPattern_eq_one_iff]
    have hiff : (∀ u ∈ P, ((j + u.1 : ℕ) : ZMod p) ∈ primitiveRoots (p - 1) (ZMod p)) ∧
          (∀ u ∈ U, ((j + u.1 : ℕ) : ZMod p) ∉ primitiveRoots (p - 1) (ZMod p)) ↔
        ∀ u : Fin s, primRootSign p ((j + u.1 : ℕ) : ZMod p) = multiGapSignPattern gaps u := by
      refine ⟨fun ⟨hP, hU⟩ u ↦ ?_, fun hall ↦ ⟨fun u hu ↦ (mem_primitiveRoots hp1).mpr
          (primRootSign_eq_one_iff.mp ((hall u).trans ((huP_iff u).mp hu))),
        fun u huU hmem ↦ ?_⟩⟩
      · by_cases hu : u ∈ P
        · rw [(huP_iff u).mp hu,
            primRootSign_eq_one_iff.mpr ((mem_primitiveRoots hp1).mp (hP u hu))]
        · have hneg1 := (multiGapSignPattern_eq_one_or_neg_one gaps u).resolve_left
            (mt (huP_iff u).mpr hu)
          rw [hneg1, primRootSign_eq_neg_one_iff.mpr fun hpr ↦
            hU u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
              ((mem_primitiveRoots hp1).mpr hpr)]
      · have hneg1 := (multiGapSignPattern_eq_one_or_neg_one gaps u).resolve_left
          (mt (huP_iff u).mpr (Finset.mem_sdiff.mp huU).2)
        have hs1 := primRootSign_eq_one_iff.mpr ((mem_primitiveRoots hp1).mp hmem)
        have hbad : (1 : ℤ) = -1 := hs1.symm.trans ((hall u).trans hneg1)
        omega
    by_cases hA : ∀ u : Fin s,
        primRootSign p ((j + u.1 : ℕ) : ZMod p) = multiGapSignPattern gaps u
    · obtain ⟨hP, hU⟩ := hiff.mpr hA
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, ite_eq_left_iff.mpr fun h ↦ absurd hU h,
        ite_eq_left_iff.mpr fun h ↦ absurd hA h, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
      rcases not_and_or.mp (mt hiff.mp hA) with hP | hU
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP, zero_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, mul_zero]
  have hpoint : ∀ j : ℕ, ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ U.powersetCard t, ∏ u ∈ P ∪ D, x j u ≤
        (∏ u ∈ P, x j u) * (∏ u ∈ U, (1 - x j u)) := fun j ↦ by
    have hP_nonneg : 0 ≤ ∏ u ∈ P, x j u := by rw [hprod_eq j P]; split_ifs <;> norm_num
    refine (mul_le_mul_of_nonneg_left
      (bonferroni_odd_le_prod_one_sub U (x j) (fun u _ ↦ hx_bool j u) r) hP_nonneg).trans_eq' ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun D hD ↦ ?_
    exact (Finset.prod_union (Finset.disjoint_left.mpr fun u huP huD ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD).1 huD)).2 huP)).symm
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.Icc 1 (p - s)) ↦ hpoint j
  have hrhs_eq : ∑ j ∈ Finset.Icc 1 (p - s), (∏ u ∈ P, x j u) * (∏ u ∈ U, (1 - x j u)) =
      (signPatternCount p (multiGapSignPattern gaps) : ℝ) := by
    simp_rw [hind_eq]; rw [Finset.sum_boole, signPatternCount_def]
  have hlhs_swap : ∑ j ∈ Finset.Icc 1 (p - s), ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ U.powersetCard t, ∏ u ∈ P ∪ D, x j u =
      ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ U.powersetCard t, (subsetPrimRootCount p s (P ∪ D) : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun D _ ↦ hsubset_sum (P ∪ D)
  rwa [hlhs_swap, hrhs_eq] at hsum_j

/-! ### 3. Unconditional multi-gap lower bound and eventual nonconstancy -/

private lemma eventually_primes_of_nat {P : ℕ → Prop}
    (h : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → P p) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, P (p : ℕ) := by
  rw [Filter.eventually_atTop] at h ⊢
  obtain ⟨N, hN⟩ := h; obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes N
  exact ⟨⟨p₀, hp₀_prime⟩, fun p hp ↦ hN (p : ℕ) (hp₀_ge.trans (show p₀ ≤ (p : ℕ) from hp)) p.2⟩

private lemma eventually_primes_ge (N : ℕ) :
    ∀ᶠ p : Nat.Primes in Filter.atTop, N ≤ (p : ℕ) :=
  eventually_primes_of_nat (Filter.eventually_ge_atTop N |>.mono fun _ h _ ↦ h)

private lemma one_lt_log_log_of_sixteen_le {p : ℕ} (hp16 : 16 ≤ p) :
    1 < Real.log (Real.log (p : ℝ)) := by
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
  have h2 : (2.72 : ℝ) < Real.log (p : ℝ) := by
    linarith only [Real.log_le_log (by norm_num) (by exact_mod_cast hp16 : (16 : ℝ) ≤ p),
      hlog16, Real.log_two_gt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (lt_trans h1 h2)

private lemma eventually_nat_primes_rpow_bound {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → Real.log (p : ℝ) ≤ (p : ℝ) ^ α := by
  have hlo := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hα)) one_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlo.and (Filter.eventually_gt_atTop (1 : ℝ)))
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil M + 2, fun p hp _ ↦ ?_⟩
  obtain ⟨hbound, hgt1⟩ := hM (p : ℝ)
    ((Nat.le_ceil M).trans (by exact_mod_cast (by omega : Nat.ceil M ≤ p)))
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_pos hgt1).le,
    abs_of_nonneg (by positivity), one_mul] at hbound

private lemma eventually_nat_primes_const_mul_log_pow_le (A : ℝ) (hA : 0 < A) (K : ℕ)
    (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → A * (Real.log (p : ℝ)) ^ K ≤ (p : ℝ) ^ α := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog := eventually_nat_primes_rpow_bound (α := α / (2 * (K : ℝ))) (by positivity)
  filter_upwards [hlog, Filter.eventually_ge_atTop (⌈(max A 1) ^ (2 / α)⌉₊ + 2)] with
    p hp_log hp_N hp_prime
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hpow_le : (Real.log (p : ℝ)) ^ K ≤ (p : ℝ) ^ (α / 2) :=
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le))
      (hp_log hp_prime) K).trans_eq
      (by rw [← Real.rpow_mul_natCast hp_pos.le]; congr 1; field_simp [hK_pos.ne'])
  have hA_le : A ≤ (p : ℝ) ^ (α / 2) := by
    have hM1 : (max A 1) ^ (2 / α) ≤ (p : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈(max A 1) ^ (2 / α)⌉₊ ≤ p))
    have hid : ((max A 1) ^ (2 / α)) ^ (α / 2) = max A 1 := by
      rw [← Real.rpow_mul (by positivity), show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
        Real.rpow_one]
    exact (le_max_left A 1).trans (hid.symm.trans_le
      (Real.rpow_le_rpow (by positivity) hM1 (by positivity)))
  exact (mul_le_mul hA_le hpow_le (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hp_pos, add_halves])

private lemma eventually_nat_primes_card_divisors_pow_le (R : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ((p - 1).divisors.card : ℝ) ^ R ≤ (p : ℝ) ^ α := by
  obtain ⟨C, hC_pos, hC_ev⟩ := exists_card_divisors_sub_one_rpow_log_log_bound
  set N_ll : ℕ := max 16 (⌊Real.exp (Real.exp ((R : ℝ) * C / α))⌋₊ + 1)
  filter_upwards [hC_ev, Filter.eventually_ge_atTop N_ll] with p hτ hpN hp_prime
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le ((le_max_left _ _).trans hpN))
  have hN_le : (⌊Real.exp (Real.exp ((R : ℝ) * C / α))⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hpN
  have hll_ge : (R : ℝ) * C / α ≤ Real.log (Real.log (p : ℝ)) := by
    have h2 := Real.log_lt_log (Real.exp_pos _)
      ((Nat.lt_floor_add_one (Real.exp (Real.exp ((R : ℝ) * C / α)))).trans_le hN_le)
    rw [Real.log_exp] at h2
    have h3 := Real.log_lt_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3; exact h3.le
  have hexp_le : (R : ℝ) * (C / Real.log (Real.log (p : ℝ))) ≤ α := by
    rw [← mul_div_assoc, div_le_iff₀ hll_pos,
      show (R : ℝ) * C = α * ((R : ℝ) * C / α) by field_simp [hα.ne']]
    exact mul_le_mul_of_nonneg_left hll_ge hα.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  exact ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ hp_prime) R).trans_eq
    (by rw [← Real.rpow_mul_natCast hp_pos.le, mul_comm])).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le) hexp_le)

private lemma eventually_nat_primes_rpow_four_fifths_le_mul_period {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      (p : ℝ) ^ ((4 : ℝ) / 5) ≤ δ * (primRootPeriod p : ℝ) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := exists_primRootPeriod_ge_div_log_log
  set N_T : ℕ := max 16 (⌈(1 / (δ * c)) ^ 10⌉₊ + 1)
  filter_upwards [hc_ev, eventually_nat_primes_rpow_bound (α := (1 : ℝ) / 10) (by norm_num),
    Filter.eventually_ge_atTop N_T] with p hper hlog hpN hp_prime
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le ((le_max_left _ _).trans hpN))
  have hll_le_rpow : Real.log (Real.log (p : ℝ)) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) :=
    (Real.log_le_log (Real.log_pos (by exact_mod_cast hp_prime.one_lt))
      (by linarith only [Real.log_le_sub_one_of_pos hp_pos])).trans (hlog hp_prime)
  have hT_ge : c * (p : ℝ) ^ ((9 : ℝ) / 10) ≤ (primRootPeriod p : ℝ) := by
    have h9 : c * (p : ℝ) ^ ((9 : ℝ) / 10) = c * (p : ℝ) / (p : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hp_pos _).ne', mul_assoc, ← Real.rpow_add hp_pos]
      norm_num
    exact h9.symm ▸ (div_le_div_of_nonneg_left (by positivity) hll_pos hll_le_rpow).trans
      (hper hp_prime)
  have hinv_le : 1 / (δ * c) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := by
    have h10 : ((1 / (δ * c)) ^ 10) ^ ((1 : ℝ) / 10) = 1 / (δ * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    exact h10.symm.trans_le (Real.rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈(1 / (δ * c)) ^ 10⌉₊ ≤ p))) (by norm_num))
  have h1_le : 1 ≤ δ * c * (p : ℝ) ^ ((1 : ℝ) / 10) := by
    linarith only [mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ δ * c),
      show δ * c * (1 / (δ * c)) = 1 by field_simp [hδ.ne', hc_pos.ne']]
  have h45 := mul_le_mul_of_nonneg_right h1_le (by positivity : 0 ≤ (p : ℝ) ^ ((4 : ℝ) / 5))
  rw [one_mul, mul_assoc, mul_assoc, ← Real.rpow_add hp_pos,
    show (1 : ℝ) / 10 + 4 / 5 = 9 / 10 by norm_num, ← mul_assoc, mul_assoc δ] at h45
  exact h45.trans (mul_le_mul_of_nonneg_left hT_ge hδ.le)

private lemma exists_nat_even_tail_lt {L_max δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, L_max ≤ (2 * r + 2 : ℝ) ∧
      L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ) < δ := by
  have htend : Filter.Tendsto (fun r : ℕ ↦ L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ))
      Filter.atTop (nhds 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop L_max).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩)
  have hev2 : ∀ᶠ r : ℕ in Filter.atTop, L_max ≤ (2 * r + 2 : ℝ) :=
    Filter.eventually_atTop.mpr ⟨Nat.ceil L_max, fun r hr ↦ (Nat.le_ceil L_max).trans
      (by exact_mod_cast (by omega : Nat.ceil L_max ≤ 2 * r + 2))⟩
  exact (hev2.and (htend.eventually (gt_mem_nhds hδ))).exists

private lemma prod_one_sub_multiGap_eq {ℓ m : ℕ} (a : Fin ℓ → ZMod 2) {η : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (m + 1)),
      η ^ ℓ * (1 - η) ^ (∑ i : Fin ℓ, (2 * k i + if a i = 1 then 0 else 1)) =
      (1 / (2 - η)) ^ (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - η) / (2 - η)) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) *
        (1 - (1 - η) ^ (2 * (m + 1))) ^ ℓ := by
  set w := (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  have hw_le : w ≤ ℓ := by
    simpa [w, Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) _
  have h2η_pos : 0 < 2 - η := by linarith only [hη_lt]
  have hzero_count : ∑ i : Fin ℓ, (if a i = 1 then 0 else 1) = ℓ - w := by
    have hsum : (∑ i : Fin ℓ, (if a i = 1 then 0 else 1)) + w = ℓ := by
      dsimp [w]; rw [Finset.card_filter, ← Finset.sum_add_distrib]
      simp_rw [show ∀ i : Fin ℓ, (if a i = 1 then 0 else 1) + (if a i = 1 then 1 else 0) = 1 from
        fun i ↦ by split_ifs <;> rfl]
      simp [Fintype.card_fin]
    omega
  have hpow_factor : ∀ k : Fin ℓ → ℕ,
      (1 - η) ^ (∑ i : Fin ℓ, (2 * k i + if a i = 1 then 0 else 1)) =
        (1 - η) ^ (ℓ - w) * ∏ i : Fin ℓ, ((1 - η) ^ 2) ^ (k i) := fun k ↦ by
    rw [Finset.sum_add_distrib, hzero_count, pow_add, mul_comm ((1 - η) ^ (∑ i : Fin ℓ, 2 * k i))]
    congr 1; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_mul]
  have hgeom : ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (m + 1)),
      ∏ i : Fin ℓ, ((1 - η) ^ 2) ^ (k i) =
      ((1 - (1 - η) ^ (2 * (m + 1))) / (η * (2 - η))) ^ ℓ := by
    rw [← Finset.sum_pow' (Finset.range (m + 1)) (fun j ↦ ((1 - η) ^ 2) ^ j) ℓ,
      geom_sum_eq (by nlinarith only [hη_pos, hη_lt] : (1 - η) ^ 2 ≠ 1) (m + 1)]
    congr 1; rw [← pow_mul,
      show (1 - η) ^ (2 * (m + 1)) - 1 = -(1 - (1 - η) ^ (2 * (m + 1))) by ring,
      show (1 - η) ^ 2 - 1 = -(η * (2 - η)) by ring, neg_div_neg_eq]
  simp_rw [hpow_factor, ← mul_assoc, ← Finset.mul_sum, hgeom]
  rw [mul_assoc (η ^ ℓ), mul_comm ((1 - η) ^ (ℓ - w)), ← mul_assoc (η ^ ℓ), ← mul_pow,
    show η * ((1 - (1 - η) ^ (2 * (m + 1))) / (η * (2 - η))) =
      (1 / (2 - η)) * (1 - (1 - η) ^ (2 * (m + 1))) by field_simp [hη_pos.ne', h2η_pos.ne'],
    mul_pow, mul_right_comm, show (1 / (2 - η)) ^ ℓ = (1 / (2 - η)) ^ w *
      (1 / (2 - η)) ^ (ℓ - w) from by rw [← pow_add, Nat.add_sub_cancel' hw_le],
    mul_assoc ((1 / (2 - η)) ^ w), ← mul_pow, one_div_mul_eq_div]

private lemma patternCount_ge_of_large_prime {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2)
    {ε B c_tot : ℝ} (hε : 0 < ε) (hB_pos : 0 < B) (hc_tot_pos : 0 < c_tot)
    (hbern_bound : 1 - (1 - Real.exp (-2 * B)) ^ ℓ < ε / 4)
    (hL_le_r : 2 * (ℓ : ℝ) * B + (ℓ : ℝ) / 2 ≤ (2 * r + 2 : ℝ))
    (hbonf_eps : 2 * (B + 1) ^ ℓ *
      ((2 * (ℓ : ℝ) * B + (ℓ : ℝ) / 2) ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) < ε / 4)
    {p : ℕ} [Fact p.Prime] (hp16 : 16 ≤ p)
    (htot_p : c_tot * (p : ℝ) / Real.log (Real.log (p : ℝ)) ≤ (Nat.totient (p - 1) : ℝ))
    (hAlog_p : ((2 * (r : ℝ) + 2) *
        (2 * (2 * (ℓ : ℝ) * (B / c_tot) + 2 * (ℓ : ℝ) + 1) + 2 * ((ℓ + 2 * r + 2 : ℕ) : ℝ)) *
        (2 * (ℓ : ℝ) * (B / c_tot) + 2 * (ℓ : ℝ) + 1) ^ (ℓ + 2 * r + 1)) *
        (Real.log (p : ℝ)) ^ (ℓ + 2 * r + 2) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hlog10_p : Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (hτ10_p : ((p - 1).divisors.card : ℝ) ^ (ℓ + 2 * r + 2) ≤ (p : ℝ) ^ ((1 : ℝ) / 10))
    (h45_T : (p : ℝ) ^ ((4 : ℝ) / 5) ≤ (ε / 4) * (primRootPeriod p : ℝ)) :
    (((1 / (2 - primRootDensity p)) ^
          (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - primRootDensity p) / (2 - primRootDensity p)) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) - ε) *
        (primRootPeriod p : ℝ)) ≤ (patternCount p a : ℝ) := by
  set w : ℕ := (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card
  set L_max : ℝ := 2 * (ℓ : ℝ) * B + (ℓ : ℝ) / 2
  set R₀ : ℕ := ℓ + 2 * r + 2
  set C_M : ℝ := 2 * (ℓ : ℝ) * (B / c_tot) + 2 * (ℓ : ℝ) + 1
  set A₀ : ℝ := (2 * (r : ℝ) + 2) * (2 * C_M + 2 * (R₀ : ℝ)) * C_M ^ (ℓ + 2 * r + 1)
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hll_gt1 : 1 < Real.log (Real.log (p : ℝ)) := one_lt_log_log_of_sixteen_le hp16
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) := lt_trans zero_lt_one hll_gt1
  have hlog_gt1 : 1 < Real.log (p : ℝ) := lt_of_lt_of_le hll_gt1 (by
    linarith only [Real.log_le_sub_one_of_pos
      (Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast (by omega : 1 < p)))])
  have hll_le_log : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := Real.log_le_log
    (by linarith only [hlog_gt1]) (by linarith only [Real.log_le_sub_one_of_pos hp_pos])
  set η : ℝ := primRootDensity p
  set T : ℝ := (primRootPeriod p : ℝ)
  have hη_pos : 0 < η := primRootDensity_pos p
  have hη_lt : η < 1 / 2 := primRootDensity_lt_half hp3
  have hpη_eq : (p : ℝ) * η = T + 1 := by
    dsimp [η, T]; rw [primRootDensity_def, mul_div_cancel₀ _ hp_pos.ne']
    exact_mod_cast (primRootPeriod_add_one p).symm
  have hT_ge1 : (1 : ℝ) ≤ T := by
    dsimp [T]; exact_mod_cast primRootPeriod_pos_of_five_le (by omega : 5 ≤ p)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hpη_le2T : (p : ℝ) * η ≤ 2 * T := by linarith only [hpη_eq, hT_ge1]
  have hη_ge_ll : c_tot / Real.log (Real.log (p : ℝ)) ≤ η := by
    dsimp [η]; rw [primRootDensity_def, div_le_div_iff₀ hll_pos hp_pos]
    rw [div_le_iff₀ hll_pos] at htot_p; linarith only [htot_p]
  set m : ℕ := ⌊B / η⌋₊
  have hm_le : (m : ℝ) ≤ B / η := Nat.floor_le (div_nonneg hB_pos.le hη_pos.le)
  have hmη_le : (m : ℝ) * η ≤ B := (le_div_iff₀ hη_pos).mp hm_le
  have hBm1_lt : B < ((m + 1 : ℕ) : ℝ) * η := by
    rw [← div_lt_iff₀ hη_pos, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (B / η)
  have hm_le_ll : (m : ℝ) ≤ (B / c_tot) * Real.log (Real.log (p : ℝ)) :=
    (hm_le.trans (div_le_div_of_nonneg_left hB_pos.le (by positivity) hη_ge_ll)).trans_eq
      (by rw [div_div_eq_mul_div]; ring)
  set M_s : ℕ := 2 * ℓ * m + 2 * ℓ + 1
  have hMs_pos : 1 ≤ M_s := by dsimp [M_s]; omega
  have hCM_ge1 : 1 ≤ C_M := by
    linarith only [show 0 ≤ 2 * (ℓ : ℝ) * (B / c_tot) from by positivity,
      (by exact_mod_cast hℓ : (1 : ℝ) ≤ (ℓ : ℝ))]
  have hMs_le_CM : (M_s : ℝ) ≤ C_M * Real.log (p : ℝ) := by
    rw [show (M_s : ℝ) = 2 * (ℓ : ℝ) * (m : ℝ) + 2 * (ℓ : ℝ) + 1 by dsimp [M_s]; push_cast; ring]
    have h1 := mul_le_mul_of_nonneg_left hm_le_ll (by positivity : 0 ≤ 2 * (ℓ : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hll_gt1.le (by positivity : 0 ≤ 2 * (ℓ : ℝ) + 1)
    have h3 := mul_le_mul_of_nonneg_left hll_le_log (by linarith only [hCM_ge1] : 0 ≤ C_M)
    linarith only [h1, h2, h3, show 2 * (ℓ : ℝ) * ((B / c_tot) * Real.log (Real.log (p : ℝ))) +
      (2 * (ℓ : ℝ) + 1) * Real.log (Real.log (p : ℝ)) = C_M * Real.log (Real.log (p : ℝ)) by
      dsimp [C_M]; ring]
  have hm1_le_CM : ((m + 1 : ℕ) : ℝ) ≤ C_M * Real.log (p : ℝ) :=
    (by exact_mod_cast (show m + 1 ≤ M_s by
      have := Nat.le_mul_of_pos_left m hℓ; dsimp [M_s]; rw [mul_assoc]; omega) :
      ((m + 1 : ℕ) : ℝ) ≤ (M_s : ℝ)).trans hMs_le_CM
  have h2Ms_le : (2 * (M_s : ℝ) + 2 * (R₀ : ℝ)) ≤
      (2 * C_M + 2 * (R₀ : ℝ)) * Real.log (p : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hlog_gt1.le (Nat.cast_nonneg R₀), hMs_le_CM]
  have hMs_lt_p : M_s < p := by
    have hCM_le_A₀ : C_M ≤ A₀ := by
      have h1 : (1 : ℝ) ≤ (2 * (r : ℝ) + 2) * (2 * C_M + 2 * (R₀ : ℝ)) := by
        nlinarith only [show (1 : ℝ) ≤ 2 * (r : ℝ) + 2 from by linarith only,
          show (1 : ℝ) ≤ 2 * C_M + 2 * (R₀ : ℝ) from by linarith only [hCM_ge1]]
      have hpow : C_M ≤ C_M ^ (ℓ + 2 * r + 1) := by
        simpa using pow_le_pow_right₀ hCM_ge1 (by omega : 1 ≤ ℓ + 2 * r + 1)
      exact ((one_mul C_M).symm.trans_le (mul_le_mul h1 hpow (by positivity) (by positivity)))
    have hlog_le_R : Real.log (p : ℝ) ≤ (Real.log (p : ℝ)) ^ R₀ := by
      simpa using pow_le_pow_right₀ hlog_gt1.le (by dsimp [R₀]; omega : 1 ≤ R₀)
    have hMs_rpow : (M_s : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := hMs_le_CM.trans
      ((mul_le_mul hCM_le_A₀ hlog_le_R (by positivity) (by positivity)).trans hAlog_p)
    have hp_rpow : (p : ℝ) ^ ((1 : ℝ) / 10) < (p : ℝ) := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt
        (show (1 : ℝ) < (p : ℝ) by exact_mod_cast (by omega : 1 < p))
        (by norm_num : (1 : ℝ) / 10 < 1)
      rwa [Real.rpow_one] at h1
    exact_mod_cast hMs_rpow.trans_lt hp_rpow
  set K_m : Finset (Fin ℓ → ℕ) := Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (m + 1))
  let gapsOf : (Fin ℓ → ℕ) → Fin ℓ → ℕ := fun k i ↦ 2 * k i + if a i = 1 then 0 else 1
  have hpat_ge : ∑ k ∈ K_m, (signPatternCount p (multiGapSignPattern (gapsOf k)) : ℝ) ≤
      (patternCount p a : ℝ) := by
    exact_mod_cast sum_signPatternCount_multiGapSignPattern_le_patternCount a m
  let sOf : (Fin ℓ → ℕ) → ℕ := fun k ↦ (∑ i : Fin ℓ, gapsOf k i) + ℓ + 1
  let POf : (k : Fin ℓ → ℕ) → Finset (Fin (sOf k)) := fun k ↦ Finset.univ.image
    (fun i : Fin (ℓ + 1) ↦ ⟨gapCheckpoint (gapsOf k) i, gapCheckpoint_lt (gapsOf k) i⟩)
  let UOf : (k : Fin ℓ → ℕ) → Finset (Fin (sOf k)) := fun k ↦ Finset.univ \ POf k
  have hsum_gaps_le : ∀ k ∈ K_m, ∑ i : Fin ℓ, gapsOf k i ≤ 2 * ℓ * m + ℓ := fun k hk ↦ by
    have hk_le : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), gapsOf k i ≤ 2 * m + 1 := fun i _ ↦ by
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) i))
      dsimp [gapsOf]; split_ifs <;> omega
    exact (Finset.sum_le_sum hk_le).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
  have hsOf_bounds : ∀ k ∈ K_m, 1 ≤ sOf k ∧ sOf k ≤ M_s := fun k hk ↦ by
    have := hsum_gaps_le k hk; dsimp [sOf, M_s]; omega
  have hU_card : ∀ k : Fin ℓ → ℕ, (UOf k).card = ∑ i : Fin ℓ, gapsOf k i := fun k ↦ by
    dsimp [UOf]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, card_checkpoints_eq (gapsOf k)]; dsimp [sOf]; omega
  have hPD_card : ∀ k : Fin ℓ → ℕ, ∀ t : ℕ, ∀ D ∈ (UOf k).powersetCard t,
      (POf k ∪ D).card = ℓ + 1 + t := fun k t D hD ↦ by
    obtain ⟨hDU, hDcard⟩ := Finset.mem_powersetCard.mp hD
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun u huP huD ↦
      (Finset.mem_sdiff.mp (hDU huD)).2 huP), card_checkpoints_eq (gapsOf k), hDcard]
  have hKm_card : K_m.card = (m + 1) ^ ℓ := by
    dsimp [K_m]; rw [Fintype.card_piFinset]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbonf_sum :
      (∑ k ∈ K_m, ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t, (p : ℝ) * η ^ (POf k ∪ D).card) -
      (∑ k ∈ K_m, ∑ t ∈ Finset.range (2 * r + 2), ∑ D ∈ (UOf k).powersetCard t,
        |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
          (p : ℝ) * η ^ (POf k ∪ D).card|) ≤
        ∑ k ∈ K_m, (signPatternCount p (multiGapSignPattern (gapsOf k)) : ℝ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hb : ∑ t ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t,
        (subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) ≤
        (signPatternCount p (multiGapSignPattern (gapsOf k)) : ℝ) :=
      signPatternCount_multiGapSignPattern_ge_bonferroni (p := p) (gapsOf k) r
    have hdiff : ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t, (p : ℝ) * η ^ (POf k ∪ D).card -
        ∑ t ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ t *
          ∑ D ∈ (UOf k).powersetCard t, (subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) ≤
        ∑ t ∈ Finset.range (2 * r + 2), ∑ D ∈ (UOf k).powersetCard t,
          |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
            (p : ℝ) * η ^ (POf k ∪ D).card| := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun D _ ↦ (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
    linarith only [hb, hdiff]
  have hchar_err_le :
      (∑ k ∈ K_m, ∑ t ∈ Finset.range (2 * r + 2), ∑ D ∈ (UOf k).powersetCard t,
        |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
          (p : ℝ) * η ^ (POf k ∪ D).card|) ≤ (ε / 4) * T := by
    have hτ1 : (1 : ℝ) ≤ ((p - 1).divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p))
    let E_term : ℝ := (2 * (M_s : ℝ) + 2 * (R₀ : ℝ)) * Real.sqrt (p : ℝ) *
      Real.log (p : ℝ) * ((p - 1).divisors.card : ℝ) ^ R₀
    have hterm_bound : ∀ k ∈ K_m, ∀ t ∈ Finset.range (2 * r + 2),
        ∀ D ∈ (UOf k).powersetCard t,
          |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
            (p : ℝ) * η ^ (POf k ∪ D).card| ≤ E_term := by
      intro k hk t ht D hD
      obtain ⟨hs1, hs_Ms⟩ := hsOf_bounds k hk
      have habs := abs_subsetPrimRootCount_sub_le (p := p) hp3 hs1
        (hs_Ms.trans_lt hMs_lt_p) (POf k ∪ D)
      have ht_le : t ≤ 2 * r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hC_le_R : (POf k ∪ D).card ≤ R₀ := by rw [hPD_card k t D hD]; dsimp [R₀]; omega
      have h1 : 1 ≤ Real.sqrt (p : ℝ) * Real.log (p : ℝ) := by nlinarith only [hsqrt1, hlog_gt1]
      have h1_le_prod : 1 ≤ Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
          ((p - 1).divisors.card : ℝ) ^ R₀ := by nlinarith only [h1, one_le_pow₀ (n := R₀) hτ1]
      have ht1 : 2 * (sOf k : ℝ) ≤ 2 * (M_s : ℝ) * (Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
          ((p - 1).divisors.card : ℝ) ^ R₀) :=
        (by exact_mod_cast (by omega : 2 * sOf k ≤ 2 * M_s) : 2 * (sOf k : ℝ) ≤
          2 * (M_s : ℝ)).trans (le_mul_of_one_le_right (by positivity) h1_le_prod)
      have ht2 : 2 * ((POf k ∪ D).card : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
          ((p - 1).divisors.card : ℝ) ^ (POf k ∪ D).card ≤ 2 * (R₀ : ℝ) * Real.sqrt (p : ℝ) *
            Real.log (p : ℝ) * ((p - 1).divisors.card : ℝ) ^ R₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * (POf k ∪ D).card ≤ 2 * R₀)) (by positivity))
          (by positivity)) (pow_le_pow_right₀ hτ1 hC_le_R) (by positivity) (by positivity)
      linarith only [habs, ht1, ht2, show E_term = 2 * (M_s : ℝ) * (Real.sqrt (p : ℝ) *
        Real.log (p : ℝ) * ((p - 1).divisors.card : ℝ) ^ R₀) + 2 * (R₀ : ℝ) *
        Real.sqrt (p : ℝ) * Real.log (p : ℝ) * ((p - 1).divisors.card : ℝ) ^ R₀ by
        dsimp [E_term]; ring]
    have hD_card_le : ∀ k ∈ K_m, ∀ t ∈ Finset.range (2 * r + 2),
        ((UOf k).powersetCard t).card ≤ M_s ^ (2 * r + 1) := fun k hk t ht ↦ by
      rw [Finset.card_powersetCard, hU_card k]
      have hn_le_Ms : ∑ i : Fin ℓ, gapsOf k i ≤ M_s := by
        have := (hsOf_bounds k hk).2; dsimp [sOf] at this; omega
      have hch : (∑ i : Fin ℓ, gapsOf k i).choose t ≤ (∑ i : Fin ℓ, gapsOf k i) ^ t :=
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans
          ((Nat.descFactorial_eq_factorial_mul_choose _ t).symm.trans_le
            (Nat.descFactorial_le_pow _ t))
      exact (hch.trans (Nat.pow_le_pow_left hn_le_Ms t)).trans
        (Nat.pow_le_pow_right hMs_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    have hsum_t : ∀ k ∈ K_m, ∀ t ∈ Finset.range (2 * r + 2),
        (∑ D ∈ (UOf k).powersetCard t,
          |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
            (p : ℝ) * η ^ (POf k ∪ D).card|) ≤ (M_s : ℝ) ^ (2 * r + 1) * E_term := by
      intro k hk t ht
      refine (Finset.sum_le_sum fun D hD ↦ hterm_bound k hk t ht D hD).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card_le k hk t ht) (by positivity)
    have hsum_count :
        (∑ k ∈ K_m, ∑ t ∈ Finset.range (2 * r + 2), ∑ D ∈ (UOf k).powersetCard t,
          |(subsetPrimRootCount p (sOf k) (POf k ∪ D) : ℝ) -
            (p : ℝ) * η ^ (POf k ∪ D).card|) ≤
          ((m + 1 : ℕ) : ℝ) ^ ℓ * (2 * (r : ℝ) + 2) * (M_s : ℝ) ^ (2 * r + 1) * E_term := by
      refine (Finset.sum_le_sum fun k hk ↦
        Finset.sum_le_sum fun t ht ↦ hsum_t k hk t ht).trans_eq ?_
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rw [hKm_card]; push_cast; ring
    have hpref_le : ((m + 1 : ℕ) : ℝ) ^ ℓ * (2 * (r : ℝ) + 2) * (M_s : ℝ) ^ (2 * r + 1) *
        (2 * (M_s : ℝ) + 2 * (R₀ : ℝ)) ≤ (p : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hm1_le_CM ℓ) (by positivity : 0 ≤ 2 * (r : ℝ) + 2))
        (pow_le_pow_left₀ (by positivity) hMs_le_CM (2 * r + 1)) (by positivity) (by positivity))
        h2Ms_le (by positivity) (by positivity)
      refine h1.trans (le_of_eq_of_le ?_ hAlog_p)
      dsimp [A₀, R₀]; rw [mul_pow, mul_pow, show ℓ + 2 * r + 1 = ℓ + (2 * r + 1) by omega,
        show ℓ + 2 * r + 2 = ℓ + (2 * r + 1) + 1 by omega, pow_add, pow_add, pow_add, pow_one]
      ring
    have h45 : ((m + 1 : ℕ) : ℝ) ^ ℓ * (2 * (r : ℝ) + 2) * (M_s : ℝ) ^ (2 * r + 1) * E_term ≤
        (p : ℝ) ^ ((4 : ℝ) / 5) := by
      have hmul := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hpref_le
        (Real.sqrt_nonneg (p : ℝ))) hlog10_p (by positivity) (by positivity))
        hτ10_p (by positivity) (by positivity)
      rw [Real.sqrt_eq_rpow] at hmul
      refine (le_of_eq_of_le (by dsimp [E_term]; rw [Real.sqrt_eq_rpow]; ring) hmul).trans_eq ?_
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
      congr 1; norm_num
    exact hsum_count.trans (h45.trans h45_T)
  have hmain_split :
      (∑ k ∈ K_m, (p : ℝ) * η ^ (ℓ + 1) * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i)) -
        ((m + 1 : ℕ) : ℝ) ^ ℓ * ((p : ℝ) * η) * η ^ ℓ *
          (L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) ≤
      ∑ k ∈ K_m, ∑ t ∈ Finset.range (2 * r + 2),
        (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t, (p : ℝ) * η ^ (POf k ∪ D).card := by
    have hterm_ge : ∀ k ∈ K_m,
        (p : ℝ) * η ^ (ℓ + 1) * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i) -
          (p : ℝ) * η ^ (ℓ + 1) * (L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) ≤
        ∑ t ∈ Finset.range (2 * r + 2),
          (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t, (p : ℝ) * η ^ (POf k ∪ D).card := by
      intro k hk
      have hn_eq : ∑ t ∈ Finset.range (2 * r + 2),
          (-1 : ℝ) ^ t * ∑ D ∈ (UOf k).powersetCard t, (p : ℝ) * η ^ (POf k ∪ D).card =
          (p : ℝ) * η ^ (ℓ + 1) * ∑ t ∈ Finset.range (2 * r + 2),
            (-1 : ℝ) ^ t * (Nat.choose (∑ i : Fin ℓ, gapsOf k i) t : ℝ) * η ^ t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hcongr : ∀ D ∈ (UOf k).powersetCard t,
            (p : ℝ) * η ^ (POf k ∪ D).card = (p : ℝ) * η ^ (ℓ + 1) * η ^ t :=
          fun D hD ↦ by rw [hPD_card k t D hD, pow_add, mul_assoc]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
          hU_card k, nsmul_eq_mul]; ring
      have hsum_R : ((∑ i : Fin ℓ, gapsOf k i : ℕ) : ℝ) ≤ 2 * (ℓ : ℝ) * (m : ℝ) + (ℓ : ℝ) := by
        exact_mod_cast hsum_gaps_le k hk
      have hnη_le : ((∑ i : Fin ℓ, gapsOf k i : ℕ) : ℝ) * η ≤ L_max := by
        have h1 := mul_le_mul_of_nonneg_right hsum_R hη_pos.le
        dsimp [L_max]; nlinarith only [h1, hmη_le, hη_lt, (by positivity : (0 : ℝ) ≤ ℓ)]
      have htail := pow_one_sub_sub_alt_sum_le hη_pos.le (by linarith only [hη_lt]) hnη_le hL_le_r
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [htail] :
          (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i) -
              L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ) ≤
            ∑ t ∈ Finset.range (2 * r + 2),
              (-1 : ℝ) ^ t * (Nat.choose (∑ i : Fin ℓ, gapsOf k i) t : ℝ) * η ^ t)
          (by positivity : 0 ≤ (p : ℝ) * η ^ (ℓ + 1))
      rw [mul_sub] at hmul; rwa [hn_eq]
    have hsum := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_sub_distrib, Finset.sum_const, hKm_card, nsmul_eq_mul] at hsum
    exact le_of_eq_of_le (by push_cast; rw [pow_succ]; ring) hsum
  have hbonf_err_le : ((m + 1 : ℕ) : ℝ) ^ ℓ * ((p : ℝ) * η) * η ^ ℓ *
      (L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) ≤ (ε / 4) * T := by
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ ℓ * η ^ ℓ ≤ (B + 1) ^ ℓ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith only [hmη_le, hη_lt]) ℓ
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul hpow_le hpη_le2T (by positivity) (by positivity))
      (by positivity : 0 ≤ L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hbonf_eps.le hT_pos.le
    exact (le_of_eq_of_le (by ring) h1).trans (le_of_eq_of_le (by ring) h2)
  set target : ℝ := (1 / (2 - η)) ^ w * ((1 - η) / (2 - η)) ^ (ℓ - w)
  have h1η_pos : 0 < 1 - η := by linarith only [hη_lt]
  have h2η_pos : 0 < 2 - η := by linarith only [hη_lt]
  have htarget_le_one : target ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one h2η_pos).mpr (by linarith only [hη_lt])))).trans
      (pow_le_one₀ (by positivity) ((div_le_one h2η_pos).mpr (by linarith only [hη_pos])))
  have hprod_ge : (target - ε / 4) * T ≤
      ∑ k ∈ K_m, (p : ℝ) * η ^ (ℓ + 1) * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i) := by
    have hprod_eq : ∑ k ∈ K_m, (p : ℝ) * η ^ (ℓ + 1) * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i) =
        (p : ℝ) * η * target * (1 - (1 - η) ^ (2 * (m + 1))) ^ ℓ := by
      simp_rw [fun k ↦ show (p : ℝ) * η ^ (ℓ + 1) * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i) =
        ((p : ℝ) * η) * (η ^ ℓ * (1 - η) ^ (∑ i : Fin ℓ, gapsOf k i)) from by rw [pow_succ]; ring]
      rw [← Finset.mul_sum]; dsimp only [K_m, gapsOf]
      rw [prod_one_sub_multiGap_eq a hη_pos (by linarith only [hη_lt]) (m := m)]
      dsimp [target, w]; ring
    have hexp_tail : (1 - η) ^ (2 * (m + 1)) ≤ Real.exp (-2 * B) := by
      have h2 := pow_le_pow_left₀ h1η_pos.le
        (by linarith only [Real.add_one_le_exp (-η)] : 1 - η ≤ Real.exp (-η)) (2 * (m + 1))
      rw [← Real.exp_nat_mul] at h2
      exact h2.trans (Real.exp_le_exp.mpr (by push_cast at hBm1_lt ⊢; linarith only [hBm1_lt]))
    have hexp_le1 : Real.exp (-2 * B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hB_pos])
    have hpow_ge_bern : (1 - Real.exp (-2 * B)) ^ ℓ ≤ (1 - (1 - η) ^ (2 * (m + 1))) ^ ℓ :=
      pow_le_pow_left₀ (by linarith only [hexp_le1]) (by linarith only [hexp_tail]) ℓ
    have hpow1 : (1 - Real.exp (-2 * B)) ^ ℓ ≤ 1 :=
      pow_le_one₀ (by linarith only [hexp_le1]) (by linarith only [Real.exp_pos (-2 * B)])
    have hdiff_le : target * (1 - (1 - Real.exp (-2 * B)) ^ ℓ) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_right htarget_le_one (by linarith only [hpow1])).trans
        (by linarith only [hbern_bound])
    have hstep1 : T * target * (1 - Real.exp (-2 * B)) ^ ℓ ≤
        (p : ℝ) * η * target * (1 - (1 - η) ^ (2 * (m + 1))) ^ ℓ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hpη_eq])
        (by positivity)) (pow_nonneg (by linarith only [hexp_le1]) ℓ)).trans
        (mul_le_mul_of_nonneg_left hpow_ge_bern (by positivity))
    have htarget_ge : target - ε / 4 ≤ target * (1 - Real.exp (-2 * B)) ^ ℓ := by
      nlinarith only [hdiff_le]
    have hstep2 : (target - ε / 4) * T ≤ T * target * (1 - Real.exp (-2 * B)) ^ ℓ :=
      (mul_le_mul_of_nonneg_right htarget_ge hT_pos.le).trans_eq (by ring)
    rw [hprod_eq]; exact hstep2.trans hstep1
  have hfinal_eps : (target - ε) * T ≤ (target - 3 * (ε / 4)) * T :=
    mul_le_mul_of_nonneg_right (by linarith only [hε]) hT_pos.le
  linarith only
    [hfinal_eps, hprod_ge, hbonf_err_le, hmain_split, hchar_err_le, hbonf_sum, hpat_ge]

/-- Unconditional asymptotic lower bound for the count `patternCount (p : ℕ) a` of any fixed
length-`ℓ` binary pattern `a : Fin ℓ → ZMod 2` (`1 ≤ ℓ`). -/
theorem eventually_patternCount_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → ZMod 2) :
    ∀ ε > (0 : ℝ), ∀ᶠ p : Nat.Primes in Filter.atTop,
      (((1 / (2 - primRootDensity (p : ℕ))) ^
          (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card *
        ((1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ))) ^
          (ℓ - (Finset.univ.filter (fun i : Fin ℓ ↦ a i = 1)).card) - ε) *
        (primRootPeriod (p : ℕ) : ℝ)) ≤
        (patternCount (p : ℕ) a : ℝ) := by
  intro ε hε
  set B : ℝ := max 1 (Real.log (4 * (ℓ : ℝ) / ε + 1) / 2 + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbern_bound : 1 - (1 - Real.exp (-2 * B)) ^ ℓ < ε / 4 := by
    have hB_ge : Real.log (4 * (ℓ : ℝ) / ε + 1) / 2 + 1 ≤ B := le_max_right _ _
    have hexp_inv := Real.exp_lt_exp.mpr
      (show -2 * B < -Real.log (4 * (ℓ : ℝ) / ε + 1) by linarith only [hB_ge])
    rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp_inv
    have hexp_lt : Real.exp (-2 * B) < ε / (4 * (ℓ : ℝ)) := hexp_inv.trans
      ((inv_strictAnti₀ (by positivity) (by linarith only)).trans_eq (inv_div _ _))
    have hpow_ge : 1 - (ℓ : ℝ) * Real.exp (-2 * B) ≤ (1 - Real.exp (-2 * B)) ^ ℓ := by
      have hexp_le1 : Real.exp (-2 * B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hB_pos])
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -Real.exp (-2 * B)) (by linarith only [hexp_le1]) ℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hmul_lt : (ℓ : ℝ) * Real.exp (-2 * B) < ε / 4 :=
      (mul_lt_mul_of_pos_left hexp_lt hℓ_pos).trans_eq (by field_simp [hℓ_pos.ne'])
    linarith only [hpow_ge, hmul_lt]
  set L_max : ℝ := 2 * (ℓ : ℝ) * B + (ℓ : ℝ) / 2
  have htail_den_pos : 0 < 2 * (B + 1) ^ ℓ := by positivity
  obtain ⟨r, hL_le_r, htail_lt⟩ :=
    exists_nat_even_tail_lt (div_pos (by linarith only [hε] : 0 < ε / 4) htail_den_pos)
  have hbonf_eps : 2 * (B + 1) ^ ℓ * (L_max ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) <
      ε / 4 := by
    have h1 := mul_lt_mul_of_pos_left htail_lt htail_den_pos
    rwa [mul_div_cancel₀ _ htail_den_pos.ne'] at h1
  obtain ⟨c_tot, hc_tot_pos, hc_tot_ev⟩ := exists_totient_sub_one_ge_div_log_log
  set R₀ : ℕ := ℓ + 2 * r + 2
  set C_M : ℝ := 2 * (ℓ : ℝ) * (B / c_tot) + 2 * (ℓ : ℝ) + 1
  set A₀ : ℝ := (2 * (r : ℝ) + 2) * (2 * C_M + 2 * (R₀ : ℝ)) * C_M ^ (ℓ + 2 * r + 1)
  filter_upwards [eventually_primes_of_nat hc_tot_ev,
    eventually_primes_of_nat (eventually_nat_primes_const_mul_log_pow_le A₀ (by positivity) R₀
      (by dsimp [R₀]; omega) (α := (1 : ℝ) / 10) (by norm_num)),
    eventually_primes_of_nat
      (eventually_nat_primes_rpow_bound (α := (1 : ℝ) / 10) (by norm_num)),
    eventually_primes_of_nat (eventually_nat_primes_card_divisors_pow_le R₀
      (α := (1 : ℝ) / 10) (by norm_num)),
    eventually_primes_of_nat (eventually_nat_primes_rpow_four_fifths_le_mul_period (δ := ε / 4)
      (by positivity)),
    eventually_primes_ge 16] with p htot_p hAlog_p hlog10_p hτ10_p h45_T hp16
  exact patternCount_ge_of_large_prime hℓ a hε hB_pos hc_tot_pos hbern_bound hL_le_r hbonf_eps
    hp16 htot_p hAlog_p hlog10_p hτ10_p h45_T

/-- Eventual nonconstancy of `primRootDiffSeq (p : ℕ)` for large primes `p`, deduced directly from
`eventually_patternCount_ge` at length `ℓ = 1`. -/
theorem eventually_primRootDiffSeq_nonconstant_of_lower :
    ∀ᶠ p : Nat.Primes in Filter.atTop,
      ∃ m n, primRootDiffSeq (p : ℕ) m ≠ primRootDiffSeq (p : ℕ) n := by
  have h1 := eventually_patternCount_ge (by omega : 1 ≤ 1) (![1] : Fin 1 → ZMod 2)
    (1 / 4 : ℝ) (by norm_num)
  have h0 := eventually_patternCount_ge (by omega : 1 ≤ 1) (![0] : Fin 1 → ZMod 2)
    (1 / 4 : ℝ) (by norm_num)
  filter_upwards [h1, h0, eventually_primes_ge 5] with p hp1 hp0 hp5
  have hη_pos : 0 < primRootDensity (p : ℕ) := primRootDensity_pos (p : ℕ)
  have hη_lt : primRootDensity (p : ℕ) < 1 / 2 :=
    primRootDensity_lt_half (by omega : 3 ≤ (p : ℕ))
  have hT_pos : (0 : ℝ) < (primRootPeriod (p : ℕ) : ℝ) := by
    exact_mod_cast primRootPeriod_pos_of_five_le hp5
  rw [show (Finset.univ.filter (fun i : Fin 1 ↦ (![1] : Fin 1 → ZMod 2) i = 1)).card = 1 by
    decide, patternCount_singleton] at hp1
  rw [show (Finset.univ.filter (fun i : Fin 1 ↦ (![0] : Fin 1 → ZMod 2) i = 1)).card = 0 by
    decide, patternCount_singleton] at hp0
  have hdens1_pos : (0 : ℝ) < 1 / (2 - primRootDensity (p : ℕ)) - 1 / 4 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith only [hη_lt])]; linarith only [hη_pos]
  have hdens0_pos : (0 : ℝ) <
      (1 - primRootDensity (p : ℕ)) / (2 - primRootDensity (p : ℕ)) - 1 / 4 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by linarith only [hη_lt])]; linarith only [hη_lt]
  have hcnt1_pos : 0 < symbolCount (p : ℕ) 1 := by
    simp only [Nat.sub_self, pow_one, pow_zero, mul_one] at hp1
    exact_mod_cast lt_of_lt_of_le (mul_pos hdens1_pos hT_pos) hp1
  have hcnt0_pos : 0 < symbolCount (p : ℕ) 0 := by
    simp only [Nat.sub_zero, pow_zero, pow_one, one_mul] at hp0
    exact_mod_cast lt_of_lt_of_le (mul_pos hdens0_pos hT_pos) hp0
  obtain ⟨m, _, hm⟩ := exists_lt_primRootPeriod_eq_of_symbolCount_pos hcnt1_pos
  obtain ⟨n, _, hn⟩ := exists_lt_primRootPeriod_eq_of_symbolCount_pos hcnt0_pos
  exact ⟨m, n, by rw [hm, hn]; decide⟩

end Papers.arxiv_2105_08003
