module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.ExistRealization

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Existence and Uncountability of Alternate Base Realizations of `1`

Characterization of nonnegative real sequences `a : ℕ → ℝ` of polynomial growth admitting a
`p`-alternate base `β` with `val_β(a) = 1`, together with uncountability of the set of such
`p`-alternate bases when `p ≥ 2`, corresponding to Section 7 (`pro:ExistAlternateBase`) of
Émilie Charlier and Célia Cisternino, *Expansions in Cantor real bases* (`arXiv:2102.07722`).

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.exists_isAlternate_hasRealVal_one_iff`,
  `exists_isAlternate_hasRealVal_one_iff_ennreal`: characterization of nonnegative sequences of
  polynomial growth admitting a `p`-alternate base `β` with `val_β(a) = 1`.
* `Papers.arxiv_2102_07722.CantorRealBase.not_countable_isAlternate_hasRealVal_one`,
  `not_countable_isAlternate_hasRealVal_one_ennreal`,
  `uncountable_isAlternate_hasRealVal_one`,
  `uncountable_isAlternate_hasRealVal_one_ennreal`: uncountability of the set of `p`-alternate
  bases realizing `1` for `p ≥ 2` when some partial sum exceeds `1`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Section `` intro, Proposition ``:
  `exists_isAlternate_hasRealVal_one_iff`, `exists_isAlternate_hasRealVal_one_iff_ennreal`,
  `not_countable_isAlternate_hasRealVal_one`, `not_countable_isAlternate_hasRealVal_one_ennreal`,
  `uncountable_isAlternate_hasRealVal_one`, `uncountable_isAlternate_hasRealVal_one_ennreal`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Periodic alternate-base construction and regrouped sequence -/

private def altSeq (p : ℕ) (β₀ : ℝ) (tail : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ if n % p = 0 then β₀ else tail (n % p - 1)

private lemma altSeq_periodic (p : ℕ) (β₀ : ℝ) (tail : ℕ → ℝ) (n : ℕ) :
    altSeq p β₀ tail (n + p) = altSeq p β₀ tail n := by
  simp [altSeq]

private lemma one_lt_altSeq {p : ℕ} {β₀ : ℝ} (hβ₀ : 1 < β₀) {tail : ℕ → ℝ}
    (htail : ∀ i, 1 < tail i) (n : ℕ) : 1 < altSeq p β₀ tail n := by
  dsimp only [altSeq]
  split_ifs
  · exact hβ₀
  · exact htail _

private def altBase (p : ℕ) (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀) (tail : ℕ → ℝ)
    (htail : ∀ i, 1 < tail i) : CantorRealBase :=
  ofPeriodic (altSeq p β₀ tail) p hp (one_lt_altSeq hβ₀ htail) (altSeq_periodic p β₀ tail)

private lemma altBase_isAlternate (p : ℕ) (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀) (tail : ℕ → ℝ)
    (htail : ∀ i, 1 < tail i) : (altBase p hp β₀ hβ₀ tail htail).IsAlternate p :=
  isAlternate_ofPeriodic _ _ _ _ _

private lemma altBase_apply_zero (p : ℕ) (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀) (tail : ℕ → ℝ)
    (htail : ∀ i, 1 < tail i) : altBase p hp β₀ hβ₀ tail htail 0 = β₀ := by
  simp [altBase, altSeq]

private lemma altBase_apply_one {p : ℕ} (hp : 2 ≤ p) (β₀ : ℝ) (hβ₀ : 1 < β₀) (tail : ℕ → ℝ)
    (htail : ∀ i, 1 < tail i) :
    altBase p (lt_of_lt_of_le Nat.zero_lt_two hp) β₀ hβ₀ tail htail 1 = tail 0 := by
  have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  simp [altBase, altSeq, hmod]

private lemma altBase_apply_succ_of_lt {p : ℕ} (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀)
    (tail : ℕ → ℝ) (htail : ∀ i, 1 < tail i) {i : ℕ} (hi : i < p - 1) :
    altBase p hp β₀ hβ₀ tail htail (i + 1) = tail i := by
  have hmod : (i + 1) % p = i + 1 := Nat.mod_eq_of_lt (by omega)
  simp [altBase, altSeq, hmod]

private lemma altBase_partialProd_succ_lt {p : ℕ} (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀)
    (tail : ℕ → ℝ) (htail : ∀ i, 1 < tail i) {j : ℕ} (hj : j < p) :
    (altBase p hp β₀ hβ₀ tail htail).partialProd (j + 1) = β₀ * ∏ i ∈ range j, tail i := by
  rw [partialProd_def, Finset.prod_range_succ', mul_comm,
    altBase_apply_zero p hp β₀ hβ₀ tail htail]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact altBase_apply_succ_of_lt hp β₀ hβ₀ tail htail (by have := Finset.mem_range.1 hi; omega)

private lemma altBase_partialProd_period {p : ℕ} (hp : 0 < p) (β₀ : ℝ) (hβ₀ : 1 < β₀)
    (tail : ℕ → ℝ) (htail : ∀ i, 1 < tail i) :
    (altBase p hp β₀ hβ₀ tail htail).partialProd p = β₀ * ∏ i ∈ range (p - 1), tail i := by
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  calc (altBase p hp β₀ hβ₀ tail htail).partialProd p
      = (altBase p hp β₀ hβ₀ tail htail).partialProd (p - 1 + 1) := congrArg _ hsub.symm
    _ = β₀ * ∏ i ∈ range (p - 1), tail i :=
      altBase_partialProd_succ_lt hp β₀ hβ₀ tail htail (Nat.sub_lt hp zero_lt_one)

private noncomputable def groupedSeq (p : ℕ) (tail : ℕ → ℝ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((∏ i ∈ range (p - 1), tail i) ^ m)⁻¹ *
    ∑ j ∈ range p, a (p * m + j) / ∏ i ∈ range j, tail i

private lemma groupedSeq_nonneg (p : ℕ) {tail : ℕ → ℝ} (htail : ∀ i, 1 < tail i)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (m : ℕ) : 0 ≤ groupedSeq p tail a m := by
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) _))
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (ha _) (Finset.prod_nonneg fun i _ ↦ ?_))
  · exact (zero_lt_one.trans (htail i)).le
  · exact (zero_lt_one.trans (htail i)).le

private lemma groupedSeq_isBigO {p : ℕ} (hp : 0 < p) {tail : ℕ → ℝ} (htail : ∀ i, 1 < tail i)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {d : ℕ}
    (hd : a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) :
    groupedSeq p tail a =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d) := by
  obtain ⟨C, hC⟩ := hd.bound
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hC
  let C' : ℝ := (p : ℝ) * max C 0 * (2 * p : ℝ) ^ d
  refine Asymptotics.isBigO_iff.2 ⟨C', eventually_atTop.2 ⟨max M₀ 1, fun m hm ↦ ?_⟩⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left M₀ 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right M₀ 1) hm
  have hQ1 : 1 ≤ ∏ i ∈ range (p - 1), tail i :=
    Finset.one_le_prod₀ fun i _ ↦ (htail i).le
  have hQpow : ((∏ i ∈ range (p - 1), tail i) ^ m)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)
  have hterm : ∀ j ∈ range p,
      a (p * m + j) / ∏ i ∈ range j, tail i ≤
        max C 0 * ((2 * p : ℝ) ^ d * (m : ℝ) ^ d) := fun j hj ↦ by
    have hj_lt : j < p := Finset.mem_range.1 hj
    have hprod_ge : 1 ≤ ∏ i ∈ range j, tail i :=
      Finset.one_le_prod₀ fun i _ ↦ (htail i).le
    have hdiv : a (p * m + j) / ∏ i ∈ range j, tail i ≤ a (p * m + j) :=
      div_le_self (ha _) hprod_ge
    have hidx_ge : M₀ ≤ p * m + j :=
      hm0.trans (le_trans (Nat.le_mul_of_pos_left m hp) (Nat.le_add_right _ _))
    have hbd := hM₀ (p * m + j) hidx_ge
    rw [Real.norm_of_nonneg (ha _), Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at hbd
    have hidx_le : p * m + j ≤ 2 * p * m := by nlinarith
    have hcast_le : ((p * m + j : ℕ) : ℝ) ≤ (2 * p : ℝ) * (m : ℝ) := by
      exact_mod_cast hidx_le
    have hpow_le : ((p * m + j : ℕ) : ℝ) ^ d ≤ (2 * p : ℝ) ^ d * (m : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcast_le d
    calc a (p * m + j) / ∏ i ∈ range j, tail i
        ≤ a (p * m + j) := hdiv
      _ ≤ C * ((p * m + j : ℕ) : ℝ) ^ d := hbd
      _ ≤ max C 0 * ((p * m + j : ℕ) : ℝ) ^ d := by
          gcongr; exact le_max_left C 0
      _ ≤ max C 0 * ((2 * p : ℝ) ^ d * (m : ℝ) ^ d) := by
          gcongr
  have hsum_le : ∑ j ∈ range p, a (p * m + j) / ∏ i ∈ range j, tail i ≤
      C' * (m : ℝ) ^ d := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine h1.trans_eq ?_
    dsimp only [C']
    ring
  have hsum_nn : 0 ≤ ∑ j ∈ range p, a (p * m + j) / ∏ i ∈ range j, tail i :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (ha _) (Finset.prod_nonneg fun i _ ↦
      (zero_lt_one.trans (htail i)).le)
  have hle : groupedSeq p tail a m ≤ C' * (m : ℝ) ^ d := by
    calc groupedSeq p tail a m
        ≤ 1 * ∑ j ∈ range p, a (p * m + j) / ∏ i ∈ range j, tail i :=
          mul_le_mul_of_nonneg_right hQpow hsum_nn
      _ = ∑ j ∈ range p, a (p * m + j) / ∏ i ∈ range j, tail i := one_mul _
      _ ≤ C' * (m : ℝ) ^ d := hsum_le
  rw [Real.norm_of_nonneg (groupedSeq_nonneg p htail ha m),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact hle

private lemma hasRealVal_altBase_iff {p : ℕ} (hp : 0 < p) {β₀ : ℝ} (hβ₀ : 1 < β₀)
    {tail : ℕ → ℝ} (htail : ∀ i, 1 < tail i) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (altBase p hp β₀ hβ₀ tail htail).HasRealVal a 1 ↔
      (const β₀ hβ₀).HasRealVal (groupedSeq p tail a) 1 := by
  rw [(altBase_isAlternate p hp β₀ hβ₀ tail htail).hasRealVal_grouped ha 1, hasRealVal_iff]
  have hfun : (fun m : ℕ ↦ ((altBase p hp β₀ hβ₀ tail htail).partialProd p ^ m)⁻¹ *
      ∑ j ∈ range p, a (p * m + j) / (altBase p hp β₀ hβ₀ tail htail).partialProd (j + 1)) =
      fun m : ℕ ↦ groupedSeq p tail a m / (const β₀ hβ₀).partialProd (m + 1) := by
    ext m
    rw [altBase_partialProd_period hp β₀ hβ₀ tail htail, partialProd_const, groupedSeq,
      Finset.mul_sum, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [altBase_partialProd_succ_lt hp β₀ hβ₀ tail htail (Finset.mem_range.1 hj)]
    have hβ₀_ne : β₀ ≠ 0 := (zero_lt_one.trans hβ₀).ne'
    have hQ_ne : ∏ i ∈ range (p - 1), tail i ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ zero_lt_one.trans (htail i)).ne'
    have hj_ne : ∏ i ∈ range j, tail i ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ zero_lt_one.trans (htail i)).ne'
    rw [mul_pow, pow_succ]
    field_simp [hβ₀_ne, hQ_ne, hj_ne]
  rw [hfun]

private lemma sum_mul_blocks_eq {p : ℕ} (a : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ range K, ∑ j ∈ range p, a (p * m + j) = ∑ n ∈ range (p * K), a n := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

private lemma sum_range_groupedSeq_ge_div {p : ℕ} (hp : 0 < p) {tail : ℕ → ℝ}
    (htail : ∀ i, 1 < tail i) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    (∑ n ∈ range N, a n) / (∏ i ∈ range (p - 1), tail i) ^ (N / p + 1) ≤
      ∑ m ∈ range (N / p + 1), groupedSeq p tail a m := by
  let K : ℕ := N / p + 1
  let Q : ℝ := ∏ i ∈ range (p - 1), tail i
  have hQ1 : 1 ≤ Q := Finset.one_le_prod₀ fun i _ ↦ (htail i).le
  have hQpos : 0 < Q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (htail i)
  have hterm : ∀ m ∈ range K, ∀ j ∈ range p,
      a (p * m + j) / Q ^ K ≤ (Q ^ m)⁻¹ * (a (p * m + j) / ∏ i ∈ range j, tail i) := by
    intro m hm j hj
    have hm_lt : m < K := Finset.mem_range.1 hm
    have hj_lt : j < p := Finset.mem_range.1 hj
    have hjpos : 0 < ∏ i ∈ range j, tail i :=
      Finset.prod_pos fun i _ ↦ zero_lt_one.trans (htail i)
    have hden_pos : 0 < Q ^ m * ∏ i ∈ range j, tail i := mul_pos (pow_pos hQpos m) hjpos
    have hj_le_Q : ∏ i ∈ range j, tail i ≤ Q :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono (by omega))
        (fun i _ ↦ (zero_lt_one.trans (htail i)).le) (fun i _ _ ↦ (htail i).le)
    have hden_le : Q ^ m * ∏ i ∈ range j, tail i ≤ Q ^ K := by
      calc Q ^ m * ∏ i ∈ range j, tail i
          ≤ Q ^ m * Q := mul_le_mul_of_nonneg_left hj_le_Q (pow_nonneg hQpos.le m)
        _ = Q ^ (m + 1) := (pow_succ Q m).symm
        _ ≤ Q ^ K := pow_le_pow_right₀ hQ1 hm_lt
    have hdiv := div_le_div_of_nonneg_left (ha (p * m + j)) hden_pos hden_le
    refine hdiv.trans_eq ?_
    rw [inv_mul_eq_div, div_div, mul_comm (∏ i ∈ range j, tail i) (Q ^ m)]
  have hsum_blocks : ∑ m ∈ range K, ∑ j ∈ range p, a (p * m + j) / Q ^ K ≤
      ∑ m ∈ range K, groupedSeq p tail a m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    dsimp only [groupedSeq]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ hterm m hm j hj
  have hN_le : N ≤ p * K := by
    have hdiv_mod := Nat.div_add_mod N p
    have hmod_lt := Nat.mod_lt N hp
    dsimp only [K]
    nlinarith
  have hsum_range : ∑ n ∈ range N, a n ≤ ∑ n ∈ range (p * K), a n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) fun i _ _ ↦ ha i
  have hdiv_le : (∑ n ∈ range N, a n) / Q ^ K ≤ (∑ n ∈ range (p * K), a n) / Q ^ K :=
    div_le_div_of_nonneg_right hsum_range (pow_nonneg hQpos.le K)
  refine hdiv_le.trans (le_trans ?_ hsum_blocks)
  rw [← sum_mul_blocks_eq a K]
  simp_rw [Finset.sum_div]
  rfl

private lemma exists_interval_subset_image_eval_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 2 ≤ p)
    (hgt : ∃ N : ℕ, 1 < ∑ n ∈ range N, a n) :
    ∃ B : ℝ, 1 < B ∧
      Set.Ioo 1 B ⊆ (fun β : CantorRealBase ↦ β 1) ''
        {β : CantorRealBase | β.IsAlternate p ∧ β.HasRealVal a 1} := by
  obtain ⟨d, hd⟩ := hO
  obtain ⟨N, hN⟩ := hgt
  let S : ℝ := ∑ n ∈ range N, a n
  have hS : 1 < S := hN
  let K : ℕ := N / p + 1
  let M : ℕ := (p - 1) * K
  have hM : 0 < M := Nat.mul_pos (by omega) (Nat.succ_pos _)
  let B : ℝ := S ^ ((M : ℝ)⁻¹)
  have hB : 1 < B := Real.one_lt_rpow hS (inv_pos.2 (Nat.cast_pos.2 hM))
  have hBpos : 0 < B := zero_lt_one.trans hB
  refine ⟨B, hB, fun β₁ hβ₁ ↦ ?_⟩
  let tail : ℕ → ℝ := fun i ↦ if i = 0 then β₁ else B
  have htail : ∀ i, 1 < tail i := fun i ↦ by
    dsimp only [tail]
    split_ifs
    · exact hβ₁.1
    · exact hB
  let Q : ℝ := ∏ i ∈ range (p - 1), tail i
  have hQ_eq : Q = β₁ * B ^ (p - 2) := by
    have hsub : p - 1 = p - 2 + 1 := by omega
    dsimp only [Q]
    rw [hsub, Finset.prod_range_succ', mul_comm]
    have htail0 : tail 0 = β₁ := by simp [tail]
    have htail_succ : ∏ i ∈ range (p - 2), tail (i + 1) = B ^ (p - 2) := by
      calc ∏ i ∈ range (p - 2), tail (i + 1)
          = ∏ _i ∈ range (p - 2), B := Finset.prod_congr rfl fun i _ ↦ by simp [tail]
        _ = B ^ (p - 2) := by simp
    rw [htail0, htail_succ]
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (htail i)
  have hQ_lt : Q < B ^ (p - 1) := by
    rw [hQ_eq]
    have hmul : β₁ * B ^ (p - 2) < B * B ^ (p - 2) :=
      mul_lt_mul_of_pos_right hβ₁.2 (pow_pos hBpos _)
    have hpow : B * B ^ (p - 2) = B ^ (p - 1) := by
      have hsub : p - 1 = p - 2 + 1 := by omega
      rw [hsub, pow_succ']
    exact hmul.trans_eq hpow
  have hQK_lt_S : Q ^ K < S := by
    have hpow1 : Q ^ K < (B ^ (p - 1)) ^ K :=
      pow_lt_pow_left₀ hQ_lt hQ_pos.le (Nat.succ_ne_zero _)
    have hpow2 : (B ^ (p - 1)) ^ K = S := by
      rw [← pow_mul]
      change B ^ M = S
      rw [← Real.rpow_natCast]
      dsimp only [B]
      rw [← Real.rpow_mul (zero_lt_one.trans hS).le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), Real.rpow_one]
    exact hpow1.trans_eq hpow2
  have hsum_c : 1 < ∑ m ∈ range K, groupedSeq p tail a m := by
    have hS_div : 1 < S / Q ^ K := (one_lt_div (pow_pos hQ_pos K)).2 hQK_lt_S
    exact hS_div.trans_le (sum_range_groupedSeq_ge_div (by omega) htail ha N)
  have hc_nn : ∀ m, 0 ≤ groupedSeq p tail a m := groupedSeq_nonneg p htail ha
  have hc_bigO : ∃ d' : ℕ, groupedSeq p tail a =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ d') :=
    ⟨d, groupedSeq_isBigO (by omega) htail ha hd⟩
  obtain ⟨β₀, hβ₀, hc_val⟩ :=
    (exists_realBase_hasRealVal_one_iff hc_nn hc_bigO).2 ⟨K, hsum_c⟩
  refine ⟨altBase p (by omega) β₀ hβ₀ tail htail, ⟨?_, ?_⟩, ?_⟩
  · exact altBase_isAlternate p (by omega) β₀ hβ₀ tail htail
  · exact (hasRealVal_altBase_iff (by omega) hβ₀ htail ha).2 hc_val
  · exact altBase_apply_one hp β₀ hβ₀ tail htail

/-! ### Proposition `pro:ExistAlternateBase`: existence and uncountability -/

/-- Characterization of nonnegative sequences of polynomial growth admitting a `p`-alternate base
`β` with `val_β(a) = 1`. -/
theorem exists_isAlternate_hasRealVal_one_iff {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 0 < p) :
    (∃ β : CantorRealBase, β.IsAlternate p ∧ β.HasRealVal a 1) ↔
      ∃ N : ℕ, 1 < ∑ n ∈ range N, a n := by
  constructor
  · rintro ⟨β, _, hval⟩
    exact (exists_cantorRealBase_hasRealVal_one_iff ha).1 ⟨β, hval⟩
  · intro hgt
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with rfl | hp2
    · obtain ⟨b, hb, hval⟩ := (exists_realBase_hasRealVal_one_iff ha hO).2 hgt
      exact ⟨const b hb, isAlternate_const b hb, hval⟩
    · obtain ⟨B, hB, hsub⟩ := exists_interval_subset_image_eval_one ha hO hp2 hgt
      have hmid : (1 + B) / 2 ∈ Set.Ioo (1 : ℝ) B := ⟨by linarith, by linarith⟩
      obtain ⟨β, hβ, _⟩ := hsub hmid
      exact ⟨β, hβ⟩

/-- Equivalent `ENNReal` `tsum` form of the alternate-base existence characterization for a
nonnegative sequence `a` of polynomial growth. -/
theorem exists_isAlternate_hasRealVal_one_iff_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 0 < p) :
    (∃ β : CantorRealBase, β.IsAlternate p ∧ β.HasRealVal a 1) ↔
      1 < ∑' n, ENNReal.ofReal (a n) :=
  (exists_isAlternate_hasRealVal_one_iff ha hO hp).trans
    ((exists_cantorRealBase_hasRealVal_one_iff ha).symm.trans
      (exists_cantorRealBase_hasRealVal_one_iff_ennreal ha))

/-- For `p ≥ 2` and any nonnegative sequence `a` of polynomial growth whose partial sums exceed
`1`, there are uncountably many `p`-alternate bases `β` with `val_β(a) = 1`. -/
theorem not_countable_isAlternate_hasRealVal_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 2 ≤ p)
    (hgt : ∃ N : ℕ, 1 < ∑ n ∈ range N, a n) :
    ¬ Set.Countable {β : CantorRealBase | β.IsAlternate p ∧ β.HasRealVal a 1} := by
  obtain ⟨B, hB, hsub⟩ := exists_interval_subset_image_eval_one ha hO hp hgt
  intro hc
  have hIoo_c : (Set.Ioo (1 : ℝ) B).Countable :=
    (hc.image (fun β : CantorRealBase ↦ β 1)).mono hsub
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo_c
  linarith

/-- `ENNReal` `tsum` variant of `not_countable_isAlternate_hasRealVal_one`. -/
theorem not_countable_isAlternate_hasRealVal_one_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 2 ≤ p)
    (hgt : 1 < ∑' n, ENNReal.ofReal (a n)) :
    ¬ Set.Countable {β : CantorRealBase | β.IsAlternate p ∧ β.HasRealVal a 1} :=
  not_countable_isAlternate_hasRealVal_one ha hO hp
    (((exists_cantorRealBase_hasRealVal_one_iff ha).symm.trans
      (exists_cantorRealBase_hasRealVal_one_iff_ennreal ha)).2 hgt)

/-- `Uncountable` subtype form of `not_countable_isAlternate_hasRealVal_one`. -/
theorem uncountable_isAlternate_hasRealVal_one {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 2 ≤ p)
    (hgt : ∃ N : ℕ, 1 < ∑ n ∈ range N, a n) :
    Uncountable {β : CantorRealBase | β.IsAlternate p ∧ β.HasRealVal a 1} :=
  not_countable_iff.1 (not_countable_isAlternate_hasRealVal_one ha hO hp hgt)

/-- `Uncountable` subtype form of `not_countable_isAlternate_hasRealVal_one_ennreal`. -/
theorem uncountable_isAlternate_hasRealVal_one_ennreal {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hO : ∃ d : ℕ, a =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d)) {p : ℕ} (hp : 2 ≤ p)
    (hgt : 1 < ∑' n, ENNReal.ofReal (a n)) :
    Uncountable {β : CantorRealBase | β.IsAlternate p ∧ β.HasRealVal a 1} :=
  not_countable_iff.1 (not_countable_isAlternate_hasRealVal_one_ennreal ha hO hp hgt)

end CantorRealBase

end Papers.arxiv_2102_07722
